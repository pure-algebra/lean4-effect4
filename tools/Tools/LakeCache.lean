import Std.Data.HashSet

/-!
# Tools.LakeCache — take away what no build uses

Lake keeps every output it ever made, under the hash of its bytes. A file of the cache is in use
when a build folder links to it, or when the trace of a build names it. Neither fact is enough
alone: when a rebuild makes the same bytes again, Lake leaves the build's copy without a link.

The cache is shared by every project of the toolchain. This reads the traces of one repository, so
an unlinked output of another project can go. That project holds its own copy, and loses no build.

`make cache-sweep` runs it, and `make cache-sweep ARGS=--dry-run` only says what it would take.
-/

set_option autoImplicit false

namespace Tools.LakeCache

open System

/-- One file of the cache. -/
structure Entry where
  name : String
  bytes : Nat
  links : Nat
  /-- Seconds since it was written. -/
  age : Nat

/-- What stays of the files that no build uses. -/
structure Policy where
  /-- This many bytes, the newest first: a branch that is come back to takes them. -/
  keep : Nat := 2 * 1024 ^ 3
  /-- Everything younger than this many seconds: a running build may not have named it yet. -/
  settled : Nat := 3600

/-- No build folder links to the file, and no build names it. -/
def unused (named : Std.HashSet String) (entry : Entry) : Bool :=
  entry.links ≤ 1 && !named.contains entry.name

/-- The entries from the first that the budget does not hold. -/
def beyond : Nat → List Entry → List Entry
  | _, [] => []
  | budget, entry :: rest =>
    if entry.bytes ≤ budget then beyond (budget - entry.bytes) rest else entry :: rest

/-- What to take away: the settled files that no build uses, past the newest `keep` bytes. -/
def sweep (policy : Policy) (named : Std.HashSet String) (entries : List Entry) : List Entry :=
  let idle := entries.filter fun entry => unused named entry && policy.settled ≤ entry.age
  beyond policy.keep (idle.mergeSort fun a b => a.age ≤ b.age)

theorem beyond_subset : ∀ (budget : Nat) (entries : List Entry), beyond budget entries ⊆ entries
  | _, [] => fun _ found => found
  | budget, entry :: rest => fun _ found => by
    unfold beyond at found
    split at found
    · exact List.mem_cons_of_mem _ (beyond_subset _ rest found)
    · exact found

/-- **A sweep takes nothing that a build uses**: each file it picks is one of the cache's, no build
folder links to it, and no trace names it. -/
theorem unused_of_mem_sweep {policy : Policy} {named : Std.HashSet String} {entries : List Entry}
    {entry : Entry} (picked : entry ∈ sweep policy named entries) :
    entry ∈ entries ∧ unused named entry = true := by
  have idle := List.mem_mergeSort.mp (beyond_subset _ _ picked)
  have ⟨held, test⟩ := List.mem_filter.mp idle
  exact ⟨held, (Bool.and_eq_true_iff.mp test).1⟩

/-! ## The machine's files -/

/-- The folders that `git` lists as worktrees of this repository. -/
def worktrees : IO (List FilePath) := do
  let listed ← IO.Process.run { cmd := "git", args := #["worktree", "list", "--porcelain"] }
  return listed.splitOn "\n" |>.filterMap fun line => (line.dropPrefix? "worktree ").map (⟨·.toString⟩)

/-- The build folders of a worktree: its own, and one for each dependency. -/
def buildFolders (root : FilePath) : IO (List FilePath) := do
  let packages := root / ".lake" / "packages"
  let held ← if ← packages.pathExists then packages.readDir else pure #[]
  return (root :: held.toList.map (·.path)).map (· / ".lake" / "build")

/-- Every quoted word of the traces under a folder. The names of outputs are among them. -/
def namedIn (folder : FilePath) : IO (List String) := do
  unless ← folder.pathExists do return []
  let traces := (← folder.walkDir).toList.filter (·.extension == some "trace")
  return (← traces.mapM fun trace => return (← IO.FS.readFile trace).splitOn "\"").flatten

/-- The files of a folder of the cache. -/
def entriesOf (folder : FilePath) (now : Int) : IO (List Entry) := do
  (← folder.readDir).toList.mapM fun file => do
    let facts ← file.path.metadata
    return { name := file.fileName, bytes := facts.byteSize.toNat, links := facts.numLinks.toNat,
             age := (now - facts.modified.sec).toNat }

def megabytes (entries : List Entry) : Nat := (entries.map (·.bytes)).sum / 1024 ^ 2

def run (args : List String) : IO UInt32 := do
  let some home ← IO.getEnv "LAKE_CACHE_DIR"
    | IO.eprintln "Run this under `lake env`, which names the cache's folder."; return 1
  let folder := FilePath.mk home / "artifacts"
  let folders ← (← worktrees).mapM buildFolders
  let named := Std.HashSet.ofList (← folders.flatten.mapM namedIn).flatten
  let clock ← IO.Process.run { cmd := "date", args := #["+%s"] }
  let entries ← entriesOf folder (clock.trimAscii.toInt?.getD 0)
  let idle := entries.filter (unused named)
  let gone := sweep {} named entries
  let dry := args.contains "--dry-run"
  unless dry do gone.forM fun entry => IO.FS.removeFile (folder / entry.name)
  IO.println s!"{megabytes entries} MB in Lake's cache, {megabytes idle} MB of it that no build uses; {
    if dry then "a sweep takes" else "took"} {megabytes gone} MB"
  return 0

end Tools.LakeCache

def main (args : List String) : IO UInt32 := Tools.LakeCache.run args
