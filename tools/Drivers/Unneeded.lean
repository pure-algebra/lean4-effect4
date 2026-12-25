import ProofGraph.Plan
import ProofGraph.Reach
import ProofGraph.Registry

/-!
# The driver of `make unneeded`

It prints the law modules that nothing needs, and the ones that only claims beside a headline need.
Then it prints the ones that stay only because a file outside imports them. Each stands with its
count of lines (`tools/ProofGraph/Reach.lean`). It writes no file. It refuses when a
file outside the law graph has no reference file, since what that file needs is not known.
-/
open Lean ProofGraph Tools.Semantics

/-- The count of lines of a module's source file. -/
def linesOf (module : Name) : IO Nat := do
  let path := module.components.foldl (· / ·.toString) ("src" : System.FilePath)
  return (← IO.FS.lines (path.withExtension "lean")).size

/-- Print one group: its modules, each with its lines and the claims that need it. -/
def printGroup (title : String) (rows : Array (Name × Array String)) : IO Unit := do
  let lines ← rows.mapM fun (m, _) => linesOf m
  IO.println s!"\n{title}: {rows.size} modules, {lines.foldl (· + ·) 0} lines"
  for ((m, ids), n) in rows.zip lines do
    let claims := if ids.isEmpty then "" else s!"  [{", ".intercalate ids.toList}]"
    IO.println s!"{n}  {m}{claims}"

def main : IO UInt32 := do
  let out ← readOutside
  unless out.unread.isEmpty do
    IO.eprintln s!"unneeded: {out.unread.size} files outside the law graph have no reference file:"
    for file in out.unread do IO.eprintln s!"  {file}"
    return 1
  initSearchPath (← findSysroot)
  let env ← importModules (registry.roots.toArray.map fun m => { module := m }) {} 0
  let beside := registry.claims.filterMap fun c => match c.place, c.pointer with
    | .beside .., .witness w => some (c.id, w)
    | _, _ => none
  let main := registry.claims.filterMap fun c => match c.place, c.pointer with
    | .headline _, .witness w | _, .refutedBy _ w => some w
    | _, _ => none
  let roots := (main ++ registry.requirements.flatMap (·.top)).toArray ++
    goalsIn env registry.planScope
  let answer := unneeded env `Effect4.Laws roots beside.toArray out
  IO.println "The roots are the headlines, the top nodes of the requirements, the planned goals,"
  IO.println "the batteries, tools and examples, and the names in the frozen contracts."
  IO.println "Two more things keep a module, with no name of it used. A battery, tool or example"
  IO.println "imports it. It holds a command or a tactic, or a module that holds one imports it."
  IO.println "The list is a measure. A ruling comes before a deletion (decisions row 453)."
  printGroup "Law modules that nothing needs" (answer.byNothing.map (·, #[]))
  printGroup "Law modules that only claims beside a headline need" answer.byBeside
  printGroup "Law modules that stay only because of an import by a battery, tool or example"
    (importOnly env `Effect4.Laws roots beside.toArray out)
  return 0
