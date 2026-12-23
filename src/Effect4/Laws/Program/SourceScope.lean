import Effect4.Program.Binders
import Effect4.Laws.Program.Agreement
import Effect4.Laws.Program.StoreExecution

/-!
# Source addresses and lexical lengths of native callbacks

Concept: store-typing R4, serving `HeapSites.heap_sites_keep` and QueueWorkers `Assertions.jobs_step`.
The predicate retains a source address and its exact generated binder level, without value typing.
A generator name uses its statement counter beneath its generator root.
The writer consumer checks the actual resolved Ref.modify operation against the source-site premise.
These local transports establish no whole-configuration preservation, cell aliases, custody or progress.
-/

set_option autoImplicit false

namespace Effect4.Program.SourceScope

open Effect4 Effect4.Machine Effect4.Program
/-- The lexical level of a source address, using the generated child and binder tables.
Consumer: `HeapSites.SitesKeep` and every scope transport below. -/
def levelAt : Node NativeOp → Nat → List Nat → Option Nat
  | _, n, [] => some n
  | node, n, i :: rest => (node.child i).bind fun c => levelAt c (node.childLevel n i) rest

/-- A source point has the lexical length of its addressed node. -/
def At (root : NativeEff) (p : Point) : Prop :=
  levelAt (.eff root) 0 p.path = some p.env.length

/-- The existing address walk transports the existing binder walk along a suffix.
Consumer: the callback and iterator transports below. -/
theorem levelAt_suffix (node target : Node NativeOp) (path suffix : List Nat) (n : Nat)
    (found : Node.at_ node path = some target) :
    levelAt node n (path ++ suffix) =
      (levelAt node n path).bind (fun k => levelAt target k suffix) := by
  induction path generalizing node n with
  | nil =>
    cases Option.some.inj found
    rfl
  | cons i path ih =>
    simp only [Node.at_] at found
    cases hc : node.child i with
    | none => rw [hc] at found; cases found
    | some child =>
      rw [hc] at found
      simp only [Option.bind_some] at found
      simp only [List.cons_append, levelAt, hc, Option.bind_some]
      exact ih child (node.childLevel n i) found

/-- Resolution at a scoped point uses the source node at that point.
Consumer: `resolve_modify_keeps`. -/
theorem resolve_at (root : NativeEff) (p : Point) (e : NativeEff)
    (found : Node.at_ (.eff root) p.path = some (.eff e)) :
    resolve root p = compileEff e p := by
  simp only [resolve, found]

end Effect4.Program.SourceScope
