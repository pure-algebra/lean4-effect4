import Effect4.Laws.Program.NativeHistory
import Effect4.Laws.Machine.StatePreservation

/-!
Concept: store-typing R4, serving `HeapSites.heap_sites_keep`.
Administrative native transitions retain the reference heap: they are the store hooks of
`StatePreservation` at one heap (`reference_hooks`).
Only an owned synchronous writer needs the checked source-site premise.
-/
set_option autoImplicit false
namespace Effect4.Program.SourceScope
open Effect4 Effect4.Machine Effect4.Program HeapSites

/-- The close snapshot changes only scope rows. -/
theorem snapshot_refs (scope : Nat) (exit : ExitV) (state next : Stores)
    (strategy : FinalizerStrategy) (order : List FinName)
    (found : scopeCloseSnapshot scope exit state = some (next, strategy, order)) : next.refs = state.refs := by
  unfold scopeCloseSnapshot at found
  cases h : state.scopes.entryAt scope with
  | none => rw [h] at found; cases found
  | some entry =>
    simp only [h, Option.pure_def] at found
    cases found; rfl

/-- Unsafe scope closure changes the scope store before constructing cleanup, retaining references. -/
theorem close_unsafe_refs (scope : Nat) (exit : ExitV) (flag : Bool) (state next : Stores)
    (program : Option Program) (found : storesCloseScopeUnsafe scope exit flag state = some (next, program)) :
    next.refs = state.refs := by
  unfold storesCloseScopeUnsafe scopeCloseSnapshot at found
  repeat' split at found
  all_goals aesop

/-- Public scope closure likewise retains the reference heap. -/
theorem close_refs (root : NativeEff) (completed) (table : RowTable) (scope : Nat) (exit : ExitV)
    (flag : Bool) (fiber : FiberId) (state next : Stores) (code : Option NCode)
    (found : (interpAt root completed table).closeScope scope exit flag fiber state = some (next, code)) :
    next.refs = state.refs := by
  change (storesCloseScope scope exit flag state).map (fun r => (r.1, r.2.map embed)) =
    some (next, code) at found
  obtain ⟨pair, closed, eq⟩ := Option.map_eq_some_iff.mp found
  cases eq
  unfold storesCloseScope at closed
  repeat' split at closed
  all_goals aesop (add safe forward [snapshot_refs])

/-- Native registration changes only deferreds or timers. -/
theorem register_refs (root : NativeEff) (completed) (table : RowTable) (name : EffName)
    (fiber : FiberId) (token : Nat) (state : Stores) :
    ((interpAt root completed table).registerAsync name fiber token state).1.refs = state.refs := by
  cases name
  case store name => cases name <;> rfl
  all_goals rfl

/-- **The administrative store hooks retain the reference heap**: a scope link and a finalizer's
removal write scopes, and a due drain and a wake write timers and wait lists. So each command law of
`StatePreservation` holds at the heap. Consumers: the native actions and commands. -/
theorem reference_hooks (root : NativeEff) (completed) (table : RowTable) (refs : RefHeap) :
    StatePreservation.CommandHooks (interpAt root completed table) (fun state => state.refs = refs) := by
  constructor
  · intro mode scope id state next key held linked
    simp only [interpAt, interpOf] at linked
    split at linked
    · cases linked
    · cases linked
      exact held
  · intro scope key state next held dropped
    simp only [interpAt, interpOf] at dropped
    split at dropped
    · cases dropped
    · cases dropped
      exact held
  · intro state held
    exact held
  · intro list phase state held
    change (Stores.wakeList list phase state).refs = refs
    unfold Stores.wakeList
    split <;> exact held

end Effect4.Program.SourceScope
