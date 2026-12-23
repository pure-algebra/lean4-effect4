import Effect4.Laws.Program.NativeStores
import Effect4.Laws.Machine.StoresLaws

/-!
Memo-map identifiers on the native machine: distinct, each below the next fresh name
(`docs/core/machine-state.md`, the layer memo world). The predicate is an instance of the native
store law (`Laws/Program/NativeStores.lean`). The store operations cover memo allocation and entry
updates; a scope allocation grows the bound; every other hook keeps the view.
The history law uses raw decisions, with no answer-admission premise.
-/

set_option autoImplicit false

namespace Effect4.Program.Guard

open Effect4 Effect4.Machine Effect4.Program

namespace MemoIds

/-- Only the memo id list and the fresh-name bound are relevant to this invariant. -/
theorem of_view {s t : Stores} (h : s.MemoIdsOk)
    (ids : t.memo.map (·.id) = s.memo.map (·.id)) (bound : s.nextName ≤ t.nextName) :
    t.MemoIdsOk := by
  constructor
  · rw [ids]
    exact h.1
  · intro i hi
    rw [ids] at hi
    exact Nat.lt_of_lt_of_le (h.2 i hi) bound

/-- The memo ids meet the native store law. Consumer: `reachable_memoIdsOk`. -/
theorem law : NativeStores.Law Stores.MemoIdsOk where
  frame _ _ held _ memo names := of_view held (by rw [memo]) (Nat.le_of_eq names.symm)
  sync operation state next value held step := syncOpStep_memoIdsOk operation state next value held step
  enter _ held := of_view held rfl (Nat.le_succ _)
  link mode scope id state next key held step := by
    dsimp only [stores] at step
    split at step
    · cases step
    · cases step
      exact of_view held rfl (Nat.le_succ _)
  drop _ _ _ held := held
  close scope exit masked state next program held step := by
    unfold storesCloseScopeUnsafe scopeCloseSnapshot at step
    cases found : state.scopes.entryAt scope <;>
      simp only [found, bind, Option.bind, pure, Pure.pure] at step
    · cases step
    · cases step
      exact held

end MemoIds

/-- All native machines reachable from `Api.load` have distinct memo-map ids, each below
`nextName`. Reachability quantifies over raw decisions and all per-decision fuel budgets;
no host-answer admission or reference-machine claim is added. -/
@[semantics "store-typing"]
theorem reachable_memoIdsOk (p : NativeEff) (table : RowTable) (compileFuel : Nat)
    (m : NativeMachine) (reachable : Reachable p table compileFuel m) : m.state.MemoIdsOk :=
  MemoIds.law.reachable p table ⟨List.nodup_nil, fun _ member => nomatch member⟩ compileFuel m reachable

end Effect4.Program.Guard
