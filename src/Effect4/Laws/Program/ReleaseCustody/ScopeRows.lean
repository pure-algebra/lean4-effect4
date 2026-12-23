import Effect4.Laws.Program.ReleaseCustody.Lift
import Effect4.Laws.Program.NativeStores

/-!
Concept: scope-lifetime-finalization, R11.
Question: scope allocation preservation serves Execution.history and Workers.Assertions.releases_step.
Reach: actual native evaluation and every command prefix, with Execution.ScopeRows initially true.
Limit: scope identities and registration keys alone establish neither custody funding nor cleanup uniqueness.
Unlock: the custody command contract can carry its actual allocation premise through Machine.Lift.
-/
set_option autoImplicit false
namespace Effect4.Program.ReleaseCustody.ScopeRows
open Effect4 Effect4.Machine Effect4.Program
open ScopeIdentity

/-- Unsafe scope close preserves identities and removes registrations before cleanup executes.
Consumer: both the native close hook and the special scoped-exit evaluator. -/
theorem close_unsafe (scope : Nat) (exit : ExitV) (masked : Bool)
    {state next : Stores} {program : Option Program} (held : Rows state)
    (step : storesCloseScopeUnsafe scope exit masked state = some (next, program)) : Rows next := by
  cases found : state.scopes.entryAt scope with
  | none =>
    simp only [storesCloseScopeUnsafe, scopeCloseSnapshot, found] at step
    cases step
  | some entry =>
    simp only [storesCloseScopeUnsafe, scopeCloseSnapshot, found, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at step
    obtain ⟨rfl, _⟩ := step
    exact Rows.of_allocated (held.allocated.closeState scope exit)
      (ScopeStore.keysBelow_closeState held.2.2)

/-- The scope rows meet the native store law: each allocation and close keeps the identities unique
and the registrations fresh. Consumer: `command`. -/
theorem law : NativeStores.Law Rows where
  frame state next held scopes _ names := by
    unfold Rows Stores.ScopeKeysFresh
    rw [scopes, names]
    exact held
  sync _ _ _ _ held step :=
    Rows.of_allocated (syncOpStep_allocated held.allocated step) (syncOpStep_keysFresh held.2.2 step)
  enter _ held := Rows.of_allocated (held.allocated.make .sequential)
    ((ScopeStore.keysBelow_make held.2.2).mono (Nat.le_succ _))
  link mode scope id _ _ _ held step := Rows.of_allocated
    (scopeLinkFiber_allocated mode scope id held.allocated step)
    (Effect4.Machine.scopeLinkFiber_keysFresh mode scope id held.2.2 step)
  drop scope key _ held := Rows.of_allocated (held.allocated.removeFinalizer scope key)
    (ScopeStore.keysBelow_removeFinalizer held.2.2)
  close scope exit masked _ _ _ held step := close_unsafe scope exit masked held step

/-- Every actual native command retains unique allocated scope identities and fresh registrations.
Consumer: Execution.history through the custody command contract. -/
theorem command (root : NativeEff) (table : RowTable) (m : NativeMachine)
    (cmd : Cmd EffName EffThunk Val Err Defect FiberId Ann)
    (rest : List (Cmd EffName EffThunk Val Err Defect FiberId Ann)) (held : Execution.ScopeRows m) :
    Execution.ScopeRows (driveStep (evaluator := evaluatorFor root table) (interpOf root table) m cmd rest).1 :=
  law.command root table m cmd rest held

end Effect4.Program.ReleaseCustody.ScopeRows
