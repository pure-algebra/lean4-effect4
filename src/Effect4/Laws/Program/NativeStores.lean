import Effect4.Laws.Machine.StatePreservation
import Effect4.Laws.Program.Guard.Core

/-!
# A store predicate along a native run

Concept: reactive-scheduling, R9 (invariants of every reached machine).
Question: what does a predicate on the stores owe, so that every reachable native machine holds it?
Answer: one premise per operation that writes scopes, memo maps or the name supply (`Law`). The
other hooks write columns that the predicate does not read (`Law.frame`).
Reach: every program, row table, raw decision and fuel, at the native evaluator.
Consumers: the scope rows of `ReleaseCustody.Execution` (`ScopeRows`), and the memo maps' identities
(`Guard.reachable_memoIdsOk`).
Limit: a predicate on the stores alone. It states no fiber invariant and no progress.
-/

set_option autoImplicit false

namespace Effect4.Program.NativeStores

open Effect4 Effect4.Machine Effect4.Program

/-- What a store predicate owes the native machine. -/
structure Law (P : Stores → Prop) : Prop where
  /-- The predicate reads the scopes, the memo maps and the name supply alone. -/
  frame : ∀ state next, P state → next.scopes = state.scopes → next.memo = state.memo →
    next.nextName = state.nextName → P next
  sync : ∀ operation state next value, P state →
    syncOpStep operation state = some (next, value) → P next
  /-- A scoped region allocates one empty scope at the supply. -/
  enter : ∀ state, P state → P { state with
    scopes := state.scopes.make state.nextName .sequential, nextName := state.nextName + 1 }
  link : ∀ mode scope id state next key, P state →
    stores.scopeLinkFiber mode scope id state = some (next, key) → P next
  drop : ∀ scope key state, P state →
    P { state with scopes := state.scopes.removeFinalizer scope key }
  close : ∀ scope exit masked state next program, P state →
    storesCloseScopeUnsafe scope exit masked state = some (next, program) → P next

variable {P : Stores → Prop} (law : Law P) (root : NativeEff) (table : RowTable)
include law

/-- The native interpreter's store hooks keep the predicate. -/
theorem Law.hooks (completed : List (FiberId × ExitV)) :
    StatePreservation.Hooks (interpAt root completed table) P where
  sync name state next value held step := by
    cases name with
    | op operation => exact law.sync operation state next value held step
    | store stored =>
      cases stored with
      | op operation => exact law.sync operation state next value held step
      | _ => cases step
    | _ => cases step
  async name id token state held := by
    cases name with
    | store stored => cases stored <;> exact law.frame state _ held rfl rfl rfl
    | _ => exact law.frame state _ held rfl rfl rfl
  link := law.link
  close scope exit masked id state next code held step := by
    change (storesCloseScope scope exit masked state).map (fun r => (r.1, r.2.map embed)) =
      some (next, code) at step
    obtain ⟨⟨changed, program⟩, closed, same⟩ := Option.map_eq_some_iff.mp step
    cases same
    obtain ⟨returned, unsafeStep⟩ := storesCloseScope_unsafe closed
    exact law.close scope exit masked state changed _ held unsafeStep
  drop scope key state next held step := by
    change (match state.scopes.entryAt scope with
      | none => none
      | some _ => some { state with scopes := state.scopes.removeFinalizer scope key }) =
        some next at step
    split at step
    · cases step
    · cases step
      exact law.drop scope key state held
  due state held := law.frame state _ held rfl rfl rfl
  wake list phase state held := by
    change P (Stores.wakeList list phase state)
    unfold Stores.wakeList
    split <;> exact law.frame state _ held rfl rfl rfl

/-- The base interpreter has the hooks of an evaluation's interpreter. -/
theorem Law.hooks_of : StatePreservation.Hooks (interpOf root table) P := by
  have hooks := law.hooks root table []
  exact ⟨hooks.sync, hooks.async, hooks.link, hooks.close, hooks.drop, hooks.due, hooks.wake⟩

/-- A scoped exit writes the closed scope before it returns the cleanup. -/
theorem Law.exitScoped (m : NativeMachine) (f : Guard.NFiber) (yielding : Bool) (exit : ExitV)
    (held : P m.state) : P (exitScoped root m f yielding exit).machine.state := by
  unfold Program.exitScoped
  dsimp only
  split
  · split
    · exact held
    · rename_i state program closed
      have kept := law.close _ _ _ _ _ _ held closed
      cases program <;> exact kept
  · exact StatePreservation.primitive _ P (law.hooks root [] m.completedExits) m f yielding held

/-- **Every native evaluation keeps the predicate.** -/
theorem Law.evaluate (m : NativeMachine) (f : Guard.NFiber) (yielding : Bool) (held : P m.state) :
    P (evaluateNative root m f yielding table).machine.state := by
  unfold evaluateNative
  split
  · split
    · exact law.enter m.state held
    · exact StatePreservation.primitive _ P (law.hooks root table m.completedExits) m f yielding held
  · exact law.exitScoped root m f yielding _ held
  · exact law.exitScoped root m f yielding _ held
  · exact StatePreservation.primitive _ P (law.hooks root table m.completedExits) m f yielding held

/-- **Every native command keeps the predicate.** -/
theorem Law.command (m : NativeMachine) (command : Guard.NCmd) (rest : List Guard.NCmd)
    (held : P m.state) :
    P (driveStep (evaluator := evaluatorFor root table) (interpOf root table) m command rest).1.state :=
  StatePreservation.command (evaluator := evaluatorFor root table) _ P (law.hooks_of root table)
    (law.evaluate root table) m command rest held

/-- The edits of a decision outside the command loop keep the predicate. -/
theorem Law.edits : letI := evaluatorFor root table
    Lift.MachineEdits (interpOf root table) (fun m : NativeMachine => P m.state) := by
  letI := evaluatorFor root table
  refine {
    drain := fun _ _ _ held _ => held
    ran := fun _ _ _ held => held
    yield := fun m id _ held => (StatePreservation.modify_state m id _).symm ▸ held
    interrupt := ?_
    middleware := fun _ held => held
    clock := fun m _ held _ => law.frame m.state _ held rfl rfl rfl
    owed := fun m owed held => (StatePreservation.drain_state m [owed]).symm ▸ held
    prepare := ?_ }
  · intro m who extra target f held _
    unfold Lift.interruptEdit
    dsimp only
    split <;> exact held
  · intro m id token answer held
    change P (prepareAsyncAnswer (interpOf root table) m id token answer).1
    unfold prepareAsyncAnswer
    split
    · exact held
    · change P (prepareExternalAnswer table _ answer m.state).1
      unfold prepareExternalAnswer
      dsimp only
      repeat' split
      all_goals exact law.frame m.state _ held rfl rfl rfl

/-- **Every reachable native machine holds the predicate**, when the empty stores do. Reachability
ranges over raw decisions and every fuel: no answer admission is asked. -/
theorem Law.reachable (empty : P Stores.empty) (compileFuel : Nat) (m : NativeMachine)
    (reached : Guard.Reachable root table compileFuel m) : P m.state := by
  letI := evaluatorFor root table
  exact Guard.reachable_lift_pure root table compileFuel (fun m => P m.state) empty
    (fun m fuel decision held => Lift.machineFact_stepDecision (interpOf root table)
      (fun m => P m.state) (fun m command rest _ held => law.command root table m command rest held)
      (law.edits root table) fuel m decision held) m reached

end Effect4.Program.NativeStores
