import Effect4.Laws.Program.PrimitiveProducer
import Effect4.Laws.Program.NativeActionRows

/-!
Concept: store-typing R4 and reactive-scheduling R11.
Question: the shared primitive producer retains arbitrary stored-frame predicates outside actual action births.
Reach: existing native producer evidence and the actual action-row contract.
Limit: the caller supplies store transport and source permission for action births.
Consumer: initialized other-row flow through native crew evaluation.
-/
set_option autoImplicit false
namespace Effect4.Program.NativeFrameRows
open Effect4 Effect4.Machine Effect4.Program

/-- Pure frame dispatch retains every row field outside the returned frame and emits its actual events.
Consumer: Timeout's joined numeric native update and completed-exit view transport. -/
theorem step_frame_only (interp : Moves.NInterp) (machine : NativeMachine)
    (fiber : SourceScope.SourceFiber) (yielding : Bool) :
    ∃ events frame outcome, evaluatePrim.stepFrame interp machine fiber yielding =
      ⟨machine.emit events, {fiber with frame := frame}, yielding, outcome, [], []⟩ := by
  unfold evaluatePrim.stepFrame
  cases actual : fiber.frame.step interp.toPrimInterp with
  | mk step events =>
    cases step with
    | running frame => exact ⟨_, frame, .continue_, rfl⟩
    | finished exit => exact ⟨_, frameExitState fiber.frame, .finished exit, rfl⟩

/-- Finalizer handoff retains the same exact machine and row shape through the existing native split. -/
theorem finalizer_frame_only (interp : Moves.NInterp) (machine : NativeMachine) (fiber : SourceScope.SourceFiber)
    (yielding : Bool) (exit : ExitV) :
    ∃ events frame outcome, evaluatePrim.finalizerOr interp machine fiber yielding exit =
      ⟨machine.emit events, {fiber with frame := frame}, yielding, outcome, [], []⟩ := by
  unfold evaluatePrim.finalizerOr
  dsimp only
  split
  · split
    · exact ⟨_, _, _, rfl⟩
    · exact step_frame_only interp machine fiber yielding
  · exact step_frame_only interp machine fiber yielding

/-- The actual finalizer shape exposes the same emitted event word. -/
theorem finalizer_emit (interp : Moves.NInterp) (machine : NativeMachine) (fiber : SourceScope.SourceFiber)
    (yielding : Bool) (exit : ExitV) :
    ∃ events, (evaluatePrim.finalizerOr interp machine fiber yielding exit).machine = machine.emit events := by
  obtain ⟨events, frame, outcome, actual⟩ := finalizer_frame_only interp machine fiber yielding exit
  exact ⟨events, congrArg (fun result => result.machine) actual⟩

/-- Finalizer installation changes the returned frame, leaving the stored rows untouched. -/
theorem finalizer_rows (interp : Moves.NInterp) (machine : NativeMachine) (fiber : SourceScope.SourceFiber)
    (yielding : Bool) (exit : ExitV) :
    (evaluatePrim.finalizerOr interp machine fiber yielding exit).machine.fibers = machine.fibers := by
  obtain ⟨events, actual⟩ := finalizer_emit interp machine fiber yielding exit
  rw [actual]
  rfl

end Effect4.Program.NativeFrameRows
