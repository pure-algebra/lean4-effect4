import Effect4.Laws.Machine.Scheduling
import Effect4.Laws.Program.Footprint

/-!
# The evaluator of a compiled program keeps the trace and the queue

A run of a program (`Api.replay`, a host session) takes the evaluator `evaluatorFor root table`. Its
evaluation is `evaluateNative`, which adds the host calls and the entry and exit of a scoped region.
The fuel laws and the fairness laws of the command loop hold for each evaluator with one premise,
`FiberEvaluator.KeepsTrace` or `FiberEvaluator.KeepsQueue`. This module proves both premises for
`evaluatorFor`, at every program and every row table.

Placement (`AGENTS.md`, Trust): concept `reactive-scheduling`; steps of the claims
`replay-fuel-refines` and `flush-fair`. The consumers are `Api.replay_mono_fuel`
(`src/Effect4/Laws/Api/Fuel.lean`) and `Api.flush_fair` (`src/Effect4/Laws/Api/Fairness.lean`).
Reach: one evaluation, at every machine, fiber and latch. It states nothing of progress.
-/

set_option autoImplicit false

namespace Effect4.Program

open Effect4 Effect4.Machine Effect4.Machine.Scheduling

/-- **A compiled program's evaluation keeps the trace**: its exact labelled word appends events. -/
instance evaluatorFor_keepsTrace (root : NativeEff) (table : RowTable) :
    (evaluatorFor root table).KeepsTrace where
  evaluate_extends _ m f yielding :=
    let ⟨_, _, same⟩ := (Moves.evaluateNative_tracedFootprint root table m f yielding).frame
    ⟨_, same.symm⟩

/-- An event arms no fiber. -/
theorem emit_armed (m : NativeMachine)
    (events : List (RunEvent EffName EffThunk Val Err Defect FiberId Ann Ctx)) :
    (m.emit events).armed = m.armed := by
  cases events <;> rfl

/-- An exit of a scoped region arms no fiber: it changes the stores and the trace. -/
theorem exitScoped_queue (root : NativeEff) (m : NativeMachine) (f : Moves.NFiber) (yielding : Bool)
    (exit : ExitV) : QueueKeeps m (exitScoped root m f yielding exit).machine := by
  unfold exitScoped QueueKeeps
  dsimp only
  split
  · split
    · simp only [emit_armed, List.prefix_rfl]
    · split <;> simp only [emit_armed, List.prefix_rfl]
  · exact evaluate_queue

/-- **A compiled program's evaluation keeps the queue.** Its own arms are the entry and the exit of
a scoped region, and neither arms a fiber. Each other arm is the primitive evaluation. -/
instance evaluatorFor_keepsQueue (root : NativeEff) (table : RowTable) :
    (evaluatorFor root table).KeepsQueue where
  evaluate_queue _ m f yielding := by
    change QueueKeeps m (evaluateNative root m f yielding table).machine
    unfold evaluateNative
    split
    · split
      · exact queue_refl m
      · exact evaluate_queue
    · exact exitScoped_queue _ _ _ _ _
    · exact exitScoped_queue _ _ _ _ _
    · exact evaluate_queue

end Effect4.Program
