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
`evaluateNative_arms` also serves the queue's invariant, `Guard.readyOk_reachable`
(`src/Effect4/Laws/Program/Guard/ReadyQueue.lean`).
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

/-- An exit of a scoped region arms no fiber: it changes the stores and the trace. -/
theorem exitScoped_arms (root : NativeEff) (m : NativeMachine) (f : Moves.NFiber) (yielding : Bool)
    (exit : ExitV) : ArmsOwn f.id m (exitScoped root m f yielding exit).machine := by
  unfold exitScoped
  dsimp only
  split
  · refine .inl ?_
    split
    · simp only [emit_armed]
    · split <;> simp only [emit_armed]
  · exact evaluate_arms

/-- **A compiled program's evaluation arms at most the evaluated fiber.** Its own arms are the entry
and the exit of a scoped region, and neither arms a fiber. Each other arm is the primitive
evaluation. -/
theorem evaluateNative_arms (root : NativeEff) (table : RowTable) (m : NativeMachine)
    (f : Moves.NFiber) (yielding : Bool) :
    ArmsOwn f.id m (evaluateNative root m f yielding table).machine := by
  unfold evaluateNative
  split
  · split
    · exact .inl rfl
    · exact evaluate_arms
  · exact exitScoped_arms _ _ _ _ _
  · exact exitScoped_arms _ _ _ _ _
  · exact evaluate_arms

/-- A compiled program's evaluation keeps the queue. -/
instance evaluatorFor_keepsQueue (root : NativeEff) (table : RowTable) :
    (evaluatorFor root table).KeepsQueue :=
  ⟨fun _ m f yielding => (evaluateNative_arms root table m f yielding).keeps⟩

end Effect4.Program
