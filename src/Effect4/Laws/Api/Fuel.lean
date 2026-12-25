import Effect4.Laws.Api.Frontier
import Effect4.Laws.Program.EvaluatorKeeps

/-!
# The command budget of a public run

`Api.replay` spends a command budget on each decision. This module says what a larger command
budget can change in its public result. It is the public form of `Machine.replay_obs_mono`, at the
evaluator that a compiled program runs on.

Placement (`AGENTS.md`, Trust): concept `reactive-scheduling`, claim `replay-fuel-refines`, role
monotonicity (DI-68). Reach: every program, row table, tape and compile budget, from the loaded
machine. The compile budget is the same in both runs: `Api.run` and `Api.replay` take it equal to
the command budget when a caller names none. It does not show that a larger budget finishes a run.
Consumer: the claim, and the batteries `Test/Api/RunLaws.lean`.
-/

set_option autoImplicit false

namespace Effect4.Api

open Effect4 Effect4.Machine Effect4.Program

/-- Only an unfinished run names the command budget. So a finished run and a halted run meet the
premise of `replay_mono_fuel`'s first clause. -/
theorem replay_commandFuel (p : Api.Program) (f : Nat) (tape : List Api.Decision)
    (table : RowTable) (cf : Nat)
    (spent : .commandFuel ∈ (Api.replay p f tape table cf).reasons) :
    (Api.replay p f tape table cf).outcome = .frontier := by
  unfold Api.replay at spent ⊢
  split at spent
  · cases spent
  · rfl
  · cases spent

/-- A public run's machine is the machine of its replay. -/
theorem replay_machine (p : Api.Program) (f : Nat) (tape : List Api.Decision) (table : RowTable)
    (cf : Nat) :
    (Api.replay p f tape table cf).machine =
      (replayEval (evaluator := evaluatorFor p table) (interpOf p table) f tape
        (Api.load p cf)).machine := by
  unfold Api.replay
  split <;> next same => rw [same]; rfl

/-- A public run that does not name the command budget had fuel for each decision. -/
theorem replay_suffices (p : Api.Program) (f : Nat) (tape : List Api.Decision) (table : RowTable)
    (cf : Nat) (enough : .commandFuel ∉ (Api.replay p f tape table cf).reasons) :
    Suffices (evaluator := evaluatorFor p table) (interpOf p table) f tape (Api.load p cf) = true :=
  letI := evaluatorFor p table
  Suffices_of_not_fuel (interpOf p table) f tape (Api.load p cf) fun held same => enough (by
    unfold Api.replay
    rw [same]
    exact (commandFuel_iff .fuel held).mpr rfl)

/-- **A larger command budget refines a public run.** Fix the program, the row table, the tape and
the compile budget. Where the smaller command budget did not run out, the larger one gives the same
whole result. That is the outcome, the machine with its trace and stores, and the reasons. Where it
ran out, the larger one only extends the trace. The exits, the stores and the reasons can change. -/
@[semantics "reactive-scheduling"]
theorem replay_mono_fuel (p : Api.Program) (tape : List Api.Decision) (table : RowTable) (cf : Nat)
    {f f' : Nat} (le : f ≤ f') :
    (.commandFuel ∉ (Api.replay p f tape table cf).reasons →
      Api.replay p f' tape table cf = Api.replay p f tape table cf) ∧
    (Api.replay p f tape table cf).trace <+: (Api.replay p f' tape table cf).trace := by
  letI := evaluatorFor p table
  constructor
  · intro enough
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    unfold Api.replay
    rw [replay_stable (interpOf p table) f tape (Api.load p cf)
      (replay_suffices p f tape table cf enough) k]
  · unfold Inspection.trace
    rw [replay_machine, replay_machine]
    exact (replay_obs_mono (interpOf p table) le tape (Api.load p cf)).machine_extends

end Effect4.Api
