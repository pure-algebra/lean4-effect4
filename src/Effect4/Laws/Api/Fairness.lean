import Effect4.Laws.Api.Fuel
import Effect4.Laws.Program.Guard.ReadyQueue

/-!
# The queue of dispatchers in a public run

A machine queues a fiber when a task is posted on its dispatcher (`RunMachine.armed`). Such a fiber
is an armed owner. It need not be ready, and it can have exited. A turn of the owner runs the tasks
posted on its dispatcher, such as the start of a child.

The two fairness laws of `src/Effect4/Laws/Machine/Scheduling.lean`, at the evaluator that a
compiled program runs on.

Placement (`AGENTS.md`, Trust): concept `reactive-scheduling`; claims `flush-fair` and
`fair-tape-drains-armed`. Reach: `flush_fair` holds at every machine that decisions reach from the
loaded program (`Guard.Reachable`). Such are the machine of a public run (`replay_reachable`), and
the machine of a host session between two decisions (`Run.HistoryOf.reachable`). `fairTape_unarmed`
holds from the loaded machine. They state nothing of an infinite tape, of the end of a callback, or
of the host.
-/

set_option autoImplicit false

namespace Effect4.Api

open Effect4 Effect4.Machine Effect4.Machine.Scheduling Effect4.Program

/-- A public run stops at a reached machine. -/
theorem replay_reachable (p : Api.Program) (fuel : Nat) (tape : List Api.Decision)
    (table : RowTable) (cf : Nat) :
    Guard.Reachable p table cf (Api.replay p fuel tape table cf).machine := by
  letI := evaluatorFor p table
  rw [replay_machine]
  obtain ⟨_, _, reached⟩ := Lift.replayEval_lift Lift.unitOrder
    (fun _ m => Guard.Reachable p table cf m) (fun _ _ _ => True) (interpOf p table) fuel
    (fun _ _ d _ held _ => ⟨(), trivial, Guard.reachable_step held fuel d⟩) tape () (Api.load p cf)
    (Guard.reachable_load p table cf) (Lift.admittedReplay_true _ _ fuel tape _)
  exact reached

/-- **One flush of a program's machine serves each queued owner.** The machine is one that decisions
reach from the loaded program. So its queue has no owner twice, and each owner is a fiber
(`Guard.readyOk_reachable`). `FlushRuns` holds for as many rounds as the queue is long: the command
budget suffices for each round, and no round starts at a halted machine. Then the callback of each
queued owner is entered within these rounds, also when callbacks arm owners again.

A flush decision makes at most as many rounds as its command budget (`stepDecisionState`). So the
budget is at least the length of the queue (`bound`), and then the flush decision itself serves
each owner (`Services`). `FlushRuns` does not give `bound` (`E4-LIVE-CE-003`). -/
@[semantics "reactive-scheduling"]
theorem flush_fair (p : Api.Program) (table : RowTable) (cf fuel : Nat) (m : Api.Machine)
    (reached : Guard.Reachable p table cf m)
    (runs : FlushRuns (evaluator := evaluatorFor p table) (interpOf p table) fuel
      m.armed.length m = true)
    (bound : m.armed.length ≤ fuel) :
    ∀ owner ∈ m.armed,
      FiredWithin (evaluator := evaluatorFor p table) (interpOf p table) fuel m.armed.length m
        owner = true ∧
      Services (evaluator := evaluatorFor p table) (interpOf p table) fuel m owner .flush = true :=
  letI := evaluatorFor p table
  have distinct := (Guard.readyOk_reachable p table cf m reached).once
  have ready := flushReady_of_runs (interpOf p table) fuel (Guard.Reachable p table cf)
    (fun m held _ queued => (Guard.readyOk_reachable p table cf m held).found queued)
    (fun _ owner held => Guard.reachable_step held fuel (.fire owner)) _ m reached runs
  fun owner queued =>
    ⟨Scheduling.flush_fair (interpOf p table) fuel _ m distinct ready (Nat.le_refl _) owner queued,
      Scheduling.flush_fair (interpOf p table) fuel fuel m distinct ready bound owner queued⟩

/-- **A fair tape leaves no owner armed at the end of a public run.** The command budget did not run
out, and the run is not halted. -/
@[semantics "reactive-scheduling"]
theorem fairTape_unarmed (p : Api.Program) (tape : List Api.Decision) (table : RowTable)
    (fuel cf : Nat)
    (fair : FairTape (evaluator := evaluatorFor p table) (interpOf p table) fuel
      (Api.load p cf) tape)
    (enough : .commandFuel ∉ (Api.replay p fuel tape table cf).reasons)
    (live : ∀ why, (Api.replay p fuel tape table cf).outcome ≠ .stuck why) :
    (Api.replay p fuel tape table cf).machine.armed = [] := by
  letI := evaluatorFor p table
  have ran := replay_suffices p fuel tape table cf enough
  rw [replay_machine]
  refine Scheduling.fairTape_unarmed (interpOf p table) fuel (Api.load p cf) tape fair ran
    (replay_live (interpOf p table) fuel tape (Api.load p cf) ran fun why held same => ?_)
  apply live why
  unfold Api.replay
  rw [same]

end Effect4.Api
