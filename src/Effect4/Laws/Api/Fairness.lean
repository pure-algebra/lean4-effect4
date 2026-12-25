import Effect4.Laws.Api.Fuel

/-!
# The queue of ready fibers in a public run

The two fairness laws of `src/Effect4/Laws/Machine/Scheduling.lean`, at the evaluator that a
compiled program runs on.

Placement (`AGENTS.md`, Trust): concept `reactive-scheduling`; claims `flush-fair` and
`fair-tape-drains-armed`. Reach: `flush_fair` holds at every machine, so also at the machine of a
host session between two decisions; `fairTape_unarmed` holds from the loaded machine. They state
nothing of an infinite tape, of the end of a callback, or of the host.
-/

set_option autoImplicit false

namespace Effect4.Api

open Effect4 Effect4.Machine Effect4.Machine.Scheduling Effect4.Program

/-- **One flush of a program's machine serves each queued owner.** The queue has no owner twice.
`FlushReady` holds for as many rounds as the queue is long: the command budget suffices for each
round, its owner is a fiber, and no round starts at a halted machine. Then the callback of each
queued owner is entered within these rounds, also when callbacks arm owners again.

A flush decision makes at most as many rounds as its command budget (`stepDecisionState`). So the
budget is at least the length of the queue (`bound`), and then the flush decision itself serves
each owner (`Services`). `FlushReady` does not give `bound` (`E4-LIVE-CE-003`). -/
@[semantics "reactive-scheduling"]
theorem flush_fair (p : Api.Program) (table : RowTable) (fuel : Nat) (m : Api.Machine)
    (distinct : m.armed.Nodup)
    (ready : FlushReady (evaluator := evaluatorFor p table) (interpOf p table) fuel
      m.armed.length m = true)
    (bound : m.armed.length ≤ fuel) :
    ∀ owner ∈ m.armed,
      FiredWithin (evaluator := evaluatorFor p table) (interpOf p table) fuel m.armed.length m
        owner = true ∧
      Services (evaluator := evaluatorFor p table) (interpOf p table) fuel m owner .flush = true :=
  letI := evaluatorFor p table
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
