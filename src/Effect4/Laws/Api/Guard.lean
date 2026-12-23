import Effect4.Laws.Program.Guard

/-! DI-68: an outstanding host request persists through every raw decision
except its matching answer, unless its fiber is interrupted or has exited.
Reachability fixes the program, table and compile budget while allowing an arbitrary
command budget at each prefix step. -/
set_option autoImplicit false

namespace Effect4.Api
open Effect4 Effect4.Machine Effect4.Program

/-- The owner-approved interruption observation includes a recorded or deferred
interrupt and an already-published exit. -/
abbrev Interrupted (f : Guard.NFiber) : Prop := Guard.Interrupted f

variable {p : Api.Program} {table : RowTable} {cf : Nat}
    {m : Api.Machine}
  {fuel : Nat} {d : Api.Decision} {key : HostProtocol.Key} {r : NativeOp × Val}

/-- DI-68, reachable-machine amendment: all nonmatching raw decisions are
allowed. The interruption alternative is observed after the step. -/
theorem guard_persists
    (reachable : Guard.Reachable p table cf m)
    (request : Api.requestOf m key.fiber key.token = some r)
    (other : ∀ answer, d ≠ .answerAsync key.fiber key.token answer) :
    let after := Program.steppedBy p fuel table m d
    Api.requestOf after key.fiber key.token = some r ∨
      ∃ f, after.fiber? key.fiber = some f ∧ Interrupted f :=
  Guard.requestOrInterrupted_steppedBy p table fuel m d key.fiber key.token r
    (Guard.guardState_reachable p table cf m reachable) request other

end Effect4.Api
