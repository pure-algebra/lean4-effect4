import Effect4.Run

/-!
Counterexample E4-HOST-CE-016.
Concept: host-session-protocol R6, a delayed cell read (`Completion.ofRefGet`) as a host answer.
Consumer: the refusal `Refusal.delayedRead` (`src/Effect4/Program/Admit.lean`) and its law
`admitted_exit` (`src/Effect4/Laws/Program/Admit.lean`); `docs/core/host-boundary.md` §5.

Admission checked a delayed read by what the cell held when the reply was checked. The fiber read
the cell when it ran again. A sibling fiber that wrote the cell in between changed the answer. Its
program is well typed, because the cell's own type is wider than the row's answer. So a program
checked at `number` finished with a string, and the session accepted every reply. The session
refuses each delayed read now. The unchecked machine shows the run that the refusal excludes.
No type here is a handle or a name. The lines below are finite evaluations.
-/

set_option autoImplicit false

namespace Test.Counterexamples.DelayedRead

open Effect4 Effect4.Machine Effect4.Program Effect4.Api.HostSession

def table : RowTable := Authoring.RowDef.table
  [Authoring.Row.host "Host.input" .unit (.union .nat .string),
   Authoring.Row.host "Host.wait" .unit .nat]

def late : Supervision.ForkOptions :=
  { daemon := false, startImmediately := false, maskMode := .inherit }

/-- `x <- input; c <- Ref.make(x); fork(Ref.set(c, "S")); n <- wait; last`. -/
def body (last : NativeEff) : NativeEff :=
  .bind (.perform (.external 0) (.lit .unit))
   (.bind (.perform .refMake (.var 0))
    (.bind (.withFiber (.fork
        (.perform .refSet (.app "pair" (.cons (.var 1) (.cons (.lit (.str "S")) .nil)))) late))
     (.bind (.perform (.external 1) (.lit .unit)) last)))

def answered : NativeEff := body (.succeed (.var 3))
def added : NativeEff := body (.succeed (.app "add" (.cons (.var 3) (.cons (.lit (.nat 1)) .nil))))

#guard Api.typeOf answered table = some (EffTy.pure .nat)
#guard Api.typeOf added table = some (EffTy.pure .nat)

def number (n : Nat) : Answer := .ofExit (.success (.nat n))
def input : Key := ⟨Api.root, 0⟩
def wait : Key := ⟨Api.root, 1⟩

/-- The run at the second call: `input` answered 7, so the cell holds 7. -/
def atWait (p : NativeEff) : Option Run :=
  (Api.Built.ofProgram (.ofTable table) p).toOption.map fun b =>
    ((Run.open b "delayed").control Api.evaluate).answer input (number 7)

/-- The host answers `wait`, and the fiber gives way to the writer before it reads the answer. -/
def raced (p : NativeEff) (answer : Answer) : Option Run :=
  (atWait p).map fun r =>
    ((r.control (.yieldVerdict Api.root true)).answer wait answer).control Api.flush

def exitOf (r : Option Run) : Option ExitV := r.bind (·.exit)
def refusals (r : Option Run) : List Api.HostSession.Refusal :=
  (r.map (·.phases)).getD [] |>.filterMap fun | .refused why => some why | _ => none

/-- The same decisions as a tape. -/
def tape (answer : Answer) : List Api.Decision :=
  [Api.evaluate, .answerAsync Api.root 0 (number 7), .yieldVerdict Api.root true,
    .answerAsync Api.root 1 answer, Api.flush]

-- Red control: the unchecked machine takes the read. The program is typed `number`, and it finishes
-- with a string. Where a term reads the answer, the run dies with a defect that no typed program
-- has.
#guard (Api.replay answered 1000 (tape (.ofRefGet ⟨0⟩)) table).exit = some (.success (.str "S"))
#guard (Api.replay added 1000 (tape (.ofRefGet ⟨0⟩)) table).exit.any fun ex =>
  match ex with
  | .failure c => c.reasons.any reservedDie
  | .success _ => false

-- The checked replay refuses the read, and names the call and the cell.
#guard match Api.replayChecked answered 1000 (tape (.ofRefGet ⟨0⟩)) table with
  | .inr (.decision _ _ why _) => why = .delayedRead Api.root 1 ⟨0⟩
  | _ => false

/-- The host offers the read to the session while the cell fits the row, and then the writer
runs. -/
def offered : Option Run := (atWait answered).map fun r =>
  (r.receive wait (.ofRefGet ⟨0⟩)).control Api.flush

-- The session refuses it, before the write and after it. The call waits.
#guard refusals offered = [.envelope]
#guard exitOf offered = none
#guard refusals ((atWait answered).map fun r =>
  (r.control Api.flush).receive wait (.ofRefGet ⟨0⟩)) = [.envelope]
-- The refused read fills no slot, so a value answers the same bound call, by its number 1.
-- `Run.answer` binds the call again, so it does not answer a bound one (the second guard).
#guard exitOf (offered.map fun r => (r.play [.submit ⟨version, "delayed", 1, wait, number 7⟩,
  .apply wait]).control Api.flush) = some (.success (.nat 7))
#guard refusals (offered.map fun r => r.answer wait (number 7)) =
  [.envelope, .duplicateCall, .callOrder, .noCall]
-- Control: the race with the number as a value.
#guard exitOf (raced added (number 7)) = some (.success (.nat 8))

end Test.Counterexamples.DelayedRead
