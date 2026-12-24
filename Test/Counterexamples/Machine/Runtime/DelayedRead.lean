import Effect4.Run

/-!
Counterexample E4-HOST-CE-016.
Concept: host-session-protocol R6, the admission of a delayed cell read (`Completion.ofRefGet`).
Consumer: the ruling on a delayed read as a host answer (`docs/core/host-boundary.md` §4.4, §4.7).

`admitAnswer` checks a delayed read by what the cell holds when the reply is checked. The fiber
reads the cell when it runs again. A sibling fiber that writes the cell in between changes the
answer. Its program is well typed, because the cell's own type is wider than the row's answer.
So a program checked at `number` finishes with a string. The session accepts every reply.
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

-- The program is typed `number`. It finishes with a string, and no row is refused.
#guard exitOf (raced answered (.ofRefGet ⟨0⟩)) = some (.success (.str "S"))
#guard refusals (raced answered (.ofRefGet ⟨0⟩)) = []
-- Where a term reads the answer, the run dies with the defect that no typed program has.
#guard (exitOf (raced added (.ofRefGet ⟨0⟩))).any fun ex =>
  match ex with
  | .failure c => c.reasons.any reservedDie
  | .success _ => false

-- Control: the same tape with the number as a value.
#guard exitOf (raced added (number 7)) = some (.success (.nat 8))
-- Control: the delayed read with no write in between.
#guard exitOf ((atWait answered).map fun r =>
  (r.answer wait (.ofRefGet ⟨0⟩)).control Api.flush) = some (.success (.nat 7))

/-- The read is received while it fits. The writer runs, and then the read is applied. -/
def held : Option Run := (atWait answered).map fun r =>
  ((r.receive wait (.ofRefGet ⟨0⟩)).control Api.flush).play [.apply wait]

-- The application is refused, and the slot stays filled. So no other reply enters at that key.
#guard refusals held = [.envelope]
#guard refusals (held.map fun r => r.receive wait (number 7)) = [.envelope, .duplicateCall, .pendingReply]

end Test.Counterexamples.DelayedRead
