import Effect4.Laws.Run.Outcome

/-!
Counterexample E4-HOST-CE-014.
Concept: host-session-protocol R12, boundary of the drive's host state (`Run.drive`).
Consumer: the ruling on the drive after a refused reply (decisions rows 418 (5) and 420 (5)).

`Run.driveFrom` takes the reactor's next state when it takes the reactor's answer. The session may
then refuse the answer. The refused call keeps its token, and the drive never offers it again. So
the host's state at the end counts a reply that no fiber received.
The last section holds a second fact of a refused reply (decisions row 100): a stored reply that
the application refuses keeps its slot, so no later reply enters at its key.
The lines below are finite evaluations on three programs and two reactors.
-/

set_option autoImplicit false

namespace Test.Counterexamples.DriveRefusal

open Effect4 Effect4.Machine Effect4.Program Effect4.Run

def table : RowTable := Authoring.RowDef.table [Authoring.Row.host "Host.wait" .nat .nat]

/-- One call after the other. -/
def twice : NativeEff :=
  .bind (.perform (.external 0) (.lit (.nat 2))) (.perform (.external 0) (.lit (.nat 3)))

def child : Supervision.ForkOptions :=
  { daemon := false, startImmediately := true, maskMode := .inherit }

/-- Two calls that wait at the same time, each in its own fiber. -/
def pair : NativeEff :=
  .bind (.withFiber (.fork (.perform (.external 0) (.lit (.nat 2))) child))
    (.bind (.withFiber (.fork (.perform (.external 0) (.lit (.nat 3))) child))
      (.bind (.awaitFiber (.var 0) .awaitValue) (.awaitFiber (.var 1) .awaitValue)))

/-- A host whose state counts its answers. Its first answer is a string, outside the row's answer
column. Each later answer is the request. -/
def firstBad : Run.Reactor Nat := fun _ request n =>
  some (.ofExit (.success (if n == 0 then .str "bad" else request)), n + 1)

/-- The same host with every answer in the column. -/
def echo : Run.Reactor Nat := fun _ request n => some (.ofExit (.success request), n + 1)

def built (p : NativeEff) : Option Api.Built := (Api.Built.ofProgram (.ofTable table) p).toOption

/-- The host's final state, the replies that the session applied, and the calls still waiting. -/
def counts (run : Run × Nat) : Nat × Nat × Nat :=
  (run.2, run.1.phases.countP (· == .applied), run.1.outstanding.length)

def driven (p : NativeEff) (host : Run.Reactor Nat) : Option (Nat × Nat × Nat) :=
  (built p).map fun b => counts (Run.runWith b host 0 "refusal")

-- The host counts one answer, and the session applied none. The call still waits.
#guard driven twice firstBad == some (1, 0, 1)
-- With two calls waiting, the drive passes the refused one: two answers counted, one applied.
#guard driven pair firstBad == some (2, 1, 1)

-- The refusal is the session's own, at the envelope.
#guard ((built twice).map fun b =>
  (Run.runWith b firstBad 0 "refusal").1.phases.contains (.refused .envelope)) == some true

-- Driven again with the state that it returned, the run takes no step: the call is bound, so it is
-- not fresh, and the drive offers fresh calls alone.
#guard ((built twice).map fun b =>
  let run := Run.runWith b firstBad 0 "refusal"
  let again := run.1.drive firstBad run.2
  (counts again, again.1.journal.length == run.1.journal.length)) == some ((1, 0, 1), true)

-- Control: a host whose answers all fit counts what the session applied, and no call waits.
#guard driven twice echo == some (2, 2, 0)
#guard driven pair echo == some (2, 2, 0)

/-! ## A reply that is stored, and refused when it is applied -/

section Stored
open Effect4.Api.HostSession (Key Answer)

def makers : RowTable := Authoring.RowDef.table [Authoring.Row.host "K.make" .unit NativeOp.kvTy]

/-- Two acquisitions that wait at the same time. -/
def acquisitions : NativeEff :=
  .bind (.withFiber (.fork (.perform (.external 0) (.lit .unit)) child))
    (.perform (.external 0) (.lit .unit))

def handle (n : Nat) : Answer := .ofExit (.success (.nat n))
def keys (r : Run) : List Key := r.outstanding.map fun call => ⟨call.fiber, call.token⟩
def refused (r : Run) : List Api.HostSession.Refusal :=
  r.phases.filterMap fun | .refused why => some why | _ => none

/-- Both replies are stored against one allocation count, and then both are applied. -/
def stored : Option Run := (Api.Built.ofProgram (.ofTable makers) acquisitions).toOption.map fun b =>
  let waiting := (Run.open b "stored").control Api.evaluate
  let held := (keys waiting).foldl (fun r key => r.receive key (handle 0)) waiting
  held.play ((keys waiting).reverse.map .apply)

-- Both pass at receipt. The first application allocates, so the second one is refused.
#guard stored.map refused == some [.envelope]
-- Its slot stays filled, and its call still waits.
#guard stored.map (fun r => (r.outstanding.length, r.session.pending.length)) == some (1, 1)
-- So the reply that would fit now does not enter at that key.
#guard stored.map (fun r => refused ((keys r).foldl (fun r key => r.receive key (handle 1)) r)) ==
  some [.envelope, .duplicateCall, .pendingReply]

end Stored

end Test.Counterexamples.DriveRefusal
