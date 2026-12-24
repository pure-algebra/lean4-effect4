import Effect4.Api.Built
import Effect4.Api.HostSession
import Effect4.Program.Profile
import Effect4.Program.Stream
import Effect4.Program.Packages.SqliteBun
import Effect4.Program.Packages.KeyValueStoreMemory
import TestSupport.AcquireHandle

/-!
E4-HOST-CE-007: a host cannot return an internal handle through a declared handle type or
through `unknown`. The original live-session forgery is retained from
`docs/research/2026-09-30-host-answers-evidence/Probe.lean` at `be15b062`: a checked `nat`
program used a host-returned fiber to finish with `"wrong"`. Its table now fails admission.
The `unknown` variant below reaches a real bound call before its reply is refused.

E4-HOST-CE-015: the row's own scan reads its columns and follows no declared name. So the same row
passed admission when its answer named a declared type whose body was the handle. The reply check
still refused a handle in a value, and it let a delayed read of a cell that holds one pass. A
declaration's body is scanned now, at the declaration.

All checks here are finite execution controls, not a general host guarantee. Error values
cannot contain handles in this alphabet; the failure image laws cover that side.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Test.Counterexamples.Machine.Runtime.HostHandleForgery
open Effect4 Effect4.Machine Effect4.Program
open Effect4.Api.HostSession

def fiberRow : Row where
  name := "returnFiber"
  spelling := "Host.returnFiber"
  kind := .async
  registration := .external
  request := .unit
  answer := .fiberOf .nat .never
  error := .never
  cite := "E4-HOST-CE-007"

def fiberTable : RowTable := [fiberRow]
def opts : Supervision.ForkOptions := ⟨true, true, .interruptible⟩

/-- The original forgery: the host claims a number fiber and names the string fiber. -/
def program : Api.Program :=
  .bind (.withFiber (.fork (.succeed (.lit (.str "wrong"))) opts))
    (.bind (.perform (.external 0) (.lit .unit)) (.awaitFiber (.var 1) .joinEffect))

#guard Api.typeOf program fiberTable = some (EffTy.pure .nat)
#guard admitSig ⟨fiberTable, [], []⟩ = .error (.row 0 (.internalHandle "answer"))
#guard match admitProgram program ⟨fiberTable, [], []⟩ with
  | .error (.signature (.row 0 (.internalHandle "answer"))) => true
  | _ => false
-- The admitted opening refuses it too, before any session exists (`Api.Built.ofSketch`).
#guard match Api.Built.ofSketch ⟨fiberTable, [], []⟩ { program } with
  | .error (.signature (.row 0 (.internalHandle "answer"))) => true
  | _ => false

/-- Pin every internal constructor and the reserved spellings at table admission. -/
def internalTypes : List Ty :=
  [.fiberOf .nat .never, .refOf .nat, .deferredOf .nat .never,
   .handle "Ref.Ref<number>", .handle "Deferred.Deferred<number, number>", .scope, .context]
#guard internalTypes.all fun ty =>
  admitSig ⟨[{ fiberRow with answer := ty }], [], []⟩ = .error (.row 0 (.internalHandle "answer"))
#guard internalTypes.all fun ty =>
  admitSig ⟨[{ fiberRow with answer := .unit, error := ty }], [], []⟩ =
    .error (.row 0 (.internalHandle "error"))

/-- Each recursive value shape must expose its nested handle; each path is independent data. -/
def nestedTypes : List (Ty × Path) :=
  [(.option (.refOf .nat), ["inner"]),
   (.list (.refOf .nat), ["inner"]),
   (.causeOf (.refOf .nat), ["error"]),
   (.prod (.refOf .nat) .unit, ["left"]),
   (.prod .unit (.refOf .nat), ["right"]),
   (.union (.refOf .nat) .unit, ["left"]),
   (.union .unit (.refOf .nat), ["right"]),
   (.except (.refOf .nat) .unit, ["error"]),
   (.except .unit (.refOf .nat), ["value"]),
   (.exitOf (.refOf .nat) .never, ["value"]),
   (.exitOf .unit (.refOf .nat), ["error"]),
   (.app "Foo" [.nat, .refOf .nat], ["1"])]
#guard nestedTypes.all fun (ty, path) =>
  findInternalHandle ["answer"] ty = some (["answer"] ++ path)
#guard nestedTypes.all fun (ty, _) =>
  admitSig ⟨[{ fiberRow with answer := ty }], [], []⟩ = .error (.row 0 (.internalHandle "answer"))
-- Request types are outside this reply rule; a later row's answer is still scanned.
#guard admitSig ⟨[{ fiberRow with request := .fiberOf .nat .never, answer := .unit }], [], []⟩ = .ok ()
#guard admitSig ⟨[{ fiberRow with answer := .unit }, fiberRow], [], []⟩ =
  .error (.row 1 (.internalHandle "answer"))

/-- E4-HOST-CE-015: the same types behind a declared name. The row's scan sees the name alone. -/
def namedRow : Row := { fiberRow with answer := .app "Box" [] }
#guard findInternalHandle ["answer"] namedRow.answer = none
#guard internalTypes.all fun ty =>
  admitSig ⟨[namedRow], [], [("Box", ty)]⟩ = .error (.decl 0 .internalHandle)
#guard nestedTypes.all fun (ty, _) =>
  admitSig ⟨[namedRow], [], [("Box", ty)]⟩ = .error (.decl 0 .internalHandle)
-- A name that reaches the handle through another name is refused where the handle stands.
#guard admitSig ⟨[namedRow], [], [("Box", .list (.app "Cell" [])), ("Cell", .refOf .nat)]⟩ =
  .error (.decl 1 .internalHandle)
-- The original program under that name is refused by its signature.
#guard match admitProgram program ⟨[namedRow], [], [("Box", .fiberOf .nat .never)]⟩ with
  | .error (.signature (.decl 0 .internalHandle)) => true
  | _ => false
-- Control: the same row at a name for data is admitted.
#guard admitSig ⟨[namedRow], [], [("Box", .list .nat)]⟩ = .ok ()

/-- An unknown answer is admitted, so value admission must still reject the live handle. -/
def unknownTable : RowTable := [{ fiberRow with answer := .unknown }]
def unknownProgram : Api.Program :=
  .bind (.withFiber (.fork (.succeed (.lit (.str "wrong"))) opts))
    (.perform (.external 0) (.lit .unit))
def unknownHeader : Header := ⟨version, "unknown", "unknown-v1", unknownTable⟩
def unknownCall : Call := ⟨version, "unknown", unknownTable, 0, Api.root, .external 0, .unit⟩
def forged : Reply :=
  ⟨version, "unknown", 0, ⟨Api.root, 0⟩, .ofExit (.success (Value.fiber 1))⟩
def honest : Reply := { forged with completion := .ofExit (.success (.nat 7)) }

def unknownParked : Option (Session unknownProgram unknownTable) :=
  match admitProgram unknownProgram ⟨unknownTable, [], []⟩ with
  | .error _ => none
  | .ok admitted =>
    let initial : Session unknownProgram unknownTable :=
      { admitted, header := unknownHeader, machine := Api.load unknownProgram 1000 }
    some (advance initial 1000 Api.evaluate).session

def unknownBound : Option (Session unknownProgram unknownTable) :=
  unknownParked.map fun parked => (bindCall parked unknownCall 0).session

#guard (admitProgram unknownProgram ⟨unknownTable, [], []⟩).toOption.isSome
#guard unknownParked.isSome
#guard unknownParked.any fun parked =>
  (bindCall parked unknownCall 0).phase = .bound
#guard unknownBound.any fun bound =>
  ((bound.machine.fiber? ⟨1⟩).bind (·.exit)) = some (.success (.str "wrong"))
#guard Val.hasTy (Value.fiber 1) .unknown
#guard unknownBound.any fun bound => preflight bound forged = .error .envelope
#guard unknownBound.any fun bound => (submit bound forged).phase = .refused .envelope
#guard unknownBound.any fun bound =>
  let refused := (submit bound forged).session
  refused.machine.state = bound.machine.state ∧
  refused.pending = bound.pending ∧ refused.applied = bound.applied ∧
  refused.consumed = bound.consumed ∧
  requestOf refused.machine Api.root 0 = some (.external 0, .unit)
-- A frame at a kind byte that no handle has is dead on the executable side too, as `KindLive` reads
-- it (`E4-TYPED-CE-040`). At the type `unknown` the reply is refused already by the handle scan.
#guard unknownBound.any fun bound => !mintedIn bound.machine (Store.Val.handle 255 7)
#guard unknownBound.any fun bound =>
  preflight bound { forged with completion := .ofExit (.success (Store.Val.handle 255 7)) } =
    .error .envelope
-- The same live call accepts an ordinary value and finishes with it.
#guard unknownBound.any fun bound => (submit bound honest).phase = .preflight
#guard unknownBound.any fun bound =>
  let finished := (applyReply (submit bound honest).session honest.key 1000).session
  (finished.machine.fiber? Api.root).bind (·.exit) = some (.success (.nat 7)) ∧
    finished.applied = 1

/-- The fifteen real package/profile rows retain their existing reply profile. -/
def inTreeRows : RowTable :=
  Packages.sqliteBun ++ Packages.keyValueStoreMemory ++ Stream.table "Stream.Probe" .nat .never ++
    [Profile.Scalar.waitRow, Profile.Resource.acquireRow, Profile.Resource.useRow,
     Profile.Resource.releaseRow]
#guard inTreeRows.length = 15
#guard inTreeRows.all fun row =>
  (findInternalHandle [] row.answer).isNone && (findInternalHandle [] row.error).isNone

/-- A fresh external allocation still passes the certified session and records the handle. -/
def allocationTable : RowTable := Test.Api.AcquireHandleContract.table
def allocationProgram : Api.Program := .perform (.external 0) (.lit .unit)
def allocationHeader : Header := ⟨version, "allocation", "allocation-v1", allocationTable⟩
def allocationCall : Call :=
  ⟨version, "allocation", allocationTable, 0, Api.root, .external 0, .unit⟩
def allocationReply : Reply :=
  ⟨version, "allocation", 0, ⟨Api.root, 0⟩, .ofExit (.success (.nat 0))⟩

def allocationBound : Option (Session allocationProgram allocationTable) :=
  match admitProgram allocationProgram ⟨allocationTable, [], []⟩ with
  | .error _ => none
  | .ok admitted =>
    let initial : Session allocationProgram allocationTable :=
      { admitted, header := allocationHeader, machine := Api.load allocationProgram 1000 }
    some (bindCall (advance initial 1000 Api.evaluate).session allocationCall 0).session

#guard allocationBound.isSome
#guard allocationBound.any fun bound =>
  bound.machine.state.externals.allocated = [] ∧ (submit bound allocationReply).phase = .preflight
#guard allocationBound.any fun bound =>
  let finished := (applyReply (submit bound allocationReply).session allocationReply.key 1000).session
  finished.machine.state.externals.allocated = [Test.Api.AcquireHandleContract.resource] ∧
    (finished.machine.fiber? Api.root).bind (·.exit) = some (.success (Value.external 0)) ∧
    finished.applied = 1

end Test.Counterexamples.Machine.Runtime.HostHandleForgery
