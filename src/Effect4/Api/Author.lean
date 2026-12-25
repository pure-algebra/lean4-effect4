import Effect4.Api.Built
import Effect4.Program.Authoring.Services
import Effect4.Program.Authoring.ApplicationService
import Effect4.Store.Carrier.Utf8

/-!
# Api.Author — one call from what an author wrote to what a run needs

A program is written as a `Module` (`Program/Authoring.lean`): the host rows it declares, the
services it declares, the shared layers declared once by name, and the main program. `build`
takes that one value to the one value a run needs (`Api.Built`): the table assembled from the
declarations in order, the first-order tree, the admission certificate, and the spelling each
row was declared under.

Everything the build can refuse already has a located refusal, and `BuildRefusal` is their
sum: the scope reader's (a name with no binder, a row or a layer nobody declared, a name only
the surface may write), the checker's (DI-86, the deepest node whose own rule refuses), and
admission's (the table's signature, formation, the reserved integer type). The type refusal is
the located one: `admitProgram` answers `illTyped` with the program's located refusal
(`programRefusal`, which is `Api.explain`'s), and the build reports it as the checker's. The
build admits at the application of the module's rows and named types (`Built.app`); a module's
services join the signature in the Σ_app slice's step 3.

An application (`Program/Authoring/Application.lean`) is built the same way: `Application.build`
elaborates its service module, named for the application, and hands it to `build`. Its refusal
names the entry when the service block refuses one before the build (`ApplicationRefusal`).

The table is the module's own. That is the point of declaring rows: an external position is
a position in whichever table is supplied beside the program (DI-22), and a module that
declares its rows is checked against the table it was written against.
-/

namespace Effect4.Api

open Effect4.Program Effect4.Program.Authoring

/-- Why a module could not be built: the three located refusals that already exist. -/
inductive BuildRefusal
  /-- The scope reader refused, at the path where it did. -/
  | scope (refusal : Effect4.Program.Authoring.Refusal)
  /-- The checker refused, at the deepest node whose own rule refuses (DI-86). -/
  | typing (refusal : Effect4.Program.TypeRefusal)
  /-- Admission refused: the table's signature (a name, a registration, a column, a template, a
  required key with no carrier), formation, or the reserved integer type. -/
  | admission (refusal : Effect4.Program.AdmitRefusal)
  /-- A service's declared carrier is not the one the signature types its key at, so the
  declaration and the checker disagree about what `Effect.service(key)` answers. -/
  | serviceCarrier (key : Effect4.ServiceKey) (declared : Ty) (signature : Option Ty)
deriving DecidableEq

namespace Author.Internal

/-- Check elaborated syntax at its application. Initial authoring and rebuilding share this
final admission step. Row spellings are derived from the application. -/
def finishBuild (program : Program) (app : SigApp) : Except BuildRefusal Built :=
  match admitProgram program app with
  | .ok admitted =>
    .ok { app, program, admitted }
  | .error (.illTyped refusal) => .error (.typing refusal)
  | .error why => .error (.admission why)

end Author.Internal

namespace Author

/-- The first service whose declared carrier is not the one the native signature types its
key at. Decidable, and the same comparison `ServiceDef.Agrees` makes at a declaration site. -/
def disagreeingService (m : Module NativeOp) (table : RowTable) : Option BuildRefusal :=
  m.services.findSome? fun s =>
    let signature := (nativeSignature table).serviceTy s.key
    if signature == some s.carrier then none
    else some (.serviceCarrier s.key s.carrier signature)

/-- Elaborate, assemble the table in declaration order, type and admit: one call, one value.
The rows are the module's own declarations followed by each service's operations, in order,
and their positions are what `Row.call` resolved against. -/
def build (m : Module NativeOp) : Except BuildRefusal Built :=
  match Authoring.elaborateModule m with
  | .error refusal => .error (.scope refusal)
  | .ok program =>
    let table := m.table
    match disagreeingService m table with
    | some refusal => .error refusal
    | none => Internal.finishBuild program { rows := table, types := m.types }

/-- A program with no declarations of its own: the module whose only field is its main. -/
def program (src : Src NativeOp) : Except BuildRefusal Built := build { main := src }

end Author

/-- Why an application could not be built: the build's located refusal, and the entry whose open
program it is located in when the service block refuses that entry before the build. -/
structure ApplicationRefusal where
  entry : Option String
  why : BuildRefusal
deriving DecidableEq

namespace Built

/-- Check an edited candidate against the existing host table, retaining declared row names.
The complete admission procedure supplies a new certificate and type; a typing refusal has
its existing location. This does not require or imply the old type or behavior, and does not
relocate variables or layer references. Structural editing failures remain the caller's
separate `Option` result before this operation is called. -/
def rebuild (b : Built) (candidate : Program) : Except BuildRefusal Built :=
  Author.Internal.finishBuild candidate b.app

end Built

end Effect4.Api

namespace Effect4.Program.Authoring.Application

/-- A name with its first letter in upper case, when that letter is `a` to `z`: the name's bytes
with 32 taken from the first. It is `String.capitalize` within `[propext, Quot.sound]`. -/
def capitalizeAscii (name : String) : String :=
  match Data.Ascii.bytesOf name with
  | first :: rest =>
    if 97 ≤ first && first ≤ 122 then (Store.decodeString ((first - 32) :: rest)).getD name else name
  | [] => name

/-- **An application's service**: its name with a capital first letter, then `App` (`todo` gives
`TodoApp`). The printed module exports the service under that name. -/
def serviceName (app : Application NativeOp) : String := capitalizeAscii app.name ++ "App"

/-- **An application, built**: its service module (`serviceModule`), elaborated, typed and admitted
by `Api.Author.build`; or the refusal, located. -/
def build (app : Application NativeOp) : Except Api.ApplicationRefusal Api.Built :=
  match app.serviceModule app.serviceName with
  | .error (.scope e r) => .error ⟨some e, .scope r⟩
  | .error (.typing e r) => .error ⟨some e, .typing r⟩
  | .ok m => (Api.Author.build m).mapError (⟨none, ·⟩)

end Effect4.Program.Authoring.Application
