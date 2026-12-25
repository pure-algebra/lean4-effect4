module

public import Effect4.Machine.Key
public import Effect4.Machine.Supervision
public import Effect4.Program.Ty
public import Effect4.Program.Decision
public import Effect4.Machine.Term

/-!
# Syntax.Eff — the Effect TS program AST (lane A1 of the AST relation)

Plan: `docs/research/2026-09-04-ast-relation-plan.md` §2. `Eff` is the syntax of the
Effect TS programs this tree prints and reads, sitting between the portable layer and the
frame machine:

```
 Effect TS text  ⇄  Eff  →  Prim + PrimInterp  →  Deep machine
   print/parse        compile                     drive / run
```

Every constructor names the rc.112 primitive it compiles to and the public combinator it
prints as (`arms` below, one row per constructor, with the `internal/effect.ts` line). The
AST is first-order throughout: values are `Term`s over positional variables (decision D1:
the flows' convention, every node passes its whole scope forward and an answer is appended),
programs carried by fiber actions are `Eff` subterms, and there is no Lean function anywhere
inside it. `DecidableEq` is derived for every type here; the separation-4 gate
(`docs/research/FRAMES-DAG.md`) is the `example`s at the end.

Two sequencing forms on purpose (§2.1): `bind` is `Effect.flatMap`, an `OnSuccess` frame;
`gen` is `Effect.gen(function* () { … })`, one `Iterator` primitive. They print differently
and compile differently, and that difference is what the host relation (R4) is stated over.

`Option (Eff Op)` and `List (Eff Op)` fields would make the block a nested inductive, whose
`DecidableEq` handler this tree refuses (`src/Effect4/Machine/Stores.lean`, state note §3.5); the
list-shaped fields are the mutual cons-types `Terms`, `Stmts` and `Effs`, and the optional
cancel of a callback is a second constructor.
-/

@[expose] public section

namespace Effect4.Program

open Effect4 (ServiceKey)

/-- Whether a type is a represented tag (string, string literal, or union of them). -/
def isTagTy : Ty → Bool
  | .string | .lit _ => true
  | .union l r => isTagTy l && isTagTy r
  | _ => false

mutual
/-- Whether a type may type a field of a typed failure's payload (decisions row 120): first-order,
and holding no handle by its type, at every node. The payload carrier (`Payload`,
`Machine/Alphabets.lean`) holds handle-free record frames only, so a field's type admits only
values that hold none (`Laws/Program/Admit.lean`, `handles_of_payloadFieldTy`). Excluded:
`unknown` (ruling (a): refused by name), a handle, a nominal reference (`app`), a fiber, a cell, a
deferred, an exit, a cause, a type variable and `never`. An integer holds no handle, so `int` is
a field type (decisions rows 121 and 317). -/
def payloadFieldTy : Ty → Bool
  | .nat | .int | .string | .bool | .unit | .lit _ | .null | .undefined | .number | .bytes => true
  | .option t | .list t => payloadFieldTy t
  | .prod a b | .except a b | .map a b | .union a b => payloadFieldTy a && payloadFieldTy b
  | .tuple ts => payloadItemTys ts
  | .record fs => payloadFieldTys fs
  | .never | .handle _ | .refOf _ | .deferredOf _ _ | .fiberOf _ _ | .exitOf _ _
  | .causeOf _ | .app _ _ | .var _ | .unknown | .contextOf _ => false
/-- `payloadFieldTy` at every item of a tuple. -/
def payloadItemTys : List Ty → Bool
  | [] => true
  | t :: ts => payloadFieldTy t && payloadItemTys ts
/-- `payloadFieldTy` at every field of a record. -/
def payloadFieldTys : List (String × Bool × Ty) → Bool
  | [] => true
  | (_, _, t) :: fs => payloadFieldTy t && payloadFieldTys fs
end

mutual
/-- The first field of a record, in its written order, whose type no payload admits, with the
field's path and type (ruling (a)'s refusal, `TypeReason.errorPayloadField`). A field typed by a
record names the first such field inside it. -/
def excludedField : List (String × Bool × Ty) → Option (List String × Ty)
  | [] => none
  | (n, _, t) :: fs => if payloadFieldTy t then excludedField fs else some (excludedAt n t)
/-- A refused field's path and type: through a record, its first refused field. -/
def excludedAt (n : String) : Ty → List String × Ty
  | .record fs =>
    match excludedField fs with
    | some (path, field) => (n :: path, field)
    | none => ([n], .record fs)
  | t => ([n], t)
end

/-- The spelling a record error already has in rc.112 (decisions row 120, ruling (c)): a record
whose only fields are a required `_tag` literal and a required string-valued `message` is the
pair `[tag, message]`, and a record with the `_tag` field alone is the literal `tag`. A
message-only class and a no-field class keep those spellings, so no class has two, and the face
reads each back one way (E2). `none` for every other record. -/
def classSpelling? (fs : List (String × Bool × Ty)) : Option Ty := do
  let tag ← Record.tagOf (.record fs)
  match (Ty.canon fs).filter (fun f => f.1 != "_tag") with
  | [] => some (.lit tag)
  | [("message", false, m)] => if isTagTy m then some (.prod (.lit tag) m) else none
  | _ => none

/-- A record error type the payload carrier represents (decisions row 120): a required `_tag`
field typed by a string literal (ruling (b): one class per tagged payload type), every field
type payload-admissible (ruling (a)), and no other spelling (ruling (c)). -/
def payloadRecordTy (fs : List (String × Bool × Ty)) : Bool :=
  (Record.tagOf (.record fs)).isSome && payloadFieldTys fs && (classSpelling? fs).isNone

/-- The raw error profile represented without payload loss by `Err` (DI-15, DI-62).
`never` admits no values; unions admit only represented columns. Defects and interruptions
remain outside this error language. A pair is represented (`Err.tagged tag message`, two
strings) when both its components are string-valued — `string` or a string literal — so the
literal rule's `pair("SqlError", "boom") : readonly ["SqlError", "boom"]` (DI-15, DI-55) is
an admitted failure exactly as `pair("SqlError", m) : readonly ["SqlError", string]` is
(part 4, 2026-09-12: the payload column was `string` alone before the literal rule). A record is
represented (`Err.payload`, a handle-free frame) when `payloadRecordTy` holds (decisions row
120). -/
def rawSupportedErrTy : Ty → Bool
  | .never | .nat | .string | .lit _ => true
  | .prod a b => isTagTy a && isTagTy b
  | .union l r => rawSupportedErrTy l && rawSupportedErrTy r
  | .record fs => payloadRecordTy fs
  | .unit | .int | .bool | .handle _ | .option _ | .list _
  | .except _ _ | .exitOf _ _ | .causeOf _ | .fiberOf _ _
  | .refOf _ | .deferredOf _ _ | .var _ | .unknown => false
  | .map _ _ | .tuple _ | .app _ _ | .null | .undefined | .number | .bytes | .contextOf _ => false

/-- Error support reads the raw profile of the canonical type. -/
def supportedErrTy (t : Ty) : Bool := rawSupportedErrTy t.normalize

/-- Failure introduction uses the public error-support boundary. -/
def admittedErrTy (t : Ty) : Bool := supportedErrTy t

theorem rawSupportedErrTy_iff_members (t : Ty) :
    rawSupportedErrTy t = true ↔ ∀ x ∈ t.members, rawSupportedErrTy x = true := by
  induction t with
  | never => simp [rawSupportedErrTy, Ty.members]
  | union a b iha ihb =>
      change (rawSupportedErrTy a && rawSupportedErrTy b) = true ↔
        ∀ x ∈ a.members ++ b.members, rawSupportedErrTy x = true
      rw [Bool.and_eq_true, List.forall_mem_append, iha, ihb]
  | _ => simp only [Ty.members, List.mem_singleton, forall_eq]

theorem rawSupportedErrTy_ofMembers (xs : List Ty)
    (hs : ∀ x ∈ xs, rawSupportedErrTy x = true) :
    rawSupportedErrTy (Ty.ofMembers xs) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => exact hs x List.mem_cons_self
      | cons y ys =>
          change (rawSupportedErrTy x && rawSupportedErrTy (Ty.ofMembers (y :: ys))) = true
          exact Bool.and_eq_true_iff.mpr ⟨hs x List.mem_cons_self,
            ih (fun z hz => hs z (List.mem_cons_of_mem x hz))⟩

theorem supportedErrTy_normalize (t : Ty) :
    supportedErrTy t = supportedErrTy t.normalize := by
  simp only [supportedErrTy, Ty.normalize_idem]

theorem supportedErrTy_never : supportedErrTy .never = true := rfl

/-- Joining supported error types keeps only supported maximal members. -/
theorem supportedErrTy_join (a b : Ty)
    (ha : supportedErrTy a = true) (hb : supportedErrTy b = true) :
    supportedErrTy (Ty.join a b) = true := by
  change rawSupportedErrTy (Ty.normalize (Ty.normalize (.union a b))) = true
  rw [Ty.normalize_idem]
  change rawSupportedErrTy (Ty.ofMembers
    (Ty.normalizeRow (a.normalize.members ++ b.normalize.members)).elems) = true
  apply rawSupportedErrTy_ofMembers
  intro x hx
  have hm := ((Ty.mem_normalizeRow x _).mp hx).1
  rcases List.mem_append.mp hm with hxa | hxb
  · exact (rawSupportedErrTy_iff_members a.normalize).mp ha x hxa
  · exact (rawSupportedErrTy_iff_members b.normalize).mp hb x hxb

theorem admittedErrTy_eq (t : Ty) : admittedErrTy t = supportedErrTy t := rfl

/-- Renaming the raw predicate leaves failure introduction's computation unchanged. -/
theorem admittedErrTy_eq_raw (t : Ty) :
    admittedErrTy t = rawSupportedErrTy t.normalize := rfl

/-- A canonical type with evidence that its values belong to the closed error profile. -/
abbrev ErrTy := {t : CTy // supportedErrTy t.toRaw = true}

namespace ErrTy

def toCTy (t : ErrTy) : CTy := t.val

def toRaw (t : ErrTy) : Ty := t.toCTy.toRaw

theorem canonical (t : ErrTy) : Ty.Canonical t.toRaw := t.val.property

theorem supported (t : ErrTy) : supportedErrTy t.toRaw = true := t.property

theorem admitted (t : ErrTy) : admittedErrTy t.toRaw = true := t.property

def never : ErrTy := ⟨CTy.never, supportedErrTy_never⟩

def join (a b : ErrTy) : ErrTy :=
  ⟨CTy.join a.toCTy b.toCTy, supportedErrTy_join a.toRaw b.toRaw a.supported b.supported⟩

instance instLE : LE ErrTy := ⟨fun a b => a.toCTy ≤ b.toCTy⟩

instance instDecidableLE : DecidableRel (fun a b : ErrTy => a ≤ b) := fun a b =>
  inferInstanceAs (Decidable (a.toCTy ≤ b.toCTy))

instance instMax : Max ErrTy := ⟨join⟩

theorem toRaw_never : never.toRaw = .never := rfl

theorem toRaw_join (a b : ErrTy) : (join a b).toRaw = Ty.join a.toRaw b.toRaw := rfl

theorem ext {a b : ErrTy} (h : a.toRaw = b.toRaw) : a = b := by
  apply Subtype.ext
  apply Subtype.ext
  exact h

end ErrTy

/-! ## Rows: the perform alphabet's declarations

`Eff` is parameterised by `Op`, the positions of a table of rows. The service route's
table is a family's rows; the native route's is the standard-library links
(`git:62c04d9:src/Effect4/StdLib/Links.lean`) whose model reference is a store operation, an async
registration, or a Layer/Context program. `Row` is what typing and the compile read off a
position. -/

inductive RowKind
  /-- A `sync` thunk that reads or writes a store (`src/Effect4/Machine/Stores.lean` `SyncOp`). -/
  | sync
  /-- An `Async` whose registration is a store operation (`Deferred.await`). -/
  | async
  /-- A program of the Layer or Context model, run as a nested body. -/
  | program
deriving DecidableEq, Repr

/-- How a row prints: a call `spelling(request)` (`spelling()` on a unit request), or a
value `spelling` on a unit request (the service route's nullary rows, `cell.get`). -/
inductive RowShape
  | call
  | value
  /-- Apply the request tuple as separate arguments, followed by trailing names. -/
  | tupleCall
  /-- The first request component is the receiver; its second component supplies the arguments. -/
  | method
deriving DecidableEq, Repr

/-- Who answers an asynchronous row: the deferred store or the external oracle. -/
inductive Registration
  | deferred
  | external
deriving DecidableEq, Repr

/-- An argument a row prints after its request, the same at every call: a name the target binds
(a supplied row's handler), or a string literal (`Scope.make("parallel")`'s strategy). The
printer writes a name as an identifier and a literal as a literal, so a value is never printed
as a name. -/
inductive RowArg
  | name (spelling : String)
  | str (value : String)
deriving DecidableEq, Repr

/-- The name an argument is, if it is one. -/
def RowArg.name? : RowArg → Option String
  | .name s => some s
  | .str _ => none

/-- The names among a row's trailing arguments: what the target must bind for them. -/
def RowArg.names (args : List RowArg) : List String := args.filterMap RowArg.name?

structure Row where
  name : String
  /-- What the printer prints the operation as: the qualified export on the native route
  (`Ref.get`), the receiver's method on the service route (`refs.get`). -/
  spelling : String
  shape : RowShape := .call
  /-- Arguments printed after the request, fixed by the row: a name or a string literal
  (`RowArg`). `Scope.make("parallel")` is the unit-request row whose one trailing argument is
  the literal `"parallel"`. They are part of the row's key (`rowKey`). -/
  trailing : List RowArg := []
  kind : RowKind
  request : Ty
  answer : Ty
  error : Ty := .never
  requires : List ServiceKey := []
  /-- The rc.112 file and lines the row transcribes. -/
  cite : String
  /-- Explicit type arguments the export must be called with, target type spellings, in
  order, as a supplied row declares them: `lookup<number>(key)`. A row whose answer handle is
  generic and whose arguments do not determine it needs them, or the host infers the
  parameter's default and every later use of the handle is typed at that default instead
  (`E4-CHECK-CE-013`). Empty means the row declares none. A native operation that carries its
  type arguments does not spell them here: the faces derive them from the operation and print
  each through the type printer (`Signature.typeArgsOf`; `Deferred.make<A, E>()`, the state
  plan's T5, part B). -/
  typeArgs : List String := []
  registration : Registration := .deferred
deriving DecidableEq, Repr

namespace Row

/-- The transient linked view of a raw row. Identity, spelling, call shape, registration,
requirements and provenance stay unchanged; only the three type columns are canonicalized. -/
def normalizeTypes (row : Row) : Row :=
  { row with
    request := row.request.normalize
    answer := row.answer.normalize
    error := row.error.normalize }

@[simp] theorem normalizeTypes_idem (row : Row) :
    row.normalizeTypes.normalizeTypes = row.normalizeTypes := by
  cases row
  simp only [normalizeTypes, Ty.normalize_idem]

end Row

/-! ## Values (the literals and terms themselves are `Machine/Term.lean`) -/

def Lit.ty : Lit → Ty
  | .unit => .unit
  | .nat _ => .nat
  | .bool _ => .bool
  | .str _ => .string

/-- The first-order spelling of a `Cause`: `Cause.fail`, `Cause.die`, `Cause.interrupt`,
and the merge of two (`Cause.combine`, a list append in the model). -/
inductive CauseTerm
  | fail (error : Term)
  | die (defect : Term)
  /-- `none` is an interrupt with no interruptor; `some who` names the interrupting fiber. -/
  | interrupt (interruptor : Option Term)
  | both (left right : CauseTerm)
deriving DecidableEq

/-! ## Scope: every variable of a term below a level -/

def CauseTerm.scoped (n : Nat) : CauseTerm → Bool
  | .fail error => error.scoped n
  | .die defect => defect.scoped n
  | .interrupt none => true
  | .interrupt (some who) => who.scoped n
  | .both left right => left.scoped n && right.scoped n

/-! ## Definitions (decisions row 328) -/

/-- **The part a definition plays in its block** (decisions row 339): a plain definition, the
initial program of a service, or a method of a service. A service's initial program takes the
request `unit` and answers the service's state. A method's request is the state, then its
`arity` arguments, as one tuple. The roles are a block's exports: the checker, the denotation and
the machine read none of them, and the printer prints a service from them (slice CO-6b). -/
inductive DefRole where
  | plain
  | serviceInit (service : String)
  | serviceMethod (service method : String) (arity : Nat)
deriving DecidableEq, Repr

/-- **A parameter of a definition whose value is a program** (decisions row 340): its name, the
request that the passed program reads as its one variable, and the answer and error that bound
the program. A parameter is never a value: no `Ty` names it, and only the body of its definition
runs it (`NativeOp.param`). -/
structure ParamDecl where
  name : String
  request : Ty
  answer : Ty
  error : Ty := .never
deriving DecidableEq, Repr

/-- The row a parameter declares: a program row, answered by the program that the call passes,
on the fiber that runs the definition's body. It requires nothing: the passed program's
requirements are the call's, since the program is a child of the call. -/
def ParamDecl.row (d : ParamDecl) : Row :=
  { name := d.name, spelling := d.name, kind := .program, request := d.request,
    answer := d.answer, error := d.error, cite := "" }

/-- **The declaration of a definition**: its name, the columns of its row, its role, and its
parameters whose values are programs. A definition is a program with a declared row, kept in
the definition block at the root of a program (`Eff.defs`). Its body reads one variable, the
request, and runs its parameters by `NativeOp.param` (decisions row 340). The row is computed
from these columns (`DefDecl.row`), so no field without meaning is stored. Several value
parameters are one request of a tuple type. -/
structure DefDecl where
  name : String
  request : Ty
  answer : Ty
  error : Ty := .never
  requires : List ServiceKey := []
  role : DefRole := .plain
  params : List ParamDecl := []
deriving DecidableEq, Repr

/-- The row a definition declares: a program row, answered by the definition's body on the
invoking fiber, never by the host. -/
def DefDecl.row (d : DefDecl) : Row :=
  { name := d.name, spelling := d.name, kind := .program, request := d.request,
    answer := d.answer, error := d.error, requires := d.requires, cite := "" }

/-! ## Programs -/

mutual
  /-- The program syntax. Each constructor's rc.112 primitive and public combinator are the
  row of `arms` with its name. -/
  inductive Eff (Op : Type)
    -- exits
    | succeed (value : Term)
    | fail (error : Term)
    | failCause (cause : CauseTerm)
    -- (`yieldError` retired into `fail`, the failure it meant; wire tag 3 is never given again)
    -- thunks
    | sync (thunk : Term)
    | suspend (body : Eff Op)
    | perform (op : Op) (request : Term)
    -- sequencing, two frame shapes on purpose
    | bind (first rest : Eff Op)
    | gen (body : Stmts Op)
    -- failure
    | catchCause (body handler : Eff Op)
    | matchCause (body onValue onCause : Eff Op)
    | onExit (body finalizer : Eff Op)
    | exit (body : Eff Op)
    -- masks
    | uninterruptible (body : Eff Op)
    | interruptible (body : Eff Op)
    -- control by value (the fork is `select`, below; `branch` retired into `select … .bool`,
    -- wire tag 15 is never given again)
    -- (`whileLoop` retired into `iterate`: tag 16 is never given again)
    -- scheduling and parking
    | yieldNow (priority : Nat)
    -- (`callback` retired into `perform`, the one invocation form: the row's kind selects the
    -- route, and an asynchronous row's registration is the store's, so the cancel is not
    -- syntax; wire tag 18 is never given again)
    | awaitFiber (fiber : Term) (mode : Effect4.Supervision.ObserverMode)
    -- fibers and scopes
    | withFiber (action : ActionTerm Op)
    | scoped (body : Eff Op)
    /-- `release` is a program over the environment extended by the resource and the exit. -/
    | acquireRelease (acquire release : Eff Op)
    -- provision (the join, 2026-09-07): a layer is a subterm, and its build runs at its point.
    -- Appended, so no stored program's bytes move (`Wire.lean`).
    /-- `Effect.provide(self, layer, { local })` (`internal/layer.ts:8-22`): `scopedWith` a
    fresh scope, the layer built into it — `Layer.buildWithScope` off the fiber context's memo
    map, or `buildWithMemoMap` over a private one when `isLocal` — and the body under
    `provideContext(self, built)`. -/
    | provideLayer (layer : LayerTerm Op) (isLocal : Bool) (body : Eff Op)
    /-- `Effect.service(key)` (`internal/effect.ts:2059`): the key is the effect that reads it;
    a key the context lacks is the host throw (`Context.getUnsafe`), a defect. -/
    | service (key : ServiceKey)
    /-- `Effect.provideService(self, key, value)` (`internal/effect.ts:2202-2232`):
    `updateContext(self, Context.add(key, value))`, a region over the body. -/
    | provideService (key : ServiceKey) (value : Term) (body : Eff Op)
    /-- `Effect.catchIf` (`internal/effect.ts:2798-2810`): test and handler bind the
    first Fail's represented error value. A miss or unrepresented first Fail retains
    the whole cause; a hit replaces it. DI-09's boom policy is `CATCH-FB-BOOM`.
    Body is child 0 and handler child 1; this form remains outside Straight/Plain. -/
    | catchIf (test : Term) (body handler : Eff Op)
    /-- The value-decided fork: the scrutinee is evaluated once at the
    fork's environment, `decision.decide` selects child 0 or child 1 and the value that
    child binds (`Decision`, `Program/Decision.lean`). Child 0 and child 1 are typed at the
    environment extended by `decision.arms`. Printed as `t ? a : b`,
    `Option.match(s, { onNone, onSome })` or the prelude's `caseTag(s, "A", hit, miss)` by
    the decision. -/
    | select (scrutinee : Term) (decision : Decision) (arm0 arm1 : Eff Op)
    /-- The loop with a typed cursor and an answer, `whileLoop` generalized (the `select` and
    `iterate` packet §2.2): `initial` over the environment; `test` and `result` over the
    environment extended by the cursor, `body` a program over the same; `step` over the cursor
    and the body's answer. The cursor's type is `initial`'s when `cursorTy` is `none`, the
    common case; `some t` states a wider one, and `initial` and `step` are then typed under it
    by subsumption, so a cursor whose members grow (an accumulator that starts empty) has one
    stated type (DI-91). The loop answers `result` at the cursor that failed the test.
    Printed as `reduce`'s shape at the pin (`internal/effect.ts:4450-4470`): a suspension that
    declares `let aN = initial` (`let aN: T = initial` under `some t`) and maps the
    `Effect.whileLoop` to `result`. The annotation has no meaning at run time. -/
    | iterate (cursorTy : Option Ty) (initial test step result : Term) (body : Eff Op)
    /-- A restore site of a mask (decisions rows 245 and 246): `saved` is a value of the type
    `Ty.maskRestore`, the answer of `ActionTerm.getInterruptible`. `body` runs under
    `interruptible` when the saved bit is true, and as it is when the bit is false: the
    application `restore(body)` of the function that rc.112's `uninterruptibleMask` hands its
    body (`internal/effect.ts:4340-4352`: `f(identity)` or `f(interruptible)`). The body is
    child 0, and the node has no step of its own. A false bit is the identity on the fiber that
    runs the node: it does not mask that fiber. Printed as `pipe(body, saved)`. Appended, so no
    stored program's bytes move (`Wire.lean`). -/
    | restore (saved : Term) (body : Eff Op)
    /-- **A definition block** (decisions row 328): the program's definitions, then its main
    program. Definition `k` declares `decls[k]`, and its body is the `k`-th program of `bodies`.
    It answers the operation `call k` of the alphabet (`NativeOp.call`). A body reads one
    variable, the request, and no other: it is closed. The block stands at the root of a
    program only (formation), so a program with no definition has no block and keeps its bytes.
    Appended, so no stored program's bytes move (`Wire.lean`). The block's last child is the
    module's layers (decisions row 341, step 2): layers that every body and the main program may
    name by reference, each built once per memo map, as a module-level `const` is one rc.112
    layer object. -/
    | defs (decls : List DefDecl) (bodies : Effs Op) (main : Eff Op) (layers : LayerTerms Op)
    /-- **An invocation with programs** (decisions row 340): definition `index` of the root
    block, called with its request and one program for each of its parameters. Argument `j`
    reads the caller's environment extended by one variable, parameter `j`'s request, and it
    runs where the definition's body runs parameter `j` (`NativeOp.param`). A definition with no
    parameter is invoked by `perform (.call k)` instead, so each call has one form. Appended, so
    no stored program's bytes move (`Wire.lean`). -/
    | invoke (index : Nat) (request : Term) (args : Effs Op)
    /-- `Effect.provideContext(self, context)` (`internal/effect.ts:2180-2199`):
    merge the supplied context around child zero, then restore the previous context. -/
    | provideContext (context : Term) (body : Eff Op)
  /-- A statement of a generator body. -/
  inductive Stmt (Op : Type)
    /-- `const aN = yield* e`: binds the answer as the next variable. -/
    | bindYield (effect : Eff Op)
    /-- `yield* e`. -/
    | yieldDiscard (effect : Eff Op)
    | ret (value : Term)
    /-- Block-scoped: the bindings of a branch do not survive it. -/
    | ifElse (test : Term) (thenB elseB : Stmts Op)
    | whileTrue (body : Stmts Op)
    | breakLoop
  inductive Stmts (Op : Type)
    | nil
    | cons (head : Stmt Op) (tail : Stmts Op)
  /-- Race entrants. -/
  inductive Effs (Op : Type)
    | nil
    | cons (head : Eff Op) (tail : Effs Op)
  /-- What a `withFiber` thunk does: `Effect4.Machine.WithFiberAction` with programs as `Eff`
  subterms and handles as terms. Finalizer keys are not syntax: the compile mints them. -/
  inductive ActionTerm (Op : Type)
    | fork (program : Eff Op) (options : Effect4.Supervision.ForkOptions)
    | forkIn (program : Eff Op) (options : Effect4.Supervision.ForkOptions) (scope : Term)
    | forkScoped (program : Eff Op) (options : Effect4.Supervision.ForkOptions)
    | runIn (target scope : Term)
    | interrupt (target : Term)
    | interruptScoped (target : Term)
    | interruptAll (targets : Term) (interruptor : Option Term)
    | awaitAll (targets : Term)
    | awaitAllFailFast (targets : Term)
    | snapshotChildren
    | awaitNewChildren (snapshot : Term)
    | raceAll (entrants : Effs Op)
    | getId
    | closeScope (scope exit : Term)
    /-- The mask at a constant body (decisions row 245):
    `uninterruptibleMask((restore) => succeed(restore))` (`internal/effect.ts:4340-4352`). It
    masks the fiber, answers the restore that the fiber's entry flag selects, at the type
    `Ty.maskRestore`, and its restoring frame pops at the answer. The mask is the derived form
    `bind (withFiber getInterruptible) (uninterruptible body)`, whose body names the answer at a
    restore site (`Eff.restore`). Appended, so no stored program's bytes move. -/
    | getInterruptible
    /-- `raceAllFirst` (`internal/effect.ts:1535`): the first observed entrant exit, with loser cleanup.
    Appended so existing source constructors and wire tags retain their meaning. -/
    | raceAllFirst (entrants : Effs Op)
    /-- `Effect.context<R>()` (`Effect.ts:11287`): read the current context at its promised row. -/
    | context (keys : Effect4.Row Effect4.ServiceKey)
  /-- The first-order layer term (the join, 2026-09-07; before it `Program/Provision.lean`):
  one constructor per rc.112 export, each naming the line it transcribes. A body is an `Eff`
  program — the same syntax the printer prints and the compile compiles — closed: a layer's
  own scope is its ambient one (`Layer.ts:1438`), so a body is typed and printed at the empty
  environment. A layer's identity is its path in the program (`LayerId`, `Machine/Stores.lean`),
  never a name: rc.112 keys its memo map on the layer object (`Layer.ts:411`, `:438`), and an
  inline-printed term is one object per site; a second site of one object is `ref`, the
  path of the defining occurrence (the host rows slice, 2026-09-08, DB-12 amended). The two
  constructors after `orDie` are appended, so no stored program's bytes move (`Wire.lean`). -/
  inductive LayerTerm (Op : Type)
    /-- `Layer.succeed(key, value)` (`Layer.ts:1074`): a service from a value already in hand. -/
    | succeed (key : ServiceKey) (value : Lit)
    /-- `Layer.effect(key, body)` (`Layer.ts:1427`): a service built by a program, in the
    layer's own scope — `Exclude<R, Scope.Scope>` (`:1438`). -/
    | effect (key : ServiceKey) (body : Eff Op)
    /-- `Layer.effectDiscard(body)` (`Layer.ts:1512`): construction work that provides nothing. -/
    | effectDiscard (body : Eff Op)
    /-- `self.pipe(Layer.provide(that))` (`Layer.ts:2258`). -/
    | provide (self that : LayerTerm Op)
    /-- `self.pipe(Layer.provideMerge(that))` (`Layer.ts:2704`). -/
    | provideMerge (self that : LayerTerm Op)
    /-- `Layer.merge(left, right)` (`Layer.ts:1850`). -/
    | merge (left right : LayerTerm Op)
    /-- `Layer.fresh(inner)` (`Layer.ts:3850`): the same signature, a private memo map. -/
    | fresh (inner : LayerTerm Op)
    /-- `Layer.orDie(inner)` (`Layer.ts:3327`). -/
    | orDie (inner : LayerTerm Op)
    /-- `const L = …` used at a second site (`Layer.ts:411`, `:438`: rc.112 keys the memo map
    on the layer object): a reference to the defining occurrence of another layer term of
    the same program, by its path (`LayerId`). The target precedes the reference in program
    order and is not itself a reference (`Program/Refs.lean` `layerRefsWF`); the compile
    redirects to the target's path, so both sites share one memo key (DB-12). -/
    | ref (target : List Nat)
    /-- `Layer.mergeAll(a, b, …)` (`Layer.ts:1652`, `mergeAllEffect` `:1587-1602`): one
    parallel parent scope forked from the caller's, one sequential child of it per layer,
    every layer built with concurrency equal to their number over one memo map, the contexts
    merged last-wins (`Context.mergeAll`, `:1600`). `merge` is its binary case (`:1905`);
    the two build different scope trees, so neither is a spelling of the other. -/
    | mergeAll (layers : LayerTerms Op)
  /-- The layers of a `mergeAll`, a spine like `Effs`. -/
  inductive LayerTerms (Op : Type)
    | nil
    | cons (head : LayerTerm Op) (tail : LayerTerms Op)
end

deriving instance DecidableEq for Eff, Stmt, Stmts, Effs, ActionTerm, LayerTerm, LayerTerms

def LayerTerms.toList {Op : Type} : LayerTerms Op → List (LayerTerm Op)
  | .nil => []
  | .cons head tail => head :: LayerTerms.toList tail

def LayerTerms.length {Op : Type} : LayerTerms Op → Nat
  | .nil => 0
  | .cons _ tail => LayerTerms.length tail + 1

def LayerTerms.ofList {Op : Type} : List (LayerTerm Op) → LayerTerms Op
  | [] => .nil
  | head :: tail => .cons head (LayerTerms.ofList tail)

def Stmts.toList {Op : Type} : Stmts Op → List (Stmt Op)
  | .nil => []
  | .cons head tail => head :: Stmts.toList tail

def Effs.toList {Op : Type} : Effs Op → List (Eff Op)
  | .nil => []
  | .cons head tail => head :: Effs.toList tail

/-! ## Inserting an environment slot

Variables are positions from the start of the environment. Inserting one slot at
`cut` moves every old position at or above it, including local binders introduced
inside the program. The cut stays fixed under those binders. Layer bodies use an
independent empty environment, so a layer subterm is left unchanged.
-/

/-- The old position after inserting one slot at `cut`. -/
def Var.weaken (cut index : Nat) : Nat := if index < cut then index else index + 1

mutual
  def Term.weaken (cut : Nat) : Term → Term
    | .var index => .var (Var.weaken cut index)
    | .lit value => .lit value
    | .app atom args => .app atom (Terms.weaken cut args)
    | .record fields names values => .record fields names (Terms.weaken cut values)
    | .field mode target name => .field mode (Term.weaken cut target) name
    | .recordSet target name value =>
      .recordSet (Term.weaken cut target) name (Term.weaken cut value)
    | .tupleAt target index => .tupleAt (Term.weaken cut target) index
    -- one map of every variable at or above the cut, bound or free: the fold's two binders are
    -- levels above the cut, so the body needs no case of its own
    | .fold accTy list init body =>
      .fold accTy (Term.weaken cut list) (Term.weaken cut init) (Term.weaken cut body)

  def Terms.weaken (cut : Nat) : Terms → Terms
    | .nil => .nil
    | .cons head tail => .cons (Term.weaken cut head) (Terms.weaken cut tail)
end

@[simp] theorem Term.weaken_eq_lit (cut : Nat) (term : Term) (value : Lit) :
    Term.weaken cut term = .lit value ↔ term = .lit value := by
  cases term <;> simp only [Term.weaken, reduceCtorEq]

def CauseTerm.weaken (cut : Nat) : CauseTerm → CauseTerm
  | .fail error => .fail (Term.weaken cut error)
  | .die defect => .die (Term.weaken cut defect)
  | .interrupt who => .interrupt (who.map (Term.weaken cut))
  | .both left right => .both (CauseTerm.weaken cut left) (CauseTerm.weaken cut right)

/-! ## The arms: constructor ↔ combinator ↔ primitive, with rc.112 lines -/

/-- One row of the table. `primitive` names the `Effect4.Prim` constructor, the
`WithFiberAction`, or the compile's region shape the constructor becomes. -/
structure Arm where
  constructor : String
  combinator : String
  primitive : String
  /-- `vendor/effect-4.0.0-rc.112/src/internal/effect.ts` unless another file is named. -/
  cite : String
deriving DecidableEq, Repr

def arms : List Arm :=
  [ ⟨"succeed", "Effect.succeed", "Prim.success", "internal/effect.ts:1275"⟩
  , ⟨"fail", "Effect.fail", "Prim.failure (Cause.fail e)", "internal/effect.ts:1322"⟩
  , ⟨"failCause", "Effect.failCause", "Prim.failure", "internal/effect.ts:1330"⟩
  , ⟨"sync", "Effect.sync", "Prim.sync", "internal/effect.ts:929"⟩
  , ⟨"suspend", "Effect.suspend", "Prim.suspend", "internal/effect.ts:1093"⟩
  , ⟨"perform", "yield* op(x) (by the row's kind)", "Prim.sync | Prim.async | a nested body", "git:62c04d9:src/Effect4/StdLib/Links.lean"⟩
  , ⟨"bind", "Effect.flatMap", "Prim.onSuccess", "internal/effect.ts:1590"⟩
  , ⟨"gen", "Effect.gen(function* () { … })", "Prim.iterator", "internal/effect.ts:1184"⟩
  , ⟨"catchCause", "Effect.catchCause", "Prim.onFailure", "internal/effect.ts:2417"⟩
  , ⟨"matchCause", "Effect.matchCauseEffect", "Prim.onSuccessAndFailure", "internal/effect.ts:2645"⟩
  , ⟨"onExit", "Effect.onExit", "Prim.onExit", "internal/effect.ts:4006"⟩
  , ⟨"exit", "Effect.exit", "Prim.exitFrame", "internal/effect.ts:2320"⟩
  , ⟨"uninterruptible", "Effect.uninterruptible", "WithFiberAction.setInterruptible false", "internal/effect.ts:4302-4310"⟩
  , ⟨"interruptible", "Effect.interruptible", "WithFiberAction.setInterruptible true", "internal/effect.ts:4331-4352"⟩
  , ⟨"yieldNow", "Effect.yieldNowWith", "Prim.yieldNowWith", "internal/effect.ts:982-990"⟩
  , ⟨"awaitFiber", "Fiber.join | Fiber.await", "Prim.sync (ParkKind.join)", "internal/effect.ts:5291, :5304"⟩
  , ⟨"withFiber", "Effect.withFiber", "Prim.withFiber", "internal/effect.ts:1147"⟩
  , ⟨"scoped", "Effect.scoped", "the region frames of compileRegion", "internal/effect.ts:3960"⟩
  , ⟨"acquireRelease", "Effect.acquireRelease", "uninterruptible + onExit over the scope", "internal/effect.ts:3978"⟩
  , ⟨"provideLayer", "Effect.provide", "scoped layer build + provideContext region", "internal/layer.ts:8-22"⟩
  , ⟨"service", "Effect.service", "Prim.onSuccess (Prim.withFiber getCtx) serviceLookup", "internal/effect.ts:2059"⟩
  , ⟨"provideService", "Effect.provideService", "updateContext region", "internal/effect.ts:2202-2232"⟩
  , ⟨"catchIf", "Effect.catchIf", "Prim.onFailure", "internal/effect.ts:2798-2810"⟩
  , ⟨"select", "t ? a : b | Option.match | caseTag (by the decision)", "decided by the environment at compile", "select packet §1"⟩
  , ⟨"iterate", "Effect.suspend(() => { let aN: T = initial; return Effect.map(Effect.whileLoop(…), () => result) })", "Prim.whileLoop, finished by the result term", "internal/effect.ts:4450-4470"⟩
  , ⟨"restore", "pipe(body, saved)", "the body, under WithFiberAction.setInterruptible true when the saved bit is true", "internal/effect.ts:4340-4352"⟩
  , ⟨"defs", "export const name = (request) => body, …; export const main", "the main program; a body by its address, at a call", "decisions rows 328 and 341"⟩
  , ⟨"invoke", "name(request, (request) => program, …)", "Prim.suspend into the definition's body", "decisions row 340"⟩
  , ⟨"provideContext", "Effect.provideContext", "updateContext region", "internal/effect.ts:2180-2199"⟩ ]

-- One arm for each constructor, in declaration order, is checked where the generated signature
-- names the constructors (`ctorNames`): `tools/Effect4Gen/guards/layerview.lean`.

/-! ## The separation-4 receipts: first-order, decidable throughout -/

example : DecidableEq Ty := inferInstance
example : DecidableEq Row := inferInstance
example : DecidableEq Term := inferInstance
example : DecidableEq CauseTerm := inferInstance
example {Op : Type} [DecidableEq Op] : DecidableEq (Eff Op) := inferInstance
example {Op : Type} [DecidableEq Op] : DecidableEq (Stmts Op) := inferInstance
example {Op : Type} [DecidableEq Op] : DecidableEq (ActionTerm Op) := inferInstance

end Effect4.Program
