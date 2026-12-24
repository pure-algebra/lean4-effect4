module

public import Effect4.Program.Typing.TermRefusal
public import Effect4.Program.Refs
public import Effect4.Data.Located

/-!
# Program.Typing.Blame — the vocabulary of the located refusal (DI-86)

`TypeReason` names why a node refuses in its rule's own terms (a variable past its environment,
an atom the signature does not name, a request outside the row's request, a predicate that is not
`bool`, a bare layer reference, a `return` that is not last, …), and `TypeRefusal` is a reason at
a path: `Located (List Nat) TypeReason` (`Data/Located.lean`), with `Node.child` indices, the same
addressing the authoring refusals and the layer references use. The refusal itself is the
checker's: `Program/Checker.lean`'s `check` answers the type or the refusal in one
`Except`-valued fold, `explain` is its refusal at the root and `blame` the refusal's path, and
`explain = none ↔ effTy.isSome` (`Typing/Agreement.lean`) is the shape of `Except`. The hand
walk that once lived here beside `effTy`, and the mutual induction that tied the two, were
deleted on 2026-09-18 once the fold carried both.
-/

@[expose] public section

set_option autoImplicit false

namespace Effect4.Program

open Effect4 (ServiceKey)

/-- Why the checker refused at a node, in the node's own rule's terms. -/
inductive TypeReason
  /-- A term with no type in this environment for which the term diagnostic names no cause
  (`TermRefusal.diagnose`): a field read or an update at a member that is no record. A variable,
  an application, a record, a tuple and a fold name theirs (`unboundVariable`, `unknownAtom`,
  `refusedArguments`, `recordTerm`, `tupleTerm`, `foldTerm`). -/
  | term (t : Term)
  | cause (c : CauseTerm)
  /-- `fail` at a type the error alphabet does not admit. -/
  | errorNotAdmitted (error : Ty)
  /-- The row is outside the signature's domain (DI-54). -/
  | outsideDomain (row : String)
  /-- The request is not a subtype of the row's request (DI-15). -/
  | requestNotSubtype (row : String) (request expected : Ty)
  | predicateNotBool (t : Ty)
  /-- A `select` whose decision cannot select on the scrutinee's type (`Decision.arms`
  answers `none`): a non-option under `.option`, a column that is not tagged or carries no
  member of the tag under `.tag`. Under `.bool` the refusal is `predicateNotBool`, the
  conditional's own reason (`selectRefusal`). -/
  | notSelectable (decision : Decision) (scrutinee : Ty)
  /-- A loop's step does not have the cursor's type. -/
  | stepNotCursor (step cursor : Ty)
  /-- An `iterate`'s initial cursor is not under the cursor's annotation. -/
  | initialNotCursor (initial cursor : Ty)
  /-- A release whose error column is not `never` (rc.112 `Effect<unknown, never, R2>`,
  `Effect.ts:12930`; decisions row 47, DI-94): a release cannot fail, a failing one is a defect. -/
  | releaseFails (error : Ty)
  | notFiber (t : Ty)
  | scopeExpected (t : Ty)
  | natExpected (t : Ty)
  | listOfFibersExpected (t : Ty)
  | contextExpected (t : Ty)
  | snapshotExpected (t : Ty)
  | exitExpected (t : Ty)
  /-- The signature types no service under this key. -/
  | serviceUnknown (key : ServiceKey)
  /-- The provided value is not a subtype of the key's carrier (DI-15). -/
  | valueNotSubtype (key : ServiceKey) (value carrier : Ty)
  /-- A bare reference is typed by the whole program after expansion, never structurally. -/
  | layerReference (target : List Nat)
  /-- A layer reference is ill formed (`Eff.refFault`): it names `target`, and `why` is the
  condition it breaks. Reported at the reference's site by the facade (`Api.explain`), the first
  such site in program order. -/
  | referenceIllFormed (target : List Nat) (why : RefFault)
  | mergeAllEmpty
  | returnNotLast
  | breakOutsideLoop
  /-- A layer's literal that is no value of the machine. No program gives it: each literal is a
  value (`litVal`), a string too since 2026-12-24. -/
  | literalOutsideAlphabet (value : Lit)
  /-- The request matched, but an actual substituted row column fails formation. -/
  | instantiatedFormation (row : String) (why : FormationRefusal)
  /-- A failed record operation at an address within the refused term. -/
  | recordTerm (why : Located (List Nat) RecordTypingReason)
  /-- A failed record operation inside a cause leaf, at two separate addresses: the leaf's within
  the cause, then the term's within the leaf. -/
  | recordCause (why : Located (List Nat) (Located (List Nat) RecordTypingReason))
  /-- A static tuple projection failed at its exact stored index. -/
  | tupleTerm (why : Located (List Nat) TupleTypingReason)
  /-- A static tuple failure inside a cause leaf. -/
  | tupleCause (why : Located (List Nat) (Located (List Nat) TupleTypingReason))
  /-- `fail` at a record type with a field no payload admits (decisions row 120, ruling (a)):
  `error` is the record member of the error column, `path` the field (through nested records)
  and `field` its type, such as `unknown`, a handle or `int`. -/
  | errorPayloadField (error : Ty) (path : List String) (field : Ty)
  /-- `fail` at a record type that is a class with another rc.112 spelling (decisions row 120,
  ruling (c)): a message-only class is the pair `[tag, message]` and a no-field class the
  literal `tag`, which `spelling` names. -/
  | errorSpelling (error : Ty) (spelling : Ty)
  /-- The binder term the row's operation carries has no type at the parameter's instance
  `param` (the state plan's T3b, decisions row 43). -/
  | binderTerm (row : String) (param : Ty)
  /-- The binder term's type `result` is not below the result template's instance `expected`
  (the state plan's T3b). -/
  | resultNotSubtype (row : String) (result expected : Ty)
  /-- A list fold has no type, at an address within the refused term (decisions row 228): its
  list is no list, or its initial value or its body is outside the accumulator's type. -/
  | foldTerm (why : Located (List Nat) FoldTypingReason)
  /-- A list fold has no type inside a cause leaf, at two separate addresses. -/
  | foldCause (why : Located (List Nat) (Located (List Nat) FoldTypingReason))
  /-- A restore site whose saved term is not at `Ty.maskRestore` (decisions row 244): a Boolean,
  for one, is no saved state. `t` is the term's type. -/
  | maskRestoreExpected (t : Ty)
  /-- A definition block below the root (decisions row 328). A block is typed by the whole
  program at its root (`Checker.checkModule`, `Program/Definitions.lean`), never structurally. -/
  | definitionBlock
  /-- A block whose declarations and bodies differ in number. -/
  | definitionsMismatch (decls bodies : Nat)
  /-- A definition whose declared columns hold a type variable, or whose error column the error
  alphabet does not admit: the first stage's definitions are monomorphic (decisions row 328). -/
  | definitionColumns (name : String)
  /-- A definition's body whose type is not below its declaration: an answer or an error outside
  the declared one, or a service outside the declared requirement row. -/
  | bodyNotDeclared (name : String) (body : EffTy)
  /-- An invocation whose programs do not match its definition (decisions row 340): definition
  `name` declares `params` parameters whose values are programs, and the call passes `args`. A
  definition with none is invoked by `perform (.call k)`, so an invocation with programs needs
  at least one. -/
  | invokeArity (name : String) (params args : Nat)
  /-- A variable past the environment, at an address within the refused term: `var index`
  where the environment there holds `depth` variables. -/
  | unboundVariable (path : List Nat) (index depth : Nat)
  /-- An application of an atom the signature does not name (`Signature.knownAtom`), at an
  address within the refused term. -/
  | unknownAtom (path : List Nat) (atom : String)
  /-- An application of an atom the signature names, at argument types it refuses, at an
  address within the refused term: `args` are the arguments' types under the atom's literal
  rule. -/
  | refusedArguments (path : List Nat) (atom : String) (args : List Ty)
deriving DecidableEq

/-- The constructor's name: the reason as one word, for tables and reports. -/
def TypeReason.head : TypeReason → String
  | .term _ => "term"
  | .cause _ => "cause"
  | .errorNotAdmitted _ => "errorNotAdmitted"
  | .outsideDomain _ => "outsideDomain"
  | .requestNotSubtype _ _ _ => "requestNotSubtype"
  | .predicateNotBool _ => "predicateNotBool"
  | .notSelectable _ _ => "notSelectable"
  | .stepNotCursor _ _ => "stepNotCursor"
  | .initialNotCursor _ _ => "initialNotCursor"
  | .releaseFails _ => "releaseFails"
  | .notFiber _ => "notFiber"
  | .scopeExpected _ => "scopeExpected"
  | .natExpected _ => "natExpected"
  | .listOfFibersExpected _ => "listOfFibersExpected"
  | .contextExpected _ => "contextExpected"
  | .snapshotExpected _ => "snapshotExpected"
  | .exitExpected _ => "exitExpected"
  | .serviceUnknown _ => "serviceUnknown"
  | .valueNotSubtype _ _ _ => "valueNotSubtype"
  | .layerReference _ => "layerReference"
  | .referenceIllFormed _ _ => "referenceIllFormed"
  | .mergeAllEmpty => "mergeAllEmpty"
  | .returnNotLast => "returnNotLast"
  | .breakOutsideLoop => "breakOutsideLoop"
  | .literalOutsideAlphabet _ => "literalOutsideAlphabet"
  | .instantiatedFormation _ _ => "instantiatedFormation"
  | .recordTerm _ => "recordTerm"
  | .recordCause _ => "recordCause"
  | .tupleTerm _ => "tupleTerm"
  | .tupleCause _ => "tupleCause"
  | .errorPayloadField _ _ _ => "errorPayloadField"
  | .errorSpelling _ _ => "errorSpelling"
  | .binderTerm _ _ => "binderTerm"
  | .resultNotSubtype _ _ _ => "resultNotSubtype"
  | .foldTerm _ => "foldTerm"
  | .foldCause _ => "foldCause"
  | .maskRestoreExpected _ => "maskRestoreExpected"
  | .definitionBlock => "definitionBlock"
  | .definitionsMismatch _ _ => "definitionsMismatch"
  | .definitionColumns _ => "definitionColumns"
  | .bodyNotDeclared _ _ => "bodyNotDeclared"
  | .invokeArity _ _ _ => "invokeArity"
  | .unboundVariable _ _ _ => "unboundVariable"
  | .unknownAtom _ _ => "unknownAtom"
  | .refusedArguments _ _ _ => "refusedArguments"

/-- **A refusal at a path of the tree**: the checker's reason, located at a program address. -/
abbrev TypeRefusal := Located (List Nat) TypeReason

/-- A refusal's program address, by its earlier name. -/
abbrev TypeRefusal.path (r : TypeRefusal) : List Nat := r.site

/-- A refusal's equality, at its own type: an instance search over a carrier that holds refusals
stays as small as when the refusal was a structure of its own. Through `Located`'s instance a list
of table rows exceeds the search's size (`Test/Program/TableControls.lean`). -/
instance instDecidableEqTypeRefusal : DecidableEq TypeRefusal :=
  inferInstanceAs (DecidableEq (Located (List Nat) TypeReason))

/-- Why a `select` refuses its scrutinee's type: under `.bool` it is the conditional on a
non-Boolean, which TypeScript accepts (no diagnostic); under the other two decisions the
argument is not assignable. -/
def selectRefusal : Decision → Ty → TypeReason
  | .bool, t => .predicateNotBool t
  | .option, t => .notSelectable .option t
  | .tag name, t => .notSelectable (.tag name) t
  | .recordTag name, t => .notSelectable (.recordTag name) t

/-- Why one record member of an error column is refused, by name (decisions row 120): a class
with another spelling (ruling (c)), or a field no payload admits (ruling (a)). -/
def payloadRefusal? : Ty → Option TypeReason
  | .record fs =>
    match classSpelling? fs with
    | some spelling => some (.errorSpelling (.record fs) spelling)
    | none => (excludedField fs).map fun found => .errorPayloadField (.record fs) found.1 found.2
  | _ => none

/-- Why `fail` refuses its error type: the first record member of the canonical column that
`payloadRefusal?` names, and `errorNotAdmitted` otherwise. The refusal names a reason only; the
verdict is `admittedErrTy`'s, so `explain = none ↔ effTy.isSome` is unchanged. -/
def errorRefusal (e : Ty) : TypeReason :=
  (e.normalize.members.findSome? payloadRefusal?).getD (.errorNotAdmitted e)

/-- The generator answer join never refuses (part 4: the least upper bound). -/
@[simp] theorem GenTy.joinAnswer_isSome (a b : Option Ty) : (GenTy.joinAnswer a b).isSome = true := by
  unfold GenTy.joinAnswer
  split <;> simp [EffTy.joinAnswer]

@[simp] theorem GenTy.merge_isSome (a b : GenTy) : (GenTy.merge a b).isSome = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (GenTy.joinAnswer_isSome a.answer b.answer)
  simp [GenTy.merge, hx]

end Effect4.Program
