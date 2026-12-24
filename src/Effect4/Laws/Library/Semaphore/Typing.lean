import Effect4.Library.Semaphore.Steps
import Effect4.Laws.Step.Checking
import Effect4.Laws.Step
import Effect4.Library.Semaphore.Data
import Effect4.Laws.Auto.Obligations
import Effect4.Laws.Auto.Semantics

/-!
# The typing of Semaphore's cell and of its five steps (decisions rows 257 and 265)

The module is `src/Effect4/Library/Semaphore/`: the cell (`Cell.lean`) and the step terms
(`Steps.lean`). This file states that the checker types the initial value and each step at the
cell's type, at every scope of names.

Each statement is in the shape of the Queue's general forms
(`src/Effect4/Laws/Library/Queue/Typing.lean`). For every caller's terms that have the
arguments' types, the step has the type of the pair of its reply and the cell. A caller's term
that stands in a fold's body keeps its type under the fold's two binders: that is a premise
(`CapturedTy`, `src/Effect4/Laws/Step/Checking.lean`). The take step and the withdrawal take
the identity so. The visit takes the cursor and the cell's own source so, because its fold
reads the free count in its body.

| Statement | The step's type |
| --- | --- |
| `empty_types` | the cell's type |
| `takeStep_types`, `takeIfAvailableStep_types` | the pair of a Boolean and the cell |
| `releaseStep_types` | the pair of `[a number, a Boolean]` and the cell |
| `visitStep_types` | the pair of an option of a waiter and the cell |
| `withdrawStep_types` | the pair of nothing and the cell |

Placement. Concept `store-typing`, requirement R4: each is a part of the proposed claim
`semaphore-accounting-preserved`, on the side of the cell's type. Reach: the checker's `argTy`
on the step's tree under each literal flag, at every scope; the signature's atoms are the
native table's. Their consumer is the public law, in the slice of the operations that wait:
with a step's typing, `step_keeps_cell` (`src/Effect4/Laws/Step/Store.lean`) gives that one
`Ref.modify` of the step keeps the cell a member of the cell's type.

The statements establish no agreement with the model, no typing of a wrapper and nothing about
a target. The checker's typing of a step is not program admission. The cell's type is closed,
so each side condition of a record rule is decided by `rfl` or by `decide`. The proofs read
the checker's rule at each node, through the shared builder rules. The finite controls are in
`Test/Program/SemaphoreSteps.lean`.
-/

set_option autoImplicit false

namespace Effect4.Semaphore.Model

open Effect4.Program Effect4.Program.Authoring
open Effect4.Modules

/-! ## The types of the steps' replies -/

/-- A release's reply: the free count, and whether a waiter is enrolled. A pair, as the checker
normalizes a tuple of two. -/
def releaseReplyTy : Ty := .prod .nat .bool

/-- A visit's reply: the selected waiter's record, if any. -/
def visitReplyTy : Ty := .option Semaphore.waiterTy

/-! ## The two records: normal forms, reads, overwrites and a construction

Each is one application of a record rule at a closed record type
(`src/Effect4/Laws/Program/Typing/TermIntro.lean`). -/

theorem waiterTy_normal : Semaphore.waiterTy.normalize = Semaphore.waiterTy := rfl

theorem cellTy_normal : Semaphore.cellTy.normalize = Semaphore.cellTy := rfl

theorem cellFields_formed :
    Formation.check (Formation.sites false [] (.record Semaphore.cellFields)) = none := by
  decide

theorem waiter_stampTy : Record.fieldType false Semaphore.waiterTy "stamp" = some .nat :=
  Record.fieldType_normal waiterTy_normal rfl

/-- The initial value's construction answers the cell's type: the empty list of waiters is
below the declared list. -/
theorem empty_checkTy :
    Record.check Semaphore.cellFields ["permits", "taken", "waiters", "next"]
        [.nat, .nat, .list .never, .nat] =
      some Semaphore.cellTy := by
  have fits : Record.argumentsFit Semaphore.cellFields
      [("permits", Ty.nat), ("taken", Ty.nat), ("waiters", Ty.list .never), ("next", Ty.nat)] =
        true := by
    unfold Record.argumentsFit
    rw [Bool.and_eq_true]
    refine ⟨rfl, List.all_eq_true.mpr fun field member => ?_⟩
    simp only [Semaphore.cellFields, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact Ty.sub_refl _
    · exact Ty.sub_refl _
    · exact sub_nil_list _
    · exact Ty.sub_refl _
  unfold Record.check
  show (if _ then some (Ty.normalize (.record Semaphore.cellFields)) else none) = _
  have named : (["permits", "taken", "waiters", "next"] : List String).Nodup := by decide
  rw [ite_eq_left ⟨named, named, fits⟩]
  rfl

section Builders

variable {Op : Type} {sig : Signature Op} {env : Env} {path : List Nat} {types : List Ty}

/-! ## The cell's fields and overwrites, at a source of the cell's type -/

variable (atoms : sig.atomOf = nativeAtomTy)
include atoms

end Builders

/-! ## The initial value and the five steps, typed at every scope -/

/-- **The initial value has the cell's type**, at every total and in every scope. -/
@[semantics "store-typing" (requirement := R4)]
theorem empty_types {Op : Type} (sig : Signature Op) (atoms : sig.atomOf = nativeAtomTy)
    (permits : Nat) {env : Env} {path : List Nat} {types : List Ty} :
    TypesEach sig (Semaphore.empty permits) env path types Semaphore.cellTy :=
  fun _ => types_record cellFields_formed
    (.cons (types_nat permits true)
      (.cons (types_nat 0 true) (.cons (types_nilT atoms true) (.cons (types_nat 0 true) .nil))))
    empty_checkTy

/-- **The take step is typed at every scope.** The request's identity stands in the removal's
fold, so it is taken with its typed capture. The count and the hint stand outside every
fold. -/
@[semantics "store-typing" (requirement := R4)]
theorem takeStep_types {Op : Type} (sig : Signature Op) (atoms : sig.atomOf = nativeAtomTy)
    {needSrc idSrc hintSrc cellSrc : TermSrc} {env : Env} {path : List Nat} {types : List Ty}
    (depth : types.length = env.names.length)
    (typesNeed : TypesEach sig needSrc env path types .nat)
    (typesId : CapturedTy sig idSrc env path types idTy)
    (typesHint : TypesEach sig hintSrc env path types idTy)
    (typesCell : TypesEach sig cellSrc env path types Semaphore.cellTy) :
    TypesEach sig (Semaphore.takeStep needSrc idSrc hintSrc cellSrc) env path types
      (.prod .bool Semaphore.cellTy) :=
  Step.typed_of_normal sig atoms
    (Input.types_cons typesNeed (Input.types_cons typesId.atScope
      (Input.types_cons typesHint (Input.types_cons typesCell Input.types_nil))))
    Data.take rfl depth

/-- **The take-if-available step is typed at every scope.** No fold: each argument is typed at
the scope alone. -/
@[semantics "store-typing" (requirement := R4)]
theorem takeIfAvailableStep_types {Op : Type} (sig : Signature Op)
    (atoms : sig.atomOf = nativeAtomTy) {needSrc cellSrc : TermSrc} {env : Env}
    {path : List Nat} {types : List Ty}
    (typesNeed : TypesEach sig needSrc env path types .nat)
    (typesCell : TypesEach sig cellSrc env path types Semaphore.cellTy) :
    TypesEach sig (Semaphore.takeIfAvailableStep needSrc cellSrc) env path types
      (.prod .bool Semaphore.cellTy) :=
  Step.typed_of_normal sig atoms
    (Input.types_cons typesNeed (Input.types_cons typesCell Input.types_nil))
    Data.takeIfAvailable rfl

/-- **The release step is typed at every scope.** No fold. -/
@[semantics "store-typing" (requirement := R4)]
theorem releaseStep_types {Op : Type} (sig : Signature Op) (atoms : sig.atomOf = nativeAtomTy)
    {countSrc cellSrc : TermSrc} {env : Env} {path : List Nat} {types : List Ty}
    (typesCount : TypesEach sig countSrc env path types .nat)
    (typesCell : TypesEach sig cellSrc env path types Semaphore.cellTy) :
    TypesEach sig (Semaphore.releaseStep countSrc cellSrc) env path types
      (.prod releaseReplyTy Semaphore.cellTy) :=
  Step.typed_of_normal sig atoms
    (Input.types_cons typesCount (Input.types_cons typesCell Input.types_nil)) Data.release rfl

/-- **The visit step is typed at every scope.** The cursor and the cell's own source stand in
the fold's body, so each is taken with its typed capture. -/
@[semantics "store-typing" (requirement := R4)]
theorem visitStep_types {Op : Type} (sig : Signature Op) (atoms : sig.atomOf = nativeAtomTy)
    {cursorSrc cellSrc : TermSrc} {env : Env} {path : List Nat} {types : List Ty}
    (depth : types.length = env.names.length)
    (typesCursor : CapturedTy sig cursorSrc env path types .nat)
    (typesCell : CapturedTy sig cellSrc env path types Semaphore.cellTy) :
    TypesEach sig (Semaphore.visitStep cursorSrc cellSrc) env path types
      (.prod visitReplyTy Semaphore.cellTy) :=
  Step.typed_of_normal sig atoms
    (Input.types_cons typesCursor.atScope (Input.types_cons typesCell.atScope Input.types_nil))
    Data.visit rfl depth

/-- **The withdrawal is typed at every scope.** The request's identity stands in the removal's
fold. -/
@[semantics "store-typing" (requirement := R4)]
theorem withdrawStep_types {Op : Type} (sig : Signature Op) (atoms : sig.atomOf = nativeAtomTy)
    {idSrc cellSrc : TermSrc} {env : Env} {path : List Nat} {types : List Ty}
    (depth : types.length = env.names.length)
    (typesId : CapturedTy sig idSrc env path types idTy)
    (typesCell : TypesEach sig cellSrc env path types Semaphore.cellTy) :
    TypesEach sig (Semaphore.withdrawStep idSrc cellSrc) env path types
      (.prod .unit Semaphore.cellTy) :=
  Step.typed_of_normal sig atoms
    (Input.types_cons typesId.atScope (Input.types_cons typesCell Input.types_nil))
    Data.withdraw rfl depth

end Effect4.Semaphore.Model
