import Effect4.Library.Pool.Steps
import Effect4.Laws.Step
import Effect4.Library.Pool.Data
import Effect4.Laws.Library.Pool.Data
import Effect4.Laws.Step.Checking
import Effect4.Laws.Auto.Obligations
import Effect4.Laws.Auto.Semantics

/-!
# The typing of Pool's cell and of its six steps (decisions rows 257, 267 and 276)

The module is `src/Effect4/Library/Pool/`: the cell (`Cell.lean`) and the step terms
(`Steps.lean`). This file states that the checker types the initial value and each step at the
cell's type, at every scope of names, for every resource type that is its own normal form.

Each statement is in the shape of the Queue's and of Semaphore's general forms
(`src/Effect4/Laws/Library/Queue/Typing.lean`,
`src/Effect4/Laws/Library/Semaphore/Typing.lean`). For every caller's terms that have the
arguments' types, the step has the type of the pair of its reply and the cell. A caller's term
that stands in a fold's body keeps its type under the fold's two binders: that is a premise
(`CapturedTy`, `src/Effect4/Laws/Step/Checking.lean`).

| Statement | The step's type | A caller's term under a fold |
| --- | --- | --- |
| `initial_types` | the cell's type | none |
| `leaseStep_types` | the pair of `[a Boolean, an option of an item]` and the cell | the identity, and the cell's own source |
| `returnStep_types` | the pair of `[a Boolean, a Boolean]` and the cell | the item's stamp and the lease's stamp |
| `selectStep_types` | the pair of a list of waiters and the cell | none: the step folds nothing |
| `withdrawStep_types` | the pair of nothing and the cell | the identity |
| `closeStep_types` | the pair of `[a Boolean, a number]` and the cell | none |
| `drainStep_types` | the pair of a Boolean and the cell | the identity |

Placement. Concept `store-typing`, requirement R4: each is a part of the proposed claim
`pool-profile-preserved`, on the side of the cell's type. Reach: the checker's `argTy` on the
step's tree under each literal flag, at every scope; the signature's atoms are the native
table's; the resource's type is its own normal form. Their consumer is the public law, in the
slice of the public operations: with a step's typing, `step_keeps_cell`
(`src/Effect4/Laws/Step/Store.lean`) gives that one `Ref.modify` of the step keeps the cell a
member of the cell's type.

The statements establish no agreement with the model, no typing of a wrapper and nothing about
a target. The checker's typing of a step is not program admission. The proofs read the
checker's rule at each node, through the shared builder rules. The lease's two folds over the
items read the front idle stamp in their bodies, by a fold of its own: its rule is applied
under the outer fold's binders (`types_headStamp`, `depth_under`). The finite controls are in
`Test/Program/PoolSteps.lean`.
-/

set_option autoImplicit false

namespace Effect4.Pool.Model

open Effect4.Program Effect4.Program.Authoring
open Effect4.Modules

/-- **A resource type that the checker types in a cell.** It is its own normal form, so the
cell's type at it is the type that the checker answers. The two record declarations that hold
it are formed: an item's and the cell's (`Formation.check`,
`src/Effect4/Program/Formation.lean`). The six steps construct no item and no cell, so their
typing takes the normal form alone. -/
structure ResourceTy (A : Ty) : Prop where
  canonical : A.normalize = A
  item : Formation.check (Formation.sites false [] (.record (Pool.itemFields A))) = none
  cell : Formation.check (Formation.sites false [] (.record (Pool.cellFields A))) = none

instance (A : Ty) : Decidable (ResourceTy A) :=
  decidable_of_iff
    (A.normalize = A ∧
      Formation.check (Formation.sites false [] (.record (Pool.itemFields A))) = none ∧
      Formation.check (Formation.sites false [] (.record (Pool.cellFields A))) = none)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.canonical, h.item, h.cell⟩⟩

/-! ## The types of the steps' replies -/

/-- A lease's reply: whether the pool refused, and the leased item's record, if any. A pair, as
the checker normalizes a tuple of two. -/
def leaseReplyTy (A : Ty) : Ty := .prod .bool (.option (Pool.itemTy A))

/-- A return's reply: whether the lease returned, and whether a wake is owed. -/
def returnReplyTy : Ty := .prod .bool .bool

theorem returnReplyTy_normal : returnReplyTy.normalize = returnReplyTy :=
  Ty.normalize_prod_canonical rfl rfl rfl rfl

/-- A selection's reply: the selected waiters' records. -/
def selectReplyTy : Ty := .list Pool.waiterTy

/-- The reply of the close's first step: whether it began the close, and the count of the
waiters. -/
def closeReplyTy : Ty := .prod .bool .nat

/-! ## The three records: normal forms, reads, overwrites and constructions

Each is one application of a record rule at a record type in normal form
(`src/Effect4/Laws/Program/Typing/TermIntro.lean`). A waiter's type is closed. An item's and the
cell's hold the resource's type, so their normal forms take its normal form. -/

theorem waiterTy_normal : Pool.waiterTy.normalize = Pool.waiterTy := rfl

section Records

variable {A : Ty} (canonical : A.normalize = A)
include canonical

theorem itemTy_normal : (Pool.itemTy A).normalize = Pool.itemTy A := by
  show Ty.normalize (.record _) = _
  rw [Ty.normalize_record]
  show Ty.record [("borrowed", false, Ty.normalize .bool), ("lease", false, Ty.normalize .nat),
    ("resource", false, Ty.normalize A), ("stamp", false, Ty.normalize .nat)] = _
  rw [canonical]
  rfl

/-- An item's written declaration normalizes to an item's type. -/
theorem itemFields_normal : Ty.normalize (.record (Pool.itemFields A)) = Pool.itemTy A := by
  rw [Ty.normalize_record]
  show Ty.record [("borrowed", false, Ty.normalize .bool), ("lease", false, Ty.normalize .nat),
    ("resource", false, Ty.normalize A), ("stamp", false, Ty.normalize .nat)] = _
  rw [canonical]
  rfl

theorem cellTy_normal : (Pool.cellTy A).normalize = Pool.cellTy A := by
  show Ty.normalize (.record _) = _
  rw [Ty.normalize_record]
  show Ty.record [("available", false, Ty.normalize (.list .nat)),
    ("closing", false, Ty.normalize .bool),
    ("items", false, Ty.normalize (.list (Pool.itemTy A))), ("next", false, Ty.normalize .nat),
    ("waiters", false, Ty.normalize (.list Pool.waiterTy))] = _
  rw [Ty.normalize_list_canonical (itemTy_normal canonical)]
  rfl

/-- The cell's written declaration normalizes to the cell's type. -/
theorem cellFields_normal : Ty.normalize (.record (Pool.cellFields A)) = Pool.cellTy A := by
  rw [Ty.normalize_record]
  show Ty.record [("available", false, Ty.normalize (.list .nat)),
    ("closing", false, Ty.normalize .bool),
    ("items", false, Ty.normalize (.list (Pool.itemTy A))), ("next", false, Ty.normalize .nat),
    ("waiters", false, Ty.normalize (.list Pool.waiterTy))] = _
  rw [Ty.normalize_list_canonical (itemTy_normal canonical)]
  rfl

theorem leaseReplyTy_normal : (leaseReplyTy A).normalize = leaseReplyTy A :=
  Ty.normalize_prod_canonical rfl (Ty.normalize_option_canonical (itemTy_normal canonical)) rfl rfl

theorem item_stampTy : Record.fieldType false (Pool.itemTy A) "stamp" = some .nat :=
  Record.fieldType_normal (itemTy_normal canonical) rfl

theorem item_leaseTy : Record.fieldType false (Pool.itemTy A) "lease" = some .nat :=
  Record.fieldType_normal (itemTy_normal canonical) rfl

/-- An item's construction, each field at its declared type, answers an item's type. -/
theorem item_checkTy :
    Record.check (Pool.itemFields A) ["stamp", "resource", "borrowed", "lease"]
        [.nat, A, .bool, .nat] =
      some (Pool.itemTy A) := by
  rw [← itemFields_normal canonical]
  have named : (["stamp", "resource", "borrowed", "lease"] : List String).Nodup := by decide
  exact Record.check_declared (fields := Pool.itemFields A) named

/-- The initial value's construction answers the cell's type: the empty list of waiters is
below the declared list. -/
theorem initial_checkTy :
    Record.check (Pool.cellFields A) ["items", "available", "waiters", "closing", "next"]
        [.list (Pool.itemTy A), .list .nat, .list .never, .bool, .nat] =
      some (Pool.cellTy A) := by
  have fits : Record.argumentsFit (Pool.cellFields A)
      [("items", Ty.list (Pool.itemTy A)), ("available", Ty.list .nat),
        ("waiters", Ty.list .never), ("closing", Ty.bool), ("next", Ty.nat)] = true := by
    unfold Record.argumentsFit
    rw [Bool.and_eq_true]
    refine ⟨rfl, List.all_eq_true.mpr fun field member => ?_⟩
    simp only [Pool.cellFields, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact Ty.sub_refl _
    · exact Ty.sub_refl _
    · exact sub_nil_list _
    · exact Ty.sub_refl _
    · exact Ty.sub_refl _
  unfold Record.check
  show (if _ then some (Ty.normalize (.record (Pool.cellFields A))) else none) = _
  have named : (["items", "available", "waiters", "closing", "next"] : List String).Nodup := by
    decide
  rw [ite_eq_left ⟨named, named, fits⟩, cellFields_normal canonical]

end Records

section Builders

variable {Op : Type} {sig : Signature Op} {env : Env} {path : List Nat} {types : List Ty}
variable {A : Ty} (canonical : A.normalize = A)
include canonical

/-! ## The cell's fields and overwrites, at a source of the cell's type -/

variable (atoms : sig.atomOf = nativeAtomTy)
include atoms

/-! ## The passes, typed once -/

/-- `headStamp` reads the first idle stamp or zero through the native option operation.
The former fold-scope premise remains for source compatibility. -/
theorem types_headStamp {s : TermSrc} (depth : types.length = env.names.length)
    (hs : TypesEach sig s env path types (Pool.cellTy A)) :
    TypesEach sig (Pool.headStamp s) env path types .nat := by
  have _retainedScope := depth
  refine Step.typed (Γ := [Pool.cellTy A]) sig atoms (Input.types_cons hs Input.types_nil) (Data.headStamp A (.var (.here _ _))) ?_
  · have cellN : (Ty.record (Pool.cellRecord A)).normalize = Ty.record (Pool.cellRecord A) := cellTy_normal canonical
    have itemN : (Ty.record (Pool.itemRecord A)).normalize = Ty.record (Pool.itemRecord A) := itemTy_normal canonical
    have cellAliasN := cellTy_normal canonical
    have itemAliasN := itemTy_normal canonical
    have replyN := leaseReplyTy_normal canonical
    dsimp only [Step.Lists.headOr, Step.Lists.filterMap, Step.Lists.filterMapWith, Step.Lists.map, Step.Lists.mapWith, Step.Lists.filter, Step.Lists.removeBy, Step.Lists.any, Step.Lists.withAccumulator, Step.rename, Step.renameAlg, Step.renamedFields, Step.Facts, Step.cata, Step.cataFields, Step.factsAlg, FieldResults.All, Data.lease, Data.giveBack, Data.drain, Data.withdraw, Data.enrolled, Data.mkWaiter, Data.withdrawn, Data.removed, Data.marked, Data.leasedOf, Data.headStamp, Data.leasedAs, Data.holds, Data.heldBy, Data.freed, Data.outstanding, Data.noItem, Pool.waiterRecord]
    aesop (add safe apply [Ty.normalize_prod_canonical, Ty.normalize_list_canonical,
      Ty.normalize_option_canonical])

end Builders

/-! ## The initial value's items and stamps

The initial value writes its two lists out from the resources, with no fold
(`Pool.itemsFrom`, `Pool.stampsFrom`, `src/Effect4/Library/Pool/Cell.lean`). -/

section Initial

variable {Op : Type} {sig : Signature Op} {env : Env} {path : List Nat} {types : List Ty}
variable {A : Ty}

/-- An idle item's record, built from a stamp and a resource. -/
theorem types_mkItem (resource : ResourceTy A) {stamp value : TermSrc}
    (hstamp : TypesEach sig stamp env path types .nat)
    (hvalue : TypesEach sig value env path types A) :
    TypesEach sig (Pool.mkItem A stamp value) env path types (Pool.itemTy A) :=
  fun _ => types_record resource.item
    (.cons (hstamp true)
      (.cons (hvalue true) (.cons (types_bool false true) (.cons (types_nat 0 true) .nil))))
    (item_checkTy resource.canonical)

/-- Each item of the initial value has an item's type. -/
theorem types_itemsFrom (resource : ResourceTy A) : ∀ (stamp : Nat) (resources : List TermSrc),
    (∀ r ∈ resources, TypesEach sig r env path types A) →
      ∀ x ∈ Pool.itemsFrom A stamp resources, TypesEach sig x env path types (Pool.itemTy A)
  | _, [], _, _, member => absurd member List.not_mem_nil
  | stamp, r :: rest, each, x, member => by
    rcases List.mem_cons.mp member with rfl | tail
    · exact types_mkItem resource (types_nat stamp) (each r List.mem_cons_self)
    · exact types_itemsFrom resource (stamp + 1) rest
        (fun r' inside => each r' (List.mem_cons_of_mem r inside)) x tail

/-- Each stamp of the initial value is a number. -/
theorem types_stampsFrom : ∀ (stamp : Nat) (resources : List TermSrc),
    ∀ x ∈ Pool.stampsFrom stamp resources, TypesEach sig x env path types .nat
  | _, [], _, member => absurd member List.not_mem_nil
  | stamp, _ :: rest, x, member => by
    rcases List.mem_cons.mp member with rfl | tail
    · exact types_nat stamp
    · exact types_stampsFrom (stamp + 1) rest x tail

theorem itemsFrom_ne_nil (A : Ty) (stamp : Nat) :
    ∀ {resources : List TermSrc}, resources ≠ [] → Pool.itemsFrom A stamp resources ≠ []
  | [], nonempty => absurd rfl nonempty
  | _ :: _, _ => List.cons_ne_nil _ _

theorem stampsFrom_ne_nil (stamp : Nat) :
    ∀ {resources : List TermSrc}, resources ≠ [] → Pool.stampsFrom stamp resources ≠ []
  | [], nonempty => absurd rfl nonempty
  | _ :: _, _ => List.cons_ne_nil _ _

end Initial

/-! ## The initial value and the six steps, typed at every scope -/

/-- **The initial value has the cell's type**, at every list of at least one resource and in
every scope, where each resource has the resource's type under each literal flag. The size is
at least 1 (decisions row 267): the two lists of an empty pool would have the empty element
type. -/
@[semantics "store-typing" (requirement := R4)]
theorem initial_types {Op : Type} (sig : Signature Op) (atoms : sig.atomOf = nativeAtomTy)
    {A : Ty} (resource : ResourceTy A) {resources : List TermSrc} (nonempty : resources ≠ [])
    {env : Env} {path : List Nat} {types : List Ty}
    (typesEach : ∀ r ∈ resources, TypesEach sig r env path types A) :
    TypesEach sig (Pool.initial A resources) env path types (Pool.cellTy A) :=
  fun _ => types_record resource.cell
    (.cons
      (types_listOf atoms (itemTy_normal resource.canonical) (itemsFrom_ne_nil A 0 nonempty)
        (types_itemsFrom resource 0 resources typesEach) true)
      (.cons
        (types_listOf atoms rfl (stampsFrom_ne_nil 0 nonempty) (types_stampsFrom 0 resources)
          true)
        (.cons (types_nilT atoms true)
          (.cons (types_bool false true) (.cons (types_nat 0 true) .nil)))))
    (initial_checkTy resource.canonical)

set_option maxHeartbeats 800000 in
/-- **The lease step is typed at every scope.** The request's identity stands in the removal's
fold, and the cell's own source stands in the two folds over the items, so each is taken with
its typed capture. The hint stands outside every fold. -/
@[semantics "store-typing" (requirement := R4)]
theorem leaseStep_types {Op : Type} (sig : Signature Op) (atoms : sig.atomOf = nativeAtomTy)
    {A : Ty} (canonical : A.normalize = A) {idSrc hintSrc cellSrc : TermSrc} {env : Env}
    {path : List Nat} {types : List Ty} (depth : types.length = env.names.length)
    (typesId : CapturedTy sig idSrc env path types idTy)
    (typesHint : TypesEach sig hintSrc env path types idTy)
    (typesCell : CapturedTy sig cellSrc env path types (Pool.cellTy A)) :
    TypesEach sig (Pool.leaseStep idSrc hintSrc cellSrc) env path types
      (.prod (leaseReplyTy A) (Pool.cellTy A)) := by
  refine Step.typed (Γ := Data.leaseΓ A) sig atoms (Input.types_cons typesId.atScope (Input.types_cons typesHint (Input.types_cons typesCell.atScope Input.types_nil))) (Data.lease A) ?_ depth
  · clear typesId typesHint typesCell atoms depth
    have cellN : (Ty.record (Pool.cellRecord A)).normalize = Ty.record (Pool.cellRecord A) := cellTy_normal canonical
    have itemN : (Ty.record (Pool.itemRecord A)).normalize = Ty.record (Pool.itemRecord A) := itemTy_normal canonical
    have cellAliasN := cellTy_normal canonical
    have itemAliasN := itemTy_normal canonical
    have replyN := leaseReplyTy_normal canonical
    dsimp only [Step.Lists.headOr, Step.Lists.filterMap, Step.Lists.filterMapWith, Step.Lists.map, Step.Lists.mapWith, Step.Lists.filter, Step.Lists.removeBy, Step.Lists.any, Step.Lists.withAccumulator, Step.rename, Step.renameAlg, Step.renamedFields, Step.Facts, Step.cata, Step.cataItems, ItemResults.All, tupleFacts, Step.cataFields, Step.factsAlg, FieldResults.All, Data.lease, Data.giveBack, Data.drain, Data.withdraw, Data.enrolled, Data.mkWaiter, Data.withdrawn, Data.removed, Data.marked, Data.leasedOf, Data.headStamp, Data.leasedAs, Data.holds, Data.heldBy, Data.freed, Data.outstanding, Data.noItem, Pool.waiterRecord]
    aesop (add safe apply [Ty.normalize_prod_canonical, Ty.normalize_list_canonical,
      Ty.normalize_option_canonical])

/-- **The return step is typed at every scope.** The item's stamp and the lease's stamp stand
in the two folds over the items, so each is taken with its typed capture. -/
@[semantics "store-typing" (requirement := R4)]
theorem returnStep_types {Op : Type} (sig : Signature Op) (atoms : sig.atomOf = nativeAtomTy)
    {A : Ty} (canonical : A.normalize = A) {itemSrc leaseSrc cellSrc : TermSrc} {env : Env}
    {path : List Nat} {types : List Ty} (depth : types.length = env.names.length)
    (typesItem : CapturedTy sig itemSrc env path types .nat)
    (typesLease : CapturedTy sig leaseSrc env path types .nat)
    (typesCell : TypesEach sig cellSrc env path types (Pool.cellTy A)) :
    TypesEach sig (Pool.returnStep itemSrc leaseSrc cellSrc) env path types
      (.prod returnReplyTy (Pool.cellTy A)) := by
  refine Step.typed (Γ := Data.returnΓ A) sig atoms (Input.types_cons typesItem.atScope (Input.types_cons typesLease.atScope (Input.types_cons typesCell Input.types_nil))) (Data.giveBack A) ?_ depth
  · have cellN : (Ty.record (Pool.cellRecord A)).normalize = Ty.record (Pool.cellRecord A) := cellTy_normal canonical
    have itemN : (Ty.record (Pool.itemRecord A)).normalize = Ty.record (Pool.itemRecord A) := itemTy_normal canonical
    have cellAliasN := cellTy_normal canonical
    have itemAliasN := itemTy_normal canonical
    have replyN := leaseReplyTy_normal canonical
    dsimp only [Step.Lists.headOr, Step.Lists.filterMap, Step.Lists.filterMapWith, Step.Lists.map, Step.Lists.mapWith, Step.Lists.filter, Step.Lists.removeBy, Step.Lists.any, Step.Lists.withAccumulator, Step.rename, Step.renameAlg, Step.renamedFields, Step.Facts, Step.cata, Step.cataItems, ItemResults.All, tupleFacts, Step.cataFields, Step.factsAlg, FieldResults.All, Data.lease, Data.giveBack, Data.drain, Data.withdraw, Data.enrolled, Data.mkWaiter, Data.withdrawn, Data.removed, Data.marked, Data.leasedOf, Data.headStamp, Data.leasedAs, Data.holds, Data.heldBy, Data.freed, Data.outstanding, Data.noItem, Pool.waiterRecord]
    aesop (add safe apply [Ty.normalize_prod_canonical, Ty.normalize_list_canonical,
      Ty.normalize_option_canonical])

/-- **The selection step is typed at every scope.** No fold: each argument is typed at the
scope alone. -/
@[semantics "store-typing" (requirement := R4)]
theorem selectStep_types {Op : Type} (sig : Signature Op) (atoms : sig.atomOf = nativeAtomTy)
    {A : Ty} (canonical : A.normalize = A) {countSrc cellSrc : TermSrc} {env : Env}
    {path : List Nat} {types : List Ty}
    (typesCount : TypesEach sig countSrc env path types .nat)
    (typesCell : TypesEach sig cellSrc env path types (Pool.cellTy A)) :
    TypesEach sig (Pool.selectStep countSrc cellSrc) env path types
      (.prod selectReplyTy (Pool.cellTy A)) :=
  have normal := cellTy_normal canonical
  Step.typed sig atoms (Input.types_cons typesCount (Input.types_cons typesCell Input.types_nil))
    (Data.select A) ⟨⟨⟨normal, trivial⟩, trivial⟩, normal, trivial, ⟨normal, trivial⟩, trivial⟩

/-- **The withdrawal is typed at every scope.** The request's identity stands in the removal's
fold. -/
@[semantics "store-typing" (requirement := R4)]
theorem withdrawStep_types {Op : Type} (sig : Signature Op) (atoms : sig.atomOf = nativeAtomTy)
    {A : Ty} (canonical : A.normalize = A) {idSrc cellSrc : TermSrc} {env : Env}
    {path : List Nat} {types : List Ty} (depth : types.length = env.names.length)
    (typesId : CapturedTy sig idSrc env path types idTy)
    (typesCell : TypesEach sig cellSrc env path types (Pool.cellTy A)) :
    TypesEach sig (Pool.withdrawStep idSrc cellSrc) env path types
      (.prod .unit (Pool.cellTy A)) := by
  refine Step.typed (Γ := Data.withdrawΓ A) sig atoms (Input.types_cons typesId.atScope (Input.types_cons typesCell Input.types_nil)) (Data.withdraw A) ?_ depth
  · have cellN : (Ty.record (Pool.cellRecord A)).normalize = Ty.record (Pool.cellRecord A) := cellTy_normal canonical
    have itemN : (Ty.record (Pool.itemRecord A)).normalize = Ty.record (Pool.itemRecord A) := itemTy_normal canonical
    have cellAliasN := cellTy_normal canonical
    have itemAliasN := itemTy_normal canonical
    have replyN := leaseReplyTy_normal canonical
    dsimp only [Step.Lists.headOr, Step.Lists.filterMap, Step.Lists.filterMapWith, Step.Lists.map, Step.Lists.mapWith, Step.Lists.filter, Step.Lists.removeBy, Step.Lists.any, Step.Lists.withAccumulator, Step.rename, Step.renameAlg, Step.renamedFields, Step.Facts, Step.cata, Step.cataFields, Step.factsAlg, FieldResults.All, Data.lease, Data.giveBack, Data.drain, Data.withdraw, Data.enrolled, Data.mkWaiter, Data.withdrawn, Data.removed, Data.marked, Data.leasedOf, Data.headStamp, Data.leasedAs, Data.holds, Data.heldBy, Data.freed, Data.outstanding, Data.noItem, Pool.waiterRecord]
    aesop (add safe apply [Ty.normalize_prod_canonical, Ty.normalize_list_canonical,
      Ty.normalize_option_canonical])

/-- **The close's first step is typed at every scope.** No fold. -/
@[semantics "store-typing" (requirement := R4)]
theorem closeStep_types {Op : Type} (sig : Signature Op) (atoms : sig.atomOf = nativeAtomTy)
    {A : Ty} (canonical : A.normalize = A) {cellSrc : TermSrc} {env : Env} {path : List Nat}
    {types : List Ty} (typesCell : TypesEach sig cellSrc env path types (Pool.cellTy A)) :
    TypesEach sig (Pool.closeStep cellSrc) env path types (.prod closeReplyTy (Pool.cellTy A)) :=
  have normal := cellTy_normal canonical
  Step.typed sig atoms (Input.types_cons typesCell Input.types_nil) (Data.close A)
    ⟨⟨⟨rfl, rfl, rfl, rfl⟩, ⟨normal, trivial⟩, ⟨normal, trivial⟩⟩, normal, trivial, trivial⟩

/-- **The closer's step is typed at every scope** (decisions row 276, point 2). The closer's
identity stands in the removal's fold, so it is taken with its typed capture. The hint and the
cell's own source stand outside every fold that reads a caller's term. -/
@[semantics "store-typing" (requirement := R4)]
theorem drainStep_types {Op : Type} (sig : Signature Op) (atoms : sig.atomOf = nativeAtomTy)
    {A : Ty} (canonical : A.normalize = A) {idSrc hintSrc cellSrc : TermSrc} {env : Env}
    {path : List Nat} {types : List Ty} (depth : types.length = env.names.length)
    (typesId : CapturedTy sig idSrc env path types idTy)
    (typesHint : TypesEach sig hintSrc env path types idTy)
    (typesCell : TypesEach sig cellSrc env path types (Pool.cellTy A)) :
    TypesEach sig (Pool.drainStep idSrc hintSrc cellSrc) env path types
      (.prod .bool (Pool.cellTy A)) := by
  refine Step.typed (Γ := Data.leaseΓ A) sig atoms (Input.types_cons typesId.atScope (Input.types_cons typesHint (Input.types_cons typesCell Input.types_nil))) (Data.drain A) ?_ depth
  · have cellN : (Ty.record (Pool.cellRecord A)).normalize = Ty.record (Pool.cellRecord A) := cellTy_normal canonical
    have itemN : (Ty.record (Pool.itemRecord A)).normalize = Ty.record (Pool.itemRecord A) := itemTy_normal canonical
    have cellAliasN := cellTy_normal canonical
    have itemAliasN := itemTy_normal canonical
    have replyN := leaseReplyTy_normal canonical
    dsimp only [Step.Lists.headOr, Step.Lists.filterMap, Step.Lists.filterMapWith, Step.Lists.map, Step.Lists.mapWith, Step.Lists.filter, Step.Lists.removeBy, Step.Lists.any, Step.Lists.withAccumulator, Step.rename, Step.renameAlg, Step.renamedFields, Step.Facts, Step.cata, Step.cataFields, Step.factsAlg, FieldResults.All, Data.lease, Data.giveBack, Data.drain, Data.withdraw, Data.enrolled, Data.mkWaiter, Data.withdrawn, Data.removed, Data.marked, Data.leasedOf, Data.headStamp, Data.leasedAs, Data.holds, Data.heldBy, Data.freed, Data.outstanding, Data.noItem, Pool.waiterRecord]
    aesop (add safe apply [Ty.normalize_prod_canonical, Ty.normalize_list_canonical,
      Ty.normalize_option_canonical])

end Effect4.Pool.Model
