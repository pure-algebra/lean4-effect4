import Effect4.Laws.Program.Member

import Effect4.Laws.Program.Typed.Validity
import Effect4.Laws.Program.Handles.Layer
import Effect4.Laws.Program.Typed.RecordValues
import Effect4.Laws.Program.Typed.MapValues
import Effect4.Program.Provision
import Effect4.Program.FoldOf
import Effect4.Laws.Program.Signature
import Effect4.Program.TyClasses
import Effect4.Program.Bounds
import Effect4.Laws.Program.Bounds
import Effect4.Laws.Program.Eliminators
import Effect4.Laws.Machine.Integers

/-!
# Value membership in a typed world

`Fits w value type` follows the value encoding and checks capability declarations at each
handle leaf. A union uses one branch for both shape and declarations; products, results,
exits and fiber snapshots retain the declarations of their components.

A handle arm compares its declaration in the checker's order `Ty.subN` (both sides normalized):
invariant handles use it in both directions (`Equiv`), the covariant fiber handle in one. That
is row 96's D1 as amended by row 137: "exactly the declared type" means equal normal forms
(`Ty.subN_equiv_iff`), so membership is invariant under normalization (`fits_normalize`) and
closed under the checker's order and its join (`fits_subN`, `fits_join_left`,
`fits_join_right`); with the raw order it was neither (`E4-TYPED-CE-009`). The native cell and
deferred spellings require declarations at `nat` and `(nat, nat)`. `Live` reads the world's
declaration tables, and `unknown` requires `Live`. These are the D1–D4 rulings of decision
row 96.

The fold and laws belong here, below admission, so they depend on no retired value judgment.
The runtime admission check remains separate.
-/

set_option autoImplicit false

namespace Effect4.Program.Typed
open Effect4.Machine Effect4.Program.Sched

/-- Invariance in the checker's order: subtyping both ways after normalizing, which is equality
of normal forms (`Ty.subN_equiv_iff`). -/
def Equiv (declared t : Ty) : Prop := Ty.subN declared t = true ∧ Ty.subN t declared = true

/-- A cell declared at a type related to `t` by subtyping in both directions. -/
def RefDeclared (w : World) (key : RefKey) (t : Ty) : Prop :=
  ∃ t', w.Ρ key = some t' ∧ Equiv t' t

/-- A deferred declared at columns related to `(a, e)` by subtyping in both directions. -/
def PromiseDeclared (w : World) (key : DeferredKey) (a e : Ty) : Prop :=
  ∃ a' e', w.«Π» key = some (a', e') ∧ Equiv a' a ∧ Equiv e' e

/-- A fiber declared at a type below `(a, e)` in the checker's order: the fiber handle is
covariant. -/
def FiberDeclared (w : World) (id : FiberId) (a e : Ty) : Prop :=
  ∃ fty, w.Γ id = some fty ∧ Ty.subN fty.answer a = true ∧ Ty.subN fty.error e = true

/-- The column a handle frame of kind `kind` at `index` is read in: a cell, deferred or fiber the
world declares, a scope or memo map the world's store holds, an external it has allocated. An
unregistered byte is no capability. -/
def KindLive (w : World) (index : Nat) : Option HandleKind → Prop
  | some .cell => (w.Ρ ⟨index⟩).isSome = true
  | some .promise => (w.«Π» ⟨index⟩).isSome = true
  | some .fiber => (w.Γ ⟨index⟩).isSome = true
  | some .scope => ScopeLive w index
  | some .memoMap => MemoLive w ⟨index⟩
  | some .external => index < w.state.externals.allocated.length
  | none => False

/-- **Capability membership** (finding F-WF, owner's ruling 2026-10-02: membership at `unknown` is
validity): every raw handle frame of the value (`Store.Val.handles`, unregistered bytes included)
is live in its kind's column (`KindLive`). Cells, deferreds and fibers are read in the declaration
tables, as allocation posts supply them; with the store's forward bounds (`CellsTyped.heap`,
`.promises`) this is the store's validity (`live_validIn`), which `Stores.WF` asks of every stored
value and closing exit. Before the ruling only the registered cell, deferred and fiber frames
were read (`Val.keys`), so `.handle 255 7` fit `unknown` (`E4-TYPED-CE-040`). -/
def Live (w : World) (v : Val) : Prop :=
  ∀ h ∈ Store.Val.handles v, KindLive w h.2 (HandleKind.ofByte? h.1)

/-- The reserved and external handle spellings (`Val.hasTy`'s `.handle` arm). A cell or a
promise fits no spelling: it fits `refOf _` or `deferredOf _ _` at its declaration (the state
plan's T3a; decisions row 96 D2 retired). A scope handle names a scope the world's store holds
(`ScopeLive`, decisions rows 139 and 156), as the external arm reads its table. -/
def HandleFits (w : World) (kind : UInt8) (index : Nat) (target : String) : Prop :=
  match HandleKind.ofByte? kind with
  | some .scope => target = Ty.scopeTarget ∧ ScopeLive w index
  -- a memo map is read through a guard, so its handle has its own type; it names a memo map the
  -- world's store holds (decisions row 187, amended 2026-10-02 by finding F-WF: capability
  -- membership reads presence for every kind; memo maps are never removed, `Stores.le`)
  | some .memoMap => target = Ty.memoMapTarget ∧ MemoLive w ⟨index⟩
  | some .external => externalHandleTarget target = true ∧
      w.state.externals.allocated[index]? = some target
  | _ => False

/-- Membership at a service's static type (decision row 90): the service table's types are
scalars, non-context handles and a cell (`nativeServiceTypes`, `nativeReservedServiceTypes`), so
this needs no recursion: a cell reads its declaration at its argument and never recurses into it.
`flatFits_fits` connects it to `Fits`. -/
def FlatFits (w : World) (v : Val) : Ty → Prop
  | .unit => match v with | .unit => True | _ => False
  | .nat => match v with | .nat _ => True | _ => False
  | .bool => match v with | .bool _ => True | _ => False
  | .string => match v with | .str _ => True | _ => False
  | .handle target =>
    match v with | .handle kind index => HandleFits w kind index target | _ => False
  | .refOf t => match v with | Value.cell index => RefDeclared w ⟨index⟩ t | _ => False
  | _ => False

/-- A context's services fit their keys' static types, read off the world's static service
table (shape A, decisions row 112), and every service value the context holds, declared key or
not, is live (finding F-CTX: so the context itself is live, `Val.handles_context`, and
`getContext`'s answer fits the context handle). -/
def ServicesFit (w : World) (services : Env.Ctx) : Prop :=
  (∀ key sv sty, services.getV key = some sv → w.serviceTy key = some sty →
    FlatFits w sv sty) ∧ ∀ e ∈ services.entries, Live w e.valueVal

/-- The liveness half of `ServicesFit` from the entries' raw handles. -/
theorem entriesLive_of_flatMap {w : World} {es : List (Env.Service Env.ValU)}
    (h : ∀ x ∈ es.flatMap (fun e => Store.Val.handles e.valueVal),
      KindLive w x.2 (HandleKind.ofByte? x.1)) :
    ∀ e ∈ es, Live w e.valueVal :=
  fun e he x hx => h x (List.mem_flatMap.mpr ⟨e, he, hx⟩)

/-- …and back. -/
theorem flatMap_live {w : World} {es : List (Env.Service Env.ValU)}
    (h : ∀ e ∈ es, Live w e.valueVal) :
    ∀ x ∈ es.flatMap (fun e => Store.Val.handles e.valueVal),
      KindLive w x.2 (HandleKind.ofByte? x.1) := by
  intro x hx
  obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp hx
  exact h e he x hxe

/-- A context whose services fit is live: the value contains only their raw handles.
The typed context reader and provider use this liveness premise. -/
theorem live_context_of_servicesFit {w : World} {ctx : Ctx} (h : ServicesFit w ctx.services) :
    Live w (Val.context ctx) := fun x hx =>
  flatMap_live h.2 x (by rw [Val.handles_context] at hx; exact hx)

/-- The right-biased merge keeps every declared service at its actual carrier.
The provider's context transition and the layer merge use this fact. -/
theorem servicesFit_merge {w : World} {a b : Env.Ctx} (ha : ServicesFit w a)
    (hb : ServicesFit w b) : ServicesFit w (a.merge b) := by
  refine ⟨fun key sv sty hget hty => ?_, entriesLive_of_flatMap fun x hx => ?_⟩
  · rw [Env.Context.getV_merge] at hget
    cases hbk : b.getV key with
    | some x =>
      rw [hbk] at hget
      cases hget
      exact hb.1 key _ sty hbk hty
    | none =>
      rw [hbk] at hget
      exact ha.1 key sv sty hget hty
  · rcases List.mem_append.mp (Env.Context.rawHandles_merge a b hx) with h | h
    · exact flatMap_live ha.2 x h
    · exact flatMap_live hb.2 x h

/-- The empty map's services fit vacuously (`Context.empty()`, `Layer.ts:1515`). -/
theorem servicesFit_empty (w : World) : ServicesFit w Env.Context.empty := by
  refine ⟨fun key sv sty hget _ => ?_, fun e he => by cases he⟩
  rw [Env.Context.getV_empty] at hget
  cases hget

/-- Adding a live service keeps every service value live (`Context.add`, `Map.set`). -/
theorem entriesLive_addV {w : World} {s : Env.Ctx} {key : ServiceKey} {v : Val} (hv : Live w v)
    (hs : ∀ e ∈ s.entries, Live w e.valueVal) :
    ∀ e ∈ (s.addV key v).entries, Live w e.valueVal := by
  apply entriesLive_of_flatMap
  intro x hx
  rcases List.mem_append.mp (Env.Context.flatMap_setEntries_subset
      (fun e => Store.Val.handles e.valueVal) key v s.entries hx) with new | old
  · exact hv x new
  · exact flatMap_live hs x old

/-- No reason of a cause dies with a defect of the machine (`machineDie`): a wrong shape, an
unimplemented arm or a missing service, the defects a checked closed program never produces
(decisions rows 107 and 117; `NoShapeDefect`'s failure arm, `Typed/Admission.lean`, is this
predicate, `noShapeDefect_failure_iff`). Admission of a host failure refuses the
first two only (row 191). Membership at an exit type reads it (row 152), so an exit carried as a
value keeps the exclusion its typed position had. -/
def ShapeFree (c : CauseV) : Prop :=
  ∀ r ∈ c.reasons, machineDie r = false

/-- **What the world asks at a capability head**, beside the shape. The handle arms read the
world's declaration tables; `unknown` requires declared liveness; a context's services fit their
carriers. At an exit type the encoded cause is also shape-free (`ShapeFree`, decisions row 152): a
reified exit fits `Exit<A, E>` exactly when the exit has `ExitOk`'s base membership and the
exclusion of the machine's defects. A mask's saved state has one frame of its own
(`Value.savedMask`, decisions row 244): it fits the reserved target `Ty.maskRestoreTarget` and no
other type but `unknown`, and nothing else
fits that target (`fits_maskRestore_iff`). -/
def Capability (w : World) (v : Val) : Ty → Prop
  | .handle target =>
    match v with
    | .handle kind index => HandleFits w kind index target
    | Value.savedMask (.bool _) => target = Ty.maskRestoreTarget
    | _ => target = Ty.contextTarget ∧
        ∃ ctx, Val.context? v = some ctx ∧ ServicesFit w ctx.services ∧ Live w v
  | .fiberOf a e =>
    match v with
    | Value.fiber index => FiberDeclared w ⟨index⟩ a e
    | _ => False
  | .refOf t =>
    match v with
    | Value.cell index => RefDeclared w ⟨index⟩ t
    | _ => False
  | .deferredOf a e =>
    match v with
    | Value.promise index => PromiseDeclared w ⟨index⟩ a e
    | _ => False
  | .unknown => Live w v
  | .contextOf keys =>
    ∃ ctx, Val.context? v = some ctx ∧ ctx.services.Satisfies keys ∧
      ServicesFit w ctx.services ∧ Live w v ∧
      ∀ key ∈ keys.elems, ∃ carrier value,
        w.serviceTy key = some carrier ∧ ctx.services.getV key = some value ∧
          FlatFits w value carrier
  | .exitOf _ _ => ∀ c, Val.cause? v = some c → ShapeFree c
  | _ => True

/-- The world as a reading of membership: its declaration table, its allocation table, and what it
asks at a capability head. -/
abbrev World.reading (w : World) : Reading :=
  ⟨w.types, w.state.externals.allocated, Capability w⟩

/-- **Membership in a typed world** (the audit's D3): the one judgment (`MemberAt`) at the world's
reading. A value fits a declared name only through a finite derivation. -/
abbrev Fits (w : World) (v : Val) (t : Ty) : Prop := MemberAt w.reading v t

/-- The cause judgment, at an error column. -/
abbrev FitsCause (w : World) (errTy : Ty) (c : CauseV) : Prop :=
  CauseFits (fun x => Fits w x errTy) c

/-- The exit judgment, one column each: a success by its value, a failure by its cause and part
one's exclusion. It is the value judgment at the reified exit (`fitsExit_iff`): an exit is a value
of `Exit<A, E>`. -/
def FitsExit (w : World) (ty : EffTy) : ExitV → Prop
  | .success v => Fits w v ty.answer
  | .failure c => FitsCause w ty.error c ∧ ShapeFree c

/-! ## The leaves of the world -/

/-- What the world asks at a capability leaf is more than the shape. -/
theorem Capability.hasTy {w : World} {v : Val} {t : Ty} (ht : t.capabilityLeaf = true)
    (h : Capability w v t) : Val.hasTy v t w.state.externals.allocated = true := by
  cases t
  case handle target =>
    simp only [Capability] at h
    split at h
    · simp only [HandleFits] at h
      simp only [Val.hasTy]
      split at h
      · rename_i hk
        simp only [hk]
        exact beq_iff_eq.mpr h.1
      · rename_i hk
        simp only [hk]
        exact beq_iff_eq.mpr h.1
      · rename_i hk
        simp only [hk]
        exact Bool.and_eq_true_iff.mpr ⟨h.1, beq_iff_eq.mpr h.2⟩
      · exact h.elim
    · subst h
      rfl
    · obtain ⟨ht, ctx, hctx, _, _⟩ := h
      simp only [Val.hasTy]
      rw [hctx]
      exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr ht, rfl⟩))
  case fiberOf | refOf | deferredOf =>
    simp only [Capability] at h
    split at h
    · rfl
    · exact h.elim
  case unknown => rfl
  case contextOf keys =>
    obtain ⟨ctx, hc, hs, _, _, _⟩ := h
    simp only [Val.hasTy, hc]
    exact List.all_eq_true.mpr hs
  all_goals cases ht

/-- **At a capability leaf membership is what the world asks.** -/
theorem fits_capability {w : World} {v : Val} {t : Ty} (ht : t.capabilityLeaf = true) :
    Fits w v t ↔ Capability w v t :=
  (member_capability ht).trans ⟨fun h => h.2, fun h => ⟨h.hasTy ht, h⟩⟩

theorem fits_unit (w : World) : Fits w .unit .unit := (member_leaf rfl).mpr rfl
theorem fits_nat (w : World) (n : Nat) : Fits w (.nat n) .nat := (member_leaf rfl).mpr rfl
theorem fits_bool (w : World) (b : Bool) : Fits w (.bool b) .bool := (member_leaf rfl).mpr rfl
theorem fits_string (w : World) (s : String) : Fits w (.str s) .string := (member_leaf rfl).mpr rfl

/-- A handle is a member exactly when it is declared at the type. -/
theorem fits_fiber {w : World} {id : FiberId} {a e : Ty} :
    Fits w (Val.fiber id) (.fiberOf a e) ↔ FiberDeclared w id a e := fits_capability rfl

theorem fits_cell {w : World} {key : RefKey} {a : Ty} :
    Fits w (Val.cell key) (.refOf a) ↔ RefDeclared w key a := fits_capability rfl

theorem fits_promise {w : World} {key : DeferredKey} {a e : Ty} :
    Fits w (Val.promise key) (.deferredOf a e) ↔ PromiseDeclared w key a e := fits_capability rfl

/-- An exit is a value: the exit judgment is membership at the reified exit. -/
theorem fitsExit_iff (w : World) (ty : EffTy) (ex : ExitV) :
    FitsExit w ty ex ↔ Fits w (reifyExitVal ex) (.exitOf ty.answer ty.error) := by
  rw [Fits, member_exit]
  cases ex with
  | success v =>
    refine ⟨fun h => ⟨.inl ⟨v, rfl, h⟩, fun _ h => nomatch h⟩, fun ⟨h, _⟩ => ?_⟩
    rcases h with ⟨x, hx, h⟩ | ⟨w', c, hx, _⟩
    · cases hx
      exact h
    · cases hx
  | failure c =>
    have hc : causeImage.ofVal (causeImage.toVal c) = some c := causeImage.ofVal_toVal c
    refine ⟨fun h => ⟨.inr ⟨_, c, rfl, hc, h.1⟩, fun d hd => ?_⟩, fun ⟨h, hs⟩ => ?_⟩
    · cases hc.symm.trans hd
      exact h.2
    · rcases h with ⟨x, hx, _⟩ | ⟨w', d, hx, hd, h⟩
      · cases hx
      · cases hx
        cases hc.symm.trans hd
        exact ⟨h, hs c hc⟩

theorem fitsExit_success_iff (w : World) (ty : EffTy) (v : Val) :
    FitsExit w ty (.success v) ↔ Fits w v ty.answer := Iff.rfl

/-- A failed exit fits exactly when its cause fits the error column and is shape-free (decisions
row 152; before it, the cause half alone). -/
theorem fitsExit_failure_iff (w : World) (ty : EffTy) (c : CauseV) :
    FitsExit w ty (.failure c) ↔ FitsCause w ty.error c ∧ ShapeFree c := Iff.rfl

/-- A failed exit's membership gives its cause's at the error column. -/
theorem fitsExit_failure_cause {w : World} {ty : EffTy} {c : CauseV}
    (h : FitsExit w ty (.failure c)) : FitsCause w ty.error c :=
  ((fitsExit_failure_iff w ty c).mp h).1

/-- A failed exit's membership excludes the machine's defects from its cause (decisions row 152). -/
theorem fitsExit_failure_shape {w : World} {ty : EffTy} {c : CauseV}
    (h : FitsExit w ty (.failure c)) : ShapeFree c :=
  ((fitsExit_failure_iff w ty c).mp h).2

/-- An exit whose failure carries no `Fail` reason: interruptions and defects only. Every
success is clean. The sanitized exit at a preempted skip is clean (`Cause.sanitize_clean`). -/
def cleanExit : ExitV → Bool
  | .success _ => true
  | .failure c => c.reasons.all fun r => r.tag != .fail

/-- Membership at the answer column gives membership of a successful exit. -/
theorem fitsExit_success (w : World) (ty : EffTy) (v : Val) (h : Fits w v ty.answer) :
    FitsExit w ty (.success v) := h

/-- A clean cause fits every error column: only `Fail` reasons use it. -/
theorem fitsCause_of_clean (w : World) (errTy : Ty) (c : CauseV)
    (h : cleanExit (.failure c) = true) : FitsCause w errTy c := by
  intro r hr
  have hne : r.tag ≠ .fail := bne_iff_ne.mp (List.all_eq_true.mp h r hr)
  cases r with
  | fail e ann => exact absurd rfl hne
  | die _ _ => trivial
  | interrupt _ _ => trivial

/-- A clean, shape-free failure fits every effect type: only `Fail` reasons use the error column.
Cleanliness alone admits `badName` and `notImplemented` (decisions row 152: the premise `shape`
is new; before it a clean `die badName` fit every exit type). -/
theorem fitsExit_of_clean (w : World) (ty : EffTy) (c : CauseV)
    (h : cleanExit (.failure c) = true) (shape : ShapeFree c) : FitsExit w ty (.failure c) :=
  (fitsExit_failure_iff w ty c).mpr ⟨fitsCause_of_clean w ty.error c h, shape⟩

/-- At a `never` error column a failed exit is clean: no value fits `never`. -/
theorem cleanExit_of_never_fits (w : World) (ty : EffTy) (c : CauseV) (never : ty.error = .never)
    (h : FitsExit w ty (.failure c)) : cleanExit (.failure c) = true := by
  have hc := fitsExit_failure_cause h
  rw [never] at hc
  unfold cleanExit
  rw [List.all_eq_true]
  intro r hr
  have hr' := hc r hr
  cases r with
  | fail e ann =>
    obtain ⟨v, _, hv⟩ := hr'
    exact absurd hv member_never
  | die _ _ => rfl
  | interrupt _ _ => rfl

/-- A failed exit's membership depends only on the error column. -/
theorem fitsExit_failure_of_error {w : World} {tin tout : EffTy} {c : CauseV}
    (herr : tin.error = tout.error) (h : FitsExit w tin (.failure c)) : FitsExit w tout (.failure c) := by
  rw [fitsExit_failure_iff] at h ⊢
  rw [← herr]
  exact h

theorem causeFits_map {m1 m2 : Val → Prop} (hm : ∀ x, m1 x → m2 x) {c : CauseV}
    (h : CauseFits m1 c) : CauseFits m2 c := by
  intro r hr
  have hr' := h r hr
  cases r with
  | fail e ann =>
    obtain ⟨v, hv, h1⟩ := hr'
    exact ⟨v, hv, hm v h1⟩
  | die _ _ => trivial
  | interrupt _ _ => trivial

/-- A service's membership at a flat type is membership. -/
theorem flatFits_fits {w : World} {v : Val} {t : Ty} (h : FlatFits w v t) :
    Fits w v t := by
  cases t
  case unit | nat | bool | string =>
    simp only [FlatFits] at h
    split at h
    · exact (member_leaf rfl).mpr rfl
    · exact h.elim
  case handle target | refOf t =>
    simp only [FlatFits] at h
    split at h
    · exact (fits_capability rfl).mpr h
    · exact h.elim
  all_goals exact h.elim

/-! ## The valid direction: membership implies the shape check -/

/-- A cause whose failures fit also passes the shape check's cause fold. -/
theorem causeFits_admits {member : Val → Prop} {m : Val → Ty → Bool} {e : Ty}
    (h : ∀ x, member x → m x e = true) (c : CauseV) (hc : CauseFits member c) :
    causeAdmits m e c = true := by
  unfold causeAdmits
  rw [List.all_eq_true]
  intro r hr
  have hr' := hc r hr
  cases r with
  | fail err ann =>
    obtain ⟨v, hv, hm⟩ := hr'
    simp only [reasonAdmits, hv]
    exact h v hm
  | die _ _ => rfl
  | interrupt _ _ => rfl

/-- **Membership implies the shape judgment under the world's table**, at the world's allocation
table. Placement: concept `store-typing`, R3, the agreement of `Fits` with `MemberIn` (the audit's
D3): both are the one judgment, and the shape reading asks nothing (`MemberAt.map`). Consumer: the
stored-cell typing (`ValueOk`, `heapTable_of_fits`) and every law that reads a value's shape off its
membership. -/
@[semantics "store-typing" (requirement := R3)]
theorem fits_memberIn (w : World) {v : Val} {t : Ty} (h : Fits w v t) :
    MemberIn w.types w.state.externals.allocated v t :=
  h.map (TyDecls.within_refl _) (fun _ _ h => h) fun _ _ _ => trivial

/-- **Membership implies the shape check** at a world that declares no name. At any other world
the shape judgment is `MemberIn` at the world's table (`fits_memberIn`). -/
theorem fits_hasTy (w : World) (htypes : w.types = []) (ty : Ty) (v : Val) (h : Fits w v ty) :
    Val.hasTy v ty w.state.externals.allocated = true := by
  have hm := fits_memberIn w h
  rw [htypes] at hm
  exact memberIn_nil.mp hm

/-- A payload field type holds no nominal reference, so its members read no table. -/
theorem memberIn_of_payload {decls : TyDecls} {al : List String} {t : Ty} :
    payloadFieldTy t = true → ∀ v, MemberIn decls al v t → MemberIn [] al v t := by
  have go : ∀ {t : Ty}, Ty.Lift (fun a b => ∀ v, MemberIn decls al v a → MemberIn [] al v b) t t →
      ∀ v, MemberIn decls al v t → MemberIn [] al v t :=
    fun h _ hv => hv.congrOver h fun _ => Reading.shape_asks
  induction t with
  | unit | nat | int | string | bool | lit | null | undefined | number | bytes =>
    exact fun _ v h => (member_leaf rfl).mpr ((member_leaf (r := .shape decls al) rfl).mp h)
  | option a ih | list a ih => exact fun hp => go (by constructor; exact ih hp)
  | prod a b iha ihb | except a b iha ihb | map a b iha ihb =>
    intro hp
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hp
    exact go (by constructor; exacts [iha ha, ihb hb])
  | union a b iha ihb =>
    intro hp v h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hp
    exact member_union.mpr ((member_union.mp h).imp (iha ha v) (ihb hb v))
  | tuple ts ih =>
    intro hp
    have hts : ts = ts.map id := (List.map_id ts).symm
    rw [hts]
    exact go (.tuple_map fun t ht => ih t ht ((payloadItemTys_iff ts).mp hp t ht))
  | record fs ih =>
    intro hp
    have hfs : Ty.canon fs = (Ty.canon fs).map fun c => (c.1, c.2.1, id c.2.2) :=
        (List.map_id _).symm
    exact go (.record_map hfs hfs fun c hc => ih c hc ((payloadFieldTys_iff fs).mp hp c hc))
  | _ => exact fun hp => nomatch hp

/-- **Membership at a payload field type is the shape check**, at every table: such a type holds
no nominal reference (`payloadFieldTy`), so `Fits` reads no name there. Concept `store-typing`,
the failure carrier's readers (`valOfErr_errOf_fits`); requirement R3. -/
theorem fits_hasTy_of_payloadFieldTy (w : World) {ty : Ty} {v : Val}
    (hp : payloadFieldTy ty = true) (h : Fits w v ty) :
    Val.hasTy v ty w.state.externals.allocated = true :=
  memberIn_nil.mp (memberIn_of_payload hp v (fits_memberIn w h))

/-! ## Declared liveness follows from membership -/

theorem live_of_handles_nil {w : World} {v : Val} (h : Store.Val.handles v = []) : Live w v := by
  intro k hk
  rw [h] at hk
  cases hk

theorem live_list {w : World} {values : List Val} (h : ∀ x ∈ values, Live w x) :
    Live w (.list values) := by
  intro k hk
  have hk' : k ∈ Store.Val.handlesList values := hk
  rw [Store.Val.handlesList_eq_flatMap, List.mem_flatMap] at hk'
  obtain ⟨x, hx, hkx⟩ := hk'
  exact h x hx k hkx

theorem live_ctor {w : World} {i : Nat} {args : List Val} (h : ∀ x ∈ args, Live w x) :
    Live w (.ctor i args) := by
  intro k hk
  have hk' : k ∈ Store.Val.handlesList args := hk
  rw [Store.Val.handlesList_eq_flatMap, List.mem_flatMap] at hk'
  obtain ⟨x, hx, hkx⟩ := hk'
  exact h x hx k hkx

theorem live_ctor_one {w : World} {i : Nat} {x : Val} (h : Live w x) : Live w (.ctor i [x]) :=
  live_ctor fun y hy => by
    rw [List.mem_singleton] at hy
    subst hy
    exact h

/-- A reified failed exit names no handle: the cause image writes none (`causeImage_handleFree`). -/
theorem handles_exitErr (c : CauseV) : Store.Val.handles (Val.exitErr c) = [] := by
  show Store.Val.handles (.ctor 1 [causeImage.toVal c]) = []
  rw [Store.Val.handles, Store.Val.handlesList_cons, causeImage_handleFree c,
    Store.Val.handlesList_nil]
  rfl

/-- A reified cause names no handle. -/
theorem handles_of_cause {v : Val} {c : CauseV} (h : Val.cause? v = some c) :
    Store.Val.handles v = [] := by
  unfold Val.cause? at h
  split at h
  · rename_i written
    rw [Store.Image.ofVal_exact causeImage h]
    exact handles_exitErr c
  · exact nomatch h

/-- One handle frame of a registered kind is live when its column holds it. -/
theorem live_kind {w : World} {k : HandleKind} {index : Nat} (h : KindLive w index (some k)) :
    Live w (.handle k.byte index) := by
  intro x hx
  have hx' : x ∈ [(k.byte, index)] := hx
  rw [List.mem_singleton] at hx'
  subst hx'
  show KindLive w index (HandleKind.ofByte? k.byte)
  rw [HandleKind.ofByte?_byte]
  exact h

theorem live_fiber {w : World} {index : Nat} {a e : Ty} (h : FiberDeclared w ⟨index⟩ a e) :
    Live w (Value.fiber index) := by
  obtain ⟨fty, hΓ, _⟩ := h
  refine live_kind (k := .fiber) ?_
  show (w.Γ ⟨index⟩).isSome = true
  rw [hΓ]
  rfl

theorem live_cell {w : World} {index : Nat} {t : Ty} (h : RefDeclared w ⟨index⟩ t) :
    Live w (Value.cell index) := by
  obtain ⟨t', hΡ, _⟩ := h
  refine live_kind (k := .cell) ?_
  show (w.Ρ ⟨index⟩).isSome = true
  rw [hΡ]
  rfl

theorem live_promise {w : World} {index : Nat} {a e : Ty}
    (h : PromiseDeclared w ⟨index⟩ a e) : Live w (Value.promise index) := by
  obtain ⟨a', e', hPi, _⟩ := h
  refine live_kind (k := .promise) ?_
  show (w.«Π» ⟨index⟩).isSome = true
  rw [hPi]
  rfl

theorem live_handle {w : World} {kind : UInt8} {index : Nat} {target : String}
    (h : HandleFits w kind index target) : Live w (.handle kind index) := by
  simp only [HandleFits] at h
  split at h
  · rename_i hk
    rw [HandleKind.ofByte?_exact hk]
    exact live_kind (k := .scope) h.2
  · rename_i hk
    rw [HandleKind.ofByte?_exact hk]
    exact live_kind (k := .memoMap) h.2
  · rename_i hk
    rw [HandleKind.ofByte?_exact hk]
    exact live_kind (k := .external) (List.getElem?_eq_some_iff.mp h.2).1
  · exact h.elim

theorem live_pair {w : World} {a x : Val} (ha : Live w a) (hx : Live w x) : Live w (.pair a x) := by
  intro k hk
  have hk' : k ∈ Store.Val.handles a ++ Store.Val.handles x := hk
  rcases List.mem_append.mp hk' with h | h
  · exact ha k h
  · exact hx k h

/-- **Capability membership is the store's validity**, given the store's forward bounds (the
heap and the Deferred cells hold every declared index; `CellsTyped.heap`, `.promises`). Codex's
`rawLive_validIn` (`m6-adoption-next/RawLiveBridge.lean`), on the restated `Live`. -/
theorem live_validIn {w : World} {v : Val}
    (heap : ∀ k, (w.Ρ k).isSome = true → k.index < w.state.refs.length)
    (promises : ∀ k, (w.«Π» k).isSome = true → k.index < w.state.deferreds.cells.length)
    (live : Live w v) : v.validIn w.state = true := by
  rw [Val.validIn_eq_handles, List.all_eq_true]
  intro h hh
  have hl := live h hh
  unfold Stores.handleValid
  cases hk : HandleKind.ofByte? h.1 with
  | none =>
    rw [hk] at hl
    exact hl.elim
  | some k =>
    rw [hk] at hl
    cases k with
    | cell => exact decide_eq_true (heap ⟨h.2⟩ hl)
    | promise => exact decide_eq_true (promises ⟨h.2⟩ hl)
    | fiber => rfl
    | scope => exact hl
    | memoMap => exact hl
    | external => exact decide_eq_true hl

/-- The handle arm keeps declared liveness. -/
theorem capability_live {w : World} {v : Val} {t : Ty} (ht : t.capabilityLeaf = true)
    (h : Capability w v t) : Live w v := by
  cases t
  case handle =>
    simp only [Capability] at h
    split at h
    · exact live_handle h
    · exact live_of_handles_nil rfl
    · obtain ⟨_, _, _, _, hl⟩ := h
      exact hl
  case fiberOf =>
    simp only [Capability] at h
    split at h
    · exact live_fiber h
    · exact h.elim
  case refOf =>
    simp only [Capability] at h
    split at h
    · exact live_cell h
    · exact h.elim
  case deferredOf =>
    simp only [Capability] at h
    split at h
    · exact live_promise h
    · exact h.elim
  case unknown => exact h
  case contextOf =>
    obtain ⟨_, _, _, _, hl, _⟩ := h
    exact hl
  all_goals cases ht

/-- The handle arm keeps declared liveness. -/
theorem handle_fits_live {w : World} {v : Val} {target : String} (h : Fits w v (.handle target)) :
    Live w v :=
  capability_live rfl ((fits_capability rfl).mp h)

theorem intImage_handles {v : Val} (h : intImage v = true) : Store.Val.handles v = [] := by
  unfold intImage at h
  split at h
  · rfl
  · rfl
  · exact Bool.noConfusion h

theorem numberImage_handles {v : Val} (h : numberImage v = true) : Store.Val.handles v = [] := by
  unfold numberImage at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact intImage_handles h
  · split at h
    · rfl
    · exact Bool.noConfusion h

/-- A member of a plain leaf holds no handle. -/
theorem handles_plainLeaf {v : Val} {t : Ty} {al : List String} (ht : t.plainLeaf = true)
    (h : Val.hasTy v t al = true) : Store.Val.handles v = [] := by
  cases t
  case int => exact intImage_handles h
  case number => exact numberImage_handles h
  case unit | nat | string | bool | lit | null | undefined | bytes =>
    simp only [Val.hasTy] at h
    split at h
    · rfl
    · cases h
  all_goals cases ht

/-- A record's questions reach each of its values, and its names are strings. -/
theorem namedPairs_reach (cs : List (String × Bool × Ty)) (ns xs : List Val) :
    ∀ {ps}, namedPairs cs ns xs = some ps →
      (∀ n ∈ ns, ∃ s, n = .str s) ∧ ∀ x ∈ xs, ∃ p ∈ ps, p.1 = x := by
  fun_induction namedPairs cs ns xs with
  | case1 =>
    exact fun _ => ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | case2 _ _ _ ih => exact ih
  | case3 => intro ps h; cases h
  | case4 o t cs n ns x xs ih =>
    intro ps h
    obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hns, hxs⟩ := ih hq
    exact ⟨List.forall_mem_cons.mpr ⟨⟨n, rfl⟩, hns⟩, List.forall_mem_cons.mpr
      ⟨⟨_, List.mem_cons_self, rfl⟩, fun y hy =>
        (hxs y hy).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩⟩⟩
  | case5 _ _ _ _ _ _ _ _ ih => exact ih
  | case6 => intro ps h; cases h
  | case7 => intro ps h; cases h

theorem itemPairs_reach (ts : List Ty) (xs : List Val) :
    ∀ {ps}, itemPairs ts xs = some ps → ∀ x ∈ xs, ∃ p ∈ ps, p.1 = x := by
  fun_induction itemPairs ts xs with
  | case1 => exact fun _ _ h => absurd h List.not_mem_nil
  | case2 t ts x xs ih =>
    intro ps h
    obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    exact List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self, rfl⟩, fun y hy =>
      (ih hq y hy).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩⟩
  | case3 => intro ps h; cases h

/-- **A step reaches every handle of the value**: where each value it asks about is live, and the
head's own condition is met, the value is live. -/
theorem live_of_step {w : World} {v : Val} {t : Ty} {ps : List (Val × Ty)}
    (ho : Val.obligations v t w.state.externals.allocated = some ps) (hn : w.reading.asks v t)
    (ih : ∀ p ∈ ps, Live w p.1) : Live w v := by
  have plain : ∀ {u : Ty}, u.plainLeaf = true →
      Val.obligations v u w.state.externals.allocated =
        (if Val.hasTy v u w.state.externals.allocated then some [] else none) →
      Val.obligations v u w.state.externals.allocated = some ps → Live w v := by
    intro u hu he h
    rw [he] at h
    split at h
    · rename_i hv
      exact live_of_handles_nil (handles_plainLeaf hu hv)
    · cases h
  cases t with
  | handle n => exact capability_live (t := .handle n) rfl hn
  | fiberOf a e => exact capability_live (t := .fiberOf a e) rfl hn
  | refOf a => exact capability_live (t := .refOf a) rfl hn
  | deferredOf a e => exact capability_live (t := .deferredOf a e) rfl hn
  | unknown => exact hn
  | contextOf keys => exact capability_live (t := .contextOf keys) rfl hn
  | unit | nat | int | string | bool | lit | null | undefined | number | bytes =>
    exact plain rfl rfl ho
  | never | var | union | app => cases ho
  | option a =>
    simp only [Val.obligations] at ho
    split at ho <;> cases ho
    · exact live_of_handles_nil rfl
    · exact ih _ List.mem_cons_self
  | list a =>
    simp only [Val.obligations] at ho
    split at ho
    · obtain ⟨ids, hids, rfl⟩ := Option.map_eq_some_iff.mp ho
      rw [Val.snapshot?_exact hids]
      refine live_ctor_one (live_list fun x hx => ?_)
      obtain ⟨id, hid, rfl⟩ := List.mem_map.mp hx
      exact ih _ (List.mem_map_of_mem (f := fun id => (Val.fiber id, a)) hid)
    · cases ho
      exact live_list fun x hx => ih _ (List.mem_map_of_mem (f := fun x => (x, a)) hx)
    · cases ho
  | prod a b =>
    simp only [Val.obligations] at ho
    split at ho <;> cases ho
    exact live_list (List.forall_mem_cons.mpr ⟨ih _ List.mem_cons_self, List.forall_mem_cons.mpr
      ⟨ih _ (List.mem_cons_of_mem _ List.mem_cons_self), fun _ h => absurd h List.not_mem_nil⟩⟩)
  | except e a =>
    simp only [Val.obligations] at ho
    split at ho <;> cases ho
    · exact live_ctor_one (ih _ List.mem_cons_self)
    · exact live_ctor_one (ih _ List.mem_cons_self)
  | exitOf a e =>
    simp only [Val.obligations] at ho
    split at ho
    · cases ho
      exact live_ctor_one (ih _ List.mem_cons_self)
    · obtain ⟨c, hc, _⟩ := Option.bind_eq_some_iff.mp ho
      rw [Store.Image.ofVal_exact causeImage hc]
      exact live_of_handles_nil (handles_exitErr c)
    · cases ho
  | causeOf e =>
    simp only [Val.obligations] at ho
    obtain ⟨c, hc, _⟩ := Option.bind_eq_some_iff.mp ho
    exact live_of_handles_nil (handles_of_cause hc)
  | record fs =>
    simp only [Val.obligations] at ho
    obtain ⟨⟨ns, xs⟩, hv, hp⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨hns, hxs⟩ := namedPairs_reach _ ns xs hp
    rw [recordParts?_eq_some hv]
    refine live_ctor (List.forall_mem_cons.mpr ⟨live_list fun n hn => ?_, List.forall_mem_cons.mpr
      ⟨live_list fun x hx => ?_, fun _ h => absurd h List.not_mem_nil⟩⟩)
    · obtain ⟨s, rfl⟩ := hns n hn
      exact live_of_handles_nil rfl
    · obtain ⟨p, hp, rfl⟩ := hxs x hx
      exact ih p hp
  | map k t =>
    simp only [Val.obligations] at ho
    split at ho
    · split at ho
      · have h := (entriesFit_iff (P := fun x _ => Live w x) k t _).mpr ⟨ps, ho, ih⟩
        refine live_list fun e he => ?_
        have := h e he
        cases e
        case pair a x => exact live_pair this.1 this.2
        all_goals exact this.elim
      · cases ho
    · cases ho
  | tuple ts =>
    simp only [Val.obligations] at ho
    split at ho
    · refine live_list fun x hx => ?_
      obtain ⟨p, hp, rfl⟩ := itemPairs_reach ts _ ho x hx
      exact ih p hp
    · cases ho

/-! ## The world's reading is lawful, so each law of membership holds at it -/

/-- **A member is live** (decisions row 96 D4; finding F-WF): every raw handle frame of a value
that fits a type at a world is live there. -/
theorem fits_live (w : World) (ty : Ty) (v : Val) (h : Fits w v ty) : Live w v := by
  induction h with
  | left _ ih | right _ ih | unfold _ _ ih => exact ih
  | step _ ho _ hn ih => exact live_of_step ho hn ih

/-- **The world's reading is lawful**: a member is live, and a declaration is compared in the
checker's order. -/
theorem World.lawful (w : World) : w.reading.Lawful where
  unknown h := fits_live w _ _ h
  exitOf h := h
  fiberOf ha he h := by
    simp only [Capability] at h ⊢
    split at h
    · obtain ⟨fty, hs, h1, h2⟩ := h
      exact ⟨fty, hs, Ty.subN_trans h1 ha, Ty.subN_trans h2 he⟩
    · exact h.elim
  refOf h1 h2 h := by
    simp only [Capability] at h ⊢
    split at h
    · obtain ⟨t', hs, hl, hr⟩ := h
      exact ⟨t', hs, Ty.subN_trans hl h1, Ty.subN_trans h2 hr⟩
    · exact h.elim
  deferredOf h1 h2 h3 h4 h := by
    simp only [Capability] at h ⊢
    split at h
    · obtain ⟨a', e', hs, ⟨ha1, ha2⟩, ⟨he1, he2⟩⟩ := h
      exact ⟨a', e', hs, ⟨Ty.subN_trans ha1 h1, Ty.subN_trans h2 ha2⟩,
        ⟨Ty.subN_trans he1 h3, Ty.subN_trans h4 he2⟩⟩
    · exact h.elim
  contextOf hkeys h := by
    obtain ⟨ctx, hc, hs, hfit, hl, hdecl⟩ := h
    exact ⟨ctx, hc, fun key hk => hs key (hkeys key hk), hfit, hl,
      fun key hk => hdecl key (hkeys key hk)⟩

/-! ## Membership under world extension -/

theorem isSome_extends {K A : Type} {t1 t2 : K → Option A} (ht : TableExtends t1 t2) {k : K}
    (h : (t1 k).isSome = true) : (t2 k).isSome = true := by
  cases hs : t1 k with
  | none => rw [hs] at h; cases h
  | some a => rw [ht k a hs]; rfl

section Map
variable {w1 w2 : World}
  (hΓ : TableExtends w1.Γ w2.Γ) (hPi : TableExtends w1.«Π» w2.«Π») (hRho : TableExtends w1.Ρ w2.Ρ)
  (halloc : Extends w1.state.externals.allocated w2.state.externals.allocated)
  (hstore : w1.state.le w2.state)
include hΓ hPi hRho

include halloc hstore in
/-- A handle frame's column moves along the tables and the store: scopes and memo maps are never
removed (`Stores.le`), externals only grow. -/
theorem kindLive_map {index : Nat} {k : Option HandleKind} (h : KindLive w1 index k) :
    KindLive w2 index k := by
  cases k with
  | none => exact h
  | some k =>
    cases k with
    | cell => exact isSome_extends hRho h
    | promise => exact isSome_extends hPi h
    | fiber => exact isSome_extends hΓ h
    | scope => exact hstore.2.2.1 index h
    | memoMap => exact hstore.2.2.2.2.1 ⟨index⟩ h
    | external =>
      obtain ⟨t, ht⟩ : ∃ t, w1.state.externals.allocated[index]? = some t :=
        ⟨_, List.getElem?_eq_getElem h⟩
      exact (List.getElem?_eq_some_iff.mp (halloc index t ht)).1

include halloc hstore in
theorem live_map {v : Val} (h : Live w1 v) : Live w2 v :=
  fun k hk => kindLive_map hΓ hPi hRho halloc hstore (h k hk)

omit hPi hRho in
theorem fiberDeclared_map {id : FiberId} {a e : Ty} (h : FiberDeclared w1 id a e) :
    FiberDeclared w2 id a e := by
  obtain ⟨fty, hs, ha, he⟩ := h
  exact ⟨fty, hΓ id fty hs, ha, he⟩

omit hΓ hPi in
theorem refDeclared_map {key : RefKey} {t : Ty} (h : RefDeclared w1 key t) :
    RefDeclared w2 key t := by
  obtain ⟨t', hs, hi⟩ := h
  exact ⟨t', hRho key t' hs, hi⟩

omit hΓ hRho in
theorem promiseDeclared_map {key : DeferredKey} {a e : Ty} (h : PromiseDeclared w1 key a e) :
    PromiseDeclared w2 key a e := by
  obtain ⟨a', e', hs, ha, he⟩ := h
  exact ⟨a', e', hPi key (a', e') hs, ha, he⟩

include halloc hstore in
omit hΓ hPi hRho in
/-- A handle's membership moves along the store and the allocation table (row 156: a scope handle
needs its scope present in the later world too; row 187 amended: a memo map handle its map). No
handle spelling reads a declaration table since the state plan's T3a. -/
theorem handleFits_map {kind : UInt8} {index : Nat} {target : String}
    (h : HandleFits w1 kind index target) : HandleFits w2 kind index target := by
  simp only [HandleFits] at h ⊢
  split at h
  · exact ⟨h.1, hstore.2.2.1 index h.2⟩
  · exact ⟨h.1, hstore.2.2.2.2.1 ⟨index⟩ h.2⟩
  · exact ⟨h.1, halloc index target h.2⟩
  · exact h.elim

include halloc hstore in
omit hΓ hPi in
theorem flatFits_map {v : Val} {t : Ty} (h : FlatFits w1 v t) : FlatFits w2 v t := by
  cases t
  case unit => exact h
  case nat => exact h
  case bool => exact h
  case string => exact h
  case handle target =>
    simp only [FlatFits] at h ⊢
    split at h
    · exact handleFits_map halloc hstore h
    · exact h.elim
  case refOf t =>
    simp only [FlatFits] at h ⊢
    split at h
    · exact refDeclared_map hRho h
    · exact h.elim
  all_goals exact h.elim

include halloc hstore in
/-- A context's services fit in a later world when every carrier the later world reads was the
earlier world's (the lookup agreement of decisions row 112; the world order gives it as an
equality of the two tables) and every scope it names is still present (row 156); its values stay
live (`live_map`). -/
theorem servicesFit_map {services : Env.Ctx}
    (hsvc : ∀ key sty, w2.serviceTy key = some sty → w1.serviceTy key = some sty)
    (h : ServicesFit w1 services) : ServicesFit w2 services :=
  ⟨fun key sv sty hget hty =>
    flatFits_map hRho halloc hstore (h.1 key sv sty hget (hsvc key sty hty)),
   fun e he => live_map hΓ hPi hRho halloc hstore (h.2 e he)⟩

end Map
/-- What the world asks moves to a world whose tables and spellings extend the old ones, whose
store grows, and whose service table is the old one. -/
theorem Capability.map {w1 w2 : World}
    (hΓ : TableExtends w1.Γ w2.Γ) (hPi : TableExtends w1.«Π» w2.«Π») (hRho : TableExtends w1.Ρ w2.Ρ)
    (halloc : Extends w1.state.externals.allocated w2.state.externals.allocated)
    (hstore : w1.state.le w2.state) (hservice : w2.serviceTy = w1.serviceTy) {v : Val} {t : Ty}
    (h : Capability w1 v t) : Capability w2 v t := by
  have hsvc : ∀ key sty, w2.serviceTy key = some sty → w1.serviceTy key = some sty :=
    fun key sty hk => hservice ▸ hk
  cases t with
  | handle target =>
    simp only [Capability] at h ⊢
    split at h
    · exact handleFits_map halloc hstore h
    · exact h
    · obtain ⟨ht, ctx, hctx, hs, hl⟩ := h
      exact ⟨ht, ctx, hctx, servicesFit_map hΓ hPi hRho halloc hstore hsvc hs,
        live_map hΓ hPi hRho halloc hstore hl⟩
  | fiberOf a e =>
    simp only [Capability] at h ⊢
    split at h
    · exact fiberDeclared_map hΓ h
    · exact h.elim
  | refOf t =>
    simp only [Capability] at h ⊢
    split at h
    · exact refDeclared_map hRho h
    · exact h.elim
  | deferredOf a e =>
    simp only [Capability] at h ⊢
    split at h
    · exact promiseDeclared_map hPi h
    · exact h.elim
  | unknown => exact live_map hΓ hPi hRho halloc hstore h
  | contextOf keys =>
    obtain ⟨ctx, hc, hs, hfit, hl, hkeys⟩ := h
    refine ⟨ctx, hc, hs, servicesFit_map hΓ hPi hRho halloc hstore hsvc hfit,
      live_map hΓ hPi hRho halloc hstore hl, fun key hk => ?_⟩
    obtain ⟨carrier, value, htype, hget, hv⟩ := hkeys key hk
    exact ⟨carrier, value, hservice ▸ htype, hget, flatFits_map hRho halloc hstore hv⟩
  | _ => exact h

/-- **Iso-recursive unfolding**: a reference to a declared name has exactly its body's members.
Placement: concept `store-typing`, R3, the inversion of membership at a declared name; the rule
`MemberIn` has (`memberIn_unfold_iff`). Consumer: every elimination at a declared name: a field
read, an update, a fold and a tag dispatch under the head members (`fits_iff_membersIn`). -/
@[semantics "store-typing" (requirement := R3)]
theorem fits_unfold {w : World} {v : Val} {t : Ty} {name : String} {body : Ty}
    (hu : w.types.unfold? t = some (name, body)) : Fits w v t ↔ Fits w v body :=
  member_unfold hu

/-- Membership moves to a world whose declaration tables and allocation spellings extend the old
ones, whose store grows (`Stores.le`: every present scope and memo map stays, rows 156 and 187),
whose service table agrees on every key it types, and whose declaration table is the old one. -/
theorem fits_map {w1 w2 : World}
    (hΓ : TableExtends w1.Γ w2.Γ) (hPi : TableExtends w1.«Π» w2.«Π») (hRho : TableExtends w1.Ρ w2.Ρ)
    (halloc : Extends w1.state.externals.allocated w2.state.externals.allocated)
    (hstore : w1.state.le w2.state)
    (hservice : w2.serviceTy = w1.serviceTy) (htypes : w2.types = w1.types)
    (ty : Ty) (v : Val) (h : Fits w1 v ty) : Fits w2 v ty :=
  h.map (TyDecls.within_of_eq htypes.symm) halloc fun _ _ h => h.map hΓ hPi hRho halloc hstore
      hservice

/-- The world order fixes the service table, so a later world's lookups are the earlier one's. -/
theorem serviceTy_of_le {w w' : World} (ordered : w.le w') :
    ∀ key sty, w'.serviceTy key = some sty → w.serviceTy key = some sty :=
  fun _ _ h => le_serviceTy ordered ▸ h

/-- Membership is monotone under the host world order. -/
theorem fits_mono {w w' : World} (ordered : w.leHost w') {ty : Ty} {v : Val} (h : Fits w v ty) :
    Fits w' v ty :=
  fits_map ordered.1.2.1 ordered.1.2.2.1 ordered.1.2.2.2.1 ordered.2 ordered.1.1.2
    (le_serviceTy ordered.1) (le_types ordered.1) ty v h

/-! ## Scope handles: membership owns presence (decisions row 156) -/

/-- **A member of `Ty.scope` is a present scope's handle** (row 156): the handle former's scope arm
reads the scope store, and no other arm accepts the scope target. The posts that answer a scope
handle state `Fits w' ans Ty.scope`; their consumers read the scope back here. -/
theorem fits_scope_inv {w : World} {v : Val} (h : Fits w v Ty.scope) :
    ∃ sc, v = Val.scopeHandle sc ∧ ScopeLive w sc := by
  replace h := (fits_capability (t := .handle Ty.scopeTarget) rfl).mp h
  simp only [Capability] at h
  split at h
  · rename_i kind index
    simp only [HandleFits] at h
    split at h
    · rename_i hk
      have hkind : kind = HandleKind.scope.byte := HandleKind.ofByte?_exact hk
      subst hkind
      exact ⟨index, rfl, h.2⟩
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact h.elim
  · exact absurd h (by decide)
  · exact absurd h.1 (by decide)

/-- A present scope's handle is a member of `Ty.scope`. -/
theorem fits_scopeHandle (w : World) (sc : Nat) (h : ScopeLive w sc) :
    Fits w (Val.scopeHandle sc) Ty.scope :=
  (fits_capability (t := .handle Ty.scopeTarget) rfl).mpr ⟨rfl, h⟩

/-! ## The order and normalization

The laws are `MemberAt`'s at a lawful reading (`World.lawful`). -/

/-- **Fits is closed under `Ty.sub`.** -/
theorem fits_sub (w : World) {a b : Ty} (hsub : Ty.sub a b = true) (v : Val) (h : Fits w v a) :
    Fits w v b := h.sub w.lawful hsub

theorem fits_ofMembers (w : World) (v : Val) (xs : List Ty) :
    Fits w v (Ty.ofMembers xs) ↔ ∃ t ∈ xs, Fits w v t := member_ofMembers xs

theorem fits_members (w : World) (v : Val) (t : Ty) :
    (∃ x ∈ t.members, Fits w v x) ↔ Fits w v t := member_members t

theorem fits_prod_iff (w : World) (v : Val) (a b : Ty) :
    Fits w v (.prod a b) ↔ ∃ p q, v = .list [p, q] ∧ Fits w p a ∧ Fits w q b := member_prod

/-- **Membership is invariant under normalization** (row 137; `E4-TYPED-CE-009`'s repair). -/
theorem fits_normalize (w : World) (t : Ty) (v : Val) : Fits w v t.normalize ↔ Fits w v t :=
  member_normalize w.lawful t v

/-- **Membership is closed under the checker's order.** -/
theorem fits_subN (w : World) {a b : Ty} (h : Ty.subN a b = true) (v : Val) (hv : Fits w v a) :
    Fits w v b := hv.subN w.lawful h

/-- **Membership is closed under the checker's join**, on the left. -/
theorem fits_join_left (w : World) (a b : Ty) (v : Val) (h : Fits w v a) : Fits w v (Ty.join a b) :=
  fits_subN w (Ty.subN_join_left a b) v h

/-- **Membership is closed under the checker's join**, on the right. -/
theorem fits_join_right (w : World) (a b : Ty) (v : Val) (h : Fits w v b) : Fits w v (Ty.join a b) :=
  fits_subN w (Ty.subN_join_right a b) v h

/-! ## Exit monotonicity and subsumption

An exit is a value: `FitsExit` is `Fits` at the reified exit. -/

theorem fitsExit_mono {w w' : World} (ordered : w.leHost w') {ty : EffTy} {ex : ExitV}
    (h : FitsExit w ty ex) : FitsExit w' ty ex :=
  (fitsExit_iff w' ty ex).mpr (fits_mono ordered ((fitsExit_iff w ty ex).mp h))

/-- Exit subsumption, column by column. -/
theorem fitsExit_sub {w : World} {ty ty' : EffTy} (ha : Ty.sub ty.answer ty'.answer = true)
    (he : Ty.sub ty.error ty'.error = true) {ex : ExitV} (h : FitsExit w ty ex) :
    FitsExit w ty' ex := by
  cases ex with
  | success v =>
    rw [fitsExit_success_iff] at h ⊢
    exact fits_sub w ha v h
  | failure c =>
    rw [fitsExit_failure_iff] at h ⊢
    exact ⟨causeFits_map (fun x hx => fits_sub w he x hx) h.1, h.2⟩

/-- Exit subsumption in the checker's order, column by column. -/
theorem fitsExit_subN {w : World} {ty ty' : EffTy} (ha : Ty.subN ty.answer ty'.answer = true)
    (he : Ty.subN ty.error ty'.error = true) {ex : ExitV} (h : FitsExit w ty ex) :
    FitsExit w ty' ex := by
  cases ex with
  | success v =>
    rw [fitsExit_success_iff] at h ⊢
    exact fits_subN w ha v h
  | failure c =>
    rw [fitsExit_failure_iff] at h ⊢
    exact ⟨causeFits_map (fun x hx => fits_subN w he x hx) h.1, h.2⟩

/-- Every fitting exit fits `Exit<unknown, unknown>`, the exit a scope closes with (`closeScope`'s
pre, finding F-CLOSE). -/
theorem fitsExit_unknown {w : World} {ty : EffTy} {ex : ExitV} (h : FitsExit w ty ex) :
    FitsExit w ⟨.unknown, .unknown, Env.Requirement.empty⟩ ex := by
  refine fitsExit_subN ?_ ?_ h
  · exact Ty.sub_unknown _
  · exact Ty.sub_unknown _

/-! ## Products and fiber results -/

/-- The pair atom's value (`NativeAtom.eval .pair`, `Machine/Term.lean:374`) fits the product. -/
theorem fits_pair {w : World} {x y : Val} {a b : Ty} (hx : Fits w x a) (hy : Fits w y b) :
    Fits w (.list [x, y]) (.prod a b) :=
  member_prod.mpr ⟨x, y, rfl, hx, hy⟩

/-- Awaiting a fiber whose handle fits `fiberOf a e`: whatever exit the await answers at the
fiber's declared type in a later world fits `(a, e)`. -/
theorem await_fits {w w' : World} {id : FiberId} {a e : Ty} {ty : EffTy} {ex : ExitV}
    (h : Fits w (Val.fiber id) (.fiberOf a e)) (ordered : w.leHost w')
    (declared : w'.Γ id = some ty) (hex : FitsExit w' ty ex) (req : Env.Requirement) :
    FitsExit w' ⟨a, e, req⟩ ex := by
  obtain ⟨fty, hs, ha, he⟩ := (fits_capability rfl).mp h
  have hs' := ordered.1.2.1 id fty hs
  rw [declared] at hs'
  cases hs'
  exact fitsExit_subN ha he hex

/-! ## The list arm reads one decoded element view

`Val.asList?` gives ordinary lists and admitted snapshots one decoded element view. The list
arm is exactly membership of every element it decodes. -/

theorem fits_list_iff (w : World) (v : Val) (a : Ty) :
    Fits w v (.list a) ↔ ∃ xs, Val.asList? v = some xs ∧ ∀ x ∈ xs, Fits w x a := member_list

theorem fits_tuple (w : World) (xs : List Val) (ts : List Ty) :
    Fits w (.list xs) (.tuple ts) ↔ ItemsFit (ts.map (fun t x => Fits w x t)) xs := by
  rw [Fits, member_tuple]
  exact ⟨fun ⟨_, h, hx⟩ => by cases h; exact hx, fun h => ⟨xs, rfl, h⟩⟩

/-! ## The coarse heap reading from the strong one (TY-08)

`WorldValid.cells` types stored cells with the coarse check (`ValueOk`, `CompletionOk`), and the
typed state's generated predicates type them with `Fits` (`preds.HeapCell`, `preds.PromiseCell`,
`Typed/Assembly.lean`). The coarse reading follows from the strong one by `fits_hasTy`, so it can
be derived where the strong one holds. -/

/-- **The coarse heap column from the strong one (proved).** -/
theorem heapTable_of_fits {w : World}
    (h : Columns.Stores_refs (fun w key v => ∀ ty, w.Ρ key = some ty → Fits w v ty) w
      w.state.refs) : HeapTable w :=
  fun i v hv ty hty => Val.memberIn_iff.mpr (fits_memberIn w (h i v hv ty hty))

/-- **The coarse completion judgment from strong exit membership (proved).** The reference arm
needs nothing: since row 137 both judgments read a cell's declaration in `Ty.subN`. -/
theorem completionOk_of_fitsExit {w : World} {a e : Ty} {req : Env.Requirement} {ex : ExitV}
    (h : FitsExit w ⟨a, e, req⟩ ex) : CompletionOk w (a, e) (.ofExit ex) := by
  cases ex with
  | success v => exact Val.memberIn_iff.mpr (fits_memberIn w ((fitsExit_success_iff w _ v).mp h))
  | failure c =>
    exact causeFits_admits (fun x hx => Val.memberIn_iff.mpr (fits_memberIn w hx)) c
      (fitsExit_failure_cause h)

/-! ## Term soundness (TY-07)

One theorem gives the term law at every lawful reading: `evalTerm_answers`
(`Laws/Program/Typed.lean`). A term that types over members of its environment has a value, and the
value is a member of the term's type. The world's reading is lawful (`World.lawful`), so
`Typed/Admission.lean`'s `evalTerm_fits` and `evalTerm_progress` are its two halves. This section
keeps the inversions of membership that the store rows read. -/

/-! ### Inversions at the scalar and value formers

`fits_unit_inv` and `fits_nat_inv` are also the store rows' value facts (seat B's
`Typed/Adequacy.lean` stated them as `fits_unit_val` and `fits_nat_val`; row 132 keeps person-written
`Ty` cases here, so they have one home). -/

theorem fits_unit_inv {w : World} {v : Val} (h : Fits w v .unit) : v = Val.unit := member_unit.mp h

/-- A member of `refOf A` is a cell declared at a type equivalent to `A` in the checker's order
(`RefDeclared`: both `subN` directions, not syntactic equality). A step of `denote-typed`; its
consumers are `syncRow_typed`'s `Ref` arms. Moved here from `Typed/Denotation.lean`, name and
statement kept. -/
theorem fits_refOf_inv {w : World} {v : Val} {A : Ty} (h : Fits w v (.refOf A)) :
    ∃ k, v = Val.cell k ∧ RefDeclared w k A := by
  replace h := (fits_capability rfl).mp h
  simp only [Capability] at h
  split at h
  · rename_i index
    exact ⟨⟨index⟩, rfl, h⟩
  · exact h.elim

/-- A member of `deferredOf A E` is a deferred declared at columns equivalent to `(A, E)` in the
checker's order. A step of `denote-typed`; its consumers are `syncRow_typed`'s `Deferred` arms,
`deferredAwait_arm`, `inlineYield_typed` and the identity atom's cases. Moved here from
`Typed/Denotation.lean`, name and statement kept. -/
theorem fits_deferredOf_inv {w : World} {v : Val} {A E : Ty} (h : Fits w v (.deferredOf A E)) :
    ∃ k, v = Val.promise k ∧ PromiseDeclared w k A E := by
  replace h := (fits_capability rfl).mp h
  simp only [Capability] at h
  split at h
  · rename_i index
    exact ⟨⟨index⟩, rfl, h⟩
  · exact h.elim

theorem fits_nat_inv {w : World} {v : Val} (h : Fits w v .nat) : ∃ n, v = Val.nat n :=
    member_nat.mp h

theorem fits_bool_inv {w : World} {v : Val} (h : Fits w v .bool) : ∃ b, v = Val.bool b :=
    member_bool.mp h

theorem fits_string_inv {w : World} {v : Val} (h : Fits w v .string) : ∃ s, v = Val.str s :=
    member_string.mp h

theorem fits_option_inv {w : World} {v : Val} {a : Ty} (h : Fits w v (.option a)) :
    v = Store.Val.none ∨ ∃ x, v = Store.Val.some x ∧ Fits w x a := member_option.mp h

/-- Actual coverage and service declarations make the current context a strong typed member.
The context reader consumes both premises; key presence alone supplies no carrier evidence. -/
theorem fits_contextOf_intro {w : World} {ctx : Ctx} {keys : Env.Requirement}
    (services : ServicesFit w ctx.services) (coverage : ctx.services.Satisfies keys)
    (declared : ∀ key ∈ keys.elems, (w.serviceTy key).isSome = true) :
    Fits w (Val.context ctx) (.contextOf keys) := by
  refine (fits_capability rfl).mpr ⟨ctx, Val.context?_context ctx, coverage, services,
    live_context_of_servicesFit services, ?_⟩
  intro key member
  obtain ⟨carrier, hcarrier⟩ := Option.isSome_iff_exists.mp (declared key member)
  obtain ⟨value, hvalue⟩ := Option.isSome_iff_exists.mp (coverage key member)
  exact ⟨carrier, value, hcarrier, hvalue, services.1 key value carrier hvalue hcarrier⟩

/-- A strong typed context retains the exact promised coverage and declared carrier members.
The provider's discharged-row transition reads these fields before merging services. -/
theorem fits_contextOf_inv {w : World} {v : Val} {keys : Env.Requirement}
    (fit : Fits w v (.contextOf keys)) :
    ∃ ctx, Val.context? v = some ctx ∧ ServicesFit w ctx.services ∧
      ctx.services.Satisfies keys ∧
      ∀ key ∈ keys.elems, ∃ carrier value, w.serviceTy key = some carrier ∧
        ctx.services.getV key = some value ∧ FlatFits w value carrier := by
  obtain ⟨ctx, decoded, coverage, services, _, members⟩ := (fits_capability rfl).mp fit
  exact ⟨ctx, decoded, services, coverage, members⟩

/-- A member of the context handle type is a context whose services fit: no handle kind takes
the context target (the context read's answer, `getContext_answers`, read back; decisions row 151
(a″): a foreign finalizer restores the context it read). -/
theorem fits_context_inv {w : World} {v : Val} (h : Fits w v (.handle Ty.contextTarget)) :
    ∃ ctx, Val.context? v = some ctx ∧ ServicesFit w ctx.services := by
  replace h := (fits_capability rfl).mp h
  simp only [Capability] at h
  split at h
  · simp only [HandleFits] at h
    split at h
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact h.elim
  · exact absurd h (by decide)
  · obtain ⟨_, ctx, hctx, services, _⟩ := h
    exact ⟨ctx, hctx, services⟩

/-- **A member of the mask's saved-state type is one of the two saved images** (decisions row
244): no handle kind takes the reserved target, an external handle may not take it
(`internalHandleTargets`), and the context's arm asks for its own target. The getter's answer is
read back here (`fiberPost`'s `getInterruptible` row, `Typed/Residual.lean`). -/
theorem fits_maskRestore_inv {w : World} {v : Val} (h : Fits w v Ty.maskRestore) :
    ∃ flag, v = Val.savedMask flag := by
  replace h := (fits_capability (t := .handle Ty.maskRestoreTarget) rfl).mp h
  simp only [Capability] at h
  split at h
  · simp only [HandleFits] at h
    split at h
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact h.elim
  · rename_i flag
    exact ⟨flag, rfl⟩
  · exact absurd h.1 (by decide)

/-- A saved image is a member of the mask's saved-state type, in every world: the image holds no
handle, so no world is read. -/
theorem fits_savedMask (w : World) (flag : Bool) : Fits w (Val.savedMask flag) Ty.maskRestore :=
  (fits_capability (t := .handle Ty.maskRestoreTarget) rfl).mpr rfl

/-- **Membership at the mask's saved-state type is exactly the two saved images** (decisions
row 244; the first statement of the claim `saved-mask-image-membership`). -/
theorem fits_maskRestore_iff (w : World) (v : Val) :
    Fits w v Ty.maskRestore ↔ ∃ flag, v = Val.savedMask flag :=
  ⟨fits_maskRestore_inv, fun ⟨flag, h⟩ => h ▸ fits_savedMask w flag⟩
/-! ### Values fitting an argument list -/

/-- Values fitting a list of types, position by position: an atom's arguments. -/
abbrev FitsAll (w : World) : List Val → List Ty → Prop := FitsWith (MemberAt w.reading)

/-- An environment judged pointwise is an argument-list judgment (the bridge from `EnvTyped`). -/
theorem fitsAll_of_pointwise {w : World} :
    ∀ {tys : List Ty} {vs : List Val}, tys.length = vs.length →
      (∀ (i : Nat) (ty : Ty) (v : Val), tys[i]? = some ty → vs[i]? = some v → Fits w v ty) →
      FitsAll w vs tys
  | [], [], _, _ => .nil
  | [], _ :: _, hlen, _ => absurd hlen (by simp only [List.length_cons, List.length_nil]; exact nofun)
  | _ :: _, [], hlen, _ => absurd hlen (by simp only [List.length_cons, List.length_nil]; exact nofun)
  | t :: ts, v :: vs, hlen, h =>
    .cons (h 0 t v rfl rfl)
      (fitsAll_of_pointwise (by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hlen)
        (fun i ty x hty hx => h (i + 1) ty x hty hx))

/-- `Ty.valueVarsAlg` at a record: each half reads every field's. -/
theorem valueVarsAlg_record (fs : List (String × Bool × Ty)) :
    cata_ty Ty.valueVarsAlg (.record fs) =
      (fs.all fun p => (cata_ty Ty.valueVarsAlg p.2.2).1,
        fs.all fun p => (cata_ty Ty.valueVarsAlg p.2.2).2) := by
  rw [cata_ty_record]
  exact Prod.ext List.all_map List.all_map

/-- `Ty.valueVarsAlg` at a tuple. -/
theorem valueVarsAlg_tuple (ts : List Ty) :
    cata_ty Ty.valueVarsAlg (.tuple ts) =
      (ts.all fun t => (cata_ty Ty.valueVarsAlg t).1, ts.all fun t => (cata_ty Ty.valueVarsAlg t).2) := by
  rw [cata_ty_tuple]
  exact Prod.ext List.all_map List.all_map

/-- `Ty.valueVars` at a record reads every field. -/
theorem valueVars_record_fields {fs : List (String × Bool × Ty)} (h : Ty.valueVars (.record fs) = true) :
    ∀ p ∈ fs, Ty.valueVars p.2.2 = true := by
  unfold Ty.valueVars at h
  rw [valueVarsAlg_record] at h
  exact fun p hp => List.all_eq_true.mp h p hp

/-- `Ty.valueVars` at a tuple reads every item. -/
theorem valueVars_tuple_items {ts : List Ty} (h : Ty.valueVars (.tuple ts) = true) :
    ∀ t ∈ ts, Ty.valueVars t = true := by
  unfold Ty.valueVars at h
  rw [valueVarsAlg_tuple] at h
  exact fun t ht => List.all_eq_true.mp h t ht

/-! ### Templates: membership is monotone in the bindings -/

/-- Membership moves along a widening of the bindings on a template whose parameters sit under
value formers only (`Ty.valueVars`): a parameter's binding moves up in raw `sub`, which
`fits_sub` carries, and every handle former's arguments are closed, so instantiation leaves
them alone (`Ty.instantiate_of_noVars`). The heads with questions are the congruence. -/
theorem fits_instantiate_widens {σ σ' : Ty.Subst} (hw : Ty.WidensSub σ σ') (w : World)
    (t : Ty) : Ty.valueVars t = true →
      ∀ v, Fits w v (Ty.instantiate σ t) → Fits w v (Ty.instantiate σ' t) := by
  have go : ∀ {t u : Ty}, Ty.Lift (fun a b => ∀ v, Fits w v a → Fits w v b) t u →
      ∀ v, Fits w v t → Fits w v u := fun h _ => .congr w.lawful.exitOf h
  induction t with
  | var i =>
    intro _ v h
    change Fits w v ((σ.lookup i).getD .never) at h
    show Fits w v ((σ'.lookup i).getD .never)
    cases hi : σ.lookup i with
    | none =>
      rw [hi] at h
      exact absurd h member_never
    | some u =>
      rw [hi] at h
      obtain ⟨u', hi', hsub⟩ := hw i u hi
      rw [hi']
      exact fits_sub w hsub v h
  | option a ih => exact fun hv => go (.option (ih hv))
  | list a ih => exact fun hv => go (.list (ih hv))
  | causeOf e ih => exact fun hv => go (.causeOf (ih hv))
  | prod a b iha ihb =>
    exact fun hv => go
        (.prod (iha (Bool.and_eq_true_iff.mp hv).1) (ihb (Bool.and_eq_true_iff.mp hv).2))
  | except e a ihe iha =>
    exact fun hv => go
        (.except (ihe (Bool.and_eq_true_iff.mp hv).1) (iha (Bool.and_eq_true_iff.mp hv).2))
  | exitOf a e iha ihe =>
    exact fun hv => go
        (.exitOf (iha (Bool.and_eq_true_iff.mp hv).1) (ihe (Bool.and_eq_true_iff.mp hv).2))
  | map k t ihk iht =>
    exact fun hv => go
        (.map (ihk (Bool.and_eq_true_iff.mp hv).1) (iht (Bool.and_eq_true_iff.mp hv).2))
  | union l r ihl ihr =>
    intro hv v h
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hv
    exact member_union.mpr ((member_union.mp h).imp (ihl hl v) (ihr hr v))
  | fiberOf a e _ _ | deferredOf a e _ _ =>
    intro hv v h
    obtain ⟨ha, he⟩ := Bool.and_eq_true_iff.mp hv
    rw [Ty.instantiate, Ty.instantiate_of_noVars _ a ha, Ty.instantiate_of_noVars _ e he] at h ⊢
    exact h
  | refOf a _ =>
    intro hv v h
    rw [Ty.instantiate, Ty.instantiate_of_noVars _ a hv] at h ⊢
    exact h
  | record fs ih =>
    intro hv
    show ∀ v, Fits w v (.record (Ty.instantiateFields σ fs)) →
      Fits w v (.record (Ty.instantiateFields σ' fs))
    rw [Ty.instantiateFields_eq_map, Ty.instantiateFields_eq_map]
    exact go (.record_map (Ty.canon_map_payload _ (Ty.instantiate σ))
      (Ty.canon_map_payload _ (Ty.instantiate σ')) fun c hc => ih c hc
          (valueVars_record_fields hv c hc))
  | tuple ts ih =>
    intro hv
    show ∀ v, Fits w v (.tuple (Ty.instantiateItems σ ts)) →
      Fits w v (.tuple (Ty.instantiateItems σ' ts))
    rw [Ty.instantiateItems_eq_map, Ty.instantiateItems_eq_map]
    exact go (.tuple_map fun t ht => ih t ht (valueVars_tuple_items hv t ht))
  | app n args _ => exact fun _ _ h => .app_args h
  | _ => exact fun _ _ h => h

/-- The tuple read from the check. -/
theorem itemsFit_of_itemsHasTy {β : Type} (P : β → Val → Prop) (c : β → Val → Bool) :
    ∀ (l : List β) (xs : List Val), (∀ t ∈ l, ∀ x, c t x = true → P t x) →
      itemsHasTy (l.map fun t => c t) xs = true → ItemsFit (l.map fun t => P t) xs
  | [], [], _, _ => trivial
  | [], _ :: _, _, h => Bool.noConfusion h
  | _ :: _, [], _, h => Bool.noConfusion h
  | t :: l, x :: xs, hpt, h => by
    simp only [List.map_cons, itemsHasTy, Bool.and_eq_true] at h
    exact ⟨hpt t List.mem_cons_self x h.1,
      itemsFit_of_itemsHasTy P c l xs (fun u hu => hpt u (List.mem_cons_of_mem _ hu)) h.2⟩

/-- A record value fitting the named read: every field is optional or has a member. -/
theorem namedFit_witness :
    ∀ (l : List (String × Bool × (Val → Prop))) (ns xs : List Val), NamedFit l ns xs →
      ∀ q ∈ l, q.2.1 = true ∨ ∃ x, q.2.2 x
  | [], _, _, _ => fun _ hq => absurd hq List.not_mem_nil
  | (n, o, P) :: l, ns, xs, h => by
    intro q hq
    match ns, xs, h with
    | [], [], h =>
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inl h.1
      · exact namedFit_witness l [] [] h.2 q hq
    | [], _ :: _, h => exact h.elim
    | v0 :: _, [], h => cases v0 <;> exact h.elim
    | v0 :: ns, x :: xs, h =>
      cases v0 with
      | str k =>
        simp only [NamedFit] at h
        by_cases hk : k = n
        · rw [ite_eq_left hk] at h
          rcases List.mem_cons.mp hq with rfl | hq
          · exact Or.inr ⟨x, h.1⟩
          · exact namedFit_witness l ns xs h.2 q hq
        · rw [ite_eq_right hk] at h
          rcases List.mem_cons.mp hq with rfl | hq
          · exact Or.inl h.1
          · exact namedFit_witness l (.str k :: ns) (x :: xs) h.2 q hq
      | _ => exact h.elim

/-- A tuple value: every item predicate has a member. -/
theorem itemsFit_witness :
    ∀ (ps : List (Val → Prop)) (xs : List Val), ItemsFit ps xs → ∀ P ∈ ps, ∃ x, P x
  | [], _, _ => fun _ hP => absurd hP List.not_mem_nil
  | P :: ps, x :: xs, h => by
    intro Q hQ
    rcases List.mem_cons.mp hQ with rfl | hQ
    · exact ⟨x, h.1⟩
    · exact itemsFit_witness ps xs h.2 Q hQ
  | _ :: _, [], h => h.elim

/-- An optional field left out of both lists, when no later name is its own. -/
theorem namedFit_skip (n : String) (o : Bool) (P : Val → Prop)
    (ps : List (String × Bool × (Val → Prop))) (ns xs : List Val) (h : NamedFit ps ns xs)
    (ho : o = true) (hfresh : ∀ k, .str k ∈ ns → k ≠ n) : NamedFit ((n, o, P) :: ps) ns xs := by
  match ns, xs with
  | [], [] => exact ⟨ho, h⟩
  | [], _ :: _ => cases ps <;> exact h.elim
  | v0 :: _, [] => cases v0 <;> cases ps <;> exact h.elim
  | v0 :: ns, x :: xs =>
    cases v0 with
    | str k =>
      simp only [NamedFit]
      rw [ite_eq_right (hfresh k List.mem_cons_self)]
      exact ⟨ho, h⟩
    | _ => cases ps <;> exact h.elim

/-- A field given at its own name. -/
theorem namedFit_cons_eq (n : String) (o : Bool) (P : Val → Prop)
    (ps : List (String × Bool × (Val → Prop))) (ns xs : List Val) (y : Val) :
    NamedFit ((n, o, P) :: ps) (.str n :: ns) (y :: xs) ↔ P y ∧ NamedFit ps ns xs := by
  simp only [NamedFit]
  rw [ite_eq_left trivial]

/-! ## Inhabitance agrees with membership (decisions row 127; DI-67)

`inhabited` (`Program/Columns.lean`) is a `TyAlgebra` fold; the column check `admitColumn`
reads it. It agrees with `Fits` on every type (`inhabited_iff_fits`): soundness reads one member
(`inhabited_of_fits`, and DI-67's own statement over `Val.hasTy`, `inhabited_of_hasTy`);
completeness builds one world for every handle position at once, each declared at its own fresh
key (`fits_of_inhabited_fresh`). On the data fragment the witness needs no world
(`fits_of_inhabited_handleFree`). Closure under the raw order, the checker's order,
normalization and the join follows from membership's own (`inhabited_sub`, `inhabited_subN`,
`inhabited_normalize`, `inhabited_join`), so no second induction over the order is written.
`prod never nat` and `except never never` are canonical, not `never`, and empty
(E4-TYPED-CE-015): the column check refuses them (`admitColumn_prod_never_nat`,
`admitColumn_except_never_never`). -/

/-- An all-heads classifier at a record whose row answers `true`: every field's answer. -/
theorem allHeads_record (col : ClassRow → Bool) (hrow : col (tyClasses.get .record) = true)
    (fs : List (String × Bool × Ty)) :
    cata_ty (TyTable.allHeads tyClasses col) (.record fs) =
      fs.all fun p => cata_ty (TyTable.allHeads tyClasses col) p.2.2 := by
  unfold TyTable.allHeads TyAlgebra.headAlg
  rw [cata_ofLayer_view]
  show (col (tyClasses.get .record) && comb_pos_list_prod_string_prod_bool_ty true (· && ·)
    (fs.map (prodMapSnd (prodMapSnd (cata_ty (TyTable.allHeads tyClasses col)))))) =
      fs.all fun p => cata_ty (TyTable.allHeads tyClasses col) p.2.2
  rw [hrow, Bool.true_and]
  induction fs with
  | nil => rfl
  | cons p fs ih =>
    rw [List.map_cons, comb_pos_list_prod_string_prod_bool_ty, ih, List.all_cons]
    rfl

/-- An all-heads classifier at a tuple whose row answers `true`: every item's answer. -/
theorem allHeads_tuple (col : ClassRow → Bool) (hrow : col (tyClasses.get .tuple) = true)
    (ts : List Ty) :
    cata_ty (TyTable.allHeads tyClasses col) (.tuple ts) =
      ts.all fun t => cata_ty (TyTable.allHeads tyClasses col) t := by
  unfold TyTable.allHeads TyAlgebra.headAlg
  rw [cata_ofLayer_view]
  show (col (tyClasses.get .tuple) && comb_pos_list_ty true (· && ·)
    (ts.map (cata_ty (TyTable.allHeads tyClasses col)))) =
      ts.all fun t => cata_ty (TyTable.allHeads tyClasses col) t
  rw [hrow, Bool.true_and]
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [List.map_cons, comb_pos_list_ty, ih, List.all_cons]

/-- The record arm of `inhabited`, read through the canonical fields. -/
theorem inhabited_record (fs : List (String × Bool × Ty)) :
    inhabited (.record fs) = (Ty.canon fs).all fun q => q.2.1 || inhabited q.2.2 := by
  unfold inhabited
  rw [cata_ty_record]
  have hpm : prodMapSnd (prodMapSnd (cata_ty inhabitedAlg)) =
      fun q : String × Bool × Ty => (q.1, prodMapSnd (cata_ty inhabitedAlg) q.2) := rfl
  rw [hpm]
  show (Ty.canon (fs.map fun q => (q.1, prodMapSnd (cata_ty inhabitedAlg) q.2))).all
    (fun p => p.2.1 || p.2.2) = _
  rw [Ty.canon, Ty.canon, Field.canonBy_map]
  exact List.all_map

/-- The tuple arm of `inhabited`. -/
theorem inhabited_tuple (ts : List Ty) : inhabited (.tuple ts) = ts.all inhabited := by
  unfold inhabited
  rw [cata_ty_tuple]
  exact List.all_map

/-- **Sound against the coarse judgment (proved)**, DI-67's frozen statement: a type with a
value under some allocation table is `inhabited`. -/
theorem inhabited_of_hasTy :
    ∀ (t : Ty) (v : Val) (alloc : List String), Val.hasTy v t alloc = true → inhabited t = true := by
  intro t
  induction t with
  | never => intro v alloc h; exact Bool.noConfusion h
  | var _ => intro v alloc h; exact Bool.noConfusion h
  | unit | nat | int | string | bool | option | list | exitOf | causeOf | fiberOf | lit
  | refOf | deferredOf | unknown | map | null | undefined | number | bytes | contextOf => intro _ _ _; rfl
  | handle target =>
    intro v alloc h
    cases hr : retiredHandleTargets.contains target
    · show (!retiredHandleTargets.contains target) = true
      rw [hr]
      rfl
    · rw [Val.hasTy_handle_retired hr] at h
      exact Bool.noConfusion h
  | app _ _ _ => intro v alloc h; exact Bool.noConfusion h
  | record fs ih =>
    intro v alloc h
    rw [inhabited_record, List.all_eq_true]
    intro q hq
    cases hp : recordParts? v with
    | none =>
      rw [Val.hasTy_record_none hp] at h
      exact Bool.noConfusion h
    | some parts =>
      obtain ⟨ns, xs⟩ := parts
      rw [Val.hasTy_record hp] at h
      have hfit := namedFit_of_namedHasTy (fun t x => Val.hasTy x t alloc = true)
        (fun t x => Val.hasTy x t alloc) (Ty.canon fs) ns xs (fun _ _ _ hx => hx) h
      rcases namedFit_witness _ ns xs hfit _ (List.mem_map_of_mem hq) with ho | ⟨x, hx⟩
      · exact Bool.or_eq_true_iff.mpr (Or.inl ho)
      · exact Bool.or_eq_true_iff.mpr (Or.inr (ih q (Ty.mem_canon hq) x alloc hx))
  | tuple ts ih =>
    intro v alloc h
    rw [inhabited_tuple, List.all_eq_true]
    intro t ht
    cases v
    case list xs =>
      rw [Val.hasTy_tuple] at h
      have hfit := itemsFit_of_itemsHasTy (fun t x => Val.hasTy x t alloc = true)
        (fun t x => Val.hasTy x t alloc) ts xs (fun _ _ _ hx => hx) h
      obtain ⟨x, hx⟩ := itemsFit_witness _ xs hfit _ (List.mem_map_of_mem ht)
      exact ih t ht x alloc hx
    all_goals exact Bool.noConfusion h
  | prod a b iha ihb =>
    intro v alloc h
    simp only [Val.hasTy] at h
    split at h
    · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      show (inhabited a && inhabited b) = true
      rw [iha _ _ h1, ihb _ _ h2]
      rfl
    · exact Bool.noConfusion h
  | except e a ihe iha =>
    intro v alloc h
    simp only [Val.hasTy] at h
    split at h
    · show (inhabited e || inhabited a) = true
      rw [ihe _ _ h]
      rfl
    · show (inhabited e || inhabited a) = true
      rw [iha _ _ h, Bool.or_true]
    · exact Bool.noConfusion h
  | union l r ihl ihr =>
    intro v alloc h
    simp only [Val.hasTy] at h
    show (inhabited l || inhabited r) = true
    rcases Bool.or_eq_true_iff.mp h with h | h
    · rw [ihl _ _ h]
      rfl
    · rw [ihr _ _ h, Bool.or_true]

/-- **Sound against membership (proved).** A type with a member in some world is `inhabited`;
so refusing an `inhabited t = false` column never refuses a type with a member. -/
theorem inhabited_of_fits (w : World) (htypes : w.types = []) (t : Ty) (v : Val) (h : Fits w v t) :
    inhabited t = true :=
  inhabited_of_hasTy t v _ (fits_hasTy w htypes t v h)

/-! ### The data fragment: a witness that needs no world -/

/-- **The data fragment**: no handle, fiber, cell or deferred anywhere in the type, so its members
name no world entry. The classifier table's `handleFree` column read at every node
(`TyTable.allHeads`, `Program/TyClasses.lean`; decisions row 182 (a)): one answer per constructor,
the node's and all of its children's. -/
def handleFree (t : Ty) : Bool := cata_ty (TyTable.allHeads tyClasses ClassRow.handleFree) t

/-- **The shape-decided fragment**: at every node the shape check (`Val.hasTy`) decides membership
at every world. The classifier table's `shapeDecides` column read at every node (`TyTable.allHeads`,
`Program/TyClasses.lean`): no handle, fiber, cell, deferred or `unknown`, whose members read the
world, and no exit, whose membership also asks a shape-free cause (decisions row 152). -/
def shapeDecides (t : Ty) : Bool := cata_ty (TyTable.allHeads tyClasses ClassRow.shapeDecides) t

/-- **On the shape-decided fragment the shape check is membership**, at every world and every
allocation table: the converse of `fits_hasTy` there. The Schema decoder's filter is this check
(`Schema.decode`), so a decoded value at such a type fits it (`Typed/AnswerSchema.lean`). -/
theorem fits_of_hasTy_shapeDecides (w : World) (t : Ty) (hs : shapeDecides t = true) (v : Val)
    (allocated : List String) (hv : Val.hasTy v t allocated = true) : Fits w v t := by
  have go : ∀ {t : Ty},
      Ty.Lift (fun a b => ∀ v, MemberIn [] allocated v a → Fits w v b) t t →
      (∀ v, w.reading.asks v t) → ∀ v, MemberIn [] allocated v t → Fits w v t :=
    fun h asks _ hv => hv.congrOver h fun _ => asks _
  refine (?_ : ∀ v, MemberIn [] allocated v t → Fits w v t) v (memberIn_nil.mpr hv)
  clear hv
  induction t with
  | unit | nat | int | string | bool | lit | null | undefined | number | bytes =>
    exact fun v h => (member_leaf rfl).mpr ((member_leaf (r := .shape [] allocated) rfl).mp h)
  | option a ih | list a ih | causeOf a ih =>
    exact go (by constructor; exact ih hs) fun _ => trivial
  | prod a b iha ihb | except a b iha ihb | map a b iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hs
    exact go (by constructor; exacts [iha ha, ihb hb]) fun _ => trivial
  | union a b iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hs
    exact fun v h => member_union.mpr ((member_union.mp h).imp (iha ha v) (ihb hb v))
  | tuple ts ih =>
    unfold shapeDecides at hs
    rw [allHeads_tuple ClassRow.shapeDecides rfl] at hs
    have hts : ts = ts.map id := (List.map_id ts).symm
    rw [hts]
    exact go (.tuple_map fun t ht => ih t ht (List.all_eq_true.mp hs t ht)) fun _ => trivial
  | record fs ih =>
    unfold shapeDecides at hs
    rw [allHeads_record ClassRow.shapeDecides rfl] at hs
    have hfs : Ty.canon fs = (Ty.canon fs).map fun c => (c.1, c.2.1, id c.2.2) :=
      (List.map_id _).symm
    exact go (.record_map hfs hfs fun c hc => ih c hc (List.all_eq_true.mp hs c hc)) fun _ =>
        trivial
  | never => exact fun _ h => absurd h member_never
  | var =>
    intro v h
    cases h with
    | unfold hu _ => cases hu
    | step _ ho _ _ => cases ho
  | _ => exact Bool.noConfusion hs

/-- The empty cause's exit is a member of every exit type. -/
theorem fits_exitErr_nil {w : World} {a e : Ty} : Fits w (Val.exitErr ⟨[]⟩) (.exitOf a e) :=
  (fitsExit_iff w ⟨a, e, Env.Requirement.empty⟩ (.failure ⟨[]⟩)).mp
    ⟨(fun _ hr => nomatch hr), (fun _ hr => nomatch hr)⟩

/-- And of every cause type. -/
theorem fits_causeErr_nil {w : World} {e : Ty} : Fits w (Val.exitErr ⟨[]⟩) (.causeOf e) :=
  member_causeOf.mpr ⟨⟨[]⟩, causeImage.ofVal_toVal ⟨[]⟩, fun _ hr => nomatch hr⟩

/-- The tuple case's witness on the data fragment: one value list for every world. -/
theorem itemsFit_world_free (ts : List Ty) :
    (∀ t ∈ ts, ∃ v : Val, ∀ w : World, Fits w v t) →
      ∃ xs : List Val, ∀ w : World, ItemsFit (ts.map (fun t x => Fits w x t)) xs := by
  induction ts with
  | nil => exact fun _ => ⟨[], fun _ => trivial⟩
  | cons t ts ih =>
    intro h
    obtain ⟨x, hx⟩ := h t List.mem_cons_self
    obtain ⟨xs, hxs⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    exact ⟨x :: xs, fun w => ⟨hx w, hxs w⟩⟩

/-- The record case's witness on the data fragment: an optional field without a member is left
out of both lists, which the distinct names make a skip (`namedFit_skip`). -/
theorem namedFit_world_free :
    ∀ (l : List (String × Bool × Ty)), (l.map Prod.fst).Nodup →
      (∀ q ∈ l, q.2.1 = true ∨ ∃ v : Val, ∀ w : World, Fits w v q.2.2) →
      ∃ ns xs : List Val, (∀ k, Val.str k ∈ ns → k ∈ l.map Prod.fst) ∧
        ∀ w : World, NamedFit (l.map (fun q => (q.1, fieldMember w.reading q.2))) ns xs
  | [], _, _ => ⟨[], [], fun _ h => absurd h List.not_mem_nil, fun _ => trivial⟩
  | (m, o, t) :: l, hnd, hall => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨ns, xs, hnames, hv⟩ :=
      namedFit_world_free l hnd.2 (fun q hq => hall q (List.mem_cons_of_mem _ hq))
    rcases hall (m, o, t) List.mem_cons_self with ho | ⟨x, hx⟩
    · refine ⟨ns, xs, fun k hk => List.mem_cons_of_mem _ (hnames k hk), fun w => ?_⟩
      refine namedFit_skip m o (fun x => Fits w x t) _ ns xs (hv w) ho ?_
      intro k hk hkm
      exact hnd.1 (hkm ▸ hnames k hk)
    · refine ⟨.str m :: ns, x :: xs, ?_,
        fun w => (namedFit_cons_eq m o (fun y => Fits w y t) _ ns xs x).mpr ⟨hx w, hv w⟩⟩
      intro k hk
      rcases List.mem_cons.mp hk with hk | hk
      · injection hk with hk
        rw [hk]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hnames k hk)

/-- **Complete on the data fragment (proved)**, with one witness for every world. -/
theorem fits_of_inhabited_handleFree :
    ∀ t : Ty, handleFree t = true → inhabited t = true → ∃ v : Val, ∀ w : World, Fits w v t := by
  intro t
  induction t with
  | contextOf _ => intro hf; exact Bool.noConfusion hf
  | never => intro _ hi; exact Bool.noConfusion hi
  | int => intro _ _; exact ⟨.nat 0, fun _ => (member_leaf rfl).mpr rfl⟩
  | number => intro _ _; exact ⟨.nat 0, fun _ => (member_leaf rfl).mpr rfl⟩
  | null => intro _ _; exact ⟨.none, fun _ => (member_leaf rfl).mpr rfl⟩
  | undefined => intro _ _; exact ⟨.unit, fun _ => (member_leaf rfl).mpr rfl⟩
  | bytes => intro _ _; exact ⟨.bytes [], fun _ => (member_leaf rfl).mpr rfl⟩
  | app _ _ _ => intro hf _; exact Bool.noConfusion hf
  | map _ _ _ _ =>
    intro _ _; exact ⟨.list [], fun _ => member_map.mpr ⟨[], rfl, rfl, fun _ he => nomatch he⟩⟩
  | tuple ts ih =>
    intro hf hi
    have hf' : ∀ t ∈ ts, handleFree t = true := by
      unfold handleFree at hf
      rw [allHeads_tuple ClassRow.handleFree rfl] at hf
      exact fun t ht => List.all_eq_true.mp hf t ht
    rw [inhabited_tuple, List.all_eq_true] at hi
    obtain ⟨xs, hxs⟩ := itemsFit_world_free ts (fun t ht => ih t ht (hf' t ht) (hi t ht))
    exact ⟨.list xs, fun w => (fits_tuple w xs ts).mpr (hxs w)⟩
  | record fs ih =>
    intro hf hi
    have hf' : ∀ p ∈ fs, handleFree p.2.2 = true := by
      unfold handleFree at hf
      rw [allHeads_record ClassRow.handleFree rfl] at hf
      exact fun p hp => List.all_eq_true.mp hf p hp
    rw [inhabited_record, List.all_eq_true] at hi
    obtain ⟨ns, xs, _, hv⟩ := namedFit_world_free (Ty.canon fs) (Field.canonBy_names_nodup _)
      (fun q hq => (Bool.or_eq_true_iff.mp (hi q hq)).imp id
        (fun hq2 => ih q (Ty.mem_canon hq) (hf' q (Ty.mem_canon hq)) hq2))
    exact ⟨.ctor 0 [.list ns, .list xs], fun w => member_record.mpr ⟨_, _, rfl, hv w⟩⟩
  | var _ => intro _ hi; exact Bool.noConfusion hi
  | handle _ => intro hf _; exact Bool.noConfusion hf
  | fiberOf _ _ _ _ => intro hf _; exact Bool.noConfusion hf
  | refOf _ _ => intro hf _; exact Bool.noConfusion hf
  | deferredOf _ _ _ _ => intro hf _; exact Bool.noConfusion hf
  | unit => intro _ _; exact ⟨.unit, fun _ => (member_leaf rfl).mpr rfl⟩
  | nat => intro _ _; exact ⟨.nat 0, fun _ => (member_leaf rfl).mpr rfl⟩
  | string => intro _ _; exact ⟨.str "", fun _ => (member_leaf rfl).mpr rfl⟩
  | bool => intro _ _; exact ⟨.bool true, fun _ => (member_leaf rfl).mpr rfl⟩
  | lit s => intro _ _; exact ⟨.str s, fun _ => (member_leaf rfl).mpr (beq_iff_eq.mpr rfl)⟩
  | option _ _ => intro _ _; exact ⟨.none, fun _ => member_option.mpr (.inl rfl)⟩
  | unknown =>
    intro _ _; exact ⟨.unit, fun _ => (fits_capability rfl).mpr (live_of_handles_nil rfl)⟩
  | list a _ =>
    intro _ _
    exact ⟨.list [], fun _ => member_list.mpr ⟨[], rfl, fun _ hx => nomatch hx⟩⟩
  | exitOf a e _ _ =>
    intro _ _
    exact ⟨Val.exitErr ⟨[]⟩, fun _ => fits_exitErr_nil⟩
  | causeOf e _ =>
    intro _ _
    exact ⟨Val.exitErr ⟨[]⟩, fun _ => fits_causeErr_nil⟩
  | prod a b iha ihb =>
    intro hf hi
    have hf' : (handleFree a && handleFree b) = true := hf
    have hi' : (inhabited a && inhabited b) = true := hi
    obtain ⟨hfa, hfb⟩ := Bool.and_eq_true_iff.mp hf'
    obtain ⟨hia, hib⟩ := Bool.and_eq_true_iff.mp hi'
    obtain ⟨va, hva⟩ := iha hfa hia
    obtain ⟨vb, hvb⟩ := ihb hfb hib
    exact ⟨.list [va, vb], fun w => fits_pair (hva w) (hvb w)⟩
  | except e a ihe iha =>
    intro hf hi
    have hf' : (handleFree e && handleFree a) = true := hf
    have hi' : (inhabited e || inhabited a) = true := hi
    obtain ⟨hfe, hfa⟩ := Bool.and_eq_true_iff.mp hf'
    rcases Bool.or_eq_true_iff.mp hi' with hie | hia
    · obtain ⟨ve, hve⟩ := ihe hfe hie
      exact ⟨.ctor 0 [ve], fun w => member_except.mpr (.inl ⟨ve, rfl, hve w⟩)⟩
    · obtain ⟨va, hva⟩ := iha hfa hia
      exact ⟨.ctor 1 [va], fun w => member_except.mpr (.inr ⟨va, rfl, hva w⟩)⟩
  | union l r ihl ihr =>
    intro hf hi
    have hf' : (handleFree l && handleFree r) = true := hf
    have hi' : (inhabited l || inhabited r) = true := hi
    obtain ⟨hfl, hfr⟩ := Bool.and_eq_true_iff.mp hf'
    rcases Bool.or_eq_true_iff.mp hi' with hil | hir
    · obtain ⟨v, hv⟩ := ihl hfl hil
      exact ⟨v, fun w => .left (hv w)⟩
    · obtain ⟨v, hv⟩ := ihr hfr hir
      exact ⟨v, fun w => .right (hv w)⟩

/-! ### Handles: one world for several, by fresh keys -/

/-- Every fiber, deferred and cell key from `n` on is undeclared. -/
structure FreshFrom (w : World) (n : Nat) : Prop where
  fiber : ∀ id : FiberId, n ≤ id.value → w.Γ id = none
  promise : ∀ key : DeferredKey, n ≤ key.index → w.«Π» key = none
  cell : ∀ key : RefKey, n ≤ key.index → w.Ρ key = none

/-- A later world as membership reads it: `fits_map`'s premises. -/
structure Grows (w w' : World) : Prop where
  fiber : TableExtends w.Γ w'.Γ
  promise : TableExtends w.«Π» w'.«Π»
  cell : TableExtends w.Ρ w'.Ρ
  alloc : Extends w.state.externals.allocated w'.state.externals.allocated
  store : w.state.le w'.state
  service : w'.serviceTy = w.serviceTy
  types : w'.types = w.types

theorem Grows.refl (w : World) : Grows w w :=
  ⟨table_refl _, table_refl _, table_refl _, fun _ _ h => h, Stores.le_refl _, rfl, rfl⟩

theorem Grows.trans {a b c : World} (hab : Grows a b) (hbc : Grows b c) : Grows a c :=
  ⟨table_trans _ _ _ hab.fiber hbc.fiber, table_trans _ _ _ hab.promise hbc.promise,
    table_trans _ _ _ hab.cell hbc.cell, fun i t h => hbc.alloc i t (hab.alloc i t h),
    Stores.le_trans hab.store hbc.store, hbc.service.trans hab.service, hbc.types.trans hab.types⟩

theorem Grows.fits {w w' : World} (h : Grows w w') {t : Ty} {v : Val} (hv : Fits w v t) :
    Fits w' v t :=
  fits_map h.fiber h.promise h.cell h.alloc h.store
    h.service h.types t v hv

/-- Each service has an actual declared carrier and a live member at that carrier.
`fits_of_inhabited_fresh` consumes this premise; `Grows.services` transports it. -/
def ServiceRealizable (w : World) : Prop :=
  ∀ key : ServiceKey, ∃ carrier value, w.serviceTy key = some carrier ∧
    FlatFits w value carrier ∧ Live w value

/-- Service realizability survives the exact service-table agreement in `Grows`.
It serves the record and product construction in `fits_of_inhabited_fresh`. -/
theorem Grows.services {w w' : World} (hg : Grows w w') (hs : ServiceRealizable w) :
    ServiceRealizable w' := by
  intro key
  obtain ⟨carrier, value, hdecl, hv, hl⟩ := hs key
  exact ⟨carrier, value, hg.service.symm ▸ hdecl,
    flatFits_map hg.cell hg.alloc hg.store hv,
    live_map hg.fiber hg.promise hg.cell hg.alloc hg.store hl⟩

/-- Adding a realized service retains typed and live services.
The finite context construction in `context_services_fresh` consumes this step. -/
theorem servicesFit_addV {w : World} {services : Env.Ctx} {key : ServiceKey}
    {carrier : Ty} {value : Val} (hs : ServicesFit w services)
    (hd : w.serviceTy key = some carrier) (hv : FlatFits w value carrier) (hl : Live w value) :
    ServicesFit w (services.addV key value) := by
  refine ⟨?_, entriesLive_addV hl hs.2⟩
  intro other v ty hget hdecl
  by_cases heq : other = key
  · subst other
    rw [Env.Context.getV_addV_same] at hget
    have same := Option.some.inj (hd.symm.trans hdecl)
    cases same
    cases hget
    exact hv
  · rw [Env.Context.getV_addV_other _ _ _ _ heq] at hget
    exact hs.1 other v ty hget hdecl

/-- A finite promised row receives actual service members without changing the world.
It supplies the context case of `fits_of_inhabited_fresh`. -/
theorem context_services_fresh (w : World) (hr : ServiceRealizable w) :
    ∀ keys : List ServiceKey, ∃ services : Env.Ctx, ServicesFit w services ∧
      ∀ key ∈ keys, ∃ carrier value, w.serviceTy key = some carrier ∧
        services.getV key = some value ∧ FlatFits w value carrier
  | [] => ⟨Env.Context.empty, servicesFit_empty w, fun _ h => nomatch h⟩
  | key :: keys => by
    obtain ⟨services, hs, hkeys⟩ := context_services_fresh w hr keys
    obtain ⟨carrier, value, hd, hv, hl⟩ := hr key
    refine ⟨services.addV key value, servicesFit_addV hs hd hv hl, ?_⟩
    intro other hother
    by_cases heq : other = key
    · subst other
      exact ⟨carrier, value, hd, Env.Context.getV_addV_same _ _ _, hv⟩
    · have htail : other ∈ keys := (List.mem_cons.mp hother).resolve_left heq
      obtain ⟨ty, v, ht, hg, hf⟩ := hkeys other htail
      exact ⟨ty, v, ht, (Env.Context.getV_addV_other _ _ _ _ heq).trans hg, hf⟩

/-- Declaring fiber `n` keeps every earlier membership and frees the keys above it. -/
theorem FreshFrom.addFiber {w : World} {n : Nat} (h : FreshFrom w n) (ty : EffTy) :
    Grows w (w.addFiber ⟨n⟩ ty) ∧ FreshFrom (w.addFiber ⟨n⟩ ty) (n + 1) := by
  refine ⟨⟨insert_extends _ _ _ (h.fiber ⟨n⟩ (Nat.le_refl n)), table_refl _, table_refl _,
    fun _ _ hx => hx, Stores.le_refl _, rfl, rfl⟩, ⟨fun id hid => ?_, fun key hk => h.promise key (Nat.le_of_succ_le hk),
    fun key hk => h.cell key (Nat.le_of_succ_le hk)⟩⟩
  have hne : id ≠ ⟨n⟩ := fun heq => by
    subst heq
    exact Nat.not_succ_le_self n hid
  show tableInsert w.Γ ⟨n⟩ ty id = none
  rw [insert_other _ _ _ _ hne]
  exact h.fiber id (Nat.le_of_succ_le hid)

/-- Declaring cell `n`, likewise. -/
theorem FreshFrom.addRef {w : World} {n : Nat} (h : FreshFrom w n) (ty : Ty) :
    Grows w (w.addRef w.state ⟨n⟩ ty) ∧ FreshFrom (w.addRef w.state ⟨n⟩ ty) (n + 1) := by
  refine ⟨⟨table_refl _, table_refl _, insert_extends _ _ _ (h.cell ⟨n⟩ (Nat.le_refl n)),
    fun _ _ hx => hx, Stores.le_refl _, rfl, rfl⟩, ⟨fun id hid => h.fiber id (Nat.le_of_succ_le hid),
    fun key hk => h.promise key (Nat.le_of_succ_le hk), fun key hk => ?_⟩⟩
  have hne : key ≠ ⟨n⟩ := fun heq => by
    subst heq
    exact Nat.not_succ_le_self n hk
  show tableInsert w.Ρ ⟨n⟩ ty key = none
  rw [insert_other _ _ _ _ hne]
  exact h.cell key (Nat.le_of_succ_le hk)

/-- Declaring deferred `n`, likewise. -/
theorem FreshFrom.addPromise {w : World} {n : Nat} (h : FreshFrom w n) (types : Ty × Ty) :
    Grows w (w.addPromise w.state ⟨n⟩ types) ∧ FreshFrom (w.addPromise w.state ⟨n⟩ types) (n + 1) := by
  refine ⟨⟨table_refl _, insert_extends _ _ _ (h.promise ⟨n⟩ (Nat.le_refl n)), table_refl _,
    fun _ _ hx => hx, Stores.le_refl _, rfl, rfl⟩, ⟨fun id hid => h.fiber id (Nat.le_of_succ_le hid),
    fun key hk => ?_, fun key hk => h.cell key (Nat.le_of_succ_le hk)⟩⟩
  have hne : key ≠ ⟨n⟩ := fun heq => by
    subst heq
    exact Nat.not_succ_le_self n hk
  show tableInsert w.«Π» ⟨n⟩ types key = none
  rw [insert_other _ _ _ _ hne]
  exact h.promise key (Nat.le_of_succ_le hk)

/-- An external allocation at the end of the table. -/
def World.allocExternal (w : World) (target : String) : World :=
  { w with state := { w.state with externals :=
      { w.state.externals with allocated := w.state.externals.allocated ++ [target] } } }

theorem FreshFrom.allocExternal {w : World} {n : Nat} (h : FreshFrom w n) (target : String) :
    Grows w (w.allocExternal target) ∧ FreshFrom (w.allocExternal target) n :=
  ⟨⟨table_refl _, table_refl _, table_refl _, extends_append _ _,
      ⟨Nat.le_refl _, Nat.le_refl _, fun _ hs => hs, Nat.le_refl _, fun _ hm => hm,
        by show _ ≤ (_ ++ [target]).length; rw [List.length_append]; exact Nat.le_add_right _ _⟩, rfl, rfl⟩,
    ⟨h.fiber, h.promise, h.cell⟩⟩

/-- A scope allocated at the store's next name, as `scopeMake` allocates it
(`Machine/Stores.lean`'s `syncOpStep`). -/
def World.allocScope (w : World) : World :=
  { w with state := { w.state with
      scopes := w.state.scopes.make w.state.nextName .sequential
      nextName := w.state.nextName + 1 } }

/-- Allocating a scope keeps every earlier membership and every fresh key, and the new scope is
present (row 156: a scope handle needs a present scope). -/
theorem FreshFrom.allocScope {w : World} {n : Nat} (h : FreshFrom w n) :
    Grows w w.allocScope ∧ FreshFrom w.allocScope n ∧ ScopeLive w.allocScope w.state.nextName :=
  ⟨⟨table_refl _, table_refl _, table_refl _, fun _ _ hx => hx,
      ⟨Nat.le_refl _, Nat.le_refl _, fun sc hs => ScopeStore.entryAt_make_isSome _ _ _ sc hs,
        Nat.le_succ _, fun _ hm => hm, Nat.le_refl _⟩, rfl, rfl⟩,
    ⟨h.fiber, h.promise, h.cell⟩, ScopeStore.entryAt_make_self _ _ _⟩

/-- A memo map allocated at the store's next name, as `memoFork none` allocates it
(`Machine/Stores.lean`'s `syncOpStep`, `StoresLaws.syncOpStep_memoFork`). -/
def World.allocMemo (w : World) : World :=
  { w with state := { w.state with
      memo := w.state.memo ++ [⟨⟨w.state.nextName⟩, none, []⟩]
      nextName := w.state.nextName + 1 } }

/-- Allocating a memo map keeps every earlier membership and every fresh key, and the new map is
present (row 187 amended by F-WF: a memo map handle needs a present map). -/
theorem FreshFrom.allocMemo {w : World} {n : Nat} (h : FreshFrom w n) :
    Grows w w.allocMemo ∧ FreshFrom w.allocMemo n ∧
      MemoLive w.allocMemo ⟨w.state.nextName⟩ :=
  ⟨⟨table_refl _, table_refl _, table_refl _, fun _ _ hx => hx,
      ⟨Nat.le_refl _, Nat.le_refl _, fun _ hs => hs, Nat.le_succ _,
        fun _ hm => MemoWorld.mapAt_append_isSome hm, Nat.le_refl _⟩, rfl, rfl⟩,
    ⟨h.fiber, h.promise, h.cell⟩, MemoWorld.mapAt_append_self _ ⟨⟨w.state.nextName⟩, none, []⟩⟩

/-- An inhabited handle names a spelling some kind owns. -/
theorem not_retired_of_inhabited {target : String}
    (h : (!retiredHandleTargets.contains target) = true) :
    retiredHandleTargets.contains target = false := by
  cases hc : retiredHandleTargets.contains target
  · rfl
  · rw [hc] at h
    cases h

/-- The `handle` former at every target a kind owns, in a world grown from any world with fresh
keys: an external allocation, or the scope, context or memo map at its own spelling, or a
saved image at the mask's. -/
theorem fits_handle_fresh (target : String) (hr : retiredHandleTargets.contains target = false)
    (w : World) (n : Nat) (hn : FreshFrom w n) :
    ∃ (w' : World) (n' : Nat) (v : Val), Grows w w' ∧ FreshFrom w' n' ∧
      Fits w' v (.handle target) := by
  cases hc : internalHandleTargets.contains target with
  | false =>
    have ht : externalHandleTarget target = true := by
      unfold externalHandleTarget
      rw [hc]
      rfl
    obtain ⟨hg, hf⟩ := hn.allocExternal target
    exact ⟨_, n, Val.handle HandleKind.external.byte w.state.externals.allocated.length, hg, hf,
      (fits_capability rfl).mpr ⟨ht, List.getElem?_concat_length⟩⟩
  | true =>
    have hm : target ∈ internalHandleTargets := List.contains_iff_mem.mp hc
    simp only [internalHandleTargets, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    -- the retired spellings: no kind owns them
    · exact absurd hr (by decide)
    · exact absurd hr (by decide)
    · obtain ⟨hg, hf, hlive⟩ := hn.allocScope
      exact ⟨_, n, Val.handle HandleKind.scope.byte w.state.nextName, hg, hf,
        (fits_capability (t := .handle Ty.scopeTarget) rfl).mpr ⟨rfl, hlive⟩⟩
    · have hhandles : Store.Val.handles (Val.context emptyCtx) = [] := by decide
      refine ⟨w, n, Val.context emptyCtx, Grows.refl w, hn,
        (fits_capability (t := .handle Ty.contextTarget) rfl).mpr ⟨rfl, emptyCtx,
          ctxImage.ofVal_toVal emptyCtx, ?_, live_of_handles_nil hhandles⟩⟩
      refine ⟨fun key sv sty hget _ => ?_, fun e he => by cases he⟩
      have hnone : emptyCtx.services.getV key = none := rfl
      rw [hnone] at hget
      cases hget
    -- a memo map handle names a present map (decisions row 187, amended by F-WF): allocate one
    · obtain ⟨hg, hf, hpresent⟩ := hn.allocMemo
      exact ⟨_, n, Val.handle HandleKind.memoMap.byte w.state.nextName, hg, hf,
        (fits_capability (t := .handle Ty.memoMapTarget) rfl).mpr ⟨rfl, hpresent⟩⟩
    -- a mask's saved state is data: an image fits in the world as it is (decisions row 244)
    · exact ⟨w, n, Val.savedMask false, Grows.refl w, hn,
        (fits_savedMask w false)⟩

/-- The record case's induction: one world threaded through the canonical fields; an optional
field is left out of both lists, a required one gets a witness built in the grown world. -/
theorem namedFit_fresh (fs : List (String × Bool × Ty))
    (ih : ∀ p ∈ fs, inhabited p.2.2 = true → ∀ (w : World) (n : Nat), FreshFrom w n → ServiceRealizable w →
      ∃ (w' : World) (n' : Nat) (v : Val), Grows w w' ∧ FreshFrom w' n' ∧ Fits w' v p.2.2) :
    ∀ (l : List (String × Bool × Ty)), (∀ q ∈ l, q ∈ fs) → (l.map Prod.fst).Nodup →
      (∀ q ∈ l, (q.2.1 || inhabited q.2.2) = true) →
      ∀ (w : World) (n : Nat), FreshFrom w n → ServiceRealizable w →
      ∃ (w' : World) (n' : Nat) (ns xs : List Val), Grows w w' ∧ FreshFrom w' n' ∧
        (∀ k, Val.str k ∈ ns → k ∈ l.map Prod.fst) ∧
        NamedFit (l.map (fun q => (q.1, fieldMember w'.reading q.2))) ns xs
  | [], _, _, _, w, n, hn, hr => ⟨w, n, [], [], Grows.refl w, hn, fun _ h => absurd h List.not_mem_nil, trivial⟩
  | (m, o, t) :: l, hsub, hnd, hall, w, n, hn, hr => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hsub' : ∀ q ∈ l, q ∈ fs := fun q hq => hsub q (List.mem_cons_of_mem _ hq)
    have hall' : ∀ q ∈ l, (q.2.1 || inhabited q.2.2) = true :=
      fun q hq => hall q (List.mem_cons_of_mem _ hq)
    cases o with
    | true =>
      obtain ⟨w', n', ns, xs, hg, hf, hnames, hv⟩ := namedFit_fresh fs ih l hsub' hnd.2 hall' w n hn hr
      refine ⟨w', n', ns, xs, hg, hf, fun k hk => List.mem_cons_of_mem _ (hnames k hk), ?_⟩
      refine namedFit_skip m true (fun x => Fits w' x t) _ ns xs hv rfl ?_
      intro k hk hkm
      exact hnd.1 (hkm ▸ hnames k hk)
    | false =>
      have hi : inhabited t = true := hall (m, false, t) List.mem_cons_self
      obtain ⟨w1, n1, x, hg1, hf1, hx⟩ := ih (m, false, t) (hsub _ List.mem_cons_self) hi w n hn hr
      obtain ⟨w2, n2, ns, xs, hg2, hf2, hnames, hv⟩ := namedFit_fresh fs ih l hsub' hnd.2 hall' w1 n1 hf1 (hg1.services hr)
      refine ⟨w2, n2, .str m :: ns, x :: xs, hg1.trans hg2, hf2, ?_, ?_⟩
      · intro k hk
        rcases List.mem_cons.mp hk with hk | hk
        · injection hk with hk
          rw [hk]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hnames k hk)
      · exact (namedFit_cons_eq m false (fun x => Fits w2 x t) _ ns xs x).mpr ⟨hg2.fits hx, hv⟩

/-- The tuple case's induction: one world threaded through the items. -/
theorem itemsFit_fresh (ts : List Ty)
    (ih : ∀ t ∈ ts, inhabited t = true → ∀ (w : World) (n : Nat), FreshFrom w n → ServiceRealizable w →
      ∃ (w' : World) (n' : Nat) (v : Val), Grows w w' ∧ FreshFrom w' n' ∧ Fits w' v t) :
    ∀ (l : List Ty), (∀ t ∈ l, t ∈ ts) → (∀ t ∈ l, inhabited t = true) →
      ∀ (w : World) (n : Nat), FreshFrom w n → ServiceRealizable w →
      ∃ (w' : World) (n' : Nat) (xs : List Val), Grows w w' ∧ FreshFrom w' n' ∧
        ItemsFit (l.map (fun t x => Fits w' x t)) xs
  | [], _, _, w, n, hn, hr => ⟨w, n, [], Grows.refl w, hn, trivial⟩
  | t :: l, hsub, hall, w, n, hn, hr => by
    obtain ⟨w1, n1, x, hg1, hf1, hx⟩ := ih t (hsub t List.mem_cons_self) (hall t List.mem_cons_self) w n hn hr
    obtain ⟨w2, n2, xs, hg2, hf2, hv⟩ := itemsFit_fresh ts ih l
      (fun u hu => hsub u (List.mem_cons_of_mem _ hu)) (fun u hu => hall u (List.mem_cons_of_mem _ hu)) w1 n1 hf1 (hg1.services hr)
    exact ⟨w2, n2, x :: xs, hg1.trans hg2, hf2, hg2.fits hx, hv⟩

/-- **One world for several handles (proved).** An `inhabited` type has a member in a world grown
from a world with realized services and keys fresh from `n` on: each handle position is declared at its own
fresh key (`FreshFrom.addFiber`, `addRef`, `addPromise`) or allocated at the end of the external
table, and a product carries its first column's member into the world the second one grows
(`Grows.fits`). -/
theorem fits_of_inhabited_fresh : ∀ (t : Ty), inhabited t = true → ∀ (w : World) (n : Nat),
    FreshFrom w n → ServiceRealizable w → ∃ (w' : World) (n' : Nat) (v : Val), Grows w w' ∧ FreshFrom w' n' ∧ Fits w' v t := by
  intro t
  induction t with
  | contextOf keys =>
    intro _ w n hn hr
    obtain ⟨services, hs, hkeys⟩ := context_services_fresh w hr keys.elems
    let ctx := Ctx.withServices services
    have hl : Live w (Val.context ctx) := fun x hx =>
      flatMap_live hs.2 x (by rw [Effect4.Program.Val.handles_context] at hx; exact hx)
    refine ⟨w, n, Val.context ctx, Grows.refl w, hn,
      (fits_capability (t := .contextOf keys) rfl).mpr
          ⟨ctx, ctxImage.ofVal_toVal ctx, ?_, hs, hl, hkeys⟩⟩
    intro key hk
    obtain ⟨carrier, value, _, hg, _⟩ := hkeys key hk
    show (services.getV key).isSome = true
    rw [hg]
    rfl
  | never => intro hi; exact Bool.noConfusion hi
  | int => intro _ w n hn hr; exact ⟨w, n, .nat 0, Grows.refl w, hn, (member_leaf rfl).mpr rfl⟩
  | number => intro _ w n hn hr; exact ⟨w, n, .nat 0, Grows.refl w, hn, (member_leaf rfl).mpr rfl⟩
  | null => intro _ w n hn hr; exact ⟨w, n, .none, Grows.refl w, hn, (member_leaf rfl).mpr rfl⟩
  | undefined => intro _ w n hn hr; exact ⟨w, n, .unit, Grows.refl w, hn, (member_leaf rfl).mpr rfl⟩
  | bytes => intro _ w n hn hr; exact ⟨w, n, .bytes [], Grows.refl w, hn, (member_leaf rfl).mpr rfl⟩
  | app _ _ _ => intro hi; exact Bool.noConfusion hi
  | map _ _ _ _ =>
    intro _ w n hn hr
    exact ⟨w, n, .list [], Grows.refl w, hn, member_map.mpr ⟨[], rfl, rfl, fun _ he => nomatch he⟩⟩
  | tuple ts ih =>
    intro hi w n hn hr
    rw [inhabited_tuple, List.all_eq_true] at hi
    obtain ⟨w', n', xs, hg, hf, hv⟩ := itemsFit_fresh ts (fun t ht => ih t ht) ts (fun _ h => h) hi w n hn hr
    exact ⟨w', n', .list xs, hg, hf, (fits_tuple w' xs ts).mpr hv⟩
  | record fs ih =>
    intro hi w n hn hr
    rw [inhabited_record, List.all_eq_true] at hi
    obtain ⟨w', n', ns, xs, hg, hf, _, hv⟩ := namedFit_fresh fs (fun p hp => ih p hp) (Ty.canon fs)
      (fun q hq => Ty.mem_canon hq) (Field.canonBy_names_nodup _) hi w n hn hr
    exact ⟨w', n', .ctor 0 [.list ns, .list xs], hg, hf, member_record.mpr ⟨_, _, rfl, hv⟩⟩
  | var _ => intro hi; exact Bool.noConfusion hi
  | unit => intro _ w n hn hr; exact ⟨w, n, .unit, Grows.refl w, hn, (member_leaf rfl).mpr rfl⟩
  | nat => intro _ w n hn hr; exact ⟨w, n, .nat 0, Grows.refl w, hn, (member_leaf rfl).mpr rfl⟩
  | string => intro _ w n hn hr; exact ⟨w, n, .str "", Grows.refl w, hn, (member_leaf rfl).mpr rfl⟩
  | bool => intro _ w n hn hr; exact ⟨w, n, .bool true, Grows.refl w, hn, (member_leaf rfl).mpr rfl⟩
  | lit s =>
    intro _ w n hn hr
    exact ⟨w, n, .str s, Grows.refl w, hn, (member_leaf rfl).mpr (beq_iff_eq.mpr rfl)⟩
  | option _ _ =>
    intro _ w n hn hr; exact ⟨w, n, .none, Grows.refl w, hn, member_option.mpr (.inl rfl)⟩
  | unknown =>
    intro _ w n hn hr
    exact ⟨w, n, .unit, Grows.refl w, hn, (fits_capability rfl).mpr (live_of_handles_nil rfl)⟩
  | list _ _ =>
    intro _ w n hn hr
    exact ⟨w, n, .list [], Grows.refl w, hn, member_list.mpr ⟨[], rfl, fun _ hx => nomatch hx⟩⟩
  | exitOf a e _ _ =>
    intro _ w n hn hr
    exact ⟨w, n, Val.exitErr ⟨[]⟩, Grows.refl w, hn, fits_exitErr_nil⟩
  | causeOf e _ =>
    intro _ w n hn hr
    exact ⟨w, n, Val.exitErr ⟨[]⟩, Grows.refl w, hn, fits_causeErr_nil⟩
  | handle target =>
    intro hi w n hn hr
    exact fits_handle_fresh target (not_retired_of_inhabited hi) w n hn
  | fiberOf a e _ _ =>
    intro _ w n hn hr
    obtain ⟨hg, hf⟩ := hn.addFiber ⟨a, e, Env.Requirement.empty⟩
    exact ⟨_, n + 1, Val.fiber ⟨n⟩, hg, hf,
      (fits_capability (t := .fiberOf a e) rfl).mpr
          ⟨_, insert_here _ _ _, Ty.subN_refl _, Ty.subN_refl _⟩⟩
  | refOf t _ =>
    intro _ w n hn hr
    obtain ⟨hg, hf⟩ := hn.addRef t
    exact ⟨_, n + 1, Val.cell ⟨n⟩, hg, hf,
      (fits_capability (t := .refOf t) rfl).mpr
          ⟨t, insert_here _ _ _, Ty.subN_refl _, Ty.subN_refl _⟩⟩
  | deferredOf a e _ _ =>
    intro _ w n hn hr
    obtain ⟨hg, hf⟩ := hn.addPromise (a, e)
    exact ⟨_, n + 1, Val.promise ⟨n⟩, hg, hf,
      (fits_capability (t := .deferredOf a e) rfl).mpr ⟨a, e, insert_here _ _ _,
        ⟨Ty.subN_refl _, Ty.subN_refl _⟩, ⟨Ty.subN_refl _, Ty.subN_refl _⟩⟩⟩
  | prod a b iha ihb =>
    intro hi w n hn hr
    have hi' : (inhabited a && inhabited b) = true := hi
    obtain ⟨hia, hib⟩ := Bool.and_eq_true_iff.mp hi'
    obtain ⟨w1, n1, va, hg1, hf1, hva⟩ := iha hia w n hn hr
    obtain ⟨w2, n2, vb, hg2, hf2, hvb⟩ := ihb hib w1 n1 hf1 (hg1.services hr)
    exact ⟨w2, n2, .list [va, vb], hg1.trans hg2, hf2, fits_pair (hg2.fits hva) hvb⟩
  | except e a ihe iha =>
    intro hi w n hn hr
    have hi' : (inhabited e || inhabited a) = true := hi
    rcases Bool.or_eq_true_iff.mp hi' with hie | hia
    · obtain ⟨w', n', v, hg, hf, hv⟩ := ihe hie w n hn hr
      exact ⟨w', n', .ctor 0 [v], hg, hf, member_except.mpr (.inl ⟨v, rfl, hv⟩)⟩
    · obtain ⟨w', n', v, hg, hf, hv⟩ := iha hia w n hn hr
      exact ⟨w', n', .ctor 1 [v], hg, hf, member_except.mpr (.inr ⟨v, rfl, hv⟩)⟩
  | union l r ihl ihr =>
    intro hi w n hn hr
    have hi' : (inhabited l || inhabited r) = true := hi
    rcases Bool.or_eq_true_iff.mp hi' with hil | hir
    · obtain ⟨w', n', v, hg, hf, hv⟩ := ihl hil w n hn hr
      exact ⟨w', n', v, hg, hf, .left hv⟩
    · obtain ⟨w', n', v, hg, hf, hv⟩ := ihr hir w n hn hr
      exact ⟨w', n', v, hg, hf, .right hv⟩

/-- The initial world declares only the root fiber, so every key from 1 on is fresh. -/
theorem initialWorld_freshFrom (rootTy : EffTy) : FreshFrom (initialWorld rootTy) 1 := by
  refine ⟨fun id hid => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  have hne : id ≠ Api.root := fun heq => by
    subst heq
    exact Nat.lt_irrefl 0 hid
  show tableInsert (fun _ => none) Api.root rootTy id = none
  rw [insert_other _ _ _ _ hne]

/-- **Inhabitance agrees with membership (proved)**, on every type: the fold says `true` exactly
when some world that declares no name has a member. Row 127's agreement theorem. Under a
declaration table inhabitance is `TyDecls.inhabited` (`inhabited_iff_memberIn`). -/
theorem inhabited_iff_fits (t : Ty) :
    inhabited t = true ↔ ∃ (w : World) (v : Val), w.types = [] ∧ Fits w v t := by
  constructor
  · intro hi
    let w : World := { initialWorld (EffTy.pure .unit) with serviceTy := fun _ => some .unit }
    have hf0 := initialWorld_freshFrom (EffTy.pure .unit)
    have hf : FreshFrom w 1 := ⟨hf0.fiber, hf0.promise, hf0.cell⟩
    have hr : ServiceRealizable w := fun _ =>
      ⟨.unit, .unit, rfl, trivial, live_of_handles_nil rfl⟩
    obtain ⟨w', _, v, hg, _, hv⟩ := fits_of_inhabited_fresh t hi w 1 hf hr
    exact ⟨w', v, hg.types, hv⟩
  · rintro ⟨w, v, hw, h⟩
    exact inhabited_of_fits w hw t v h

/-! ### Closure: the raw order, the checker's order, normalization and the join -/

theorem inhabited_sub {a b : Ty} (hsub : Ty.sub a b = true) (h : inhabited a = true) :
    inhabited b = true := by
  obtain ⟨w, v, hw, hv⟩ := (inhabited_iff_fits a).mp h
  exact inhabited_of_fits w hw b v (fits_sub w hsub v hv)

theorem inhabited_subN {a b : Ty} (hsub : Ty.subN a b = true) (h : inhabited a = true) :
    inhabited b = true := by
  obtain ⟨w, v, hw, hv⟩ := (inhabited_iff_fits a).mp h
  exact inhabited_of_fits w hw b v (fits_subN w hsub v hv)

/-- Normalization keeps inhabitance (the checker's types are normal forms). -/
theorem inhabited_normalize (t : Ty) : inhabited t.normalize = inhabited t := by
  apply Bool.eq_iff_iff.mpr
  rw [inhabited_iff_fits, inhabited_iff_fits]
  constructor
  · rintro ⟨w, v, hw, h⟩
    exact ⟨w, v, hw, (fits_normalize w t v).mp h⟩
  · rintro ⟨w, v, hw, h⟩
    exact ⟨w, v, hw, (fits_normalize w t v).mpr h⟩

theorem inhabited_join (a b : Ty) : inhabited (Ty.join a b) = (inhabited a || inhabited b) :=
  inhabited_normalize (.union a b)

/-! ### The column check (rows 127 and 149) -/

/-- **The column check, read through membership (proved).** A column is admitted exactly when it
is the designed bottom or has a member in some world that declares no name. -/
theorem admitColumn_iff (t : Ty) :
    admitColumn t = true ↔
      t.normalize = .never ∨ ∃ (w : World) (v : Val), w.types = [] ∧ Fits w v t := by
  unfold admitColumn
  rw [Bool.or_eq_true, beq_iff_eq, inhabited_iff_fits]

/-- **E4-TYPED-CE-015, the counterexample (proved):** `prod never nat` has no member in any
world, and it is canonical, not `never`. -/
theorem prod_never_nat_empty (w : World) (v : Val) : ¬ Fits w v (.prod .never .nat) := by
  intro h
  obtain ⟨_, _, _, h, _⟩ := member_prod.mp h
  exact member_never h

theorem except_never_never_empty (w : World) (v : Val) : ¬ Fits w v (.except .never .never) := by
  intro h
  obtain ⟨_, _, h⟩ | ⟨_, _, h⟩ := member_except.mp h <;> exact member_never h

/-- And none under any allocation table, in DI-67's own words. -/
theorem prod_never_nat_no_hasTy (v : Val) (alloc : List String) :
    Val.hasTy v (.prod .never .nat) alloc = false := by
  cases h : Val.hasTy v (.prod .never .nat) alloc with
  | false => rfl
  | true => exact absurd (inhabited_of_hasTy _ v alloc h) (by decide)

/-- **E4-TYPED-CE-015, the repair at the column (proved):** the column check refuses both. -/
theorem admitColumn_prod_never_nat : admitColumn (.prod .never .nat) = false := by
  decide +kernel

theorem admitColumn_except_never_never : admitColumn (.except .never .never) = false := by
  decide +kernel

/-! ## Flat carriers, tag payloads, fiber handles (granted 2026-10-01, seat D2)

The case analyses on `Ty` that M5's denotation lemma (`Laws/Program/Typed/Denotation.lean`)
reads and that row 132 keeps in this module. -/

/-- **Membership at a flat carrier is `FlatFits`** (proved): the converse of `flatFits_fits` on
the carriers `flatCarrier` admits (`Program/SigApp.lean`: the scalars, every handle but the
context and a mask's saved state, and a cell at any type). `provideService`'s denotation sets a context binding the provided value under
its key, and the `setContext` row demands `ServicesFit` (`Typed/Residual.lean`'s `fiberPre`),
which reads the key's carrier through `FlatFits`; the checker gives the value's membership at
that carrier, and a lawful signature's carriers are flat (`LawfulSig.services`). -/
theorem fits_flatFits {w : World} {v : Val} {t : Ty} (hflat : flatCarrier t = true)
    (h : Fits w v t) : FlatFits w v t := by
  cases t with
  | unit | nat | string | bool =>
    replace h := (member_leaf rfl).mp h
    simp only [Val.hasTy] at h
    split at h
    · trivial
    · cases h
  | handle target =>
    have hboth := Bool.and_eq_true_iff.mp hflat
    have hne : target ≠ Ty.contextTarget := bne_iff_ne.mp hboth.1
    have hmask : target ≠ Ty.maskRestoreTarget := bne_iff_ne.mp hboth.2
    replace h := (fits_capability rfl).mp h
    simp only [Capability] at h
    simp only [FlatFits]
    split at h
    · exact h
    · exact absurd h hmask
    · exact absurd h.1 hne
  | refOf t =>
    replace h := (fits_capability rfl).mp h
    simp only [Capability] at h
    simp only [FlatFits]
    split at h
    · exact h
    · exact h.elim
  | _ => exact Bool.noConfusion hflat

/-- **A tag hit's payload fits the payload type** (proved): the membership form of
`Ty.payload_hasTy` (`Laws/Program/Decision.lean`). A `select` on a tag decision binds the hit's
payload at `payloadTy` (`Decision.arms`), so the chosen arm's point is typed only if the payload
fits there: the two-cell list fits only a member tagged with the hit's tag, whose payload type is
one of the payloads `payloadTy` joins. -/
theorem fits_tagPayload {w : World} {c : Ty} {v p : Val} {tag : String} {P : Ty}
    (hc : Ty.taggedColumn c = true) (hv : Fits w v c)
    (hp : Val.tagPayload? tag v = some p) (hP : Ty.payloadTy tag c = some P) : Fits w p P := by
  obtain rfl : v = Val.list [Val.str tag, p] := by
    unfold Val.tagPayload? at hp
    split at hp
    · rename_i t x
      split at hp
      · rename_i h
        simp only [Option.some.injEq] at hp
        subst hp
        simp only [beq_iff_eq] at h
        subst h
        rfl
      · exact nomatch hp
    · exact nomatch hp
  obtain ⟨m, hm, hvm⟩ := (fits_members w _ c).mpr hv
  have hcm := List.all_eq_true.mp hc m hm
  obtain ⟨q, hmq, hq⟩ : ∃ q, Ty.payloadOf tag m = some q ∧ Fits w p q := by
    cases m with
    | prod a b =>
      cases a with
      | lit t =>
        obtain ⟨x, y, hxy, hx, hy⟩ := (fits_prod_iff w _ _ b).mp hvm
        simp only [Store.Val.list.injEq, List.cons.injEq, and_true] at hxy
        obtain ⟨rfl, rfl⟩ := hxy
        cases beq_iff_eq.mp ((member_leaf rfl).mp hx)
        exact ⟨b, ite_eq_left rfl, hy⟩
      | _ => exact Bool.noConfusion hcm
    | unit | nat | string | bool | lit _ | int => cases (member_leaf rfl).mp hvm
    | _ => exact Bool.noConfusion hcm
  have hmem : q ∈ c.members.filterMap (Ty.payloadOf tag) := List.mem_filterMap.mpr ⟨m, hm, hmq⟩
  unfold Ty.payloadTy at hP
  split at hP
  · rename_i hnil
    rw [hnil] at hmem
    exact absurd hmem List.not_mem_nil
  · simp only [Option.some.injEq] at hP
    subst hP
    rw [fits_normalize, fits_ofMembers]
    exact ⟨q, hmem, hq⟩

end Effect4.Program.Typed
