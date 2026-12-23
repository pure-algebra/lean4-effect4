import Effect4.Program.Admit
import Effect4.Laws.Machine.Handles
import Effect4.Laws.Program.Typed
import Effect4.Laws.Program.TypeAlgebra
import Effect4.Laws.Auto.Inversion
import Effect4.Laws.Auto.Semantics

/-!
# Program.Admit — what a checked decision and a checked replay establish

Rows: DI-26 (the failure branch of an external answer), DI-62 (the error image), DI-17
(environments at an allocation state). Battery: `Test/Api/ExternalContract.lean`,
`Test/Api/AcquireHandleContract.lean`, and the pins in `Test/Program/TypedContract.lean`.

This module owns the laws of `src/Effect4/Program/Admit.lean`: which row a passed decision
check identifies, what the accepted answer's converted value is typed as and in which
allocation table, that an accepted completion names only live handles, and that a checked
replay walks exactly the tape the unchecked one walks. Since 2026-09-09 it also owns the
error side of that boundary — the round-trip laws of `errOf`/`valOfErr`, the bridge from
`errAdmits` (`src/Effect4/Program/Compile.lean`) to the parameterised fold `reasonAdmits`
(`src/Effect4/Program/ErrorImage.lean`), `hasTyCause`, and the two failure-branch theorems
that stand beside the three success-only ones.

What it refuses to claim: nothing here types a whole machine, a reachable point or a
retained state; `external_error_typed` is a statement about one accepted completion at one
parked call, and `hasTyCause` reads a *reified* cause, never a live fiber's.

`Program/ErrorImage` is below `Native` and `Typed`; the executable wrappers live in
`Program/Typed`. The laws here import those definitions and do not duplicate them.
-/

namespace Effect4.Program
open Effect4 Effect4.Machine

/-- Prepared evaluation is the existing native decision step.

Placement: concept `translation-simulation`, proposed claim `native-prepared-step` (compatibility).
Consumer: the native engine's prepared step. Reach: every source, machine, decision and fuel.
The observation includes the full machine and command-sufficiency flag.
It establishes no admission, progress, lowering relation or machine/tree relation.
It serves R6 at the native execution interface (decisions row 391). -/
theorem Prepared.step_eq (prepared : Prepared) (fuel : Nat) (machine : NativeMachine)
    (decision : NativeDecision) :
    prepared.step fuel machine decision =
      (letI := evaluatorFor prepared.program prepared.table
       stepDecisionState (interpOf prepared.program prepared.table) fuel machine decision) := by
  unfold Prepared.step
  rw [prepared.interp_eq, prepared.evaluator_eq]

/-- The executable lookup reads exactly the handle kinds counted by `MintedIn`. -/
theorem handleLive_eq (m : NativeMachine) (code : UInt8 × Nat) :
    handleLive m code =
      match Handle.ofCode code with
      | some h => h.existsIn m.world
      | none => true := by
  unfold handleLive Handle.ofCode
  cases hk : HandleKind.ofByte? code.1 with
  | none => rfl
  | some kind =>
    cases kind <;> simp [Handle.existsIn, RunMachine.world] <;> rfl

/-- Every recognized handle in the value is live, in the existing judgment. -/
theorem mintedIn_iff_MintedIn (m : NativeMachine) (v : Val) :
    mintedIn m v = true ↔ MintedIn m v.keys := by
  constructor
  · intro hm handle hh
    rw [Val.keys_eq_handles] at hh
    obtain ⟨code, hc, hd⟩ := List.mem_filterMap.mp hh
    have hv := List.all_eq_true.mp hm code hc
    rw [handleLive_eq, hd] at hv
    exact hv
  · intro hm
    apply List.all_eq_true.mpr
    intro code hc
    rw [handleLive_eq]
    cases hd : Handle.ofCode code with
    | none => rfl
    | some handle =>
      apply hm handle
      rw [Val.keys_eq_handles]
      exact List.mem_filterMap.mpr ⟨code, hc, hd⟩

/-- A successful decision check identifies the row of the actual guard token. -/
theorem admitted_row (app : SigApp) (m : NativeMachine) (fiber : FiberId) (token : Nat)
    (answer : Completion Val Err Defect FiberId Ann)
    (h : admit app m (.answerAsync fiber token answer) = none) :
    ∃ i request row, requestOf m fiber token = some (.external i, request) ∧
      externalRow app.rows i = some row ∧ admitAnswer app.types row m fiber token answer = none := by
  simp only [admit] at h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> try cases h
  exact ⟨_, _, _, by assumption, by assumption, h⟩

/-- With no host table, every host answer is refused, whatever the parked machine holds.
This is the runtime boundary behind M6's no-host-answer scope (row 95, `E4-SCHED-CE-015`). -/
theorem emptyTable_refuses_every_answer (m : NativeMachine) (fiber : FiberId) (token : Nat)
    (answer : Completion Val Err Defect FiberId Ann) :
    admit {} m (.answerAsync fiber token answer) ≠ none := by
  intro accepted
  obtain ⟨i, _, _, _, hrow, _⟩ := admitted_row {} m fiber token answer accepted
  have absent : externalRow ({} : SigApp).rows i = none := rfl
  rw [absent] at hrow
  cases hrow

/-- A successful conversion returns a value with the declared type in the resulting
allocation table. The input scalar index is not itself claimed to have a handle type. -/
theorem externalValue_typed (decls : TyDecls) (ty : Ty) (allocated allocated' : List String) (value result : Val)
    (h : externalValue decls ty allocated value = some (allocated', result)) :
    Val.memberIn decls result ty allocated' = true := by
  unfold externalValue at h
  split at h
  · rename_i target index
    split at h
    · rename_i ha
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [Bool.and_eq_true, beq_iff_eq] at ha
      obtain ⟨ht, rfl⟩ := ha
      have hk : HandleKind.ofByte? 7 = some .external := rfl
      rw [Val.memberIn_handle]
      simp only [Val.hasTy, hk, ht, Bool.true_and]
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem?_cons_zero]
      change decide (target = target) = true
      exact of_decide_eq_self_eq_true target
    · cases h
  · split at h
    · rename_i ha
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact (Bool.and_eq_true_iff.mp ha).1
    · cases h

/-- Every accepted conversion either keeps a handle-free value and the allocation table,
or constructs exactly the external handle at the old table's next index. -/
theorem externalValue_internalFree (decls : TyDecls) (ty : Ty) (allocated allocated' : List String)
    (value result : Val)
    (h : externalValue decls ty allocated value = some (allocated', result)) :
    (allocated' = allocated ∧ result = value ∧ result.handles = []) ∨
      ∃ target, ty = .handle target ∧ externalHandleTarget target = true ∧
        value = .nat allocated.length ∧ allocated' = allocated ++ [target] ∧
        result = Value.external allocated.length := by
  unfold externalValue at h
  split at h
  · rename_i target index
    split at h
    · rename_i ha
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨ht, hi⟩ := Bool.and_eq_true_iff.mp ha
      have hi : index = allocated.length := beq_iff_eq.mp hi
      subst index
      exact Or.inr ⟨target, rfl, ht, rfl, rfl, rfl⟩
    · cases h
  · split at h
    · rename_i ha
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact Or.inl ⟨rfl, rfl, List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp ha).2⟩
    · cases h

/-- The host supplies handle-free data even when conversion allocates: that arm takes the
next scalar index, not a host-created handle. -/
theorem externalValue_input_handleFree (decls : TyDecls) (ty : Ty) (allocated allocated' : List String)
    (value result : Val)
    (h : externalValue decls ty allocated value = some (allocated', result)) : value.handles = [] := by
  rcases externalValue_internalFree decls ty allocated allocated' value result h with
    ⟨_, rfl, free⟩ | ⟨_, _, _, rfl, _, _⟩
  · exact free
  · rfl

/-- Admission returns a conversion whose actual output, including a freshly minted
handle, inhabits the parked row's answer type. -/
theorem external_answer_typed (app : SigApp) (m : NativeMachine)
    (fiber : FiberId) (token : Nat) (value : Val)
    (h : admit app m (.answerAsync fiber token (.ofExit (.success value))) = none) :
    ∃ i request row allocated result, requestOf m fiber token = some (.external i, request) ∧
      externalRow app.rows i = some row ∧
      externalValue app.types row.answer m.state.externals.allocated value = some (allocated, result) ∧
      Val.memberIn app.types result row.answer allocated = true := by
  obtain ⟨i, request, row, hp, hr, ha⟩ := admitted_row app m fiber token _ h
  cases hv : externalValue app.types row.answer m.state.externals.allocated value with
  | none => simp [admitAnswer, hv] at ha
  | some converted =>
    obtain ⟨allocated, result⟩ := converted
    exact ⟨i, request, row, allocated, result, hp, hr, hv,
      externalValue_typed _ _ _ _ _ _ hv⟩

/-- A row's own admission (`externalAdmits`, the row protocol's check) has the same typed
conversion as the decision path. -/
theorem external_oracle_typed (app : SigApp) (i : Nat) (value : Val)
    (allocated : List String)
    (h : externalAdmits app i (.ofExit (.success value)) allocated = true) :
    ∃ row allocated' result, externalRow app.rows i = some row ∧
      externalValue app.types row.answer allocated value = some (allocated', result) ∧
      Val.memberIn app.types result row.answer allocated' = true := by
  cases hr : externalRow app.rows i with
  | none => simp [externalAdmits, hr] at h
  | some row =>
    cases hv : externalValue app.types row.answer allocated value with
    | none => simp [externalAdmits, hr, hv] at h
    | some converted =>
      obtain ⟨allocated', result⟩ := converted
      exact ⟨row, allocated', result, rfl, hv, externalValue_typed _ _ _ _ _ _ hv⟩

/-! ## The error image and the failure branch

Rows DI-62 and DI-26. The three theorems above are success-only, and `errAdmits`
(`src/Effect4/Program/Compile.lean`) was cited by no theorem at all. What follows closes
that side: `errOf` and `valOfErr` are partial inverses, `errAdmits` *is* the parameterised
fold of `src/Effect4/Program/ErrorImage.lean` at `Val.hasTy`, and an accepted failing
completion carries a cause every reason of which stays inside the parked row's error column.

The bridge is the load-bearing one. At the S2 cutover `errAdmits`'s body is replaced by
`reasonAdmits (fun v t => Val.hasTy v t) ty r`; `errAdmits_eq_reasonAdmits` is the receipt
that the replacement changes no verdict on any reason, so `admitAnswer`, `externalAdmits`,
every tape and every golden read the same. Source of the proofs: scout B
(`git:9455bff50:docs/research/2026-09-09-scout-proof-statements.md` §3), reproved here against the
production definitions unchanged. -/

/-! ### The error payload (decisions row 120)

A payload is a handle-free record frame (`Payload`, `Machine/Alphabets.lean`). Its image is the
frame (`Payload.image`, exact by the subtype's laws), `errOf` reads it in its last arm, and
`valOfErr` gives it back. A value of an admitted record error type is one
(`isPayload_of_hasTy_record`): its field types are payload-admissible (`payloadFieldTy`), so it
holds no handle (`handles_of_payloadFieldTy`) and its membership reads no allocation table
(`hasTy_payloadFieldTy_allocation`). Concepts: `exact-codecs` (the image) and `store-typing` (no
handle by the type); requirement R3. -/

/-- A record frame's value column: `Record.entries` reads only the frame
`ctor 0 [list names, list values]`. A step of `errOf_payload`. -/
theorem frame_of_entries {v : Val} (h : (Record.entries v).isSome = true) :
    ∃ ns xs, v = .ctor 0 [.list ns, .list xs] := by
  cases hp : recordParts? v with
  | none =>
    have hnone : Record.entries v = none := by
      simp only [Record.entries, hp, Option.bind_eq_bind, Option.bind_none]
    rw [hnone] at h
    exact Bool.noConfusion h
  | some parts =>
    obtain ⟨ns, xs⟩ := parts
    exact ⟨ns, xs, Typed.recordParts?_eq_some hp⟩

/-- On a constructor frame `errOf` is its last arm: the payload reader's answer. -/
theorem errOf_ctor (i : Nat) (args : List Val) :
    errOf (.ctor i args) = match Payload.image.ofVal (.ctor i args) with
      | some p => .payload p
      | none => .boom := rfl

/-- **A payload's value reads back as the payload** (decisions row 120): its frame matches none
of `errOf`'s first three arms, and the last reads it through `Payload.image`. Concept
`exact-codecs`, claim `error-payload-exact` (R3); consumer `errOf_valOfErr`. -/
@[semantics "exact-codecs" (requirement := R3)]
theorem errOf_payload (p : Payload) : errOf p.val = .payload p := by
  obtain ⟨ns, xs, hv⟩ := frame_of_entries (entries_of_isPayload p.property)
  have hread : Payload.image.ofVal p.val = some p := Payload.image.ofVal_toVal p
  rw [hv] at hread ⊢
  rw [errOf_ctor, hread]

/-- `errOf` of a value the payload carrier holds. -/
theorem errOf_of_isPayload {v : Val} (h : isPayload v = true) : errOf v = .payload ⟨v, h⟩ :=
  errOf_payload ⟨v, h⟩

theorem payloadItemTys_iff (ts : List Ty) :
    payloadItemTys ts = true ↔ ∀ t ∈ ts, payloadFieldTy t = true := by
  induction ts with
  | nil => simp only [payloadItemTys, List.not_mem_nil, false_implies, implies_true]
  | cons t ts ih =>
    rw [payloadItemTys, Bool.and_eq_true, ih, List.forall_mem_cons]

theorem payloadFieldTys_iff (fs : List (String × Bool × Ty)) :
    payloadFieldTys fs = true ↔ ∀ q ∈ fs, payloadFieldTy q.2.2 = true := by
  induction fs with
  | nil => simp only [payloadFieldTys, List.not_mem_nil, false_implies, implies_true]
  | cons q fs ih =>
    obtain ⟨n, o, t⟩ := q
    rw [payloadFieldTys, Bool.and_eq_true, ih, List.forall_mem_cons]

/-- An admitted record error type's fields are payload-admissible. -/
theorem payloadFieldTys_of_payloadRecordTy {fs : List (String × Bool × Ty)}
    (h : payloadRecordTy fs = true) : payloadFieldTys fs = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

/-- **Membership at a payload-admissible type reads no allocation table**: such a type names
no handle, and only a handle's arm reads the table. Concept `store-typing`; a step of
`hasTy_rawSupported_allocation`'s record arm and of `isPayload_of_hasTy_record`. -/
theorem hasTy_payloadFieldTy_allocation :
    ∀ t : Ty, payloadFieldTy t = true →
      ∀ (v : Val) (allocated : List String), Val.hasTy v t allocated = Val.hasTy v t [] := by
  intro t
  induction t with
  | unit | nat | int | string | bool | lit _ | null | undefined | number | bytes =>
    intro _ v allocated
    rfl
  | option a iha =>
    intro hp v allocated
    have ih := fun x => iha hp x allocated
    simp only [Val.hasTy, ih]
  | list a iha =>
    intro hp v allocated
    have ih := fun x => iha hp x allocated
    simp only [Val.hasTy, ih]
  | prod a b iha ihb | except a b iha ihb | map a b iha ihb | union a b iha ihb =>
    intro hp v allocated
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hp
    have ih1 := fun x => iha ha x allocated
    have ih2 := fun x => ihb hb x allocated
    simp only [Val.hasTy, ih1, ih2]
  | tuple ts ih =>
    intro hp v allocated
    have hts := (payloadItemTys_iff ts).mp hp
    have hcheck : Val.itemCheckers ts allocated = Val.itemCheckers ts [] := by
      rw [Val.itemCheckers_eq_map, Val.itemCheckers_eq_map]
      apply List.map_congr_left
      intro t ht
      exact funext fun x => ih t ht (hts t ht) x allocated
    simp only [Val.hasTy, hcheck]
  | record fs ih =>
    intro hp v allocated
    have hfs := (payloadFieldTys_iff fs).mp hp
    have hcheck : Val.fieldCheckers fs allocated = Val.fieldCheckers fs [] := by
      rw [Val.fieldCheckers_eq_map, Val.fieldCheckers_eq_map]
      apply List.map_congr_left
      intro q hq
      simp only [Val.checkerOf, funext fun x => ih q hq (hfs q hq) x allocated]
    simp only [Val.hasTy, hcheck]
  -- every type a payload excludes: `payloadFieldTy` refuses it
  | _ =>
    intro hp
    exact nomatch hp

/-- A list whose every member holds no handle holds none. -/
theorem handlesList_eq_nil {xs : List Val} (h : ∀ x ∈ xs, x.handles = []) :
    Store.Val.handlesList xs = [] := by
  rw [Store.Val.handlesList_eq_flatMap, List.flatMap_eq_nil_iff]
  exact h

/-- Every item a tuple check admits passes one of the item checkers. -/
theorem itemsHasTy_mem (cs : List (Val → Bool)) (xs : List Val) (h : itemsHasTy cs xs = true) :
    ∀ x ∈ xs, ∃ c ∈ cs, c x = true := by
  fun_induction itemsHasTy cs xs with
  | case1 => exact fun _ hx => absurd hx List.not_mem_nil
  | case2 c cs x xs ih =>
    obtain ⟨hc, hrest⟩ := Bool.and_eq_true_iff.mp h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨c, List.mem_cons_self, hc⟩
    · obtain ⟨c', hc', hy'⟩ := ih hrest y hy
      exact ⟨c', List.mem_cons_of_mem c hc', hy'⟩
  | case3 => exact nomatch h

/-- The named read admits only string names, and every value it admits passes one of the
field checkers. -/
theorem namedHasTy_mem (cs : List (String × Bool × (Val → Bool))) (ns xs : List Val)
    (h : namedHasTy cs ns xs = true) :
    (∀ n ∈ ns, ∃ s, n = .str s) ∧ ∀ x ∈ xs, ∃ c ∈ cs, c.2.2 x = true := by
  fun_induction namedHasTy cs ns xs with
  | case1 => exact ⟨fun _ hn => absurd hn List.not_mem_nil, fun _ hx => absurd hx List.not_mem_nil⟩
  | case2 =>
    exact ⟨fun _ hn => absurd hn List.not_mem_nil, fun _ hx => absurd hx List.not_mem_nil⟩
  | case3 o c cs m ns x xs ih =>
    obtain ⟨hc, hrest⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hn, hx⟩ := ih hrest
    refine ⟨fun n' hn' => ?_, fun y hy => ?_⟩
    · rcases List.mem_cons.mp hn' with rfl | hn'
      · exact ⟨m, rfl⟩
      · exact hn n' hn'
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨(m, o, c), List.mem_cons_self, hc⟩
      · obtain ⟨c', hc', hy'⟩ := hx y hy
        exact ⟨c', List.mem_cons_of_mem _ hc', hy'⟩
  | case4 n o c cs m ns x xs _ ih =>
    obtain ⟨hn, hx⟩ := ih (Bool.and_eq_true_iff.mp h).2
    refine ⟨hn, fun y hy => ?_⟩
    obtain ⟨c', hc', hy'⟩ := hx y hy
    exact ⟨c', List.mem_cons_of_mem _ hc', hy'⟩
  | case5 => exact nomatch h

/-- **A value of a payload-admissible type holds no handle** (decisions row 120): the type is
first-order and names no handle, fiber, cell, deferred or nominal reference at any node, and
excludes `unknown`, whose members may hold any. Concept `store-typing`, the host boundary
(`docs/core/host-boundary.md` §5). The carrier holds handle-free frames only, which keeps the six
handle-freeness lemmas unconditional; this lemma makes every admitted record error such a frame.
Consumer: `isPayload_of_hasTy_record`. -/
@[semantics "store-typing" (requirement := R6)]
theorem handles_of_payloadFieldTy :
    ∀ t : Ty, payloadFieldTy t = true → ∀ v : Val, Val.hasTy v t = true → v.handles = [] := by
  intro t
  induction t with
  | unit | nat | int | string | bool | lit _ | null | undefined | number | bytes =>
    intro _ v hv
    cases v with
    | list xs => exact nomatch hv
    | pair a b => exact nomatch hv
    | some a => exact nomatch hv
    | ctor i args => exact nomatch hv
    | handle k n => exact nomatch hv
    | _ => rfl
  | option a iha =>
    intro hp v hv
    rcases Val.hasTy_option_inv_at hv with rfl | ⟨x, rfl, hx⟩
    · rfl
    · exact iha hp x hx
  | list a iha =>
    intro hp v hv
    obtain ⟨vs, hvs, hall⟩ := Val.hasTy_list_inv_at hv
    have hnil := handlesList_eq_nil fun x hx => iha hp x (hall x hx)
    rcases Val.asList?_exact hvs with rfl | rfl
    · exact hnil
    · show Store.Val.handlesList [.list vs] = []
      rw [Store.Val.handlesList_cons, Store.Val.handles, hnil]
      rfl
  | prod a b iha ihb =>
    intro hp v hv
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hp
    obtain ⟨x, y, rfl, hx, hy⟩ := Val.hasTy_prod_inv_at hv
    show Store.Val.handlesList [x, y] = []
    exact handlesList_eq_nil fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact iha ha z hx
      · rcases List.mem_singleton.mp hz with rfl
        exact ihb hb z hy
  | except e a ihe iha =>
    intro hp v hv
    obtain ⟨he, ha⟩ := Bool.and_eq_true_iff.mp hp
    simp only [Val.hasTy] at hv
    split at hv
    · next err =>
      show Store.Val.handlesList [err] = []
      rw [Store.Val.handlesList_cons, ihe he err hv]
      rfl
    · next val =>
      show Store.Val.handlesList [val] = []
      rw [Store.Val.handlesList_cons, iha ha val hv]
      rfl
    · exact nomatch hv
  | map k t ihk iht =>
    intro hp v hv
    obtain ⟨hk, ht⟩ := Bool.and_eq_true_iff.mp hp
    simp only [Val.hasTy] at hv
    split at hv
    · next es =>
      have hall := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hv).2
      show Store.Val.handlesList es = []
      refine handlesList_eq_nil fun e he => ?_
      have hentry := hall e he
      split at hentry
      · next a x =>
        obtain ⟨ha, hx⟩ := Bool.and_eq_true_iff.mp hentry
        show a.handles ++ x.handles = []
        rw [ihk hk a ha, iht ht x hx]
        rfl
      · exact nomatch hentry
    · exact nomatch hv
  | union l r ihl ihr =>
    intro hp v hv
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hp
    rcases Bool.or_eq_true_iff.mp hv with h | h
    · exact ihl hl v h
    · exact ihr hr v h
  | tuple ts ih =>
    intro hp v hv
    have hts := (payloadItemTys_iff ts).mp hp
    simp only [Val.hasTy] at hv
    split at hv
    · next xs =>
      rw [Val.itemCheckers_eq_map] at hv
      show Store.Val.handlesList xs = []
      refine handlesList_eq_nil fun x hx => ?_
      obtain ⟨c, hc, hcx⟩ := itemsHasTy_mem _ xs hv x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
      exact ih t ht (hts t ht) x hcx
    · exact nomatch hv
  | record fs ih =>
    intro hp v hv
    have hfs := (payloadFieldTys_iff fs).mp hp
    cases hparts : recordParts? v with
    | none => rw [Val.hasTy_record_none hparts] at hv; exact nomatch hv
    | some parts =>
      obtain ⟨ns, xs⟩ := parts
      rw [Val.hasTy_record hparts] at hv
      obtain ⟨hns, hxs⟩ := namedHasTy_mem _ ns xs hv
      rw [Typed.recordParts?_eq_some hparts]
      show Store.Val.handlesList [.list ns, .list xs] = []
      have hnames : Store.Val.handlesList ns = [] := handlesList_eq_nil fun n hn => by
        obtain ⟨s, rfl⟩ := hns n hn
        rfl
      have hvalues : Store.Val.handlesList xs = [] := handlesList_eq_nil fun x hx => by
        obtain ⟨c, hc, hcx⟩ := hxs x hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
        exact ih q (Ty.mem_canon hq) (hfs q (Ty.mem_canon hq)) x hcx
      rw [Store.Val.handlesList_cons, Store.Val.handlesList_cons, Store.Val.handlesList_nil,
        Store.Val.handles, Store.Val.handles, hnames, hvalues]
      rfl
  -- every type a payload excludes: `payloadFieldTy` refuses it
  | _ =>
    intro hp
    exact nomatch hp

/-- **A value of an admitted record error type is a payload** (decisions row 120): a record
frame (`RecordChecks.entries`) that holds no handle (`handles_of_payloadFieldTy`), at any
allocation table. Concept `residual-program-typing`, R3; consumer
`valOfErr_errOf_rawSupported`'s record arm, hence `errOf_ne_boom_of_supported`. -/
@[semantics "residual-program-typing" (requirement := R3)]
theorem isPayload_of_hasTy_record {fs : List (String × Bool × Ty)} {v : Val}
    {allocated : List String} (hfs : payloadFieldTys fs = true)
    (hv : Val.hasTy v (.record fs) allocated = true) : isPayload v = true := by
  have hv' : Val.hasTy v (.record fs) = true := by
    rw [← hasTy_payloadFieldTy_allocation (.record fs) hfs v allocated]
    exact hv
  obtain ⟨es, hes, _⟩ := RecordChecks.entries hv'
  have hh := handles_of_payloadFieldTy (.record fs) hfs v hv'
  unfold isPayload
  rw [hes, hh]
  rfl

/-- A value read out of the error alphabet rebuilds the same error (`errOf` on the left
inverse of `valOfErr`). `boom` has no image, so it is excluded by the hypothesis rather than
by a side condition. A payload rebuilds through the last arm (`errOf_payload`). -/
theorem errOf_valOfErr (e : Err) (v : Val) (h : valOfErr e = some v) : errOf v = e := by
  cases e with
  | boom => cases h
  | tag n => cases Option.some.inj h; rfl
  | tagged t m => cases Option.some.inj h; rfl
  | text s => cases Option.some.inj h; rfl
  | payload p => cases Option.some.inj h; exact errOf_payload p

/-- A value that is not collapsed by `errOf` is recovered by `valOfErr`. The premise is the
collapse itself: `errOf` sends every unrecognised shape to `boom`, and a collapse has no
inverse. Natural, text, two-string and record payloads all have an exact inverse (DI-62,
decisions row 120). The cases are `errOf`'s own (`fun_cases`). -/
theorem valOfErr_errOf (v : Val) (h : errOf v ≠ .boom) : valOfErr (errOf v) = some v := by
  revert h
  fun_cases errOf v with
  | case4 _ p _ _ _ hp =>
    intro _
    exact (congrArg some (Payload.image.ofVal_exact hp)).symm
  | case5 =>
    intro h
    exact absurd rfl h
  | _ =>
    intro _
    rfl

theorem hasTy_isTagTy_allocation (ty : Ty) (v : Val) (allocated : List String)
    (ht : isTagTy ty = true) : Val.hasTy v ty allocated = Val.hasTy v ty [] := by
  induction ty with
  | string | lit _ => rfl
  | union a b iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp ht
    simp only [Val.hasTy, iha ha, ihb hb]
  | _ => contradiction

theorem isTagTy_string (ty : Ty) (v : Val) (allocated : List String)
    (ht : isTagTy ty = true) (hv : Val.hasTy v ty allocated = true) :
    ∃ s : String, v = Val.str s := by
  induction ty with
  | string =>
    cases v with
    | str s => exact ⟨s, rfl⟩
    | _ => simp [Val.hasTy] at hv
  | lit s =>
    cases v with
    | str s' => exact ⟨s', rfl⟩
    | _ => simp [Val.hasTy] at hv
  | union a b iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp ht
    obtain h | h := Bool.or_eq_true_iff.mp hv
    · exact iha ha h
    · exact ihb hb h
  | _ => contradiction

/-- The structural error profile has allocation-independent membership. -/
private theorem hasTy_rawSupported_allocation (ty : Ty) (v : Val) (allocated : List String)
    (hs : rawSupportedErrTy ty = true) : Val.hasTy v ty allocated = Val.hasTy v ty [] := by
  induction ty with
  | never | nat | string | lit _ => rfl
  | prod a b _ _ =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hs
    simp only [Val.hasTy]
    cases v with
    | list vs =>
      cases vs with
      | nil => rfl
      | cons x xs =>
        cases xs with
        | nil => rfl
        | cons y ys =>
          cases ys with
          | nil =>
            simp only [hasTy_isTagTy_allocation a x allocated ha,
              hasTy_isTagTy_allocation b y allocated hb]
          | cons _ _ => rfl
    | _ => rfl
  | union a b iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hs
    simp only [Val.hasTy, iha ha, ihb hb]
  -- a record payload (decisions row 120): its field types read no table
  | record fs _ =>
    exact hasTy_payloadFieldTy_allocation (.record fs) (payloadFieldTys_of_payloadRecordTy hs)
      v allocated
  -- every constructor outside the error profile; a wildcard, so a new constructor never
  -- touches this proof
  | _ =>
    simp only [rawSupportedErrTy] at hs
    contradiction

/-- Row DI-62. Supported error membership does not depend on resource allocation. -/
theorem hasTy_supported_allocation (ty : Ty) (v : Val) (allocated : List String)
    (hs : supportedErrTy ty = true) : Val.hasTy v ty allocated = Val.hasTy v ty [] := by
  rw [← hasTy_normalize ty v allocated, ← hasTy_normalize ty v []]
  exact hasTy_rawSupported_allocation ty.normalize v allocated hs

/-- Values in the structural error profile recover from the closed error image. -/
private theorem valOfErr_errOf_rawSupported (ty : Ty) (v : Val) (allocated : List String)
    (hs : rawSupportedErrTy ty = true) (hv : Val.hasTy v ty allocated = true) :
    valOfErr (errOf v) = some v := by
  induction ty with
  | never => simp only [Val.hasTy] at hv; contradiction
  | nat =>
    obtain ⟨n, rfl⟩ := Val.hasTy_nat_inv hv
    rfl
  | string =>
    obtain ⟨s, rfl⟩ := Val.hasTy_string_inv hv
    rfl
  | lit s =>
    cases v with
    | str s' =>
      simp only [Val.hasTy, beq_iff_eq] at hv
      subst hv
      rfl
    | _ => simp [Val.hasTy] at hv
  | prod a b _ _ =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hs
    cases v with
    | list vs =>
      cases vs with
      | nil => simp [Val.hasTy] at hv
      | cons x xs =>
        cases xs with
        | nil => simp [Val.hasTy] at hv
        | cons y ys =>
          cases ys with
          | cons _ _ => simp [Val.hasTy] at hv
          | nil =>
            simp only [Val.hasTy, Bool.and_eq_true_iff] at hv
            obtain ⟨hx, hy⟩ := hv
            obtain ⟨s, rfl⟩ := isTagTy_string a x allocated ha hx
            obtain ⟨m, rfl⟩ := isTagTy_string b y allocated hb hy
            rfl
    | _ => simp [Val.hasTy] at hv
  | union a b iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hs
    obtain h | h := Bool.or_eq_true_iff.mp hv
    · exact iha ha h
    · exact ihb hb h
  -- a record payload (decisions row 120): the value is a payload, which `errOf` reads
  | record fs _ =>
    rw [errOf_of_isPayload (isPayload_of_hasTy_record (payloadFieldTys_of_payloadRecordTy hs) hv)]
    rfl
  -- every constructor outside the error profile; a wildcard, so a new constructor never
  -- touches this proof
  | _ =>
    simp only [rawSupportedErrTy] at hs
    contradiction

/-- Row DI-62. Every admitted error value is recovered exactly from its closed error image. -/
theorem valOfErr_errOf_supported (ty : Ty) (v : Val) (allocated : List String)
    (hs : supportedErrTy ty = true) (hv : Val.hasTy v ty allocated = true) :
    valOfErr (errOf v) = some v := by
  apply valOfErr_errOf_rawSupported ty.normalize v allocated hs
  rw [hasTy_normalize]
  exact hv

/-- Row DI-62. The admitted error language excludes the payload-discarding `boom` case, record
payloads included (decisions row 120). Concept `residual-program-typing`, R3; consumers the
checker's failure rule (`errAdmits_errOf`) and `FitsCause`'s failure arm. It does not establish
that the admitted error types are complete against rc.112. -/
@[semantics "residual-program-typing" (requirement := R3)]
theorem errOf_ne_boom_of_supported (ty : Ty) (v : Val) (allocated : List String)
    (hs : supportedErrTy ty = true) (hv : Val.hasTy v ty allocated = true) :
    errOf v ≠ .boom := by
  intro collapsed
  have recovered := valOfErr_errOf_supported ty v allocated hs hv
  rw [collapsed] at recovered
  cases recovered

/-- A decoded closed error image contains no resource handles. -/
theorem valOfErr_keys (e : Err) (v : Val) (h : valOfErr e = some v) : v.keys = [] := by
  cases e with
  | boom => cases h
  | tag n => cases Option.some.inj h; rfl
  | tagged t m => cases Option.some.inj h; rfl
  | text s => cases Option.some.inj h; rfl
  -- a record payload: none by the carrier's own proof (decisions row 120)
  | payload p =>
    cases Option.some.inj h
    rw [Val.keys_eq_handles, handles_of_isPayload p.property]
    rfl

/-- Closed failure images contain no handles, including every decoded typed-failure
payload. This holds before admission, so neither host failure arm needs a new check. -/
theorem external_failure_internalFree (cause : CauseV) :
    (causeImage.toVal cause).handles = [] ∧
      ∀ error annotations, .fail error annotations ∈ cause.reasons →
        ∀ value, valOfErr error = some value → value.keys = [] := by
  exact ⟨causeImage_handleFree cause, fun error _ _ value h => valOfErr_keys error value h⟩

/-- An admitted host exit contributes no existing handle. Fresh external allocation occurs
only when preparing a success; reference-read completions are separate effect requests. -/
theorem admitAnswer_exit_keys (decls : TyDecls) (row : Row) (m : NativeMachine) (fiber : FiberId) (token : Nat)
    (exit : ExitV) (h : admitAnswer decls row m fiber token (.ofExit exit) = none) :
    (Completion.ofExit exit : Completion Val Err Defect FiberId Ann).keys = [] := by
  cases exit with
  | failure cause => rfl
  | success value =>
    cases hv : externalValue decls row.answer m.state.externals.allocated value with
    | none => simp only [admitAnswer, hv, Option.isNone_none, if_true] at h; cases h
    | some converted =>
      obtain ⟨allocated, result⟩ := converted
      have free := externalValue_input_handleFree decls row.answer m.state.externals.allocated
        allocated value result hv
      simp only [Completion.keys, exitKeys, Val.keys_eq_handles, free, List.filterMap_nil]

/-- Row DI-62. Converting a well-typed supported error gives an admitted failure reason. -/
theorem errAdmits_errOf (ty : Ty) (v : Val) (allocated : List String)
    (a : ReasonAnnotations Ann)
    (hs : supportedErrTy ty = true) (hv : Val.hasTy v ty allocated = true) :
    errAdmits [] ty (.fail (errOf v) a) = true := by
  simp only [errAdmits, Val.memberIn, reasonAdmits, valOfErr_errOf_supported ty v allocated hs hv]
  rw [← hasTy_supported_allocation ty v allocated hs]
  exact hv

/-- Row DI-31. `orDie` is `Defect.ofError` at the first failure: it retains text, package and
record payloads (decisions row 120), and the historical numeric and raw cases. -/
theorem orDieCause_fail (e : Err) : orDieCause (Cause.fail e) = Cause.die (Defect.ofError e) :=
  rfl

/-- A represented error (one with an image) becomes neither shape defect: `Defect.ofError` sends
only `boom` to `badName` and no error to `notImplemented`. Read off `valOfErr`, so no case of the
error alphabet is named. Concept `store-typing` (H2 part one's exclusion, decisions row 107);
consumers `ofError_errOf_ne_badName`, `shapeFree_die_of_fits` and the layer arm. -/
theorem Defect.ofError_shapeFree {e : Err} {v : Val} (h : valOfErr e = some v) :
    Defect.ofError e ≠ .badName ∧ Defect.ofError e ≠ .notImplemented := by
  cases e with
  | boom => cases h
  | _ => exact ⟨nofun, nofun⟩

/-- The production reason predicate is the shared fold at default-allocation membership. -/
theorem errAdmits_eq_reasonAdmits (ty : Ty) (r : Reason Err Defect FiberId Ann) :
    errAdmits [] ty r = reasonAdmits (fun v t => Val.hasTy v t) ty r := rfl

/-- The bridge as an equality of the two predicates. Stated because it is the shape a
rewrite under a higher-order argument wants; it needs `funext`, so it carries `Quot.sound`
and nothing below depends on it. -/
theorem reasonAdmits_hasTy (ty : Ty) :
    reasonAdmits (fun v t => Val.hasTy v t) ty = errAdmits [] ty :=
  funext fun r => (errAdmits_eq_reasonAdmits ty r).symm

/-- The cause fold at `Val.hasTy` is the reason-wise `errAdmits` the admission check runs
(`admitAnswer`'s failure branch, `src/Effect4/Program/Admit.lean`). Proved by induction on
the reason list rather than by `funext` on the predicate, so it stays at `[propext]` and so
do the two failure-branch theorems below. -/
theorem causeAdmits_hasTy (ty : Ty) (c : CauseV) :
    causeAdmits (fun v t => Val.hasTy v t) ty c = c.reasons.all (errAdmits [] ty) := by
  aesop

/-- On a reified failed exit the fold is applied to the cause it was built from. -/
theorem hasTyCause_exitErr_fold (c : CauseV) (e : Ty) :
    hasTyCause (Val.exitErr c) e = causeAdmits (fun w t => Val.hasTy w t) e c := by
  simp only [hasTyCause, Val.cause?_exitErr]

/-- The same, spelled with the production `errAdmits`: scout B's statement. -/
theorem hasTyCause_exitErr (c : CauseV) (e : Ty) :
    hasTyCause (Val.exitErr c) e = c.reasons.all (errAdmits [] e) := by
  rw [hasTyCause_exitErr_fold, causeAdmits_hasTy]

/-- Row DI-26. An accepted failing completion identifies the parked external row, and every
reason of its cause stays inside that row's declared error column. The counterpart of
`external_answer_typed` on the failure branch: no induction over programs or executions, only
the decision check's own arms. Defects and interruptions are admitted at every error column,
including `never` — a computation with no typed failure can still die or be interrupted. -/
theorem external_error_typed (table : RowTable) (m : NativeMachine)
    (fiber : FiberId) (token : Nat) (c : CauseV)
    (h : admit table m (.answerAsync fiber token (.ofExit (.failure c))) = none) :
    ∃ i request row, requestOf m fiber token = some (.external i, request) ∧
      externalRow table i = some row ∧ hasTyCause (Val.exitErr c) row.error = true := by
  obtain ⟨i, request, row, hp, hr, ha⟩ := admitted_row table m fiber token _ h
  refine ⟨i, request, row, hp, hr, ?_⟩
  rw [hasTyCause_exitErr]
  change (if c.reasons.any reservedDie then some (Refusal.reservedDefect fiber token)
    else if c.reasons.all (errAdmits [] row.error) then (none : Option Refusal)
    else some (.errorType fiber token row.error)) = none at ha
  split at ha
  · cases ha
  · split at ha
    · assumption
    · cases ha

/-- **An accepted failing completion carries no reserved defect** (decisions row 191,
`E4-HOST-CE-008`): the decision check refuses `badName` and `notImplemented` before it reads the
error column. The failure half of executable admission's agreement with the typed exit judgment
(`preflight_failure_noShapeDefect`, `Laws/Api/HostSession.lean`); the value half is row 97's. -/
theorem admit_failure_reservedFree (app : SigApp) (m : NativeMachine)
    (fiber : FiberId) (token : Nat) (c : CauseV)
    (h : admit app m (.answerAsync fiber token (.ofExit (.failure c))) = none) :
    c.reasons.any reservedDie = false := by
  obtain ⟨_, _, row, _, _, ha⟩ := admitted_row app m fiber token _ h
  change (if c.reasons.any reservedDie then some (Refusal.reservedDefect fiber token)
    else if c.reasons.all (errAdmits app.types row.error) then (none : Option Refusal)
    else some (.errorType fiber token row.error)) = none at ha
  cases hany : c.reasons.any reservedDie with
  | false => rfl
  | true => rw [if_pos hany] at ha; cases ha

/-- A row's own admission refuses the reserved defects too (`externalAdmits`, the row
protocol's check). -/
theorem externalAdmits_failure_reservedFree (app : SigApp) (i : Nat) (c : CauseV)
    (allocated : List String)
    (h : externalAdmits app i (.ofExit (.failure c)) allocated = true) :
    c.reasons.any reservedDie = false := by
  cases hr : externalRow app.rows i with
  | none => simp [externalAdmits, hr] at h
  | some row =>
    simp only [externalAdmits, hr, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    exact h.1

/-- A row's own admission has the same failure-branch guarantee as the decision path
(`external_error_typed`): an admitted failure's error has the row's error type. -/
theorem external_oracle_error_typed (table : RowTable) (i : Nat) (c : CauseV)
    (allocated : List String)
    (h : externalAdmits table i (.ofExit (.failure c)) allocated = true) :
    ∃ row, externalRow table i = some row ∧ hasTyCause (Val.exitErr c) row.error = true := by
  cases hr : externalRow table i with
  | none => simp [externalAdmits, hr] at h
  | some row =>
    refine ⟨row, rfl, ?_⟩
    rw [hasTyCause_exitErr]
    simp only [externalAdmits, hr, Bool.and_eq_true] at h
    exact h.2

/-- The request projection identifies the exact current code at the matching guard. -/
theorem requestOf_current (m : NativeMachine) (fiber : FiberId) (token : Nat)
    (op : NativeOp) (request : Val) (h : requestOf m fiber token = some (op, request)) :
    ∃ f controller cancel origin, m.fiber? fiber = some f ∧ f.parked = .withGuard token ∧
      f.frame.current = .async (.external op request origin) controller cancel := by
  cases hf : m.fiber? fiber with
  | none =>
    simp only [requestOf, hf, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
  | some f =>
    by_cases hp : f.parked = .withGuard token
    · simp only [requestOf, hf, guard, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, hp, ↓reduceIte] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨f, _, _, _, rfl, hp, by assumption⟩
      · cases h
    · simp only [requestOf, hf, guard, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, hp, ↓reduceIte] at h
      cases h

/-- An admitted delayed success on a live machine prepares the actual typed resume
code, using exactly the allocation table returned beside that code. -/
theorem external_prepared_answer_typed (program : NativeEff) (table : RowTable)
    (m : NativeMachine) (fiber : FiberId) (token : Nat) (value : Val)
    (hs : m.stuck = none)
    (ha : admit table m (.answerAsync fiber token (.ofExit (.success value))) = none) :
    ∃ i request row result, requestOf m fiber token = some (.external i, request) ∧
      externalRow table i = some row ∧
      (prepareAsyncAnswer (interpOf program table) m fiber token (.ofExit (.success value))).2 =
        .success result ∧
      Val.hasTy result row.answer
        (prepareAsyncAnswer (interpOf program table) m fiber token
          (.ofExit (.success value))).1.externals.allocated = true := by
  obtain ⟨i, request, row, allocated, result, hreq, hrow, hv, ht⟩ :=
    external_answer_typed table m fiber token value ha
  obtain ⟨f, controller, cancel, origin, hf, hp, hc⟩ := requestOf_current m fiber token _ _ hreq
  have hne : table.isEmpty = false := by
    cases table with
    | nil => simp [externalRow] at hrow
    | cons row rest => rfl
  refine ⟨i, request, row, result, hreq, hrow, ?_, ?_⟩ <;>
    simp only [prepareAsyncAnswer, hs, Option.isSome_none, Bool.false_eq_true, if_false,
      hf, hp, if_true, interpOf, prepareExternalAnswer, hne, hc, hrow, hv]
  exact ht

/-- The actual prepared success contains no internal handle: it is handle-free, or exactly
the new external handle, with its target appended at that index in the returned table. -/
theorem external_prepared_answer_internalFree (program : NativeEff) (table : RowTable)
    (m : NativeMachine) (fiber : FiberId) (token : Nat) (value : Val)
    (hs : m.stuck = none)
    (ha : admit table m (.answerAsync fiber token (.ofExit (.success value))) = none) :
    ∃ result,
      (prepareAsyncAnswer (interpOf program table) m fiber token (.ofExit (.success value))).2 =
        .success result ∧
      (result.handles = [] ∨ ∃ target,
        result = Value.external m.state.externals.allocated.length ∧
        (prepareAsyncAnswer (interpOf program table) m fiber token
          (.ofExit (.success value))).1.externals.allocated =
            m.state.externals.allocated ++ [target]) := by
  obtain ⟨i, request, row, allocated, result, hreq, hrow, hv, _⟩ :=
    external_answer_typed table m fiber token value ha
  obtain ⟨f, controller, cancel, origin, hf, hp, hc⟩ := requestOf_current m fiber token _ _ hreq
  have hne : table.isEmpty = false := by
    cases table with
    | nil => simp only [externalRow, List.getElem?_nil] at hrow; cases hrow
    | cons row rest => rfl
  have prepared : prepareAsyncAnswer (interpOf program table) m fiber token
      (.ofExit (.success value)) =
        ({ m.state with externals := { m.state.externals with allocated } }, .success result) := by
    simp only [prepareAsyncAnswer, hs, Option.isSome_none, Bool.false_eq_true, if_false,
      hf, hp, if_true, interpOf, prepareExternalAnswer, hne, hc, hrow, hv]
  refine ⟨result, congrArg Prod.snd prepared, ?_⟩
  rcases externalValue_internalFree [] row.answer m.state.externals.allocated allocated value result hv with
    ⟨_, _, free⟩ | ⟨target, _, _, _, halloc, hresult⟩
  · exact Or.inl free
  · exact Or.inr ⟨target, hresult, by rw [prepared]; exact halloc⟩

/-- Every accepted completion names only handles present before the answer. -/
theorem admitAnswer_minted (decls : TyDecls) (row : Row) (m : NativeMachine) (fiber : FiberId) (token : Nat)
    (answer : Completion Val Err Defect FiberId Ann)
    (h : admitAnswer decls row m fiber token answer = none) : MintedIn m answer.keys := by
  cases answer with
  | ofExit exit =>
    cases exit with
    | success value =>
      cases ht : externalValue decls row.answer m.state.externals.allocated value with
      | none => simp [admitAnswer, ht] at h
      | some converted =>
        cases hm : mintedIn m value with
        | false => simp [admitAnswer, ht, hm] at h
        | true => exact (mintedIn_iff_MintedIn m value).mp hm
    | failure cause => simp [Completion.keys, exitKeys, MintedIn, Ok]
  | ofRefGet cell =>
    cases hc : m.state.refs[cell.index]? with
    | none => simp [admitAnswer, hc] at h
    | some value =>
      obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hc
      simp [Completion.keys, MintedIn, Ok, Handle.existsIn, RunMachine.world, hlt]

/-- Admission strengthens the existing tape premise at each inspected decision. -/
theorem admitted_decision_minted (app : SigApp) (m : NativeMachine) (d : NativeDecision)
    (h : admit app m d = none) :
    (match d with
      | .answerAsync _ _ answer => decide (MintedIn m answer.keys)
      | _ => true) = true := by
  cases d with
  | answerAsync fiber token answer =>
    obtain ⟨_, _, row, _, _, ha⟩ := admitted_row app m fiber token answer h
    exact decide_eq_true (admitAnswer_minted app.types row m fiber token answer ha)
  | _ => rfl

/-- A checked replay which returns a run satisfies `AnswersValidAt`'s exact walk,
including its stopping rules at a stuck machine or exhausted driver fuel. -/
theorem replayCheckedFrom_answersValid (program : NativeEff) (fuel : Nat) (app : SigApp)
    (position : Nat) (tape : List NativeDecision) (m : NativeMachine) (r : NativeReplay)
    (h : replayCheckedFrom program fuel app position tape m = .inl r) :
    letI := evaluatorFor program app.rows
    AnswersValidAt (interpOf program app.rows) fuel tape m := by
  letI := evaluatorFor program app.rows
  change answersValid (interpOf program app.rows) fuel tape m = true
  induction tape generalizing position m r with
  | nil => rfl
  | cons decision rest ih =>
    cases hs : m.stuck with
    | some why => simp [answersValid, hs]
    | none =>
      cases ha : admit app m decision with
      | some why => simp only [replayCheckedFrom, hs, ha] at h; cases h
      | none =>
        simp only [answersValid, hs]
        apply Bool.and_eq_true_iff.mpr
        constructor
        · have hd := admitted_decision_minted app m decision ha
          cases decision <;> exact hd
        ·
          generalize he : stepDecisionState (interpOf program app.rows) fuel m decision = next at h ⊢
          rcases next with ⟨m', continued⟩
          cases continued with
          | false => rfl
          | true =>
            simp only [replayCheckedFrom, hs, ha, he, if_true] at h
            exact ih (position + 1) m' r h

/-- Successful checking returns the very run obtained by the original tape walker. -/
theorem replayCheckedFrom_eq_replay (program : NativeEff) (fuel : Nat) (app : SigApp)
    (position : Nat) (tape : List NativeDecision) (m : NativeMachine) (r : NativeReplay)
    (h : replayCheckedFrom program fuel app position tape m = .inl r) :
    letI := evaluatorFor program app.rows
    r = replayEval (interpOf program app.rows) fuel tape m := by
  letI := evaluatorFor program app.rows
  induction tape generalizing position m r with
  | nil =>
    simp only [replayCheckedFrom] at h
    exact Sum.inl.inj h.symm
  | cons decision rest ih =>
    cases hs : m.stuck with
    | some why =>
      simp only [replayCheckedFrom, hs] at h
      cases h
      simp only [replayEval, hs]
    | none =>
      cases ha : admit app m decision with
      | some why => simp only [replayCheckedFrom, hs, ha] at h; cases h
      | none =>
        simp only [replayCheckedFrom, hs, ha] at h
        simp only [replayEval, hs]
        generalize he : stepDecisionState (interpOf program app.rows) fuel m decision = next at h ⊢
        rcases next with ⟨m', continued⟩
        cases continued with
        | false => exact Sum.inl.inj h.symm
        | true =>
          simp only [if_true] at h ⊢
          exact ih (position + 1) m' r h

/-! ## Environments at a compiled point

Row DI-17. `FitsIn` and its append lemma are stated in `src/Effect4/Laws/Program/Typed.lean`,
where the value typing is; `Point` is a compile-time structure
(`src/Effect4/Program/Compile.lean`), above that module, so the one lemma that mentions a
point lands here instead. It is `FitsIn.append` read at `Point.childWith`: a child point
that binds one answer extends its parent's environment on the right, so the parent's fit at
an allocation table extends to the child's whenever the bound value has the bound type. -/

/-- A child point binding one answer keeps the fit (scout B's `fits_childWith`). -/
theorem fits_childWith (allocated : List String) (p : Point) (ts : TyEnv) (i : Nat)
    (v : Val) (t : Ty) (hf : FitsIn allocated p.env ts)
    (hv : Val.hasTy v t allocated = true) :
    FitsIn allocated (p.childWith i v).env (ts ++ [t]) :=
  FitsIn.append hf hv

/-! ## Cause terms: what the checker admits, the evaluator evaluates (DI-74)

`causeTy` (`src/Effect4/Program/Typing.lean`) and `causeOf` (`src/Effect4/Program/Compile.lean`)
are two readings of one cause term. Under `Fits`, a cause term the checker admits evaluates
(`causeOf_isSome_of_causeTy`), every `fail` reason it evaluates to inhabits the declared error
type (`causeOf_admits`), and a `die` never evaluates to the wrong-shape defect
(`causeOf_die_typed`): `badName` answers an ill-typed cause term only, which is what the
row-preservation reading of `Progress.lean` assumes of it. Found by the generated corpus on
2026-09-13: `die (lit "hi")` and `interrupt (app add [1, 1])` typed and evaluated to
`badName`, while rc.112 raised the text defect and the interrupt. -/

theorem causeTy_fail (sig : Signature Op) (env : TyEnv) (error : Term) :
    causeTy sig env (.fail error) =
      (termTy sig env error).bind fun e => if admittedErrTy e then some e else none := rfl

theorem causeTy_die (sig : Signature Op) (env : TyEnv) (defect : Term) :
    causeTy sig env (.die defect) =
      (termTy sig env defect).bind fun d => if admittedErrTy d then some .never else none := rfl

theorem causeTy_interrupt_some (sig : Signature Op) (env : TyEnv) (who : Term) :
    causeTy sig env (.interrupt (some who)) =
      (termTy sig env who).bind fun t => if Ty.sub t.normalize .nat then some .never else none := rfl

theorem causeTy_both (sig : Signature Op) (env : TyEnv) (left right : CauseTerm) :
    causeTy sig env (.both left right) =
      (causeTy sig env left).bind fun l => (causeTy sig env right).bind fun r => some (l.join r) := rfl

theorem causeOf_both (env : List Val) (left right : CauseTerm) :
    causeOf env (.both left right) =
      (causeOf env left).bind fun l => (causeOf env right).bind fun r => some (Cause.combine l r) := rfl

/-- A value of a type is a value of the type's join with any other, on either side:
`join` is the normalized union, and normalization keeps membership (`hasTy_normalize`). -/
theorem hasTy_join_left (a b : Ty) (v : Val) (h : Val.hasTy v a = true) :
    Val.hasTy v (a.join b) = true := by
  show Val.hasTy v (Ty.normalize (.union a b)) [] = true
  rw [hasTy_normalize]
  simp [Val.hasTy, h]

theorem hasTy_join_right (a b : Ty) (v : Val) (h : Val.hasTy v b = true) :
    Val.hasTy v (a.join b) = true := by
  show Val.hasTy v (Ty.normalize (.union a b)) [] = true
  rw [hasTy_normalize]
  simp [Val.hasTy, h]

/-- A well-typed supported error value never converts to the wrong-shape defect: its image
inverts (`valOfErr_errOf_supported`), so it is not `boom`. -/
theorem ofError_errOf_ne_badName (ty : Ty) (v : Val) (hs : supportedErrTy ty = true)
    (hv : Val.hasTy v ty = true) : Defect.ofError (errOf v) ≠ Defect.badName :=
  (Defect.ofError_shapeFree (valOfErr_errOf_supported ty v [] hs hv)).1

/-- Under `Fits`, a cause term the checker admits evaluates (ENSURES 7 for cause terms). -/
theorem causeOf_isSome_of_causeTy (tys : TyEnv) (env : List Val) (hfit : Fits env tys)
    (c : CauseTerm) (t : Ty) (h : causeTy nativeSignature tys c = some t) :
    (causeOf env c).isSome = true := by
  induction c generalizing t with
  | fail error =>
    rw [causeTy_fail] at h
    obtain ⟨e, he, _⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (evalTerm_isSome error env tys e hfit he)
    simp [causeOf, hv]
  | die defect =>
    rw [causeTy_die] at h
    obtain ⟨d, hd, _⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (evalTerm_isSome defect env tys d hfit hd)
    simp [causeOf, hv]
  | interrupt who =>
    cases who with
    | none => rfl
    | some who =>
      rw [causeTy_interrupt_some] at h
      obtain ⟨w, hw, ht⟩ := Option.bind_eq_some_iff.mp h
      have hsub : Ty.sub w.normalize .nat = true := by
        split at ht
        · rename_i hsub; exact hsub
        · contradiction
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (evalTerm_isSome who env tys w hfit hw)
      have hval : Val.hasTy v w = true := evalTerm_hasTy who env tys w v hfit hw hv
      have hnat : Val.hasTy v .nat = true := by
        rw [← hasTy_normalize .nat v []]
        apply hasTy_sub w.normalize Ty.nat.normalize v [] hsub
        rw [hasTy_normalize w v []]
        exact hval
      obtain ⟨n, rfl⟩ := Val.hasTy_nat_inv hnat
      simp [causeOf, hv]
  | both left right ihl ihr =>
    rw [causeTy_both] at h
    obtain ⟨lt, hl, h'⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rt, hr, _⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨cl, hcl⟩ := Option.isSome_iff_exists.mp (ihl lt hl)
    obtain ⟨cr, hcr⟩ := Option.isSome_iff_exists.mp (ihr rt hr)
    rw [causeOf_both, hcl]
    simp [hcr]

/-- Under `Fits`, the cause an admitted cause term evaluates to stays inside its declared
error type: each `fail` reason's payload inverts to a value of that type, defects and
interrupts are outside `E` by construction, and a `both` joins the two sides. -/
theorem causeOf_admits (tys : TyEnv) (env : List Val) (hfit : Fits env tys)
    (c : CauseTerm) (t : Ty) (h : causeTy nativeSignature tys c = some t)
    (cause : CauseV) (hc : causeOf env c = some cause) :
    causeAdmits (fun v ty => Val.hasTy v ty) t cause = true := by
  induction c generalizing t cause with
  | fail error =>
    rw [causeTy_fail] at h
    obtain ⟨e, he, ht⟩ := Option.bind_eq_some_iff.mp h
    have hadm : admittedErrTy e = true := by
      by_cases ha : admittedErrTy e = true
      · exact ha
      · simp [ha] at ht
    rw [if_pos hadm] at ht
    cases ht
    simp only [causeOf] at hc
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hc
    have hvt := evalTerm_hasTy error env tys t v hfit he hv
    simp [causeAdmits, Cause.fail_reasons, reasonAdmits, valOfErr_errOf_supported t v [] hadm hvt, hvt]
  | die defect =>
    simp only [causeOf] at hc
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hc
    simp [causeAdmits, Cause.die_reasons, reasonAdmits]
  | interrupt who =>
    cases who with
    | none =>
      cases hc
      simp [causeAdmits, Cause.interrupt_reasons, reasonAdmits]
    | some who =>
      simp only [causeOf] at hc
      split at hc
      · cases hc
        simp [causeAdmits, Cause.interrupt_reasons, reasonAdmits]
      · cases hc
  | both left right ihl ihr =>
    rw [causeTy_both] at h
    obtain ⟨lt, hl, h'⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rt, hr, ht⟩ := Option.bind_eq_some_iff.mp h'
    cases ht
    rw [causeOf_both] at hc
    obtain ⟨cl, hcl, hc'⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨cr, hcr, hcc⟩ := Option.bind_eq_some_iff.mp hc'
    cases hcc
    have hal := ihl lt hl cl hcl
    have har := ihr rt hr cr hcr
    apply List.all_eq_true.mpr
    intro reason hmem
    rcases (Cause.mem_combine reason cl cr).mp hmem with hm | hm
    · exact reasonAdmits_mono_sub (fun w hw => hasTy_join_left lt rt w hw) reason
        (List.all_eq_true.mp hal reason hm)
    · exact reasonAdmits_mono_sub (fun w hw => hasTy_join_right lt rt w hw) reason
        (List.all_eq_true.mp har reason hm)

/-- A `die` the checker admits evaluates to the defect image of its value, and that image is
never the wrong-shape defect: `die (lit "hi")` is the text defect, `die (lit 3)` the user
defect `3`, and `badName` is unreachable from a typed `die`. -/
theorem causeOf_die_typed (tys : TyEnv) (env : List Val) (hfit : Fits env tys)
    (defect : Term) (t : Ty) (h : causeTy nativeSignature tys (.die defect) = some t) :
    ∃ v, evalTerm env defect = some v ∧
      causeOf env (.die defect) = some (Cause.die (Defect.ofError (errOf v))) ∧
      Defect.ofError (errOf v) ≠ Defect.badName := by
  rw [causeTy_die] at h
  obtain ⟨d, hd, ht⟩ := Option.bind_eq_some_iff.mp h
  have hadm : admittedErrTy d = true := by
    by_cases ha : admittedErrTy d = true
    · exact ha
    · simp [ha] at ht
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (evalTerm_isSome defect env tys d hfit hd)
  refine ⟨v, hv, by simp [causeOf, hv], ?_⟩
  exact ofError_errOf_ne_badName d v hadm (evalTerm_hasTy defect env tys d v hfit hd hv)


/-! ## Replies at the call's checked instance (decisions row 183)

Concept: host-answer admission (`docs/core/semantics.md`), meeting membership. The question:
does the session admit a host reply at the type the checker chose at its call? Consumers:
`HostSession.preflight_success_prepared_fits` and `preflight_failure_noShapeDefect`
(`Laws/Api/HostSession.lean`). Requirement R6. Reach: one recorded reply and the machine that
holds its call; `instanceAt` is any lookup by address, and the session's is `callAt` at its
admitted program. These laws do not establish that the lookup's instance is the checker's
answer at the call that ran: that is `callAt_rowTy` with the registration's origin, and no law
yet states that a run's origin addresses its call. -/

/-- An accepted reply at its call's instance establishes the envelope there, and the decision
is the one the record names. -/
theorem acceptAtInstance_sound (app : SigApp)
    (instanceAt : List Nat → Option (CallInstance NativeOp)) (m : NativeMachine)
    (r : RecordedReply) (d : NativeDecision) (h : acceptAtInstance app instanceAt m r = some d) :
    InstanceEnvelope app instanceAt m r ∧ d = .answerAsync r.fiber r.token r.completion := by
  unfold acceptAtInstance at h
  split at h
  · rename_i hhead
    split at h
    · rename_i i origin hop horigin
      split at h
      · rename_i row c hrow hc
        split at h
        · rename_i hok
          cases h
          exact ⟨⟨hhead.1, hhead.2, i, row, origin, c, hop, hrow, hok.1, horigin, hc, hok.2.1,
            hok.2.2⟩, rfl⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- No park, no reply at the instance either: a machine that holds no call at that token
accepts nothing for it. -/
theorem acceptAtInstance_none_of_unparked (app : SigApp)
    (instanceAt : List Nat → Option (CallInstance NativeOp)) (m : NativeMachine)
    (r : RecordedReply) (h : requestOf m r.fiber r.token = none) :
    acceptAtInstance app instanceAt m r = none := by
  unfold acceptAtInstance
  rw [h]
  exact if_neg fun hc => absurd hc.2.symm (Option.some_ne_none _)

/-- At a column that allocates nothing, `externalValue` is the membership check alone. -/
theorem externalValue_unallocating {decls : TyDecls} {ty : Ty} (h : allocates ty = false) (allocated : List String)
    (value : Val) :
    externalValue decls ty allocated value =
      if Val.memberIn decls value ty allocated && (Store.Val.handles value).isEmpty then
        some (allocated, value) else none := by
  unfold externalValue
  split
  · cases h
  · rfl

/-- **A success admitted at its call's instance is a member of the instance's answer column**,
holds no handle, and reaches the program unchanged: the machine's preparation leaves the stores
as they are and answers the value itself. -/
theorem instance_prepared_success (program : NativeEff) (app : SigApp)
    (instanceAt : List Nat → Option (CallInstance NativeOp)) (m : NativeMachine)
    (r : RecordedReply) (value : Val) (hs : m.stuck = none)
    (success : r.completion = .ofExit (.success value))
    (henv : InstanceEnvelope app instanceAt m r) :
    ∃ origin c, originOf m r.fiber r.token = some origin ∧ instanceAt origin = some c ∧
      c.op = r.op ∧ Val.memberIn app.types value c.answer m.state.externals.allocated = true ∧
      Store.Val.handles value = [] ∧
      prepareAsyncAnswer (interpOf program app.rows) m r.fiber r.token r.completion =
        (m.state, .success value) := by
  obtain ⟨_, hreq, i, row, origin, c, hop, hrow, halloc, horigin, hc, hcop, hadmit⟩ := henv
  rw [success] at hadmit
  have hmem : Val.memberIn app.types value c.answer m.state.externals.allocated = true ∧
      Store.Val.handles value = [] := by
    simp only [admitInstance] at hadmit
    split at hadmit
    · rename_i hok
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
      exact hok
    · cases hadmit
  refine ⟨origin, c, horigin, hc, hcop, hmem.1, hmem.2, ?_⟩
  rw [hop] at hreq
  obtain ⟨f, controller, cancel, origin', hf, hp, hcur⟩ := requestOf_current m _ _ _ _ hreq
  have hne : app.rows.isEmpty = false := by
    cases happ : app.rows with
    | nil => rw [happ] at hrow; simp only [externalRow, List.getElem?_nil] at hrow; cases hrow
    | cons row rest => rfl
  rw [success]
  simp only [prepareAsyncAnswer, hs, Option.isSome_none, Bool.false_eq_true, if_false, hf, hp,
    if_true, interpOf, prepareExternalAnswer, hne, hcur, hrow, externalValue_unallocating halloc]
  by_cases hv : (Val.memberIn [] value row.answer m.state.externals.allocated &&
      (Store.Val.handles value).isEmpty) = true
  · simp only [hv, if_true]
  · simp only [hv]
    rfl

/-- A failure admitted at its call's instance holds no reserved defect (decisions row 191). -/
theorem instance_failure_reservedFree (app : SigApp)
    (instanceAt : List Nat → Option (CallInstance NativeOp)) (m : NativeMachine)
    (r : RecordedReply) (c : CauseV) (failed : r.completion = .ofExit (.failure c))
    (henv : InstanceEnvelope app instanceAt m r) :
    c.reasons.any reservedDie = false := by
  obtain ⟨_, _, _, _, _, ci, _, _, _, _, _, _, hadmit⟩ := henv
  rw [failed] at hadmit
  change (if c.reasons.any reservedDie then some (Refusal.reservedDefect r.fiber r.token)
    else if c.reasons.all (errAdmits app.types ci.error) then (none : Option Refusal)
    else some (.errorType r.fiber r.token ci.error)) = none at hadmit
  cases hany : c.reasons.any reservedDie with
  | false => rfl
  | true => rw [if_pos hany] at hadmit; cases hadmit

/-! ## Failures under the application's named types (decisions row 406 (2)) -/

/-- A failure reason that passes the error check under a table carries a value that is a member
of the column. -/
theorem errAdmits_fail {decls : TyDecls} {ty : Ty} {e : Err} {ann : ReasonAnnotations Ann}
    (h : errAdmits decls ty (.fail e ann) = true) :
    ∃ x, valOfErr e = some x ∧ Val.memberIn decls x ty = true := by
  simp only [errAdmits, reasonAdmits] at h
  split at h
  · rename_i x hx
    exact ⟨x, hx, h⟩
  · cases h

/-- An accepted failure's reasons all pass the error check under the table, and none dies with a
reserved defect. -/
theorem admitAnswer_failure {decls : TyDecls} {row : Row} {m : NativeMachine}
    {fiber : FiberId} {token : Nat} {c : CauseV}
    (h : admitAnswer decls row m fiber token (.ofExit (.failure c)) = none) :
    c.reasons.any reservedDie = false ∧ c.reasons.all (errAdmits decls row.error) = true := by
  change (if c.reasons.any reservedDie then some (Refusal.reservedDefect fiber token)
    else if c.reasons.all (errAdmits decls row.error) then (none : Option Refusal)
    else some (.errorType fiber token row.error)) = none at h
  split at h
  · cases h
  · rename_i hany
    split at h
    · rename_i hall
      exact ⟨Bool.eq_false_iff.mpr hany, hall⟩
    · cases h

/-- **An admitted failure's typed values are members of the error column** under the
application's named types: each typed failure of the cause carries a value that is a member of
the parked row's error column. Defects and interruptions are admitted at every error column, as
`external_error_typed` shows at a row table alone. -/
@[semantics "host-session-protocol" (requirement := R6)]
theorem external_error_members (app : SigApp) (m : NativeMachine) (fiber : FiberId)
    (token : Nat) (c : CauseV)
    (h : admit app m (.answerAsync fiber token (.ofExit (.failure c))) = none) :
    ∃ i request row, requestOf m fiber token = some (.external i, request) ∧
      externalRow app.rows i = some row ∧
      ∀ r ∈ c.reasons, ∀ (e : Err) (ann : ReasonAnnotations Ann), r = .fail e ann →
        ∃ x, valOfErr e = some x ∧ Val.memberIn app.types x row.error = true := by
  obtain ⟨i, request, row, hp, hr, ha⟩ := admitted_row app m fiber token _ h
  refine ⟨i, request, row, hp, hr, fun r hr' e ann hre => ?_⟩
  subst hre
  exact errAdmits_fail (List.all_eq_true.mp (admitAnswer_failure ha).2 _ hr')

end Effect4.Program
