import Effect4.Program.Typed
import Effect4.Laws.Program.MemberRecord
import Effect4.Laws.Program.Typed.RecordValues
import Effect4.Laws.Program.Typed.MapValues
import Effect4.Program.ErrorImage
import Effect4.Laws.Program.ErrorQueries
import Effect4.Laws.Program.TypeAlgebra
import Effect4.Laws.Program.Template
import Effect4.Program.Bounds
import Effect4.Laws.Program.Bounds
import Effect4.Laws.Program.UnionRule
import Effect4.Laws.Program.Eliminators
import Effect4.Laws.Auto.Inversion
import Effect4.Laws.Machine.Integers

/-!
# Program.Typed — the value typing of the native cut (slice 1, lane 1)

Plan: `git:9455bff50:docs/research/2026-09-05-slice-1-compile-ground.md` §2. Packet:
`Test/contracts/program-denotation.contract.md`, ENSURES 1–9. Batteries:
`Test/Program/TypedContract.lean` (the guards and the row `E4-TYPED-CE-002`; `E4-TYPED-CE-001`
is retired, below).

This module says which machine values (`src/Effect4/Machine/Stores.lean` `Val`) inhabit which
types of the program language (`src/Effect4/Program/Eff.lean` `Ty`), and proves three things
about the native route (`src/Effect4/Program/Native.lean`): a term that types
(`src/Effect4/Program/Typing/Rules.lean` `termTy`) and evaluates (`evalTerm`) evaluates to a value of
its type; a term that types evaluates; and a request value of a `sync` row's request type
decodes to a store operation (`NativeOp.syncOpOf`). Everything is
first-order and in `Type 0`; the only `String` operation is `BEq String` on a handle target,
which is at the ceiling (`src/Effect4/Program/Config.lean` header records the same fact).

Refusals of the value typing, each a `false` of `Val.hasTy` and not a silent one:

* `.except`, `.never` and an unknown handle target have no inhabitant in this cut.

The former refusal `TYPED-FB-INT` is retired, the ID kept: `.int` is inhabited by the two
integer frames, `Val.nat` and `Store.Val.negInt` (`intImage`), admission carries it since
decisions row 317, and the rows `plus`, `minus`, `lt` and `eq` compute on it since row 319.
`Ty.render` spells the three apart (`number`, `Int`, `Num`, decisions row 399 (2)); the inclusion
of `nat` in `int` is the typing's, not the printer's (`E4-TYPED-CE-002`).

Since the host rows slice (2026-09-08, DB-15) `.string` is inhabited by the carrier's `str`
frame and `.option t` by `none` and a `some` of a `t`: strings are machine values on the
native route (`Native.lean` `Lit.toVal`), so every literal evaluates and totality carries no
`noStr` premise. The former refusal `TYPED-FB-STRING` and the register row `E4-TYPED-CE-001`
are retired, the ID kept.
The cause/failed-exit error column is checked through the shared `causeAdmits` fold (DI-62):
every typed failure has an image inhabiting `E`; defects and interruptions remain outside `E`.

Two facts of this toolchain shape the spelling. Core v4.36.0 has no `List.Forall₂` and this
tree carries no Mathlib, so `Fits` is its own two-constructor inductive of that shape. And
`Val.hasTy` recurses on the *type* — the exit, product, list and union arms all descend into
the type, and the value is matched inside each arm — so it is structural in `Ty`; a closed
instance is settled by `simp [Val.hasTy]`, by `rfl`, or by a `#guard`.

Added 2026-09-09 for row DI-17, beside the existing statements and changing none of them: the
allocation section (`Extends`, `extends_append`, `hasTy_mono`, `hasTy_append`) and the
environment relation at an allocation state (`FitsWith`, `FitsIn`, `Fits_iff_FitsIn_nil`,
`FitsWith.append`, `FitsIn.append`, `FitsIn.mono`). `Fits` and every theorem over it keep
their statements; `Fits_iff_FitsIn_nil` is the bridge. The `.fiberOf` membership arm remains
a handle check and reads neither result nor error column — that is a deliberate coarseness,
not a guarantee (`Test/Program/TypedContract.lean` pins it as a refusal).
-/

set_option autoImplicit false

namespace Effect4.Program

open Effect4 Effect4.Machine

/-! ## Values against types -/

/-! ### Inversions

What a value must be, given its type: the shapes `NativeOp.syncOpOf` (`Native.lean`) and the
atoms pattern-match on. Each unfolds the type's arm and splits the value's match. -/

/-- A `.unit` is `Val.unit`. -/
theorem Val.hasTy_unit_inv {v : Val} (h : Val.hasTy v .unit = true) : v = Val.unit := by
  simp only [Val.hasTy] at h
  split at h
  · rfl
  · exact nomatch h

/-- A `.nat` is a `Val.nat`. -/
theorem Val.hasTy_nat_inv {v : Val} (h : Val.hasTy v .nat = true) : ∃ n, v = Val.nat n := by
  simp only [Val.hasTy] at h
  split at h
  · next n => exact ⟨n, rfl⟩
  · exact nomatch h

/-- A `.bool` is a `Val.bool`. -/
theorem Val.hasTy_bool_inv {v : Val} (h : Val.hasTy v .bool = true) : ∃ b, v = Val.bool b := by
  simp only [Val.hasTy] at h
  split at h
  · next b => exact ⟨b, rfl⟩
  · exact nomatch h

/-- A `.string` is a `Val.str` (DB-15). -/
theorem Val.hasTy_string_inv {v : Val} (h : Val.hasTy v .string = true) : ∃ s, v = Val.str s := by
  simp only [Val.hasTy] at h
  split at h
  · next s => exact ⟨s, rfl⟩
  · exact nomatch h

/-- A `.lit s` is `Val.str s`. -/
theorem Val.hasTy_lit_inv {v : Val} {s : String} (h : Val.hasTy v (.lit s) = true) : v = Val.str s := by
  simp only [Val.hasTy] at h
  split at h
  · next s' =>
    obtain rfl : s' = s := beq_iff_eq.mp h
    rfl
  · exact nomatch h

/-- Option inversion retains the allocation table of its payload. -/
theorem Val.hasTy_option_inv_at {v : Val} {t : Ty} {allocated : List String}
    (h : Val.hasTy v (.option t) allocated = true) :
    v = Store.Val.none ∨ ∃ x, v = Store.Val.some x ∧ Val.hasTy x t allocated = true := by
  simp only [Val.hasTy] at h
  split at h
  · exact Or.inl rfl
  · next x => exact Or.inr ⟨x, rfl, h⟩
  · exact nomatch h

/-- An `.option t` is `none` or a `some` of a `t` (DB-15). -/
theorem Val.hasTy_option_inv {v : Val} {t : Ty} (h : Val.hasTy v (.option t) = true) :
    v = Store.Val.none ∨ ∃ x, v = Store.Val.some x ∧ Val.hasTy x t = true :=
  Val.hasTy_option_inv_at h

/-- A value at `refOf A` is a `Val.cell`, at any `A`: the kind byte is the cell's
(`HandleKind.ofByte?_exact`); what the cell holds is typed by the world's tables. -/
theorem Val.hasTy_refOf_inv {v : Val} {A : Ty} {allocated : List String}
    (h : Val.hasTy v (.refOf A) allocated = true) : ∃ k, v = Val.cell k := by
  simp only [Val.hasTy] at h
  split at h
  · next kind index =>
    exact ⟨⟨index⟩, by rw [HandleKind.ofByte?_exact (beq_iff_eq.mp h)]; rfl⟩
  · exact nomatch h

/-- A value at `deferredOf A E` is a `Val.promise`, at any `A` and `E`. -/
theorem Val.hasTy_deferredOf_inv {v : Val} {A E : Ty} {allocated : List String}
    (h : Val.hasTy v (.deferredOf A E) allocated = true) : ∃ k, v = Val.promise k := by
  simp only [Val.hasTy] at h
  split at h
  · next kind index =>
    exact ⟨⟨index⟩, by rw [HandleKind.ofByte?_exact (beq_iff_eq.mp h)]; rfl⟩
  · exact nomatch h

/-- **A spelling no handle kind owns has no member** (the state plan's T3a): a retired spelling is
not the scope's, the memo map's or the context's, and an external handle may not take it
(`internalHandleTargets`). The inhabitance fold reads the same list (`inhabitedAlg`). -/
theorem Val.hasTy_handle_retired {v : Val} {target : String} {allocated : List String}
    (hr : retiredHandleTargets.contains target = true) :
    Val.hasTy v (.handle target) allocated = false := by
  have hm : target ∈ retiredHandleTargets := List.contains_iff_mem.mp hr
  simp only [retiredHandleTargets, List.mem_cons, List.not_mem_nil, or_false] at hm
  have hext : externalHandleTarget target = false := by
    rcases hm with rfl | rfl <;> decide
  have hscope : (target == Ty.scopeTarget) = false := by
    rcases hm with rfl | rfl <;> decide
  have hmemo : (target == Ty.memoMapTarget) = false := by
    rcases hm with rfl | rfl <;> decide
  have hctx : (target == Ty.contextTarget) = false := by
    rcases hm with rfl | rfl <;> decide
  have hmask : (target == Ty.maskRestoreTarget) = false := by
    rcases hm with rfl | rfl <;> decide
  simp only [Val.hasTy]
  split
  · split
    · exact hscope
    · exact hmemo
    · rw [hext, Bool.false_and]
    · rfl
  · rw [hctx, hmask, Bool.false_and, Bool.false_and]
    rfl

/-- Product membership retains the allocation table of both component values. -/
theorem Val.hasTy_prod_inv_at {v : Val} {a b : Ty} {allocated : List String}
    (h : Val.hasTy v (.prod a b) allocated = true) :
    ∃ x y, v = Val.tuple [x, y] ∧
      Val.hasTy x a allocated = true ∧ Val.hasTy y b allocated = true := by
  simp only [Val.hasTy] at h
  split at h
  · next x y => exact ⟨x, y, rfl, (Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2⟩
  · exact nomatch h

/-- A `.prod a b` is the two-cell list (`Val.tuple`) of an `a` and a `b`. (U1: the two cells
were `exitCons x (exitCons y exitNil)`; they are the carrier's `list [x, y]`.) -/
theorem Val.hasTy_prod_inv {v : Val} {a b : Ty} (h : Val.hasTy v (.prod a b) = true) :
    ∃ x y, v = Val.tuple [x, y] ∧ Val.hasTy x a = true ∧ Val.hasTy y b = true :=
  Val.hasTy_prod_inv_at h

/-- A `.list ty` value produces an element list under `Val.asList?`, all of whose elements
satisfy `ty` at the same allocation table. -/
theorem Val.hasTy_list_inv_at {v : Val} {t : Ty} {allocated : List String}
    (h : Val.hasTy v (.list t) allocated = true) :
    ∃ vs, Val.asList? v = some vs ∧ ∀ x ∈ vs, Val.hasTy x t allocated = true := by
  simp only [Val.hasTy] at h
  split at h
  · next handles =>
    split at h
    · next ids hsnap =>
      simp only [Val.asList?, hsnap, Option.map_some]
      refine ⟨ids.map Val.fiber, rfl, ?_⟩
      intro x hx
      obtain ⟨id, hid, rfl⟩ := List.mem_map.mp hx
      exact List.all_eq_true.mp h id hid
    · exact nomatch h
  · next values =>
    refine ⟨values, rfl, ?_⟩
    intro x hx
    exact List.all_eq_true.mp h x hx
  · exact nomatch h

/-- A `.list ty` value produces an element list under `Val.asList?`, all of whose elements
satisfy `ty`. -/
theorem Val.hasTy_list_inv {v : Val} {t : Ty}
    (h : Val.hasTy v (.list t) = true) :
    ∃ vs, Val.asList? v = some vs ∧ ∀ x ∈ vs, Val.hasTy x t = true :=
  Val.hasTy_list_inv_at h

/-! ## Allocation

Row DI-17. `Val.hasTy` takes an allocation table (`allocated : List String`, the target
spelling minted at each external index) since the host rows slice; only the `.handle` arm
reads it, and it reads it by index. The external store never rewrites an index it has
already written — a registration appends — so the table only ever grows to the right, and
membership at a smaller table is membership at every larger one.

`Extends` is that growth as a relation on tables, stated by index rather than as `<+:` so it
is exactly what the `.handle` arm needs and nothing more. It is *not* a semantic type order:
a target spelling says which kind of resource a handle names, never whether that resource is
still open or which run minted it (`Test/Program/TypedContract.lean` pins both facts).
Source of the proofs: the foundation probe `Allocation.lean` (2026-09-09), reproved here
against the production definition unchanged. `Extends` and `extends_append` live in
`Effect4.Laws.Program.TyView` with the algebra conditions. -/

/-! ## The error folds

Row DI-62. `reasonAdmits` and `causeAdmits` (`src/Effect4/Program/ErrorImage.lean`) take the
membership predicate as a parameter, and they only ever apply it at the one type they are
folding at. The two congruences below say exactly that, and they are what the S2 cutover
needs: the `.causeOf e` arm of `Val.hasTy` must pass a *closed* predicate
`fun v _ => Val.hasTy v e allocated` rather than `fun v t => Val.hasTy v t allocated`, because
Lean's structural recursion has to see the recursive call at the subterm `e` and cannot see
through a lambda-bound type. These lemmas make the two spellings interchangeable afterwards,
so the arm and the `errAdmits` instantiation stay one fold read two ways.

The pointwise congruence and monotonicity laws serve both membership uses without storing
functions in program syntax. -/

/-- The reason fold only reads its predicate at the type it folds at. -/
theorem reasonAdmits_congr {f g : Val → Ty → Bool} (ty : Ty) (h : ∀ v, f v ty = g v ty)
    (r : Reason Err Defect FiberId Ann) :
    reasonAdmits f ty r = reasonAdmits g ty r := by
  cases r with
  | fail e _ =>
    -- the fold reads the error only through its image, whatever the error alphabet holds
    simp only [reasonAdmits]
    cases valOfErr e with
    | none => rfl
    | some v => exact h v
  | die _ _ => rfl
  | interrupt _ _ => rfl

/-- The cause fold only reads its predicate at the type it folds at. -/
theorem causeAdmits_congr {f g : Val → Ty → Bool} (ty : Ty) (h : ∀ v, f v ty = g v ty)
    (c : CauseV) : causeAdmits f ty c = causeAdmits g ty c := by
  unfold causeAdmits
  generalize c.reasons = rs
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    rw [List.all_cons, List.all_cons, ih, reasonAdmits_congr ty h r]

/-- Cause admission is monotone in the pointwise membership predicate. -/
theorem causeAdmits_mono {f g : Val → Ty → Bool} (ty : Ty)
    (h : ∀ v, f v ty = true → g v ty = true) (c : CauseV) :
    causeAdmits f ty c = true → causeAdmits g ty c = true :=
  causeAdmits_mono_sub h c

/-- Row DI-62. Reified-cause membership uses the same allocation-aware cause fold. -/
theorem hasTy_causeOf_exitErr (c : CauseV) (e : Ty) (allocated : List String) :
    Val.hasTy (Val.exitErr c) (.causeOf e) allocated =
      causeAdmits (fun v t => Val.hasTy v t allocated) e c := by
  change (match Val.cause? (Val.exitErr c) with
    | some cause => causeAdmits (fun v _ => Val.hasTy v e allocated) e cause
    | none => false) = _
  rw [Val.cause?_exitErr]
  exact causeAdmits_congr e (fun _ => rfl) c

/-- Row DI-62. A failed exit checks its error column at its actual allocation table. -/
theorem hasTy_exitErr (c : CauseV) (a e : Ty) (allocated : List String) :
    Val.hasTy (Val.exitErr c) (.exitOf a e) allocated =
      causeAdmits (fun v t => Val.hasTy v t allocated) e c := by
  change (match causeImage.ofVal (causeImage.toVal c) with
    | some cause => causeAdmits (fun v _ => Val.hasTy v e allocated) e cause
    | none => false) = _
  rw [causeImage.ofVal_toVal]
  exact causeAdmits_congr e (fun _ => rfl) c

/-- The registration case of `hasTy_mono`: a value typed before an allocation is typed
after it. `hasTy_mono` itself lives in `Effect4.Laws.Program.Admits` as the corollary of
`cata_admits_extend`. -/
theorem hasTy_append (ty : Ty) (v : Val) (a added : List String)
    (h : Val.hasTy v ty a = true) : Val.hasTy v ty (a ++ added) = true :=
  hasTy_mono ty v a (a ++ added) (extends_append a added) h

/-! ## Environments -/

/-- A positional environment fits a typing environment: `hasTy` pointwise (plan §2.1,
ENSURES 2). -/
abbrev Fits : List Val → TyEnv → Prop := FitsWith fun v t => Val.hasTy v t = true

/-- The value at a position has the type at that position: `ListRel.get?`. The denotation contract
names this fact (`Test/contracts/program-denotation.contract.md`, item 2). -/
theorem Fits.get? {env : List Val} {tys : TyEnv} (h : Fits env tys) {i : Nat} {v : Val}
    {t : Ty} (hv : env[i]? = some v) (ht : tys[i]? = some t) : Val.hasTy v t = true :=
  ListRel.get? h hv ht

/-- The two environments have one length (plan §2.2). -/
theorem Fits.length {env : List Val} {tys : TyEnv} (h : Fits env tys) : env.length = tys.length :=
  ListRel.length h

/-- Appending an answer of the answer's type keeps the fit (plan §2.2): D1's convention, every
node passes its scope forward and an answer is appended (`Eff.lean:17-19`). -/
theorem Fits.append {env : List Val} {tys : TyEnv} (h : Fits env tys) {v : Val} {t : Ty}
    (hvt : Val.hasTy v t = true) : Fits (env ++ [v]) (tys ++ [t]) :=
  ListRel.append h (.cons hvt .nil)

/-- **The Boolean check is membership at the empty table and the empty allocation.** -/
theorem member_shape {v : Val} {t : Ty} : MemberAt (.shape [] []) v t ↔ Val.hasTy v t = true :=
  memberIn_nil

/-- A fit is one of members at that reading. -/
theorem Fits.members {vs : List Val} {ts : List Ty} (h : Fits vs ts) :
    FitsWith (MemberAt (.shape [] [])) vs ts := h.weaken fun _ _ => member_shape.mpr

/-! ### Environments at an allocation state

Row DI-17. `Fits` above fixes the allocation table at the default `[]`, so it refuses an
environment holding a live external handle however the handle was minted: the `.handle` arm
looks the index up in an empty table (`Test/Program/TypedContract.lean` pins the pair). The
generalisation is one relation with the membership predicate as a parameter, and `FitsIn` is
its instance at a table.

This is a proof abstraction with the same two constructors as `Fits`, not a second program
representation and not a change to `Fits`: `Fits` keeps its statement, every theorem stated
over it keeps its statement, and `Fits_iff_FitsIn_nil` is the bridge. Source: scout B's
`FitsWith`/`FitsIn` (`git:9455bff50:docs/research/2026-09-09-scout-proof-statements.md` §5), reproved here. -/

/-- The environment relation at an allocation state: `Fits` with the table supplied. -/
abbrev FitsIn (allocated : List String) := FitsWith (fun v t => Val.hasTy v t allocated = true)

/-- `Fits` is exactly `FitsIn []`. -/
theorem Fits_iff_FitsIn_nil (vs : List Val) (ts : TyEnv) : Fits vs ts ↔ FitsIn [] vs ts := .rfl

/-- Appending an answer of the answer's type keeps the fit, at any membership. -/
theorem FitsWith.append {holds : Val → Ty → Prop} {vs : List Val} {ts : TyEnv}
    (hf : FitsWith holds vs ts) {v : Val} {t : Ty} (hv : holds v t) :
    FitsWith holds (vs ++ [v]) (ts ++ [t]) := ListRel.append hf (.cons hv .nil)

/-- `FitsWith.append` at an allocation state. -/
theorem FitsIn.append {allocated : List String} {vs : List Val} {ts : TyEnv}
    (hf : FitsIn allocated vs ts) {v : Val} {t : Ty}
    (hv : Val.hasTy v t allocated = true) : FitsIn allocated (vs ++ [v]) (ts ++ [t]) :=
  FitsWith.append hf hv

/-- A fit survives a registration: `hasTy_mono` pointwise. -/
theorem FitsIn.mono {a b : List String} {vs : List Val} {ts : TyEnv}
    (ext : Extends a b) (h : FitsIn a vs ts) : FitsIn b vs ts :=
  h.weaken fun v t => hasTy_mono t v a b ext

/-! ## Literals -/

/-- Every literal evaluates (`Native.lean` `Lit.toVal` answers `some` on every constructor
since DB-15; ENSURES 4). -/
theorem Lit.toVal_isSome (l : Lit) : l.toVal.isSome = true := by
  cases l <;> rfl

/-- **The literal rule**: a literal's value is a member of its argument type under either const
flag: a `str s` is a member of `lit s` as of `string`. -/
theorem Lit.toVal_answers (r : Reading) (const : Bool) (l : Lit) :
    Answers r l.toVal (litArgTy const l) := by
  cases l with
  | str s =>
    refine ⟨_, rfl, ?_⟩
    cases const
    · exact member_string.mpr ⟨s, rfl⟩
    · exact (member_leaf rfl).mpr (beq_iff_eq.mpr rfl)
  | unit => exact ⟨_, rfl, member_unit.mpr rfl⟩
  | nat n => exact ⟨_, rfl, member_nat.mpr ⟨n, rfl⟩⟩
  | bool b => exact ⟨_, rfl, member_bool.mpr ⟨b, rfl⟩⟩

/-- A literal's value has the literal's type (ENSURES 4). -/
theorem Lit.toVal_hasTy (l : Lit) (v : Val) (h : l.toVal = some v) : Val.hasTy v l.ty = true := by
  obtain ⟨_, he, hv⟩ := l.toVal_answers (.shape [] []) false
  cases he.symm.trans h
  exact litArgTy_false l ▸ member_shape.mp hv

/-! ## Atoms -/

/-- DI-78 option equations describe selection, independently of typing. -/
theorem NativeAtom.isSome_none : NativeAtom.eval .isSome [Store.Val.none] = some (.bool false) := rfl
theorem NativeAtom.isSome_some (v : Val) :
    NativeAtom.eval .isSome [Store.Val.some v] = some (.bool true) := rfl

/-- **An atom's name at members answers a member** (`nativeAtomTy` against `nativeAtom`; plan
§2.2): `NativeAtom.answers` through the name table. -/
theorem nativeAtom_answers {r : Reading} (law : r.Lawful) {atom : String} {tys : List Ty} {ty : Ty}
    {vs : List Val} (hty : nativeAtomTy atom tys = some ty) (hfit : FitsWith (MemberAt r) vs tys) :
    Answers r (nativeAtom atom vs) ty := by
  obtain ⟨named, hname, hty⟩ := Option.bind_eq_some_iff.mp hty
  simp only [nativeAtom, hname, Option.bind_some]
  exact NativeAtom.answers law hty hfit

/-- A typed atom application answers a value of the answer type (ENSURES 5): the shape reading. -/
theorem nativeAtom_typed (atom : String) (tys : List Ty) (ty : Ty) (vs : List Val)
    (hty : nativeAtomTy atom tys = some ty) (hfit : Fits vs tys) :
    ∃ v, nativeAtom atom vs = some v ∧ Val.hasTy v ty = true :=
  (nativeAtom_answers Reading.shape_lawful hty hfit.members).imp fun _ h =>
      ⟨h.1, member_shape.mp h.2⟩

/-! ## Terms -/

/-- `termTy` on an application is the atom's type at the arguments' types, typed under the
atom's const-generic flag (`Typing/Rules.lean`, `argTy`), as an `Option.bind`. `argsTy_cons`
is the cons equation, with `argTy` for the head. -/
theorem termTy_app (tys : TyEnv) (atom : String) (args : Terms) :
    termTy nativeSignature tys (.app atom args) =
      (argsTy nativeSignature tys (nativeConstAtom atom) args).bind (nativeAtomTy atom) := rfl

/-- `evalTerm` on an application is the atom at the arguments' values (`Native.lean:91-93`). -/
theorem evalTerm_app (env : List Val) (atom : String) (args : Terms) :
    evalTerm env (.app atom args) = (evalTerms env args).bind (nativeAtom atom) := rfl

/-- `evalTerms` on a cons (`Native.lean:96-99`). -/
theorem evalTerms_cons (env : List Val) (head : Term) (tail : Terms) :
    evalTerms env (.cons head tail) =
      (evalTerm env head).bind fun v =>
        (evalTerms env tail).bind fun rest => some (v :: rest) := rfl

/-- Record typing supplies checked argument types after the formation guard, by the record check
under the signature's declaration table (the fold of a written field, `Record.checkIn`). -/
theorem termTy_record_invIn {Op : Type} {sig : Signature Op} {env : TyEnv}
    {fields : List (String × Bool × Ty)} {names : List String} {values : Terms} {ty : Ty}
    (h : termTy sig env (.record fields names values) = some ty) :
    ∃ types, argsTy sig env true values = some types ∧
      Record.checkIn sig.types fields names types = some ty := by
  unfold termTy argTy at h
  split at h
  · cases h
  · exact Option.bind_eq_some_iff.mp h

/-- Record typing supplies checked argument types after the formation guard, at a signature that
declares no type: the record check itself. A concrete signature discharges the premise by `rfl`. -/
theorem termTy_record_inv {Op : Type} {sig : Signature Op} {env : TyEnv}
    {fields : List (String × Bool × Ty)} {names : List String} {values : Terms} {ty : Ty}
    (h : termTy sig env (.record fields names values) = some ty)
    (htypes : sig.types = [] := by rfl) :
    ∃ types, argsTy sig env true values = some types ∧ Record.check fields names types = some ty := by
  obtain ⟨types, ht, hc⟩ := termTy_record_invIn h
  rw [htypes] at hc
  exact ⟨types, ht, hc⟩

/-- Fold typing supplies its parts (decisions row 228): the list's type has the list head; the
fold's type is the stated accumulator type, or the initial value's where none is stated; the
initial value's type and the body's are below it in the checker's order; and the body is typed
under the accumulator at the fold's level and the element one above it. Step of
`fold-typed-atomic-update` (R4); its consumers are the fold cases of both value judgments. -/
theorem termTy_fold_invIn {Op : Type} {sig : Signature Op} {env : TyEnv} {accTy : Option Ty}
    {list init body : Term} {ty : Ty}
    (h : termTy sig env (.fold accTy list init body) = some ty) :
    ∃ listType item initType bodyType,
      termTy sig env list = some listType ∧
      Checker.listOfIn sig.types listType = some item ∧
      termTy sig env init = some initType ∧
      ty = accTy.getD initType ∧
      Ty.subN initType ty = true ∧
      termTy sig (env ++ [ty, item]) body = some bodyType ∧
      Ty.subN bodyType ty = true := by
  unfold termTy argTy at h
  obtain ⟨listType, hlist, h1⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨item, hitem, h2⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨initType, hinit, h3⟩ := Option.bind_eq_some_iff.mp h2
  dsimp only at h3
  split at h3
  · next hsubInit =>
    obtain ⟨bodyType, hbody, h4⟩ := Option.bind_eq_some_iff.mp h3
    split at h4
    · next hsubBody =>
      cases h4
      exact ⟨listType, item, initType, bodyType, hlist, hitem, hinit, rfl, hsubInit, hbody, hsubBody⟩
    · exact nomatch h4
  · exact nomatch h3

/-- Fold typing supplies its parts, at a signature that declares no type: the list rule itself.
A concrete signature discharges the premise by `rfl`. -/
theorem termTy_fold_inv {Op : Type} {sig : Signature Op} {env : TyEnv} {accTy : Option Ty}
    {list init body : Term} {ty : Ty}
    (h : termTy sig env (.fold accTy list init body) = some ty)
    (htypes : sig.types = [] := by rfl) :
    ∃ listType item initType bodyType,
      termTy sig env list = some listType ∧
      Checker.listOf? listType = some item ∧
      termTy sig env init = some initType ∧
      ty = accTy.getD initType ∧
      Ty.subN initType ty = true ∧
      termTy sig (env ++ [ty, item]) body = some bodyType ∧
      Ty.subN bodyType ty = true := by
  obtain ⟨listType, item, initType, bodyType, hlist, hitem, rest⟩ := termTy_fold_invIn h
  rw [htypes] at hitem
  exact ⟨listType, item, initType, bodyType, hlist, hitem, rest⟩

/-- **The list fold's semantic rule** (decisions row 228): the list evaluates to a member of
`list A`, the initial value to a member of `B`, and the body maps a member of `B` and one of `A`
to a member of `B`. Then the fold answers a member of `B`. -/
theorem fold_answers {r : Reading} {vals : List Val} {accTy : Option Ty} {list init body : Term}
    {A B : Ty} {value start : Val}
    (hlist : evalTerm vals list = some value) (hvalue : MemberAt r value (.list A))
    (hinit : evalTerm vals init = some start) (hstart : MemberAt r start B)
    (hbody : ∀ acc x, MemberAt r acc B → MemberAt r x A →
      Answers r (evalTerm (vals ++ [acc, x]) body) B) :
    Answers r (evalTerm vals (.fold accTy list init body)) B := by
  obtain ⟨items, hitems, hall⟩ := member_list.mp hvalue
  obtain ⟨v, hv, hfitv⟩ := foldlM_answers (P := fun acc => MemberAt r acc B)
    (Q := fun x => MemberAt r x A) hbody items start hall hstart
  refine ⟨v, ?_, hfitv⟩
  rw [evalTerm_fold, hlist, Option.bind_some, hitems, Option.bind_some, hinit, Option.bind_some]
  exact hv

section TermAnswers

variable {sig : Signature NativeOp} {r : Reading}

mutual
/-- **A typed term at members answers a member of its type**, at every lawful reading whose table
the signature's is within. -/
@[semantics "store-typing" (requirement := R9)]
theorem evalTerm_answers {vals : List Val} {env : List Ty} (law : r.Lawful)
    (hatom : sig.atomOf = nativeAtomTy)
    (htypes : TyDecls.Within sig.types r.types) (hfit : FitsWith (MemberAt r) vals env) :
    ∀ (t : Term) (ty : Ty), termTy sig env t = some ty →
      ∃ v, evalTerm vals t = some v ∧ MemberAt r v ty
  | .var i, ty, hty => hfit.getElem? hty
  | .lit l, ty, hty => by
    have hty' : some (litArgTy false l) = some ty := hty
    cases hty'
    exact l.toVal_answers r false
  | .app atom args, ty, hty => by
    have hty' : (argsTy sig env (sig.constAtom atom) args).bind (sig.atomOf atom) = some ty := hty
    obtain ⟨tl, hts, hatomTy⟩ := Option.bind_eq_some_iff.mp hty'
    rw [hatom] at hatomTy
    obtain ⟨vs, hvs, hfitvs⟩ :=
        evalTerms_answers law hatom htypes hfit (sig.constAtom atom) args tl hts
    show Answers r ((evalTerms vals args).bind (nativeAtom atom)) ty
    rw [hvs]
    exact nativeAtom_answers law hatomTy hfitvs
  | .record fields names values, ty, hty => by
    obtain ⟨types, ht, hc⟩ := termTy_record_invIn hty
    obtain ⟨vs, hvs, hfitvs⟩ := evalTerms_answers law hatom htypes hfit true values types ht
    obtain ⟨out, hout, hfitout⟩ :=
      record_buildIn_fits law htypes hc hfitvs
    refine ⟨out, ?_, hfitout⟩
    show (evalTerms vals values).bind (Machine.Record.build names) = some out
    rw [hvs, Option.bind_some, hout]
  | .field mode target name, ty, hty => by
    have ht : (termTy sig env target).bind
        (fun ty => Record.fieldTypeIn sig.types (mode = .optional) ty name) = some ty := hty
    obtain ⟨targetType, ht, hc⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨value, he, hfitvalue⟩ := evalTerm_answers law hatom htypes hfit target targetType ht
    obtain ⟨out, hout, hfitout⟩ := record_fieldTypeIn_answers law htypes hc hfitvalue
    refine ⟨out, ?_, hfitout⟩
    show (evalTerm vals target).bind
        (fun value => Machine.Record.read (mode = .optional) value name) = some out
    rw [he, Option.bind_some, hout]
  | .recordSet target name replacement, ty, hty => by
    have ht : ((termTy sig env target).bind fun targetType =>
      (argTy sig env true replacement).bind fun replacementType =>
      Record.setTypeIn sig.types targetType name replacementType) = some ty := hty
    obtain ⟨targetType, ht, hc⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨replacementType, hr, hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨value, he, hfitvalue⟩ := evalTerm_answers law hatom htypes hfit target targetType ht
    have hnext : ∃ next, evalTerm vals replacement = some next ∧
        MemberAt r next replacementType := by
      rcases argTy_cases _ _ _ replacement replacementType hr with ⟨l, rfl, rfl⟩ | hr
      · exact l.toVal_answers r true
      · exact evalTerm_answers law hatom htypes hfit replacement replacementType hr
    obtain ⟨next, hn, hnext⟩ := hnext
    obtain ⟨out, hout, hfitout⟩ := record_setTypeIn_answers law htypes hc hfitvalue hnext
    refine ⟨out, ?_, hfitout⟩
    show ((evalTerm vals target).bind fun value => (evalTerm vals replacement).bind
      fun next => Machine.Record.set value name next) = some out
    rw [he, Option.bind_some, hn, Option.bind_some, hout]
  | .tupleAt target index, ty, hty => by
    have ht : (termTy sig env target).bind (fun targetType => Tuple.typeAt targetType index) = some
        ty := hty
    obtain ⟨targetType, ht, hp⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨value, he, hm⟩ := evalTerm_answers law hatom htypes hfit target targetType ht
    obtain ⟨out, hout, hfitout⟩ := Tuple.typeAt_answers law hp hm
    refine ⟨out, ?_, hfitout⟩
    show (evalTerm vals target).bind (fun value => Val.tupleAt? value index) = some out
    rw [he, Option.bind_some, hout]
  -- the term typer's rule discharges the premises of the fold's semantic rule (`fold_fits`):
  -- the list and the initial value evaluate into their types, the initial value's type is
  -- below the fold's, and each step runs at the environment extended by a member of the
  -- fold's type and an element, so it answers a member of the body's type, which is below it
  | .fold accTy list init body, ty, hty => by
    obtain ⟨listType, item, initType, bodyType, hlist, hitem, hinit, _, hsubInit, hbody, hsubBody⟩ :=
      termTy_fold_invIn hty
    obtain ⟨value, hlv, hfitList⟩ := evalTerm_answers law hatom htypes hfit list listType hlist
    replace hfitList := member_listOfIn law htypes hitem hfitList
    obtain ⟨start, hstart, hfitStart⟩ := evalTerm_answers law hatom htypes hfit init initType hinit
    refine fold_answers hlv hfitList hstart (hfitStart.subN law hsubInit) ?_
    intro acc x hacc hx
    obtain ⟨next, hnext, hfitNext⟩ :=
      evalTerm_answers law hatom htypes (ListRel.append hfit (.cons hacc (.cons hx .nil))) body
          bodyType hbody
    exact ⟨next, hnext, hfitNext.subN law hsubBody⟩
termination_by t => sizeOf t

/-- The argument list's form. -/
theorem evalTerms_answers {vals : List Val} {env : List Ty} (law : r.Lawful)
    (hatom : sig.atomOf = nativeAtomTy) (htypes : TyDecls.Within sig.types r.types)
    (hfit : FitsWith (MemberAt r) vals env) :
    ∀ (const : Bool) (ts : Terms) (tl : List Ty),
      argsTy sig env const ts = some tl → ∃ vs, evalTerms vals ts = some vs ∧
          FitsWith (MemberAt r) vs tl
  | _, .nil, tl, hty => by
    have hty' : some ([] : List Ty) = some tl := hty
    cases hty'
    exact ⟨[], rfl, .nil⟩
  | const, .cons head tail, tl, hty => by
    rw [argsTy_cons] at hty
    obtain ⟨t1, ht1, hty'⟩ := Option.bind_eq_some_iff.mp hty
    obtain ⟨rest, hrest, hcons⟩ := Option.bind_eq_some_iff.mp hty'
    cases hcons
    obtain ⟨vrest, hvrest, hfitrest⟩ :=
        evalTerms_answers law hatom htypes hfit const tail rest hrest
    have hhead : ∃ v1, evalTerm vals head = some v1 ∧ MemberAt r v1 t1 := by
      rcases argTy_cases _ _ _ head t1 ht1 with ⟨value, rfl, rfl⟩ | ht1'
      · exact value.toVal_answers r const
      · exact evalTerm_answers law hatom htypes hfit head t1 ht1'
    obtain ⟨v1, hv1, hfit1⟩ := hhead
    refine ⟨v1 :: vrest, ?_, .cons hfit1 hfitrest⟩
    show ((evalTerm vals head).bind fun v =>
        (evalTerms vals tail).bind fun rest => some (v :: rest)) = some (v1 :: vrest)
    rw [hv1, Option.bind_some, hvrest, Option.bind_some]
termination_by _ ts => sizeOf ts
end

end TermAnswers

/-- Under `Fits`, a term that types answers a value its type accepts. -/
theorem evalTerm_shape {t : Term} {env : List Val} {tys : TyEnv} {ty : Ty} (hfit : Fits env tys)
    (hty : termTy nativeSignature tys t = some ty) :
    ∃ v, evalTerm env t = some v ∧ Val.hasTy v ty = true :=
  (evalTerm_answers Reading.shape_lawful rfl (TyDecls.within_nil _) hfit.members t ty hty).imp
    fun _ h => ⟨h.1, member_shape.mp h.2⟩

/-- The list form of `evalTerm_shape`, under either const flag. -/
theorem evalTerms_shape {ts : Terms} {env : List Val} {tys : TyEnv} {const : Bool} {tl : List Ty}
    (hfit : Fits env tys) (hty : argsTy nativeSignature tys const ts = some tl) :
    ∃ vs, evalTerms env ts = some vs ∧ Fits vs tl :=
  (evalTerms_answers Reading.shape_lawful rfl (TyDecls.within_nil _) hfit.members const ts tl
      hty).imp
    fun _ h => ⟨h.1, h.2.weaken fun _ _ => member_shape.mp⟩

/-- ENSURES 6: under `Fits`, a term that types and evaluates answers a value of its type. -/
theorem evalTerm_hasTy (t : Term) (env : List Val) (tys : TyEnv) (ty : Ty) (v : Val)
    (hfit : Fits env tys) (hty : termTy nativeSignature tys t = some ty)
    (hev : evalTerm env t = some v) : Val.hasTy v ty = true := by
  obtain ⟨_, he, h⟩ := evalTerm_shape hfit hty
  cases he.symm.trans hev
  exact h

/-- ENSURES 6, the list form. -/
theorem evalTerms_hasTy (ts : Terms) (env : List Val) (tys : TyEnv) (const : Bool)
    (tl : List Ty) (vs : List Val) (hfit : Fits env tys)
    (hty : argsTy nativeSignature tys const ts = some tl)
    (hev : evalTerms env ts = some vs) : Fits vs tl := by
  obtain ⟨_, he, h⟩ := evalTerms_shape hfit hty
  cases he.symm.trans hev
  exact h

/-- ENSURES 7: under `Fits`, a term that types evaluates. -/
theorem evalTerm_isSome (t : Term) (env : List Val) (tys : TyEnv) (ty : Ty)
    (hfit : Fits env tys) (hty : termTy nativeSignature tys t = some ty) :
    (evalTerm env t).isSome = true :=
  Option.isSome_iff_exists.mpr ((evalTerm_shape hfit hty).imp fun _ h => h.1)

/-- ENSURES 7, the list form. -/
theorem evalTerms_isSome (ts : Terms) (env : List Val) (tys : TyEnv) (const : Bool)
    (tl : List Ty) (hfit : Fits env tys) (hty : argsTy nativeSignature tys const ts = some tl) :
    (evalTerms env ts).isSome = true :=
  Option.isSome_iff_exists.mpr ((evalTerms_shape hfit hty).imp fun _ h => h.1)

/-! ## Rows -/

/-- A request value of a `sync` row's request type, at any instance of the row's template,
decodes to a store operation (plan §2.2, ENSURES 8): every row of `NativeOp.row` against the
patterns of `NativeOp.syncOpOf`, each request shape recovered by the inversions above. A cell or
a promise fits its handle at any argument (`Val.hasTy_refOf_inv`, `Val.hasTy_deferredOf_inv`), and
the value a `Ref` row writes or a `Deferred` row completes with is decoded at any type, so the
instance never decides the decoding (the state plan's T3a). -/
theorem syncOpOf_isSome (op : NativeOp) (σ : Ty.Subst) (env : List Val) (v : Val)
    (hv : Val.hasTy v ((NativeOp.row op).request.instantiate σ) = true)
    (hk : (NativeOp.row op).kind = .sync) : (NativeOp.syncOpOf op env v).isSome = true := by
  cases op with
  | refMake => rfl
  | refGet =>
    obtain ⟨k, rfl⟩ := Val.hasTy_refOf_inv hv
    rfl
  | refSet =>
    obtain ⟨x, y, rfl, hx, _⟩ := Val.hasTy_prod_inv hv
    obtain ⟨k, rfl⟩ := Val.hasTy_refOf_inv hx
    rfl
  | refGetAndSet =>
    obtain ⟨x, y, rfl, hx, _⟩ := Val.hasTy_prod_inv hv
    obtain ⟨k, rfl⟩ := Val.hasTy_refOf_inv hx
    rfl
  | refSetAndGet =>
    obtain ⟨x, y, rfl, hx, _⟩ := Val.hasTy_prod_inv hv
    obtain ⟨k, rfl⟩ := Val.hasTy_refOf_inv hx
    rfl
  | refUpdateWith f =>
    obtain ⟨k, rfl⟩ := Val.hasTy_refOf_inv hv
    rfl
  | refGetAndUpdateWith f =>
    obtain ⟨k, rfl⟩ := Val.hasTy_refOf_inv hv
    rfl
  | refUpdateAndGetWith f =>
    obtain ⟨k, rfl⟩ := Val.hasTy_refOf_inv hv
    rfl
  | refUpdateSomeWith f =>
    obtain ⟨k, rfl⟩ := Val.hasTy_refOf_inv hv
    rfl
  | refGetAndUpdateSomeWith f =>
    obtain ⟨k, rfl⟩ := Val.hasTy_refOf_inv hv
    rfl
  | refUpdateSomeAndGetWith f =>
    obtain ⟨k, rfl⟩ := Val.hasTy_refOf_inv hv
    rfl
  | refModifyWith f =>
    obtain ⟨k, rfl⟩ := Val.hasTy_refOf_inv hv
    rfl
  | refModifySomeWith f =>
    obtain ⟨k, rfl⟩ := Val.hasTy_refOf_inv hv
    rfl
  | deferredMakeOf value error =>
    obtain rfl := Val.hasTy_unit_inv hv
    rfl
  | deferredIsDone =>
    obtain ⟨k, rfl⟩ := Val.hasTy_deferredOf_inv hv
    rfl
  | deferredPoll =>
    obtain ⟨k, rfl⟩ := Val.hasTy_deferredOf_inv hv
    rfl
  | deferredSucceed =>
    obtain ⟨x, y, rfl, hx, _⟩ := Val.hasTy_prod_inv hv
    obtain ⟨k, rfl⟩ := Val.hasTy_deferredOf_inv hx
    rfl
  | deferredFail =>
    obtain ⟨x, y, rfl, hx, _⟩ := Val.hasTy_prod_inv hv
    obtain ⟨k, rfl⟩ := Val.hasTy_deferredOf_inv hx
    rfl
  | deferredAwait => simp [NativeOp.row] at hk
  | external _ => simp [NativeOp.row, NativeOp.externalPlaceholder] at hk
  | call _ => cases hk
  | param _ => cases hk
  | scopeMake strategy =>
    cases strategy with
    | sequential =>
      obtain rfl := Val.hasTy_unit_inv hv
      rfl
    | parallel =>
      obtain rfl := Val.hasTy_unit_inv hv
      rfl
  | sleep => simp [NativeOp.row] at hk
  | clockNow =>
    obtain rfl := Val.hasTy_unit_inv hv
    rfl

/-- An `async` row never decodes to a store operation (plan §2.2, ENSURES 9): the one async
row is `deferredAwait` (`Native.lean:195-197`), which `syncOpOf` sends to `none` on every
value (`:232`). -/
theorem syncOpOf_async_none (op : NativeOp) (env : List Val) (v : Val)
    (hk : (NativeOp.row op).kind = .async) : NativeOp.syncOpOf op env v = none := by
  cases op with
  | deferredAwait => rfl
  | external _ => rfl
  | call _ => rfl
  | param _ => rfl
  | sleep => rfl
  | scopeMake strategy => cases strategy <;> simp [NativeOp.row] at hk
  | _ => simp [NativeOp.row] at hk

end Effect4.Program
