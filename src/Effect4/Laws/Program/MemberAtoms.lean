import Effect4.Laws.Data.ListRel
import Effect4.Laws.Program.Member
import Effect4.Laws.Program.Typed.RecordValues
import Effect4.Laws.Program.Typed.MapValues
import Effect4.Laws.Program.Eliminators
import Effect4.Laws.Program.Template
import Effect4.Laws.Program.Bounds
import Effect4.Laws.Machine.Integers
import Effect4.Program.NativeAtom

/-!
# An atom at members answers a member

One theorem over the atom table (`NativeAtom.answers`): a typed atom, applied to members of its
argument types, has an answer, and the answer is a member of its result type. It holds at every
lawful reading, so the shape check, the world's judgment and progress read one proof.
`NativeAtom.owes` has one case for each atom, and `answers_of_owes` one for each scheme. So a new
atom owes one fact.

Placement (`AGENTS.md`, five points):

1. Concept `store-typing` (concept 1 of `docs/core/semantics.md`).
2. Question: a step of the claim `term-typed-maps` and of term soundness. The consumers are
   `evalTerm_answers` and `nativeAtom_typed` (`Laws/Program/Typed.lean`).
3. Reach: every native atom, reading with `Reading.Lawful`, argument list and result type.
4. Does not establish: anything of a host row, or of an atom of another signature.
5. Unlocks: safety and progress of terms as one statement.
-/

set_option autoImplicit false

namespace Effect4.ListRel

/-! ## Reading a pointwise relation at a position or at a known length -/

universe u v

variable {α : Type u} {β : Type v} {R : α → β → Prop} {xs : List α}

theorem getElem? {ys : List β} (h : ListRel R xs ys) :
    ∀ {i : Nat} {b : β}, ys[i]? = some b → ∃ a, xs[i]? = some a ∧ R a b := by
  induction h with
  | nil => intro i b hb; cases hb
  | cons hx _ ih =>
    intro i b hb
    cases i with
    | zero => cases hb; exact ⟨_, rfl, hx⟩
    | succ i => exact ih hb

theorem get? {ys : List β} (h : ListRel R xs ys) {i : Nat} {a : α} {b : β} (ha : xs[i]? = some a)
    (hb : ys[i]? = some b) : R a b := by
  obtain ⟨x, hx, hm⟩ := h.getElem? hb
  cases hx.symm.trans ha
  exact hm

theorem nil_inv (h : ListRel R xs []) : xs = [] := by
  cases h
  rfl

theorem singleton_inv {b : β} (h : ListRel R xs [b]) : ∃ a, xs = [a] ∧ R a b := by
  cases h with
  | cons hx h =>
    cases h.nil_inv
    exact ⟨_, rfl, hx⟩

theorem pair_inv {b c : β} (h : ListRel R xs [b, c]) : ∃ x y, xs = [x, y] ∧ R x b ∧ R y c := by
  cases h with
  | cons hx h =>
    obtain ⟨y, rfl, hy⟩ := h.singleton_inv
    exact ⟨_, y, rfl, hx, hy⟩

theorem triple_inv {b c d : β} (h : ListRel R xs [b, c, d]) :
    ∃ x y z, xs = [x, y, z] ∧ R x b ∧ R y c ∧ R z d := by
  cases h with
  | cons hx h =>
    obtain ⟨y, z, rfl, hy, hz⟩ := h.pair_inv
    exact ⟨_, y, z, rfl, hx, hy, hz⟩

/-- A relation that implies another carries its lists. -/
theorem weaken {S : α → β → Prop} {ys : List β} (hm : ∀ a b, R a b → S a b)
    (h : ListRel R xs ys) : ListRel S xs ys := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih => exact .cons (hm _ _ hx) ih

end Effect4.ListRel

namespace Effect4.Program
open Effect4 Effect4.Machine

/-! ## A list of values at a list of types -/

/-- A list of values fits a list of types, one for one, at any notion of membership. -/
abbrev FitsWith (holds : Val → Ty → Prop) : List Val → List Ty → Prop := ListRel holds

namespace FitsWith

variable {vs : List Val} {ts : List Ty}

/-- Pointwise subsumption: the fixed-signature guard (`NativeAtom.monoApply`). -/
theorem sub {r : Reading} (law : r.Lawful) (h : FitsWith (MemberAt r) vs ts) {params : List Ty}
    (hlen : ts.length = params.length)
    (hall : (ts.zip params).all (fun (a, e) => a.sub e) = true) :
    FitsWith (MemberAt r) vs params := by
  induction h generalizing params with
  | nil =>
    cases params with
    | nil => exact .nil
    | cons _ _ => cases hlen
  | cons hv _ ih =>
    cases params with
    | nil => cases hlen
    | cons p ps =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hall
      exact .cons (hv.sub law h1) (ih (Nat.succ.inj hlen) h2)

/-- Values each below one type: the variadic guard. -/
theorem all_sub {r : Reading} (law : r.Lawful) (h : FitsWith (MemberAt r) vs ts) {t : Ty}
    (hall : ts.all (·.sub t) = true) : ∀ v ∈ vs, MemberAt r v t := by
  induction h with
  | nil => exact fun _ hv => absurd hv List.not_mem_nil
  | cons hv _ ih =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hall
    exact List.forall_mem_cons.mpr ⟨hv.sub law h1, ih h2⟩

/-- The arguments a template's binding admits fit its instantiated parameters. -/
theorem instantiateB {r : Reading} (law : r.Lawful) {σ : Ty.Subst} {ps rs : List Ty}
    (hmatch : Bounds.matchArgsB ps rs = some σ) (h : FitsWith (MemberAt r) vs rs) :
    FitsWith (MemberAt r) vs (ps.map (Ty.instantiate σ)) := by
  obtain ⟨hlen, hadm⟩ := Bounds.matchArgsB_sound hmatch
  clear hmatch
  induction ps generalizing rs vs with
  | nil =>
    cases rs with
    | nil => cases h; exact .nil
    | cons _ _ => cases hlen
  | cons p ps ih =>
    cases h with
    | nil => cases hlen
    | cons hv h =>
      exact .cons (hv.subN law (hadm (p, _) List.mem_cons_self))
        (ih h (Nat.succ.inj hlen) fun q hq => hadm q (List.mem_cons_of_mem _ hq))

end FitsWith

/-! ## The operations an atom reads its argument with -/

/-- An operation's answer is there, and it is a member. -/
def Answers (r : Reading) (o : Option Val) (t : Ty) : Prop := ∃ v, o = some v ∧ MemberAt r v t

variable {r : Reading}

theorem Answers.mono {o : Option Val} {t u : Ty} (h : ∀ v, MemberAt r v t → MemberAt r v u) :
    Answers r o t → Answers r o u := fun ⟨v, ho, hv⟩ => ⟨v, ho, h v hv⟩

theorem MemberAt.join_left (law : r.Lawful) (a b : Ty) {v : Val} (h : MemberAt r v a) :
    MemberAt r v (Ty.join a b) := h.subN law (Ty.subN_join_left a b)

theorem MemberAt.join_right (law : r.Lawful) (a b : Ty) {v : Val} (h : MemberAt r v b) :
    MemberAt r v (Ty.join a b) := h.subN law (Ty.subN_join_right a b)

/-- A reader that answers at each side of a union answers at the join. -/
theorem Answers.union (law : r.Lawful) {o : Option Val} {v : Val} {a b left right : Ty}
    (h : MemberAt r v (.union a b)) (ha : MemberAt r v a → Answers r o left)
    (hb : MemberAt r v b → Answers r o right) : Answers r o (Ty.join left right) :=
  (member_union.mp h).elim (fun h => (ha h).mono fun _ => .join_left law _ _)
    (fun h => (hb h).mono fun _ => .join_right law _ _)

/-- Fitting arguments are a member of their tuple. -/
theorem FitsWith.tuple {vs : List Val} {ts : List Ty} (h : FitsWith (MemberAt r) vs ts) :
    MemberAt r (.list vs) (.tuple ts) := by
  refine member_tuple.mpr ⟨vs, rfl, ?_⟩
  induction h with
  | nil => trivial
  | cons hx _ ih => exact ⟨hx, ih⟩

theorem itemsFit_getElem? {xs : List Val} {ts : List Ty}
    (h : Typed.ItemsFit (ts.map fun t x => MemberAt r x t) xs) {i : Nat} {t : Ty}
    (ht : ts[i]? = some t) : Answers r xs[i]? t := by
  induction ts generalizing xs i with
  | nil => cases ht
  | cons u ts ih =>
    cases xs with
    | nil => exact h.elim
    | cons x xs =>
      cases i with
      | zero => cases ht; exact ⟨x, rfl, h.1⟩
      | succ i => exact ih h.2 ht

/-- Every admitted tuple alternative supplies the selected member. -/
theorem Tuple.project_answers (law : r.Lawful) {index : Nat} {input output : Ty} {v : Val}
    (hp : Tuple.project index input = some output) (hv : MemberAt r v input) :
    Answers r (Val.tupleAt? v index) output := by
  have item : ∀ {ts : List Ty} {out : Ty}, ts[index]? = some out → MemberAt r v (.tuple ts) →
      Answers r (Val.tupleAt? v index) out := by
    intro ts out hi h
    obtain ⟨xs, rfl, hxs⟩ := member_tuple.mp h
    exact itemsFit_getElem? hxs hi
  induction input generalizing output with
  | never => exact absurd hv member_never
  | tuple items _ => exact item hp hv
  | prod a b _ _ => exact item (ts := [a, b]) hp (member_tuple_pair.mpr hv)
  | union a b iha ihb =>
    obtain ⟨left, hl, rest⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨right, hr, heq⟩ := Option.bind_eq_some_iff.mp rest
    cases heq
    exact .union law hv (iha hl) (ihb hr)
  | _ => simp only [Tuple.project, reduceCtorEq] at hp

theorem Tuple.typeAt_answers (law : r.Lawful) {index : Nat} {input output : Ty} {v : Val}
    (hp : Tuple.typeAt input index = some output) (hv : MemberAt r v input) :
    Answers r (Val.tupleAt? v index) output :=
  project_answers law hp ((member_normalize law input v).mpr hv)

/-- The reasons a cause-query input carries, each `Fail` with a payload in the error column. -/
theorem queryReasons_of_member (law : r.Lawful) {v : Val} {input error : Ty}
    (hinput : causeInputError? input = some error) (hv : MemberAt r v input) :
    ∃ reasons, queryReasons? v = some reasons ∧
      Typed.CauseFits (fun x => MemberAt r x error) ⟨reasons⟩ := by
  rcases member_union.mp (hv.subN law (causeInputError_upper hinput) :
    MemberAt r v (causeUpper error)) with h | h
  · obtain ⟨c, hc, hcause⟩ := member_causeOf.mp h
    cases Val.cause?_exact hc
    refine ⟨c.reasons, ?_, hcause⟩
    show (Val.cause? (Val.exitErr c)).map Cause.reasons = _
    rw [Val.cause?_exitErr]
    rfl
  · obtain ⟨⟨x, rfl, _⟩ | ⟨w, c, rfl, hc, h⟩, _⟩ := member_exit.mp h
    · exact ⟨[], rfl, fun _ hr => nomatch hr⟩
    · refine ⟨c.reasons, ?_, h⟩
      show (causeImage.ofVal w).map Cause.reasons = _
      rw [hc]
      rfl

/-- The first `Fail` payload of reasons whose failures fit the error column fits it. -/
theorem firstErrorValue_member {error : Ty} {reasons : List (Reason Err Defect FiberId Ann)}
    (hc : Typed.CauseFits (fun x => MemberAt r x error) ⟨reasons⟩) {x : Val}
    (hx : (reasons.findSome? Reason.error?).bind valOfErr = some x) : MemberAt r x error := by
  obtain ⟨selected, hselected, hvalue⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨reason, hmem, hreason⟩ := List.exists_of_findSome?_eq_some hselected
  have hr := hc reason hmem
  cases reason with
  | fail actual annotations =>
    cases hreason
    obtain ⟨v, hv, hfit⟩ := hr
    cases hvalue.symm.trans hv
    exact hfit
  | die defect annotations => cases hreason
  | interrupt fiber annotations => cases hreason

/-- The error query answers an option of the input's error column. -/
theorem queryError_answers (law : r.Lawful) {v : Val} {input error : Ty}
    (hinput : causeInputError? input = some error) (hv : MemberAt r v input) :
    Answers r (queryError v) (.option error) := by
  obtain ⟨reasons, hq, hc⟩ := queryReasons_of_member law hinput hv
  unfold queryError
  rw [hq]
  refine ⟨_, rfl, ?_⟩
  split
  · exact member_option.mpr (.inl rfl)
  · next hfound => exact member_option.mpr (.inr ⟨_, rfl, firstErrorValue_member hc hfound⟩)

/-- A tag query answers a Boolean. -/
theorem queryTag_answers (law : r.Lawful) {tag : ReasonTag} {v : Val} {input error : Ty}
    (hinput : causeInputError? input = some error) (hv : MemberAt r v input) :
    Answers r (queryTag tag v) .bool := by
  obtain ⟨reasons, hq, _⟩ := queryReasons_of_member law hinput hv
  unfold queryTag
  rw [hq]
  exact ⟨_, rfl, member_bool.mpr ⟨_, rfl⟩⟩

/-- A member of a cell type is a cell. -/
theorem member_refOf_cell {v : Val} {a : Ty} (h : MemberAt r v (.refOf a)) :
    ∃ k, v = Val.cell k := by
  replace h := ((member_capability rfl).mp h).1
  simp only [Val.hasTy] at h
  split at h
  · rename_i kind index
    cases HandleKind.ofByte?_exact (beq_iff_eq.mp h)
    exact ⟨⟨index⟩, rfl⟩
  · cases h

/-- A member of a deferred type is a promise. -/
theorem member_deferredOf_promise {v : Val} {a e : Ty} (h : MemberAt r v (.deferredOf a e)) :
    ∃ k, v = Val.promise k := by
  replace h := ((member_capability rfl).mp h).1
  simp only [Val.hasTy] at h
  split at h
  · rename_i kind index
    cases HandleKind.ofByte?_exact (beq_iff_eq.mp h)
    exact ⟨⟨index⟩, rfl⟩
  · cases h

/-! ### String maps -/

namespace MapValues
open Typed.MapValues

theorem map_inv {v : Val} {t : Ty} (h : MemberAt r v (.map .string t)) :
    ∃ entries, v = Machine.Map.write entries ∧ ∀ e ∈ entries, MemberAt r e.2 t := by
  obtain ⟨es, rfl, _, h⟩ := member_map.mp h
  have hw : ∀ e ∈ es, ∃ p : String × Val, e = .pair (.str p.1) p.2 ∧ MemberAt r p.2 t := by
    intro e he
    have hp := h e he
    cases e with
    | pair key payload =>
      obtain ⟨name, rfl⟩ := member_string.mp hp.1
      exact ⟨(name, payload), rfl, hp.2⟩
    | _ => exact hp.elim
  obtain ⟨entries, rfl, hentries⟩ := encoded_of_all _ _ es hw
  exact ⟨entries, rfl, hentries⟩

theorem write_canon {entries : List (String × Val)} {t : Ty} (h : ∀ e ∈ entries, MemberAt r e.2 t) :
    MemberAt r (Machine.Map.write (Field.canonBy Field.bytesKey entries)) (.map .string t) := by
  refine member_map.mpr ⟨_, rfl, sorted_pairs (Field.canonBy_ascending entries), fun e he => ?_⟩
  obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp he
  exact ⟨member_string.mpr ⟨_, rfl⟩, canon_all (P := fun x => MemberAt r x t) h entry hentry⟩

theorem get_answers {v : Val} {t : Ty} (h : MemberAt r v (.map .string t)) (key : String) :
    Answers r (Machine.Map.get v key) (.option t) := by
  obtain ⟨entries, rfl, hall⟩ := map_inv h
  simp only [Machine.Map.get, Machine.Map.read_write, Option.map_some]
  refine ⟨_, rfl, member_option.mpr ?_⟩
  cases hf : Field.firstOf key entries with
  | none => exact .inl rfl
  | some found => exact .inr ⟨found, rfl, hall (key, found) (Field.firstOf_mem hf)⟩

theorem set_answers {v x : Val} {a b : Ty} (h : MemberAt r v (.map .string a)) (key : String)
    (hx : MemberAt r x b) : Answers r (Machine.Map.set v key x) (.map .string (.union a b)) := by
  obtain ⟨entries, rfl, hall⟩ := map_inv h
  simp only [Machine.Map.set, Machine.Map.read_write, Option.map_some]
  exact ⟨_, rfl, write_canon (List.forall_mem_cons.mpr
    ⟨.right hx, fun e he => .left (hall e he)⟩)⟩

theorem keys_answers {v : Val} {t : Ty} (h : MemberAt r v (.map .string t)) :
    Answers r (Machine.Map.keys v) (.list .string) := by
  obtain ⟨entries, rfl, _⟩ := map_inv h
  simp only [Machine.Map.keys, Machine.Map.read_write, Option.map_some]
  refine ⟨_, rfl, member_list.mpr ⟨_, rfl, fun x hx => ?_⟩⟩
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
  exact member_string.mpr ⟨_, rfl⟩

theorem entries_answers {v : Val} {t : Ty} (h : MemberAt r v (.map .string t)) :
    Answers r (Machine.Map.entries v) (.list (.prod .string t)) := by
  obtain ⟨entries, rfl, hall⟩ := map_inv h
  simp only [Machine.Map.entries, Machine.Map.read_write, Option.map_some]
  refine ⟨_, rfl, member_list.mpr ⟨_, rfl, fun x hx => ?_⟩⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact member_prod.mpr ⟨_, _, rfl, member_string.mpr ⟨_, rfl⟩,
    canon_all (P := fun x => MemberAt r x t) hall e he⟩

theorem fromEntries_answers {v : Val} {t : Ty} (h : MemberAt r v (.list (.prod .string t))) :
    Answers r (Machine.Map.fromEntries v) (.map .string t) := by
  obtain ⟨values, hv, hall⟩ := member_list.mp h
  have hw : ∀ x ∈ values, ∃ e : String × Val, x = .list [.str e.1, e.2] ∧ MemberAt r e.2 t := by
    intro x hx
    obtain ⟨key, payload, rfl, hk, hp⟩ := member_prod.mp (hall x hx)
    obtain ⟨name, rfl⟩ := member_string.mp hk
    exact ⟨(name, payload), rfl, hp⟩
  obtain ⟨entries, rfl, hentries⟩ := encoded_of_all _ _ values hw
  simp only [Machine.Map.fromEntries, hv, Option.bind_eq_bind, Option.bind_some,
    Machine.Map.readTuples_map, Option.pure_def]
  exact ⟨_, rfl, write_canon fun e he => hentries e (List.mem_reverse.mp he)⟩

end MapValues

/-! ## The atom table -/

namespace NativeAtom

/-- The alternative a `findSome?` over fixed signatures hit. -/
theorem findSome?_monoApply {alts : List (List Ty × Ty)} {tys : List Ty} {ty : Ty}
    (h : alts.findSome? (fun c => monoApply c.1 c.2 tys) = some ty) :
    ∃ params answer, (params, answer) ∈ alts ∧ monoApply params answer tys = some ty := by
  obtain ⟨c, hc, h⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨c.1, c.2, hc, h⟩

/-- **One premise per scheme.** What an atom owes at its scheme: at the scheme's own parameters it
answers a member of the scheme's own answer. A rule owes its own statement. -/
def Owes (r : Reading) (a : NativeAtom) : Scheme → Prop
  | .mono params answer =>
    ∀ {vs}, FitsWith (MemberAt r) vs params → Answers r (eval a vs) answer
  | .variadic param answer =>
    ∀ {vs : List Val}, (∀ x ∈ vs, MemberAt r x param) → Answers r (eval a vs) answer
  | .poly params answer => ∀ (σ : Ty.Subst) {vs},
    FitsWith (MemberAt r) vs (params.map (Ty.instantiate σ)) →
      Answers r (eval a vs) (Ty.instantiate σ answer)
  | .alts cases => ∀ c ∈ cases, ∀ {vs},
    FitsWith (MemberAt r) vs c.1 → Answers r (eval a vs) c.2
  | .custom tag => ∀ {tys ty vs}, tag.apply tys = some ty →
    FitsWith (MemberAt r) vs tys → Answers r (eval a vs) ty

/-- **The scheme discharges the subsumption**: an atom that pays what it owes answers a member at
every argument list its typing accepts. -/
theorem answers_of_owes (law : r.Lawful) {a : NativeAtom} (h : Owes r a (spec a).scheme)
    {tys : List Ty} {ty : Ty} {vs : List Val} (hty : a.typeOf tys = some ty)
    (hfit : FitsWith (MemberAt r) vs tys) : Answers r (eval a vs) ty := by
  have mono : ∀ {params answer}, monoApply params answer tys = some ty →
      (∀ {vs}, FitsWith (MemberAt r) vs params → Answers r (eval a vs) answer) →
      Answers r (eval a vs) ty := by
    intro params answer hty h
    simp only [monoApply] at hty
    split at hty
    · next hguard =>
      cases hty
      exact h (hfit.sub law hguard.1 hguard.2)
    · cases hty
  unfold typeOf at hty
  cases hs : (spec a).scheme with
  | mono params answer =>
    rw [hs] at h hty
    exact mono hty h
  | variadic param answer =>
    rw [hs] at h hty
    simp only [Scheme.apply] at hty
    split at hty
    · next hall =>
      cases hty
      exact h (hfit.all_sub law hall)
    · cases hty
  | poly params answer =>
    rw [hs] at h hty
    obtain ⟨σ, hmatch, rfl⟩ := Option.map_eq_some_iff.mp hty
    exact h σ (hfit.instantiateB law hmatch)
  | alts cases =>
    rw [hs] at h hty
    obtain ⟨params, answer, hmem, heq⟩ := findSome?_monoApply hty
    exact mono heq (h (params, answer) hmem)
  | custom tag =>
    rw [hs] at h hty
    exact h hty hfit

/-- A projection answers at a member of a product, or of a union of products. -/
theorem projectProduct_answers (law : r.Lawful) (second : Bool) {input output : Ty} {v : Val}
    (hp : projectProduct second input = some output) (hv : MemberAt r v input) :
    Answers r (eval (if second then .snd else .fst) [v]) output := by
  induction input generalizing output with
  | never => exact absurd hv member_never
  | prod a b _ _ =>
    cases hp
    obtain ⟨x, y, rfl, hx, hy⟩ := member_prod.mp hv
    cases second
    · exact ⟨x, rfl, hx⟩
    · exact ⟨y, rfl, hy⟩
  | union a b iha ihb =>
    obtain ⟨left, hl, rest⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨right, hr, heq⟩ := Option.bind_eq_some_iff.mp rest
    cases heq
    exact .union law hv (iha hl) (ihb hr)
  | _ => simp only [projectProduct, reduceCtorEq] at hp

/-- **Every atom pays what its scheme asks**: the table's one walk. -/
theorem owes (law : r.Lawful) (a : NativeAtom) : Owes r a (spec a).scheme := by
  have nat : ∀ n, MemberAt r (.nat n) .nat := fun n => member_nat.mpr ⟨n, rfl⟩
  have bool : ∀ b, MemberAt r (.bool b) .bool := fun b => member_bool.mpr ⟨b, rfl⟩
  cases a with
  | succ | pred =>
    intro vs h
    obtain ⟨_, rfl, hx⟩ := h.singleton_inv
    obtain ⟨m, rfl⟩ := member_nat.mp hx
    exact ⟨_, rfl, nat _⟩
  | isZero =>
    intro vs h
    obtain ⟨_, rfl, hx⟩ := h.singleton_inv
    obtain ⟨m, rfl⟩ := member_nat.mp hx
    exact ⟨_, rfl, bool _⟩
  | boolNot =>
    intro vs h
    obtain ⟨_, rfl, hx⟩ := h.singleton_inv
    obtain ⟨b, rfl⟩ := member_bool.mp hx
    exact ⟨_, rfl, bool _⟩
  | add | mul | natSub | natDiv | natMod =>
    intro vs h
    obtain ⟨_, _, rfl, hx, hy⟩ := h.pair_inv
    obtain ⟨m, rfl⟩ := member_nat.mp hx
    obtain ⟨k, rfl⟩ := member_nat.mp hy
    exact ⟨_, rfl, nat _⟩
  | boolOr | boolAnd =>
    intro vs h
    obtain ⟨_, _, rfl, hx, hy⟩ := h.pair_inv
    obtain ⟨p, rfl⟩ := member_bool.mp hx
    obtain ⟨q, rfl⟩ := member_bool.mp hy
    exact ⟨_, rfl, bool _⟩
  | tagIs =>
    intro vs h
    obtain ⟨_, _, rfl, hx, _⟩ := h.pair_inv
    obtain ⟨t, rfl⟩ := member_string.mp hx
    exact ⟨_, rfl, bool _⟩
  | strConcat =>
    intro vs h
    obtain ⟨_, _, rfl, hx, hy⟩ := h.pair_inv
    obtain ⟨s, rfl⟩ := member_string.mp hx
    obtain ⟨t, rfl⟩ := member_string.mp hy
    exact ⟨_, rfl, member_string.mpr ⟨_, rfl⟩⟩
  | lt =>
    intro vs h
    obtain ⟨_, _, rfl, hx, hy⟩ := h.pair_inv
    obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ := intImage_inv ((member_leaf rfl).mp hx) <;>
      obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := intImage_inv ((member_leaf rfl).mp hy) <;>
      exact ⟨_, rfl, bool _⟩
  | intAdd =>
    intro vs h
    obtain ⟨_, _, rfl, hx, hy⟩ := h.pair_inv
    obtain ⟨v, he, hv⟩ := intAdd_closed ((member_leaf rfl).mp hx) ((member_leaf rfl).mp hy)
    exact ⟨v, he, (member_leaf rfl).mpr hv⟩
  | intSub =>
    intro vs h
    obtain ⟨_, _, rfl, hx, hy⟩ := h.pair_inv
    obtain ⟨v, he, hv⟩ := intSub_closed ((member_leaf rfl).mp hx) ((member_leaf rfl).mp hy)
    exact ⟨v, he, (member_leaf rfl).mpr hv⟩
  | strings =>
    intro vs h
    refine ⟨.list vs, ?_, member_list.mpr ⟨vs, rfl, h⟩⟩
    rw [NativeAtom.eval, stringsAtom, ite_eq_left]
    refine List.all_eq_true.mpr fun v hv => ?_
    obtain ⟨s, rfl⟩ := member_string.mp (h v hv)
    rfl
  | eq =>
    intro c hc vs h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · obtain ⟨_, _, rfl, hx, hy⟩ := h.pair_inv
      obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ := intImage_inv ((member_leaf rfl).mp hx) <;>
        obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := intImage_inv ((member_leaf rfl).mp hy) <;>
        exact ⟨_, rfl, bool _⟩
    · obtain ⟨_, _, rfl, hx, hy⟩ := h.pair_inv
      obtain ⟨s, rfl⟩ := member_string.mp hx
      obtain ⟨t, rfl⟩ := member_string.mp hy
      exact ⟨_, rfl, bool _⟩
    · obtain ⟨_, _, rfl, hx, hy⟩ := h.pair_inv
      obtain ⟨p, rfl⟩ := member_bool.mp hx
      obtain ⟨q, rfl⟩ := member_bool.mp hy
      exact ⟨_, rfl, bool _⟩
  | pair =>
    intro σ vs h
    obtain ⟨x, y, rfl, hx, hy⟩ := h.pair_inv
    exact ⟨_, rfl, member_prod.mpr ⟨x, y, rfl, hx, hy⟩⟩
  | fst | snd =>
    intro tys ty vs hty h
    simp only [CustomScheme.apply, projectRule] at hty
    split at hty
    · obtain ⟨x, rfl, hx⟩ := h.singleton_inv
      exact projectProduct_answers law _ hty hx
    all_goals cases hty
  | causeIsFail | causeIsDie | causeIsInterrupt =>
    intro tys ty vs hty h
    simp only [CustomScheme.apply, causeTestRule] at hty
    split at hty
    · obtain ⟨error, hdomain, rfl⟩ := Option.map_eq_some_iff.mp hty
      obtain ⟨x, rfl, hx⟩ := h.singleton_inv
      exact queryTag_answers law hdomain hx
    all_goals cases hty
  | causeError =>
    intro tys ty vs hty h
    simp only [CustomScheme.apply, causeErrorRule] at hty
    split at hty
    · obtain ⟨error, hdomain, rfl⟩ := Option.map_eq_some_iff.mp hty
      obtain ⟨x, rfl, hx⟩ := h.singleton_inv
      exact queryError_answers law hdomain hx
    all_goals cases hty
  | isSome =>
    intro vs h
    obtain ⟨_, rfl, hx⟩ := h.singleton_inv
    rcases member_option.mp hx with rfl | ⟨y, rfl, _⟩ <;> exact ⟨_, rfl, bool _⟩
  | getOrElse =>
    intro σ vs h
    obtain ⟨_, y, rfl, hx, hy⟩ := h.pair_inv
    rcases member_option.mp hx with rfl | ⟨z, rfl, hz⟩
    · exact ⟨_, rfl, hy⟩
    · exact ⟨_, rfl, hz⟩
  | ite =>
    intro σ vs h
    obtain ⟨_, x, y, rfl, hc, hx, hy⟩ := h.triple_inv
    obtain ⟨b, rfl⟩ := member_bool.mp hc
    cases b
    · exact ⟨_, rfl, hy⟩
    · exact ⟨_, rfl, hx⟩
  | optSome =>
    intro σ vs h
    obtain ⟨x, rfl, hx⟩ := h.singleton_inv
    exact ⟨_, rfl, member_option.mpr (.inr ⟨x, rfl, hx⟩)⟩
  | optNone =>
    intro vs h
    cases h.nil_inv
    exact ⟨_, rfl, member_option.mpr (.inl rfl)⟩
  | listNil =>
    intro vs h
    cases h.nil_inv
    exact ⟨_, rfl, member_list.mpr ⟨[], rfl, fun _ hx => nomatch hx⟩⟩
  | listCons =>
    intro σ vs h
    obtain ⟨x, xs, rfl, hx, hxs⟩ := h.pair_inv
    obtain ⟨elems, hl, helems⟩ := member_list.mp hxs
    exact ⟨_, congrArg (Option.map fun xs => Val.list (x :: xs)) hl, member_list.mpr
      ⟨x :: elems, rfl, List.forall_mem_cons.mpr ⟨hx, helems⟩⟩⟩
  | listGet =>
    intro σ vs h
    obtain ⟨xs, _, rfl, hxs, hi⟩ := h.pair_inv
    obtain ⟨n, rfl⟩ := member_nat.mp hi
    obtain ⟨elems, hl, helems⟩ := member_list.mp hxs
    unfold Answers
    simp only [eval, hl, Option.map_some]
    refine ⟨_, rfl, member_option.mpr ?_⟩
    cases hn : elems[n]? with
    | none => exact .inl rfl
    | some e => exact .inr ⟨e, rfl, helems e (List.mem_of_getElem? hn)⟩
  | listLength =>
    intro vs h
    obtain ⟨xs, rfl, hxs⟩ := h.singleton_inv
    obtain ⟨elems, hl, _⟩ := member_list.mp hxs
    exact ⟨_, congrArg (Option.map fun (xs : List Val) => Val.nat xs.length) hl, nat _⟩
  | listAppend =>
    intro σ vs h
    obtain ⟨xs, ys, rfl, hxs, hys⟩ := h.pair_inv
    obtain ⟨front, hf, hfront⟩ := member_list.mp hxs
    obtain ⟨back, hb, hback⟩ := member_list.mp hys
    unfold Answers
    simp only [eval, hf, hb, Option.bind_some, Option.map_some]
    exact ⟨_, rfl, member_list.mpr
      ⟨front ++ back, rfl, fun y hy => (List.mem_append.mp hy).elim (hfront y) (hback y)⟩⟩
  | listTake =>
    intro σ vs h
    obtain ⟨xs, _, rfl, hxs, hi⟩ := h.pair_inv
    obtain ⟨n, rfl⟩ := member_nat.mp hi
    obtain ⟨elems, hl, helems⟩ := member_list.mp hxs
    exact ⟨_, congrArg (Option.map fun (xs : List Val) => Val.list (xs.take n)) hl, member_list.mpr
      ⟨elems.take n, rfl, fun y hy => helems y (List.mem_of_mem_take hy)⟩⟩
  | listDrop =>
    intro σ vs h
    obtain ⟨xs, _, rfl, hxs, hi⟩ := h.pair_inv
    obtain ⟨n, rfl⟩ := member_nat.mp hi
    obtain ⟨elems, hl, helems⟩ := member_list.mp hxs
    exact ⟨_, congrArg (Option.map fun (xs : List Val) => Val.list (xs.drop n)) hl, member_list.mpr
      ⟨elems.drop n, rfl, fun y hy => helems y (List.mem_of_mem_drop hy)⟩⟩
  | mapEmpty =>
    intro vs h
    cases h.nil_inv
    exact ⟨_, rfl, member_map.mpr ⟨[], rfl, rfl, fun _ h => nomatch h⟩⟩
  | mapGet =>
    intro σ vs h
    obtain ⟨v, _, rfl, hv, hk⟩ := h.pair_inv
    obtain ⟨key, rfl⟩ := member_string.mp hk
    exact MapValues.get_answers hv key
  | mapSet =>
    intro σ vs h
    obtain ⟨v, _, x, rfl, hv, hk, hx⟩ := h.triple_inv
    obtain ⟨key, rfl⟩ := member_string.mp hk
    exact MapValues.set_answers hv key hx
  | mapKeys =>
    intro σ vs h
    obtain ⟨v, rfl, hv⟩ := h.singleton_inv
    exact MapValues.keys_answers hv
  | mapEntries =>
    intro σ vs h
    obtain ⟨v, rfl, hv⟩ := h.singleton_inv
    exact MapValues.entries_answers hv
  | mapFromEntries =>
    intro σ vs h
    obtain ⟨v, rfl, hv⟩ := h.singleton_inv
    exact MapValues.fromEntries_answers hv
  | tuple =>
    intro tys ty vs hty h
    cases hty
    exact ⟨_, rfl, (member_normalize law _ _).mpr h.tuple⟩
  -- the identity test answers a Boolean at both admitted kinds (decisions row 229)
  | sameHandle =>
    intro tys ty vs hty h
    simp only [CustomScheme.apply, sameHandleRule] at hty
    split at hty
    · cases hty
      obtain ⟨x, y, rfl, hx, hy⟩ := h.pair_inv
      obtain ⟨k, rfl⟩ := member_refOf_cell hx
      obtain ⟨k', rfl⟩ := member_refOf_cell hy
      exact ⟨_, ite_eq_left rfl, bool _⟩
    · cases hty
      obtain ⟨x, y, rfl, hx, hy⟩ := h.pair_inv
      obtain ⟨k, rfl⟩ := member_deferredOf_promise hx
      obtain ⟨k', rfl⟩ := member_deferredOf_promise hy
      exact ⟨_, ite_eq_left rfl, bool _⟩
    · cases hty

/-- **An atom at members answers a member of its result type**: at every lawful reading, at every
argument list the atom's typing accepts. -/
@[semantics "store-typing" (requirement := R4)]
theorem answers (law : r.Lawful) {a : NativeAtom} {tys : List Ty} {ty : Ty} {vs : List Val}
    (hty : a.typeOf tys = some ty) (hfit : FitsWith (MemberAt r) vs tys) :
    Answers r (eval a vs) ty :=
  answers_of_owes law (owes law a) hty hfit

end NativeAtom

end Effect4.Program
