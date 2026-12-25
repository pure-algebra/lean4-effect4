import Effect4.Laws.Program.Member
import Effect4.Laws.Program.TyHead
import Effect4.Laws.Program.Eliminators

/-!
# Membership at a declared name: the head members and the lifted rules

A value is a member of a type exactly when it is a member of one of the type's head members
(`member_iff_membersIn`), at every lawful reading and at every table within the reading's. A rule
that is lifted over the head members then carries a property of its members
(`member_liftIn_transfer`).

Placement (`AGENTS.md`, five points):

1. Concept `store-typing` (concept 1 of `docs/core/semantics.md`).
2. Question: a step of the claim `fits-declared` and of the wiring claims of
   `Laws/Program/TyHead.lean`. The record operations and the term laws are the consumers.
3. Reach: every value, type, lawful reading and table within the reading's, guarded or not.
4. Does not establish: anything of the checker's answer, or of a table's formation.
5. Unlocks: the term laws at an application's own table.
-/

set_option autoImplicit false

namespace Effect4.Program
open Effect4.Machine

/-! ## Chains through members and unfoldings

A chain runs from a type through a union member, and from a reference to a declared name through
its body, to a member that is no reference. Membership at a type is membership at the end of one
of its chains (`member_reaches`), and the head members are the chains' ends (`reaches_iff`).
The second fact is combinatorial: a chain that meets a name twice shortens to one that does not
(`ReachesAvoid.shorten`), which is the head members' cut. -/

/-- **A chain avoiding `seen`**: from a type, through union members and declared names not in
`seen`, to a member that is no reference. -/
inductive ReachesAvoid (decls : TyDecls) (seen : List String) : Ty → Ty → Prop
  /-- A union member that is no reference ends a chain. -/
  | here {t m : Ty} : m ∈ t.members → decls.unfold? m = none → ReachesAvoid decls seen t m
  /-- A union member that references a declared name not in `seen` continues into its body. -/
  | step {t m b x : Ty} {n : String} : m ∈ t.members → decls.unfold? m = some (n, b) →
      seen.contains n = false → ReachesAvoid decls seen b x → ReachesAvoid decls seen t x

/-- **A chain shortens past a name**: a chain from `u` that avoids `seen` avoids `n` too, or a
chain from `n`'s body does. Its later visits to `n` are cut at the last one. -/
theorem ReachesAvoid.shorten {decls : TyDecls} {seen : List String} {n : String} {b : Ty}
    (hb : decls.body? n = some b) (hn : seen.contains n = false) {u x : Ty}
    (h : ReachesAvoid decls seen u x) :
    ReachesAvoid decls (n :: seen) u x ∨ ReachesAvoid decls (n :: seen) b x := by
  induction h with
  | here hm hu => exact Or.inl (.here hm hu)
  | @step t m b' x n' hm hu hs _ ih =>
    by_cases he : n' = n
    · subst he
      have hb' := TyDecls.body?_of_unfold? hu
      rw [hb] at hb'
      cases hb'
      exact Or.inr (ih.elim id id)
    · rcases ih with ih | ih
      · refine Or.inl (.step hm hu ?_ ih)
        rw [List.contains_cons, hs, Bool.or_false]
        exact beq_false_of_ne he
      · exact Or.inr ih

/-- **A chain's end is a head member**: the head members from `seen` hold the end of every chain
that avoids `seen`. By recursion on the declared names not yet seen, as `Ty.headMembers`
recurses. -/
theorem ReachesAvoid.mem_headMembers {decls : TyDecls} :
    ∀ (k : Nat) (seen : List String), decls.unseen seen = k → ∀ {t x : Ty},
      ReachesAvoid decls seen t x → x ∈ Ty.headMembers decls seen t := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro seen hk t x h
    cases h with
    | here hm hu => exact Ty.mem_headMembers_iff.mpr ⟨_, hm, Or.inl ⟨hu, rfl⟩⟩
    | step hm hu hs rest =>
      have hb := TyDecls.body?_of_unfold? hu
      have hshort := (rest.shorten hb hs).elim id id
      have hlt := TyDecls.unseen_cons_lt hb hs
      exact Ty.mem_headMembers_iff.mpr ⟨_, hm, Or.inr ⟨_, _, hu, hs,
        ih _ (hk ▸ hlt) _ rfl hshort⟩⟩

/-- A chain that avoids more names avoids fewer. -/
theorem ReachesAvoid.weaken {decls : TyDecls} {seen seen' : List String} {t x : Ty}
    (h : ReachesAvoid decls seen' t x)
    (hsub : ∀ n, seen.contains n = true → seen'.contains n = true) :
    ReachesAvoid decls seen t x := by
  induction h with
  | here hm hu => exact .here hm hu
  | @step t m b x n hm hu hs _ ih =>
    refine .step hm hu ?_ ih
    cases hc : seen.contains n with
    | false => rfl
    | true =>
      rw [hsub n hc] at hs
      cases hs

/-- A head member from `seen` ends a chain that avoids `seen`. -/
theorem ReachesAvoid.of_mem_headMembers {decls : TyDecls} :
    ∀ (k : Nat) (seen : List String), decls.unseen seen = k → ∀ {t x : Ty},
      x ∈ Ty.headMembers decls seen t → ReachesAvoid decls seen t x := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro seen hk t x h
    obtain ⟨m, hm, ⟨hu, rfl⟩ | ⟨n, b, hu, hs, hx⟩⟩ := Ty.mem_headMembers_iff.mp h
    · exact .here hm hu
    · have hlt := TyDecls.unseen_cons_lt (TyDecls.body?_of_unfold? hu) hs
      have hr : ReachesAvoid decls (n :: seen) b x := ih _ (hk ▸ hlt) (n :: seen) rfl hx
      exact .step hm hu hs (hr.weaken fun n' hc => by rw [List.contains_cons, hc, Bool.or_true])

/-- **The head members are the chains' ends.** -/
theorem reaches_iff {decls : TyDecls} {t x : Ty} :
    x ∈ Ty.headMembers decls [] t ↔ ReachesAvoid decls [] t x :=
  ⟨ReachesAvoid.of_mem_headMembers _ [] rfl, ReachesAvoid.mem_headMembers _ [] rfl⟩

/-- A chain from a member of a union is a chain from the union. -/
theorem ReachesAvoid.of_members {decls : TyDecls} {seen : List String} {t u x : Ty}
    (hm : t.members ⊆ u.members) (h : ReachesAvoid decls seen t x) :
    ReachesAvoid decls seen u x := by
  cases h with
  | here hx hu => exact .here (hm hx) hu
  | step hx hu hs h => exact .step (hm hx) hu hs h

/-- A chain's end membership is membership at its start, under a table within the reading's. -/
theorem member_of_reaches {r : Reading} {decls : TyDecls} (hw : decls.Within r.types)
    {seen : List String} {t x : Ty} {v : Val} (h : ReachesAvoid decls seen t x)
    (hv : MemberAt r v x) : MemberAt r v t := by
  induction h with
  | here hm _ => exact (member_members _).mp ⟨_, hm, hv⟩
  | step hm hu _ _ ih => exact (member_members _).mp ⟨_, hm, .unfold (hw.unfold? hu) (ih hv)⟩

/-- **Membership at a type is membership at the end of one of its chains**, under a table within
the reading's, by induction on membership. -/
theorem member_reaches {r : Reading} {decls : TyDecls} (hw : decls.Within r.types) {t : Ty}
    {v : Val}
    (h : MemberAt r v t) : ∃ x, ReachesAvoid decls [] t x ∧ MemberAt r v x := by
  induction h with
  | left _ ih =>
    exact ih.imp fun _ h => ⟨h.1.of_members (List.subset_append_left _ _), h.2⟩
  | right _ ih =>
    exact ih.imp fun _ h => ⟨h.1.of_members (List.subset_append_right _ _), h.2⟩
  | @unfold v t name body hu hb ih =>
    have self : t ∈ t.members := by
      obtain ⟨_, _, rfl⟩ := TyDecls.ref_of_unfold? hu
      exact List.mem_cons_self
    cases hd : decls.unfold? t with
    | none => exact ⟨t, .here self hd, .unfold hu hb⟩
    | some nb =>
      cases (hw.unfold? hd).symm.trans hu
      exact ih.imp fun _ h => ⟨.step self hd rfl h.1, h.2⟩
  | @step v t ps hu ho hps hn _ =>
    have hm : t.isMember = true := by
      cases t with
      | never | union => cases ho
      | _ => rfl
    refine ⟨t, .here (Ty.members_atom hm ▸ List.mem_cons_self) ?_, .step hu ho hps hn⟩
    cases hd : decls.unfold? t with
    | none => rfl
    | some nb => cases (hw.unfold? hd).symm.trans hu

/-- **Membership reads the union members under a table within the reading's.** -/
@[semantics "store-typing" (requirement := R3)]
theorem member_iff_membersIn {r : Reading} (law : r.Lawful) {decls : TyDecls}
    (hw : decls.Within r.types) (t : Ty) (v : Val) :
    MemberAt r v t ↔ ∃ x ∈ Ty.membersIn decls t, MemberAt r v x := by
  rw [Ty.membersIn_eq, ← member_normalize law t v]
  exact ⟨fun h => (member_reaches hw h).imp fun _ h => ⟨reaches_iff.mpr h.1, h.2⟩,
    fun ⟨_, hx, hv⟩ => member_of_reaches hw (reaches_iff.mp hx) hv⟩

/-- **A lifted rule under a table within the reading's carries a property of its members.** -/
@[semantics "store-typing" (requirement := R3)]
theorem member_liftIn_transfer {α : Type} [UnionRule.Answer α] {r : Reading} (law : r.Lawful)
    {decls : TyDecls} (hw : decls.Within r.types) {P : Val → α → Prop}
    (left : ∀ {v : Val} (a b : α), P v a → P v (UnionRule.Answer.join a b))
    (right : ∀ {v : Val} (a b : α), P v b → P v (UnionRule.Answer.join a b))
    {rule : Ty → Option α} {t : Ty}
    (member : ∀ {m : Ty} {a : α} {v : Val}, m ∈ Ty.membersIn decls t → rule m = some a →
      MemberAt r v m → P v a)
    {a : α} {v : Val} (typed : UnionRule.liftIn decls rule t = some a) (fit : MemberAt r v t) :
    P v a := by
  rw [UnionRule.liftIn_eq] at typed
  obtain ⟨answers, hanswers, rfl⟩ := Option.map_eq_some_iff.mp typed
  obtain ⟨m, hm, hfit⟩ := (member_iff_membersIn law hw t v).mp fit
  obtain ⟨c, hc, hrule⟩ := Constructive.List.mapM_answer hanswers m hm
  exact UnionRule.joinAll_keeps (fun a b => left a b) (fun a b => right a b) hc
    (member hm hrule hfit)

/-- **The fold of a written field is sound for membership.** -/
@[semantics "store-typing" (requirement := R3)]
theorem member_fieldAdmitsIn {r : Reading} (law : r.Lawful) {decls : TyDecls}
    (hw : decls.Within r.types) {v : Val} {actual declared : Ty}
    (h : Record.fieldAdmitsIn decls actual declared = true) (fit : MemberAt r v actual) :
    MemberAt r v declared := by
  cases decls with
  | nil => exact fit.subN law h
  | cons d ds =>
    unfold Record.fieldAdmitsIn at h
    rcases Bool.or_eq_true_iff.mp h with hs | hf
    · exact fit.subN law hs
    · split at hf
      · rename_i name body hu
        exact (member_normalize law declared v).mp (.unfold (hw.unfold? hu) (fit.subN law hf))
      · cases hf

/-- **The list rule under a table within the reading's bounds a member.** -/
theorem member_listOfIn {r : Reading} (law : r.Lawful) {decls : TyDecls} (hw : decls.Within r.types)
    {t item : Ty} {v : Val} (typed : Checker.listOfIn decls t = some item) (fit : MemberAt r v t) :
    MemberAt r v (.list item) := by
  cases decls with
  | nil => exact fit.subN law (listOf_upper typed)
  | cons d ds =>
    simp only [Checker.listOfIn, UnionRule.extendAllIn] at typed
    cases hl : Member.list t with
    | some a =>
      rw [hl] at typed
      cases typed
      obtain rfl := Member.list_eliminator.shape hl
      exact fit
    | none =>
      rw [hl] at typed
      exact member_liftIn_transfer law hw (P := fun v a => MemberAt r v (.list a))
        (fun a b h => h.subN law ((Ty.subN_list_iff a _).mpr (Ty.subN_join_left a b)))
        (fun a b h => h.subN law ((Ty.subN_list_iff b _).mpr (Ty.subN_join_right a b)))
        (fun _ hrule hfit => by
          obtain rfl := Member.list_eliminator.shape hrule
          exact hfit) typed fit

/-- **The option rule under a table within the reading's bounds a member.** -/
theorem member_optionTyIn {r : Reading} (law : r.Lawful) {decls : TyDecls}
    (hw : decls.Within r.types)
    {t a : Ty} {v : Val} (typed : optionTyIn decls t = some a) (fit : MemberAt r v t) :
    MemberAt r v (.option a) :=
  member_liftIn_transfer law hw (P := fun v a => MemberAt r v (.option a))
    (fun a b h => h.subN law ((Ty.subN_option_iff a _).mpr (Ty.subN_join_left a b)))
    (fun a b h => h.subN law ((Ty.subN_option_iff b _).mpr (Ty.subN_join_right a b)))
    (fun _ hrule hfit => by
      obtain rfl := Member.option_eliminator.shape hrule
      exact hfit) typed fit

end Effect4.Program
