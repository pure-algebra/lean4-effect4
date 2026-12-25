import Effect4.Program.TyHead
import Effect4.Laws.Program.TyDecls
import Effect4.Laws.Program.UnionRule

/-!
# The checker's readers under a table, at the empty table

The readers are `Program/TyHead.lean`'s; the plan is
`git:9455bff50:docs/research/2026-10-16-usability-scope/wiring-plan.md`.

- **Conservativity** (`wiring_readers_conservative`): at the empty table each reader is its
  table-free original, by definition.
- **A head member is no declared reference** (`Ty.membersIn_head`).

The laws of membership through the head members are in `Laws/Program/MemberTables.lean`, at every
lawful reading: `member_iff_membersIn`, `member_liftIn_transfer` and `member_fieldAdmitsIn`. The tag
dispatch is `Typed.fits_tagArmsIn` (`Typed/Denotation.lean`).

Placement (`AGENTS.md`, five points), shared by every theorem below:

1. Concept `subtyping-algebra` (the union rule's laws), of `docs/core/semantics.md`. Property: the
   empty table changes no reader.
2. Question: the registry claim `wiring-readers-conservative` (`wiring_readers_conservative`,
   compatibility).
3. Reach: the readers' answers at the empty table. Decisions rows 124, 158, 400 to 402 bound it.
4. Does not establish: anything of the machine. The order `Ty.sub` is unchanged and nominal.
5. Unlocks: the checker under a table (the plan's W3); R3's open part on recursive types.
-/

set_option autoImplicit false

namespace Effect4.Program
open Effect4 Effect4.Machine

/-! ## The head members -/

/-- **At the empty table the head members are the union members.** -/
theorem Ty.headMembers_nil (seen : List String) (t : Ty) : Ty.headMembers [] seen t = t.members := by
  rw [Ty.headMembers.eq_1]
  generalize t.members = ms
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.flatMap_cons, ih]
    split
    · rename_i name body hu
      rw [TyDecls.unfold?_nil] at hu
      cases hu
    · rfl

/-- The union members under a table are the head members of the normal form, at every table. -/
theorem Ty.membersIn_eq (decls : TyDecls) (t : Ty) :
    Ty.membersIn decls t = Ty.headMembers decls [] t.normalize := by
  cases decls with
  | nil => exact (Ty.headMembers_nil [] t.normalize).symm
  | cons _ _ => rfl

/-- **Every union member under a table is a union member and no declared reference.** A member
rule that refuses a reference therefore never refuses a member under a table for being one. -/
theorem Ty.membersIn_head {decls : TyDecls} {t x : Ty} (h : x ∈ Ty.membersIn decls t) :
    decls.unfold? x = none ∧ x.isMember = true := by
  rw [Ty.membersIn_eq] at h
  exact Ty.headMembers_head [] t.normalize h

/-! ## The readers at the empty table -/

/-- **Conservativity** (the claim `wiring-readers-conservative`): at the empty table the union
members, the lifted rules, the field read, the update, the tag dispatch and the fold are their
table-free originals, by definition. -/
@[semantics "subtyping-algebra" (requirement := R3)]
theorem wiring_readers_conservative :
    (∀ t : Ty, Ty.membersIn [] t = t.normalize.members) ∧
    (∀ (rule : Ty → Option Ty) (t : Ty), UnionRule.liftIn [] rule t = UnionRule.lift rule t) ∧
    (∀ (rule : Ty → Option Ty) (t : Ty),
      UnionRule.extendAllIn [] rule t = UnionRule.extendAll rule t) ∧
    (∀ (o : Bool) (t : Ty) (n : String), Record.fieldTypeIn [] o t n = Record.fieldType o t n) ∧
    (∀ (t : Ty) (n : String) (u : Ty), Record.setTypeIn [] t n u = Record.setType t n u) ∧
    (∀ (tag : String) (t : Ty), Record.tagArmsIn [] tag t = Record.tagArms tag t) ∧
    (∀ (fields : Record.Fields) (args : List (String × Ty)),
      Record.argumentsFitIn [] fields args = Record.argumentsFit fields args) ∧
    (∀ (fields : Record.Fields) (names : List String) (tys : List Ty),
      Record.checkIn [] fields names tys = Record.check fields names tys) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- At a declared type that is no declared reference, the fold is the order alone, at every
table. -/
theorem Record.fieldAdmitsIn_of_unfold?_none {decls : TyDecls} {actual declared : Ty}
    (h : decls.unfold? declared.normalize = none) :
    Record.fieldAdmitsIn decls actual declared = Ty.sub actual.normalize declared.normalize := by
  cases decls with
  | nil => rfl
  | cons d ds =>
    show (Ty.sub actual.normalize declared.normalize || _) = _
    simp only [h, Bool.or_false]

end Effect4.Program
