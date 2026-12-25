import Effect4.Laws.Program.Typed.Membership
import Effect4.Laws.Program.MemberTables
import Effect4.Laws.Auto.Obligations

/-!
# Membership at a declared name: the head members, and term progress under the table

`Fits` reads the world's declaration table (the audit's D3, `Typed/Membership.lean`): a
reference to a declared name reads its body at the least fixed point (`fits_unfold`), and the
laws of `Fits` hold at every table (`fits_live`, `fits_sub`, `fits_normalize`, `fits_mono`,
`fits_memberIn`). This module holds what the term typer under a table reads.

Placement of the claims (`AGENTS.md`, five points):

1. Concept `store-typing` (concept 1 of `docs/core/semantics.md`), the property that membership
   in a world reads the application's declared names by their bodies and keeps the laws the term
   typer's readers need.
2. Questions: the claim `fits-declared`, its readers' step `fits_iff_membersIn` (R3); its term
   step is `evalTerm_progress` at a table within the world's (R9, `Typed/Denotation/Terms.lean`).
3. Reach: every table, world, value and type; native atoms for terms.
4. Does not establish: anything of a host row (F1, R6).
5. Unlocks: the term laws at the source's table, so the typed state at every table.
-/

set_option autoImplicit false

namespace Effect4.Program.Typed
open Effect4.Machine Effect4.Program.Sched

/-- **Membership reads the union members under a table within the world's**, at every such table,
guarded or not. -/
@[semantics "store-typing" (requirement := R3)]
theorem fits_iff_membersIn {w : World} {decls : TyDecls} (hw : decls.Within w.types) (t : Ty)
    (v : Val) : Fits w v t ↔ ∃ x ∈ Ty.membersIn decls t, Fits w v x :=
  member_iff_membersIn w.lawful hw t v

/-- **The option rule under a table within the world's bounds a member.** -/
theorem fits_optionTyIn {w : World} {decls : TyDecls} (hw : decls.Within w.types) {t a : Ty}
    {v : Val} (typed : optionTyIn decls t = some a) (fit : Fits w v t) : Fits w v (.option a) :=
  member_optionTyIn w.lawful hw typed fit

/-! ## A declared name adds members

The shape check reads no table, and a table's only arm reads a reference, which the shape check
refuses. So a member at the empty table is a member at every table (`MemberIn.of_nil`), and
`never` has a member at no table (`not_memberIn_never`). -/

/-- **A member at the empty table is a member at every table.** A step at the empty table is at
no reference: the shape check refuses a reference, so a reference's questions are refused. -/
theorem _root_.Effect4.Program.MemberIn.of_nil
    {decls : TyDecls} {allocated : List String} {v : Val} {t : Ty}
    (h : MemberIn [] allocated v t) : MemberIn decls allocated v t :=
  h.map (TyDecls.within_nil _) (fun _ _ h => h) fun _ _ _ => trivial

/-- The shape check implies membership under every table (`MemberIn.of_nil`). -/
theorem _root_.Effect4.Program.Val.memberIn_of_hasTy
    {decls : TyDecls} {allocated : List String} {v : Val} {t : Ty}
    (h : Val.hasTy v t allocated = true) : Val.memberIn decls v t allocated = true :=
  Val.memberIn_iff.mpr (MemberIn.of_nil (memberIn_nil.mpr h))

/-- **`never` has a member at no table.** -/
theorem _root_.Effect4.Program.not_memberIn_never
    {decls : TyDecls} {allocated : List String} {v : Val} :
    ¬ MemberIn decls allocated v .never := member_never

/-- The decider refuses every value at `never`, at every table. -/
theorem _root_.Effect4.Program.Val.memberIn_never
    {decls : TyDecls} {allocated : List String} {v : Val} :
    Val.memberIn decls v .never allocated = false := by
  cases h : Val.memberIn decls v .never allocated
  · rfl
  · exact absurd (Val.memberIn_iff.mp h) not_memberIn_never

end Effect4.Program.Typed
