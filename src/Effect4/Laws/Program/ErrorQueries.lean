import Effect4.Machine.Term
import Effect4.Program.Typed
import Effect4.Laws.Program.Admits

/-!
# The first error of a cause has the cause's error type (DI-09)

The statement concerns the native cause image and its allocation-aware shape check. It does not
establish the TypeScript adapter contract. Selection uses `Reason.error?` first, then the closed
partial error image; no later error can replace a selected boom.

The laws of the query atoms are in `src/Effect4/Laws/Program/MemberAtoms.lean`
(`queryError_answers`, `queryTag_answers`), at every lawful membership reading.
-/

set_option autoImplicit false

namespace Effect4.Program
open Effect4 Effect4.Machine

/-- Successful extraction belongs to the declared error type at the same allocation. -/
theorem firstErrorValue?_typed (cause : CauseV) (error : Ty) (allocated : List String)
    (value : Val)
    (hadmits : causeAdmits (fun v _ => Val.hasTy v error allocated) error cause = true)
    (hextract : firstErrorValue? cause = some value) :
    Val.hasTy value error allocated = true := by
  obtain ⟨selected, hselected, hvalue⟩ := Option.bind_eq_some_iff.mp hextract
  obtain ⟨reason, hmem, hreason⟩ := List.exists_of_findSome?_eq_some hselected
  have hfit := List.all_eq_true.mp hadmits reason hmem
  cases reason with
  | fail actual annotations =>
    simp only [Reason.error?, Option.some.injEq] at hreason
    cases hreason
    simpa only [reasonAdmits, hvalue] using hfit
  | die defect annotations => cases hreason
  | interrupt fiber annotations => cases hreason

end Effect4.Program
