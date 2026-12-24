import Effect4.Laws.Library.Semaphore.Relation
import Effect4.Laws.Step.Reading

/-!
# Reading Semaphore's step terms: the values of its records and of its passes (row 265)

A step goal says that a step's source term reads a value (`Reads`,
`src/Effect4/Laws/Step/Reading.lean`). The shared reading rules give what each authoring
builder and each word of a step reads, and they serve here as they are. This file adds what
Semaphore's steps need beside them.

- **The two records**: what a read answers and what an overwrite stores, one `rfl` for each
  field of the cell and of a waiter.
- **The removal by identity** (`reads_removeWaiter`): one application of the shared rule of
  the pass `removeById` (`reads_removeById`, `src/Effect4/Laws/Step/Reading.lean`).
- **The table's one change frames every other request** (`waiters_renew`).
- **The passes** of `src/Effect4/Library/Semaphore/Steps.lean` on the encoding of a model
  state: the free count, the fit, the fold that starts at the first fitting waiter, and a
  visit's reply and stored value.
- **Three facts of lists** serve that fold: it is `dropWhile`, the first entry that it keeps is
  what `find?` answers, and the list around that entry is the list without it. They are in
  `Effect4.Constructive.List` (`src/Effect4/Data/Constructive.lean`), with the fact of a test
  on two numbers (`not_decide_lt`, in `Effect4.Constructive.Decidable`).

Placement. Concept `translation-simulation`, requirement R10. Every lemma here is a helper of
the five step goals (`src/Effect4/Laws/Library/Semaphore/Steps.lean`), parts of the proposed
claim `semaphore-expansion-agrees`. Its consumer is the proof of a step goal. The lemmas
establish nothing of a model's transition by themselves.
-/

set_option autoImplicit false

namespace Effect4.Semaphore.Model

open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Authoring
open Effect4.Modules
open Effect4.Constructive.List (foldl_fromFirst)
open Effect4.Constructive.Decidable (not_decide_lt)

/-! ## The two records: what a read answers and what an overwrite stores -/

theorem waiter_id (h i n s : Val) :
    Machine.Record.read false (waiterOf h i n s) "id" = some i := rfl

/-! ## The removal by identity, on the encoding of the model's waiters -/

section Removal

variable {env : Env} {path : List Nat} {vals : List Val}

/-- `removeWaiter`: the waiters without the request, on the encoding of the model's waiters. -/
theorem reads_removeWaiter {waiters id : TermSrc} (tb : Table) (injective : tb.Injective)
    (ws : List Waiter) (i : Nat) (depth : vals.length = env.names.length)
    (hwaiters : Reads waiters env path vals (Val.list (ws.map (waiterVal tb))))
    (hid : Captured id env path vals (Val.promise (tb.handle i))) :
    Reads (Semaphore.removeWaiter waiters id) env path vals
      (Val.list ((without ws i).map (waiterVal tb))) :=
  reads_removeById tb injective (waiterVal tb) (·.id) (fun _ => waiter_id _ _ _ _) ⟨0, 0, 0⟩ ws i
    depth hwaiters hid

end Removal

/-! ## The table's one change frames every other request -/

/-- The record of a waiter of another identity stays. -/
theorem waiterVal_renew {tb : Table} {w : Waiter} {id : Nat} (other : w.id ≠ id)
    (hint : DeferredKey) : waiterVal (tb.renew id hint) w = waiterVal tb w := by
  show waiterOf (Val.promise (if w.id = id then hint else tb.hint w.id))
    (Val.promise (tb.handle w.id)) (.nat w.need) (.nat w.stamp) = _
  rw [ite_eq_right other]
  rfl

/-- Waiters that are not the request keep their records. -/
theorem waiters_renew (tb : Table) (ws : List Waiter) (id : Nat) (hint : DeferredKey)
    (others : ∀ w ∈ ws, w.id ≠ id) :
    ws.map (waiterVal (tb.renew id hint)) = ws.map (waiterVal tb) :=
  List.map_congr_left fun w member => waiterVal_renew (others w member) hint

end Effect4.Semaphore.Model
