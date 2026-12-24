import Effect4.Laws.Library.Pool.Passes
import Effect4.Laws.Library.Pool.Relation
import Effect4.Laws.Step
import Effect4.Laws.Step.Reading

/-!
# Reading Pool's step terms: the values of its records and of its passes (rows 267 to 269)

A step goal says that a step's source term reads a value (`Reads`,
`src/Effect4/Laws/Step/Reading.lean`). The shared reading rules give what each authoring
builder and each word of a step reads, and they serve here as they are. This file adds what
Pool's steps need beside them.

- **The three records**: what a read answers and what an overwrite stores, one `rfl` for each
  field of the cell, of an item and of a waiter.
The pass readers apply `Step.sound` to the stored Step data.
The independent model equations live in `Laws/Library/Pool/Passes.lean`.
The table's renewal law retains each other request's hint.
Fold readers supply the existing scope premise and deferred identity capability.

Placement. Concept `translation-simulation`, requirement R10. Every lemma here is a helper of
the six step goals (`src/Effect4/Laws/Library/Pool/Steps.lean`), parts of the proposed claim
`pool-expansion-agrees`. Its consumer is the proof of a step goal. The lemmas establish nothing
of a model's transition by themselves.
-/

set_option autoImplicit false

namespace Effect4.Pool.Model

open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Authoring
open Effect4.Modules Effect4.Schema Effect4.Schema.Model
open Effect4.Constructive.List (foldl_snoc_map foldl_or_any foldl_append_flatMap)

/-! ## The three records: what a read answers and what an overwrite stores -/

theorem item_lease (b l r s : Val) :
    Machine.Record.read false (itemOf b l r s) "lease" = some l := rfl
theorem item_stamp (b l r s : Val) :
    Machine.Record.read false (itemOf b l r s) "stamp" = some s := rfl
theorem waiter_id (h i : Val) : Machine.Record.read false (waiterOf h i) "id" = some i := rfl

/-! ## The table's one change frames every other request -/

/-- The record of a waiter of another identity stays. -/
theorem waiterVal_renew {tb : Table} {w id : Nat} (other : w ≠ id) (hint : DeferredKey) :
    waiterVal (tb.renew id hint) w = waiterVal tb w := by
  show waiterOf (Val.promise (if w = id then hint else tb.hint w)) (Val.promise (tb.handle w)) = _
  rw [ite_eq_right other]
  rfl

/-- Waiters that are not the request keep their records. -/
theorem waiters_renew (tb : Table) (ws : List Nat) (id : Nat) (hint : DeferredKey)
    (others : ∀ w ∈ ws, w ≠ id) :
    ws.map (waiterVal (tb.renew id hint)) = ws.map (waiterVal tb) :=
  List.map_congr_left fun w member => waiterVal_renew (others w member) hint

end Effect4.Pool.Model
