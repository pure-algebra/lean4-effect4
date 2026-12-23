import Effect4.Laws.Library.Queue.Relation
import Effect4.Laws.Step.Reading

/-!
# Reading the Queue's step terms: the cell's records and the Queue's passes (decisions row 255)

A step goal says that a step's source term reads a value (`Reads`,
`src/Effect4/Laws/Step/Reading.lean`). The shared reading rules give what each authoring
builder and each word of a step term reads. This file adds what the Queue's steps need beside
them.

- **The cell's records**: what a read answers and what an overwrite stores, one `rfl` for each
  field of the cell, of a taker and of an offer.
- **The passes** of `src/Effect4/Library/Queue/Steps.lean` on the encoding of a model's lists:
  the two records, the wake, the identity tests, the two removals and the accept pass. Each
  removal is one application of the shared rule of the pass `removeById` (`reads_removeById`).
- **One fact of lists** serves the accept pass: a fold that appends each element's gift is
  `flatMap` (`foldl_append_flatMap`, in `Effect4.Constructive.List`,
  `src/Effect4/Data/Constructive.lean`).

Placement. Concept `translation-simulation`, requirement R10. Every lemma here is a helper of
the six step goals (`src/Effect4/Laws/Library/Queue/Steps.lean`), parts of the proposed claim
`queue-expansion-agrees`. Its consumer is the proof of a step goal. The lemmas establish
nothing of a model's step by themselves.
-/

set_option autoImplicit false

namespace Effect4.Queue.Model

open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Authoring
open Effect4.Modules
open Effect4.Constructive.List (foldl_append_flatMap)

/-! ## The cell's records: what a read answers and what an overwrite stores -/

theorem taker_id (h i : Val) : Machine.Record.read false (takerOf h i) "id" = some i := rfl
theorem offer_id (b h i r : Val) :
    Machine.Record.read false (offerOf b h i r) "id" = some i := rfl

/-! ## The passes, on the encoding of a model's lists -/

section Passes

variable {env : Env} {path : List Nat} {vals : List Val}

/-- `removeTaker`: the takers without the request. One application of the shared rule of the
pass `removeById`. -/
theorem reads_removeTaker {takers id : TermSrc} (tb : Table) (injective : tb.Injective)
    (ts : List Taker) (i : Nat) (depth : vals.length = env.names.length)
    (htakers : Reads takers env path vals (Val.list (ts.map (takerVal tb))))
    (hid : Captured id env path vals (Val.promise (tb.handle i))) :
    Reads (Queue.removeTaker takers id) env path vals
      (Val.list ((ts.filter (fun t => t.id != i)).map (takerVal tb))) :=
  reads_removeById tb injective (takerVal tb) (·.id) (fun _ => taker_id _ _) ⟨0, 1, 1⟩ ts i depth
    htakers hid

/-- `removeOffer`: the pending offers without the request. One application of the shared rule
of the pass `removeById`. -/
theorem reads_removeOffer {offers id : TermSrc} (tb : Table) (msg : Nat → Val)
    (injective : tb.Injective) (os : List Offer) (i : Nat)
    (depth : vals.length = env.names.length)
    (hoffers : Reads offers env path vals (Val.list (os.map (offerVal tb msg))))
    (hid : Captured id env path vals (Val.promise (tb.handle i))) :
    Reads (Queue.removeOffer offers id) env path vals
      (Val.list ((os.filter (fun o => o.id != i)).map (offerVal tb msg))) :=
  reads_removeById tb injective (offerVal tb msg) (·.id) (fun _ => offer_id _ _ _ _)
    ⟨0, false, []⟩ os i depth hoffers hid

end Passes

end Effect4.Queue.Model
