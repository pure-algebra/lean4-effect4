import Effect4.Program.FoldOf
import Effect4.Laws.Program.DenoteRowsB

/-!
# The budgeted call tree over host rows as a fold

`denoteRowsB` (`Laws/Program/DenoteRowsB.lean`, host meaning on loops) as an `EffAlgebra` with
its connector to the fold (`denoteRowsB.eq_cata`), beside `denoteRows`'s
(`Laws/Program/Folds/DenoteRows.lean`). Concept `initial-algebras-folds`: every traversal is a fold
or generated from the signature, and this one was written by hand. The traversal census reads the
connector: a hand traversal with its fold beside it is no exemption
(`docs/core/traversal-census.md`). It holds at every table, budget, program and environment, as an
equation of call trees. It adds no machine, typing or host claim.
-/

namespace Effect4.Program
fold_of Effect4.Program.Denote.denoteRowsB (family := Effect4.Program.Eff)
end Effect4.Program
