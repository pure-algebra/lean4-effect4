import Effect4.Laws.Program.LedgerRun
import Effect4.Laws.Program.FinalizerRun

/-!
# Laws.Program.LedgerFinalizer — finalizer custody as a stack ledger

The connector of `Laws/Machine/Ledger.lean`'s first instance. The finalizer credits of
`Machine.FinalizerCredits` are a stack ledger (`finalizer`): a pushed `onExit` frame of a chosen name
produces one credit, a run of its finalizer consumes one (a frame's `ranFinalizer` event or a reified
program's start), and a saved stack holds one credit per chosen `onExit` frame. This module shows
that the ledger supplies what the run law asks (`kept`), from `FinalizerTransfer.ledger_kept`.

Placement (AGENTS.md, Trust): concept `scope-lifetime-finalization`, R11. Reach: every native
program, row table and choice of names. It establishes no source-use uniqueness, log provenance
or progress.
-/

set_option autoImplicit false

namespace Effect4.Program.LedgerFinalizer

open Effect4 Effect4.Machine Effect4.Program Effect4.Machine.StackLedger Effect4.Machine.FinalizerCredits
open Effect4.Machine.ForkLedger.Invariant Effect4.Program.Guard

/-- **The finalizer ledger** of the chosen names. -/
def finalizer (choose : EffName → Bool) : NLedger := FinalizerCredits.ledger choose

/-- **The finalizer ledger supplies the run law's premises.** -/
theorem kept (choose : EffName → Bool) (p : NativeEff) (table : RowTable) :
    (finalizer choose).Kept p table :=
  FinalizerTransfer.ledger_kept choose p table

end Effect4.Program.LedgerFinalizer
