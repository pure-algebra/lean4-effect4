import Effect4.Laws.Program.CompileInduction
import Effect4.Laws.Program.SourceScope

/-!
# Compiled operation source ownership

Concept: store-typing R4, serving `HeapSites.heap_sites_keep`.
Every direct compiler operation retains its source request and exact lexical level.
The statement permits every source constructor and compile budget.
It does not establish ownership after callback invocation or machine history closure.
-/

set_option autoImplicit false
namespace Effect4.Program.SourceScope
open Effect4 Effect4.Machine Effect4.Program

/-- The source request that produces a native operation. Consumer: `origin_keeps`. -/
def OpOrigin (root : NativeEff) (op : SyncOp) : Prop :=
  ∃ (p : Point) (row : NativeOp) (request : Term) (value : Val),
    Node.at_ (.eff root) p.path = some (.eff (.perform row request)) ∧ At root p ∧
      evalTerm p.env request = some value ∧ row.syncOpOf p.env value = some op

end Effect4.Program.SourceScope
