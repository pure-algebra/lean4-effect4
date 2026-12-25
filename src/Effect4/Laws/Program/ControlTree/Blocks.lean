import Effect4.Laws.Program.ControlTree.Equal
import Effect4.Laws.Program.BlockMeaning
import Effect4.Laws.Program.CallChain

/-!
# The block meaning is a reading of the block's own tree

`denoteBlockB` takes the definitions of a block as programs. `flatProgram` reads them off the
control tree of the block. The two agree on the block fragment (`flatProgram_treeOf`), so blocks
with one control tree have one block meaning (`SameTree.wholeBlock`), and `Run.h9_blocks` connects
the block meaning to a completed run. On the row fragment with loops, programs with one control
tree are equivalent under every host (`SameTree.effEquiv`).

Placement (`AGENTS.md`, five points), shared by the theorems below:

1. Concept `translation-simulation`: two readings of one program agree on a named fragment.
2. Questions: the claim `control-tree-blocks`, requirement R6, whose pointer is
   `flatProgram_treeOf`; and `SameTree.effEquiv`, a step of the claim `call-chain-equivalence`.
3. Reach: every row table, budget, context, mask flag and environment, on `BlockRows`;
   `LoopedDataRows` for `effEquiv`.
4. Does not establish: any meaning for a scope, a layer, a generator or a second fiber.
   Those are cuts here. It says nothing of a machine by itself.
5. Unlocks: `SameTree.completed_blocks` (`src/Effect4/Laws/Api/ControlTreeRuns.lean`), and
   rewriting of programs under `EffEquiv`.
-/

set_option autoImplicit false

namespace Effect4.Program.Control

open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Denote Effect4.Program.Sched

variable {table : RowTable}

/-- **The control tree of a definition block, read at one fiber, is its block meaning**, at every
budget, context, mask flag and environment. `Run.h9_blocks` connects that meaning to a completed
run. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem flatProgram_treeOf {e : NativeEff} (h : BlockRows table e = true) (k : Nat) (here : Ambient)
    (env : List Val) :
    flatProgram k (treeOf table e env) here = denoteBlockB table (bodiesOf e) k [] e here env := by
  cases e with
  | defs ds bodies main layers =>
    refine congrArg (fun defined => flatBlock defined k [] (treeOf table _ env) here) ?_
    funext i v
    change nthTree (treesOf table bodies) i [v] = _
    rw [treesOf_eq_map]
    rfl
  | _ => exact absurd h Bool.false_ne_true

/-- Two definition blocks with one control tree have one block meaning, at every budget, context,
mask flag and environment. Consumer: `SameTree.completed_blocks`. -/
theorem SameTree.wholeBlock {a b : NativeEff} (h : SameTree table a b)
    (ha : BlockRows table a = true) (hb : BlockRows table b = true) (k : Nat) (here : Ambient)
    (env : List Val) :
    denoteBlockB table (bodiesOf a) k [] a here env =
      denoteBlockB table (bodiesOf b) k [] b here env := by
  rw [← flatProgram_treeOf ha, ← flatProgram_treeOf hb, show treeOf table a = treeOf table b from h]

/-- **Programs with one control tree are equivalent** under every host, at each environment
(`EffEquiv`), on the row fragment with loops. With `SameTree.replaceAt` it rewrites a part of a
program and keeps every outcome that a host can observe. The converse fails: `EffEquiv` relates
a loop that never turns and its result. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem SameTree.effEquiv {a b : NativeEff} (h : SameTree table a b)
    (ha : LoopedDataRows table a = true) (hb : LoopedDataRows table b = true) :
    EffEquiv table a b := by
  refine ⟨ha, hb, fun env => Chain.Equiv.of_eq (Chain.ext fun k => ?_)⟩
  change denoteRowsB table k a env = denoteRowsB table k b env
  rw [← denoteBlockB_loopedDataRows table [] k [] a Ambient.root env ha,
    ← denoteBlockB_loopedDataRows table [] k [] b Ambient.root env hb]
  exact congrArg (fun tree => flatBlock _ k [] (tree env) Ambient.root) h

end Effect4.Program.Control
