import Effect4.Laws.Program.ControlTree.Equal
import Effect4.Laws.Program.BlockMeaning
import Effect4.Laws.Program.CallChain

/-!
# The block meaning is a reading of the program's own tree

`denoteBlockB` takes the definitions of a block as programs. `flatProgram` reads them off the
control tree of the program. The two agree on `BlockRows` (`flatProgram_treeOf`): a definition block
at the root, or a plain program. So programs with one control tree have one block meaning
(`SameTree.wholeBlock`), and `Run.h9_blocks` connects the block meaning to a completed run.
On the row fragment with loops, programs with one control tree are equivalent under every host
(`SameTree.effEquiv`).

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

/-! ## A plain program has no definition at its head -/

/-- The tree gives no definition: no block stands at its head. -/
def Blockless (tree : ControlTree table) : Prop :=
  headDefinitions tree = fun _ _ => .done badShapeExit

theorem Blockless.bind {t : ControlTree table} (h : Blockless t) {f : ExitV → ControlTree table}
    (hf : ∀ ex, Blockless (f ex)) : Blockless (t.bind f) := by
  cases t with
  | done ex => exact hf ex
  | call o g => rfl
  | ctl c b g => cases c with
    | block _ _ _ => exact h
    | _ => rfl

theorem Blockless.guarded (kind : GuardKind) (t : ControlTree table)
    {f : ExitV → ControlTree table} (hf : ∀ ex, Blockless (f ex)) :
    Blockless (guarded kind t f) := by
  cases t with
  | done ex => exact hf ex
  | _ => rfl

theorem Blockless.withValue (o : Option Val) {f : Val → ControlTree table}
    (hf : ∀ v, Blockless (f v)) : Blockless (withValue o f) := by
  cases o with
  | none => rfl
  | some v => exact hf v

/-- A body of the block fragment holds no definition block. Consumer: `flatProgram_treeOf`. -/
theorem blockless_treeOf : ∀ e : NativeEff, BodyRows table e = true → ∀ env,
    Blockless (treeOf table e env)
  | .succeed _, _, _ | .fail _, _, _ => .withValue _ fun _ => rfl
  | .failCause _, _, _ | .sync _, _, _ | .onExit _ _, _, _ | .uninterruptible _, _, _
  | .interruptible _, _, _ | .service _, _, _ => rfl
  | .suspend b, h, env => blockless_treeOf b h env
  | .perform op r, _, env => by
    unfold treeOf
    simp only [cata_eff, treeAlg, withValue]
    repeat' split
    all_goals rfl
  | .bind a b, h, env =>
    have h' := Bool.and_eq_true_iff.mp h
    (blockless_treeOf a h'.1 env).bind fun
      | .success _ => blockless_treeOf b h'.2 _
      | .failure _ => rfl
  | .catchCause _ b, h, _ => .guarded _ _ fun
      | .success _ => rfl
      | .failure _ => blockless_treeOf b (Bool.and_eq_true_iff.mp h).2 _
  | .matchCause a b c, h, _ => .guarded _ _ fun
      | .success _ =>
        blockless_treeOf b (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2 _
      | .failure _ => blockless_treeOf c (Bool.and_eq_true_iff.mp h).2 _
  | .exit _, _, _ => .guarded _ _ fun _ => rfl
  | .catchIf t _ b, h, env => .guarded _ _ fun
      | .success _ => rfl
      | .failure c => by
        change Blockless (match caughtErrorValue? env t c with
          | some v => treeOf table b (env ++ [v]) | none => .done (.failure c))
        cases caughtErrorValue? env t c with
        | none => rfl
        | some v => exact blockless_treeOf b (Bool.and_eq_true_iff.mp h).2 _
  | .select t d a b, h, env => by
    have h' := Bool.and_eq_true_iff.mp h
    change Blockless (match (evalTerm env t).bind d.decide with
      | some (true, bound) => treeOf table a (env ++ bound.toList)
      | some (false, bound) => treeOf table b (env ++ bound.toList)
      | none => .done badShapeExit)
    rcases (evalTerm env t).bind d.decide with _ | ⟨_ | _, _⟩
    · rfl
    · exact blockless_treeOf b h'.2 _
    · exact blockless_treeOf a h'.1 _
  | .restore t b, h, env => by
    change Blockless (match (evalTerm env t).bind Val.savedMask? with
      | some true => node (.mask true) fun _ => treeOf table b env
      | some false => treeOf table b env
      | none => .done badShapeExit)
    rcases (evalTerm env t).bind Val.savedMask? with _ | _ | _
    · rfl
    · exact blockless_treeOf b h env
    · rfl
  | .withFiber a, h, _ => by
    cases a with
    | context _ => rfl
    | getInterruptible => rfl
    | _ => cases h
  | .provideService _ _ _, _, _ | .iterate _ _ _ _ _ _, _, _ | .invoke _ _ _, _, _ =>
    .withValue _ fun _ => rfl
  | .provideContext t b, _, env => by
    change Blockless (match (evalTerm env t).bind Val.context? with
      | some c => node (.provide (.provide c.services)) fun _ => treeOf table b env
      | none => .done badShapeExit)
    cases (evalTerm env t).bind Val.context? <;> rfl
  | .gen _, h, _ | .yieldNow _, h, _ | .awaitFiber _ _, h, _ | .scoped _, h, _
  | .acquireRelease _ _, h, _ | .provideLayer _ _ _, h, _ | .defs _ _ _ _, h, _ =>
    absurd h Bool.false_ne_true

/-- **The control tree of a program of `BlockRows`, read at one fiber, is its block meaning**, at
every budget, context, mask flag and environment. `Run.h9_blocks` connects that meaning to a
completed run. -/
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
  | _ => exact congrArg (fun defined => flatBlock defined k [] _ here) (blockless_treeOf _ h env)

/-- Two programs of `BlockRows` with one control tree have one block meaning, at every budget,
context, mask flag and environment. Consumer: `SameTree.completed_blocks`. -/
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
