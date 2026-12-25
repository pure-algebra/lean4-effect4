import Effect4.Laws.Program.ControlTree
import Effect4.Program.Refs
import Effect4.Laws.Auto.Semantics

/-!
# Equality of control trees is a congruence

`SameTree table a b` says that two programs have one control tree at every environment. The
meaning is a fold, so a program with a part exchanged for a part of the same tree has the same
tree: `SameTree.replaceAt`, at any address that does not pass through a layer or a generator
statement. A definition block holds the trees of its bodies, so an exchange inside a definition
body is covered, and two blocks with different bodies differ.

`SameTree` separates two loops with different headers, and a library form from an expansion that
has other nodes. `EffEquiv` (`src/Effect4/Laws/Program/CallChain.lean`) is the relation on
observations, and `SameTree.effEquiv` (`src/Effect4/Laws/Program/ControlTree/Blocks.lean`) goes
from this one to that one, on the row fragment with loops.

Placement (`AGENTS.md`, five points), shared by the theorems below:

1. Concept `initial-algebras-folds`: equal folds of the parts give an equal fold of the whole.
2. Question: the claim `control-tree-congruence`, requirement R10, whose pointer is
   `SameTree.replaceAt`. `SameNode.setChild` is its step.
3. Reach: every row table, program and address whose parents are programs, program lists or fiber
   actions (`Node.InPrograms`).
4. Does not establish: equality under a layer or a generator statement, equality of types, or an
   equality of runs. Two programs with one control tree can run to different values. The controls are
   in `Test/Program/ControlTreeContract.lean`:
   * a yield follows from the count of the operations, and another fiber or the host's clock can act
     at a yield (`one_tree_two_yields`, `one_tree_two_clocks`);
   * a layer reference is an absolute path into the program's text, and a tree holds neither the text
     nor the identity of a layer. So an exchange can change what a reference names
     (`one_tree_two_layers`, `one_tree_dead_layer`), and one build of a layer can become two
     (`one_tree_two_builds`);
   * the machine reads definitions at the root of a program only, so a suspension around a root block
     leaves the programs that type (`SameTree.suspend_remove` at a block).
   On the block fragment, completed runs that a host alone drives do agree: `SameTree.completed_blocks`
   (`src/Effect4/Laws/Api/ControlTreeRuns.lean`).
5. Unlocks: rewriting inside a program, and the module laws of R10.
-/

set_option autoImplicit false

namespace Effect4.Program

/-- Every node above the address is a program, a program list or a fiber action. A control tree
holds a layer and a generator statement as they are written. -/
def Node.InPrograms {Op : Type} : Node Op → List Nat → Bool
  | _, [] => true
  | n, i :: rest =>
    (match n with
      | .eff _ | .effs _ | .action _ => true
      | _ => false) &&
    match n.child i with
    | some c => c.InPrograms rest
    | none => true

namespace Control

open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Denote Effect4.Program.Sched

variable {table : RowTable}

/-- **One control tree at every environment.** -/
def SameTree (table : RowTable) (a b : NativeEff) : Prop := treeOf table a = treeOf table b

/-- One meaning for two nodes: control trees at the program sorts, and equal terms elsewhere. -/
def SameNode (table : RowTable) : Node NativeOp → Node NativeOp → Prop
  | .eff a, .eff b => SameTree table a b
  | .effs xs, .effs ys => treesOf table xs = treesOf table ys
  | .action a, .action b => (cata_action (treeAlg table) a).2 = (cata_action (treeAlg table) b).2
  | a, b => a = b

/-- Any syntax: no arm's meaning reads the syntax of a program part. -/
private abbrev any : NativeEff := .succeed (.lit .unit)

/-- One part of an arm. -/
private theorem part {A B : Type} (arm : A → B) {x y : A} (h : x = y) : arm x = arm y := congrArg arm h

/-- **Exchanging one child for a child of the same meaning keeps the meaning.** One line for each
child of a program, a program list or a fiber action. -/
theorem SameNode.setChild {n c c' r r' : Node NativeOp} {i : Nat} (h : SameNode table c c')
    (parent : n.InPrograms [i] = true) (hr : n.setChild i c = some r)
    (hr' : n.setChild i c' = some r') : SameNode table r r' := by
  let A := treeAlg table
  revert hr
  fun_cases Node.setChild n i c <;> intro hr <;> cases hr
  all_goals (cases c' <;> cases hr')
  case case2 => rename_i _ b x y; exact part (fun d => (A.eff_bind (any, d) (any, treeOf table b)).2) h
  case case3 => rename_i a _ x y; exact part (fun d => (A.eff_bind (any, treeOf table a) (any, d)).2) h
  case case5 => rename_i _ b x y; exact part (fun d => (A.eff_catchCause (any, d) (any, treeOf table b)).2) h
  case case6 => rename_i a _ x y; exact part (fun d => (A.eff_catchCause (any, treeOf table a) (any, d)).2) h
  case case7 => rename_i _ b c x y; exact part (fun d => (A.eff_matchCause (any, d) (any, treeOf table b) (any, treeOf table c)).2) h
  case case8 => rename_i a _ c x y; exact part (fun d => (A.eff_matchCause (any, treeOf table a) (any, d) (any, treeOf table c)).2) h
  case case9 => rename_i a b _ x y; exact part (fun d => (A.eff_matchCause (any, treeOf table a) (any, treeOf table b) (any, d)).2) h
  case case10 => rename_i _ b x y; exact part (fun d => (A.eff_onExit (any, d) (any, treeOf table b)).2) h
  case case11 => rename_i a _ x y; exact part (fun d => (A.eff_onExit (any, treeOf table a) (any, d)).2) h
  case case12 => rename_i _ x y; exact part (fun d => (A.eff_exit (any, d)).2) h
  case case13 => rename_i _ x y; exact part (fun d => (A.eff_uninterruptible (any, d)).2) h
  case case14 => rename_i _ x y; exact part (fun d => (A.eff_interruptible (any, d)).2) h
  case case16 => rename_i _ x y; exact part (fun d => (A.eff_scoped (any, d)).2) h
  case case17 => rename_i _ b x y; exact part (fun d => (A.eff_acquireRelease (any, d) (any, treeOf table b)).2) h
  case case18 => rename_i a _ x y; exact part (fun d => (A.eff_acquireRelease (any, treeOf table a) (any, d)).2) h
  case case20 => rename_i l isLocal _ x y; exact part (fun d => (A.eff_provideLayer (cata_layer A l) isLocal (any, d)).2) h
  case case21 => rename_i key value _ x y; exact part (fun d => (A.eff_provideService key value (any, d)).2) h
  case case22 => rename_i t _ b x y; exact part (fun d => (A.eff_catchIf t (any, d) (any, treeOf table b)).2) h
  case case23 => rename_i t a _ x y; exact part (fun d => (A.eff_catchIf t (any, treeOf table a) (any, d)).2) h
  case case24 => rename_i t d' _ b x y; exact part (fun d => (A.eff_select t d' (any, d) (any, treeOf table b)).2) h
  case case25 => rename_i t d' a _ x y; exact part (fun d => (A.eff_select t d' (any, treeOf table a) (any, d)).2) h
  case case26 => rename_i ty i t s r _ x y; exact part (fun d => (A.eff_iterate ty i t s r (any, d)).2) h
  case case27 => rename_i t _ x y; exact part (fun d => (A.eff_restore t (any, d)).2) h
  case case32 => rename_i t _ x y; exact part (fun d => (A.eff_provideContext t (any, d)).2) h
  case case33 => rename_i _ o x y; exact part (fun d => (A.action_fork (any, d) o).2) h
  case case34 => rename_i _ o s x y; exact part (fun d => (A.action_forkIn (any, d) o s).2) h
  case case35 => rename_i _ o x y; exact part (fun d => (A.action_forkScoped (any, d) o).2) h
  case case31 => rename_i k t _ x y; exact part (fun ds => (A.eff_invoke k t (.nil, ds)).2) h
  case case36 => exact part (fun ds => (A.action_raceAll (.nil, ds)).2) h
  case case37 => exact part (fun ds => (A.action_raceAllFirst (.nil, ds)).2) h
  case case56 => rename_i _ xs x y; exact part (· :: treesOf table xs) h
  case case57 => rename_i a _ x y; exact part (treeOf table a :: ·) h
  case case4 => cases h; rfl
  case case19 => cases h; rfl
  case case28 => rename_i ds _ m ls x y; exact part (fun d => (A.eff_defs ds (.nil, d) (any, treeOf table m) (cata_layers A ls)).2) h
  case case29 => rename_i ds bs _ ls x y; exact part (fun d => (A.eff_defs ds (.nil, treesOf table bs) (any, d) (cata_layers A ls)).2) h
  case case30 => cases h; rfl
  case case1 | case15 => exact h
  all_goals exact absurd parent Bool.false_ne_true

/-- **Program equality is a congruence at every address.** Exchange, at an address of a program,
one part for a part with the same control tree. The two results have the same control tree. -/
theorem SameNode.replaceAt {a b : Node NativeOp} (h : SameNode table a b) :
    ∀ (n : Node NativeOp) (path : List Nat) {r r' : Node NativeOp},
      n.InPrograms path = true → n.replaceAt path a = some r → n.replaceAt path b = some r' →
      SameNode table r r'
  | n, [], r, r', _, hr, hr' => by
    unfold Node.replaceAt at hr hr'
    split at hr
    · split at hr'
      · cases hr; cases hr'; exact h
      · cases hr'
    · cases hr
  | n, i :: rest, r, r', parents, hr, hr' => by
    obtain ⟨c, hc, d, hd, hset⟩ := by
      simpa only [Node.replaceAt, Option.bind_eq_some_iff] using hr
    obtain ⟨c', hc', d', hd', hset'⟩ := by
      simpa only [Node.replaceAt, Option.bind_eq_some_iff] using hr'
    cases hc.symm.trans hc'
    obtain ⟨here, below⟩ := Bool.and_eq_true_iff.mp parents
    rw [hc] at below
    refine SameNode.setChild (SameNode.replaceAt h c rest below hd hd') ?_ hset hset'
    unfold Node.InPrograms
    rw [here, hc]
    rfl

namespace SameTree

variable {a b c : NativeEff}

theorem refl (a : NativeEff) : SameTree table a a := rfl
theorem symm (h : SameTree table a b) : SameTree table b a := Eq.symm h
theorem trans (h : SameTree table a b) (k : SameTree table b c) : SameTree table a c := Eq.trans h k

/-- **A part exchanged for a part of the same control tree leaves the program's control tree.** -/
@[semantics "initial-algebras-folds" (requirement := R10)]
theorem replaceAt (h : SameTree table a b) {root ra rb : NativeEff} {path : List Nat}
    (parents : (Node.eff root).InPrograms path = true)
    (left : (Node.eff root).replaceAt path (.eff a) = some (.eff ra))
    (right : (Node.eff root).replaceAt path (.eff b) = some (.eff rb)) : SameTree table ra rb :=
  SameNode.replaceAt (a := .eff a) (b := .eff b) h (.eff root) path parents left right

/-- A suspension is not in the meaning. The machine counts it as a step. -/
theorem suspend_remove (a : NativeEff) : SameTree table (.suspend a) a := rfl

/-- `fail` is `failCause` at a failure. -/
theorem fail_failCause (error : Term) :
    SameTree table (.fail error) (.failCause (.fail error)) := by
  funext env
  show withValue (evalTerm env error) _ = ControlTree.done _
  simp only [withValue, causeOf]
  cases evalTerm env error <;> rfl

/-- A call operation is an invocation with no program argument. -/
theorem call_invoke (index : Nat) (request : Term) :
    SameTree table (.perform (.call index) request) (.invoke index request .nil) := rfl

end SameTree

end Control
end Effect4.Program
