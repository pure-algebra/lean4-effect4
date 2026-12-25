import Effect4.Laws.Api.SessionMeaningBlocks
import Effect4.Laws.Program.ControlTree.Blocks

/-!
# Programs with one control tree run alike, on the block fragment

`SameTree` compares meanings. This module goes to the machine: take two definition blocks with one
control tree, and a completed run of each. If one host answered both runs from one state, and only a
host drove them, the runs have one exit, one final store and one final host state. The budgets of the
two runs, their host-driven tapes and the counts of their steps are free, so a suspension more or less
does not matter here. A clock step or an interruption is no host-driven decision, and with one the two
runs can differ (`one_tree_two_clocks`, `Test/Program/ControlTreeContract.lean`).

Placement (`AGENTS.md`, five points):

1. Concept `translation-simulation`: equal meanings give equal observations of the machine.
2. Question: the claim `control-tree-runs`, requirement R10, whose pointer is
   `SameTree.completed_blocks`.
3. Reach: reached, funded, settled, host-driven and completed runs of `BlockRows` programs, at one
   row table, with matching host answers.
4. Does not establish: that a run completes; anything of a run with a clock step or an interruption;
   or a statement for a scope, a layer or a second fiber, which are outside `BlockRows`. A mask is
   inside it: with no interruption a mask changes only what `getInterruptible` answers.
5. Unlocks: a rewrite of a module's body, by `SameTree.replaceAt`, that keeps what its completed
   runs show.
-/

set_option autoImplicit false

namespace Effect4.Run

open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Denote Effect4.Program.Agreement
open Effect4.Program.Control

/-- **A completed run of a program under a host**: reached, funded, at rest and driven by a host
alone, with the host's answers from `start` to `finish`, an exit and the final stores. -/
structure Completed {table : RowTable} {σ : Type} (host : Effects.Comodel (RowSig table) σ)
    (program : NativeEff) (start : σ) (run : Run) (exit : ExitV) (finish : σ) : Prop where
  tableOf : run.built.table = table
  programOf : run.built.program = program
  reached : Run.Reached run
  funded : funded run = true
  atRest : atRest run = true
  driven : hostDriven run = true
  answered : HostAnswered table host program run.budget.fuel (tapeOf run)
    (Api.load program run.budget.compileFuel) start finish
  exitOf : run.exit = some exit

/-- A completed run of a definition block is its block meaning at every large budget. Consumer:
`SameTree.completed_blocks`. -/
theorem Completed.meaning {table : RowTable} {σ : Type} {host : Effects.Comodel (RowSig table) σ}
    {program : NativeEff} {start finish : σ} {run : Run} {exit : ExitV}
    (h : Completed host program start run exit finish) (block : BlockRows table program = true) :
    ∃ lower, ∀ k, lower ≤ k →
      runRowsH host (denoteBlockB table (bodiesOf program) k [] program .root []) Stores.empty
        start = some (some exit, (run.machine.state, finish)) := by
  obtain ⟨rfl, rfl, reached, funded, atRest, driven, answered, exitOf⟩ := h
  exact h9_blocks run reached funded atRest driven block host start finish answered exit exitOf

/-- **Two definition blocks with one block meaning have equal completed runs**, when one host alone
drives and answers both from one state: the exit, the final stores and the final host state are
equal. Consumers: `SameTree.completed_blocks`, and the readers of a mask. -/
@[semantics "translation-simulation" (requirement := R10)]
theorem Completed.agree {table : RowTable} {a b : NativeEff} {σ : Type}
    {host : Effects.Comodel (RowSig table) σ} {start : σ} {s t : Run} {exitA exitB : ExitV}
    {finishA finishB : σ} (runA : Completed host a start s exitA finishA)
    (runB : Completed host b start t exitB finishB) (ha : BlockRows table a = true)
    (hb : BlockRows table b = true)
    (same : ∀ k, denoteBlockB table (bodiesOf a) k [] a .root [] =
      denoteBlockB table (bodiesOf b) k [] b .root []) :
    exitA = exitB ∧ s.machine.state = t.machine.state ∧ finishA = finishB := by
  obtain ⟨i, meaningA⟩ := runA.meaning ha
  obtain ⟨j, meaningB⟩ := runB.meaning hb
  have atA := meaningA (max i j) (Nat.le_max_left i j)
  have atB := meaningB (max i j) (Nat.le_max_right i j)
  rw [same] at atA
  obtain ⟨exits, rest⟩ := Prod.mk.inj (Option.some.inj (atA.symm.trans atB))
  obtain ⟨stores, finish⟩ := Prod.mk.inj rest
  exact ⟨Option.some.inj exits, stores, finish⟩

end Effect4.Run

namespace Effect4.Program.Control.SameTree

open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Denote Effect4.Program.Agreement
open Effect4.Run

/-- **Two definition blocks with one control tree have equal completed runs**, when one host alone
drives and answers both from one state: the exit, the final stores and the final host state are equal. -/
@[semantics "translation-simulation" (requirement := R10)]
theorem completed_blocks {table : RowTable} {a b : NativeEff} (same : SameTree table a b)
    (ha : BlockRows table a = true) (hb : BlockRows table b = true) {σ : Type}
    {host : Effects.Comodel (RowSig table) σ} {start : σ} {s t : Run} {exitA exitB : ExitV}
    {finishA finishB : σ} (runA : Completed host a start s exitA finishA)
    (runB : Completed host b start t exitB finishB) :
    exitA = exitB ∧ s.machine.state = t.machine.state ∧ finishA = finishB :=
  runA.agree runB ha hb fun k => same.wholeBlock ha hb k .root []

end Effect4.Program.Control.SameTree
