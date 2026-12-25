import Effect4.Laws.Program.Agreement.HostedBlocks

/-!
# Program.Agreement.HostedLoop — the local run with calls against the budgeted meaning

Slice L1 of `git:9455bff50:docs/research/2026-10-10-host-meaning-widening/README.md` (§1.5, §5.1 Q5 and Q6a):
the machine half of H8 and H9 on loops. The closing step at a settled machine
(`Agreement/Hosted.lean`) needs two facts about the budgeted meaning (`denoteRowsB`):

* **forward** (Q5, `localRunC_compileB`, `Agreement/Blocks.lean`): at every budget, the local
  run with calls goes where the budgeted meaning goes, or diverges at the compile's frontier; at
  a budget cut it is still going after the budget's count of steps;
* **exit** (Q6a and Q2, `hostRunBlockB_exits`, `Agreement/HostedBlocks.lean`): an exited root has
  its exit at every budget past a bound. A program with no block is a program of `BlockRows`, and
  its block meaning is `denoteRowsB` (`denoteBlockB_loopedDataRows`).

From them: a waiting root has no finished approximant (`hostRunB_waits`), an exited root has its
exit at every budget past a bound (`hostRunB_exits`), and H8's closing step follows at the reply
host (`meaning_settledB_tape`). Concept `translation-simulation`, requirement R6. No global
compile-depth premise enters: a visited compile frontier is excluded by the settled machine.
A program with no loop is an instance, so it has no closing step of its own.
It says nothing of a waiting position's stores or request (Q4, Q6b), a scope, a fork or an
interruption.
-/

set_option autoImplicit false

namespace Effect4.Program.Agreement

open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Denote

variable {table : RowTable}

/-- **A root waiting on a call the host does not answer has no finished approximant**, at any
budget. Q5 at the root: a finished approximant would make the run exit, or reach the compile's
frontier, and it waits. -/
theorem hostRunB_waits {σ : Type} (host : Effects.Comodel (RowSig table) σ) (root : NativeEff)
    (hfrag : LoopedDataRows table root = true) (cf : Nat) (R st : σ) {fr : NFiber} {s : Stores} {ctx : Ctx}
    (hL : Leads host root (.live (fiberOf (compile root cf) []) Stores.empty) R (.live fr s ctx) st)
    (hc : IsCall fr.current = true) (hstop : hostAnswer host fr.current st = none) (k : Nat)
    {ex : ExitV} {r : Stores × σ} : hostRunB host k root [] Stores.empty R ≠ some (some ex, r) := by
  intro hm
  obtain ⟨c, hw⟩ := RunJoinC.terminal hL (localRunC_waits hc hstop s 0 ctx)
  have hR : RunsToDB host root [] true k (fiberOf (compile root cf) []) Stores.empty R
      (hostRunB host k root [] Stores.empty R) :=
    localRunC_compileB host root k root (rootPoint cf) [] true Stores.empty R hfrag rfl
  obtain ⟨s₂, r₂⟩ := r
  rw [hm] at hR
  rcases hR with ⟨d, hd⟩ | ⟨d, fr', s', r', reachedCtx, hd, hfront⟩
  · have he := (hd 1).trans (localRunC_ofExit_nil ex true s₂ r₂ 0)
    cases localRunC_agree hw he
  · have h₁ := localRunC_mono c d _ _ _ hw
    rw [hd c, localRunC_frontier _ s' r' hfront] at h₁
    cases h₁

/-- **An exited root has its exit at every budget past a bound**: the block theorem, at a program
with no block (`hostRunBlockB_exits`). -/
theorem hostRunB_exits {σ : Type} (host : Effects.Comodel (RowSig table) σ) (root : NativeEff)
    (hfrag : LoopedDataRows table root = true) (cf : Nat) (R st : σ) {ex : ExitV} {s : Stores}
    (hL : Leads host root (.live (fiberOf (compile root cf) []) Stores.empty) R (.done ex s) st) :
    ∃ lower, ∀ k, lower ≤ k → hostRunB host k root [] Stores.empty R = some (some ex, (s, st)) := by
  obtain ⟨lower, exits⟩ := hostRunBlockB_exits host root
    (blockRows_of_bodyRows (bodyRows_of_loopedDataRows root hfrag)) cf R st hL
  refine ⟨lower, fun k hk => ?_⟩
  have finished := exits k hk
  unfold hostRunBlockB at finished
  rw [denoteBlockB_loopedDataRows table _ k [] root .root [] hfrag] at finished
  exact finished

/-- A local run that waits at a call does not diverge: from the wait on it stops, and a frontier
never does. A step of `localWaitC_to_rowsB`. -/
theorem waits_not_diverges {σ : Type} {host : Effects.Comodel (RowSig table) σ} {root : NativeEff}
    {fr₀ : NFiber} {s₀ : Stores} {R : σ} {c : Nat} {e : RunEnd σ}
    (hw : localRunC host root c fr₀ s₀ R = some e) :
    ¬ Diverges host root fr₀ s₀ R := by
  rintro ⟨d, fr', s₁, r₁, reachedCtx, hd, hfront⟩
  have h₁ := localRunC_mono c d _ _ _ hw
  rw [hd c, localRunC_frontier _ s₁ r₁ hfront] at h₁
  cases h₁

/-- **The detailed meaning waits where the local run waits** (Q6b): a local run with calls that
reaches, from the root's start, a host call the host does not answer, at stores `s` and host
state `st`, has past a budget bound the detailed budgeted run waiting at that call's row and
request, with those stores and that host state. Past the wait's step count the detailed forward
agreement (`compilesBlk_root`) leaves only a wait, and the local run's determinism fixes its data
(`RunEnd.waits`, `localRunC_agree`). Reach: `BlockRows`, a definition block at the root or a plain
program. Concept `translation-simulation`, a step of the claim `rows-loop-frontier-host`, role
adequacy; requirements R6 and R12. Consumers: `h9_frontier_blocks`
(`Laws/Api/SessionMeaningLoop.lean`) and `localWaitC_to_rowsB`. It says nothing of a host's answer
after the wait, nor of any budget below the bound. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem localWaitC_to_blockB {σ : Type} (host : Effects.Comodel (RowSig table) σ)
    (root : NativeEff) (hfrag : BlockRows table root = true) (cf : Nat) (R st : σ)
    {fr : NFiber} {s : Stores} {ctx : Ctx}
    (hL : Leads host root (.live (fiberOf (compile root cf) []) Stores.empty) R (.live fr s ctx) st)
    (hc : IsCall fr.current = true) (hstop : hostAnswer host fr.current st = none)
    {row : Nat} {request : Val} (hcall : callOf fr.current = some (row, request)) :
    ∃ lower, ∀ k, lower ≤ k →
      runRowsO host (denoteBlockB table (bodiesOf root) k [] root .root []) Stores.empty R =
        .waiting row request s st := by
  obtain ⟨c, hw⟩ := RunJoinC.terminal hL (localRunC_waits hc hstop s 0 ctx)
  have hnodiv := waits_not_diverges hw
  refine ⟨c, fun k hk => ?_⟩
  have hR : RunsToDO host root [] true k (fiberOf (compile root cf) []) Stores.empty R
      (runRowsO host (denoteBlockB table (bodiesOf root) k [] root .root []) Stores.empty R) :=
    compilesBlk_root host root hfrag k (rootPoint cf) [] true Stores.empty R emptyCtx rfl rfl
  rcases hm : runRowsO host (denoteBlockB table (bodiesOf root) k [] root .root [])
    Stores.empty R with
    ⟨_ | ex, s', r'⟩ | ⟨row', request', s', r'⟩
  · -- a cut: the local run would still be going after `k` steps, past its wait
    rw [hm] at hR
    rcases hR with ⟨d, fr', s₁, r₁, reachedCtx, hkd, hd⟩ | hdiv
    · have h₁ := localRunC_mono c (d - c) _ _ _ hw
      rw [Nat.add_sub_cancel' (by omega), hd.none] at h₁
      cases h₁
    · exact absurd hdiv hnodiv
  · -- a finish: the local run would exit
    rw [hm] at hR
    rcases hR with ⟨d, hd⟩ | hdiv
    · have he := (hd 1).trans (localRunC_ofExit_nil ex true s' r' 0)
      cases localRunC_agree hw he
    · exact absurd hdiv hnodiv
  · -- a wait: the local run's, by determinism
    rw [hm] at hR
    rcases hR with ⟨d, fr', reachedCtx, hd, hc', hcall', ha'⟩ | hdiv
    · have hw' := (hd 1).trans (localRunC_waits hc' ha' s' 0 reachedCtx)
      have hagree := localRunC_agree hw hw'
      injection hagree with hcur hs hst _
      subst hs hst
      rw [← hcur, hcall] at hcall'
      cases hcall'
      rfl
    · exact absurd hdiv hnodiv

/-- The wait at a program of the row fragment with loops: `localWaitC_to_blockB` where there is no
block. A step of the claim `rows-loop-frontier`. Consumer: `rows_loop_frontier`. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem localWaitC_to_rowsB {σ : Type} (host : Effects.Comodel (RowSig table) σ)
    (root : NativeEff) (hfrag : LoopedDataRows table root = true) (cf : Nat) (R st : σ)
    {fr : NFiber} {s : Stores} {ctx : Ctx}
    (hL : Leads host root (.live (fiberOf (compile root cf) []) Stores.empty) R (.live fr s ctx) st)
    (hc : IsCall fr.current = true) (hstop : hostAnswer host fr.current st = none)
    {row : Nat} {request : Val} (hcall : callOf fr.current = some (row, request)) :
    ∃ lower, ∀ k, lower ≤ k →
      runRowsO host (denoteRowsB table k root []) Stores.empty R = .waiting row request s st := by
  obtain ⟨lower, waits⟩ := localWaitC_to_blockB host root
    (blockRows_of_bodyRows (bodyRows_of_loopedDataRows root hfrag)) cf R st hL hc hstop hcall
  refine ⟨lower, fun k hk => ?_⟩
  rw [← waits k hk, denoteBlockB_loopedDataRows table _ k [] root .root [] hfrag]

/-- **H8's closing step on loops**: at the reply host read to its end, past a budget bound, the
coarse observation of the budgeted meaning is the settled machine's exit over its stores, and the
frontier when the root waits. Consumer: `h8_loopedRows`. -/
theorem meaning_settledB_tape (root : NativeEff) (hfrag : LoopedDataRows table root = true)
    (cf : Nat) (R : ReplyTape) {m : Api.Machine} {p : Pos} (hS : Settled root m p)
    (harmed : m.armed = [])
    (hL : Leads (tapeHost table) root (.live (fiberOf (compile root cf) []) Stores.empty) R p []) :
    ∃ lower, ∀ k, lower ≤ k → coarseRowsB table k root [] Stores.empty R =
      ((m.fiber? Api.root).bind RunFiber.exit).map fun ex => ((ex, m.state), []) := by
  rcases hS with ⟨cur, K, i, s, n, tr, t, ctx, rfl, rfl, -⟩ |
    ⟨cur, K, i, s, n, tr, t, ctx, rfl, rfl, hc, -⟩ | ⟨ex, fr, s, n, tr, nt, ctx, rfl, rfl, -⟩
  · cases harmed
  · refine ⟨0, fun k _ => ?_⟩
    rw [Mcall_fiber?]
    show coarseRowsB table k root [] Stores.empty R = none
    unfold coarseRowsB
    rw [meaningUnderB_eq_hostRunB]
    rcases hm : hostRunB (tapeHost table) k root [] Stores.empty R with _ | ⟨_ | ex', r⟩
    · rfl
    · rfl
    · exact absurd hm (hostRunB_waits (tapeHost table) root hfrag cf R [] hL hc
        (hostAnswer_tape_nil cur) k)
  · obtain ⟨lower, hlow⟩ := hostRunB_exits (tapeHost table) root hfrag cf R [] hL
    refine ⟨lower, fun k hk => ?_⟩
    rw [Mexit_exit]
    unfold coarseRowsB
    rw [meaningUnderB_eq_hostRunB, hlow k hk]
    rfl

end Effect4.Program.Agreement
