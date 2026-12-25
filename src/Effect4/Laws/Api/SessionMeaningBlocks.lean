import Effect4.Laws.Api.SessionMeaning
import Effect4.Laws.Program.Agreement.HostedLoop
import Effect4.Laws.Auto.Semantics

/-!
# What a run that a host drives means, on blocks, on loops and with no loop

Three fragments, from the widest to the narrowest. The session half is
`src/Effect4/Laws/Api/SessionMeaning.lean`.

* **Blocks** (`h9_blocks`): a completed run of `BlockRows`, a definition block at the root or a
  plain program.
* **Loops** (`h8_loopedRows`, `denoteRowsB_eq_session_host`): the row fragment with loops
  (`LoopedDataRows`), past a budget bound. The second is `h9_blocks` at a program with no block.
  The bound depends on the replies and the branches.
* **No loop** (`denoteRows_eq_session`, `denoteRows_eq_session_host`): `StraightRows`, with no
  budget. Each is the theorem on loops at a program that no budget cuts.

Placement:

1. Concept `translation-simulation`; R6, and R10 for the blocks.
2. Question: the claims `rows-block-host`, `rows-loop-session`, `rows-loop-host`,
   `rows-denotation-session` and `rows-denotation-host`. Consumers: the driver laws
   (`src/Effect4/Laws/Api/HostDrive.lean`), the validated runs and the Ref cache's run.
3. Reach: a reached, funded run at rest that a host drives, with one fiber. The host answers match
   the recorded tape. The laws under a host take a completed run.
4. It does not establish that a run completes. It says nothing of an interruption, a clock step or
   a target. A budget cut is no failure and no divergence claim.
5. It unlocks the meaning of a program as a fact of its runs.
-/

set_option autoImplicit false
namespace Effect4.Run
open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Denote Effect4.Program.Agreement

/-- The completed-session observation for `rows-block-host`.
Reach: reached, funded, settled, host-driven `BlockRows` runs and matching host answers.
The run starts with no service, empty stores and no mask (`Ambient.root`). No termination or
progress follows. -/
def H9Blocks : Prop :=
  ∀ (s : Run), Run.Reached s → funded s = true → atRest s = true → hostDriven s = true →
    BlockRows s.built.table s.built.program = true →
    ∀ {σ : Type} (host : Effects.Comodel (RowSig s.built.table) σ) (st st' : σ),
      HostAnswered s.built.table host s.built.program s.budget.fuel (tapeOf s)
        (Api.load s.built.program s.budget.compileFuel) st st' →
      ∀ ex, s.exit = some ex → ∃ lower, ∀ k, lower ≤ k →
        runRowsH host (denoteBlockB s.built.table (bodiesOf s.built.program) k []
          s.built.program .root []) Stores.empty st =
            some (some ex, (s.machine.state, st'))

/-- Simulation claim `rows-block-host`, R6, serving R10.
Consumers: `conforms_sat_blocks`, `agrees_hostRun_blocks` and `denoteRowsB_eq_session_host`.
Reach: exactly `H9Blocks`. It proves no runtime-target agreement, progress, or funding. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem h9_blocks : H9Blocks := by
  intro s hreach hfund hrest hhost hfrag σ host st st' hA ex hex
  obtain ⟨p, hS, -, hL, hexit⟩ := session_settled s hreach hfund hrest hhost
    (PlainHooks.of_blockRows hfrag) host st st' hA
  rcases hS with ⟨cur, K, i, s', n, tr, t, ctx, hm, -, -⟩ |
    ⟨cur, K, i, s', n, tr, t, ctx, hm, -, -⟩ | ⟨ex', fr, s', n, tr, nt, ctx, hm, rfl, -⟩
  · rw [hexit, hm, Myield_fiber?] at hex
    cases hex
  · rw [hexit, hm, Mcall_fiber?] at hex
    cases hex
  · rw [hexit, hm, Mexit_exit] at hex
    cases hex
    obtain ⟨lower, hlow⟩ := hostRunBlockB_exits host s.built.program hfrag
      s.budget.compileFuel st st' hL
    refine ⟨lower, fun k hk => ?_⟩
    change hostRunBlockB host (bodiesOf s.built.program) k [] s.built.program .root []
      Stores.empty st = _
    rw [hlow k hk, hm]
    rfl

/-! ## The row fragment with loops -/

/-- What the machine half needs of the program: the row fragment with loops compiles to plain code.
Consumers: `h8_loopedRows` and the two frontier laws. -/
theorem plainHooks_of_loopedDataRows {table : RowTable} {program : NativeEff}
    (h : LoopedDataRows table program = true) : PlainHooks program :=
  .of_blockRows (blockRows_of_bodyRows (bodyRows_of_loopedDataRows program h))

/-- The proposition of `h8_loopedRows`: H8 on the row fragment with loops, past a budget bound. -/
def H8LoopedRows : Prop :=
  ∀ (s : Run), Run.Reached s → funded s = true → atRest s = true → hostDriven s = true →
    LoopedDataRows s.built.table s.built.program = true →
    ∃ lower, ∀ k, lower ≤ k →
      coarseRowsB s.built.table k s.built.program [] Stores.empty (appliedExits s) =
        s.exit.map fun ex => ((ex, s.machine.state), [])

/-- The proposition of `denoteRowsB_eq_session_host`: H9 on the row fragment with loops, for a
finished run, past a budget bound. -/
def H9LoopedRows : Prop :=
  ∀ (s : Run), Run.Reached s → funded s = true → atRest s = true → hostDriven s = true →
    LoopedDataRows s.built.table s.built.program = true →
    ∀ {σ : Type} (host : Effects.Comodel (RowSig s.built.table) σ) (st st' : σ),
      HostAnswered s.built.table host s.built.program s.budget.fuel (tapeOf s)
        (Api.load s.built.program s.budget.compileFuel) st st' →
      ∀ ex, s.exit = some ex → ∃ lower, ∀ k, lower ≤ k →
        meaningUnderB host k s.built.program [] Stores.empty st =
          some ((some ex, s.machine.state), st')

/-- **H8 on loops** (Q7): for a recorded run of a program of the row fragment with loops that is
funded, at rest and driven by a host, past a budget bound the coarse observation of the budgeted
meaning under the run's reply tape is the root's exit with the stores, the tape read to its end;
where the root has no exit it is `none`. Concept `translation-simulation`, claim
`rows-loop-session`, role simulation; requirement R6. Consumers: the paged data-row client and the
driver theorem on loops. It establishes no scope, external handle allocation, interruption, fork,
progress or target claim, and no waiting position's stores or request. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem h8_loopedRows : H8LoopedRows := by
  intro s hreach hfund hrest hhost hfrag
  obtain ⟨p, hS, harmed, hL, hexit⟩ := session_settled s hreach hfund hrest hhost
    (plainHooks_of_loopedDataRows hfrag) (tapeHost s.built.table) _ _
    (session_tapeAnswered s hfund hhost)
  rw [hexit]
  exact meaning_settledB_tape s.built.program hfrag s.budget.compileFuel (appliedExits s) hS
    harmed hL

/-- **H9 on loops** (Q8): for a finished recorded run of the same fragment, under any host whose
answers are the run's (`HostAnswered`), past a budget bound the budgeted meaning under the host is
the root's exit with the stores, and the host ends where the answers left it. H8 on loops at a
finished run is its instance at the reply host. Concept `translation-simulation`, claim
`rows-loop-host`, role simulation; requirement R6. Consumer: the driver theorem on loops (Q9). It
does not establish that a host's drive finishes, nor anything of a run that stopped at a call. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem denoteRowsB_eq_session_host : H9LoopedRows := by
  intro s hreach hfund hrest hhost hfrag σ host st st' hA ex hex
  obtain ⟨lower, exits⟩ := h9_blocks s hreach hfund hrest hhost
    (blockRows_of_bodyRows (bodyRows_of_loopedDataRows _ hfrag)) host st st' hA ex hex
  refine ⟨lower, fun k hk => ?_⟩
  have finished := exits k hk
  rw [denoteBlockB_loopedDataRows _ _ k [] _ .root [] hfrag] at finished
  rw [meaningUnderB_eq_hostRunB, show hostRunB host k s.built.program [] Stores.empty st = _ from
    finished]
  rfl

/-! ## Programs with no loop -/

/-- The proposition of `denoteRows_eq_session`, on the fragment `frag`. -/
def DenoteRowsEqSession (frag : RowTable → NativeEff → Bool) : Prop :=
  ∀ (s : Run), Run.Reached s → funded s = true → atRest s = true → hostDriven s = true →
    frag s.built.table s.built.program = true →
    meaningRows s.built.table s.built.program [] Stores.empty (appliedExits s) =
      s.exit.map fun ex => ((ex, s.machine.state), [])

/-- **The meaning under a run's reply tape is the run's observation** (DI-69). For a recorded
run of a program of the fragment, the meaning of the program under the run's reply tape is the
root's exit with the stores, and the reply tape is read to its end. Where the root has no exit,
the meaning is the frontier. Reach: `StraightRows`, one fiber, every compile budget; a run that
is funded, at rest and driven by a host: its controls evaluate the root or flush, and each reply
holds an exit. It does not establish the same for a run with an interruption, a clock step or a
handle row: each has a red control. It says nothing of a fiber, a scope or a loop. Concept
`translation-simulation`, claim `rows-denotation-session`, role simulation; requirement R6.
Consumer: a fact of a program's call tree, read on a run.

It is `h8_loopedRows` at a program with no loop, which no budget cuts
(`hostRunB_of_straightRows`). -/
@[semantics "translation-simulation" (requirement := R6)]
theorem denoteRows_eq_session : DenoteRowsEqSession StraightRows := by
  intro s hreach hfund hrest hhost hfrag
  obtain ⟨k, hk⟩ := h8_loopedRows s hreach hfund hrest hhost
    (loopedDataRows_of_straightRows _ hfrag)
  rw [← hk k (Nat.le_refl k), coarseRowsB, meaningUnderB_eq_hostRunB,
    hostRunB_of_straightRows _ k _ _ _ _ hfrag, meaningRows_eq_hostRun]
  cases hostRun (tapeHost s.built.table) s.built.program [] Stores.empty (appliedExits s) <;> rfl

/-- The proposition of `denoteRows_eq_session_host` (H9), on the fragment `frag`: for a recorded
run whose root exited, under any host that gave the run's answers, the run of the program's call
tree under the host is the root's exit with the stores, the host ending where the answers left
it. -/
def DenoteRowsEqSessionHost (frag : RowTable → NativeEff → Bool) : Prop :=
  ∀ (s : Run), Run.Reached s → funded s = true → atRest s = true → hostDriven s = true →
    frag s.built.table s.built.program = true →
    ∀ {σ : Type} (host : Effects.Comodel (RowSig s.built.table) σ) (st st' : σ),
      HostAnswered s.built.table host s.built.program s.budget.fuel (tapeOf s)
        (Api.load s.built.program s.budget.compileFuel) st st' →
      ∀ ex, s.exit = some ex →
        hostRun host s.built.program [] Stores.empty st = some (ex, (s.machine.state, st'))

/-- **H9: the host as a handler.** For a recorded run of a program of the fragment that is
funded, at rest, driven by a host, and whose root exited: under any host whose answers are the
run's (`HostAnswered`), the run of the program's call tree under that host is the root's exit
with the stores, and the host ends at the state the run's answers left it in. The reply host is
one host: H8. Reach: `StraightRows`, one fiber, every compile budget, finished runs. It does not
establish that a host's drive finishes (progress), nor anything of a run that stopped at a call,
an interruption, a clock step or a handle row. Concept `translation-simulation`, role
simulation; requirement R6. Consumer: host utilities composed with `Effects.Comodel`'s
constructions (`git:98a29895b800556365a2edc9924f3ed12787b820:docs/research/2026-10-09-host-coalgebra.md`, slice CO-5).
It is `denoteRowsB_eq_session_host` at a program with no loop. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem denoteRows_eq_session_host : DenoteRowsEqSessionHost StraightRows := by
  intro s hreach hfund hrest hhost hfrag σ host st st' hA ex hex
  obtain ⟨k, hk⟩ := denoteRowsB_eq_session_host s hreach hfund hrest hhost
    (loopedDataRows_of_straightRows _ hfrag) host st st' hA ex hex
  have h := hk k (Nat.le_refl k)
  rw [meaningUnderB_eq_hostRunB, hostRunB_of_straightRows host k _ _ _ _ hfrag] at h
  rcases hm : hostRun host s.built.program [] Stores.empty st with _ | ⟨x, s', st''⟩ <;>
    rw [hm] at h
  · cases h
  · cases h
    rfl

end Effect4.Run
