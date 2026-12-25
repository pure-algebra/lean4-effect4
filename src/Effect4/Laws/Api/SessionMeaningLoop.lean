import Effect4.Laws.Api.HostDrive

/-!
# Api.SessionMeaningLoop — the detailed frontier, and the driver, on blocks and on loops

Slices L4 and Q9 of `git:9455bff50:docs/research/2026-10-10-host-meaning-widening/README.md`.
H8 and H9 on loops are in `src/Effect4/Laws/Api/SessionMeaningBlocks.lean`. Here the same session
prefix (`session_settled`) gives the wait of a run that stopped at a host call, and H9 on blocks
gives the meaning of a driver's run. The fragment is `BlockRows`, a definition block at the root or
a plain program. The forms on the row fragment with loops (`LoopedDataRows`) are its instances.

The bound on the budget is existential: a loop's count depends on the replies and the branches.
No global compile-depth premise enters. A finite budget cut is never a typed failure and never a
divergence claim. H8's observation is coarse: an unfinished run is `none`, budget cut or wait
alike (the frontier claim Q4 separates them). H9 keeps completion as a premise: past answers do
not fix an unanswered next call.
-/

set_option autoImplicit false

namespace Effect4.Run

open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Denote Effect4.Program.Agreement

/-! ## The detailed frontier (slice L4, Q4)

`h8_loopedRows` observes a waiting run coarsely: `none`. The detailed observation (`observeRows`)
names the wait. When the root waits on a host call, past a budget bound the meaning waits at that
call's row and request, with the machine's stores, and the reply tape read to its end; under any
host whose answers are the run's and which leaves the call unanswered, with the host's state.
The plan is `git:9455bff50:docs/research/2026-10-10-l4-frontiers.md`. -/

/-- The machine with its root parked on a host call holds that call's row and request. A step of
`awaits_Mcall_call`. -/
theorem requestOf_Mcall_call (j : Nat) (v : Val) (w : List Nat) (K : List NCode) (i : Bool)
    (s : Stores) (n : Nat) (tr : NTrace) (t : Nat) (ctx : Ctx := emptyCtx) :
    Program.requestOf (Mcall (fiberOf (Prim.async (EffName.external (.external j) v w) false none) K i)
      s n tr t ctx) Api.root t = some (.external j, v) := by
  unfold Program.requestOf
  rw [Mcall_fiber?]
  simp only [Option.bind_eq_bind, Option.bind_some]
  have hp : (callParkedAt (fiberOf (Prim.async (EffName.external (.external j) v w) false none) K i)
      n t ctx).parked = Parked.withGuard t := rfl
  unfold guard
  rw [ite_eq_left hp]
  rfl

/-- **The machine with its root parked on a host call awaits that call alone**: the run's one
outstanding call (`Program.awaits`). A step of `rows_loop_frontier`. -/
theorem awaits_Mcall_call (j : Nat) (v : Val) (w : List Nat) (K : List NCode) (i : Bool)
    (s : Stores) (n : Nat) (tr : NTrace) (t : Nat) (ctx : Ctx := emptyCtx) :
    Program.awaits (Mcall (fiberOf (Prim.async (EffName.external (.external j) v w) false none) K i)
      s n tr t ctx) = [⟨Api.root, t, .external j, v⟩] := by
  unfold Program.awaits
  show List.filterMap _ [callParkedAt _ n t ctx] = _
  simp only [List.filterMap_cons, List.filterMap_nil, callParkedAt]
  have h : Program.requestOf (Mcall (fiberOf (Prim.async (EffName.external (.external j) v w) false none)
      K i) s n tr t ctx) (fiberAt (fiberOf (Prim.async (EffName.external (.external j) v w) false none) K i)
      n ctx).id t = some (.external j, v) := requestOf_Mcall_call j v w K i s n tr t ctx
  rw [h]
  rfl

/-- The proposition of `rows_loop_frontier`: H8's detailed frontier on loops. -/
def H8FrontierLoopedRows : Prop :=
  ∀ (s : Run), Run.Reached s → funded s = true → atRest s = true → hostDriven s = true →
    LoopedDataRows s.built.table s.built.program = true →
    ∀ a ∈ Program.awaits s.machine, ∃ row, a.op = .external row ∧ ∃ lower, ∀ k, lower ≤ k →
      observeRows (tapeHost s.built.table) (denoteRowsB s.built.table k s.built.program [])
        Stores.empty (appliedExits s) = ⟨.waiting row a.request, s.machine.state, []⟩

/-- **H8's detailed frontier on loops** (Q4): for a recorded run of a program of the row fragment
with loops that is funded, at rest and driven by a host, every call the machine waits on is a
host row, and past a budget bound the detailed observation of the budgeted meaning under the
run's reply tape waits at that row and request, with the machine's stores and the tape read to
its end. The session prefix (`session_settled`) leaves a root parked on that call, and the local
wait is the meaning's (`localWaitC_to_rowsB`). Concept `host-session-protocol`, claim
`rows-loop-frontier`, role simulation; requirement R12 (and R6). Consumers: the waiting driver and
the resource prefix (slices S1 and S2). It establishes no progress: a wait is a frontier, never a
failure, and nothing says the host answers; nothing of a fork, a scope or an interruption. -/
@[semantics "host-session-protocol" (requirement := R12)]
theorem rows_loop_frontier : H8FrontierLoopedRows := by
  intro s hreach hfund hrest hhost hfrag a ha
  obtain ⟨p, hS, harmed, hL, -⟩ := session_settled s hreach hfund hrest hhost
    (plainHooks_of_loopedDataRows hfrag) (tapeHost s.built.table) _ _
    (session_tapeAnswered s hfund hhost)
  rcases hS with ⟨cur, K, i, s', n, tr, t, ctx, hm, -, -⟩ | ⟨cur, K, i, s', n, tr, t, ctx, hm, hp, hc, -⟩ |
    ⟨ex, fr, s', n, tr, nt, ctx, hm, -, -⟩
  · rw [hm] at harmed
    cases harmed
  · obtain ⟨j, v, w, rfl⟩ := eq_call_of_isCall hc
    rw [hm, awaits_Mcall_call (ctx := ctx), List.mem_singleton] at ha
    subst ha
    refine ⟨j, rfl, ?_⟩
    rw [hp] at hL
    obtain ⟨lower, hlow⟩ := localWaitC_to_rowsB (tapeHost s.built.table) s.built.program hfrag
      s.budget.compileFuel (appliedExits s) [] hL hc (hostAnswer_tape_nil _) rfl
    refine ⟨lower, fun k hk => ?_⟩
    rw [observeRows_eq_runRowsO, hlow k hk, hm]
    rfl
  · rw [hm] at ha
    cases ha

/-- The proposition of `h9_frontier_blocks`: H9's detailed frontier on blocks. -/
def H9FrontierBlocks : Prop :=
  ∀ (s : Run), Run.Reached s → funded s = true → atRest s = true → hostDriven s = true →
    BlockRows s.built.table s.built.program = true →
    ∀ {σ : Type} (host : Effects.Comodel (RowSig s.built.table) σ) (st st' : σ),
      HostAnswered s.built.table host s.built.program s.budget.fuel (tapeOf s)
        (Api.load s.built.program s.budget.compileFuel) st st' →
      ∀ a ∈ Program.awaits s.machine, ∃ row, a.op = .external row ∧
        ((∀ (hrow : row < s.built.table.length), host.answer ⟨⟨row, hrow⟩, a.request⟩ st' = none) →
          ∃ lower, ∀ k, lower ≤ k →
            observeRows host (denoteBlockB s.built.table (bodiesOf s.built.program) k []
              s.built.program .root []) Stores.empty st =
                ⟨.waiting row a.request, s.machine.state, st'⟩)

/-- **H9's detailed frontier on blocks** (Q4 under a host): as `rows_loop_frontier`, for a program
of `BlockRows`, under any host whose answers are the run's (`HostAnswered`) and which does not answer
the call the machine waits on. Past a budget bound the meaning under the host waits at that call,
with the machine's stores and the host where the answers left it. Concept `host-session-protocol`,
claim `rows-loop-frontier-host`, role simulation; requirement R12 (and R6). Consumer:
`rows_loop_frontier_host`. It does not establish that the host leaves the call unanswered: that is
the premise. It says nothing of a clock step or an interruption. -/
@[semantics "host-session-protocol" (requirement := R12)]
theorem h9_frontier_blocks : H9FrontierBlocks := by
  intro s hreach hfund hrest hhost hfrag σ host st st' hA a ha
  obtain ⟨p, hS, harmed, hL, -⟩ := session_settled s hreach hfund hrest hhost
    (PlainHooks.of_blockRows hfrag) host st st' hA
  rcases hS with ⟨cur, K, i, s', n, tr, t, ctx, hm, -, -⟩ | ⟨cur, K, i, s', n, tr, t, ctx, hm, hp, hc, -⟩ |
    ⟨ex, fr, s', n, tr, nt, ctx, hm, -, -⟩
  · rw [hm] at harmed
    cases harmed
  · obtain ⟨j, v, w, rfl⟩ := eq_call_of_isCall hc
    rw [hm, awaits_Mcall_call (ctx := ctx), List.mem_singleton] at ha
    subst ha
    refine ⟨j, rfl, fun hno => ?_⟩
    rw [hp] at hL
    have hstop : hostAnswer host (Prim.async (EffName.external (.external j) v w) false none) st' =
        none := by
      rcases Nat.lt_or_ge j s.built.table.length with hj | hj
      · rw [hostAnswer_call host hj v w st']
        exact hno hj
      · exact dite_eq_right (Nat.not_lt.mpr hj)
    obtain ⟨lower, hlow⟩ := localWaitC_to_blockB host s.built.program hfrag s.budget.compileFuel st
      st' hL hc hstop rfl
    refine ⟨lower, fun k hk => ?_⟩
    rw [observeRows_eq_runRowsO, hlow k hk, hm]
    rfl
  · rw [hm] at ha
    cases ha

/-- The proposition of `rows_loop_frontier_host`: H9's detailed frontier on loops. -/
def H9FrontierLoopedRows : Prop :=
  ∀ (s : Run), Run.Reached s → funded s = true → atRest s = true → hostDriven s = true →
    LoopedDataRows s.built.table s.built.program = true →
    ∀ {σ : Type} (host : Effects.Comodel (RowSig s.built.table) σ) (st st' : σ),
      HostAnswered s.built.table host s.built.program s.budget.fuel (tapeOf s)
        (Api.load s.built.program s.budget.compileFuel) st st' →
      ∀ a ∈ Program.awaits s.machine, ∃ row, a.op = .external row ∧
        ((∀ (hrow : row < s.built.table.length), host.answer ⟨⟨row, hrow⟩, a.request⟩ st' = none) →
          ∃ lower, ∀ k, lower ≤ k →
            observeRows host (denoteRowsB s.built.table k s.built.program []) Stores.empty st =
              ⟨.waiting row a.request, s.machine.state, st'⟩)

/-- **H9's detailed frontier on loops**: `h9_frontier_blocks` at a program of the row fragment with
loops, which holds no block. Concept `host-session-protocol`; requirement R12 (and R6). Consumer:
`frontier_waits` (`src/Effect4/Laws/Run/Outcome.lean`). -/
@[semantics "host-session-protocol" (requirement := R12)]
theorem rows_loop_frontier_host : H9FrontierLoopedRows := by
  intro s hreach hfund hrest hhost hfrag σ host st st' hA a ha
  obtain ⟨row, op, waits⟩ := h9_frontier_blocks s hreach hfund hrest hhost
    (blockRows_of_bodyRows (bodyRows_of_loopedDataRows _ hfrag)) host st st' hA a ha
  refine ⟨row, op, fun unanswered => ?_⟩
  obtain ⟨lower, waits⟩ := waits unanswered
  refine ⟨lower, fun k hk => ?_⟩
  rw [← waits k hk, denoteBlockB_loopedDataRows _ _ k [] _ .root [] hfrag]

/-- **H9 at the driver, on blocks**: open a program of `BlockRows`, evaluate its root and drive it
with a reactor inside the envelope. When the run is funded, at rest and its root exited, past a
budget bound the reactor read as a host runs the budgeted meaning to the root's exit with the run's
stores, and ends at the drive's state. It is `h9_blocks` at the run of the driver
(`runWith_session`). It does not establish that the drive finishes, that its rounds suffice, or that
the run is funded. The driver never moves the clock and never interrupts. Concept
`translation-simulation`, claim `rows-loop-driver`, role simulation; requirement R6. Consumer:
`runWith_denotesB`. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem runWith_denotes_blocks {σ : Type} (b : Api.Built) (r : Reactor σ) (st : σ) (id : String)
    (budget : Api.Budget) (rounds : Nat) (henv : r.Envelops b.app)
    (hfrag : BlockRows b.table b.program = true)
    (hfund : funded (Run.runWith b r st id budget rounds).1 = true)
    (hrest : atRest (Run.runWith b r st id budget rounds).1 = true)
    (ex : ExitV) (hex : (Run.runWith b r st id budget rounds).1.exit = some ex) :
    ∃ lower, ∀ k, lower ≤ k →
      hostRunBlockB (reactorHost b.table r) (bodiesOf b.program) k [] b.program .root []
        Stores.empty st =
          some (some ex, ((Run.runWith b r st id budget rounds).1.machine.state,
            (Run.runWith b r st id budget rounds).2)) := by
  obtain ⟨hreach, hbuilt, hbudget, hA, hhost⟩ :=
    runWith_session b r st id budget rounds henv hfund
  have h := h9_blocks (Run.runWith b r st id budget rounds).1 hreach hfund hrest hhost
  rw [hbuilt, hbudget] at h
  exact h hfrag (reactorHost b.table r) st _ hA ex hex

/-- **H9 at the driver, on loops** (Q9): `runWith_denotes_blocks` at a program of the row fragment
with loops, which holds no block. Concept `translation-simulation`; requirement R6. Consumers: the
run interface's hosts on stream and paging modules, and `runWith_finishes`. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem runWith_denotesB {σ : Type} (b : Api.Built) (r : Reactor σ) (st : σ) (id : String)
    (budget : Api.Budget) (rounds : Nat) (henv : r.Envelops b.app)
    (hfrag : LoopedDataRows b.table b.program = true)
    (hfund : funded (Run.runWith b r st id budget rounds).1 = true)
    (hrest : atRest (Run.runWith b r st id budget rounds).1 = true)
    (ex : ExitV) (hex : (Run.runWith b r st id budget rounds).1.exit = some ex) :
    ∃ lower, ∀ k, lower ≤ k →
      hostRunB (reactorHost b.table r) k b.program [] Stores.empty st =
        some (some ex, ((Run.runWith b r st id budget rounds).1.machine.state,
          (Run.runWith b r st id budget rounds).2)) := by
  obtain ⟨lower, exits⟩ := runWith_denotes_blocks b r st id budget rounds henv
    (blockRows_of_bodyRows (bodyRows_of_loopedDataRows _ hfrag)) hfund hrest ex hex
  refine ⟨lower, fun k hk => ?_⟩
  rw [← exits k hk]
  unfold hostRunBlockB
  rw [denoteBlockB_loopedDataRows _ _ k [] _ .root [] hfrag]
  rfl

/-- **H9 at the driver on loops, for any reactor behind its rows' types**: `runWith_denotesB` with
the envelope supplied by the guard (`runWith_guarded_denotes` on loops). -/
@[semantics "translation-simulation" (requirement := R6)]
theorem runWith_guarded_denotesB {σ : Type} (b : Api.Built) (r : Reactor σ) (st : σ) (id : String)
    (budget : Api.Budget) (rounds : Nat)
    (hfrag : LoopedDataRows b.table b.program = true)
    (hfund : funded (Run.runWith b (r.guardRows b.app.types) st id budget rounds).1 = true)
    (hrest : atRest (Run.runWith b (r.guardRows b.app.types) st id budget rounds).1 = true)
    (ex : ExitV) (hex : (Run.runWith b (r.guardRows b.app.types) st id budget rounds).1.exit = some ex) :
    ∃ lower, ∀ k, lower ≤ k →
      hostRunB (reactorHost b.table (r.guardRows b.app.types)) k b.program [] Stores.empty st =
        some (some ex, ((Run.runWith b (r.guardRows b.app.types) st id budget rounds).1.machine.state,
          (Run.runWith b (r.guardRows b.app.types) st id budget rounds).2)) :=
  runWith_denotesB b (r.guardRows b.app.types) st id budget rounds (guardRows_envelops r b.app)
    hfrag hfund hrest ex hex

/-- **H9 at the driver on loops, for any host**: a host of the row signature read as a reactor
behind its rows' types, at a table with distinct keys (`runWith_host_denotes` on loops). The
host behind its rows' types runs the budgeted call tree, past a budget bound, to the root's
exit with the run's stores, and ends at the drive's state. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem runWith_host_denotesB {σ : Type} (b : Api.Built)
    (host : Effects.Comodel (RowSig b.table) σ) (st : σ) (id : String) (budget : Api.Budget)
    (rounds : Nat) (hkeys : (b.table.map rowKey).Nodup)
    (hfrag : LoopedDataRows b.table b.program = true)
    (hfund : funded (Run.runWith b ((Reactor.ofHost b.table host).guardRows b.app.types) st id budget rounds).1
      = true)
    (hrest : atRest (Run.runWith b ((Reactor.ofHost b.table host).guardRows b.app.types) st id budget rounds).1
      = true)
    (ex : ExitV)
    (hex : (Run.runWith b ((Reactor.ofHost b.table host).guardRows b.app.types) st id budget rounds).1.exit =
      some ex) :
    ∃ lower, ∀ k, lower ≤ k →
      hostRunB (hostGuard b.app.types b.table host) k b.program [] Stores.empty st =
        some (some ex, ((Run.runWith b ((Reactor.ofHost b.table host).guardRows b.app.types) st id budget
          rounds).1.machine.state,
          (Run.runWith b ((Reactor.ofHost b.table host).guardRows b.app.types) st id budget rounds).2)) := by
  rw [← reactorHost_ofHost b.app.types b.table hkeys host]
  exact runWith_guarded_denotesB b (Reactor.ofHost b.table host) st id budget rounds hfrag
    hfund hrest ex hex

end Effect4.Run
