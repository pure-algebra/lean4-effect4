import Effect4.Laws.Program.Agreement.Calls
import Effect4.Laws.Program.Agreement.Loop
import Effect4.Laws.Program.DenoteRowsB

/-!
# Program.Agreement.LoopCalls — where a run with calls goes, and the atoms

Slices L1 and L4 of `git:9455bff50:docs/research/2026-10-10-host-meaning-widening/README.md` (§5.1 Q5,
and the detailed frontier of Q4 and Q6b; L4's plan is
`git:9455bff50:docs/research/2026-10-10-l4-frontiers.md`). The local run with calls goes where the
budgeted row meaning (`denoteRowsB`) goes, at every budget. This module holds the relation and the
atoms. `Agreement/Blocks.lean` holds the composite arms and the induction, once for programs with
and without definition blocks (`compilesBO`, `compilesBlk`).

`CompilesBO host root k e` says that `e`, compiled at any address of the root that holds it, runs
where its detailed run at budget `k` goes (`RunsToDO`): to its exit; past the budget's count of
steps at a cut; or, at a wait, to a host call with the run's row and request, at its stores and
host state, which the host does not answer. The local run's wait names the same data
(`RunEnd.waits`), so the relation pins them. An atom finishes, and reads its agreement
(`CompilesD`, `Agreement/Calls.lean`) through the detailed run's projection
(`compilesBO_of_finishes`), or it is a host call, which waits where it is compiled
(`compilesBO_perform`).

Concept `translation-simulation`, requirements R6 and R12. It says nothing of a machine run
(`Agreement/Hosted.lean` relates it), nor of a scope, a fork or an interruption.
-/

set_option autoImplicit false

namespace Effect4.Program.Agreement

open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Denote

variable {table : RowTable}

/-- Where the local run with calls goes for an outcome of the meaning at budget `k`: a finished
approximant's exit or an unanswered call, as `RunsToD` says of the meaning; at a budget cut the
run is still going after at least `k` steps, or diverges. Each loop test costs a step, so a cut
at `k` is at least `k` steps away. -/
def RunsToDB {σ : Type} (host : Effects.Comodel (RowSig table) σ) (root : NativeEff)
    (K : List NCode) (i : Bool) (k : Nat) (fr : NFiber) (s : Stores) (r : σ)
    (o : Option (Option ExitV × (Stores × σ))) (ctx : Ctx := emptyCtx)
    (postCtx : Ctx := ctx) : Prop :=
  match o with
  | some (some ex, st) => RunsToD host root K i fr s r (some (ex, st)) ctx postCtx
  | some (none, _) =>
    (∃ c fr' s' r' reachedCtx,
      k ≤ c ∧ ReachesC host root c fr s r fr' s' r' ctx reachedCtx) ∨ Diverges host root fr s r ctx
  | none => RunsToD host root K i fr s r none ctx postCtx

/-- On `StraightRows` the budgeted run is the row run, finished (`denoteRowsB_straight`). -/
theorem hostRunB_of_straightRows {σ : Type} (host : Effects.Comodel (RowSig table) σ) (k : Nat)
    (e : NativeEff) (env : List Val) (s : Stores) (st : σ) (h : StraightRows table e = true) :
    hostRunB host k e env s st = (hostRun host e env s st).map fun x => (some x.1, x.2) := by
  unfold hostRunB
  rw [denoteRowsB_straight table k e env h]
  show runRowsH host ((denoteRows table e env).bind fun x => pure (some x)) s st = _
  rw [runRowsH_bind]
  show _ = (runRowsH host (denoteRows table e env) s st).map _
  cases runRowsH host (denoteRows table e env) s st <;> rfl

/-! ## The relation and its laws -/

/-- **Where the local run with calls goes for a detailed outcome** of the meaning at budget `k`:
a finished outcome's exit (`RunsToD`); at a cut, still going after at least `k` steps; at a
wait, a host call with the outcome's row and request, reached at its stores and host state,
which the host does not answer. Each may instead diverge at the compile's frontier. -/
def RunsToDO {σ : Type} (host : Effects.Comodel (RowSig table) σ) (root : NativeEff)
    (K : List NCode) (i : Bool) (k : Nat) (fr : NFiber) (s : Stores) (r : σ)
    (o : RowsEnd (Option ExitV) σ) (ctx : Ctx := emptyCtx) (postCtx : Ctx := ctx) : Prop :=
  match o with
  | .done (some ex) s' r' => RunsToD host root K i fr s r (some (ex, (s', r'))) ctx postCtx
  | .done none _ _ =>
    (∃ c fr' s' r' reachedCtx,
      k ≤ c ∧ ReachesC host root c fr s r fr' s' r' ctx reachedCtx) ∨ Diverges host root fr s r ctx
  | .waiting row request s' r' =>
    (∃ c fr' reachedCtx, ReachesC host root c fr s r fr' s' r' ctx reachedCtx ∧
      IsCall fr'.current = true ∧ callOf fr'.current = some (row, request) ∧
      hostAnswer host fr'.current r' = none) ∨ Diverges host root fr s r ctx

/-- A step of rows-block-host/R6, consumed by `compilesBO` and `compilesBlk`:
prefixes retain the expected final context and transfer the actual live context. -/
theorem RunsToDO.pre {σ : Type} {host : Effects.Comodel (RowSig table) σ} {root : NativeEff}
    {K : List NCode} {i : Bool} {k c : Nat} {fr fr₁ : NFiber} {s s₁ : Stores} {r r₁ : σ}
    {ctx ctx₁ postCtx : Ctx} (h : ReachesC host root c fr s r fr₁ s₁ r₁ ctx ctx₁) :
    ∀ {o : RowsEnd (Option ExitV) σ},
      RunsToDO host root K i k fr₁ s₁ r₁ o ctx₁ postCtx → RunsToDO host root K i k fr s r o ctx postCtx
  | .done (some _) _ _, h' => RunsToD.pre h h'
  | .done none _ _, .inl ⟨c', fr', s', r', reachedCtx, hk, h'⟩ =>
    .inl ⟨c + c', fr', s', r', reachedCtx, Nat.le_trans hk (Nat.le_add_left c' c), h.trans h'⟩
  | .done none _ _, .inr hd => .inr (hd.pre h)
  | .waiting _ _ _ _, .inl ⟨c', fr', reachedCtx, h', hc, hcall, ha⟩ =>
    .inl ⟨c + c', fr', reachedCtx, h.trans h', hc, hcall, ha⟩
  | .waiting _ _ _ _, .inr hd => .inr (hd.pre h)

/-- A compile out of budget reaches its frontier at once, at any context. -/
theorem RunsToDO.of_zero {σ : Type} {host : Effects.Comodel (RowSig table) σ} {root e : NativeEff}
    {p : Point} {K : List NCode} {i : Bool} {k : Nat} {s : Stores} {r : σ}
    {ctx postCtx : Ctx} (hf : p.fuel = 0) :
    ∀ {o : RowsEnd (Option ExitV) σ},
      RunsToDO host root K i k (fiberOf (compileEff e p) K i) s r o ctx postCtx
  | .done (some _) _ _ => RunsToD.of_zero hf
  | .done none _ _ =>
    .inr ⟨0, _, s, r, ctx, ReachesC.refl host root _ s r ctx,
      p, K, i, hf, by rw [compileEff_at_zero e hf]⟩
  | .waiting _ _ _ _ =>
    .inr ⟨0, _, s, r, ctx, ReachesC.refl host root _ s r ctx,
      p, K, i, hf, by rw [compileEff_at_zero e hf]⟩

/-- A divergence reaches the same frontier for every expected outcome and final context. -/
theorem RunsToDO.of_diverges {σ : Type} {host : Effects.Comodel (RowSig table) σ}
    {root : NativeEff} {K : List NCode} {i : Bool} {k : Nat} {fr : NFiber} {s : Stores} {r : σ}
    {ctx postCtx : Ctx} (hd : Diverges host root fr s r ctx) :
    ∀ {o : RowsEnd (Option ExitV) σ}, RunsToDO host root K i k fr s r o ctx postCtx
  | .done (some _) _ _ => .inr hd
  | .done none _ _ => .inr hd
  | .waiting _ _ _ _ => .inr hd

/-- A cut's bound weakens, at the same initial and expected final contexts. -/
theorem RunsToDO.mono {σ : Type} {host : Effects.Comodel (RowSig table) σ} {root : NativeEff}
    {K : List NCode} {i : Bool} {j j' : Nat} {fr : NFiber} {s : Stores} {r : σ}
    {ctx postCtx : Ctx} (hj : j ≤ j') :
    ∀ {o : RowsEnd (Option ExitV) σ},
      RunsToDO host root K i j' fr s r o ctx postCtx → RunsToDO host root K i j fr s r o ctx postCtx
  | .done (some _) _ _, h => h
  | .done none _ _, .inl ⟨c, fr', s', r', reachedCtx, hk, h⟩ =>
    .inl ⟨c, fr', s', r', reachedCtx, Nat.le_trans hj hk, h⟩
  | .done none _ _, .inr hd => .inr hd
  | .waiting _ _ _ _, h => h

/-- A step of rows-block-host/R6, consumed by the loop arm: prefix steps increase the cut
bound while retaining the expected final context. No termination is asserted. -/
theorem RunsToDO.pre_add {σ : Type} {host : Effects.Comodel (RowSig table) σ} {root : NativeEff}
    {K : List NCode} {i : Bool} {j c : Nat} {fr fr₁ : NFiber} {s s₁ : Stores} {r r₁ : σ}
    {ctx ctx₁ postCtx : Ctx} (h : ReachesC host root c fr s r fr₁ s₁ r₁ ctx ctx₁) :
    ∀ {o : RowsEnd (Option ExitV) σ},
      RunsToDO host root K i j fr₁ s₁ r₁ o ctx₁ postCtx →
      RunsToDO host root K i (j + c) fr s r o ctx postCtx
  | .done (some _) _ _, h' => RunsToD.pre h h'
  | .done none _ _, .inl ⟨c', fr', s', r', reachedCtx, hk, h'⟩ =>
    .inl ⟨c + c', fr', s', r', reachedCtx, by omega, h.trans h'⟩
  | .done none _ _, .inr hd => .inr (hd.pre h)
  | .waiting _ _ _ _, h' => RunsToDO.pre h h'

/-- Forgetting a wait's row and request retains its actual reached context.
A step of rows-block-host/R6, consumed by `localRunC_compileB`. -/
theorem RunsToDO.project {σ : Type} {host : Effects.Comodel (RowSig table) σ} {root : NativeEff}
    {K : List NCode} {i : Bool} {k : Nat} {fr : NFiber} {s : Stores} {r : σ} {ctx postCtx : Ctx} :
    ∀ {o : RowsEnd (Option ExitV) σ},
      RunsToDO host root K i k fr s r o ctx postCtx → RunsToDB host root K i k fr s r o.project ctx postCtx
  | .done (some _) _ _, h => h
  | .done none _ _, h => h
  | .waiting _ _ _ _, .inl ⟨c, fr', reachedCtx, h, hc, _, ha⟩ =>
    .inl ⟨c, fr', _, _, reachedCtx, h, hc, ha⟩
  | .waiting _ _ _ _, .inr hd => .inr hd

/-! ## The detailed run of a budgeted tree -/

/-- The detailed run of a sequence at a budget: the first part's, then the rest from where it
ended; a cut or a wait of the first part is the whole's. -/
theorem runRowsO_thenOpt {σ : Type} (host : Effects.Comodel (RowSig table) σ)
    (p : Effects.Program (RowsSig table) (Option ExitV))
    (f : ExitV → Effects.Program (RowsSig table) (Option ExitV)) (s : Stores) (st : σ) :
    runRowsO host (thenOpt p f) s st =
      (runRowsO host p s st).andThen fun o s st => match o with
        | none => .done none s st
        | some ex => runRowsO host (f ex) s st := by
  unfold thenOpt
  rw [runRowsO_bind]
  congr 1
  funext o s' st'
  cases o <;> rfl

/-- One round of a budgeted loop under a host, detailed: a finished round ends the loop with its
answer, a continuing one hands the rest of the budget the next cursor. -/
theorem runRowsO_iter_succ {σ : Type} (host : Effects.Comodel (RowSig table) σ)
    (f : Val → Effects.Program (RowsSig table) (Option ExitV ⊕ Val)) (j : Nat) (c : Val)
    (s : Stores) (r : σ) :
    runRowsO host (Option.join <$> iter f (j + 1) c) s r =
      (runRowsO host (f c) s r).andThen fun x s r => match x with
        | .inl y => .done y s r
        | .inr c' => runRowsO host (Option.join <$> iter f j c') s r := by
  rw [iter_succ, map_bind, runRowsO_bind]
  congr 1
  funext x s' r'
  rcases x with y | c' <;> rfl

/-- A host run that finishes is the detailed run's finish (`runRowsH_eq_project`). -/
theorem runRowsO_of_runRowsH {σ : Type} (host : Effects.Comodel (RowSig table) σ) {A : Type}
    {p : Effects.Program (RowsSig table) A} {s s' : Stores} {st st' : σ} {a : A}
    (h : runRowsH host p s st = some (a, (s', st'))) : runRowsO host p s st = .done a s' st' := by
  rw [runRowsH_eq_project] at h
  rcases hm : runRowsO host p s st with ⟨a', s'', st''⟩ | ⟨_, _, _, _⟩
  · rw [hm] at h
    cases h
    rfl
  · rw [hm] at h
    cases h

/-! ## The atoms -/

/-- **A program compiled at an address of the root runs where its detailed budgeted run goes**,
from any outer stack, mask, stores and host state. -/
def CompilesBO {σ : Type} (host : Effects.Comodel (RowSig table) σ) (root : NativeEff) (k : Nat)
    (e : NativeEff) : Prop :=
  ∀ (p : Point) (K : List NCode) (i : Bool) (s : Stores) (r : σ) (ctx : Ctx),
    Node.at_ (Node.eff root) p.path = some (Node.eff e) →
      RunsToDO host root K i k (fiberOf (compileEff e p) K i) s r
        (runRowsO host (denoteRowsB table k e p.env) s r) ctx ctx

/-- **A `StraightRows` atom whose host run finishes** compiles to its finished detailed run: its
agreement (`CompilesD`) read through `runRowsO_of_runRowsH`. -/
theorem compilesBO_of_finishes {σ : Type} (host : Effects.Comodel (RowSig table) σ)
    (root : NativeEff) (k : Nat) {e : NativeEff} (h : StraightRows table e = true)
    (hc : CompilesD host root e)
    (hfin : ∀ (env : List Val) (s : Stores) (r : σ), ∃ x, hostRun host e env s r = some x) :
    CompilesBO host root k e := by
  intro p K i s r ctx hat
  have hd := hc p K i s r ctx hat
  obtain ⟨⟨ex, s', r'⟩, hx⟩ := hfin p.env s r
  have hB : hostRunB host k e p.env s r = some (some ex, (s', r')) := by
    rw [hostRunB_of_straightRows host k e p.env s r h, hx]
    rfl
  rw [hx] at hd
  rw [runRowsO_of_runRowsH host hB]
  exact hd

/-- An atom whose tree is a pure exit finishes at once (`hostRun_pure`). -/
theorem finishes_of_pure {σ : Type} (host : Effects.Comodel (RowSig table) σ) {e : NativeEff}
    (h : ∀ env, ∃ ex, denoteRows table e env = Effects.Program.pure ex) :
    ∀ (env : List Val) (s : Stores) (r : σ), ∃ x, hostRun host e env s r = some x := by
  intro env s r
  obtain ⟨ex, hex⟩ := h env
  exact ⟨_, hostRun_pure host e env s r hex⟩

/-- **A host call**, detailed: at an unanswered call the compiled call itself waits, with the
call's row and request, the stores and the host's state; an answered one is the atom's
agreement (`compilesD_perform`). Every other `perform` of the fragment calls no host and finishes
(`hostRun_straight`). -/
theorem compilesBO_perform {σ : Type} (host : Effects.Comodel (RowSig table) σ)
    (root : NativeEff) (k : Nat) {op : NativeOp} {q : Term}
    (h : StraightRows table (.perform op q) = true) :
    CompilesBO host root k (.perform op q) := by
  rcases hext : externalIndex? op with _ | j
  · -- no host row: the straight meaning, finished
    have hst := straight_of_performRows h (ne_external_of_index hext)
    exact compilesBO_of_finishes host root k h (compilesD_perform host root h) fun env s r =>
      ⟨_, hostRun_straight host _ env s r hst⟩
  · rw [eq_external_of_index hext] at h ⊢
    have hrow : dataRow table j = true := h
    have hj : j < table.length := lt_of_dataRow hrow
    intro p K i s r ctx hat
    rcases hfu : p.fuel with _ | n
    · exact RunsToDO.of_zero hfu
    have hd := compilesD_perform host root h p K i s r ctx hat
    rcases hx : evalTerm p.env q with _ | v
    · -- no request: the wrong-shape exit, finished
      have hR : hostRun host (.perform (.external j) q) p.env s r = some (badShapeExit, (s, r)) :=
        hostRun_pure host _ _ s r (show denoteRows table (.perform (.external j) q) p.env = _ by
          simp only [denoteRows, hx]; rfl)
      have hB : hostRunB host k (.perform (.external j) q) p.env s r =
          some (some badShapeExit, (s, r)) := by
        rw [hostRunB_of_straightRows host k _ p.env s r h, hR]
        rfl
      rw [hR] at hd
      rw [runRowsO_of_runRowsH host hB]
      exact hd
    · rcases ha : host.answer ⟨⟨j, hj⟩, v⟩ r with _ | ⟨ex, r'⟩
      · -- the host does not answer: the call waits where it is compiled
        have hO : runRowsO host (denoteRowsB table k (.perform (.external j) q) p.env) s r =
            .waiting j v s r := by
          rw [denoteRowsB_straight table k _ p.env h]
          show runRowsO host (Effects.Program.bind (denoteRows table _ p.env) _) s r = _
          rw [show denoteRows table (.perform (.external j) q) p.env = rowCall table ⟨j, hj⟩ v by
            simp only [denoteRows, hx, hj, dite_true]]
          change runRowsO host (Effects.Program.vis (.inr ⟨⟨j, hj⟩, v⟩) fun a =>
            Effects.Program.pure (some a)) s r = _
          rw [runRowsO.eq_def]
          dsimp only
          rw [ha]
          rfl
        rw [hO, compileEff_perform (.external j) q hfu]
        show RunsToDO host root K i k (fiberOf (asyncRoute (.external j) q p) K i) s r _ ctx ctx
        unfold asyncRoute
        rw [hx]
        have hcall := hostAnswer_call host hj v p.path r
        exact Or.inl ⟨0, _, ctx, ReachesC.refl host root _ s r ctx, rfl, rfl, hcall.trans ha⟩
      · -- the host answers: the straight agreement, finished
        have hR : hostRun host (.perform (.external j) q) p.env s r = some (ex, (s, r')) := by
          rw [hostRun_call host j q p.env s r hx hj, ha]
          rfl
        have hB : hostRunB host k (.perform (.external j) q) p.env s r =
            some (some ex, (s, r')) := by
          rw [hostRunB_of_straightRows host k _ p.env s r h, hR]
          rfl
        rw [hR] at hd
        rw [runRowsO_of_runRowsH host hB]
        exact hd

/-! ## The straight instance -/

/-- **`StraightRows` lies inside the row fragment with loops**: the two algebras differ only in
the loop clause, which `StraightRows` refuses. A step of `denoteRows_eq_session`. -/
theorem loopedDataRows_of_straightRows :
    ∀ (e : NativeEff), StraightRows table e = true → LoopedDataRows table e = true
  | .succeed _, h | .fail _, h | .failCause _, h | .sync _, h | .perform _ _, h => h
  | .suspend b, h | .exit b, h => loopedDataRows_of_straightRows b h
  | .bind a b, h | .select _ _ a b, h | .catchCause a b, h | .catchIf _ a b, h
  | .onExit a b, h => by
    have h' : (StraightRows table a && StraightRows table b) = true := h
    rw [Bool.and_eq_true] at h'
    show (LoopedDataRows table a && LoopedDataRows table b) = true
    rw [loopedDataRows_of_straightRows a h'.1, loopedDataRows_of_straightRows b h'.2]
    rfl
  | .matchCause b v c, h => by
    have h' : (StraightRows table b && StraightRows table v && StraightRows table c) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    show (LoopedDataRows table b && LoopedDataRows table v && LoopedDataRows table c) = true
    rw [loopedDataRows_of_straightRows b h'.1.1, loopedDataRows_of_straightRows v h'.1.2,
      loopedDataRows_of_straightRows c h'.2]
    rfl
  | .gen _, h | .uninterruptible _, h | .interruptible _, h | .yieldNow _, h
  | .awaitFiber _ _, h | .withFiber _, h | .scoped _, h | .acquireRelease _ _, h
  | .provideLayer _ _ _, h | .service _, h | .provideService _ _ _, h | .iterate _ _ _ _ _ _, h
  | .restore _ _, h | .defs _ _ _ _, h | .invoke _ _ _, h => absurd (h : false = true) Bool.false_ne_true

end Effect4.Program.Agreement
