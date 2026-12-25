import Effect4.Run.Tree
import Effect4.Laws.Program.CallChain
import Effect4.Laws.Program.FragmentLoopedRows

/-!
# Laws.Run.Tree — what the call tree at a budget guarantees

`Effect4.Run.Tree` builds a program's call tree at a budget and runs it under a host. Two theorems
hold it.

* **Monotone in the budget** (`ofProgram_approx`): for every program, a larger budget grows cuts
  into more tree and changes nothing else. A Rocq proof over the printed code
  (`rocq/SkeletonApprox.v`) came first, and this module declared it. Lean proves it now, of the
  definitions themselves.
* **The tree is the meaning's** (`ofProgram_eq_denoteRowsB`): on `Denote.LoopedRows`, the tree is
  `denoteRowsB`'s, node for node.

From the first: a run that is not cut is stable (`probe_stable`), and `settle` answers a probe that
is not cut (`settle_sound`). `settles_of_ends` proves stability after a result that is not a cut.
Adequacy for the machine stays open.

Placement (`AGENTS.md`, five points), shared by the statements below:

1. Concept `translation-simulation` (concept 10 of `docs/core/semantics.md`): a behaviour is a
   chain of finite approximants with three outcomes; R12's separation of a frontier from
   divergence.
2. Questions: the claims `run-tree-extends` (R12) and `run-tree-meaning` (R6). The consumers are
   `settle`'s answer, `Run.atBudget`, and the session tool's `settle` and `frames`. The native kit
   (`ocaml/engine/kit`) runs the lowering of the same definitions.
3. Reach: every row table, budget, host, start and program for `ofProgram_approx` and what
   follows from it; the row fragment with loops for `ofProgram_eq_denoteRowsB`.
4. Does not establish: anything of the machine (`rows_divergence_adequate` stays a goal of
   `Laws/Run/Outcome.lean`), anything of the lowering, or an equality of trees for a generator, a
   definition block, a call, a service or a context region. The tree reads some of those by its own
   arms, and `denoteRowsB` reads none.
5. Unlocks: a test oracle that never reports a false finish or a false hang, and frames that a
   view plays as one growing run.
-/

set_option autoImplicit false

namespace Effect4.Run.Tree

open Effect4 Effect4.Machine Effect4.Program

/-! ## The approximation order -/

/-- **`t ⊑ t'`**: `t'` is `t` with some cuts grown into more tree (`Effects.Program.Approx` at
this tree). -/
inductive Approx : Tree → Tree → Prop
  | cut (t : Tree) : Approx cut t
  | done (ex : ExitV) : Approx (done ex) (done ex)
  | call (i : Nat) (v : Val) {r r' : ExitV → Tree} :
      (∀ a, Approx (r a) (r' a)) → Approx (call i v r) (call i v r')
  | cell (o : SyncOp) {r r' : Val → Tree} :
      (∀ a, Approx (r a) (r' a)) → Approx (cell o r) (cell o r')

/-- **A run that is not cut is the run of every tree above.** -/
theorem runFrom_approx {σ : Type} (host : Host σ) {t t' : Tree} (h : Approx t t') :
    ∀ (s : Stores) (st : σ) (acc : List Step),
      (t.runFrom host s st acc).stop.isCut = false →
      t'.runFrom host s st acc = t.runFrom host s st acc := by
  induction h with
  | cut _ => intro _ _ _ hcut; cases hcut
  | done _ => intro _ _ _ _; rfl
  | call i v _ ih =>
    intro s st acc hcut
    simp only [runFrom] at hcut ⊢
    cases hh : host i v st with
    | none => rfl
    | some p =>
      obtain ⟨a, st'⟩ := p
      simp only [hh] at hcut ⊢
      exact ih a s st' _ hcut
  | cell o _ ih =>
    intro s st acc hcut
    simp only [runFrom] at hcut ⊢
    cases hs : syncOpStep o s with
    | none =>
      simp only [hs] at hcut ⊢
      exact ih Val.unit s st _ hcut
    | some p =>
      obtain ⟨s', w⟩ := p
      simp only [hs] at hcut ⊢
      exact ih w s' st _ hcut

/-! ## The comparison lane's corpus -/

/-- **The comparison lane's retained corpus selection** (`ocaml/engine/test/rocq/test_rocq.ml`, R4).
It selects values, failures, suspensions, sequences, choices, loops, host rows, the three first cell
operations, definition blocks, calls, parameter runs and invocations.
No theorem takes it. The generated `rocq/Skeleton.v` now covers the same arms as Lean's tree.
Item 4c retains this selection for comparison with the preceding lane's results.
Widening the corpus and retiring this selector remain a separate follow-up. -/
def InRocq (program : NativeEff) : Bool :=
  foldMap_eff true (· && ·) program fun
    | .succeed _ | .fail _ | .sync _ | .suspend _ | .bind _ _ | .select _ _ _ _ => true
    | .iterate _ _ _ _ _ _ | .defs _ _ _ _ | .invoke _ _ _ => true
    | .perform .refMake _ | .perform .refGet _ | .perform .refSet _ | .perform (.external _) _ => true
    | .perform (.call _) _ | .perform (.param _) _ => true
    | _ => false


/-! ## A larger budget only extends the tree -/

namespace Approx

/-- Every tree is below itself. Consumer: `Approx.level`. -/
theorem refl : ∀ t, Approx t t
  | .done _ => .done _
  | .cut => .cut _
  | .call _ _ r => .call _ _ fun a => refl (r a)
  | .cell _ r => .cell _ fun a => refl (r a)

/-- Sequencing is monotone. Consumer: `Approx.level`. -/
theorem bind {t t' : Tree} (h : Approx t t') {f g : ExitV → Tree} (hk : ∀ ex, Approx (f ex) (g ex)) :
    Approx (t.bind f) (t'.bind g) := by
  induction h with
  | cut _ => exact .cut _
  | done ex => exact hk ex
  | call i v _ ih => exact .call i v ih
  | cell o _ ih => exact .cell o ih

/-- Sequencing at a success is monotone. Consumer: `Approx.level`. -/
theorem andThen {t t' : Tree} (h : Approx t t') {f g : Val → Tree} (hk : ∀ v, Approx (f v) (g v)) :
    Approx (t.andThen f) (t'.andThen g) :=
  h.bind fun | .success v => hk v | .failure _ => refl _

/-- A loop is monotone in its body and in its budget. Consumer: `Approx.level`. -/
theorem loop {body body' : List Val → Tree} (hb : ∀ env, Approx (body env) (body' env))
    (env : List Val) (test step result : Term) :
    ∀ {k k' : Nat}, k ≤ k' → ∀ c, Approx (Tree.loop body env test step result k c)
      (Tree.loop body' env test step result k' c)
  | 0, _, _, _ => .cut _
  | _ + 1, 0, h, _ => absurd h (Nat.not_succ_le_zero _)
  | k + 1, j + 1, h, c => by
    rw [Tree.loop, Tree.loop]
    split
    · refine (hb _).bind fun ex => ?_
      cases ex with
      | failure _ => exact refl _
      | success a =>
        dsimp only
        split
        · exact loop hb env test step result (Nat.le_of_succ_le_succ h) _
        · exact refl _
    · exact refl _
    · exact refl _

/-- The rounds of a `while` statement are monotone in the statement and in the budget. Consumer:
`Approx.statements`. -/
theorem rounds {f g : (Unit → Tree) → Unit → Tree}
    (hf : ∀ a b, Approx (a ()) (b ()) → Approx (f a ()) (g b ())) :
    ∀ {k k' : Nat}, k ≤ k' → Approx (whileRounds f k ()) (whileRounds g k' ())
  | 0, _, _ => .cut _
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, h => hf _ _ (rounds hf (Nat.le_of_succ_le_succ h))

/-- Two loop exits are related: both absent, or both present and one below the other. -/
def ExitRel : Option (Unit → Tree) → Option (Unit → Tree) → Prop
  | none, none => True
  | some a, some b => Approx (a ()) (b ())
  | _, _ => False

mutual
/-- One level of a program's tree is monotone in the loop budget and in the unfolding of a
definition. Consumer: `Approx.unfolded`. -/
theorem level (table : RowTable) (bodies : List NativeEff) {k k' : Nat} (hk : k ≤ k')
    {u u' : Unfold}
    (hu : ∀ e env ps ctx, Approx (u e env ps ctx) (u' e env ps ctx)) :
    ∀ (e : NativeEff) (env : List Val) (ps : List Frame) (ctx : Ctx),
      Approx (Tree.level table bodies k u e env ps ctx) (Tree.level table bodies k' u' e env ps ctx)
  | .succeed _, _, _, _ | .fail _, _, _, _ | .failCause _, _, _, _ | .sync _, _, _, _ => refl _
  | .suspend b, env, ps, ctx => level table bodies hk hu b env ps ctx
  | .perform op r, env, ps, ctx => by
    rw [Tree.level, Tree.level]
    split
    · exact refl _
    · split
      · exact refl _
      · split
        · exact hu _ _ _ _
        · exact refl _
      · split
        · split
          · exact hu _ _ _ _
          · exact refl _
        · exact refl _
      · exact refl _
  | .bind a b, env, ps, ctx =>
    (level table bodies hk hu a env ps ctx).andThen fun _ => level table bodies hk hu b _ ps ctx
  | .select t d a b, env, ps, ctx => by
    rw [Tree.level, Tree.level]
    split
    · exact level table bodies hk hu a _ ps ctx
    · exact level table bodies hk hu b _ ps ctx
    · exact refl _
  | .exit b, env, ps, ctx => (level table bodies hk hu b env ps ctx).bind fun _ => refl _
  | .catchCause b h, env, ps, ctx => (level table bodies hk hu b env ps ctx).bind fun
    | .success _ => refl _
    | .failure _ => level table bodies hk hu h _ ps ctx
  | .catchIf test b h, env, ps, ctx => (level table bodies hk hu b env ps ctx).bind fun
    | .success _ => refl _
    | .failure _ => by
      dsimp only
      split
      · exact level table bodies hk hu h _ ps ctx
      · exact refl _
  | .matchCause b v c, env, ps, ctx => (level table bodies hk hu b env ps ctx).bind fun
    | .success _ => level table bodies hk hu v _ ps ctx
    | .failure _ => level table bodies hk hu c _ ps ctx
  | .onExit b f, env, ps, ctx => (level table bodies hk hu b env ps ctx).bind fun _ =>
    (level table bodies hk hu f _ ps ctx).bind fun _ => refl _
  | .iterate _ i t s r b, env, ps, ctx => by
    rw [Tree.level, Tree.level]
    split
    · exact loop (fun env' => level table bodies hk hu b env' ps ctx) env t s r hk _
    · exact refl _
  | .provideContext t b, env, ps, ctx => by
    rw [Tree.level, Tree.level]
    split
    · split
      · exact level table bodies hk hu b env ps _
      · exact refl _
    · exact refl _
  | .defs _ _ main _, env, ps, ctx => level table bodies hk hu main env ps ctx
  | .invoke _ _ _, _, _, _ => by
    rw [Tree.level, Tree.level]
    split
    · exact hu _ _ _ _
    · exact refl _
  | .gen body, env, ps, ctx =>
    statements table bodies hk hu body env ps ctx _ _ none none (refl _) trivial
  | .withFiber a, _, _, _ => by cases a <;> exact refl _
  | .uninterruptible _, _, _, _ | .interruptible _, _, _, _ | .yieldNow _, _, _, _
  | .awaitFiber _ _, _, _, _ | .scoped _, _, _, _ | .acquireRelease _ _, _, _, _
  | .provideLayer _ _ _, _, _, _ | .service _, _, _, _ | .provideService _ _ _, _, _, _
  | .restore _ _, _, _, _ => refl _

/-- The statements of a generator are monotone in the same way. Consumer: `Approx.level`. -/
theorem statements (table : RowTable) (bodies : List NativeEff) {k k' : Nat} (hk : k ≤ k')
    {u u' : Unfold}
    (hu : ∀ e env ps ctx, Approx (u e env ps ctx) (u' e env ps ctx)) :
    ∀ (ss : Stmts NativeOp) (env : List Val) (ps : List Frame) (ctx : Ctx) (n n' : Unit → Tree)
      (x x' : Option (Unit → Tree)), Approx (n ()) (n' ()) → ExitRel x x' →
      Approx (Tree.statements table bodies k u ss env ps ctx n x)
        (Tree.statements table bodies k' u' ss env ps ctx n' x')
  | .nil, _, _, _, _, _, _, _, hn, _ => hn
  | .cons (.bindYield e) rest, env, ps, ctx, n, n', x, x', hn, hx =>
    (level table bodies hk hu e env ps ctx).andThen fun _ =>
      statements table bodies hk hu rest _ ps ctx n n' x x' hn hx
  | .cons (.yieldDiscard e) rest, env, ps, ctx, n, n', x, x', hn, hx =>
    (level table bodies hk hu e env ps ctx).andThen fun _ =>
      statements table bodies hk hu rest env ps ctx n n' x x' hn hx
  | .cons (.ret _) _, _, _, _, _, _, _, _, _, _ => refl _
  | .cons (.ifElse t a b) rest, env, ps, ctx, n, n', x, x', hn, hx => by
    rw [Tree.statements, Tree.statements]
    have hr := statements table bodies hk hu rest env ps ctx n n' x x' hn hx
    split
    · exact statements table bodies hk hu a env ps ctx _ _ x x' hr hx
    · exact statements table bodies hk hu b env ps ctx _ _ x x' hr hx
    · exact refl _
  | .cons (.whileTrue body) rest, env, ps, ctx, n, n', x, x', hn, hx => by
    rw [Tree.statements, Tree.statements]
    have hr := statements table bodies hk hu rest env ps ctx n n' x x' hn hx
    exact rounds (fun _ _ h => statements table bodies hk hu body env ps ctx _ _
      (some fun _ => Tree.statements table bodies k u rest env ps ctx n x)
      (some fun _ => Tree.statements table bodies k' u' rest env ps ctx n' x') h hr) hk
  | .cons .breakLoop _, _, _, _, _, _, x, x', _, hx => by
    cases x with
    | none => cases x' with
      | none => exact refl _
      | some _ => exact hx.elim
    | some _ => cases x' with
      | none => exact hx.elim
      | some _ => exact hx
end

/-- The tree is monotone in the loop budget and in the depth of definitions. Consumer:
`ofProgram_approx`. -/
theorem unfolded (table : RowTable) (bodies : List NativeEff) {k k' : Nat} (hk : k ≤ k') :
    ∀ {d d' : Nat}, d ≤ d' → ∀ e env ps ctx,
      Approx (Tree.unfolded table bodies k d e env ps ctx) (Tree.unfolded table bodies k' d' e env ps ctx)
  | 0, _, _, _, _, _, _ => .cut _
  | _ + 1, 0, h, _, _, _, _ => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, h, e, env, ps, ctx =>
    level table bodies hk (unfolded table bodies hk (Nat.le_of_succ_le_succ h)) e env ps ctx

end Approx

/-- **A larger budget only extends the tree**: the loop budget and the definitions' depth both
grow, and each arm is monotone in both, for every program. -/
@[semantics "translation-simulation" (requirement := R12)]
theorem ofProgram_approx (table : RowTable) {k k' : Nat} (h : k ≤ k') (program : NativeEff) :
    Approx (ofProgram table k program) (ofProgram table k' program) :=
  Approx.level table _ h (Approx.unfolded table _ h h) program [] [] _

/-! ## On the row fragment with loops, the tree is `denoteRowsB`'s -/

/-- `Effects.Program`'s tree over the stores and the rows as this tree: a cut is `none`. -/
def ofRows {table : RowTable} :
    Effects.Program (Denote.RowsSig table) (Option ExitV) → Tree
  | .pure none => cut
  | .pure (some ex) => done ex
  | .vis (.inl o) next => cell o fun w => ofRows (next w)
  | .vis (.inr ⟨i, v⟩) next => call i.val v fun a => ofRows (next a)

/-- The reading of a sequence is the sequence of the readings. Consumer: `level_eq`. -/
theorem ofRows_bind {table : RowTable} (g : ExitV → Effects.Program (Denote.RowsSig table) (Option ExitV)) :
    ∀ p : Effects.Program (Denote.RowsSig table) (Option ExitV),
      ofRows (Denote.thenOpt p g) = (ofRows p).bind fun ex => ofRows (g ex)
  | .pure none => rfl
  | .pure (some _) => rfl
  | .vis (.inl o) next => congrArg (cell o) (funext fun w => ofRows_bind g (next w))
  | .vis (.inr ⟨i, v⟩) next => congrArg (call i.val v) (funext fun a => ofRows_bind g (next a))

/-- A loop's tree is the reading of `denoteRowsB`'s loop, at one budget. Consumer: `level_eq`. -/
theorem ofRows_loop {table : RowTable} {body : List Val → Effects.Program (Denote.RowsSig table) (Option ExitV)}
    {body' : List Val → Tree} (hb : ∀ env, body' env = ofRows (body env)) (env : List Val)
    (test step result : Term) : ∀ (k : Nat) (c : Val),
      loop body' env test step result k c =
        ofRows (Option.join <$> Denote.iter (Denote.loopStep body env test step result) k c)
  | 0, _ => rfl
  | k + 1, c => by
    rw [Denote.iter_succ, map_bind, loop]
    unfold Denote.loopStep Eval.test Eval.push
    rcases h : evalTerm (env ++ [c]) test with _ | v
    · rfl
    · cases v with
      | bool b =>
        cases b with
        | false =>
          show done (Eval.value (env ++ [c]) result) = _
          unfold Eval.value
          cases evalTerm (env ++ [c]) result <;> rfl
        | true =>
          show ((body' (env ++ [c])).bind _) = _
          rw [hb, bind_assoc]
          refine (?_ : _ = _).trans (ofRows_bind (fun
            | .failure cause => pure (some (.failure cause))
            | .success a => match evalTerm (env ++ [c, a]) step with
              | some c' => Option.join <$> Denote.iter (Denote.loopStep body env test step result) k c'
              | none => pure (some Denote.badShapeExit)) (body (env ++ [c]))).symm |>.trans ?_
          · congr 1; funext ex
            cases ex with
            | failure cause => rfl
            | success a =>
              unfold Eval.term
              have happ : env ++ [c] ++ [a] = env ++ [c, a] := List.append_assoc env [c] [a]
              dsimp only
              rw [happ]
              cases evalTerm (env ++ [c, a]) step with
              | none => rfl
              | some c' => exact ofRows_loop hb env test step result k c'
          · congr 1
            unfold Denote.thenOpt
            congr 1; funext o
            rcases o with _ | ex
            · rfl
            · cases ex with
              | failure _ => rfl
              | success a =>
                dsimp only
                cases evalTerm (env ++ [c, a]) step <;> rfl
      | _ => rfl

/-- A store operation's tree is the reading of `denoteRows`'s. Consumer: `level_eq`. -/
theorem level_sync (table : RowTable) (bodies : List NativeEff) (k : Nat) (u : Unfold)
    (op : NativeOp) (r : Term) (env : List Val) (ps : List Frame) (ctx : Ctx)
    (hk : (NativeOp.row op).kind = .sync) (h1 : ∀ i, op ≠ .external i) (h2 : ∀ i, op ≠ .call i)
    (h3 : ∀ i, op ≠ .param i) :
    level table bodies k u (.perform op r) env ps ctx =
      ofRows (some <$> Denote.denoteRows table (.perform op r) env) := by
  rw [Denote.denoteRows_perform_sync table op r env hk, level]
  unfold Eval.term
  cases evalTerm env r with
  | none => rfl
  | some v =>
    have hc : Eval.cellOp op env v = some (NativeOp.syncOpOf op env v) := by
      unfold Eval.cellOp; rw [hk]
    dsimp only
    split
    · exact absurd rfl (h1 _)
    · exact absurd rfl (h2 _)
    · exact absurd rfl (h3 _)
    · rw [hc]
      show _ = ofRows (some <$> match NativeOp.syncOpOf op env v with
        | some o => Effects.Program.vis (.inl o) fun v => pure (Exit.success v)
        | none => pure Denote.badShapeExit)
      cases NativeOp.syncOpOf op env v <;> rfl

/-- One level of the tree is the reading of `denoteRowsB`, at every environment, list of program
arguments and context. Consumer: `ofProgram_eq_denoteRowsB`. -/
theorem level_eq (table : RowTable) (bodies : List NativeEff) (k : Nat) (u : Unfold) :
    ∀ (e : NativeEff) (env : List Val) (ps : List Frame) (ctx : Ctx),
      Denote.LoopedRows e = true →
      level table bodies k u e env ps ctx = ofRows (Denote.denoteRowsB table k e env)
  | .succeed v, env, _, _, _ => by
    show done (Eval.value env v) = done _
    unfold Eval.value; cases evalTerm env v <;> rfl
  | .fail v, env, _, _, _ => by
    show done (Eval.fail env v) = done _
    unfold Eval.fail; cases evalTerm env v <;> rfl
  | .failCause v, env, _, _, _ => by
    show done (Eval.failCause env v) = done _
    unfold Eval.failCause; cases causeOf env v <;> rfl
  | .sync _, _, _, _, _ => rfl
  | .suspend b, env, ps, ctx, h => level_eq table bodies k u b env ps ctx h
  | .bind a b, env, ps, ctx, h => by
    have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    rw [level, Denote.denoteRowsB, ofRows_bind, level_eq table bodies k u a env ps ctx ha, andThen]
    congr 1; funext ex
    cases ex with
    | success v => exact level_eq table bodies k u b _ ps ctx hb
    | failure _ => rfl
  | .catchCause a b, env, ps, ctx, h => by
    have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    rw [level, Denote.denoteRowsB, ofRows_bind, level_eq table bodies k u a env ps ctx ha]
    congr 1; funext ex
    cases ex with
    | success v => rfl
    | failure _ => exact level_eq table bodies k u b _ ps ctx hb
  | .catchIf t a b, env, ps, ctx, h => by
    have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    rw [level, Denote.denoteRowsB, ofRows_bind, level_eq table bodies k u a env ps ctx ha]
    congr 1; funext ex
    cases ex with
    | success v => rfl
    | failure cause =>
      dsimp only; unfold Eval.caught
      cases caughtErrorValue? env t cause with
      | none => rfl
      | some v => exact level_eq table bodies k u b _ ps ctx hb
  | .matchCause a b c, env, ps, ctx, h => by
    have ⟨hab, hc⟩ := Bool.and_eq_true_iff.mp h
    have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
    rw [level, Denote.denoteRowsB, ofRows_bind, level_eq table bodies k u a env ps ctx ha]
    congr 1; funext ex
    cases ex with
    | success v => exact level_eq table bodies k u b _ ps ctx hb
    | failure _ => exact level_eq table bodies k u c _ ps ctx hc
  | .onExit a b, env, ps, ctx, h => by
    have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    rw [level, Denote.denoteRowsB, ofRows_bind, level_eq table bodies k u a env ps ctx ha]
    congr 1; funext ex
    rw [ofRows_bind]
    exact congrArg (fun t : Tree => t.bind fun fex => done (Eval.restore ex fex)) (level_eq table bodies k u b _ ps ctx hb)
  | .exit a, env, ps, ctx, h => by
    rw [level, Denote.denoteRowsB, ofRows_bind, level_eq table bodies k u a env ps ctx h]; rfl
  | .select t d a b, env, ps, ctx, h => by
    have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    rw [level, Denote.denoteRowsB]
    unfold Eval.choose
    rcases (evalTerm env t).bind d.decide with _ | ⟨_ | _, bound⟩
    · rfl
    · exact level_eq table bodies k u b _ ps ctx hb
    · exact level_eq table bodies k u a _ ps ctx ha
  | .iterate _ i t s r b, env, ps, ctx, h => by
    rw [level, Denote.denoteRowsB]
    unfold Eval.term
    cases evalTerm env i with
    | none => rfl
    | some c => exact ofRows_loop (fun env' => level_eq table bodies k u b env' ps ctx h) env t s r k c
  | .perform op r, env, ps, ctx, h => by
    cases op with
    | external i =>
      show _ = ofRows (some <$> Denote.denoteRows table (.perform (.external i) r) env)
      rw [level, Denote.denoteRows]
      unfold Eval.term
      cases evalTerm env r with
      | none => rfl
      | some v =>
        dsimp only; unfold Eval.inTable
        by_cases hi : i < table.length
        · rw [ite_eq_left (by simpa only [Nat.blt_eq] using hi), dite_eq_left hi]; rfl
        · rw [ite_eq_right (by simpa only [Nat.blt_eq] using hi), dite_eq_right hi]; rfl
    | call _ | param _ | sleep | deferredAwait => cases h
    | scopeMake _ | refMake | refGet | refSet | refGetAndSet | refSetAndGet | deferredIsDone
    | deferredPoll | deferredSucceed | deferredFail | clockNow | deferredMakeOf _ _
    | refUpdateWith _ | refGetAndUpdateWith _ | refUpdateAndGetWith _ | refUpdateSomeWith _
    | refGetAndUpdateSomeWith _ | refUpdateSomeAndGetWith _ | refModifyWith _
    | refModifySomeWith _ =>
      exact level_sync table bodies k u _ r env ps ctx (by rw [NativeOp.row_kind]; rfl)
        (fun _ => nofun) (fun _ => nofun) (fun _ => nofun)
  | .gen _, _, _, _, h | .uninterruptible _, _, _, _, h | .interruptible _, _, _, _, h
  | .yieldNow _, _, _, _, h | .awaitFiber _ _, _, _, _, h | .withFiber _, _, _, _, h
  | .scoped _, _, _, _, h | .acquireRelease _ _, _, _, _, h | .provideLayer _ _ _, _, _, _, h
  | .service _, _, _, _, h | .provideService _ _ _, _, _, _, h | .restore _ _, _, _, _, h
  | .defs _ _ _ _, _, _, _, h | .invoke _ _ _, _, _, _, h | .provideContext _ _, _, _, _, h =>
    absurd h Bool.false_ne_true

/-- **On the row fragment with loops, the tree is `denoteRowsB`'s**, node for node, at every row
table and budget. A generator, a definition block, a call, a service and a context region are
outside. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem ofProgram_eq_denoteRowsB (table : RowTable) (k : Nat) (program : NativeEff)
    (h : Denote.LoopedRows program = true) :
    ofProgram table k program = ofRows (Denote.denoteRowsB table k program []) :=
  level_eq table _ k _ program [] [] _ h

/-! ## What follows -/

/-- **A run that is not cut is the run at every larger budget.** -/
theorem probe_stable {σ : Type} (table : RowTable) (host : Host σ) (state : σ)
    (program : NativeEff) {k k' : Nat} (hk : k ≤ k')
    (h : (probe table k host state program).stop.isCut = false) :
    probe table k' host state program = probe table k host state program :=
  runFrom_approx host (ofProgram_approx table hk program) _ _ _ h

/-- **A run that finishes or waits at a budget is unchanged at every larger budget.**
This follows from `ofProgram_approx`. It does not establish that every end of an interaction-tree meaning appears at some budget. -/
theorem settles_of_ends {σ : Type} (table : RowTable) (host : Host σ) (state : σ)
    (program : NativeEff) (k : Nat)
    (h : (probe table k host state program).stop.isCut = false) :
    ∃ k₀, k₀ ≤ k ∧ (probe table k₀ host state program).stop.isCut = false ∧
      ∀ j, k₀ ≤ j → probe table j host state program = probe table k₀ host state program :=
  ⟨k, Nat.le_refl k, h, fun _ hj => probe_stable table host state program hj h⟩

/-- **`settle` answers a real run**: the probe at the budget it names, which is not cut, and the
run at every larger budget too. -/
theorem settle_sound {σ : Type} (table : RowTable) (limit : Nat) (host : Host σ) (state : σ)
    (program : NativeEff) {k : Nat} {o : Outcome σ}
    (h : settle table limit host state program = some (k, o)) :
    o = probe table k host state program ∧ o.stop.isCut = false ∧
      ∀ j, k ≤ j → probe table j host state program = o := by
  unfold settle at h
  dsimp only at h
  split at h
  · cases h
  · rename_i k₁ _
    cases hc : (probe table k₁ host state program).stop.isCut with
    | true => simp only [hc, ite_true] at h; cases h
    | false =>
      simp only [hc, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, hc, fun j hj => probe_stable table host state program hj hc⟩

end Effect4.Run.Tree
