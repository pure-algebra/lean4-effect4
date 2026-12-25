import Effect4.Laws.Program.ControlTree.Equal
import Effect4.Laws.Program.CallChain

/-!
# The control tree at one fiber is the block meaning

`flat` reads a control tree at one fiber: store operations and host rows stay calls, a guard, a
finalizer, a context region and a loop run, and a definition call goes to a handler. Its budget
bounds the loops. An operation that needs scopes, masks or the scheduler is a cut, `none`, and
never an exit. `flatProgram` reads a whole program: a definition block gives the handler.

On the block fragment these readings are the block meaning, for a part (`flat_treeOf`, on
`BodyRows`) and for a whole block (`flatProgram_treeOf`, on `BlockRows`). `Run.h9_blocks` connects
the block meaning to a completed run. On the row fragment with loops, programs with one control
tree are equivalent under every host (`SameTree.effEquiv`).

Placement (`AGENTS.md`, five points), shared by the theorems below:

1. Concept `translation-simulation`: two folds of one program agree on a named fragment.
2. Questions: the claim `control-tree-blocks`, requirement R6, whose pointer is
   `flatProgram_treeOf`, with `flat_treeOf` its step at a part; and `SameTree.effEquiv`, a step of
   the claim `call-chain-equivalence`.
3. Reach: every row table, budget, context and environment, on `BlockRows`; for a part, every
   parameter list and call handler too, on `BodyRows`; `LoopedDataRows` for `effEquiv`.
4. Does not establish: any meaning for a scope, a mask, a layer, a generator or a second fiber.
   Those are cuts here. It says nothing of a machine by itself.
5. Unlocks: `SameTree.completed_blocks` (`src/Effect4/Laws/Api/ControlTreeRuns.lean`), and
   rewriting of programs under `EffEquiv`.
-/

set_option autoImplicit false

namespace Effect4.Program.Control

open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Denote Effect4.Program.Sched

variable {table : RowTable}

/-- A budgeted call tree over the stores and the host rows. -/
abbrev CallTree (table : RowTable) := Effects.Program (RowsSig table) (Option ExitV)

/-- The exit of a service read. -/
def serviceExit (ctx : Ctx) (key : ServiceKey) : ExitV :=
  match ctx.services.getV key with
  | some v => .success v
  | none => .failure (Cause.die (Defect.missingService key))

/-- **The reading of a tree at one fiber**: store operations and host rows stay calls, and control
is run. `none` is a cut, and never an exit: a loop with no budget left, or an operation that needs
a scope, a mask or the scheduler. -/
def flat (k : Nat) (params : List (ParamTreeB table))
    (call : Nat → Val → List (ParamTreeB table) → Ctx → CallTree table) :
    ControlTree table → Ctx → CallTree table
  | .done ex, _ => pure (some ex)
  | .call o g, ctx => .vis o fun a => flat k params call (g a) ctx
  | .ctl c b g, ctx =>
    thenOpt (match c, b with
      | .guard _, b => flat k params call (b ()) ctx
      | .ensuring, b => thenOpt (flat k params call (b none) ctx) fun ex =>
          thenOpt (flat k params call (b (some ex)) ctx) fun fex => pure (some (Exit.restoreAfterFinalizer ex (finVoid fex)))
      | .provide u, b => flat k params call (b ()) (provided u ctx)
      | .context, _ => pure (some (.success (Val.context ctx)))
      | .service key, _ => pure (some (serviceExit ctx key))
      | .loop h c, b => Option.join <$> iter (fun c =>
          loopStep (fun _ => flat k params call (b c) ctx) h.env h.test h.step h.result c) k c
      | .call j v n, b => call j v ((List.range n).map fun i ctx' w => flat k params call (b (i, w)) ctx') ctx
      | .param i v, _ => match params[i]? with | some f => f ctx v | none => pure (some badShapeExit)
      | _, _ => pure none) fun ex => flat k params call (g ex) ctx

variable (k : Nat) (params : List (ParamTreeB table))
  (call : Nat → Val → List (ParamTreeB table) → Ctx → CallTree table)

/-- Right unit of sequencing over cuts. Consumer: `flat_treeOf`. -/
theorem thenOpt_done (p : CallTree table) : thenOpt p (fun ex => pure (some ex)) = p := by
  unfold thenOpt
  conv => rhs; rw [← bind_pure p]
  congr 1; funext o; cases o <;> rfl

/-- Associativity of sequencing over cuts. Consumer: `flat_bind`. -/
theorem thenOpt_assoc (p : CallTree table) (f g : ExitV → CallTree table) :
    thenOpt (thenOpt p f) g = thenOpt p fun ex => thenOpt (f ex) g := by
  unfold thenOpt
  rw [bind_assoc]
  congr 1; funext o; cases o <;> rfl

/-- The reading of a sequence is the sequence of the readings. Consumer: `flat_treeOf`. -/
theorem flat_bind (t : ControlTree table) (f : ExitV → ControlTree table) (ctx : Ctx) :
    flat k params call (t.bind f) ctx =
      thenOpt (flat k params call t ctx) fun ex => flat k params call (f ex) ctx := by
  induction t generalizing ctx with
  | done ex => rfl
  | call o g ih => exact congrArg (Effects.Program.vis o) (funext fun a => ih a ctx)
  | ctl c b g _ ih =>
    cases c <;> (
      refine Eq.trans ?_ (thenOpt_assoc _ _ _).symm
      exact congrArg (thenOpt _) (funext fun ex => ih ex ctx))

/-- A guard reads as its body, then what follows. Consumer: `flat_treeOf`. -/
theorem flat_guarded (kind : GuardKind) (b : ControlTree table) (f : ExitV → ControlTree table) (ctx : Ctx) :
    flat k params call (guarded kind b f) ctx =
      thenOpt (flat k params call b ctx) fun ex => flat k params call (f ex) ctx := by
  cases b <;> rfl

/-- A term's value, read. Consumer: `flat_treeOf`. -/
theorem flat_withValue (o : Option Val) (f : Val → ControlTree table) (ctx : Ctx) :
    flat k params call (withValue o f) ctx =
      match o with
      | some v => flat k params call (f v) ctx
      | none => pure (some badShapeExit) := by
  cases o <;> rfl

/-- The block meaning of a program at one budget, parameter list and call handler. -/
abbrev blockRead (e : NativeEff) := cata_eff (blockAlgB table k params call) e

/-- The program arguments of a call agree: as many trees as block meanings, and each tree reads as
the block meaning at its index. -/
def ArgsOk (es : Effs NativeOp) : Prop :=
  (cata_effs (treeAlg table) es).2.length = (cata_effs (blockAlgB table k params call) es).length ∧
  ∀ (i : Nat) (d : TreeAt table) (m : TreeB table), (cata_effs (treeAlg table) es).2[i]? = some d →
    (cata_effs (blockAlgB table k params call) es)[i]? = some m → ∀ env ctx, flat k params call (d env) ctx = m ctx env

/-- The handler of a call receives the same argument readings from both folds. Consumer:
`flat_treeOf` at an invocation. -/
theorem args_eq {es : Effs NativeOp} (h : ArgsOk k params call es) (env : List Val) :
    ((List.range (cata_effs (treeAlg table) es).2.length).map fun i ctx' w =>
        flat k params call (nthTree (cata_effs (treeAlg table) es).2 i (env ++ [w])) ctx') =
      (cata_effs (blockAlgB table k params call) es).map fun a ctx' w => a ctx' (env ++ [w]) := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_map, List.length_range]; exact h.1
  · intro i h1 h2
    rw [List.length_map, List.length_range] at h1
    have h3 : i < (cata_effs (blockAlgB table k params call) es).length := h.1 ▸ h1
    rw [List.getElem_map, List.getElem_map, List.getElem_range]
    funext ctx' w
    unfold nthTree
    rw [List.getElem?_eq_getElem h1]
    exact h.2 i _ _ (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h3) _ _

/-- One round of a loop reads its body at one environment alone. Consumer: `flat_treeOf` at a
loop. -/
theorem loopStep_at (b : List Val → CallTree table) (env : List Val) (t s r : Term) (c : Val)
    {p : CallTree table} (h : p = b (env ++ [c])) : loopStep (fun _ => p) env t s r c = loopStep b env t s r c := by
  subst h; rfl

mutual
/-- **Fusion**: on the block fragment, the reading of a control tree at one fiber is the block
meaning. Loops, calls, program arguments, services, contexts and host rows are covered. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem flat_treeOf : ∀ (e : NativeEff), BodyRows table e = true → ∀ (env : List Val) (ctx : Ctx),
    flat k params call (treeOf table e env) ctx = cata_eff (blockAlgB table k params call) e ctx env
  | .succeed t, _, env, ctx => by
    show flat k params call (withValue (evalTerm env t) _) ctx = some <$> pure _
    cases evalTerm env t <;> rfl
  | .fail t, _, env, ctx => by
    show flat k params call (withValue (evalTerm env t) _) ctx = some <$> pure _
    cases evalTerm env t <;> rfl
  | .failCause t, _, env, ctx => by
    show flat k params call (.done _) ctx = some <$> pure _
    cases causeOf env t <;> rfl
  | .sync t, _, env, ctx => rfl
  | .suspend b, h, env, ctx => flat_treeOf b h env ctx
  | .bind a b, h, env, ctx => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    show flat k params call (ControlTree.bind (treeOf table a env) _) ctx = thenOpt (blockRead k params call a ctx env) _
    rw [flat_bind, flat_treeOf a ha]
    congr 1; funext ex
    cases ex with
    | success v => exact flat_treeOf b hb _ ctx
    | failure c => rfl
  | .catchCause a b, h, env, ctx => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    show flat k params call (guarded .onFailure (treeOf table a env) _) ctx = thenOpt (blockRead k params call a ctx env) _
    rw [flat_guarded, flat_treeOf a ha]
    congr 1; funext ex
    cases ex with
    | success v => rfl
    | failure c => exact flat_treeOf b hb _ ctx
  | .catchIf t a b, h, env, ctx => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    show flat k params call (guarded .onFailure (treeOf table a env) _) ctx = thenOpt (blockRead k params call a ctx env) _
    rw [flat_guarded, flat_treeOf a ha]
    congr 1; funext ex
    cases ex with
    | success v => rfl
    | failure c =>
      show flat k params call (match caughtErrorValue? env t c with | some v => treeOf table b (env ++ [v]) | none => .done (.failure c)) ctx =
        match caughtErrorValue? env t c with | some v => cata_eff (blockAlgB table k params call) b ctx (env ++ [v]) | none => pure (some (.failure c))
      cases caughtErrorValue? env t c with
      | none => rfl
      | some v => exact flat_treeOf b hb _ ctx
  | .matchCause a b c, h, env, ctx => by
    obtain ⟨hab, hc⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
    show flat k params call (guarded .all (treeOf table a env) _) ctx = thenOpt (blockRead k params call a ctx env) _
    rw [flat_guarded, flat_treeOf a ha]
    congr 1; funext ex
    cases ex with
    | success v => exact flat_treeOf b hb _ ctx
    | failure e => exact flat_treeOf c hc _ ctx
  | .onExit a b, h, env, ctx => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    show thenOpt (thenOpt (flat k params call (treeOf table a env) ctx) _) (fun ex => pure (some ex)) = thenOpt (blockRead k params call a ctx env) _
    rw [thenOpt_done, flat_treeOf a ha]
    congr 1; funext ex
    show thenOpt (flat k params call (treeOf table b _) ctx) _ = _
    rw [flat_treeOf b hb]
  | .exit a, h, env, ctx => by
    show flat k params call (guarded .all (treeOf table a env) _) ctx = thenOpt (blockRead k params call a ctx env) _
    rw [flat_guarded, flat_treeOf a h]; rfl
  | .select t d a b, h, env, ctx => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    show flat k params call (match (evalTerm env t).bind d.decide with
      | some (true, bound) => treeOf table a (env ++ bound.toList) | some (false, bound) => treeOf table b (env ++ bound.toList)
      | none => .done badShapeExit) ctx = (match (evalTerm env t).bind d.decide with
      | some (true, bound) => cata_eff (blockAlgB table k params call) a ctx (env ++ bound.toList)
      | some (false, bound) => cata_eff (blockAlgB table k params call) b ctx (env ++ bound.toList)
      | none => pure (some badShapeExit))
    rcases (evalTerm env t).bind d.decide with _ | ⟨_ | _, bound⟩
    · rfl
    · exact flat_treeOf b hb _ ctx
    · exact flat_treeOf a ha _ ctx
  | .iterate ty i t s r a, h, env, ctx => by
    show flat k params call (withValue (evalTerm env i) _) ctx = match evalTerm env i with
      | some c => Option.join <$> iter (loopStep (cata_eff (blockAlgB table k params call) a ctx) env t s r) k c
      | none => pure (some badShapeExit)
    rw [flat_withValue]
    cases evalTerm env i with
    | none => rfl
    | some c =>
      show thenOpt (Option.join <$> iter _ k c) (fun ex => pure (some ex)) = Option.join <$> iter _ k c
      rw [thenOpt_done]
      congr 1
      refine iter_congr _ _ (fun c => ?_) k c
      exact loopStep_at _ env t s r c (flat_treeOf a h _ ctx)
  | .perform op r, h, env, ctx => by
    cases op with
    | call j =>
      show flat k params call (withValue (evalTerm env r) _) ctx = match evalTerm env r with
        | some v => call j v [] ctx | none => pure (some badShapeExit)
      rw [flat_withValue]
      cases evalTerm env r with
      | none => rfl
      | some v => exact thenOpt_done _
    | param j =>
      show flat k params call (withValue (evalTerm env r) _) ctx = match evalTerm env r, params[j]? with
        | some w, some f => f ctx w | _, _ => pure (some badShapeExit)
      rw [flat_withValue]
      cases evalTerm env r with
      | none => rfl
      | some v =>
        show thenOpt (match params[j]? with | some f => f ctx v | none => pure (some badShapeExit)) (fun ex => pure (some ex)) = _
        rw [thenOpt_done]
        cases params[j]? <;> rfl
    | external j =>
      have hj : j < table.length := lt_of_dataRow h
      show flat k params call (withValue (evalTerm env r) _) ctx = some <$> (match evalTerm env r with
        | some v => if h : j < table.length then rowCall table ⟨j, h⟩ v else pure outsideExit | none => pure badShapeExit)
      rw [flat_withValue]
      cases evalTerm env r with
      | none => rfl
      | some v =>
        show flat k params call (if h : j < table.length then _ else _) ctx = some <$> (if h : j < table.length then _ else _)
        rw [dite_eq_left hj, dite_eq_left hj]; rfl
    | deferredAwait => exact absurd h Bool.false_ne_true
    | sleep => exact absurd h Bool.false_ne_true
    | scopeMake st =>
      cases st
      all_goals
        show flat k params call (match (evalTerm env r).bind _ with
          | some o => ControlTree.call (.inl o) fun v => .done (.success v) | none => .done badShapeExit) ctx =
          some <$> (match (evalTerm env r).bind _ with
          | some o => Effects.Program.vis (.inl o) fun v => pure (Exit.success v) | none => pure badShapeExit)
        cases (evalTerm env r).bind _ <;> rfl
    | _ =>
      show flat k params call (match (evalTerm env r).bind _ with
        | some o => ControlTree.call (.inl o) fun v => .done (.success v) | none => .done badShapeExit) ctx =
        some <$> (match (evalTerm env r).bind _ with
        | some o => Effects.Program.vis (.inl o) fun v => pure (Exit.success v) | none => pure badShapeExit)
      cases (evalTerm env r).bind _ <;> rfl
  | .withFiber a, h, env, ctx => by
    cases a with
    | context ks => rfl
    | _ => exact absurd h Bool.false_ne_true
  | .service key, _, env, ctx => by
    show thenOpt (pure (some (serviceExit ctx key))) _ = match ctx.services.getV key with
      | some v => pure (some (.success v)) | none => pure (some (.failure (Cause.die (Defect.missingService key))))
    unfold serviceExit
    cases ctx.services.getV key <;> rfl
  | .provideService key t b, h, env, ctx => by
    show flat k params call (withValue (evalTerm env t) _) ctx = match evalTerm env t with
      | some v => cata_eff (blockAlgB table k params call) b (provided (.provideService key v) ctx) env
      | none => pure (some badShapeExit)
    rw [flat_withValue]
    cases evalTerm env t with
    | none => rfl
    | some v =>
      show thenOpt (flat k params call (treeOf table b env) _) (fun ex => pure (some ex)) = _
      rw [thenOpt_done]; exact flat_treeOf b h env _
  | .provideContext t b, h, env, ctx => by
    show flat k params call (match (evalTerm env t).bind Val.context? with
      | some c => node (.provide (.provide c.services)) fun _ => treeOf table b env | none => .done badShapeExit) ctx =
      match (evalTerm env t).bind Val.context? with
      | some built => cata_eff (blockAlgB table k params call) b (provided (.provide built.services) ctx) env
      | none => pure (some badShapeExit)
    cases (evalTerm env t).bind Val.context? with
    | none => rfl
    | some v =>
      show thenOpt (flat k params call (treeOf table b env) _) (fun ex => pure (some ex)) = _
      rw [thenOpt_done]; exact flat_treeOf b h env _
  | .invoke j t args, h, env, ctx => by
    have ha := flat_args args h
    show flat k params call (withValue (evalTerm env t) _) ctx = match evalTerm env t with
      | some v => call j v ((cata_effs (blockAlgB table k params call) args).map fun a ctx' w => a ctx' (env ++ [w])) ctx
      | none => pure (some badShapeExit)
    rw [flat_withValue]
    cases evalTerm env t with
    | none => rfl
    | some v =>
      show thenOpt (call j v _ ctx) (fun ex => pure (some ex)) = _
      rw [thenOpt_done, ← args_eq k params call ha env]
  | .gen _, h, _, _ | .uninterruptible _, h, _, _ | .interruptible _, h, _, _ | .yieldNow _, h, _, _
  | .awaitFiber _ _, h, _, _ | .scoped _, h, _, _ | .acquireRelease _ _, h, _, _
  | .provideLayer _ _ _, h, _, _ | .restore _ _, h, _, _ | .defs _ _ _ _, h, _, _ => absurd h Bool.false_ne_true
/-- The program arguments of a call agree. Consumer: `flat_treeOf` at an invocation. -/
theorem flat_args : ∀ (es : Effs NativeOp), cata_effs (bodyRowsAlg table) es = true → ArgsOk k params call es
  | .nil, _ => ⟨rfl, fun i d m hd _ => by cases i <;> cases hd⟩
  | .cons a es, h => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    have ih := flat_args es hb
    refine ⟨congrArg (· + 1) ih.1, fun i d m hd hm env ctx => ?_⟩
    cases i with
    | zero => cases hd; cases hm; exact flat_treeOf a ha env ctx
    | succ i => exact ih.2 i d m hd hm env ctx
end

/-! ## A definition block -/

/-- **The reading of a definition block at one fiber.** A call of definition `i` enters its tree
with the request alone, with its program arguments and with one unit less of the budget. -/
def flatBlock (bodies : Nat → Val → ControlTree table) :
    Nat → List (ParamTreeB table) → ControlTree table → Ctx → CallTree table
  | 0, params => flat 0 params fun _ _ _ _ => pure none
  | k + 1, params => flat (k + 1) params fun i v args ctx => flatBlock bodies k args (bodies i v) ctx

/-- **The reading of a whole program at one fiber**: a definition block reads its main program with
its bodies, and any other program has no definition to call. -/
def flatProgram (k : Nat) : ControlTree table → Ctx → CallTree table
  | .ctl (.block _ _ _) body _ => flatBlock (fun i v => body (some (i, [v]))) k [] (body none)
  | tree => flatBlock (fun _ _ => .done badShapeExit) k [] tree

/-- The reading of a block's main program and of its bodies is the block meaning. Consumer:
`flatProgram_treeOf`. -/
theorem flatBlock_treeOf (bodies : List NativeEff) (hb : ∀ b ∈ bodies, BodyRows table b = true) :
    ∀ (k : Nat) (params : List (ParamTreeB table)) (e : NativeEff), BodyRows table e = true →
      ∀ ctx env, flatBlock (fun i v => nthTree (bodies.map (treeOf table)) i [v]) k params
        (treeOf table e env) ctx = denoteBlockB table bodies k params e ctx env
  | 0, params, e, he, ctx, env => flat_treeOf 0 params _ e he env ctx
  | k + 1, params, e, he, ctx, env => by
    have handler : (fun (i : Nat) (v : Val) (args : List (ParamTreeB table)) (ctx : Ctx) =>
          flatBlock (fun i v => nthTree (bodies.map (treeOf table)) i [v]) k args
            (nthTree (bodies.map (treeOf table)) i [v]) ctx) =
        fun i v args ctx => match bodies[i]? with
          | some body => denoteBlockB table bodies k args body ctx [v]
          | none => pure (some badShapeExit) := by
      funext i v args ctx
      unfold nthTree
      rw [List.getElem?_map]
      cases found : bodies[i]? with
      | none => cases k <;> rfl
      | some b => exact flatBlock_treeOf bodies hb k args b (hb b (List.mem_of_getElem? found)) ctx [v]
    show flat (k + 1) params _ (treeOf table e env) ctx = _
    rw [handler]
    exact flat_treeOf (k + 1) params _ e he env ctx

/-- The trees of a program list are the trees of its programs. Consumer: `flatProgram_treeOf`. -/
theorem treesOf_eq_map : ∀ es : Effs NativeOp, treesOf table es = es.toList.map (treeOf table)
  | .nil => rfl
  | .cons e es => congrArg (treeOf table e :: ·) (treesOf_eq_map es)

/-- **The control tree of a definition block, read at one fiber, is its block meaning**, at every
budget, context and environment. `Run.h9_blocks` connects that meaning to a completed run. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem flatProgram_treeOf : ∀ {e : NativeEff}, BlockRows table e = true →
    ∀ (k : Nat) (ctx : Ctx) (env : List Val),
      flatProgram k (treeOf table e env) ctx = denoteBlockB table (bodiesOf e) k [] e ctx env
  | .defs ds bodies main .nil, h, k, ctx, env => by
    have hb := bodiesOf_blockRows table (.defs ds bodies main .nil) h
    have hm : BodyRows table main = true := (Bool.and_eq_true_iff.mp h).2
    show flatBlock (fun i v => nthTree (treesOf table bodies) i [v]) k [] (treeOf table main env) ctx = _
    rw [treesOf_eq_map]
    refine (flatBlock_treeOf bodies.toList hb k [] main hm ctx env).trans ?_
    cases k <;> rfl
  | .defs _ _ _ (.cons _ _), h, _, _, _ => absurd h Bool.false_ne_true
  | .succeed _, h, _, _, _ | .fail _, h, _, _, _ | .failCause _, h, _, _, _ | .sync _, h, _, _, _
  | .suspend _, h, _, _, _ | .perform _ _, h, _, _, _ | .bind _ _, h, _, _, _ | .gen _, h, _, _, _
  | .catchCause _ _, h, _, _, _ | .matchCause _ _ _, h, _, _, _ | .onExit _ _, h, _, _, _
  | .exit _, h, _, _, _ | .uninterruptible _, h, _, _, _ | .interruptible _, h, _, _, _
  | .yieldNow _, h, _, _, _ | .awaitFiber _ _, h, _, _, _ | .withFiber _, h, _, _, _
  | .scoped _, h, _, _, _ | .acquireRelease _ _, h, _, _, _ | .provideLayer _ _ _, h, _, _, _
  | .service _, h, _, _, _ | .provideService _ _ _, h, _, _, _ | .catchIf _ _ _, h, _, _, _
  | .select _ _ _ _, h, _, _, _ | .iterate _ _ _ _ _ _, h, _, _, _ | .restore _ _, h, _, _, _
  | .invoke _ _ _, h, _, _, _ | .provideContext _ _, h, _, _, _ => absurd h Bool.false_ne_true

/-- Two definition blocks with one control tree have one block meaning, at every budget, context
and environment. Consumer: `SameTree.completed_blocks`. -/
theorem SameTree.wholeBlock {a b : NativeEff} (h : SameTree table a b)
    (ha : BlockRows table a = true) (hb : BlockRows table b = true) (k : Nat) (ctx : Ctx)
    (env : List Val) :
    denoteBlockB table (bodiesOf a) k [] a ctx env = denoteBlockB table (bodiesOf b) k [] b ctx env := by
  rw [← flatProgram_treeOf ha, ← flatProgram_treeOf hb, show treeOf table a = treeOf table b from h]

/-- **Two programs of the block fragment (`BodyRows`) with one control tree have one block meaning**,
at every budget, call handler, parameter list, context and environment. -/
theorem SameTree.block {a b : NativeEff} (h : SameTree table a b) (ha : BodyRows table a = true)
    (hb : BodyRows table b = true) :
    cata_eff (blockAlgB table k params call) a = cata_eff (blockAlgB table k params call) b := by
  funext ctx env
  rw [← flat_treeOf k params call a ha env ctx, ← flat_treeOf k params call b hb env ctx,
    show treeOf table a = treeOf table b from h]

/-- The block fragment holds the row fragment with loops. Consumer: `SameTree.effEquiv`. -/
theorem bodyRows_of_loopedDataRows :
    ∀ e : NativeEff, LoopedDataRows table e = true → BodyRows table e = true
  | .succeed _, _ | .fail _, _ | .failCause _, _ | .sync _, _ => rfl
  | .suspend b, h | .exit b, h | .iterate _ _ _ _ _ b, h => bodyRows_of_loopedDataRows b h
  | .perform op _, h => by
    cases op with
    | call _ => exact absurd h Bool.false_ne_true
    | param _ => exact absurd h Bool.false_ne_true
    | _ => exact h
  | .bind a b, h | .catchCause a b, h | .onExit a b, h | .catchIf _ a b, h | .select _ _ a b, h => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨bodyRows_of_loopedDataRows a ha, bodyRows_of_loopedDataRows b hb⟩
  | .matchCause a b c, h => by
    obtain ⟨hab, hc⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨bodyRows_of_loopedDataRows a ha, bodyRows_of_loopedDataRows b hb⟩, bodyRows_of_loopedDataRows c hc⟩
  | .gen _, h | .uninterruptible _, h | .interruptible _, h | .yieldNow _, h
  | .awaitFiber _ _, h | .withFiber _, h | .scoped _, h | .acquireRelease _ _, h
  | .provideLayer _ _ _, h | .service _, h | .provideService _ _ _, h
  | .restore _ _, h | .defs _ _ _ _, h | .invoke _ _ _, h | .provideContext _ _, h =>
    absurd h Bool.false_ne_true

/-- **Programs with one control tree are equivalent** under every host, at each environment
(`EffEquiv`), on the row fragment with loops. With `SameTree.replaceAt` it rewrites a part of a
program and keeps every outcome that a host can observe. The converse fails: `EffEquiv` relates
a loop that never turns and its result. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem SameTree.effEquiv {a b : NativeEff} (h : SameTree table a b)
    (ha : LoopedDataRows table a = true) (hb : LoopedDataRows table b = true) :
    EffEquiv table a b := by
  have same (k : Nat) : denoteRowsB table k a = denoteRowsB table k b := by
    have read (e : NativeEff) (he : LoopedDataRows table e = true) :=
      cata_blockAlgB_loopedDataRows table k [] (fun _ _ _ _ => pure none) default e he
    rw [← read a ha, ← read b hb]
    exact congrFun (h.block k [] _ (bodyRows_of_loopedDataRows a ha) (bodyRows_of_loopedDataRows b hb)) _
  exact ⟨ha, hb, fun env => Chain.Equiv.of_eq (Chain.ext fun k => congrFun (same k) env)⟩

end Effect4.Program.Control
