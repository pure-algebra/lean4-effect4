import Effect4.Laws.Program.ControlTree.OneFiber
import Effect4.Laws.Program.FragmentBlock
import Effect4.Laws.Program.Agreement

/-!
# The meaning of a definition block at a budget

Concept: translation-simulation. Claims: rows-block-host (R6), block-handler-monotone and
block-handler-unfolds (R10). Decisions row 379 fixes the meaning and its observation.
The block meaning is the control tree, read at one fiber (`denoteBlockB`, over `flat`). It holds no
fold of its own. Each program form has one equation below, and the agreement reads no other fact.
Calls consume budget; argument closures retain the caller's budget.
A budget cut is `none`; an unanswered host call remains the outer frontier of `hostRunBlockB`.
These laws serve block agreement and the cached application claim. They establish no machine
progress.
-/

set_option autoImplicit false

namespace Effect4.Program.Denote

open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Control

/-- Rename each operation through the identity algebra. The cache uses this fold for parameter rows. -/
def mapOps (f : NativeOp → NativeOp) : NativeEff → NativeEff :=
  cata_eff { EffAlgebra.id NativeOp with eff_perform := fun op r => .perform (f op) r }

/-- Read the declarations, bodies and main program from a root definition block. -/
def blockOf? : NativeEff → Option (List DefDecl × List NativeEff × NativeEff)
  | .defs decls bodies main _ => some (decls, bodies.toList, main)
  | _ => none

/-- The tree of definition `j` at its request, for a definition that the block holds. -/
def definitions (table : RowTable) (bodies : List NativeEff) (j : Nat) (v : Val) :
    ControlTree table :=
  nthTree (bodies.map (treeOf table)) j [v]

/-- **The meaning of a program of a block at a budget**: its control tree, read at one fiber, with
the block's definitions, its lexical program parameters and the current context. -/
def denoteBlockB (table : RowTable) (bodies : List NativeEff) (k : Nat)
    (params : List (ParamTreeB table)) (e : NativeEff) (here : Ambient) (env : List Val) :
    CallTree table :=
  flatBlock (definitions table bodies) k params (treeOf table e env) here

/-- The host observes an exit or budget cut, the stores and its own state. -/
def hostRunBlockB {σ : Type} {table : RowTable} (host : Effects.Comodel (RowSig table) σ)
    (bodies : List NativeEff) (k : Nat) (params : List (ParamTreeB table))
    (e : NativeEff) (here : Ambient) (env : List Val) (s : Stores) (st : σ) :
    Option (Option ExitV × (Stores × σ)) :=
  runRowsH host (denoteBlockB table bodies k params e here env) s st

/-! ## One equation for each program form

Consumers: the arms of `compilesBlk` (`src/Effect4/Laws/Program/Agreement/Blocks.lean`), R6, and the
connection to the row fragment below. -/

section equations

variable (table : RowTable) (bodies : List NativeEff) (k : Nat) (params : List (ParamTreeB table))
  (a b c : NativeEff) (here : Ambient) (env : List Val)

theorem denoteBlockB_suspend : denoteBlockB table bodies k params (.suspend a) here env =
    denoteBlockB table bodies k params a here env := rfl

/-- Sequencing retains the outer context and propagates cuts. -/
@[semantics "translation-simulation" (requirement := R10)]
theorem denoteBlockB_bind : denoteBlockB table bodies k params (.bind a b) here env =
    thenOpt (denoteBlockB table bodies k params a here env) (fun ex => match ex with
      | .success v => denoteBlockB table bodies k params b here (env ++ [v])
      | .failure cause => pure (some (.failure cause))) :=
  (flat_bind k params _ (treeOf table a env) _ here).trans
    (congrArg _ (funext fun ex => by cases ex <;> rfl))

theorem denoteBlockB_catchCause : denoteBlockB table bodies k params (.catchCause a b) here env =
    thenOpt (denoteBlockB table bodies k params a here env) (fun
      | .success v => pure (some (.success v))
      | .failure cause => denoteBlockB table bodies k params b here (env ++ [Val.exitErr cause])) :=
  (flat_guarded k params _ .onFailure (treeOf table a env) _ here).trans
    (congrArg _ (funext fun ex => by cases ex <;> rfl))

theorem denoteBlockB_catchIf (t : Term) :
    denoteBlockB table bodies k params (.catchIf t a b) here env =
      thenOpt (denoteBlockB table bodies k params a here env) (fun
        | .success v => pure (some (.success v))
        | .failure cause => match caughtErrorValue? env t cause with
          | some value => denoteBlockB table bodies k params b here (env ++ [value])
          | none => pure (some (.failure cause))) := by
  refine (flat_guarded k params _ .onFailure (treeOf table a env) _ here).trans
    (congrArg _ (funext fun ex => ?_))
  cases ex with
  | success v => rfl
  | failure cause => dsimp only; cases caughtErrorValue? env t cause <;> rfl

theorem denoteBlockB_matchCause : denoteBlockB table bodies k params (.matchCause a b c) here env =
    thenOpt (denoteBlockB table bodies k params a here env) (fun
      | .success v => denoteBlockB table bodies k params b here (env ++ [v])
      | .failure cause => denoteBlockB table bodies k params c here (env ++ [Val.exitErr cause])) :=
  (flat_guarded k params _ .all (treeOf table a env) _ here).trans
    (congrArg _ (funext fun ex => by cases ex <;> rfl))

theorem denoteBlockB_onExit : denoteBlockB table bodies k params (.onExit a b) here env =
    thenOpt (denoteBlockB table bodies k params a here env) (fun ex =>
      thenOpt (denoteBlockB table bodies k params b (here.withMask false)
        (env ++ [reifyExitVal ex])) fun fex =>
        pure (some (Exit.restoreAfterFinalizer ex (finVoid fex)))) :=
  thenOpt_done _

/-- A mask runs its body under its flag, and changes nothing else. -/
theorem denoteBlockB_uninterruptible :
    denoteBlockB table bodies k params (.uninterruptible a) here env =
      denoteBlockB table bodies k params a (here.withMask false) env := thenOpt_done _

theorem denoteBlockB_interruptible :
    denoteBlockB table bodies k params (.interruptible a) here env =
      denoteBlockB table bodies k params a (here.withMask true) env := thenOpt_done _

/-- A restore site with a saved `true` is a mask. With a saved `false` it is its body. -/
theorem denoteBlockB_restore (saved : Term) :
    denoteBlockB table bodies k params (.restore saved a) here env =
      match (evalTerm env saved).bind Val.savedMask? with
      | some true => denoteBlockB table bodies k params a (here.withMask true) env
      | some false => denoteBlockB table bodies k params a here env
      | none => pure (some badShapeExit) := by
  change flat k params _ (match (evalTerm env saved).bind Val.savedMask? with
    | some true => _ | some false => _ | none => _) here = _
  rcases (evalTerm env saved).bind Val.savedMask? with _ | _ | _
  · rfl
  · rfl
  · exact thenOpt_done _

/-- The one program form that observes the mask flag. -/
theorem denoteBlockB_getInterruptible :
    denoteBlockB table bodies k params (.withFiber .getInterruptible) here env =
      pure (some (.success (Val.savedMask here.interruptible))) := rfl

/-- Reifying an exit sequences its body without running through a budget cut. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem denoteBlockB_exit : denoteBlockB table bodies k params (.exit a) here env =
    thenOpt (denoteBlockB table bodies k params a here env)
      (fun ex => pure (some (.success (reifyExitVal ex)))) :=
  flat_guarded k params _ .all (treeOf table a env) _ here

theorem denoteBlockB_select (t : Term) (d : Decision) :
    denoteBlockB table bodies k params (.select t d a b) here env =
      match (evalTerm env t).bind d.decide with
      | some (true, bound) => denoteBlockB table bodies k params a here (env ++ bound.toList)
      | some (false, bound) => denoteBlockB table bodies k params b here (env ++ bound.toList)
      | none => pure (some badShapeExit) := by
  change flat k params _ (match (evalTerm env t).bind d.decide with
    | some (true, bound) => _ | some (false, bound) => _ | none => _) here = _
  rcases (evalTerm env t).bind d.decide with _ | ⟨_ | _, bound⟩ <;> rfl

theorem denoteBlockB_iterate (ty : Option Ty) (init test step result : Term) :
    denoteBlockB table bodies k params (.iterate ty init test step result a) here env =
      match evalTerm env init with
      | some c => turns ⟨env, test, step, result⟩
          (fun c => denoteBlockB table bodies k params a here (env ++ [c])) k c
      | none => pure (some badShapeExit) := by
  refine (flat_withValue k params _ (evalTerm env init) _ here).trans ?_
  cases evalTerm env init with
  | none => rfl
  | some c => exact thenOpt_done _

/-- The meaning of a call of the host's or of the stores. -/
theorem denoteBlockB_perform {op : NativeOp} {r : Term}
    (h : LoopedDataRows table (.perform op r) = true) :
    denoteBlockB table bodies k params (.perform op r) here env =
      some <$> denoteRows table (.perform op r) env := by
  cases op with
  | call j => exact absurd h Bool.false_ne_true
  | param j => exact absurd h Bool.false_ne_true
  | external j =>
    have hj : j < table.length := lt_of_dataRow h
    refine (flat_withValue k params _ (evalTerm env r) _ here).trans ?_
    change _ = some <$> (match evalTerm env r with
      | some v => if h : j < table.length then rowCall table ⟨j, h⟩ v else pure outsideExit
      | none => pure badShapeExit)
    cases evalTerm env r with
    | none => rfl
    | some v =>
      change flat k params _ (if h : j < table.length then _ else _) here =
        some <$> (if h : j < table.length then _ else _)
      rw [dite_eq_left hj, dite_eq_left hj]
      rfl
  | deferredAwait => exact absurd h Bool.false_ne_true
  | sleep => exact absurd h Bool.false_ne_true
  | scopeMake strategy =>
    cases strategy
    all_goals
      change flat k params _ (match (evalTerm env r).bind _ with
        | some o => ControlTree.call (.inl o) fun v => .done (.success v)
        | none => .done badShapeExit) here = some <$> (match (evalTerm env r).bind _ with
        | some o => Effects.Program.vis (.inl o) fun v => pure (Exit.success v)
        | none => pure badShapeExit)
      cases (evalTerm env r).bind _ <;> rfl
  | _ =>
    change flat k params _ (match (evalTerm env r).bind _ with
      | some o => ControlTree.call (.inl o) fun v => .done (.success v)
      | none => .done badShapeExit) here = some <$> (match (evalTerm env r).bind _ with
      | some o => Effects.Program.vis (.inl o) fun v => pure (Exit.success v)
      | none => pure badShapeExit)
    cases (evalTerm env r).bind _ <;> rfl

/-- A present parameter reads the current context at every budget. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem denoteBlockB_param (j : Nat) (r : Term) :
    denoteBlockB table bodies k params (.perform (.param j) r) here env =
      match evalTerm env r, params[j]? with
      | some w, some f => f here w
      | _, _ => pure (some badShapeExit) := by
  refine (flat_withValue k params _ (evalTerm env r) _ here).trans ?_
  cases evalTerm env r with
  | none => rfl
  | some w => exact (thenOpt_done _).trans (by cases params[j]? <;> rfl)

theorem denoteBlockB_call_zero (j : Nat) (r : Term) :
    denoteBlockB table bodies 0 params (.perform (.call j) r) here env =
      match evalTerm env r with
      | some _ => pure none
      | none => pure (some badShapeExit) := by
  refine (flat_withValue 0 params _ (evalTerm env r) _ here).trans ?_
  cases evalTerm env r <;> rfl

/-- What a definition's tree reads as, for a definition that the block holds and for one that it
does not hold. -/
theorem flat_definitions (j : Nat) (v : Val) :
    flat k params (calls (definitions table bodies) k) (definitions table bodies j v) here =
      match bodies[j]? with
      | some body => denoteBlockB table bodies k params body here [v]
      | none => pure (some badShapeExit) := by
  conv => lhs; arg 4; unfold definitions nthTree
  rw [List.getElem?_map]
  cases bodies[j]? <;> rfl

theorem denoteBlockB_call_succ (j : Nat) (r : Term) :
    denoteBlockB table bodies (k + 1) params (.perform (.call j) r) here env =
      match evalTerm env r with
      | some v => match bodies[j]? with
        | some body => denoteBlockB table bodies k [] body here [v]
        | none => pure (some badShapeExit)
      | none => pure (some badShapeExit) := by
  refine (flat_withValue (k + 1) params _ (evalTerm env r) _ here).trans ?_
  cases evalTerm env r with
  | none => rfl
  | some v => exact (thenOpt_done _).trans (flat_definitions table bodies k [] here j v)

theorem denoteBlockB_invoke_zero (j : Nat) (r : Term) (args : Effs NativeOp) :
    denoteBlockB table bodies 0 params (.invoke j r args) here env =
      match evalTerm env r with
      | some _ => pure none
      | none => pure (some badShapeExit) := by
  refine (flat_withValue 0 params _ (evalTerm env r) _ here).trans ?_
  cases evalTerm env r <;> rfl

/-- An invocation at a positive budget, with a malformed request and a missing body included. -/
theorem denoteBlockB_invoke_succ (j : Nat) (r : Term) (args : Effs NativeOp) :
    denoteBlockB table bodies (k + 1) params (.invoke j r args) here env =
      match evalTerm env r with
      | some v => match bodies[j]? with
        | some body => denoteBlockB table bodies k (args.toList.map fun arg here' w =>
            denoteBlockB table bodies (k + 1) params arg here' (env ++ [w])) body here [v]
        | none => pure (some badShapeExit)
      | none => pure (some badShapeExit) := by
  refine (flat_withValue (k + 1) params _ (evalTerm env r) _ here).trans ?_
  cases evalTerm env r with
  | none => rfl
  | some v =>
    refine (thenOpt_done _).trans (.trans ?_ (flat_definitions table bodies k _ here j v))
    refine congrArg (fun passed => calls (definitions table bodies) (k + 1) j v passed here) ?_
    refine (flat_arguments (k + 1) params _ (treesOf table args) env).trans ?_
    rw [treesOf_eq_map, List.map_map]
    rfl

/-- A decoded context updates the reader for its body; no scheduler agreement is claimed here. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem denoteBlockB_provideContext (t : Term) :
    denoteBlockB table bodies k params (.provideContext t a) here env =
      match (evalTerm env t).bind Val.context? with
      | some built =>
        denoteBlockB table bodies k params a (here.provide (.provide built.services)) env
      | none => pure (some badShapeExit) := by
  change flat k params _ (match (evalTerm env t).bind Val.context? with
    | some c => node (.provide (.provide c.services)) fun _ => treeOf table a env
    | none => .done badShapeExit) here = _
  cases (evalTerm env t).bind Val.context? with
  | none => rfl
  | some built => exact thenOpt_done _

/-- The supplied value updates the reader; service keys and values remain unrestricted. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem denoteBlockB_provideService (key : ServiceKey) (value : Term) :
    denoteBlockB table bodies k params (.provideService key value a) here env =
      match evalTerm env value with
      | some v => denoteBlockB table bodies k params a (here.provide (.provideService key v)) env
      | none => pure (some badShapeExit) := by
  refine (flat_withValue k params _ (evalTerm env value) _ here).trans ?_
  cases evalTerm env value with
  | none => rfl
  | some v => exact thenOpt_done _

/-- A missing key dies with `missingService key`; this is only the tree equation. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem denoteBlockB_service (key : ServiceKey) :
    denoteBlockB table bodies k params (.service key) here env =
      pure (some (serviceExit here.ctx key)) := rfl

/-- The tree returns the whole current context, with no restriction on its scheduler fields. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem denoteBlockB_context (row : Effect4.Row ServiceKey) :
    denoteBlockB table bodies k params (.withFiber (.context row)) here env =
      pure (some (.success (Val.context here.ctx))) := rfl

/-- A block means its main program. The caller gives the block's definitions. -/
theorem denoteBlockB_defs (ds : List DefDecl) (bs : Effs NativeOp) (ls : LayerTerms NativeOp) :
    denoteBlockB table bodies k params (.defs ds bs a ls) here env =
      denoteBlockB table bodies k params a here env := thenOpt_done _

end equations

/-- The turns of a loop are the older iteration, at one body. Consumer:
`denoteBlockB_loopedDataRows`. -/
theorem iterate_eq_turns {table : RowTable} (body : List Val → CallTree table) (env : List Val)
    (test step result : Term) : ∀ (j : Nat) (c : Val),
      Option.join <$> iter (loopStep body env test step result) j c =
        turns ⟨env, test, step, result⟩ (fun c => body (env ++ [c])) j c
  | 0, _ => rfl
  | j + 1, c => by
    rw [iterate_turn, funext (iterate_eq_turns body env test step result j)]
    rfl

/-- Step of rows-block-host (R6), consumed by the atoms of `compilesBlk` and by `SameTree.effEquiv`.
The meanings agree at every context and mask flag on `LoopedDataRows`; this states no host
progress. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem denoteBlockB_loopedDataRows (table : RowTable) (bodies : List NativeEff) (k : Nat)
    (params : List (ParamTreeB table)) : ∀ (e : NativeEff) (here : Ambient) (env : List Val),
      LoopedDataRows table e = true →
        denoteBlockB table bodies k params e here env = denoteRowsB table k e env
  | .succeed t, _, env, _ | .fail t, _, env, _ =>
    (flat_withValue k params _ (evalTerm env t) _ _).trans (by
      change _ = some <$> denoteRows table _ env
      unfold denoteRows
      cases evalTerm env t <;> rfl)
  | .failCause t, _, env, _ => by
    change pure _ = some <$> pure _
    cases causeOf env t <;> rfl
  | .sync _, _, _, _ => rfl
  | .perform _ _, here, env, h => denoteBlockB_perform table bodies k params here env h
  | .suspend a, here, env, h => denoteBlockB_loopedDataRows table bodies k params a here env h
  | .exit a, here, env, h => by
    rw [denoteBlockB_exit, denoteBlockB_loopedDataRows table bodies k params a here env h]; rfl
  | .bind a b, here, env, h => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    rw [denoteBlockB_bind, denoteBlockB_loopedDataRows table bodies k params a here env ha]
    refine congrArg _ (funext fun ex => ?_)
    cases ex with
    | success v => exact denoteBlockB_loopedDataRows table bodies k params b here _ hb
    | failure _ => rfl
  | .catchCause a b, here, env, h => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    rw [denoteBlockB_catchCause, denoteBlockB_loopedDataRows table bodies k params a here env ha]
    refine congrArg _ (funext fun ex => ?_)
    cases ex with
    | success _ => rfl
    | failure _ => exact denoteBlockB_loopedDataRows table bodies k params b here _ hb
  | .catchIf t a b, here, env, h => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    rw [denoteBlockB_catchIf, denoteBlockB_loopedDataRows table bodies k params a here env ha]
    refine congrArg _ (funext fun ex => ?_)
    cases ex with
    | success _ => rfl
    | failure cause =>
      dsimp only
      cases caughtErrorValue? env t cause with
      | none => rfl
      | some _ => exact denoteBlockB_loopedDataRows table bodies k params b here _ hb
  | .matchCause a b c, here, env, h => by
    obtain ⟨hab, hc⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
    rw [denoteBlockB_matchCause, denoteBlockB_loopedDataRows table bodies k params a here env ha]
    refine congrArg _ (funext fun ex => ?_)
    cases ex with
    | success _ => exact denoteBlockB_loopedDataRows table bodies k params b here _ hb
    | failure _ => exact denoteBlockB_loopedDataRows table bodies k params c here _ hc
  | .onExit a b, here, env, h => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    rw [denoteBlockB_onExit, denoteBlockB_loopedDataRows table bodies k params a here env ha]
    refine congrArg _ (funext fun ex => ?_)
    rw [denoteBlockB_loopedDataRows table bodies k params b _ _ hb]
  | .select t d a b, here, env, h => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    rw [denoteBlockB_select]
    change _ = match (evalTerm env t).bind d.decide with
      | some (true, bound) => denoteRowsB table k a (env ++ bound.toList)
      | some (false, bound) => denoteRowsB table k b (env ++ bound.toList)
      | none => pure (some badShapeExit)
    rcases (evalTerm env t).bind d.decide with _ | ⟨_ | _, bound⟩
    · rfl
    · exact denoteBlockB_loopedDataRows table bodies k params b here _ hb
    · exact denoteBlockB_loopedDataRows table bodies k params a here _ ha
  | .iterate _ init test step result a, here, env, h => by
    rw [denoteBlockB_iterate]
    change _ = match evalTerm env init with
      | some c => Option.join <$> iter (loopStep (denoteRowsB table k a) env test step result) k c
      | none => pure (some badShapeExit)
    cases evalTerm env init with
    | none => rfl
    | some c =>
      dsimp only
      rw [iterate_eq_turns]
      exact congrArg (turns _ · k c) (funext fun c =>
        denoteBlockB_loopedDataRows table bodies k params a here (env ++ [c]) h)
  | .gen _, _, _, h | .uninterruptible _, _, _, h | .interruptible _, _, _, h | .yieldNow _, _, _, h
  | .awaitFiber _ _, _, _, h | .withFiber _, _, _, h | .scoped _, _, _, h
  | .acquireRelease _ _, _, _, h | .provideLayer _ _ _, _, _, h | .service _, _, _, h
  | .provideService _ _ _, _, _, h | .restore _ _, _, _, h | .defs _ _ _ _, _, _, h
  | .invoke _ _ _, _, _, h | .provideContext _ _, _, _, h => absurd h Bool.false_ne_true

/-- **A mask is transparent around a program that reads no flag**, its definitions included. The
premise is on the trees, so a program proves it node by node. A body that reads the flag can tell
(`getter_sees_mask`, `Test/Program/ControlTreeContract.lean`). It says nothing of an interruption.
Consumer: `masked_main_runs_alike`, in the same file. -/
theorem denoteBlockB_mask {table : RowTable} {bodies : List NativeEff} {e : NativeEff}
    {env : List Val} (hd : ∀ j v, Flagless (definitions table bodies j v))
    (h : Flagless (treeOf table e env)) (k : Nat) (here : Ambient) :
    denoteBlockB table bodies k [] (.uninterruptible e) here env =
      denoteBlockB table bodies k [] e here env :=
  (denoteBlockB_uninterruptible ..).trans
    (flat_steady (fun _ member => absurd member List.not_mem_nil) (calls_steady hd k) _ h
      here.ctx false here.interruptible)

/-- Compatibility step of `rows-block-host`, R2, replacing the old no-block placement.
Consumers: the cache body and invalidation readers. Reach: the admitted straight row fragment.
This equation establishes no machine or host progress. -/
@[semantics "translation-simulation" (requirement := R2)]
theorem denoteBlockB_straight (table : RowTable) (bodies : List NativeEff) (k : Nat)
    (params : List (ParamTreeB table)) (e : NativeEff) (here : Ambient) (env : List Val)
    (hl : LoopedDataRows table e = true) (hs : StraightRows table e = true) :
    denoteBlockB table bodies k params e here env = some <$> denoteRows table e env := by
  exact (denoteBlockB_loopedDataRows table bodies k params e here env hl).trans
    (denoteRowsB_straight table k e env hs)

/-- Step of `block-handler-monotone`, R10. Consumer: `denoteBlockB_approx`, at the definitions. -/
theorem calls_approx {table : RowTable} (bodies : Nat → Val → ControlTree table) :
    ∀ (k : Nat) (j : Nat) (v : Val) (as bs : List (ParamTreeB table)), ParamsBelow as bs → ∀ here,
      Effects.Program.Approx (calls bodies k j v as here) (calls bodies (k + 1) j v bs here)
  | 0, _, _, _, _, _, _ => .cut _
  | k + 1, _, _, _, _, below, here =>
    flat_approx (Nat.le_succ k) below (calls_approx bodies k) _ here

/-- The monotonicity claim block-handler-monotone (R10), consumed by `hostRunBlockB_stable`.
Parameters approximate pointwise at every context, mask flag and request; a budget cut supplies no
progress. -/
@[semantics "translation-simulation" (requirement := R10)]
theorem denoteBlockB_approx (table : RowTable) (bodies : List NativeEff) (k : Nat)
    (params params' : List (ParamTreeB table))
    (hparams : params.length = params'.length ∧
      ∀ (j : Nat) (f g : ParamTreeB table), params[j]? = some f → params'[j]? = some g →
        ∀ here w, Effects.Program.Approx (f here w) (g here w)) (e : NativeEff) (here : Ambient)
    (env : List Val) :
    Effects.Program.Approx (denoteBlockB table bodies k params e here env)
      (denoteBlockB table bodies (k + 1) params' e here env) :=
  flat_approx (Nat.le_succ k) hparams (calls_approx _ k) _ here

/-- Step of `ref-cache-invalidated-reads-through`, R10.
Consumer: `Cached.cached_list_after_add`. Mapping completion retains the host observation. -/
@[semantics "translation-simulation" (requirement := R10)]
theorem runRowsH_map_some {σ : Type} {table : RowTable}
    (host : Effects.Comodel (RowSig table) σ) (p : Effects.Program (RowsSig table) ExitV)
    (s : Stores) (st : σ) :
    runRowsH host (some <$> p) s st =
      (runRowsH host p s st).map (fun r => (some r.1, r.2)) := by
  change runRowsH host (p.bind (fun ex => pure (some ex))) s st = _
  rw [runRowsH_bind]
  cases runRowsH host p s st <;> rfl

/-- Step of `ref-cache-invalidated-reads-through`, R10.
Consumer: `Cached.cached_list_after_add`. The observation retains stores before failure or a cut.
This statement establishes no scheduler progress. -/
@[semantics "translation-simulation" (requirement := R10)]
theorem hostRunBlockB_bind {σ : Type} {table : RowTable}
    (host : Effects.Comodel (RowSig table) σ) (bodies : List NativeEff) (k : Nat)
    (params : List (ParamTreeB table)) (a b : NativeEff) (here : Ambient) (env : List Val)
    (s : Stores) (st : σ) :
    hostRunBlockB host bodies k params (.bind a b) here env s st =
      (hostRunBlockB host bodies k params a here env s st).bind (fun r =>
        match r.1 with
        | none => some (none, r.2)
        | some (.success v) => hostRunBlockB host bodies k params b here (env ++ [v]) r.2.1 r.2.2
        | some (.failure cause) => some (some (.failure cause), r.2)) := by
  unfold hostRunBlockB
  rw [denoteBlockB_bind]
  change runRowsH host ((denoteBlockB table bodies k params a here env).bind
    (fun o => match o with
      | none => pure none
      | some ex => match ex with
        | .success v => denoteBlockB table bodies k params b here (env ++ [v])
        | .failure cause => pure (some (.failure cause)))) s st = _
  rw [runRowsH_bind]
  cases runRowsH host (denoteBlockB table bodies k params a here env) s st with
  | none => rfl
  | some r =>
    rcases r with ⟨o, s', st'⟩
    cases o with
    | none => rfl
    | some ex => cases ex <;> rfl

/-- Step of rows-block-host (R6), consumed by `compilesBlk` at `exit` and at a supplied context.
An admitted body already compiled as an exit has that tree at every context and budget. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem denoteBlockB_of_asExit (table : RowTable) (bodies : List NativeEff) :
    ∀ (e : NativeEff) (p : Point) (ex : ExitV), BodyRows table e = true →
      (compileEff e p).asExit? = some ex →
      ∀ (k : Nat) (params : List (ParamTreeB table)) (here : Ambient),
        denoteBlockB table bodies k params e here p.env = pure (some ex) := by
  intro e p ex he hex k params here
  rcases hf : p.fuel with _ | f
  · rw [Agreement.compileEff_at_zero e hf] at hex
    cases hex
  cases e with
  | succeed t =>
    rw [Agreement.compileEff_succeed t hf] at hex
    refine (flat_withValue k params _ (evalTerm p.env t) _ here).trans ?_
    cases hv : evalTerm p.env t <;> rw [hv] at hex <;> cases hex <;> rfl
  | fail t =>
    rw [Agreement.compileEff_fail t hf] at hex
    refine (flat_withValue k params _ (evalTerm p.env t) _ here).trans ?_
    cases hv : evalTerm p.env t <;> rw [hv] at hex <;> cases hex <;> rfl
  | failCause t =>
    rw [Agreement.compileEff_failCause t hf] at hex
    change pure (some (match causeOf p.env t with | some c => _ | none => _)) = _
    cases hv : causeOf p.env t <;> rw [hv] at hex <;> cases hex <;> rfl
  | exit body =>
    rw [Agreement.compileEff_exit body hf] at hex
    cases hb : (compileEff body (p.child 0)).asExit? with
    | none => rw [hb] at hex; cases hex
    | some inner =>
      rw [hb] at hex
      cases hex
      rw [denoteBlockB_exit, show p.env = (p.child 0).env from rfl,
        denoteBlockB_of_asExit table bodies body (p.child 0) inner he hb k params here]
      rfl
  | perform op r =>
    have row : LoopedDataRows table (.perform op r) = true := by
      cases op with
      | call j => rw [Agreement.compileEff_perform (.call j) r hf] at hex; cases hex
      | param j => rw [Agreement.compileEff_perform (.param j) r hf] at hex; cases hex
      | _ => exact he
    rw [denoteBlockB_perform table bodies k params here p.env row]
    have route : (∃ j, op = .external j) ∨ ∀ j, op ≠ .external j := by
      cases op with
      | external j => exact .inl ⟨j, rfl⟩
      | _ => exact .inr nofun
    rcases route with ⟨j, rfl⟩ | native
    · rw [Agreement.compileEff_perform (.external j) r hf] at hex
      dsimp only [asyncRoute] at hex
      unfold denoteRows
      cases hv : evalTerm p.env r <;> rw [hv] at hex <;> cases hex
      rfl
    · have sync := StraightRows.perform_sync (r := r) row native
      rw [Agreement.compileEff_perform_sync op r hf sync] at hex
      rw [denoteRows_perform_sync table op r p.env sync]
      cases hv : evalTerm p.env r with
      | none => rw [hv] at hex; cases hex; rfl
      | some v =>
        rw [hv] at hex
        dsimp only at hex
        rw [Option.bind_some]
        cases hs : NativeOp.syncOpOf op p.env v <;> rw [hs] at hex <;> cases hex
        rfl
  | provideService key value body =>
    rw [Agreement.compileEff_provideService key value body hf] at hex
    rw [denoteBlockB_provideService]
    cases hv : evalTerm p.env value <;> rw [hv] at hex <;> cases hex
    rfl
  | provideContext context body =>
    rw [Agreement.compileEff_provideContext context body hf] at hex
    rw [denoteBlockB_provideContext]
    cases hc : (evalTerm p.env context).bind Val.context? with
    | none => rw [hc] at hex; cases hex; rfl
    | some built =>
      rw [hc] at hex
      dsimp only at hex
      cases hb : (compileEff body (p.child 0)).asExit? with
      | none => rw [hb] at hex; cases hex
      | some inner =>
        rw [hb] at hex
        dsimp only at hex
        rw [Prim.ofExit_asExit?] at hex
        cases hex
        exact denoteBlockB_of_asExit table bodies body (p.child 0) ex he hb k params _
  | restore saved body =>
    rw [Agreement.compileEff_restore saved body hf] at hex
    rw [denoteBlockB_restore]
    rcases hs : (evalTerm p.env saved).bind Val.savedMask? with _ | _ | _ <;> rw [hs] at hex
    · cases hex; rfl
    · exact denoteBlockB_of_asExit table bodies body (p.child 0) ex he hex k params here
    · cases hex
  | uninterruptible body => rw [Agreement.compileEff_uninterruptible body hf] at hex; cases hex
  | interruptible body => rw [Agreement.compileEff_interruptible body hf] at hex; cases hex
  | withFiber action =>
    cases action
    case getInterruptible =>
      rw [Agreement.compileEff_withFiber .getInterruptible hf (by intros; intro h; cases h)] at hex
      cases hex
    case context keys =>
      rw [Agreement.compileEff_withFiber (.context keys) hf (by intros; intro h; cases h)] at hex
      cases hex
    all_goals exact absurd he Bool.false_ne_true
  | sync t => rw [Agreement.compileEff_sync t hf] at hex; cases hex
  | suspend body => rw [Agreement.compileEff_suspend body hf] at hex; cases hex
  | bind a b => rw [Agreement.compileEff_bind a b hf] at hex; cases hex
  | catchCause a b => rw [Agreement.compileEff_catchCause a b hf] at hex; cases hex
  | catchIf t a b => rw [Agreement.compileEff_catchIf t a b hf] at hex; cases hex
  | matchCause a b c => rw [Agreement.compileEff_matchCause a b c hf] at hex; cases hex
  | onExit a b => rw [Agreement.compileEff_onExit a b hf] at hex; cases hex
  | select t d a b => rw [Agreement.compileEff_select t d a b hf] at hex; cases hex
  | iterate t i s r u b => rw [Agreement.compileEff_iterate t i s r u b hf] at hex; cases hex
  | invoke j request args => rw [Agreement.compileEff_invoke j request args hf] at hex; cases hex
  | service key => rw [Agreement.compileEff_service key hf] at hex; cases hex
  | _ => exact absurd he Bool.false_ne_true

/-- Step of block-handler-unfolds (R10), consumed by the call convergence below and the cache laws.
A valid call runs its body with an empty parameter frame and one less budget. -/
@[semantics "translation-simulation" (requirement := R10)]
theorem denoteBlockB_call (table : RowTable) (bodies : List NativeEff) (k : Nat)
    (params : List (ParamTreeB table)) (j : Nat) (r : Term) (body : NativeEff)
    (here : Ambient) (env : List Val) (v : Val) (hb : bodies[j]? = some body)
    (hr : evalTerm env r = some v) :
    denoteBlockB table bodies (k + 1) params (.perform (.call j) r) here env =
      denoteBlockB table bodies k [] body here [v] := by
  rw [denoteBlockB_call_succ, hr, hb]

/-- Step of block-handler-unfolds (R10), consumed by invocation convergence and the cache laws.
The body has budget `k`; each captured argument retains the caller's budget `k + 1`. -/
@[semantics "translation-simulation" (requirement := R10)]
theorem denoteBlockB_invoke (table : RowTable) (bodies : List NativeEff) (k : Nat)
    (params : List (ParamTreeB table)) (j : Nat) (r : Term) (args : Effs NativeOp)
    (body : NativeEff) (here : Ambient) (env : List Val) (v : Val)
    (hb : bodies[j]? = some body) (hr : evalTerm env r = some v) :
    denoteBlockB table bodies (k + 1) params (.invoke j r args) here env =
      denoteBlockB table bodies k
        (args.toList.map fun arg here' w =>
          denoteBlockB table bodies (k + 1) params arg here' (env ++ [w]))
        body here [v] := by
  rw [denoteBlockB_invoke_succ, hr, hb]

/-- The call part of block-handler-unfolds (R10), consumed by application meaning proofs.
Convergence observes the exit, stores and host state; the host remains a premise. -/
@[semantics "translation-simulation" (requirement := R10)]
theorem call_unfolds_at_limitB {σ : Type} {table : RowTable}
    (host : Effects.Comodel (RowSig table) σ) (bodies : List NativeEff)
    (params : List (ParamTreeB table)) (j : Nat) (r : Term) (body : NativeEff)
    (here : Ambient) (env : List Val) (v : Val) (hb : bodies[j]? = some body)
    (hr : evalTerm env r = some v) (s : Stores) (st : σ) (ex : ExitV) (out : Stores × σ) :
    (∃ k, hostRunBlockB host bodies k params (.perform (.call j) r) here env s st =
        some (some ex, out)) ↔
      ∃ k, hostRunBlockB host bodies k [] body here [v] s st = some (some ex, out) := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      unfold hostRunBlockB at hk
      rw [denoteBlockB_call_zero, hr] at hk
      cases hk
    | succ k =>
      refine ⟨k, ?_⟩
      unfold hostRunBlockB at hk ⊢
      rw [denoteBlockB_call table bodies k params j r body here env v hb hr] at hk
      exact hk
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    unfold hostRunBlockB at hk ⊢
    rw [denoteBlockB_call table bodies k params j r body here env v hb hr]
    exact hk

/-- The invocation part of block-handler-unfolds (R10), consumed by the cached application claim.
The existential budget keeps argument closures at the caller's budget, for any argument count. -/
@[semantics "translation-simulation" (requirement := R10)]
theorem invoke_unfolds_at_limitB {σ : Type} {table : RowTable}
    (host : Effects.Comodel (RowSig table) σ) (bodies : List NativeEff)
    (params : List (ParamTreeB table)) (j : Nat) (r : Term) (args : Effs NativeOp)
    (body : NativeEff) (here : Ambient) (env : List Val) (v : Val)
    (hb : bodies[j]? = some body) (hr : evalTerm env r = some v)
    (s : Stores) (st : σ) (ex : ExitV) (out : Stores × σ) :
    (∃ k, hostRunBlockB host bodies k params (.invoke j r args) here env s st =
        some (some ex, out)) ↔
      ∃ k, hostRunBlockB host bodies k
        (args.toList.map fun arg here' w =>
          denoteBlockB table bodies (k + 1) params arg here' (env ++ [w]))
        body here [v] s st = some (some ex, out)
 := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      unfold hostRunBlockB at hk
      rw [denoteBlockB_invoke_zero, hr] at hk
      cases hk
    | succ k =>
      refine ⟨k, ?_⟩
      unfold hostRunBlockB at hk ⊢
      rw [denoteBlockB_invoke table bodies k params j r args body here env v hb hr] at hk
      exact hk
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    unfold hostRunBlockB at hk ⊢
    rw [denoteBlockB_invoke table bodies k params j r args body here env v hb hr]
    exact hk
end Effect4.Program.Denote
