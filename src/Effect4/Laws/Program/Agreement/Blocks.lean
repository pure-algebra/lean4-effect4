import Effect4.Laws.Program.Agreement.BlockPlain
import Effect4.Laws.Program.Agreement.ContextSteps
import Effect4.Laws.Program.Agreement.Follows
import Effect4.Laws.Program.BlockMeaning
import Effect4.Laws.Program.FragmentBlock
import Effect4.Laws.Program.ParamRows
import Effect4.Laws.Auto.Semantics

/-!
# The forward agreement, with and without definition blocks

Concept: translation-simulation. Claim: rows-block-host, a simulation serving R6.
Each composite arm is proved once, for any relation on the parameter stack (`CompilesAt`). The
programs with no block (`localRunC_compileB`, `localRunC_compile`) and a block's bodies
(`compilesBlk`) are its two uses.
The local run follows the block meaning at every invocation context under every host.
Compile exhaustion remains a live frontier. These proofs establish no scheduler progress.
-/

set_option autoImplicit false
namespace Effect4.Program.Agreement
open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Denote
open Effect4.Program.Control
variable {table : RowTable}

/-- A passed tree agrees with its argument site at every invocation context.
Consumer: `CompilesBlk`. Reach: every host, request, continuation, and completed view.
This relation establishes no scheduler progress. -/
def ParamsAgree {σ : Type} (host : Effects.Comodel (RowSig table) σ)
    (root : NativeEff) (k : Nat) : List (ParamTreeB table) → List (List ArgSite) → Prop
  | params, [] => params = []
  | params, top :: rest => params.length = top.length ∧
      ∀ (j : Nat) (f : ParamTreeB table) (site : ArgSite), params[j]? = some f →
        top[j]? = some site → ∀ (w : Val) (q : Point) (here : Spot),
          q.path = site.path → q.env = site.env ++ [w] → q.params = rest →
          Follows host root k (here.fiber (resolve root q)) here.ctx (f here.toAmbient w) here

/-- Step of rows-block-host/R6; consumer: `compilesBlk` at an invocation.
A parameter's cut bound weakens without changing its tree or captured site. -/
theorem ParamsAgree.mono {σ : Type} {host : Effects.Comodel (RowSig table) σ}
    {root : NativeEff} {k l : Nat} (hkl : k ≤ l)
    {params : List (ParamTreeB table)} {stack : List (List ArgSite)}
    (h : ParamsAgree host root l params stack) : ParamsAgree host root k params stack := by
  cases stack with
  | nil => exact h
  | cons top rest => exact ⟨h.1, fun j f site hf hsite w q here hp he hparams =>
      (h.2 j f site hf hsite w q here hp he hparams).mono hkl⟩

/-- A body's compile follows its tree wherever its parameters stand in the relation `A` to the
point's parameter stack. The composite arms hand `A` to their parts and read nothing of it, so one
proof of each arm serves a block's bodies (`CompilesBlk`) and the programs with no block
(`compilesBO`). Compile exhaustion remains a live frontier. -/
def CompilesAt {σ : Type} (A : List (ParamTreeB table) → List (List ArgSite) → Prop)
    (host : Effects.Comodel (RowSig table) σ) (root : NativeEff) (k : Nat) (e : NativeEff) :
    Prop :=
  ∀ (p : Point) (here : Spot) (params : List (ParamTreeB table)),
    Node.at_ (Node.eff root) p.path = some (Node.eff e) → A params p.params →
    Follows host root k (here.fiber (compileEff e p)) here.ctx
      (denoteBlockB table (bodiesOf root) k params e here.toAmbient p.env) here

/-- A body's compile reaches its budgeted observation under related parameters.
Consumer: `compilesBlk_root`. -/
abbrev CompilesBlk {σ : Type} (host : Effects.Comodel (RowSig table) σ)
    (root : NativeEff) (k : Nat) (e : NativeEff) : Prop :=
  CompilesAt (ParamsAgree host root k) host root k e

/-- A continuation enters its part at the part's address. Consumer: the arms below. -/
theorem CompilesAt.enter {σ : Type} {A : List (ParamTreeB table) → List (List ArgSite) → Prop}
    {host : Effects.Comodel (RowSig table) σ} {root : NativeEff} {k : Nat} {e : NativeEff}
    (h : CompilesAt A host root k e) {q : Point} (here : Spot) {params : List (ParamTreeB table)}
    (hat : Node.at_ (Node.eff root) q.path = some (Node.eff e)) (hagree : A params q.params) :
    Follows host root k (here.fiber (resolve root q)) here.ctx
      (denoteBlockB table (bodiesOf root) k params e here.toAmbient q.env) here := by
  rw [resolve_of_at hat]
  exact h q here params hat hagree

/-- One step runs a suspension: it answers the body that the interpreter decides at the point. -/
theorem step_suspended (root : NativeEff) (p : Point) {code : NCode}
    (h : suspendBodyAt root (EffThunk.body { p with completed := [] }) = code) (K : List NCode)
    (i : Bool) (s : Stores) :
    localStep root (fiberOf (Prim.suspend (EffThunk.body p)) K i) s =
      .running (fiberOf code K i) s :=
  h ▸ step_suspend root (EffThunk.body p) K i s

/-- Step of rows-block-host/R6; consumer: `defBodyPath_body`.
The body spine's selected entry has its structural address. No execution claim. -/
private theorem bodySpine_at : ∀ (bodies : Effs NativeOp) (j : Nat) (body : NativeEff),
    bodies.toList[j]? = some body →
    Node.at_ (Node.effs bodies) (List.replicate j 1 ++ [0]) = some (Node.eff body)
  | .nil, j, body, h => by
    simp only [Effs.toList, List.getElem?_nil] at h
    cases h
  | .cons head tail, 0, body, h => by
    simp only [Effs.toList, List.getElem?_cons_zero, Option.some.injEq] at h
    subst body
    rfl
  | .cons head tail, j + 1, body, h => by
    simp only [Effs.toList, List.getElem?_cons_succ] at h
    simpa only [List.replicate_succ, List.cons_append, Node.at_, Node.child,
      Option.bind_some] using bodySpine_at tail j body h

/-- Step of `rows-block-host`, R6. Consumer: `compilesBlk` at a definition hop.
Reach: a leading block's actual body lookup. No typing or progress claim. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem defBodyPath_body {root : NativeEff} {j : Nat} {path : List Nat} {body : NativeEff}
    (hpath : defBodyPath root j = some path) (hbody : (bodiesOf root)[j]? = some body) :
    Node.at_ (Node.eff root) path = some (Node.eff body) := by
  cases root <;> simp only [defBodyPath, reduceCtorEq] at hpath
  rename_i declarations bodies main layers
  split at hpath
  · simp only [Option.some.injEq] at hpath
    subst path
    change bodies.toList[j]? = some body at hbody
    simpa only [List.cons_append, Node.at_, Node.child, Option.bind_some] using bodySpine_at bodies j body hbody
  · cases hpath

/-- Step of rows-block-host/R6; consumer: `argSitesAt_body`.
Every argument site retains its body's address and its captured environment. -/
private theorem argSites_spine (root : NativeEff) (env : List Val) :
    ∀ (args : Effs NativeOp) (path : List Nat) (j : Nat) (arg : NativeEff) (site : ArgSite),
      Node.at_ (Node.eff root) path = some (Node.effs args) →
      args.toList[j]? = some arg → (argSitesAt path env args)[j]? = some site →
      Node.at_ (Node.eff root) site.path = some (Node.eff arg) ∧ site.env = env
  | .nil, path, j, arg, site, hat, harg, hsite => by
    simp only [Effs.toList, List.getElem?_nil] at harg
    cases harg
  | .cons head tail, path, 0, arg, site, hat, harg, hsite => by
    simp only [Effs.toList, List.getElem?_cons_zero, Option.some.injEq] at harg
    simp only [argSitesAt, List.getElem?_cons_zero, Option.some.injEq] at hsite
    subst arg
    subst site
    refine ⟨?_, rfl⟩
    rw [Node.at_append, hat]
    rfl
  | .cons head tail, path, j + 1, arg, site, hat, harg, hsite => by
    simp only [Effs.toList, List.getElem?_cons_succ] at harg
    simp only [argSitesAt, List.getElem?_cons_succ] at hsite
    apply argSites_spine root env tail (path ++ [1]) j arg site _ harg hsite
    rw [Node.at_append, hat]
    rfl

/-- Step of `rows-block-host`, R6. Consumer: `compilesBlk` at an invocation.
Reach: actual argument positions and captured environments. No execution claim. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem argSitesAt_body {root : NativeEff} {p : Point} {index j : Nat} {request : Term}
    {args : Effs NativeOp} {arg : NativeEff} {site : ArgSite}
    (hat : Node.at_ (Node.eff root) p.path = some (Node.eff (.invoke index request args)))
    (harg : args.toList[j]? = some arg)
    (hsite : (argSitesAt (p.path ++ [0]) p.env args)[j]? = some site) :
    Node.at_ (Node.eff root) site.path = some (Node.eff arg) ∧ site.env = p.env := by
  apply argSites_spine root p.env args (p.path ++ [0]) j arg site _ harg hsite
  rw [Node.at_append, hat]
  rfl
/-! ## The arms -/

section arms

variable {σ : Type} {A : List (ParamTreeB table) → List (List ArgSite) → Prop}
  (host : Effects.Comodel (RowSig table) σ) (root : NativeEff) (k : Nat)

/-- Step of rows-block-host/R6; consumer: `compilesBlk_body`.
A source context read returns the invocation context without changing it. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem compilesBlk_context (keys : Effect4.Row ServiceKey) :
    CompilesAt A host root k (.withFiber (.context keys)) := by
  intro p here params hat _
  rcases hf : p.fuel with _ | _
  · exact .of_zero hf
  rw [compileEff_withFiber (.context keys) hf (by intros; intro h; cases h), denoteBlockB_context]
  exact .pre (.context fun s =>
    contextStep_act_context root p _ _ s _ (by simp only [actionAt, hat]))
      (.exit (.success (.context here.ctx)))

/-- Step of rows-block-host/R6; consumer: `compilesBlk_body`.
A service read uses the invocation context, including missing-service failure. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem compilesBlk_service (key : ServiceKey) : CompilesAt A host root k (.service key) := by
  intro p here params _ _
  rcases hf : p.fuel with _ | _
  · exact .of_zero hf
  rw [compileEff_service key hf, denoteBlockB_service]
  refine .pre (.step (step_push_onSuccess root _ _ _ _)) (.pre (.context fun s =>
    contextStep_getCtx root _ _ s _) (.pre (.step fun s => ?_) (.exit _)))
  rw [step_success_onSuccess]
  change LocalStep.running (here.fiber (serviceLookupK key (.context here.ctx))) s = _
  unfold serviceExit
  cases hv : here.ctx.services.getV key <;> simp only [serviceLookupK, Val.context?_context, hv]
    <;> rfl

/-- Step of rows-block-host/R6; consumer: the two context arms.
A context region runs its body at the updated context, and each exit restores the context. -/
theorem follows_region {update : Env.ContextUpdate} {q : Point} {body : NativeEff} {here : Spot}
    {params : List (ParamTreeB table)} (hbody : CompilesAt A host root k body)
    (hat : Node.at_ (.eff root) q.path = some (.eff body)) (hagree : A params q.params) :
    Follows host root k (here.fiber (updateContextAt update (.program q))) here.ctx
      (denoteBlockB table (bodiesOf root) k params body (here.provide update) q.env) here :=
  .pre (contextBracket_enter root update q here.ctx here.frames here.interruptible)
    (.leave (hbody.enter ⟨⟨_, _⟩, _⟩ hat hagree)
      (contextBracket_leave root update q here.ctx here.frames here.interruptible))

/-- Step of rows-block-host/R6; consumer: `compilesBlk_body`.
A supplied service brackets the body with context restoration on every final exit. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem compilesBlk_provideService (key : ServiceKey) (value : Term) {body : NativeEff}
    (hbody : CompilesAt A host root k body) :
    CompilesAt A host root k (.provideService key value body) := by
  intro p here params hat hagree
  rcases hf : p.fuel with _ | _
  · exact .of_zero hf
  rw [compileEff_provideService key value body hf, denoteBlockB_provideService]
  cases evalTerm p.env value with
  | none => exact .exit badShapeExit
  | some v => exact follows_region host root k hbody (at_child hat 0) hagree

/-- Step of rows-block-host/R6; consumer: `compilesBlk_body`.
A decoded context brackets the body; an invalid decoder fails before the folded-exit shortcut. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem compilesBlk_provideContext (context : Term) {body : NativeEff}
    (hfrag : BodyRows table body = true) (hbody : CompilesAt A host root k body) :
    CompilesAt A host root k (.provideContext context body) := by
  intro p here params hat hagree
  rcases hf : p.fuel with _ | _
  · exact .of_zero hf
  rw [compileEff_provideContext context body hf, denoteBlockB_provideContext]
  cases (evalTerm p.env context).bind Val.context? with
  | none => exact .exit badShapeExit
  | some built =>
    dsimp only
    cases hx : (compileEff body (p.child 0)).asExit? with
    | some ex =>
      rw [show p.env = (p.child 0).env from rfl, denoteBlockB_of_asExit _ _ body _ ex hfrag hx]
      exact .exit ex
    | none => exact follows_region host root k hbody (at_child hat 0) hagree

/-- Step of rows-block-host/R6; consumer: `compilesBlk_body`.
A read of the mask flag answers the flag of the fiber, and leaves it as it was. -/
theorem compilesBlk_getInterruptible : CompilesAt A host root k (.withFiber .getInterruptible) := by
  intro p here params hat _
  rcases hf : p.fuel with _ | _
  · exact .of_zero hf
  rw [compileEff_withFiber .getInterruptible hf (by intros; intro h; cases h),
    denoteBlockB_getInterruptible]
  exact .pre (.context fun s =>
    contextStep_act_getMask root p _ _ s _ (by simp only [actionAt, hat]))
    (.pre (.unmask (.success _) _ false _ _) (.exit _))

/-- Step of rows-block-host/R6; consumer: the three mask arms.
A mask runs its body under its flag, and each exit takes back the flag of the entry. -/
theorem follows_mask {flag : Bool} {p : Point} {body : NativeEff} {here : Spot}
    {params : List (ParamTreeB table)}
    (hact : actionAt root p = some (.setInterruptible (resolve root (p.child 0)) flag))
    (hbody : CompilesAt A host root k body)
    (hat : Node.at_ (.eff root) (p.child 0).path = some (.eff body)) (hagree : A params p.params) :
    Follows host root k (here.fiber (.withFiber (.act p))) here.ctx
      (denoteBlockB table (bodiesOf root) k params body (here.withMask flag) p.env) here :=
  .pre (.context fun s => contextStep_act_mask root p _ _ s _ hact)
    (.leave (hbody.enter ⟨here.withMask flag, _⟩ hat hagree) fun ex => .unmask ex _ _ _ _)

/-- Step of rows-block-host/R6; consumer: `compilesBlk_body`. -/
theorem compilesBlk_uninterruptible {b : NativeEff} (hb : CompilesAt A host root k b) :
    CompilesAt A host root k (.uninterruptible b) := by
  intro p here params hat hagree
  rcases hf : p.fuel with _ | _
  · exact .of_zero hf
  rw [compileEff_uninterruptible b hf, denoteBlockB_uninterruptible]
  exact follows_mask host root k (by simp only [actionAt, hat]) hb (at_child hat 0) hagree

/-- Step of rows-block-host/R6; consumer: `compilesBlk_body`. -/
theorem compilesBlk_interruptible {b : NativeEff} (hb : CompilesAt A host root k b) :
    CompilesAt A host root k (.interruptible b) := by
  intro p here params hat hagree
  rcases hf : p.fuel with _ | _
  · exact .of_zero hf
  rw [compileEff_interruptible b hf, denoteBlockB_interruptible]
  exact follows_mask host root k (by simp only [actionAt, hat]) hb (at_child hat 0) hagree

/-- Step of rows-block-host/R6; consumer: `compilesBlk_body`.
A restore site is a mask at a saved `true`, and its body's own code at a saved `false`. -/
theorem compilesBlk_restore (saved : Term) {b : NativeEff} (hb : CompilesAt A host root k b) :
    CompilesAt A host root k (.restore saved b) := by
  intro p here params hat hagree
  rcases hf : p.fuel with _ | _
  · exact .of_zero hf
  rw [compileEff_restore saved b hf, denoteBlockB_restore]
  rcases (evalTerm p.env saved).bind Val.savedMask? with _ | _ | _
  · exact .exit badShapeExit
  · exact hb (p.child 0) here params (at_child hat 0) hagree
  · exact follows_mask host root k (by simp only [actionAt, hat]) hb (at_child hat 0) hagree

/-- Step of rows-block-host/R6; consumer: `compilesBlk` at suspension. -/
theorem compilesBlk_suspend {b : NativeEff} (hb : CompilesAt A host root k b) :
    CompilesAt A host root k (.suspend b) := by
  intro p here params hat hagree
  rcases hf : p.fuel with _ | _
  · exact .of_zero hf
  rw [compileEff_suspend b hf, denoteBlockB_suspend]
  exact .pre (.step (step_suspended root p (suspendBodyAt_suspend hf hat) _ _))
    (hb.enter here (at_child hat 0) hagree)

/-- Step of rows-block-host/R6; consumer: `compilesBlk`. -/
theorem compilesBlk_bind {a b : NativeEff} (ha : CompilesAt A host root k a)
    (hb : CompilesAt A host root k b) : CompilesAt A host root k (.bind a b) := by
  intro p here params hat hagree
  rcases hf : p.fuel with _ | _
  · exact .of_zero hf
  rw [compileEff_bind a b hf, denoteBlockB_bind]
  refine .pre (.step (step_push_onSuccess root _ _ _ _))
    (.frame (ha _ ⟨⟨_, _⟩, _⟩ _ (at_child hat 0) hagree) fun ex => ?_)
  cases ex with
  | success v =>
    exact .pre (.step (step_success_onSuccess root v _ _ _ _))
      (hb.enter here (at_childWith hat 1 v) hagree)
  | failure c =>
    exact .pre (.pass (.failure c) (step_failure_pass_onSuccess root c _ _ _ _)) (.exit _)

/-- Step of rows-block-host/R6; consumer: `compilesBlk`. -/
theorem compilesBlk_select {t : Term} {d : Decision} {a b : NativeEff}
    (ha : CompilesAt A host root k a) (hb : CompilesAt A host root k b) :
    CompilesAt A host root k (.select t d a b) := by
  intro p here params hat hagree
  rcases hf : p.fuel with _ | _
  · exact .of_zero hf
  rw [compileEff_select t d a b hf, denoteBlockB_select]
  rcases hd : (evalTerm p.env t).bind d.decide with _ | ⟨_ | _, _ | v⟩
  · exact .pre (.step (step_suspended root p (suspendBodyAt_select_bad hf hat hd) _ _))
      (.exit badShapeExit)
  all_goals
    refine .pre (.step (step_suspended root p (suspendBodyAt_select_of_decide hf hat hd) _ _)) ?_
    dsimp only [Option.toList]
  · rw [List.append_nil]; exact hb.enter here (at_child hat 1) hagree
  · exact hb.enter here (at_childWith hat 1 v) hagree
  · rw [List.append_nil]; exact ha.enter here (at_child hat 0) hagree
  · exact ha.enter here (at_childWith hat 0 v) hagree

/-- Step of rows-block-host/R6; consumer: `compilesBlk`. -/
theorem compilesBlk_catchCause {b h : NativeEff} (hb : CompilesAt A host root k b)
    (hh : CompilesAt A host root k h) : CompilesAt A host root k (.catchCause b h) := by
  intro p here params hat hagree
  rcases hf : p.fuel with _ | _
  · exact .of_zero hf
  rw [compileEff_catchCause b h hf, denoteBlockB_catchCause]
  refine .pre (.step (step_push_onFailure root _ _ _ _))
    (.frame (hb _ ⟨⟨_, _⟩, _⟩ _ (at_child hat 0) hagree) fun ex => ?_)
  cases ex with
  | success v =>
    exact .pre (.pass (.success v) (step_success_pass_onFailure root v _ _ _ _)) (.exit _)
  | failure c =>
    exact .pre (.step (step_failure_onFailure root c _ _ _ _))
      (hh.enter here (at_childWith hat 1 (Val.exitErr c)) hagree)

/-- Step of rows-block-host/R6; consumer: `compilesBlk`. -/
theorem compilesBlk_catchIf {test : Term} {b h : NativeEff} (hb : CompilesAt A host root k b)
    (hh : CompilesAt A host root k h) : CompilesAt A host root k (.catchIf test b h) := by
  intro p here params hat hagree
  rcases hf : p.fuel with _ | _
  · exact .of_zero hf
  rw [compileEff_catchIf test b h hf, denoteBlockB_catchIf]
  refine .pre (.step (step_push_onFailure root _ _ _ _))
    (.frame (hb _ ⟨⟨_, _⟩, _⟩ _ (at_child hat 0) hagree) fun ex => ?_)
  cases ex with
  | success v =>
    exact .pre (.pass (.success v) (step_success_pass_onFailure root v _ _ _ _)) (.exit _)
  | failure c =>
    refine .pre (.step (step_failure_onFailure root c _ _ _ _)) ?_
    change Follows host root k (here.fiber (match Node.at_ (Node.eff root) p.path with
      | some (.eff (.catchIf test _ _)) => match caughtErrorValue? p.env test c with
        | some value => resolve root ({ p with completed := [] }.childWith 1 value)
        | none => Prim.failure c
      | _ => Prim.failure c)) _ _ _
    rw [hat]
    dsimp only
    cases caughtErrorValue? p.env test c with
    | none => exact .exit (.failure c)
    | some value => exact hh.enter here (at_childWith hat 1 value) hagree

/-- Step of rows-block-host/R6; consumer: `compilesBlk`. -/
theorem compilesBlk_matchCause {b v c : NativeEff} (hb : CompilesAt A host root k b)
    (hv : CompilesAt A host root k v) (hc : CompilesAt A host root k c) :
    CompilesAt A host root k (.matchCause b v c) := by
  intro p here params hat hagree
  rcases hf : p.fuel with _ | _
  · exact .of_zero hf
  rw [compileEff_matchCause b v c hf, denoteBlockB_matchCause]
  refine .pre (.step (step_push_onSuccessAndFailure root _ _ _ _ _))
    (.frame (hb _ ⟨⟨_, _⟩, _⟩ _ (at_child hat 0) hagree) fun ex => ?_)
  cases ex with
  | success x =>
    exact .pre (.step (step_success_onSuccessAndFailure root x _ _ _ _ _))
      (hv.enter here (at_childWith hat 1 x) hagree)
  | failure e =>
    exact .pre (.step (step_failure_onSuccessAndFailure root e _ _ _ _ _))
      (hc.enter here (at_childWith hat 2 (Val.exitErr e)) hagree)

/-- Step of rows-block-host/R6; consumer: `compilesBlk_onExit`.
The code around a finalizer keeps the exit that it holds: a finalizer that succeeds restores the
exit, and one that fails joins its cause. -/
theorem follows_finalizer (ex : ExitV) {code : NCode} {here : Spot}
    {tree : Effects.Program (RowsSig table) (Option ExitV)}
    (h : ∀ K, Follows host root k (fiberOf code K here.interruptible) here.ctx tree
      { here with frames := K }) :
    Follows host root k (here.fiber (finalizerCode (interpAt root []) ex code)) here.ctx
      (thenOpt tree fun fex => pure (some (Exit.restoreAfterFinalizer ex (finVoid fex)))) here := by
  cases ex with
  | success value =>
    refine .pre (.step (step_push_onSuccess root _ _ _ _)) (.frame (h _) fun fex => ?_)
    cases fex with
    | success v =>
      exact .pre (.step (step_success_onSuccess root v _ _ _ _)) (.exit (.success value))
    | failure c =>
      exact .pre (.pass (.failure c) (step_failure_pass_onSuccess root c _ _ _ _)) (.exit _)
  | failure cause =>
    refine .pre (.step (step_push_onSuccess root _ _ _ _))
      (.pre (.step (step_push_onFailure root _ _ _ _)) (.frame (h _) fun fex => ?_))
    cases fex with
    | success v =>
      exact .pre (.pass (.success v) (step_success_pass_onFailure root v _ _ _ _))
        (.pre (.step (step_success_onSuccess root v _ _ _ _)) (.exit (.failure cause)))
    | failure c =>
      exact .pre (.step (step_failure_onFailure root c _ _ _ _))
        (.pre (.pass (.failure (Cause.combine cause c))
          (step_failure_pass_onSuccess root _ _ _ _ _)) (.exit _))

/-- Step of rows-block-host/R6; consumer: `compilesBlk`.
The body's exit meets its frame, the finalizer runs under the mask, and the mask's frame pops. -/
theorem compilesBlk_onExit {b f : NativeEff} (hb : CompilesAt A host root k b)
    (hfin : CompilesAt A host root k f) : CompilesAt A host root k (.onExit b f) := by
  intro p here params hat hagree
  rcases hf : p.fuel with _ | _
  · exact .of_zero hf
  rw [compileEff_onExit b f hf, denoteBlockB_onExit]
  refine .pre (.step (step_push_onExit root _ _ false _ _))
    (.frame (hb _ ⟨⟨_, _⟩, _⟩ _ (at_child hat 0) hagree) fun ex => ?_)
  refine .pre (.pop (step_ofExit_onExit root ex _ p _ _))
    (.leave (mid := ⟨here.withMask false, maskStack here.interruptible here.frames⟩) ?_
      fun x => .finalized x _ _ _)
  exact follows_finalizer host root k ex fun K =>
    hfin.enter ⟨here.withMask false, K⟩ (at_childWith hat 1 (reifyExitVal ex)) hagree

/-- Step of rows-block-host/R6; consumer: `compilesBlk_iterate`.
Each round retains the supplied parameter frame. The loop's own step pays for the next round. -/
theorem loop_reachesBlk {params : List (ParamTreeB table)} {q : Point} (hq : loopPoint q = q)
    {cty : Option Ty} {init test step result : Term} {body : NativeEff}
    (h : Node.at_ (Node.eff root) q.path =
      some (Node.eff (.iterate cty init test step result body)))
    (here : Spot) (hbody : CompilesAt A host root k body) (hagree : A params q.params) :
    ∀ (j : Nat), j ≤ k → ∀ (c : Val),
      Follows host root j (enter q here.frames here.interruptible (loopNextAt root q c)) here.ctx
        (turns ⟨q.env, test, step, result⟩ (fun c =>
          denoteBlockB table (bodiesOf root) k params body here.toAmbient (q.env ++ [c])) j c) here
  | 0, _, _ => .cut
  | j + 1, hj, c => by
    unfold turns loopNextAt
    rw [loopAt_iterate root h]
    dsimp only
    rcases evalTerm (q.env ++ [c]) test with _ | tested
    · exact .exit badShapeExit
    cases tested with
    | bool flag =>
      cases flag with
      | false =>
        unfold loopFinishAt
        rw [loopResultAt_iterate root h]
        dsimp only
        cases evalTerm (q.env ++ [c]) result with
        | none => exact .exit badShapeExit
        | some v => exact .exit (.success v)
      | true =>
        refine .frame ((hbody.enter ⟨⟨_, _⟩, _⟩ (at_childWith h 0 c) hagree).mono hj) fun ex => ?_
        cases ex with
        | failure e =>
          exact .pre (.pass (.failure e) (step_failure_pass_whileLoop root q c e _ _)) (.exit _)
        | success a =>
          refine .turn (step_success_enter root q hq c a _ _) ?_
          unfold loopResumeAt
          rw [loopAt_iterate root h]
          dsimp only
          cases evalTerm (q.env ++ [c, a]) step with
          | none => exact .exit badShapeExit
          | some next => exact loop_reachesBlk hq h here hbody hagree j (by omega) next
    | _ => exact .exit badShapeExit

/-- Step of rows-block-host/R6; consumer: `compilesBlk`.
The loop uses its meaning budget and claims no scheduler progress. -/
theorem compilesBlk_iterate {cty : Option Ty} {init test step result : Term} {body : NativeEff}
    (hb : CompilesAt A host root k body) :
    CompilesAt A host root k (.iterate cty init test step result body) := by
  intro p here params hat hagree
  rcases hf : p.fuel with _ | _
  · exact .of_zero hf
  rw [compileEff_iterate cty init test step result body hf, denoteBlockB_iterate]
  refine .pre (.step (step_suspended root p (suspendBodyAt_iterate_at hf hat) _ _)) ?_
  dsimp only
  cases evalTerm p.env init with
  | none => exact .exit badShapeExit
  | some c =>
    refine .pre (.step (step_whileLoop_enter root (loopPoint p) rfl c _ _)) ?_
    exact loop_reachesBlk host root k (q := loopPoint p) rfl hat here hb hagree k (Nat.le_refl k) c

/-- Step of rows-block-host/R6; consumer: `compilesBlk`.
The exit fold reads the placed block exit law; a cut or wait remains live. -/
theorem compilesBlk_exit {b : NativeEff} (hfrag : BodyRows table b = true)
    (hb : CompilesAt A host root k b) : CompilesAt A host root k (.exit b) := by
  intro p here params hat hagree
  rcases hf : p.fuel with _ | _
  · exact .of_zero hf
  rw [denoteBlockB_exit]
  rcases hx : (compileEff b (p.child 0)).asExit? with _ | ex
  · rw [compileEff_exit_frame b hf hx]
    exact .pre (.step (step_push_exitFrame root _ _ _))
      (.frame (hb _ ⟨⟨_, _⟩, _⟩ _ (at_child hat 0) hagree) fun ex =>
        .pre (.pop (step_ofExit_exitFrame root ex _ _ _)) (.exit (.success (reifyExitVal ex))))
  · rw [compileEff_exit_fold b hf hx, show p.env = (p.child 0).env from rfl,
      denoteBlockB_of_asExit _ _ b _ ex hfrag hx]
    exact .exit (.success (reifyExitVal ex))

end arms


/-! ## Programs with no block -/

/-- An atom's detailed agreement (`CompilesBO`), read at the block meaning. -/
theorem compilesAt_of_compilesBO {σ : Type}
    {A : List (ParamTreeB table) → List (List ArgSite) → Prop}
    (host : Effects.Comodel (RowSig table) σ) (root : NativeEff) (k : Nat) {e : NativeEff}
    (he : LoopedDataRows table e = true) (h : CompilesBO host root k e) :
    CompilesAt A host root k e := by
  intro p here params hat _ s r
  rw [denoteBlockB_loopedDataRows table (bodiesOf root) k params e here.toAmbient p.env he]
  exact h p here.frames here.interruptible s r here.ctx hat

/-- A program of the row fragment with loops is a body, and compiles to its budgeted run whatever
its parameter stack: it reads no parameter and calls no block. -/
theorem compilesAt_loopedDataRows {σ : Type}
    {A : List (ParamTreeB table) → List (List ArgSite) → Prop}
    (host : Effects.Comodel (RowSig table) σ) (root : NativeEff) (k : Nat) :
    ∀ (e : NativeEff), LoopedDataRows table e = true →
      BodyRows table e = true ∧ CompilesAt A host root k e
  | .succeed v, h => ⟨rfl, compilesAt_of_compilesBO host root k h
      (compilesBO_of_finishes host root k h (compilesD_succeed host root v)
        (finishes_of_pure host fun _ => ⟨_, rfl⟩))⟩
  | .fail e, h => ⟨rfl, compilesAt_of_compilesBO host root k h
      (compilesBO_of_finishes host root k h (compilesD_fail host root e)
        (finishes_of_pure host fun _ => ⟨_, rfl⟩))⟩
  | .failCause c, h => ⟨rfl, compilesAt_of_compilesBO host root k h
      (compilesBO_of_finishes host root k h (compilesD_failCause host root c)
        (finishes_of_pure host fun _ => ⟨_, rfl⟩))⟩
  | .sync t, h => ⟨rfl, compilesAt_of_compilesBO host root k h
      (compilesBO_of_finishes host root k h (compilesD_sync host root t)
        (finishes_of_pure host fun _ => ⟨_, rfl⟩))⟩
  | .perform op _, h =>
    ⟨by cases op with
      | call _ => rfl
      | param _ => rfl
      | _ => exact h,
      compilesAt_of_compilesBO host root k h (compilesBO_perform host root k h)⟩
  | .suspend b, h =>
    have hb := compilesAt_loopedDataRows host root k b h
    ⟨hb.1, compilesBlk_suspend host root k hb.2⟩
  | .exit b, h =>
    have hb := compilesAt_loopedDataRows host root k b h
    ⟨hb.1, compilesBlk_exit host root k hb.1 hb.2⟩
  | .iterate _ _ _ _ _ body, h =>
    have hb := compilesAt_loopedDataRows host root k body h
    ⟨hb.1, compilesBlk_iterate host root k hb.2⟩
  | .bind a b, h =>
    have h' := Bool.and_eq_true_iff.mp h
    have ha := compilesAt_loopedDataRows host root k a h'.1
    have hb := compilesAt_loopedDataRows host root k b h'.2
    ⟨Bool.and_eq_true_iff.mpr ⟨ha.1, hb.1⟩, compilesBlk_bind host root k ha.2 hb.2⟩
  | .select _ _ a b, h =>
    have h' := Bool.and_eq_true_iff.mp h
    have ha := compilesAt_loopedDataRows host root k a h'.1
    have hb := compilesAt_loopedDataRows host root k b h'.2
    ⟨Bool.and_eq_true_iff.mpr ⟨ha.1, hb.1⟩, compilesBlk_select host root k ha.2 hb.2⟩
  | .catchCause a b, h =>
    have h' := Bool.and_eq_true_iff.mp h
    have ha := compilesAt_loopedDataRows host root k a h'.1
    have hb := compilesAt_loopedDataRows host root k b h'.2
    ⟨Bool.and_eq_true_iff.mpr ⟨ha.1, hb.1⟩, compilesBlk_catchCause host root k ha.2 hb.2⟩
  | .catchIf _ a b, h =>
    have h' := Bool.and_eq_true_iff.mp h
    have ha := compilesAt_loopedDataRows host root k a h'.1
    have hb := compilesAt_loopedDataRows host root k b h'.2
    ⟨Bool.and_eq_true_iff.mpr ⟨ha.1, hb.1⟩, compilesBlk_catchIf host root k ha.2 hb.2⟩
  | .onExit a b, h =>
    have h' := Bool.and_eq_true_iff.mp h
    have ha := compilesAt_loopedDataRows host root k a h'.1
    have hb := compilesAt_loopedDataRows host root k b h'.2
    ⟨Bool.and_eq_true_iff.mpr ⟨ha.1, hb.1⟩, compilesBlk_onExit host root k ha.2 hb.2⟩
  | .matchCause b v c, h =>
    have h' := Bool.and_eq_true_iff.mp h
    have hbv := Bool.and_eq_true_iff.mp h'.1
    have hb := compilesAt_loopedDataRows host root k b hbv.1
    have hv := compilesAt_loopedDataRows host root k v hbv.2
    have hc := compilesAt_loopedDataRows host root k c h'.2
    ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hb.1, hv.1⟩, hc.1⟩,
      compilesBlk_matchCause host root k hb.2 hv.2 hc.2⟩
  | .gen _, h | .uninterruptible _, h | .interruptible _, h | .yieldNow _, h
  | .awaitFiber _ _, h | .withFiber _, h | .scoped _, h | .acquireRelease _ _, h
  | .provideLayer _ _ _, h | .service _, h | .provideService _ _ _, h | .restore _ _, h
  | .defs _ _ _ _, h | .invoke _ _ _, h => absurd (h : false = true) Bool.false_ne_true

/-- Step of rows-block-host/R6; consumer: `compilesBlk_body` at an atom. -/
theorem compilesBlk_of_loopedDataRows {σ : Type} (host : Effects.Comodel (RowSig table) σ)
    (root : NativeEff) (k : Nat) (e : NativeEff) (he : LoopedDataRows table e = true) :
    CompilesBlk host root k e :=
  (compilesAt_loopedDataRows host root k e he).2

/-- **Every program of the row fragment with loops compiles to its detailed budgeted run**, at any
address of any root and any parameter stack: the block arms, asking nothing of the parameters. -/
theorem compilesBO {σ : Type} (host : Effects.Comodel (RowSig table) σ) (root : NativeEff)
    (k : Nat) (e : NativeEff) (he : LoopedDataRows table e = true) : CompilesBO host root k e := by
  intro p K i s r ctx hat
  have h := (compilesAt_loopedDataRows (A := fun _ _ => True) host root k e he).2
    p ⟨⟨ctx, i⟩, K⟩ [] hat trivial s r
  rwa [denoteBlockB_loopedDataRows table (bodiesOf root) k [] e ⟨ctx, i⟩ p.env he] at h

/-- **The forward agreement on loops, detailed** (the core of Q6b): a program of the row fragment
with loops, compiled at an address of the root, runs with calls where its detailed budgeted run
goes, at any budget and from any outer stack: to its exit, past the budget's count of steps at a
cut, or to a host call with the run's row and request, at its stores and host state, which the
host does not answer; or it diverges at the compile's frontier. `localRunC_compileB` is its
projection. A step of `localWaitC_to_rowsB` (Q6b, `Agreement/HostedLoop.lean`). -/
@[semantics "translation-simulation" (requirement := R6)]
theorem localRunC_compileBO {σ : Type} (host : Effects.Comodel (RowSig table) σ)
    (root : NativeEff) (k : Nat) (e : NativeEff) (p : Point) (K : List NCode) (i : Bool)
    (s : Stores) (r : σ) (hfrag : LoopedDataRows table e = true)
    (hat : Node.at_ (Node.eff root) p.path = some (Node.eff e)) (ctx : Ctx := emptyCtx) :
    RunsToDO host root K i k (fiberOf (compileEff e p) K i) s r
      (runRowsO host (denoteRowsB table k e p.env) s r) ctx ctx :=
  compilesBO host root k e hfrag p K i s r ctx hat

/-- **The forward agreement on loops** (Q5): a program of the row fragment with loops, compiled at
an address of the root, runs with calls where its budgeted meaning goes at any budget, from any
outer stack, or diverges at the compile's frontier; at a budget cut the run is still going after
the budget's count of steps. The detailed agreement's projection (`RunsToDO.project`).
`localRunC_compile` is its straight instance, `localRun_compileB` its host-free one. A step of
`hostRunB_waits` and `localRunC_compile`. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem localRunC_compileB {σ : Type} (host : Effects.Comodel (RowSig table) σ)
    (root : NativeEff) (k : Nat) (e : NativeEff) (p : Point) (K : List NCode) (i : Bool)
    (s : Stores) (r : σ) (hfrag : LoopedDataRows table e = true)
    (hat : Node.at_ (Node.eff root) p.path = some (Node.eff e)) (ctx : Ctx := emptyCtx) :
    RunsToDB host root K i k (fiberOf (compileEff e p) K i) s r (hostRunB host k e p.env s r) ctx ctx := by
  have h := (localRunC_compileBO host root k e p K i s r hfrag hat ctx).project
  rw [← runRowsH_eq_project] at h
  exact h

/-- **A program of the fragment, compiled at an address of the root, runs with calls where its
meaning under the reply tape goes** (slice H8): from any outer stack `K` and mask `i`, to its
exit's fiber over its stores with the replies left; or, when the meaning is the frontier, to a
host call with no reply left. Where the compile budget does not reach, the run may instead
diverge at the compile's frontier (`RunsToD`). The loop agreement (`localRunC_compileB`) at any
budget, read through the conservative connector (`hostRunB_of_straightRows`): a straight program
is never cut. A step of `denoteRows_eq_session` (concept `translation-simulation`, R6); its
consumer is `meaning_settled` (`Agreement/Hosted.lean`). Reach: `StraightRows`, every compile
budget, every root, every reply tape. It does not establish a run of the machine, nor anything
of a fiber, a scope or a loop. -/
theorem localRunC_compile {σ : Type} (host : Effects.Comodel (RowSig table) σ) (root : NativeEff) :
    ∀ (e : NativeEff) (p : Point) (K : List NCode) (i : Bool) (s : Stores) (r : σ) (ctx : Ctx),
      StraightRows table e = true → Node.at_ (Node.eff root) p.path = some (Node.eff e) →
      RunsToD host root K i (fiberOf (compileEff e p) K i) s r (hostRun host e p.env s r) ctx ctx := by
  intro e p K i s r ctx hst hat
  have h := localRunC_compileB host root 0 e p K i s r (loopedDataRows_of_straightRows e hst) hat ctx
  rw [hostRunB_of_straightRows host 0 e p.env s r hst] at h
  rcases hx : hostRun host e p.env s r with _ | ⟨ex, st⟩
  · rw [hx] at h
    exact h
  · rw [hx] at h
    exact h

/-! ## Definition blocks -/
/-- Step of rows-block-host/R6; consumer: `compilesBlk` at a program parameter.
The related frame supplies the passed tree, including malformed missing-index cases. -/
theorem compilesBlk_param {σ : Type} (host : Effects.Comodel (RowSig table) σ)
    (root : NativeEff) (k j : Nat) (request : Term) :
    CompilesBlk host root k (.perform (.param j) request) := by
  intro p here params hat hagree
  rcases hf : p.fuel with _ | _
  · exact .of_zero hf
  rw [compileEff_perform (.param j) request hf]
  refine .pre (.step (step_suspended root p (suspendBodyAt_param hf hat) _ _)) ?_
  rw [denoteBlockB_param]
  dsimp only
  cases evalTerm p.env request with
  | none => exact .exit badShapeExit
  | some w =>
    revert hagree
    cases p.params with
    | nil => rintro rfl; exact .exit badShapeExit
    | cons top rest =>
      rintro ⟨length, agree⟩
      dsimp only
      cases hsite : top[j]? with
      | none =>
        rw [List.getElem?_eq_none_iff.mpr (length ▸ List.getElem?_eq_none_iff.mp hsite)]
        exact .exit badShapeExit
      | some site =>
        have bound := length ▸ (List.getElem?_eq_some_iff.mp hsite).1
        rw [List.getElem?_eq_getElem bound]
        exact agree j _ site (List.getElem?_eq_getElem bound) hsite w _ here rfl rfl rfl

/-- Step of rows-block-host/R6; consumer: the call and invocation arms of `compilesBlk`.
A definition path exists exactly at the selected body index. -/
private theorem defBodyPath_lookup (root : NativeEff) (j : Nat) :
    defBodyPath root j = ((bodiesOf root)[j]?).map (fun _ => 0 :: List.replicate j 1 ++ [0]) := by
  cases root with
  | defs declarations bodies main layers =>
    change (if j < bodies.toList.length then some (0 :: List.replicate j 1 ++ [0]) else none) =
      (bodies.toList[j]?).map (fun _ => 0 :: List.replicate j 1 ++ [0])
    cases hb : bodies.toList[j]? with
    | none =>
      have hbound := List.getElem?_eq_none_iff.mp hb
      rw [ite_eq_right (Nat.not_lt.mpr hbound)]
      rfl
    | some body =>
      have hlt := (List.getElem?_eq_some_iff.mp hb).1
      rw [ite_eq_left hlt]
      rfl
  | _ => rfl

/-- Step of rows-block-host/R6; consumer: a call and an invocation at a positive budget.
Both suspend once, and enter the definition's body with the request alone, under one more frame of
arguments. That step pays one unit of the budget. -/
theorem follows_entry {σ : Type} {host : Effects.Comodel (RowSig table) σ} {root : NativeEff}
    {k : Nat} (ih : ∀ body ∈ bodiesOf root, CompilesBlk host root k body)
    {p : Point} {here : Spot} {index : Nat} {request : Term} {args : List (ParamTreeB table)}
    {sites : List ArgSite}
    (code : suspendBodyAt root (EffThunk.body { p with completed := [] }) =
      match evalTerm p.env request, defBodyPath root index with
      | some v, some path => resolve root { ({ p with completed := [] } : Point).redirect path with
          env := [v], params := sites :: p.params, call := p.path :: p.call }
      | _, _ => badShape)
    (hagree : ParamsAgree host root k args (sites :: p.params)) :
    Follows host root (k + 1) (here.fiber (Prim.suspend (EffThunk.body p))) here.ctx
      (match evalTerm p.env request with
        | some v => match (bodiesOf root)[index]? with
          | some body => denoteBlockB table (bodiesOf root) k args body here.toAmbient [v]
          | none => pure (some badShapeExit)
        | none => pure (some badShapeExit)) here := by
  refine .turn (step_suspended root p code _ _) ?_
  rw [defBodyPath_lookup]
  cases evalTerm p.env request with
  | none => cases (bodiesOf root)[index]? <;> exact .exit badShapeExit
  | some v =>
    cases hb : (bodiesOf root)[index]? with
    | none => exact .exit badShapeExit
    | some body =>
      exact (ih body (List.mem_of_getElem? hb)).enter here
        (defBodyPath_body (by rw [defBodyPath_lookup, hb]; rfl) hb) hagree

/-- Step of rows-block-host/R6; consumer: a call and an invocation at budget zero. -/
theorem follows_entry_zero {σ : Type} {host : Effects.Comodel (RowSig table) σ} {root : NativeEff}
    {p : Point} {here : Spot} {request : Term}
    (code : evalTerm p.env request = none →
      suspendBodyAt root (EffThunk.body { p with completed := [] }) = badShape) :
    Follows host root 0 (here.fiber (Prim.suspend (EffThunk.body p))) here.ctx
      (match (motive := _ → Effects.Program (RowsSig table) (Option ExitV))
          evalTerm p.env request with
        | some _ => pure none
        | none => pure (some badShapeExit)) here := by
  cases hv : evalTerm p.env request with
  | some v => exact .cut
  | none => exact .pre (.step (step_suspended root p (code hv) _ _)) (.exit badShapeExit)

/-- Step of rows-block-host/R6; consumer: `compilesBlk` at each budget.
A call passes no program, so its frame of arguments is empty. -/
theorem compilesBlk_call {σ : Type} (host : Effects.Comodel (RowSig table) σ) (root : NativeEff)
    (j : Nat) (request : Term) : ∀ k, (∀ l, k = l + 1 → ∀ body ∈ bodiesOf root,
      CompilesBlk host root l body) → CompilesBlk host root k (.perform (.call j) request) := by
  intro k ih p here params hat hagree
  rcases hf : p.fuel with _ | _
  · exact .of_zero hf
  rw [compileEff_perform (.call j) request hf]
  cases k with
  | zero =>
    rw [denoteBlockB_call_zero]
    exact follows_entry_zero fun hv =>
      (suspendBodyAt_call (q := loopPoint p) hf hat).trans (by dsimp only; rw [hv])
  | succ k =>
    rw [denoteBlockB_call_succ]
    exact follows_entry (ih k rfl) (suspendBodyAt_call hf hat)
      ⟨rfl, fun _ _ _ impossible => by cases impossible⟩

/-- Step of rows-block-host/R6; consumer: `invocationParams`.
An invocation retains one site per supplied argument. -/
private theorem argSites_length (path : List Nat) (env : List Val) :
    ∀ args : Effs NativeOp, (argSitesAt path env args).length = args.toList.length
  | .nil => rfl
  | .cons head tail => by
    simp only [argSitesAt, Effs.toList, List.length_cons, argSites_length (path ++ [1]) env tail]

/-- Step of rows-block-host/R6; consumer: `compilesBlk_invoke`.
Captured arguments retain the caller's budget and lexical frame; their cut bound weakens once. -/
private theorem invocationParams {σ : Type} (host : Effects.Comodel (RowSig table) σ)
    (root : NativeEff) (k : Nat) (p : Point) (index : Nat) (request : Term)
    (args : Effs NativeOp) (params : List (ParamTreeB table))
    (hat : Node.at_ (Node.eff root) p.path = some (Node.eff (.invoke index request args)))
    (hagree : ParamsAgree host root (k + 1) params p.params)
    (hargs : ∀ arg ∈ args.toList, CompilesBlk host root (k + 1) arg) :
    ParamsAgree host root k
      (args.toList.map fun arg here w =>
        denoteBlockB table (bodiesOf root) (k + 1) params arg here (p.env ++ [w]))
      (argSitesAt (p.path ++ [0]) p.env args :: p.params) := by
  refine ⟨by rw [List.length_map, argSites_length], ?_⟩
  intro j f site hf hsite w q here hpath henv hstack
  rw [List.getElem?_map] at hf
  obtain ⟨arg, harg, rfl⟩ := Option.map_eq_some_iff.mp hf
  obtain ⟨hnode, hcaptured⟩ := argSitesAt_body hat harg hsite
  dsimp only
  rw [show p.env ++ [w] = q.env by rw [henv, hcaptured]]
  exact ((hargs arg (List.mem_of_getElem? harg)).enter here (hpath ▸ hnode)
    (hstack ▸ hagree)).mono (Nat.le_succ k)

/-- Step of rows-block-host/R6; consumer: `compilesBlk` at each budget.
A definition receives its captured arguments under the caller's lexical frame. -/
theorem compilesBlk_invoke {σ : Type} (host : Effects.Comodel (RowSig table) σ) (root : NativeEff)
    (index : Nat) (request : Term) (args : Effs NativeOp) : ∀ k, (∀ l, k = l + 1 →
      ∀ body ∈ bodiesOf root, CompilesBlk host root l body) →
      (∀ arg ∈ args.toList, CompilesBlk host root k arg) →
      CompilesBlk host root k (.invoke index request args) := by
  intro k ih hargs p here params hat hagree
  rcases hf : p.fuel with _ | _
  · exact .of_zero hf
  rw [compileEff_invoke index request args hf]
  cases k with
  | zero =>
    rw [denoteBlockB_invoke_zero]
    exact follows_entry_zero fun hv =>
      (suspendBodyAt_invoke (q := loopPoint p) hf hat).trans (by dsimp only; rw [hv])
  | succ k =>
    rw [denoteBlockB_invoke_succ]
    exact follows_entry (ih k rfl) (suspendBodyAt_invoke hf hat)
      (invocationParams host root k p index request args params hat hagree hargs)

mutual
/-- Step of rows-block-host/R6; consumer: `compilesBlk` at each fixed budget.
The structural induction delegates calls to the outer budget induction. -/
private theorem compilesBlk_body {σ : Type} (host : Effects.Comodel (RowSig table) σ)
    (root : NativeEff) (k : Nat)
    (hcall : ∀ j request, CompilesBlk host root k (.perform (.call j) request))
    (hinvoke : ∀ index request args,
      (∀ arg ∈ args.toList, CompilesBlk host root k arg) →
      CompilesBlk host root k (.invoke index request args)) :
    ∀ e, BodyRows table e = true → CompilesBlk host root k e
  | .succeed v, _ => compilesBlk_of_loopedDataRows host root k _ rfl
  | .fail e, _ => compilesBlk_of_loopedDataRows host root k _ rfl
  | .failCause cause, _ => compilesBlk_of_loopedDataRows host root k _ rfl
  | .sync t, _ => compilesBlk_of_loopedDataRows host root k _ rfl
  | .perform op request, he => by
    cases op with
    | call j => exact hcall j request
    | param j => exact compilesBlk_param host root k j request
    | _ => exact compilesBlk_of_loopedDataRows host root k _ he
  | .suspend b, he => compilesBlk_suspend host root k
      (compilesBlk_body host root k hcall hinvoke b he)
  | .exit b, he => compilesBlk_exit host root k he
      (compilesBlk_body host root k hcall hinvoke b he)
  | .iterate c initial test step result b, he => compilesBlk_iterate host root k
      (compilesBlk_body host root k hcall hinvoke b he)
  | .bind a b, he => by
    have ha : BodyRows table a = true := (Bool.and_eq_true_iff.mp he).1
    have hb : BodyRows table b = true := (Bool.and_eq_true_iff.mp he).2
    exact compilesBlk_bind host root k (compilesBlk_body host root k hcall hinvoke a ha)
      (compilesBlk_body host root k hcall hinvoke b hb)
  | .select t d a b, he => by
    have ha : BodyRows table a = true := (Bool.and_eq_true_iff.mp he).1
    have hb : BodyRows table b = true := (Bool.and_eq_true_iff.mp he).2
    exact compilesBlk_select host root k (compilesBlk_body host root k hcall hinvoke a ha)
      (compilesBlk_body host root k hcall hinvoke b hb)
  | .catchCause b h, he => by
    have hb : BodyRows table b = true := (Bool.and_eq_true_iff.mp he).1
    have hh : BodyRows table h = true := (Bool.and_eq_true_iff.mp he).2
    exact compilesBlk_catchCause host root k (compilesBlk_body host root k hcall hinvoke b hb)
      (compilesBlk_body host root k hcall hinvoke h hh)
  | .catchIf t b h, he => by
    have hb : BodyRows table b = true := (Bool.and_eq_true_iff.mp he).1
    have hh : BodyRows table h = true := (Bool.and_eq_true_iff.mp he).2
    exact compilesBlk_catchIf host root k (compilesBlk_body host root k hcall hinvoke b hb)
      (compilesBlk_body host root k hcall hinvoke h hh)
  | .matchCause b v c, he => by
    have hb : BodyRows table b = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp he).1).1
    have hv : BodyRows table v = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp he).1).2
    have hc : BodyRows table c = true := (Bool.and_eq_true_iff.mp he).2
    exact compilesBlk_matchCause host root k (compilesBlk_body host root k hcall hinvoke b hb)
      (compilesBlk_body host root k hcall hinvoke v hv) (compilesBlk_body host root k hcall hinvoke c hc)
  | .onExit b f, he => by
    have hb : BodyRows table b = true := (Bool.and_eq_true_iff.mp he).1
    have hf : BodyRows table f = true := (Bool.and_eq_true_iff.mp he).2
    exact compilesBlk_onExit host root k (compilesBlk_body host root k hcall hinvoke b hb)
      (compilesBlk_body host root k hcall hinvoke f hf)
  | .invoke index request args, he =>
    hinvoke index request args (compilesBlk_args host root k hcall hinvoke args he)
  | .withFiber action, he => by
    cases action
    case context keys => exact compilesBlk_context host root k keys
    case getInterruptible => exact compilesBlk_getInterruptible host root k
    all_goals cases he
  | .service key, _ => compilesBlk_service host root k key
  | .provideService key value body, he => compilesBlk_provideService host root k key value
      (compilesBlk_body host root k hcall hinvoke body he)
  | .provideContext context body, he => compilesBlk_provideContext host root k context he
      (compilesBlk_body host root k hcall hinvoke body he)
  | .uninterruptible b, he => compilesBlk_uninterruptible host root k
      (compilesBlk_body host root k hcall hinvoke b he)
  | .interruptible b, he => compilesBlk_interruptible host root k
      (compilesBlk_body host root k hcall hinvoke b he)
  | .restore saved b, he => compilesBlk_restore host root k saved
      (compilesBlk_body host root k hcall hinvoke b he)
  | .gen _, he | .yieldNow _, he | .awaitFiber _ _, he | .scoped _, he | .acquireRelease _ _, he
  | .provideLayer _ _ _, he
  | .defs _ _ _ _, he => absurd (he : false = true) Bool.false_ne_true

/-- Step of rows-block-host/R6; consumer: `compilesBlk_body` at invocation.
The argument-spine induction supplies each body's structural compilation witness. -/
private theorem compilesBlk_args {σ : Type} (host : Effects.Comodel (RowSig table) σ)
    (root : NativeEff) (k : Nat)
    (hcall : ∀ j request, CompilesBlk host root k (.perform (.call j) request))
    (hinvoke : ∀ index request args,
      (∀ arg ∈ args.toList, CompilesBlk host root k arg) →
      CompilesBlk host root k (.invoke index request args)) :
    ∀ args : Effs NativeOp, cata_effs (bodyRowsAlg table) args = true →
      ∀ arg ∈ args.toList, CompilesBlk host root k arg
  | .nil, _, arg, member => by
    simp only [Effs.toList, List.not_mem_nil] at member
  | .cons head tail, he, arg, member => by
    have hhead : BodyRows table head = true := (Bool.and_eq_true_iff.mp he).1
    have htail : cata_effs (bodyRowsAlg table) tail = true := (Bool.and_eq_true_iff.mp he).2
    have hm : arg = head ∨ arg ∈ tail.toList := List.mem_cons.mp member
    cases hm with
    | inl same =>
      subst arg
      exact compilesBlk_body host root k hcall hinvoke head hhead
    | inr rest => exact compilesBlk_args host root k hcall hinvoke tail htail arg rest
end

/-- Step of `rows-block-host`, R6. Consumer: `compilesBlk_root`.
Reach: `BodyRows` inside a `BlockRows` root at every meaning budget.
The local relation uses the invocation context. No machine progress or host conformance follows. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem compilesBlk {σ : Type} (host : Effects.Comodel (RowSig table) σ)
    (root : NativeEff) (hroot : BlockRows table root = true) :
    ∀ k e, BodyRows table e = true → CompilesBlk host root k e := by
  intro k
  induction k with
  | zero =>
    exact compilesBlk_body host root 0
      (fun j request => compilesBlk_call host root j request 0 nofun)
      (fun index request args => compilesBlk_invoke host root index request args 0 nofun)
  | succ k ih =>
    have bodies : ∀ l, k + 1 = l + 1 → ∀ body ∈ bodiesOf root, CompilesBlk host root l body := by
      rintro l ⟨⟩ body member
      exact ih body (bodiesOf_blockRows table root hroot body member)
    exact compilesBlk_body host root (k + 1)
      (fun j request => compilesBlk_call host root j request (k + 1) bodies)
      (fun index request args => compilesBlk_invoke host root index request args (k + 1) bodies)

/-- Step of `rows-block-host`, R6. Consumer: `localRunC_to_blockB`.
Reach: a root of `BlockRows` at the empty parameter stack, including exhausted compile fuel.
This forward relation establishes no progress. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem compilesBlk_root {σ : Type} (host : Effects.Comodel (RowSig table) σ)
    (root : NativeEff) (hroot : BlockRows table root = true) (k : Nat) (p : Point)
    (K : List NCode) (i : Bool) (s : Stores) (r : σ) (ctx : Ctx)
    (hp : p.path = []) (hpar : p.params = []) :
    RunsToDO (ctx := ctx) (postCtx := ctx) host root K i k (fiberOf (compileEff root p) K i) s r
      (runRowsO host (denoteBlockB table (bodiesOf root) k [] root ⟨ctx, i⟩ p.env) s r) := by
  have none : ∀ root', ParamsAgree host root' k ([] : List (ParamTreeB table)) p.params :=
    fun _ => hpar ▸ rfl
  cases root with
  | defs declarations bodies main layers =>
    cases layers with
    | cons _ _ => cases hroot
    | nil =>
      cases hf : p.fuel with
      | zero => exact RunsToDO.of_zero hf
      | succ fuel =>
        rw [compileEff_defs declarations bodies main .nil hf, denoteBlockB_defs]
        refine compilesBlk host _ hroot k main (Bool.and_eq_true_iff.mp hroot).2 (p.child 1)
          ⟨⟨ctx, i⟩, K⟩ [] ?_ (none _) s r
        simp only [Point.child, hp, List.nil_append, Node.at_, Node.child, Option.bind_some]
  | _ => exact compilesBlk host _ hroot k _ hroot p ⟨⟨ctx, i⟩, K⟩ [] (hp ▸ rfl) (none _) s r

end Effect4.Program.Agreement
