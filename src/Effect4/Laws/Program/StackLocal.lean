import Effect4.Laws.Program.Moves
import Effect4.Laws.Machine.MaskBracket

/-!
# Laws.Program.StackLocal — an evaluation that goes on is the same over more frames

The frame rule of the native evaluator: run a fiber with frames `below` under its stack, and an
evaluation that does not finish is the same evaluation, with `below` under the result's stack and
the same machine, latch, outcome and nested commands. The frames under the region are not read and
not written.

* `GoesOn`: the evaluation did not finish. Where it finishes, its pop answered nothing, and over
  more frames the pop goes on into them: the region has ended.
* The levels: `stepFrame_under`, `finalizerOr_under`, then the evaluator.

Placement (AGENTS.md, Trust):

- concept `scope-lifetime-finalization` (`docs/core/semantics.md` §2.3), the region bracket; the
  registry claim `stack-local`, role compatibility (the research note
  `git:9455bff50:docs/research/2026-10-11-machine-from-the-base/README.md`, B3);
- reach: every native evaluation that does not finish, at every machine, fiber, interpreter and
  stack of frames under it;
- it states one evaluation. Along a run, through `Machine.Lift`, it gives the shape that
  `compiled_region_bracket` takes as its premise `inside`; that lift is not here;
- consumers: that lift, then Semaphore's protected permit and Pool's `use` (R11).
-/

set_option autoImplicit false

namespace Effect4.Program.Moves

open Effect4 Effect4.Machine Effect4.Program

/-- The native iteration result. -/
abbrev NIter := Iter EffName EffThunk Val Err Defect FiberId Ann Ctx Stores

/-- The run fiber with frames `below` under its stack. -/
def fiberUnder (f : NFiber) (below : List NCode) : NFiber :=
  { f with frame := f.frame.under below }

/-- An iteration result with frames `below` under its fiber's stack. -/
def iterUnder (it : NIter) (below : List NCode) : NIter :=
  { it with fiber := fiberUnder it.fiber below }

/-- The pop of an exit: a value demands `contA`, a cause demands `contE` and skips. -/
abbrev exitPop (f : NFrame) (exit : ExitV) :
    FramePop EffName EffThunk Val Err Defect FiberId Ann :=
  f.getCont (match exit with | .success _ => Arm.contA | .failure _ => Arm.contE)
    (match exit with | .success _ => false | .failure _ => true)
    (match exit with | .success _ => none | .failure cause => some cause)

/-- An evaluation that goes on: its outcome is no exit. -/
def GoesOn (it : NIter) : Prop :=
  ∀ exit, it.outcome ≠ Outcome.finished exit

/-- The frame machine's step, delegated: where it goes on, it is the same over more frames. -/
theorem stepFrame_under (interp : NInterp) (m : NativeMachine) (f : NFiber) (yielding : Bool)
    (below : List NCode) (going : GoesOn (evaluatePrim.stepFrame interp m f yielding)) :
    evaluatePrim.stepFrame interp m (fiberUnder f below) yielding =
      iterUnder (evaluatePrim.stepFrame interp m f yielding) below := by
  unfold evaluatePrim.stepFrame at going ⊢
  cases hs : f.frame.step interp.toPrimInterp with
  | mk step events =>
    cases step with
    | running next =>
      have pair := FrameFiber.step_under_pair interp.toPrimInterp f.frame below next events hs
      simp only [fiberUnder, pair]
      rfl
    | finished exit =>
      simp only [hs, evaluatePrim.finishFrame] at going
      exact absurd rfl (going exit)

/-- An exit whose pop answers nothing finishes: it is no evaluation that goes on. -/
theorem stepFrame_unanswered (interp : NInterp) (m : NativeMachine) (f : NFiber) (yielding : Bool)
    (exit : ExitV) (current : f.frame.current = Prim.ofExit exit)
    (unanswered : (exitPop f.frame exit).answer = ContAnswer.empty) :
    ¬GoesOn (evaluatePrim.stepFrame interp m f yielding) := by
  intro going
  have finished : ∃ last events, f.frame.step interp.toPrimInterp = (FrameStep.finished last, events) := by
    cases exit with
    | success value =>
      simp only [FrameFiber.step, current, Prim.ofExit]
      exact ⟨_, _, FrameFiber.resumeValue_empty _ _ _ _ unanswered⟩
    | failure cause =>
      simp only [FrameFiber.step, current, Prim.ofExit]
      exact ⟨_, _, FrameFiber.resumeCause_empty _ _ _ _ unanswered⟩
  obtain ⟨last, events, finished⟩ := finished
  unfold evaluatePrim.stepFrame at going
  simp only [finished, evaluatePrim.finishFrame] at going
  exact going last rfl

/-- A pop that answers is the same pop over more frames. -/
theorem exitPop_under (f : NFrame) (below : List NCode) (exit : ExitV)
    (answered : (exitPop f exit).answer ≠ ContAnswer.empty) :
    exitPop (f.under below) exit =
      { exitPop f exit with fiber := (exitPop f exit).fiber.under below } :=
  FrameFiber.getCont_under_answered f below _ _ _ answered

/-- The exit that a pop delivers does not read the popped fiber. -/
theorem deliveredExit_under (pop : FramePop EffName EffThunk Val Err Defect FiberId Ann)
    (fiber : NFrame) (exit : ExitV) :
    FramePop.deliveredExit { pop with fiber } exit = pop.deliveredExit exit := by
  cases exit <;> rfl

/-- An exit meeting the stack, where the fiber's code is that exit: where it goes on, its pop
answered above the frames `below`, and it is the same over them. -/
theorem finalizerOr_under (interp : NInterp) (m : NativeMachine) (f : NFiber) (yielding : Bool)
    (exit : ExitV) (below : List NCode) (current : f.frame.current = Prim.ofExit exit)
    (going : GoesOn (evaluatePrim.finalizerOr interp m f yielding exit)) :
    evaluatePrim.finalizerOr interp m (fiberUnder f below) yielding exit =
      iterUnder (evaluatePrim.finalizerOr interp m f yielding exit) below := by
  unfold evaluatePrim.finalizerOr at going ⊢
  dsimp only at going ⊢
  generalize wide : (fiberUnder f below).frame.getCont _ _ _ = over at ⊢
  generalize whole : f.frame.getCont _ _ _ = pop at going ⊢
  replace wide : exitPop (f.frame.under below) exit = over := by cases exit <;> exact wide
  replace whole : exitPop f.frame exit = pop := by cases exit <;> exact whole
  have answers : pop.answer ≠ ContAnswer.empty := fun none =>
    stepFrame_unanswered interp m f yielding exit current ((congrArg FramePop.answer whole).trans none)
      (by simp only [none] at going; exact going)
  obtain rfl : over = { pop with fiber := pop.fiber.under below } :=
    wide.symm.trans (whole ▸ exitPop_under f.frame below exit (whole ▸ answers))
  simp only [deliveredExit_under]
  cases answered : pop.answer with
  | empty => exact absurd answered answers
  | deferred | replacement =>
    simp only [answered] at going
    exact stepFrame_under _ _ _ _ _ going
  | frame answering =>
    simp only [answered] at going
    cases answering
    case onExit body fin flag =>
      cases program : interp.finalizerProgram fin (pop.deliveredExit exit) with
      | some code =>
        simp only [program]
        rfl
      | none =>
        simp only [program] at going ⊢
        exact stepFrame_under _ _ _ _ _ going
    all_goals exact stepFrame_under _ _ _ _ _ going

/-- The parallel close's forks read the host's mask and context, never its stack. -/
theorem forkFinalizers_under (interp : NInterp) (host : NFiber) (below : List NCode) :
    ∀ (m : NativeMachine) (programs : List NCode),
      forkFinalizers interp m (fiberUnder host below) programs = forkFinalizers interp m host programs
  | m, [] => rfl
  | m, program :: rest => by
    simp only [forkFinalizers]
    rw [forkFinalizers_under interp host below _ rest]
    rfl

/-- Every `withFiber` action is the same over more frames: none reads the stack, and the mask and
the unmask push their restoring frame on top. -/
theorem withFiber_under (interp : NInterp) (m : NativeMachine) (f : NFiber) (yielding : Bool)
    (action : NAction) (below : List NCode) :
    evaluatePrim.withFiber interp m (fiberUnder f below) yielding action =
      iterUnder (evaluatePrim.withFiber interp m f yielding action) below := by
  cases action with
  | fork program options site =>
    cases now : options.startImmediately <;>
      simp only [evaluatePrim.withFiber, spawn, start, now, fiberUnder, iterUnder] <;> rfl
  | forkIn program options scope site =>
    cases now : options.startImmediately <;>
      simp only [evaluatePrim.withFiber, spawn, start, now, fiberUnder, iterUnder] <;> rfl
  | forkScoped program options site =>
    cases scope : interp.ambientScope f.context with
    | none => simp only [evaluatePrim.withFiber, fiberUnder, iterUnder, scope]; rfl
    | some s =>
      cases now : options.startImmediately <;>
        simp only [evaluatePrim.withFiber, spawn, start, now, fiberUnder, iterUnder, scope] <;> rfl
  | ambientScope =>
    cases scope : interp.ambientScope f.context <;>
      simp only [evaluatePrim.withFiber, fiberUnder, iterUnder, scope] <;> rfl
  | runIn target scope => rfl
  | interrupt target => rfl
  | interruptAs target who =>
    cases found : m.fiber? target <;>
      simp only [evaluatePrim.withFiber, evaluatePrim.interruptAs, fiberUnder, iterUnder, found]
  | interruptScoped target =>
    rcases Decidable.em (target = f.id) with same | other
    · have same' : target = (fiberUnder f below).id := same
      simp only [evaluatePrim.withFiber, ite_eq_left same', ite_eq_left same]
      rfl
    · have other' : ¬target = (fiberUnder f below).id := other
      simp only [evaluatePrim.withFiber, ite_eq_right other', ite_eq_right other]
      rfl
  | interruptAll targets interruptor => rfl
  | awaitAll targets =>
    cases walk : countdownWalk { m with nextToken := m.nextToken + 1 } targets [] with
    | mk exits rest =>
      cases rest <;> simp only [evaluatePrim.withFiber, countdownParkEdits, fiberUnder, iterUnder, walk,
        RunFiber.park] <;> rfl
  | awaitAllFailFast targets =>
    cases walk : countdownWalk { m with nextToken := m.nextToken + 1 } targets [] with
    | mk exits rest =>
      cases rest <;> simp only [evaluatePrim.withFiber, countdownParkEdits, fiberUnder, iterUnder, walk,
        RunFiber.park] <;> rfl
  | snapshotChildren => rfl
  | awaitNewChildren snapshot =>
    cases walk : countdownWalk { m with nextToken := m.nextToken + 1 }
        (f.children.filter fun c => !(snapshot.contains c)) [] with
    | mk exits rest =>
      cases rest <;> simp only [evaluatePrim.withFiber, countdownParkEdits, fiberUnder, iterUnder, walk,
        RunFiber.park] <;> rfl
  | raceAll entrants site => rfl
  | raceAllFirst entrants site => rfl
  | setInterruptible body flag =>
    cases flag <;> cases mask : f.frame.interruptible <;>
      simp only [evaluatePrim.withFiber, fiberUnder, iterUnder, FrameFiber.uninterruptible,
        FrameFiber.interruptibleRegion, FrameFiber.setFiberInterruptible, FrameFiber.under, mask,
        ↓reduceIte, Bool.false_eq_true]
    all_goals rfl
  | setContext context => rfl
  | getContext => rfl
  | getId => rfl
  | closeScope scope exit =>
    cases closed : interp.closeScope scope exit f.frame.interruptible f.id m.state with
    | none => simp only [evaluatePrim.withFiber, fiberUnder, iterUnder, FrameFiber.under, closed]
    | some result =>
      obtain ⟨state, program⟩ := result
      cases program with
      | none => simp only [evaluatePrim.withFiber, fiberUnder, iterUnder, FrameFiber.under, closed]
      | some program =>
        simp only [evaluatePrim.withFiber, fiberUnder, iterUnder, FrameFiber.under, closed]
        cases mask : f.frame.interruptible <;>
          simp only [FrameFiber.uninterruptible, mask, ↓reduceIte, Bool.false_eq_true]
        all_goals rfl
  | closePar finalizers =>
    simp only [evaluatePrim.withFiber]
    rw [forkFinalizers_under]
    rfl
  | refuse cause => rfl
  | dropObservers token => rfl
  | cancelRace race =>
    cases found : m.race? race <;>
      simp only [evaluatePrim.withFiber, fiberUnder, iterUnder, found]
    all_goals rfl
  | getInterruptible =>
    cases mask : f.frame.interruptible <;>
      simp only [evaluatePrim.withFiber, fiberUnder, iterUnder, FrameFiber.uninterruptible,
        FrameFiber.under, mask, ↓reduceIte, Bool.false_eq_true]
    all_goals rfl

/-- **One primitive evaluation that goes on is the same over more frames.** -/
@[semantics "scope-lifetime-finalization" (requirement := R11)]
theorem evaluatePrim_under (interp : NInterp) (m : NativeMachine) (f : NFiber) (yielding : Bool)
    (below : List NCode) (going : GoesOn (evaluatePrim interp m f yielding)) :
    evaluatePrim interp m (fiberUnder f below) yielding =
      iterUnder (evaluatePrim interp m f yielding) below := by
  have current : (fiberUnder f below).frame.current = f.frame.current := rfl
  unfold evaluatePrim at going ⊢
  rw [current]
  split
  · rfl
  · rename_i register withSignal cancel hc
    cases reg : interp.registerAsync register f.id m.nextToken m.state with
    | mk state immediate =>
      cases immediate with
      | some next =>
        simp only [fiberUnder, iterUnder, reg]
        rfl
      | none =>
        cases signal : (withSignal || cancel.isSome) <;>
          simp only [fiberUnder, iterUnder, reg, RunFiber.park, FrameFiber.under,
            ↓reduceIte, Bool.false_eq_true]
        all_goals rfl
  · rename_i notYield notAsync
    cases park : interp.parkOf f.frame.current with
    | none =>
      simp only [park] at going ⊢
      cases hc : f.frame.current
      case withFiber thunk =>
        cases action : interp.withFiberOf thunk with
        | some act =>
          simp only [action]
          exact withFiber_under _ _ _ _ _ _
        | none =>
          simp only [hc, action] at going ⊢
          exact stepFrame_under _ _ _ _ _ going
      case sync thunk =>
        cases st : interp.syncState thunk m.state <;> simp only [st]
        all_goals rfl
      case success value =>
        simp only [hc] at going
        exact finalizerOr_under _ _ _ _ _ _ hc going
      case failure cause =>
        simp only [hc] at going
        exact finalizerOr_under _ _ _ _ _ _ hc going
      case yieldNowWith priority => exact absurd hc (notYield priority)
      case async register withSignal cancel => exact absurd hc (notAsync register withSignal cancel)
      all_goals
        simp only [hc] at going
        exact stepFrame_under _ _ _ _ _ going
    | some result =>
      cases result with
      | error cause =>
        simp only []
        rfl
      | ok kind =>
        cases kind with
        | race raceId =>
          cases found : m.race? raceId <;> simp only [registerRace, found]
          all_goals rfl
        | awaitAll targets =>
          cases walk : countdownWalk { m with nextToken := m.nextToken + 1 } targets [] with
          | mk exits rest =>
            cases rest <;> simp only [countdownParkEdits, walk, fiberUnder, iterUnder, RunFiber.park]
            all_goals rfl
        | join target mode =>
          cases found : m.fiber? target with
          | none =>
            simp only [found]
            rfl
          | some t =>
            cases ex : t.exit <;> simp only [found, ex, fiberUnder, iterUnder, RunFiber.park]
            all_goals rfl

/-- An evaluation of an exit whose pop answers nothing finishes, at the native interpreter: an exit
is no park, so it meets the stack, and an unanswered pop yields. A step of `exitScoped_under`. -/
theorem evaluatePrim_exit_unanswered (root : NativeEff) (table : RowTable) (m : NativeMachine)
    (f : NFiber) (yielding : Bool) (exit : ExitV) (current : f.frame.current = Prim.ofExit exit)
    (unanswered : (exitPop f.frame exit).answer = ContAnswer.empty) :
    ¬GoesOn (evaluatePrim (interpAt root m.completedExits table) m f yielding) := by
  have finishes := stepFrame_unanswered (interpAt root m.completedExits table) m f yielding exit
    current unanswered
  have notPark : (interpAt root m.completedExits table).parkOf (Prim.ofExit exit) = none := by
    cases exit <;> rfl
  intro going
  apply finishes
  unfold evaluatePrim at going
  cases exit with
  | success | failure =>
    simp only [Prim.ofExit] at current notPark
    simp only [current, notPark] at going
    unfold evaluatePrim.finalizerOr at going
    simp only [unanswered] at going
    exact going

/-- The scoped exit, where the fiber's code is that exit: where it goes on, its pop answered above
the frames `below`, and it is the same over them. -/
theorem exitScoped_under (root : NativeEff) (m : NativeMachine) (f : NFiber) (yielding : Bool)
    (exit : ExitV) (below : List NCode) (current : f.frame.current = Prim.ofExit exit)
    (going : GoesOn (exitScoped root m f yielding exit)) :
    exitScoped root m (fiberUnder f below) yielding exit =
      iterUnder (exitScoped root m f yielding exit) below := by
  unfold exitScoped at going ⊢
  dsimp only at going ⊢
  generalize wide : (fiberUnder f below).frame.getCont _ _ _ = over at ⊢
  generalize whole : f.frame.getCont _ _ _ = pop at going ⊢
  replace wide : exitPop (f.frame.under below) exit = over := by cases exit <;> exact wide
  replace whole : exitPop f.frame exit = pop := by cases exit <;> exact whole
  have answers : pop.answer ≠ ContAnswer.empty := fun none =>
    evaluatePrim_exit_unanswered root [] m f yielding exit current
      ((congrArg FramePop.answer whole).trans none) (by simp only [none] at going; exact going)
  obtain rfl : over = { pop with fiber := pop.fiber.under below } :=
    wide.symm.trans (whole ▸ exitPop_under f.frame below exit (whole ▸ answers))
  simp only [deliveredExit_under]
  cases answered : pop.answer with
  | empty => exact absurd answered answers
  | deferred | replacement =>
    simp only [answered] at going
    exact evaluatePrim_under _ _ _ _ _ going
  | frame answering =>
    simp only [answered] at going
    cases answering
    case onExit body fin flag =>
      cases fin
      case scopedExit previous scope =>
        have emitted : ∀ events, (m.emit events).state = m.state := fun _ => rfl
        simp only [FrameFiber.under, emitted]
        cases close : storesCloseScopeUnsafe scope (pop.deliveredExit exit) pop.fiber.interruptible
            m.state with
        | none => rfl
        | some result =>
          obtain ⟨state, program⟩ := result
          cases program <;> rfl
      all_goals exact evaluatePrim_under _ _ _ _ _ going
    all_goals exact evaluatePrim_under _ _ _ _ _ going

/-- **One native evaluation that goes on is the same over more frames.** -/
@[semantics "scope-lifetime-finalization" (requirement := R11)]
theorem evaluateNative_under (root : NativeEff) (table : RowTable) (m : NativeMachine) (f : NFiber)
    (yielding : Bool) (below : List NCode) (going : GoesOn (evaluateNative root m f yielding table)) :
    evaluateNative root m (fiberUnder f below) yielding table =
      iterUnder (evaluateNative root m f yielding table) below := by
  have current : (fiberUnder f below).frame.current = f.frame.current := rfl
  unfold evaluateNative at going ⊢
  rw [current]
  cases hc : f.frame.current
  case withFiber thunk =>
    cases thunk
    case act p =>
      simp only [hc] at going ⊢
      split
      · unfold enterScoped
        rfl
      · rename_i notScoped
        split at going
        · rename_i body isScoped
          exact absurd isScoped (notScoped body)
        · exact evaluatePrim_under _ _ _ _ _ going
    all_goals
      simp only [hc] at going ⊢
      exact evaluatePrim_under _ _ _ _ _ going
  case success value =>
    simp only [hc] at going ⊢
    exact exitScoped_under _ _ _ _ _ _ hc going
  case failure cause =>
    simp only [hc] at going ⊢
    exact exitScoped_under _ _ _ _ _ _ hc going
  all_goals
    simp only [hc] at going ⊢
    exact evaluatePrim_under _ _ _ _ _ going

/-- The loop's top and its op count do not read the stack. -/
theorem countOp_runloopTop_under (f : NFiber) (below : List NCode) :
    countOp (runloopTop (fiberUnder f below)) = fiberUnder (countOp (runloopTop f)) below := by
  unfold countOp runloopTop
  cases deferred : f.frame.deferredInterrupt
  · simp only [fiberUnder, FrameFiber.under, deferred, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [fiberUnder, FrameFiber.under, deferred, ↓reduceIte]
    rfl

/-- The yield injection does not read the stack. -/
theorem injectYield_under (m : NativeMachine) (f : NFiber) (yielding : Bool) (below : List NCode) :
    injectYield m (fiberUnder f below) yielding =
      (injectYield m f yielding).map fun it => iterUnder it below := by
  unfold injectYield
  rcases Decidable.em ((!yielding && !f.preventYield && yieldVerdict f) = true) with inject | quiet
  · have inject' : (!yielding && !(fiberUnder f below).preventYield &&
        yieldVerdict (fiberUnder f below)) = true := inject
    rw [ite_eq_left inject', ite_eq_left inject]
    rfl
  · have quiet' : ¬(!yielding && !(fiberUnder f below).preventYield &&
        yieldVerdict (fiberUnder f below)) = true := quiet
    rw [ite_eq_right quiet', ite_eq_right quiet]
    rfl

/-- **One iteration of the native loop that goes on is the same over more frames**: the frame rule
of the fiber machine at one command. The pointer of claim
`stack-local`. -/
@[semantics "scope-lifetime-finalization" (requirement := R11)]
theorem iteration_under (root : NativeEff) (table : RowTable) (interp : NInterp)
    (m : NativeMachine) (f : NFiber) (yielding : Bool) (below : List NCode)
    (going : GoesOn (iteration (evaluator := evaluatorFor root table) interp m f yielding)) :
    iteration (evaluator := evaluatorFor root table) interp m (fiberUnder f below) yielding =
      iterUnder (iteration (evaluator := evaluatorFor root table) interp m f yielding) below := by
  unfold iteration at going ⊢
  dsimp only at going ⊢
  rw [countOp_runloopTop_under, injectYield_under]
  cases injected : injectYield m (countOp (runloopTop f)) yielding with
  | some it =>
    simp only [injected] at going
    exact evaluateNative_under root table it.machine it.fiber it.yielding below going
  | none =>
    simp only [injected] at going
    exact evaluateNative_under root table m _ yielding below going

end Effect4.Program.Moves
