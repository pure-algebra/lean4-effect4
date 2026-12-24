import Effect4.Laws.Program.DenoteR
import Effect4.Laws.Machine.Behaviour

/-!
# The term scheduler's state and interpreter (R3, restated by P2)

Packet: `Test/contracts/program-runtime-r.contract.md`; plan and corrections:
`git:9455bff50:docs/research/2026-09-06-r3-r4-implementation.md` and the P2 phase model of
`git:9455bff50:docs/research/2026-09-06-p0-fable-record.md` §4. The machine, stores and
decisions are the existing ones; `RProgram` is their semantic code parameter.
Functions in a saved continuation belong to this proof carrier, never `Eff`.

Direct program shapes transcribe `Machine/Stores.lean:1041-1181` and
`Program/Compile.lean:582-734`. No recursive translation through named
primitive continuations is claimed. Deferred cells and owed resumes carry the
admitted Completion alphabet, interpreted directly at each consumer.
`RSTATE-FB-EVALUATOR-FIELD` names the unused frame-only interpreter hooks;
`RSTATE-FB-ONSUCCESS-NAME` restricts the shared loop's composition hook to
`restore`, its sole producer. `RSTATE-FB-IDENTITY`: semantic saved states have
no serialization or decidable equality. No host correspondence is proved.

The generator walk `walkR` is the term instance of the compile's `runStmts`: the
same navigation (`blockAt`, `blockExit`, `loopExit`), the source classifier
`inlineYield` for the inline folds, and the term as the yielded code. `interpR`'s
`iterNext` and `loopEnter`/`loopResume` are that walk and the addressed loop; the loop's
test, step and done hooks are the compile's own.
-/

set_option autoImplicit false

namespace Effect4.Program.Sched

open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Denote

/-- The saved continuations and hooks above a term, mirroring the frame slots.
`resume` is a lexical handler boundary. `answer` is the continuation of an operation
whose answer arrives as code through the shared loop, the operation-answer adapter
(P0 record §4): delivering into it continues the same delivery when its result is a
closing marker or a bare exit. `iter` and `loop` are the generator's and the cursor
loop's own frames, first-order, whose continuations run inside the body's delivery.
`finalizerMask` delimits one `onExitR` cleanup, including an already masked one. -/
inductive ScopeFrame
  | resume (kind : GuardKind) (next : ExitV → RProgram)
  | answer (next : ExitV → RProgram)
  | restoreMask (flag : Bool)
  | asyncFinalizer (name : EffName)
  | finalizerMask (flag : Bool)
  | iter (generator : EffName)
  | loop (loop : EffName) (cursor : Val)

structure RSaved where
  current : RProgram
  stack : List ScopeFrame
  interruptible : Bool
  interruptedCause : Option CauseV
  deferredInterrupt : Bool

def RSaved.pendingCause (f : RSaved) : CauseV := f.interruptedCause.getD Cause.empty

/-- `exitFiber` is the sole producer of `continueWith`, with a restore name.
Other names are the declared unused-hook refusal, not an interpretation. -/
def restoreR (code : RProgram) (name : EffName) : RProgram :=
  match name with
  | .restore ex => (guardR .onSuccess code).bind (seqR fun _ => .pure ex)
  | _ => .pure outsideExit

@[reducible] instance termCore :
    FiberCore EffName Val Err Defect FiberId Ann RProgram RSaved where
  current := RSaved.current
  answerWith := fun f code => { f with current := code }
  start := fun code flag => ⟨code, [], flag, none, false⟩
  interruptible := RSaved.interruptible
  interruptedCause := RSaved.interruptedCause
  deferredInterrupt := RSaved.deferredInterrupt
  recordCause := fun f cause => { f with interruptedCause := some cause }
  setDeferred := fun f flag => { f with deferredInterrupt := flag }
  pendingFailure := fun f =>
    { f with current := .pure (.failure f.pendingCause), deferredInterrupt := false }
  pushAsyncFinalizer := fun name f => { f with stack := .asyncFinalizer name :: f.stack }
  -- the generator's own frame under the effect a command yields on its behalf (§20); the
  -- term's iterator frame carries no cursor
  pushIterator := fun name _ f => { f with stack := .iter name :: f.stack }
  clearStack := fun f => { f with stack := [] }
  success := fun v => .pure (.success v)
  failure := fun c => .pure (.failure c)
  onSuccess := restoreR
  -- the injected `Yield` passes its void answer on, as the frame's `Prim.yieldNowWith 0`
  -- resumes with `success void`; the constant continuation then discards it
  yieldBefore := fun previous =>
    (guardR .onSuccess (.vis (.inr (.yieldNow 0)) fun v => .pure (.success v))).bind
      (seqR fun _ => previous)
  -- the `.mask false` arm's fiber side: mask, and push the restoring slot when the flag changes
  enterUninterruptible := fun f =>
    if f.interruptible then { f with interruptible := false, stack := .restoreMask true :: f.stack }
    else f

/-- The term's mask entry on an interruptible frame: the flag cleared and the restoring slot
pushed. A step of `clause_closeScope`; consumer: that clause. -/
theorem termCore_enterUninterruptible_true {fr : RSaved} (h : fr.interruptible = true) :
    termCore.enterUninterruptible fr =
      { fr with interruptible := false, stack := .restoreMask true :: fr.stack } := by
  show (if fr.interruptible then _ else fr) = _
  rw [ite_eq_left h]

/-- The term's mask entry on a masked frame is the identity. A step of `clause_closeScope`;
consumer: that clause. -/
theorem termCore_enterUninterruptible_false {fr : RSaved} (h : fr.interruptible = false) :
    termCore.enterUninterruptible fr = fr := by
  show (if fr.interruptible then _ else fr) = fr
  rw [ite_eq_right (by rw [h]; exact Bool.false_ne_true)]

abbrev RState := RunMachine EffName EffThunk Val Err Defect FiberId Ann Ctx Stores RProgram RSaved Unit
abbrev RFiber := RunFiber EffName EffThunk Val Err Defect FiberId Ann Ctx RProgram RSaved
abbrev RInterp := RunInterp EffName EffThunk Val Err Defect FiberId Ann Ctx Stores RProgram
abbrev RIter := Iter EffName EffThunk Val Err Defect FiberId Ann Ctx Stores RProgram RSaved Unit
abbrev RCmd := Cmd EffName EffThunk Val Err Defect FiberId Ann RProgram

/-- Resolve an existing source point into its term. -/
def denoteAt (root : NativeEff) (p : Point) : RProgram :=
  match Node.at_ (.eff root) p.path with
  | some (.eff e) => denoteR root e p
  | _ => .pure badShapeExit

/-! `denoteFin`, the scope's finalizer shapes, lives in `DenoteR.lean` since the join: a layer's
build (`denoteLayer`) registers and runs finalizers, and it is denoted beside `denoteR`. -/

/-- `acquireRelease`'s masked half at the term (`internal/effect.ts:3978-3986`, V1): the
counted `Scope` read, the acquire (its term at the point's child 0), the registration of the
release as a capture, and the closed branch that runs the release now. -/
def acquireInR (acquire : RProgram) (p : Point) (ctx : Ctx) : RProgram :=
  (guardR .onSuccess (fiberValR .ambientScope rfl)).bind (seqR fun v =>
    match Val.scope? v with
    | some s =>
      (guardR .onSuccess acquire).bind (seqR fun a =>
        (guardR .onSuccess (storeR (.scopeAdd s (.foreign (p.capture a ctx))))).bind (seqR fun w =>
          if w = Val.unit then .pure (.success a)
          else
            match exitOfVal w with
            | some ex =>
              (guardR .onSuccess (denoteFin (.foreign (p.capture a ctx)) ex)).bind
                (seqR fun _ => .pure (.success a))
            | none => .pure badShapeExit))
    | none => .pure badShapeExit)

/-- External answers and the programs stored by the source Deferred interface. -/
def denoteCompletion : Completion Val Err Defect FiberId Ann → RProgram
  | .ofExit ex => .pure ex
  | .ofRefGet cell => storeR (.refGet cell)

/-- The `Exit` primitive around a finalizer (`internal/effect.ts:3617`, `:3621-3637`): the
term's both-arm boundary, answering the reified exit; it never fails. -/
def exitR (body : RProgram) : RProgram :=
  (guardR .all body).bind fun ex => .pure (.success (reifyExitVal ex))

/-- `Stores.closeSeqStep` at the term instance (§20): the sequential close generator's step,
its finalizer under the term's own `Exit` guard. -/
def closeSeqStepR (remaining : List FinName) (exit : ExitV)
    (captured : List (Reason Err Defect FiberId Ann)) (value : Val) :
    IterStep EffName EffThunk Val Err Defect FiberId Ann RProgram :=
  let captured := captured ++ reasonsOfVal value
  match remaining with
  | [] => closeDone captured
  | fin :: rest =>
    IterStep.resume (exitR (denoteFin fin exit)) (.store (.closeSeq rest exit captured))

/-- `scopeCloseFinalizers` at the term instance (§20): the counted `fnUntraced` suspend, then
the counted `Iterator` entry of the walk. -/
def closeWalkR (strategy : FinalizerStrategy) (order : List FinName) (ex : ExitV) : RProgram :=
  .vis (.inr (.closeWalk strategy order ex)) fun _ =>
    .vis (.inr (.closeIter strategy order ex)) Effects.Program.pure

/-- Unsafe close shares its state snapshot with the native frame adapter and
distinguishes no returned effect from a successful returned effect
(`internal/effect.ts:3782-3797`). A single finalizer is returned directly; two or more are
the generator walk (§20). The closer's mask is inherited at the daemons' fork. The `scoped`
region's exit reads this close as rc.112's `scoped` does (`:3945`); `Scope.close` voids the lone
finalizer's value (`closeScopeR`, decisions row 151 (a″)). -/
def closeScopeUnsafeR (scope : Nat) (ex : ExitV) (_interruptible : Bool)
    (state : Stores) : Option (Stores × Option RProgram) := do
  let (state, strategy, order) ← scopeCloseSnapshot scope ex state
  return (state, match order with
    | [] => none
    | [fin] => some (denoteFin fin ex)
    | _ => some (closeWalkR strategy order ex))

/-- `Scope.close(scope, exit)`, read off the unsafe close's snapshot as `Stores.storesCloseScope`
reads it: no program (`void_`) for no finalizer, the walk for two or more. The machine masks the
closer before it runs a program, as latest's `scopeClose` does
(`vendor/effect-4.0.1/src/internal/effect.ts:3929-3935`); rc.112's is unmasked (`:3775-3776`).
A lone finalizer runs and the close then answers `void` (the term's `OnSuccess` with a constant
continuation; a failure, defect or interrupt of the finalizer passes through `seqR`): rc.112
declares `Scope.close` at `Effect<void>` (`Scope.ts:567`) but passes on the lone finalizer's
effect as `scopeCloseUnsafe` returns it (`:3788-3789`, `:3794-3795`), so the value its type
promises away is voided here, a signed divergence (decisions row 151 (a″); `U-02` in
`docs/UPSTREAM-BACKLOG.md`). -/
def closeScopeR (scope : Nat) (ex : ExitV) (_interruptible : Bool)
    (state : Stores) : Option (Stores × Option RProgram) := do
  let (state, strategy, order) ← scopeCloseSnapshot scope ex state
  return (state, match order with
    | [] => none
    | [fin] => some ((guardR .onSuccess (denoteFin fin ex)).bind (seqR fun _ => .pure (.success .unit)))
    | _ => some (closeWalkR strategy order ex))

/-- The layer at a point of the root, built (the join): `denoteLayer` of the node there. -/
def layerBuildR (root : NativeEff) (q : Point) (m : MemoMapId) (scope : Nat) : RProgram :=
  match Node.at_ (.eff root) q.path with
  | some (.layer l) => denoteLayer root l q m scope
  | _ => .pure badShapeExit

def denoteBody (root : NativeEff) : Body → RProgram
  | .at_ p => denoteAt root p
  | .fin fin ex => denoteFin fin ex
  | .raceCleanup race => fiberValR (.cancelRace race) rfl
  | .acquireIn p ctx => acquireInR (denoteAt root (p.child 0)) p ctx
  | .release q previous => onExitR (denoteAt root q) fun _ => fiberValR (.setContext previous) rfl
  | .layerBuild q m scope => layerBuildR root q m scope
  | .region body => regionBodyR (denoteAt root) (layerBuildR root) body
  | .contextEntry update body flag => contextEntryR update body flag

/-- `Stores.raceSettleProgram` at the term instance: the exit alone, or the masked
race-named cleanup then the exit (`internal/effect.ts:1510-1514`, D6a). -/
def denoteRaceSettle (race : Nat) (cleanupNeeded : Bool) (ex : ExitV) : RProgram :=
  if cleanupNeeded then
    (guardR .onSuccess (.vis (.inr (.mask false (.raceCleanup race))) Effects.Program.pure)).bind
      (seqR fun _ => .pure ex)
  else .pure ex

def denoteStoreCancel : Name → RProgram
  | .withWaiter (.cancelAwait cell) waiter token => storeR (.deferredAwaitCleanup cell waiter token)
  | .withWaiter .cancelSleep waiter token => storeR (.sleepCancel waiter token)
  | .withWaiter .cancelPark _ token => fiberValR (.dropObservers token) rfl
  | .withWaiter (.cancelRace race) _ _ => fiberValR (.cancelRace race) rfl
  | _ => .pure (.success .unit)

def denoteCancel : EffName → RProgram
  | .withWaiter (.cancelAwait cell) waiter token => storeR (.deferredAwaitCleanup cell waiter token)
  | .withWaiter (.store base) waiter token => denoteStoreCancel (.withWaiter base waiter token)
  | .store name => denoteStoreCancel name
  | _ => .pure (.success .unit)

/-- The generator walk at the term instance (`Compile.runStmts` at the frame instance):
from the list at `pc` with `env` in scope, through pure statements to the next yield,
the return, or the body's end. Inline source exits are folded by `inlineYield`; a
yielded failure halts; anything else resumes with the term at its point and the
advanced generator name. An exhausted scan resumes with the compile-fuel frontier at
the exhausted point, under the same advanced name. -/
def walkR (root : NativeEff) (p : Point) :
    Nat → List Nat → List Val → List Val →
      List Val × IterStep EffName EffThunk Val Err Defect FiberId Ann RProgram
  | 0, pc, env, folded =>
    (folded, .resume (pending .compileFuel { p with path := p.path ++ [0] ++ pc, env := env, fuel := 0 })
      (.gen { p with env := env } pc false))
  | fuel + 1, pc, env, folded =>
    match blockAt root p pc with
    | some .nil =>
      match blockExit root p pc env with
      | none => (folded, .done Val.unit)
      | some (pc', env') => walkR root p fuel pc' env' folded
    | some (.cons s _) =>
      match s with
      | .bindYield e => yieldOf e true fuel pc env folded
      | .yieldDiscard e => yieldOf e false fuel pc env folded
      | .ret v =>
        match evalTerm env v with
        | some value => (folded, .done value)
        | none => (folded, .halt (Cause.die Defect.badName))
      | .ifElse test _ _ =>
        match evalTerm env test with
        | some (.bool true) => walkR root p fuel (pc ++ [0, 0]) env folded
        | some (.bool false) => walkR root p fuel (pc ++ [0, 1]) env folded
        | _ => (folded, .halt (Cause.die Defect.badName))
      | .whileTrue _ => walkR root p fuel (pc ++ [0, 0]) env folded
      | .breakLoop =>
        match loopExit root (pc.length + 1) p pc env with
        | some (pc', env') => walkR root p fuel pc' env' folded
        | none => (folded, .halt (Cause.die Defect.badName))
    | none => (folded, .halt (Cause.die Defect.badName))
where
  /-- The effect of a yield statement at `pc`, denoted at its own point. -/
  yieldOf (e : NativeEff) (bind : Bool) (fuel : Nat) (pc : List Nat) (env : List Val)
      (folded : List Val) :
      List Val × IterStep EffName EffThunk Val Err Defect FiberId Ann RProgram :=
    let q : Point := { p with path := p.path ++ [0] ++ pc ++ [0, 0], env := env, fuel := fuel + 1 }
    match inlineYield e q with
    | some (.success value) =>
      walkR root p fuel (pc ++ [1]) (if bind then env ++ [value] else env) (folded ++ [value])
    | some (.failure cause) => (folded, .halt cause)
    | none => (folded, .resume (denoteR root e q) (.gen { p with env := env } (pc ++ [1]) bind))

/-- The reference of `loopFinishAt` (`Compile.lean`): the loop's result over the last cursor,
the wrong shape when it does not evaluate or the point holds no loop. -/
def loopFinishRAt (root : NativeEff) (p : Point) (cursor : Val) : RProgram :=
  match loopResultAt root p with
  | some result =>
    match evalTerm (p.env ++ [cursor]) result with
    | some answer => .pure (.success answer)
    | none => .pure badShapeExit
  | none => .pure badShapeExit

/-- The reference of `loopNextAt` (`Compile.lean`): the same test on the same cursor, the body
as the denotation at `childWith 0 cursor`, the wrong shape as `badShapeExit`. -/
def loopNextRAt (root : NativeEff) (p : Point) (cursor : Val) : LoopNext Val RProgram :=
  match loopAt root p with
  | some (test, _, _) =>
    match evalTerm (p.env ++ [cursor]) test with
    | some (Val.bool true) => .continue cursor (denoteAt root (p.childWith 0 cursor))
    | some (Val.bool false) => .finish (loopFinishRAt root p cursor)
    | _ => .finish (.pure badShapeExit)
  | none => .finish (.pure badShapeExit)

/-- The reference of `loopResumeAt`: the step, then `loopNextRAt` at the stepped cursor. -/
def loopResumeRAt (root : NativeEff) (p : Point) (cursor answer : Val) : LoopNext Val RProgram :=
  match loopAt root p with
  | some (_, step, _) =>
    match evalTerm (p.env ++ [cursor, answer]) step with
    | some next => loopNextRAt root p next
    | none => .finish (.pure badShapeExit)
  | none => .finish (.pure badShapeExit)

/-- The external row the reference's current code waits on, read off the term the denotation
leaves at an external park (`CodeMeans.asyncForeign`). DI-57; slice H4 of the host packet. -/
def externalIndexR : Option RProgram → Option Nat
  | some (.vis (.inr (.async (.external (.external i) _ _) _)) _) => some i
  | _ => none

/-- The reference's prepared answer at an external row (DI-57): the frame's
`prepareExternalAnswer` (`Program/Compile.lean`) with the row given as an index, the same
`externalRow` and `externalValue`, and the term's own exit code. -/
def prepareAtR (table : RowTable) (index : Option Nat)
    (answer : Completion Val Err Defect FiberId Ann) (state : Stores) : Stores × RProgram :=
  let fallback := (state, denoteCompletion answer)
  if table.isEmpty then fallback else
  match index, answer with
  | some i, .ofExit (.success value) =>
    match externalRow table i with
    | none => fallback
    | some row =>
      match externalValue [] row.answer state.externals.allocated value with
      | none => fallback
      | some (allocated, value) =>
        ({ state with externals := { state.externals with allocated } }, .pure (.success value))
  | _, _ => fallback

/-- The actual loop and generator hooks, with the same non-code fields as `interpOf`.
Frame-only hooks have explicit refusal bodies and are not read by `evaluateR`. -/
def interpR (root : NativeEff) (table : RowTable := []) : RInterp where
  contA := fun _ _ => .pure outsideExit
  contE := fun _ _ => .pure outsideExit
  syncValue := (interpOf root).syncValue
  suspendBody := fun
    | .body p => denoteAt root p
    -- a forked sibling's build (the join): the body a fork carries, resolved as a body is
    | .forkLayer q m scope => layerBuildR root q m scope
    | _ => .pure outsideExit
  finalizerExit := (interpOf root).finalizerExit
  reifyExit := reifyExitVal
  iterNext := fun name value =>
    match name with
    | .gen p pc bind => walkR root p p.fuel pc (if bind then p.env ++ [value] else p.env) []
    -- the close generators (§20): the sequential walk's step, and the parallel walk's inline
    -- merge of the exits its await answered
    | .store (.closeSeq remaining exit captured) => ([], closeSeqStepR remaining exit captured value)
    | .store .closeParDone => ([], closeDone (reasonsOfVal value))
    | _ => ([], .done value)
  loopEnter := fun name cursor =>
    match name with
    | .loop p => loopNextRAt root p cursor
    | _ => .finish (.pure (.success Val.unit))
  loopResume := fun name cursor answer =>
    match name with
    | .loop p => loopResumeRAt root p cursor answer
    | _ => .finish (.pure (.success Val.unit))
  notImplemented := .notImplemented
  cancelThenFail := fun name cause =>
    (guardR .onSuccess (denoteCancel name)).bind (seqR fun _ => .pure (.failure cause))
  parkOf := fun _ => none
  -- the named parks as term operations: a race's registration and the two join modes
  parkCode := fun
    | .race race => .vis (.inr (.raceRegister race)) Effects.Program.pure
    | .join target .joinEffect => .vis (.inr (.await target .joinEffect)) Effects.Program.pure
    | .join target .awaitValue => .vis (.inr (.await target .awaitValue)) fun v => .pure (.success v)
    | .awaitAll targets => .vis (.inr (.awaitAll targets)) fun v => .pure (.success v)
  -- the interrupt programs as term operations (source-repairs §19, D6b)
  interruptCode := fun target => fiberValR (.interrupt target) rfl
  interruptAsCode := fun target who => fiberValR (.interruptAs target who) rfl
  interruptAllCode := fun targets => fiberValR (.interruptAll targets none) rfl
  withFiberOf := fun _ => none
  syncState := fun _ _ => none
  registerAsync := fun name fiber token state =>
    match name with
    | .registerAwait cell | .store (.registerAwait cell) =>
      let (deferreds, immediate) := state.deferreds.register cell fiber token
      ({ state with deferreds }, immediate.map denoteCompletion)
    | .store (.registerSleep millis) =>
      ({ state with timers := state.timers.sleep fiber token millis }, none)
    -- a host call registers and answers nothing, as on the frame machine (DI-23)
    | _ => (state, none)
  answerCode := denoteCompletion
  prepareAnswer := fun current answer state => prepareAtR table (externalIndexR current) answer state
  dueResumes := fun state =>
    let (due, deferreds) := state.deferreds.drainDue
    (due.map (Owed.mapCode denoteCompletion), { state with deferreds })
  wakeList := Stores.wakeList
  clockStep := fun millis state =>
    let (owed, timers) := state.timers.clockStep millis (Completion.ofExit (Exit.success Val.unit) : Completion Val Err Defect FiberId Ann)
    (owed.map (Owed.mapCode denoteCompletion), { state with timers })
  cancelName := (interpOf root).cancelName
  abortName := .abort
  parkCancelName := .store .cancelPark
  raceCancelName := fun race => .store (.cancelRace race)
  raceSettle := denoteRaceSettle
  finalizerProgram := fun name ex =>
    match name with
    | .fin p => some (denoteAt root (p.childWith 1 (reifyExitVal ex)))
    | .scopeClose scope => some (.vis (.inr (.closeScope scope ex)) Effects.Program.pure)
    | .restoreCtx previous => some (fiberValR (.setContext previous) rfl)
    | .store (.finalizerName fin) => some (denoteFin fin ex)
    | _ => none
  restoreName := .restore
  mergeName := .merge
  scopeStatus := (interpOf root).scopeStatus
  scopeLinkFiber := (interpOf root).scopeLinkFiber
  dropFinalizer := (interpOf root).dropFinalizer
  closeScope := fun scope ex flag _ => closeScopeR scope ex flag
  ambientScope := Ctx.ambientScope
  budgetOf := (interpOf root).budgetOf
  emptyContext := emptyCtx
  contextValue := Val.context
  exitValue := fun ex mode => .pure (match mode with
    | .awaitValue => .success (reifyExitVal ex)
    | .joinEffect => ex)
  fiberValue := Val.fiber
  fiberIdValue := fun fiber => Val.nat fiber.value
  restoreValue := Val.savedMask
  fibersValue := Val.fibers
  exitsValue := exitsVal
  voidValue := .unit
  scopeValue := Val.scopeHandle
  closeDoneName := .store .closeParDone
  encodeFiber := id
  stackAnnotations := stackAnnotationsOf
  asyncFiberError := .asyncFiber
  -- `forkScoped` with no ambient scope: the scope's key is the one missing
  missingScope := .missingService Env.scopeKey

/-- Generator/loop callbacks see the current construction view before their
inline-exit test. Addressed eager bodies still use their captured point. -/
def interpRAt (root : NativeEff) (completed : List (FiberId × ExitV)) (table : RowTable := []) :
    RInterp :=
  { interpR root table with
    iterNext := fun name value => match name with
      | .gen p pc bind => walkR root { p with completed } p.fuel pc
          (if bind then p.env ++ [value] else p.env) []
      | .store (.closeSeq remaining exit captured) => ([], closeSeqStepR remaining exit captured value)
      | .store .closeParDone => ([], closeDone (reasonsOfVal value))
      | _ => ([], .done value)
    loopEnter := fun name cursor => match name with
      | .loop p => loopNextRAt root { p with completed } cursor
      | _ => .finish (.pure (.success Val.unit))
    loopResume := fun name cursor answer => match name with
      | .loop p => loopResumeRAt root { p with completed } cursor answer
      | _ => .finish (.pure (.success Val.unit))
    finalizerProgram := fun name ex => match name with
      | .fin p => some (denoteAt root ({ p with completed }.childWith 1 (reifyExitVal ex)))
      | _ => (interpR root table).finalizerProgram name ex }

end Effect4.Program.Sched
