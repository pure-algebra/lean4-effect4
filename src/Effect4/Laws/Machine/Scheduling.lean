import Effect4.Laws.Machine.Approximation
import Effect4.Laws.Machine.Eliminators
import Effect4.Laws.Machine.Writes

/-!
# Finite scheduling fairness

LIVE/fair. `QueueKeeps` proves that a synchronous command cannot overtake an
already armed owner. A command arms through its evaluation (`ArmsOwn`) or through one write
(`Write.arm`), so the proof is one case for each. `FiredWithin` records callbacks
actually entered by the flush recursion. `flush_fair` discharges every initially armed owner
when the queue has no duplicates, the round bound covers it, and those rounds have valid
owners and sufficient command fuel (`FlushReady`).

`LIVE-FB-FUEL` refuses the unconditional bound: a fuel frontier stops before
later owners. `LIVE-FB-UNKNOWN-OWNER` refuses malformed queues, whose unknown
head is never disarmed. This is finite fairness of the Lean scheduler, for each
evaluator that keeps the queue (`FiberEvaluator.KeepsQueue`). It is not host fairness,
termination, or fairness of every supplied decision tape. Its form at a program's
machine is `Api.flush_fair` (`src/Effect4/Laws/Api/Fairness.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Effect4.Machine.Scheduling

open Effect4 Effect4.Machine

universe u v
variable {ν σ : Type u} {β : Type v} {ε δ ι α χ : Type u} {St : Type (max u v)}
variable [DecidableEq ε] [DecidableEq δ] [DecidableEq ι] [DecidableEq α]
variable {κ φ η : Type (max u v)}

def QueueKeeps (m m' : RunMachine ν σ β ε δ ι α χ St κ φ η) : Prop := m.armed <+: m'.armed

/-- **One evaluation keeps the queue**: the armed queue of the machine that it read is a prefix of
the armed queue of the machine that it answers. It is the one premise of the fairness laws on the
evaluator. The instances are the bare primitive evaluator (`frameEvaluator_keepsQueue`) and each
compiled program's evaluator (`Program.evaluatorFor_keepsQueue`,
`src/Effect4/Laws/Program/EvaluatorKeeps.lean`). -/
class _root_.Effect4.Machine.FiberEvaluator.KeepsQueue
    (evaluator : FiberEvaluator ν σ β ε δ ι α χ St κ φ η) : Prop where
  /-- The answered machine's queue starts with the queue that the evaluation read. -/
  evaluate_queue : ∀ (interp : RunInterp ν σ β ε δ ι α χ St κ)
    (m : RunMachine ν σ β ε δ ι α χ St κ φ η) (f : RunFiber ν σ β ε δ ι α χ κ φ)
    (yielding : Bool), QueueKeeps m (evaluator.evaluate interp m f yielding).machine

theorem queue_refl (m : RunMachine ν σ β ε δ ι α χ St κ φ η) : QueueKeeps m m := List.prefix_rfl

theorem queue_trans {a b c : RunMachine ν σ β ε δ ι α χ St κ φ η}
    (h : QueueKeeps a b) (h' : QueueKeeps b c) : QueueKeeps a c := h.trans h'

/-- Arming appends behind the queue, or keeps it. -/
theorem arm_queue {m : RunMachine ν σ β ε δ ι α χ St κ φ η} {owner : FiberId} :
    QueueKeeps m (m.arm owner) := by
  unfold QueueKeeps RunMachine.arm
  dsimp only
  split
  · exact List.prefix_rfl
  · exact List.prefix_append _ _

/-- An event arms no fiber. -/
theorem emit_armed (m : RunMachine ν σ β ε δ ι α χ St κ φ η)
    (events : List (RunEvent ν σ β ε δ ι α χ κ η)) : (m.emit events).armed = m.armed := by
  cases events <;> rfl

/-! ## One evaluation arms its own fiber alone -/

/-- The queue is the same, or the fiber `id` is armed: behind the queue, and only when the queue
does not hold it yet (`RunMachine.arm`). -/
def ArmsOwn (id : FiberId) (m m' : RunMachine ν σ β ε δ ι α χ St κ φ η) : Prop :=
  m'.armed = m.armed ∨ m'.armed = (m.arm id).armed

theorem ArmsOwn.keeps {id : FiberId} {m m' : RunMachine ν σ β ε δ ι α χ St κ φ η}
    (arms : ArmsOwn id m m') : QueueKeeps m m' := by
  unfold QueueKeeps
  rcases arms with same | armed
  · exact same ▸ List.prefix_rfl
  · exact armed ▸ arm_queue

variable [core : FiberCore ν β ε δ ι α κ φ]

theorem countdown_armed {interp : RunInterp ν σ β ε δ ι α χ St κ}
    {m : RunMachine ν σ β ε δ ι α χ St κ φ η} {f : RunFiber ν σ β ε δ ι α χ κ φ}
    {targets : List FiberId} {resume : Resume ν} {failFast : Bool} :
    (countdownParkEdits interp m f targets resume failFast).1.armed = m.armed := by
  unfold countdownParkEdits
  dsimp only
  split <;> rfl

theorem link_armed {interp : RunInterp ν σ β ε δ ι α χ St κ}
    {m : RunMachine ν σ β ε δ ι α χ St κ φ η}
    {mode : Supervision.ScopeMode} {scope : Nat} {target : FiberId}
    {interruptor : Option FiberId} {extra : ReasonAnnotations α} :
    (linkScopeEdits interp m mode scope target interruptor extra).1.armed = m.armed := by
  unfold linkScopeEdits
  dsimp only
  (repeat' split) <;> rfl

theorem forkFinalizers_armed {interp : RunInterp ν σ β ε δ ι α χ St κ}
    {host : RunFiber ν σ β ε δ ι α χ κ φ} :
    ∀ {m : RunMachine ν σ β ε δ ι α χ St κ φ η} {programs : List κ},
      (forkFinalizers interp m host programs).1.armed = m.armed
  | _, [] => rfl
  | m, program :: rest => by
    unfold forkFinalizers
    exact forkFinalizers_armed (m := (spawn interp m host program _ []).1) (programs := rest)

/-- A deferred start arms the parent, whose dispatcher holds the start. -/
theorem start_arms {m n : RunMachine ν σ β ε δ ι α χ St κ φ η} {f : RunFiber ν σ β ε δ ι α χ κ φ}
    {child : FiberId} {now : Bool} (same : n.armed = m.armed) :
    ArmsOwn f.id m (start n f child now).1 := by
  unfold start ArmsOwn RunMachine.arm
  cases now
  · exact .inr (by simp only [RunMachine.emit, same]; rfl)
  · exact .inl same

theorem stepFrame_arms {interp : RunInterp ν σ β ε δ ι α χ St} {m : RunMachine ν σ β ε δ ι α χ St}
    {f : RunFiber ν σ β ε δ ι α χ} {yielding : Bool} :
    ArmsOwn f.id m (evaluatePrim.stepFrame interp m f yielding).machine := by
  unfold evaluatePrim.stepFrame evaluatePrim.finishFrame
  dsimp only
  split <;> exact .inl (emit_armed m _)

theorem finalizer_arms {interp : RunInterp ν σ β ε δ ι α χ St}
    {m : RunMachine ν σ β ε δ ι α χ St} {f : RunFiber ν σ β ε δ ι α χ} {yielding : Bool}
    {exit : Exit β ε δ ι α} :
    ArmsOwn f.id m (evaluatePrim.finalizerOr interp m f yielding exit).machine := by
  unfold evaluatePrim.finalizerOr
  dsimp only
  split
  · split
    · exact .inl (emit_armed m _)
    · exact stepFrame_arms
  · exact stepFrame_arms

theorem withFiber_arms {interp : RunInterp ν σ β ε δ ι α χ St}
    {m : RunMachine ν σ β ε δ ι α χ St} {f : RunFiber ν σ β ε δ ι α χ} {yielding : Bool}
    {action : WithFiberAction ν σ β ε δ ι α χ} :
    ArmsOwn f.id m (evaluatePrim.withFiber interp m f yielding action).machine := by
  cases action with
  | fork program options site =>
    refine start_arms ?_
    change (if options.daemon then m else {m with middlewareInstalled := true}).armed = m.armed
    split <;> rfl
  | forkIn => exact start_arms rfl
  | forkScoped =>
    simp only [evaluatePrim.withFiber]
    split
    · exact start_arms rfl
    · exact .inl rfl
  | runIn => exact .inl link_armed
  | awaitAll | awaitAllFailFast | awaitNewChildren => exact .inl countdown_armed
  | closePar => exact .inl forkFinalizers_armed
  | ambientScope | interruptAs | interruptScoped | closeScope | cancelRace =>
    simp only [evaluatePrim.withFiber, evaluatePrim.interruptAs]
    (repeat' split) <;> exact .inl rfl
  | setInterruptible body flag => cases flag <;> exact .inl rfl
  | _ => exact .inl rfl

/-- **One evaluation arms at most its own fiber**: on a yield, and on a fork that it defers. -/
theorem evaluate_arms {interp : RunInterp ν σ β ε δ ι α χ St}
    {m : RunMachine ν σ β ε δ ι α χ St} {f : RunFiber ν σ β ε δ ι α χ} {yielding : Bool} :
    ArmsOwn f.id m (evaluatePrim interp m f yielding).machine := by
  fun_cases evaluatePrim interp m f yielding
  case case1 => exact .inr rfl
  case case5 => exact .inl (by unfold registerRace; split <;> rfl)
  case case6 targets park next returned parked edits counted noYield noAsync =>
    exact .inl ((congrArg (fun plan => plan.1.armed) counted).symm.trans countdown_armed)
  case case10 => exact withFiber_arms
  case case11 | case16 => exact stepFrame_arms
  case case14 | case15 => exact finalizer_arms
  all_goals exact .inl rfl

/-- The bare primitive evaluator keeps the queue: it arms behind the queued owners. -/
instance frameEvaluator_keepsQueue :
    (frameEvaluator : FiberEvaluator ν σ β ε δ ι α χ St _ _ _).KeepsQueue :=
  ⟨fun _ _ _ _ => evaluate_arms.keeps⟩

/-! ## One command -/

variable [evaluator : FiberEvaluator ν σ β ε δ ι α χ St κ φ η]

/-- An iteration is one evaluation of the same fiber, perhaps after an injected yield. -/
theorem iteration_once {interp : RunInterp ν σ β ε δ ι α χ St κ}
    {m : RunMachine ν σ β ε δ ι α χ St κ φ η} {f : RunFiber ν σ β ε δ ι α χ κ φ} {yielding : Bool} :
    ∃ n g y, n.armed = m.armed ∧ g.id = f.id ∧
      iteration interp m f yielding = evaluator.evaluate interp n g y := by
  have key : (countOp (runloopTop f)).id = f.id := by
    unfold countOp runloopTop
    split <;> rfl
  unfold iteration injectYield
  dsimp only
  split
  · rename_i it fired
    split at fired
    · cases fired
      refine ⟨_, _, _, ?_, ?_, rfl⟩
      · rfl
      · exact key
    · cases fired
  · exact ⟨m, _, _, rfl, key, rfl⟩

theorem iteration_queue [evaluator.KeepsQueue]
    {interp : RunInterp ν σ β ε δ ι α χ St κ}
    {m : RunMachine ν σ β ε δ ι α χ St κ φ η} {f : RunFiber ν σ β ε δ ι α χ κ φ} {yielding : Bool} :
    QueueKeeps m (iteration interp m f yielding).machine := by
  obtain ⟨n, g, y, same, _, ran⟩ := iteration_once (interp := interp) (m := m) (f := f)
    (yielding := yielding)
  have kept := FiberEvaluator.KeepsQueue.evaluate_queue (evaluator := evaluator) interp n g y
  unfold QueueKeeps at kept ⊢
  rw [ran, ← same]
  exact kept

/-- A write of a command keeps the queue, or arms a fiber behind it. -/
theorem write_queue {interp : RunInterp ν σ β ε δ ι α χ St κ}
    {x y : StepPlace ν σ β ε δ ι α χ St κ φ η} (write : Write interp x y) :
    QueueKeeps x.1 y.1 := by
  cases write with
  | arm => exact arm_queue
  | @emit m _ events => exact ArmsOwn.keeps (id := ⟨0⟩) (.inl (emit_armed m events))
  | _ => exact List.prefix_rfl

theorem driveStep_queue [evaluator.KeepsQueue]
    {interp : RunInterp ν σ β ε δ ι α χ St κ} {m : RunMachine ν σ β ε δ ι α χ St κ φ η}
    {cmd : Cmd ν σ β ε δ ι α κ} {rest : List (Cmd ν σ β ε δ ι α κ)} :
    QueueKeeps m (driveStep interp m cmd rest).1 := by
  obtain ⟨_, _, _, first, run⟩ := driveStep_writes interp m cmd rest
  refine run.keeps (I := fun x => QueueKeeps m x.1)
    (fun _ _ write kept => kept.trans (write_queue write)) ?_
  cases first with
  | loop _ ran => exact ran ▸ iteration_queue
  | deliver _ ran => exact ran ▸ FiberEvaluator.KeepsQueue.evaluate_queue _ _ _ _
  | _ => exact List.prefix_rfl

theorem drive_queue [evaluator.KeepsQueue]
    {interp : RunInterp ν σ β ε δ ι α χ St κ} {fuel : Nat}
    {m : RunMachine ν σ β ε δ ι α χ St κ φ η} {cmds : List (Cmd ν σ β ε δ ι α κ)} :
    QueueKeeps m (driveState interp fuel m cmds).1 := by
  induction fuel generalizing m cmds with
  | zero => exact queue_refl _
  | succ fuel ih =>
    cases cmds with
    | nil => exact queue_refl _
    | cons cmd rest =>
      rw [driveState_succ_cons]
      split
      · exact queue_refl _
      · exact queue_trans (driveStep_queue (interp := interp)) ih

theorem fireStep_queue [evaluator.KeepsQueue]
    {interp : RunInterp ν σ β ε δ ι α χ St κ} {fuel : Nat}
    {owner : FiberId} {acc : RunMachine ν σ β ε δ ι α χ St κ φ η × Bool}
    {task : Task ν σ β ε δ ι α κ} :
    QueueKeeps acc.1 (fireStep interp fuel owner acc task).1 := by
  unfold fireStep
  split
  · dsimp only
    exact drive_queue (interp := interp) (m := acc.1.emit [RunEvent.ranTask owner task])
  · exact queue_refl _

theorem fireTasks_queue [evaluator.KeepsQueue]
    {interp : RunInterp ν σ β ε δ ι α χ St κ} {fuel : Nat}
    {owner : FiberId} {acc : RunMachine ν σ β ε δ ι α χ St κ φ η × Bool}
    {tasks : List (Task ν σ β ε δ ι α κ)} :
    QueueKeeps acc.1 (tasks.foldl (fireStep interp fuel owner) acc).1 := by
  induction tasks generalizing acc with
  | nil => exact queue_refl _
  | cons task tasks ih =>
    rw [List.foldl_cons]
    exact queue_trans (fireStep_queue (interp := interp)) ih

/-! The callback judgment follows `flushAllState`'s stopping conditions. It
does not run a second machine: all states come from the shared `fireState`. -/

/-- The first `rounds` callbacks have real owners, do not encounter a stuck
machine, and have sufficient command fuel. An empty queue needs no work. -/
def FlushReady (interp : RunInterp ν σ β ε δ ι α χ St κ) (fuel : Nat) :
    Nat → RunMachine ν σ β ε δ ι α χ St κ φ η → Bool
  | 0, _ => true
  | rounds + 1, m =>
    match m.armed with
    | [] => true
    | owner :: _ =>
      !m.stuck.isSome && (m.fiber? owner).isSome &&
        (fireState interp fuel m owner).2 &&
        FlushReady interp fuel rounds (fireState interp fuel m owner).1

/-- The first `rounds` callbacks do not start at a halted machine, and each has sufficient command
fuel. It is `FlushReady` without the test that the owner is a fiber. -/
def FlushRuns (interp : RunInterp ν σ β ε δ ι α χ St κ) (fuel : Nat) :
    Nat → RunMachine ν σ β ε δ ι α χ St κ φ η → Bool
  | 0, _ => true
  | rounds + 1, m =>
    match m.armed with
    | [] => true
    | owner :: _ =>
      !m.stuck.isSome && (fireState interp fuel m owner).2 &&
        FlushRuns interp fuel rounds (fireState interp fuel m owner).1

/-- Where a fact of the machine makes each queued owner a fiber, and a callback keeps the fact, the
two conditions on a flush are one. -/
theorem flushReady_of_runs (interp : RunInterp ν σ β ε δ ι α χ St κ) (fuel : Nat)
    (P : RunMachine ν σ β ε δ ι α χ St κ φ η → Prop)
    (owned : ∀ m, P m → ∀ owner ∈ m.armed, (m.fiber? owner).isSome = true)
    (fired : ∀ m owner, P m → P (fireState interp fuel m owner).1) (rounds : Nat)
    (m : RunMachine ν σ β ε δ ι α χ St κ φ η) (held : P m)
    (runs : FlushRuns interp fuel rounds m = true) : FlushReady interp fuel rounds m = true := by
  induction rounds generalizing m with
  | zero => rfl
  | succ rounds ih =>
    cases queue : m.armed with
    | nil => simp only [FlushReady, queue]
    | cons owner rest =>
      simp only [FlushRuns, queue, Bool.and_eq_true] at runs
      simp only [FlushReady, queue, Bool.and_eq_true]
      exact ⟨⟨⟨runs.1.1, owned m held owner (queue ▸ List.mem_cons_self)⟩, runs.1.2⟩,
        ih _ (fired m owner held) runs.2⟩

/-- Whether the flush enters this owner's callback before its stopping point.
Even an empty dispatch snapshot counts as an entered callback. -/
def FiredWithin (interp : RunInterp ν σ β ε δ ι α χ St κ) (fuel : Nat) :
    Nat → RunMachine ν σ β ε δ ι α χ St κ φ η → FiberId → Bool
  | 0, _, _ => false
  | rounds + 1, m, target =>
    match m.armed with
    | [] => false
    | owner :: _ =>
      !m.stuck.isSome && (m.fiber? owner).isSome &&
        (decide (owner = target) || ((fireState interp fuel m owner).2 &&
          FiredWithin interp fuel rounds (fireState interp fuel m owner).1 target))

theorem firedWithin_more (interp : RunInterp ν σ β ε δ ι α χ St κ) (fuel rounds k : Nat)
    (m : RunMachine ν σ β ε δ ι α χ St κ φ η) (target : FiberId)
    (h : FiredWithin interp fuel rounds m target = true) :
    FiredWithin interp fuel (rounds + k) m target = true := by
  induction rounds generalizing m with
  | zero => cases h
  | succ rounds ih =>
    rw [Nat.succ_add]
    cases ha : m.armed with
    | nil => simp [FiredWithin, ha] at h
    | cons owner rest =>
      simp only [FiredWithin, ha, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      rcases h.2 with heq | ⟨hr, hf⟩
      · exact Or.inl heq
      · exact Or.inr ⟨hr, ih _ hf⟩

/-- Disarming the head leaves the old tail in front of any newly armed owners.
Only the original prefix needs to be duplicate-free. -/
theorem fire_keeps_tail [evaluator.KeepsQueue]
    (interp : RunInterp ν σ β ε δ ι α χ St κ) (fuel : Nat)
    (m : RunMachine ν σ β ε δ ι α χ St κ φ η) (owner : FiberId) (rest : List FiberId)
    (hp : owner :: rest <+: m.armed) (hn : owner ∉ rest)
    (hf : (m.fiber? owner).isSome = true) :
    rest <+: (fireState interp fuel m owner).1.armed := by
  obtain ⟨suffix, hs⟩ := hp
  cases ho : m.fiber? owner with
  | none => simp [ho] at hf
  | some o =>
    have hq := fireTasks_queue (interp := interp) (fuel := fuel) (owner := owner)
      (tasks := o.dispatcher.drain.1)
      (acc := ((m.update { o with dispatcher := o.dispatcher.drain.2 }).disarm owner, true))
    change ((m.update { o with dispatcher := o.dispatcher.drain.2 }).disarm owner).armed <+:
      (o.dispatcher.drain.1.foldl (fireStep interp fuel owner)
        ((m.update { o with dispatcher := o.dispatcher.drain.2 }).disarm owner, true)).1.armed at hq
    simp only [fireState, ho]
    refine List.IsPrefix.trans (l₂ := ((m.update { o with dispatcher := o.dispatcher.drain.2 }).disarm owner).armed) ?_ hq
    have hr : rest.filter (fun id => id ≠ owner) = rest := by
      apply List.filter_eq_self.mpr
      intro id hi
      simp only [decide_eq_true_eq]
      intro heq
      exact hn (heq ▸ hi)
    simp only [RunMachine.disarm, RunMachine.update, ← hs, List.cons_append,
      List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
      ite_false, List.filter_append, hr]
    exact List.prefix_append _ _

theorem flush_fair_prefix [evaluator.KeepsQueue]
    (interp : RunInterp ν σ β ε δ ι α χ St κ) (fuel : Nat)
    (owners : List FiberId) (m : RunMachine ν σ β ε δ ι α χ St κ φ η)
    (hp : owners <+: m.armed) (hn : owners.Nodup)
    (hr : FlushReady interp fuel owners.length m = true) :
    ∀ target ∈ owners, FiredWithin interp fuel owners.length m target = true := by
  induction owners generalizing m with
  | nil => simp
  | cons owner rest ih =>
    obtain ⟨suffix, hs⟩ := hp
    have ha : m.armed = owner :: (rest ++ suffix) := hs.symm
    have hp : owner :: rest <+: m.armed := ⟨suffix, hs⟩
    have hn' := List.nodup_cons.mp hn
    simp only [List.length_cons, FlushReady, ha, Bool.and_eq_true] at hr
    intro target ht
    simp only [List.mem_cons] at ht
    simp only [List.length_cons, FiredWithin, ha, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨⟨hr.1.1.1, hr.1.1.2⟩, ?_⟩
    rcases ht with heq | hmem
    · exact Or.inl (by simp [heq])
    · exact Or.inr ⟨hr.1.2, ih _ (fire_keeps_tail interp fuel m owner rest hp hn'.1 hr.1.1.2)
        hn'.2 hr.2 target hmem⟩

/-- LIVE/fair: under enough command fuel for the initial queue, every initially
armed owner is entered within its length in rounds, even if callbacks rearm. -/
theorem flush_fair [evaluator.KeepsQueue]
    (interp : RunInterp ν σ β ε δ ι α χ St κ) (fuel rounds : Nat)
    (m : RunMachine ν σ β ε δ ι α χ St κ φ η) (hn : m.armed.Nodup)
    (hr : FlushReady interp fuel m.armed.length m = true) (hb : m.armed.length ≤ rounds) :
    ∀ owner ∈ m.armed, FiredWithin interp fuel rounds m owner = true := by
  intro owner ho
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  exact firedWithin_more interp fuel m.armed.length k m owner
    (flush_fair_prefix interp fuel m.armed m List.prefix_rfl hn hr owner ho)

/-- A decision services an owner only when its callback is actually entered. -/
def Services (interp : RunInterp ν σ β ε δ ι α χ St κ) (fuel : Nat)
    (m : RunMachine ν σ β ε δ ι α χ St κ φ η) (owner : FiberId) : RunDecision ν σ β ε δ ι α → Bool
  | .fire id => !m.stuck.isSome && decide (id = owner) && (m.fiber? owner).isSome
  | .flush => FiredWithin interp fuel fuel m owner
  | _ => false

/-- Finite tape fairness: each armed owner at an executable prefix has a later
decision that actually services it. A syntactic flush after exhaustion is not
enough. The final prefix therefore cannot leave an outstanding armed owner. -/
def FairTape (interp : RunInterp ν σ β ε δ ι α χ St κ) (fuel : Nat)
    (m : RunMachine ν σ β ε δ ι α χ St κ φ η) (tape : List (RunDecision ν σ β ε δ ι α)) : Prop :=
  ∀ pre suffix, tape = pre ++ suffix → Suffices interp fuel pre m = true →
    (replayEval interp fuel pre m).machine.stuck = none →
    ∀ owner ∈ (replayEval interp fuel pre m).machine.armed,
      ∃ before decision after,
        suffix = before ++ decision :: after ∧
        Suffices interp fuel (pre ++ before) m = true ∧
        Services interp fuel (replayEval interp fuel (pre ++ before) m).machine owner decision = true

/-- **A fair finite tape leaves nothing armed at its live end** (R12-a, the finite endpoint
consequence): when the whole tape suffices and its replay is not stuck, `FairTape` at the split
`tape ++ []` asks each armed owner for a later servicing decision inside the empty suffix, so no
owner is armed. Concept `reactive-scheduling`; `Api.fairTape_unarmed` is its form at a public run
and the claim `fair-tape-drains-armed`. Reach: one finite tape, at any evaluator, interpreter and
fuel. It does not establish liveness on infinite tapes, termination,
host progress, general scheduler fairness (`flush_fair` permits rearming), or that the frontier
names the remaining waits (R12-b). It serves R12 as the finite half of "liveness under
`FairTape`". -/
theorem fairTape_unarmed (interp : RunInterp ν σ β ε δ ι α χ St κ) (fuel : Nat)
    (m : RunMachine ν σ β ε δ ι α χ St κ φ η) (tape : List (RunDecision ν σ β ε δ ι α))
    (fair : FairTape interp fuel m tape) (enough : Suffices interp fuel tape m = true)
    (live : (replayEval interp fuel tape m).machine.stuck = none) :
    (replayEval interp fuel tape m).machine.armed = [] := by
  match h : (replayEval interp fuel tape m).machine.armed with
  | [] => rfl
  | owner :: _ =>
    have armed : owner ∈ (replayEval interp fuel tape m).machine.armed := by
      rw [h]
      exact List.mem_cons_self
    obtain ⟨before, decision, after, split, _, _⟩ :=
      fair tape [] (List.append_nil tape).symm enough live owner armed
    cases before <;> cases split

end Effect4.Machine.Scheduling
