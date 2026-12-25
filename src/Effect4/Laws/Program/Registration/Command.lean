import Effect4.Laws.Program.Registration.Step
import Effect4.Laws.Machine.Writes
import Effect4.Laws.Program.CommandQueue
import Effect4.Laws.Program.Parking
import Effect4.Laws.Program.Guard.Core

/-!
# One command keeps every fiber's book

`Settled` joins the books of all fibers with one fact of an exited fiber: it holds no `onExit`
frame. A command opens once and then writes (`driveStep_writes`). A write is `Calm`: no book sees
it.

Placement (`AGENTS.md`, five points):

1. Concept `scope-lifetime-finalization` (concept 3 of `docs/core/semantics.md`), R11.
2. Question: a step of the claim `finalizer-registration-once`. Consumer: `settled_lift`.
3. Reach: every command of the native machine, with the guard's authority and owners as premises.
4. Does not establish: that a reachable machine meets those premises. The guard gives them.
5. Unlocks: the lift along every decision in `Registration/Run.lean`.
-/

set_option autoImplicit false

namespace Effect4.Program.Registration
open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Moves

/-- One labelled move of a fiber balances that fiber's book, and no other fiber sees its events. -/
theorem move_balanced {owner : FiberId} {label : MoveLabel} {f g : NFrame}
    (move : Moves.LabelledMove owner label f g) (word : List REvent) :
    (Balanced owner word f.stack → Balanced owner (word ++ label.events) g.stack) ∧
      ∀ id, owner ≠ id → ∀ e ∈ label.events, Quiet id e := by
  have calm {events : List REvent} (quiet : Administrative events) (id : FiberId) :
      ∀ e ∈ events, Quiet id e := fun e h => administrative_quiet id (List.all_eq_true.mp quiet e h)
  have others (events : List NEvent) (id : FiberId) (other : owner ≠ id) :
      ∀ e ∈ events.map (RunEvent.frame owner), Quiet id e := by
    intro e member
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp member
    exact other_quiet other x
  cases move with
  | answer f code events quiet => exact ⟨fun h => h.quiets _ (calm quiet owner),
      fun id _ => calm quiet id⟩
  | push f name events quiet => exact ⟨fun h => h.quiets _ (calm quiet owner),
      fun id _ => calm quiet id⟩
  | idle f events quiet => exact ⟨fun h => h.quiets _ (calm quiet owner), fun id _ => calm quiet id⟩
  | step interp f g events found =>
    refine ⟨fun h => ?_, others _⟩
    have stepped := step_balanced interp f h
    rw [found] at stepped
    exact stepped
  | finish interp f exit events found =>
    refine ⟨fun h => ?_, others _⟩
    have stepped := step_balanced interp f h
    rw [found] at stepped
    rw [step_finished_stack interp f exit (congrArg Prod.fst found)]
    exact stepped
  | popAnswer f exit code started chosen silent =>
    refine ⟨fun h => ?_, fun id other e member => ?_⟩
    · have shape : Popped f.stack (popExit f exit) ∧
          FrameEvent.poppedFrames (popExit f exit).events = (popExit f exit).popped :=
        getCont_popped f _ _ _
      cases started with
      | none =>
        change Balanced owner (word ++ (_ ++ [])) _
        rw [List.append_nil]
        exact h.pop shape fun body name flag answer => silent rfl body name flag answer
      | some name =>
        obtain ⟨body, flag, answer⟩ := chosen name rfl
        exact h.start shape answer (ite_eq_left rfl)
    · rcases List.mem_append.mp member with frame | start
      · exact others _ id other e frame
      · cases started with
        | none => cases start
        | some name => cases List.mem_singleton.mp start; exact ⟨ite_eq_right other, rfl, rfl⟩
  | mask f =>
    refine ⟨fun h => ?_, fun _ _ _ h => nomatch h⟩
    rw [List.append_nil]
    unfold FrameFiber.uninterruptible
    split <;> exact h
  | unmask f =>
    refine ⟨fun h => ?_, fun _ _ _ h => nomatch h⟩
    rw [List.append_nil]
    unfold FrameFiber.interruptibleRegion
    split <;> exact h
  | pendingFailure f => exact ⟨fun h => by rw [List.append_nil]; exact h, fun _ _ _ h => nomatch h⟩

/-- An evaluation's word balances the evaluated fiber's book and keeps every other one. -/
theorem word_balanced {owner : FiberId} {m n : NativeMachine} {f g : NFrame}
    (moved : Moves.TracedMoves owner m f n g) :
    (Balanced owner m.trace f.stack → Balanced owner n.trace g.stack) ∧
      ∀ id, owner ≠ id → ∀ stack, Balanced id m.trace stack → Balanced id n.trace stack := by
  obtain ⟨labels, run, same⟩ := moved
  rw [same]
  clear same
  induction run with
  | refl => exact ⟨fun h => by rw [events, List.flatMap_nil, List.append_nil]; exact h,
      fun _ _ _ h => by rw [events, List.flatMap_nil, List.append_nil]; exact h⟩
  | tail _ move ih =>
    have one := move_balanced move
    simp only [events_append, ← List.append_assoc]
    simp only [events, List.flatMap_cons, List.flatMap_nil, List.append_nil] at ih ⊢
    exact ⟨fun h => (one _).1 (ih.1 h), fun id other stack h =>
      (ih.2 id other stack h).quiets _ ((one []).2 id other)⟩

/-! ## The machine -/

/-- The saved stack of the fiber that an id names. A missing fiber has none. -/
def stackOf (m : NativeMachine) (id : FiberId) : List NCode :=
  ((m.fiber? id).map fun f => f.frame.stack).getD []

/-- **Every fiber's book is balanced, and an exited fiber owes nothing.** -/
structure Settled (m : NativeMachine) : Prop where
  books : ∀ id, Balanced id m.trace (stackOf m id)
  exited : ∀ id f, m.fiber? id = some f → f.exit.isSome = true → exits f.frame.stack = []

/-- A fiber that the queue is about to finish owes nothing. -/
def Finishing (m : NativeMachine) (cmds : List QCommand) : Prop :=
  ∀ id exit, .finish id exit ∈ cmds → exits (stackOf m id) = []

theorem stackOf_found {m : NativeMachine} {id : FiberId} {f : NFiber}
    (found : m.fiber? id = some f) : stackOf m id = f.frame.stack := by
  unfold stackOf; rw [found]; rfl

/-- A fiber written back. -/
theorem stackOf_update {m : NativeMachine} {f g : NFiber} (found : m.fiber? f.id = some f)
    (key : g.id = f.id) (id : FiberId) :
    stackOf (m.update g) id = if id = f.id then g.frame.stack else stackOf m id := by
  by_cases same : id = f.id
  · rw [ite_eq_left same, same]
    exact stackOf_found (RunMachine.fiber?_update_self found g key)
  · rw [ite_eq_right same]
    unfold stackOf
    rw [RunMachine.fiber?_update_other (by rw [key]; exact same)]

/-- An edit that no book sees: it records nothing of an `onExit` frame, it keeps those of each
stack, and a fiber that has exited after it owes nothing. -/
structure Calm (m n : NativeMachine) : Prop where
  trace : ∃ added, n.trace = m.trace ++ added ∧ ∀ id, ∀ e ∈ added, Quiet id e
  stacks : ∀ id, exits (stackOf n id) = exits (stackOf m id)
  exited : ∀ id f, n.fiber? id = some f → f.exit.isSome = true → exits (stackOf m id) = []

theorem Calm.settled {m n : NativeMachine} (calm : Calm m n) (held : Settled m) : Settled n := by
  refine ⟨fun id => ?_, fun id f found done_ => ?_⟩
  · obtain ⟨added, same, quiet⟩ := calm.trace
    obtain ⟨live, spent, lost, book, equal⟩ := (held.books id).quiets added (quiet id)
    exact ⟨live, spent, lost, same ▸ book, equal.trans (calm.stacks id).symm⟩
  · rw [← stackOf_found found, calm.stacks id]
    exact calm.exited id f found done_

/-- A fiber written back with the same `onExit` frames. -/
theorem Calm.write {m : NativeMachine} (held : Settled m) {f g : NFiber}
    (found : m.fiber? f.id = some f) (key : g.id = f.id)
    (stack : exits g.frame.stack = exits f.frame.stack)
    (done_ : g.exit.isSome = true → exits f.frame.stack = []) : Calm m (m.update g) := by
  have rows := stackOf_update found key
  refine ⟨⟨[], (List.append_nil _).symm, fun _ _ h => nomatch h⟩, fun id => ?_,
      fun id h there gone => ?_⟩
  · rw [rows]
    by_cases same : id = f.id
    · rw [ite_eq_left same, same, stackOf_found found]; exact stack
    · rw [ite_eq_right same]
  · by_cases same : id = f.id
    · subst same
      rw [RunMachine.fiber?_update_self found g key] at there
      cases there
      rw [stackOf_found found]; exact done_ gone
    · rw [RunMachine.fiber?_update_other (by rw [key]; exact same)] at there
      rw [stackOf_found there]; exact held.exited id h there gone

/-- An edit that keeps the fibers and the trace. -/
theorem Calm.same {m n : NativeMachine} (held : Settled m) (fibers : n.fibers = m.fibers)
    (trace : n.trace = m.trace) : Calm m n := by
  have rows : ∀ id, n.fiber? id = m.fiber? id := fun id => by unfold RunMachine.fiber?; rw [fibers]
  refine ⟨⟨[], trace.trans (List.append_nil _).symm, fun _ _ h => nomatch h⟩, fun id => ?_,
    fun id f found gone => ?_⟩
  · unfold stackOf; rw [rows]
  · rw [rows] at found; rw [stackOf_found found]; exact held.exited id f found gone

abbrev NWork := StepWork EffName EffThunk Val Err Defect FiberId Ann NCode

/-- **Each write is calm**, and it puts no `finish` in hand. -/
theorem write_calm {interp : NInterp} {x y : NativeMachine × List NWork} (write : Write interp x y)
    (held : Settled x.1) : Calm x.1 y.1 ∧
      ∀ id exit, .cmd (.finish id exit) ∈ y.2 → .cmd (.finish id exit) ∈ x.2 := by
  have same {a b : List NWork} {w w' : NWork} (other : ∀ id exit, .cmd (.finish id exit) ≠ w') :
      ∀ id exit, .cmd (.finish id exit) ∈ a ++ w' :: b → .cmd (.finish id exit) ∈ a ++ w :: b := by
    intro id exit h
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ h
    · rcases List.mem_cons.mp h with h | h
      · exact absurd h (other id exit)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have ends {m : NativeMachine} {f : NFiber} (settled : Settled m) (found : m.fiber? f.id = some f)
      :
      f.exit.isSome = true → exits f.frame.stack = [] := settled.exited f.id f found
  cases write with
  | @emit m q events quiet =>
    refine ⟨⟨⟨events, RunMachine.emit_trace _ _, fun id e h => administrative_quiet id ?_⟩,
      fun _ => rfl, fun id f found gone => ?_⟩, fun _ _ h => h⟩
    · have silent := List.all_eq_true.mp quiet e h
      cases e <;> exact silent
    · exact (congrArg exits (stackOf_found (m := m) found)).trans (held.exited id f found gone)
  | halt | arm | race | dropFinalizer | wake => exact ⟨.same held rfl rfl, fun _ _ h => h⟩
  | link =>
    refine ⟨.same held rfl rfl, fun _ _ h => ?_⟩
    rcases List.mem_cons.mp h with h | h
    · cases h
    · exact h
  | due =>
    refine ⟨.same held rfl rfl, fun _ _ h => ?_⟩
    rcases List.mem_append.mp h with h | h
    · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
    · exact h
  | now => exact ⟨.same held rfl rfl, same fun _ _ h => nomatch h⟩
  | done =>
    refine ⟨.same held rfl rfl, fun _ _ h => ?_⟩
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  | @put m a b c known =>
    refine ⟨.same held rfl rfl, fun id exit h => ?_⟩
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ h
    · rcases List.mem_cons.mp h with h | h
      · cases h; cases known
      · exact List.mem_append_right _ h
  | @row m q f g found write =>
    have frame : g.frame = f.frame ∧ g.exit = f.exit := by cases write <;> exact ⟨rfl, rfl⟩
    exact ⟨.write held found write.id (by rw [frame.1])
      (fun h => ends held found (frame.2 ▸ h)), fun _ _ h => h⟩
  | @post m a b d f priority mode found =>
    refine ⟨.write (f := f) held found rfl rfl (ends (f := f) held found), fun _ _ h => ?_⟩
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  | @clear m q f found gone =>
    exact ⟨.write (f := f) held found rfl (ends held found gone).symm fun _ => ends held found gone,
        fun _ _ h => h⟩
  | @interrupt m q f found cause =>
    have frame : (interruptWithCause cause f).1.frame.stack = f.frame.stack ∧
        (interruptWithCause cause f).1.exit = f.exit := by
      unfold interruptWithCause
      dsimp only
      (repeat' split) <;> exact ⟨rfl, rfl⟩
    exact ⟨.write held found (interruptWithCause_rows cause f).1 (by rw [frame.1])
      (fun h => ends held found (frame.2 ▸ h)), fun _ _ h => h⟩
  | @dropToken m q token =>
    have rows : ∀ id, (m.dropToken token).fiber? id = (m.fiber? id).map fun f =>
        {f with observers := f.observers.filter fun
          | .resumeAwait _ t _ => t ≠ token
          | .countdown _ t => t ≠ token
          | _ => true} := fun id => List.find?_map
    refine ⟨⟨⟨[], (List.append_nil _).symm, fun _ _ h => nomatch h⟩, fun id => ?_,
        fun id f found gone => ?_⟩,
      fun _ _ h => h⟩
    · unfold stackOf; rw [rows]; cases m.fiber? id <;> rfl
    · rw [rows] at found
      cases there : m.fiber? id with
      | none => rw [there] at found; cases found
      | some old =>
        rw [there] at found; cases found
        rw [stackOf_found there]; exact held.exited id old there gone

/-! ## An evaluation asks for no exit by itself -/

theorem withFiber_nested (interp : NInterp) (m : NativeMachine) (f : NFiber) (yielding : Bool)
    (action : NAction) (id : FiberId) (exit : ExitV) :
    .finish id exit ∉ (evaluatePrim.withFiber interp m f yielding action).nested := by
  intro member
  cases action <;>
    simp only [evaluatePrim.withFiber, evaluatePrim.interruptAs, spawn, start, beginRace] at member
  all_goals repeat' split at member
  all_goals aesop

theorem stepFrame_nested (interp : NInterp) (m : NativeMachine) (f : NFiber) (yielding : Bool) :
    (evaluatePrim.stepFrame interp m f yielding).nested = [] := by
  unfold evaluatePrim.stepFrame evaluatePrim.finishFrame
  dsimp only
  split <;> rfl

theorem finalizerOr_nested (interp : NInterp) (m : NativeMachine) (f : NFiber) (yielding : Bool)
    (exit : ExitV) : (evaluatePrim.finalizerOr interp m f yielding exit).nested = [] := by
  unfold evaluatePrim.finalizerOr
  dsimp only
  split
  · split
    · rfl
    · exact stepFrame_nested interp m f yielding
  · exact stepFrame_nested interp m f yielding

theorem evaluatePrim_nested (interp : NInterp) (m : NativeMachine) (f : NFiber) (yielding : Bool)
    (id : FiberId) (exit : ExitV) : .finish id exit ∉ (evaluatePrim interp m f yielding).nested :=
        by
  have none_ {commands : List QCommand} (empty : commands = []) : .finish id exit ∉ commands :=
    empty ▸ List.not_mem_nil
  have produced := evaluatePrim_producer interp m f yielding
  generalize evaluatePrim interp m f yielding = result at produced ⊢
  cases produced with
  | step => exact none_ (stepFrame_nested interp m f yielding)
  | finalizer exit => exact none_ (finalizerOr_nested interp m f yielding exit)
  | action thunk action => exact withFiber_nested interp m f yielding action id exit
  | racePark race park =>
    unfold registerRace
    split
    · exact List.not_mem_nil
    · intro member
      rcases List.mem_cons.mp member with h | h
      · cases h
      · cases List.mem_singleton.mp h
  | sync | asyncImmediate => intro member; cases List.mem_singleton.mp member
  | _ => exact List.not_mem_nil

theorem exitScoped_nested (root : NativeEff) (m : NativeMachine) (f : NFiber) (yielding : Bool)
    (ended : ExitV) (id : FiberId) (exit : ExitV) :
    .finish id exit ∉ (exitScoped root m f yielding ended).nested := by
  unfold exitScoped
  dsimp only
  split
  · split
    · exact List.not_mem_nil
    · split <;> exact List.not_mem_nil
  · exact evaluatePrim_nested _ m f yielding id exit

theorem evaluateNative_nested (root : NativeEff) (table : RowTable) (m : NativeMachine) (f : NFiber)
    (yielding : Bool) (id : FiberId) (exit : ExitV) :
    .finish id exit ∉ (evaluateNative root m f yielding table).nested := by
  unfold evaluateNative
  split
  · split
    · exact List.not_mem_nil
    · exact evaluatePrim_nested _ m f yielding id exit
  · exact exitScoped_nested root m f yielding _ id exit
  · exact exitScoped_nested root m f yielding _ id exit
  · exact evaluatePrim_nested _ m f yielding id exit

theorem iteration_nested (root : NativeEff) (table : RowTable) (interp : NInterp)
    (m : NativeMachine) (f : NFiber) (yielding : Bool) (id : FiberId) (exit : ExitV) :
    .finish id exit ∉ (iteration (evaluator := evaluatorFor root table)
        interp m f yielding).nested := by
  unfold iteration
  dsimp only
  split <;> exact evaluateNative_nested root table _ _ _ id exit

/-! ## One command -/

/-- Newborn fibers have no frame and no exit, so they change no stack. -/
theorem born_rows {m n : NativeMachine} {newborn : List NFiber}
    (rows : n.fibers = m.fibers ++ newborn)
    (fresh : ∀ g ∈ newborn, g.frame.stack = [] ∧ g.exit = none) :
    (∀ id f, m.fiber? id = some f → n.fiber? id = some f) ∧
      (∀ id, stackOf n id = stackOf m id) ∧
        ∀ id g, n.fiber? id = some g → g.exit.isSome = true → m.fiber? id = some g := by
  have lookup : ∀ id, n.fiber? id = (m.fiber? id).or (newborn.find? fun g => g.id = id) :=
    fun id => by unfold RunMachine.fiber?; rw [rows]; exact List.find?_append
  have old : ∀ id f, m.fiber? id = some f → n.fiber? id = some f :=
    fun id f here => by rw [lookup, here]; rfl
  have new {id g} (none_ : m.fiber? id = none) (there : n.fiber? id = some g) : g ∈ newborn := by
    rw [lookup, none_] at there; exact List.mem_of_find?_eq_some there
  refine ⟨old, fun id => ?_, fun id g there gone => ?_⟩
  · cases here : m.fiber? id with
    | some g => rw [stackOf_found here, stackOf_found (old id g here)]
    | none =>
      cases there : n.fiber? id with
      | none => unfold stackOf; rw [here, there]
      | some g => rw [stackOf_found there,
          (fresh g (new here there)).1]; unfold stackOf; rw [here]; rfl
  · cases here : m.fiber? id with
    | some h => exact (old id h here).symm.trans there
    | none => rw [(fresh g (new here there)).2] at gone; cases gone

/-- An evaluated fiber written back. The evaluated fiber's book advances by its own word, a newborn
fiber has no frame, and every other fiber keeps its stack. -/
theorem evaluated_settled {m : NativeMachine} {f : NFiber}
    {it : Iter EffName EffThunk Val Err Defect FiberId Ann Ctx Stores}
    (held : Settled m) (found : m.fiber? f.id = some f)
    (live : f.exit = none) (traced : Moves.TracedFootprint m f it.machine it.fiber)
    (births : Births m it.machine) :
    Settled (it.machine.update it.fiber) ∧
      ∀ id, stackOf (it.machine.update it.fiber) id =
        if id = f.id then it.fiber.frame.stack else stackOf m id := by
  obtain ⟨born, rows, _, _⟩ := births
  obtain ⟨old, same, ended⟩ := born_rows rows fun g member => by
    rw [(mem_birthRows member).2.2]; exact ⟨rfl, rfl⟩
  have kept := old f.id f found
  have stacks : ∀ id, stackOf (it.machine.update it.fiber) id =
      if id = f.id then it.fiber.frame.stack else stackOf m id := by
    intro id; rw [stackOf_update kept traced.id, same]
  have word := word_balanced traced.frame
  refine ⟨⟨fun id => ?_, fun id g there gone => ?_⟩, stacks⟩
  · rw [stacks]
    by_cases same : id = f.id
    · rw [ite_eq_left same, same]
      exact word.1 (stackOf_found found ▸ held.books f.id)
    · rw [ite_eq_right same]
      exact word.2 id (Ne.symm same) _ (held.books id)
  · by_cases same : id = f.id
    · subst same
      rw [RunMachine.fiber?_update_self kept it.fiber traced.id] at there
      cases there
      rw [traced.exit, live] at gone; cases gone
    · rw [RunMachine.fiber?_update_other (by rw [traced.id]; exact same)] at there
      exact held.exited id g (ended id g there gone) gone

/-- What a machine and the work in hand keep. -/
def Kept (x : NativeMachine × List NWork) (rest : List QCommand) : Prop :=
  Settled x.1 ∧ (∀ id exit, .finish id exit ∈ rest → exits (stackOf x.1 id) = []) ∧
    ∀ id exit, .cmd (.finish id exit) ∈ x.2 → exits (stackOf x.1 id) = []

theorem Calm.kept {m : NativeMachine} {x : NativeMachine × List NWork} {rest : List QCommand}
    (calm : Calm m x.1) (held : Settled m) (queue : Finishing m rest)
    (hand : ∀ id exit, .cmd (.finish id exit) ∈ x.2 → exits (stackOf m id) = []) : Kept x rest :=
  ⟨calm.settled held, fun id exit h => (calm.stacks id).trans (queue id exit h),
    fun id exit h => (calm.stacks id).trans (hand id exit h)⟩

/-- An evaluation keeps the books, and it finishes a fiber only on an empty stack. -/
theorem evaluated_kept {m : NativeMachine} {f : NFiber}
    {it : Iter EffName EffThunk Val Err Defect FiberId Ann Ctx Stores} {rest : List QCommand}
    (held : Settled m) (queue : Finishing m rest)
    (found : m.fiber? f.id = some f) (live : f.exit = none)
    (alone : ∀ exit, .finish f.id exit ∉ rest)
    (traced : Moves.TracedFootprint m f it.machine it.fiber) (births : Births m it.machine)
    (nested : ∀ id exit, .finish id exit ∉ it.nested)
    (finished : ∀ exit, it.outcome = .finished exit → it.fiber.frame.stack = []) :
    Kept (it.machine.update it.fiber, it.edits.map .edit ++ it.nested.map .cmd ++
      it.outcome.work f.id it.yielding) rest := by
  obtain ⟨settled, stacks⟩ := evaluated_settled held found live traced births
  refine ⟨settled, fun id exit h => ?_, fun id exit h => ?_⟩
  · rw [stacks, ite_eq_right (fun same : id = f.id => alone exit (same ▸ h))]; exact queue id exit h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
      · obtain ⟨c, inside, h⟩ := List.mem_map.mp h; cases h; exact absurd inside (nested id exit)
    · cases ended : it.outcome with
      | finished e =>
        rw [ended] at h; cases List.mem_singleton.mp h
        rw [stacks, ite_eq_left rfl, finished _ ended]; rfl
      | continue_ | answered => rw [ended] at h; cases List.mem_singleton.mp h
      | parked | commands | stuck => rw [ended] at h; cases h

/-- A finished evaluation leaves an empty stack. -/
theorem ends_empty {it : Iter EffName EffThunk Val Err Defect FiberId Ann Ctx Stores}
    (origin : FinishOrigin it) {exit : ExitV} (ended : it.outcome = .finished exit) :
    it.fiber.frame.stack = [] := by
  obtain ⟨interp, frame, events, stepped, same⟩ := origin exit ended
  rw [same]; exact step_finished_stack interp frame exit (congrArg Prod.fst stepped)

/-- **What a command writes first keeps the books.** -/
theorem opens_kept (root : NativeEff) (table : RowTable) {m : NativeMachine} {c : QCommand}
    {rest : List QCommand} {x : NativeMachine × List NWork}
    (opened : letI := evaluatorFor root table; Opens (interpOf root table) m c x)
    (guard : Guard.GuardState m) (right : Guard.CommandAuthority root table m c)
    (owners : ((c :: rest).filterMap (Guard.commandOwner m)).Nodup) (held : Settled m)
    (queue : Finishing m (c :: rest)) : Kept x rest := by
  letI := evaluatorFor root table
  have later : Finishing m rest := fun id exit h => queue id exit (List.mem_cons_of_mem _ h)
  have none_ {n : NativeMachine} (id : FiberId) (exit : ExitV)
      (h : StepWork.cmd (.finish id exit) ∈ ([] : List NWork)) : exits (stackOf n id) = [] :=
          nomatch h
  have ends {f : NFiber} (found : m.fiber? f.id = some f) :
      f.exit.isSome = true → exits f.frame.stack = [] := held.exited f.id f found
  -- the evaluated fiber is live, and no later command finishes it
  have running {id : FiberId} {y : Bool} {f : NFiber} (found : m.fiber? id = some f)
      (loops : c = .loop id y ∨ c = .deliver id y) :
      f.exit = none ∧ ∀ exit, .finish id exit ∉ rest := by
    have owner : Guard.commandOwner m c = some id := by rcases loops with rfl | rfl <;> rfl
    have active : Guard.ActiveAt m id := by rcases loops with rfl | rfl <;> exact right
    obtain ⟨g, there, run, _⟩ := active
    cases found.symm.trans there
    refine ⟨?_, fun exit member => ?_⟩
    · cases gone : f.exit with
      | none => rfl
      | some e =>
        rw [(guard.exited f (RunMachine.mem_of_fiber? found) (by rw [gone]; rfl)).2] at run
        cases run
    · rw [List.filterMap_cons_some owner] at owners
      exact (List.nodup_cons.mp owners).1 (List.mem_filterMap.mpr ⟨_, member, rfl⟩)
  cases opened with
  | command c =>
    exact Calm.kept (.same held rfl rfl) held later fun id exit h => by
      cases List.mem_singleton.mp h; exact queue id exit (List.mem_cons_self ..)
  | @resume f _ _ found parked =>
    refine Calm.kept (m := m) ?_ held later none_
    exact .write (f := f) held found rfl rfl (ends (f := f) found)
  | @launch r code more host found programs hosted record named =>
    obtain ⟨_, same, ended⟩ := born_rows (n := ({m with
        fibers := m.fibers ++ [RunFiber.make ⟨m.nextId⟩ code true
          ((interpOf root table).budgetOf host.context) host.context]
        nextId := m.nextId + 1, forks := m.forks ++ [record]} : NativeMachine).updateRace
          {r with programs := more, nextSite := r.nextSite.map fun site => site ++ [1]}) rfl
      fun g member => by cases List.mem_singleton.mp member; exact ⟨rfl, rfl⟩
    refine Calm.kept (m := m) ⟨⟨[], (List.append_nil _).symm, fun _ _ h => nomatch h⟩,
      fun id => congrArg exits (same id), fun id f there gone => ?_⟩ held later none_
    rw [stackOf_found (ended id f there gone)]
    exact held.exited id f (ended id f there gone) gone
  | @settleRace r f y found hosted exit accepted =>
    have same : Settled (m.updateRace {r with registering := false}) :=
      Calm.settled (m := m) (.same held rfl rfl) held
    have there : (m.updateRace {r with registering := false}).fiber? f.id = some f := by
      rw [RunMachine.id_of_fiber? hosted]; exact hosted
    refine Calm.kept ?_ same later none_
    exact .write (f := f) same there rfl rfl (same.exited f.id f there)
  | @parkRace r f y found hosted =>
    have same : Settled (m.updateRace {r with registering := false}) :=
      Calm.settled (m := m) (.same held rfl rfl) held
    have there : (m.updateRace {r with registering := false}).fiber? f.id = some f := by
      rw [RunMachine.id_of_fiber? hosted]; exact hosted
    refine Calm.kept ?_ same later none_
    exact .write (f := f) same there rfl rfl (same.exited f.id f there)
  | @await f _ _ found =>
    refine Calm.kept (m := m) ?_ held later none_
    exact .write (f := f) held found rfl rfl (ends (f := f) found)
  | @closePar f _ _ found =>
    refine Calm.kept (m := m) ?_ held later none_
    exact .write (f := f) held found rfl rfl (ends (f := f) found)
  | @finalize f _ found =>
    refine Calm.kept (m := m) ?_ held later none_
    exact .write (f := f) held found rfl rfl (ends (f := f) found)
  | @publish f exit found =>
    refine Calm.kept (m := m) ?_ held later none_
    refine .write (f := f) held found rfl rfl fun _ => ?_
    rw [← stackOf_found found]; exact queue f.id exit (List.mem_cons_self ..)
  | @exitDone f found =>
    obtain ⟨g, there, gone⟩ := right
    cases found.symm.trans there
    refine Calm.kept (m := m) ?_ held later none_
    exact .write (f := f) held found rfl (ends found gone).symm fun _ => ends found gone
  | @loop f y it found ran =>
    subst ran
    obtain ⟨live, alone⟩ := running found (.inl rfl)
    refine evaluated_kept held later found live alone
      (Moves.iteration_tracedFootprint root table _ m f y) (iteration_births root table _ m f y)
      (iteration_nested root table _ m f y) fun exit ended => ?_
    exact ends_empty (iteration_parking root table _ m f y).finished ended
  | @deliver f y it found ran =>
    subst ran
    obtain ⟨live, alone⟩ := running found (.inr rfl)
    refine evaluated_kept held later found live alone
      (Moves.evaluateNative_tracedFootprint root table m f y)
          (evaluateNative_births root table m f y)
      (evaluateNative_nested root table m f y) fun exit ended => ?_
    exact ends_empty (evaluateNative_parking root table m f y).finished ended

/-- A write keeps the books and the pending exits. -/
theorem Kept.write {interp : NInterp} {rest : List QCommand} {x y : NativeMachine × List NWork}
    (write : Write interp x y) (held : Kept x rest) : Kept y rest := by
  obtain ⟨calm, hand⟩ := write_calm write held.1
  exact calm.kept held.1 held.2.1 fun id exit h => held.2.2 id exit (hand id exit h)

/-- **One command keeps the books.** -/
theorem driveStep_settled (root : NativeEff) (table : RowTable) (m : NativeMachine) (c : QCommand)
    (rest : List QCommand) (guard : Guard.GuardState m)
    (right : Guard.CommandAuthority root table m c)
    (owners : ((c :: rest).filterMap (Guard.commandOwner m)).Nodup) (held : Settled m)
    (queue : Finishing m (c :: rest)) :
    letI := evaluatorFor root table
    Settled (driveStep (interpOf root table) m c rest).1 ∧
      Finishing (driveStep (interpOf root table) m c rest).1
        (driveStep (interpOf root table) m c rest).2 := by
  letI := evaluatorFor root table
  obtain ⟨x, q, shape, opened, run⟩ := driveStep_writes (interpOf root table) m c rest
  have done_ := run.keeps (I := fun x => Kept x rest) (fun _ _ write h => h.write write)
    (opens_kept root table opened guard right owners held queue)
  refine ⟨done_.1, fun id exit h => ?_⟩
  rcases shape with same | ⟨_, none_⟩
  · rw [same] at h
    exact (List.mem_append.mp h).elim
      (fun h => done_.2.2 id exit (List.mem_map_of_mem h)) (done_.2.1 id exit)
  · rw [none_] at h; cases h

end Effect4.Program.Registration
