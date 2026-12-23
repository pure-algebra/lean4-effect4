import Effect4.Laws.Program.ReleaseCustody.AdministrativeKept
import Effect4.Laws.Program.Guard.Command
import Effect4.Laws.Program.CommandQueue

/-!
Concept: scope-lifetime-finalization R11.
Question: pending-command stack closure serves Execution.history and Workers.releases_step.
Reach: actual native command lists and the existing Guard owner relation.
Limit: queue closure establishes neither release funding nor progress.
Unlock: the complete command induction combines this condition with stored-frame sequencing.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Effect4.Program.ReleaseCustody.AdministrativeQueue
open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Guard
open Effect4.Program.ReleaseCustody Effect4.Program.ReleaseCustody.RuntimeShape
open Effect4.Program.ReleaseCustody.Sequencing Effect4.Program.ReleaseCustody.CommandStacks

/-- These commands place no constraint on an owner's saved stack.
Consumer: the concrete emitted-command census and queue assembly. -/
def Free (command : NCmd) : Prop := ∀ frames, CommandFrames command frames

/-- Every newly emitted command accepts any saved stack.
Consumer: observer and administrative queue transport. -/
def AddsFree (before after : List NCmd) : Prop := ∀ command ∈ after, command ∈ before ∨ Free command

/-- Free emitted commands can be appended to a retained pending queue.
Consumer: the non-evaluator command census below. -/
theorem assemble {m : NativeMachine} {before after : List NCmd}
    (held : QueueStable m before) (added : AddsFree before after) : QueueStable m after := by
  intro command member owner owns fiber found
  rcases added command member with old | free
  · exact held command old owner owns fiber found
  · exact free fiber.frame.stack

/-- A quiet command accepts any saved stack. A step of `emitted`. -/
theorem free_of_quiet {command : NCmd} (quiet : Moves.Quiet command) : Free command := by
  intro frames
  cases command with
  | finish | afterInterrupt | registrationDone | raceCancel | closeParAwait => exact quiet.elim
  | _ => trivial

/-- The non-evaluator commands introduce only free stack constraints, except the existing race-cancel
owner. It reads what a command leaves (`Moves.driveStep_emitted`).
Consumer: full administrative queue closure below. -/
theorem emitted (root : NativeEff) (table : RowTable) (m : NativeMachine) (command : NCmd)
    (rest : List NCmd) (notLoop : ∀ id yielding, command ≠ .loop id yielding)
    (notDeliver : ∀ id yielding, command ≠ .deliver id yielding)
    (notCancel : ∀ race id yielding remaining visited, command ≠ .raceCancel race id yielding remaining visited) :
    letI := evaluatorFor root table
    AddsFree rest (driveStep (interpOf root table) m command rest).2 := by
  letI := evaluatorFor root table
  have shape := Moves.driveStep_emitted root table (interpOf root table) m command rest
  generalize (driveStep (interpOf root table) m command rest).2 = left at shape ⊢
  intro next member
  cases shape with
  | halted => cases member
  | front id yielding evaluates _ =>
    exact (evaluates.elim (notLoop id yielding) (notDeliver id yielding)).elim
  | quiet each =>
    exact (List.mem_append.mp member).symm.imp id fun added => free_of_quiet (each next added)
  | cancels race id yielding remaining visited same _ =>
    exact (notCancel race id yielding remaining visited same).elim
  | launched race child _ =>
    simp only [List.mem_cons] at member
    rcases member with rfl | rfl | rfl | old
    · exact .inr fun _ => trivial
    · exact .inr fun _ => trivial
    · exact .inr fun _ => trivial
    · exact .inl old
  | exited id exit _ observers =>
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with (seen | rfl | rfl) | old
    · exact .inr (free_of_quiet (observers next seen))
    · exact .inr fun _ => trivial
    · exact .inr fun _ => trivial
    · exact .inl old

/-- A race-free table trivially preserves each previous race owner.
Consumer: pending-owner stack transport at every administrative command. -/
theorem race_hosts (m n : NativeMachine) (empty : m.races = []) : RaceHostsPreserved m n := by
  intro id race found
  simp only [RunMachine.race?, empty, List.find?_nil] at found
  cases found

theorem away_owner {m n : NativeMachine} {owner target : FiberId}
    (same : owner = target) (held : StackLinksAway owner m n) : StackLinksAway target m n := same ▸ held

theorem away_fibers {m n o : NativeMachine} {owner : FiberId}
    (held : StackLinksAway owner m n) (same : o.fibers = n.fibers) : StackLinksAway owner m o := by
  intro id fiber different found
  obtain ⟨next, seen, stack⟩ := held id fiber different found
  exact ⟨next, by simpa only [RunMachine.fiber?, same] using seen, stack⟩

/-- An exit changes only its selected owner's stack.
Consumer: finish command tail transport. -/
theorem exit_away (interp : Moves.NInterp) (m : NativeMachine) (fiber : Control.Fiber) (exit : ExitV) :
    StackLinksAway fiber.id m (exitFiber interp m {fiber with running := false} exit).1 := by
  unfold exitFiber
  split
  · unfold exitFiber.exitInterruptChildren
    let next : Control.Fiber := {fiber with
      finalizing := some exit
      running := false
      frame := {fiber.frame with
        deferredInterrupt := false
        current := .onSuccess (interp.interruptAllCode fiber.children) (interp.restoreName exit)}}
    exact away_fibers (update_away m next) rfl
  · unfold exitFiber.exitStore
    dsimp only
    let next := ({fiber with running := false}.publish exit)
    let emitted := (m.update next).emit [.exited next.id exit]
    have first : StackLinksAway fiber.id m emitted := away_fibers (update_away m next) rfl
    split
    · exact first.trans (update_away emitted (next.cleared interp))
    · exact first

/-- A command without an active owner retains every pending owner's saved stack.
Consumer: the administrative command census below. -/
theorem unowned_tail (root : NativeEff) (table : RowTable) (m : NativeMachine)
    (command : NCmd) (rest : List NCmd) (guard : GuardQueue root table m (command :: rest))
    (held : QueueStable m (command :: rest)) (empty : m.races = [])
    (unowned : commandOwner m command = none) (notExit : ∀ id, command ≠ .exitDone id) :
    letI := evaluatorFor root table
    QueueStable (driveStep (interpOf root table) m command rest).1 rest := by
  letI := evaluatorFor root table
  exact queue_transport root table (guardQueue_tail root table guard) (queue_tail held)
    (race_hosts m _ empty) (unowned_command_links root table m command rest unowned notExit)

/-- Administrative overwrites change only their owner; clearing changes only an exited row.
Consumer: complete administrative QueueStable assembly. -/
theorem tail (root : NativeEff) (table : RowTable) (m : NativeMachine)
    (command : NCmd) (rest : List NCmd) (state : GuardState m)
    (guard : GuardQueue root table m (command :: rest)) (held : QueueStable m (command :: rest))
    (empty : m.races = []) (notLoop : ∀ id yielding, command ≠ .loop id yielding)
    (notDeliver : ∀ id yielding, command ≠ .deliver id yielding) :
    letI := evaluatorFor root table
    QueueStable (driveStep (interpOf root table) m command rest).1 rest := by
  letI := evaluatorFor root table
  have authority := guard.authority command (List.mem_cons_self ..)
  cases command with
  | loop id yielding => exact False.elim (notLoop id yielding rfl)
  | deliver id yielding => exact False.elim (notDeliver id yielding rfl)
  | evaluate | resume | launch | enrollRace | interruptTarget | trackChild | observe | link | drainDue | wake =>
    apply unowned_tail root table m _ rest guard held empty rfl
    intro id wrong; cases wrong
  | registrationDone race yielding =>
    exact unowned_tail root table m _ rest guard held empty
      (by simp only [commandOwner, RunMachine.race?, empty, List.find?_nil, Option.map_none])
      (by intro id wrong; cases wrong)
  | afterInterrupt id yielding kind =>
    obtain ⟨fiber, found, _, _⟩ := authority
    simp only [driveStep, found]
    apply queue_tail_transport root table (.afterInterrupt id yielding kind) rest guard (queue_tail held) id rfl
    · exact race_hosts m _ empty
    · simp only [settle, settleOutcome]
      apply away_owner (fiber_id_of_lookup found)
      exact update_away m {fiber with frame := {fiber.frame with
        current := asVoidCode (interpOf root table) (awaitCode (interpOf root table) m kind)}}
  | closeParAwait id yielding targets =>
    obtain ⟨fiber, found, _, _⟩ := authority
    simp only [driveStep, found]
    apply queue_tail_transport root table (.closeParAwait id yielding targets) rest guard (queue_tail held) id rfl
    · exact race_hosts m _ empty
    · simp only [settle, settleOutcome]
      apply away_owner (fiber_id_of_lookup found)
      exact update_away m {fiber with frame := {fiber.frame with
        stack := .iterator ((interpOf root table).closeDoneName) ((interpOf root table).voidValue) :: fiber.frame.stack
        current := (interpOf root table).parkCode (.awaitAll targets)}}
  | finish id exit =>
    obtain ⟨fiber, found, _, _⟩ := authority
    simp only [driveStep, found]
    apply queue_tail_transport root table (.finish id exit) rest guard (queue_tail held) id rfl
    · exact race_hosts m _ empty
    · exact away_owner (fiber_id_of_lookup found) (exit_away (interpOf root table) m fiber exit)
  | exitDone id =>
    obtain ⟨fiber, found, exited⟩ := authority
    simp only [driveStep, found]
    exact queue_cleared root table m state rest (guardQueue_tail root table guard) (queue_tail held) fiber
      (by simpa only [fiber_id_of_lookup found] using found) exited
  | raceCancel race id yielding remaining visited =>
    simp only [driveStep]
    split
    · exact queue_tail held
    · have noRace : m.race? race = none := by simp only [RunMachine.race?, empty, List.find?_nil]
      simp only [noRace]
      exact queue_tail held

/-- Every administrative command retains the actual pending-owner stack condition.
Consumer: full command closure and the original admitted Workers history. -/
@[semantics "scope-lifetime-finalization" (requirement := R11)]
theorem non_evaluator (root : NativeEff) (table : RowTable) (m : NativeMachine)
    (command : NCmd) (rest : List NCmd) (state : GuardState m)
    (guard : GuardQueue root table m (command :: rest)) (held : QueueStable m (command :: rest))
    (empty : m.races = []) (notLoop : ∀ id yielding, command ≠ .loop id yielding)
    (notDeliver : ∀ id yielding, command ≠ .deliver id yielding) :
    letI := evaluatorFor root table
    let out := driveStep (interpOf root table) m command rest
    QueueStable out.1 out.2 := by
  letI := evaluatorFor root table
  have kept := tail root table m command rest state guard held empty notLoop notDeliver
  cases command with
  | raceCancel race id yielding remaining visited =>
    have selected := held (.raceCancel race id yielding remaining visited) (List.mem_cons_self ..) id rfl
    have next : QueueStable m [.afterInterrupt id yielding (.awaitAll visited)] := by
      intro command member owner owns fiber found
      rw [List.mem_singleton.mp member] at owns ⊢
      have same := Option.some.inj owns
      subst owner
      exact selected fiber found
    dsimp only
    simp only [driveStep]
    split
    · exact queue_append next (queue_tail held)
    · have noRace : m.race? race = none := by simp only [RunMachine.race?, empty, List.find?_nil]
      simp only [noRace]
      exact queue_append next (queue_tail held)
  | evaluate | loop | deliver | resume | launch | enrollRace | registrationDone | interruptTarget
    | afterInterrupt | trackChild | observe | exitDone | closeParAwait | link | finish | drainDue | wake =>
    apply assemble kept
    apply emitted root table m _ rest notLoop notDeliver
    intro race id yielding remaining visited same
    cases same

end Effect4.Program.ReleaseCustody.AdministrativeQueue
