import Effect4.Laws.Program.PrimitiveProducer
import Effect4.Laws.Machine.EditObserverWords

/-!
# Laws.Program.CommandQueue — what a command leaves before the queue

Concept: reactive-scheduling, R9 (the driver's own commands).
Question: which commands can one native step put before the pending ones?
Answer (`driveStep_emitted`): the loop and a delivery put an evaluation's front there, plain
commands with at most one race's registration. Every other command puts quiet commands there, which
continue no fiber's step, but for a race's cancel, a launch, and an exit, which clears its fiber.
Reach: every native command, machine and row table, with no premise on the queue.
Consumers: the registration order (`Guard.RegistrationQueue`), the mask chain's queue (`noClear`)
and the pending owners' stacks (`ReleaseCustody.CommandStacks.QueueStable`).
`Laws/Program/CommandFrames.lean` is the other half of one command: what it does to each fiber.
Limit: the shape of the list alone. It states no owner, no authority and no progress.
-/

set_option autoImplicit false

namespace Effect4.Program.Moves

open Effect4 Effect4.Machine Effect4.Program

abbrev QCommand := Cmd EffName EffThunk Val Err Defect FiberId Ann

/-- A command that opens no race registration and clears no fiber. -/
def Plain : QCommand → Prop
  | .launch _ | .enrollRace _ _ | .exitDone _ => False
  | _ => True

/-- A plain command that continues no fiber's step: no fiber's saved stack waits for it. -/
def Quiet : QCommand → Prop
  | .launch _ | .enrollRace _ _ | .exitDone _ | .finish _ _ | .afterInterrupt _ _ _
  | .registrationDone _ _ | .raceCancel _ _ _ _ _ | .closeParAwait _ _ _ => False
  | _ => True

/-- A quiet command is plain. -/
theorem Quiet.plain {command : QCommand} (quiet : Quiet command) : Plain command := by
  cases command with
  | launch | enrollRace | exitDone => exact quiet.elim
  | _ => trivial

/-- What an evaluation, and its settlement, can put before the queue: plain commands, with at most
one race's registration among them. -/
inductive Front : List QCommand → Prop
  | plain {commands : List QCommand} : (∀ c ∈ commands, Plain c) → Front commands
  | registers {before after : List QCommand} (race : Nat) (yielding : Bool) :
      (∀ c ∈ before, Plain c) → (∀ c ∈ after, Plain c) →
        Front (before ++ .launch race :: .registrationDone race yielding :: after)

theorem Front.nil : Front [] := .plain (fun _ member => nomatch member)

/-- One plain command. -/
theorem Front.one {command : QCommand} (plain : Plain command) : Front [command] :=
  .plain (fun _ member => List.mem_singleton.mp member ▸ plain)

/-- Plain commands before a front. -/
theorem Front.prepend {left right : List QCommand} (plain : ∀ c ∈ left, Plain c)
    (front : Front right) : Front (left ++ right) := by
  cases front with
  | plain rest => exact .plain (fun c member => (List.mem_append.mp member).elim (plain c) (rest c))
  | @registers before after race yielding first last =>
    rw [← List.append_assoc]
    exact .registers race yielding
      (fun c member => (List.mem_append.mp member).elim (plain c) (first c)) last

/-- Plain commands after a front. -/
theorem Front.append {left right : List QCommand} (front : Front left)
    (plain : ∀ c ∈ right, Plain c) : Front (left ++ right) := by
  cases front with
  | plain first => exact .plain (fun c member => (List.mem_append.mp member).elim (first c) (plain c))
  | @registers before after race yielding first last =>
    rw [List.append_assoc]
    exact .registers race yielding first
      (fun c member => (List.mem_append.mp member).elim (last c) (plain c))

/-! ## One evaluation -/

theorem stepFrame_front (interp : NInterp) (m : NativeMachine) (f : NFiber) (yielding : Bool) :
    Front (evaluatePrim.stepFrame interp m f yielding).nested := by
  unfold evaluatePrim.stepFrame evaluatePrim.finishFrame
  dsimp only
  split <;> exact .nil

theorem finalizerOr_front (interp : NInterp) (m : NativeMachine) (f : NFiber) (yielding : Bool)
    (exit : ExitV) : Front (evaluatePrim.finalizerOr interp m f yielding exit).nested := by
  unfold evaluatePrim.finalizerOr
  dsimp only
  split
  · split
    · exact .nil
    · exact stepFrame_front interp m f yielding
  · exact stepFrame_front interp m f yielding

/-- An action nests plain commands alone: its starts, interrupts, links and its own continuation. -/
theorem withFiber_front (interp : NInterp) (m : NativeMachine) (f : NFiber) (yielding : Bool)
    (action : NAction) : Front (evaluatePrim.withFiber interp m f yielding action).nested := by
  apply Front.plain
  intro command member
  cases action <;>
    simp only [evaluatePrim.withFiber, evaluatePrim.interruptAs, spawn, start, beginRace] at member
  all_goals repeat' split at member
  all_goals aesop (add norm simp [Plain])

theorem evaluatePrim_front (interp : NInterp) (m : NativeMachine) (f : NFiber) (yielding : Bool) :
    Front (evaluatePrim interp m f yielding).nested := by
  have produced := evaluatePrim_producer interp m f yielding
  generalize evaluatePrim interp m f yielding = result at produced ⊢
  cases produced with
  | step => exact stepFrame_front interp m f yielding
  | finalizer exit => exact finalizerOr_front interp m f yielding exit
  | action thunk action => exact withFiber_front interp m f yielding action
  | racePark race park =>
    unfold registerRace
    split
    · exact .nil
    · exact .registers (before := []) (after := []) race yielding (fun _ member => nomatch member)
        (fun _ member => nomatch member)
  | sync => exact .one trivial
  | asyncImmediate => exact .one trivial
  | _ => exact .nil

theorem exitScoped_front (root : NativeEff) (m : NativeMachine) (f : NFiber) (yielding : Bool)
    (exit : ExitV) : Front (exitScoped root m f yielding exit).nested := by
  unfold exitScoped
  dsimp only
  split
  · split
    · exact .nil
    · split <;> exact .nil
  · exact evaluatePrim_front _ m f yielding

/-- **A native evaluation nests a front.** -/
theorem evaluateNative_front (root : NativeEff) (table : RowTable) (m : NativeMachine) (f : NFiber)
    (yielding : Bool) : Front (evaluateNative root m f yielding table).nested := by
  unfold evaluateNative
  split
  · split
    · exact .nil
    · exact evaluatePrim_front _ m f yielding
  · exact exitScoped_front root m f yielding _
  · exact exitScoped_front root m f yielding _
  · exact evaluatePrim_front _ m f yielding

theorem iteration_front (root : NativeEff) (table : RowTable) (interp : NInterp)
    (m : NativeMachine) (f : NFiber) (yielding : Bool) :
    Front (iteration (evaluator := evaluatorFor root table) interp m f yielding).nested := by
  unfold iteration
  dsimp only
  split <;> exact evaluateNative_front root table _ _ _

/-! ## One command -/

/-- **What a command leaves**: nothing where the machine halts; an evaluation's front, from the loop
and a delivery; quiet commands; the next target of a race's cancel; a launch's three commands; or an
exit's observers, the clearing of its fiber and the due drain. -/
inductive Emitted (command : QCommand) (rest : List QCommand) : List QCommand → Prop
  | halted : Emitted command rest []
  | front {commands : List QCommand} (id : FiberId) (yielding : Bool) :
      command = .loop id yielding ∨ command = .deliver id yielding → Front commands →
        Emitted command rest (commands ++ rest)
  | quiet {commands : List QCommand} : (∀ c ∈ commands, Quiet c) →
      Emitted command rest (commands ++ rest)
  | cancels {commands : List QCommand} (race : Nat) (host : FiberId) (yielding : Bool)
      (remaining visited : List FiberId) : command = .raceCancel race host yielding remaining visited →
        (∀ c ∈ commands, Plain c) → Emitted command rest (commands ++ rest)
  | launched (race : Nat) (child : FiberId) : command = .launch race →
      Emitted command rest (.evaluate child :: .enrollRace race child :: .launch race :: rest)
  | exited {observers : List QCommand} (id : FiberId) (exit : ExitV) : command = .finish id exit →
      (∀ c ∈ observers, Quiet c) → Emitted command rest (observers ++ [.exitDone id, .drainDue] ++ rest)

variable {command : QCommand} {rest : List QCommand}

/-- The queue alone. -/
theorem Emitted.none : Emitted command rest rest :=
  .quiet (commands := []) (fun _ member => nomatch member)

/-- One quiet command before the queue. -/
theorem Emitted.one {next : QCommand} (quiet : Quiet next) : Emitted command rest (next :: rest) :=
  .quiet (commands := [next]) (fun _ member => List.mem_singleton.mp member ▸ quiet)

theorem evaluates_quiet {commands : List QCommand}
    (evaluates : ∀ c ∈ commands, ∃ target, c = .evaluate target) : ∀ c ∈ commands, Quiet c := by
  intro c member
  obtain ⟨target, rfl⟩ := evaluates c member
  exact trivial

theorem settleOutcome_emitted {id : FiberId} {yielding : Bool} (it : NIteration)
    (evaluates : command = .loop id yielding ∨ command = .deliver id yielding)
    (front : Front it.nested) : Emitted command rest (settleOutcome id rest it).2 := by
  have more (next : QCommand) (plain : Plain next) :
      Emitted command rest (it.nested ++ [next] ++ rest) :=
    .front id yielding evaluates (front.append (fun _ member => List.mem_singleton.mp member ▸ plain))
  unfold settleOutcome
  split
  · exact more _ trivial
  · exact more _ trivial
  · split
    · exact more _ trivial
    · exact .front id yielding evaluates front
  · exact .front id yielding evaluates front
  · exact more _ trivial
  · exact .halted

theorem settle_emitted {id : FiberId} {yielding : Bool} (it : NIteration)
    (evaluates : command = .loop id yielding ∨ command = .deliver id yielding)
    (front : Front it.nested) : Emitted command rest (settle id rest it).2 := by
  unfold settle
  split
  · exact settleOutcome_emitted it evaluates front
  · dsimp only
    split
    · exact .halted
    · exact settleOutcome_emitted _ evaluates (front.prepend fun c member =>
        (evaluates_quiet (RunMachine.applyFiberEdits_shape _ _).2 c member).plain)

theorem fireObserver_quiet (interp : NInterp) (m : NativeMachine) (id : FiberId) (exit : ExitV)
    (observer : Observer) : ∀ c ∈ (fireObserver interp id exit (m, []) observer).2, Quiet c := by
  intro c member
  rcases Edits.observer_commands interp Quiet id exit (m, []) observer (fun _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial) c
    member with old | quiet
  · cases old
  · exact quiet

theorem drainOwed_quiet (m : NativeMachine) (due : List (Owed NCode)) :
    ∀ c ∈ (drainOwed m due).2, Quiet c := by
  induction due generalizing m with
  | nil => exact fun _ member => nomatch member
  | cons first later ih =>
    unfold drainOwed
    split
    · intro c member
      rcases List.mem_cons.mp member with rfl | old
      · exact trivial
      · exact ih m c old
    · exact ih _

/-- **One native command leaves one of the six shapes.** -/
@[semantics "reactive-scheduling"]
theorem driveStep_emitted (root : NativeEff) (table : RowTable) (interp : NInterp)
    (m : NativeMachine) (command : QCommand) (rest : List QCommand) :
    Emitted command rest
      (driveStep (evaluator := evaluatorFor root table) interp m command rest).2 := by
  cases command with
  | loop id yielding =>
    simp only [driveStep]
    split
    · exact .none
    · exact settle_emitted _ (.inl rfl) (iteration_front root table interp m _ yielding)
  | deliver id yielding =>
    simp only [driveStep]
    split
    · exact .none
    · exact settle_emitted _ (.inr rfl) (evaluateNative_front root table m _ yielding)
  | launch race =>
    simp only [driveStep]
    split
    · exact .none
    · split
      · exact .none
      · split
        · exact .none
        · split
          · exact .none
          · exact .launched race _ rfl
  | enrollRace race child =>
    simp only [driveStep]
    split
    · split
      · exact .quiet (fireObserver_quiet interp _ child _ _)
      · exact .none
    · exact .none
  | registrationDone race yielding =>
    simp only [driveStep]
    split
    · exact .none
    · split
      · exact .none
      · split
        · exact .one trivial
        · simp only [settle, settleOutcome]
          split
          · exact .one trivial
          · exact .none
  | afterInterrupt | closeParAwait =>
    simp only [driveStep]
    split
    · exact .none
    · exact .one trivial
  | interruptTarget target who extra =>
    simp only [driveStep]
    split
    · exact .none
    · apply Emitted.quiet
      split
      · exact fun _ member => List.mem_singleton.mp member ▸ trivial
      · exact fun _ member => nomatch member
  | raceCancel race host yielding remaining visited =>
    have next (following : QCommand) (plain : Plain following) :
        Emitted (.raceCancel race host yielding remaining visited) rest (following :: rest) :=
      .cancels (commands := [following]) race host yielding remaining visited rfl
        (fun _ member => List.mem_singleton.mp member ▸ plain)
    simp only [driveStep]
    split
    · exact next _ trivial
    · split
      · exact next _ trivial
      · split
        · exact .cancels (commands := [_, _]) race host yielding _ visited rfl
            (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
              Plain, and_self])
        · exact next _ trivial
  | observe id exit observer => exact .quiet (fireObserver_quiet interp m id exit observer)
  | link mode scope target who extra =>
    exact .quiet (evaluates_quiet (RunMachine.applyFiberEdits_shape _ _).2)
  | finish id exit =>
    simp only [driveStep]
    split
    · exact .none
    · rename_i f found
      have named : f.id = id := of_decide_eq_true (List.find?_some (p := fun g : NFiber =>
        decide (g.id = id)) found)
      unfold exitFiber
      split
      · exact .one trivial
      · unfold exitFiber.exitStore
        dsimp only
        split
        · exact .one trivial
        · refine named ▸ Emitted.exited f.id exit (named ▸ rfl) ?_
          intro c member
          obtain ⟨observer, _, rfl⟩ := List.mem_map.mp member
          exact trivial
  | drainDue => exact .quiet (drainOwed_quiet _ _)
  | evaluate id =>
    simp only [driveStep]
    split
    · exact .none
    · split
      · exact .none
      · exact .one trivial
  | resume id token answer =>
    simp only [driveStep]
    split
    · exact .none
    · split
      · split
        · exact .one trivial
        · exact .none
      · exact .none
  | trackChild | exitDone | wake =>
    simp only [driveStep]
    repeat' split
    all_goals exact .none

end Effect4.Program.Moves
