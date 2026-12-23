import Effect4.Laws.Program.Parking
import Effect4.Laws.Program.Guard.Core
import Effect4.Laws.Program.Guard.Interruption
import Effect4.Laws.Program.Guard.DeferredCause
import Effect4.Laws.Program.Guard.FrameOwned

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Effect4.Program.Guard.ReturnFields
open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Guard
abbrev NInterp := RunInterp EffName EffThunk Val Err Defect FiberId Ann Ctx Stores
abbrev NAction := WithFiberAction EffName EffThunk Val Err Defect FiberId Ann Ctx

theorem evaluateNative_running (p : NativeEff) (table : RowTable)
    (m : NativeMachine) (f : NFiber) (yielding : Bool) :
    (evaluateNative p m f yielding table).fiber.running =
      f.running :=
  (Moves.evaluateNative_footprint p table m f yielding).running

theorem iteration_running (p : NativeEff) (table : RowTable)
    (m : NativeMachine) (f : NFiber) (yielding : Bool) :
    letI := evaluatorFor p table
    (iteration (interpOf p table) m f yielding).fiber.running =
      f.running :=
  (Moves.iteration_footprint p table (interpOf p table) m f yielding).running

/-- The shared classification retains the existing guard pending judgment.
Consumer: every evaluator-level pending chain below. -/
theorem parking_pending {m : NativeMachine} {f : NFiber} {it : Moves.ParkIter}
    (held : Moves.Parking m f it) (park : f.parked = .notParked) (pending : f.pending = []) :
    PendingShape it.fiber := by
  cases held with
  | kept hp hn _ _ => simp only [PendingShape, hp, park, hn, pending]
  | installed wait _ _ hp hn _ _ =>
    simp only [PendingShape, hp]
    exact ⟨wait, hn.trans (by rw [pending]; rfl), rfl⟩

theorem evaluateNative_pending (p : NativeEff) (table : RowTable)
    (m : NativeMachine) (f : NFiber) (yielding : Bool) (park : f.parked = .notParked) (hp : f.pending = []) :
    PendingShape (evaluateNative p m f yielding table).fiber :=
  parking_pending (Moves.evaluateNative_parking p table m f yielding) park hp

theorem runloopTop_parked (f : NFiber) : (runloopTop f).parked = f.parked := by
  unfold runloopTop
  split <;> rfl

theorem iteration_pending (p : NativeEff) (table : RowTable)
    (m : NativeMachine) (f : NFiber) (yielding : Bool)
    (park : f.parked = .notParked) (pending : f.pending = []) :
    letI := evaluatorFor p table
    PendingShape (iteration (interpOf p table) m f yielding).fiber :=
  parking_pending (Moves.iteration_parking p table (interpOf p table) m f yielding) park pending

abbrev NIter := Iter EffName EffThunk Val Err Defect FiberId Ann Ctx Stores
/-- Only a parked or stuck result may carry a park into `settle`. -/
def ReadyOutcome (it : NIter) : Prop :=
  match it.outcome with
  | .parked | .stuck _ => True
  | _ => it.fiber.parked = .notParked

/-- The installed-park outcome clause discharges the existing ready judgment. -/
theorem parking_ready {m : NativeMachine} {f : NFiber} {it : Moves.ParkIter}
    (held : Moves.Parking m f it) (park : f.parked = .notParked) : ReadyOutcome it := by
  cases held with
  | kept hp _ _ _ =>
    cases outcome : it.outcome <;> simp only [ReadyOutcome, outcome]
    all_goals exact hp.trans park
  | installed _ _ _ _ _ _ outcome =>
    rcases outcome with parked | ⟨why, stuck⟩
    · simp only [ReadyOutcome, parked]
    · simp only [ReadyOutcome, stuck]

theorem evaluateNative_ready (p : NativeEff) (table : RowTable)
    (m : NativeMachine) (f : NFiber) (yielding : Bool) (park : f.parked = .notParked) :
    ReadyOutcome (evaluateNative p m f yielding table) :=
  parking_ready (Moves.evaluateNative_parking p table m f yielding) park

theorem iteration_ready (p : NativeEff) (table : RowTable)
    (m : NativeMachine) (f : NFiber) (yielding : Bool) (park : f.parked = .notParked) :
    letI := evaluatorFor p table
    ReadyOutcome (iteration (interpOf p table) m f yielding) :=
  parking_ready (Moves.iteration_parking p table (interpOf p table) m f yielding) park

/-- A park installed by one evaluation uses exactly the input machine's next token. -/
def FreshPark (m : NativeMachine) (it : NIter) : Prop :=
  ∀ token, it.fiber.parked = .withGuard token →
    token = m.nextToken ∧ token < it.machine.nextToken

theorem freshPark_unparked (m : NativeMachine) (it : NIter)
    (park : it.fiber.parked = .notParked) : FreshPark m it := by
  intro token hp
  rw [park] at hp
  cases hp

theorem freshPark_minted {m : NativeMachine} {it : NIter}
    (park : it.fiber.parked = .withGuard m.nextToken)
    (bound : m.nextToken < it.machine.nextToken) : FreshPark m it := by
  intro token hp
  have ht : m.nextToken = token := Parked.withGuard.inj (park.symm.trans hp)
  exact ⟨ht.symm, ht ▸ bound⟩

/-- The same classification exposes the minted token and its current bound. -/
theorem parking_fresh {m : NativeMachine} {f : NFiber} {it : Moves.ParkIter}
    (held : Moves.Parking m f it) (park : f.parked = .notParked) : FreshPark m it := by
  cases held with
  | kept hp _ _ _ => exact freshPark_unparked m it (hp.trans park)
  | installed wait token fresh hp _ _ _ =>
    exact freshPark_minted (hp.trans (congrArg Parked.withGuard token)) fresh

theorem evaluateNative_freshPark (p : NativeEff) (table : RowTable)
    (m : NativeMachine) (f : NFiber) (yielding : Bool) (park : f.parked = .notParked) :
    FreshPark m (evaluateNative p m f yielding table) :=
  parking_fresh (Moves.evaluateNative_parking p table m f yielding) park

theorem iteration_freshPark (p : NativeEff) (table : RowTable)
    (m : NativeMachine) (f : NFiber) (yielding : Bool) (park : f.parked = .notParked) :
    letI := evaluatorFor p table
    FreshPark m (iteration (interpOf p table) m f yielding) :=
  parking_fresh (Moves.iteration_parking p table (interpOf p table) m f yielding) park

end Effect4.Program.Guard.ReturnFields
