import Effect4.Laws.Machine.FinalizerStep
import Effect4.Laws.Machine.Approximation

/-!
# Finalizer credits on the fiber machine

Concept: scope-lifetime-finalization, R11, at most one start per registration.
The run events that start and register a chosen finalizer, and the bound on them (`Funded`).
Both finalizer routes count as a start: the frame machine's, and a reified finalizer program's.
Consumer: the finalizer ledger (`Laws/Machine/FinalizerBookkeeping.lean`).
It establishes neither source-use uniqueness nor log-writer provenance or progress.
-/

set_option autoImplicit false

namespace Effect4.Machine.FinalizerCredits

universe u v
variable {ν σ : Type u} {β : Type v} {ε δ ι α χ : Type u} {St : Type (max u v)}

/-- Both finalizer execution routes record one selected start. -/
def runStarted (choose : ν → Bool) : RunEvent ν σ β ε δ ι α χ → Bool
  | .frame _ event => started choose event
  | .finalizerProgram _ name _ => choose name
  | _ => false

/-- A pushed `onExit` frame records one selected registration. -/
def runRegistered (choose : ν → Bool) : RunEvent ν σ β ε δ ι α χ → Bool
  | .frame _ event => registered choose event
  | _ => false

/-- The run event wrapper retains the frame's start count. -/
theorem frame_starts (choose : ν → Bool) (id : FiberId)
    (events : List (FrameEvent ν σ β ε δ ι α)) :
    (events.map (RunEvent.frame (χ := χ) id)).countP (runStarted choose) =
      events.countP (started choose) := by
  simp only [List.countP_map, Function.comp_def, runStarted]

/-- The run event wrapper retains the frame's registration count. -/
theorem frame_registrations (choose : ν → Bool) (id : FiberId)
    (events : List (FrameEvent ν σ β ε δ ι α)) :
    (events.map (RunEvent.frame (χ := χ) id)).countP (runRegistered choose) =
      events.countP (registered choose) := by
  simp only [List.countP_map, Function.comp_def, runRegistered]

/-- The credits held by one actual fiber. -/
def fiberCredits (choose : ν → Bool) (fiber : RunFiber ν σ β ε δ ι α χ) : Nat :=
  stack choose fiber.frame.stack

/-- Starts and remaining stack credits are bounded by recorded registrations. -/
def Funded (choose : ν → Bool) (m : RunMachine ν σ β ε δ ι α χ St) : Prop :=
  m.trace.countP (runStarted choose) + (m.fibers.map (fiberCredits choose)).sum ≤
    m.trace.countP (runRegistered choose)

end Effect4.Machine.FinalizerCredits
