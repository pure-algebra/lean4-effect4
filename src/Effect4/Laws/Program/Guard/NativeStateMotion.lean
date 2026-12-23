import Effect4.Laws.Program.Interference
import Effect4.Laws.Program.Guard.NativeState

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace Effect4.Program.Guard.NativeStateMotion
open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Guard

theorem modify_nextId (m : NativeMachine) (fiber : FiberId) (update : NFiber → NFiber) :
    (m.modify fiber update).nextId = m.nextId := by
  unfold RunMachine.modify
  split <;> rfl

theorem evaluateNative_nextId (p : NativeEff) (table : RowTable) (m : NativeMachine)
    (f : NFiber) (yielding : Bool) :
    m.nextId ≤ (evaluateNative p m f yielding table).machine.nextId :=
  (Moves.evaluateNative_interferes p table m f yielding).nextId

theorem iteration_nextId (p : NativeEff) (table : RowTable) (m : NativeMachine)
    (f : NFiber) (yielding : Bool) :
    letI := evaluatorFor p table
    m.nextId ≤ (iteration (interpOf p table) m f yielding).machine.nextId :=
  (Moves.iteration_interferes p table (interpOf p table) m f yielding).nextId

end Effect4.Program.Guard.NativeStateMotion
