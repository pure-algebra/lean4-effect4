import Effect4.Laws.Program.StackRegion
import Effect4.Laws.Program.ReleaseCustody.CommandStacks

/-!
Concept: scope-lifetime-finalization, R11.
Question: evaluator installation protects queued stacks for Execution.history.
Reach: every actual native evaluator and iteration, inspecting existing fiber rows.
Limit: stack transport alone establishes neither funding nor complete command closure.
Unlock: GuardQueue transports pending administrative overwrite obligations.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Effect4.Program.ReleaseCustody.NativeStacks
open Effect4 Effect4.Machine Effect4.Program
open Effect4.Program.ReleaseCustody.CommandStacks
abbrev Interp := RunInterp EffName EffThunk Val Err Defect FiberId Ann Ctx Stores
abbrev Action := WithFiberAction EffName EffThunk Val Err Defect FiberId Ann Ctx
abbrev Fiber := Moves.NFiber

/-- The shared forward classification gives exact stored-stack transport.
Consumer: every native evaluator interface below. -/
theorem lookup_links {before after : NativeMachine} (held : Moves.LookupEdits before after) :
    StackLinks before after := by
  intro id fiber found
  obtain ⟨next, seen, edits⟩ := held id fiber found
  exact ⟨next, seen, Moves.OtherEdits.stack edits⟩

/-- Recording an interrupt retains the stored target stack; consumer: interruptAs. -/
theorem interrupt_links (root : NativeEff) (table : RowTable) (m : NativeMachine) (f : Fiber)
    (y : Bool) (target who : FiberId) :
    StackLinks m (evaluatePrim.interruptAs (interpAt root m.completedExits table) m f y target who).machine :=
  lookup_links (Moves.withFiber_interference (interpAt root m.completedExits table) m f y (.interruptAs target who)).lookup

/-- Actual native evaluation preserves every old stored stack until settle installs its local fiber. -/
theorem native_links (root : NativeEff) (table : RowTable) (m : NativeMachine) (f : Fiber) (y : Bool) :
    StackLinks m (evaluateNative root m f y table).machine :=
  lookup_links (Moves.evaluateNative_interference root table m f y).lookup

/-- Counted iteration and forced yield retain every old stored stack for queue ownership transport. -/
theorem iteration_links (root : NativeEff) (table : RowTable) (m : NativeMachine) (f : Fiber) (y : Bool) :
    StackLinks m (iteration (evaluator := evaluatorFor root table) (interpOf root table) m f y).machine :=
  lookup_links (Moves.iteration_interference root table (interpOf root table) m f y).lookup

end Effect4.Program.ReleaseCustody.NativeStacks
