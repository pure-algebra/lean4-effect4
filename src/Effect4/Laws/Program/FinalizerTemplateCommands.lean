import Effect4.Laws.Program.FinalizerSourceCommands
import Effect4.Laws.Machine.AnswerFlowRun

/-!
Concept: scope-lifetime-finalization, R11.
Question: the full source annotation serves once_placed_outside_census.
Consumer: the full source configuration through the existing decision lift.
The common answer-flow command theorem carries current and saved templates.
Race programs, scope captures and terminal replies remain explicit premises.
This local theorem establishes no history bound or release custody.
-/
set_option autoImplicit false
namespace Effect4.Program.FinalizerSource
open Effect4 Effect4.Machine Effect4.Program

/-- The native wait exposes a terminal exit or a represented park. -/
theorem await_template (root : NativeEff) (q : List Nat) (table : RowTable)
    (machine : NativeMachine) (kind : ParkKind) :
    TemplateAt q (awaitCode (interpOf root table) machine kind) := by
  apply awaitCode_closed (interpOf root table) (TemplateAt q)
  · intro exit mode
    cases exit <;> cases mode <;> trivial
  · intro kind
    trivial

end Effect4.Program.FinalizerSource
