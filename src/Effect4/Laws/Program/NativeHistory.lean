import Effect4.Laws.Program.NativeCommands
import Effect4.Laws.Program.CodeClosure.ConfigurationHistory
import Effect4.Laws.Run.Frame

/-!
Concept: store-typing R4, serving `HeapSites.heap_sites_keep`.
The existing decision lift carries the actual drained task snapshot.
The history endpoint applies to controls at arbitrary command and compile budgets.
-/
set_option autoImplicit false
namespace Effect4.Program.SourceScope
open Effect4 Effect4.Machine Effect4.Program Effect4.Run

/-- Draining returns the owned task snapshot and an empty dispatcher. -/
theorem dispatcher_drain_at (root : NativeEff) (dispatcher : SourceDispatcher)
    (held : DispatcherAt root dispatcher) :
    TasksAt root dispatcher.drain.1 ∧ DispatcherAt root dispatcher.drain.2 :=
  CodeClosure.Configuration.dispatcher_drain_at (configurationModel root) dispatcher held

/-- The clock emits only a native completion and retains scope captures. -/
theorem clock_at (root : NativeEff) (table : RowTable) (millis : ClockMillis) (state : Stores)
    (held : ScopesAt root state.scopes) :
    ScopesAt root ((interpOf root table).clockStep millis state).2.scopes ∧
      ∀ owed ∈ ((interpOf root table).clockStep millis state).1, CodeAt root owed.code ∧ TerminalReply owed.code := by
  refine ⟨held, ?_⟩
  intro owed member
  rw [Option.mem_def] at member
  obtain ⟨completion, _, eq⟩ := Option.map_eq_some_iff.mp member
  rw [← eq]
  exact owed_completion_at root completion

/-- A queued task's actual command list retains its resume code. -/
theorem task_commands_at (root : NativeEff) (task : SourceTask) (held : TaskAt root task) :
    CommandsAt root (taskCmds task) :=
  CodeClosure.Configuration.task_commands_at (configurationModel root) task held

/-- Source ownership follows the actual native decision lift, including drained snapshots. -/
theorem decision_lift_at (root : NativeEff) (fragment : Fragment root) (table : RowTable) :
    letI := evaluatorFor root table
    Lift.DecisionLift Lift.unitOrder (interpOf root table)
      (fun _ m => ConfigurationAt root m) (fun _ _ cmds => CommandsAt root cmds)
      (fun _ _ tasks => TasksAt root tasks) (fun _ _ d => IsControl d) :=
  CodeClosure.Configuration.decision_lift (configurationModel root) root table
    (command_facts root fragment table) IsControl (clock_at root table)
    (by intro m id token answer owned refused; exact False.elim refused)

/-- The actual load starts with its source root and no saved callback or task. -/
theorem load_at (root : NativeEff) (fragment : Fragment root) (compileFuel : Nat) :
    ConfigurationAt root (Api.load root compileFuel) := by
  refine ⟨?_, ?_, ?_⟩
  · intro fiber member
    rw [List.mem_singleton.mp member]
    apply fiber_make_at
    exact resolve_scoped root fragment (rootPoint compileFuel) rfl
  · intro race member; cases member
  · intro scope member; cases member

end Effect4.Program.SourceScope
