import Effect4.Laws.Program.NativeActionFlow
import Effect4.Laws.Machine.WriterActions
import Effect4.Laws.Machine.DispatcherPredicate

/-!
Concept: store-typing R4 and scope-lifetime-finalization R11.
Question: initialized crew actions retain stored answer paths and seed their actual new children.
Reach: every native action, with old rows read at the supplied post-operation world.
Limit: the caller supplies store transport and the broad class of each launched program.
Consumer: the shared initialized driver and NativeActionFlow's returned parent result.
-/
set_option autoImplicit false
namespace Effect4.Program.SourceScope
open Effect4 Effect4.Machine Effect4.Program

/-- Appending an actual child retains old rows and seeds its empty saved stack. -/
theorem spawn_rows_at (interp : RunInterp EffName EffThunk Val Err Defect FiberId Ann Ctx Stores) (P : NCode → Prop)
    (G : SourceFiber → Prop)
    (m : NativeMachine) (parent : SourceFiber) (program : NCode)
    (options : Supervision.ForkOptions) (site : List Nat)
    (floor : Nat) (lower : floor ≤ m.nextId)
    (held : ∀ row ∈ m.fibers, G row) (owned : P program)
    (seed : ∀ id, floor ≤ id.value → ∀ program flag budget context, P program →
      G (RunFiber.make id program flag budget context : SourceFiber)) :
    ∀ row ∈ (spawn interp m parent program options site).1.fibers, G row := by
  intro row member
  rcases List.mem_append.mp member with old | new
  · exact held row old
  · rw [List.mem_singleton.mp new]
    exact seed _ lower _ _ _ _ owned

/-- Actual starts retain stored rows and enqueue only their explicit child-start task. -/
theorem start_rows_dispatcher (G : SourceFiber → Prop) (T : SourceTask → Prop)
    (m : NativeMachine) (parent : SourceFiber) (child : FiberId) (immediate : Bool)
    (held : ∀ row ∈ m.fibers, G row) (tasks : DispatcherPredicate.All T parent.dispatcher)
    (childTask : T (.start child)) :
    (∀ row ∈ (start m parent child immediate).1.fibers, G row) ∧
      DispatcherPredicate.All T (start m parent child immediate).2.1.dispatcher := by
  cases immediate with
  | false => exact ⟨held, DispatcherPredicate.enqueue T parent.dispatcher 0 (.start child) tasks childTask⟩
  | true => exact ⟨held, tasks⟩

/-- A parallel close composes the actual child allocations under one row predicate. -/
theorem fork_finalizer_rows_at (interp : RunInterp EffName EffThunk Val Err Defect FiberId Ann Ctx Stores) (P : NCode → Prop)
    (G : SourceFiber → Prop)
    (m : NativeMachine) (parent : SourceFiber) (programs : List NCode)
    (floor : Nat) (lower : floor ≤ m.nextId)
    (held : ∀ row ∈ m.fibers, G row) (owned : ∀ program ∈ programs, P program)
    (seed : ∀ id, floor ≤ id.value → ∀ program flag budget context, P program →
      G (RunFiber.make id program flag budget context : SourceFiber)) :
    ∀ row ∈ (forkFinalizers interp m parent programs).1.fibers, G row := by
  induction programs generalizing m with
  | nil => exact held
  | cons first rest ih =>
    have grows : floor ≤ (spawn interp m parent first ⟨true, true, .inherit⟩ []).1.nextId := by
      change floor ≤ m.nextId + 1
      omega
    exact ih _ grows (spawn_rows_at interp P G m parent first ⟨true, true, .inherit⟩ [] floor lower held
      (owned first (.head _)) seed) (fun program member => owned program (.tail _ member))

/-- A countdown plan changes neither stored rows nor its actor's dispatcher tasks. -/
theorem countdown_rows_dispatcher (interp : RunInterp EffName EffThunk Val Err Defect FiberId Ann Ctx Stores)
    (G : SourceFiber → Prop) (T : SourceTask → Prop)
    (m : NativeMachine) (parent : SourceFiber) (targets : List FiberId) (resume : Resume EffName)
    (fast : Bool) (held : ∀ row ∈ m.fibers, G row) (tasks : DispatcherPredicate.All T parent.dispatcher) :
    (∀ row ∈ (countdownParkEdits interp m parent targets resume fast).1.fibers, G row) ∧
      DispatcherPredicate.All T (countdownParkEdits interp m parent targets resume fast).2.1.dispatcher := by
  unfold countdownParkEdits
  dsimp only
  split <;> exact ⟨held, tasks⟩

/-- Mask bodies remain on the parent; only child program slots require a birth certificate. -/
def ChildProgramsWith (races parallel : Prop) (P : NCode → Prop) : NAction → Prop :=
  ActionProgramsWith races parallel (fun role code => match role with
    | .maskBody => True
    | .forkBody | .entrantBody => P code)

/-- Actual actions retain stored rows and the actor's supplied scheduler task profile. -/
theorem with_fiber_rows_dispatcher_at {races parallel : Prop} (root : NativeEff) (view) (table : RowTable)
    (P : NCode → Prop) (G : SourceFiber → Prop) (T : SourceTask → Prop)
    (m : NativeMachine) (parent : SourceFiber) (yielding : Bool) (action : NAction)
    (floor : Nat) (lower : floor ≤ m.nextId)
    (held : ∀ row ∈ m.fibers, G row)
    (source : ChildProgramsWith races parallel P action)
    (seed : ∀ id, floor ≤ id.value → ∀ program flag budget context, P program →
      G (RunFiber.make id program flag budget context : SourceFiber))
    (tasks : DispatcherPredicate.All T parent.dispatcher) (starts : ∀ child, T (.start child)) :
    (∀ row ∈ (evaluatePrim.withFiber (interpAt root view table) m parent yielding action).machine.fibers, G row) ∧
      DispatcherPredicate.All T (evaluatePrim.withFiber (interpAt root view table) m parent yielding action).fiber.dispatcher := by
  cases action
  case fork program options site =>
    let before := if options.daemon then m else {m with middlewareInstalled := true}
    have beforeHeld : ∀ row ∈ before.fibers, G row := by
      unfold before
      split <;> exact held
    have beforeLower : floor ≤ before.nextId := by
      unfold before
      split <;> exact lower
    exact start_rows_dispatcher G T _ _ _ options.startImmediately
      (spawn_rows_at (interpAt root view table) P G before parent program options site floor beforeLower beforeHeld source seed) tasks (starts _)
  case forkIn program options scope site =>
    exact start_rows_dispatcher G T _ _ _ options.startImmediately
      (spawn_rows_at (interpAt root view table) P G m parent program {options with daemon := true} site floor lower held source seed) tasks (starts _)
  case forkScoped program options site =>
    simp only [evaluatePrim.withFiber]
    split
    · exact start_rows_dispatcher G T _ _ _ options.startImmediately
        (spawn_rows_at (interpAt root view table) P G m parent program {options with daemon := true} site floor lower held source seed) tasks (starts _)
    · exact ⟨held, tasks⟩
  case runIn target scope =>
    refine ⟨?_, tasks⟩
    change ∀ row ∈ (linkScopeEdits (interpAt root view table) m .fiberRunIn scope target
      (some target) ReasonAnnotations.empty).1.fibers, G row
    rw [WriterWeights.link_plan_rows]
    exact held
  case awaitAll targets => exact countdown_rows_dispatcher _ G T m parent targets .exitsValue false held tasks
  case awaitAllFailFast targets => exact countdown_rows_dispatcher _ G T m parent targets .exitsValue true held tasks
  case awaitNewChildren snapshot => exact countdown_rows_dispatcher _ G T m parent _ .void false held tasks
  case closePar programs => exact ⟨fork_finalizer_rows_at _ P G m parent programs floor lower held source.1 seed, tasks⟩
  case interruptAs target owner =>
    simp only [evaluatePrim.withFiber, evaluatePrim.interruptAs]
    split <;> exact ⟨held, tasks⟩
  case ambientScope =>
    simp only [evaluatePrim.withFiber]
    split <;> exact ⟨held, tasks⟩
  case interruptScoped target =>
    simp only [evaluatePrim.withFiber]
    split <;> exact ⟨held, tasks⟩
  case setInterruptible body flag => cases flag <;> exact ⟨held, tasks⟩
  case closeScope scope exit =>
    simp only [evaluatePrim.withFiber]
    split <;> exact ⟨held, tasks⟩
  case cancelRace race =>
    simp only [evaluatePrim.withFiber]
    split <;> exact ⟨held, tasks⟩
  all_goals exact ⟨held, tasks⟩

end Effect4.Program.SourceScope
