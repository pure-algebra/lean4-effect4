import Effect4.Laws.Machine.PopTrace
import Effect4.Laws.Machine.MaskRuns
import Effect4.Laws.Auto.RuleSets

/-!
# The `onExit` frames that one pop removes

The frames that leave the stack in one pop are a prefix of it (`getCont_popped`). All but the last
were skipped, and only an interruptible finalizer is skipped. The last is the frame that answers.

Placement (`AGENTS.md`, five points):

1. Concept `scope-lifetime-finalization` (concept 3 of `docs/core/semantics.md`), R11.
2. Question: a step of the claim `finalizer-registration-once`. Consumer: `step_balanced`.
3. Reach: the frame machine at every code type, demand and pending cause.
4. Does not establish: that the frame that answers starts its finalizer.
5. Unlocks: a stack reading of the pop events in `Registration/Step.lean`.
-/

set_option autoImplicit false

namespace Effect4.Program.Registration
open Effect4 Effect4.Machine

/-! ## The `onExit` frames of a pop -/
section Frames
universe u v
variable {ν σ : Type u} {β : Type v} {ε δ ι α : Type u}

/-- The `onExit` frames of a list, in order: each finalizer with its frame's flag. -/
def exits (frames : List (Prim ν σ β ε δ ι α)) : List (ν × Bool) :=
  frames.filterMap fun | .onExit _ name flag => some (name, flag) | _ => none

theorem exits_append (a b : List (Prim ν σ β ε δ ι α)) : exits (a ++ b) = exits a ++ exits b :=
  List.filterMap_append

/-- The frame that answered a pop. -/
def answered : ContAnswer ν σ β ε δ ι α → List (Prim ν σ β ε δ ι α)
  | .frame frame => [frame]
  | _ => []

/-- An event that a pop alone records: it starts nothing and pushes nothing. -/
def popping : FrameEvent ν σ β ε δ ι α → Bool
  | .popped _ | .ranContAll _ | .substituted _ | .deferred _ => true
  | _ => false

theorem passEvents_popping (frame : Prim ν σ β ε δ ι α)
    (replacement : Option (Prim ν σ β ε δ ι α)) :
    (frame.passEvents replacement).all popping = true := by
  unfold Prim.passEvents
  split
  · split <;> rfl
  · rfl

variable [DecidableEq ε] [DecidableEq δ] [DecidableEq ι] [DecidableEq α]

omit [DecidableEq ε] [DecidableEq δ] [DecidableEq ι] [DecidableEq α] in
/-- An `onExit` frame answers with itself, at every arm. -/
theorem answerOf_exits (frame : Prim ν σ β ε δ ι α) (demand : Arm)
    (fiber : FrameFiber ν σ β ε δ ι α) :
    match frame.answerOf demand (frame.ensure fiber).2 with
    | some answer => exits (answered answer) = exits [frame] ∧ answer ≠ .empty
    | none => exits [frame] = [] := by
  cases frame with
  | onExit body name flag =>
    rw [Prim.ensure_onExit_no_replacement]
    cases demand <;> exact ⟨rfl, fun h => nomatch h⟩
  | _ =>
    split
    · rename_i answer found
      unfold Prim.answerOf at found
      split at found
      · cases found; exact ⟨rfl, fun h => nomatch h⟩
      · split at found
        · cases found; exact ⟨rfl, fun h => nomatch h⟩
        · cases found
    · rfl

omit [DecidableEq ε] [DecidableEq δ] [DecidableEq ι] [DecidableEq α] in
/-- A frame that masks its fiber is not skipped, so a skipped `onExit` frame has its flag set. -/
theorem skipped_exits (frame : Prim ν σ β ε δ ι α) (fiber : FrameFiber ν σ β ε δ ι α)
    (skipped : (frame.ensure fiber).1.interrupted = true) : ∀ e ∈ exits [frame], e.2 = true := by
  cases frame with
  | onExit body name flag =>
    intro e member
    cases List.mem_singleton.mp member
    cases flag with
    | true => rfl
    | false =>
      unfold Prim.ensure FrameFiber.interrupted at skipped
      cases open_ : fiber.interruptible with
      | true => simp only [open_, Bool.not_false, Bool.and_self, ↓reduceIte, Bool.false_and,
          Bool.false_eq_true] at skipped
      | false => simp only [open_, Bool.not_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte] at skipped
  | _ => intro e member; cases member

theorem passes_exits {frame : Prim ν σ β ε δ ι α} {demand : Arm} {skip : Bool}
    {fiber : FrameFiber ν σ β ε δ ι α} {before after : Option (Cause ε δ ι α)}
    (passed : PopTrace.Passes demand skip frame fiber before after) :
    ∀ e ∈ exits [frame], e.2 = true := by
  rcases passed with ⟨missing, _⟩ | ⟨_, _, skipped, _⟩
  · have none_ := answerOf_exits frame demand fiber
    rw [missing] at none_
    rw [none_]
    exact fun _ member => nomatch member
  · exact skipped_exits frame fiber (Bool.and_eq_true_iff.mp skipped).2

/-- The frame that a hook pushes is a mask. Its pop leaves no `onExit` frame. -/
theorem drain_exits (demand : Arm) (skip : Bool) (frame : Prim ν σ β ε δ ι α)
    (fiber : FrameFiber ν σ β ε δ ι α) (cause : Option (Cause ε δ ι α)) (empty : fiber.stack = []) :
    let drained := FrameFiber.passPushed demand skip (frame.ensure fiber).1 cause
    exits drained.popped = [] ∧ exits (answered drained.answer) = [] ∧ drained.fiber.stack = [] ∧
      drained.events.all popping = true := by
  have scratch := PopTrace.drain_empty demand skip frame fiber empty
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases FrameFiber.ensure_stack_cases frame fiber with kept | ⟨pushed, _, _⟩
    · unfold FrameFiber.passPushed; rw [kept, empty]; rfl
    · unfold FrameFiber.passPushed; rw [pushed, empty]; rfl
  · rcases FrameFiber.ensure_stack_cases frame fiber with kept | ⟨pushed, _, _⟩
    · unfold FrameFiber.passPushed; rw [kept, empty]; rfl
    · unfold FrameFiber.passPushed
      rw [pushed, empty]
      have own := answerOf_exits (.setInterruptible true)
          demand {(frame.ensure fiber).1 with stack := []}
      dsimp only
      split
      · rename_i answer found
        rw [found] at own
        split
        · rfl
        · exact own.1
      · rfl
  · rw [FrameFiber.passPushed_fiber_cause]; exact scratch
  · unfold FrameFiber.passPushed
    split
    · rfl
    · exact passEvents_popping _ _

/-- **What a pop does to the `onExit` frames.** Each one that it removes was skipped with its flag
set, or it answers and is the last one removed. The rest stay in place. -/
structure Popped (before : List (Prim ν σ β ε δ ι α)) (pop : FramePop ν σ β ε δ ι α) : Prop where
  last : ∃ skipped, (∀ e ∈ skipped, e.2 = true) ∧
    exits pop.popped = skipped ++ exits (answered pop.answer)
  rest : exits before = exits pop.popped ++ exits pop.fiber.stack
  quiet : pop.events.all popping = true

theorem Popped.of_trace {demand : Arm} {skip : Bool} {frames : List (Prim ν σ β ε δ ι α)}
    {fiber : FrameFiber ν σ β ε δ ι α} {cause : Option (Cause ε δ ι α)}
    {parts : List (Prim ν σ β ε δ ι α × List (Prim ν σ β ε δ ι α))}
    {suffix : List (Prim ν σ β ε δ ι α)} {pop : FramePop ν σ β ε δ ι α}
    (trace : PopTrace.Trace demand skip frames fiber cause parts suffix pop)
    (empty : fiber.stack = []) : Popped frames pop := by
  induction trace with
  | nil => exact ⟨⟨[], (fun _ h => nomatch h), rfl⟩, by rw [empty]; rfl, rfl⟩
  | selected frame rest fiber cause answer chosen kept =>
    have own := answerOf_exits frame demand fiber
    rw [chosen] at own
    refine ⟨⟨[], (fun _ h => nomatch h), own.1.symm⟩, ?_, passEvents_popping _ _⟩
    have hook : exits (frame.ensure fiber).1.stack = [] := by
      rcases FrameFiber.ensure_stack_cases frame fiber with same | ⟨pushed, _, _⟩
      · rw [same, empty]; rfl
      · rw [pushed, empty]; rfl
    change exits ([frame] ++ rest) = exits [frame] ++ exits ((frame.ensure fiber).1.stack ++ rest)
    rw [exits_append, exits_append, hook, List.nil_append]
  | continued frame rest fiber before after parts suffix tail passed answer next ih =>
    have hook := drain_exits demand skip frame fiber after empty
    obtain ⟨⟨skipped, flags, last⟩, stays, quiet⟩ := ih hook.2.2.1
    simp only [FrameFiber.passOn, FrameFiber.joinPushed, answer]
    refine ⟨⟨exits [frame] ++ skipped, ?_, ?_⟩, ?_, ?_⟩
    · intro e member
      rcases List.mem_append.mp member with here | there
      · exact passes_exits passed e here
      · exact flags e there
    · change exits ([frame] ++ (_ ++ _)) = _
      rw [exits_append, exits_append, hook.1, List.nil_append, last, List.append_assoc]
    · change exits ([frame] ++ rest) = exits ([frame] ++ (_ ++ _)) ++ _
      rw [exits_append, exits_append, exits_append, hook.1, List.nil_append, stays,
        List.append_assoc]
    · rw [List.all_append, List.all_append, passEvents_popping, hook.2.2.2, quiet]; rfl
  | hooked frame rest fiber before after tail passed answer =>
    have hook := drain_exits demand skip frame fiber after empty
    unfold FrameFiber.passOn FrameFiber.joinPushed
    split
    · rename_i none_; exact absurd none_ answer
    · refine ⟨⟨exits [frame], passes_exits passed, ?_⟩, ?_, ?_⟩
      · change exits ([frame] ++ _) = _
        rw [exits_append, hook.1, hook.2.1]
      · change exits ([frame] ++ rest) = exits ([frame] ++ _) ++ exits (_ ++ rest)
        rw [exits_append, exits_append, exits_append, hook.1, hook.2.2.1, List.append_nil]
        rfl
      · change (_ ++ _ : List _).all popping = true
        rw [List.all_append, passEvents_popping, hook.2.2.2]; rfl

/-- The fiber's own pop, with the events that it records. -/
theorem getCont_popped (fiber : FrameFiber ν σ β ε δ ι α) (demand : Arm) (skip : Bool)
    (cause : Option (Cause ε δ ι α)) :
    Popped fiber.stack (fiber.getCont demand skip cause) ∧
      FrameEvent.poppedFrames (fiber.getCont demand skip cause).events =
        (fiber.getCont demand skip cause).popped := by
  rcases PopTrace.getCont_spec fiber demand skip cause with ⟨_, same⟩ | ⟨_, parts, suffix, trace, _⟩
  · rw [same]
    exact ⟨⟨⟨[], (fun _ h => nomatch h), rfl⟩, rfl, rfl⟩, rfl⟩
  · exact ⟨.of_trace trace rfl, trace.events.trans trace.popped.symm⟩

end Frames
end Effect4.Program.Registration
