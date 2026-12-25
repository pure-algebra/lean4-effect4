import Effect4.Laws.Program.Registration.Book
import Effect4.Laws.Program.Footprint

/-!
# One frame move keeps the book balanced

`Balanced` says that a fiber's open registrations are the `onExit` frames of its stack, in order.
Each step and each pop of the frame machine keeps it. The events of one fiber are quiet for every
other fiber.

Placement (`AGENTS.md`, five points):

1. Concept `scope-lifetime-finalization` (concept 3 of `docs/core/semantics.md`), R11.
2. Question: a step of the claim `finalizer-registration-once`. Consumer: `move_balanced`.
3. Reach: every step and pop of one fiber's frame machine, at every interpretation.
4. Does not establish: anything of a command, or of a second fiber.
5. Unlocks: the balance of every labelled move in `Registration/Command.lean`.
-/

set_option autoImplicit false

namespace Effect4.Program.Registration
open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Moves

/-- **A fiber's book is balanced**: the registrations still open are the `onExit` frames of its
stack, in order. -/
def Balanced (id : FiberId) (word : List REvent) (stack : List NCode) : Prop :=
  ∃ live spent lost, Book id word live [] spent lost ∧ live.map Prod.snd = exits stack

theorem Book.quiets {id : FiberId} {word : List REvent} {live turn : List (Nat × EffName × Bool)}
    {spent : List (Nat × Nat)} {lost : List Nat} (book : Book id word live turn spent lost)
    (events : List REvent) (quiet : ∀ e ∈ events, Quiet id e) :
    Book id (word ++ events) live turn spent lost := by
  induction events generalizing word with
  | nil => rw [List.append_nil]; exact book
  | cons e rest ih =>
    have next := ih (book.quiet (quiet e (List.mem_cons_self ..)))
      fun x h => quiet x (List.mem_cons_of_mem _ h)
    rwa [List.append_assoc] at next

theorem Balanced.quiets {id : FiberId} {word : List REvent} {stack : List NCode}
    (held : Balanced id word stack) (events : List REvent) (quiet : ∀ e ∈ events, Quiet id e) :
    Balanced id (word ++ events) stack := by
  obtain ⟨live, spent, lost, book, same⟩ := held
  exact ⟨live, spent, lost, book.quiets events quiet, same⟩

theorem administrative_quiet (id : FiberId) {event : REvent} (h : administrative event = true) :
    Quiet id event := by
  cases event with
  | frame | finalizerProgram => cases h
  | _ => exact ⟨rfl, rfl, rfl⟩

/-- An event of another fiber is quiet. -/
theorem other_quiet {id owner : FiberId} (other : owner ≠ id) (event : NEvent) :
    Quiet id (.frame owner event) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold startedBy; split
    · rename_i h; cases h; exact ite_eq_right other
    · rename_i h; cases h
    · rfl
  · unfold registeredBy; split
    · rename_i h; cases h; exact ite_eq_right other
    · rfl
  · unfold removedBy; split
    · rename_i h; cases h; exact ite_eq_right other
    · rfl

theorem popping_cases (event : NEvent) (pops : popping event = true) :
    (∃ body name flag, event = .popped (.onExit body name flag)) ∨
      exits (FrameEvent.poppedFrames [event]) = [] ∧ ∀ id owner, Quiet id (.frame owner event) := by
  cases event with
  | popped frame =>
    cases frame with
    | onExit body name flag => exact .inl ⟨body, name, flag, rfl⟩
    | _ => exact .inr ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  | ranContAll | substituted | deferred => exact .inr ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  | pushed | ranFinalizer | yielded => cases pops

theorem exits_popped_cons (event : NEvent) (rest : List NEvent) :
    exits (FrameEvent.poppedFrames (event :: rest)) =
      exits (FrameEvent.poppedFrames [event]) ++ exits (FrameEvent.poppedFrames rest) := by
  rw [← exits_append]
  exact congrArg exits (List.filterMap_append (l := [event]))

theorem removed_here (id : FiberId) (body : NCode) (name : EffName) (flag : Bool) :
    removedBy id (.frame id (.popped (.onExit body name flag))) = some (name, flag) :=
  ite_eq_left rfl

/-- The pops of frames that may leave with no start. -/
theorem Book.pops {id : FiberId} (events : List NEvent) :
    ∀ {word : List REvent} {live : List (Nat × EffName × Bool)} {spent : List (Nat × Nat)}
      {lost : List Nat} {rest : List (EffName × Bool)}, Book id word live [] spent lost →
      events.all popping = true →
      (∀ e ∈ exits (FrameEvent.poppedFrames events), e.2 = true ∨ ClosesRegion e.1) →
      live.map Prod.snd = exits (FrameEvent.poppedFrames events) ++ rest →
      ∃ live' lost', Book id (word ++ events.map (.frame id)) live' [] spent lost' ∧
        live'.map Prod.snd = rest := by
  induction events with
  | nil =>
    intro word live spent lost rest book _ _ same
    exact ⟨live, lost, by rw [List.map_nil, List.append_nil]; exact book, same⟩
  | cons event events ih =>
    intro word live spent lost rest book pops may same
    have parts := Bool.and_eq_true_iff.mp (List.all_cons ▸ pops)
    rw [exits_popped_cons] at may same
    have assoc : word ++ (event :: events).map (.frame id) =
        (word ++ [.frame id event]) ++ events.map (.frame id) := by
      rw [List.append_assoc]; rfl
    rw [assoc]
    rcases popping_cases event parts.1 with ⟨body, name, flag, rfl⟩ | ⟨none_, quiet⟩
    · cases live with
      | nil => cases same
      | cons head live =>
        obtain ⟨place, frame⟩ := head
        rw [List.map_cons] at same
        have heads := List.cons.inj same
        cases heads.1
        exact ih ((book.remove (removed_here id body name flag)).lose
          (may (name, flag) (List.mem_cons_self ..))) parts.2
          (fun e h => may e (List.mem_append_right _ h)) heads.2
    · rw [none_, List.nil_append] at may same
      exact ih (book.quiet (quiet id id)) parts.2 may same

/-- The pops up to the frame that answers, and its start. -/
theorem Book.answers {id : FiberId} {name : EffName} {flag : Bool} {start : REvent}
    (started : startedBy id start = some name) (events : List NEvent) :
    ∀ {word : List REvent} {live : List (Nat × EffName × Bool)} {spent : List (Nat × Nat)}
      {lost : List Nat} {skipped rest : List (EffName × Bool)}, Book id word live [] spent lost →
      events.all popping = true →
      exits (FrameEvent.poppedFrames events) = skipped ++ [(name, flag)] →
      (∀ e ∈ skipped, e.2 = true) → live.map Prod.snd = skipped ++ [(name, flag)] ++ rest →
      ∃ live' spent' lost', Book id (word ++ (events.map (.frame id) ++ [start]))
          live' [] spent' lost' ∧
        live'.map Prod.snd = rest := by
  induction events with
  | nil => intro _ _ _ _ skipped _ _ _ last; cases skipped <;> cases last
  | cons event events ih =>
    intro word live spent lost skipped rest book pops last flags same
    have parts := Bool.and_eq_true_iff.mp (List.all_cons ▸ pops)
    rw [exits_popped_cons] at last
    have assoc : word ++ ((event :: events).map (.frame id) ++ [start]) =
        (word ++ [.frame id event]) ++ (events.map (.frame id) ++ [start]) := by
      rw [List.append_assoc]; rfl
    rw [assoc]
    rcases popping_cases event parts.1 with ⟨body, name', flag', rfl⟩ | ⟨none_, quiet⟩
    · cases live with
      | nil => cases skipped <;> cases same
      | cons head live =>
        obtain ⟨place, frame⟩ := head
        rw [List.map_cons] at same
        cases skipped with
        | nil =>
          have heads := List.cons.inj last
          cases heads.1
          have tops := List.cons.inj same
          cases tops.1
          have silent : ∀ e ∈ events.map (RunEvent.frame id), Quiet id e := by
            intro e member
            obtain ⟨x, inside, rfl⟩ := List.mem_map.mp member
            rcases popping_cases x (List.all_eq_true.mp parts.2 x inside) with ⟨b, n, g, rfl⟩ | h
            · have here : (n, g) ∈ exits (FrameEvent.poppedFrames events) :=
                List.mem_filterMap.mpr ⟨_, List.mem_filterMap.mpr ⟨_, inside, rfl⟩, rfl⟩
              rw [show exits (FrameEvent.poppedFrames events) = [] from heads.2] at here
              cases here
            · exact h.2 id id
          have done_ := ((book.remove (removed_here id body name flag)).quiets _ silent).start
              started
          rw [List.append_assoc] at done_
          exact ⟨live, _, lost, done_, tops.2⟩
        | cons first skipped =>
          have heads := List.cons.inj last
          have tops := List.cons.inj same
          have own := heads.1.trans tops.1.symm
          cases own
          have set_ := flags (name', flag') (heads.1 ▸ List.mem_cons_self ..)
          exact ih ((book.remove (removed_here id body name' flag')).lose (.inl set_)) parts.2
            heads.2 (fun e h => flags e (List.mem_cons_of_mem _ h)) tops.2
    · rw [none_, List.nil_append] at last
      exact ih (book.quiet (quiet id id)) parts.2 last flags same

/-- A pushed frame that is no `onExit` frame makes no registration. -/
theorem pushed_quiet (id : FiberId) {frames : List NCode} (none_ : exits frames = []) :
    ∀ e ∈ (frames.map FrameEvent.pushed).map (RunEvent.frame id), Quiet id e := by
  intro e member
  obtain ⟨x, inside, rfl⟩ := List.mem_map.mp member
  obtain ⟨frame, inFrames, rfl⟩ := List.mem_map.mp inside
  cases frame with
  | onExit body name flag =>
    have here : (name, flag) ∈ exits frames := List.mem_filterMap.mpr ⟨.onExit body name flag,
        inFrames, rfl⟩
    rw [none_] at here
    cases here
  | _ => exact ⟨rfl, rfl, rfl⟩

theorem armA_pushes (interp : NPrim) (frame : NCode) (value : Val) (provided : Option ExitV)
    {next : NCode} {pushed : List NCode} (arm : frame.armA interp value provided = some (next,
        pushed)) :
    exits pushed = [] := by
  cases frame with
  | whileLoop | iterator =>
    unfold Prim.armA at arm
    dsimp only at arm
    split at arm <;> cases arm <;> rfl
  | _ => unfold Prim.armA at arm; cases arm <;> rfl

theorem armE_pushes (interp : NPrim) (frame : NCode) (cause : CauseV) (provided : Option ExitV)
    {next : NCode} {pushed : List NCode} (arm : frame.armE interp cause provided = some (next,
        pushed)) :
    exits pushed = [] := by
  cases frame <;> unfold Prim.armE at arm <;> cases arm <;> rfl

/-- A pop that no `onExit` frame answers. -/
theorem Balanced.pop {id : FiberId} {word : List REvent} {stack : List NCode}
    (held : Balanced id word stack) {pop : FramePop EffName EffThunk Val Err Defect FiberId Ann}
    (shape : Popped stack pop ∧ FrameEvent.poppedFrames pop.events = pop.popped)
    (may : ∀ body name flag, pop.answer = .frame (.onExit body name flag) → ClosesRegion name) :
    Balanced id (word ++ pop.events.map (.frame id)) pop.fiber.stack := by
  obtain ⟨live, spent, lost, book, same⟩ := held
  obtain ⟨⟨⟨skipped, flags, last⟩, stays, quiet⟩, events⟩ := shape
  have both : ∀ e ∈ exits (FrameEvent.poppedFrames pop.events), e.2 = true ∨ ClosesRegion e.1 := by
    intro e member
    rw [events, last] at member
    rcases List.mem_append.mp member with h | h
    · exact .inl (flags e h)
    · cases found : pop.answer with
      | frame frame =>
        rw [found] at h
        cases frame with
        | onExit body name flag => cases List.mem_singleton.mp h; exact .inr (may body name flag
            found)
        | _ => cases h
      | _ => rw [found] at h; cases h
  obtain ⟨live', lost', book', same'⟩ := book.pops pop.events quiet both
    (by rw [events, same]; exact stays)
  exact ⟨live', spent, lost', book', same'⟩

/-- A pop that an `onExit` frame answers, then that frame's start. -/
theorem Balanced.start {id : FiberId} {word : List REvent} {stack : List NCode}
    (held : Balanced id word stack) {pop : FramePop EffName EffThunk Val Err Defect FiberId Ann}
    (shape : Popped stack pop ∧ FrameEvent.poppedFrames pop.events = pop.popped)
    {body : NCode} {name : EffName} {flag : Bool} (answer : pop.answer = .frame (.onExit body name
        flag))
    {event : REvent} (started : startedBy id event = some name) :
    Balanced id (word ++ (pop.events.map (.frame id) ++ [event])) pop.fiber.stack := by
  obtain ⟨live, spent, lost, book, same⟩ := held
  obtain ⟨⟨⟨skipped, flags, last⟩, stays, quiet⟩, events⟩ := shape
  rw [answer] at last
  obtain ⟨live', spent', lost', book', same'⟩ := book.answers started pop.events quiet
    (events ▸ last) flags (by rw [same, stays, last]; rfl)
  exact ⟨live', spent', lost', book', same'⟩

/-- A pop, the arm of the frame that answers it, and what that arm pushes. -/
theorem Balanced.resume {id : FiberId} {word : List REvent} {stack : List NCode}
    (held : Balanced id word stack) {pop : FramePop EffName EffThunk Val Err Defect FiberId Ann}
    (shape : Popped stack pop ∧ FrameEvent.poppedFrames pop.events = pop.popped)
    {frame : NCode} (answer : pop.answer = .frame frame) (exit : ExitV) {pushed : List NCode}
    (plain : exits pushed = []) :
    Balanced id (word ++ (pop.events ++ frame.finalizerEvents exit ++
      pushed.map FrameEvent.pushed).map (.frame id)) (pushed ++ pop.fiber.stack) := by
  have arm : Balanced id (word ++ (pop.events ++ frame.finalizerEvents exit).map (.frame id))
      pop.fiber.stack := by
    cases frame with
    | onExit body name flag =>
      rw [List.map_append]
      exact held.start shape answer (event := .frame id (.ranFinalizer name exit)) (ite_eq_left rfl)
    | _ =>
      rw [Prim.finalizerEvents, List.append_nil]
      exact held.pop shape fun _ _ _ h => nomatch answer.symm.trans h
  obtain ⟨live, spent, lost, book, same⟩ := arm.quiets _ (pushed_quiet id plain)
  refine ⟨live, spent, lost, ?_, by rw [same, exits_append, plain, List.nil_append]⟩
  rwa [List.append_assoc, ← List.map_append] at book

theorem resumeValue_balanced (interp : NPrim) (f : NFrame) (value : Val) (provided : Option ExitV)
    {id : FiberId} {word : List REvent} (held : Balanced id word f.stack) :
    let result := f.resumeValue interp value provided
    Balanced id (word ++ result.2.map (.frame id)) (match result.1 with
      | .running g => g.stack
      | .finished _ => []) := by
  have shape := getCont_popped f .contA false none
  unfold FrameFiber.resumeValue
  split
  · rename_i answer
    have done_ := (held.pop shape fun _ _ _ h => nomatch answer.symm.trans h).quiets
      [.frame id (.yielded (provided.getD (.success value)))]
      (fun e h => by cases List.mem_singleton.mp h; exact ⟨rfl, rfl, rfl⟩)
    rw [FrameFiber.getCont_unanswered_stack f .contA false none answer, List.append_assoc] at done_
    dsimp only
    rw [List.map_append]; exact done_
  · rename_i cause answer
    exact held.pop shape fun _ _ _ h => nomatch answer.symm.trans h
  · rename_i next answer
    exact held.pop shape fun _ _ _ h => nomatch answer.symm.trans h
  · rename_i frame answer
    have has := FrameFiber.getCont_answer_hasArm f .contA false frame answer
    split
    · rename_i next pushed arm
      exact held.resume shape answer _ (armA_pushes interp frame value provided arm)
    · rename_i none_
      rw [← Prim.armA_isSome interp frame value provided, none_] at has
      cases has

theorem resumeCause_balanced (interp : NPrim) (f : NFrame) (cause : CauseV)
    (provided : Option ExitV)
    {id : FiberId} {word : List REvent} (held : Balanced id word f.stack) :
    let result := f.resumeCause interp cause provided
    Balanced id (word ++ result.2.map (.frame id)) (match result.1 with
      | .running g => g.stack
      | .finished _ => []) := by
  have shape := getCont_popped f .contE true (some cause)
  unfold FrameFiber.resumeCause
  dsimp only
  split
  · rename_i answer
    have done_ := (held.pop shape fun _ _ _ h => nomatch answer.symm.trans h).quiets
      [.frame id (.yielded ((f.getCont .contE true (some cause)).deliveredExit
        (provided.getD (.failure cause))))]
      (fun e h => by cases List.mem_singleton.mp h; exact ⟨rfl, rfl, rfl⟩)
    rw [FrameFiber.getCont_unanswered_stack f .contE true (some cause) answer,
        List.append_assoc] at done_
    dsimp only
    rw [List.map_append]; exact done_
  · rename_i cause answer
    exact held.pop shape fun _ _ _ h => nomatch answer.symm.trans h
  · rename_i next answer
    exact held.pop shape fun _ _ _ h => nomatch answer.symm.trans h
  · rename_i frame answer
    have has := FrameFiber.getCont_answer_hasArm f .contE true frame
      ((FrameFiber.getCont_answer_cause f .contE true (some cause)).symm.trans answer)
    split
    · rename_i next pushed arm
      exact held.resume shape answer _ (armE_pushes interp frame _ _ arm)
    · rename_i none_
      rw [← Prim.armE_isSome interp frame _ _, none_] at has
      cases has

/-- **One step of the frame machine balances the book.** -/
theorem step_balanced (interp : NPrim) (f : NFrame) {id : FiberId} {word : List REvent}
    (held : Balanced id word f.stack) :
    let result := f.step interp
    Balanced id (word ++ result.2.map (.frame id)) (match result.1 with
      | .running g => g.stack
      | .finished _ => []) := by
  have push (frame : NCode) (plain : exits [frame] = []) :
      Balanced id (word ++ [.frame id (.pushed frame)]) (frame :: f.stack) := by
    obtain ⟨live, spent, lost, book, same⟩ := held.quiets _ (pushed_quiet id plain)
    refine ⟨live, spent, lost, book, ?_⟩
    change _ = exits ([frame] ++ f.stack)
    rw [exits_append, plain]; exact same
  have still : Balanced id (word ++ []) f.stack := by rw [List.append_nil]; exact held
  unfold FrameFiber.step
  split
  · exact resumeValue_balanced interp f _ _ held
  · exact resumeCause_balanced interp f _ _ held
  · exact resumeValue_balanced interp f _ _ held
  · exact still
  · exact still
  · exact still
  · split
    · rename_i next pushed arm
      obtain ⟨live, spent, lost, book, same⟩ :=
        held.quiets _ (pushed_quiet id (armA_pushes interp _ _ _ arm))
      exact ⟨live, spent, lost, book, by
        rw [exits_append, armA_pushes interp _ _ _ arm, List.nil_append]; exact same⟩
    · exact still
  · exact push _ rfl
  · exact push _ rfl
  · exact push _ rfl
  · exact push _ rfl
  · exact push _ rfl
  · rename_i body name flag _
    obtain ⟨live, spent, lost, book, same⟩ := held
    exact ⟨_, spent, lost, book.register (event := .frame id (.pushed (.onExit body name flag)))
      (ite_eq_left rfl), congrArg ((name, flag) :: ·) same⟩
  · exact still
  · exact still
  · exact still
  · exact still
  · split
    · exact push _ rfl
    · exact still

end Effect4.Program.Registration
