import Effect4.Laws.Program.Guard.NativeState
import Effect4.Laws.Program.Guard.Settle

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
namespace Effect4.Program.Guard.NativeStateLinks
open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Guard
open Effect4.Program.Guard.NativeState
abbrev NInterp := RunInterp EffName EffThunk Val Err Defect FiberId Ann Ctx Stores

/-- Forward facts needed to carry command authority and outstanding guards
across local evaluation. An interrupt may replace the target's request. -/
structure Links (m n : NativeMachine) : Prop where
  controls : CommandControlsPreserved m n
  races : RaceHostsPreserved m n
  requests : ∀ fiber token request, requestOf m fiber token = some request →
    requestOf n fiber token = some request ∨ InterruptedAt n fiber
  interrupted : ∀ fiber, InterruptedAt m fiber → InterruptedAt n fiber

/-- The shared other-fiber edit word retains a request or records interruption.
Consumer: the native Links reader and its addressed-message instance. -/
theorem otherEdits_request {f g : NFiber} (word : Moves.OtherEdits f g)
    {token : Nat} {request : NativeOp × Val}
    (park : f.parked = .withGuard token) (code : externalRequest f.frame.current = some request) :
    (g.parked = .withGuard token ∧ externalRequest g.frame.current = some request) ∨ Interrupted g := by
  induction word with
  | refl => exact Or.inl ⟨park, code⟩
  | tail prior edit ih =>
    rcases ih with kept | interrupted
    · cases edit with
      | observe => exact Or.inl kept
      | filterObservers => exact Or.inl kept
      | interruptCause fresh => exact Or.inr (interruptWithCause_interrupted fresh _)
    · exact Or.inr (Settle.otherEdit_interrupted edit interrupted)

/-- The shared native lookup relation carries the Guard request observation.
Race-host transport stays an explicit input of this reader. -/
theorem Links.of_lookup {m n : NativeMachine} (changes : Moves.InterferesWithLookup m n)
    (races : RaceHostsPreserved m n) : Links m n := by
  constructor
  · constructor
    · intro id f found running park
      obtain ⟨g, seen, word⟩ := changes.lookup id f found
      have fields := word.controls (Or.inl running)
      exact ⟨g, seen, fields.2.2.2 running, fields.2.1.trans park, fields.1, fun empty => word.stack.trans empty⟩
    · intro id f found exited
      obtain ⟨g, seen, word⟩ := changes.lookup id f found
      exact ⟨g, seen, word.exit ▸ exited⟩
  · exact races
  · intro id token request offered
    obtain ⟨f, found, park, code⟩ := requestOf_shape offered
    obtain ⟨g, seen, word⟩ := changes.lookup id f found
    rcases otherEdits_request word park code with ⟨park, code⟩ | interrupted
    · left
      unfold requestOf
      rw [seen]
      simp only [Option.bind_some, park, guard, pure, bind, ↓reduceIte]
      exact code
    · exact Or.inr ⟨g, seen, interrupted⟩
  · rintro id ⟨f, found, interrupted⟩
    obtain ⟨g, seen, word⟩ := changes.lookup id f found
    exact ⟨g, seen, Settle.otherEdits_interrupted word interrupted⟩

theorem Links.fiberEdits (edits : List (FiberEdit Err Defect FiberId Ann)) (m : NativeMachine) :
    Links m (applyFiberEdits edits m).1 :=
  .of_lookup (Moves.InterferesWithLookup.fiberEdits edits m)
    (races_same (by rw [(RunMachine.applyFiberEdits_shape edits m).1]))

/-! ## One evaluation

The births give the fiber half (`Births.interference`). The race table gains a fresh race, or one
race starts its registration, or it is unchanged. -/

theorem countdownEdits_races (interp : NInterp) (m : NativeMachine) (f : NFiber)
    (targets : List FiberId) (resume : Resume EffName) (failFast : Bool) :
    (countdownParkEdits interp m f targets resume failFast).1.races = m.races := by
  unfold countdownParkEdits
  dsimp only
  split <;> rfl

theorem registerRace_hosts (m : NativeMachine) (f : NFiber) (yielding : Bool) (id : Nat) :
    RaceHostsPreserved m (registerRace m f yielding id).machine := by
  unfold registerRace
  split
  · exact races_same rfl
  · rename_i race found
    exact raceHostsPreserved_updateRace (race := race)
      (by simpa only [race_id_of_lookup found] using found) { race with registering := true } rfl rfl

theorem withFiber_hosts (interp : NInterp) (m : NativeMachine) (f : NFiber) (yielding : Bool)
    (action : NAction) :
    RaceHostsPreserved m (evaluatePrim.withFiber interp m f yielding action).machine := by
  cases action with
  | raceAll entrants site => exact raceHostsPreserved_append m [_]
  | raceAllFirst entrants site => exact raceHostsPreserved_append m [_]
  | _ => exact races_same (FrameOwned.withFiber_races interp m f yielding _
      (fun _ _ same => nomatch same) (fun _ _ same => nomatch same))

/-- **An evaluation keeps each race's host.** -/
theorem evaluatePrim_hosts (interp : NInterp) (m : NativeMachine) (f : NFiber) (yielding : Bool) :
    RaceHostsPreserved m (evaluatePrim interp m f yielding).machine := by
  have produced := Moves.evaluatePrim_producer interp m f yielding
  generalize evaluatePrim interp m f yielding = result at produced ⊢
  cases produced with
  | step =>
    unfold evaluatePrim.stepFrame evaluatePrim.finishFrame
    dsimp only
    split <;> exact races_same rfl
  | finalizer exit =>
    unfold evaluatePrim.finalizerOr evaluatePrim.stepFrame evaluatePrim.finishFrame
    dsimp only
    repeat' split
    all_goals exact races_same rfl
  | action thunk action => exact withFiber_hosts interp m f yielding action
  | racePark race park => exact registerRace_hosts m f yielding race
  | countdownPark targets next returned waiting edits park counted =>
    have same := countdownEdits_races interp m f targets .exitsValue false
    rw [counted] at same
    exact races_same same
  | _ => exact races_same rfl

theorem exitScoped_hosts (p : NativeEff) (m : NativeMachine) (f : NFiber) (yielding : Bool)
    (exit : ExitV) : RaceHostsPreserved m (exitScoped p m f yielding exit).machine := by
  unfold exitScoped
  dsimp only
  split
  · split
    · exact races_same rfl
    · rename_i _ program _
      cases program <;> exact races_same rfl
  · exact evaluatePrim_hosts _ _ _ _

theorem evaluateNative_links (p : NativeEff) (table : RowTable) (m : NativeMachine)
    (f : NFiber) (yielding : Bool) :
    Links m (evaluateNative p m f yielding table).machine := by
  refine .of_lookup (Moves.evaluateNative_interference p table m f yielding) ?_
  unfold evaluateNative
  split
  · split
    · exact races_same rfl
    · exact evaluatePrim_hosts _ _ _ _
  · exact exitScoped_hosts _ _ _ _ _
  · exact exitScoped_hosts _ _ _ _ _
  · exact evaluatePrim_hosts _ _ _ _

theorem iteration_links (p : NativeEff) (table : RowTable) (m : NativeMachine)
    (f : NFiber) (yielding : Bool) :
    letI := evaluatorFor p table
    Links m (iteration (interpOf p table) m f yielding).machine := by
  letI := evaluatorFor p table
  refine .of_lookup (Moves.iteration_interference p table (interpOf p table) m f yielding) ?_
  unfold iteration
  dsimp only
  split
  · rename_i it injected
    unfold injectYield at injected
    split at injected
    · cases injected
      exact (evaluateNative_links p table (m.emit _) _ _).races
    · cases injected
  · exact (evaluateNative_links p table m _ yielding).races

end Effect4.Program.Guard.NativeStateLinks
