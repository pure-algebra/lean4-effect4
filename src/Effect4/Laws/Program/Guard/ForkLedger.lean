import Effect4.Laws.Machine.ForkLedgerInvariant
import Effect4.Laws.Program.Guard.Core
import Effect4.Laws.Program.Interference

/-! The four ledger lookup facts on raw native decision prefixes. No reference evaluator
or M6 instance is claimed. All command cases and all eight outside-loop edits are covered. -/
set_option autoImplicit false

namespace Effect4.Machine.ForkLedger.Invariant
open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Guard

theorem load_ok (p : NativeEff) (compileFuel : Nat) : Ok (Api.load p compileFuel) := by
  change ViewOk [Api.root] [] 1
  refine ⟨List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
    List.nodup_nil, ?_, (fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
  intro id hm
  have hid : id = Api.root := List.mem_singleton.mp hm
  subst id
  exact Nat.zero_lt_succ 0

namespace Native

abbrev NInterp := RunInterp EffName EffThunk Val Err Defect FiberId Ann Ctx Stores
abbrev NCmd := Cmd EffName EffThunk Val Err Defect FiberId Ann
abbrev NIter := Iter EffName EffThunk Val Err Defect FiberId Ann Ctx Stores

/-- **Births keep the allocation view**: each takes the counter's next id, with its own record.
Consumers: the native evaluation and the scope link. -/
theorem births_ok {m n : NativeMachine} (births : Moves.Births m n) (h : Ok m) : Ok n := by
  obtain ⟨born, rows, next, forks⟩ := births
  unfold Ok at h ⊢
  rw [rows, next, forks, List.map_append]
  generalize m.fibers.map (·.id) = ids at h ⊢
  generalize m.forks.map (·.child) = children at h ⊢
  generalize m.nextId = counter at h ⊢
  clear rows next forks
  induction born generalizing ids children counter with
  | nil => simpa only [Moves.birthRows, List.map_nil, List.append_nil, List.length_nil, Nat.add_zero] using h
  | cons birth rest ih =>
    have grown := ih _ _ _ h.spawn
    have named : (birth.fiber ⟨counter⟩).id = ⟨counter⟩ := rfl
    simpa only [Moves.birthRows, List.map_cons, named, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_assoc, Nat.add_comm 1] using grown

theorem linkScope_ok (interp : NInterp) (m : NativeMachine) (mode : Supervision.ScopeMode)
    (scope : Nat) (target : FiberId) (who : Option FiberId) (extra : ReasonAnnotations Ann)
    (h : Ok m) : Ok (linkScope interp m mode scope target who extra).1 :=
  fiberEdits_ok _ (births_ok (.linkScopeEdits interp m mode scope target who extra) h)

theorem interruptEach_ok (interp : NInterp) (who : FiberId) (extra : ReasonAnnotations Ann)
    (targets : List FiberId) (acc : NativeMachine × List NCmd) (h : Ok acc.1) :
    Ok (interruptEach interp who extra targets acc).1 := by
  unfold interruptEach
  induction targets generalizing acc with
  | nil => exact h
  | cons target rest ih =>
    rw [List.foldl_cons]
    split
    · exact ih acc h
    · exact ih _ (emit_ok (update_ok h _) _)

theorem interruptEach_result_ok (interp : NInterp) (who : FiberId)
    (extra : ReasonAnnotations Ann) (targets : List FiberId)
    (acc : NativeMachine × List NCmd) (after : NativeMachine) (nested : List NCmd)
    (h : Ok acc.1) (step : interruptEach interp who extra targets acc = (after, nested)) :
    Ok after := by
  have kept := interruptEach_ok interp who extra targets acc h
  rw [step] at kept
  exact kept

theorem evaluateNative_ok (p : NativeEff) (table : RowTable) (m : NativeMachine)
    (f : NFiber) (yielding : Bool) (h : Ok m) :
    Ok (Effect4.Program.evaluateNative p m f yielding table).machine :=
  births_ok (Moves.evaluateNative_births p table m f yielding) h

theorem iteration_ok (p : NativeEff) (table : RowTable) (m : NativeMachine)
    (f : NFiber) (yielding : Bool) (h : Ok m) :
    letI := evaluatorFor p table
    Ok (Effect4.Machine.iteration (interpOf p table) m f yielding).machine :=
  births_ok (Moves.iteration_births p table (interpOf p table) m f yielding) h

theorem exitFiber_ok (interp : NInterp) (m : NativeMachine) (f : NFiber)
    (exit : ExitV) (h : Ok m) : Ok (exitFiber interp m f exit).1 := by
  unfold exitFiber exitFiber.exitInterruptChildren exitFiber.exitStore
  repeat' split
  all_goals aesop (rule_sets := [Effect4.StepInv])

theorem fireObserver_ok (interp : NInterp) (fiber : FiberId) (exit : ExitV)
    (acc : NativeMachine × List NCmd) (observer : Observer) (h : Ok acc.1) :
    Ok (fireObserver interp fiber exit acc observer).1 := by
  cases observer <;> simp only [fireObserver]
  all_goals repeat' split
  all_goals dsimp (failIfUnchanged := false) only at *
  all_goals
    aesop (config := {enableSimp := false}) (rule_sets := [Effect4.StepInv])
      (add safe apply [interruptEach_ok, fiberEdit_ok, emit_ok, update_ok, modify_ok, updateRace_ok, halt_ok])
      (add safe forward [interruptEach_result_ok])

/-- All 18 command constructors; no command is abstracted into an extra premise. -/
theorem driveStep_ok (p : NativeEff) (table : RowTable) (m : NativeMachine)
    (cmd : NCmd) (rest : List NCmd) (h : Ok m) :
    letI := evaluatorFor p table
    Ok (Effect4.Machine.driveStep (interpOf p table) m cmd rest).1 := by
  letI := evaluatorFor p table
  cases cmd <;> simp only [Effect4.Machine.driveStep]
  all_goals repeat' split
  all_goals
    aesop (rule_sets := [Effect4.StepInv])
      (add safe apply [iteration_ok, evaluateNative_ok, fireObserver_ok,
        linkScope_ok, launchEntrant_ok, settle_ok, exitFiber_ok, drainOwed_ok])

theorem steppedBy_ok (p : NativeEff) (table : RowTable) (fuel : Nat)
    (m : NativeMachine) (decision : NativeDecision) (h : Ok m) :
    Ok (steppedBy p fuel table m decision) := by
  letI := evaluatorFor p table
  exact Lift.machineFact_stepDecision (interpOf p table) Ok
    (fun m c rest _ hm => driveStep_ok p table m c rest hm)
    (Effect4.Machine.ForkLedger.Invariant.edits (interpOf p table)) fuel m decision h

theorem reachable_ok (p : NativeEff) (table : RowTable) (compileFuel : Nat)
    (m : NativeMachine) (reachable : Reachable p table compileFuel m) : Ok m :=
  reachable_lift_pure p table compileFuel Ok (load_ok p compileFuel)
    (fun m fuel decision hm => steppedBy_ok p table fuel m decision hm) m reachable

theorem reachable_corresponding (p : NativeEff) (table : RowTable) (fuel : Nat)
    (m : NativeMachine)
    (hr : Reachable p table fuel m) :
    (m.fibers.map (·.id)).Nodup ∧ (∀ r ∈ m.forks, ∃ f ∈ m.fibers, f.id = r.child) :=
  ⟨(reachable_ok p table fuel m hr).idsUnique,
    record_corresponds (reachable_ok p table fuel m hr)⟩

end Native
end Effect4.Machine.ForkLedger.Invariant
