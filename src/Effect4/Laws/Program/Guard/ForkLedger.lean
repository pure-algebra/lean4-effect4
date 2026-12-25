import Effect4.Laws.Machine.ForkLedgerInvariant
import Effect4.Laws.Machine.Writes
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

theorem evaluateNative_ok (p : NativeEff) (table : RowTable) (m : NativeMachine)
    (f : NFiber) (yielding : Bool) (h : Ok m) :
    Ok (Effect4.Program.evaluateNative p m f yielding table).machine :=
  births_ok (Moves.evaluateNative_births p table m f yielding) h

theorem iteration_ok (p : NativeEff) (table : RowTable) (m : NativeMachine)
    (f : NFiber) (yielding : Bool) (h : Ok m) :
    letI := evaluatorFor p table
    Ok (Effect4.Machine.iteration (interpOf p table) m f yielding).machine :=
  births_ok (Moves.iteration_births p table (interpOf p table) m f yielding) h

/-- **Every write keeps the allocation view**: none adds a fiber or a record. -/
theorem write_ok {interp : NInterp}
    {x y : StepPlace EffName EffThunk Val Err Defect FiberId Ann Ctx Stores
      (Prim EffName EffThunk Val Err Defect FiberId Ann)
          (FrameFiber EffName EffThunk Val Err Defect FiberId Ann)
      (FrameEvent EffName EffThunk Val Err Defect FiberId Ann)} (write : Write interp x y)
          (h : Ok x.1) : Ok y.1 := by
  cases write with
  | row | interrupt | post | clear => exact update_ok h _
  | dropToken => exact mapFibers_ok h _ fun _ => rfl
  | _ => exact h

/-- Every command keeps the allocation view: a launch and an evaluation are births, and no other
opening adds a fiber. -/
theorem driveStep_ok (p : NativeEff) (table : RowTable) (m : NativeMachine)
    (cmd : NCmd) (rest : List NCmd) (h : Ok m) :
    letI := evaluatorFor p table
    Ok (Effect4.Machine.driveStep (interpOf p table) m cmd rest).1 := by
  letI := evaluatorFor p table
  obtain ⟨_, _, _, first, run⟩ := driveStep_writes (interpOf p table) m cmd rest
  refine run.keeps (I := fun x => Ok x.1) (fun _ _ => write_ok) ?_
  cases first with
  | command => exact h
  | launch _ _ _ record named =>
    simpa only [Ok, RunMachine.updateRace, List.map_append, List.map_cons, List.map_nil, named,
        RunFiber.make] using ViewOk.spawn h
  | loop _ ran => exact ran ▸ update_ok (iteration_ok p table m _ _ h) _
  | deliver _ ran => exact ran ▸ update_ok (evaluateNative_ok p table m _ _ h) _
  | _ => exact update_ok h _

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
