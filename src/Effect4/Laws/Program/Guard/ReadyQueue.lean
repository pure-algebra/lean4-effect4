import Effect4.Laws.Program.EvaluatorKeeps
import Effect4.Laws.Program.Guard.ForkLedger

/-!
# The queue of dispatchers at a reached machine

A machine queues a fiber when it arms the fiber's dispatcher, and the fiber need not be ready. At
each machine that a history of decisions reaches from a loaded program, the queue holds no fiber
twice, and each queued fiber exists (`readyOk_reachable`).

Placement (`AGENTS.md`, five points):

1. Concept `reactive-scheduling` (concept 4 of `docs/core/semantics.md`).
2. Question: a step of the claim `flush-fair`. The consumer is `Api.flush_fair`
   (`src/Effect4/Laws/Api/Fairness.lean`), which takes neither fact as a premise.
3. Reach: every program, row table, compile budget and decision history (`Guard.Reachable`), so also
   every tape of a public run and every history of a host session.
4. Does not establish: that a queued fiber gets a turn, or that its dispatcher holds a task.
5. Unlocks: the two premises of the fairness law that a caller could not check from a program (R12).
-/

set_option autoImplicit false

namespace Effect4.Program.Guard

open Effect4 Effect4.Machine Effect4.Machine.Scheduling Effect4.Program

/-- The queue holds no fiber twice, and each queued fiber is a fiber of the machine. -/
structure ReadyOk (m : NativeMachine) : Prop where
  once : m.armed.Nodup
  owned : m.armed ⊆ m.fibers.map (·.id)

namespace ReadyOk

/-- A lookup finds each queued fiber. -/
theorem found {m : NativeMachine} (held : ReadyOk m) {id : FiberId} (queued : id ∈ m.armed) :
    (m.fiber? id).isSome = true := by
  obtain ⟨f, member, key⟩ := List.mem_map.mp (held.owned queued)
  exact List.find?_isSome.mpr ⟨f, member, decide_eq_true key⟩

/-- A write that keeps the queue and drops no fiber. -/
theorem grow {m n : NativeMachine} (held : ReadyOk m) (queue : n.armed = m.armed)
    (ids : m.fibers.map (·.id) ⊆ n.fibers.map (·.id)) : ReadyOk n :=
  ⟨queue ▸ held.once, queue ▸ held.owned.trans ids⟩

theorem update {m : NativeMachine} (held : ReadyOk m) (f : NFiber) : ReadyOk (m.update f) := by
  refine held.grow rfl ?_
  rw [RunMachine.update_ids]
  exact List.Subset.refl _

theorem emit {m : NativeMachine} (held : ReadyOk m)
    (events : List (RunEvent EffName EffThunk Val Err Defect FiberId Ann Ctx)) :
    ReadyOk (m.emit events) :=
  held.grow (emit_armed m events) (List.Subset.refl _)

/-- Arming adds a fiber of the machine, and only one that the queue does not hold. -/
theorem arm {m : NativeMachine} (held : ReadyOk m) {id : FiberId}
    (member : id ∈ m.fibers.map (·.id)) : ReadyOk (m.arm id) := by
  by_cases known : m.armed.contains id = true
  · exact held.grow (ite_eq_left known) (List.Subset.refl _)
  · have fresh : id ∉ m.armed := fun queued => known (List.contains_iff_mem.mpr queued)
    have queue : (m.arm id).armed = m.armed ++ [id] := ite_eq_right known
    have one : [id].Nodup := List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
    refine ⟨queue ▸ List.nodup_append.mpr ⟨held.once, one, ?_⟩,
      queue ▸ List.append_subset.mpr ⟨held.owned, fun _ last => ?_⟩⟩
    · intro queued old other last same
      exact fresh (List.mem_singleton.mp last ▸ same ▸ old)
    · exact List.mem_singleton.mp last ▸ member

/-- A callback that starts takes its fiber out of the queue. -/
theorem disarm {m : NativeMachine} (held : ReadyOk m) (id : FiberId) : ReadyOk (m.disarm id) :=
  ⟨held.once.filter _, fun _ member => held.owned ((List.mem_filter.mp member).1)⟩

/-- **An evaluation keeps the queue in order**: it arms at most its own fiber, and it only adds
fibers. -/
theorem evaluated {m n : NativeMachine} {id : FiberId} (held : ReadyOk m)
    (member : id ∈ m.fibers.map (·.id)) (arms : ArmsOwn id m n) (births : Moves.Births m n) :
    ReadyOk n := by
  obtain ⟨born, rows, _, _⟩ := births
  have ids : m.fibers.map (·.id) ⊆ n.fibers.map (·.id) := by
    rw [rows, List.map_append]
    exact List.subset_append_left _ _
  rcases arms with same | armed
  · exact held.grow same ids
  · exact (held.arm member).grow armed ids

end ReadyOk

/-- A fiber that a lookup finds is a fiber of the machine. -/
theorem id_mem {m : NativeMachine} {id : FiberId} {f : NFiber} (found : m.fiber? id = some f) :
    id ∈ m.fibers.map (·.id) :=
  List.mem_map.mpr ⟨f, RunMachine.mem_of_fiber? found, RunMachine.id_of_fiber? found⟩

/-- Every write of a command keeps the queue in order: the one that arms has found its fiber. -/
theorem write_ready {interp : ForkLedger.Invariant.Native.NInterp}
    {x y : StepPlace EffName EffThunk Val Err Defect FiberId Ann Ctx Stores NCode
      (FrameFiber EffName EffThunk Val Err Defect FiberId Ann)
      (FrameEvent EffName EffThunk Val Err Defect FiberId Ann)} (write : Write interp x y)
    (held : ReadyOk x.1) : ReadyOk y.1 := by
  cases write with
  | arm found => exact held.arm (id_mem found)
  | emit events => exact held.emit events
  | row | interrupt | post | clear => exact held.update _
  | @dropToken m _ token =>
    refine held.grow rfl ?_
    unfold RunMachine.dropToken
    rw [List.map_map]
    exact List.Subset.refl _
  | _ => exact held.grow rfl (List.Subset.refl _)

theorem driveStep_ready (p : NativeEff) (table : RowTable) (m : NativeMachine)
    (cmd : NCmd) (rest : List NCmd) (held : ReadyOk m) :
    letI := evaluatorFor p table
    ReadyOk (driveStep (interpOf p table) m cmd rest).1 := by
  letI := evaluatorFor p table
  obtain ⟨_, _, _, first, run⟩ := driveStep_writes (interpOf p table) m cmd rest
  refine run.keeps (I := fun x => ReadyOk x.1) (fun _ _ => write_ready) ?_
  cases first with
  | command => exact held
  | launch =>
    refine held.grow rfl ?_
    rw [RunMachine.updateRace, List.map_append]
    exact List.subset_append_left _ _
  | @loop f y _ found ran =>
    subst ran
    obtain ⟨n, g, y', same, key, evaluates⟩ :=
      iteration_once (interp := interpOf p table) (m := m) (f := f) (yielding := y)
    refine .update (.evaluated held (id_mem found) ?_
      (Moves.iteration_births p table (interpOf p table) m f y)) _
    have arms := evaluateNative_arms p table n g y'
    rw [evaluates]
    unfold ArmsOwn RunMachine.arm at arms ⊢
    rw [same, key] at arms
    exact arms
  | settleRace | parkRace =>
    refine ReadyOk.update (m := m.updateRace _) ?_ _
    exact held.grow rfl (List.Subset.refl _)
  | deliver found ran =>
    exact ran ▸ .update (.evaluated held (id_mem found) (evaluateNative_arms p table m _ _)
      (Moves.evaluateNative_births p table m _ _)) _
  | _ => exact held.update _

/-- The edits outside the command loop. A posted resume is a run of writes. -/
theorem edits_ready (p : NativeEff) (table : RowTable) :
    Lift.MachineEdits (interpOf p table) ReadyOk where
  drain _ owner _ held _ := (held.update _).disarm owner
  ran _ _ _ held := held.emit _
  yield m id verdict held := by
    unfold RunMachine.modify
    split
    · exact held
    · exact held.update _
  interrupt m who extra target fiber held _ := by
    unfold Lift.interruptEdit
    dsimp only
    split
    · exact ((held.emit _).emit _).update _
    · exact (held.emit _).update _
  middleware _ held := held.grow rfl (List.Subset.refl _)
  clock _ _ held _ := held.grow rfl (List.Subset.refl _)
  owed m due held := (Writes.drain (interp := interpOf p table) (a := []) [due] .refl).keeps
    (I := fun x => ReadyOk x.1) (fun _ _ => write_ready) held
  prepare _ _ _ _ held := held.grow rfl (List.Subset.refl _)

/-- **At each reached machine the queue holds no fiber twice, and each queued fiber exists.** -/
theorem readyOk_reachable (p : NativeEff) (table : RowTable) (compileFuel : Nat)
    (m : NativeMachine) (reached : Reachable p table compileFuel m) : ReadyOk m :=
  reachable_lift_pure p table compileFuel ReadyOk ⟨List.nodup_nil, List.nil_subset _⟩
    (fun m fuel decision held =>
      letI := evaluatorFor p table
      Lift.machineFact_stepDecision (interpOf p table) ReadyOk
        (fun m cmd rest _ => driveStep_ready p table m cmd rest) (edits_ready p table)
        fuel m decision held) m reached

end Effect4.Program.Guard
