import Effect4.Laws.Program.Registration.Command
import Effect4.Laws.Program.Registration.Reading
import Effect4.Laws.Program.Guard.Lift
import Effect4.Laws.Machine.LiftCoupledFact
import Effect4.Laws.Auto.Semantics

/-!
# Each registration of a finalizer frame starts at most once

A registration is a place of the trace where a fiber pushes an `onExit` frame. The books of all
fibers travel beside the guard along every decision (`settled_reachable`). `Account` is what a book
says of the machine in front of it.

Placement (`AGENTS.md`, five points):

1. Concept `scope-lifetime-finalization` (concept 3 of `docs/core/semantics.md`), R11.
2. Question: the claims `finalizer-registration-once` (`reading_accounts`) and
   `finalizer-exit-settles` (`exited_starts_all`).
3. Reach: every program, row table, compile budget and decision history of the native machine.
4. Does not establish: that a finalizer ends, or that a run makes progress. A finalizer of a scope
   (`Scope.addFinalizer`, `acquireRelease`) is no frame. Its registration is a scope key
   (`Program.ScopeKeys`), and no event names its start. The own frame of a `scoped` region is
   excepted also when its scope holds finalizers. No host behavior follows.
5. Unlocks: the frame half of DB-07, "at most once per registration, counted by identity".
-/

set_option autoImplicit false

namespace Effect4.Program.Registration
open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Moves

/-! ## Every reachable machine -/

/-- An interrupt record keeps the stack and the exit. -/
theorem interrupt_stack (cause : CauseV) (f : NFiber) :
    (interruptWithCause cause f).1.frame.stack = f.frame.stack ∧
      (interruptWithCause cause f).1.exit = f.exit := by
  unfold interruptWithCause
  dsimp only
  (repeat' split) <;> exact ⟨rfl, rfl⟩

/-- A queue with no `finish` owes nothing. -/
theorem Finishing.none_ {m : NativeMachine} {cmds : List QCommand}
    (none_ : ∀ id exit, .finish id exit ∉ cmds) : Finishing m cmds :=
  fun id exit h => absurd h (none_ id exit)

/-- The books travel beside the existing guard. -/
theorem settled_lift (root : NativeEff) (table : RowTable) :
    letI := evaluatorFor root table
    Lift.CoupledDecision (p := Lift.unitOrder) (interp := interpOf root table)
      (J := fun (_ : Unit) m => Guard.GuardState m)
      (I := fun _ m commands => Guard.DriverQueue root table m commands)
      (O := fun _ m tasks => Guard.DriverTasks m tasks) (A := fun _ _ _ => True)
      (P := fun (_ : Unit) m => Settled m) (Q := fun _ m commands => Finishing m commands)
      (R := fun _ _ _ => True) := by
  letI := evaluatorFor root table
  have front {m : NativeMachine} (c : QCommand) (other : ∀ id exit, .finish id exit ≠ c) :
      Finishing m [c, .drainDue] := .none_ fun id exit h =>
    (List.mem_cons.mp h).elim (other id exit) fun h => nomatch List.mem_singleton.mp h
  have edit {m : NativeMachine} (held : Settled m) (event : REvent) (quiet : ∀ id, Quiet id event) :
      Settled (m.emit [event]) :=
    Calm.settled (m := m) ⟨⟨[event], RunMachine.emit_trace _ _,
        fun id e h => List.mem_singleton.mp h ▸ quiet id⟩,
      fun _ => rfl, fun id f found gone =>
        (congrArg exits (stackOf_found (m := m) found)).trans (held.exited id f found gone)⟩ held
  have row {m : NativeMachine} (held : Settled m) {f g : NFiber} (found : m.fiber? f.id = some f)
      (key : g.id = f.id) (frame : g.frame.stack = f.frame.stack) (gone : g.exit = f.exit) :
      Settled (m.update g) :=
    (Calm.write held found key (congrArg exits frame)
      fun h => held.exited f.id f found (gone ▸ h)).settled held
  have store {m : NativeMachine} (held : Settled m) (state : Stores) : Settled {m with state} :=
    Calm.settled (m := m) (.same held rfl rfl) held
  refine {
    step := ?_, nil := fun _ _ => trivial, drain := ?_, ran := ?_, task := ?_,
    skip := fun _ _ _ _ _ => trivial, clockNone := ?_, clockSome := ?_, evaluate := ?_, yield := ?_,
    interrupt := ?_, middleware := ?_, answer := ?_ }
  · intro ts w v m c rest running guarded held
    have driver := ((guarded.2 running).1).1
    have after := driveStep_settled root table m c rest guarded.1
      (driver.authority c (List.mem_cons_self ..)) driver.owners held.1 (held.2 running).1
    exact ⟨(), trivial, after.1, fun _ => ⟨after.2, trivial⟩⟩
  · intro w v m owner f guard held found
    have self : m.fiber? f.id = some f := by rw [RunMachine.id_of_fiber? found]; exact found
    refine ⟨?_, trivial⟩
    have moved := row (g := {f with dispatcher := f.dispatcher.drain.2}) held self rfl rfl rfl
    exact Calm.settled (m := m.update {f with dispatcher := f.dispatcher.drain.2})
      (.same moved rfl rfl) moved
  · intro w v m owner t guard held
    exact edit held _ fun _ => ⟨rfl, rfl, rfl⟩
  · intro w v m owner t tasks guard held running _ _
    exact ⟨by cases t <;> exact front _ (fun _ _ h => nomatch h), trivial⟩
  · intro w v m millis state guard held running clock
    exact ⟨(), trivial, store held state⟩
  · intro w v m millis owed state guard held running clock
    have moved := store held state
    unfold drainOwed
    cases mode : owed.mode with
    | now => exact ⟨(), trivial, moved, fun _ => front _ fun _ _ h => nomatch h⟩
    | scheduled owner priority =>
      refine ⟨(), trivial, ?_, fun _ => .none_ fun _ _ h => by cases List.mem_singleton.mp h⟩
      change Settled (RunMachine.postTask _ owner priority _)
      unfold RunMachine.postTask
      split
      · exact Calm.settled (.same moved rfl rfl) moved
      · rename_i o found
        have self : ({m with state} : NativeMachine).fiber? o.id = some o := by
          rw [RunMachine.id_of_fiber? found]; exact found
        let task : Guard.NTask := .resume owed.waiter owed.token owed.code
        have moved := row (g := {o with dispatcher := o.dispatcher.enqueue priority task})
          moved self rfl rfl rfl
        refine edit ?_ (.scheduledTask owner priority task) fun _ => ⟨rfl, rfl, rfl⟩
        exact Calm.settled (.same moved rfl rfl) moved
  · intro w v m id guard held running
    exact front _ fun _ _ h => nomatch h
  · intro w v m id verdict guard held
    unfold RunMachine.modify
    split
    · exact held
    · rename_i f found
      have self : m.fiber? f.id = some f := by rw [RunMachine.id_of_fiber? found]; exact found
      exact row held self rfl rfl rfl
  · intro w v m who extra target f guard held found
    have self : m.fiber? f.id = some f := by rw [RunMachine.id_of_fiber? found]; exact found
    have fields := interrupt_stack (interruptCause (interpOf root table) who extra f.id) f
    have first := edit held (.interruptRecorded who target) fun _ => ⟨rfl, rfl, rfl⟩
    unfold Lift.interruptEdit
    dsimp only
    split
    · exact row (edit first (.interruptDeferred target) fun _ => ⟨rfl, rfl, rfl⟩) self
        (interruptWithCause_rows _ f).1 fields.1 fields.2
    · exact row first self (interruptWithCause_rows _ f).1 fields.1 fields.2
  · intro w v m guard held
    exact Calm.settled (m := m) (.same held rfl rfl) held
  · intro w v m id token answer guard held running _
    have prepared :=
      Guard.AnswerDecision.guardState_prepareAsyncAnswer root table m id token answer guard
    have after := driveStep_settled root table _
      (.resume id token (prepareAsyncAnswer (interpOf root table) m id token answer).2) [.drainDue]
      prepared trivial List.nodup_nil (store held _) (front _ fun _ _ h => nomatch h)
    exact ⟨(), trivial, after.1, fun _ => ⟨after.2, trivial⟩⟩

/-- **Every reachable machine's books are settled**: for each program, each table, each compile
budget, each history of decisions, each answer and each interrupt. -/
theorem settled_reachable (root : NativeEff) (table : RowTable) (compileFuel : Nat)
    (m : NativeMachine) (reached : Guard.Reachable root table compileFuel m) : Settled m := by
  have initial : Settled (Api.load root compileFuel) := by
    have empty : ∀ id, exits (stackOf (Api.load root compileFuel) id) = [] := by
      intro id
      unfold stackOf
      change exits ((Option.map _ (List.find? _ [_])).getD _) = []
      rw [List.find?_cons]
      split <;> rfl
    exact ⟨fun id => ⟨[], [], [], .nil, (empty id).symm⟩,
      fun id f found _ => stackOf_found found ▸ empty id⟩
  have kept := Guard.reachable_lift_pure root table compileFuel
    (fun m => Guard.GuardState m ∧ Settled m) ⟨Guard.guardState_load root compileFuel, initial⟩
    (fun before fuel decision held => by
      letI := evaluatorFor root table
      obtain ⟨_, _, kept⟩ := Lift.stepDecisionState_lift
        ((Guard.state_decision_lift root table).withCoupledFact (settled_lift root table))
        fuel ((), ()) before decision held trivial
      exact kept) m reached
  exact kept.2

/-- **The account of one fiber's finalizers.** A registration is a place of the trace where the
fiber pushes an `onExit` frame. `live` holds the registrations whose frame is on the stack. `spent`
pairs each start of a finalizer with the registration that it spends. -/
structure Account (m : NativeMachine) (id : FiberId) (live : List (Nat × EffName × Bool))
    (spent : List (Nat × Nat)) : Prop where
  /-- The open registrations are the `onExit` frames of the stack, top first. -/
  stack : live.map Prod.snd = exits (stackOf m id)
  /-- No registration starts twice, and none starts while its frame waits. -/
  once : (live.map Prod.fst ++ spent.map Prod.snd).Nodup
  /-- Each start of the fiber is in the account, one time. -/
  starts : (spent.map Prod.fst).Nodup ∧
    ∀ i, i ∈ spent.map Prod.fst ↔ ∃ name, StartedAt m.trace id i name
  /-- A start spends an earlier registration of the same fiber and the same finalizer. -/
  earlier : ∀ i n, (i, n) ∈ spent → n < i ∧ ∃ name flag,
    RegisteredAt m.trace id n (name, flag) ∧ StartedAt m.trace id i name
  /-- A registration waits on the stack or has started. A frame whose finalizer an interrupt may
  skip, and the own frame of a `scoped` region, are excepted. -/
  settled : ∀ n name, RegisteredAt m.trace id n (name, false) → ¬ ClosesRegion name →
    n ∈ live.map Prod.fst ∨ n ∈ spent.map Prod.snd

/-- A book with no frame in turn is an account. The places it lost are the frames that `settled`
excepts. A step of `reading_accounts`. -/
theorem Book.account {m : NativeMachine} {id : FiberId} {live : List (Nat × EffName × Bool)}
    {spent : List (Nat × Nat)} {lost : List Nat} (book : Book id m.trace live [] spent lost)
    (stack : live.map Prod.snd = exits (stackOf m id)) : Account m id live spent := by
  have reads := book.reads
  have whole : (live.map Prod.fst ++ (spent.map Prod.snd ++ lost)).Nodup := reads.once
  refine ⟨stack, ?_, ⟨reads.starts, reads.every⟩, reads.pairs, fun n name held own => ?_⟩
  · rw [← List.append_assoc] at whole
    exact whole.sublist (List.sublist_append_left _ _)
  · rcases List.mem_append.mp ((reads.here n).mpr ⟨_, held⟩) with h | h
    · exact .inl h
    · rcases List.mem_append.mp (show n ∈ spent.map Prod.snd ++ lost from h) with h | h
      · exact .inr h
      · obtain ⟨other, flag, there, why⟩ := reads.gone n h
        cases Option.some.inj (held.symm.trans there)
        exact why.elim (fun h => nomatch h) fun h => absurd h own

/-- **Each registration of a finalizer frame starts its finalizer at most once**, on every reachable
machine of every program: in a loop, a helper, a generator, a layer and a race as well. The reading
of the trace exists, and it is the fiber's account. So each start spends one registration: the one
whose frame the fiber's last pop removed. -/
@[semantics "scope-lifetime-finalization" (requirement := R11)]
theorem reading_accounts (root : NativeEff) (table : RowTable) (compileFuel : Nat)
    (m : NativeMachine) (reached : Guard.Reachable root table compileFuel m) (id : FiberId) :
    ∃ r, readBook id m.trace = some r ∧ Account m id r.live r.spent := by
  obtain ⟨live, spent, lost, book, stack⟩ :=
    (settled_reachable root table compileFuel m reached).books id
  obtain ⟨r, read, _, sameLive, sameSpent, _⟩ := book.reading
  subst sameLive sameSpent
  exact ⟨r, read, book.account stack⟩

/-- **A fiber that has exited has started each registration exactly once**, with two exceptions that
`Account.settled` names. They are the own frame of a `scoped` region, and a frame whose finalizer an
interrupt may skip. -/
@[semantics "scope-lifetime-finalization" (requirement := R11)]
theorem exited_starts_all (root : NativeEff) (table : RowTable) (compileFuel : Nat)
    (m : NativeMachine) (reached : Guard.Reachable root table compileFuel m) (id : FiberId)
    (f : NFiber) (found : m.fiber? id = some f) (exited : f.exit.isSome = true) :
    ∃ r, readBook id m.trace = some r ∧ r.live = [] ∧ Account m id [] r.spent := by
  obtain ⟨r, read, account⟩ := reading_accounts root table compileFuel m reached id
  have none_ := (settled_reachable root table compileFuel m reached).exited id f found exited
  have empty : r.live = [] := by
    have same := account.stack
    rw [stackOf_found found, none_] at same
    exact List.map_eq_nil_iff.mp same
  exact ⟨r, read, empty, empty ▸ account⟩

end Effect4.Program.Registration
