import Effect4.Laws.Machine.Writes
import Effect4.Laws.Program.PlaceFunding.Transfer

/-!
Concept: scope-lifetime-finalization, R11, and reactive-scheduling.
Question: shared place funding serves Atomic.Cleanup.log_debits and the existing stack ledger run claim.
Reach: actual machine rows, source permissions for imported code, and local evaluator debit.
The command instance assigns zero weight to races, pending commands, and detached tasks.
External step allowances remain explicit. The saved-stack instance uses zero allowance and unrestricted code.
These laws establish no instance evaluator debit, source admission, progress, or host agreement.
-/
set_option autoImplicit false
namespace Effect4.Program.PlaceFunding
open Effect4 Effect4.Machine Effect4.Program
open Effect4.Machine.ForkLedger.Invariant Effect4.Program.Guard

variable {L : Ledger} {Free : NCode → Prop}

/-- An admitted zero-weight entrant uses the original launch producer. -/
theorem NoQueue.launch_balance (root : NativeEff) (table : RowTable)
    (control : Control L Free) (quiet : NoQueue L) (events : Events L)
    (m : NativeMachine) (raceId : Nat) (rest : List Native.NCmd) (ok : Ok m)
    (free : ∀ race code more, m.race? raceId = some race → race.programs = code :: more → Free code) :
    letI := evaluatorFor root table
    L.Balanced m [] [] (driveStep (interpOf root table) m (.launch raceId) rest).1 [] [] := by
  letI := evaluatorFor root table
  simp only [driveStep]
  split
  · exact Nat.le_refl _
  · rename_i race found
    split
    · exact Nat.le_refl _
    · rename_i code more programs
      split
      · exact Nat.le_refl _
      · split
        · exact Nat.le_refl _
        · rename_i host hostFound
          have born := spawn_balance_at control events (interpOf root table) m host code
            ⟨true, true, .interruptible⟩ (race.nextSite.getD []) (free race code more found programs)
          have replaced := (race_transfer quiet
            (launchEntrant (interpOf root table) raceId m host code (race.nextSite.getD [])).1
            {race with programs := more, nextSite := race.nextSite.map (fun site => site ++ [1])}).2
            (launchEntrant_ok (interpOf root table) ok raceId host code (race.nextSite.getD []))
          exact (born.trans L replaced.2).trans L
            (events.emit _ [.raceLaunched raceId _]
              (by intro event member; have same := List.mem_singleton.mp member; subst event; rfl))

variable {interp : Native.NInterp} {R : NativeMachine → Prop} {cap : Nat}
abbrev NWork := StepWork EffName EffThunk Val Err Defect FiberId Ann NCode

/-- **Every write keeps the funding.** `R` is the permission that a race row is read under. -/
theorem Write.funded (control : Control L Free) (events : Events L) (stores : StoreHooks L interp)
    (raceStable : ∀ before after : NativeMachine, after.races.map Race.id = before.races.map Race.id
        → R before → R after)
    (raceStep : ∀ (machine : NativeMachine) (key : Nat) (old next : Race EffName EffThunk Val Err Defect FiberId Ann),
      machine.race? key = some old → next.id = old.id → next.programs = old.programs → R machine →
      Transfer (L := L) machine (machine.updateRace next) (.updateRace next))
    {x y : NativeMachine × List NWork} (write : Write interp x y)
        (h : Ok x.1 ∧ R x.1 ∧ L.Funded cap x.1 [] []) :
    Ok y.1 ∧ R y.1 ∧ L.Funded cap y.1 [] [] := by
  have step {n : NativeMachine} {edit} (same : n.races.map Race.id = x.1.races.map Race.id)
      (edge : Transfer (L := L) x.1 n edit) :
      Ok n ∧ R n ∧ L.Funded cap n [] [] :=
          ⟨(edge.2 h.1).1, raceStable _ _ same h.2.1, (edge.2 h.1).2.funded L h.2.2⟩
  cases write with
  | now | put | done => exact h
  | @emit m q word quiet => exact step rfl (emit_transfer events m word fun event member => by
      have silent := List.all_eq_true.mp quiet event member
      cases event <;> exact silent)
  | halt why => exact step rfl (halt_transfer_at _ why)
  | @arm m q f found =>
    exact ⟨arm_ok h.1 f.id, raceStable m _ rfl h.2.1,
      (fields_balance (L := L) m _ rfl rfl rfl rfl).funded L h.2.2⟩
  | @row m q f g found write =>
    refine step rfl (metadata_transfer control m f g f.id found write.id ?_ ?_ ?_)
    · cases write <;> rfl
    · cases write <;> rfl
    · cases write with
      | start => exact Nat.zero_le _
      | _ => exact Nat.le_refl _
  | @post m a b d f priority mode found =>
    exact step rfl (metadata_transfer control m f _ f.id found rfl rfl rfl (Nat.le_refl _))
  | @interrupt m q f found cause =>
    exact step rfl
      (update_transfer control m f _ f.id found (interruptWithCause_rows cause f).1
        (control.interruption cause f))
  | @dropToken m q token =>
    exact ⟨fiberEdits_ok [.dropToken token] h.1, raceStable m _ rfl h.2.1,
        (control.fiberEdits_balance_at m [.dropToken token] h.1).funded L h.2.2⟩
  | @race m q r s found write =>
    have kept : s.id = r.id ∧ s.programs = r.programs := by cases write <;> exact ⟨rfl, rfl⟩
    exact step (RunMachine.race_ids_update m s) (raceStep m r.id r s found kept.1 kept.2 h.2.1)
  | dropFinalizer stepped => exact step rfl (state_transfer _ _ (stores.drop _ _ _ _ stepped))
  | wake list phase => exact step rfl (state_transfer _ _ (stores.wake list phase _))
  | link _ _ stepped => exact step rfl (state_transfer _ _ (stores.link _ _ _ _ _ _ stepped))
  | due => exact step rfl (state_transfer _ _ (stores.due _))
  | @clear m q f found =>
    exact step rfl
      (update_transfer control m f _ f.id found rfl
        (control.clear_changed f _ rfl rfl rfl (Nat.le_refl _)))

theorem command_funded_at {cap : Nat} (root : NativeEff) (table : RowTable)
    (control : Control L Free) (quiet : NoPending L) (events : Events L)
    (stores : StoreHooks L (interpOf root table)) (admin : Administration L Free (interpOf root table))
    (P : NativeMachine → Prop) (charge : NativeMachine → FiberId → Bool → Nat)
    (evaluation : Evaluation L P root table charge)
    (m : NativeMachine) (cmd : Native.NCmd) (rest : List Native.NCmd)
    (ok : Ok m) (permission : P m)
    (reply : ∀ owner token code, cmd = .resume owner token code → Free code)
    (R : NativeMachine → Prop)
    (raceStable : ∀ before after : NativeMachine,
      after.races.map Race.id = before.races.map Race.id → R before → R after)
    (raceStep : ∀ (machine : NativeMachine) (key : Nat) (old next : Race EffName EffThunk Val Err Defect FiberId Ann),
      machine.race? key = some old → next.id = old.id → next.programs = old.programs → R machine →
      Transfer (L := L) machine (machine.updateRace next) (.updateRace next))
    (raceHeld : R m)
    (launch : ∀ raceId, cmd = .launch raceId →
      letI := evaluatorFor root table
      L.Balanced m [] [] (driveStep (interpOf root table) m (.launch raceId) rest).1 [] [])
    (funded : L.Funded cap m [] []) :
    letI := evaluatorFor root table
    L.Funded (cap + commandAllowance charge m cmd) (driveStep (interpOf root table) m cmd rest).1 [] [] := by
  letI := evaluatorFor root table
  obtain ⟨x, hand, _, first, run⟩ := driveStep_writes (interpOf root table) m cmd rest
  have wide : L.Funded (cap + commandAllowance charge m cmd) m []
      [] := by unfold PlaceLedger.Funded at funded ⊢; omega
  have writes (h : Ok x.1 ∧ R x.1 ∧ L.Funded (cap + commandAllowance charge m cmd) x.1 [] []) :=
    (run.keeps (I := fun x => Ok x.1 ∧ R x.1 ∧ L.Funded (cap + commandAllowance charge m cmd) x.1 []
        [])
      (fun _ _ => Write.funded control events stores raceStable raceStep) h).2.2
  have install {n : NativeMachine} (f g : NFiber) (rows : n.fiber? f.id = some f)
      (key : g.id = f.id) (weight : L.fiber g ≤ L.fiber f)
      (h : Ok n ∧ R n ∧ L.Funded (cap + commandAllowance charge m cmd) n [] []) :
      Ok (n.update g) ∧ R (n.update g) ∧ L.Funded (cap + commandAllowance charge m cmd) (n.update g)
          [] [] :=
    ⟨update_ok h.1 g, raceStable n _ rfl h.2.1, (control.update n f g h.1 rows key weight).funded L
        h.2.2⟩
  have here : Ok m ∧ R m ∧ L.Funded (cap + commandAllowance charge m cmd) m [] [] :=
      ⟨ok, raceHeld, wide⟩
  have registered {r : Race EffName EffThunk Val Err Defect FiberId Ann}
      (found : m.race? r.id = some r) :=
    Write.funded control events stores raceStable raceStep (Write.race (q := []) found .registered)
        here
  cases first with
  | command => exact writes here
  | launch => exact (launch _ rfl).funded L wide
  | @resume f token answer found parked =>
    exact writes (install f _ found rfl
        (control.replace_changed f _ rfl (reply _ _ _ rfl) rfl (Nat.le_refl _)) here)
  | @settleRace r f y found hosted exit accepted =>
    exact writes (install f _ (RunMachine.id_of_fiber? hosted ▸ hosted) rfl
        (control.replace_changed f _ rfl (admin.race _ _ _) rfl (Nat.le_refl _)) (registered found))
  | @parkRace r f y found hosted =>
    exact writes (install f _ (RunMachine.id_of_fiber? hosted ▸ hosted) rfl (Nat.le_trans
      (control.metadata {f with frame.stack := .asyncFinalizer _ :: f.frame.stack} _ rfl rfl rfl
          (Nat.le_refl _)) (admin.cancel f r.id r.token)) (registered found))
  | @await f y kind found =>
    exact writes (install f _ found rfl
      (control.replace_changed f _ rfl (admin.await m kind) rfl (Nat.le_refl _)) here)
  | @closePar f y targets found =>
    refine writes (install f _ found rfl (Nat.le_trans (control.replace_changed
      {f with frame.stack := .iterator (interpOf root table).closeDoneName (interpOf root table).voidValue :: f.frame.stack}
      _ rfl (admin.park targets) rfl (Nat.le_refl _)) (admin.iterator f)) here)
  | @finalize f exit found =>
    exact writes (install f _ found rfl
      (control.replace_changed f _ rfl (admin.children f.children exit) rfl (Nat.le_refl _)) here)
  | @publish f exit found =>
    exact writes (install f _ found rfl (control.metadata f _ rfl rfl rfl (Nat.le_refl _)) here)
  | @exitDone f found =>
    exact writes (install f _ found rfl (control.clear_changed f _ rfl rfl rfl (Nat.le_refl _))
      here)
  | @loop f y _ found _ =>
    have settled :=
        (settle_balance_at control quiet f.id rest _
          (Native.iteration_ok root table m f y ok)).funded L
      (PlaceLedger.charged_funded L (evaluation.iteration m f y ok permission found) funded)
    simpa only [driveStep, found, commandAllowance] using settled
  | @deliver f y _ found _ =>
    have settled :=
        (settle_balance_at control quiet f.id rest _
          (Native.evaluateNative_ok root table m f y ok)).funded L
      ((evaluation.native m f y ok permission found).funded L funded)
    simpa only [driveStep, found, commandAllowance, Nat.add_zero] using settled

/-- The earlier zero-race command API is the same producer at the trivial race permission. -/
theorem command_funded {cap : Nat} (root : NativeEff) (table : RowTable)
    (control : Control L Free) (quiet : NoQueue L) (events : Events L)
    (stores : StoreHooks L (interpOf root table)) (admin : Administration L Free (interpOf root table))
    (P : NativeMachine → Prop) (charge : NativeMachine → FiberId → Bool → Nat)
    (evaluation : Evaluation L P root table charge)
    (m : NativeMachine) (cmd : Native.NCmd) (rest : List Native.NCmd)
    (ok : Ok m) (permission : P m) (inputs : Inputs Free m cmd) (funded : L.Funded cap m [] []) :
    letI := evaluatorFor root table
    L.Funded (cap + commandAllowance charge m cmd) (driveStep (interpOf root table) m cmd rest).1 [] [] := by
  apply command_funded_at root table control quiet.pending events stores admin P charge evaluation
    m cmd rest ok permission inputs.reply (fun _ => True) (fun _ _ _ _ => trivial)
    (fun machine _ _ next _ _ _ _ => race_transfer quiet machine next) trivial _ funded
  intro raceId selected
  exact NoQueue.launch_balance root table control quiet events m raceId rest ok
    (fun race code more found programs => inputs.entrant raceId race code more selected found programs)

theorem commandAllowance_zero (m : NativeMachine) (command : Native.NCmd) :
    commandAllowance (fun _ _ _ => 0) m command = 0 := by
  fun_cases commandAllowance (fun _ _ _ => 0) m command <;> rfl

end Effect4.Program.PlaceFunding
