import Effect4.Laws.Machine.Ledger
import Effect4.Laws.Machine.EditObserverWords
import Effect4.Laws.Program.FinalizerTransfer
import Effect4.Laws.Program.PlaceFunding.History
import Effect4.Laws.Program.PlaceLedgerConnect

/-!
# Laws.Program.LedgerRun — a stack ledger along every native run

The command loop and the run lift of `Laws/Machine/Ledger.lean`, proved once for every stack ledger.
A ledger supplies one fact, **its evaluation's local debit** (`Kept`): one native evaluation of a
looked-up fiber keeps the other fibers' bookkeeping and spends no more than its fiber held and its
own events produced. Everything else is bookkeeping. The command proof consumes the shared place-funding fold:

* every command of the native loop (`command_funded`): the evaluation commands through the
  write-back, the observers, the interrupts, the exits, the races, the scope links, the drains;
* every edit outside the command loop (`edits`): a drained dispatcher, a ran task, a yield verdict,
  an interrupt decision, the middleware, the clock, an owed resume;
* every decision under every command budget (`stepped`), and so every reachable machine
  (`funded_reachable`).

This is `FinalizerTransfer`'s command proof with its one weight made a parameter. Its instance is
`Laws/Program/LedgerFinalizer.lean`.

Placement (AGENTS.md, Trust): concept `scope-lifetime-finalization`, R11; the proposed claim of
the machine-models note, `ledger-run`, role structure. Reach: every native program, row table,
command budget and decision history, under the fork ledger's distinct ids. It establishes no
ledger's local debit, no progress and no agreement with a host.
-/

set_option autoImplicit false

namespace Effect4.Machine.StackLedger

open Effect4 Effect4.Machine Effect4.Program
open Effect4.Program.Guard
open Effect4.Machine.ForkLedger.Invariant
local notation "Ok" => Effect4.Machine.ForkLedger.Invariant.Ok

/-- A stack ledger over the native machine's names. -/
abbrev NLedger := StackLedger EffName EffThunk Val Err Defect FiberId Ann

/-- **What a ledger supplies.** One native evaluation of a fiber is kept (its local debit), and the
two frames a command pushes outside an evaluation add no weight: the race's cancel frame
(`registrationDone`) and the parallel close's iterator (`closeParAwait`). -/
structure Kept (L : NLedger) (p : NativeEff) (table : RowTable) : Prop where
  evaluate : ∀ (m : NativeMachine) (f : NFiber) (y : Bool), Ok m →
    L.IterKept m f (evaluateNative p m f y table)
  cancel : ∀ (name : EffName) (frames : List NCode), L.stack (.asyncFinalizer name :: frames) ≤ L.stack frames
  iterator : ∀ (name : EffName) (cursor : Val) (frames : List NCode),
    L.stack (.iterator name cursor :: frames) ≤ L.stack frames

variable (L : NLedger)

/-- The loop's top and op count keep the stack. -/
theorem iteration_kept (p : NativeEff) (table : RowTable) (kept : Kept L p table)
    (m : NativeMachine) (f : NFiber) (y : Bool) (ok : Ok m) :
    letI := evaluatorFor p table
    L.IterKept m f (iteration (interpOf p table) m f y) := by
  letI := evaluatorFor p table
  have topKey : (countOp (runloopTop f)).id = f.id := by
    unfold countOp runloopTop
    split <;> rfl
  have topWeight : L.held (countOp (runloopTop f)) = L.held f := by
    unfold countOp runloopTop
    split <;> rfl
  unfold iteration
  dsimp only
  cases injected : injectYield m (countOp (runloopTop f)) y with
  | none => exact IterKept.rebase (.refl L m) topKey topWeight (kept.evaluate m _ y ok)
  | some it =>
    unfold injectYield at injected
    split at injected
    · cases injected
      apply IterKept.rebase (L.same_emit m
        [.yieldInjected (countOp (runloopTop f)).id (countOp (runloopTop f)).currentOpCount] rfl rfl)
        topKey topWeight
      exact kept.evaluate _ _ _ (emit_ok ok _)
    · cases injected

namespace PlaceInstance
open Effect4.Program.PlaceFunding
theorem stack_control (L : NLedger) : Control (PlaceLedgerConnect.stack L) (fun _ => True) where
  metadata := by
    intro old next _ _ saved _
    change L.stack next.frame.stack ≤ L.stack old.frame.stack
    rw [saved]
    exact Nat.le_refl _
  interruption := by
    intro cause fiber
    exact Nat.le_of_eq (L.interruptWithCause_held cause fiber)
  replace := fun _ _ _ => Nat.le_refl _
  entry := fun _ _ _ _ _ _ => L.empty
  clear := fun _ => by change L.stack [] ≤ _; rw [L.empty]; exact Nat.zero_le _

theorem stack_stores (L : NLedger) (interp : Moves.NInterp) :
    StoreHooks (PlaceLedgerConnect.stack L) interp where
  link := fun _ _ _ _ _ _ _ => Nat.le_refl _
  drop := fun _ _ _ _ _ => Nat.le_refl _
  due := fun _ => Nat.le_refl _
  wake := fun _ _ _ => Nat.le_refl _

theorem stack_events (L : NLedger) : Events (PlaceLedgerConnect.stack L) where
  administrative := by
    intro event allowed
    cases event
    all_goals aesop (add norm simp [PlaceLedgerConnect.stack, StackLedger.eventConsumed,
      StackLedger.eventProduced, Moves.administrative])

theorem stack_no_queue (L : NLedger) : NoQueue (PlaceLedgerConnect.stack L) where
  races := fun _ => rfl
  commands := fun _ => rfl
  tasks := fun _ => rfl

theorem stack_installed_balance (ledger : StackLedger.NLedger) (m : NativeMachine)
    (fiber : NFiber) (it : Native.NIter) (unique : (it.machine.fibers.map RunFiber.id).Nodup)
    (kept : ledger.IterKept m fiber it) (found : m.fiber? fiber.id = some fiber) :
    (PlaceLedgerConnect.stack ledger).Balanced m [] [] (it.machine.update it.fiber) [] [] := by
  rw [(stack_no_queue ledger).balance_iff]
  have debit := kept.balanced found
  have installed := ledger.update_bound it.machine it.fiber unique
  change ledger.consumedIn it.machine.trace + (0 + ledger.total (it.machine.update it.fiber)) + ledger.producedIn m.trace ≤
    ledger.consumedIn m.trace + (0 + ledger.total m) + ledger.producedIn it.machine.trace
  unfold StackLedger.Balanced at debit
  omega

theorem stack_administration (ledger : StackLedger.NLedger) (root : NativeEff) (table : RowTable)
    (kept : StackLedger.Kept ledger root table) :
    Administration (PlaceLedgerConnect.stack ledger) (fun _ => True) (interpOf root table) where
  race := fun _ _ _ => True.intro
  await := fun _ _ => True.intro
  children := fun _ _ => True.intro
  park := fun _ => True.intro
  cancel := fun fiber race token => kept.cancel
    ((interpOf root table).cancelName ((interpOf root table).raceCancelName race) fiber.id token) fiber.frame.stack
  iterator := fun fiber => kept.iterator (interpOf root table).closeDoneName
    (interpOf root table).voidValue fiber.frame.stack

theorem stack_evaluation (ledger : StackLedger.NLedger) (root : NativeEff) (table : RowTable)
    (kept : StackLedger.Kept ledger root table) :
    Evaluation (PlaceLedgerConnect.stack ledger) (fun _ => True) root table (fun _ _ _ => 0) where
  native := by
    intro m fiber y ok _ found
    exact stack_installed_balance ledger m fiber _ (Native.evaluateNative_ok root table m fiber y ok).idsUnique
      (kept.evaluate m fiber y ok) found
  iteration := by
    intro m fiber y ok _ found
    letI := evaluatorFor root table
    rw [PlaceLedger.charged_zero]
    exact stack_installed_balance ledger m fiber _ (Native.iteration_ok root table m fiber y ok).idsUnique
      (ledger.iteration_kept root table kept m fiber y ok) found

end PlaceInstance

/-- **Every command of the native loop** keeps a ledger whose evaluations are kept. -/
theorem command_funded {cap : Nat} (p : NativeEff) (table : RowTable) (kept : Kept L p table)
    (m : NativeMachine) (cmd : Native.NCmd) (rest : List Native.NCmd)
    (ok : Ok m) (funded : L.Funded cap m) :
    letI := evaluatorFor p table
    L.Funded cap (driveStep (interpOf p table) m cmd rest).1 := by
  letI := evaluatorFor p table
  have result := PlaceFunding.command_funded p table (PlaceInstance.stack_control L)
    (PlaceInstance.stack_no_queue L) (PlaceInstance.stack_events L)
    (PlaceInstance.stack_stores L (interpOf p table)) (PlaceInstance.stack_administration L p table kept)
    (fun _ => True) (fun _ _ _ => 0) (PlaceInstance.stack_evaluation L p table kept)
    m cmd rest ok True.intro (⟨fun _ _ _ _ => True.intro, fun _ _ _ _ _ _ _ => True.intro⟩)
    ((PlaceLedgerConnect.stack_funded L cap m).mpr funded)
  rw [PlaceFunding.commandAllowance_zero, Nat.add_zero] at result
  exact (PlaceLedgerConnect.stack_funded L cap _).mp result

/-- The fork ledger's distinct ids, and the place invariant. -/
def Holds (cap : Nat) (m : NativeMachine) : Prop := Ok m ∧ L.Funded cap m

/-- **Every edit outside the command loop** keeps both. -/
theorem edits (cap : Nat) (interp : Native.NInterp) : Lift.MachineEdits interp (L.Holds cap) := by
  have predicate : PlaceFunding.Holds (PlaceLedgerConnect.stack L) cap = L.Holds cap := by
    funext m
    exact propext (and_congr_right fun _ => PlaceLedgerConnect.stack_funded L cap m)
  rw [← predicate]
  exact PlaceFunding.edits (PlaceInstance.stack_control L) (PlaceInstance.stack_no_queue L)
      (PlaceInstance.stack_events L) cap interp (fun _ _ => Nat.le_refl _)
      (fun _ _ _ _ => Nat.le_refl _)

/-- **Every decision**, under every command budget. -/
theorem stepped (cap : Nat) (p : NativeEff) (table : RowTable) (kept : Kept L p table)
    (fuel : Nat) (m : NativeMachine) (decision : NativeDecision) (h : L.Holds cap m) :
    L.Holds cap (steppedBy p fuel table m decision) := by
  letI := evaluatorFor p table
  exact Lift.machineFact_stepDecision (interpOf p table) (L.Holds cap)
    (fun m cmd rest _ h => ⟨Native.driveStep_ok p table m cmd rest h.1,
      L.command_funded p table kept m cmd rest h.1 h.2⟩)
    (L.edits cap (interpOf p table)) fuel m decision h

/-- **The run law.** A ledger whose evaluations are kept, and which holds at the load, holds at
every reachable machine. -/
@[semantics "scope-lifetime-finalization" (requirement := R11)]
theorem funded_reachable (cap : Nat) (p : NativeEff) (table : RowTable) (cf : Nat)
    (kept : Kept L p table) (load : L.Funded cap (Api.load p cf)) (m : NativeMachine) :
    Guard.Reachable p table cf m → L.Funded cap m := by
  intro reached
  exact (Guard.reachable_lift_pure p table cf (L.Holds cap) ⟨ForkLedger.Invariant.load_ok p cf, load⟩
    (fun m fuel d h => L.stepped cap p table kept fuel m d h) m reached).2

end Effect4.Machine.StackLedger
