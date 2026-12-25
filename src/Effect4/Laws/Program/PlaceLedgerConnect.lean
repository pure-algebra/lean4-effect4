import Effect4.Laws.Machine.PlaceLedger
import Effect4.Laws.Machine.Ledger
import Effect4.Laws.Program.ReleaseCustody.Control

/-!
Concept: scope-lifetime-finalization, R11.
Question: a stack ledger and the release budget are both place ledgers.
Consumers: `StackLedger.command_funded`, and `ReleaseCustody.install_funded` with `settle_funded`.
The connectors keep every numeric observation. They supply no evaluator debit.
-/
set_option autoImplicit false
namespace Effect4.Program.PlaceLedgerConnect
open Effect4 Effect4.Machine Effect4.Program
universe u v

def stack {ν σ : Type u} {β : Type v} {ε δ ι α χ : Type u} {St : Type (max u v)}
    (L : StackLedger ν σ β ε δ ι α) :
    PlaceLedger ν σ β ε δ ι α χ St where
  fiber := L.held
  race := fun _ => 0
  state := fun _ => 0
  command := fun _ => 0
  task := fun _ => 0
  consumed := L.eventConsumed
  produced := L.eventProduced

theorem stack_funded {ν σ : Type u} {β : Type v} {ε δ ι α χ : Type u} {St : Type (max u v)}
    (L : StackLedger ν σ β ε δ ι α) (cap : Nat)
    (m : RunMachine ν σ β ε δ ι α χ St) :
    (stack L).Funded cap m [] [] ↔ L.Funded cap m := by
  simp only [PlaceLedger.Funded, PlaceLedger.spent, PlaceLedger.held, PlaceLedger.issued, stack,
    PlaceLedger.zero_sum, List.map_nil, List.sum_nil, Nat.zero_add, Nat.add_zero,
    StackLedger.Funded, StackLedger.consumedIn, StackLedger.producedIn, StackLedger.total, FiberSum.total]

abbrev NativeWeights := PlaceLedger EffName EffThunk Val Err Defect FiberId Ann Ctx Stores

def custody (q : List Nat) : NativeWeights where
  fiber := ReleaseCustody.Control.fiberCredits q
  race := fun race => (race.programs.map (ReleaseCustody.Control.currentCredits q)).sum
  state := fun state => (state.scopes.entries.map fun entry => ReleaseCustody.scopeCredits q entry.scope).sum
  command := ReleaseCustody.Control.commandCredits q
  task := ReleaseCustody.Control.taskCredits q
  consumed := fun event => if ReleaseTrace.releaseAt q event then 1 else 0
  produced := fun event => if ReleaseTrace.registeredAt q event then 1 else 0

/-- A count is the sum of its indicators. -/
theorem indicator_sum {γ : Type _} (p : γ → Bool) :
    ∀ (items : List γ), (items.map fun x => if p x then 1 else 0).sum = items.countP p
  | [] => rfl
  | x :: rest => by
    rw [List.map_cons, List.sum_cons, indicator_sum p rest, List.countP_cons]
    exact Nat.add_comm _ _

theorem custody_funded (q : List Nat) (m : NativeMachine)
    (pending : List ReleaseCustody.Control.Command) :
    (custody q).Funded 0 m pending [] ↔ ReleaseCustody.Control.Funded q m pending := by
  simp only [PlaceLedger.Funded, PlaceLedger.spent, PlaceLedger.held, PlaceLedger.issued, custody,
    List.map_nil, List.sum_nil, Nat.add_zero, indicator_sum,
    ReleaseCustody.Control.Funded, ReleaseCustody.Control.machineCredits,
    FiberSum.total, Nat.add_assoc]

end Effect4.Program.PlaceLedgerConnect
