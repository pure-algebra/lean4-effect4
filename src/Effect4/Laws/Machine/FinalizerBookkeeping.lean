import Effect4.Laws.Machine.FinalizerRun
import Effect4.Laws.Machine.Ledger

/-!
# The finalizer ledger

Concept: scope-lifetime-finalization, R11, at most one start per registration.
The finalizer credits are a stack ledger (`Laws/Machine/Ledger.lean`): a pushed `onExit` frame of a
chosen name produces one credit, a start of its finalizer consumes one, and a saved stack holds one
credit per chosen frame. The ledger's sums are the trace's counts (`ledger_consumed`,
`ledger_produced`, `ledger_funded`).
Consumer: `Program.FinalizerRun.funded_reachable`, then `Atomic.cleans_once`.
It establishes neither source-use uniqueness, log-writer provenance nor progress.
-/

set_option autoImplicit false
namespace Effect4.Machine.FinalizerCredits
universe u v
variable {ν σ : Type u} {β : Type v} {ε δ ι α χ : Type u} {St : Type (max u v)}

/-- The finalizer count is an instance of the shared saved-stack ledger. -/
def ledger (choose : ν → Bool) : StackLedger ν σ β ε δ ι α where
  produced event := if registered choose event then 1 else 0
  consumed event := if started choose event then 1 else 0
  program name := if choose name then 1 else 0
  stack := stack choose
  empty := rfl

/-- The existing count is the sum of its event indicators. -/
theorem indicator_sum {γ : Type _} (p : γ → Bool) :
    ∀ (items : List γ), (items.map fun x => if p x then 1 else 0).sum = items.countP p
  | [] => rfl
  | x :: rest => by
    rw [List.map_cons, List.sum_cons, indicator_sum p rest, List.countP_cons]
    exact Nat.add_comm _ _

/-- The shared consumed sum is the existing finalizer-start count. -/
theorem ledger_consumed (choose : ν → Bool) (trace : List (RunEvent ν σ β ε δ ι α χ)) :
    (ledger choose).consumedIn trace = trace.countP (runStarted choose) := by
  have weight : (ledger choose).eventConsumed (χ := χ) = fun e : RunEvent ν σ β ε δ ι α χ => if runStarted choose e then 1 else 0 := by
    funext e
    cases e <;> rfl
  rw [StackLedger.consumedIn, weight]
  exact indicator_sum _ trace

/-- The shared produced sum is the existing finalizer-registration count. -/
theorem ledger_produced (choose : ν → Bool) (trace : List (RunEvent ν σ β ε δ ι α χ)) :
    (ledger choose).producedIn trace = trace.countP (runRegistered choose) := by
  have weight : (ledger choose).eventProduced (χ := χ) = fun e : RunEvent ν σ β ε δ ι α χ => if runRegistered choose e then 1 else 0 := by
    funext e
    cases e <;> rfl
  rw [StackLedger.producedIn, weight]
  exact indicator_sum _ trace

/-- The complete ledger and the existing credit bound have the same reading. -/
theorem ledger_funded (choose : ν → Bool) (m : RunMachine ν σ β ε δ ι α χ St) :
    (ledger choose).Funded 0 m ↔ Funded choose m := by
  simp only [StackLedger.Funded, ledger_consumed, ledger_produced, Nat.add_zero]
  exact Iff.rfl

end Effect4.Machine.FinalizerCredits
