import Effect4.Laws.Machine.MaskRuns
import Effect4.Laws.Machine.ControlWeights
import Effect4.Laws.Machine.Keeps
import Effect4.Laws.Machine.EditWords
import Effect4.Laws.Machine.FiberSumMessages
import Effect4.Laws.Machine.ForkLedgerInvariant

/-!
# Laws.Machine.Ledger — a place invariant whose places are the saved stacks

A **stack ledger** is the one shape of the goals lane's "at most once" accounting
(`git:9455bff50:docs/research/2026-10-11-machine-models/README.md`, §2): what the trace consumed, plus what the
machine still holds, is at most what the trace produced, plus a cap. It is a Petri net's place
invariant, read on the fiber machine:

* the **events** weigh through the frame machine's events (`produced`, `consumed`) and the start of a
  reified finalizer program (`program`); every other event weighs nothing, by definition;
* the **places** are the fibers' saved stacks: a fiber holds the weight of its stack (`stack`), and
  the empty stack holds nothing (`empty`).

So every edit that leaves the stacks alone and records no frame event keeps the ledger by
definition. This module holds the reading and two bridges:

* the frame rule over distinct fiber ids (`update_bound`): replacing a fiber spends its old weight
  and holds its new one;
* one evaluation's local debit, read with the machine's other fibers (`IterDebit`, `IterKept`,
  `Balanced`).

The command loop, the run lift and the local debit from the labelled frame moves are
`Laws/Program/LedgerRun.lean`. The finalizer credits are the first instance
(`Laws/Machine/FinalizerBookkeeping.lean`, `Laws/Program/FinalizerMoves.lean`).

Placement (AGENTS.md, Trust): concept `scope-lifetime-finalization`, R11 (at most once per
registration), and `reactive-scheduling` (invariants over execution traces). Reach: every
interpreter and machine, under distinct fiber ids. It establishes no instance's local debit, no
progress, and nothing about a weight that reads the current code: such a weight is not kept by a
recorded interrupt, and a stale fiber copy written back can raise it (`E4-RUN-CE-046`; the repair R2
of the note makes it generic too).
-/

set_option autoImplicit false

namespace Effect4.Machine

universe u v

/-- **A stack ledger.** What a frame event produces and consumes, what the start of a reified
finalizer program consumes, and what a saved stack holds. -/
structure StackLedger (ν σ : Type u) (β : Type v) (ε δ ι α : Type u) where
  produced : FrameEvent ν σ β ε δ ι α → Nat
  consumed : FrameEvent ν σ β ε δ ι α → Nat
  program : ν → Nat
  stack : List (Prim ν σ β ε δ ι α) → Nat
  empty : stack [] = 0

namespace StackLedger

variable {ν σ : Type u} {β : Type v} {ε δ ι α χ : Type u} {St : Type (max u v)}
variable (L : StackLedger ν σ β ε δ ι α)

/-! ## The ledger's reading of a machine -/

/-- What a run event consumes: a frame event's, a finalizer program's start, nothing else. -/
def eventConsumed : RunEvent ν σ β ε δ ι α χ → Nat
  | .frame _ event => L.consumed event
  | .finalizerProgram _ name _ => L.program name
  | _ => 0

/-- What a run event produces: a frame event's, nothing else. -/
def eventProduced : RunEvent ν σ β ε δ ι α χ → Nat
  | .frame _ event => L.produced event
  | _ => 0

/-- What a trace consumed. -/
def consumedIn (trace : List (RunEvent ν σ β ε δ ι α χ)) : Nat := (trace.map L.eventConsumed).sum

/-- What a trace produced. -/
def producedIn (trace : List (RunEvent ν σ β ε δ ι α χ)) : Nat := (trace.map L.eventProduced).sum

/-- What one fiber holds: the weight of its saved stack. -/
def held (f : RunFiber ν σ β ε δ ι α χ) : Nat := L.stack f.frame.stack

/-- What the machine's fibers hold. -/
def total (m : RunMachine ν σ β ε δ ι α χ St) : Nat := (m.fibers.map L.held).sum

/-- What the fiber an id names holds; a missing fiber holds nothing. -/
def atFiber (m : RunMachine ν σ β ε δ ι α χ St) (id : FiberId) : Nat :=
  ((m.fiber? id).map L.held).getD 0

/-- **The place invariant.** Consumed plus held is at most produced plus the cap. -/
def Funded (cap : Nat) (m : RunMachine ν σ β ε δ ι α χ St) : Prop :=
  L.consumedIn m.trace + L.total m ≤ L.producedIn m.trace + cap

theorem consumedIn_append (a b : List (RunEvent ν σ β ε δ ι α χ)) :
    L.consumedIn (a ++ b) = L.consumedIn a + L.consumedIn b := by
  simp only [consumedIn, List.map_append, List.sum_append]

theorem producedIn_append (a b : List (RunEvent ν σ β ε δ ι α χ)) :
    L.producedIn (a ++ b) = L.producedIn a + L.producedIn b := by
  simp only [producedIn, List.map_append, List.sum_append]

/-! ## Bookkeeping -/

/-- **A bookkeeping edit**: the total, each fiber's weight and both event sums are kept. -/
def Same (m n : RunMachine ν σ β ε δ ι α χ St) : Prop :=
  L.total n = L.total m ∧ (∀ id, L.atFiber n id = L.atFiber m id) ∧
    L.consumedIn n.trace = L.consumedIn m.trace ∧ L.producedIn n.trace = L.producedIn m.trace

theorem Same.refl (m : RunMachine ν σ β ε δ ι α χ St) : L.Same m m :=
  ⟨rfl, fun _ => rfl, rfl, rfl⟩

/-- Emitting events that weigh nothing. For an event other than a frame event or a finalizer
program's start, both sums are `rfl`. -/
theorem same_emit (m : RunMachine ν σ β ε δ ι α χ St) (events : List (RunEvent ν σ β ε δ ι α χ))
    (consumed : L.consumedIn events = 0) (produced : L.producedIn events = 0) :
    L.Same m (m.emit events) := by
  refine ⟨rfl, fun _ => rfl, ?_, ?_⟩
  · rw [RunMachine.emit_trace, consumedIn_append, consumed, Nat.add_zero]
  · rw [RunMachine.emit_trace, producedIn_append, produced, Nat.add_zero]

/-- Updating an absent id leaves the machine unchanged. -/
theorem update_absent (m : RunMachine ν σ β ε δ ι α χ St) (next : RunFiber ν σ β ε δ ι α χ)
    (missing : m.fiber? next.id = none) : m.update next = m := by
  have unchanged : (m.fibers.map fun g => if g.id = next.id then next else g) = m.fibers := by
    calc
      _ = m.fibers.map id := List.map_congr_left fun g member => by
        have no := List.find?_eq_none.mp missing g member
        exact ite_eq_right (fun equal => no (decide_eq_true equal))
      _ = m.fibers := List.map_id _
  simp only [RunMachine.update, unchanged]

/-- **The frame rule over distinct ids.** Replacing a fiber spends the weight its id held and holds
the new one's. -/
theorem update_bound (m : RunMachine ν σ β ε δ ι α χ St) (next : RunFiber ν σ β ε δ ι α χ)
    (unique : (m.fibers.map RunFiber.id).Nodup) :
    L.total (m.update next) + L.atFiber m next.id ≤ L.total m + L.held next := by
  cases found : m.fiber? next.id with
  | none =>
    rw [StackLedger.update_absent m next found]
    simp only [atFiber, found, Option.map_none, Option.getD_none, Nat.add_zero]
    exact Nat.le_add_right _ _
  | some old =>
    have changed := ControlWeights.replace_sum RunFiber.id L.held old next
      (RunMachine.id_of_fiber? found).symm m.fibers unique (RunMachine.mem_of_fiber? found)
    change _ + ((m.fiber? next.id).map L.held).getD 0 ≤ _
    rw [found]
    exact Nat.le_of_eq changed

/-- The weight at a found id is the found fiber's. -/
theorem atFiber_found (m : RunMachine ν σ β ε δ ι α χ St) (id : FiberId)
    (f : RunFiber ν σ β ε δ ι α χ) (found : m.fiber? id = some f) : L.atFiber m id = L.held f := by
  simp only [atFiber, found, Option.map_some, Option.getD_some]

/-! ## Interrupts: they write the current code and the interrupt fields, never the stack -/

variable [DecidableEq ε] [DecidableEq δ] [DecidableEq ι] [DecidableEq α]

/-- An interrupt delta keeps the saved-stack weight. The R2 message interpretation consumes this law. -/
theorem interruptWithCause_held (cause : Cause ε δ ι α) (f : RunFiber ν σ β ε δ ι α χ) :
    L.held (interruptWithCause cause f).1 = L.held f := by
  unfold interruptWithCause
  dsimp only
  (repeat' split) <;> rfl

/-- An interrupt delta keeps the addressed record's identity. -/
theorem interruptWithCause_key (cause : Cause ε δ ι α) (f : RunFiber ν σ β ε δ ι α χ) :
    (interruptWithCause cause f).1.id = f.id := by
  unfold interruptWithCause
  dsimp only
  (repeat' split) <;> rfl

/-- Recording an interrupt keeps the fiber's id. -/
theorem interruptRecord_key (interp : RunInterp ν σ β ε δ ι α χ St) (who : Option FiberId)
    (extra : ReasonAnnotations α) (f : RunFiber ν σ β ε δ ι α χ) :
    (interruptRecord interp who extra f).1.id = f.id := by
  exact interruptWithCause_key (interruptCause interp who extra f.id) f

omit [DecidableEq ε] [DecidableEq δ] [DecidableEq ι] [DecidableEq α]

/-! ## One evaluation, then its write-back -/

/-- **An evaluation's local debit**: what the evaluation consumed, plus what its fiber holds after,
is at most what its fiber held, plus what the evaluation produced. -/
def IterDebit (m : RunMachine ν σ β ε δ ι α χ St) (fiber : RunFiber ν σ β ε δ ι α χ)
    (next : Iter ν σ β ε δ ι α χ St) : Prop :=
  L.consumedIn next.machine.trace + L.held next.fiber + L.producedIn m.trace ≤
    L.consumedIn m.trace + L.held fiber + L.producedIn next.machine.trace

/-- The local debit read with the machine's other fibers and the stored copy of the evaluated one. -/
def Balanced (m : RunMachine ν σ β ε δ ι α χ St) (next : Iter ν σ β ε δ ι α χ St) : Prop :=
  L.consumedIn next.machine.trace + L.total next.machine + L.held next.fiber + L.producedIn m.trace ≤
    L.consumedIn m.trace + L.total m + L.atFiber next.machine next.fiber.id +
      L.producedIn next.machine.trace

/-- The local debit, with the other fibers unchanged and the stored copy the evaluated fiber. -/
theorem balanced_of_debit (m : RunMachine ν σ β ε δ ι α χ St) (old : RunFiber ν σ β ε δ ι α χ)
    (next : Iter ν σ β ε δ ι α χ St) (sum : L.total next.machine = L.total m)
    (stored : L.atFiber next.machine next.fiber.id = L.held old) (debit : L.IterDebit m old next) :
    L.Balanced m next := by
  unfold Balanced
  rw [sum, stored]
  unfold IterDebit at debit
  omega

/-- **An evaluation kept**: the other fibers' bookkeeping is kept, the id is the fiber's, and the
local debit holds. -/
def IterKept (m : RunMachine ν σ β ε δ ι α χ St) (f : RunFiber ν σ β ε δ ι α χ)
    (next : Iter ν σ β ε δ ι α χ St) : Prop :=
  L.total next.machine = L.total m ∧ (∀ id, L.atFiber next.machine id = L.atFiber m id) ∧
    next.fiber.id = f.id ∧ L.IterDebit m f next

/-- A kept evaluation of a looked-up fiber is balanced. -/
theorem IterKept.balanced {L : StackLedger ν σ β ε δ ι α} {m : RunMachine ν σ β ε δ ι α χ St}
    {f : RunFiber ν σ β ε δ ι α χ} {next : Iter ν σ β ε δ ι α χ St}
    (kept : L.IterKept m f next) (found : m.fiber? f.id = some f) : L.Balanced m next := by
  apply L.balanced_of_debit m f next kept.1 _ kept.2.2.2
  rw [kept.2.1, kept.2.2.1]
  exact L.atFiber_found m f.id f found

/-- A bookkeeping edit and a caller's edit of equal weight rebase a kept evaluation. -/
theorem IterKept.rebase {L : StackLedger ν σ β ε δ ι α} {m n : RunMachine ν σ β ε δ ι α χ St}
    {f g : RunFiber ν σ β ε δ ι α χ} {next : Iter ν σ β ε δ ι α χ St}
    (same : L.Same m n) (key : g.id = f.id) (weight : L.held g = L.held f)
    (kept : L.IterKept n g next) : L.IterKept m f next := by
  refine ⟨kept.1.trans same.1, fun id => (kept.2.1 id).trans (same.2.1 id), kept.2.2.1.trans key, ?_⟩
  have debit := kept.2.2.2
  unfold IterDebit at debit ⊢
  rw [same.2.2.1, same.2.2.2, weight] at debit
  exact debit

end StackLedger

end Effect4.Machine
