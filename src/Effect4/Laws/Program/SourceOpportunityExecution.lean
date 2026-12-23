import Effect4.Laws.Program.SourceOpportunityPrimitive
import Effect4.Laws.Program.PlaceFunding.Native
import Effect4.Laws.Machine.WriterWeights
import Effect4.Laws.Program.Footprint
import Effect4.Laws.Program.Guard.ForkLedger
import Effect4.Laws.Machine.MaskRuns

/-!
Concept: scope-lifetime-finalization R11.
Consumer: actual application source-use history and registration bounds.
Settlement installs the local owner once using the shared machine row algebra.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Effect4.Program.SourceScope.Opportunities
open Effect4 Effect4.Machine Effect4.Program

/-- Actual row installation counts at most one copy of the returned owner.
Consumer: command settlement. -/
theorem install_le (root : NativeEff) (q : List Nat) (m : NativeMachine)
    (owner : FiberId) (next : SourceFiber) (same : next.id = owner)
    (unique : (m.fibers.map (fun fiber => fiber.id)).Nodup) :
    fibers root q (m.update next) ≤ outside root q owner m + frame root q next.frame :=
  FiberSum.install_le (fun fiber => frame root q fiber.frame) m owner next same unique

/-- The charged native iteration includes the actual forced-yield producer: the shared
`PlaceFunding.iteration_debit` at the source weights.
Consumer: the loop command and complete application source-use history. -/
theorem iteration_debit (root : NativeEff) (q : List Nat) (fragment : Fragment root)
    (clearFin : ClearFinalizers root q) (clearLoop : ClearLoops root q) (table : RowTable)
    (m : NativeMachine) (fiber : SourceFiber) (yielding : Bool)
    (sequential : SequentialSource root) (raceFree : RaceFreeSource root)
    (owned : ConfigurationAt root m) (held : FiberAt root fiber) :
    Debit root q m fiber
      (iteration (evaluator := evaluatorFor root table) (interpOf root table) m fiber yielding) :=
  (source_debit_iff root q m fiber _).mp
    (PlaceFunding.iteration_debit (source_no_queue root q) (source_events root q) (weightModel root q)
      (fun _ => rfl) (fun code => Nat.le_of_eq (Nat.zero_add (current root q code))) root table m
      fiber yielding owned held
      (fun n g y _ configured fibered => (source_debit_iff root q n g _).mpr
        (native_debit root q fragment clearFin clearLoop table n g y sequential raceFree configured
          fibered)))

end Effect4.Program.SourceScope.Opportunities
