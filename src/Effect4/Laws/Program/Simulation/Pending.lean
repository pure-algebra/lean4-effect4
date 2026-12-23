import Effect4.Laws.Program.Simulation.Actions
import Effect4.Laws.Program.Parking

/-!
# The parks the frame evaluator creates (P3, step 4f)

The book's invariant on the frame machine, `PendingOk`, says no parked entry resumes with
`Resume.continueWith`: that constructor is dead in the machine, and the term instance has no
reading for it. The evaluator keeps it: an evaluation keeps the parks, or installs one that resumes
with the void answer or the collected exits (`Moves.Parking`).
-/

set_option autoImplicit false

namespace Effect4.Program.Sched

open Effect4 Effect4.Machine Effect4.Program

variable {table : RowTable}

theorem pendingOk_parkVoid {f : FRun} (hf : PendingOk f) (token : Nat) (waitingOn : Option FiberId)
    (remaining : List FiberId) (collected : List ExitV) (failFast : Bool) :
    PendingOk (f.park ⟨token, waitingOn, remaining, collected, Resume.void, failFast⟩) :=
  pendingOk_park hf _ (fun _ h => nomatch h)

/-- **The waiting-field classification keeps the book's invariant.** -/
theorem _root_.Effect4.Program.Moves.Parking.pendingOk {m : FMachine} {f : FRun}
    {it : Moves.ParkIter} (held : Moves.Parking m f it) (hf : PendingOk f) : PendingOk it.fiber := by
  cases held with
  | kept _ pending _ _ => exact pendingOk_of_fields hf pending
  | installed wait _ _ _ pending resume _ =>
    refine pendingOk_of_fields (pendingOk_park hf wait ?_) pending
    intro name same
    rcases resume with void | exits
    · exact nomatch void.symm.trans same
    · exact nomatch exits.symm.trans same

theorem evaluatePrim_pendingOk (i : FInterp) (m : FMachine) (f : FRun) (y : Bool) (hf : PendingOk f) :
    PendingOk (evaluatePrim i m f y).fiber :=
  (Moves.evaluatePrim_parking i m f y).pendingOk hf

theorem evaluateNative_pendingOk (root : NativeEff) (m : FMachine) (f : FRun) (y : Bool)
    (hf : PendingOk f) : PendingOk (evaluateNative root m f y table).fiber :=
  (Moves.evaluateNative_parking root table m f y).pendingOk hf

theorem iteration_pendingOk (root : NativeEff) (m : FMachine) (f : FRun) (y : Bool) (hf : PendingOk f) :
    letI := evaluatorFor root table
    PendingOk (iteration (interpOf root table) m f y).fiber :=
  (Moves.iteration_parking root table (interpOf root table) m f y).pendingOk hf

end Effect4.Program.Sched
