import Effect4.Laws.Run.Outcome

/-!
Counterexample E4-HOST-CE-013.
Concept: host-session-protocol R12, boundary of the planned goal `rows-divergence-adequate`.
Consumer: the round count inside the premise of `Run.rows_divergence_adequate`.

The goal's first statement fixed the round count and ranged over budgets alone. A drive spends a
round on each flush and on each answer. A long loop yields, and the drive resumes it with a flush.
With no round left the run stays yielded: it has no exit and waits on no call, at every budget.
Its chain finishes all the same, so the statement called a finishing program divergent.
The lines below are finite evaluations at the budgets they list, and no proof over every budget.
-/

set_option autoImplicit false

namespace Test.Counterexamples.DriveRounds

open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Denote Effect4.Run

/-- A program that counts from 0 to `limit`, one `succeed` a turn. -/
def count (limit : Nat) : NativeEff :=
  .iterate none (.lit (.nat 0))
    (.app "lt" (.cons (.var 0) (.cons (.lit (.nat limit)) .nil)))
    (.app "add" (.cons (.var 0) (.cons (.lit (.nat 1)) .nil))) (.var 0) (.succeed (.lit .unit))

/-- One host call, then the count. -/
def callThenCount (limit : Nat) : NativeEff :=
  .bind (.perform (.external 0) (.lit (.nat 2))) (.iterate none (.lit (.nat 0))
    (.app "lt" (.cons (.var 1) (.cons (.lit (.nat limit)) .nil)))
    (.app "add" (.cons (.var 1) (.cons (.lit (.nat 1)) .nil))) (.var 1) (.succeed (.lit .unit)))

def table : RowTable := Authoring.RowDef.table [Authoring.Row.host "Host.wait" .nat .nat]

/-- The host answers each request with the request, as an exit. -/
def echo : Run.Reactor Unit := fun _ request st => some (.ofExit (.success request), st)

/-- Whether the driven run exited, and whether it waits on a call; `none` if it is not admitted. -/
def driven (p : NativeEff) (fuel rounds : Nat) : Option (Bool × Bool) :=
  match Api.admitProgram p (.ofTable table) with
  | .ok admitted =>
    let run := (Run.runWith ⟨.ofTable table, p, admitted⟩ echo () "rounds"
      { fuel := fuel, compileFuel := 4096 } rounds).1
    some (run.exit.isSome, !(Program.awaits run.machine).isEmpty)
  | .error _ => none

/-- Whether the program's chain at depth `k` finishes under the same host. -/
def finishes (p : NativeEff) (k : Nat) : Bool :=
  match (rowsHost (reactorHost table echo)).run ((effChain table p []).approx k)
      (Stores.empty, ()) with
  | some (some _, _) => true
  | _ => false

-- Both programs are in the goal's fragment.
#guard LoopedRows (count 3000) && LoopedDataRows table (count 3000)
#guard LoopedRows (callThenCount 3000) && LoopedDataRows table (callThenCount 3000)

-- With no round, the count neither exits nor waits at any of these budgets.
#guard [0, 100, 5000, 100000].map (driven (count 3000) · 0) ==
  List.replicate 4 (some (false, false))
-- One host call uses the one round, so the count after it is left yielded in the same way.
#guard [5000, 100000].map (driven (callThenCount 3000) · 1) == List.replicate 2 (some (false, false))

-- One more round exits, and both chains finish. So neither diverges.
#guard driven (count 3000) 100000 1 == some (true, false)
#guard driven (callThenCount 3000) 100000 2 == some (true, false)
#guard finishes (count 3000) 4000 && finishes (callThenCount 3000) 4000

end Test.Counterexamples.DriveRounds
