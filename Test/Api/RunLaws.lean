import Effect4.Laws.Api.Fairness
import Effect4.Program.Profile
import Test.Program.CompileContract

/-! The laws of the command budget and of the ready queue, read at runs of `Api.replay`
(`src/Effect4/Laws/Api/Fuel.lean`, `src/Effect4/Laws/Api/Fairness.lean`). The programs take the two
paths that the bare primitive evaluator does not have: a host call, and a scoped region. -/
set_option autoImplicit false
set_option maxRecDepth 10000

namespace Test.Api.RunLaws
open Effect4 Effect4.Machine Effect4.Machine.Scheduling Effect4.Program
open Test.Syntax.CompileContract (pScoped deferredChild)

/-! ## The command budget -/

/-- A program that waits on its host, unfinished at each budget. -/
def waiting : Api.Program := .perform (.external 0) (.lit (.nat 7))
def waitTable : RowTable := [Profile.Scalar.waitRow]

/-- A run that waits on its host is the same run at each larger command budget. -/
theorem waiting_same (f : Nat) (le : 40 ≤ f) :
    Api.replay waiting f [Api.evaluate, Api.flush] waitTable 32 =
      Api.replay waiting 40 [Api.evaluate, Api.flush] waitTable 32 :=
  (Api.replay_mono_fuel waiting _ waitTable 32 le).1 (by decide)

/-- A finished run stays, by the outcome alone. -/
theorem finished_same (p : Api.Program) (f f' cf : Nat) (tape : List Api.Decision)
    (table : RowTable) (le : f ≤ f') (ended : (Api.replay p f tape table cf).outcome = .finished) :
    Api.replay p f' tape table cf = Api.replay p f tape table cf :=
  (Api.replay_mono_fuel p tape table cf le).1 fun spent => by
    have unfinished := Api.replay_commandFuel p f tape table cf spent
    rw [ended] at unfinished
    cases unfinished

-- Control: where the command budget ran out, the exit can change and the trace grows.
#guard (Api.replay pScoped 4 [Api.evaluate, Api.flush] [] 400).reasons.contains .commandFuel
#guard (Api.replay pScoped 4 [Api.evaluate, Api.flush] [] 400).exit = none
#guard (Api.replay pScoped 100 [Api.evaluate, Api.flush] [] 400).exit ≠ none
#guard (List.range 40).all fun f =>
  (Api.replay pScoped f [Api.evaluate, Api.flush] [] 400).trace.isPrefixOf
    (Api.replay pScoped (f + 1) [Api.evaluate, Api.flush] [] 400).trace
-- Control: the compile budget must be the same. It follows the command budget when a caller names
-- none, and then two runs that both had enough command budget can differ.
#guard (Api.replay waiting 0 [] waitTable).reasons = [.compileFuel Api.root, .awaitDecision]
#guard (Api.replay waiting 40 [] waitTable).reasons = [.awaitDecision]

/-! ## The ready queue -/

/-- The root forks two children that wait for a turn, inside a scoped region. -/
def twoChildren : Api.Program :=
  .scoped (.bind (.withFiber (.fork (.succeed (.lit (.nat 1))) deferredChild))
    (.withFiber (.fork (.succeed (.lit (.nat 2))) deferredChild)))

/-- The machine of `twoChildren` when the root has run: the root's dispatcher waits for a turn. -/
def armed : Api.Machine := (Api.replay twoChildren 100 [Api.evaluate] [] 100).machine

#guard armed.armed = [Api.root]

/-- The flush serves the queued owner of a program with a scoped region. -/
theorem armed_served : ∀ owner ∈ armed.armed,
    FiredWithin (evaluator := evaluatorFor twoChildren []) (interpOf twoChildren []) 100 1 armed
      owner = true :=
  Api.flush_fair twoChildren [] 100 1 armed (by decide) (by decide) (by decide)

-- Control: with too little command budget the premise fails.
#guard !(FlushReady (evaluator := evaluatorFor twoChildren []) (interpOf twoChildren []) 1 1 armed)

/-- The tape `[evaluate, flush]` is fair for `twoChildren`: the flush serves the one owner that the
evaluation armed, and nothing is armed before it or after it. -/
theorem twoChildren_fair : FairTape (evaluator := evaluatorFor twoChildren [])
    (interpOf twoChildren []) 100 (Api.load twoChildren 100) [Api.evaluate, Api.flush] := by
  letI := evaluatorFor twoChildren []
  let after (pre : List Api.Decision) : List FiberId :=
    (replayEval (interpOf twoChildren []) 100 pre (Api.load twoChildren 100)).machine.armed
  intro pre suffix same _ _ owner member
  change owner ∈ after pre at member
  match pre, same with
  | [], _ =>
    rw [show after [] = [] by decide] at member
    cases member
  | [_], same =>
    cases same
    rw [show after [Api.evaluate] = [Api.root] by decide] at member
    cases List.mem_singleton.mp member
    exact ⟨[], Api.flush, [], rfl, by decide, by decide⟩
  | [_, _], same =>
    cases same
    rw [show after [Api.evaluate, Api.flush] = [] by decide] at member
    cases member
  | _ :: _ :: _ :: _, same => cases same

/-- So the run leaves no owner armed. -/
theorem twoChildren_unarmed :
    (Api.replay twoChildren 100 [Api.evaluate, Api.flush] [] 100).machine.armed = [] :=
  Api.fairTape_unarmed twoChildren _ [] 100 100 twoChildren_fair (by decide) (by
    have ended : (Api.replay twoChildren 100 [Api.evaluate, Api.flush] [] 100).outcome =
      .finished := by decide
    intro why halted
    rw [ended] at halted
    cases halted)

end Test.Api.RunLaws
