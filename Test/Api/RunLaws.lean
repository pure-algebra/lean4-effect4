import Effect4.Laws.Api.Fairness
import Effect4.Program.Profile
import Test.Program.CompileContract

/-! The laws of the command budget and of the queue of armed owners, read at runs of `Api.replay`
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

/-! ## The queue of armed owners -/

/-- The root forks two children inside a scoped region. Their starts are tasks on its dispatcher. -/
def twoChildren : Api.Program :=
  .scoped (.bind (.withFiber (.fork (.succeed (.lit (.nat 1))) deferredChild))
    (.withFiber (.fork (.succeed (.lit (.nat 2))) deferredChild)))

/-- The machine of `twoChildren` when the root has run: the root's dispatcher waits for a turn. -/
def armed : Api.Machine := (Api.replay twoChildren 100 [Api.evaluate] [] 100).machine

#guard armed.armed = [Api.root]

-- Control: with too little command budget for its turn the premise `FlushRuns` fails.
#guard !(FlushRuns (evaluator := evaluatorFor twoChildren []) (interpOf twoChildren []) 1 1 armed)

/-! ### A queue of more than one fiber -/

def daemon : Supervision.ForkOptions := ⟨false, true, .inherit⟩

/-- A child that waits on its host in a scoped region, and then forks a fiber of its own. -/
def child : Api.Program :=
  .scoped (.bind waiting (.withFiber (.fork (.succeed (.lit (.nat 9))) daemon)))

def forks : Nat → Api.Program
  | 0 => .succeed (.lit (.nat 0))
  | n + 1 => .bind (.withFiber (.fork child daemon)) (forks n)

/-- The root forks `n` children. -/
def parent (n : Nat) : Api.Program := .scoped (forks n)

/-- Each child runs to its host call, and the host answers each call. -/
def answered (n : Nat) : List Api.Decision :=
  [Api.evaluate, Api.flush] ++ (List.range n).map fun i =>
    .answerAsync ⟨i + 1⟩ i (.ofExit (.success (.nat 7)))

/-- The machine at which each of the `n` children is queued: the start of the fiber that it forked
is a task on its dispatcher. -/
def queued (n : Nat) : Api.Machine := (Api.replay (parent n) 60 (answered n) waitTable 60).machine

/-- `FlushRuns` at the queue of `n` children. -/
def runs (n fuel : Nat) : Bool :=
  FlushRuns (evaluator := evaluatorFor (parent n) waitTable) (interpOf (parent n) waitTable) fuel
    (queued n).armed.length (queued n)

/-- Whether the flush decision serves an owner. -/
def served (n fuel : Nat) (owner : FiberId) : Bool :=
  Services (evaluator := evaluatorFor (parent n) waitTable) (interpOf (parent n) waitTable) fuel
    (queued n) owner .flush

#guard (queued 2).armed = [⟨1⟩, ⟨2⟩]

/-- The law at each queue of this kind. A run reaches the machine, so the order of the queue is no
premise: that it holds no fiber twice, and that each queued fiber exists. -/
theorem all_served (n fuel : Nat) (enough : runs n fuel = true)
    (bound : (queued n).armed.length ≤ fuel) :
    ∀ owner ∈ (queued n).armed, served n fuel owner = true := fun owner member =>
  (Api.flush_fair (parent n) waitTable 60 fuel (queued n)
    (Api.replay_reachable (parent n) 60 (answered n) waitTable 60) enough bound owner member).2

/-- The flush serves both children. -/
theorem both_served : ∀ owner ∈ (queued 2).armed, served 2 60 owner = true :=
  all_served 2 60 (by decide +kernel) (by decide +kernel)

-- Control: one round does not reach the second child, so the bound on the rounds is exact here.
#guard !(FiredWithin (evaluator := evaluatorFor (parent 2) waitTable)
  (interpOf (parent 2) waitTable) 60 1 (queued 2) ⟨2⟩)

-- `E4-LIVE-CE-003`: the command budget suffices for each turn, and it is less than the length of
-- the queue. A flush decision has as many rounds as its command budget, so it leaves two owners.
#guard (queued 7).armed.length = 7
#guard runs 7 5
#guard (List.range 7).map (fun i => served 7 5 ⟨i + 1⟩) =
  [true, true, true, true, true, false, false]
#guard (stepDecision (evaluator := evaluatorFor (parent 7) waitTable)
  (interpOf (parent 7) waitTable) 5 (queued 7) .flush).armed = [⟨6⟩, ⟨7⟩]
#guard runs 7 7 && (queued 7).armed.all (served 7 7)

/-! ### A fair tape -/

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
