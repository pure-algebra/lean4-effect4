import Effect4.Laws.Api.ControlTreeRuns
import Effect4.Api
import Effect4.Run

/-!
# Control trees: readers and red controls

Readers of the claims `control-tree-congruence`, `control-tree-blocks`, `control-tree-runs` and
`call-chain-equivalence` at real programs, and the controls that show why each premise stands.
`E4-DEN-CE-006` is the first control. `E4-DEN-CE-007` and `E4-DEN-CE-008` show where equality of
control trees stops: a layer reference, and a yield. `E4-DEN-CE-009` shows a law that is false.
-/

set_option autoImplicit false

namespace Test.Program.ControlTreeContract

open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Denote Effect4.Program.Control

private def value (n : Nat) : NativeEff := .succeed (.lit (.nat n))

/-! ## `E4-DEN-CE-006`: the call trees answer one exit for two different scopes -/

/-- The chains alone relate the two scopes: `denoteRowsB` answers one exit for both. -/
theorem scopes_have_one_chain (env : List Val) :
    effChain [] (.scoped (value 1)) env = effChain [] (.scoped (value 2)) env := rfl

#guard (Api.run (.scoped (value 1)) 60).exit = some (.success (.nat 1))
#guard (Api.run (.scoped (value 2)) 60).exit = some (.success (.nat 2))

/-- The relation refuses them. -/
theorem scopes_not_equivalent : ¬ EffEquiv [] (.scoped (value 1)) (.scoped (value 2)) :=
  fun h => absurd h.left (by decide)

/-- Their control trees differ. -/
theorem scopes_differ : ¬ SameTree [] (.scoped (value 1)) (.scoped (value 2)) := by
  intro h
  injection congrFun h [] with _ bodies
  injection congrFun bodies () with exits
  injection exits with values
  injection values with same
  exact absurd same (by decide)

/-- A scope is no mask, whatever the bodies are. -/
theorem scope_is_no_mask (a b : NativeEff) : ¬ SameTree [] (.scoped a) (.uninterruptible b) := by
  intro h
  injection congrFun h [] with op
  cases op

/-! ## Exchange at an address -/

/-- A handler inside a fork inside a scope. -/
private def around (e : NativeEff) : NativeEff :=
  .scoped (.withFiber (.fork (.catchCause e (value 0))
    { startImmediately := false, daemon := false, maskMode := .inherit }))

example (e : NativeEff) : SameTree [] (around (.suspend e)) (around e) :=
  (SameTree.suspend_remove e).replaceAt (root := around e) (path := [0, 0, 0, 0]) rfl rfl rfl

-- Two exchanges, one after the other, at two spellings of a failure and of a call.
example (error request : Term) :
    SameTree [] (.exit (.bind (.perform (.call 0) request) (.fail error)))
      (.exit (.bind (.invoke 0 request .nil) (.failCause (.fail error)))) :=
  ((SameTree.call_invoke 0 request).replaceAt
      (root := .exit (.bind (.perform (.call 0) request) (.fail error))) (path := [0, 0])
      rfl rfl rfl).trans
    ((SameTree.fail_failCause error).replaceAt
      (root := .exit (.bind (.invoke 0 request .nil) (.fail error))) (path := [0, 1]) rfl rfl rfl)

/-! ## Equal trees are finer than equal observations, and coarser than equal steps -/

/-- A loop that never turns, and its result: equivalent under every host, with different trees. -/
private def idle : NativeEff :=
  .iterate none (.lit (.nat 0)) (.lit (.bool false)) (.lit .unit) (.lit (.nat 1)) (value 1)

theorem idle_equivalent : EffEquiv [] idle (value 1) := by
  refine ⟨by decide, by decide, fun env => ⟨Chain.refines_of_below fun k => ⟨0, ?_⟩,
    Chain.refines_of_below fun _ => ⟨1, Effects.Program.Approx.refl _⟩⟩⟩
  cases k with
  | zero => exact .cut _
  | succ _ => exact Effects.Program.Approx.refl _

theorem idle_differs : ¬ SameTree [] idle (value 1) := by
  intro h
  cases congrFun h []

/-- The machine counts the suspension, so one budget separates two programs with one tree. No
theorem over `treeOf` can state equal runs at every budget. -/
theorem budget_separates : (Api.run (value 1) 3).exit.isSome = true ∧
    (Api.run (.suspend (value 1)) 3).exit.isSome = false := by
  constructor <;> decide

/-! ## A definition block is compared by all its parts, and its completed runs agree -/

private def unitDef : DefDecl := { name := "f", request := .unit, answer := .nat }

/-- One definition, and a main program that calls it. -/
private def calling (body : NativeEff) (layers : LayerTerms NativeOp := .nil) : NativeEff :=
  .defs [unitDef] (.cons body .nil) (.perform (.call 0) (.lit .unit)) layers

/-- An exchange inside a definition body. -/
theorem body_exchanged (e : NativeEff) : SameTree [] (calling (.suspend e)) (calling e) :=
  (SameTree.suspend_remove e).replaceAt (root := calling e) (path := [0, 0]) rfl rfl rfl

/-- Different bodies give different trees. The two blocks run to 1 and to 2. -/
theorem bodies_differ : ¬ SameTree [] (calling (value 1)) (calling (value 2)) := by
  intro h
  injection congrFun h [] with _ bodies
  injection congrFun bodies (some (0, [])) with exits
  injection exits with values
  injection values with same
  exact absurd same (by decide)

#guard (Api.run (calling (value 1)) 60).exit = some (.success (.nat 1))
#guard (Api.run (calling (value 2)) 60).exit = some (.success (.nat 2))

/-- Different shared layers give different trees. -/
theorem layers_differ (e : NativeEff) (key : ServiceKey) :
    ¬ SameTree [] (calling e (.cons (.succeed key (.nat 7)) .nil))
      (calling e (.cons (.succeed key (.nat 8)) .nil)) := by
  intro h
  injection congrFun h [] with op
  injection op with _ _ layers
  injection layers with layer
  injection layer with _ values
  exact absurd values (by decide)

/-- **A reader of `control-tree-runs`**: a suspension in a definition body changes no completed run
of the module, whatever the budgets are. -/
theorem suspension_in_body {e : NativeEff} (block : BlockRows [] (calling e) = true) {σ : Type}
    {host : Effects.Comodel (RowSig []) σ} {start : σ} {s t : Run} {exitA exitB : ExitV}
    {finishA finishB : σ}
    (runA : Run.Completed host (calling (.suspend e)) start s exitA finishA)
    (runB : Run.Completed host (calling e) start t exitB finishB) :
    exitA = exitB ∧ s.machine.state = t.machine.state ∧ finishA = finishB :=
  (body_exchanged e).completed_blocks block block runA runB

/-- A cell in a definition body. -/
private def celled : NativeEff := .bind (.perform .refMake (.lit (.nat 7))) (.perform .refGet (.var 1))

#guard BlockRows [] (calling celled)

/-- A run under a host that answers nothing meets the premises of `Run.Completed` that a run
decides, and it exits with `n`. -/
private def completes (e : NativeEff) (n : Nat) : Bool :=
  (Api.Built.ofProgram (.ofTable []) e).toOption.any fun b =>
    let run := (Run.runWith b (fun _ _ (_ : Unit) => none) () "calling").1
    Run.funded run && Run.atRest run && Run.hostDriven run && run.exit = some (.success (.nat n))

-- Both runs are completed runs, with one exit.
#guard completes (calling celled) 7
#guard completes (calling (.suspend celled)) 7

-- The machine reads definitions at the root only, and the checker refuses a block elsewhere. So
-- `suspend_remove` at a root block relates a program that types and one that dies at its call.
#guard (Api.typeOf (calling celled)).isSome && (Api.typeOf (.suspend (calling celled))).isNone
#guard (Api.run (.suspend (calling celled)) 60).exit = some (.failure (Cause.die Defect.badName))

/-! ## What follows a block -/

/-- A block at the head of a bind. The block is not the root, so `BlockRows` refuses the program. -/
private def blockThenTail : NativeEff := .bind (.defs [] .nil (value 1) .nil) (value 9)

/-- The control for `flatProgram`: it reads the program after the block, as the machine does. -/
theorem tail_after_block (k : Nat) : flatProgram k (treeOf [] blockThenTail []) emptyCtx =
    pure (some (.success (.nat 9))) := rfl

#guard (Api.run blockThenTail 60).exit = some (.success (.nat 9))

/-! ## Where equality of control trees stops -/

private def key : ServiceKey := ⟨⟨4⟩, ⟨4⟩⟩

private def twoLayers : NativeEff :=
  .provideLayer (.merge (.succeed key (.nat 7)) (.succeed key (.nat 8))) false (.succeed (.lit .unit))

/-- A second provision that names a layer of the first program by its path. -/
private def referring (first : NativeEff) : NativeEff :=
  .bind first (.provideLayer (.ref [0, 0, 0]) false (.service key))

/-- `E4-DEN-CE-007`: a layer reference is an absolute path. The suspension moves the layers one
level down, so the reference names another layer. -/
theorem one_tree_two_layers : SameTree [] (referring (.suspend twoLayers)) (referring twoLayers) :=
  (SameTree.suspend_remove twoLayers).replaceAt (root := referring twoLayers) (path := [0]) rfl rfl rfl

#guard (Api.typeOf (referring (.suspend twoLayers))).isSome && (Api.typeOf (referring twoLayers)).isSome
#guard [2000, 20000].all fun fuel =>
  (Api.run (referring (.suspend twoLayers)) fuel).exit = some (.success (.nat 8)) &&
    (Api.run (referring twoLayers) fuel).exit = some (.success (.nat 7))

/-- A layer in a branch that never runs, and a reference to it. -/
private def dead (n : Nat) : NativeEff :=
  .bind (.select (.lit (.bool true)) .bool (value 0)
      (.provideLayer (.succeed key (.nat n)) false (.service key)))
    (.provideLayer (.ref [0, 1, 0]) false (.service key))

/-- `E4-DEN-CE-007` with no move: the branch is not in the tree, and the reference reads its text. -/
theorem one_tree_dead_layer : SameTree [] (dead 7) (dead 8) := rfl

#guard (Api.typeOf (dead 7)).isSome && (Api.typeOf (dead 8)).isSome
#guard [2000, 20000].all fun fuel => (Api.run (dead 7) fuel).exit = some (.success (.nat 7)) &&
  (Api.run (dead 8) fuel).exit = some (.success (.nat 8))

private def countKey : ServiceKey := ⟨⟨102⟩, ⟨7⟩⟩

private def app (atom : String) (args : List Term) : Term := .app atom (args.foldr .cons .nil)

/-- A layer that counts its builds, and answers the count. -/
private def counting : LayerTerm NativeOp :=
  .effect key (.bind (.service countKey) (.perform (.refUpdateAndGetWith (app "succ" [.var 1])) (.var 0)))

/-- Two arms that hold one layer each. The first arm refers to the layer of the arm at `[1, 0, 0]`:
its own layer when that arm runs first, and a dead copy when it does not. -/
private def twoArms (first : Bool) : NativeEff :=
  let sharing := .provideLayer counting false (.provideLayer (.ref [1, 0, 0, 0]) false (.service key))
  let once := .provideLayer counting false (.service key)
  .bind (.perform .refMake (.lit (.nat 0))) (.provideService countKey (.var 0)
    (if first then .select (.lit (.bool true)) .bool sharing once
      else .select (.lit (.bool false)) .bool once sharing))

/-- `E4-DEN-CE-007` at one layer text: a layer's identity is its path, and a tree does not hold it. -/
theorem one_tree_two_builds : SameTree [] (twoArms true) (twoArms false) := rfl

#guard (Api.typeOf (twoArms true)).isSome && (Api.typeOf (twoArms false)).isSome
#guard (Api.run (twoArms true) 9000).exit = some (.success (.nat 1))
#guard (Api.run (twoArms false) 9000).exit = some (.success (.nat 2))

private def readCell : NativeEff := .perform .refGet (.var 0)

/-- A cell, a child that adds one to it when it runs, and a last program. The fiber yields after
nine operations. -/
private def racing (last : NativeEff) : NativeEff :=
  .bind (.perform .refMake (.lit (.nat 0)))
    (.provideService Env.maxOpsKey (.lit (.nat 9))
      (.bind (.withFiber (.fork (.perform (.refUpdateWith (.lit (.nat 1))) (.var 0))
        { startImmediately := false, daemon := false, maskMode := .inherit })) last))

/-- `E4-DEN-CE-008`: a yield follows from the count of the operations. The suspension moves the
yield before the last read, and the child writes the cell at that yield. -/
theorem one_tree_two_yields : SameTree [] (racing (.suspend readCell)) (racing readCell) :=
  (SameTree.suspend_remove readCell).replaceAt (root := racing readCell) (path := [1, 0, 1]) rfl rfl rfl

#guard [60, 200, 5000].all fun fuel =>
  (Api.run (racing readCell) fuel).exit = some (.success (.nat 0)) &&
    (Api.run (racing (.suspend readCell)) fuel).exit = some (.success (.nat 1))

/-- A block with one fiber: a loop, then a read of the clock. -/
private def timed (body : NativeEff) : NativeEff :=
  .defs [] .nil (.bind (.iterate none (.lit (.nat 0)) (app "lt" [.var 0, .lit (.nat 1030)])
    (app "succ" [.var 0]) (.lit .unit) body) (.perform .clockNow (.lit .unit))) .nil

/-- `E4-DEN-CE-008` with one fiber, on `BlockRows`: the suspension takes the loop over the default
yield budget, and the host moves the clock at that yield. -/
theorem one_tree_two_clocks : SameTree [] (timed (.suspend (value 7))) (timed (value 7)) :=
  (SameTree.suspend_remove (value 7)).replaceAt (root := timed (value 7)) (path := [1, 0, 0]) rfl rfl rfl

/-- The premises of `Run.Completed` that a run decides, and its exit, with one clock step after the
first turn. -/
private def withClock (e : NativeEff) : Option (List Bool × Option ExitV) :=
  (Api.Built.ofProgram (.ofTable []) e).toOption.map fun b =>
    let run := (((Run.open b "clock" { fuel := 20000, compileFuel := 20000 }).control Api.evaluate).control
      (Api.TestClock.adjust (ClockMillis.ofNat 5))).control Api.flush
    ([Run.funded run, Run.atRest run, Run.hostDriven run], run.exit)

-- The control for `Run.Completed.driven`: every other premise holds, and the exits differ.
#guard BlockRows [] (timed (value 7)) && (Api.typeOf (timed (value 7))).isSome
#guard withClock (timed (value 7)) == some ([true, true, false], some (.success (.nat 0)))
#guard withClock (timed (.suspend (value 7))) == some ([true, true, false], some (.success (.nat 5)))

/-! ## `E4-DEN-CE-009`: equal trees at one environment, and an interruption -/

private def addOne : NativeEff := .perform (.refUpdateAndGetWith (app "succ" [.var 3])) (.var 0)

/-- The right unit of `bind`, at an environment of three values. -/
private def addOneThen : NativeEff := .bind addOne (.succeed (.var 3))

/-- A counter, a cell for the exit that the finalizer reads, and a body under the finalizer. -/
private def watched (body : NativeEff) : NativeEff :=
  .bind (.perform .refMake (.lit (.nat 0))) (.bind (.exit (.succeed (.lit (.nat 9))))
    (.bind (.perform .refMake (.var 1))
      (.onExit body (.perform .refSet (app "pair" [.var 2, .var 3])))))

private theorem bind_done : ∀ tree : ControlTree [], tree.bind .done = tree
  | .done _ => rfl
  | .call op next => congrArg (ControlTree.call op) (funext fun a => bind_done (next a))
  | .ctl op body next => congrArg (ControlTree.ctl op body) (funext fun a => bind_done (next a))

private theorem unit_here (a b c : Val) :
    treeOf [] addOneThen [a, b, c] = treeOf [] addOne [a, b, c] := by
  have last : (onSuccess fun v => treeOf [] (.succeed (.var 3)) ([a, b, c] ++ [v])) =
      (.done : ExitV → ControlTree []) := by
    funext exit
    cases exit <;> rfl
  exact (congrArg (treeOf [] addOne [a, b, c]).bind last).trans (bind_done _)

theorem one_tree_here : treeOf [] (watched addOneThen) [] = treeOf [] (watched addOne) [] := by
  refine congrArg (ControlTree.call _) (funext fun a => congrArg (ControlTree.call _) (funext fun c =>
    congrArg (node .ensuring) (funext fun o => ?_)))
  cases o with
  | none => exact unit_here a _ c
  | some _ => rfl

/-- The write is done, and the finalizer reads an interrupt, when the root yields after `budget`
operations and is interrupted there. -/
private def writtenThenInterrupted (e : NativeEff) (budget : Nat) : Bool :=
  let run := Api.replay (.provideService Env.maxOpsKey (.lit (.nat budget)) e) 400
    [Api.evaluate, .interruptFrom none ReasonAnnotations.empty Api.root, Api.flush]
  match run.machine.state.refs with
  | [.nat 1, seen] => match exitOfVal seen with
    | some (.failure _) => true
    | _ => false
  | _ => false

#guard (Api.typeOf (watched addOne)).isSome && (Api.typeOf (watched addOneThen)).isSome
#guard ((List.range 60).filter (writtenThenInterrupted (watched addOne))) = []
#guard ((List.range 60).filter (writtenThenInterrupted (watched addOneThen))) = [22]

end Test.Program.ControlTreeContract
