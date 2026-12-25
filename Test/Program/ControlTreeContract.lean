import Effect4.Laws.Api.ControlTreeRuns
import Effect4.Laws.Api.HostDrive
import Effect4.Api
import Effect4.Run

/-!
# Control trees: readers and red controls

Readers of the claims `control-tree-congruence`, `control-tree-blocks`, `control-tree-runs` and
`call-chain-equivalence` at real programs, and the controls that show why each premise stands.
`E4-DEN-CE-006` is the first control. `E4-DEN-CE-007` and `E4-DEN-CE-008` show where equality of
control trees stops: a layer reference, and a yield. `E4-DEN-CE-009` shows a law that is false.
`E4-DEN-CE-010` shows where the transparency of a mask stops: a read of the mask flag.
`loop_text_apart` shows that a loop's test stands in the tree as text.
-/

set_option autoImplicit false

namespace Test.Program.ControlTreeContract

open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Denote Effect4.Program.Control

private def value (n : Nat) : NativeEff := .succeed (.lit (.nat n))

/-! ## What a loop node holds, and what `BlockRows` admits of scopes and the clock -/

/-- A loop that never runs its body, with this test. -/
private def neverRuns (test : Term) : NativeEff :=
  .iterate none (.lit .unit) test (.lit .unit) (.lit (.nat 1)) (value 1)

/-- The test of the loop at the head of a tree. -/
private def testAtHead : ControlTree [] → Option Term
  | .ctl (.loop header _) _ _ => some header.test
  | _ => none

/-- Two loops whose tests both answer `false` have different control trees: a loop node holds the
test as text. Both are in `BlockRows`, but their trees differ, so `SameTree.completed_blocks` says
nothing of this pair. -/
theorem loop_text_apart : ¬ SameTree [] (neverRuns (.lit (.bool false)))
    (neverRuns (.app "not" (.cons (.lit (.bool true)) .nil))) := by
  intro same
  have tests : some (Term.lit (.bool false)) =
      some (Term.app "not" (.cons (.lit (.bool true)) .nil)) :=
    congrArg testAtHead (congrFun same [])
  cases tests

#guard BlockRows [] (neverRuns (.lit (.bool false))) &&
  BlockRows [] (neverRuns (.app "not" (.cons (.lit (.bool true)) .nil)))

-- a program of the fragment can make a scope and read the clock, but not sleep or open a region
#guard BlockRows [] (.perform (.scopeMake .sequential) (.lit .unit)) &&
  BlockRows [] (.perform .clockNow (.lit .unit))
#guard !BlockRows [] (.perform .sleep (.lit (.nat 1))) && !BlockRows [] (.scoped (value 1))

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

/-! ## Masks -/

/-- `uninterruptibleMask`: the flag is saved, the body is masked, and `restore` runs its part under
the saved flag. The environment holds `depth` values. -/
private def saving (depth : Nat) (e : NativeEff) : NativeEff :=
  .bind (.withFiber .getInterruptible) (.uninterruptible (.restore (.var depth) e))

/-- **A reader of the mask equations of the block meaning**: under `uninterruptibleMask`, `restore`
gives its part the flag of the caller. -/
theorem restored_flag (table : RowTable) (bodies : List NativeEff) (k : Nat)
    (params : List (ParamTreeB table)) (e : NativeEff) (here : Ambient) (env : List Val) :
    denoteBlockB table bodies k params (saving env.length e) here env =
      denoteBlockB table bodies k params e here (env ++ [Val.savedMask here.interruptible]) := by
  have saved : (evalTerm (env ++ [Val.savedMask here.interruptible]) (.var env.length)).bind
      Val.savedMask? = some here.interruptible := by
    change ((env ++ [_])[env.length]?).bind _ = _
    rw [List.getElem?_concat_length]
    exact Val.savedMask?_savedMask _
  unfold saving
  rw [denoteBlockB_bind, denoteBlockB_getInterruptible]
  refine (denoteBlockB_uninterruptible ..).trans ?_
  rw [denoteBlockB_restore, saved]
  obtain ⟨ctx, _ | _⟩ := here <;> rfl

/-- **A reader of `control-tree-runs` under a mask**: a suspension in a masked body changes no
completed run. -/
theorem suspension_in_mask {e : NativeEff} (block : BlockRows [] (calling (saving 1 e)) = true)
    {σ : Type} {host : Effects.Comodel (RowSig []) σ} {start : σ} {s t : Run}
    {exitA exitB : ExitV} {finishA finishB : σ}
    (runA : Run.Completed host (calling (saving 1 (.suspend e))) start s exitA finishA)
    (runB : Run.Completed host (calling (saving 1 e)) start t exitB finishB) :
    exitA = exitB ∧ s.machine.state = t.machine.state ∧ finishA = finishB :=
  ((SameTree.suspend_remove e).replaceAt (root := calling (saving 1 e)) (path := [0, 0, 1, 0, 0])
    rfl rfl rfl).completed_blocks block block runA runB

/-- **A reader of `Run.Completed.agree`**: a mask around the main program changes no completed run,
when the main program and the definitions read no flag. The two trees differ, so `SameTree` does not
relate them. -/
theorem masked_main_runs_alike {decls : List DefDecl} {bodies : Effs NativeOp} {main : NativeEff}
    {table : RowTable} (defined : ∀ j v, Flagless (definitions table bodies.toList j v))
    (flagless : Flagless (treeOf table main []))
    (masked : BlockRows table (.defs decls bodies (.uninterruptible main) .nil) = true)
    {σ : Type} {host : Effects.Comodel (RowSig table) σ} {start : σ} {s t : Run}
    {exitA exitB : ExitV} {finishA finishB : σ}
    (runA : Run.Completed host (.defs decls bodies (.uninterruptible main) .nil) start s exitA
      finishA)
    (runB : Run.Completed host (.defs decls bodies main .nil) start t exitB finishB) :
    exitA = exitB ∧ s.machine.state = t.machine.state ∧ finishA = finishB :=
  runA.agree runB masked masked fun k => by
    rw [denoteBlockB_defs, denoteBlockB_defs]
    exact denoteBlockB_mask defined flagless k .root

/-- The same reader at a plain program: a mask around the whole program changes no completed run. -/
theorem masked_program_runs_alike {program : NativeEff} {table : RowTable}
    (rows : BodyRows table program = true) (flagless : Flagless (treeOf table program []))
    {σ : Type} {host : Effects.Comodel (RowSig table) σ} {start : σ} {s t : Run}
    {exitA exitB : ExitV} {finishA finishB : σ}
    (runA : Run.Completed host (.uninterruptible program) start s exitA finishA)
    (runB : Run.Completed host program start t exitB finishB) :
    exitA = exitB ∧ s.machine.state = t.machine.state ∧ finishA = finishB :=
  runA.agree runB (blockRows_of_bodyRows (e := .uninterruptible program) rows)
    (blockRows_of_bodyRows rows) fun k => by
      rw [show bodiesOf program = [] by
        cases program with | defs _ _ _ _ => cases rows | _ => rfl]
      exact denoteBlockB_mask (bodies := []) (fun _ _ => trivial) flagless k .root

/-- `calling (value 7)`, with a mask around the call of the definition. -/
private def maskedCall : NativeEff :=
  .defs [unitDef] (.cons (value 7) .nil) (.uninterruptible (.perform (.call 0) (.lit .unit))) .nil

-- The premises of `masked_main_runs_alike` at a main program that calls a definition.
example : (∀ j v, Flagless (definitions [] [value 7] j v)) ∧
    Flagless (treeOf [] (.perform (.call 0) (.lit .unit)) []) := by
  refine ⟨fun j v => by cases j <;> trivial, nofun, ?_, fun _ => trivial⟩
  rintro ⟨_ | _, _⟩ <;> trivial

/-- A host with no answer. -/
private def quiet : Run.Reactor Unit := fun _ _ _ => none

private def maskedApp : Option Api.Built := (Api.Built.ofProgram (.ofTable []) maskedCall).toOption

private theorem maskedApp_isSome : maskedApp.isSome = true := by decide +kernel

private def maskedBuilt : Api.Built := maskedApp.get maskedApp_isSome

private theorem maskedBuilt_program : maskedBuilt.program = maskedCall := by
  have found : maskedApp = some maskedBuilt := (Option.some_get maskedApp_isSome).symm
  generalize maskedBuilt = app at found
  unfold maskedApp Api.Built.ofProgram at found
  split at found
  · cases found
  · cases found; rfl

private def maskedRun := Run.runWith maskedBuilt quiet () "masked"

/-- The control against a vacuous `rows-block-host` under a mask: `Run.Completed` has an instance
at a masked block, with every field proved. -/
theorem masked_run_completes : Run.Completed (table := maskedBuilt.table)
    (Run.reactorHost maskedBuilt.table quiet) maskedCall () maskedRun.1 (.success (.nat 7))
      maskedRun.2 := by
  have funded : Run.funded maskedRun.1 = true := by decide +kernel
  have within : quiet.Envelops maskedBuilt.app := by
    intro _ _ _ _ _ _ _ _ _ _ _ answered; cases answered
  obtain ⟨reached, atBuilt, atBudget, answered, driven⟩ :=
    Run.runWith_session maskedBuilt quiet () "masked" {} 64 within funded
  have built : maskedRun.1.built = maskedBuilt := atBuilt
  have budget : maskedRun.1.budget = {} := atBudget
  rw [maskedBuilt_program] at answered
  exact ⟨by rw [built], by rw [built]; exact maskedBuilt_program, reached, funded,
    by decide +kernel, driven, by rw [budget]; exact answered, by decide +kernel⟩

#guard BlockRows [] (calling (saving 1 celled))
#guard (Api.typeOf (calling (saving 1 (value 7)))).isSome
#guard completes (calling (.uninterruptible (.interruptible (value 7)))) 7
#guard completes (calling (saving 1 (value 7))) 7

-- A plain masked program is in the fragment, and its run is a completed run.
#guard BlockRows [] (saving 0 celled) && BlockRows [] (.withFiber .getInterruptible)
#guard completes (saving 0 (value 7)) 7

/-- `E4-DEN-CE-010`, the control for `denoteBlockB_mask`: the read of the flag sees the mask, in the
meaning and in the machine. -/
theorem getter_sees_mask :
    denoteBlockB [] [] 0 [] (.uninterruptible (.withFiber .getInterruptible)) .root [] ≠
      denoteBlockB [] [] 0 [] (.withFiber .getInterruptible) .root [] := by
  intro h
  injection h with exits
  injection exits with same
  exact absurd same (by decide)

#guard (Api.run (.withFiber .getInterruptible) 60).exit = some (.success (Val.savedMask true))
#guard (Api.run (.uninterruptible (.withFiber .getInterruptible)) 60).exit =
  some (.success (Val.savedMask false))

/-- A cell and two writes. The fiber yields inside, and an interruption arrives there. -/
private def interruptedCell (body : NativeEff → NativeEff) (budget : Nat) : List Val :=
  let write (n : Nat) : NativeEff := .perform .refSet (app' "pair" [.var 0, .lit (.nat n)])
  (Api.replay (.provideService Env.maxOpsKey (.lit (.nat budget))
      (.bind (.perform .refMake (.lit (.nat 0))) (body (.bind (write 1) (write 2))))) 400
    [Api.evaluate, .interruptFrom none ReasonAnnotations.empty Api.root,
      Api.flush]).machine.state.refs
where app' (atom : String) (args : List Term) : Term := .app atom (args.foldr .cons .nil)

-- The control for `Run.Completed.driven`: an interruption between the writes stops the second one,
-- and a mask lets it run. No statement of this file covers a run with an interruption.
#guard (List.range 40).any fun budget => interruptedCell id budget = [.nat 1]
#guard (List.range 40).all fun budget => interruptedCell .uninterruptible budget != [.nat 1]

/-! ## What follows a block -/

/-- A block at the head of a bind. The block is not the root, so `BlockRows` refuses the program. -/
private def blockThenTail : NativeEff := .bind (.defs [] .nil (value 1) .nil) (value 9)

/-- The control for `flatProgram`: it reads the program after the block, as the machine does. -/
theorem tail_after_block (k : Nat) : flatProgram k (treeOf [] blockThenTail []) .root =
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
