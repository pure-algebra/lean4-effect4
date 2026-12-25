import Effect4.Laws.Program.DenoteRowsB
import Effect4.Laws.Program.Sched

/-!
# The control tree: a meaning for every constructor of `Eff`

A **control tree** is the meaning of a program as a tree in which each path ends. The tree is not
finite: a call node has a child for each answer, and a loop node has one for each cursor. A call
node answers a value. A control node (a guard, a mask, a scope, a fork, a race, a loop, a definition
block, a call of a definition) holds the meanings of its own bodies and continues with an exit. A
program outside a fragment is a node of its own and never an exit. So the meaning is one fold
(`treeAlg`) over all 29 constructors, and equal parts give equal wholes
(`src/Effect4/Laws/Program/ControlTree/Equal.lean`).

This is the one meaning of a program (owner, 2026-12-25). An older meaning is a reading of the tree
on a fragment, and it goes when its last caller moves. The block meaning is the reading at one fiber.

The budgets stay out of the meaning. A loop node holds its header, its cursor and its body. The
header's test, step and result are terms, so two loops whose tests always agree can have different
trees (`loop_text_apart`, `Test/Program/ControlTreeContract.lean`). A call node holds the
definition's index, the request and the arguments. The reading at one fiber
(`src/Effect4/Laws/Program/ControlTree/OneFiber.lean`) spends the budget.

Placement (`AGENTS.md`, five points), shared by the declarations below:

1. Concept `initial-algebras-folds` (concept 7 of `docs/core/semantics.md`): a meaning is the fold
   of one algebra.
2. Question: the claims `control-tree-congruence` (R10), `control-tree-blocks` (R6) and
   `control-tree-runs` (R10).
3. Reach: every row table, program and environment, for the definition.
4. Does not establish: anything of a machine. Completed runs of a program agree with the tree on
   the block fragment (`flatProgram_treeOf`, `SameTree.completed_blocks`), masks included.
   For a scope, a race, a fork, an await or a layer, no theorem connects the tree to a run yet, and
   none does for a run with an interruption. Two sorts
   have no meaning of their own here and are held as data: the layers, and the statements of `gen`.
   A layer reference in that data is an absolute path into the program, so what it names is not a
   part of the tree. The types of a program are not a part of it either, so a session can admit a
   reply for one of two programs with one tree and refuse it for the other. Equality of trees at one
   environment says less than equality at every environment: `bind X (succeed answer)` and `X` have
   one tree there, and an interruption can separate them (`one_tree_here`,
   `Test/Program/ControlTreeContract.lean`).
5. Unlocks: program equality that is a congruence (R10), and the meaning of scopes and forks
   outside a machine (R11).
-/

set_option autoImplicit false

namespace Effect4.Program.Control

open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Denote Effect4.Program.Sched

/-! ## The carrier -/

/-- A loop's header, as data: its environment and its three terms. -/
structure LoopHeader where
  env : List Val
  test : Term
  step : Term
  result : Term

/-- A fiber action with its arguments evaluated: no program inside. -/
inductive FiberAct
  | runIn (target scope : Val)
  | interrupt (target : Val)
  | interruptScoped (target : Val)
  | interruptAll (targets : Val) (who : Option Val)
  | awaitAll (targets : Val)
  | awaitAllFailFast (targets : Val)
  | snapshotChildren
  | awaitNewChildren (snapshot : Val)
  | getId
  | closeScope (scope exit : Val)
  | getMask

/-- **The control operations**: data only. What each body is entered with is `ControlOp.Body`. -/
inductive ControlOp
  /-- The body of a handler. -/
  | guard (kind : GuardKind)
  /-- The body, or the finalizer at the body's exit. The node ends with the restored exit. -/
  | ensuring
  | mask (flag : Bool)
  | provide (update : Env.ContextUpdate)
  | «scoped»
  /-- The acquisition, or the release at a resource and an exit. -/
  | acquire
  | context
  | service (key : ServiceKey)
  /-- One round at a cursor. -/
  | loop (header : LoopHeader) (cursor : Val)
  /-- A definition's index, its request, and the number of program arguments: argument `i` at a
  request. -/
  | call (index : Nat) (request : Val) (arguments : Nat)
  | param (index : Nat) (request : Val)
  | yieldNow (priority : Nat)
  | await (target : Val) (mode : Supervision.ObserverMode)
  | fork (options : Supervision.ForkOptions)
  | forkIn (options : Supervision.ForkOptions) (scope : Val)
  | forkScoped (options : Supervision.ForkOptions)
  /-- Entrant `i` of `entrants`. -/
  | race (first : Bool) (entrants : Nat)
  | act (action : FiberAct)
  | asyncOp (op : NativeOp) (request : Val)
  /-- A definition block: its declarations, the number of its bodies, and its shared layers. The
  body `none` is the main program, and `some (i, env)` is definition `i` at an environment. -/
  | block (declarations : List DefDecl) (bodies : Nat) (layers : LayerTerms NativeOp)
  /-- Held as data until the layer combinators are expansions. A reference in it is an absolute
  path, so what it names depends on the whole program. The machine builds a layer in the empty
  environment, so the node holds none. -/
  | layer (term : LayerTerm NativeOp) (isLocal : Bool)
  /-- Held as data until generator statements leave the core. -/
  | gen (body : Stmts NativeOp) (env : List Val)

/-- What each body of a control operation is entered with. -/
abbrev ControlOp.Body : ControlOp → Type
  | .guard _ | .mask _ | .provide _ | .scoped | .layer _ _ | .fork _ | .forkIn _ _
  | .forkScoped _ => Unit
  | .ensuring => Option ExitV
  | .acquire => Option (Val × ExitV)
  | .loop _ _ => Val
  | .call _ _ _ => Nat × Val
  | .block _ _ _ => Option (Nat × List Val)
  | .race _ _ => Nat
  | .context | .service _ | .param _ _ | .yieldNow _ | .await _ _ | .act _ | .asyncOp _ _
  | .gen _ _ => Empty

/-- **The control tree**: the codomain of the meaning. -/
inductive ControlTree (table : RowTable) : Type
  | done (ex : ExitV)
  | call (op : (RowsSig table).Op) (next : (RowsSig table).Answer op → ControlTree table)
  | ctl (op : ControlOp) (body : op.Body → ControlTree table) (next : ExitV → ControlTree table)

variable {table : RowTable}

/-- Sequencing extends what follows a node, and never its bodies. -/
def ControlTree.bind : ControlTree table → (ExitV → ControlTree table) → ControlTree table
  | .done ex, f => f ex
  | .call op next, f => .call op fun a => (next a).bind f
  | .ctl op body next, f => .ctl op body fun ex => (next ex).bind f

/-! ## The arms' building blocks -/

/-- A control node that ends with its operation's exit. -/
def node (op : ControlOp) (body : op.Body → ControlTree table) : ControlTree table := .ctl op body .done

/-- A control operation with no body. -/
def leaf (op : ControlOp) (h : op.Body = Empty := by rfl) : ControlTree table :=
  node op fun x => nomatch (h ▸ x : Empty)

/-- A term's value, or the wrong-shape exit. -/
def withValue (value : Option Val) (next : Val → ControlTree table) : ControlTree table :=
  match value with
  | some v => next v
  | none => .done badShapeExit

/-- A guard around a finished body is what follows it: the machine's fold of an immediate exit. -/
def guarded (kind : GuardKind) (body : ControlTree table) (next : ExitV → ControlTree table) : ControlTree table :=
  match body with
  | .done ex => next ex
  | body => .ctl (.guard kind) (fun _ => body) next

/-- Continue at a success; a failure ends the whole. -/
def onSuccess (next : Val → ControlTree table) : ExitV → ControlTree table
  | .success v => next v
  | .failure cause => .done (.failure cause)

/-- A meaning reads the term environment. -/
abbrev TreeAt (table : RowTable) := List Val → ControlTree table

/-- The fold's carrier. A program sort carries its syntax beside its meaning, because a layer and
a generator node hold theirs. -/
abbrev TreeCarrier (table : RowTable) : EffFam → Type
  | .eff => NativeEff × TreeAt table
  | .effs => Effs NativeOp × List (TreeAt table)
  | .action => ActionTerm NativeOp × TreeAt table
  | .stmt => Stmt NativeOp
  | .stmts => Stmts NativeOp
  | .layer => LayerTerm NativeOp
  | .layers => LayerTerms NativeOp

/-- Program `i` of a list, at an environment. -/
def nthTree (programs : List (TreeAt table)) (i : Nat) (env : List Val) : ControlTree table :=
  match programs[i]? with
  | some program => program env
  | none => .done badShapeExit

/-- A call of definition `k`: each program argument is a body that reads its own request. -/
def callTree (arguments : List (TreeAt table)) (k : Nat) (v : Val) (env : List Val) : ControlTree table :=
  node (.call k v arguments.length) fun (i, w) => nthTree arguments i (env ++ [w])

/-- A definition block: its main program and its definitions are bodies. -/
def blockTree (declarations : List DefDecl) (bodies : List (TreeAt table)) (main : TreeAt table)
    (layers : LayerTerms NativeOp) : TreeAt table := fun env =>
  node (.block declarations bodies.length layers) fun
    | none => main env
    | some (i, env) => nthTree bodies i env

/-- A race: each entrant is a body. -/
def raceTree (entrants : List (TreeAt table)) (first : Bool) (env : List Val) : ControlTree table :=
  node (.race first entrants.length) fun i => nthTree entrants i env

/-- A fiber action whose arguments evaluate, or the wrong-shape exit. -/
def actTree (action : Option FiberAct) : ControlTree table :=
  match action with
  | some a => leaf (.act a)
  | none => .done badShapeExit

/-! ## The meaning -/

/-- **The one algebra**: an arm for each of the 29 constructors. No arm reads a root program, an
address or a budget, and no arm answers an exit for a construct that it does not cover. -/
def treeAlg (table : RowTable) : EffAlgebra NativeOp (TreeCarrier table) where
  eff_succeed t := (.succeed t, fun env => withValue (evalTerm env t) fun v => .done (.success v))
  eff_fail t := (.fail t, fun env => withValue (evalTerm env t) fun v =>
    .done (.failure (Cause.fail (errOf v))))
  eff_failCause t := (.failCause t, fun env => .done (match causeOf env t with
    | some c => .failure c
    | none => badShapeExit))
  eff_sync t := (.sync t, fun env => .done (.success ((evalTerm env t).getD Val.unit)))
  eff_suspend b := (.suspend b.1, b.2)
  eff_perform op r := (.perform op r, fun env => match op with
    | .call k => withValue (evalTerm env r) fun v => callTree [] k v env
    | .param i => withValue (evalTerm env r) fun v => leaf (.param i v)
    | .external i => withValue (evalTerm env r) fun v =>
        if h : i < table.length then .call (.inr ⟨⟨i, h⟩, v⟩) .done else leaf (.asyncOp op v)
    | _ => match (NativeOp.row op).kind with
      | .sync => match (evalTerm env r).bind (NativeOp.syncOpOf op env) with
        | some o => .call (.inl o) fun v => .done (.success v)
        | none => .done badShapeExit
      | _ => withValue (evalTerm env r) fun v => leaf (.asyncOp op v))
  eff_bind a b := (.bind a.1 b.1, fun env => (a.2 env).bind (onSuccess fun v => b.2 (env ++ [v])))
  eff_gen b := (.gen b, fun env => leaf (.gen b env))
  eff_catchCause a h := (.catchCause a.1 h.1, fun env => guarded .onFailure (a.2 env) fun
    | .success v => .done (.success v) | .failure c => h.2 (env ++ [Val.exitErr c]))
  eff_matchCause a v c := (.matchCause a.1 v.1 c.1, fun env => guarded .all (a.2 env) fun
    | .success x => v.2 (env ++ [x]) | .failure e => c.2 (env ++ [Val.exitErr e]))
  eff_onExit a f := (.onExit a.1 f.1, fun env => node .ensuring fun
    | none => a.2 env | some ex => f.2 (env ++ [reifyExitVal ex]))
  eff_exit a := (.exit a.1, fun env => guarded .all (a.2 env) fun ex =>
    .done (.success (reifyExitVal ex)))
  eff_uninterruptible b := (.uninterruptible b.1, fun env => node (.mask false) fun _ => b.2 env)
  eff_interruptible b := (.interruptible b.1, fun env => node (.mask true) fun _ => b.2 env)
  eff_yieldNow p := (.yieldNow p, fun _ => leaf (.yieldNow p))
  eff_awaitFiber t m := (.awaitFiber t m, fun env => withValue (evalTerm env t) fun v =>
    leaf (.await v m))
  eff_withFiber a := (.withFiber a.1, a.2)
  eff_scoped b := (.scoped b.1, fun env => node .scoped fun _ => b.2 env)
  eff_acquireRelease a r := (.acquireRelease a.1 r.1, fun env => node .acquire fun
    | none => a.2 env | some (res, ex) => r.2 (env ++ [res, reifyExitVal ex]))
  eff_provideLayer l i b := (.provideLayer l i b.1, fun env =>
    node (.layer l i) fun _ => b.2 env)
  eff_service key := (.service key, fun _ => leaf (.service key))
  eff_provideService key t b := (.provideService key t b.1, fun env =>
    withValue (evalTerm env t) fun v => node (.provide (.provideService key v)) fun _ => b.2 env)
  eff_catchIf t a h := (.catchIf t a.1 h.1, fun env => guarded .onFailure (a.2 env) fun
    | .success v => .done (.success v)
    | .failure c => match caughtErrorValue? env t c with
      | some v => h.2 (env ++ [v]) | none => .done (.failure c))
  eff_select t d a b := (.select t d a.1 b.1, fun env => match (evalTerm env t).bind d.decide with
    | some (true, bound) => a.2 (env ++ bound.toList) | some (false, bound) => b.2 (env ++ bound.toList)
    | none => .done badShapeExit)
  eff_iterate ty i t s r b := (.iterate ty i t s r b.1, fun env => withValue (evalTerm env i) fun c =>
    node (.loop ⟨env, t, s, r⟩ c) fun c => b.2 (env ++ [c]))
  eff_restore t b := (.restore t b.1, fun env => match (evalTerm env t).bind Val.savedMask? with
    | some true => node (.mask true) fun _ => b.2 env
    | some false => b.2 env | none => .done badShapeExit)
  eff_defs ds bs m ls := (.defs ds bs.1 m.1 ls, blockTree ds bs.2 m.2 ls)
  eff_invoke k t args := (.invoke k t args.1, fun env => withValue (evalTerm env t) fun v =>
    callTree args.2 k v env)
  eff_provideContext t b := (.provideContext t b.1, fun env => match (evalTerm env t).bind Val.context? with
    | some c => node (.provide (.provide c.services)) fun _ => b.2 env
    | none => .done badShapeExit)
  stmt_bindYield b := .bindYield b.1
  stmt_yieldDiscard b := .yieldDiscard b.1
  stmt_ret t := .ret t
  stmt_ifElse t a b := .ifElse t a b
  stmt_whileTrue b := .whileTrue b
  stmt_breakLoop := .breakLoop
  stmts_nil := .nil
  stmts_cons a b := .cons a b
  effs_nil := (.nil, [])
  effs_cons a b := (.cons a.1 b.1, a.2 :: b.2)
  action_fork b o := (.fork b.1 o, fun env => node (.fork o) fun _ => b.2 env)
  action_forkIn b o s := (.forkIn b.1 o s, fun env => withValue (evalTerm env s) fun sc =>
    node (.forkIn o sc) fun _ => b.2 env)
  action_forkScoped b o := (.forkScoped b.1 o, fun env => node (.forkScoped o) fun _ => b.2 env)
  action_runIn a b := (.runIn a b, fun env =>
    actTree (do pure (.runIn (← evalTerm env a) (← evalTerm env b))))
  action_interrupt a := (.interrupt a, fun env => actTree (do pure (.interrupt (← evalTerm env a))))
  action_interruptScoped a := (.interruptScoped a, fun env =>
    actTree (do pure (.interruptScoped (← evalTerm env a))))
  action_interruptAll a w := (.interruptAll a w, fun env => actTree (match w with
    | none => do pure (.interruptAll (← evalTerm env a) none)
    | some w => do pure (.interruptAll (← evalTerm env a) (some (← evalTerm env w)))))
  action_awaitAll a := (.awaitAll a, fun env => actTree (do pure (.awaitAll (← evalTerm env a))))
  action_awaitAllFailFast a := (.awaitAllFailFast a, fun env =>
    actTree (do pure (.awaitAllFailFast (← evalTerm env a))))
  action_snapshotChildren := (.snapshotChildren, fun _ => actTree (some .snapshotChildren))
  action_awaitNewChildren a := (.awaitNewChildren a, fun env =>
    actTree (do pure (.awaitNewChildren (← evalTerm env a))))
  action_raceAll es := (.raceAll es.1, fun env => raceTree es.2 false env)
  action_getId := (.getId, fun _ => actTree (some .getId))
  action_closeScope a b := (.closeScope a b, fun env =>
    actTree (do pure (.closeScope (← evalTerm env a) (← evalTerm env b))))
  action_getInterruptible := (.getInterruptible, fun _ => actTree (some .getMask))
  action_raceAllFirst es := (.raceAllFirst es.1, fun env => raceTree es.2 true env)
  action_context ks := (.context ks, fun _ => leaf .context)
  layer_succeed a b := .succeed a b
  layer_effect k b := .effect k b.1
  layer_effectDiscard b := .effectDiscard b.1
  layer_provide a b := .provide a b
  layer_provideMerge a b := .provideMerge a b
  layer_merge a b := .merge a b
  layer_fresh a := .fresh a
  layer_orDie a := .orDie a
  layer_ref p := .ref p
  layer_mergeAll ls := .mergeAll ls
  layers_nil := .nil
  layers_cons a b := .cons a b

/-- **The meaning of a program** at a row table: its control tree at each environment. -/
def treeOf (table : RowTable) (e : NativeEff) : TreeAt table := (cata_eff (treeAlg table) e).2

/-- The meanings of a program list, in order. -/
def treesOf (table : RowTable) (es : Effs NativeOp) : List (TreeAt table) :=
  (cata_effs (treeAlg table) es).2

end Effect4.Program.Control
