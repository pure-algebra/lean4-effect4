import Effect4.Program.Typed
import Effect4.Program.TyDecls
import Effect4.Program.SigApp
import Effect4.Machine.Fibers

/-!
# Syntax.Compile — `Eff` to the frames, names as addresses (lane A3)

Plan: `docs/research/2026-09-04-eff-compile.md` §1-§2. `compileEff` takes a program and a
`Point` (the subterm's path in the root program, the values in scope, the fuel, the tape)
to a primitive of the frame machine over the name alphabet `EffName` and the thunk alphabet
`EffThunk`. Every name a continuation carries is a *point*, and `interpOf root` gives the
names their meaning by compiling the subterm the point addresses: the table is a function
of the program, so "the table is the AST" is a definition.

What this cut compiles: every constructor of `Eff` except the rows of kind `program` (the
Layer and Context models), which compile to the frontier. `acquireRelease` lowers as rc.112
does (`internal/effect.ts:3971-3987`: `contextWith → uninterruptibleMask → scope → tap(acquire,
scopeAddFinalizerExit)`); its release is a first-order `Capture` in the scope store
(`FinName.foreign`, V1 2026-09-07) that `suspendBodyAt` resolves when the scope closes, on
whichever fiber closes it. The stores are `src/Effect4/Machine/Stores.lean`'s, unchanged: the
store-touching arms of `interpOf` call the same `syncOpStep`, `DeferredStore.register`,
`storesCloseScope` and `cancelProgram`-shaped functions (`docs/research/2026-09-04-eff-compile.md`
G5); only the alphabet is new.

Generators (`gen`) compile to a `Suspend` at their own point whose body is one `Iterator`
primitive whose name carries the generator's program counter — a path from the body's
statement list to the list to run next — and the values in scope; `iterNext` walks pure
statements (`return`, `if` decided by the environment, `while`/`break`) with the point's
fuel, folds a yielded pure success inline (`Prim.iteratorFolded`), and resumes with the
*advanced* name (`IterStep.resume next continueAs`, the correction of 2026-09-04). A
block's bindings are dropped at its end, as a `const` inside a brace is.

Three clauses follow the pinned host's eager constructor behaviour rather than the frame a
constructor suggests (P0 record, `docs/research/2026-09-06-p0-fable-record.md`, rows D1–D3):
`exit` of a body that compiles to an immediate exit folds to `Prim.success` of the reified
exit, because `Effect.exit` returns `exitSucceed(self)` for an `Exit`
(`vendor/effect-4.0.0-rc.112/src/internal/effect.ts:3621-3622`); `gen` compiles to a
`Suspend`, because `Effect.gen` is `suspend(() => fromIteratorUnsafe(…))` (`:1175-1196`);
`iterate` compiles to a `Suspend`, because the printer wraps it in
`Effect.suspend` so that every run starts from the initial cursor
(`src/Effect4/Codegen/Print.lean`, `print`'s `.iterate` arm). `suspendBodyAt` answers the iterator or the
loop frame at that point, as it answers the arm a `select` decides.
-/

namespace Effect4.Program

open Effect4 Effect4.Machine

/-! ## Nodes and paths

`Node`, `Node.child` and `Node.at_` are `Program/Refs.lean`'s since the host rows slice
(generic in the alphabet, so typing, printing and reading address a layer by the one child
scheme the compile resolves against); here they are used at `NativeOp`. -/

/-! ## Points, names, thunks -/

/-- Where a compiled program stands. -/
structure Point where
  /-- The subterm of the root program: child indices from the root. -/
  path : List Nat
  /-- The positional values in scope (D1). -/
  env : List Val
  /-- What is left: every continuation name costs one, every loop iteration one. -/
  fuel : Nat
  /-- The decisions left on the tape. -/
  tape : List Bool
  /-- Completed fibers observed when this code was constructed. Eager bodies
  retain this first-order view (`internal/effect.ts:767-777,814-822`); source
  callbacks construct new code with the view at their own invocation. -/
  completed : List (FiberId × ExitV) := []
  /-- The root program the path addresses: `0` until a machine holds more than one
  (direction-scout D6, 2026-09-07: added while the alphabet is open, so a later multi-root
  machine changes no format). -/
  root : Nat := 0
  /-- **The stack of the programs that the running calls passed** (decisions row 340). The top
  entry holds the sites that the innermost call passed, one for each parameter, and each
  entry below is its caller's. A parameter's run pops the top entry, so the passed program runs
  at its caller's stack. Empty outside a definition's body. -/
  params : List (List ArgSite) := []
  /-- **The running call** (decisions row 341, step 3): the paths of the invocations on the
  chain, innermost first (`CallId`). An invocation at this point runs its body under
  `path :: call`; a parameter's run resumes its site under the caller's call, the tail. A layer in
  a body is keyed by its path and this call (`Point.layerKey`). Empty outside a body. -/
  call : CallId := []
deriving DecidableEq

/-- A path in the root block's bodies, its child `0` (the first step of `Eff.scopeOf`). -/
def pathInBodies : List Nat → Bool
  | 0 :: _ => true
  | _ => false

namespace Point

/-- The point of the child at index `i`, same environment, one fuel down. -/
def child (p : Point) (i : Nat) : Point :=
  { p with path := p.path ++ [i], fuel := p.fuel - 1 }

/-- The layer child starts in the empty lexical environment used by `checkLayer` and
`LayerHasTy.effect`. The caller's body point, dynamic services and completed-fiber view
retain their own environments and views. -/
def layerBuild (p : Point) : Point :=
  -- Taking zero is the empty list and uses the engine's existing environment operation.
  { p.child 0 with env := p.env.take 0 }

/-- A layer build has the lexical environment of its checking judgment. -/
theorem layerBuild_env (p : Point) : p.layerBuild.env = [] := rfl

/-- Closing the environment keeps the layer child's source address. -/
theorem layerBuild_path (p : Point) : p.layerBuild.path = p.path ++ [0] := rfl

/-- A layer build spends the same fuel as the original child step. -/
theorem layerBuild_fuel (p : Point) : p.layerBuild.fuel = p.fuel - 1 := rfl

/-- The point a capture stores, at a completed-exit view: `Capture` (`Machine/Stores.lean`) is
`Point` minus that view plus the context, and this is the isomorphism's one direction. -/
def ofCapture (c : Capture) (completed : List (FiberId × ExitV) := []) : Point :=
  { path := c.path, env := c.env, fuel := c.fuel, tape := c.tape, completed, root := c.root,
    params := c.params, call := c.call }

/-- The capture of a release registered at this point (`internal/effect.ts:3976,3983`): the
acquired value appended to the environment (the release is typed over `env ++ [a, exit]`,
`Typing.lean`), and the context `contextWith` read. -/
def capture (p : Point) (a : Val) (ctx : Ctx) : Capture :=
  { path := p.path, env := p.env ++ [a], fuel := p.fuel, tape := p.tape, ctx, root := p.root,
    params := p.params, call := p.call }

/-- The point of the child at index `i` with a value appended to the scope. -/
def childWith (p : Point) (i : Nat) (v : Val) : Point :=
  { p with path := p.path ++ [i], env := p.env ++ [v], fuel := p.fuel - 1 }

def childWith2 (p : Point) (i : Nat) (v w : Val) : Point :=
  { p with path := p.path ++ [i], env := p.env ++ [v, w], fuel := p.fuel - 1 }

/-- The point of child `i` with an optional value bound: `child` or `childWith`. What a
`select` resolves its chosen arm at, with the value `Decision.decide` bound. -/
def childBind (p : Point) (i : Nat) : Option Val → Point
  | none => p.child i
  | some v => p.childWith i v

/-- The point of layer `i` of a `mergeAll` at this point: the `layers` spine is child `0`,
each further element one `cons` down (child `1`), and the element itself the spine's
child `0` (`Node.child`, `Refs.lean`); every step is a `child`, so the fuel accounting is a
spine's. -/
def spineChild (p : Point) (i : Nat) : Point :=
  ((List.range i).foldl (fun acc _ => acc.child 1) (p.child 0)).child 0

/-- The point a reference redirects to: the target's path, one fuel down (a hop is a
continuation, as a `child` is). -/
def redirect (p : Point) (target : List Nat) : Point :=
  { p with path := target, fuel := p.fuel - 1 }

/-- The call a layer at this point is built under (decisions row 341, step 3): the running call
in the root block's bodies (`pathInBodies`), none elsewhere. A reference from a body into the
module hops to the module's layer, which is keyed alone. -/
def layerCall (p : Point) : CallId := if pathInBodies p.path then p.call else []

/-- **A layer's identity at a point** (`LayerId`): its path and `layerCall`. A layer in a body
is built once per call, as rc.112 builds one layer object per evaluation of the body
(`Layer.ts`, `MemoMapImpl.map` keyed by the object); a layer of the module or of the main
program once per memo map, under its path alone. -/
def layerKey (p : Point) : LayerId := (p.path, p.layerCall)

/-- A join/await constructed after target exit is already an Exit
(`internal/effect.ts:767-769,814-816`). An absent entry retains the Async form. -/
def awaitExit (p : Point) (target : FiberId) (mode : Supervision.ObserverMode) : Option ExitV :=
  (p.completed.find? fun entry => entry.1 = target).map fun entry =>
    match mode with
    | .joinEffect => entry.2
    | .awaitValue => .success (reifyExitVal entry.2)

theorem awaitExit_empty (p : Point) (target : FiberId) (mode : Supervision.ObserverMode)
    (h : p.completed = []) : p.awaitExit target mode = none := by
  simp [awaitExit, h]

end Point

/-- Which of `provideWith`'s combiners (`Layer.ts:1923`): `identity` for `Layer.provide`
(`:2348`), `Context.merge(that, self)` for `Layer.provideMerge` (`:2800`). -/
inductive CombineMode
  | provide
  | provideMerge
deriving DecidableEq

/-- What runs under a context region (`updateContext`, `internal/effect.ts:2087-2096`), as
data: a program at its point; a layer's build at its point into a memo map and a scope
(`self.build(memoMap, scope)` under `provideContext`, `Layer.ts:1920-1922`); that build with
`Context.add(CurrentMemoMap, memoMap)` mapped over its answer (`buildWithMemoMap`, `:762`);
or a leaf's construction — the body at its point, its answer bound under the key
(`Layer.effect`, `:1440`, `Context.make`) or replaced by the empty context (`effectDiscard`,
`:1515`). The Layer machine carried a `ProgName` here; a subterm is its point (the join). -/
inductive Region
  | program (q : Point)
  | build (q : Point) (memoMap : MemoMapId) (scope : Nat)
  | buildAdding (q : Point) (memoMap : MemoMapId) (scope : Nat)
  | construct (q : Point) (key : Option ServiceKey)
deriving DecidableEq

/-- The continuation, finalizer, generator, loop, registration and cancel names. First-order
data; `contAOf`/`contEOf` and the other hooks of `interpOf` give them meaning. -/
inductive EffName
  /-- `bind`'s continuation: the rest at the point's child 1, the answer appended. -/
  | cont (p : Point)
  /-- `catchCause`'s handler: child 1, the cause appended as a reified exit. -/
  | caught (p : Point)
  /-- `matchCause`'s two arms: children 1 and 2. -/
  | onValue (p : Point)
  | onCause (p : Point)
  /-- `onExit`'s finalizer: child 1, the exit appended as a value. -/
  | fin (p : Point)
  /-- The exit path's two names, as the stores spell them. -/
  | restore (exit : ExitV)
  | merge (exit : ExitV)
  /-- A generator: the `gen` node's point (its `env` the values in scope at the program
  counter), the program counter `pc` (a path from the body's statement list to the list to
  run next), and whether the next answer is bound as the next variable. -/
  | gen (p : Point) (pc : List Nat) (bind : Bool)
  /-- `whileLoop` at its point; the cursor is the frame's `β`. -/
  | loop (p : Point)
  /-- `Deferred.await`'s registration and cancel, as the stores spell them. -/
  | registerAwait (cell : DeferredKey)
  | cancelAwait (cell : DeferredKey)
  | withWaiter (base : EffName) (waiter : FiberId) (token : Nat)
  | abort
  | reFail (cause : CauseV)
  /-- `scoped`: the scope was made (the value is its handle). -/
  | scopeOpen (p : Point)
  /-- `scoped`: the context was read (the value is it); provide the scope and run the body. -/
  | scopeProvide (p : Point) (scope : Nat)
  /-- `scoped`: the context was set; run the body under the restoring finalizer. -/
  | scopeBody (p : Point) (previous : Ctx)
  /-- The scoped exit callback restores this context and closes the captured scope
  within the exiting delivery (`internal/effect.ts:3944-3947`). -/
  | scopedExit (previous : Ctx) (scope : Nat)
  /-- The finalizer that closes a scope with the body's exit. -/
  | scopeClose (scope : Nat)
  /-- The finalizer that restores a context. -/
  | restoreCtx (previous : Ctx)
  /-- `forkScoped`'s continuation on the scope handle the `Scope` service read answered:
  `forkIn` on it (`internal/effect.ts:5406`, source-repairs §20). -/
  | forkScopedIn (p : Point)
  | constant (v : Val)
  /-- A name of the stores' own alphabet: the programs the stores build (a scope's close
  chain, a completion, a finalizer name) embed as they are. -/
  | store (name : Name)
  /-- `acquireRelease` (`internal/effect.ts:3971-3987`), one name per step. `contextWith`
  (`:2156-2158`) read the context, the value: mask and acquire under it. -/
  | acquireCtx (p : Point)
  /-- The `Scope` service read (`:3929`, the `flatMap(scope, …)`) answered its handle, the
  value: run the acquire, child 0. -/
  | acquireIn (p : Point) (ctx : Ctx)
  /-- `tap`'s callback (`:1442-1465`): the acquire answered `a`, the value; register the
  release as a capture on the scope. -/
  | acquired (p : Point) (ctx : Ctx) (scope : Nat)
  /-- `scopeAddFinalizerExit` answered: unit (`:3855-3856`, the registration took), or a closed
  scope's closing exit (`:3851-3853`): run the release now, then answer `a`. -/
  | afterScopeAdd (a : Val) (fin : FinName)
  /-- The release, resolved when the scope closes (`provideContext(release(a, exit), context)`,
  `:3983`, `:2180-2199`): the current context was read, the value; merge the captured one over it.
  `p` is the capture's point, the acquired value already in scope. -/
  | releaseUnder (p : Point) (ctx : Ctx) (exit : ExitV)
  /-- The captured context is merged over the current one: run the release, child 1 over the
  exit, under the finalizer that restores the previous context. -/
  | releaseBody (p : Point) (exit : ExitV) (previous : Ctx)
  -- The join (2026-09-07): `Effect.provide`, `Effect.service`, `Effect.provideService`, and
  -- `Layer.build`'s protocol — the Layer machine's names (`Machine/Layer.lean`, `7cbd436`)
  -- with a layer's point in place of a table index, one per rc.112 line they cite.
  /-- `scopedWith` made its scope (`internal/effect.ts:3966`), the value its handle: build the
  layer (child 0 of the `provideLayer` at `p`) into it — `buildWithScope` off the fiber
  context's memo map, or `buildWithMemoMap` over a private one when `local` — then the body
  (child 1) under the built context (`internal/layer.ts:15-21`); the scope closes with the
  exit (`:3967`). -/
  | provideLayerWith (p : Point)
  /-- The build answered its context, the value: `provideContext(self, context)`
  (`internal/layer.ts:20`), the body child 1 of `p`. -/
  | provideLayerBody (p : Point)
  /-- `updateContext` read the fiber context, the value (`internal/effect.ts:2089`): apply the
  update, set the next context, and run the region under the restoring finalizer. -/
  | provideMask (update : Env.ContextUpdate) (body : Region)
  | updateThen (update : Env.ContextUpdate) (body : Region) (previousFlag : Bool)
  /-- The next context is set (`:2091`): the region under the finalizer that restores
  `previous` (`:2092-2095`). -/
  | bodyThen (body : Region) (previous : Ctx) (previousFlag : Bool)
  /-- `Layer.buildWithScope` read the fiber context, the value (`Layer.ts:974-979`): fork or
  create the memo map (`CurrentMemoMap.forkOrCreate`, `:585-592`), then build into `scope`. -/
  | buildWithScopeFromContext (q : Point) (scope : Nat)
  /-- The memo map forked or created, the value: `buildWithMemoMap` (`Layer.ts:756-765`), a
  `provideService(CurrentMemoMap)` region over the build at `q` into `scope`. -/
  | withMemoMapThen (q : Point) (scope : Nat)
  /-- `map(_, Context.add(CurrentMemoMap, memoMap))` (`Layer.ts:762`), on the built context. -/
  | addCurrentMemoMap (memoMap : MemoMapId)
  /-- `fromBuild` forked the layer scope (`Layer.ts:333-345`), the value its handle: the
  inner build of the layer at `q` under the finalizer that closes it on failure (`:343`). -/
  | fromBuildThen (q : Point) (memoMap : MemoMapId)
  /-- `getOrElseMemoize` after `get` (`Layer.ts:445-457`), the value a hit — the entry's
  deferred and its owning map — or unit: reuse, or `memoMapBuild`. -/
  | memoize (q : Point) (memoMap : MemoMapId) (scope : Nat)
  /-- A memo hit: `entry.effect` is `Deferred.await(deferred)` (`Layer.ts:400`, `:248`). -/
  | awaitPromise (cell : DeferredKey)
  /-- `memoMapBuild` allocated (`Layer.ts:392-411`), the value the layer scope's handle:
  register the entry finalizer on the caller's scope (`:412`), then build into it. -/
  | buildIntoLayerScope (q : Point) (memoMap : MemoMapId) (scope : Nat)
  /-- The entry finalizer is registered: the construction into the layer scope under the
  `onExit` that completes the entry (`Layer.ts:413-417`). -/
  | thenBuildInto (q : Point) (memoMap : MemoMapId) (layerScope : Nat)
  /-- `fresh` made its private memo map (`Layer.ts:3851`), the value: build the inner layer
  at `q` through it, on the same scope. -/
  | freshThen (q : Point) (scope : Nat)
  /-- `provideWith` built the dependency (`Layer.ts:1916-1919`), the value its context: the
  dependent at `q` built under `provideContext(context)`, then the combiner. -/
  | provideThen (q : Point) (memoMap : MemoMapId) (scope : Nat) (mode : CombineMode)
  /-- `map(merged => f(merged, context))` (`Layer.ts:1923`), on the dependent's context. -/
  | combineWith (mode : CombineMode) (that : Env.Ctx)
  /-- `mergeAllEffect` forked its parallel parent (`Layer.ts:1596`), the value its handle:
  fork the first sibling's sequential child of it (`:1597`). -/
  | mergeChildren (q : Point) (memoMap : MemoMapId)
  /-- A sibling's sequential child scope was forked (`Layer.ts:1597`), the value its handle:
  fork the build of sibling `i` (child `i` of the merge at `q`) into it. -/
  | mergeForkOne (q : Point) (i : Nat) (memoMap : MemoMapId) (parent : Nat) (forked : List FiberId)
  /-- A sibling's build was forked, the value its fiber: the next sibling, or the await. -/
  | mergeForkNext (q : Point) (i : Nat) (memoMap : MemoMapId) (parent : Nat)
      (forked : List FiberId)
  /-- `map(contexts => Context.mergeAll(...contexts))` (`Layer.ts:1600`), on the awaited
  exits. -/
  | mergeContexts
  /-- `Effect.service(key)` read the fiber context, the value: the lookup, or the host throw
  as a defect (`Context.getUnsafe`, `internal/effect.ts:2134`, re-entered at `:670-674` —
  `Defect.missingService key`, the machine's one name for it, with the key it looked up). -/
  | serviceLookup (key : ServiceKey)
  /-- `Context.make(key, value)` over a leaf's answer (`Layer.ts:1440`), or `Context.empty()`
  in place of it (`:1515`). -/
  | bindService (key : Option ServiceKey)
  /-- `Layer.orDie`'s `catch_(build, die)` (`Layer.ts:3327`, `internal/effect.ts:3289`). -/
  | orDie
  -- the host rows slice (2026-09-08): `mergeAll`'s n-way build, the binary `merge`'s three
  -- names generalised over the `layers` spine at `q` (`Point.spineChild`, `mergeAllCount`)
  /-- `mergeAllEffect` forked its parallel parent for a `mergeAll` (`Layer.ts:1596`), the
  value its handle: fork the first layer's sequential child of it (`:1597`), or, with no
  layers, await nothing and merge the empty context. -/
  | mergeAllChildren (q : Point) (memoMap : MemoMapId)
  /-- A layer's sequential child scope was forked (`Layer.ts:1597`), the value its handle:
  fork the build of layer `i` of the `mergeAll` at `q` into it. -/
  | mergeAllForkOne (q : Point) (i : Nat) (memoMap : MemoMapId) (parent : Nat)
      (forked : List FiberId)
  /-- A layer's build was forked, the value its fiber: the next layer, or the await. -/
  | mergeAllForkNext (q : Point) (i : Nat) (memoMap : MemoMapId) (parent : Nat)
      (forked : List FiberId)
  /-- An external row and its evaluated request, retained while parked, with the address of
  the call that registered it (`Point.path`): the session reads the call's checked instance
  there (`callAt`, decisions row 183). -/
  | external (op : NativeOp) (request : Val) (origin : List Nat)
  /-- `catchIf`'s predicate and handler are recovered from the node at this point. -/
  | caughtError (p : Point)
deriving DecidableEq

/-- The thunk alphabet: a pure term at a point, a body to compile at a point, a store
operation, a park, a fiber action at a point, and the context and scope actions the
`scoped` frames need. -/
inductive EffThunk
  | pure (p : Point)
  | body (p : Point)
  | op (operation : SyncOp)
  | park (kind : ParkKind)
  | act (p : Point)
  /-- `forkScoped`'s `forkIn` on the handle its service read answered (§20): the child and
  options at the point, and the scope. -/
  | forkInAt (p : Point) (scope : Nat)
  | getCtx
  | captureMask
  | provideMasked (update : Env.ContextUpdate) (body : Region) (previousFlag : Bool)
  | restoreRegion (body : Region) (previousFlag : Bool)
  | setCtx (context : Ctx)
  | closeScope (scope : Nat) (exit : ExitV)
  /-- A thunk of the stores' own alphabet, embedded. -/
  | store (thunk : Thunk)
  /-- `acquireRelease`'s `uninterruptibleMask` (`internal/effect.ts:3977`, `:4340-4351`) over
  the `Scope` read and the acquire, under the context read: built in `withFiberOf`, since
  `actionAt` is keyed by node and cannot carry the context. `Eff.acquireRelease` has no
  `interruptible` option, so the acquire always runs masked. -/
  | acquireMasked (p : Point) (ctx : Ctx)
  /-- The release at its resolved point under the finalizer that restores `previous`
  (`provideContext`, `:2180-2199`), entered through a mask, so the frame and the term reference
  share one entry shape. Every path that runs a release is already uninterruptible, so the mask
  adds no restoring frame there: a close inside a finalizer runs masked (`:4021`), and an explicit
  `Scope.close` masks the closer first, as latest's `scopeClose` does
  (`vendor/effect-4.0.1/src/internal/effect.ts:3929-3935`). rc.112's explicit close runs the
  release at the closer's own mask (`:3775-3776`), a signed divergence. -/
  | releaseMasked (p : Point) (previous : Ctx)
  /-- `getOrElseMemoize`'s `suspend` (`Layer.ts:445-457`): the lookup of the layer at `q` in
  `memoMap`, for a build into `scope`, at run time. -/
  | memoLookup (q : Point) (memoMap : MemoMapId) (scope : Nat)
  /-- `mergeAllEffect`'s fork of one sibling's build (`Layer.ts:1597`): the layer at `q`,
  built into `scope` through `memoMap`, as an immediate daemon (`internal/effect.ts:4851`). -/
  | forkLayer (q : Point) (memoMap : MemoMapId) (scope : Nat)
  /-- The await of the forked siblings (`forEach`'s concurrency, `Layer.ts:1597`). -/
  | awaitAllFailFast (targets : List FiberId)
deriving DecidableEq

/-- The compiled program carrier. -/
abbrev NCode := Prim EffName EffThunk Val Err Defect FiberId Ann

/-- The machine's action alphabet at this instantiation. -/
abbrev NAction := WithFiberAction EffName EffThunk Val Err Defect FiberId Ann Ctx

/-! ## The stores' programs embed

The deferred store holds programs of the stores' alphabet (a completion, the resumes it
owes), and the scope store's close is a program of that alphabet. They embed name by name
and thunk by thunk; the hooks of `interpOf` delegate to `Deep.Stores.stores` on an embedded
name, so the stores are reused unchanged (plan G5). -/

/-- The embedding of a stores program. -/
def embed : Program → NCode
  | .success v => .success v
  | .failure c => .failure c
  | .sync t => .sync (.store t)
  | .suspend t => .suspend (.store t)
  | .withFiber t => .withFiber (.store t)
  | .yieldableError e => .yieldableError e
  | .iterator g c => .iterator (.store g) c
  | .onSuccess body n => .onSuccess (embed body) (.store n)
  | .onSuccessConst body next => .onSuccessConst (embed body) (embed next)
  | .onFailure body n => .onFailure (embed body) (.store n)
  | .onSuccessAndFailure body a e => .onSuccessAndFailure (embed body) (.store a) (.store e)
  | .exitFrame body => .exitFrame (embed body)
  | .onExit body f flag => .onExit (embed body) (.store f) flag
  | .setInterruptible flag => .setInterruptible flag
  | .whileLoop l c => .whileLoop (.store l) c
  | .yieldNowWith n => .yieldNowWith n
  | .async r s c => .async (.store r) s (c.map EffName.store)
  | .asyncFinalizer n => .asyncFinalizer (.store n)

/-- The embedding of a stores generator step (a scope's close walk, §20): the next code and
the advanced generator embed. -/
def embedStep : IterStep Name Thunk Val Err Defect FiberId Ann Program →
    IterStep EffName EffThunk Val Err Defect FiberId Ann NCode
  | IterStep.done v => IterStep.done v
  | IterStep.halt c => IterStep.halt c
  | IterStep.resume next n => IterStep.resume (embed next) (.store n)

/-- The embedding of a stores action. -/
def embedAction : WithFiberAction Name Thunk Val Err Defect FiberId Ann Ctx → NAction
  | .fork p o site => .fork (embed p) o site
  | .forkIn p o s site => .forkIn (embed p) o s site
  | .forkScoped p o site => .forkScoped (embed p) o site
  | .runIn t s => .runIn t s
  | .interrupt t => .interrupt t
  | .interruptAs t who => .interruptAs t who
  | .interruptScoped t => .interruptScoped t
  | .interruptAll ts who => .interruptAll ts who
  | .awaitAll ts => .awaitAll ts
  | .awaitAllFailFast ts => .awaitAllFailFast ts
  | .snapshotChildren => .snapshotChildren
  | .awaitNewChildren s => .awaitNewChildren s
  | .raceAll es site => .raceAll (es.map embed) site
  | .raceAllFirst es site => .raceAllFirst (es.map embed) site
  | .setInterruptible body flag => .setInterruptible (embed body) flag
  | .setContext c => .setContext c
  | .getContext => .getContext
  | .getId => .getId
  | .closeScope s e => .closeScope s e
  | .refuse c => .refuse c
  | .dropObservers t => .dropObservers t
  | .cancelRace r => .cancelRace r
  | .ambientScope => .ambientScope
  | .closePar fins => .closePar (fins.map embed)
  | .getInterruptible => .getInterruptible

/-! ## The compile -/

/-- A value of the wrong shape where the program's typing promised another: the same
defect the stores answer for a continuation applied to the wrong value. -/
def badShape : NCode := Prim.failure (Cause.die Defect.badName)

/-- A live frontier: what the compile answers at fuel zero. -/
def frontier (p : Point) : NCode := Prim.suspend (EffThunk.body p)

/-- The cause a cause term spells. A `die` carries its value's error image as the defect
(`Defect.ofError (errOf v)`, the conversion `orDie` also applies), so `die (lit "hi")` is the
text defect rc.112 raises for `Cause.die("hi")` and `die (lit 3)` the user defect `3`; an
interruptor is the number the term evaluates to (`Cause.interrupt(fiberId?: number)`), the
`nat` its typing rule requires. DI-74: every payload `causeTy` admits evaluates here without
a wrong-shape defect (`causeOf_isSome_of_causeTy`, `causeOf_admits`,
`src/Effect4/Laws/Program/Admit.lean`); `none` and `badName` remain the ill-typed answers. -/
def causeOf (env : List Val) : CauseTerm → Option CauseV
  | .fail error => (evalTerm env error).map fun v => Cause.fail (errOf v)
  | .die defect => (evalTerm env defect).map fun v => Cause.die (Defect.ofError (errOf v))
  | .interrupt none => some (Cause.interrupt none)
  | .interrupt (some who) =>
    match evalTerm env who with
    | some (Val.nat id) => some (Cause.interrupt (some ⟨id⟩))
    | _ => none
  | .both left right => do
    let l ← causeOf env left
    let r ← causeOf env right
    some (Cause.combine l r)

/-- The exit a reified exit value spells: the exit image read back (`exitImage`,
`Machine/Stores.lean`), so `Val.exitOk v` is `Exit.success v`, `Val.exitErr c` is
`Exit.failure c`, and any other shape — including a failure whose cause no cause wrote —
is `none`. -/
def exitOfVal : Val → Option ExitV := exitImage.ofVal

theorem exitOfVal_exitOk (v : Val) : exitOfVal (Val.exitOk v) = some (Exit.success v) := rfl

theorem exitOfVal_exitErr (c : CauseV) : exitOfVal (Val.exitErr c) = some (Exit.failure c) :=
  exitImage.ofVal_toVal (Exit.failure c)

/-- A built layer context as a value (decisions row 176 (b)): the fiber-context image
(`Val.context`, `ctxImage`) of the context whose services are the map, its caches recomputed
(`Ctx.withServices`, the one constructor the runtime calls). A build answers it and the build's
readers read it back with `Val.context?`; the memo rows declare a built context at `Ty.context`,
whose members are these images (`storePost`'s `memoGet` arm), so `Ty.context` has one image.
Before the ruling a build answered the service spine (`Env.encode`), which `Val.context?` refuses
and `Ty.context` admits no member of (`E4-TYPED-CE-023`, `Test/Program/LayerDenotation.lean`). -/
def builtContext (services : Env.Ctx) : Val := Val.context (Ctx.withServices services)

/-- The context a capture's release runs under (`provideContext(release(a, exit), context)`,
`internal/effect.ts:3983`): `updateContext(self, Context.merge(context))` (`:2197`), the captured
services merged over the current ones, which the captured ones win on a shared key. Both
machines switch to it. -/
def releaseContext (previous captured : Ctx) : Ctx :=
  Ctx.withServices ((Env.ContextUpdate.provide captured.services).apply previous.services)

/-- `CurrentMemoMap` in a service map (`Layer.ts:584-592`): the map a build forks, if any. -/
def currentMemoMapOf (c : Env.Ctx) : Option MemoMapId :=
  match c.getV Env.currentMemoMapKey with
  | some (Val.memoMap ⟨index⟩) => some ⟨index⟩
  | _ => none

/-- `updateContext(self, f)` (`internal/effect.ts:2087-2096`): read the fiber context, then
`updateThen` on it. -/
def updateContextAt (update : Env.ContextUpdate) (body : Region) : NCode :=
  Prim.onSuccess (Prim.withFiber EffThunk.captureMask) (EffName.provideMask update body)

/-- `scopeAddFinalizerExit(scope, fin)` (`internal/effect.ts:3847-3858`): the `sync` half and
the continuation that runs the finalizer now when the scope had already closed; unit either
way. -/
def scopeAddAt (scope : Nat) (fin : FinName) : NCode :=
  Prim.onSuccess (Prim.sync (EffThunk.op (SyncOp.scopeAdd scope fin)))
    (EffName.afterScopeAdd Val.unit fin)

/-- `updateContext`'s identity test (`internal/effect.ts:2090`, `prevContext === nextContext`):
`Context.add` always builds a fresh map, and `Context.merge(self, that)` answers `self` itself
exactly when `self` holds something and `that` nothing (`Context.ts:1817-1819`); the body then
runs as is, with no restoring frame. -/
def updateKeepsIdentity : Env.ContextUpdate → Env.Ctx → Bool
  | .provide that, prev => decide (prev.entries ≠ [] ∧ that.entries = [])
  | _, _ => false

/-- `catch_(self, die)` (`internal/effect.ts:3289`, `:2558-2572`): the first typed error
becomes the defect, alone, through `Defect.ofError` (numeric errors retain `user`, represented
text and package errors their exact payload under `error`, DI-31; the raw unrepresented `boom`
becomes `badName`); a cause with no typed error passes through. -/
def orDieCause (cause : CauseV) : CauseV :=
  match cause.reasons.findSome? (fun | .fail e _ => some e | _ => none) with
  | some e => Cause.die (Defect.ofError e)
  | none => cause

/-- The contexts of a list of reified exits, when every one succeeded with a built context
(`builtContext`, read back by `Val.context?`): their service maps. -/
def contextsOfList : List Val → Option (List Env.Ctx)
  | [] => some []
  | x :: rest =>
    match exitOfVal x with
    | some (Exit.success c) =>
      match Val.context? c, contextsOfList rest with
      | some ctx, some ctxs => some (ctx.services :: ctxs)
      | _, _ => none
    | _ => none

/-- The contexts of an awaited exits value, read as a list (`Val.asList?`, the reader the list
type's membership reads, `fits_list_iff`): the `list` frame `exitsVal` writes, or an admitted
fiber snapshot, whose elements are fiber handles and never exits, so only the empty snapshot,
the empty list, has contexts (decisions row 186). -/
def contextsOf (v : Val) : Option (List Env.Ctx) :=
  (Val.asList? v).bind contextsOfList

/-- Whether an awaited exits value holds a failed exit, whatever its cause, the empty cause
included: `forEachConcurrent`'s `step` returns the first `Failure` exit as it is
(`internal/effect.ts:4950-4951`), so the merge fails even when the cause carries no reason
(decisions row 186). -/
def failedIn (v : Val) : Bool :=
  ((Val.asList? v).getD []).any fun x =>
    match exitOfVal x with
    | some (Exit.failure _) => true
    | _ => false

/-- `Context.mergeAll(...contexts)` (`Layer.ts:1600`) over the awaited exits; a failed build
fails the merge with every failure's reasons, in order, an empty cause's none included. -/
def mergeContextsK (v : Val) : NCode :=
  match contextsOf v with
  | some ctxs => Prim.success (builtContext (Env.Context.mergeAll ctxs))
  | none => if failedIn v then Prim.failure ⟨reasonsOfVal v⟩ else badShape

/-- The route an asynchronous invocation takes, shared by `perform` and `callback`
(DI-61 (a)). It is a plain definition, outside the
compile's structural recursion, because no arm of it compiles a subterm.

Three cases, in this order, and the order is the ruling: an **external** row registers by its
index and its evaluated request, table-independently at compile time — the table is read when
the registration executes (`externalRow`, `:1272`), not here, which is why the external case
must be decided before any row kind is consulted (the placeholder's kind is `.program`,
`Native.lean:189-191`). **`sleep`** registers on the logical clock, `0` millis yielding
(`internal/effect.ts:6052-6066`, the timer of A4). Every other operation registers a Deferred
waiter when its row is `.async`, and is `badShape` otherwise — a `callback` on a sync row is a
value of the wrong shape, exactly as before. -/
def asyncRoute (op : NativeOp) (request : Term) (p : Point) : NCode :=
  match op with
  | .external _ =>
    match evalTerm p.env request with
    | some v => Prim.async (EffName.external op v p.path) false none
    | none => badShape
  | .sleep =>
    match (evalTerm p.env request).bind NativeOp.sleepMillisOf with
    | some 0 => Prim.yieldNowWith 0
    | some (n + 1) =>
      Prim.async (EffName.store (Name.registerSleep (ClockMillis.ofNat (n + 1)))) true
        (some (EffName.store Name.cancelSleep))
    | none => badShape
  | _ =>
    match op.kind with
    | .async =>
      match (evalTerm p.env request).bind NativeOp.awaitCellOf with
      | some cell =>
        Prim.async (EffName.registerAwait cell) true (some (EffName.cancelAwait cell))
      | none => badShape
    | _ => badShape

/-- `compile` of plan §3, structural in the program; the point is data. Names are minted at
the point; `interpOf` resolves them by compiling the subterm they address. -/
def compileEff : NativeEff → Point → NCode
  | e, p =>
    match p.fuel with
    | 0 => frontier p
    | _ + 1 =>
      match e with
      | .succeed v =>
        match evalTerm p.env v with
        | some val => Prim.success val
        | none => badShape
      | .fail e =>
        match evalTerm p.env e with
        | some val => Prim.failure (Cause.fail (errOf val))
        | none => badShape
      | .failCause c =>
        match causeOf p.env c with
        | some cause => Prim.failure cause
        | none => badShape
      | .sync _ => Prim.sync (EffThunk.pure p)
      -- The thunk names this suspension, not its child: executing the outer
      -- `suspend` must return the child's complete code, including any suspension
      -- that `Effect.gen` or the printed loop constructs (`internal/effect.ts:1175-1196`).
      | .suspend _ => Prim.suspend (EffThunk.body p)
      -- DI-61: external indices route before the placeholder's kind is consulted.
      -- Both async spellings use the same dispatcher; sync calls retain their route.
      | .perform op request =>
        match op with
        | .external _ => asyncRoute op request p
        -- an invocation (decisions row 328) and a parameter's run (decisions row 340): one
        -- counted suspension, whose body `suspendBodyAt` decides, as at a source `suspend`
        | .call _ | .param _ => Prim.suspend (EffThunk.body p)
        | _ => match op.kind with
          | .sync =>
            match evalTerm p.env request with
            | some val =>
              match NativeOp.syncOpOf op p.env val with
              | some operation => Prim.sync (EffThunk.op operation)
              | none => badShape
            | none => badShape
          | .async => asyncRoute op request p
          | .program => frontier p
      | .bind first _ => Prim.onSuccess (compileEff first (p.child 0)) (EffName.cont p)
      -- `Effect.gen` is `suspend(() => fromIteratorUnsafe(…))` (`internal/effect.ts:1175-1196`):
      -- the iterator is what `suspendBodyAt` answers at this point.
      | .gen _ => Prim.suspend (EffThunk.body p)
      | .catchCause body _ => Prim.onFailure (compileEff body (p.child 0)) (EffName.caught p)
      | .catchIf _ body _ => Prim.onFailure (compileEff body (p.child 0)) (EffName.caughtError p)
      | .matchCause body _ _ =>
        Prim.onSuccessAndFailure (compileEff body (p.child 0)) (EffName.onValue p)
          (EffName.onCause p)
      | .onExit body _ => Prim.onExit (compileEff body (p.child 0)) (EffName.fin p) false
      -- `Effect.exit` returns `exitSucceed(self)` when `self` is already an `Exit`
      -- (`internal/effect.ts:3621-3622`); only a body that is not one pushes the frame.
      | .exit body =>
        match (compileEff body (p.child 0)).asExit? with
        | some exit => Prim.success (reifyExitVal exit)
        | none => Prim.exitFrame (compileEff body (p.child 0))
      | .uninterruptible _ => Prim.withFiber (EffThunk.act p)
      | .interruptible _ => Prim.withFiber (EffThunk.act p)
      | .select _ _ _ _ => Prim.suspend (EffThunk.body p)
      -- `iterate` prints inside a suspension (`let aN: T = initial` then the loop
      -- mapped to `result`), so it is a `While` frame read by `suspendBodyAt`.
      | .iterate _ _ _ _ _ _ => Prim.suspend (EffThunk.body p)
      | .yieldNow priority => Prim.yieldNowWith priority
      | .awaitFiber fiber mode =>
        match evalTerm p.env fiber with
        | some (Val.fiber ⟨id⟩) =>
          match p.awaitExit ⟨id⟩ mode with
          | some exit => Prim.ofExit exit
          | none => Prim.suspend (EffThunk.park (ParkKind.join ⟨id⟩ mode))
        | _ => badShape
      -- `forkScoped` is `flatMap(scope, scope => forkIn(self, scope, options))` (`:5381-5406`,
      -- §20): the counted `Service` read at the action, then `forkIn` on its handle
      | .withFiber (.forkScoped _ _) =>
        Prim.onSuccess (Prim.withFiber (EffThunk.act p)) (EffName.forkScopedIn p)
      | .withFiber _ => Prim.withFiber (EffThunk.act p)
      | .scoped _ => Prim.withFiber (EffThunk.act p)
      -- `contextWith(context => uninterruptibleMask(… scope … tap(acquire, scopeAddFinalizerExit
      -- (scope, exit => provideContext(release(a, exit), context)))))` (`:3971-3987`): the
      -- context read first, the rest named step by step (`contAOf`)
      | .acquireRelease _ _ => Prim.onSuccess (Prim.withFiber EffThunk.getCtx) (EffName.acquireCtx p)
      -- `Effect.provide(self, layer)` is `scopedWith` (`internal/layer.ts:15`), a `suspend`
      -- (`internal/effect.ts:3960-3968`): `suspendBodyAt` allocates the scope and names the rest
      | .provideLayer _ _ _ => Prim.suspend (EffThunk.body p)
      -- `Effect.service(key)` (`internal/effect.ts:2059`): the context read, then the lookup
      | .service key =>
        Prim.onSuccess (Prim.withFiber EffThunk.getCtx) (EffName.serviceLookup key)
      -- `Effect.provideService(self, key, value)` (`internal/effect.ts:2232`): `updateContext`
      -- with `Context.add(key, value)`, the body child 0 under it
      | .provideService key value _ =>
        match evalTerm p.env value with
        | some v =>
          updateContextAt (Env.ContextUpdate.provideService key v) (Region.program (p.child 0))
        | none => badShape
      -- `provideContext` merges supplied services and restores the previous context.
      | .provideContext context body =>
        match (evalTerm p.env context).bind Val.context? with
        | some built =>
          match (compileEff body (p.child 0)).asExit? with
          | some exit => Prim.ofExit exit
          | none => updateContextAt (Env.ContextUpdate.provide built.services)
              (Region.program (p.child 0))
        | none => badShape
      -- A restore site (decisions row 245): `restore(e)` is a call made when the program is
      -- built, of the function `uninterruptibleMask` chose at its entry (`:4340-4352`:
      -- `f(identity)` or `f(interruptible)`). So the node has no step of its own. Its saved bit
      -- is read at the node's point, as `select` reads its scrutinee: a true bit is
      -- `interruptible` over the body (`actionAt`), a false bit is the body as it is, at child 0
      | .restore saved body =>
        match (evalTerm p.env saved).bind Val.savedMask? with
        | some true => Prim.withFiber (EffThunk.act p)
        | some false => compileEff body (p.child 0)
        | none => badShape
      -- a definition block (decisions row 328): no step of its own; the main program at child 1
      | .defs _ _ main _ => compileEff main (p.child 1)
      -- an invocation with programs (decisions row 340): one counted suspension, as `call`
      | .invoke _ _ _ => Prim.suspend (EffThunk.body p)

/-- The program at a point of the root: the subterm compiled there, or the frontier. -/
def resolve (root : NativeEff) (p : Point) : NCode :=
  match Node.at_ (Node.eff root) p.path with
  | some (Node.eff e) => compileEff e p
  | _ => badShape

/-! ## Layers: `self.build(memoMap, scope)` at a point (the join, 2026-09-07)

A layer is a subterm (`Node.layer`), its identity its path (`LayerId`), and its build is
compiled at its point the way a program is at its (`compileEff`): structural in the term,
with the point its address, the memo map and the scope the two arguments `build` takes
(`Layer.ts:230-232`). The protocol is `Machine/Layer.lean`'s (`7cbd436`), arm for arm, with
`resolveLayer root (q.child i)` where it had `progOf table (ProgName.layerBuild …)`. -/

/-- `self.build(memoMap, scope)` by the constructor (`Layer.ts`, one arm per constructor site).
`Layer.succeed` is `fromBuildUnsafe(succeed(Context.make(key, value)))` (`:1129-1130`), no
scope of its own; `fresh` calls the inner build with a brand-new map on the same scope
(`:3851`); `orDie` wraps the inner build in `catch_(_, die)` (`:3327`); every other constructor
is a `fromBuild` wrapper (`:333-345`, `:386`, `:1915`) that forks a child of the caller's scope
first and builds inside it (`innerLayerAt`). -/
def compileLayer : LayerTerm NativeOp → Point → MemoMapId → Nat → NCode
  | .succeed key value, _, _, _ =>
    match Lit.toVal value with
    | some v => Prim.success (builtContext (Env.Context.empty.addV key v))
    | none => badShape
  | .fresh _, q, _, scope =>
    Prim.onSuccess (Prim.sync (EffThunk.op (SyncOp.memoFork none)))
      (EffName.freshThen (q.child 0) scope)
  | .orDie inner, q, m, scope =>
    Prim.onFailure (compileLayer inner (q.child 0) m scope) EffName.orDie
  -- a reference is resolved by `resolveLayer`, which redirects to the target before this
  -- table is consulted; a reference reaching the table is a forged path, the refusal
  | .ref _, _, _, _ => badShape
  | _, q, m, scope =>
    Prim.onSuccess (Prim.sync (EffThunk.op (SyncOp.scopeFork scope FinalizerStrategy.sequential)))
      (EffName.fromBuildThen q m)

/-- A layer term at a point without fuel: a reference is the live frontier at its own point (no
fuel for its hop; DB-04: fuel exhaustion is never an error), `orDie` resolves its inner layer (a
child of a point without fuel has none either), every other term is the table's. Structural in
the term, the descent no fuel can make (as `denoteLayerZero` is). -/
def resolveLayerZero : LayerTerm NativeOp → Point → MemoMapId → Nat → NCode
  | .ref _, q, _, _ => frontier q
  | .orDie inner, q, m, scope =>
    Prim.onFailure (resolveLayerZero inner (q.child 0) m scope) EffName.orDie
  | l, q, m, scope => compileLayer l q m scope

/-- A layer term at a point, at the given fuel (the point's own, `resolveLayer.resolveLayerTerm`):
with none, `resolveLayerZero`; else a reference hops to its target's term at the target's path,
one fuel down (`Point.redirect`), and `orDie` resolves its inner layer one fuel down
(`Point.child`). `Layer.orDie(self)` builds `self` whatever layer it is (`Layer.ts:3327-3328`,
`self.build(memoMap, scope)`), so a reference under `orDie`, at a reference's target or not,
resolves as every other child does (decisions row 185). Every other term is the table's. -/
def resolveLayerWith (root : NativeEff) : Nat → LayerTerm NativeOp → Point → MemoMapId → Nat → NCode
  | 0, l, q, m, scope => resolveLayerZero l q m scope
  | f + 1, .ref target, q, m, scope =>
    match Node.at_ (Node.eff root) (q.redirect target).path with
    | some (Node.layer (.ref _)) => badShape
    | some (Node.layer l) => resolveLayerWith root f l (q.redirect target) m scope
    | _ => badShape
  | f + 1, .orDie inner, q, m, scope =>
    Prim.onFailure (resolveLayerWith root f inner (q.child 0) m scope) EffName.orDie
  | _ + 1, l, q, m, scope => compileLayer l q m scope

/-- The layer at a point of the root, built: `compileLayer` of the node there. A reference
(`LayerTerm.ref`, the host rows slice) is compiled as its target at the target's path, one
hop and one fuel down (`Point.redirect`): both memo sites (`EffThunk.memoLookup`'s
`SyncOp.memoGet q.layerKey` and `SyncOp.memoBuild q.layerKey`) then key on the target's path, so
the defining occurrence and every reference share one memo entry, which is the whole of the
memo fix (DB-12: identity is a path, the path of the definition; in a body, with the running
call, decisions row 341, step 3). Well-formedness
(`Refs.lean` `layerRefsWF`) forbids a reference to a reference, so a hop lands on a term that is
no reference; a reference at the target is the refusal. A reference under an `orDie` at the
target hops again, one more fuel down. -/
def resolveLayer (root : NativeEff) (q : Point) (m : MemoMapId) (scope : Nat) : NCode :=
  match Node.at_ (Node.eff root) q.path with
  | some (Node.layer l) => resolveLayerTerm root l q m scope
  | _ => badShape
where
  /-- The term at the point, built at the point's fuel (`resolveLayerWith`): a reference is the
  hop, which costs one fuel and is a live frontier when none is left; `orDie` resolves its inner
  layer (decisions row 185). -/
  resolveLayerTerm (root : NativeEff) (l : LayerTerm NativeOp) (q : Point) (m : MemoMapId)
      (scope : Nat) : NCode :=
    resolveLayerWith root q.fuel l q m scope

/-- How many layers the `mergeAll` at a point has; `0` at any other node. -/
def mergeAllCount (root : NativeEff) (q : Point) : Nat :=
  match Node.at_ (Node.eff root) q.path with
  | some (Node.layer (.mergeAll layers)) => layers.length
  | _ => 0

/-- What runs inside a `fromBuild` wrapper, on the forked layer scope, by the layer at `q`:
a memoized leaf's lookup (`Layer.ts:386`, a `suspend`), `provideWith`'s dependency build
(child 1) then the dependent (`:1916-1919`), or `mergeAllEffect`'s parallel parent
(`:1596`). The constructors `compileLayer` handles without a wrapper are compiled as there,
for totality. -/
def innerLayerAt (root : NativeEff) (q : Point) (m : MemoMapId) (child : Nat) : NCode :=
  match Node.at_ (Node.eff root) q.path with
  | some (Node.layer (.effect _ _)) => Prim.suspend (EffThunk.memoLookup q m child)
  | some (Node.layer (.effectDiscard _)) => Prim.suspend (EffThunk.memoLookup q m child)
  | some (Node.layer (.provide _ _)) =>
    Prim.onSuccess (resolveLayer root (q.child 1) m child)
      (EffName.provideThen q m child CombineMode.provide)
  | some (Node.layer (.provideMerge _ _)) =>
    Prim.onSuccess (resolveLayer root (q.child 1) m child)
      (EffName.provideThen q m child CombineMode.provideMerge)
  | some (Node.layer (.merge _ _)) =>
    Prim.onSuccess (Prim.sync (EffThunk.op (SyncOp.scopeFork child FinalizerStrategy.parallel)))
      (EffName.mergeChildren q m)
  -- `mergeAllEffect` for `mergeAll` (`Layer.ts:1596`): the same parallel parent, the
  -- siblings walked along the `layers` spine
  | some (Node.layer (.mergeAll _)) =>
    Prim.onSuccess (Prim.sync (EffThunk.op (SyncOp.scopeFork child FinalizerStrategy.parallel)))
      (EffName.mergeAllChildren q m)
  | some (Node.layer l) => compileLayer l q m child
  | _ => badShape

/-- A leaf's construction on its layer scope: `effectContext` is `fromBuildMemo((_, scope) =>
Scope.provide(effect, scope))` (`Layer.ts:1482`), and `Scope.provide` is `provideService(Scope)`
(`internal/effect.ts:3932-3935`) — a region over the body at child 0, whose answer
`Context.make(key, _)` binds (`Layer.effect`, `:1440`) or `Context.empty()` replaces
(`effectDiscard`, `:1515`). -/
def constructionAt (root : NativeEff) (q : Point) (layerScope : Nat) : NCode :=
  match Node.at_ (Node.eff root) q.path with
  | some (Node.layer (.effect key _)) =>
    updateContextAt (Env.ContextUpdate.provideService Env.scopeKey (Val.scopeHandle layerScope))
      (Region.construct (q.child 0) (some key))
  | some (Node.layer (.effectDiscard _)) =>
    updateContextAt (Env.ContextUpdate.provideService Env.scopeKey (Val.scopeHandle layerScope))
      (Region.construct (q.child 0) none)
  | _ => badShape

/-- A region's program. -/
def regionCode (root : NativeEff) : Region → NCode
  | .program q => resolve root q
  | .build q m scope => resolveLayer root q m scope
  | .buildAdding q m scope =>
    Prim.onSuccess (resolveLayer root q m scope) (EffName.addCurrentMemoMap m)
  | .construct q key => Prim.onSuccess (resolve root q) (EffName.bindService key)

/-! ### The continuations that read a value

Each is a function of the value, so that a theorem about it case-splits on a reader
(`Val.context?`, `Val.scope?`, …) and never has to match a compiled `match` (the Layer machine's
`*K` functions, `Machine/Layer.lean`). A built context and the fiber context share one reader,
`Val.context?` (decisions row 176 (b), `builtContext`). -/

/-- `scopedWith`'s scope is made, the handle in hand (`internal/layer.ts:15-21`): the node's
`local` flag decides the build; the scope closes with the exit (`internal/effect.ts:3967`).
Both build entries use the layer's closed lexical environment; the body retains `p`. -/
def provideLayerWithK (root : NativeEff) (p : Point) (scope : Nat) : NCode :=
  match Node.at_ (Node.eff root) p.path with
  | some (Node.eff (.provideLayer _ isLocal _)) =>
    Prim.onExit
      (Prim.onSuccess
        (if isLocal then
          Prim.onSuccess (Prim.sync (EffThunk.op (SyncOp.memoFork none)))
            (EffName.withMemoMapThen p.layerBuild scope)
        else
          Prim.onSuccess (Prim.withFiber EffThunk.getCtx)
            (EffName.buildWithScopeFromContext p.layerBuild scope))
        (EffName.provideLayerBody p))
      (EffName.scopeClose scope) false
  | _ => badShape

/-- `flatMap(build, context => provideContext(self, context))` (`internal/layer.ts:20`) on the
built context; `provideContext` of an exit is that exit (`internal/effect.ts:2196`). -/
def provideLayerBodyK (root : NativeEff) (p : Point) (v : Val) : NCode :=
  match Val.context? v with
  | some built =>
    match (resolve root (p.child 1)).asExit? with
    | some exit => Prim.ofExit exit
    | none => updateContextAt (Env.ContextUpdate.provide built.services) (Region.program (p.child 1))
  | none => badShape

/-- `updateContext` on the previous context (`internal/effect.ts:2088-2095`): `f(prev)`; the
same object runs the body as is (`:2090`), else `setContext(next)` and the restoring frame. -/
def updateThenK (_root : NativeEff) (update : Env.ContextUpdate) (body : Region)
    (previousFlag : Bool) (v : Val) :
    NCode :=
  match Val.context? v with
  | some prev =>
    if updateKeepsIdentity update prev.services then
      Prim.withFiber (EffThunk.restoreRegion body previousFlag)
    else
      Prim.onSuccess
        (Prim.withFiber (EffThunk.setCtx (Ctx.withServices (update.apply prev.services))))
        (EffName.bodyThen body prev previousFlag)
  | none => badShape

/-- `Layer.buildWithScope` on the fiber context (`Layer.ts:974-979`): `forkOrCreate` first. -/
def buildWithScopeK (q : Point) (scope : Nat) (v : Val) : NCode :=
  match Val.context? v with
  | some ctx =>
    Prim.onSuccess (Prim.sync (EffThunk.op (SyncOp.memoFork (currentMemoMapOf ctx.services))))
      (EffName.withMemoMapThen q scope)
  | none => badShape

/-- `Context.add(CurrentMemoMap, memoMap)` over the built context (`Layer.ts:762`). -/
def addCurrentMemoMapK (m : MemoMapId) (v : Val) : NCode :=
  match Val.context? v with
  | some ctx =>
    Prim.success (builtContext (ctx.services.addV Env.currentMemoMapKey (Val.memoMap m)))
  | none => badShape

/-- `provideWith` on the dependency's context (`Layer.ts:1920-1923`): the dependent's build,
child 0, under `provideContext(context)`, then the combiner. -/
def provideThenK (q : Point) (m : MemoMapId) (scope : Nat) (mode : CombineMode) (v : Val) :
    NCode :=
  match Val.context? v with
  | some ctx =>
    Prim.onSuccess
      (updateContextAt (Env.ContextUpdate.provide ctx.services) (Region.build (q.child 0) m scope))
      (EffName.combineWith mode ctx.services)
  | none => badShape

/-- `f(merged, context)` (`Layer.ts:1923`): `identity` for `provide` (`:2348`), the built context
answered as it was read (`Val.context?` is exact, so this is the value itself);
`Context.merge(that, self)` for `provideMerge` (`:2800`). -/
def combineWithK (mode : CombineMode) (that : Env.Ctx) (v : Val) : NCode :=
  match Val.context? v with
  | some merged =>
    match mode with
    | CombineMode.provide => Prim.success (Val.context merged)
    | CombineMode.provideMerge => Prim.success (builtContext (that.merge merged.services))
  | none => badShape

/-- `Context.make(key, value)` over a leaf's answer (`Layer.ts:1440`), or `Context.empty()` in
place of it (`:1515`). -/
def bindServiceK (key : Option ServiceKey) (v : Val) : NCode :=
  match key with
  | some key => Prim.success (builtContext (Env.Context.empty.addV key v))
  | none => Prim.success (builtContext Env.Context.empty)

/-- `Effect.service(key)` on the fiber context: the value, or the host throw as a defect
(`Context.getUnsafe`, `internal/effect.ts:2134`; `Defect.missingService`). The defect stores the
key it looked up, as rc.112's message names it (`Context.ts:1591-1601`; the owner's ruling R5,
2026-10-19). -/
def serviceLookupK (key : ServiceKey) (v : Val) : NCode :=
  match Val.context? v with
  | some ctx =>
    match ctx.services.getV key with
    | some value => Prim.success value
    | none => Prim.failure (Cause.die (Defect.missingService key))
  | none => badShape

/-! ## Generators: the statement walker behind `iterNext` -/

/-- The number of `bindYield` statements among the first `k` of a list: the bindings a block
has made at position `k`, dropped when the block ends. -/
def localBinds : Stmts NativeOp → Nat → Nat
  | .cons (.bindYield _) t, k + 1 => 1 + localBinds t k
  | .cons _ t, k + 1 => localBinds t k
  | _, _ => 0

/-- Split a program counter into the block it stands in and the position within it. A
program counter is `1^k₀ ++ [0, s₁] ++ 1^k₁ ++ … ++ [0, sₙ] ++ 1^kₙ`: a run of `1`s is the
position in a list, `0` descends into the head statement and the next index selects its
block. Read from the front, so an else block's selector `[0, 1]` is never mistaken for a
position (finding A3-2, 2026-09-04). -/
def walkPc : List Nat → List Nat → Nat → List Nat × Nat
  | [], block, k => (block, k)
  | 1 :: rest, block, k => walkPc rest block (k + 1)
  | 0 :: sel :: rest, block, k => walkPc rest (block ++ List.replicate k 1 ++ [0, sel]) 0
  | _ :: rest, block, k => walkPc rest block k

def splitPc (pc : List Nat) : List Nat × Nat := walkPc pc [] 0

/-- The statements of the block at `block` (a path to a `stmts` node under the generator's
body). -/
def blockAt (root : NativeEff) (p : Point) (block : List Nat) : Option (Stmts NativeOp) :=
  match Node.at_ (Node.eff root) (p.path ++ [0] ++ block) with
  | some (Node.stmts ss) => some ss
  | _ => none

/-- The environment on leaving a block: the block's local bindings dropped from the end. -/
def blockEnv (root : NativeEff) (p : Point) (block : List Nat) (k : Nat) (env : List Val) :
    List Val :=
  match blockAt root p block with
  | some ss => env.take (env.length - localBinds ss k)
  | none => env

/-- Leave the block at `pc` (its statements exhausted): the environment loses the block's
bindings, and control continues after the enclosing statement — or at the head of the
enclosing `while` again. `none` is the end of the generator's body. -/
def blockExit (root : NativeEff) (p : Point) (pc : List Nat) (env : List Val) :
    Option (List Nat × List Val) :=
  let (block, k) := splitPc pc
  let env := blockEnv root p block k env
  match block.reverse with
  | _ :: 0 :: outer =>
    let base := outer.reverse
    match Node.at_ (Node.eff root) (p.path ++ [0] ++ base) with
    | some (Node.stmts (.cons (.whileTrue _) _)) => some (base ++ [0, 0], env)
    | _ => some (base ++ [1], env)
  | _ => none

/-- Leave the innermost enclosing `while` (`break`): pop blocks until one is a loop body,
dropping their bindings. -/
def loopExit (root : NativeEff) : Nat → Point → List Nat → List Val →
    Option (List Nat × List Val)
  | 0, _, _, _ => none
  | depth + 1, p, pc, env =>
    let (block, k) := splitPc pc
    let env := blockEnv root p block k env
    match block.reverse with
    | _ :: 0 :: outer =>
      let base := outer.reverse
      match Node.at_ (Node.eff root) (p.path ++ [0] ++ base) with
      | some (Node.stmts (.cons (.whileTrue _) _)) => some (base ++ [1], env)
      | _ => loopExit root depth p base env
    | _ => none

/-- The generator's step: from the list at `pc` with `env` in scope, through pure statements
to the next yield, the return, or the body's end. Pure successes are folded inline
(`folded`); a yielded failure halts; anything else resumes with the advanced name. -/
def runStmts (root : NativeEff) (p : Point) :
    Nat → List Nat → List Val → List Val → List Val × IterStep EffName EffThunk Val Err Defect FiberId Ann
  | 0, pc, env, folded =>
    (folded, IterStep.resume (frontier { p with path := p.path ++ [0] ++ pc, env := env, fuel := 0 })
      (EffName.gen { p with env := env } pc false))
  | fuel + 1, pc, env, folded =>
    match blockAt root p pc with
    | some .nil =>
      match blockExit root p pc env with
      | none => (folded, IterStep.done Val.unit)
      | some (pc', env') => runStmts root p fuel pc' env' folded
    | some (.cons s _) =>
      match s with
      | .bindYield e => yieldOf e true fuel pc env folded
      | .yieldDiscard e => yieldOf e false fuel pc env folded
      | .ret v =>
        match evalTerm env v with
        | some value => (folded, IterStep.done value)
        | none => (folded, IterStep.halt (Cause.die Defect.badName))
      | .ifElse test _ _ =>
        match evalTerm env test with
        | some (Val.bool true) => runStmts root p fuel (pc ++ [0, 0]) env folded
        | some (Val.bool false) => runStmts root p fuel (pc ++ [0, 1]) env folded
        | _ => (folded, IterStep.halt (Cause.die Defect.badName))
      | .whileTrue _ => runStmts root p fuel (pc ++ [0, 0]) env folded
      | .breakLoop =>
        match loopExit root (pc.length + 1) p pc env with
        | some (pc', env') => runStmts root p fuel pc' env' folded
        | none => (folded, IterStep.halt (Cause.die Defect.badName))
    | none => (folded, IterStep.halt (Cause.die Defect.badName))
  where
    /-- The effect of a yield statement at `pc`, compiled at its own point. -/
    yieldOf (e : NativeEff) (bind : Bool) (fuel : Nat) (pc : List Nat) (env : List Val)
        (folded : List Val) : List Val × IterStep EffName EffThunk Val Err Defect FiberId Ann :=
      let q : Point := { p with path := p.path ++ [0] ++ pc ++ [0, 0], env := env, fuel := fuel + 1 }
      match compileEff e q with
      | Prim.success value =>
        runStmts root p fuel (pc ++ [1]) (if bind then env ++ [value] else env) (folded ++ [value])
      | Prim.failure cause => (folded, IterStep.halt cause)
      | prim => (folded, IterStep.resume prim (EffName.gen { p with env := env } (pc ++ [1]) bind))

/-! ## The names' meaning -/

/-- The fiber action a point names: the action node, or a mask over a body. -/
def actionAt (root : NativeEff) (p : Point) : Option NAction :=
  match Node.at_ (Node.eff root) p.path with
  | some (Node.eff (.uninterruptible _)) =>
    some (WithFiberAction.setInterruptible (resolve root (p.child 0)) false)
  | some (Node.eff (.interruptible _)) =>
    some (WithFiberAction.setInterruptible (resolve root (p.child 0)) true)
  -- a restore site whose saved bit is true (`compileEff` names this point's action at no other
  -- value): `interruptible` over the body, child 0, as the node above
  | some (Node.eff (.restore _ _)) =>
    some (WithFiberAction.setInterruptible (resolve root (p.child 0)) true)
  | some (Node.eff (.withFiber a)) =>
    let q := p.child 0
    let refuse : NAction := WithFiberAction.refuse (Cause.die Defect.badName)
    -- a snapshot's fibers, or a tuple of fiber handles
    let handles : Val → Option (List FiberId) := fun
      | Value.fiberSnapshot hs => (Store.Image.list Value.fiberHandle).ofVal hs
      | v => (Val.tuple? v).bind fun vs => vs.mapM fun
        | Val.fiber ⟨id⟩ => some ⟨id⟩
        | _ => none
    some (match a with
      | .fork _ options => WithFiberAction.fork (resolve root (q.child 0)) options q.path
      | .forkIn _ options scope =>
        match evalTerm p.env scope with
        | some (Val.scopeHandle s) =>
          WithFiberAction.forkIn (resolve root (q.child 0)) options s q.path
        | _ => refuse
      -- the `Scope` service read (`Context.ts:423`, §20); `forkScopedAt` is the `forkIn` half
      | .forkScoped _ _ => WithFiberAction.ambientScope
      | .runIn target scope =>
        match evalTerm p.env target, evalTerm p.env scope with
        | some (Val.fiber ⟨id⟩), some (Val.scopeHandle s) => WithFiberAction.runIn ⟨id⟩ s
        | _, _ => refuse
      | .interrupt target =>
        match evalTerm p.env target with
        | some (Val.fiber ⟨id⟩) => WithFiberAction.interrupt ⟨id⟩
        | _ => refuse
      | .interruptScoped target =>
        match evalTerm p.env target with
        | some (Val.fiber ⟨id⟩) => WithFiberAction.interruptScoped ⟨id⟩
        | _ => refuse
      | .interruptAll targets interruptor =>
        match (evalTerm p.env targets).bind handles with
        | some ids =>
          match interruptor with
          | none => WithFiberAction.interruptAll ids none
          | some who =>
            match evalTerm p.env who with
            | some (Val.nat id) => WithFiberAction.interruptAll ids (some ⟨id⟩)
            | _ => refuse
        | none => refuse
      | .awaitAll targets =>
        match (evalTerm p.env targets).bind handles with
        | some ids => WithFiberAction.awaitAll ids
        | none => refuse
      | .awaitAllFailFast targets =>
        match (evalTerm p.env targets).bind handles with
        | some ids => WithFiberAction.awaitAllFailFast ids
        | none => refuse
      | .snapshotChildren => WithFiberAction.snapshotChildren
      | .awaitNewChildren snapshot =>
        match (evalTerm p.env snapshot).bind handles with
        | some ids => WithFiberAction.awaitNewChildren ids
        | none => refuse
      | .raceAll es => WithFiberAction.raceAll (entrants es (q.child 0)) (some (q.child 0).path)
      | .raceAllFirst es => WithFiberAction.raceAllFirst (entrants es (q.child 0)) (some (q.child 0).path)
      | .context _ => WithFiberAction.getContext
      | .getId => WithFiberAction.getId
      | .closeScope scope exit =>
        match evalTerm p.env scope, (evalTerm p.env exit).bind exitOfVal with
        | some (Val.scopeHandle s), some e => WithFiberAction.closeScope s e
        | _, _ => refuse
      | .getInterruptible => WithFiberAction.getInterruptible)
  | _ => none
where
  /-- The entrants of a race, each compiled at its own point (`effs` node children). -/
  entrants : Effs NativeOp → Point → List NCode
    | .nil, _ => []
    | .cons h t, q => compileEff h (q.child 0) :: entrants t (q.child 1)

/-- `forkScoped`'s second half (`forkIn(self, scope, options)`, `internal/effect.ts:5406`; §20)
at a `forkScoped` node: the child compiled at the action's program, the node's options and the
handle the service read answered. The compile does not mint a registration identity — the
store allocates one per executed registration, as `:5366` does (`E4-CHECK-CE-016`). -/
def forkScopedAt (root : NativeEff) (p : Point) (scope : Nat) : Option NAction :=
  match Node.at_ (Node.eff root) p.path with
  | some (Node.eff (.withFiber (.forkScoped _ options))) =>
    some (WithFiberAction.forkIn (resolve root ((p.child 0).child 0)) options scope (p.child 0).path)
  | _ => none

/-- `cont[contA](value, fiber)`. -/
def contAOf (root : NativeEff) : EffName → Val → NCode
  | .cont p, v => resolve root (p.childWith 1 v)
  | .onValue p, v => resolve root (p.childWith 1 v)
  | .restore exit, _ => Prim.ofExit exit
  | .merge exit, _ => Prim.ofExit exit
  | .reFail cause, _ => Prim.failure cause
  | .forkScopedIn p, Val.scopeHandle s => Prim.withFiber (EffThunk.forkInAt p s)
  | .forkScopedIn _, _ => badShape
  | .scopeOpen p, Val.scopeHandle s =>
    Prim.onExit (Prim.onSuccess (Prim.withFiber EffThunk.getCtx) (EffName.scopeProvide p s))
      (EffName.scopeClose s) false
  | .scopeOpen _, _ => badShape
  | .scopeProvide p s, v =>
    -- the previous context is read back off the value; any other shape is the wrong one
    match Val.context? v with
    | some previous =>
      Prim.onSuccess (Prim.withFiber (EffThunk.setCtx (previous.withScope s)))
        (EffName.scopeBody p previous)
    | none => badShape
  | .scopeBody p previous, _ =>
    Prim.onExit (resolve root (p.child 0)) (EffName.restoreCtx previous) false
  | .constant v, _ => Prim.success v
  | .abort, _ => Prim.success Val.unit
  | .store name, v => embed (Effect4.Machine.contAOf name v)
  -- `acquireRelease` (`internal/effect.ts:3971-3987`): the context read back off the value
  | .acquireCtx p, v =>
    match Val.context? v with
    | some ctx => Prim.withFiber (EffThunk.acquireMasked p ctx)
    | none => badShape
  -- the `Scope` service read answered its handle (`:3929`): the acquire, child 0
  | .acquireIn p ctx, Val.scopeHandle s =>
    Prim.onSuccess (resolve root (p.child 0)) (EffName.acquired p ctx s)
  | .acquireIn _ _, _ => badShape
  -- `tap`: register the release as a capture on the scope (`:3983`), then answer `a`
  | .acquired p ctx s, a =>
    Prim.onSuccess (Prim.sync (EffThunk.op (SyncOp.scopeAdd s (FinName.foreign (p.capture a ctx)))))
      (EffName.afterScopeAdd a (FinName.foreign (p.capture a ctx)))
  -- `:3856`: unit, the registration took; `:3853`: the scope had closed and its closing exit
  -- came back, so run the release now (one row with an `if`, so the term reference splits
  -- the same way)
  | .afterScopeAdd a fin, v =>
    if v = Val.unit then Prim.success a
    else
      match exitOfVal v with
      | some exit => Prim.onSuccess (embed (finProgram fin exit)) (EffName.constant a)
      | none => badShape
  -- `provideContext(release(a, exit), context)` (`:2180-2199`): the current context read
  -- back off the value, the captured one merged over it (`releaseContext`), the release under
  -- the restoring finalizer
  | .releaseUnder p ctx exit, v =>
    match Val.context? v with
    | some previous =>
      Prim.onSuccess (Prim.withFiber (EffThunk.setCtx (releaseContext previous ctx)))
        (EffName.releaseBody p exit previous)
    | none => badShape
  | .releaseBody p exit previous, _ =>
    Prim.withFiber (EffThunk.releaseMasked (p.childWith 1 (reifyExitVal exit)) previous)
  -- the join: `scopedWith`'s scope is made (`internal/effect.ts:3966`); `internal/layer.ts:15-21`
  | .provideLayerWith p, Val.scopeHandle scope => provideLayerWithK root p scope
  | .provideLayerWith _, _ => badShape
  | .provideLayerBody p, v => provideLayerBodyK root p v
  | .provideMask update body, v =>
    match Val.savedMask? v with
    | some flag => Prim.withFiber (EffThunk.provideMasked update body flag)
    | none => badShape
  | .updateThen update body previousFlag, v => updateThenK root update body previousFlag v
  | .bodyThen body previous previousFlag, _ =>
    Prim.onExit (Prim.withFiber (EffThunk.restoreRegion body previousFlag))
      (EffName.restoreCtx previous) false
  | .buildWithScopeFromContext q scope, v => buildWithScopeK q scope v
  -- `buildWithMemoMap` (`Layer.ts:756-765`) on the forked-or-created map
  | .withMemoMapThen q scope, Val.memoMap ⟨id⟩ =>
    updateContextAt (Env.ContextUpdate.provideService Env.currentMemoMapKey (Val.memoMap ⟨id⟩))
      (Region.buildAdding q ⟨id⟩ scope)
  | .withMemoMapThen _ _, _ => badShape
  | .addCurrentMemoMap m, v => addCurrentMemoMapK m v
  -- `fromBuild` (`Layer.ts:339-344`) on the forked layer scope
  | .fromBuildThen q m, Val.scopeHandle child =>
    Prim.onExit (innerLayerAt root q m child)
      (EffName.store (Name.finalizerName (FinName.closeChildOnFailure child))) false
  | .fromBuildThen _ _, _ => badShape
  -- `getOrElseMemoize` after `get` (`Layer.ts:451-455`): a hit is the entry's deferred and its
  -- owning map (`:439-440`, `:246-249`), registering the entry finalizer on the caller scope
  -- then awaiting; unit is a miss, `memoMapBuild`
  | .memoize q _ scope, Val.list [Val.promise ⟨cell⟩, Val.memoMap ⟨owner⟩] =>
    Prim.onSuccess (scopeAddAt scope (FinName.memoEntry q.layerKey ⟨owner⟩))
      (EffName.awaitPromise ⟨cell⟩)
  | .memoize q m scope, Val.unit =>
    Prim.onSuccess (Prim.sync (EffThunk.op (SyncOp.memoBuild q.layerKey m)))
      (EffName.buildIntoLayerScope q m scope)
  | .memoize _ _ _, _ => badShape
  | .awaitPromise cell, _ =>
    Prim.async (EffName.registerAwait cell) true (some (EffName.cancelAwait cell))
  | .buildIntoLayerScope q m scope, Val.scopeHandle layerScope =>
    Prim.onSuccess (scopeAddAt scope (FinName.memoEntry q.layerKey m))
      (EffName.thenBuildInto q m layerScope)
  | .buildIntoLayerScope _ _ _, _ => badShape
  | .thenBuildInto q m layerScope, _ =>
    Prim.onExit (constructionAt root q layerScope)
      (EffName.store (Name.finalizerName (FinName.memoDone q.layerKey m))) false
  | .freshThen q scope, Val.memoMap ⟨id⟩ => resolveLayer root q ⟨id⟩ scope
  | .freshThen _ _, _ => badShape
  | .provideThen q m scope mode, v => provideThenK q m scope mode v
  | .combineWith mode that, v => combineWithK mode that v
  -- `mergeAllEffect` (`Layer.ts:1596-1600`): the parallel parent, one sequential child per
  -- sibling with that sibling's build forked into it, then the await and the merge
  | .mergeChildren q m, Val.scopeHandle parent =>
    Prim.onSuccess
      (Prim.sync (EffThunk.op (SyncOp.scopeFork parent FinalizerStrategy.sequential)))
      (EffName.mergeForkOne q 0 m parent [])
  | .mergeChildren _ _, _ => badShape
  | .mergeForkOne q i m parent forked, Val.scopeHandle child =>
    Prim.onSuccess (Prim.withFiber (EffThunk.forkLayer (q.child i) m child))
      (EffName.mergeForkNext q i m parent forked)
  | .mergeForkOne _ _ _ _ _, _ => badShape
  | .mergeForkNext q i m parent forked, Val.fiber ⟨id⟩ =>
    if i = 0 then
      Prim.onSuccess
        (Prim.sync (EffThunk.op (SyncOp.scopeFork parent FinalizerStrategy.sequential)))
        (EffName.mergeForkOne q 1 m parent (forked ++ [⟨id⟩]))
    else
      Prim.onSuccess (Prim.withFiber (EffThunk.awaitAllFailFast (forked ++ [⟨id⟩])))
        EffName.mergeContexts
  | .mergeForkNext _ _ _ _ _, _ => badShape
  -- `mergeAll` (`Layer.ts:1596-1600`): the same protocol over the `layers` spine, the sibling
  -- count read off the node at `q`; no layers is `forEach([])`, the empty merge
  | .mergeAllChildren q m, Val.scopeHandle parent =>
    if 0 < mergeAllCount root q then
      Prim.onSuccess
        (Prim.sync (EffThunk.op (SyncOp.scopeFork parent FinalizerStrategy.sequential)))
        (EffName.mergeAllForkOne q 0 m parent [])
    else
      Prim.onSuccess (Prim.withFiber (EffThunk.awaitAllFailFast [])) EffName.mergeContexts
  | .mergeAllChildren _ _, _ => badShape
  | .mergeAllForkOne q i m parent forked, Val.scopeHandle child =>
    Prim.onSuccess (Prim.withFiber (EffThunk.forkLayer (q.spineChild i) m child))
      (EffName.mergeAllForkNext q i m parent forked)
  | .mergeAllForkOne _ _ _ _ _, _ => badShape
  | .mergeAllForkNext q i m parent forked, Val.fiber ⟨id⟩ =>
    if i + 1 < mergeAllCount root q then
      Prim.onSuccess
        (Prim.sync (EffThunk.op (SyncOp.scopeFork parent FinalizerStrategy.sequential)))
        (EffName.mergeAllForkOne q (i + 1) m parent (forked ++ [⟨id⟩]))
    else
      Prim.onSuccess (Prim.withFiber (EffThunk.awaitAllFailFast (forked ++ [⟨id⟩])))
        EffName.mergeContexts
  | .mergeAllForkNext _ _ _ _ _, _ => badShape
  | .mergeContexts, v => mergeContextsK v
  | .serviceLookup key, v => serviceLookupK key v
  | .bindService key, v => bindServiceK key v
  | _, v => Prim.success v

/-- Select the first Fail once, then test its represented payload. A malformed
predicate is a miss, as is an unrepresented first failure (DI-09). -/
def caughtErrorValue? (env : List Val) (test : Term) (cause : CauseV) : Option Val := do
  let value ← firstErrorValue? cause
  if evalTerm (env ++ [value]) test = some (.bool true) then some value else none

/-- `cont[contE](cause, fiber)`. -/
def contEOf (root : NativeEff) : EffName → CauseV → NCode
  | .caught p, cause => resolve root (p.childWith 1 (Val.exitErr cause))
  | .caughtError p, cause =>
    match Node.at_ (Node.eff root) p.path with
    | some (.eff (.catchIf test _ _)) =>
      match caughtErrorValue? p.env test cause with
      | some value => resolve root (p.childWith 1 value)
      | none => Prim.failure cause
    | _ => Prim.failure cause
  | .onCause p, cause => resolve root (p.childWith 2 (Val.exitErr cause))
  | .restore exit, cause => Prim.ofExit (Exit.restoreAfterFinalizer exit (Exit.failure cause))
  | .merge exit, cause => Prim.ofExit (Exit.restoreAfterFinalizer exit (Exit.failure cause))
  | .constant v, _ => Prim.success v
  | .store name, cause => embed (Effect4.Machine.contEOf name cause)
  | .orDie, cause => Prim.failure (orDieCause cause)
  | _, cause => Prim.failure cause

/-- The cancel effect a cancel name runs (`Deferred.await`'s cleanup splices the waiter out,
as the stores spell it); an embedded cancel name runs the stores' cancel program. -/
def cancelProgramOf : EffName → NCode
  | .withWaiter (.cancelAwait cell) waiter token =>
    Prim.sync (EffThunk.op (SyncOp.deferredAwaitCleanup cell waiter token))
  | .withWaiter (.store base) waiter token => embed (cancelProgram (Name.withWaiter base waiter token))
  | .store name => embed (cancelProgram name)
  | _ => Prim.success Val.unit

/-- The value of a `sync` thunk that touches no store: the term at its point. -/
def syncValueAt (root : NativeEff) : EffThunk → Val
  | .pure p =>
    match Node.at_ (Node.eff root) p.path with
    | some (Node.eff (.sync t)) => (evalTerm p.env t).getD Val.unit
    | _ => Val.unit
  | _ => Val.unit

/-- The heads whose suspension body `suspendBodyAt` decides itself instead of compiling the
node at its point: a source `suspend`, the value-decided `select`, the two iterators `gen` and
`iterate`, `provideLayer`'s scope allocation, and an invocation's hop into its definition's
body. The match below is the definition; this
Boolean names the set it decides, and `Agreement.suspendBodyAt_of_at` is the law of the
complement (every other head's body is `compileEff` at the point), which stops building the
moment the match gains an arm this list lacks. -/
def Eff.suspendDecided : NativeEff → Bool
  | .suspend _ | .select _ _ _ _ | .gen _
  | .iterate _ _ _ _ _ _ | .provideLayer _ _ _ | .perform (.call _) _ | .perform (.param _) _
  | .invoke _ _ _ => true
  | _ => false

/-- **The path of definition `k`'s body** in a program's root block (decisions row 328): the
bodies are the block's child `0`, and in their spine the head is child `0` and the rest child
`1`. `none` when the program has no block or no definition `k`. -/
def defBodyPath (root : NativeEff) (k : Nat) : Option (List Nat) :=
  match root with
  | .defs _ bodies _ _ =>
    if k < bodies.toList.length then some (0 :: List.replicate k 1 ++ [0]) else none
  | _ => none

/-- **The sites of an invocation's programs** (decisions row 340): the spine at `path`, under
the caller's environment `env`. Program `j` stands at child `0` of the spine's `j`-th node. -/
def argSitesAt (path : List Nat) (env : List Val) : Effs NativeOp → List ArgSite
  | .nil => []
  | .cons _ rest => { path := path ++ [0], env } :: argSitesAt (path ++ [1]) env rest

/-- What a `suspend` thunk returns: a body compiled at its point, a branch decided by its
point's environment, the iterator of a generator (`Effect.gen`'s `fromIteratorUnsafe`,
`internal/effect.ts:1175-1196`), or the loop frame of an `iterate` with its initial cursor
read now (the printed `let aN = initial` inside the suspension, `print`'s `.iterate` arm in
`src/Effect4/Codegen/Print.lean`). -/
def suspendBodyAt (root : NativeEff) : EffThunk → NCode
  | .body p =>
    match p.fuel with
    | 0 => frontier p
    | _ + 1 =>
      match Node.at_ (Node.eff root) p.path with
      | some (Node.eff (.suspend _)) => resolve root (p.child 0)
      -- `select`: the scrutinee evaluated once here, the decision choosing the arm and the
      -- value it binds; the wrong shape is `badShape`, which `decide_typed` rules out on an
      -- admitted program
      | some (Node.eff (.select s d _ _)) =>
        match (evalTerm p.env s).bind d.decide with
        | some (first, bound) => resolve root (p.childBind (cond first 0 1) bound)
        | none => badShape
      | some (Node.eff (.gen _)) => Prim.iterator (EffName.gen p [] false) Val.unit
      | some (Node.eff (.iterate _ initial _ _ _ _)) =>
        match evalTerm p.env initial with
        | some cursor => Prim.whileLoop (EffName.loop p) cursor
        | none => badShape
      -- `scopedWith` (`internal/effect.ts:3966-3967`): the scope made, the rest named
      | some (Node.eff (.provideLayer _ _ _)) =>
        Prim.onSuccess
          (Prim.sync (EffThunk.op (SyncOp.scopeMake FinalizerStrategy.sequential)))
          (EffName.provideLayerWith p)
      -- an invocation (decisions row 328): the request evaluated once here, then the body of the
      -- definition at its point of the root, with the request as its one variable, one fuel down,
      -- on the invoking fiber, under the call this invocation starts (row 341, step 3)
      | some (Node.eff (.perform (.call k) request)) =>
        match evalTerm p.env request, defBodyPath root k with
        -- the environment is built from the point's own (`take 0`, then the request's value), as
        -- `Point.layerBuild` builds an empty one: the engine keeps it in its environment carrier
        | some v, some path =>
          resolve root { p.redirect path with env := p.env.take 0 ++ [v], params := [] :: p.params, call := p.path :: p.call }
        | _, _ => badShape
      -- an invocation with programs (decisions row 340): as an invocation, with the sites of the
      -- call's programs, under this point's environment, pushed on the stack of parameters
      | some (Node.eff (.invoke k request args)) =>
        match evalTerm p.env request, defBodyPath root k with
        | some v, some path =>
          resolve root
            { p.redirect path with
              env := p.env.take 0 ++ [v]
              params := argSitesAt (p.path ++ [0]) p.env args :: p.params
              call := p.path :: p.call }
        | _, _ => badShape
      -- a parameter's run (decisions row 340): the site of the program that the innermost call
      -- passed, its environment extended by the request's value, at the stack below that call
      -- and under the caller's call
      | some (Node.eff (.perform (.param i) request)) =>
        match evalTerm p.env request, p.params with
        | some v, top :: rest =>
          match top[i]? with
          | some site =>
            resolve root
              { p.redirect site.path with env := site.env ++ [v], params := rest, call := p.call.tail }
          | none => badShape
        | _, _ => badShape
      | some (Node.eff e) => compileEff e p
      | _ => badShape
  -- `getOrElseMemoize` (`Layer.ts:451`): the lookup, then `memoize` on its answer
  | .memoLookup q m scope =>
    Prim.onSuccess (Prim.sync (EffThunk.op (SyncOp.memoGet q.layerKey m))) (EffName.memoize q m scope)
  | .store (Thunk.body program) => embed (progOf program)
  -- a capture's release (`FinName.foreign`, V1): `provideContext(release(a, exit), context)`
  -- (`internal/effect.ts:3983`) — read the current context, then `releaseUnder`
  | .store (Thunk.foreign capture exit) =>
    Prim.onSuccess (Prim.withFiber EffThunk.getCtx)
      (EffName.releaseUnder (Point.ofCapture capture) capture.ctx exit)
  | _ => Prim.failure (Cause.die Defect.notImplemented)

/-- The loop at a point (`iterate`): its test, step and body. -/
def loopAt (root : NativeEff) (p : Point) : Option (Term × Term × NativeEff) :=
  match Node.at_ (Node.eff root) p.path with
  | some (Node.eff (.iterate _ _ test step _ body)) => some (test, step, body)
  | _ => none

/-- The result term of the loop at a point. -/
def loopResultAt (root : NativeEff) (p : Point) : Option Term :=
  match Node.at_ (Node.eff root) p.path with
  | some (Node.eff (.iterate _ _ _ _ result _)) => some result
  | _ => none

/-- What the loop at a point answers at the cursor that failed its test: its `result` over
that cursor, the wrong shape when it does not evaluate (the raw-program rule, with no silent
fallback). No loop at the point is the wrong shape too, as it is for `loopNextAt`. -/
def loopFinishAt (root : NativeEff) (p : Point) (cursor : Val) : NCode :=
  match loopResultAt root p with
  | some result =>
    match evalTerm (p.env ++ [cursor]) result with
    | some answer => Prim.success answer
    | none => badShape
  | none => badShape

/-- The loop at a point from a cursor: the test chooses the body at `childWith 0 cursor` or
the loop's end (`loopFinishAt`); a test that is not a Boolean, or no loop at the point,
is the wrong shape. The one place the raw-program rule of a loop's test lives. -/
def loopNextAt (root : NativeEff) (p : Point) (cursor : Val) : LoopNext Val NCode :=
  match loopAt root p with
  | some (test, _, _) =>
    match evalTerm (p.env ++ [cursor]) test with
    | some (Val.bool true) => .continue cursor (resolve root (p.childWith 0 cursor))
    | some (Val.bool false) => .finish (loopFinishAt root p cursor)
    | _ => .finish badShape
  | none => .finish badShape

/-- The loop at a point resumed with the previous cursor and the body's answer: the step,
then `loopNextAt` at the stepped cursor; a step that does not evaluate is the wrong shape. -/
def loopResumeAt (root : NativeEff) (p : Point) (cursor answer : Val) : LoopNext Val NCode :=
  match loopAt root p with
  | some (_, step, _) =>
    match evalTerm (p.env ++ [cursor, answer]) step with
    | some next => loopNextAt root p next
    | none => .finish badShape
  | none => .finish badShape

/-- An external registration must name an external asynchronous row. Return the same
canonical type-column view used by the native signature; the raw table is not rewritten. -/
def externalRow (table : RowTable) (i : Nat) : Option Row := do
  let row ← table[i]?
  guard (row.registration = .external ∧ row.kind = .async)
  some row.normalizeTypes

/-- A host gives the next scalar allocation index for an external handle. The
machine writes the target spelling and constructs the handle. Other values are members of the
column under the declaration table (`Val.memberIn`) and carry no handles; a host-supplied handle
is never an allocation request. A declared name's column is `app n []`, never a handle
(decisions row 406 (1)). -/
def externalValue (decls : TyDecls) (ty : Ty) (allocated : List String) (value : Val) :
    Option (List String × Val) :=
  match ty, value with
  | .handle target, .nat index =>
    if externalHandleTarget target && index == allocated.length then
      some (allocated ++ [target], Value.external index)
    else none
  | _, _ =>
    if Val.memberIn decls value ty allocated &&
        (Store.Val.handles value).isEmpty then
      some (allocated, value)
    else none

/-- Prepare the actual answer code, allocating only at a matching external row.
The unchecked runner retains its raw completion behavior when a reply is refused;
the checked API reports that refusal before executing this hook, under the application's named
types. The machine reads no declaration table (`externalValue []`): at a column that is no host
handle it keeps the reply as the session admitted it. -/
def prepareExternalAnswer (table : RowTable) (current : Option NCode)
    (answer : Completion Val Err Defect FiberId Ann) (state : Stores) : Stores × NCode :=
  let fallback := (state, embed (completionPrim answer))
  if table.isEmpty then fallback else
  match current, answer with
  | some (.async (.external (.external i) _ _) _ _), .ofExit (.success value) =>
    match externalRow table i with
    | none => fallback
    | some row =>
      match externalValue [] row.answer state.externals.allocated value with
      | none => fallback
      | some (allocated, value) =>
        ({ state with externals := { state.externals with allocated } }, .success value)
  | _, _ => fallback

/-- A row's own columns admit a typed, handle-free completion with no reserved defect (decisions
row 191), at the allocations given. The row protocol and a host's guard read it. A delayed cell
read is refused here, as the decision check refuses it (`Refusal.delayedRead`). -/
def externalAdmits (app : SigApp) (i : Nat) (answer : Completion Val Err Defect FiberId Ann)
    (allocated : List String := []) : Bool :=
  match externalRow app.rows i, answer with
  | some row, .ofExit (.success v) =>
    (externalValue app.types row.answer allocated v).isSome && (Store.Val.handles v).isEmpty
  | some row, .ofExit (.failure cause) =>
    !cause.reasons.any reservedDie && cause.reasons.all (errAdmits app.types row.error)
  | _, _ => false

/-- The interp of a root program: names mean the subterms they address. -/
def interpOf (root : NativeEff) (table : RowTable := []) :
    RunInterp EffName EffThunk Val Err Defect FiberId Ann Ctx Stores where
  contA := contAOf root
  contE := contEOf root
  syncValue := syncValueAt root
  suspendBody := suspendBodyAt root
  finalizerExit := fun
    | .store (Name.finalizerName fin), exit => finExit fin exit
    | _, _ => Exit.void
  reifyExit := reifyExitVal
  iterNext := fun name value =>
    match name with
    | .gen p pc bind => runStmts root p p.fuel pc (if bind then p.env ++ [value] else p.env) []
    -- the stores' generators (a scope's close walk, §20), their steps embedded
    | .store n => ((stores.iterNext n value).1, embedStep (stores.iterNext n value).2)
    | _ => ([], IterStep.done value)
  loopEnter := fun name cursor =>
    match name with
    | .loop p => loopNextAt root p cursor
    | _ => .finish (Prim.success Val.unit)
  loopResume := fun name cursor answer =>
    match name with
    | .loop p => loopResumeAt root p cursor answer
    | _ => .finish (Prim.success Val.unit)
  notImplemented := Defect.notImplemented
  cancelThenFail := fun name cause => Prim.onSuccess (cancelProgramOf name) (EffName.reFail cause)
  parkOf := fun
    | Prim.suspend (EffThunk.park kind) => some (Except.ok kind)
    | Prim.suspend (EffThunk.store (Thunk.park kind)) => some (Except.ok kind)
    | _ => none
  parkCode := fun kind => Prim.suspend (EffThunk.park kind)
  -- the interrupt programs are the stores' named actions, embedded (source-repairs §19, D6b)
  interruptCode := fun target => embed (Prim.withFiber (Thunk.act (ActionName.interrupt target)))
  interruptAsCode := fun target who =>
    embed (Prim.withFiber (Thunk.act (ActionName.interruptAs target who)))
  interruptAllCode := fun targets =>
    embed (Prim.withFiber (Thunk.act (ActionName.interruptAll targets none)))
  withFiberOf := fun
    | EffThunk.act p => actionAt root p
    | EffThunk.forkInAt p scope => forkScopedAt root p scope
    | EffThunk.getCtx => some WithFiberAction.getContext
    | EffThunk.captureMask => some WithFiberAction.getInterruptible
    | EffThunk.provideMasked update body flag =>
      some (WithFiberAction.setInterruptible
        (Prim.onSuccess (Prim.withFiber EffThunk.getCtx)
          (EffName.updateThen update body flag)) false)
    | EffThunk.restoreRegion body flag =>
      some (WithFiberAction.setInterruptible (regionCode root body) flag)
    | EffThunk.setCtx context => some (WithFiberAction.setContext context)
    | EffThunk.closeScope scope exit => some (WithFiberAction.closeScope scope exit)
    | EffThunk.store (Thunk.act action) => some (embedAction (actionOf action))
    -- `uninterruptibleMask(restore => flatMap(scope, scope => tap(acquire, …)))` (`:3977-3986`):
    -- the `Scope` service read is the stores' own action, embedded
    | EffThunk.acquireMasked p ctx =>
      some (WithFiberAction.setInterruptible
        (Prim.onSuccess (Prim.withFiber (EffThunk.store (Thunk.act ActionName.ambientScope)))
          (EffName.acquireIn p ctx)) false)
    -- the release at its point under the context-restoring finalizer (`:2180-2199`)
    | EffThunk.releaseMasked p previous =>
      some (WithFiberAction.setInterruptible
        (Prim.onExit (resolve root p) (EffName.restoreCtx previous) false) false)
    -- `mergeAllEffect`'s siblings (`Layer.ts:1597`): `forEach`'s concurrency forks each build
    -- as an immediate daemon under the parent's mask (`forkUnsafe(parent, eff, true, true,
    -- "inherit")`, `internal/effect.ts:4851`), then the await
    | EffThunk.forkLayer q m scope =>
      some (WithFiberAction.fork (resolveLayer root q m scope)
        ⟨true, true, Supervision.MaskMode.inherit⟩ q.path)
    | EffThunk.awaitAllFailFast targets => some (WithFiberAction.awaitAllFailFast targets)
    | _ => none
  syncState := fun
    | EffThunk.op operation, state => syncOpStep operation state
    | EffThunk.store (Thunk.op operation), state => syncOpStep operation state
    | _, _ => none
  registerAsync := fun name fiber token state =>
    match name with
    | .registerAwait cell =>
      let (deferreds, immediate) := state.deferreds.register cell fiber token
      ({ state with deferreds := deferreds }, immediate.map (fun c => embed (completionPrim c)))
    | .store (Name.registerAwait cell) =>
      let (deferreds, immediate) := state.deferreds.register cell fiber token
      ({ state with deferreds := deferreds }, immediate.map (fun c => embed (completionPrim c)))
    | .store (Name.registerSleep millis) =>
      ({ state with timers := state.timers.sleep fiber token millis }, none)
    -- a host call registers and answers nothing: its answer is a decision (DI-23)
    | _ => (state, none)
  dueResumes := fun state =>
    let (due, deferreds) := state.deferreds.drainDue
    (due.map (Owed.mapCode (fun c => embed (completionPrim c))), { state with deferreds := deferreds })
  wakeList := Stores.wakeList
  clockStep := fun millis state =>
    let (owed, timers) := state.timers.clockStep millis (Completion.ofExit (Exit.success Val.unit) : Completion Val Err Defect FiberId Ann)
    (owed.map (Owed.mapCode (fun c => embed (completionPrim c))), { state with timers := timers })
  answerCode := fun answer => embed (completionPrim answer)
  prepareAnswer := prepareExternalAnswer table
  cancelName := fun base fiber token => EffName.withWaiter base fiber token
  -- the parks' cleanups and the settled race's program are the stores' own, embedded
  parkCancelName := EffName.store Name.cancelPark
  raceCancelName := fun race => EffName.store (Name.cancelRace race)
  raceSettle := fun race cleanupNeeded exit => embed (raceSettleProgram race cleanupNeeded exit)
  abortName := EffName.abort
  finalizerProgram := fun name exit =>
    match name with
    | .fin p => some (resolve root (p.childWith 1 (reifyExitVal exit)))
    | .scopeClose scope => some (Prim.withFiber (EffThunk.closeScope scope exit))
    | .restoreCtx previous => some (Prim.withFiber (EffThunk.setCtx previous))
    | .store (Name.finalizerName fin) => some (embed (finProgram fin exit))
    | _ => none
  restoreName := EffName.restore
  mergeName := EffName.merge
  scopeStatus := fun scope state => state.scopes.status scope
  -- the registration identity is the store's, allocated at the executed registration
  -- (`const key = {}`, `internal/effect.ts:5366`, `:5457`); `E4-CHECK-CE-016`
  scopeLinkFiber := fun mode scope fiber state =>
    match state.scopes.entryAt scope with
    | none => none
    | some _ =>
      let skipSelf :=
        match mode with
        | Supervision.ScopeMode.forkIn => true
        | Supervision.ScopeMode.fiberRunIn => false
      some ({ state with
        scopes := (state.scopes.addFinalizer scope state.nextName
          (FinName.interruptFiber fiber skipSelf)).1,
        nextName := state.nextName + 1 }, state.nextName)
  dropFinalizer := fun scope key state =>
    match state.scopes.entryAt scope with
    | none => none
    | some _ => some { state with scopes := state.scopes.removeFinalizer scope key }
  closeScope := fun scope exit closerInterruptible _closer state =>
    (storesCloseScope scope exit closerInterruptible state).map fun r => (r.1, r.2.map embed)
  ambientScope := Ctx.ambientScope
  budgetOf := fun ctx => (ctx.maxOpsBeforeYield, ctx.preventYield)
  emptyContext := emptyCtx
  contextValue := Val.context
  exitValue := fun exit mode =>
    match mode with
    | Supervision.ObserverMode.awaitValue => Prim.success (reifyExitVal exit)
    | Supervision.ObserverMode.joinEffect => Prim.ofExit exit
  fiberValue := Val.fiber
  fiberIdValue := fun fiber => Val.nat fiber.value
  restoreValue := Val.savedMask
  fibersValue := Val.fibers
  exitsValue := exitsVal
  voidValue := Val.unit
  scopeValue := Val.scopeHandle
  closeDoneName := EffName.store Name.closeParDone
  encodeFiber := id
  stackAnnotations := stackAnnotationsOf
  asyncFiberError := Defect.asyncFiber
  -- `forkScoped` with no ambient scope: the scope's key is the one missing
  missingScope := Defect.missingService Env.scopeKey

/-- Native source callbacks construct their code from the exits visible when
invoked (`internal/effect.ts:767-777,814-822`). Eager action bodies and the scoped
administrative callbacks keep the view captured in their point. -/
def interpAt (root : NativeEff) (completed : List (FiberId × ExitV)) (table : RowTable := []) :
    RunInterp EffName EffThunk Val Err Defect FiberId Ann Ctx Stores :=
  { interpOf root table with
    contA := fun name value => contAOf root (match name with
      | .cont p => .cont { p with completed }
      | .onValue p => .onValue { p with completed }
      -- the release is constructed with the view at its own invocation, as `.fin p` below
      | .releaseBody p exit previous => .releaseBody { p with completed } exit previous
      | name => name) value
    contE := fun name cause => contEOf root (match name with
      | .caught p => .caught { p with completed }
      | .caughtError p => .caughtError { p with completed }
      | .onCause p => .onCause { p with completed }
      | name => name) cause
    suspendBody := fun thunk => suspendBodyAt root (match thunk with
      | .body p => .body { p with completed }
      | thunk => thunk)
    iterNext := fun name value => match name with
      | .gen p pc bind => runStmts root { p with completed } p.fuel pc
          (if bind then p.env ++ [value] else p.env) []
      | .store n => ((stores.iterNext n value).1, embedStep (stores.iterNext n value).2)
      | _ => ([], .done value)
    loopEnter := fun name cursor => match name with
      | .loop p => loopNextAt root { p with completed } cursor
      | _ => .finish (Prim.success Val.unit)
    loopResume := fun name cursor answer => match name with
      | .loop p => loopResumeAt root { p with completed } cursor answer
      | _ => .finish (Prim.success Val.unit)
    finalizerProgram := fun name exit => match name with
      | .fin p => some (resolve root ({ p with completed }.childWith 1 (reifyExitVal exit)))
      | _ => (interpOf root).finalizerProgram name exit }

/-- Atomic scoped entry (`internal/effect.ts:3938-3948`). Its body was already
constructed, so its point retains the captured completed-exit view. -/
def enterScoped (root : NativeEff) (p : Point)
    (m : RunMachine EffName EffThunk Val Err Defect FiberId Ann Ctx Stores)
    (f : RunFiber EffName EffThunk Val Err Defect FiberId Ann Ctx) (yielding : Bool) :
    Iter EffName EffThunk Val Err Defect FiberId Ann Ctx Stores :=
  let scope := m.state.nextName
  let state := { m.state with
    scopes := m.state.scopes.make scope .sequential, nextName := scope + 1 }
  let context := f.context.withScope scope
  let current := Prim.onExit (resolve root (p.child 0)) (.scopedExit f.context scope) false
  let f := { f with
    context := context
    maxOpsBeforeYield := context.maxOpsBeforeYield
    preventYield := context.preventYield
    frame := { f.frame with current } }
  ⟨{ m with state }, f, yielding, .continue_, [], []⟩

/-- The scoped callback runs after the real pop, including any passed mask
frames, and restores context before constructing unsafe close's optional effect
(`internal/effect.ts:3944-3947`). Ordinary exits reuse the primitive evaluator. -/
def exitScoped (root : NativeEff)
    (m : RunMachine EffName EffThunk Val Err Defect FiberId Ann Ctx Stores)
    (f : RunFiber EffName EffThunk Val Err Defect FiberId Ann Ctx) (yielding : Bool)
    (exit : ExitV) : Iter EffName EffThunk Val Err Defect FiberId Ann Ctx Stores :=
  let interp := interpAt root m.completedExits
  let pop := f.frame.getCont
    (match exit with | .success _ => .contA | .failure _ => .contE)
    (match exit with | .success _ => false | .failure _ => true)
    (match exit with | .success _ => none | .failure cause => some cause)
  let exit := pop.deliveredExit exit
  match pop.answer with
  | .frame (.onExit _ (.scopedExit previous scope) _) =>
    let f := { f with
      frame := { pop.fiber with current := Prim.ofExit exit }
      context := previous
      maxOpsBeforeYield := previous.maxOpsBeforeYield
      preventYield := previous.preventYield }
    let m := m.emit (pop.events.map (RunEvent.frame f.id))
    match storesCloseScopeUnsafe scope exit f.frame.interruptible m.state with
    | none => ⟨m, f, yielding, .stuck (.unknownScope scope), [], []⟩
    | some (state, program) =>
      let m := { m with state }
      let m := match program with
        | none => m
        | some _ => m.emit [RunEvent.finalizerProgram f.id (.scopedExit previous scope) exit]
      let current := match program with
        | none => Prim.ofExit exit
        | some code => finalizerCode interp exit (embed code)
      ⟨m, { f with frame := { f.frame with current } }, yielding, .continue_, [], []⟩
  | _ => evaluatePrim interp m f yielding

/-- Native source actions use the shared loop's stateful evaluator seam. Only
scoped entry and its exit callback need state in addition to the source hooks. -/
def evaluateNative (root : NativeEff)
    (m : RunMachine EffName EffThunk Val Err Defect FiberId Ann Ctx Stores)
    (f : RunFiber EffName EffThunk Val Err Defect FiberId Ann Ctx) (yielding : Bool)
    (table : RowTable := []) :
    Iter EffName EffThunk Val Err Defect FiberId Ann Ctx Stores :=
  match f.frame.current with
  | .withFiber (.act p) =>
    match Node.at_ (.eff root) p.path with
    | some (.eff (.scoped _)) => enterScoped root p m f yielding
    | _ => evaluatePrim (interpAt root m.completedExits table) m f yielding
  | .success v => exitScoped root m f yielding (.success v)
  | .failure c => exitScoped root m f yielding (.failure c)
  | _ => evaluatePrim (interpAt root m.completedExits table) m f yielding

/-- Native callbacks use the construction view and scoped protocol of this
evaluation. The command loop retains `interpOf` for bookkeeping and stores. -/
@[reducible] def evaluatorFor (root : NativeEff) (table : RowTable := []) :
    FiberEvaluator EffName EffThunk Val Err Defect FiberId Ann Ctx Stores NCode
      (FrameFiber EffName EffThunk Val Err Defect FiberId Ann)
      (FrameEvent EffName EffThunk Val Err Defect FiberId Ann) where
  evaluate := fun _ m f yielding => evaluateNative root m f yielding table

/-- The root point of a program: the empty path, no values, the fuel and the tape. -/
def rootPoint (fuel : Nat) (tape : List Bool := []) : Point :=
  { path := [], env := [], fuel, tape }

/-- The compiled root. -/
def compile (root : NativeEff) (fuel : Nat) (tape : List Bool := []) : NCode :=
  compileEff root (rootPoint fuel tape)

/-! ## Separation-4 gates: names and thunks stay data -/

example : DecidableEq EffName := inferInstance
example : DecidableEq EffThunk := inferInstance
example : DecidableEq NCode := inferInstance

end Effect4.Program
