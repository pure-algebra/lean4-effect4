import Effect4.Program.Typing

/-!
# Conform.Effect4.Typing.HasTy — the declarative type system of `Eff`

`src/Effect4/Program/Typing.lean` types a program by *running* an algorithm: six mutually
recursive `Option`-valued functions that thread an environment and refuse by answering `none`.
This file states the same type system the other way round — as a family of mutual inductive
judgments, one relation per checker, one rule per arm, written to be **read**:

| judgment | reads | mirrors |
| --- | --- | --- |
| `HasTy sig env e t` | in `Σ`, under `Γ`, the program `e` has the effect type `t` | `effTy` |
| `StmtsHasTy sig env inLoop b g` | a generator body's statements leave the generator state `g` | `stmtsTy` |
| `EffsHasTy sig env qs es t` | a spine's programs at their slots agree on `t` | `checkEffs` |
| `ActionHasTy sig env a t` | a fiber action has the effect type `t` | `actionTy` |
| `LayerHasTy sig l s` | the (closed) layer term `l` has the layer signature `s` | `layerTy` |
| `LayersHasTy sig ls s` | a `mergeAll` spine merges to `s` | `layersTy` |

Each rule's premises are exactly the arm's own: the *leaf* equations of the arm
(`termTy`, `causeTy`, `fiberTy`, `litVal`, `Signature.dom/rowOf/serviceTy`, `EffTy.joinAnswer`,
`GenTy.merge`) stay as equations, and the arm's *recursive* calls become judgments. Where the
arm branches — a `match` on the observer mode, a `Bool` case, a guard — the rule carries the
branch explicitly rather than hiding it in a side condition, so what the checker does is visible
without reading the checker. There is no `Option` plumbing, no `do`, no `wp`, and no `match` in
any rule.

**What the rules make visible** (the register rows these judgments were asked to expose):

* `acquireRelease` — the release's error column `r.error` does not appear in the conclusion:
  a finalizer's failures are not in `E` (DI-63, types seat §3.5). The rule shows this by having
  `r` occur only in `requires`.
* `scoped` — the `Scope` requirement the body
  carries is discharged using `bodyRequires`, matching the current checker.
* `layerTy` has no rule for `LayerTerm.ref` and `layersTy` none for the empty spine: those are
  the two structural refusals, and their absence from the system is the statement.
* `stmtsTy` has one `ret` rule and its tail is `.nil`: a statement after a `return` has no rule.
* `breakLoop` is stated only at `inLoop = true`.

Soundness (`effTy sig env e = some t → HasTy sig env e t`) and completeness (the converse)
are in `Conform.Effect4.Typing.Sound`; the per-arm inversions the soundness proof consumes are
generated in `Conform.Effect4.Typing.Inversion`.

Citations are the ones the syntax and the checker already carry: `Effect4.Program.arms`
(`src/Effect4/Program/Eff.lean:539-568`) for the `Eff` constructors, the `LayerTerm` and
`WithFiberAction` constructor docstrings (`Eff.lean:364-393`, `Machine/Fibers.lean:288-348`) for
the layer and action arms; the file is `vendor/effect-4.0.0-rc.112/src/internal/effect.ts`
unless another is named.
-/

namespace Conform.Effect4.Typing

open Std (Format)
open _root_.Effect4
open _root_.Effect4.Program
open _root_.Effect4.Machine.Env (Requirement)

variable {Op : Type}

mutual

/-- `Σ; Γ ⊢ e : ⟨A, E, R⟩` — the effect type of a program: its answer, its error union, and the
requirement row it performs against. One rule per arm of `effTy` (`Typing.lean:178-281`). -/
inductive HasTy (sig : Signature Op) : TyEnv → Eff Op → EffTy → Prop
  /-- `Effect.succeed` (`:1275`): the value's type, no error, no requirement. -/
  | succeed {env : TyEnv} {value : Term} {ty : Ty} :
      termTy sig env value = some ty →
      HasTy sig env (.succeed value) (EffTy.pure ty)
  /-- `Effect.fail` (`:1322`): the error's type in `E`; the answer is `never`. -/
  | fail {env : TyEnv} {error : Term} {ty : Ty} :
      termTy sig env error = some ty →
      admittedErrTy ty = true →
      HasTy sig env (.fail error) ⟨.never, ty, Requirement.empty⟩
  /-- `Effect.failCause` (`:1330`): the cause's `fail` reasons are `E`; a defect and an
  interrupt contribute nothing (`causeTy`, `Typing.lean:83-93`). -/
  | failCause {env : TyEnv} {cause : CauseTerm} {ty : Ty} :
      causeTy sig env cause = some ty →
      HasTy sig env (.failCause cause) ⟨.never, ty, Requirement.empty⟩
  /-- `Effect.sync` (`:929`): the thunk's type, no error — a `sync` that throws is a defect. -/
  | sync {env : TyEnv} {thunk : Term} {ty : Ty} :
      termTy sig env thunk = some ty →
      HasTy sig env (.sync thunk) (EffTy.pure ty)
  /-- `Effect.suspend` (`:1093`): the body's type, unchanged. -/
  | suspend {env : TyEnv} {body : Eff Op} {t : EffTy} :
      HasTy sig env body t →
      HasTy sig env (.suspend body) t
  /-- `yield* op(x)`, the row's kind deciding the primitive
  (`git:62c04d9:src/Effect4/StdLib/Links.lean`). Two premises, both explicit: the operation is
  in the signature's domain (DI-54 — an index outside the supplied table is refused here, not
  typed through the placeholder row whose `request := .never` admits any `never` term), and the
  request term's type matches the row's request template (`rowTy`, decisions row 42: the
  bindings the request fixes, under which it is a subtype of the instantiated request — DI-15,
  subsumption at the row request: TypeScript assignability at the call site; both sides
  canonical). The answer and error columns are the row's own, instantiated at the bindings,
  extended by the operation's binder term where it carries one (`Signature.termUse`: the term
  typed at `env ++ [A]`, the state plan's T3b). -/
  | perform {env : TyEnv} {op : Op} {request : Term} {requestTy : Ty} {t : EffTy} :
      sig.dom op = true →
      termTy sig env request = some requestTy →
      rowTy (sig.rowOf op) requestTy (sig.termUse env op) = some t →
      HasTy sig env (.perform op request) t
  /-- `Effect.flatMap` (`:1590`): the continuation is typed under the environment extended by
  the first program's answer; the errors join and the rows union. -/
  | bind {env : TyEnv} {first rest : Eff Op} {f r : EffTy} :
      HasTy sig env first f →
      HasTy sig (env ++ [f.answer]) rest r →
      HasTy sig env (.bind first rest)
        ⟨r.answer, f.error.join r.error, f.requires.union r.requires⟩
  /-- `Effect.gen(function* () { … })` (`:1184`): the body is typed as a statement sequence
  outside a loop; a body that never returns answers `void`, and one whose end is reachable answers
  its returns' type joined with `void` (`GenTy.genAnswer`). -/
  | gen {env : TyEnv} {body : Stmts Op} {g : GenTy} :
      StmtsHasTy sig env false body g →
      HasTy sig env (.gen body) ⟨g.genAnswer, g.error, g.requires⟩
  /-- `Effect.catchCause` (`:2417`): the handler sees `Cause<E>` of the body; the two answers
  join as the least upper bound (`EffTy.joinAnswer`, S4c), and the conclusion's error column
  is the **handler's** alone — the body's failures have been caught. -/
  | catchCause {env : TyEnv} {body handler : Eff Op} {b h : EffTy} {answer : Ty} :
      HasTy sig env body b →
      HasTy sig (env ++ [.causeOf b.error]) handler h →
      EffTy.joinAnswer b.answer h.answer = some answer →
      HasTy sig env (.catchCause body handler)
        ⟨answer, h.error, b.requires.union h.requires⟩
  /-- DI-09's first-failure binder with DI-17's all-reason bound. `catchIfError`
  removes the body's errors only for literal true or an empty tag residual. Mixed columns
  remain joined, since a miss re-raises every reason. The answer is the joined bound. -/
  | catchIf {env : TyEnv} {test : Term} {body handler : Eff Op} {b h : EffTy} {answer : Ty}
      {testTy : Ty} :
      HasTy sig env body b →
      termTy sig (env ++ [b.error]) test = some testTy →
      Ty.sub testTy.normalize .bool = true →
      HasTy sig (env ++ [b.error]) handler h →
      EffTy.joinAnswer b.answer h.answer = some answer →
      HasTy sig env (.catchIf test body handler)
        ⟨answer, catchIfError test env.length b.error h.error, b.requires.union h.requires⟩
  /-- A value-decided fork: the arms are typed at the environments `Decision.armsIn` gives under
  the signature's declaration table,
  their answers join as the least upper bound (S4c: `succeed 1` beside `succeed true` is
  `nat | bool`), and **both** arms' errors and requirements are in the conclusion. Under
  `.bool` this is `if` in a generator body (`E4-FLOW-CE-029`). (The row that is not this one,
  child 0's requirements alone, which rc.112's printed `Effect.suspend` head infers, is the
  red control `Test/Program/SelectRulesRed.lean`.) -/
  | select {env : TyEnv} {s : Term} {d : Decision} {a0 a1 : Eff Op} {t : Ty}
      {e0 e1 : List Ty} {t0 t1 : EffTy} {answer : Ty} :
      termTy sig env s = some t →
      d.armsIn sig.types t = some (e0, e1) →
      HasTy sig (env ++ e0) a0 t0 →
      HasTy sig (env ++ e1) a1 t1 →
      EffTy.joinAnswer t0.answer t1.answer = some answer →
      HasTy sig env (.select s d a0 a1)
        ⟨answer, t0.error.join t1.error, t0.requires.union t1.requires⟩
  /-- `Effect.matchCauseEffect` (`:2645`): the success branch sees the answer, the failure
  branch the cause; both branches' answers join as the least upper bound and both branches'
  errors survive. -/
  | matchCause {env : TyEnv} {body onValue onCause : Eff Op} {b v c : EffTy} {answer : Ty} :
      HasTy sig env body b →
      HasTy sig (env ++ [b.answer]) onValue v →
      HasTy sig (env ++ [.causeOf b.error]) onCause c →
      EffTy.joinAnswer v.answer c.answer = some answer →
      HasTy sig env (.matchCause body onValue onCause)
        ⟨answer, v.error.join c.error, (b.requires.union v.requires).union c.requires⟩
  /-- `Effect.onExit` (`:4006`): the finalizer sees `Exit<A, E>` and its answer is discarded,
  but its errors do join — unlike `acquireRelease` below. -/
  | onExit {env : TyEnv} {body finalizer : Eff Op} {b f : EffTy} :
      HasTy sig env body b →
      HasTy sig (env ++ [.exitOf b.answer b.error]) finalizer f →
      HasTy sig env (.onExit body finalizer)
        ⟨b.answer, b.error.join f.error, b.requires.union f.requires⟩
  /-- `Effect.exit` (`:2320`): the failure is reified into the answer, so `E` becomes `never`. -/
  | exit {env : TyEnv} {body : Eff Op} {b : EffTy} :
      HasTy sig env body b →
      HasTy sig env (.exit body) ⟨.exitOf b.answer b.error, .never, b.requires⟩
  /-- `Effect.uninterruptible` (`:4302-4310`): a mask changes no column of the type. -/
  | uninterruptible {env : TyEnv} {body : Eff Op} {t : EffTy} :
      HasTy sig env body t →
      HasTy sig env (.uninterruptible body) t
  /-- `Effect.interruptible` (`:4331-4352`): likewise. -/
  | interruptible {env : TyEnv} {body : Eff Op} {t : EffTy} :
      HasTy sig env body t →
      HasTy sig env (.interruptible body) t
  /-- `iterate`: the cursor has its annotation's type, or `initial`'s when there is none
  (DI-91), in the test, the body, the step and the result; `initial` and `step` are under it by
  subsumption, which is what carries the cursor's membership across rounds (`hasTy_sub`). The
  answer is the result's type. -/
  | iterate {env : TyEnv} {cursorTy : Option Ty} {initial test step result : Term}
      {body : Eff Op} {c0 c1 d : Ty} {b : EffTy} {testTy : Ty} :
      termTy sig env initial = some c0 →
      termTy sig (env ++ [cursorTy.getD c0]) test = some testTy →
      Ty.sub testTy.normalize .bool = true →
      HasTy sig (env ++ [cursorTy.getD c0]) body b →
      termTy sig (env ++ [cursorTy.getD c0, b.answer]) step = some c1 →
      termTy sig (env ++ [cursorTy.getD c0]) result = some d →
      Ty.sub c0.normalize (cursorTy.getD c0).normalize = true →
      Ty.sub c1.normalize (cursorTy.getD c0).normalize = true →
      HasTy sig env (.iterate cursorTy initial test step result body) ⟨d, b.error, b.requires⟩
  /-- `Effect.yieldNowWith` (`:982-990`): pure `void`, whatever the priority. -/
  | yieldNow {env : TyEnv} (priority : Nat) :
      HasTy sig env (.yieldNow priority) (EffTy.pure .unit)
  /-- `Fiber.join` (`:5291`): the handle's value and error columns become the program's, and
  the failure is observable — so `E` is the fiber's error. -/
  | awaitFiber_join {env : TyEnv} {fiber : Term} {handle : Ty} {value error : Ty} :
      termTy sig env fiber = some handle →
      fiberTy handle = some (value, error) →
      HasTy sig env (.awaitFiber fiber .joinEffect) ⟨value, error, Requirement.empty⟩
  /-- `Fiber.await` (`:5304`): the exit is the answer, so nothing fails — `E` is `never`. -/
  | awaitFiber_await {env : TyEnv} {fiber : Term} {handle : Ty} {value error : Ty} :
      termTy sig env fiber = some handle →
      fiberTy handle = some (value, error) →
      HasTy sig env (.awaitFiber fiber .awaitValue) (EffTy.pure (.exitOf value error))
  /-- `Effect.withFiber` (`:1147`): the action's type is the program's. -/
  | withFiber {env : TyEnv} {action : ActionTerm Op} {t : EffTy} :
      ActionHasTy sig env action t →
      HasTy sig env (.withFiber action) t
  /-- `Effect.scoped` (`:3960`): discharge the supplied Scope requirement (DI-63). -/
  | scoped {env : TyEnv} {body : Eff Op} {t : EffTy} :
      HasTy sig env body t →
      HasTy sig env (.scoped body) { t with «requires» := bodyRequires sig t }
  /-- `Effect.acquireRelease` (`:3978`; `Effect.ts:12930`): the answer and the error are the
  **acquire's**; the release is typed at the acquired value and the scope's closing exit
  `Exit<unknown, unknown>` (decisions rows 46, 47), and its error column must be `never` — a
  release cannot fail; a failing one is a defect (DI-63, DI-94). `r` otherwise occurs only in
  the requirement row, and the conclusion adds this signature's `Scope` key. -/
  | acquireRelease {env : TyEnv} {acquire release : Eff Op} {a r : EffTy} :
      HasTy sig env acquire a →
      HasTy sig (env ++ [a.answer, .exitOf .unknown .unknown]) release r →
      r.error.normalize = .never →
      HasTy sig env (.acquireRelease acquire release)
        ⟨a.answer, a.error, (a.requires.union r.requires).union (Requirement.single sig.scopeKey)⟩
  /-- `Effect.provide` (`internal/layer.ts:8-22`): the layer is typed closed — no environment —
  its error joins the body's, its own requirements are added, and what it provides is
  discharged from the body's row. `isLocal` chooses the memo map at run time and changes no
  column, so the rule holds for both values of the flag. -/
  | provideLayer {env : TyEnv} {layer : LayerTerm Op} (isLocal : Bool) {body : Eff Op}
      {l : LayerTy} {b : EffTy} :
      LayerHasTy sig layer l →
      HasTy sig env body b →
      HasTy sig env (.provideLayer layer isLocal body)
        ⟨b.answer, b.error.join l.error, Row.union l.requires (Row.diff b.requires l.out)⟩
  /-- `Effect.service` (`:2059`): the carrier from the signature's service table, and the key
  itself as the requirement. -/
  | service {env : TyEnv} {key : ServiceKey} {ty : Ty} :
      sig.serviceTy key = some ty →
      HasTy sig env (.service key) ⟨ty, .never, Requirement.single key⟩
  /-- `Effect.provideService` (`:2202-2232`): the value's type must be a subtype of the key's
  carrier (DI-15, subsumption at service provision), and the key is discharged from the
  body's row. -/
  | provideService {env : TyEnv} {key : ServiceKey} {value : Term} {body : Eff Op}
      {ty valueTy : Ty} {b : EffTy} :
      sig.serviceTy key = some ty →
      termTy sig env value = some valueTy →
      Ty.sub valueTy.normalize ty.normalize = true →
      HasTy sig env body b →
      HasTy sig env (.provideService key value body)
        ⟨b.answer, b.error, Row.diff b.requires (Requirement.single key)⟩
  /-- A typed context region removes exactly the supplied keys from its body's requirements. -/
  | provideContext {env : TyEnv} {context : Term} {body : Eff Op}
      {contextTy : Ty} {supplied : Requirement} {b : EffTy} :
      termTy sig env context = some contextTy →
      contextTy.normalize = .contextOf supplied →
      HasTy sig env body b →
      HasTy sig env (.provideContext context body)
        ⟨b.answer, b.error, Row.diff b.requires supplied⟩
  /-- A restore site (`pipe(body, saved)`, `internal/effect.ts:4340-4352`; decisions rows 244
  and 245): the saved term has the saved state's own opaque type, and the node has its body's
  type. A mask changes no column of the type, as `interruptible` changes none. -/
  | restore {env : TyEnv} {saved : Term} {body : Eff Op} {t : EffTy} {savedTy : Ty} :
      termTy sig env saved = some savedTy →
      Ty.sub savedTy.normalize Ty.maskRestore = true →
      HasTy sig env body t →
      HasTy sig env (.restore saved body) t
  /-- An invocation with programs (decisions row 340): the definition declares at least one
  parameter, as many as the call passes; the request meets the definition's row, as a
  `perform` of its call; each program meets its parameter, the spine's slots (`EffsHasTy`).
  The node answers the row's columns and requires the row's services and the programs'. -/
  | invoke {env : TyEnv} {k : Nat} {request : Term} {args : Effs Op} {d : DefDecl}
      {requestTy : Ty} {t ts : EffTy} :
      sig.defOf k = some d →
      d.params.isEmpty = false →
      d.params.length = args.toList.length →
      termTy sig env request = some requestTy →
      rowTy d.row.normalizeTypes requestTy none = some t →
      EffsHasTy sig env d.params args ts →
      HasTy sig env (.invoke k request args) ⟨t.answer, t.error, t.requires.union ts.requires⟩

/-- `Σ; Γ; inLoop ⊢ b ⇒ g` — a generator body's statements leave the generator state `g`: the
answer its `return`s agree on (absent before the first), the errors and requirements so far, and
whether the statements' end or a `break` of the enclosing loop is reachable (`GenTy`'s two bits).
One rule per arm of `stmtsTy` (`Typing.lean:328-356`). -/
inductive StmtsHasTy (sig : Signature Op) : TyEnv → Bool → Stmts Op → GenTy → Prop
  /-- The empty body: no answer yet, no error, no requirement; its end is reachable, no `break`
  is. -/
  | nil {env : TyEnv} {inLoop : Bool} :
      StmtsHasTy sig env inLoop .nil ⟨none, .never, Requirement.empty, true, false⟩
  /-- `const aN = yield* e`: the rest is typed under the environment extended by the answer. -/
  | bindYield {env : TyEnv} {inLoop : Bool} {effect : Eff Op} {rest : Stmts Op} {t : EffTy}
      {r : GenTy} :
      HasTy sig env effect t →
      StmtsHasTy sig (env ++ [t.answer]) inLoop rest r →
      StmtsHasTy sig env inLoop (.cons (.bindYield effect) rest)
        ⟨r.answer, t.error.join r.error, t.requires.union r.requires, r.completes, r.breaks⟩
  /-- `yield* e`: the answer is dropped, so the environment does not grow. -/
  | yieldDiscard {env : TyEnv} {inLoop : Bool} {effect : Eff Op} {rest : Stmts Op} {t : EffTy}
      {r : GenTy} :
      HasTy sig env effect t →
      StmtsHasTy sig env inLoop rest r →
      StmtsHasTy sig env inLoop (.cons (.yieldDiscard effect) rest)
        ⟨r.answer, t.error.join r.error, t.requires.union r.requires, r.completes, r.breaks⟩
  /-- `return v`: the answer appears, and the tail is `.nil` — there is **no** rule for a
  statement after a return, which is how `stmtsTy` refuses one. Neither the end nor a `break` is
  reachable through it. -/
  | ret {env : TyEnv} {inLoop : Bool} {value : Term} {ty : Ty} :
      termTy sig env value = some ty →
      StmtsHasTy sig env inLoop (.cons (.ret value) .nil)
        ⟨some ty, .never, Requirement.empty, false, false⟩
  /-- `if (t) { … } else { … }` block-scoped: the branches' bindings do not survive, so all
  three of the branches and the continuation are typed at the same environment; the branches'
  states merge (`GenTy.merge`, which is where two disagreeing `return` types refuse) and the
  continuation's follows them (`GenTy.seq`: it runs when a branch completes). -/
  | ifElse {env : TyEnv} {inLoop : Bool} {test : Term} {thenB elseB rest : Stmts Op}
      {a b r ab g : GenTy} {testTy : Ty} :
      termTy sig env test = some testTy →
      Ty.sub testTy.normalize .bool = true →
      StmtsHasTy sig env inLoop thenB a →
      StmtsHasTy sig env inLoop elseB b →
      StmtsHasTy sig env inLoop rest r →
      GenTy.merge a b = some ab →
      GenTy.seq ab r = some g →
      StmtsHasTy sig env inLoop (.cons (.ifElse test thenB elseB) rest) g
  /-- `while (true) { … }`: the body is typed **in** a loop, so a `break` inside it has a rule;
  the continuation keeps the ambient flag, and runs when a `break` of the loop does
  (`GenTy.loop`). -/
  | whileTrue {env : TyEnv} {inLoop : Bool} {body rest : Stmts Op} {b r g : GenTy} :
      StmtsHasTy sig env true body b →
      StmtsHasTy sig env inLoop rest r →
      GenTy.seq b.loop r = some g →
      StmtsHasTy sig env inLoop (.cons (.whileTrue body) rest) g
  /-- `break`: stated only at `inLoop = true` — outside a loop there is no rule. The dead tail is
  typed; the end is not reachable through the `break`, the `break` is (`GenTy.broken`). -/
  | breakLoop {env : TyEnv} {rest : Stmts Op} {g : GenTy} :
      StmtsHasTy sig env true rest g →
      StmtsHasTy sig env true (.cons .breakLoop rest) g.broken

/-- `Σ; Γ; Θ ⊢ es ⇉ ⟨A, E, R⟩` — a spine of programs at its slots `Θ`: the program at slot `j`
reads the environment extended by parameter `j`'s request and stays below parameter `j`'s
answer and error, and a program past the slots reads the environment as it is. Every answer
joins with the rest's, the errors union and the rows union. A race's entrants have no slot; an
invocation's programs have their definition's parameters (decisions row 340). One rule per arm
of `checkEffs`. -/
inductive EffsHasTy (sig : Signature Op) : TyEnv → List ParamDecl → Effs Op → EffTy → Prop
  /-- The empty spine: it never answers and never fails (a race: `Supervision.RaceAllState`,
  pending until interrupted). -/
  | nil {env : TyEnv} {qs : List ParamDecl} :
      EffsHasTy sig env qs .nil ⟨.never, .never, Requirement.empty⟩
  /-- One more entrant past the slots: its answer joins with the rest's as the least upper
  bound. -/
  | cons {env : TyEnv} {head : Eff Op} {tail : Effs Op} {h t : EffTy} {answer : Ty} :
      HasTy sig env head h →
      EffsHasTy sig env [] tail t →
      EffTy.joinAnswer h.answer t.answer = some answer →
      EffsHasTy sig env [] (.cons head tail)
        ⟨answer, h.error.join t.error, h.requires.union t.requires⟩
  /-- One more program at its slot: typed over the environment extended by the parameter's
  request, below the parameter's answer and error. -/
  | slot {env : TyEnv} {q : ParamDecl} {qs : List ParamDecl} {head : Eff Op} {tail : Effs Op}
      {h t : EffTy} {answer : Ty} :
      HasTy sig (env ++ [q.request.normalize]) head h →
      q.admits h = true →
      EffsHasTy sig env qs tail t →
      EffTy.joinAnswer h.answer t.answer = some answer →
      EffsHasTy sig env (q :: qs) (.cons head tail)
        ⟨answer, h.error.join t.error, h.requires.union t.requires⟩

/-- `Σ; Γ ⊢ a ⊸ ⟨A, E, R⟩` — a fiber action's effect type. One rule per arm of `actionTy`
(`Typing.lean:368-434`); the citations are the `WithFiberAction` constructor docstrings
(`src/Effect4/Machine/Fibers.lean:288-348`). -/
inductive ActionHasTy (sig : Signature Op) : TyEnv → ActionTerm Op → EffTy → Prop
  /-- `forkUnsafe` (`:5264-5284`): the answer is the child's handle; a fork never fails, and it
  inherits the child's requirements. -/
  | fork {env : TyEnv} {program : Eff Op} (options : Supervision.ForkOptions) {p : EffTy} :
      HasTy sig env program p →
      ActionHasTy sig env (.fork program options)
        ⟨.fiberOf p.answer p.error, .never, p.requires⟩
  /-- `forkIn` (`:5364-5378`): as `fork`, with the target scope a `Scope.Scope` handle. -/
  | forkIn {env : TyEnv} {program : Eff Op} (options : Supervision.ForkOptions) {scope : Term}
      {p : EffTy} {scopeTy : Ty} :
      HasTy sig env program p →
      termTy sig env scope = some scopeTy →
      Ty.sub scopeTy.normalize Ty.scope = true →
      ActionHasTy sig env (.forkIn program options scope)
        ⟨.fiberOf p.answer p.error, .never, p.requires⟩
  /-- `forkScoped` (`:5400-5406`): `forkIn` on the *ambient* scope, so the action itself
  requires this signature's `Scope` key. -/
  | forkScoped {env : TyEnv} {program : Eff Op} (options : Supervision.ForkOptions) {p : EffTy} :
      HasTy sig env program p →
      ActionHasTy sig env (.forkScoped program options)
        ⟨.fiberOf p.answer p.error, .never, p.requires.union (Requirement.single sig.scopeKey)⟩
  /-- `fiberRunIn` (`:5447-5461`): the target must be a fiber handle and the scope a scope
  handle; the action answers `void`. -/
  | runIn {env : TyEnv} {target scope : Term} {handle : Ty} {value error : Ty} {scopeTy : Ty} :
      termTy sig env target = some handle →
      fiberTy handle = some (value, error) →
      termTy sig env scope = some scopeTy →
      Ty.sub scopeTy.normalize Ty.scope = true →
      ActionHasTy sig env (.runIn target scope) (EffTy.pure .unit)
  /-- `fiberInterrupt` (`:857`): the target must be a fiber handle. -/
  | interrupt {env : TyEnv} {target : Term} {handle : Ty} {value error : Ty} :
      termTy sig env target = some handle →
      fiberTy handle = some (value, error) →
      ActionHasTy sig env (.interrupt target) (EffTy.pure .unit)
  /-- A scope's fiber finalizer (`:5368`, `withFiberId`): typed exactly as `interrupt`. -/
  | interruptScoped {env : TyEnv} {target : Term} {handle : Ty} {value error : Ty} :
      termTy sig env target = some handle →
      fiberTy handle = some (value, error) →
      ActionHasTy sig env (.interruptScoped target) (EffTy.pure .unit)
  /-- `fiberInterruptAll` (`:888-915`) with no interruptor: the running fiber's own id. The
  targets are a **list of** fiber handles. -/
  | interruptAll_self {env : TyEnv} {targets : Term} {ts inner : Ty} {value error : Ty} :
      termTy sig env targets = some ts →
      Checker.listOf? ts = some inner →
      fiberTy inner = some (value, error) →
      ActionHasTy sig env (.interruptAll targets none) (EffTy.pure .unit)
  /-- `fiberInterruptAllAs` (`:888-915`): a named interruptor, whose term is a fiber id — a
  `nat`, not a handle. -/
  | interruptAll_by {env : TyEnv} {targets : Term} {who : Term} {ts inner : Ty} {value error : Ty}
      {whoTy : Ty} :
      termTy sig env targets = some ts →
      Checker.listOf? ts = some inner →
      fiberTy inner = some (value, error) →
      termTy sig env who = some whoTy →
      Ty.sub whoTy.normalize .nat = true →
      ActionHasTy sig env (.interruptAll targets (some who)) (EffTy.pure .unit)
  /-- `fiberAwaitAll` (`:779`, `:5318-5322`): the list of the targets' exits. -/
  | awaitAll {env : TyEnv} {targets : Term} {ts inner : Ty} {value error : Ty} :
      termTy sig env targets = some ts →
      Checker.listOf? ts = some inner →
      fiberTy inner = some (value, error) →
      ActionHasTy sig env (.awaitAll targets) (EffTy.pure (.list (.exitOf value error)))
  /-- `Effect.all`/`forEach` with concurrency (`Layer.ts:1597-1598`): the same type as
  `awaitAll` — the fail-fast interruption is behaviour, not a column. -/
  | awaitAllFailFast {env : TyEnv} {targets : Term} {ts inner : Ty} {value error : Ty} :
      termTy sig env targets = some ts →
      Checker.listOf? ts = some inner →
      fiberTy inner = some (value, error) →
      ActionHasTy sig env (.awaitAllFailFast targets) (EffTy.pure (.list (.exitOf value error)))
  /-- `awaitAllChildren`'s snapshot (`:5318`): a list of fiber handles whose columns this
  typing does not know, `Fiber<unknown, unknown>` (decisions row 46). -/
  | snapshotChildren {env : TyEnv} :
      ActionHasTy sig env .snapshotChildren
        (EffTy.pure (.list (.fiberOf .unknown .unknown)))
  /-- `awaitAllChildren`'s exit half: the snapshot term is a list of fibers, at any columns
  (DI-15, subsumption at `Fiber<unknown, unknown>`). -/
  | awaitNewChildren {env : TyEnv} {snapshot : Term} {snapshotTy : Ty} :
      termTy sig env snapshot = some snapshotTy →
      Ty.sub snapshotTy.normalize (.list (.fiberOf .unknown .unknown)) = true →
      ActionHasTy sig env (.awaitNewChildren snapshot) (EffTy.pure .unit)
  /-- `raceAll`: the entrants' joined type, unchanged. -/
  | raceAll {env : TyEnv} {entrants : Effs Op} {t : EffTy} :
      EffsHasTy sig env [] entrants t →
      ActionHasTy sig env (.raceAll entrants) t
  /-- `raceAllFirst`: the same joined entrant type, with first-exit selection. -/
  | raceAllFirst {env : TyEnv} {entrants : Effs Op} {t : EffTy} :
      EffsHasTy sig env [] entrants t →
      ActionHasTy sig env (.raceAllFirst entrants) t
  /-- The typed context reader requires every promised service declaration. -/
  | context {env : TyEnv} {keys : Requirement} :
      (∀ key ∈ keys.elems, ∃ carrier, sig.serviceTy key = some carrier) →
      ActionHasTy sig env (.context keys) ⟨.contextOf keys, .never, keys⟩
  /-- `withFiberId`: the running fiber's id, a `nat`. -/
  | getId {env : TyEnv} :
      ActionHasTy sig env .getId (EffTy.pure .nat)
  /-- `scopeClose` from the fiber (`Scope.ts` via `:3826`): a scope handle and an `Exit`. -/
  | closeScope {env : TyEnv} {scope exit : Term} {exitTy : Ty} {value error : Ty} {scopeTy : Ty} :
      termTy sig env scope = some scopeTy →
      Ty.sub scopeTy.normalize Ty.scope = true →
      termTy sig env exit = some exitTy →
      Checker.exitOf? exitTy = some (value, error) →
      ActionHasTy sig env (.closeScope scope exit) (EffTy.pure .unit)
  /-- `uninterruptibleMask((restore) => succeed(restore))` (`internal/effect.ts:4340-4352`;
  decisions row 245): the saved state of the fiber's entry flag, at its own opaque type, with
  no error and no requirement. -/
  | getInterruptible {env : TyEnv} :
      ActionHasTy sig env .getInterruptible (EffTy.pure Ty.maskRestore)

/-- `Σ ⊢ l : Layer⟨ROut, E, RIn⟩` — a layer term's signature. Bodies are **closed**: a layer's
own scope is its ambient one (`Layer.ts:1438`), so every body is typed at the empty
environment, which is why this judgment carries no `Γ`. One rule per arm of `layerTy`
(`Typing.lean:290-314`) — except `LayerTerm.ref`, which has none. -/
inductive LayerHasTy (sig : Signature Op) : LayerTerm Op → LayerTy → Prop
  /-- `Layer.succeed(key, value)` (`Layer.ts:1074`): a service from a value already in hand.
  The literal has a value in the machine's alphabet, as every literal has (`Lit.toVal_isSome`),
  and its type is below the key's declared service type. -/
  | succeed {key : ServiceKey} {value : Lit} {v : _root_.Effect4.Machine.Env.Val} {ty : Ty} :
      litVal value = some v →
      sig.serviceTy key = some ty →
      Ty.sub (Lit.ty value).normalize ty.normalize = true →
      LayerHasTy sig (.succeed key value) ⟨Requirement.single key, .never, Requirement.empty⟩
  /-- `Layer.effect(key, body)` (`Layer.ts:1427`): the layer provides its key with the body's
  error, and requires the body's **scope-free** row — the layer's own scope answers the body's
  `Scope` requirement (`:1438`, `bodyRequires`). Its answer is below the key's service type. -/
  | effect {key : ServiceKey} {body : Eff Op} {t : EffTy} {ty : Ty} :
      HasTy sig [] body t →
      sig.serviceTy key = some ty →
      Ty.sub t.answer.normalize ty.normalize = true →
      LayerHasTy sig (.effect key body) ⟨Requirement.single key, t.error, bodyRequires sig t⟩
  /-- `Layer.effectDiscard(body)` (`Layer.ts:1512`): construction work that provides nothing. -/
  | effectDiscard {body : Eff Op} {t : EffTy} :
      HasTy sig [] body t →
      LayerHasTy sig (.effectDiscard body) ⟨Requirement.empty, t.error, bodyRequires sig t⟩
  /-- `self.pipe(Layer.provide(that))` (`Layer.ts:2258`): the dependency discharges what it
  provides, and only `self`'s output survives (`LayerTy.provide`). -/
  | provide {self that : LayerTerm Op} {s t : LayerTy} :
      LayerHasTy sig self s →
      LayerHasTy sig that t →
      LayerHasTy sig (.provide self that) (s.provide t)
  /-- `self.pipe(Layer.provideMerge(that))` (`Layer.ts:2704`): the same requirement algebra,
  both outputs kept. -/
  | provideMerge {self that : LayerTerm Op} {s t : LayerTy} :
      LayerHasTy sig self s →
      LayerHasTy sig that t →
      LayerHasTy sig (.provideMerge self that) (s.provideMerge t)
  /-- `Layer.merge(left, right)` (`Layer.ts:1850`): siblings share nothing — outputs and
  requirements both union. -/
  | merge {left right : LayerTerm Op} {a b : LayerTy} :
      LayerHasTy sig left a →
      LayerHasTy sig right b →
      LayerHasTy sig (.merge left right) (a.merge b)
  /-- `Layer.fresh(inner)` (`Layer.ts:3850`): the same signature, a private memo map. -/
  | fresh {inner : LayerTerm Op} {l : LayerTy} :
      LayerHasTy sig inner l →
      LayerHasTy sig (.fresh inner) l
  /-- `Layer.orDie(inner)` (`Layer.ts:3327`): the error column becomes `never`. -/
  | orDie {inner : LayerTerm Op} {l : LayerTy} :
      LayerHasTy sig inner l →
      LayerHasTy sig (.orDie inner) l.orDie
  /-- `Layer.mergeAll(a, b, …)` (`Layer.ts:1652`): the spine's merge. -/
  | mergeAll {layers : LayerTerms Op} {l : LayerTy} :
      LayersHasTy sig layers l →
      LayerHasTy sig (.mergeAll layers) l

/-- `Σ ⊢ ls ⇛ Layer⟨…⟩` — the spine of a `Layer.mergeAll` (`Layer.ts:1652`, at least one):
`LayerTy.merge` folded to the right. One rule per arm of `layersTy` (`Typing.lean:318-324`) —
except the empty spine, which has none. -/
inductive LayersHasTy (sig : Signature Op) : LayerTerms Op → LayerTy → Prop
  /-- A one-layer spine is that layer. -/
  | one {head : LayerTerm Op} {l : LayerTy} :
      LayerHasTy sig head l →
      LayersHasTy sig (.cons head .nil) l
  /-- Two or more: the head merged with the rest as siblings. -/
  | cons {head next : LayerTerm Op} {rest : LayerTerms Op} {h t : LayerTy} :
      LayerHasTy sig head h →
      LayersHasTy sig (.cons next rest) t →
      LayersHasTy sig (.cons head (.cons next rest)) (h.merge t)

end

/-! ## The shapes of the six judgments, as a receipt

`#check` on each relation is the machine's statement that the arities above are the checkers'
arities: `HasTy` threads `TyEnv`, `StmtsHasTy` threads `TyEnv` and the loop flag,
`LayerHasTy` and `LayersHasTy` thread neither. -/

section Shapes
variable (sig : Signature Op)

example : TyEnv → Eff Op → EffTy → Prop := HasTy sig
example : TyEnv → Bool → Stmts Op → GenTy → Prop := StmtsHasTy sig
example : TyEnv → List ParamDecl → Effs Op → EffTy → Prop := EffsHasTy sig
example : TyEnv → ActionTerm Op → EffTy → Prop := ActionHasTy sig
example : LayerTerm Op → LayerTy → Prop := LayerHasTy sig
example : LayerTerms Op → LayerTy → Prop := LayersHasTy sig

end Shapes

end Conform.Effect4.Typing
