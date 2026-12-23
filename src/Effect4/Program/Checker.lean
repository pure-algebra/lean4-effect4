module

public import Effect4.Program.Typing.Blame

/-!
# Program.Checker — typing with located refusal, as one fold of the program

The located-refusal arrow of the system map (`docs/core/system-map.md` §5, K4) as one function:
`check sig env p e : Except TypeRefusal EffTy` is the program's type, or the refusal at the path
that earns it. `Program/Typing.lean`'s `effTy` is its success projection (`check_eq`,
`Typing/Agreement.lean`, one theorem per sort), `explain` below is its refusal at the root by
definition, and `explain = none ↔ effTy.isSome` is then the shape of `Except`. The hand blame
walk of `Typing/Blame.lean` was the refusal's specification: the fold reproduced it rule for
rule (the agreement's refusal half, before 2026-09-18), its callers moved, and it was deleted.
`fold_of` reads the algebra (`Program/Folds/Checker.lean`).

Two shapes differ from the hand blocks so that every member is a fold of its sort
(`docs/core/traversal-census.md` §7.5):

- **A statement has a type** (`StmtTy`): a *step* with the state it contributes and the
  variables it binds, a *return* with its answer's check (evaluated once the tail is known to
  be empty, the order `explainStmts` blames in), or *nothing* (`break`). `checkStmts` sequences
  by the statement's type alone; "no statement after a return" is the mode flag `afterRet`,
  set by a return for its tail and carrying the return's path, as `inLoop` is set by a loop.
- **The layers of a `mergeAll` are a list of signatures**; the nonempty merge and the
  `mergeAllEmpty` refusal are `mergeAll`'s own rule (`LayerTy.mergeNonempty`).

The answer join never refuses (`EffTy.joinAnswer_eq`), so the fold joins with `Ty.join`,
merges an `if`'s branches with `GenTy.mergeT` and sequences a statement before its tail with
`GenTy.seqT`; the hand blocks' `Option` there is history.
-/

@[expose] public section

namespace Effect4.Program

open Effect4 (ServiceKey)
open Effect4.Machine.Env (Requirement)

/-- The type of one statement of a generator body. -/
inductive StmtTy where
  /-- A statement that contributes a state (its error and requirements, and for a branch or a
  loop its body's answer) and binds `binds` for the statements after it. -/
  | step (state : GenTy) (binds : List Ty)
  /-- `return`: the body's answer, checked once the tail is known to be empty; terminal. -/
  | ret (answer : Except TypeRefusal Ty)
  /-- `break`: nothing. -/
  | pass

/-- The eliminator of a statement's type, named so that `Except.toOption` distributes through
it (`Checker.toOption_fold`). -/
def StmtTy.fold {α : Type} (step : GenTy → List Ty → α) (ret : Except TypeRefusal Ty → α)
    (pass : α) : StmtTy → α
  | .step g binds => step g binds
  | .ret answer => ret answer
  | .pass => pass

namespace GenTy

/-- `joinAnswer` without the refusal it never makes. -/
def joinAnswerT : Option Ty → Option Ty → Option Ty
  | none, b => b
  | a, none => a
  | some a, some b => some (Ty.join a b)

theorem joinAnswer_eq (a b : Option Ty) : joinAnswer a b = some (joinAnswerT a b) := by
  cases a <;> cases b <;> rfl

/-- `merge` without the refusal it never makes. -/
def mergeT (a b : GenTy) : GenTy :=
  ⟨joinAnswerT a.answer b.answer, a.error.join b.error, a.requires.union b.requires,
    a.completes || b.completes, a.breaks || b.breaks⟩

theorem merge_eq (a b : GenTy) : merge a b = some (mergeT a b) := by
  unfold merge mergeT
  rw [joinAnswer_eq]
  rfl

/-- `seq` without the refusal it never makes. -/
def seqT (s r : GenTy) : GenTy :=
  ⟨joinAnswerT s.answer r.answer, s.error.join r.error, s.requires.union r.requires,
    s.completes && r.completes, s.breaks || (s.completes && r.breaks)⟩

theorem seq_eq (s r : GenTy) : seq s r = some (seqT s r) := by
  unfold seq seqT
  rw [joinAnswer_eq]
  rfl

end GenTy

namespace LayerTy

/-- `Layer.mergeAll` over at least one signature (`Layer.ts:1652`): `merge` folded to the
right from the last; `none` on the empty list. -/
def mergeNonempty : List LayerTy → Option LayerTy
  | [] => none
  | [l] => some l
  | l :: m :: rest => (mergeNonempty (m :: rest)).map l.merge

end LayerTy

/-- A passed program's type is below its parameter (decisions row 340): its answer and its error
below the declared ones in the checker's order. Its requirements stay the call's, since the
program is a child of the call. -/
def ParamDecl.admits (d : ParamDecl) (t : EffTy) : Bool :=
  Ty.sub t.answer.normalize d.answer.normalize && Ty.sub t.error.normalize d.error.normalize

namespace Checker

variable {Op : Type}

/-- What an `Option`-answering rule answers, or the refusal at this node. -/
def expect {α : Type} (r : TypeRefusal) : Option α → Except TypeRefusal α
  | none => .error r
  | some a => .ok a

/-- The service loop succeeds exactly when the signature declares each key. The checker's inversion
and its restriction to a smaller signature both read it. -/
theorem context_keys_eq_ok (sig : Signature Op) (p : List Nat) (keys : List ServiceKey) :
    keys.foldlM (fun (_ : PUnit) key =>
      (fun _ => PUnit.unit) <$> expect ⟨p, .serviceUnknown key⟩ (sig.serviceTy key)) PUnit.unit =
      .ok PUnit.unit ↔ ∀ key ∈ keys, ∃ carrier, sig.serviceTy key = some carrier := by
  induction keys with
  | nil => simp only [List.foldlM_nil, pure, Except.pure, List.not_mem_nil, false_implies, implies_true]
  | cons key keys ih =>
    rw [List.foldlM_cons]
    cases hs : sig.serviceTy key with
    | none => simp only [expect, hs, Functor.map, Except.map, bind, Except.bind,
        reduceCtorEq, List.mem_cons, forall_eq_or_imp, exists_false, false_and]
    | some carrier =>
      change (_ >>= fun result => keys.foldlM _ result) = _ ↔ _
      simp only [expect, Functor.map, Except.map, bind, Except.bind] at ih ⊢
      rw [ih]
      simp only [List.mem_cons, forall_eq_or_imp, hs, Option.some.injEq]
      exact ⟨fun h => ⟨⟨carrier, rfl⟩, h⟩, fun h => h.2⟩

/-- A term's type at a node, or its refusal there. -/
def term? (sig : Signature Op) (env : TyEnv) (p : List Nat) (t : Term) : Except TypeRefusal Ty :=
  match termTy sig env t with
  | some type => .ok type
  | none => .error ⟨p, match TermRefusal.diagnose sig env t with
      | some ⟨path, .record why⟩ => .recordTerm ⟨path, why⟩
      | some ⟨path, .tuple why⟩ => .tupleTerm ⟨path, why⟩
      | some ⟨path, .fold why⟩ => .foldTerm ⟨path, why⟩
      | some ⟨path, .unbound index depth⟩ => .unboundVariable path index depth
      | some ⟨path, .unknownAtom atom⟩ => .unknownAtom path atom
      | some ⟨path, .refusedArguments atom args⟩ => .refusedArguments path atom args
      | none => .term t⟩

/-- A cause's type, or a located explanation when a leaf term failed. -/
def cause? (sig : Signature Op) (env : TyEnv) (p : List Nat) (cause : CauseTerm) :
    Except TypeRefusal Ty :=
  match causeTy sig env cause with
  | some type => .ok type
  | none => .error ⟨p, match TermRefusal.diagnoseCause sig env cause with
      | some ⟨path, .record why⟩ => .recordCause ⟨path, why⟩
      | some ⟨path, .tuple why⟩ => .tupleCause ⟨path, why⟩
      | some ⟨path, .fold why⟩ => .foldCause ⟨path, why⟩
      | none => .cause cause⟩

/-- The refusal of a check, when it refuses. -/
def refusal {α : Type} : Except TypeRefusal α → Option TypeRefusal
  | .error r => some r
  | .ok _ => none

/-- The row check of a `perform` node at its request's type `r` and its operation's term use
(`checkRow`), its refusal located at the node: a request outside the row's request, a binder
term with no type or a type outside its result template, or an instantiated column that fails
formation. Its success projection is `rowTy` (`toOption_rowCheck`). -/
def rowCheck (row : Row) (r : Ty) (use : Option TermUse) (p : List Nat) :
    Except TypeRefusal EffTy :=
  match checkRow row r use with
  | .ok t => .ok t
  | .error .requestNotSubtype => .error ⟨p, .requestNotSubtype row.name r row.request⟩
  | .error (.formation why) => .error ⟨p, .instantiatedFormation row.name why⟩
  | .error (.term param) => .error ⟨p, .binderTerm row.name param⟩
  | .error (.resultNotSubtype result expected) =>
    .error ⟨p, .resultNotSubtype row.name result expected⟩

mutual
  /-- `effTy` and `explainEff` as one: the type, or the located refusal. -/
  def check (sig : Signature Op) (env : TyEnv) (p : List Nat) : Eff Op → Except TypeRefusal EffTy
    | .succeed value => do
      let t ← term? sig env p value
      pure (EffTy.pure t)
    | .fail error => do
      let e ← term? sig env p error
      if admittedErrTy e then pure ⟨.never, e, Requirement.empty⟩
      else throw ⟨p, errorRefusal e⟩
    | .failCause cause => do
      let e ← cause? sig env p cause
      pure ⟨.never, e, Requirement.empty⟩
    | .sync thunk => do
      let t ← term? sig env p thunk
      pure (EffTy.pure t)
    | .suspend body => check sig env (p ++ [0]) body
    | .perform op request => do
      let r ← term? sig env p request
      let row := sig.rowOf op
      if sig.dom op = false then throw ⟨p, .outsideDomain row.name⟩
      else rowCheck row r (sig.termUse env op) p
    | .bind first rest => do
      let f ← check sig env (p ++ [0]) first
      let r ← check sig (env ++ [f.answer]) (p ++ [1]) rest
      pure ⟨r.answer, f.error.join r.error, f.requires.union r.requires⟩
    | .gen body => do
      let g ← checkStmts sig env false none (p ++ [0]) body
      pure ⟨g.genAnswer, g.error, g.requires⟩
    | .catchCause body handler => do
      let b ← check sig env (p ++ [0]) body
      let h ← check sig (env ++ [.causeOf b.error]) (p ++ [1]) handler
      pure ⟨Ty.join b.answer h.answer, h.error, b.requires.union h.requires⟩
    | .catchIf test body handler => do
      let b ← check sig env (p ++ [0]) body
      let predicate ← term? sig (env ++ [b.error]) p test
      if Ty.sub predicate.normalize .bool then
        let h ← check sig (env ++ [b.error]) (p ++ [1]) handler
        pure ⟨Ty.join b.answer h.answer, catchIfError test env.length b.error h.error,
          b.requires.union h.requires⟩
      else throw ⟨p, .predicateNotBool predicate⟩
    | .select s d a0 a1 => do
      let t ← term? sig env p s
      let arms ← expect ⟨p, selectRefusal d t⟩ (d.armsIn sig.types t)
      let t0 ← check sig (env ++ arms.1) (p ++ [0]) a0
      let t1 ← check sig (env ++ arms.2) (p ++ [1]) a1
      pure ⟨Ty.join t0.answer t1.answer, t0.error.join t1.error, t0.requires.union t1.requires⟩
    | .matchCause body onValue onCause => do
      let b ← check sig env (p ++ [0]) body
      let v ← check sig (env ++ [b.answer]) (p ++ [1]) onValue
      let c ← check sig (env ++ [.causeOf b.error]) (p ++ [2]) onCause
      pure ⟨Ty.join v.answer c.answer, v.error.join c.error,
        (b.requires.union v.requires).union c.requires⟩
    | .onExit body finalizer => do
      let b ← check sig env (p ++ [0]) body
      let f ← check sig (env ++ [.exitOf b.answer b.error]) (p ++ [1]) finalizer
      pure ⟨b.answer, b.error.join f.error, b.requires.union f.requires⟩
    | .exit body => do
      let b ← check sig env (p ++ [0]) body
      pure ⟨.exitOf b.answer b.error, .never, b.requires⟩
    | .uninterruptible body => check sig env (p ++ [0]) body
    | .interruptible body => check sig env (p ++ [0]) body
    | .iterate cursorTy initial test step result body => do
      let c0 ← term? sig env p initial
      let cursor := cursorTy.getD c0
      let t ← term? sig (env ++ [cursor]) p test
      let b ← check sig (env ++ [cursor]) (p ++ [0]) body
      let c1 ← term? sig (env ++ [cursor, b.answer]) p step
      let d ← term? sig (env ++ [cursor]) p result
      if Ty.sub t.normalize .bool ∧ Ty.sub c0.normalize cursor.normalize = true
          ∧ Ty.sub c1.normalize cursor.normalize = true then pure ⟨d, b.error, b.requires⟩
      else if ¬ Ty.sub t.normalize .bool then throw ⟨p, .predicateNotBool t⟩
      else if Ty.sub c0.normalize cursor.normalize = true then throw ⟨p, .stepNotCursor c1 cursor⟩
      else throw ⟨p, .initialNotCursor c0 cursor⟩
    | .yieldNow _ => pure (EffTy.pure .unit)
    | .awaitFiber fiber mode => do
      let t ← term? sig env p fiber
      let handle ← expect ⟨p, .notFiber t⟩ (fiberTy t)
      match mode with
      | .joinEffect => pure ⟨handle.1, handle.2, Requirement.empty⟩
      | .awaitValue => pure (EffTy.pure (.exitOf handle.1 handle.2))
    | .withFiber action => checkAction sig env (p ++ [0]) action
    | .scoped body => do
      let t ← check sig env (p ++ [0]) body
      pure { t with requires := bodyRequires sig t }
    | .acquireRelease acquire release => do
      let a ← check sig env (p ++ [0]) acquire
      -- rc.112 `Effect.ts:12930`: `release : (a, exit : Exit<unknown, unknown>) => Effect<unknown, never, R2>`
      -- (decisions row 47, DI-94): the exit parameter is the scope's closing exit, not the acquire's,
      -- and a release cannot fail — a failing one is a defect
      let r ← check sig (env ++ [a.answer, .exitOf .unknown .unknown]) (p ++ [1]) release
      if r.error.normalize = .never then
        pure ⟨a.answer, a.error,
          (a.requires.union r.requires).union (Requirement.single sig.scopeKey)⟩
      else throw ⟨p, .releaseFails r.error⟩
    | .provideLayer layer _ body => do
      let l ← checkLayer sig (p ++ [0]) layer
      let b ← check sig env (p ++ [1]) body
      pure ⟨b.answer, b.error.join l.error, Row.union l.requires (Row.diff b.requires l.out)⟩
    | .service key => do
      let ty ← expect ⟨p, .serviceUnknown key⟩ (sig.serviceTy key)
      pure ⟨ty, .never, Requirement.single key⟩
    | .provideService key value body => do
      let ty ← expect ⟨p, .serviceUnknown key⟩ (sig.serviceTy key)
      let v ← term? sig env p value
      let b ← check sig env (p ++ [0]) body
      if Ty.sub v.normalize ty.normalize then
        pure ⟨b.answer, b.error, Row.diff b.requires (Requirement.single key)⟩
      else throw ⟨p, .valueNotSubtype key v ty⟩
    | .provideContext context body => do
      let c ← term? sig env p context
      match c.normalize with
      | .contextOf supplied =>
        let b ← check sig env (p ++ [0]) body
        pure ⟨b.answer, b.error, Row.diff b.requires supplied⟩
      | _ => throw ⟨p, .contextExpected c⟩
    -- a restore site (decisions rows 244 and 245): the saved term at the saved state's own
    -- type, and the node at its body's type. No other rule names the type but the getter's
    | .restore saved body => do
      let s ← term? sig env p saved
      if Ty.sub s.normalize Ty.maskRestore then check sig env (p ++ [0]) body
      else throw ⟨p, .maskRestoreExpected s⟩
    -- A definition block is typed at the root of the whole program (`checkModule`,
    -- `Program/Definitions.lean`), never structurally (decisions row 328).
    | .defs _ _ _ _ => throw ⟨p, .definitionBlock⟩
    -- an invocation with programs (decisions row 340): the request by the definition's row, as a
    -- `perform` of its call; each program at its parameter, over the caller's environment
    -- extended by the parameter's request; the call's requirements and the programs'
    | .invoke k request args => do
      let r ← term? sig env p request
      let d ← expect ⟨p, .outsideDomain "call"⟩ (sig.defOf k)
      if d.params.isEmpty || d.params.length != args.toList.length then
        throw ⟨p, .invokeArity d.name d.params.length args.toList.length⟩
      else
        let t ← rowCheck d.row.normalizeTypes r none p
        let ts ← checkEffs sig env (p ++ [0]) d.params args
        pure ⟨t.answer, t.error, t.requires.union ts.requires⟩

  /-- `layerTy` and `explainLayer` as one. -/
  def checkLayer (sig : Signature Op) (p : List Nat) : LayerTerm Op → Except TypeRefusal LayerTy
    | .succeed key value => do
      let _ ← expect ⟨p, .literalOutsideAlphabet value⟩ (litVal value)
      let ty ← expect ⟨p, .serviceUnknown key⟩ (sig.serviceTy key)
      if Ty.sub (Lit.ty value).normalize ty.normalize then
        pure ⟨Requirement.single key, .never, Requirement.empty⟩
      else throw ⟨p, .valueNotSubtype key (Lit.ty value) ty⟩
    | .effect key body => do
      let t ← check sig [] (p ++ [0]) body
      let ty ← expect ⟨p, .serviceUnknown key⟩ (sig.serviceTy key)
      if Ty.sub t.answer.normalize ty.normalize then
        pure ⟨Requirement.single key, t.error, bodyRequires sig t⟩
      else throw ⟨p, .valueNotSubtype key t.answer ty⟩
    | .effectDiscard body => do
      let t ← check sig [] (p ++ [0]) body
      pure ⟨Requirement.empty, t.error, bodyRequires sig t⟩
    | .provide self that => do
      let s ← checkLayer sig (p ++ [0]) self
      let t ← checkLayer sig (p ++ [1]) that
      pure (s.provide t)
    | .provideMerge self that => do
      let s ← checkLayer sig (p ++ [0]) self
      let t ← checkLayer sig (p ++ [1]) that
      pure (s.provideMerge t)
    | .merge left right => do
      let a ← checkLayer sig (p ++ [0]) left
      let b ← checkLayer sig (p ++ [1]) right
      pure (a.merge b)
    | .fresh inner => checkLayer sig (p ++ [0]) inner
    | .orDie inner => do
      let l ← checkLayer sig (p ++ [0]) inner
      pure l.orDie
    | .ref target => throw ⟨p, .layerReference target⟩
    -- the layers' signatures, then the nonempty merge (`Layer.ts:1652`, at least one)
    | .mergeAll layers => do
      let ls ← checkLayers sig (p ++ [0]) layers
      expect ⟨p ++ [0], .mergeAllEmpty⟩ (LayerTy.mergeNonempty ls)

  /-- The signatures of a list of layer terms, in order, or the first refusal. -/
  def checkLayers (sig : Signature Op) (p : List Nat) :
      LayerTerms Op → Except TypeRefusal (List LayerTy)
    | .nil => pure []
    | .cons head tail => do
      let h ← checkLayer sig (p ++ [0]) head
      let t ← checkLayers sig (p ++ [1]) tail
      pure (h :: t)

  /-- The type of one statement (`StmtTy`), or its refusal. -/
  def checkStmt (sig : Signature Op) (env : TyEnv) (inLoop : Bool) (p : List Nat) :
      Stmt Op → Except TypeRefusal StmtTy
    | .bindYield effect => do
      let t ← check sig env (p ++ [0]) effect
      pure (.step ⟨none, t.error, t.requires, true, false⟩ [t.answer])
    | .yieldDiscard effect => do
      let t ← check sig env (p ++ [0]) effect
      pure (.step ⟨none, t.error, t.requires, true, false⟩ [])
    | .ret value => pure (.ret (term? sig env p value))
    | .ifElse test thenB elseB => do
      let t ← term? sig env p test
      if Ty.sub t.normalize .bool then
        let a ← checkStmts sig env inLoop none (p ++ [0]) thenB
        let b ← checkStmts sig env inLoop none (p ++ [1]) elseB
        pure (.step (a.mergeT b) [])
      else throw ⟨p, .predicateNotBool t⟩
    | .whileTrue body => do
      let b ← checkStmts sig env true none (p ++ [0]) body
      pure (.step b.loop [])
    | .breakLoop => if inLoop then pure .pass else throw ⟨p, .breakOutsideLoop⟩

  /-- A generator body, statement by statement; `inLoop` admits `break`, `afterRet` (the path
  of the return that ended the body) refuses every statement. -/
  def checkStmts (sig : Signature Op) (env : TyEnv) (inLoop : Bool) (afterRet : Option (List Nat))
      (p : List Nat) : Stmts Op → Except TypeRefusal GenTy
    | .nil => pure ⟨none, .never, Requirement.empty, true, false⟩
    | .cons head rest =>
      match afterRet with
      | some ret => throw ⟨ret, .returnNotLast⟩
      | none => do
        let s ← checkStmt sig env inLoop (p ++ [0]) head
        s.fold
          (fun g binds => do
            let r ← checkStmts sig (env ++ binds) inLoop none (p ++ [1]) rest
            pure (g.seqT r))
          (fun answer => do
            let _ ← checkStmts sig env inLoop (some (p ++ [0])) (p ++ [1]) rest
            let t ← answer
            pure ⟨some t, .never, Requirement.empty, false, false⟩)
          (do
            let r ← checkStmts sig env inLoop none (p ++ [1]) rest
            pure r.broken)

  /-- **A spine of programs at its slots** (decisions row 340 for the slots): the program at slot
  `j` reads the environment extended by parameter `j`'s request and stays below parameter `j`'s
  answer and error; a program past the slots reads the environment as it is. Every answer
  joins, and the errors and the rows unite. A race's entrants have no slot (`[]`); an
  invocation's programs have one slot each, its definition's parameters. The program is child
  `0` of its spine node, and the rest of the spine child `1`. -/
  def checkEffs (sig : Signature Op) (env : TyEnv) (p : List Nat) (qs : List ParamDecl) :
      Effs Op → Except TypeRefusal EffTy
    | .nil => pure ⟨.never, .never, Requirement.empty⟩
    | .cons head tail =>
      match qs with
      | [] => do
        let h ← check sig env (p ++ [0]) head
        let t ← checkEffs sig env (p ++ [1]) [] tail
        pure ⟨Ty.join h.answer t.answer, h.error.join t.error, h.requires.union t.requires⟩
      | q :: qs => do
        let h ← check sig (env ++ [q.request.normalize]) (p ++ [0]) head
        unless q.admits h do throw ⟨p ++ [0], .bodyNotDeclared q.name h⟩
        let t ← checkEffs sig env (p ++ [1]) qs tail
        pure ⟨Ty.join h.answer t.answer, h.error.join t.error, h.requires.union t.requires⟩

  /-- `actionTy` and `explainAction` as one. -/
  def checkAction (sig : Signature Op) (env : TyEnv) (p : List Nat) :
      ActionTerm Op → Except TypeRefusal EffTy
    | .fork program _ => do
      let t ← check sig env (p ++ [0]) program
      pure ⟨.fiberOf t.answer t.error, .never, t.requires⟩
    | .forkIn program _ scope => do
      let t ← check sig env (p ++ [0]) program
      let s ← term? sig env p scope
      if Ty.sub s.normalize Ty.scope then pure ⟨.fiberOf t.answer t.error, .never, t.requires⟩
      else throw ⟨p, .scopeExpected s⟩
    | .forkScoped program _ => do
      let t ← check sig env (p ++ [0]) program
      pure ⟨.fiberOf t.answer t.error, .never,
        t.requires.union (Requirement.single sig.scopeKey)⟩
    | .runIn target scope => do
      let t ← term? sig env p target
      let _ ← expect ⟨p, .notFiber t⟩ (fiberTy t)
      let s ← term? sig env p scope
      if Ty.sub s.normalize Ty.scope then pure (EffTy.pure .unit) else throw ⟨p, .scopeExpected s⟩
    | .interrupt target => do
      let t ← term? sig env p target
      let _ ← expect ⟨p, .notFiber t⟩ (fiberTy t)
      pure (EffTy.pure .unit)
    | .interruptScoped target => do
      let t ← term? sig env p target
      let _ ← expect ⟨p, .notFiber t⟩ (fiberTy t)
      pure (EffTy.pure .unit)
    | .interruptAll targets interruptor => do
      let ts ← term? sig env p targets
      let inner ← expect ⟨p, .listOfFibersExpected ts⟩ (listOf? ts)
      let _ ← expect ⟨p, .notFiber inner⟩ (fiberTy inner)
      match interruptor with
      | none => pure (EffTy.pure .unit)
      | some who => do
        let w ← term? sig env p who
        if Ty.sub w.normalize .nat then pure (EffTy.pure .unit) else throw ⟨p, .natExpected w⟩
    | .awaitAll targets => do
      let ts ← term? sig env p targets
      let inner ← expect ⟨p, .listOfFibersExpected ts⟩ (listOf? ts)
      let handle ← expect ⟨p, .notFiber inner⟩ (fiberTy inner)
      pure (EffTy.pure (.list (.exitOf handle.1 handle.2)))
    | .awaitAllFailFast targets => do
      let ts ← term? sig env p targets
      let inner ← expect ⟨p, .listOfFibersExpected ts⟩ (listOf? ts)
      let handle ← expect ⟨p, .notFiber inner⟩ (fiberTy inner)
      pure (EffTy.pure (.list (.exitOf handle.1 handle.2)))
    | .snapshotChildren =>
      pure (EffTy.pure (.list (.fiberOf .unknown .unknown)))
    | .awaitNewChildren snapshot => do
      let s ← term? sig env p snapshot
      if Ty.sub s.normalize (.list (.fiberOf .unknown .unknown)) then pure (EffTy.pure .unit)
      else throw ⟨p, .snapshotExpected s⟩
    | .raceAll entrants => checkEffs sig env (p ++ [0]) [] entrants
    | .raceAllFirst entrants => checkEffs sig env (p ++ [0]) [] entrants
    | .context keys => do
      for key in keys.elems do
        let _ ← expect ⟨p, .serviceUnknown key⟩ (sig.serviceTy key)
      pure ⟨.contextOf keys, .never, keys⟩
    | .getId => pure (EffTy.pure .nat)
    | .closeScope scope exit => do
      let s ← term? sig env p scope
      let e ← term? sig env p exit
      let _ ← expect ⟨p, .exitExpected e⟩ (exitOf? e)
      if Ty.sub s.normalize Ty.scope then pure (EffTy.pure .unit) else throw ⟨p, .scopeExpected s⟩
    -- the mask at a constant body (decisions row 245): it answers the saved state, with no
    -- error and no requirement
    | .getInterruptible => pure (EffTy.pure Ty.maskRestore)
end

/-! ### `Except.toOption` through the checker's connectives

The success projection forgets the refusal, so it distributes through the monad, through
`expect` (whatever the reason), through a Boolean or decidable condition, and through the
statement eliminator. These are what a proof about the projection unfolds with. -/

theorem toOption_bind {α β : Type} (x : Except TypeRefusal α) (f : α → Except TypeRefusal β) :
    (x >>= f).toOption = x.toOption.bind fun a => (f a).toOption := by
  cases x <;> rfl

theorem toOption_pure {α : Type} (a : α) : (pure a : Except TypeRefusal α).toOption = some a := rfl

theorem toOption_throw {α : Type} (r : TypeRefusal) :
    (throw r : Except TypeRefusal α).toOption = none := rfl

theorem toOption_expect {α : Type} (r : TypeRefusal) (o : Option α) : (expect r o).toOption = o := by
  cases o <;> rfl

theorem toOption_term? (sig : Signature Op) (env : TyEnv) (p : List Nat) (t : Term) :
    (term? sig env p t).toOption = termTy sig env t := by
  cases result : termTy sig env t <;> simp only [term?, result, Except.toOption]

theorem toOption_cause? (sig : Signature Op) (env : TyEnv) (p : List Nat) (cause : CauseTerm) :
    (cause? sig env p cause).toOption = causeTy sig env cause := by
  cases result : causeTy sig env cause <;> simp only [cause?, result, Except.toOption]

theorem toOption_rowCheck (row : Row) (r : Ty) (use : Option TermUse) (p : List Nat) :
    (rowCheck row r use p).toOption = rowTy row r use := by
  unfold rowCheck rowTy
  cases checkRow row r use with
  | ok t => rfl
  | error why => cases why <;> rfl

theorem toOption_fold {α : Type} (step : GenTy → List Ty → Except TypeRefusal α)
    (ret : Except TypeRefusal Ty → Except TypeRefusal α) (pass : Except TypeRefusal α)
    (s : StmtTy) :
    (s.fold step ret pass).toOption =
      s.fold (fun g b => (step g b).toOption) (fun a => (ret a).toOption) pass.toOption := by
  cases s <;> rfl

end Checker

variable {Op : Type}

/-- The checker's refusal of a program at an environment, located from the root: the
projection of the one check (DI-86), by definition; `none` exactly when `effTy` answers
(`explain_none_iff`, `Typing/Agreement.lean`). -/
def explain (sig : Signature Op) (env : TyEnv) (e : Eff Op) : Option TypeRefusal :=
  Checker.refusal (Checker.check sig env [] e)

/-- The path of the node the checker refuses: the deepest refused node whose children type. -/
def blame (sig : Signature Op) (env : TyEnv) (e : Eff Op) : Option (List Nat) :=
  (explain sig env e).map (·.path)

end Effect4.Program
