import Lean
import OCaml5.Lcnf.Index
import OCaml5.Ml.Syntax
import OCaml5.Lcnf.Dump
import OCaml5.Lcnf.Naming
import OCaml5.Lcnf.Types
import OCaml5.Lcnf.Native
import OCaml5.Lcnf.Builtins
import OCaml5.Ml.Check

/-!
# OCaml5.Lcnf.Translate

**What it is.** Mono-phase LCNF (`Lean.Compiler.LCNF.Decl`, `Code`, `LetValue`, `Alt`) to
`OCaml5.Ml.Syntax` declarations, one Lean definition to one OCaml `let`, plus the call-graph
closure that decides *which* definitions to translate and the strongly-connected-component
ordering that decides how to emit them.

**Depends on.** `OCaml5.Lcnf.Dump` (`monoDecl?`), `OCaml5.Lcnf.Naming`,
`OCaml5.Lcnf.Types` (the type declarations; the type rows' `builtinTy?`), `OCaml5.Lcnf.Builtins`
(the builtin table and its reserved names), `OCaml5.Lcnf.Native` (OCaml's own
datatypes), `OCaml5.Ml.Syntax`, `OCaml5.Ml.Check` (`shadowDiags`),
`Lean.Compiler.LCNF.Basic` (`Code.collectUsed`).

**Properties.**
* **Scoping is by `FVarId`.** Every binder gets an OCaml name unique within its declaration
  (base name, then `_1`, `_2`, …), so two LCNF variables that share a binder name — the
  rule, not the exception, after `cases` on records — can never capture each other —
  *by construction*; *tested* on `Dispatcher.insert` (the field `priority` versus the
  parameter `priority`) and on `List.mapTR.loop._at_.RunMachine.update.spec_0` (fifteen
  fields bound twice).
* **No binder takes a name the body means as free.** `fresh` never gives a reserved name
  (`reservedFor`: the builtin table's, the translator's own, the eta binders). `translateDecl`
  records each unqualified name a body leaves free, and names the binders again when one of
  them took such a name — *by construction*. `hygieneProblems` reads the result and refuses a
  capture; the generator stops on it — *checked* on every generated module, and *tested* by
  the name fixtures of the compiler checkpoint (`Conform.Effect4.LoweringNames`). Before
  2026-10-05 three builtin forms bound fixed names at their call sites, and a Lean binder
  `_mula`, `_shift_scale` or `_b1` captured a reference.
* **Evaluation order is preserved.** An intermediate `let` stays a `let`, a `cases` is a
  `match` in tail position, and a join point is a local function. Only `let x = v in x`
  becomes `v`: no substitution, duplication, or reordering — *by construction*. An argument of
  a builtin that is not a variable is a carrier turned back into its list; `applyBuiltin`
  leaves it in place only where the form evaluates it exactly once, and binds it first
  anywhere else. The fixture that tested callback observations (`lcnf-idioms`) was retired
  with the generator harness on 2026-09-19.
* **Every join point is a static jump, or the build fails.** A join point, and nothing else, is
  marked `[@local always]` (`localFun`). Every dune stanza that compiles this output makes
  warning 55 an error (`-w @55`), so `ocamlopt` refuses a join point it cannot compile to a
  static jump, where it would otherwise allocate a closure — *tested* by `dune build` of
  `ocaml/` and by the red control `ocaml/gen/join_escape.ml`, which `dune test gen` passes only
  when `ocamlopt` refuses it. `ocamlc -g` skips the pass that checks it
  (`Simplif.simplify_lambda`, `lambda/simplif.ml` of OCaml 5.1.1), so the native build holds it.
* **Erasure is explicit.** A `◾` argument to a constructor or a builtin is dropped (it is a
  type or a proof, and `Types` dropped the field); a `◾` argument anywhere else is `()`, so
  the arity of a call is always the arity LCNF wrote — *by construction*.
* **A natively spelled type is never declared, and never built or matched as if it were.** A
  type with a row of the type table has no OCaml record or variant. Its constructors and
  projections are lowered by their owner (`nativeOwner?`): a builtin row, OCaml's own datatype,
  or a transparent structure's field. One with no owner, a projection with none, and
  a `cases` OCaml cannot match are each refused by name — *by construction*; *checked* by the
  constructor census (`Test/Audit/ConstructorOwners.lean`) and *tested* by the constructor lane
  (`ocaml/engine/test/ctors/`). Before 2026-10-16 `ByteArray.mk` became a record of no declared
  type, which only `ocamlopt` refused.
* **Nothing is silently lost.** A construct without a rule becomes an `Expr.hole` — rendered
  `(* HOLE: … *)` — and a line in `todos`; a callee without a mono decl is listed in
  `missing`; a callee beyond the cap in `frontier` — *by construction*.
* **The `_redArg` fold.** `reduceArity` splits `f` into a wrapper and `f._redArg`; the twin is
  translated under `f`'s OCaml name and the wrapper is not emitted, so the output has one
  function per Lean definition — *tested* (every target of `Fibers.lean`).
* **A declaration a used artifact lowers is linked, never lowered again.** A call to a declaration
  of `TCtx.links` is that artifact's binding, written by its module
  (`Eff_image.run_kit_program_to_val`), and the walk stops there (`Closure.linked`), as at a
  builtin — *by construction*; *checked* by `OCaml5.Lcnf.Gen`, which refuses a declaration that a
  run lowers and a used artifact lowers too, and by `ocamlopt`, which compiles the call against
  the used artifact's interface.

## The rules

| LCNF construct | OCaml |
| --- | --- |
| `Decl` params `(x : T)…`, type `T₁ → … → R` | `let [rec] f (x : T)… : R =`, with `◾`/`lcAny` as `_` and an all-`_` annotation omitted |
| `let x := v; k` | `let x = v in k` |
| `fun f ps := b; k` | `let f = fun ps -> b in k`; `let rec` when `b` mentions `f`; no params → `fun () ->` |
| `jp j ps := b; k` | `let[@local always] j = fun ps -> b in k`; no params → `fun () ->` |
| `jmp j args` | `j args`; no args → `j ()` |
| `cases x : T` on `Bool` | `if x then … else …` |
| `cases x : T`, other | `match (x : (_,…) t) with` (annotated with the type, so OCaml's record disambiguation never guesses) |
| `\| C.mk f₁ … fₙ =>` on a `structure` | `\| { f₁ = f₁; …; _ } ->` binding only the fields the arm uses |
| `\| C.c a₁ … aₙ =>` on an `inductive` | `\| C_c (a₁, …, aₙ) ->`, `_` for an unused field |
| `\| List.nil`/`cons`/`Option.none`/`some`/`Prod.mk`/`Except.ok`/`error` | `[]`, `h :: t`, `None`, `Some x`, `(a, b)`, `Ok x`, `Error e` |
| `\| _ =>` | `\| _ ->` |
| `return x` | `x` |
| `⊥` (`unreach`) | `assert false` |
| `LetValue.lit (nat n)` / `(str s)` | the `Nat` row's literal, `Z.of_int n` (`natLiteral`) / `"s"` |
| `LetValue.erased` | `()` |
| `LetValue.proj T i s` on a `structure` | `s.fᵢ`; `Prod` → `fst`/`snd`; else a hole |
| `LetValue.fvar f args` | `f args`, `◾` as `()` |
| `LetValue.const C.mk ◾… fields` (structure ctor) | `({ f₁ = …; … } : (_,…) t)`, erased fields dropped |
| `LetValue.const C.c ◾… args` (inductive ctor) | `C_c (args)`; `List`/`Option`/`Prod`/`Bool`/`Except` natively |
| `LetValue.const g args`, `g` in the builtin table | the table's form: `Nat.decEq` → `Z.equal`, `Nat.decLt` → `Z.lt`, `Nat.sub` → `Lcnf_nat.sub`, `List.appendTR` → `@`, `List.reverse` → `List.rev`, `List.reverseAux` → `List.rev_append`, `List.instDecidableEqNil` → `= []`, `Array.mkEmpty` → `[]`, `Array.toList` → identity, `List.foldl._at_.Array.appendList.spec_0` → `@`, … (`builtin?`) |
| `LetValue.const g args`, `g` lowered by a used artifact (`TCtx.links`) | `U.g' args`, that artifact's binding by its module; `g` is linked, not enqueued |
| `LetValue.const g args`, other | `g' args` with `g' = globalName g`; `g` enqueued for translation |
| `g._redArg` | translated under `globalName g`; the wrapper `g` is skipped |
| `Decl.value = extern` | a hole |
-/

namespace OCaml5.Lcnf

open Lean Compiler LCNF

/-! ## Mono types as annotations -/

/-- Map a mono type expression to an OCaml type. Inductive type arguments are read by
`typeParameterSlots`, to match the declared OCaml type arity. Mono LCNF writes the argument of a
family over a finite index as `lcAny` (`toMonoType`: its domain is no sort), so each of the
family's OCaml parameters is the anonymous type (F3). -/
partial def monoTy (env : Environment) (ex : Externs) (tn : TypeNames) (e : Lean.Expr) : Ml.Ty :=
  match e with
  | .forallE _ d b _ => .arrow (monoTy env ex tn d) (monoTy env ex tn b)
  | _ =>
    if e.isErased || e.isAny || e.isVoid then .anon
    else
      let fn := e.getAppFn
      let rawArgs := e.getAppArgs.toList
      let args := match fn with
        | .const n _ =>
          match env.find? n with
          | some (.inductInfo info) =>
            match typeParameterSlots (finiteIndexIn env) n rawArgs.length info.type with
            | .ok slots => slots.toList.flatMap fun
                | .type i => (rawArgs[i]?.map (monoTy env ex tn)).toList
                | .family _ _ ctors => ctors.map fun _ => Ml.Ty.anon
            | .error _ => rawArgs.map (monoTy env ex tn)
          | _ => rawArgs.map (monoTy env ex tn)
        | _ => rawArgs.map (monoTy env ex tn)
      match fn with
      | .const n _ =>
        match ex.tys[n]? with
        | some chain => applyChain chain args
        | none =>
          match ex.elemChain? n rawArgs with
          | some chain => applyChain chain args
          | none => (builtinTy? n args).getD (.con (OCaml5.Lcnf.typeNameIn tn n) args)
      | _ => .anon

/-- Every non-builtin type constant in a mono type: what needs at least a placeholder. -/
partial def monoTyConsts (e : Lean.Expr) (acc : Array Name := #[]) : Array Name :=
  match e with
  | .forallE _ d b _ => monoTyConsts b (monoTyConsts d acc)
  | _ =>
    let fn := e.getAppFn
    let acc := e.getAppArgs.foldl (fun acc a => monoTyConsts a acc) acc
    match fn with
    | .const n _ => if isBuiltinType n || e.isErased || e.isAny || e.isVoid then acc else acc.push n
    | _ => acc

/-- Whether an annotation says anything at all. -/
def tyIsAnon : Ml.Ty → Bool
  | .anon => true
  | _ => false

/-! ## The translation state -/

structure St where
  /-- Free variable → its unique OCaml name. -/
  names : Std.HashMap FVarId String := {}
  /-- OCaml base name → the last suffix handed out. -/
  used : Std.HashMap String Nat := {}
  /-- Global constants called, in order of first call. -/
  calls : Array Name := #[]
  /-- Inductives destructed or constructed: these need a full OCaml declaration. -/
  realTypes : Array Name := #[]
  /-- Type constants in annotations: these need at least a placeholder. -/
  mentioned : Array Name := #[]
  /-- Constructs without a rule, as `<decl>: <what>`. -/
  todos : Array String := #[]
  /-- `fn` extern rows this declaration used, by the row's key. -/
  usedExterns : Array FnKey := #[]
  /-- OCaml names an extern row hands to a hand body as a leading argument. They are ordinary
  generated declarations, so they must be **emitted before** this one: `emit` adds the edge. -/
  externDeps : Array String := #[]
  /-- The unqualified heads of the extern rows and carrier operations this declaration used:
  hand functions of the prelude. A generated declaration must not take one of these names, or
  it would stand between the call and the hand function (`hygieneProblems`). -/
  externHeads : Array String := #[]
  /-- Free variables whose value is a *carrier* rather than the list Lean writes, by the
  carrier's key. A value enters the set at a `field`-row projection, at a `carg` parameter and
  at the result of a carrier operation, and leaves it through `to_list`. -/
  carrier : Std.HashMap FVarId String := {}
  /-- The compiled type of each bound variable: `ctorIndex` matches on the one it names. -/
  types : Std.HashMap FVarId Lean.Expr := {}
  /-- Free variables bound to a list literal: `none` is `[]`, `some e` is `[e]`. It is what
  tells `x ++ ys` from `x ++ [i]`, i.e. `append` from `snoc`. -/
  listLit : Std.HashMap FVarId (Option Ml.Expr) := {}
  /-- `ops` rows this declaration used, as `<carrier>#<op>`. -/
  usedOps : Array String := #[]
  /-- `carg` rows this declaration used, by the declaration the row names. -/
  usedCargs : Array Name := #[]
  /-- Parameters of local functions and join points, by the local's variable: what a jump
  needs to find the parameter it hands an argument to. -/
  localParams : Std.HashMap FVarId (Array FVarId) := {}
  /-- Parameters of local functions and join points known, from an earlier pass over this
  declaration, to be handed a carrier. A join point is translated before the jumps to it, so
  the jumps of one pass seed the parameters of the next (`translateDecl`). -/
  localSeeds : Std.HashMap FVarId String := {}
  /-- Parameters of local functions and join points this pass saw handed a carrier. -/
  localWanted : Array (FVarId × String) := #[]
  /-- Parameters of generated callees that were handed a carrier which has no `to_list`
  operation and which no `carg` row covers: `(callee, position, carrier key)`. Such a carrier
  cannot be copied back into a list, so the parameter carries it; `translateClosureInferring`
  turns each into a row and translates again. -/
  wantedCargs : Array (Name × Nat × String) := #[]
  /-- Every place a carrier had to be turned back into the Lean list, as `<site>`. Each one is
  an O(depth) copy; the report prints them so a missing `carg` row is visible rather than
  silently slow. -/
  toLists : Array String := #[]
  /-- Every name `fresh` handed out in this pass: the binders of the declaration. -/
  binders : Array String := #[]
  /-- The unqualified names this pass left free in the body, in order of first use: generated
  declarations, hand functions of the prelude, the names of builtin forms. A binder that took
  one of them would capture the reference, so `translateDecl` names the binders again. -/
  freeRefs : Array String := #[]
  /-- The declarations of a used artifact this body calls (`TCtx.links`), in order of first call:
  written by that artifact's module, never called here, so the walk never translates them. -/
  links : Array Name := #[]

/-- A declaration another artifact lowers, as an artifact that uses it writes it: that
artifact's module and the binding's OCaml name there (`Eff_image`, `run_kit_program_to_val`). -/
structure Link where
  unit : String
  name : String
deriving Inhabited, BEq, Repr

/-- The binding's path: `Eff_image.run_kit_program_to_val`. -/
def Link.path (l : Link) : String := l.unit ++ "." ++ l.name

/-- What a translation reads: the environment constructors are looked up in, and the decided
OCaml names of the type constants whose short name is claimed twice (`TypeNames`). Both halves
are fixed for a whole run, so an annotation, a constructor and a type declaration can never
disagree about which Lean type an OCaml name means. -/
structure TCtx where
  env : Environment
  tn : TypeNames := {}
  /-- The `Extract Constant` table (`OCaml5.Lcnf.Externs`). -/
  ex : Externs := {}
  /-- The declarations the artifacts this one uses lower (`OCaml5.Lcnf.Gen`'s `--use`), by Lean
  name, the wrapper and its twin alike: a call to one is that artifact's binding (`Link.path`).
  Empty for a run that uses no artifact. -/
  links : Std.HashMap Name Link := {}

/-- The translation monad: the context above, the state above. -/
abbrev TM := ReaderT TCtx (StateM St)

/-- The environment. -/
def readEnv : TM Environment := return (← read).env
/-- The decided type-name map. -/
def readTypeNames : TM TypeNames := return (← read).tn
/-- The extern table. -/
def readExterns : TM Externs := return (← read).ex

/-- The unqualified names the translator's own forms leave free: the pair projections of
`letValueExpr`. A natural's literal is qualified (`natLiteral`), so it leaves none. -/
def translatorNames : List String := ["fst", "snd"]

/-- The names no source binder of a declaration may take: the builtin table's
(`reservedNames`, computed from the rows), the translator's own, and the eta binders of the
run's extern table. -/
def reservedFor (ex : Externs) : List String :=
  (reservedNames ++ translatorNames ++ ex.etaBinders).eraseDups

/-- A unique OCaml name from a base. Every binder of a declaration comes from here. -/
def fresh (base : String) : TM String := do
  let s ← get
  match s.used[base]? with
  | none =>
    set { s with used := s.used.insert base 0, binders := s.binders.push base }
    return base
  | some k =>
    let mut k := k + 1
    while s.used.contains s!"{base}_{k}" do k := k + 1
    let name := s!"{base}_{k}"
    set { s with used := (s.used.insert base k).insert name 0, binders := s.binders.push name }
    return name

/-- Record names that the body leaves free. A qualified name is not recorded: no value binder
can hide it. -/
def noteFree (ns : List String) : TM Unit :=
  modify fun s =>
    let refs := ns.foldl (init := s.freeRefs) fun acc n =>
      if isQualified n || acc.contains n then acc else acc.push n
    { s with freeRefs := refs }

/-- Record the head of an extern row or of a carrier operation: free in the body, as any name
is, and kept apart as the name of a hand function. -/
def noteExternHead (f : ExternFn) : TM Unit := do
  noteFree f.headNames
  modify fun s =>
    let heads := f.headNames.foldl (init := s.externHeads) fun acc n =>
      if acc.contains n then acc else acc.push n
    { s with externHeads := heads }

/-- Bind a free variable to a fresh OCaml name. -/
def bindVar (id : FVarId) (n : Name) (type : Lean.Expr) : TM String := do
  let name ← fresh (localName n)
  modify fun s => { s with names := s.names.insert id name, types := s.types.insert id type }
  return name

/-- The OCaml name of a bound free variable. -/
def nameOf (id : FVarId) : TM String := do
  return (← get).names.getD id s!"_unbound_{id.name}"

def todo (msg : String) : TM Unit :=
  modify fun s => { s with todos := s.todos.push msg }

def noteCall (n : Name) : TM Unit :=
  modify fun s => { s with calls := if s.calls.contains n then s.calls else s.calls.push n }

/-- A call to a declaration a used artifact lowers: linked, not called (`St.links`). -/
def noteLink (n : Name) : TM Unit :=
  modify fun s => { s with links := if s.links.contains n then s.links else s.links.push n }

def noteReal (n : Name) : TM Unit :=
  modify fun s => { s with realTypes := if s.realTypes.contains n then s.realTypes else s.realTypes.push n }

def noteMentioned (ns : Array Name) : TM Unit :=
  modify fun s => { s with mentioned := ns.foldl (fun acc n => if acc.contains n then acc else acc.push n) s.mentioned }

/-- The binder names of a constructor's fields, from its type. -/
def ctorFieldNames (ci : ConstructorVal) : Array Name :=
  go (ci.numParams + ci.numFields) ci.type #[] |>.extract ci.numParams (ci.numParams + ci.numFields)
where
  go : Nat → Lean.Expr → Array Name → Array Name
    | 0, _, acc => acc
    | k + 1, .forallE n _ b _, acc => go k b (acc.push n)
    | _, _, acc => acc

/-- The projection function of a structure's field, by the field's position among all its fields
(the index `LetValue.proj` carries). -/
def projectionFn? (env : Environment) (typeName : Name) (i : Nat) : Option Name :=
  (getStructureInfo? env typeName).bind fun info => info.fieldNames[i]?.map (typeName ++ ·)

/-- Who lowers a constructor or a projection function of a type the type table spells natively.
Such a type has no declared record or variant, so one of these owns each of its constructors and
projections, or the route refuses it by name. -/
inductive NativeOwner where
  /-- A row of the builtin table: its form (`Int.ofNat`, `Array.mk`, `UInt8.toBitVec`). -/
  | row (b : Builtin)
  /-- One of OCaml's own constructors (`OCaml5.Lcnf.Native`). -/
  | datatype
  /-- A transparent structure's constructor or projection: the one relevant field itself
  (`transparentStructures`). -/
  | field

/-- **The owner of a constructor or projection function** `n` of the natively spelled type
`typeName`, in that order: its row, OCaml's datatype, the transparent field. `none` is refused by
name (`ctorApp`, `letValueExpr`). The constructor census reads the same function
(`Test/Audit/ConstructorOwners.lean`), so what it checks is what the translator does. -/
def nativeOwner? (typeName n : Name) : Option NativeOwner :=
  match builtin? n with
  | some b => some (.row b)
  | none =>
    if (Native.find? n).isSome then some .datatype
    else if transparentStructures.contains typeName then some .field
    else none

/-- The `reduceArity` wrapper shape: `let _x := f._redArg …; return _x`. -/
def redArgTarget? (d : LCNF.Decl .pure) : Option Name :=
  match d.value with
  | .code (.let decl (.return r)) =>
    match decl.value with
    | .const callName _ _ =>
      if callName == d.name ++ `_redArg && r == decl.fvarId then some callName else none
    | _ => none
  | _ => none

/-- When `n` is a `reduceArity` wrapper, the indices of the parameters its `_redArg` twin
kept — read off the wrapper's own body, exactly as `ToMono.argsToMonoRedArg` does — so that
a call to `n` (an unsaturated one, which is the only kind mono code makes) passes the twin
the arguments it takes. Pure: `monoExt` is read through `getDeclCore?`. -/
def wrapperKeep? (env : Environment) (n : Name) : Option (Array Nat) := do
  let d ← getDeclCore? env monoExt n
  let _ ← redArgTarget? d
  let .code (.let decl _) := d.value | none
  let .const _ _ callArgs := decl.value | none
  let keep := callArgs.filterMap fun
    | .fvar id => d.params.findIdx? (·.fvarId == id)
    | _ => none
  return keep

/-- The wrapper's own parameters, when `n` is a `reduceArity` wrapper: what an unsaturated
reference to `n` must be eta-expanded back to. -/
def wrapperParams? (env : Environment) (n : Name) : Option (Array (LCNF.Param .pure)) := do
  let d ← getDeclCore? env monoExt n
  let _ ← redArgTarget? d
  return d.params

/-- `(_, …, _) t` for an inductive, as an annotation. -/
def tyOfInd (ex : Externs) (tn : TypeNames) (env : Environment) (ind : Name) : Ml.Ty :=
  let params := match env.find? ind with
    | some (.inductInfo info) =>
      List.replicate (typeParameterWidth env ind info.numParams info.type) Ml.Ty.anon
    | _ => []
  match ex.tys[ind]? with
  | some chain => applyChain chain params
  | none => .con (OCaml5.Lcnf.typeNameIn tn ind) params

/-! ## Arguments and values -/

/-- A relevant argument, or `none` for an erased one. -/
def argExpr? : Arg .pure → TM (Option Ml.Expr)
  | .erased => return none
  | .type _ => return none
  | .fvar id => return some (.var (← nameOf id))

/-- An argument in a position that must be filled: erased becomes `()`. -/
def argExpr (a : Arg .pure) : TM Ml.Expr := do
  return (← argExpr? a).getD .unit

/-- A value that needs no evaluation: a variable or a literal. -/
def isAtom : Ml.Expr → Bool
  | .var _ | .int _ | .str _ | .bool _ | .unit => true
  | _ => false

/-- Apply a builtin row to its relevant arguments. An argument that is not an atom is a carrier
turned back into its list (`useAsList`). It stays in place only where the form evaluates it
exactly once: a `strict` form with every argument present. Anywhere else it is bound first,
under a fresh name and in the order Lean wrote the arguments, so that an inline form
substitutes a value and an eta-expansion closes over one. -/
def applyBuiltin (b : Builtin) (args : List Ml.Expr) : TM Ml.Expr := do
  noteFree b.form.freeNames
  if args.all isAtom || (b.form.strict && args.length ≥ b.arity) then return b.apply args
  let mut lets : List (String × Ml.Expr) := []
  let mut atoms : List Ml.Expr := []
  for a in args do
    if isAtom a then atoms := atoms ++ [a]
    else
      let x ← fresh "_arg"
      lets := lets ++ [(x, a)]
      atoms := atoms ++ [.var x]
  return lets.foldr (fun (x, v) body => .letIn x v body) (b.apply atoms)

/-! ## Carriers

A `field` extern row changes a field's *type*, so the value read out of it is no longer the
Lean list: it is the carrier. `carrier` tracks which local variables hold one, and three
rules follow — the operations Lean applies to the list become the carrier's own (`x ++ [i]`
is `snoc`), a position that needs the list gets `to_list`, and a position that is itself the
carrier (another `field` row, a `carg` parameter, an extern row's argument, a join point)
gets the value raw. A rule that is wrong is an `ocamlopt` type error, never silence: that is
the same argument the `field` rows themselves rest on (lane G, G-1). -/

/-- The carrier a variable holds, if it holds one. -/
def carrierOfId? (id : FVarId) : TM (Option String) := return (← get).carrier[id]?

/-- The carrier an argument holds. -/
def argCarrier? : Arg .pure → TM (Option String)
  | .fvar id => carrierOfId? id
  | _ => return none

/-- Note that a variable holds a carrier. -/
def setCarrier (id : FVarId) (c : String) : TM Unit :=
  modify fun s => { s with carrier := s.carrier.insert id c }

/-- Note the carriers a jump or a local call hands to the parameters of `f`. -/
def noteLocalArgs (f : FVarId) (args : Array (Arg .pure)) : TM Unit := do
  let some ps := (← get).localParams[f]? | return
  for i in [:args.size] do
    if let some c ← argCarrier? args[i]! then
      if let some p := ps[i]? then
        modify fun s =>
          { s with localWanted := if s.localWanted.contains (p, c) then s.localWanted
                                  else s.localWanted.push (p, c) }

/-- One operation of a carrier, applied; `none` when the table has no row for it. -/
def carrierOp? (c op : String) (args : List Ml.Expr) : TM (Option Ml.Expr) := do
  let ex ← readExterns
  match ex.op? c op with
  | none => return none
  | some f =>
    let deps := f.literals
    noteExternHead f
    modify fun s =>
      { s with usedOps := if s.usedOps.contains s!"{c}#{op}" then s.usedOps
                          else s.usedOps.push s!"{c}#{op}",
               externDeps := deps.foldl (fun a d => if a.contains d then a else a.push d)
                               s.externDeps }
    return some (f.build args)

/-- A carrier back as the Lean list, for a position that is not a carrier position. Every one
of these is an O(depth) copy and every one is reported. -/
def useAsList (site : String) (c : String) (e : Ml.Expr) : TM Ml.Expr := do
  modify fun s => { s with toLists := s.toLists.push s!"{site} [{c}]" }
  match ← carrierOp? c "to_list" [e] with
  | some e' => return e'
  | none =>
    todo s!"carrier {c} has no `to_list` op row, needed at {site}"
    return e

/-- An argument of a *generated* callee: raw when the callee's `carg` row says that parameter
carries the carrier, `to_list` otherwise. -/
def argFor (g : Name) (i : Nat) (a : Arg .pure) : TM Ml.Expr := do
  let e ← argExpr a
  match ← argCarrier? a with
  | none => return e
  | some c =>
    let ex ← readExterns
    if ex.cargAt? g i == some c then return e
    else if (ex.op? c "to_list").isNone && (ex.cargAt? g i).isNone then
      -- no way back to the list: the callee's parameter is the carrier (inferred)
      modify fun s =>
        { s with wantedCargs := if s.wantedCargs.contains (g, i, c) then s.wantedCargs
                                else s.wantedCargs.push (g, i, c) }
      return e
    else useAsList s!"{g} #{i}" c e

/-- Every argument of a generated callee, by position. -/
def argsFor (g : Name) (as : List (Arg .pure)) : TM (List Ml.Expr) := do
  let mut out : List Ml.Expr := []
  let mut i := 0
  for a in as do
    out := out ++ [← argFor g i a]
    i := i + 1
  return out

/-- A constructor application. -/
def ctorApp (ci : ConstructorVal) (args : Array (Arg .pure)) : TM Ml.Expr := do
  let ex ← readExterns
  let env ← readEnv
  let fieldArgs := args.extract ci.numParams args.size
  let fnames := ctorFieldNames ci
  -- a relevant field takes the carrier raw iff a `field` row gives that field this carrier
  let mut rel : List Ml.Expr := []
  let mut named : List (String × Ml.Expr) := []
  for a in fieldArgs, fn in fnames do
    if let some e ← argExpr? a then
      let e ← match ← argCarrier? a with
        | none =>
          match ex.fieldCarrierIn? env ci.induct fn.toString, a with
          | some c, .fvar id =>
            match (← get).listLit[id]? with
            | some none => pure ((← carrierOp? c "empty" []).getD e)
            | _ => pure e
          | _, _ => pure e
        | some c =>
          if ex.fieldCarrierIn? env ci.induct fn.toString == some c then pure e
          else useAsList s!"{ci.name}.{fn}" c e
      rel := rel ++ [e]
      named := named ++ [(fieldNameIn (← readTypeNames) ci.induct fn.toString, e)]
  -- A type the type table spells natively has no declared record or variant: its constructor
  -- is its owner's form (`nativeOwner?`), or it is refused by name, never built as a record of a
  -- type `ocamlopt` does not know (`ByteArray.mk` was, until its row).
  if isBuiltinType ci.induct then
    let owner := nativeOwner? ci.induct ci.name
    if let some (.row b) := owner then return ← applyBuiltin b rel
    let form? : Option Ml.Expr := match owner with
      | some (.row _) => none
      | some .datatype => Native.expression ci.name rel
      | some .field => match rel with
        | [x] => some x
        | _ => none
      | none => none
    match form? with
    | some e => return e
    | none =>
      let reason := s!"{ci.name}: a constructor of {ci.induct}, which the type table spells natively, has no form"
      todo reason
      return .hole reason (.assertE (.bool false))
  else
    let env ← readEnv
    noteReal ci.induct
    if isStructure env ci.induct then
      -- every field erased: the type is the abbreviation `unit` (`Types.lean`), the value `()`
      if named.isEmpty then return .unit
      return .annot (.record named) (tyOfInd (← readExterns) (← readTypeNames) env ci.induct)
    else
      return .ctor (OCaml5.Lcnf.ctorNameIn (← readTypeNames) ci.induct (shortName ci.name)) rel

/-- Whether a `let` binds a list literal, and which: `some none` is `[]`, `some (some e)` is
the one-element `[e]`. It is the difference between `snoc` and `append` (`p.path ++ [i]` is
three LCNF lets: `nil`, `cons i nil`, `append path that`). -/
def listFact? (v : LetValue .pure) : TM (Option (Option Ml.Expr)) := do
  match v with
  | .const n _ args =>
    -- `[]`, and the empty accumulator the tail-recursion transform writes as an `Array`
    -- (`List.takeTR.go l l n #[]`; the type row of `Array` reads it as `list`)
    if n == ``List.nil || n == ``Array.mkEmpty || n == ``Array.emptyWithCapacity
       || n == ``Array.empty then return some none
    else if n == ``List.cons then
      match args.toList.drop 1 with
      | [h, .fvar t] =>
        match (← get).listLit[t]? with
        | some none => return some (some (← argExpr h))
        | _ => return none
      | _ => return none
    else return none
  | _ => return none

/-- An argument in a position that needs the Lean list. -/
def argAsList (site : String) (a : Arg .pure) : TM (Option Ml.Expr) := do
  match ← argExpr? a with
  | none => return none
  | some e =>
    match ← argCarrier? a with
    | none => return some e
    | some c => return some (← useAsList site c e)

/-- The relevant (non-erased) arguments of a call, as the variables they are. -/
private def relIds (args : Array (Arg .pure)) : List FVarId :=
  args.toList.filterMap fun | .fvar id => some id | _ => none

private def varOf (id : FVarId) : TM Ml.Expr := return .var (← nameOf id)

/-- The Lean list operation `n`, applied to a value that is a **carrier**, as the carrier's
own operation. This is the second half of the seam (`docs/research/
2026-09-08-engine-prof-chain.md` §5.2, gap 2): a `fn` row can rename a function, but
`p.path ++ [i]` is written *inline* in nine declarations that must stay generated, so the
table cannot reach it and this rule must.

`x ++ [i]` is `snoc`, `x ++ ys` is `append`, `x ++ []` is `x`; `List.length`, `env[i]?`
(`List.get?Internal`) and `List.take` (as the mono phase writes it, `List.takeTR.go l l n []`)
are the carrier's own. Anything else falls through and the value is turned back into the list,
which is correct and slow, and is reported. -/
def carrierRewrite? (n : Name) (args : Array (Arg .pure)) :
    TM (Option (Ml.Expr × Option String)) := do
  let base := stripRedArg n
  let s := base.toString
  let ids := relIds args
  let st ← get
  match ids with
  | [x, y] =>
    if base == ``List.append || base == ``List.appendTR then
      match ← carrierOfId? x with
      | none => return none
      | some c =>
        let xe ← varOf x
        match st.listLit[y]? with
        | some none => return some (xe, some c)
        | some (some e) => return (← carrierOp? c "snoc" [xe, e]).map (·, some c)
        | none => return (← carrierOp? c "append" [xe, ← varOf y]).map (·, some c)
    else if s.endsWith "List.get?Internal" || s.endsWith "List.get?"
         || s.endsWith "List.getElem?" then
      match ← carrierOfId? x with
      | none => return none
      | some c => return (← carrierOp? c "get" [← varOf x, ← varOf y]).map (·, none)
    else if s.endsWith "List.take" || s.endsWith "List.takeTR" then
      -- Lean takes the count first
      match ← carrierOfId? y with
      | none => return none
      | some c => return (← carrierOp? c "take" [← varOf y, ← varOf x]).map (·, some c)
    else return none
  | [x] =>
    if base == ``List.length || base == ``List.lengthTR then
      match ← carrierOfId? x with
      | none => return none
      | some c => return (← carrierOp? c "length" [← varOf x]).map (·, none)
    else return none
  | [l, xs, k, acc] =>
    -- `List.take n l` after the tail-recursion transform: `takeTR.go l l n #[]`. Only that
    -- shape is the carrier's `take`; any other is left alone (and then typed wrong, loudly).
    if s.endsWith "List.takeTR.go" then
      match ← carrierOfId? l with
      | none => return none
      | some c =>
        if xs != l then return none
        match st.listLit[acc]? with
        | some none => return (← carrierOp? c "take" [← varOf l, ← varOf k]).map (·, some c)
        | _ => return none
    else return none
  | _ => return none

/-- The type of a constructor's field in a value of type `owner`. The compiler writes `lcAny` for a
field whose type is one of the type's parameters (`fst` of a `Prod A B`), so this reads it off the
constructor's own type, at `owner`'s arguments. -/
def fieldType (ci : ConstructorVal) (owner : Lean.Expr) (field : Nat) : Lean.Expr := Id.run do
  let mut type := ci.type
  for given in owner.getAppArgs.toList.take ci.numParams ++ List.replicate field (mkConst ``lcErased) do
    if let .forallE _ _ rest _ := type then type := rest.instantiate1 given
  return if let .forallE _ domain _ _ := type then domain else mkConst ``lcAny

/-- `getObjTagNat x`, the number of `x`'s constructor, which Lean reads off the object's tag (since
4.36). OCaml tags the constructors that take arguments apart from those that take none, so its tag
is another number. The match on `x`'s type gives Lean's. A variable whose type is not known, or one
that OCaml cannot match, is refused. -/
def ctorIndex (declName : Name) (x : FVarId) : TM Ml.Expr := do
  let env ← readEnv
  let owner? := (← get).types[x]?.bind (·.getAppFn.constName?)
  let matchable (type : Name) := !isBuiltinType type || Native.matchable type
  match owner?.filter matchable |>.bind env.find? with
  | some (.inductInfo info) =>
    let tn ← readTypeNames
    let native := Native.owns info.name
    unless native do noteReal info.name
    let type := tyOfInd (← readExterns) tn env info.name
    let scrut := Ml.Expr.var (← nameOf x)
    let arm (ctor : Name) (index : Nat) : Ml.Pat × Ml.Expr :=
      let fields := match env.find? ctor with
        | some (.ctorInfo ci) => ci.numFields
        | _ => 0
      let written := Ml.Pat.ctor (OCaml5.Lcnf.ctorNameIn tn info.name (shortName ctor))
        (if fields == 0 then [] else [.wild])
      ((Native.pattern ctor (List.replicate fields .wild)).getD written, natLiteral index)
    return .matchE (if native then scrut else .annot scrut type)
      (info.ctors.zipIdx.map fun (ctor, index) => arm ctor index)
  | _ =>
    let reason := s!"{declName}: the constructor index of a variable of type {owner?}"
    todo reason
    return .hole reason (.assertE (.bool false))

/-- A `LetValue`, and the carrier its value holds when it holds one. -/
def letValueExpr (declName : Name) (v : LetValue .pure) : TM (Ml.Expr × Option String) := do
  match v with
  -- A `Nat` literal is the `Nat` row's literal (`natLiteral`, the one owner of its spelling).
  | .lit (.nat n) => return (natLiteral n, none)
  | .lit (.str s) => return (.str s, none)
  | .lit (.uint8 n) => return (.int n.toNat, none)
  | .lit (.uint16 n) => return (.int n.toNat, none)
  | .lit (.uint32 n) => return (.int n.toNat, none)
  -- A `UInt64` is its natural below 2^64 (the float frame's bits), `Z.t` as a `Nat` is.
  | .lit (.uint64 n) => return (natLiteral n.toNat, none)
  -- A `USize` is the target's `int` index: a literal past it is refused at generation.
  | .lit (.usize n) =>
    if n.toNat < 4611686018427387904 then return (.int n.toNat, none)
    else do
      todo s!"{declName}: USize literal {n.toNat} exceeds the target's index capacity"
      return (.unit, none)
  | .erased => return (.unit, none)
  | .proj typeName i s =>
    let env ← readEnv
    let sv := Ml.Expr.var (← nameOf s)
    -- A type the type table spells natively has no declared record to read a field of. Its
    -- projection is its projection function's row (`Prod.fst`, `String.toByteArray`,
    -- `Array.toList`), or, for a transparent structure, the value itself; any other is refused.
    if isBuiltinType typeName then
      match (projectionFn? env typeName i).bind (nativeOwner? typeName) with
      | some (.row b) => return (← applyBuiltin b [sv], none)
      | some .field => return (sv, none)
      | _ =>
        let reason := s!"{declName}: projection {i} of {typeName}, which the type table spells natively, has no form"
        todo reason
        return (.hole reason (.assertE (.bool false)), none)
    else
      let ctor? := match env.find? typeName with
        | some (.inductInfo info) =>
          match info.ctors with
          | [c] => match env.find? c with
            | some (.ctorInfo ci) => some ci
            | _ => none
          | _ => none
        | _ => none
      match ctor? with
      | some ci =>
        if isStructure env typeName then
          let names := ctorFieldNames ci
          noteReal typeName
          let fld := (names[i]?.getD (Name.mkSimple s!"_{i}")).toString
          -- reading a `field`-row field is where a carrier enters a declaration
          return (.field sv (fieldNameIn (← readTypeNames) typeName fld),
            (← readExterns).fieldCarrierIn? env typeName fld)
        else
          todo s!"{declName}: proj on {typeName} #{i} (a single-constructor inductive that is not a structure)"
          return (.hole s!"proj {typeName} #{i}" (.assertE (.bool false)), none)
      | none =>
        todo s!"{declName}: proj on {typeName} #{i} (not a structure)"
        return (.hole s!"proj {typeName} #{i}" (.assertE (.bool false)), none)
  | .fvar f args =>
    let fv := Ml.Expr.var (← nameOf f)
    -- a rename carries the carrier with it; a local call (a join point) takes it raw, and
    -- OCaml infers the join point's parameter type from the call
    if args.isEmpty then return (fv, ← carrierOfId? f)
    noteLocalArgs f args
    return (.app fv (← args.toList.mapM argExpr), none)
  | .const ``getObjTagNat _ #[_, .fvar x] => return (← ctorIndex declName x, none)
  | .const n _ args =>
    let env ← readEnv
    -- `Extract Constant`: the row wins over the constructor rule and over `builtin?`, so a
    -- carrier's own constructor (`Dispatcher.mk`, `MemoMap.mk`) can be re-spelled too. Erased
    -- arguments — the type parameters among them — are dropped, as they are for a builtin.
    -- A row takes a carrier argument RAW: the hand body is written against the signature.
    let exx ← readExterns
    match exx.fnRow? n with
    | some (key, f) =>
      let deps := f.literals
      noteExternHead f
      modify fun s =>
        { s with usedExterns := if s.usedExterns.contains key then s.usedExterns
                                else s.usedExterns.push key,
                 externDeps := deps.foldl (fun a d => if a.contains d then a else a.push d)
                                 s.externDeps }
      return (f.apply (← args.toList.filterMapM argExpr?), none)
    | none =>
    -- a Lean list operation applied to a carrier is the carrier's own operation
    match ← carrierRewrite? n args with
    | some r => return r
    | none =>
    match env.find? n with
    | some (.ctorInfo ci) =>
      -- a constructor of a type with a native spelling takes its row's form (`Int.ofNat`,
      -- `Int.negSucc`: `Int` is `int`, which has no constructor)
      match builtin? n with
      | some b =>
        let as ← args.toList.filterMapM (argAsList s!"{declName}: builtin {n}")
        return (← applyBuiltin b as, none)
      | none => return (← ctorApp ci args, none)
    | _ =>
      match builtin? n with
      | some b =>
        let as ← args.toList.filterMapM (argAsList s!"{declName}: builtin {n}")
        return (← applyBuiltin b as, none)
      | none =>
        -- A declaration a used artifact lowers is that artifact's binding, written by its module
        -- (`TCtx.links`): linked, not called, so the walk never lowers it here. A qualified name
        -- is no free reference: no binder can hide it.
        let g ← match (← read).links[n]? with
          | some l => do
            noteLink n
            pure (Ml.Expr.var l.path)
          | none => do
            noteCall n
            noteFree [globalName n]
            pure (Ml.Expr.var (globalName n))
        -- A wrapper is called under its twin's name, so the call passes the twin exactly the
        -- parameters the wrapper kept. When the reference is *unsaturated* — mono LCNF passes
        -- `Effect4.Machine.finExit` itself as an argument of type `FinName → Exit → Exit`, and
        -- the twin `finExit._redArg` takes only the `FinName` — the twin has the wrong arity at
        -- that position, so it is eta-expanded back to the wrapper's: the missing relevant
        -- parameters become `fun` binders, the missing erased ones `()`, and the ones the twin
        -- kept are handed on. (`api_gen.ml:5036`, `ScopeStore.addFinalizer`'s `run`.)
        match wrapperKeep? env n with
        | none =>
          if args.isEmpty then return (g, none)
          -- an application at erased arguments only is a type instantiation; bound by a `let`,
          -- OCaml's value restriction keeps it monomorphic, so a callback used at several
          -- types (`Node.addresses`' fold, S3's host probe) refuses. Over the callee's
          -- remaining parameters it is eta-expanded: a syntactic function, which OCaml
          -- generalizes.
          if args.all (· matches .erased) then
            if let some d := getDeclCore? env monoExt n then
              if args.size < d.params.size then
                let mut binders : List String := []
                let mut full : List Ml.Expr := args.toList.map fun _ => .unit
                for p in d.params.extract args.size d.params.size do
                  if p.type.isErased then full := full ++ [.unit]
                  else
                    let b ← fresh "_eta"
                    binders := binders ++ [b]
                    full := full ++ [.var b]
                if !binders.isEmpty then return (.fn binders (.app g full), none)
          return (.app g (← argsFor n args.toList), none)
        | some keep =>
          let wparams := (wrapperParams? env n).getD #[]
          if args.size ≥ wparams.size then
            let kept := keep.filterMap fun i => args[i]?
            let extra := args.toList.drop wparams.size
            let allKept := kept.toList ++ extra
            if allKept.isEmpty then return (g, none)
            return (.app g (← argsFor n allKept), none)
          -- eta-expand: one OCaml binder per missing relevant parameter, `()` per erased one
          let mut binders : List String := []
          let mut extra : Std.HashMap Nat Ml.Expr := {}
          for i in [args.size:wparams.size] do
            if wparams[i]!.type.isErased then
              extra := extra.insert i .unit
            else
              let b ← fresh "_eta"
              binders := binders ++ [b]
              extra := extra.insert i (.var b)
          let mut kept : List Ml.Expr := []
          for i in keep do
            if h : i < args.size then kept := kept ++ [← argExpr args[i]]
            else kept := kept ++ [extra.getD i .unit]
          let body := if kept.isEmpty then g else .app g kept
          if binders.isEmpty then return (body, none)
          return (.fn binders body, none)

/-! ## Patterns -/

/-- The pattern of a `cases` alternative, binding the parameters the arm uses. -/
def altPat (owner : Lean.Expr) (ctor : Name) (ps : Array (LCNF.Param .pure))
    (usedVars : FVarIdHashSet) : TM Ml.Pat := do
  let env ← readEnv
  let typeOf (p : LCNF.Param .pure) (field : Nat) : Lean.Expr :=
    match p.type.isConstOf ``lcAny, env.find? ctor with
    | true, some (.ctorInfo ci) => fieldType ci owner field
    | _, _ => p.type
  -- bind (only) the used, relevant parameters
  let mut pats : Array (Option Ml.Pat) := #[]
  for p in ps, field in [0:ps.size] do
    if p.type.isErased then
      pats := pats.push none
    else if usedVars.contains p.fvarId then
      pats := pats.push (some (.var (← bindVar p.fvarId p.binderName (typeOf p field))))
    else
      pats := pats.push (some .wild)
  let rel := pats.toList.filterMap id
  if let some native := Native.pattern ctor rel then return native
  match env.find? ctor with
  | some (.ctorInfo ci) =>
    -- a transparent structure's pattern is its one relevant field's
    if transparentStructures.contains ci.induct then
      if let [p] := rel then return p
    noteReal ci.induct
    if isStructure env ci.induct then
      let names := ctorFieldNames ci
      let ex ← readExterns
      let mut fields : List (String × Ml.Pat) := []
      let mut omitted := false
      for p? in pats, n in names, p in ps do
        -- binding a `field`-row field is the other place a carrier enters a declaration
        if let some c := ex.fieldCarrierIn? env ci.induct n.toString then
          if p? matches some (.var _) then setCarrier p.fvarId c
        match p? with
        | some (.var v) => fields := fields ++ [(fieldNameIn (← readTypeNames) ci.induct n.toString, .var v)]
        | some _ => omitted := true
        | none => pure ()
      if fields.isEmpty then return .wild
      return if omitted then .recordOpen fields else .record fields
    else
      return .ctor (OCaml5.Lcnf.ctorNameIn (← readTypeNames) ci.induct (shortName ctor)) rel
  | _ =>
    todo s!"alternative on unknown constructor {ctor}"
    return .wild

/-! ## Code -/

mutual

/-- A `Code` in tail position. -/
partial def code (declName : Name) (c : Code .pure) : TM Ml.Expr := do
  match c with
  | .let decl k =>
    let (v, carr?) ← letValueExpr declName decl.value
    let lit? ← listFact? decl.value
    let x ← bindVar decl.fvarId decl.binderName decl.type
    if let some c := carr? then setCarrier decl.fvarId c
    if let some f := lit? then
      modify fun s => { s with listLit := s.listLit.insert decl.fvarId f }
    let body ← code declName k
    -- LCNF names every intermediate result, including a returned result. OCaml can
    -- return that expression directly: no substitution, duplication, or reordering.
    -- Translate the continuation first so all carrier and name checks still run.
    match body with
    | .var y => return if x == y then v else .letIn x v body
    | _ => return .letIn x v body
  | .fun decl k => localFun declName decl k
  | .jp decl k => localFun declName decl k (join := true)
  | .jmp j args =>
    let jv := Ml.Expr.var (← nameOf j)
    if args.isEmpty then return .app jv [.unit]
    noteLocalArgs j args
    return .app jv (← args.toList.mapM argExpr)
  | .return x => return .var (← nameOf x)
  | .unreach _ => return .assertE (.bool false)
  | .cases cs =>
    -- A type the type table spells natively is matched only where OCaml can: by OCaml's own
    -- constructors (`Native.matchable`), or as a transparent structure's one field. Lean's
    -- compiler takes every other apart through its projections (`Int` and `Nat` by comparison,
    -- `String` by its bytes), so a `cases` on one is refused by name, never matched against a
    -- variant `ocamlopt` does not know.
    if isBuiltinType cs.typeName && !Native.matchable cs.typeName &&
        !transparentStructures.contains cs.typeName then
      let reason := s!"{declName}: cases on {cs.typeName}, which the type table spells natively and OCaml cannot match"
      todo reason
      return .hole reason (.assertE (.bool false))
    let d ← nameOf cs.discr
    if cs.typeName == ``Bool then
      let mut t? : Option Ml.Expr := none
      let mut f? : Option Ml.Expr := none
      let mut dflt? : Option Ml.Expr := none
      for alt in cs.alts do
        match alt with
        | .alt ``Bool.true _ k => t? := some (← code declName k)
        | .alt ``Bool.false _ k => f? := some (← code declName k)
        | .alt _ _ k => dflt? := some (← code declName k)
        | .default k => dflt? := some (← code declName k)
      match t?.orElse (fun _ => dflt?), f?.orElse (fun _ => dflt?) with
      | some t, some f => return .ifThen (.var d) t f
      | _, _ =>
        todo s!"{declName}: cases on Bool with a missing arm"
        return .hole "cases on Bool with a missing arm" (.assertE (.bool false))
    else
      let env ← readEnv
      let tn ← readTypeNames
      let exx ← readExterns
      let transparent := transparentStructures.contains cs.typeName
      let scrut : Ml.Expr :=
        if Native.owns cs.typeName || transparent then .var d
        else .annot (.var d) (tyOfInd exx tn env cs.typeName)
      unless Native.owns cs.typeName || transparent do noteReal cs.typeName
      let mut arms : List (Ml.Pat × Ml.Expr) := []
      for alt in cs.alts do
        match alt with
        | .default k => arms := arms ++ [(.wild, ← code declName k)]
        | .alt ctor ps k =>
          let pat ← altPat ((← get).types.getD cs.discr (mkConst cs.typeName)) ctor ps k.collectUsed
          arms := arms ++ [(pat, ← code declName k)]
      -- LCNF drops an alternative it proves unreachable (a decidable equality, after the two
      -- constructor indices compare equal, keeps one arm). The match states it: a last arm
      -- that fails, where OCaml would insert the same failure and warn of a partial match.
      let kept := (cs.alts.filter fun alt => alt matches .alt ..).size
      let total := match env.find? cs.typeName with
        | some (.inductInfo info) => info.ctors.length
        | _ => kept
      if !(cs.alts.any fun alt => alt matches .default _) && kept < total then
        arms := arms ++ [(.wild, .assertE (.bool false))]
      return .matchE scrut arms

/-- A local function or join point, then the rest. A join point (`join`) is
`let[@local always] j = fun ps -> b in k`: LCNF keeps it out of its own body and jumps to it in
tail position with every argument (`Lean.Compiler.LCNF.Check.Pure.check`,
`Lean/Compiler/LCNF/Check.lean`), which is what OCaml compiles to a static jump. The attribute
makes warning 55 refuse one that is not. A join point is never `let rec`: one that named itself
would be `unbound-value` (`Ml.checkModule`). -/
partial def localFun (declName : Name) (decl : FunDecl .pure) (k : Code .pure)
    (join : Bool := false) : TM Ml.Expr := do
  let f ← bindVar decl.fvarId decl.binderName decl.type
  let ps ← decl.params.toList.mapM fun p => bindVar p.fvarId p.binderName p.type
  modify fun s => { s with localParams := s.localParams.insert decl.fvarId (decl.params.map (·.fvarId)) }
  for p in decl.params do
    if let some c := (← get).localSeeds[p.fvarId]? then setCarrier p.fvarId c
  let ps := if ps.isEmpty then ["()"] else ps
  let recursive := decl.value.collectUsed.contains decl.fvarId
  let body ← code declName decl.value
  let rest ← code declName k
  if join then return .letAttr "local always" f (.fn ps body) rest
  if recursive then return .letRec f ps body rest
  return .letIn f (.fn ps body) rest

end

/-! ## Declarations -/

/-- One translated definition. -/
structure Translated where
  /-- The Lean constant whose code was translated (a `_redArg` twin when there is one). -/
  leanName : Name
  /-- The Lean constant the OCaml name stands for (the wrapper when there is one). -/
  userName : Name
  ocamlName : String
  bind : Ml.Bind
  /-- Global constants called. -/
  callees : Array Name
  /-- OCaml names an extern row hands to a hand body: an emission-order dependency. -/
  externDeps : Array String := #[]
  /-- The unqualified names the body leaves free (`St.freeRefs`): what `hygieneProblems` holds
  the binders against. -/
  freeRefs : Array String := #[]
  /-- The unqualified heads of the extern rows and carrier operations the body calls
  (`St.externHeads`): names of hand functions, which no generated declaration may take. -/
  externHeads : Array String := #[]
  /-- The type constants the body constructs or destructs (`St.realTypes`): they need a full
  declaration in the unit that emits this declaration, or in a unit it includes. -/
  realTypes : Array Name := #[]
  /-- The type constants its annotations name (`St.mentioned`): they need at least a
  placeholder there. -/
  mentioned : Array Name := #[]
  /-- The LCNF signature, for the reader. -/
  signature : String
  recursive : Bool

instance : Inhabited Ml.Bind := ⟨{ name := "_", body := .unit }⟩
instance : Inhabited Translated :=
  ⟨{ leanName := .anonymous, userName := .anonymous, ocamlName := "_", bind := default,
     callees := #[], signature := "", recursive := false }⟩

/-- Translate one mono decl under an OCaml name. A call to a declaration of `links` is the used
artifact's binding (`TCtx.links`). -/
def translateDecl (env : Environment) (d : LCNF.Decl .pure) (userName : Name) (ocamlName : String)
    (tn : TypeNames := {}) (ex : Externs := {}) (links : Std.HashMap Name Link := {}) :
    Translated × St :=
  let act (reserved : List String) : TM Translated := do
    -- reserve the names the forms leave free, the eta binders, and what an earlier pass asked for
    modify fun s =>
      { s with used := (reservedFor ex ++ reserved).foldl (fun m n => m.insert n 0) s.used }
    let mut params : List (String × Option Ml.Ty) := []
    let mut i := 0
    for p in d.params do
      let x ← bindVar p.fvarId p.binderName p.type
      noteMentioned (monoTyConsts p.type)
      let t := monoTy env ex tn p.type
      -- a `carg` row: this parameter carries a carrier, not the list. It is what an
      -- inter-procedural analysis would infer (`blockExit`'s `env` is one because its callers
      -- pass one) and what the table states instead.
      let t ← match ex.cargChain? d.name i p.binderName.toString with
        | none => pure t
        | some chain => do
          setCarrier p.fvarId (chainKey chain)
          let ckey := (ex.cargRowKey? d.name).getD (stripRedArg d.name)
          modify fun s =>
            { s with usedCargs := if s.usedCargs.contains ckey then s.usedCargs
                                  else s.usedCargs.push ckey }
          pure (carrierAnnot chain t)
      params := params ++ [(x, if tyIsAnon t then none else some t)]
      i := i + 1
    -- the result type: the decl type with the parameters peeled off
    let mut rty := d.type
    for _ in [:d.params.size] do
      match rty with
      | .forallE _ _ b _ => rty := b
      | _ => pure ()
    noteMentioned (monoTyConsts rty)
    -- a declaration that takes a carrier may return one at a position no chain can spell
    -- (`Option (Prod (List Nat) (List Val))`), so its result annotation is dropped and OCaml
    -- infers it.
    let result := if (ex.carg? d.name).isSome then Ml.Ty.anon else monoTy env ex tn rty
    let body ← match d.value with
      | .code c => code d.name c
      | .extern _ => do
        todo s!"{d.name}: extern"
        pure (Ml.Expr.hole s!"extern {d.name}" (.assertE (.bool false)))
    let b : Ml.Bind := { name := ocamlName, params := params,
                         result := if tyIsAnon result then none else some result, body := body }
    let callees := (← get).calls
    let sig := s!"{d.name}{sketchParams d.params} : {sketchType rty}"
    -- Specialization can move a self-call into another helper while retaining the source flag.
    -- Only an actual free reference to this emitted binding needs a recursive singleton.
    return { leanName := d.name, userName := userName, ocamlName := ocamlName, bind := b,
             callees := callees, externDeps := (← get).externDeps,
             freeRefs := (← get).freeRefs, externHeads := (← get).externHeads,
             realTypes := (← get).realTypes, mentioned := (← get).mentioned, signature := sig,
             recursive := (← get).freeRefs.contains ocamlName }
  -- A join point is translated before the jumps to it, so which of its parameters are handed
  -- a carrier is known only after a pass: translate again with those parameters seeded until
  -- a pass finds nothing new. The variables are the declaration's own, so they are the same
  -- in every pass.
  --
  -- The names the body leaves free are known only after a pass too. When a binder took one of
  -- them, the reference would resolve to the binder, so the next pass reserves them all and
  -- names the binders around them. The free names do not depend on how a binder is spelled, so
  -- one more pass settles it.
  let run (seeds : Std.HashMap FVarId String) (reserved : List String) : Translated × St :=
    Id.run ((act reserved { env := env, tn := tn, ex := ex, links := links }).run { localSeeds := seeds })
  let captured (st : St) : Array String := st.binders.filter st.freeRefs.contains
  Id.run do
    let mut seeds : Std.HashMap FVarId String := {}
    let mut reserved : List String := []
    let mut out := run seeds reserved
    for _ in [:16] do
      let wanted := out.2.localWanted.filter fun (p, _) => !seeds.contains p
      let clash := !(captured out.2).isEmpty
      if wanted.isEmpty && !clash then break
      for (p, c) in wanted do seeds := seeds.insert p c
      if clash then reserved := out.2.freeRefs.toList
      out := run seeds reserved
    -- unreachable while `fresh` honours a reserved name; a refusal if it ever is not
    unless (captured out.2).isEmpty do
      let why := s!"{d.name}: a binder takes a name the body leaves free: {captured out.2}"
      out := (out.1, { out.2 with todos := out.2.todos.push why })
    return out

/-- What the closure produced. -/
structure Closure where
  decls : Array Translated := #[]
  /-- Callees left untranslated by the cap. -/
  frontier : Array Name := #[]
  /-- Callees with no mono decl (an `extern`, an `implemented_by`, a `noncomputable`). -/
  missing : Array Name := #[]
  /-- Wrappers referenced directly (an unsaturated call): the twin's arity may differ. -/
  wrapperRefs : Array Name := #[]
  realTypes : Array Name := #[]
  mentioned : Array Name := #[]
  /-- Constructs the translation has no rule for (`St.todos`). -/
  todos : Array String := #[]
  /-- `fn` extern rows a translated declaration actually hit (G10's ledger). -/
  usedExterns : Array FnKey := #[]
  /-- `ops` rows a rewrite used, as `<carrier>#<op>`. -/
  usedOps : Array String := #[]
  /-- `carg` rows a declaration used. -/
  usedCargs : Array Name := #[]
  /-- Carrier parameters the call sites ask for and no row states (`St.wantedCargs`). -/
  wantedCargs : Array (Name × Nat × String) := #[]
  /-- Every place a carrier was turned back into the Lean list. -/
  toLists : Array String := #[]
  /-- Where each later root group of the walk (`phases`) begins in `decls`: the index of its first
  declaration. The declarations before the first start are those the artifact's own roots reach,
  since the walk closes over them before any later group begins. -/
  phaseStarts : Array Nat := #[]
  /-- The declarations of a used artifact the walk reached (`TCtx.links`): a root it starts from
  and a callee a translated declaration links, each once. None is translated here. -/
  linked : Array Name := #[]

/-- Every refusal of the closure: the translation's. -/
def Closure.problems (c : Closure) : Array String := c.todos

private def pushNew (a : Array Name) (n : Name) : Array Name :=
  if a.contains n then a else a.push n

/-- How many declarations the artifact's own roots reach: the walk's first phase, every
declaration when there is no later one. -/
def Closure.ownCount (c : Closure) : Nat :=
  c.phaseStarts[0]?.getD c.decls.size

/-- The type constants a run of declarations needs, in the order the walk met them: those they
construct or destruct, then those their annotations name, gathered as `Closure.absorb` gathers
them, so the run of every declaration gives `Closure.realTypes` and `Closure.mentioned`. -/
def typesOfDecls (ds : Array Translated) : Array Name × Array Name :=
  ds.foldl (fun (real, named) t => (t.realTypes.foldl pushNew real, t.mentioned.foldl pushNew named))
    (#[], #[])

/-- One translated declaration and what its translation recorded, added to the closure. The
walk and `retranslate` both build a closure this way, so the two agree on every field. -/
private def Closure.absorb (c : Closure) (t : Translated) (st : St) : Closure :=
  { c with
    decls := c.decls.push t,
    realTypes := st.realTypes.foldl pushNew c.realTypes,
    mentioned := st.mentioned.foldl pushNew c.mentioned,
    usedExterns := st.usedExterns.foldl (fun a k => if a.contains k then a else a.push k) c.usedExterns,
    usedOps := st.usedOps.foldl (fun a o => if a.contains o then a else a.push o) c.usedOps,
    usedCargs := st.usedCargs.foldl pushNew c.usedCargs,
    wantedCargs := st.wantedCargs.foldl (fun a w => if a.contains w then a else a.push w) c.wantedCargs,
    toLists := c.toLists ++ st.toLists,
    todos := c.todos ++ st.todos,
    linked := st.links.foldl pushNew c.linked }

/-- Collect the translated closure and its original mono dependency graph. Intermediate
carrier-inference rounds stay private; only the final checked closure is returned publicly.

`phases` are further root groups, walked in order once the walk from `roots` and every earlier
phase is done: one walk, one set of translated declarations, and a declaration two phases reach is
translated once, in the earlier phase. So an artifact's consumers (`OCaml5.Lcnf.Export`) share a
node, and the first consumer's declarations come in the order its own walk gives them. The index
where each phase begins is `Closure.phaseStarts`: the declarations before the first are exactly
those `roots` reach, which no later phase walks again.

A declaration of `links` is lowered by an artifact this one uses: the walk stops there, as at a
builtin, and records it (`Closure.linked`), so nothing under it is walked unless another path
reaches it. The declarations a used artifact lowers are closed under their calls, so no such path
leads back into them. -/
private def collectClosure (roots : Array Name) (cap : Nat := 60) (tn : TypeNames := {})
    (ex : Externs := {}) (phases : Array (Array Name) := #[])
    (links : Std.HashMap Name Link := {}) : CoreM Closure := do
  let env ← getEnv
  let mono := persistedMonoIndex env
  let mut c : Closure := {}
  let mut done : NameSet := {}
  let mut queue : Array Name := roots
  let mut phase := 0
  let mut i := 0
  while i < queue.size || phase < phases.size do
    if i == queue.size then
      queue := queue ++ phases.getD phase #[]
      phase := phase + 1
      c := { c with phaseStarts := c.phaseStarts.push c.decls.size }
      continue
    let n := queue[i]!
    i := i + 1
    if done.contains n then continue
    if ex.hasFn n then continue
    if (builtin? n).isSome then continue
    if env.find? n matches some (.ctorInfo _) then continue
    if links.contains n then
      c := { c with linked := pushNew c.linked n }
      continue
    if c.decls.size ≥ cap then
      c := { c with frontier := pushNew c.frontier n }
      continue
    done := done.insert n
    let d? := mono.findIn? env n
    if d?.isNone then
      c := { c with missing := pushNew c.missing n }
      continue
    let d := d?.get!
    -- the wrapper folds onto its twin
    let mut d := d
    let mut userName := n
    match redArgTarget? d with
    | some twin =>
      done := done.insert twin
      if let some dt := mono.findIn? env twin then
        d := dt
    | none =>
      -- a twin reached directly: its wrapper is the user-facing name
      userName := stripRedArg n
      if userName != n then
        done := done.insert userName
    let (t, st) := translateDecl env d userName (globalName userName) tn ex links
    c := c.absorb t st
    for callee in st.calls do
      unless done.contains callee do
        -- a direct reference to a wrapper that has a twin: note it, translate the twin
        if stripRedArg callee == callee then
          if (mono.findIn? env (callee ++ `_redArg)).isSome then
            c := { c with wrapperRefs := pushNew c.wrapperRefs callee }
        queue := queue.push callee
  return c

/-- Translate `roots` and, transitively, every non-builtin constant they call, up to `cap`
declarations, then each later root group of `phases` (`collectClosure`). A declaration of
`links` is linked, not translated. -/
def translateClosure (roots : Array Name) (cap : Nat := 60) (tn : TypeNames := {})
    (ex : Externs := {}) (phases : Array (Array Name) := #[])
    (links : Std.HashMap Name Link := {}) : CoreM Closure :=
  collectClosure roots cap tn ex phases links

/-- `translateClosure`, with the carrier parameters inferred. A carrier that has no `to_list`
operation can only be passed on as itself, so a generated callee that is handed one takes it as
a carrier: that is the inter-procedural fact a `carg` row states, read off the call sites. Each
round adds the rows the last one asked for and translates again, because a callee learns that
its parameter is a carrier only once its row exists, and only then hands it on. The answer is
the closure, the table with the inferred rows added, and the inferred rows as the table would
spell them. A wrong inference is an `ocamlopt` type error, as a wrong hand row is. -/
def translateClosureInferring (roots : Array Name) (cap : Nat := 60) (tn : TypeNames := {})
    (ex : Externs := {}) (phases : Array (Array Name) := #[])
    (links : Std.HashMap Name Link := {}) :
    CoreM (Closure × Externs × Array String) := do
  let mut ex := ex
  let mut inferred : Array String := #[]
  let mut closure ← collectClosure roots cap tn ex phases links
  for _ in [:64] do
    if closure.wantedCargs.isEmpty then break
    for (g, i, c) in closure.wantedCargs do
      let key := (ex.cargRowKey? g).getD g
      let prev := ex.cargs.getD key []
      unless prev.any (fun row => row.1 == CargParam.pos i) do
        ex := { ex with cargs := ex.cargs.insert key (prev ++ [(CargParam.pos i, [c])]) }
        inferred := inferred.push s!"carg {key} {i} {c}"
    closure ← collectClosure roots cap tn ex phases links
  unless closure.wantedCargs.isEmpty do
    throwError "carrier parameters still unsettled after 64 rounds: {closure.wantedCargs}"
  return (closure, ex, inferred)

/-- The closure translated again under other type names (`tn`), with its settled carrier table.
The walk and the carrier inference read no type name, so their results stay: each declaration is
translated again, in the walk's order, and nothing is walked again. The generator's renaming pass
took a whole walk with its inference (LC-4). The links are the walk's, so the roots it linked stay
linked. -/
def retranslate (c : Closure) (tn : TypeNames) (ex : Externs)
    (links : Std.HashMap Name Link := {}) : CoreM Closure := do
  let env ← getEnv
  let mono := persistedMonoIndex env
  let mut out : Closure :=
    { frontier := c.frontier, missing := c.missing, wrapperRefs := c.wrapperRefs,
      phaseStarts := c.phaseStarts, linked := c.linked }
  for t in c.decls do
    let some d := mono.findIn? env t.leanName
      | throwError "retranslate: no mono declaration for {t.leanName}"
    let (t', st) := translateDecl env d t.userName t.ocamlName tn ex links
    out := out.absorb t' st
  unless out.wantedCargs.isEmpty do
    throwError "retranslate: carrier parameters the settled table does not state: {out.wantedCargs}"
  return out

/-! ## Emission: strongly connected components, dependencies first -/

/-- Dependencies first on the translated-name graph. Wrapper/twin aliases and the
extern leading-argument dependencies use this same graph. Duplicate output names are a
refusal before any map insertion, because overwriting a vertex loses a declaration. A
declaration whose name a builtin form leaves free is a refusal too: it would stand between every
later declaration and that name. -/
def emissionGroups (ds : Array Translated) : Except String (List (List Nat)) := do
  let mut byName : Std.HashMap String Nat := {}
  for i in [:ds.size] do
    let name := ds[i]!.ocamlName
    if byName.contains name then throw s!"duplicate emitted name: {name}"
    if reservedNames.contains name || translatorNames.contains name then
      throw s!"emitted name is reserved: {name}"
    byName := byName.insert name i
  let adj := ds.map fun t =>
    (t.callees.filterMap fun c => byName[globalName c]?) ++
      t.externDeps.filterMap fun n => byName[n]?
  return Lean.SCC.scc (List.range ds.size) (fun i => adj[i]!.toList)

/-- One binding group per component, preserving input/successor order and origin comments. The
functions a form names come from the runtime library (`ocaml/lcnf`), which every generated file
links, so no module carries a prelude of its own. A run that translated nothing declares types
alone. -/
def emit (ds : Array Translated) : Except String (List Ml.Decl) := do
  if ds.isEmpty then return []
  let groups ← emissionGroups ds
  return groups.flatMap fun comp =>
    let binds := comp.map fun v => ds[v]!.bind
    let isRec := comp.length > 1 || comp.any fun v => ds[v]!.recursive
    let origin := String.intercalate "\n   " (comp.map fun v => ds[v]!.signature)
    [.comment ("LCNF mono: " ++ origin), .letD isRec binds, .blank]

/-! ## Name hygiene, checked on the result

`fresh` and `translateDecl` keep every binder away from the names a body leaves free. This
check does not trust them: it reads the translated declarations. -/

/-- The name hygiene of translated declarations. In each one, no binder hides an enclosing
binder or an earlier parameter, and no binder takes a name that the body means as free: a
reserved name, a name the translator recorded (`Translated.freeRefs`), or a literal argument of
an extern row that names a declaration of this closure. No generated declaration takes the
name of a hand function that an extern row of some declaration calls: the hand prelude comes
first in the module, so the generated one would stand between the call and it. Empty means
every reference resolves to the binder, the declaration or the hand function the translator
meant. A literal argument that names no declaration is a binder of its caller by design
(`root`), and stays outside the check. -/
def hygieneProblems (ds : Array Translated) : List String :=
  let emitted := ds.map (·.ocamlName)
  let binders := ds.toList.flatMap fun d =>
    let guarded := protectedNames ++ translatorNames ++ d.freeRefs.toList
      ++ (d.externDeps.filter emitted.contains).toList
    (Ml.shadowDiags guarded d.bind).map fun diag => s!"{d.leanName}: {diag.toLine}"
  let heads := ds.toList.flatMap fun d =>
    (d.externHeads.filter emitted.contains).toList.map fun head =>
      s!"{d.leanName}: the extern head `{head}` is also the name of a generated declaration"
  binders ++ heads

end OCaml5.Lcnf
