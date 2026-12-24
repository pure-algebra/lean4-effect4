module

public meta import Lean.Parser.Do
public import Effect4.Program.Authoring.Lifts
public import Effect4.Program.Authoring.Rows

/-!
# Program.Authoring.Sugar — binders over a fresh name, and derived forms

The native rows' wrappers (`Ref.make`, `Deferred.await`) are generated from the row table
(`Authoring/Rows.lean`) and the derived forms (`Forms.tapContinuation`, `Forms.ensuring`)
from the form table (`Authoring/Forms.lean`, each pinned against the printer's expansion);
this module is the conveniences that are neither: the binders over a fresh name and the short
spellings `flatMap`, `andThen`, `map`, `ifElse`, `Src`-level functions over the generated lifts
with no constructor and no second expansion owner. `minting` is the one way the surface names
a binder of its own, here and in the generated forms.
-/

@[expose] public section

namespace Effect4.Program.Authoring

open Effect4.Program

/-! ## Binders as Lean functions over a fresh name.

The fresh name is minted for the scope it is bound in (`Env.mint`: the reserved prefix, a stem
naming the binder's role, the scope's length and the closed scopes around it) and read through
`minted`. `var` refuses the
reserved prefix, so no name an author writes is bound in a mint's place and no name an author
writes reads a mint (B-9; `var_push_minted`, `Laws/Program/Author.lean`). -/

/-- `minting stem k` is `k` handed a binder name minted for this scope: a convenience binds the
name with a lift and reads it through `minted`. A lift that binds two names takes two stems
minted at the scope it is entered in. -/
def minting {Op : Type} (stem : String) (k : String → Src Op) : Src Op := fun env p =>
  k (env.mint stem) env p

/-- `bindWith first (fun r => rest)` is `bind` of a minted name, with `r` reading it. -/
def bindWith {Op : Type} (first : Src Op) (rest : TermSrc → Src Op) : Src Op :=
  minting "answer" fun x => bind x first (rest (minted x))

/-- A read of a minted name that refuses under the name an author wrote (`hint`). Where no binder of
the minted name is in scope, the refusal is `unbound hint`. -/
def mintedAs (hint name : String) : TermSrc := fun env p =>
  (minted name env p).mapError fun _ => ⟨p, .unbound hint⟩

/-- `bindAs hint first (fun r => rest)` is `bindWith` with the minted name's stem chosen: the form an
`eff` block's `let hint ← first` takes. The hint names the variable in a refusal and binds nothing
by itself: `var hint` does not read the binder, and another binder of the same hint captures
nothing. -/
def bindAs {Op : Type} (hint : String) (first : Src Op) (rest : TermSrc → Src Op) : Src Op :=
  minting hint fun x => bind x first (rest (mintedAs hint x))

/-- `bindName name first (fun x => rest)` is `bind name first (rest (var name))` with
user-chosen name. The name is an author's: `var name` reads it anywhere in the rest, and an inner
binder of the same name takes its place there. -/
def bindName {Op : Type} (name : String) (first : Src Op) (rest : TermSrc → Src Op) : Src Op := fun env p =>
  bind name first (rest (var name)) env p

/-- `selectOptionWith scrutinee none (fun payload => some)` is `selectOption` of a minted name,
with `payload` reading it. A builder that places a caller's term in the second arm uses this
form: under a written name the caller's variable of that name would read the payload. -/
def selectOptionWith {Op : Type} (scrutinee : TermSrc) (arm0 : Src Op) (arm1 : TermSrc → Src Op) :
    Src Op :=
  minting "payload" fun x => selectOption x scrutinee arm0 (arm1 (minted x))

/-- `onExitWith body (fun exit => finalizer)` is `onExit` of a minted name, with `exit` reading
it. A builder that places a caller's term in the finalizer uses this form. -/
def onExitWith {Op : Type} (body : Src Op) (finalizer : TermSrc → Src Op) : Src Op :=
  minting "exit" fun x => onExit x body (finalizer (minted x))

/-- `acquireRelease` of two minted names, with the resource read by the release. -/
def acquireWith (acquire : Src NativeOp) (release : TermSrc → Src NativeOp) : Src NativeOp :=
  minting "resource" fun r => minting "exit" fun x =>
    acquireRelease r x acquire (release (minted r))

/-- `select` on a tag of two minted names: the hit reads the payload, the miss reads the rest. -/
def selectTagWith (scrutinee : TermSrc) (tag : String) (hit miss : TermSrc → Src NativeOp) :
    Src NativeOp :=
  minting "payload" fun p => minting "rest" fun r =>
    selectTag p r scrutinee tag (hit (minted p)) (miss (minted r))

/-- `Effect.flatMap` under its Effect name. -/
def flatMap {Op : Type} (answer : String) (first rest : Src Op) : Src Op := bind answer first rest

/-- `Effect.andThen` with a discarded answer, bound under a minted name. -/
def andThen {Op : Type} (first rest : Src Op) : Src Op :=
  minting "answer" fun x => bind x first rest

/-- `Effect.map` through a pure atom: `bind` then `succeed` of the atom applied to the answer. -/
def map {Op : Type} (atom : String) (effect : Src Op) : Src Op :=
  bindWith effect fun v => succeed (app atom [v])

/-- `Effect.if`: `if` is a Lean keyword. -/
def ifElse {Op : Type} (test : TermSrc) (thenB elseB : Src Op) : Src Op :=
  selectBool test thenB elseB

/-- How an `eff` block reads `if c then a else b`, by what `c` is. A term of the program is the
program's conditional. A Boolean or a decided proposition of Lean selects one of two programs
while the program is built. -/
class EffIf {α : Sort _} (c : α) (Op : Type) where
  pick : Src Op → Src Op → Src Op

attribute [reducible] EffIf.pick

@[reducible] instance (c : TermSrc) (Op : Type) : EffIf c Op := ⟨fun a b => ifElse c a b⟩
@[reducible] instance (c : Bool) (Op : Type) : EffIf c Op := ⟨fun a b => if c then a else b⟩
@[reducible] instance (c : Prop) [Decidable c] (Op : Type) : EffIf c Op := ⟨fun a b => if c then a else b⟩

/-- The conditional of an `eff` block. -/
@[reducible] def effIf {α : Sort _} (c : α) {Op : Type} [inst : EffIf c Op] (a b : Src Op) : Src Op :=
  inst.pick a b

/-! ## Ergonomic literals and coercions for source terms -/

instance (n : Nat) : OfNat TermSrc n where
  ofNat := nat n

instance : Coe Nat TermSrc where
  coe := nat

instance : Coe String TermSrc where
  coe := str

instance : Coe Bool TermSrc where
  coe := bool

instance : Coe Unit TermSrc where
  coe _ := unit

/-! ## The `eff` authoring macro -/

public meta section

open Lean Parser Term

/-- Formats a `Name` into a string identifier without calling `Name.toString`,
avoiding `Classical.choice` from string rendering. -/
def nameToString : Name → String
  | .anonymous => ""
  | .str .anonymous s => s
  | .str p s =>
    let ps := nameToString p
    if ps.isEmpty then s else ps ++ "." ++ s
  | .num p n =>
    let ps := nameToString p
    let ns := toString n
    if ps.isEmpty then ns else ps ++ "." ++ ns

/-- Extracts the string identifier from an `Ident` preserving hierarchical names
without calling `Name.toString`. -/
def identToString (x : Ident) : String :=
  nameToString x.getId

/-- Deconstructs a `doSeq` using Lean's typed parser API.
The list result retains the authoring macro's existing interface. -/
def getDoSeqElems (seq : TSyntax `Lean.Parser.Term.doSeq) : List (TSyntax `doElem) :=
  (Lean.Parser.Term.getDoElems seq).toList

/-- Unnests a singleton `doNested` element if `eff do ...` was passed. -/
def unnestElems : List (TSyntax `doElem) → List (TSyntax `doElem)
  | [elem] =>
    match elem with
    | `(doElem| do $seq:doSeq) => getDoSeqElems seq
    | _ => [elem]
  | elems => elems

/-- `eff { ... }` or `eff do ...` authoring block for `Src Op` programs. Scoped to this namespace
(decisions row 17, seat J2): `eff` is a keyword only where `Effect4.Program.Authoring` is open
(`open scoped Effect4.Program.Authoring` outside it), never by import alone. A block's variable is
the Lean term that `let x ← e` binds: write `x`. `var "x"` never reads it. It reads the nearest `x`
that `bind`, `bindName` or an entry's parameter wrote, around the block too, and it is refused where
there is none. -/
scoped syntax (name := effDo) "eff " doSeq : term

/-- Expands a list of `doElem` into an authored `Src Op` program. `let x ← e` binds a Lean variable
over a minted name (`bindAs`), so Lean's own scoping is the block's scoping: a term that reads an
outer `x` keeps it under an inner `x`. -/
def expandDoElems : List (TSyntax `doElem) → MacroM (TSyntax `term)
  | [] => `(succeed unit)
  | [elem] =>
    match elem with
    | `(doElem| return $t:term) => `(succeed $t)
    | `(doElem| return) => `(succeed unit)
    | `(doElem| if $c:term then $t:doSeq else $e:doSeq) =>
      `(effIf $c (eff $t) (eff $e))
    | `(doElem| if $c:term then $t:doSeq) =>
      `(effIf $c (eff $t) (succeed unit))
    | `(doElem| $e:term) => `($e)
    | `(doElem| let $_:term $[: $_:term]? ← $_:term) =>
      Macro.throwErrorAt elem "an eff block cannot end with a `let ←` binding"
    | `(doElem| let $_:term $[: $_:term]? := $_:term) =>
      Macro.throwErrorAt elem "an eff block cannot end with a `let :=` binding"
    | `(doElem| $_:term ← $_:term) =>
      Macro.throwErrorAt elem "an eff block cannot end with a `←` binding"
    | _ => Macro.throwErrorAt elem "unsupported final statement in eff block"
  | elem :: rest => do
    let restTerm ← expandDoElems rest
    match elem with
    | `(doElem| let $x:ident $[: $_:term]? ← $e:term) =>
      if x.getId == `_ then
        `(andThen $e $restTerm)
      else
        let s := identToString x
        `(bindAs $(Syntax.mkStrLit s) $e (fun $x => $restTerm))
    | `(doElem| let _ $[: $_:term]? ← $e:term) =>
      `(andThen $e $restTerm)
    | `(doElem| let $pat:term $[: $_:term]? ← $_:term) =>
      Macro.throwErrorAt pat "destructuring pattern bindings are not supported in eff blocks; bind to a variable and project instead"
    | `(doElem| $x:ident ← $e:term) =>
      if x.getId == `_ then
        `(andThen $e $restTerm)
      else
        let s := identToString x
        `(bindAs $(Syntax.mkStrLit s) $e (fun $x => $restTerm))
    | `(doElem| _ ← $e:term) =>
      `(andThen $e $restTerm)
    | `(doElem| $pat:term ← $_:term) =>
      Macro.throwErrorAt pat "destructuring pattern bindings are not supported in eff blocks; bind to a variable and project instead"
    | `(doElem| let $x:ident $[: $ty:term]? := $v:term) =>
      match ty with
      | some t => `(let $x : $t := $v; $restTerm)
      | none   => `(let $x := $v; $restTerm)
    | `(doElem| if $c:term then $t:doSeq else $e:doSeq) =>
      `(andThen (effIf $c (eff $t) (eff $e)) $restTerm)
    | `(doElem| if $c:term then $t:doSeq) =>
      `(andThen (effIf $c (eff $t) (succeed unit)) $restTerm)
    | `(doElem| return $t:term) =>
      `(andThen (succeed $t) $restTerm)
    | `(doElem| $e:term) =>
      `(andThen $e $restTerm)
    | _ => Macro.throwErrorAt elem "unsupported statement in eff block"

scoped macro_rules
  | `(eff $seq:doSeq) => expandDoElems (unnestElems (getDoSeqElems seq))

end

end Effect4.Program.Authoring
