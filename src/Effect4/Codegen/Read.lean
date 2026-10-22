import Effect4.Codegen.Print
import Effect4.Codegen.Templates
import Effect4.Codegen.Rename
import Effect4.Codegen.RowServices
import Effect4.Program.Native
import Effect4.Program.Table

/-!
# Codegen.Read — the printer's image back into `Eff`, read from the table the printer prints from

`readT` is ONE generic step over the table of printed clauses (`Codegen/Templates.lean`): the
first row of a family whose skeleton matches the tree (`Template.matchT`), its arguments read by
sort from what the skeleton captured, and the constructor rebuilt by the generated `build`
(`Program/LayerView.lean`). A child is read by the same step, so the reader has no arm per
constructor. It recurses on the size of the tree: a rigid skeleton captures only proper
sub-expressions (`Template.match_below`), and a transparent row (`withFiber`, a bare hole over
its action) hands the same tree to a strictly lower family. This is proved for ANY table; what a
good table adds is the laws, not totality.

What is not a skeleton is read as the printer's hand fields print it: a generator's statements,
and the row call of `perform` (the inverse of the signature's `spell`). The leaf readers (terms,
causes, keys, fork options, literals, rows) are below. Their reconstruction laws are in
`Laws/Codegen/ReadLeaf.lean`.

A row is accepted only when the printer would choose it for the arguments read
(`Row.selects`), so what is read prints back to the tree read: `Effect.catchIf` with a literal
`true` test is refused, because the printer writes that program as `Effect.catch`.

`readable` is the round trip itself: printing the program and reading it back gives the program.
What it excludes is what the printer loses and no reader can recover: a variable out of scope,
the request of a `unit`-request row (the printer drops it), the `daemon` flag of a scoped fork
(the options object has no such field). A type the faces print is read by the checked type
reader (`Classes.readTyChecked`; the state plan's T5, part B): a loop's stated cursor type and
an operation's type arguments read back, under no class and no key name, on the readable types
(`Classes.ReadableTy [] []`), and a type outside them is excluded, whatever it prints as. A
definition's header reads its columns under the module's classes and the signature's key names
(`readDefHead`). A list fold's stated accumulator type is printed and not read. `LawfulSpelling` is what the row reader needs
of a signature.

The reader's refusal alphabet, `ReadRefusal`, is `Codegen/Refusal.lean`'s: the program interface
carries it.

Binders are recovered by comparison, never by decoding: `Var.read n s` is the position `i < n`
with `Var.name i = s`. Nothing here folds over a string (`String.toList` and its kin reach
`Classical.choice` on this toolchain). That is the printer's naming. An author's text names its
binders as the author likes: `readEffAt` reads the printer's text as it stands
(`readMintedAt`), and any other text after the renaming of its binders to the printer's names,
each use resolved to its nearest binder (`Rename.expr`, `Codegen/Rename.lean`).

Owed (R5.2): `read_print` and `read_exact` over the table, through the engine lemmas
`match_inst` and `inst_of_match` (`Laws/Codegen/Template.lean`). The hand reader they were
proved for is deleted; on the seeded corpus the table reader agrees with it wherever it read,
reads 44 more images, and is exact on all 400.
-/

namespace Effect4.Program

open TypeScript (Expr Stmt)

/-! ## Annotations the raw reader does not admit

The raw reader accepts the unannotated image the printer emits. Where a tree carries an
annotation in a position the printer leaves bare, the refusal says so by name instead of
falling through to the arity or statement-shape refusal. These two functions sit in the
row reader's refusal arms. -/

/-- The annotated position of an expression the printer would have emitted bare. -/
def annotationSite : Expr → Option String
  | .arrow (some _) _ => some "thunk return"
  | .lambda params _ type | .arrowBlock params _ type =>
    if params.any (fun param => param.type.isSome) then some "parameter"
    else if type.isSome then some "return" else none
  | _ => none

/-- The refusal of a reserved head applied to an argument list no arm reads: an annotation
where the printer emits none, otherwise the argument list itself. -/
def callRefusal (head : Head) (args : List Expr) : ReadRefusal :=
  match args.findSome? annotationSite with
  | some site => .annotation (head.spelling ++ " " ++ site)
  | none => .arity head.spelling

/-- The refusal of a statement the generator reader does not read: an annotated local or
yielded constant by name, otherwise the statement form. -/
def stmtRefusal : TypeScript.Stmt → ReadRefusal
  | .constYield _ _ (some _) => .annotation "yielded const"
  | .letInit _ _ (some _) => .annotation "local const"
  | _ => .unsupportedStmt

/-! ## Binders -/

/-- The position `i < n` whose binder is `s`, searched from the newest binder down; `none`
when `s` is no binder of the first `n` positions. Comparison only: no digit is decoded. -/
def Var.read : Nat → String → Option Nat
  | 0, _ => none
  | n + 1, s => if Var.name n = s then some n else Var.read n s

/-! ## The reserved heads -/

-- `Head`, `Head.spelling`, `heads`, and `reserved` are imported from `Effect4.Codegen.Print`.

/-- The head a spelling names, if any. -/
def headOf (s : String) : Option Head := heads.find? fun h => decide (h.spelling = s)

theorem heads_complete (h : Head) : h ∈ heads := by cases h <;> decide

theorem headOf_spelling (h : Head) : headOf h.spelling = some h := by cases h <;> decide

theorem headOf_exact {s : String} {h : Head} (hh : headOf s = some h) : s = h.spelling := by
  have := List.find?_some hh
  simp at this
  exact this.symm

theorem headOf_none {s : String} (hs : s ∉ reserved) : headOf s = none := by
  unfold headOf
  rw [List.find?_eq_none]
  intro h _ hp
  simp at hp
  exact hs (hp ▸ List.mem_map.mpr ⟨h, heads_complete h, rfl⟩)

theorem mem_reserved_of_headOf {s : String} {h : Head} (hh : headOf s = some h) :
    s ∈ reserved :=
  headOf_exact hh ▸ List.mem_map.mpr ⟨h, heads_complete h, rfl⟩

/-! ## Terms -/

/-- The refusal of an expression that no term arm reads: a list fold with a type argument by
name, since a stated accumulator type is printed and not read (B19; decisions row 228), and the
term shape otherwise. -/
def termRefusal : Expr → ReadRefusal
  | .call (.generic (.ident head) _) _ =>
    if head = "fold" then .annotation "fold accumulator" else .shape "term"
  | _ => .shape "term"

mutual
  /-- Recover a pure term from its target expression, including raw record declarations.
  Generic wrapper heads distinguish the new forms from arbitrary legacy atom calls.
  Variable scope is checked here; type formation and target admission remain separate.
  A class construction `new Tag({ … })` (decisions row 120) reads as the record term whose
  fields the module's `classes` declare for `Tag`, with `_tag` restored first; it is accepted
  only when the printer prints that term as this construction (`Classes.classTag?`), and a
  structural record the printer would print as a construction is refused. A list fold
  `fold(list, init, (aN, aM) => body)` (decisions row 228) reads its list and its initial value
  at the level `n` and its body at `n + 2`; its two parameters are the binders due there
  (`ListFold.read`). -/
  def readTerm (classes : Effect4.Codegen.Classes.Classes) (n : Nat) (x : Expr) :
      Except ReadRefusal Term :=
    match hc : Effect4.Codegen.Classes.readClass x with
    | some (tag, names, values) =>
      have := Effect4.Codegen.Classes.readClass_size x tag names values hc
      match classes.lookup tag with
      | none => .error (.unknownIdent tag)
      | some fields => do
        let vs ← readTerms classes n values
        if Effect4.Codegen.Classes.classTag? fields ("_tag" :: names) (.cons (.lit (.str tag)) vs) =
            some tag then
          .ok (.record fields ("_tag" :: names) (.cons (.lit (.str tag)) vs))
        else .error (.shape "class")
    | none =>
    match hr : Effect4.Codegen.Record.readRecord x with
    | some (fields, names, values) => do
      have := Effect4.Codegen.Record.readRecord_size x fields names values hr
      let vs ← readTerms classes n values
      if (Effect4.Codegen.Classes.classTag? fields names vs).isNone then .ok (.record fields names vs)
      else .error (.shape "record in class form")
    | none =>
      match hf : Effect4.Codegen.Record.readField x with
      | some (optional, name, target) =>
        have := Effect4.Codegen.Record.readField_size x optional name target hf
        (readTerm classes n target).map fun t =>
          .field (if optional then .optional else .required) t name
      | none =>
        match hs : Effect4.Codegen.Record.readSet x with
        | some (name, target, value) => do
          have := Effect4.Codegen.Record.readSet_size x name target value hs
          let t ← readTerm classes n target
          let v ← readTerm classes n value
          .ok (.recordSet t name v)
        | none =>
          match ht : Effect4.Codegen.Tuple.readAt x with
          | some (index, target) =>
            have := Effect4.Codegen.Tuple.readAt_size x index target ht
            (readTerm classes n target).map fun t => .tupleAt t index
          | none =>
            match hl : Effect4.Codegen.ListFold.read n x with
            | some (list, init, body) => do
              have := Effect4.Codegen.ListFold.read_size n x list init body hl
              let l ← readTerm classes n list
              let i ← readTerm classes n init
              let b ← readTerm classes (n + 2) body
              .ok (.fold none l i b)
            | none =>
              match x with
              | .ident s =>
                match Var.read n s with
                | some i => .ok (.var i)
                | none => if s = "undefined" then .ok (.lit .unit) else .error (.unknownIdent s)
              | .int k => if 0 ≤ k then .ok (.lit (.nat k.toNat)) else .error (.negative k)
              | .bool b => .ok (.lit (.bool b))
              | .str s => .ok (.lit (.str s))
              | .call (.ident atom) args => (readTerms classes n args).map (.app atom)
              | _ => .error (termRefusal x)
  termination_by sizeOf x
  decreasing_by all_goals simp_wf; all_goals omega

  /-- An argument list, in order. -/
  def readTerms (classes : Effect4.Codegen.Classes.Classes) (n : Nat) (xs : List Expr) :
      Except ReadRefusal Terms :=
    match xs with
    | [] => .ok .nil
    | x :: rest => do
      let t ← readTerm classes n x
      let ts ← readTerms classes n rest
      .ok (.cons t ts)
  termination_by sizeOf xs
  decreasing_by all_goals simp_wf; all_goals omega
end

/-- A cause back from the public `Cause` constructors the printer spells. -/
def readCause (classes : Effect4.Codegen.Classes.Classes) (n : Nat) (x : Expr) :
    Except ReadRefusal CauseTerm :=
  match x with
  | .call (.ident s) args =>
    match headOf s, args with
    | some .causeFail, [e] => (readTerm classes n e).map .fail
    | some .causeDie, [d] => (readTerm classes n d).map .die
    | some .causeInterrupt, [] => .ok (.interrupt none)
    | some .causeInterrupt, [who] => (readTerm classes n who).map fun w => .interrupt (some w)
    | some .causeCombine, [l, r] => do
      let a ← readCause classes n l
      let b ← readCause classes n r
      .ok (.both a b)
    | _, _ => .error (.shape "cause")
  | _ => .error (.shape "cause")
termination_by structural x

/-- The fork options object back into `ForkOptions`. The object carries no `daemon`
field: `Effect.forkChild` against `Effect.forkDetach` decides it for a plain fork, and the
scoped forks (`forkIn`, `forkScoped`) read it as `false`. -/
def readForkOptions (daemon : Bool) (x : Expr) :
    Except ReadRefusal Effect4.Supervision.ForkOptions :=
  match x with
  | .object [(f1, .bool start), (f2, u)] =>
    if f1 = "startImmediately" ∧ f2 = "uninterruptible" then
      match u with
      | .bool true => .ok ⟨start, daemon, .uninterruptible⟩
      | .bool false => .ok ⟨start, daemon, .interruptible⟩
      | .str s => if s = "inherit" then .ok ⟨start, daemon, .inherit⟩ else .error (.shape "forkOptions")
      | _ => .error (.shape "forkOptions")
    else .error (.shape "forkOptions")
  | _ => .error (.shape "forkOptions")

/-! ## Rows

The reader takes `spell : String → List RowArg → Option Op`, the inverse of a row's
(spelling, trailing arguments): the trailing arguments are part of a row's identity in the image
(`Scope.make()` and `Scope.make("parallel")` are two rows of one spelling). A call row's argument
list is the trailing arguments alone on a `unit` request, and the request followed by the
trailing arguments otherwise; the reader tries both readings, and `LawfulSpelling` is what makes
at most one succeed. -/

variable {Op : Type}

/-- The trailing arguments an argument list reads as, when every argument is one: an
identifier as a name, a string literal as itself (the inverse of `RowArg.print`). -/
def rowArgs? : List Expr → Option (List RowArg)
  | [] => some []
  | .ident s :: rest => (rowArgs? rest).map (.name s :: ·)
  | .str v :: rest => (rowArgs? rest).map (.str v :: ·)
  | _ :: _ => none

/-- The reading of a row: a `perform`, the one invocation form. The row's kind selects the
route at the compile, not the syntax. (The row stays a parameter so that the readers of the
four row shapes keep one signature.) -/
def rowAnswer (_row : Row) (op : Op) (request : Term) : Eff Op := .perform op request

/-- A bare identifier as a value row. -/
def readRowValue (sig : Signature Op) (spell : String → List RowArg → Option Op)
    (s : String) : Except ReadRefusal (Eff Op) :=
  match spell s [] with
  | some op =>
    if (sig.rowOf op).shape = .value then .ok (rowAnswer (sig.rowOf op) op (.lit .unit))
    else .error (.arity s)
  | none => .error (.unknownIdent s)

/-- The saved variable whose two components a tuple-call row receives, when its two
arguments are exactly `fst(a)` and `snd(a)` of one identifier `a` (source-repairs §18). -/
def savedVar? : Expr → Expr → Option String
  | .call (.ident f) [.ident v], .call (.ident g) [.ident w] =>
    if f = "fst" ∧ g = "snd" ∧ v = w then some v else none
  | _, _ => none

theorem savedVar?_some {x y : Expr} {v : String} (h : savedVar? x y = some v) :
    x = .call (.ident "fst") [.ident v] ∧ y = .call (.ident "snd") [.ident v] := by
  unfold savedVar? at h
  split at h
  · split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨rfl, rfl, rfl⟩ := hc
      exact ⟨rfl, rfl⟩
    · cases h
  · cases h

/-- The request of a tuple-call row from its two arguments: the components of one saved
variable read back as that variable, any other two terms as their `pair` application. -/
def readTupleArgs (classes : Effect4.Codegen.Classes.Classes) (n : Nat) (x y : Expr) :
    Except ReadRefusal Term :=
  match savedVar? x y with
  | some v => readTerm classes n (.ident v)
  | none => do
    let a ← readTerm classes n x
    let b ← readTerm classes n y
    .ok (.app "pair" (.cons a (.cons b .nil)))

/-- A call as a call row; `none` when no row of the table has this head and argument
shape, so the caller may read an atom application instead. A call row's argument list is
the trailing arguments alone on a `unit` request, and the request followed by the trailing
arguments otherwise; a tuple-call row's is its two request arguments followed by the trailing
arguments. The three readings are tried in that order, and `LawfulSpelling` is what makes at
most one succeed. -/
def readRowCall (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op)
    (spell : String → List RowArg → Option Op) (n : Nat)
    (s : String) (typeArgs : List TypeScript.TypeRef) (args : List Expr) : Option (Except ReadRefusal (Eff Op)) :=
  -- the call's type arguments must be exactly the ones the row declares: a row that needs
  -- them refuses a bare call, and a row that declares none refuses a call that carries any
  -- (`E4-CHECK-CE-013`)
  match (rowArgs? args).bind (spell s) with
  | some op =>
    some (if (sig.rowOf op).shape = .call ∧ (sig.rowOf op).request = Ty.unit ∧
        rowTypeArgs (sig.rowOf op) = some typeArgs then
      .ok (rowAnswer (sig.rowOf op) op (.lit .unit))
    else .error (.arity s))
  | none =>
    match args with
    | request :: rest =>
      match (rowArgs? rest).bind (spell s) with
      | some op =>
        some (if (sig.rowOf op).shape = .call ∧ (sig.rowOf op).request ≠ Ty.unit ∧
            rowTypeArgs (sig.rowOf op) = some typeArgs then
          (readTerm classes n request).map (rowAnswer (sig.rowOf op) op)
        else .error (.arity s))
      | none =>
        match rest with
        | second :: names =>
          match (rowArgs? names).bind (spell s) with
          | some op =>
            some (if (sig.rowOf op).shape = .tupleCall ∧
                rowTypeArgs (sig.rowOf op) = some typeArgs then
              (readTupleArgs classes n request second).map (rowAnswer (sig.rowOf op) op)
            else .error (.arity s))
          | none => none
        | [] => none
    | [] => none

/-- The ordinary call view of each row's method arguments; row identities and
argument-name hygiene are unchanged. -/
def methodSignature (sig : Signature Op) : Signature Op :=
  { sig with rowOf := fun op => methodArgsRow (sig.rowOf op) }

def addReceiver (sig : Signature Op) (receiver : Term) : Eff Op → Except ReadRefusal (Eff Op)
  | .perform op args =>
    if (sig.rowOf op).shape = .method then
      .ok (rowAnswer (sig.rowOf op) op (.app "pair" (.cons receiver (.cons args .nil))))
    else .error (.shape "method row")
  | _ => .error (.shape "method row")

/-- Method arguments use the same three arity readings as ordinary row calls. -/
def readRowMethod (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op)
    (spell : String → List RowArg → Option Op) (n : Nat)
    (receiver : Expr) (s : String) (typeArgs : List TypeScript.TypeRef) (args : List Expr) :
    Except ReadRefusal (Eff Op) := do
  let recv ← readTerm classes n receiver
  let body ← (readRowCall classes (methodSignature sig) spell n s typeArgs args).getD
    (.error (.unknownHead s))
  addReceiver sig recv body

/-- Methods have their own receiver syntax. Empty generic lists are outside the printed image. -/
def readMethod (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op)
    (spell : String → List RowArg → Option Op) (n : Nat)
    (x : Expr) : Except ReadRefusal (Eff Op) :=
  match x with
  | .method receiver s args => readRowMethod classes sig spell n receiver s [] args
  | .call (.generic (.member receiver s) (ta :: tas)) args =>
    readRowMethod classes sig spell n receiver s (ta :: tas) args
  | _ => .error (.shape "expression")

/-- The digit a byte spells, `'0'` as `0`. -/
abbrev digitOfByte := Effect4.Data.NatDecimal.digitOfByte

/-- The number a byte string spells in decimal. -/
abbrev decodeBytes := Effect4.Data.NatDecimal.decodeBytes

/-- Only the exact printed key is admitted. Identifier, spelling under the signature's key names
(`keySpelling`) and carrier must agree; the distinguished scope is represented only by the
genuine `Scope.Scope`. -/
def readKey {Op : Type} (sig : Signature Op) : Expr → Except ReadRefusal ServiceKey
  | .ident head =>
    if head = "Scope.Scope" then .ok sig.scopeKey else .error (.shape "service key")
  | .call (.ident head) [.str text] =>
    let key := keyOfSpelling sig.keyNames text
    if key ≠ sig.scopeKey ∧ head = "Context.Service" ∧ sig.serviceTy key = none ∧
        text = keySpelling sig.keyNames key then
      .ok key
    else .error (.shape "service key")
  | .call (.generic (.ident head) [identity, arg]) [.str text] =>
    let key := keyOfSpelling sig.keyNames text
    match sig.serviceTy key with
    | some ty =>
      if key ≠ sig.scopeKey ∧ head = "Context.Service" ∧
          identity = .literal (keySpelling sig.keyNames key) ∧
          Effect4.Codegen.Types.ofTy ty = some arg ∧ text = keySpelling sig.keyNames key then
        .ok key
      else .error (.shape "service key")
    | none => .error (.shape "service key")
  | _ => .error (.shape "service key")

/-- A requirement row from its printed type (`requirementType`): `never`, one identifier, or
their union, each key read by its spelling under the signature's key names. The canonical row of
the keys read is kept only when it prints back as the type read, so what the reader accepts is
exact. -/
def readKeys {Op : Type} (sig : Signature Op) (t : TypeScript.TypeRef) :
    Except ReadRefusal (Effect4.Row ServiceKey) :=
  match readRequirement sig.scopeKey sig.keyNames t with
  | some keys =>
    if requirementType sig.scopeKey sig.keyNames keys == t then .ok keys
    else .error (.shape "requirement row")
  | none => .error (.shape "requirement row")

/-- The literal domain of `Layer.succeed`, using the ordinary term reader. A literal holds no
record, so it reads under no class. -/
def readLiteral (x : Expr) : Except ReadRefusal Lit := do
  let term ← readTerm [] 0 x
  match term with
  | .lit value => .ok value
  | _ => .error (.shape "literal")

/-! ## The reader: one generic step over the table -/

section TableReader

open Effect4.Codegen.Template (Arg Subst matchT match_below)
open Effect4.Codegen

/-- The capture at hole `i`, with the fact that it is one of `σ`'s (what the recursion's measure
is stated over). -/
def captured : (σ : Subst) → (i : Nat) → Option {a : Arg // (i, a) ∈ σ}
  | [], _ => none
  | (j, a) :: rest, i =>
    if h : j = i then some ⟨a, h ▸ List.mem_cons_self⟩
    else (captured rest i).map fun ⟨b, hb⟩ => ⟨b, List.mem_cons_of_mem _ hb⟩

/-- A table that does not fit the constructor declarations (no `build` for what a row read, a
sort no capture fills). It is a defect of the table, never of the tree read. -/
def readDefect : ReadRefusal := .shape "table"

/-- A leaf argument from its capture, by sort, at the depth its row gives it. A scoped fork's
options object carries no `daemon` field: the row's pattern decides it for a plain fork, and
`forkIn` / `forkScoped` fork a daemon at the pin (`internal/effect.ts:5366`, `:5406`). -/
def readLeaf {R : EffFam → Type} (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op) (d : Nat) (daemon : Bool) :
    ArgSort → Arg → Except ReadRefusal (ArgF Op R)
  | .term, .expr y => (readTerm classes d y).map .term
  | .optTerm, .expr y => (readTerm classes d y).map fun t => .optTerm (some t)
  | .cause, .expr y => (readCause classes d y).map .cause
  | .lit, .expr y => (readLiteral y).map .lit
  | .key, .expr y => (readKey sig y).map .key
  | .keys, .type t => (readKeys sig t).map .keys
  | .forkOptions, .expr y => (readForkOptions daemon y).map .forkOptions
  | .decision, .str t => .ok (.decision (.tag t))
  | .decision, .expr (.str t) => .ok (.decision (.recordTag t))
  | .nat, .int v => if 0 ≤ v then .ok (.nat v.toNat) else .error (.negative v)
  | .path, .expr (.ident s) =>
    match LayerTerm.readRefName s with
    | some target => if LayerTerm.refName target = s then .ok (.path target) else .error (.shape "layer")
    | none => .error (.shape "layer")
  -- a loop's stated cursor type, through the checked type reader under `{}` (the state
  -- plan's T5, part B): an answer is kept only when the type printer prints it back as the
  -- spelling read, and a spelling with no such reading is refused as an annotation
  | .optTy, .type t =>
    match Effect4.Codegen.Classes.readTyChecked {} t with
    | some ty => .ok (.optTy (some ty))
    | none => .error (.annotation "local const")
  | _, _ => .error (.shape "argument")

/-- The daemon flag a row reads a fork's options under. -/
def rowDaemon (row : Templates.Row) : Bool :=
  match row.fixed.findSome? fun (_, p) => match p with | .daemon b => some b | _ => none with
  | some b => b
  | none => true

/-- One capture as the argument of sort `s`: a child is handed to the recursion with the fact
that it is one of the captures (what the recursion's measure is stated over); anything else goes
through the leaf reader of its sort. -/
def readCapture (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op) (daemon : Bool) (σ : Subst)
    (child : (fam : EffFam) → Nat → (y : Expr) → (i : Nat) → (i, Arg.expr y) ∈ σ →
      Except ReadFailure (EffSelfCarrier Op fam))
    (children : (fam : EffFam) → Nat → (ys : List Expr) → (i : Nat) → (i, Arg.exprs ys) ∈ σ →
      Except ReadFailure (EffSelfCarrier Op fam))
    (block : Nat → (ss : List TypeScript.Stmt) → (i : Nat) → (i, Arg.stmts ss) ∈ σ →
      Except ReadFailure (EffSelfCarrier Op .stmts))
    (d : Nat) (s : ArgSort) (i : Nat) :
    (a : Arg) → (i, a) ∈ σ → Except ReadFailure (ArgF Op (EffSelfCarrier Op))
  | .expr y, h =>
    match s with
    | .child fam => (child fam d y i h).map (.child fam)
    | s => (readLeaf classes sig d daemon s (.expr y)).mapError .here
  | .exprs ys, h =>
    match s with
    | .child fam => (children fam d ys i h).map (.child fam)
    | s => (readLeaf classes sig d daemon s (.exprs ys)).mapError .here
  | .stmts body, h =>
    match s with
    | .child .stmts => (block d body i h).map (.child .stmts)
    | s => (readLeaf classes sig d daemon s (.stmts body)).mapError .here
  | .str v, _ => (readLeaf classes sig d daemon s (.str v)).mapError .here
  | .int v, _ => (readLeaf classes sig d daemon s (.int v)).mapError .here
  | .type t, _ => (readLeaf classes sig d daemon s (.type t)).mapError .here

/-- The argument at position `i`, of sort `s`, at the depth its hole is under
(`RowOut.levelAt`, `Templates.argDepth`): supplied when the classifier fixes it, otherwise read
from what the skeleton captured there. -/
def readArg (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op) (n : Nat) (row : Templates.Row) (σ : Subst)
    (child : (fam : EffFam) → Nat → (y : Expr) → (i : Nat) → (i, Arg.expr y) ∈ σ →
      Except ReadFailure (EffSelfCarrier Op fam))
    (children : (fam : EffFam) → Nat → (ys : List Expr) → (i : Nat) → (i, Arg.exprs ys) ∈ σ →
      Except ReadFailure (EffSelfCarrier Op fam))
    (block : Nat → (ss : List TypeScript.Stmt) → (i : Nat) → (i, Arg.stmts ss) ∈ σ →
      Except ReadFailure (EffSelfCarrier Op .stmts))
    (s : ArgSort) (i : Nat) : Except ReadFailure (ArgF Op (EffSelfCarrier Op)) :=
  match row.supplied i with
  | some a => .ok a
  | none =>
    match captured σ i with
    | some ⟨a, h⟩ =>
      readCapture classes sig (rowDaemon row) σ child children block
        (Templates.argDepth row.fam s n (row.out.levelAt i)) s i a h
    | none => .error (.here readDefect)

/-- The arguments of a row, in declaration order. A failure below an argument is seen from that
argument of the row's constructor. -/
def readArgs (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op) (n : Nat) (row : Templates.Row) (σ : Subst)
    (child : (fam : EffFam) → Nat → (y : Expr) → (i : Nat) → (i, Arg.expr y) ∈ σ →
      Except ReadFailure (EffSelfCarrier Op fam))
    (children : (fam : EffFam) → Nat → (ys : List Expr) → (i : Nat) → (i, Arg.exprs ys) ∈ σ →
      Except ReadFailure (EffSelfCarrier Op fam))
    (block : Nat → (ss : List TypeScript.Stmt) → (i : Nat) → (i, Arg.stmts ss) ∈ σ →
      Except ReadFailure (EffSelfCarrier Op .stmts)) :
    List ArgSort → Nat → Except ReadFailure (List (ArgF Op (EffSelfCarrier Op)))
  | [], _ => .ok []
  | s :: ss, i => do
    let a ← (readArg classes sig n row σ child children block s i).mapError
      (Located.under [(row.ctor, i)])
    let rest ← readArgs classes sig n row σ child children block ss (i + 1)
    .ok (a :: rest)

/-- The arguments read select this row: the printer would choose it for them, so what is read
prints back to the tree read. -/
def printedRow (fam : EffFam) (ctor : String) (args : List (ArgF Op (EffSelfCarrier Op)))
    (k : Nat) : Bool :=
  decide (Templates.table.findIdx? (fun r => r.selects fam ctor args) = some k)

/-- What a row accepts of the arguments it read: the printer would choose this row for them
(exactness), and they make a node of the row's constructor. Every row ends here. -/
def buildRow (fam : EffFam) (ctor : String) (args : List (ArgF Op (EffSelfCarrier Op)))
    (k : Nat) : Except ReadFailure (EffSelfCarrier Op fam) :=
  if printedRow fam ctor args k then
    match build fam ctor args with
    | some e => .ok e
    | none => .error (.here readDefect)
  else .error (.here (.shape "not the printed row"))

/-- The reserved names that head a program's printed clause: the heads (`Tpl.head?`) of the
table's program and action rows. A reserved name that heads none of them has no reading in
program position (`Cause.fail` outside a cause, `Layer.merge` outside a layer). -/
def programHeads : List String :=
  Templates.table.filterMap fun row =>
    if row.fam = .eff ∨ row.fam = .action then
      match row.out with
      | .tpl t => t.head?
      | _ => none
    else none

/-- What is not a skeleton, read as the hand fields print it: a bare identifier as a value row,
a call as a call row, a method call as a method row. A reserved head no row matched is refused
by its argument list when it heads a program clause, and by its name otherwise. What it reads is
the operation the row spells, its face (`Signature.face`): the row's call shows no binder term,
and `readPerform` installs the function that follows the call's arguments. -/
def readPerformFace (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op) (spell : String → List RowArg → Option Op)
    (n : Nat) (x : Expr) : Except ReadRefusal (Eff Op) :=
  match x with
  | .ident s =>
    match Var.read n s with
    | some _ => .error (.shape "bare binder")
    | none =>
      match headOf s with
      | some .undefined => .error (.shape "bare value")
      | some _ => .error (.unknownHead s)
      | none => readRowValue sig spell s
  | .int k => if 0 ≤ k then .error (.shape "bare value") else .error (.negative k)
  | .bool _ => .error (.shape "bare value")
  | .str _ => .error (.shape "bare value")
  | .call (.ident s) args =>
    match headOf s with
    | some h => if s ∈ programHeads then .error (callRefusal h args) else .error (.unknownHead s)
    | none => (readRowCall classes sig spell n s [] args).getD (.error (.unknownHead s))
  | .call (.generic (.ident s) (ta :: tas)) args =>
    (readRowCall classes sig spell n s (ta :: tas) args).getD (.error (.unknownHead s))
  | _ => readMethod classes sig spell n x

/-- A row call without its last argument, and that argument: the place where the printer writes
an operation's binder term as a function (`withFunction`, `Codegen/PrintLeaf.lean`). `none` for a
call with no argument and for any tree that is no call. -/
def lastArgument? : Expr → Option (Expr × Expr)
  | .call head args => args.getLast?.map fun last => (.call head args.dropLast, last)
  | .method receiver name args =>
    args.getLast?.map fun last => (.method receiver name args.dropLast, last)
  | _ => none

/-- The row call an expression holds before its last argument, and that argument's body, when
the last argument is a function of the current value at level `n`: `(aN) => body`, the binder due
at the node's level, unannotated (`Binders.read n [0]`). `none` for any other tree. -/
def splitFunction (n : Nat) (x : Expr) : Option (Expr × Expr) :=
  (lastArgument? x).bind fun split =>
    (Effect4.Codegen.Binders.read n [0] split.2).map fun body => (split.1, body)

/-- A row call without the type arguments on its head, and those arguments: `s<T…>(args)` as
`s(args)`, and a method call `r.s<T…>(args)` as `r.s(args)`. The place where the printer writes
an operation's type arguments (`withHeadTypes`, `Codegen/PrintLeaf.lean`). `none` for a call
whose head carries none, an empty list included, and for any tree that is no call. -/
def splitHeadTypes : Expr → Option (Expr × List TypeScript.TypeRef)
  | .call (.generic (.ident s) (target :: targets)) args =>
    some (.call (.ident s) args, target :: targets)
  | .call (.generic (.member receiver s) (target :: targets)) args =>
    some (.method receiver s args, target :: targets)
  | _ => none

/-- A row call read at its face, with the type arguments its head carried installed in the
operation (`Signature.withTypeArgs`). They are as many as the operation carries, and each is
read by the checked type reader under no class (`Classes.readTysChecked []`): an answer is kept
only when the type printer prints it back as the spelling read. A call with another count is refused by its row's
spelling, as an argument list the row does not print: an operation that carries none takes none
(`E4-CHECK-CE-013`). A type argument with no reading is refused as an annotation, named by the
row's spelling. -/
def installTypeArgs (sig : Signature Op) (targets : List TypeScript.TypeRef) :
    Eff Op → Except ReadRefusal (Eff Op)
  | .perform op r =>
    if (sig.typeArgsOf op).length = targets.length then
      match Effect4.Codegen.Classes.readTysChecked [] targets with
      | some tys => .ok (.perform (sig.withTypeArgs op tys) r)
      | none => .error (.annotation ((sig.rowOf op).spelling ++ " type argument"))
    else .error (.arity (sig.rowOf op).spelling)
  | _ => .error (.shape "operation data")

/-- A row call read at its face with no type argument of the operation's on its head: an
operation that carries none. An operation that carries type arguments and is called without
them is refused by its spelling, never read at the face's placeholder types: `Deferred.make()`
is never typed at a default (`E4-CHECK-CE-013`). -/
def typeFree (sig : Signature Op) : Eff Op → Except ReadRefusal (Eff Op)
  | .perform op r =>
    if (sig.typeArgsOf op).isEmpty then .ok (.perform op r)
    else .error (.arity (sig.rowOf op).spelling)
  | _ => .error (.shape "operation data")

/-- **A row call with the type arguments of its head read** (the state plan's T5, part B). A
call whose head carries type arguments is first read without them, at its face
(`readPerformFace`). Where that names an operation, the type arguments are the operation's:
they are read and installed (`installTypeArgs`). Where it names none, the type arguments are the
row's own declared ones (`Row.typeArgs`): the whole call is read at its face, as a call with no
type argument is, and must name an operation that carries none (`typeFree`). The two readings
do not overlap: a row's declared type arguments are checked in the same arm of the face reader
with or without them on the head (`readRowCall_typeArgs_ne`, `Laws/Codegen/ReadLeaf.lean`). -/
def readCall (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op)
    (spell : String → List RowArg → Option Op) (n : Nat) (x : Expr) : Except ReadRefusal (Eff Op) :=
  match splitHeadTypes x with
  | some (bare, targets) =>
    match readPerformFace classes sig spell n bare with
    | .ok face => installTypeArgs sig targets face
    | .error _ => (readPerformFace classes sig spell n x).bind (typeFree sig)
  | none => (readPerformFace classes sig spell n x).bind (typeFree sig)

/-- A row call read at its face, with the function that followed its arguments installed as the
operation's binder term (`Signature.withTerm`). An operation that carries no term takes no
function: the call is refused by its row's spelling, as an argument list the row does not
print. -/
def installTerm (sig : Signature Op) (f : Term) : Eff Op → Except ReadRefusal (Eff Op)
  | .perform op r =>
    if (sig.termOf op).isSome then .ok (.perform (sig.withTerm op f) r)
    else .error (.arity (sig.rowOf op).spelling)
  | _ => .error (.shape "operation data")

/-- A row call read at its face with no function after its arguments: an operation that carries
no binder term. A term row called without its function is refused by its spelling, never read
at the face's placeholder term. -/
def termFree (sig : Signature Op) : Eff Op → Except ReadRefusal (Eff Op)
  | .perform op r =>
    if (sig.termOf op).isNone then .ok (.perform op r)
    else .error (.arity (sig.rowOf op).spelling)
  | _ => .error (.shape "operation data")

/-- The refusal of a term row whose function carries an annotation the printer never writes:
`ReadRefusal.annotation`, named by the row's spelling and the annotated site (`annotationSite`:
a parameter, or the return). It is not the arity refusal that the face reader gives the whole
call: an annotation and a wrong argument list are two refusals a consumer routes on
(`E4-CHECK-CE-017`, `Test/contracts/faces.contract.md`). `none` unless the call before the last
argument reads (`readCall`) to an operation that carries a term, and the last argument is a
function with such an annotation. -/
def functionAnnotation (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op)
    (spell : String → List RowArg → Option Op) (n : Nat) (x : Expr) : Option ReadRefusal :=
  (lastArgument? x).bind fun split =>
    (annotationSite split.2).bind fun site =>
      match readCall classes sig spell n split.1 with
      | .ok (.perform op _) =>
        if (sig.termOf op).isSome then some (.annotation ((sig.rowOf op).spelling ++ " " ++ site))
        else none
      | _ => none

/-- The row call at a node of level `n`. A call whose last argument is the function of the
current value is a term row's: the call before it is read with its head's type arguments
(`readCall`, over the face reader `readPerformFace`), the function's body as a term one level
up, where the current value is the binder at `n` (`ScopedOp`'s convention), and the term is
installed in the operation read. Any other tree is read the same way and must name an operation
that carries no term. The type arguments are installed before the term, and the two updates are
independent (`LawfulTypeArgs`). Where the reading refuses and the tree is a term row with an
annotated function, the refusal is the annotation's (`functionAnnotation`): what is accepted
does not change. -/
def readPerform (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op)
    (spell : String → List RowArg → Option Op) (n : Nat) (x : Expr) : Except ReadRefusal (Eff Op) :=
  match splitFunction n x with
  | some (call, body) => do
    let typed ← readCall classes sig spell n call
    let f ← readTerm classes (n + 1) body
    installTerm sig f typed
  | none =>
    match readCall classes sig spell n x with
    | .ok typed => termFree sig typed
    | .error why => .error ((functionAnnotation classes sig spell n x).getD why)

/-- The refusal of a tree that no row of its family matches, named by the family. -/
def unread : EffFam → ReadRefusal
  | .layer | .layers => .shape "layer"
  | _ => .shape "expression"

/-- A family a transparent row may hand the same expression to: strictly lower. -/
def famRank : EffFam → Nat
  | .eff => 1
  | _ => 0

/-- The name at the head of a tree, as `Tpl.head?` is of a skeleton. -/
def exprHead? : Expr → Option String
  | .ident name => some name
  | .call (.ident name) _ => some name
  | .call (.generic (.ident name) _) _ => some name
  | _ => none

/-- Where `x` parts from the nearest row of the families a program is read through: the first
row with `x`'s head. For a refusal's message; it decides nothing. -/
def nearestRow (n : Nat) (x : Expr) : Option (List String × String) :=
  match exprHead? x with
  | none => none
  | some head =>
    Templates.table.findSome? fun row =>
      match row.out with
      | .tpl t => if t.head? = some head then Template.explainT n t x else none
      | _ => none

/-- An invocation's printed shape (slice HO-3b): a call of a name on a request and on further
arguments. -/
def invokeView : Expr → Option (String × Expr × List Expr)
  | .call (.ident s) (rq :: fns) => some (s, rq, fns)
  | _ => none

/-- The shape is the tree. -/
theorem invokeView_some {x : Expr} {s : String} {rq : Expr} {fns : List Expr}
    (h : invokeView x = some (s, rq, fns)) : x = .call (.ident s) (rq :: fns) := by
  unfold invokeView at h
  split at h
  · cases h
    rfl
  · cases h

/-- The further arguments are inside the tree: the reader's termination. -/
theorem invokeView_size {x : Expr} {s : String} {rq : Expr} {fns : List Expr}
    (h : invokeView x = some (s, rq, fns)) : sizeOf fns < sizeOf x := by
  rw [invokeView_some h]
  simp only [Expr.call.sizeOf_spec, List.cons.sizeOf_spec]
  omega

/-- The definition a name invokes with programs (decisions row 340, slice HO-3b): the index of
the invocation the name spells, when that definition takes programs. -/
def invokedDef (sig : Signature Op) (spell : String → List RowArg → Option Op) (s : String) :
    Option Nat :=
  match spell s [] with
  | some op =>
    match sig.callOf op with
    | some k =>
      match sig.defOf k with
      | some d => if d.params.isEmpty then none else some k
      | none => none
    | none => none
  | none => none

/-- One row against a tree; `none` when the row does not match. It has no recursion of its own:
the readers of what it captures are handed in, each with the fact that makes the recursion
terminate (a rigid skeleton's captures are strictly inside the tree, `match_below`; a
transparent row hands the SAME tree to a strictly lower family). So what is true of a row is
stated and proved here, once, with the recursion as a hypothesis. -/
def readRow (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op) (spell : String → List RowArg → Option Op) (fam : EffFam)
    (n : Nat) (x : Expr) (row : Templates.Row) (k : Nat)
    (child : (fam' : EffFam) → Nat → (y : Expr) → sizeOf y < sizeOf x →
      Except ReadFailure (EffSelfCarrier Op fam'))
    (children : (fam' : EffFam) → Nat → (ys : List Expr) → sizeOf ys < sizeOf x →
      Except ReadFailure (EffSelfCarrier Op fam'))
    (block : Nat → (ss : List TypeScript.Stmt) → sizeOf ss < sizeOf x →
      Except ReadFailure (EffSelfCarrier Op .stmts))
    (same : (fam' : EffFam) → famRank fam' < famRank fam → Nat →
      Option (Except ReadFailure (EffSelfCarrier Op fam'))) :
    Option (Except ReadFailure (EffSelfCarrier Op fam)) :=
  if row.fam = fam then
    match row.out with
    | .refuse _ | .stmt _ => none
    -- the row call stands last among the program rows: a tree is one when it is nothing else
    | .rowCall =>
      match fam with
      | .eff => some ((readPerform classes sig spell n x).mapError fun why =>
          ⟨[], (why, nearestRow n x)⟩)
      | _ => none
    -- an invocation with programs (slice HO-3b): a call whose head spells the invocation of a
    -- definition that takes programs, on its request and on one function of the binder due at
    -- `n` for each program; the programs read at `n + 1`
    | .invoke =>
      match fam with
      | .eff =>
        match hx : invokeView x with
        | none => none
        | some (s, rq, fns) =>
          match invokedDef sig spell s with
          | none => none
          | some j =>
            match hb : fns.mapM (Effect4.Codegen.Binders.read n [0]) with
            | none => none
            | some bodies => some do
              let request ← (readTerm classes n rq).mapError fun why =>
                Located.under [("invoke", 1)] (ReadFailure.here why)
              let programs ← (children .effs (n + 1) bodies (Nat.lt_of_le_of_lt
                (Effect4.Codegen.Binders.mapM_read_size n [0] fns bodies hb)
                (invokeView_size hx))).mapError (Located.under [("invoke", 2)])
              buildRow .eff "invoke" [.nat j, .term request, .child .effs programs] k
      | _ => none
    | .tpl t =>
      match hσ : matchT n t x with
      | none => none
      | some σ =>
        match argSorts fam row.ctor with
        | none => none
        | some sorts =>
          if hr : t.rigid = true then
            some do
              let args ← readArgs classes sig n row σ
                (fun fam' d y i hy => child fam' d y (match_below n t x σ hr hσ (i, .expr y) hy))
                (fun fam' d ys i hy =>
                  children fam' d ys (match_below n t x σ hr hσ (i, .exprs ys) hy))
                (fun d body i hy => block d body (match_below n t x σ hr hσ (i, .stmts body) hy))
                sorts 0
              buildRow fam row.ctor args k
          else
            match sorts with
            | [.child fam'] =>
              if hk : famRank fam' < famRank fam then
                (same fam' hk (Templates.argDepth fam (.child fam') n 0)).map fun r => do
                  let c ← r.mapError (Located.under [(row.ctor, 0)])
                  buildRow fam row.ctor [.child fam' c] k
              else none
            -- one leaf read of the whole tree, at the depth the printer prints it at
            -- (`Templates.argDepth`), as the child above is handed its depth
            | [sort] =>
              match readLeaf (R := EffSelfCarrier Op) classes sig
                  (Templates.argDepth fam sort n 0) true sort (.expr x) with
              | .ok a => (buildRow fam row.ctor [a] k).toOption.map .ok
              | .error _ => none
            | _ => none
  else none

/-- One statement row against a statement, with the binders its skeleton declares for the
statements after it; `none` when the row does not match. -/
def readStmtRow (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op) (n : Nat) (s : TypeScript.Stmt) (row : Templates.Row)
    (k : Nat)
    (child : (fam' : EffFam) → Nat → (y : Expr) → sizeOf y < sizeOf s →
      Except ReadFailure (EffSelfCarrier Op fam'))
    (children : (fam' : EffFam) → Nat → (ys : List Expr) → sizeOf ys < sizeOf s →
      Except ReadFailure (EffSelfCarrier Op fam'))
    (block : Nat → (ss : List TypeScript.Stmt) → sizeOf ss < sizeOf s →
      Except ReadFailure (EffSelfCarrier Op .stmts)) :
    Option (Except ReadFailure (Stmt Op × Nat)) :=
  if row.fam = .stmt then
    match row.out with
    | .stmt t =>
      match hσ : Template.matchStmt n t s with
      | none => none
      | some σ =>
        match argSorts .stmt row.ctor with
        | none => none
        | some sorts =>
          some do
            let args ← readArgs classes sig n row σ
              (fun fam' d y i hy =>
                child fam' d y (Template.matchStmt_below n t s σ hσ (i, .expr y) hy))
              (fun fam' d ys i hy =>
                children fam' d ys (Template.matchStmt_below n t s σ hσ (i, .exprs ys) hy))
              (fun d body i hy =>
                block d body (Template.matchStmt_below n t s σ hσ (i, .stmts body) hy))
              sorts 0
            let st ← buildRow .stmt row.ctor args k
            .ok (st, t.declares)
    | _ => none
  else none

mutual
  /-- `readT sig spell fam n x`: the first row of `fam` that reads `x` (`readRow`); `none` when
  no row matches. -/
  def readT (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op) (spell : String → List RowArg → Option Op)
      (fam : EffFam) (n : Nat) (x : Expr) : Option (Except ReadFailure (EffSelfCarrier Op fam)) :=
    Templates.table.zipIdx.findSome? fun (row, k) =>
      readRow classes sig spell fam n x row k
        (fun fam' d y _ => (readT classes sig spell fam' d y).getD (.error (.here (unread fam'))))
        (fun fam' d ys _ => readSpine classes sig spell fam' d ys)
        (fun d body _ => readStmts classes sig spell d body)
        (fun fam' _ d => readT classes sig spell fam' d x)
  termination_by (sizeOf x, famRank fam)

  /-- A spine of programs or of layers, item by item. -/
  def readSpine (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op) (spell : String → List RowArg → Option Op)
      (fam : EffFam) (n : Nat) (xs : List Expr) : Except ReadFailure (EffSelfCarrier Op fam) :=
    match fam, xs with
    | .effs, [] => .ok .nil
    | .effs, y :: rest => do
      let e ← ((readT classes sig spell .eff n y).getD (.error (.here (unread .eff)))).mapError
        (Located.under [("cons", 0)])
      let es ← (readSpine classes sig spell .effs n rest).mapError (Located.under [("cons", 1)])
      .ok (.cons e es)
    | .layers, [] => .ok .nil
    | .layers, y :: rest => do
      let l ← ((readT classes sig spell .layer n y).getD (.error (.here (unread .layer)))).mapError
        (Located.under [("cons", 0)])
      let ls ← (readSpine classes sig spell .layers n rest).mapError (Located.under [("cons", 1)])
      .ok (.cons l ls)
    | _, _ => .error (.here readDefect)
  termination_by (sizeOf xs, 0)

  /-- The spine of statements: each statement through the first statement row that reads it
  (`readStmtRow`), the rest under the binders that row's skeleton declares, as the printer's
  spine threads them. -/
  def readStmts (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op) (spell : String → List RowArg → Option Op)
      (n : Nat) (stmts : List TypeScript.Stmt) : Except ReadFailure (Stmts Op) :=
    match stmts with
    | [] => .ok .nil
    | s :: rest =>
      let byRow := Templates.table.zipIdx.findSome? fun (row, k) =>
        readStmtRow classes sig n s row k
          (fun fam' d y _ => (readT classes sig spell fam' d y).getD (.error (.here (unread fam'))))
          (fun fam' d ys _ => readSpine classes sig spell fam' d ys)
          (fun d body _ => readStmts classes sig spell d body)
      match byRow with
      | some r => do
        let (st, declared) ← r.mapError (Located.under [("cons", 0)])
        let tail ← (readStmts classes sig spell (n + declared) rest).mapError
          (Located.under [("cons", 1)])
        .ok (.cons st tail)
      | none => .error (Located.under [("cons", 0)] (ReadFailure.here (stmtRefusal s)))
  termination_by (sizeOf stmts, 0)
end

/-- A program from a tree whose binders carry the printer's names, at environment length `n`,
under the module's payload classes: the binder at position `i` is `Var.name i`. -/
def readMintedAt (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op)
    (spell : String → List RowArg → Option Op) (n : Nat) (x : Expr) :
    Except ReadFailure (Eff Op) :=
  (readT classes sig spell .eff n x).getD (.error (.here (unread .eff)))

/-- A program from a tree, at environment length `n`, under the module's payload classes. The
printer's text reads as it stands (`readMintedAt`). Any other text reads after the renaming of
its binders to the printer's names, each use resolved to its nearest binder (`Rename.expr`), so
an author names binders as they like. -/
def readEffAt (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op)
    (spell : String → List RowArg → Option Op) (n : Nat) (x : Expr) :
    Except ReadFailure (Eff Op) :=
  match readMintedAt classes sig spell n x with
  | .ok e => .ok e
  | .error _ => Rename.expr (Rename.mint n) x >>= readMintedAt classes sig spell n

/-- The same with the refusal alone: where it happened is `readEffAt`'s. -/
def readEff (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op) (spell : String → List RowArg → Option Op)
    (n : Nat) (x : Expr) : Except ReadRefusal (Eff Op) :=
  (readEffAt classes sig spell n x).mapError (·.reason.1)

/-- A layer from a tree whose binders carry the printer's names. A layer is closed: its bodies
are read at environment length `0`. -/
def readLayerMintedAt (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op)
    (spell : String → List RowArg → Option Op) (x : Expr) : Except ReadFailure (LayerTerm Op) :=
  (readT classes sig spell .layer 0 x).getD (.error (.here (unread .layer)))

/-- A layer from a tree: the printer's text as it stands, any other text after the renaming of
its binders, from no binder. -/
def readLayerAt (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op)
    (spell : String → List RowArg → Option Op) (x : Expr) : Except ReadFailure (LayerTerm Op) :=
  match readLayerMintedAt classes sig spell x with
  | .ok l => .ok l
  | .error _ => Rename.expr [] x >>= readLayerMintedAt classes sig spell

def readLayer (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op) (spell : String → List RowArg → Option Op)
    (x : Expr) : Except ReadRefusal (LayerTerm Op) :=
  (readLayerAt classes sig spell x).mapError (·.reason.1)

end TableReader

/-- A block's leading class declarations (decisions row 120: the module declares its payload
classes first) and the declarations after them. -/
def splitClasses : List TypeScript.Decl → List TypeScript.ClassDecl × List TypeScript.Decl
  | .classDecl c :: rest => ((splitClasses rest).1.cons c, (splitClasses rest).2)
  | ds => ([], ds)

/-- The payload classes a block declares (`Classes.readClassDecls` of its leading class
declarations), when every one reads back. A tag declared twice reads as its first declaration;
the checked boundary compares the classes with the printer's (`Codegen.envelopeCheck`). -/
def blockClasses (decls : List TypeScript.Decl) : Option Effect4.Codegen.Classes.Classes :=
  Effect4.Codegen.Classes.readClassDecls (splitClasses decls).1

/-! ## A definition block (decisions row 328, slice PROC-3) -/

/-- Whether a constant is a service's key or layer (`printService`): a call of
`Context.Service` or of `Layer.effect`. A definition constant is an arrow, so it is neither. -/
def isServiceConst (c : TypeScript.ConstDecl) : Bool :=
  match c.value with
  | .call (.generic (.ident "Context.Service") _) _ => true
  | .call (.ident "Layer.effect") _ => true
  | _ => false

/-- The leading definition constants of a block's declarations, and the declarations after
them. A definition constant is a constant whose name carries no layer path (`printDef`), and
that is no service's key or layer; the printer refuses a definition name that carries a path. -/
def defsPrefix : List TypeScript.Decl → List TypeScript.ConstDecl × List TypeScript.Decl
  | .const c :: rest =>
    match LayerTerm.readRefName c.name with
    | none =>
      if isServiceConst c then ([], .const c :: rest)
      else ((defsPrefix rest).1.cons c, (defsPrefix rest).2)
    | some _ => ([], .const c :: rest)
  | ds => ([], ds)

/-- The service constants after a block's definitions, and the declarations after them. -/
def servicePrefix : List TypeScript.Decl → List TypeScript.ConstDecl × List TypeScript.Decl
  | .const c :: rest =>
    match LayerTerm.readRefName c.name with
    | none =>
      if isServiceConst c then ((servicePrefix rest).1.cons c, (servicePrefix rest).2)
      else ([], .const c :: rest)
    | some _ => ([], .const c :: rest)
  | ds => ([], ds)

/-- Whether an expression is the tuple of the arguments `args`, as `argTuple` writes it. -/
def isArgTuple : List String → Expr → Bool
  | [a], .ident x => decide (x = a)
  | a :: rest@(_ :: _), .call (.ident "pair") [.ident x, t] => decide (x = a) && isArgTuple rest t
  | _, _ => false

/-- Whether an expression is the request that a method's closure passes its definition, the
state `a0` and then its arguments, as `methodRequest` writes it. -/
def isMethodRequest (args : List String) (e : Expr) : Bool :=
  match args, e with
  | [], .ident x => decide (x = Var.name 0)
  | _ :: _, .call (.ident "pair") [.ident x, t] => decide (x = Var.name 0) && isArgTuple args t
  | _, _ => false

/-- A name that a method's closure passes on as it is: one of its definition's programs (slice
HO-5). -/
def passedName : Expr → Option String
  | .ident x => some x
  | _ => none

/-- A method's closure in a service's layer: its name, read off its key (`Names.methodName`, the
inverse of the printer's `Names.methodKey`), the name of the definition it calls, and its arity,
the number of its arguments. The closure is the printer's whole: its parameters are `a1` to `an`,
then the definition's programs by their names, and it passes its definition exactly the state and
its arguments (`methodRequest`), then each program as it is (slice HO-5). So the arity is the
parameters less the programs passed on. Any other closure refuses, since its call answers
otherwise (Codex's CO6B-READ), and so does a key that no admitted name spells. Its parameters'
type annotations are not read: they are erased in the run. -/
def readServiceMethod : String × Expr → Option (String × String × Nat)
  | (k, .lambda params (.call (.ident d) (arg :: passed)) none) =>
    match Effect4.Codegen.Names.methodName k, passed.mapM passedName with
    | some m, some names =>
      if decide (params.map (·.name) = argNames (params.length - names.length) ++ names) &&
          isMethodRequest (argNames (params.length - names.length)) arg then
        some (m, d, params.length - names.length)
      else none
    | _, _ => none
  | _ => none

/-- A service's layer (`printService`): its name, its initial program's name, and its methods.
The state's binder is the printer's `a0`, with no annotation. -/
def readServiceLayer (c : TypeScript.ConstDecl) :
    Option (String × String × List (String × String × Nat)) :=
  match c.value with
  | .call (.ident "Layer.effect") [.ident s, .call (.ident "Effect.map")
      [.call (.ident init) [], .arrowBlock [p] [.ret (.object closures)] none]] =>
    if decide (p = { name := Var.name 0 }) then
      (closures.mapM readServiceMethod).map fun methods => (s, init, methods)
    else none
  | _ => none

/-- Whether a constant is the key of service `s`, as `printService` writes it:
`const s = Context.Service<"s", Shape>("s")`. The shape's types are not read: they are erased in
the run. -/
def isServiceKey (s : String) (key : TypeScript.ConstDecl) : Bool :=
  decide (key.name = s) &&
    match key.value with
    | .call (.generic (.ident "Context.Service") [.literal l, .object _]) [.str s'] =>
      decide (l = s) && decide (s' = s)
    | _ => false

/-- A block's service constants, read as `printServices` writes them: each service's key and
then its layer, the layer named for the key. Every constant is one of these, or the reading
refuses: none is dropped (Codex's CO6B-READ). -/
def readServices : List TypeScript.ConstDecl →
    Option (List (String × String × List (String × String × Nat)))
  | [] => some []
  | key :: layer :: rest => do
    let info ← readServiceLayer layer
    if isServiceKey info.1 key && decide (layer.name = info.1 ++ "Layer") then
      let infos ← readServices rest
      pure (info :: infos)
    else none
  | [_] => none

/-- The role that a block's services give a definition, by its name: the initial program of the
service whose layer runs it, the method of the service whose layer calls it, or plain. -/
def roleOf (services : List (String × String × List (String × String × Nat))) (name : String) :
    DefRole :=
  match services.find? (fun sv => decide (sv.2.1 = name)) with
  | some sv => .serviceInit sv.1
  | none =>
    match (services.flatMap fun sv => sv.2.2.map fun m => (sv.1, m)).find?
        (fun x => decide (x.2.2.1 = name)) with
    | some (s, m, _, arity) => .serviceMethod s m arity
    | none => .plain

/-- A parameter's declaration from its binder in a definition's header, the inverse of
`paramType` (slice HO-3): `name: (a0: Request) => Effect.Effect<A, E, never>`, each column read
by the checked type reader under the module's `TypeEnv`, so a column that names a payload class
reads as the class's record (decisions row 120). -/
def readParam (env : Effect4.Codegen.Classes.TypeEnv)
    (p : TypeScript.Parameter) : Except ReadRefusal ParamDecl :=
  match p.type with
  | some (.function [(binder, request)]
      (.name ["Effect", "Effect"] [answer, error, .name ["never"] []])) =>
    if binder = Var.name 0 then
      match Effect4.Codegen.Classes.readTyChecked env request,
          Effect4.Codegen.Classes.readTyChecked env answer,
          Effect4.Codegen.Classes.readTyChecked env error with
      | some request, some answer, some error => .ok { name := p.name, request, answer, error }
      | _, _, _ => .error (.shape "definition")
    else .error (.shape "definition")
  | _ => .error (.shape "definition")

/-- A definition's declaration and its printed body from its constant, the inverse of
`printDef`'s header: `(a0: Request): Effect.Effect<A, E, R> => body`. Each column is read by the
checked type reader under the module's `sig.typeEnv classes`, so a column that names a payload
class reads as the class's record (decisions row 120), and the requirement row `R` by the
requirement reader at the signature's scope (`readKeys`), so a definition that requires a service
reads back with its keys (decisions row 378 (20): an application's initial program requires the
keys of its rows), each key read by its name (row 378 (22)). -/
def readDefHead (sig : Signature Op) (classes : Effect4.Codegen.Classes.Classes)
    (c : TypeScript.ConstDecl) : Except ReadRefusal (DefDecl × Expr) :=
  let env := sig.typeEnv classes
  match c.value with
  | .lambda (⟨parameter, some request⟩ :: ps) body
      (some (.name ["Effect", "Effect"] [answer, error, requires])) =>
    if parameter = Var.name 0 then
      match Effect4.Codegen.Classes.readTyChecked env request,
          Effect4.Codegen.Classes.readTyChecked env answer,
          Effect4.Codegen.Classes.readTyChecked env error,
          readKeys sig requires with
      | some request, some answer, some error, .ok keys => do
        let params ← ps.mapM (readParam env)
        .ok ({ name := c.name, request, answer, error, requires := keys.elems, params }, body)
      | _, _, _, _ => .error (.shape "definition")
    else .error (.shape "definition")
  | _ => .error (.shape "definition")

/-- A parameter whose binder reads back under `env`: its three columns are readable types (slice
HO-3). -/
def ParamDecl.readable (env : Effect4.Codegen.Classes.TypeEnv := {})
    (q : ParamDecl) : Bool :=
  Effect4.Codegen.Classes.ReadableTy env q.request &&
    Effect4.Codegen.Classes.ReadableTy env q.answer &&
    Effect4.Codegen.Classes.ReadableTy env q.error

/-- **A declaration that reads back from its printed header** under `env`: its three columns are
readable types (`ReadableTy`), its requirement row is canonical (ascending with no key twice, the
row the header prints and `readKeys` reads back), its name carries no layer path, and each
parameter's columns are readable types (slice HO-3). A header prints no role: a block's services
give them back (`roleOf`). The domain of `readDefHead`'s retraction up to the role
(`readDefHead_printDef`, `Laws/Codegen/Module.lean`). -/
def DefDecl.readable (env : Effect4.Codegen.Classes.TypeEnv := {})
    (d : DefDecl) : Bool :=
  Effect4.Codegen.Classes.ReadableTy env d.request &&
    Effect4.Codegen.Classes.ReadableTy env d.answer &&
    Effect4.Codegen.Classes.ReadableTy env d.error &&
    decide ((Effect4.Machine.Env.Requirement.ofList d.requires).elems = d.requires) &&
    (LayerTerm.readRefName d.name).isNone && d.params.all (ParamDecl.readable env)

/-- A spelling map extended by names: a name that `nameIdx` indexes, with no trailing arguments,
spells the operation of its index (`mk k`); every other spelling is the map's own. A block's map
(`defsSpell`) and a body's (`paramsSpell`) are two; their one law is `LawfulSpelling.extend`
(`Laws/Codegen/Definitions.lean`). -/
def namedSpell (mk : Nat → Op) (nameIdx : String → Option Nat)
    (spell : String → List RowArg → Option Op) (s : String) (names : List RowArg) : Option Op :=
  match names, nameIdx s with
  | [], some k => some (mk k)
  | _, _ => spell s names

/-- The spelling map of a block: a definition's name, with no trailing arguments, spells the
invocation of that definition (`call k`); every other spelling is the map's own. -/
def defsSpell (call : Nat → Op) (decls : List DefDecl) (spell : String → List RowArg → Option Op) :
    String → List RowArg → Option Op :=
  namedSpell call (fun s => decls.findIdx? (·.name == s)) spell

/-- The spelling map of a body (slice HO-3): a parameter's name, with no trailing arguments,
spells the run of that parameter (`param i`); every other spelling is the block's. -/
def paramsSpell (param : Nat → Op) (ps : List ParamDecl)
    (spell : String → List RowArg → Option Op) : String → List RowArg → Option Op :=
  namedSpell param (fun s => ps.findIdx? (·.name == s)) spell

/-- A body's own layer from its constant at the top of the suspension, `let L_<path> = <layer>`
(decisions row 341, step 3), the inverse of `printLocal`: the path its name carries, and the
layer. A name that is no canonical path spelling, and an annotated constant, are refused. -/
def readLocal (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op)
    (spell : String → List RowArg → Option Op) :
    TypeScript.Stmt → Except ReadRefusal (List Nat × LayerTerm Op)
  | .letInit name value none =>
    match LayerTerm.readRefName name with
    | some t =>
      if LayerTerm.refName t = name then
        readLayer classes sig spell value >>= fun l => .ok (t, l)
      else .error (.shape "definition")
    | none => .error (.shape "definition")
  | _ => .error (.shape "definition")

/-- A reader of a module's program pieces, at the module's classes, a signature, a spelling map
and an environment's length: the inverse of a piece printer (`PiecePrint`). The raw reader is
`readEff`. The typed reader erases a typed print's inserted type arguments first (`readTyped`,
`Codegen/EraseTypes.lean`). One module reader serves both (`readModuleWith`). -/
abbrev PieceRead (Op : Type) :=
  Effect4.Codegen.Classes.Classes → Signature Op → (String → List RowArg → Option Op) → Nat →
    Expr → Except ReadRefusal (Eff Op)

/-- A definition's body from its printed suspension, read at environment length `1` by the piece
reader `rd`, with the body's own layers (decisions row 341, step 3): the inverse of
`suspension`. The plain form `Effect.suspend(() => body)` holds none; the block form
`Effect.suspend(() => { let L_<path> = …; return body })` holds one per constant before the
`return`, each at the path its name carries. -/
def readDefBodyWith (rd : PieceRead Op) (classes : Effect4.Codegen.Classes.Classes)
    (sig : Signature Op) (spell : String → List RowArg → Option Op) (x : Expr) :
    Except ReadRefusal (Eff Op × List (List Nat × LayerTerm Op)) :=
  match x with
  | .call (.ident "Effect.suspend") [.arrow none y] =>
    rd classes sig spell 1 y >>= fun body => .ok (body, [])
  | .call (.ident "Effect.suspend") [.arrowBlock [] stmts none] =>
    match stmts.getLast? with
    | some (.ret y) =>
      stmts.dropLast.mapM (readLocal classes sig spell) >>= fun locals =>
      rd classes sig spell 1 y >>= fun body => .ok (body, locals)
    | _ => .error (.shape "definition")
  | _ => .error (.shape "definition")

/-- The bodies of a block, in order, each at the signature and the spelling map its parameters
extend (slice HO-3), and the bodies' own layers, body after body (decisions row 341, step 3). -/
def readDefBodiesWith (rd : PieceRead Op) (classes : Effect4.Codegen.Classes.Classes)
    (sig : Signature Op) (spell : String → List RowArg → Option Op) (param : Nat → Op) :
    List (DefDecl × Expr) → Except ReadRefusal (Effs Op × List (List Nat × LayerTerm Op))
  | [] => .ok (.nil, [])
  | (d, x) :: rest =>
    readDefBodyWith rd classes (sig.withParams d.params) (paramsSpell param d.params spell) x >>= fun b =>
    readDefBodiesWith rd classes sig spell param rest >>= fun bs =>
    .ok (.cons b.1 bs.1, b.2 ++ bs.2)

/-- A layer declaration back to its path and its layer: `const L_<path> = <layer>`. -/
def readLayerDecl (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op)
    (spell : String → List RowArg → Option Op) :
    TypeScript.Decl → Except ReadRefusal (List Nat × LayerTerm Op)
  | .const c =>
    match LayerTerm.readRefName c.name with
    | some t =>
      if LayerTerm.refName t = c.name then do
        let l ← readLayer classes sig spell c.value
        .ok (t, l)
      else .error (.shape "module")
    | none => .error (.shape "module")
  | _ => .error (.shape "module")

/-- A path in a block's module layers: its head is the block's child `2`. -/
def inModulePath (p : List Nat) : Bool := decide (p.head? = some 2)

/-- The block's module layers from its read layer declarations (decisions row 341, step 2): the
declarations whose paths stand in the module, which must be `Path.layerPath 0`, `1`, … in order,
as the printer writes them (`printModuleLayers`); `none` otherwise. -/
def moduleLayersOf (ds : List (List Nat × LayerTerm Op)) : Option (LayerTerms Op) :=
  let ms := ds.filter fun d => inModulePath d.1
  if ms.map (·.1) = (List.range ms.length).map Path.layerPath then
    some (LayerTerms.ofList (ms.map (·.2)))
  else none

/-- A declaration block back to the program (the host rows slice): its leading class
declarations read as the payload classes the rest is read under (decisions row 120), then the
services of the row namespaces of `rows`, exactly as the file declares them (`readRowServices`,
decisions row 378 (19)): the table's rows for a file (`ModuleEmission.file`), none for the
envelope that a host wraps (`ModuleEmission.module`). Then every
`const L_<path> = <layer>` read as a layer at the path its name carries and put back at that
path (`Refs.lean` `restoreAll`, ancestors first), the last declaration the main program.
The program reconstruction law applies to successfully printed modules under its stated
readability and hoisting premises. This raw reader ignores declaration type annotations,
export flags and the main declaration's name; it is not exact source-module admission.
A class declaration that does not read back returns `shape "class"`; services other than the
rows' return `shape "row services"`; malformed declaration forms, layer paths and failed
restoration return `shape "module"`.

Leading definition constants (`defsPrefix`) read as a definition block: each header as its
declaration, its columns under the module's classes (`readDefHead`), and the bodies, the layers
and the main program at the block's signature, through the spelling map that the block extends
(`defsSpell`). `call k` is the operation that invokes definition `k` (`NativeOp.call` at the
native signature), and `param i` the run of a body's parameter `i` (`NativeOp.param`), whose name
its body's spelling map reads (`paramsSpell`, slice HO-3). The layers whose paths stand in the
module (`2 :: …`, decisions row 341, step 2) are the block's module layers, the `k`-th at
`Path.layerPath k` (`moduleLayersOf`); the others, and each body's own layers from its suspension
(step 3), are put back at their paths.

The main program and the bodies are read by the piece reader `rd`, the layers by `readLayer`. -/
def readModuleWith (rd : PieceRead Op) (sig : Signature Op)
    (spell : String → List RowArg → Option Op) (call : Nat → Op) (param : Nat → Op)
    (rows : List Row) (decls : List TypeScript.Decl) :
    Except ReadRefusal (Eff Op) :=
  match blockClasses decls with
  | none => .error (.shape "class")
  | some classes =>
    match readRowServices sig rows (splitClasses decls).2 with
    | none => .error (.shape "row services")
    | some block =>
    match block.getLast?, block.dropLast with
    | some (.const main), earlier =>
      match defsPrefix earlier with
      | ([], layerDecls) => do
        let e ← rd classes sig spell 0 main.value
        let ds ← layerDecls.mapM (readLayerDecl classes sig spell)
        match e.restoreAll ds with
        | some e' => .ok e'
        | none => .error (.shape "module")
      | (c :: cs, afterDefs) => do
        let heads ← (c :: cs).mapM (readDefHead sig classes)
        let (serviceConsts, layerDecls) := servicePrefix afterDefs
        let some services := readServices serviceConsts | .error (.shape "service")
        let defs := heads.map fun h => { h.1 with role := roleOf services h.1.name }
        let sig' := sig.withDefs defs
        let spell' := defsSpell call defs spell
        let bodies ← readDefBodiesWith rd classes sig' spell' param heads
        let e ← rd classes sig' spell' 0 main.value
        let ds ← layerDecls.mapM (readLayerDecl classes sig' spell')
        let some layers := moduleLayersOf ds | .error (.shape "module")
        match (Eff.defs defs bodies.1 e layers).restoreAll
            (bodies.2 ++ ds.filter fun d => !inModulePath d.1) with
        | some e' => .ok e'
        | none => .error (.shape "module")
    | _, _ => .error (.shape "module")

/-- The raw module reader: each program piece by `readEff`, which refuses an inserted type
argument. The typed reader is `readModuleTyped` (`Codegen/PrintTyped.lean`). -/
abbrev readModule (sig : Signature Op) (spell : String → List RowArg → Option Op)
    (call : Nat → Op) (param : Nat → Op) (rows : List Row) (decls : List TypeScript.Decl) :
    Except ReadRefusal (Eff Op) :=
  readModuleWith readEff sig spell call param rows decls

/-- The reader after the printer: the executed shadow of `read_print`, under the classes the
program's constructions name (`classesOf`, what its module declares; an operation's binder term
is read through `ScopedOp.term?`). The printer's refusal alphabet is not the reader's, so a
printer refusal is reported as the `shape` named `printer`. -/
def roundTrip [ScopedOp Op] (sig : Signature Op) (spell : String → List RowArg → Option Op)
    (n : Nat) (e : Eff Op) : Except ReadRefusal (Eff Op) :=
  match print sig n e with
  | .ok x => readEff (classesOf e) sig spell n x
  | .error _ => .error (.shape "printer")

/-- The program comes back from its own printing: the domain of the round trip, as the round
trip. What it excludes is listed in the module note. -/
def readable [DecidableEq Op] [ScopedOp Op] (sig : Signature Op)
    (spell : String → List RowArg → Option Op) (n : Nat) (e : Eff Op) : Bool :=
  match roundTrip sig spell n e with
  | .ok e' => decide (e' = e)
  | .error _ => false

/-- `readable` is the round trip. -/
theorem roundTrip_eq [DecidableEq Op] [ScopedOp Op] {sig : Signature Op}
    {spell : String → List RowArg → Option Op} {n : Nat} {e : Eff Op}
    (hr : readable sig spell n e = true) : roundTrip sig spell n e = .ok e := by
  unfold readable at hr
  split at hr
  · rename_i e' he
    rw [he, of_decide_eq_true hr]
  · cases hr

/-- The program reads back from whatever the printer prints of it, under a module's payload
classes: the premise the module law composes, stated of any reader. -/
def ReadsBack (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op)
    (spell : String → List RowArg → Option Op) (n : Nat) (e : Eff Op) : Prop :=
  ∀ x, print sig n e = .ok x → readEff classes sig spell n x = .ok e

/-- **A piece reads back by a pair of a piece printer and a piece reader**: whatever `pp` prints of
it at its signature and environment, `rd` reads back to it at the environment's length. The
plain pair is `ReadsBack`'s; the module laws are stated of any pair
(`readModuleWith_printModuleWith`, `Laws/Codegen/Module.lean`). -/
def ReadsBackBy (pp : PiecePrint Op) (rd : PieceRead Op) (classes : Effect4.Codegen.Classes.Classes)
    (sig : Signature Op) (spell : String → List RowArg → Option Op) (env : TyEnv) (e : Eff Op) :
    Prop :=
  ∀ x, pp sig env e = .ok x → rd classes sig spell env.length x = .ok e

/-- The same of a layer. -/
def LayerTerm.ReadsBack (classes : Effect4.Codegen.Classes.Classes) (sig : Signature Op)
    (spell : String → List RowArg → Option Op) (l : LayerTerm Op) : Prop :=
  ∀ x, printLayer sig l = .ok x → readLayer classes sig spell x = .ok l

theorem ReadsBack.of_readable [DecidableEq Op] [ScopedOp Op] {sig : Signature Op}
    {spell : String → List RowArg → Option Op} {n : Nat} {e : Eff Op}
    (hr : readable sig spell n e = true) : ReadsBack (classesOf e) sig spell n e := by
  intro x hp
  have h := roundTrip_eq hr
  unfold roundTrip at h
  rw [hp] at h
  exact h

/-! ## What the printer loses -/

/-- The trailing arguments an argument list prints as, when every argument prints as one: a
variable as its binder's name, the unit literal as the name `undefined`, a string literal as
itself (`rowArgs?` of `printTerms`). -/
def Terms.rowArgs? : Terms → Option (List RowArg)
  | .nil => some []
  | .cons (.var index) rest => (rowArgs? rest).map (.name (Var.name index) :: ·)
  | .cons (.lit .unit) rest => (rowArgs? rest).map (.name "undefined" :: ·)
  | .cons (.lit (.str v)) rest => (rowArgs? rest).map (.str v :: ·)
  | .cons _ _ => none

/-- No row of the table reads the head `atom` on these arguments, in either of the two
readings `readRowCall` tries. -/
def noRow (spell : String → List RowArg → Option Op) (atom : String) (args : Terms) : Bool :=
  ((args.rowArgs?).bind (spell atom)).isNone &&
    match args with
    | .cons _ rest =>
      ((rest.rowArgs?).bind (spell atom)).isNone &&
        match rest with
        | .cons _ names => ((names.rowArgs?).bind (spell atom)).isNone
        | .nil => true
    | .nil => true

/-- What the printer keeps of a row's request: nothing on a value row or a `unit` request
(the request must then be exactly the unit literal), the term otherwise. A tuple-call
row keeps a `pair` application of scoped components or a scoped variable; a `pair` whose
printed components spell the saved-variable form `fst(a)`, `snd(a)` reads back as that
variable and is outside the image (source-repairs §18). -/
def tupleRequestReadable (n : Nat) (request : Term) : Bool :=
    match pairArgs? request with
    | some (x, y) =>
      x.scoped n && y.scoped n && (savedVar? (printTerm n x) (printTerm n y)).isNone
    | none =>
      -- the requests whose printed form is one identifier: a binder, or `undefined`
      match request with
      | .var _ => request.scoped n
      | .lit .unit => true
      | _ => false

/-- A sufficient readable-domain condition for service keys: an ordinary key
with a known carrier needs its structural target representation. The distinguished
scope key prints directly as `Scope.Scope`, independently of its carrier. -/
def keyReadable (sig : Signature Op) (key : ServiceKey) : Bool :=
  match sig.serviceTy key with
  | none => true
  | some ty => (Effect4.Codegen.Types.ofTy ty).isSome

/-- The raw printed-image domain includes structural type-argument representability
for call and method rows. Value rows do not print their type arguments. -/
def requestReadable (row : Row) (n : Nat) (request : Term) : Bool :=
  match row.shape with
  | .value => decide (request = .lit .unit)
  | .call =>
    (rowTypeArgs row).isSome &&
      if row.request = Ty.unit then decide (request = .lit .unit) else request.scoped n
  | .tupleCall => (rowTypeArgs row).isSome && tupleRequestReadable n request
  | .method =>
    (rowTypeArgs row).isSome && match pairArgs? request with
    | some (receiver, args) =>
      receiver.scoped n &&
        if (methodArgsRow row).shape = .tupleCall then tupleRequestReadable n args
        else if (methodArgsRow row).request = Ty.unit then decide (args = .lit .unit)
        else args.scoped n
    | none => false

/-- A row's printed head reads back (`printRowHead`): a value row prints none, and another
row's declared type arguments have a legacy spelling (`rowTypeArgs`). A row the printer refuses
by name (`PrintRefusal.typeSpelling`) is outside: a row whose declared type argument has no
legacy reading. An operation's own type arguments are not the row's (`typeArgsReadable`). -/
def rowHeadReadable (row : Row) : Bool :=
  decide (row.shape = .value) || (rowTypeArgs row).isSome

/-- An operation's binder term reads back at a node of level `n` on its row: the term is in
scope one level up (the current value is the binder at `n`, `ScopedOp`'s convention), the
module's classes cover its class constructions, no list fold in it states its accumulator's
type (a stated type is printed and not read), and the row prints a call, which carries the
term's function (`withFunction`). An operation that carries no term reads back. -/
def termReadable (classes : Effect4.Codegen.Classes.Classes) (n : Nat) (row : Row) :
    Option Term → Bool
  | none => true
  | some f =>
    f.scoped (n + 1) && f.covers classes && f.unannotated && !decide (row.shape = .value)

/-- An operation's type arguments read back on its row: each is a readable type under `{}`
(`Classes.ReadableTy {}`: the checked type reader answers it from its own printed spelling), and
the row prints a call that declares no type argument of its own, which carries them on its head
(`withHeadTypes`). An operation that carries none reads back. A type outside `ReadableTy` is
outside this domain, whatever it prints as: `Deferred.make` at `int` prints
`Deferred.make<number, …>()`, which reads at `nat`. -/
def typeArgsReadable (row : Row) : List Ty → Bool
  | [] => true
  | ty :: tys =>
    (ty :: tys).all (Effect4.Codegen.Classes.ReadableTy {}) && !decide (row.shape = .value) &&
      row.typeArgs.isEmpty

/-! ## What the reader needs of a signature -/

/-- **What a reader needs of an operation's type arguments** (`Signature.typeArgsOf`,
`Signature.withTypeArgs`; the state plan's T5, part B). The row does depend on them: its answer
and error columns hold them. So the first law is stated on the columns that stay fixed
(`Row.callColumns`), and the restored operation owns the rest. The next four say that replacing
the type arguments is an exact update at the operation's own arity. The last three say that this
update and the binder term's (`Signature.withTerm`) are independent: they commute, and each
leaves the other's reading as it is. The laws hold for any signature; nothing here rests on how
the native constructors happen to separate the two. -/
structure LawfulTypeArgs (sig : Signature Op) : Prop where
  /-- The columns of the row that a printed call shows do not depend on the operation's type
  arguments: the spelling, the shape, the trailing arguments, the request and the declared type
  arguments. -/
  call : ∀ op tys, (sig.rowOf (sig.withTypeArgs op tys)).callColumns = (sig.rowOf op).callColumns
  /-- Replacing the type arguments by a list of the operation's own arity installs the list. -/
  typeArgsOf_withTypeArgs : ∀ op tys, tys.length = (sig.typeArgsOf op).length →
    sig.typeArgsOf (sig.withTypeArgs op tys) = tys
  /-- The arity is fixed: an operation carries as many type arguments after any replacement. -/
  length_typeArgsOf : ∀ op tys,
    (sig.typeArgsOf (sig.withTypeArgs op tys)).length = (sig.typeArgsOf op).length
  /-- Replacing an operation's type arguments by themselves is the operation. -/
  withTypeArgs_typeArgsOf : ∀ op, sig.withTypeArgs op (sig.typeArgsOf op) = op
  /-- Replacing the type arguments twice is replacing them once. -/
  withTypeArgs_withTypeArgs : ∀ op tys tys',
    sig.withTypeArgs (sig.withTypeArgs op tys) tys' = sig.withTypeArgs op tys'
  /-- The two updates commute. -/
  withTypeArgs_withTerm : ∀ op tys f,
    sig.withTypeArgs (sig.withTerm op f) tys = sig.withTerm (sig.withTypeArgs op tys) f
  /-- Replacing the type arguments leaves the binder term's reading as it is. -/
  termOf_withTypeArgs : ∀ op tys,
    (sig.termOf (sig.withTypeArgs op tys)).map (·.term) = (sig.termOf op).map (·.term)
  /-- Replacing the binder term leaves the type arguments' reading as it is. -/
  typeArgsOf_withTerm : ∀ op f, sig.typeArgsOf (sig.withTerm op f) = sig.typeArgsOf op

/-- A signature whose operations carry no type argument meets the laws: the default hooks, for
one, by `LawfulTypeArgs.ofNone (fun _ => rfl) (fun _ _ => rfl)`. -/
theorem LawfulTypeArgs.ofNone {sig : Signature Op} (hnone : ∀ op, sig.typeArgsOf op = [])
    (hfixed : ∀ op tys, sig.withTypeArgs op tys = op) : LawfulTypeArgs sig where
  call := fun op tys => by rw [hfixed]
  typeArgsOf_withTypeArgs := fun op tys h => by
    rw [hfixed, hnone]
    rw [hnone] at h
    exact (List.eq_nil_of_length_eq_zero h).symm
  length_typeArgsOf := fun op tys => by rw [hfixed]
  withTypeArgs_typeArgsOf := fun op => hfixed op _
  withTypeArgs_withTypeArgs := fun op tys tys' => by rw [hfixed, hfixed, hfixed]
  withTypeArgs_withTerm := fun op tys f => by rw [hfixed, hfixed]
  termOf_withTypeArgs := fun op tys => by rw [hfixed]
  typeArgsOf_withTerm := fun op f => by rw [hnone, hnone]

/-- **The laws of a signature's row keys.** `spell` inverts the row table on (spelling, trailing
arguments) at every row whose head reads back (`rowHeadReadable`), up to the operation's binder
term and its type arguments: it answers the operation's face (`Signature.face`), since a row's
key shows neither. A value row has no trailing arguments (the printer drops them), and no
spelling or trailing name is a binder name, `undefined`, or a reserved head. The next five laws
are what a reader needs of an operation's binder term (`Signature.termOf`,
`Signature.withTerm`): the row does not depend on it, and replacing it is an exact update. A
signature with the default hooks, which carries no term, meets each by computation. The last
field is what a reader needs of an operation's type arguments (`LawfulTypeArgs`). The method
view of a signature keeps these laws (`methodLawful`); `LawfulSpelling` adds the one it does
not keep. -/
structure LawfulKeys (sig : Signature Op) (spell : String → List RowArg → Option Op) :
    Prop where
  spell_row : ∀ op, sig.dom op = true → rowHeadReadable (sig.rowOf op) = true →
    spell (sig.rowOf op).spelling (sig.rowOf op).trailing = some (sig.face op)
  row_of_spell : ∀ s names op, spell s names = some op →
    (sig.rowOf op).spelling = s ∧ (sig.rowOf op).trailing = names
  value_trailing : ∀ op, (sig.rowOf op).shape = .value → (sig.rowOf op).trailing = []
  spelling_ne_name : ∀ op i, (sig.rowOf op).spelling ≠ Var.name i
  spelling_not_reserved : ∀ op, (sig.rowOf op).spelling ∉ reserved
  trailing_ne_name : ∀ op i, RowArg.name (Var.name i) ∉ (sig.rowOf op).trailing
  trailing_ne_undefined : ∀ op, RowArg.name "undefined" ∉ (sig.rowOf op).trailing
  /-- An operation's row does not depend on its binder term: the faces print the term as a
  function after the row's call (the state plan's T5). -/
  withTerm_row : ∀ op f, sig.rowOf (sig.withTerm op f) = sig.rowOf op
  /-- Replacing an operation's term installs the term, and an operation that carries none still
  carries none. -/
  termOf_withTerm : ∀ op f,
    (sig.termOf (sig.withTerm op f)).map (·.term) = (sig.termOf op).map fun _ => f
  /-- Replacing an operation's term by itself is the operation. -/
  withTerm_termOf : ∀ op b, sig.termOf op = some b → sig.withTerm op b.term = op
  /-- Replacing the term twice is replacing it once. -/
  withTerm_withTerm : ∀ op f g, sig.withTerm (sig.withTerm op f) g = sig.withTerm op g
  /-- An operation that carries no term is fixed. -/
  withTerm_none : ∀ op f, sig.termOf op = none → sig.withTerm op f = op
  /-- The laws of an operation's type arguments, and their independence of the term's. -/
  typeArgs : LawfulTypeArgs sig

/-- **What a reader needs of a signature's invocations with programs** (decisions row 340, slice
HO-3b): a definition `k` that takes programs has a name that the map spells as an invocation of
`k` (A); a name that spells an invocation of `k` is definition `k`'s name (D); and no row of the
domain whose head reads back carries the name of a definition that takes programs (C), so the
invocation's reader stands apart from every row call. The native signature declares no
definition and meets them vacuously; a block's signature meets them under the names its printer
checks (`LawfulInvokes.withDefs`, `Laws/Codegen/Definitions.lean`). -/
structure LawfulInvokes (sig : Signature Op) (spell : String → List RowArg → Option Op) :
    Prop where
  invoke_spell : ∀ k d, sig.defOf k = some d → d.params ≠ [] →
    ∃ op, spell d.name [] = some op ∧ sig.callOf op = some k
  invoke_name : ∀ s op k d, spell s [] = some op → sig.callOf op = some k →
    sig.defOf k = some d → d.name = s
  invoke_apart : ∀ op' op k d, sig.dom op' = true → rowHeadReadable (sig.rowOf op') = true →
    spell (sig.rowOf op').spelling [] = some op → sig.callOf op = some k →
    sig.defOf k = some d → d.params = []

/-- **What a reader needs of a signature**: the laws of its keys (`LawfulKeys`), and that a
trailing string literal is told apart from a printed request. `s("v")` is the call of a row
whose request prints as `"v"`, and the call of a row of the same spelling whose trailing
arguments begin with the literal `"v"`. So under the spelling of a row of the domain that
prints its request (`Row.printsRequest`), no key begins with a string literal.
`Scope.make("parallel")` meets it: the one other row of its spelling is `Scope.make()`. The
method view does not keep this law, since there every non-method row prints a request; it reads
method rows alone, and for those the law of the signature itself is what it needs. -/
structure LawfulSpelling (sig : Signature Op) (spell : String → List RowArg → Option Op) : Prop
    extends LawfulKeys sig spell, LawfulInvokes sig spell where
  literal_alone : ∀ op v names, sig.dom op = true → (sig.rowOf op).printsRequest = true →
    spell (sig.rowOf op).spelling (.str v :: names) = none

/-! ## The native profile

`nativeSpell` inverts `NativeOp.row` on (spelling, trailing arguments) over one representative per
key (`NativeOp.spelled`): each of the eight read-modify-write rows at its face, whose term the
reader replaces by the function it read (`NativeOp.withTerm`), the two `Scope.make` rows told
apart by the `"parallel"` strategy, and `Deferred.make` at its face, the instance `(nat, nat)`,
whose type arguments the reader replaces by the two it read on the call's head
(`NativeOp.withTypeArgs`). `nativeLawful` is the receipt that the native table meets
`LawfulSpelling`; the two theorems specialise to it below. -/

/-- Whether a row's trailing arguments begin with a string literal. -/
def Row.literalHead (row : Row) : Bool :=
  match row.trailing with
  | .str _ :: _ => true
  | _ => false

/-- No row whose trailing arguments begin with a string literal shares its spelling with a row
that prints its request: `LawfulSpelling.literal_alone`, decided over a list of rows. -/
def literalsAlone (rows : List Row) : Bool :=
  rows.all fun r => !r.literalHead ||
    rows.all fun r' => r'.spelling != r.spelling || !r'.printsRequest

/-- The rows the native signature over `table` answers, up to binder terms and type
arguments: one per built-in key (`NativeOp.spelled`), then the table's. -/
def nativeRows (table : RowTable) : List Row := NativeOp.spelled.map NativeOp.row ++ table

/-- The five table requirements: unique keys, no built-in collision, no dropped trailing
argument on a value row, names outside the reserved/binder alphabets, and no trailing string
literal a printed request could be taken for, over the built-in rows and the table's.
Split between the program plane (`Table.lawful`) and the codegen hygiene (`rowNamesSafe`,
`literalsAlone`). -/
def LawfulTable (table : RowTable) : Bool :=
  Table.lawful table && table.all rowNamesSafe && literalsAlone (nativeRows table)

/-- Built-ins are checked first; the external key identifies its position in the
supplied table. No external index is recovered by parsing an identifier. -/
def nativeSpell (table : RowTable := []) (s : String) (names : List RowArg) : Option NativeOp :=
  match NativeOp.spelled.find? (fun op => decide (rowKey op.row = (s, names))) with
  | some op => some op
  | none => (table.findIdx? (fun row => decide (rowKey row = (s, names)))).map NativeOp.external


end Effect4.Program
