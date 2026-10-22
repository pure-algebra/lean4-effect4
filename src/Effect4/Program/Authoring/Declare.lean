module

public meta import Lean
public meta import Effect4.Data.FieldOrder
public import Effect4.Program.Authoring
public import Effect4.Program.Authoring.Records
public import Effect4.Program.Authoring.Sugar

/-!
# Program.Authoring.Declare — declared records, tagged failures and host rows as commands

Three commands write the declarations that a program's author writes by hand today:
`eff_record`, `eff_failure` and `eff_rows`. Each expands to the same trees
(`Test/Program/AuthoringDeclare.lean` compares them; `examples/Examples/Todo.lean` uses them).
Design: `docs/research/2026-10-07-packet-authoring-sugar.md`, sections 3.3 to 3.5.

**A declared type is its own normal form** (decisions row 451). A record's and a failure's fields
stand in the canonical order, ascending by their bytes (`Field.canonBy`, `Ty.Normal.record`),
whatever order the author wrote them in; the type is normalized; and the declaration carries the
certificate `Name.normal : Ty.Normal Name.ty`. The constructor's parameters keep the written
order, so `Name.mk a b` reads as declared, and the record it builds names its fields in the
canonical order, as the printed class does. Before row 451 a failure's type kept the written
order, and a failure declared out of order read back from its printed module as another program
(the examples estate's gap 1, row 449 (6)).
-/

public meta section

namespace Effect4.Program.Authoring

open Lean

/-- One field of a declaration: a name and a type of the language. -/
declare_syntax_cat effField
syntax ident " : " term : effField

/-- `eff_record Name where f₁ : t₁, …`: the record's fields in canonical order, its normalized
type, its certificate `Name.normal`, its constructor and one projection for each field. -/
syntax (name := effRecordDecl) "eff_record " ident " where " sepBy1(effField, ", ") : command

/-- `eff_failure Name where f₁ : t₁, …`: a tagged failure as a record with the field `_tag`, a
string literal, among its fields in canonical order. It declares the fields, the normalized
type, the certificate `Name.normal`, the constructor, the test of a handler and `raise`.
`eff_failure Name message` is a tagged failure whose one field is its message: the pair of the
tag and the message (decisions row 120). The word `message` is no reserved keyword. -/
syntax (name := effFailureDecl) "eff_failure " ident " where " sepBy1(effField, ", ") : command
syntax (name := effMessageDecl) "eff_failure " ident &" message" : command

/-- One row of a block: its name, its request type and its answer type. A row with named
parameters, `r(a : A, b : B)`, takes one record request whose fields are its parameters, and its
call takes them by name in the written order (the types audit, §6.6). `fails E` before the colon
gives the row its own error column in place of the block's. -/
declare_syntax_cat effRow
syntax ident "(" term ")" (&" fails " term:max)? " : " term : effRow
syntax ident "(" sepBy1(effField, ", ") ")" (&" fails " term:max)? " : " term : effRow

/-- `eff_rows Name error E cite "…" where r₁(request₁) : answer₁, …`: one host row for each
entry, spelled `Name.rᵢ`, with the block's error column and citation. It declares each row
under `Name.row`, the list `Name.rows` in the written order, and one call of each row under
`Name`. With `key k` after the name, each row's requirement column is `[k]`: the namespace is
the service of key `k`, and each row is one of its methods (decisions row 378 (19), slice E3;
`Row.serviceCall?`, `Codegen/RowServices.lean`). The words `key`, `error` and `cite` are no reserved
keywords. -/
syntax (name := effRowsDecl) "eff_rows " ident (&" key " term:max)? &" error " term:max
  &" cite " str " where " sepBy1(effRow, ", ") : command

/-- The fields of a declaration, each as its name and its type. -/
def parseEffFields (fields : Array Lean.Syntax) :
    Lean.MacroM (Array (Lean.Ident × Lean.TSyntax `term)) :=
  fields.mapM fun f => match f with
    | `(effField| $x:ident : $t:term) => pure (x, t)
    | _ => Lean.Macro.throwUnsupported

/-- One name is before another in the canonical order: by their bytes (`Field.bytesKey`,
`Field.ltKey`), the order of `Field.canonBy`. -/
def nameBefore (a b : String) : Bool :=
  Effect4.Field.ltKey (Effect4.Field.bytesKey a) (Effect4.Field.bytesKey b)

/-- The fields in canonical order: ascending by their names' bytes. -/
def canonicalFields (fields : Array (Lean.Ident × Lean.TSyntax `term)) :
    Array (Lean.Ident × Lean.TSyntax `term) :=
  fields.qsort fun a b => nameBefore (identToString a.1) (identToString b.1)

/-- The type `TermSrc → … → result`, with one argument for each field. -/
def termArrows (count : Nat) (result : Lean.TSyntax `term) : Lean.MacroM (Lean.TSyntax `term) :=
  match count with
  | 0 => pure result
  | n + 1 => do
    let rest ← termArrows n result
    `(Effect4.Program.Authoring.TermSrc → $rest)

macro_rules
  | `(eff_record $name:ident where $fields,*) => do
    let parsed ← parseEffFields fields.getElems
    let sorted := canonicalFields parsed
    let n := name.getId
    let fieldsId := mkIdent (n ++ `fields)
    let tyId := mkIdent (n ++ `ty)
    let normalId := mkIdent (n ++ `normal)
    let mkId := mkIdent (n ++ `mk)
    let entries ← sorted.mapM fun (x, t) =>
      `(($(Syntax.mkStrLit (identToString x)), false, ($t : Effect4.Program.Ty)))
    let args : TSyntaxArray `term := parsed.map fun (x, _) => ⟨x.raw⟩
    let present ← sorted.mapM fun (x, _) => `(($(Syntax.mkStrLit (identToString x)), $x))
    let mkTy ← termArrows parsed.size (← `(Effect4.Program.Authoring.TermSrc))
    let decls ← parsed.mapM fun (x, _) =>
      `(def $(mkIdent (n ++ x.getId)) (self : Effect4.Program.Authoring.TermSrc) :
            Effect4.Program.Authoring.TermSrc :=
          Effect4.Program.Authoring.field self $(Syntax.mkStrLit (identToString x)))
    let d1 ← `(def $fieldsId : List (String × Bool × Effect4.Program.Ty) := [$entries,*])
    let d2 ← `(def $tyId : Effect4.Program.Ty := (Effect4.Program.Ty.record $fieldsId).normalize)
    let d3 ← `(theorem $normalId : Effect4.Program.Ty.Normal $tyId :=
        Effect4.Program.Ty.normal_normalize _)
    let d4 ← `(def $mkId : $mkTy := fun $args* =>
        Effect4.Program.Authoring.record $fieldsId [$present,*])
    return mkNullNode (#[d1.raw, d2.raw, d3.raw, d4.raw] ++ decls.map (·.raw))
  | `(eff_failure $name:ident where $fields,*) => do
    let parsed ← parseEffFields fields.getElems
    let sorted := canonicalFields parsed
    -- the tag's field stands among the fields in the canonical order: `_` sorts after the
    -- capitals and before the small letters
    let before := sorted.filter fun (x, _) => nameBefore (identToString x) "_tag"
    let after := sorted.filter fun (x, _) => !nameBefore (identToString x) "_tag"
    let n := name.getId
    let tag := Syntax.mkStrLit (identToString name)
    let fieldsId := mkIdent (n ++ `fields)
    let tyId := mkIdent (n ++ `ty)
    let normalId := mkIdent (n ++ `normal)
    let mkId := mkIdent (n ++ `mk)
    let isId := mkIdent (n ++ `is)
    let raiseId := mkIdent (n ++ `raise)
    let entry (x : Ident) (t : TSyntax `term) : MacroM (TSyntax `term) :=
      `(($(Syntax.mkStrLit (identToString x)), false, ($t : Effect4.Program.Ty)))
    let tagEntry ← `(("_tag", false, Effect4.Program.Ty.lit $tag))
    let entries := (← before.mapM fun (x, t) => entry x t).push tagEntry ++
      (← after.mapM fun (x, t) => entry x t)
    let args : TSyntaxArray `term := parsed.map fun (x, _) => ⟨x.raw⟩
    let value (x : Ident) : MacroM (TSyntax `term) :=
      `(($(Syntax.mkStrLit (identToString x)), $x))
    let tagValue ← `(("_tag", Effect4.Program.Authoring.str $tag))
    let present := (← before.mapM fun (x, _) => value x).push tagValue ++
      (← after.mapM fun (x, _) => value x)
    let mkTy ← termArrows parsed.size (← `(Effect4.Program.Authoring.TermSrc))
    let raiseTy ← termArrows parsed.size (← `(Effect4.Program.Authoring.Src Op))
    let d1 ← `(def $fieldsId : List (String × Bool × Effect4.Program.Ty) := [$entries,*])
    let d2 ← `(def $tyId : Effect4.Program.Ty := (Effect4.Program.Ty.record $fieldsId).normalize)
    let d3 ← `(theorem $normalId : Effect4.Program.Ty.Normal $tyId :=
        Effect4.Program.Ty.normal_normalize _)
    let d4 ← `(def $mkId : $mkTy := fun $args* =>
        Effect4.Program.Authoring.record $fieldsId [$present,*])
    let d5 ← `(def $isId (failure : Effect4.Program.Authoring.TermSrc) :
          Effect4.Program.Authoring.TermSrc :=
        Effect4.Program.Authoring.app "tagIs" [Effect4.Program.Authoring.str $tag, failure])
    let d6 ← `(def $raiseId {Op : Type} : $raiseTy := fun $args* =>
        Effect4.Program.Authoring.fail ($mkId $args*))
    return mkNullNode #[d1.raw, d2.raw, d3.raw, d4.raw, d5.raw, d6.raw]
  | `(eff_failure $name:ident message) => do
    let n := name.getId
    let tag := Syntax.mkStrLit (identToString name)
    let tyId := mkIdent (n ++ `ty)
    let mkId := mkIdent (n ++ `mk)
    let isId := mkIdent (n ++ `is)
    let raiseId := mkIdent (n ++ `raise)
    let d1 ← `(def $tyId : Effect4.Program.Ty :=
        Effect4.Program.Ty.prod (Effect4.Program.Ty.lit $tag) Effect4.Program.Ty.string)
    let d2 ← `(def $mkId (text : Effect4.Program.Authoring.TermSrc) :
          Effect4.Program.Authoring.TermSrc :=
        Effect4.Program.Authoring.app "pair" [Effect4.Program.Authoring.str $tag, text])
    let d3 ← `(def $isId (failure : Effect4.Program.Authoring.TermSrc) :
          Effect4.Program.Authoring.TermSrc :=
        Effect4.Program.Authoring.app "tagIs" [Effect4.Program.Authoring.str $tag, failure])
    let d4 ← `(def $raiseId {Op : Type} (text : Effect4.Program.Authoring.TermSrc) :
          Effect4.Program.Authoring.Src Op :=
        Effect4.Program.Authoring.fail ($mkId text))
    return mkNullNode #[d1.raw, d2.raw, d3.raw, d4.raw]
  | `(eff_rows $name:ident $[key $keyTerm]? error $err:term cite $cite:str where $rows,*) => do
    let n := name.getId
    -- each row: its name, its request, its parameters when named, its error and its answer
    let parsed ← rows.getElems.mapM fun r => match r with
      | `(effRow| $x:ident ($req:term) $[fails $e]? : $ans:term) =>
        pure (x, req, (none : Option (Array (Ident × TSyntax `term))), e, ans)
      | `(effRow| $x:ident ($params,*) $[fails $e]? : $ans:term) => do
        let ps ← parseEffFields params.getElems
        let entries ← ps.mapM fun (p, t) =>
          `(($(Syntax.mkStrLit (identToString p)), false, ($t : Effect4.Program.Ty)))
        let req ← `((Effect4.Program.Ty.record [$entries,*]).normalize)
        pure (x, req, some ps, e, ans)
      | _ => Macro.throwUnsupported
    let mut out : Array Syntax := #[]
    let mut rowIds : Array (TSyntax `term) := #[]
    for (x, req, params, rowErr, ans) in parsed do
      let rowId := mkIdent (n ++ `row ++ x.getId)
      let callId := mkIdent (n ++ x.getId)
      let spelling := Syntax.mkStrLit (identToString name ++ "." ++ identToString x)
      rowIds := rowIds.push ⟨rowId.raw⟩
      let e := rowErr.getD err
      let host ← `(Effect4.Program.Authoring.Row.host $spelling $req $ans $e $cite)
      let rowDef ← match keyTerm with
        | some k => `(Effect4.Program.Authoring.RowDef.mk { ($host).row with requires := [$k] })
        | none => pure host
      out := out.push (← `(def $rowId : Effect4.Program.Authoring.RowDef := $rowDef)).raw
      match params with
      | none =>
        out := out.push (← `(def $callId (request : Effect4.Program.Authoring.TermSrc) :
            Effect4.Program.Authoring.Src Effect4.Program.NativeOp :=
          Effect4.Program.Authoring.Row.call $rowId request)).raw
      | some ps =>
        let args : TSyntaxArray `term := ps.map fun (p, _) => ⟨p.raw⟩
        let entries ← ps.mapM fun (p, t) =>
          `(($(Syntax.mkStrLit (identToString p)), false, ($t : Effect4.Program.Ty)))
        let present ← ps.mapM fun (p, _) => `(($(Syntax.mkStrLit (identToString p)), $p))
        let callTy ← termArrows ps.size
          (← `(Effect4.Program.Authoring.Src Effect4.Program.NativeOp))
        out := out.push (← `(def $callId : $callTy := fun $args* =>
          Effect4.Program.Authoring.Row.call $rowId
            (Effect4.Program.Authoring.record [$entries,*] [$present,*]))).raw
    out := out.push (← `(def $(mkIdent (n ++ `rows)) : List Effect4.Program.Authoring.RowDef :=
      [$rowIds,*])).raw
    return mkNullNode out

end Effect4.Program.Authoring
