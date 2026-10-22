import Effect4.Api
import Effect4.Api.Author
import Effect4.Api.Codegen
import Effect4.Program.Authoring.Application
import Effect4.Program.Authoring.ApplicationService
import Effect4.Program.Authoring.Declare
import Effect4.Program.Authoring.Records
import Effect4.Program.Authoring.Sugar
import Effect4.Program.TyEq

/-!
# AuthoringDeclare — battery for declared records and tagged failures

This file tests `eff_record` and `eff_failure` commands. It checks that declared types
and constructors match hand-written ones, and verifies the keyword `message` does not collide.
Section 7 is the canonical order of a declaration's fields (decisions row 451): a declaration
written out of order is the one written in order, the type is its own normal form, and a
failure's service module reads back from its print, which the hand-built failure in the written
order does not (the control).
-/

set_option autoImplicit false

namespace Test.Program.AuthoringDeclare

open Effect4 Effect4.Program Effect4.Program.Authoring

/-! ## 1. Declared record -/

eff_record Todo where id : .nat, title : .string, done : .bool

/-- Hand-written record fields for comparison, in canonical order (decisions row 451). -/
def handTodoFields : List (String × Bool × Ty) :=
  [("done", false, .bool), ("id", false, .nat), ("title", false, .string)]

/-- Hand-written record type for comparison. -/
def handTodoTy : Ty := (Ty.record handTodoFields).normalize

/-- Hand-written record constructor for comparison. -/
def handTodoMk (id title done : TermSrc) : TermSrc :=
  record handTodoFields [("done", done), ("id", id), ("title", title)]

#guard Todo.fields == handTodoFields
#guard Todo.ty == handTodoTy
#guard (Todo.mk (nat 1) (str "buy milk") (bool false)) {} [] ==
  (handTodoMk (nat 1) (str "buy milk") (bool false)) {} []
#guard (Todo.id (var "t")) {} [] == (field (var "t") "id") {} []
#guard (Todo.title (var "t")) {} [] == (field (var "t") "title") {} []
#guard (Todo.done (var "t")) {} [] == (field (var "t") "done") {} []

/-! ## 2. Declared failure with fields -/

eff_failure NotFound where id : .nat

/-- Hand-written failure fields for comparison. -/
def handNotFoundFields : List (String × Bool × Ty) :=
  [("_tag", false, .lit "NotFound"), ("id", false, .nat)]

/-- Hand-written failure type for comparison: normalized, as a record's is. -/
def handNotFoundTy : Ty := (Ty.record handNotFoundFields).normalize

/-- Hand-written failure constructor for comparison. -/
def handNotFoundMk (id : TermSrc) : TermSrc :=
  record handNotFoundFields [("_tag", str "NotFound"), ("id", id)]

#guard NotFound.fields == handNotFoundFields
#guard NotFound.ty == handNotFoundTy
#guard (NotFound.mk (nat 42)) {} [] == (handNotFoundMk (nat 42)) {} []
#guard (NotFound.is (var "err")) {} [] == (app "tagIs" [str "NotFound", var "err"]) {} []
#guard (NotFound.raise (nat 42) : Src NativeOp) {} [] ==
  (fail (NotFound.mk (nat 42)) : Src NativeOp) {} []

/-! ## 3. Declared failure with message -/

eff_failure SqlError message

/-- Hand-written message failure type for comparison. -/
def handSqlErrTy : Ty := .prod (.lit "SqlError") .string

/-- Hand-written message failure constructor for comparison. -/
def handSqlErrMk (text : TermSrc) : TermSrc :=
  app "pair" [str "SqlError", text]

#guard SqlError.ty == handSqlErrTy
#guard (SqlError.mk (str "table not found")) {} [] == (handSqlErrMk (str "table not found")) {} []
#guard (SqlError.is (var "err")) {} [] == (app "tagIs" [str "SqlError", var "err"]) {} []
#guard (SqlError.raise (str "table not found") : Src NativeOp) {} [] ==
  (fail (SqlError.mk (str "table not found")) : Src NativeOp) {} []

/-! ## 4. Keyword control: binder named `message` parses without collision -/

/-- `eff` block with a binder named `message`. -/
def testBinderMessage : Src NativeOp := eff {
  let message ← succeed (str "ok");
  succeed message
}

#guard (elaborate testBinderMessage).toOption.map Api.wellTyped = some true

/-! ## 5. Declared block of host rows (slice ROWS) -/

eff_rows TodoRepo error SqlError.ty cite "the to-do scenario" where
  insert(.string) : Todo.ty,
  all(.unit) : .list Todo.ty,
  setDone(.prod .nat .bool) : .option Todo.ty,
  delete(.nat) : .bool

/-- Hand-written row for insert. -/
def handInsert : RowDef := Row.host "TodoRepo.insert" .string Todo.ty SqlError.ty "the to-do scenario"

/-- Hand-written row for all. -/
def handAll : RowDef := Row.host "TodoRepo.all" .unit (.list Todo.ty) SqlError.ty "the to-do scenario"

/-- Hand-written row for setDone. -/
def handSetDone : RowDef :=
  Row.host "TodoRepo.setDone" (.prod .nat .bool) (.option Todo.ty) SqlError.ty "the to-do scenario"

/-- Hand-written row for delete. -/
def handDelete : RowDef := Row.host "TodoRepo.delete" .nat .bool SqlError.ty "the to-do scenario"

#guard TodoRepo.row.insert == handInsert
#guard TodoRepo.row.all == handAll
#guard TodoRepo.row.setDone == handSetDone
#guard TodoRepo.row.delete == handDelete
#guard TodoRepo.rows == [handInsert, handAll, handSetDone, handDelete]

-- A call of a declared row elaborates to Row.call of it
#guard elaborateModule { rows := TodoRepo.rows, main := TodoRepo.insert (str "milk") } =
  elaborateModule { rows := TodoRepo.rows, main := Row.call TodoRepo.row.insert (str "milk") }

#guard elaborateModule { rows := TodoRepo.rows, main := TodoRepo.insert (str "milk") } =
  .ok (.perform (.external 0) (.lit (.str "milk")))

/-! ## 6. Rows with named parameters and their own errors (the types audit, §6.6)

A row written `r(a : A, b : B)` takes one record request whose fields are its parameters, and its
call takes them by name; `fails E` gives the row its own error column. -/

eff_rows Notes error SqlError.ty cite "named parameters" where
  setDone(id : .nat, done : .bool) fails NotFound.ty : .option Todo.ty,
  count(.unit) : .nat

-- Finite evaluation: the row is the hand row at the record of its parameters, in canonical order,
-- with its own error column; the other row keeps the block's.
#guard Notes.row.setDone == Row.host "Notes.setDone"
  (.record [("done", false, .bool), ("id", false, .nat)]) (.option Todo.ty) NotFound.ty
  "named parameters"
#guard Notes.row.count == Row.host "Notes.count" .unit .nat SqlError.ty "named parameters"
-- Finite evaluation: the call builds the request record from its named arguments.
/-- The call of `setDone`, written by hand: `Row.call` at the record of its named arguments. -/
def handSetDoneCall : Src NativeOp :=
  Row.call Notes.row.setDone
    (record [("id", false, .nat), ("done", false, .bool)] [("id", nat 3), ("done", bool true)])

#guard elaborateModule { rows := Notes.rows, main := Notes.setDone (nat 3) (bool true) } =
  elaborateModule { rows := Notes.rows, main := handSetDoneCall }
-- Reader: the call is well typed against its row, and a call with an argument of another type is
-- not (control).
#guard (elaborateModule { rows := Notes.rows, main := Notes.setDone (nat 3) (bool true) }).toOption.map
  (Api.wellTyped · (RowDef.table Notes.rows)) = some true
#guard (elaborateModule { rows := Notes.rows, main := Notes.setDone (bool true) (nat 3) }).toOption.map
  (Api.wellTyped · (RowDef.table Notes.rows)) = some false

/-! ## 7. The canonical order of a declaration's fields (decisions row 451) -/

eff_record Pair where second : .nat, first : .nat
eff_failure Short where needed : .nat, available : .nat
eff_failure Mixed where Zed : .nat, alpha : .nat

-- Finite evaluation: the fields stand in the canonical order, whatever order was written; the
-- tag's field sorts after a capital and before a small letter.
#guard Pair.fields == [("first", false, .nat), ("second", false, .nat)]
#guard Short.fields == [("_tag", false, .lit "Short"), ("available", false, .nat), ("needed", false, .nat)]
#guard Mixed.fields == [("Zed", false, .nat), ("_tag", false, .lit "Mixed"), ("alpha", false, .nat)]
-- Finite evaluation: the constructor takes its arguments in the written order and names the
-- fields in the canonical order.
#guard (Short.mk (nat 1) (nat 2)) {} [] ==
  (record Short.fields [("_tag", str "Short"), ("available", nat 2), ("needed", nat 1)]) {} []
#guard (Pair.mk (nat 1) (nat 2)) {} [] == (record Pair.fields [("first", nat 2), ("second", nat 1)]) {} []
-- Reader: the declared type is its own normal form, by the declaration's certificate.
example : Ty.Normal Short.ty := Short.normal
example : Ty.Normal Pair.ty := Pair.normal
example : Ty.Normal Mixed.ty := Mixed.normal
#guard Short.ty == Short.ty.normalize
-- Control: the same fields in the written order are not a normal form.
#guard (Ty.record [("_tag", false, .lit "Short"), ("needed", false, .nat), ("available", false, .nat)]).normalize !=
  Ty.record [("_tag", false, .lit "Short"), ("needed", false, .nat), ("available", false, .nat)]

/-- An application whose one entry raises the failure. -/
def shortApp : Application NativeOp :=
  { name := "short"
    entries := [ { name := "fail", params := [("a", .nat), ("b", .nat)]
                   body := Short.raise (var "a") (var "b") } ] }

/-- Whether an application's service module reads back from its printed module. -/
def serviceRoundTrips (app : Application NativeOp) : Option Bool := do
  let m ← (app.serviceModule "ShortApp").toOption
  let b ← (Api.Author.build m).toOption
  let printed ← Api.printModule "short" b.program b.table
  let q ← (Api.readModule printed b.table).toOption
  pure (decide (q = b.program))

-- Reader: the declared failure's service module reads back to itself.
#guard serviceRoundTrips shortApp = some true

/-- The failure built by hand in the written order: the type normalized, the record's fields
not. -/
def writtenFields : List (String × Bool × Ty) :=
  [("_tag", false, .lit "Short"), ("needed", false, .nat), ("available", false, .nat)]

/-- `raise` over the written order. -/
def writtenRaise (a b : TermSrc) : Src NativeOp :=
  fail (record writtenFields [("_tag", str "Short"), ("needed", a), ("available", b)])

/-- The same application over the written order. -/
def writtenApp : Application NativeOp :=
  { name := "short"
    entries := [ { name := "fail", params := [("a", .nat), ("b", .nat)]
                   body := writtenRaise (var "a") (var "b") } ] }

-- Control: the written order prints the same module and reads back as another program, since
-- the reader takes the printed class's canonical order (the examples estate's gap 1).
#guard serviceRoundTrips writtenApp = some false

end Test.Program.AuthoringDeclare
