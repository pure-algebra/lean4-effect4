import Effect4.Api.Codegen
import Effect4.Laws.Program.Admit
import Test.Api.AcquireHandleContract

namespace Test.Api.ExternalContract
open Effect4 Effect4.Program Effect4.Machine

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def row (name : String) (answer : Ty) (error : Ty := .never) : Row :=
  { name, spelling := "Host." ++ name, kind := .async, registration := .external,
    request := .nat, answer, error, cite := "" }

def table : RowTable := [row "query" .nat, row "cell" (.refOf .nat),
  row "flag" .bool, row "tagged" .nat .nat, row "sql" .nat (.prod .string .string),
  row "text" .nat .string]

#guard LawfulTable table

def program (i : Nat := 0) : NativeEff := .perform (.external i) (.lit (.nat 1))

-- E4-HOST-CE-007: the retained cell fixture is outside the interim host-reply profile.
#guard match admitProgram (program 0) (.ofTable table) with
  | .error (.signature (.row 1 (.internalHandle "answer"))) => true
  | _ => false

def accepted : Completion Val Err Defect FiberId Ann := .ofExit (.success (.nat 7))
def wrong : Completion Val Err Defect FiberId Ann := .ofExit (.success (.bool true))

def refusal (p : NativeEff) (tape : List Api.Decision) : Option Refusal :=
  match Api.replayChecked p 1000 tape table with
  | .inl _ => none
  | .inr (.formation _) => none
  | .inr (.decision _ _ why _) => some why

/-- The tape of a run whose root makes one host call: the root evaluated, the call at its first
guard token answered, the dispatcher flushed. A host answer is a decision (DI-23). -/
def answered (answer : Completion Val Err Defect FiberId Ann) : List Api.Decision :=
  [Api.evaluate, .answerAsync Api.root 0 answer, Api.flush]

#guard Api.typeOf (program 0) table = some (.pure .nat)
#guard Api.roundTrip (program 0) table = .ok (program 0)
#guard refusal (program 0) [Api.evaluate, .answerAsync Api.root 0 accepted] = none
#guard (Api.replay (program 0) 1000 (answered accepted) table).exit = some (.success (.nat 7))
#guard refusal (program 0) [.answerAsync ⟨99⟩ 0 accepted] = some (.notParked ⟨99⟩)
#guard refusal (program 0) [.answerAsync Api.root 0 accepted] = some (.notParked Api.root)
#guard refusal (program 0) [Api.evaluate, .answerAsync Api.root 1 accepted] =
  some (.staleToken Api.root 0 1)
#guard refusal (.perform .sleep (.lit (.nat 5)))
  [Api.evaluate, .answerAsync Api.root 0 accepted] = some (.notExternal Api.root 0)
#guard refusal (program 0) [Api.evaluate, .answerAsync Api.root 0 wrong] =
  some (.answerType Api.root 0 .nat)
#guard refusal (program 0) [Api.evaluate,
  .answerAsync Api.root 0 (.ofExit (.failure (Cause.fail (.tag 1))))] =
  some (.errorType Api.root 0 .never)
#guard refusal (program 1) [Api.evaluate,
  .answerAsync Api.root 0 (.ofExit (.success (Val.cell ⟨0⟩)))] =
  -- The handle-free reply rule refuses the shape before the liveness check.
  some (.answerType Api.root 0 (.refOf .nat))
#guard refusal (program 0) [Api.evaluate, .answerAsync Api.root 0 (.ofRefGet ⟨0⟩)] =
  some (.delayedRead Api.root 0 ⟨0⟩)
#guard refusal (program 0) [Api.evaluate, .answerAsync Api.root 0 accepted,
  .answerAsync Api.root 0 accepted] = some (.notParked Api.root)
#guard (Api.replaySteps (program 0) 1000 [Api.evaluate] table).map (fun step => step.2.2) =
  [[⟨Api.root, 0, .external 0, Val.nat 1⟩]]

/-- A live cell whose value inhabits the awaited type is refused too: the fiber would read the cell
after other fibers run (`E4-HOST-CE-016`). -/
def natAfterCell : NativeEff := .bind (.perform .refMake (.lit (.nat 7))) (program 0)
#guard refusal natAfterCell [Api.evaluate, .answerAsync Api.root 0 (.ofRefGet ⟨0⟩)] =
  some (.delayedRead Api.root 0 ⟨0⟩)

/-- Receiver methods cover zero, one and two arguments, and explicit type arguments. -/
def methodTable : RowTable :=
  [ { row "stop" .nat with spelling := "stop", shape := .method, request := .prod .nat .unit }
  , { row "read" .nat with spelling := "read", shape := .method, request := .prod .nat .nat }
  , { row "write" .nat with spelling := "write", shape := .method, request := .prod .nat (.prod .nat .string) }
  , { row "lookup" .nat with spelling := "lookup", shape := .method, request := .prod .nat .nat, typeArgs := ["number"] } ]

#guard LawfulTable methodTable

def pair (a b : Term) : Term := .app "pair" (.cons a (.cons b .nil))
def methodProgram (i : Nat) (args : Term) : NativeEff :=
  .bind (.succeed (.lit (.nat 9))) (.perform (.external i) (pair (.var 0) args))
def methodPrograms : List NativeEff :=
  [methodProgram 0 (.lit .unit), methodProgram 1 (.lit (.nat 3)),
   methodProgram 2 (pair (.lit (.nat 3)) (.lit (.str "x"))), methodProgram 3 (.lit (.nat 3))]
#guard methodPrograms.all fun p => Api.typeOf p methodTable = some (.pure .nat)
#guard methodPrograms.all fun p => Api.roundTrip p methodTable = .ok p
#guard methodPrograms.all fun p =>
  (Api.replay p 1000 (answered accepted) methodTable).exit = some (.success (.nat 7))

/-- The tagged package error (DB-15): admitted at a `prod string string` error column, refused
at a numeric or empty one, and a numeric tag is refused at the pair column. -/
def failed : Completion Val Err Defect FiberId Ann :=
  .ofExit (.failure (Cause.fail (.tagged "SqlError" "no such table: t")))
#guard (Api.replay (program 4) 1000 (answered failed) table).exit =
  some (.failure (Cause.fail (.tagged "SqlError" "no such table: t")))
#guard refusal (program 4) [Api.evaluate, .answerAsync Api.root 0 failed] = none
#guard refusal (program 4) [Api.evaluate,
  .answerAsync Api.root 0 (.ofExit (.failure (Cause.fail (.tag 1))))] =
  some (.errorType Api.root 0 (.prod .string .string))
#guard refusal (program 3) [Api.evaluate, .answerAsync Api.root 0 failed] =
  some (.errorType Api.root 0 .nat)
#guard refusal (program 0) [Api.evaluate, .answerAsync Api.root 0 failed] =
  some (.errorType Api.root 0 .never)

-- The finite table admits exactly its indexed rows; duplicates and built-in collisions fail.
#guard !(nativeSignature table).dom (.external table.length)
#guard !LawfulTable [row "query" .nat, row "query" .nat]
#guard !LawfulTable [{ row "query" .nat with spelling := "Ref.get" }]

/-- DI-62: a text failure is checked against an explicit text error column. -/
def failedText : Completion Val Err Defect FiberId Ann :=
  .ofExit (.failure (Cause.fail (.text "lost")))
#guard refusal (program 5) [Api.evaluate, .answerAsync Api.root 0 failedText] = none
#guard (Api.replay (program 5) 1000 (answered failedText) table).exit =
  some (.failure (Cause.fail (.text "lost")))
#guard refusal (program 3) [Api.evaluate, .answerAsync Api.root 0 failedText] =
  some (.errorType Api.root 0 .nat)
#guard refusal (program 4) [Api.evaluate, .answerAsync Api.root 0 failedText] =
  some (.errorType Api.root 0 (.prod .string .string))
#guard refusal (program 5) [Api.evaluate,
  .answerAsync Api.root 0 (.ofExit (.failure (Cause.fail (.tag 1))))] =
  some (.errorType Api.root 0 .string)
#guard refusal (program 5) [Api.evaluate,
  .answerAsync Api.root 0 (.ofExit (.failure (Cause.fail .boom)))] =
  some (.errorType Api.root 0 .string)
#guard refusal (program 5) [Api.evaluate,
  .answerAsync Api.root 0 (.ofExit (.failure
    (Cause.combine (Cause.fail (.text "lost")) (Cause.fail (.tag 1)))))] =
  some (.errorType Api.root 0 .string)

end Test.Api.ExternalContract
