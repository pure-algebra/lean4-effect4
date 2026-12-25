import Effect4.Laws.Run.CallTree
import Effect4.Author
import Effect4.Laws.Auto.KernelRfl

/-!
Concept: translation-simulation R6, boundary of `recorded-call-tree-prefix`.
Counterexample E4-HOST-CE-011.
Consumer: `SourceScope.accepted_exit` (`src/Effect4/Laws/Program/HostReplyTape.lean`), which gives
`Run.CallTree.request_leads` a tape of exits.
A cell read that the session accepted gave a second request with no submitted exit, so no reply
tape placed that request in the call tree. The session refuses the read now, and the run waits at
the tree's first call. The unchecked machine still shows the second request.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
namespace Test.Counterexamples.HostRefPrefix
open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Authoring
open Effect4.Program.Denote Effect4.Laws.Auto Effect4.Run.CallTree
open Effect4.Api.HostSession
open Effect4.Api.Runner (Command)

def table : RowTable := RowDef.table
  [Row.host "cell-input" .unit .nat .never "cell-prefix-control",
   Row.host "cell-output" .nat .unit .never "cell-prefix-control"]
def program : NativeEff := .bind (.perform .refMake (.lit (.nat 17)))
  (.bind (.perform (.external 0) (.lit .unit)) (.perform (.external 1) (.var 1)))
def admitted : Api.AdmittedProgram program (.ofTable table) where
  ty := ⟨.unit, .never, .empty⟩
  typed := by cbv
  formed := (Effect4.Program.Formation.checkInput_eq_none_iff _ _).mp (by decide +kernel)
  signature := by decide +kernel
  columnsType := by decide +kernel

def built : Api.Built := ⟨table, program, admitted⟩
def initial : Run := Run.open built "cell-prefix" ⟨100, 100⟩
def waiting : Run := initial.control Api.evaluate
def answered : Run := waiting.answer ⟨Api.root, 0⟩ (.ofRefGet ⟨0⟩)

theorem fragment_admitted : StraightRows table program = true := by decide
theorem no_cause_handler : NoCauseHandler program = true := by decide
theorem no_clock_read : NoClockRead program = true := by decide

/-- Control: the prefix law still leaves this program out, because it allocates a cell. -/
theorem external_only_refused : SourceScope.ExternalOnly program → False := by
  unfold SourceScope.ExternalOnly
  decide

/-- The call tree waits at the first call under the empty tape. -/
theorem reply_tree_request : treeWaits table program [] = .waiting 0 .unit := by kernel_rfl

/-- The refused read leaves the run at that call. -/
theorem refused_request :
    requestOf answered.machine Api.root 0 = some (.external 0, .unit) := by kernel_rfl

-- Red control: the unchecked machine takes the read and sends the cell's 17 to the second call. The
-- tape of its decisions holds no exit.
#guard requestOf (Api.replay program 100
    [Api.evaluate, .answerAsync Api.root 0 (.ofRefGet ⟨0⟩)] table).machine Api.root 1 =
  some (.external 1, .nat 17)

end Test.Counterexamples.HostRefPrefix
