import Effect4.Laws.Program.CodeClosure.Correlated

/-!
The controls of the `Effect4.CodeClosure` bank (decisions row 65), over the correlated fold.
The bank unfolds the fold at each constructor and the registration relation at each callback.
The same goal with no clause fails, so the bank is what closes it.
-/
set_option autoImplicit false
namespace Test.Program.CodeClosureBank
open Effect4 Effect4.Machine Effect4.Program

example : CodeClosure.RegistrationCode (.onSuccess (.sync .getCtx) .abort) := by
  aesop (rule_sets := [Effect4.CodeClosure])

/--
error: Tactic `aesop` failed, made no progress
Initial goal:
  ⊢ CodeClosure.RegistrationCode ((Prim.sync EffThunk.getCtx).onSuccess EffName.abort)
-/
#guard_msgs (error) in
example : CodeClosure.RegistrationCode (.onSuccess (.sync .getCtx) .abort) := by
  aesop
end Test.Program.CodeClosureBank
