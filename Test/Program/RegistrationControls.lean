import Effect4.Laws.Program.Registration.Run

/-!
# Controls of the reading of a trace

The claims `finalizer-registration-once` and `finalizer-exit-settles`, on finite runs. A finalizer
in a loop makes one registration per round, and each starts once. The own frame of a `scoped` region
whose scope holds nothing starts nothing: this is why `Account.settled` excepts it. The red control
is a word in which one registration starts twice and another never starts. `readBook` refuses it.
-/

set_option autoImplicit false

namespace Test.Program.RegistrationControls
open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Registration

/-- Three rounds, each with its own finalizer. -/
def looped : NativeEff :=
  .iterate none (.lit (.nat 0)) (.app "lt" (.cons (.var 0) (.cons (.lit (.nat 3)) .nil)))
    (.app "succ" (.cons (.var 0) .nil)) (.lit .unit)
    (.onExit (.succeed (.lit .unit)) (.succeed (.lit .unit)))

/-- A region that registers nothing. -/
def bare : NativeEff := .scoped (.succeed (.lit .unit))

def traceOf (program : NativeEff) : List Moves.REvent :=
  (Api.replay program 400 [.evaluate ⟨0⟩]).trace

def registrations (program : NativeEff) : Nat :=
  (traceOf program).countP fun e => (registeredBy ⟨0⟩ e).isSome
def starts (program : NativeEff) : Nat :=
  (traceOf program).countP fun e => (startedBy ⟨0⟩ e).isSome

#guard registrations looped = 3
#guard starts looped = 3
#guard registrations bare = 1
#guard starts bare = 0

/-- The starts of the first fiber, each with the registration that it spends. -/
def paired (word : List Moves.REvent) : Option (List (Nat × Nat)) :=
  (readBook ⟨0⟩ word).map (·.spent)

#guard (paired (traceOf looped)).map List.length = some 3

/-! ## One name, two registrations -/

def fin : EffName := .fin ⟨[1], [], 0, [], [], 0, [], []⟩
def frame : NCode := .onExit (.success .unit) fin false
def push : Moves.REvent := .frame ⟨0⟩ (.pushed frame)
def pop : Moves.REvent := .frame ⟨0⟩ (.popped frame)
def start : Moves.REvent := .finalizerProgram ⟨0⟩ fin (.success .unit)

#guard paired [push, push, pop, start, pop, start] = some [(5, 0), (3, 1)]
-- Red: the inner registration starts twice, and the outer one never.
#guard paired [push, push, pop, start, start, pop] = none

end Test.Program.RegistrationControls
