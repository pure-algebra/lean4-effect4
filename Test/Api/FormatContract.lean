import Effect4.Author
import Effect4.Run
import Effect4.Format

/-!
# The text of a carrier: what `#eval` shows

Finite evaluations of `Effect4.Format` on the carriers an author meets, and two controls: a carrier
with its own `Repr` keeps it, and the text is the canonical JSON and not an empty fallback.
-/

set_option autoImplicit false

namespace Test.Api.FormatContract

open Effect4 Effect4.Program Effect4.Program.Authoring

def program : Src NativeOp := eff do
  let n ← succeed (nat 2)
  return Atom.pair n (str "é")

def built := Api.Author.build { main := program }

/-- A read of a name that no binder gives. -/
def refused := Api.Author.build { main := succeed (var "missing") }

/-- info: Except.ok {"answer":{"_tag":"prod","left":{"_tag":"nat"},"right":{"_tag":"lit","value":"é"}},"error":{"_tag":"never"},"requires":[],"rows":[],"services":[],"declarations":[]} -/
#guard_msgs (whitespace := lax) in
#eval built

/-- info: Except.error {"_tag":"scope","refusal":{"site":[],"reason":{"_tag":"unbound","name":"missing"}}} -/
#guard_msgs (whitespace := lax) in
#eval refused

/-- An application whose one entry reads a name that no parameter gives. -/
def refusedApplication : Application NativeOp :=
  { name := "greeter", entries := [{ name := "greet", body := succeed (var "missing") }] }

/-- info: Except.error the entry greet: {"_tag":"scope","refusal":{"site":[],"reason":{"_tag":"unbound","name":"missing"}}} -/
#guard_msgs (whitespace := lax) in
#eval refusedApplication.build

-- the service's name capitalizes as `String.capitalize` does, a non-ASCII first letter included
#guard ["greeter", "Todo", "", "éclair", "zed", "{x"].all fun name =>
  Application.capitalizeAscii name = name.capitalize
#guard refusedApplication.serviceName = "GreeterApp"

/-- info: some {"_tag":"success","value":{"_tag":"list","xs":[{"_tag":"nat","n":2},{"_tag":"str","s":"é"}]}} -/
#guard_msgs (whitespace := lax) in
#eval built.toOption.map (·.runSync)

-- an observation has a text, and the text reads back to the observation: the empty fallback of
-- `Canonical.text` is not what shows
#guard (built.toOption.map fun b => (Run.runClock b []).observe).any fun o =>
  !(Store.Canonical.text o).isEmpty && (Store.Canonical.text o).startsWith "{\"state\":\"terminated\""

-- control: a carrier with its own `Repr` keeps it. The generic instance would print the JSON.
#guard toString (repr (Store.Val.nat 3)) = "(Val.nat 3)" &&
  Store.Canonical.text (Store.Val.nat 3) = "{\"_tag\":\"nat\",\"n\":3}"
#guard s!"{Ty.nat}" = Ty.nat.render

end Test.Api.FormatContract
