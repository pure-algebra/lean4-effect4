import Effect4.Api.RunnerDerived
import Effect4.Api.RefusalsDerived
import Effect4.Api.ObjectDerived
import Effect4.Api.Object

/-!
# Format — the text of a carrier, for `#eval` and for a string

A carrier with a `Canonical` instance has one public JSON: its shape prints its value
(`ShapeDoc.printTree`). This module reads that print as the carrier's `Repr` and `ToString`, so
`#eval` shows a built program, a run's exit, an observation and a refusal. It derives nothing and
lists no carrier: a type that gains a `Canonical` instance gains its text.

* The two generic instances have low priority. A carrier with its own `Repr` or `ToString` (a
  value, a type, a printer's refusal) keeps it.
* The text is made from the JSON's bytes by the strict decoder of the store (`decodeString`), so
  every declaration here is within `[propext, Quot.sound]`. The library's `String.fromUTF8!`
  reaches `Classical.choice`.
* A program that was built shows its certificate: its type, its requirements and its tables. The
  program itself prints through `Built.program`.

What stays out: a carrier with no `Canonical` instance (`Run.Work`, `Api.ReplayCheckRefusal`) has
no text here. Only the root `Effect4` imports this one, and no lowered root reaches it.
-/

set_option autoImplicit false

namespace Effect4.Store.Canonical

open Effect4.Program

/-- The canonical JSON of a value as text. The bytes are the printer's, so the decoder accepts
them; a refusal would show as the empty text. -/
def text {α : Type} [Canonical α] (a : α) : String :=
  let json := (Canonical.shape α).printTree (Canonical.toVal a)
  (decodeString (json.render.map Nat.toUInt8)).getD ""

instance (priority := 10) instRepr {α : Type} [Canonical α] : Repr α :=
  ⟨fun a _ => .text (text a)⟩

instance (priority := 10) instToString {α : Type} [Canonical α] : ToString α := ⟨text⟩

instance : ToString Store.Val := ⟨Store.Val.render⟩

instance : ToString Ty := ⟨Ty.render⟩

instance : Repr Api.Built := ⟨fun b _ => .text (text b.certificate)⟩

instance : ToString Api.Built := ⟨fun b => text b.certificate⟩

instance : ToString Api.ApplicationRefusal :=
  ⟨fun r => (r.entry.map fun entry => "the entry " ++ entry ++ ": ").getD "" ++ text r.why⟩

instance : Repr Api.ApplicationRefusal := ⟨fun r _ => .text (toString r)⟩

instance {app : SigApp} : Repr (Api.Typed app) := ⟨fun t _ => .text (text t.ty)⟩

end Effect4.Store.Canonical
