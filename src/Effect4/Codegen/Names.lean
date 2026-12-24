import Effect4.Data.Equality
import TypeScript.Identifier

/-!
# Legal target names, once

The names the surface mints or accepts are decided here and nowhere else. The lexical
check of the original source and the Effect v4 profile used to carry this predicate
separately, so a repair to one left the other accepting what it rejected (review log,
B21). Nothing here claims a host exports the name or that the name has a type; it is
the spelling rule alone.

## A service method's key (decisions row 449 (6), gap 2)

An author writes a service method as the plain word (`put`, `get`, `delete`), and the generated
code spells it (owner, 2026-10-22). The spelling is one function, `methodKey`, and its inverse,
`methodName`: a hazard, a reserved word of TypeScript or `__proto__`, which a literal reads as the
prototype, carries the suffix `_` (`delete_`, `__proto___`); every other name is its own key. The
pair is an exact embedding on the names `methodAdmitted` admits: the retraction
`methodName (methodKey m) = some m` and exactness `methodName k = some m → k = methodKey m`
(`methodName_methodKey`, `methodKey_of_methodName`, `src/Effect4/Laws/Codegen/Services.lean`).
So a key reads back without context, and an authored name that a hazard spells (`delete_`) is
refused: it would read back as the hazard.
-/

namespace Effect4.Codegen.Names

/-- Ambient value names a generated or admitted binding must not shadow. -/
def reservedExtra : List String := ["arguments", "eval", "undefined", "NaN", "Infinity"]

/-- A legal binding name: a target identifier that is no reserved word and no ambient value. -/
def binderName (name : String) : Bool :=
  TypeScript.targetIdentifier name && !reservedExtra.contains name

/-- The identifier-shaped names that no plain key may spell: TypeScript's reserved words, which
`targetIdentifier` refuses, and `__proto__`, which a literal reads as the prototype
(`Codegen.Record.keyForm`). -/
def hazardKeys : List String := "__proto__" :: TypeScript.reservedIdentifiers

/-- A plain key of an object literal and a plain member of a shape: a target identifier other
than `__proto__`. -/
def plainKey (k : String) : Bool := TypeScript.targetIdentifier k && !decide (k = "__proto__")

/-- **The printed key of an authored method name**: a hazard carries the suffix `_`; every other
name is its own key. -/
def methodKey (m : String) : String := if hazardKeys.contains m then m ++ "_" else m

/-- The names the spelling admits: a plain key or a hazard, and no key that a hazard spells, which
would read back as the hazard. -/
def methodAdmitted (m : String) : Bool :=
  (plainKey m || hazardKeys.contains m) && !hazardKeys.any (fun h => decide (h ++ "_" = m))

/-- **The authored method name of a printed key**, the inverse of `methodKey`: the hazard that
spells it, or the key itself when it is a plain key. -/
def methodName (k : String) : Option String :=
  match hazardKeys.find? (fun h => decide (h ++ "_" = k)) with
  | some h => some h
  | none => if plainKey k then some k else none

end Effect4.Codegen.Names
