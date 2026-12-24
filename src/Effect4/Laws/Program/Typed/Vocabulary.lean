import Effect4.Data.Equality

/-!
# Typed/Vocabulary — what a position's typing source can be

The vocabulary of the typed-state source table (`git:9455bff50:docs/research/2026-09-18-position-census-design.md`
§2B). Rows are ordinary `List Row` declarations, decoded from their kernel expressions by
`Laws/Program/Typed/TypedSources.lean` for the totality gate and direct declaration generator. This module holds only the
data types, with no meta import, so that anything may name them.

The world is the tables plus the store: the fiber table `Γ` (every fiber ever forked, at the
type it was forked at), the promise table `Π` (every deferred cell, at the type it was made
at: the row's types for `deferredMake`, the layer's type for `memoBuild`), and the cell table `Ρ`
(every allocated cell, at the type it was made at; every stored value fits it, `CellsTyped` in
`Typed/Adequacy.lean`). Handles carry no type in `Val.hasTy` (DI-17, decisions row 44), so
every handle is typed by the world.
-/

namespace Effect4.Program.Typed

/-- Where a position's expected type comes from. Terms are spelled over the owner value `x`
(and, for a nested owner, its `inherited` expectation). -/
inductive Expected
  /-- The fiber table at this id. -/
  | fiber (id : String)
  /-- The expectation the enclosing owner passes down (`RSaved` inside `RunFiber`). -/
  | inherited
deriving Repr, BEq, Inhabited

/-- What the invariant states at a position, or on a containment edge. -/
inductive Source
  /-- `TypedProg w e p`. -/
  | program (e : Expected)
  /-- `∀ w' ≥ w, ∀ ex, ExitOk e ex → TypedProg w' e' (next ex)`. -/
  | continuation (e : Expected)
  /-- `Val.hasTy ∧ validIn`. -/
  | value (e : Expected)
  /-- `ExitOk`. -/
  | exit (e : Expected)
  /-- `causeAdmits`. -/
  | cause (e : Expected)
  /-- An interpreter hook: typed at what its consumer installs it as; `none` when the reference
  never calls it (the read census checks). -/
  | hook (consumer : Option String)
  /-- A store column carried as its own clause (the cell columns `CellsTyped`, the promise table). -/
  | column (name : String) (keyConstructor : Option String := none)
  /-- Written, never read back as an answer (the read census checks). -/
  | journal
  /-- A hand predicate over a whole field: on a position, over the position's own type; on an
  edge, over the field's whole type (the stack, the pending list, the races, the context). -/
  | custom (pred : String)
  /-- A structure predicate receives the whole value. A constructor predicate receives
  every argument, including metadata that is not itself a census position. Descendant rows
  are redundant unless their type is also reached outside this owner. -/
  | owner (pred : String)
  /-- Named debt: must be cited by a decisions or DI row. -/
  | refused (reason : String)
  /-- On a containment edge: the child's `Ok` at this expectation instead of the parent's. -/
  | nested (e : Expected)
  /-- On a containment edge with one child type: a hand predicate at the child's type, stated at
  each child the field holds (through the edge's wrappers) beside the child's own clause. It
  covers nothing (decisions row 151 (a″): every finalizer a scope holds is typed, and a foreign
  finalizer's capture keeps its own clause). -/
  | each (pred : String)
deriving Repr, BEq, Inhabited

/-- One row: a census field key (`Owner.field`), structure name or constructor name,
and its source. -/
abbrev Row := String × Source

end Effect4.Program.Typed
