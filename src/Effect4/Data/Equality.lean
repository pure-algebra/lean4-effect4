module

@[expose] public section

/-!
# Data.Equality — equality comes from decidable equality

Since Lean 4.36, `Nat`, `Int`, `String` and the fixed-width integers take `==` and its laws from
their order package, whose proofs reach `Classical.choice`. The five instances that derive equality
from an order come last here, below Lean's own `low`, so equality comes from decidable equality and
stays within `[propext, Quot.sound]`. Every hand-written module that imports nothing else of the
library imports this one, except `Effect4.Laws.Auto.ListSubset`, which is compiled to native code.
-/

attribute [instance 50] Std.PreorderPackage.toBEq Std.LawfulBEqOrd.lawfulBEq
  Std.LawfulBEqOrd.equivBEq Std.instLawfulBEqOfLawfulOrderBEqOfIsPartialOrder
  Std.instEquivBEqOfLawfulOrderBEqOfIsPreorder
