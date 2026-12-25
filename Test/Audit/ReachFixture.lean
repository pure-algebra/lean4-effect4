import Effect4.Laws.Auto.Semantics

/-! A module for the reach controls (`tools/Drivers/SemanticsControls.lean`): a step, and a result
that uses it. A tag and a docstring stand on the step, and neither keeps the module. -/
namespace Test.Audit.ReachFixture

/-- A headline result of R11, says this docstring (decisions row 453). -/
@[semantics "fixture-one"] theorem step : 1 = 1 := rfl
theorem result : 1 = 1 ∧ 1 = 1 := ⟨step, step⟩

end Test.Audit.ReachFixture
