import Effect4.Laws.Auto.Semantics
import ProofGraph.Goal
import ProofGraph.Sketch
import Test.Audit.ReachFixture

namespace Test.Audit.SemanticsCensus

@[semantics "fixture-one"] theorem firstWitness : True := True.intro
@[semantics "fixture-two"] theorem secondWitness : 1 = 1 := rfl
theorem untaggedWitness : True := True.intro
-- An authored name that begins with `eq_` is counted: the population is decided by Lean's own
-- auxiliary predicates (`ProofGraph.isAuxiliary`), not by spelling.
theorem eq_cata : True := True.intro
-- A private declaration is an author's: the number in its mangled name is no auxiliary's mark.
private theorem privateWitness : True := True.intro

-- The attribute keyword stays available as an ordinary identifier.
def semantics : Nat := 1
#guard semantics == 1

/-- error: semantics: expected a nonempty kebab-case concept id -/
#guard_msgs (error) in
attribute [semantics "Not a concept"] untaggedWitness

/-- error: semantics: Test.Audit.SemanticsCensus.firstWitness already has a concept -/
#guard_msgs (error) in
attribute [semantics "other-concept"] firstWitness

/-- error: semantics: expected a requirement id such as R4 -/
#guard_msgs (error) in
attribute [semantics "fixture-one" (requirement := Q1)] untaggedWitness

/-- error: Cannot add attribute `[semantics]` to declaration `Nat.add_comm` because it is in an imported module -/
#guard_msgs (error) in
attribute [semantics "fixture-one"] Nat.add_comm

/-- error: semantics census: module Missing.Semantic.Module is not loaded -/
#guard_msgs (error) in
#semantics_census Missing.Semantic.Module

/--
info: semantics census
fixture-one	Test.Audit.SemanticsCensus.firstWitness	theorem	#[]
fixture-two	Test.Audit.SemanticsCensus.secondWitness	theorem	#[]
untagged: 3 theorems in 1 modules (universe: Test.Audit.SemanticsCensus)
Test.Audit.SemanticsCensus	Test.Audit.SemanticsCensus.eq_cata
Test.Audit.SemanticsCensus	Test.Audit.SemanticsCensus.untaggedWitness
Test.Audit.SemanticsCensus	_private.Test.Audit.SemanticsCensus.0.Test.Audit.SemanticsCensus.privateWitness
-/
#guard_msgs in
#semantics_census Test.Audit.SemanticsCensus

-- Planned-goal fixtures (decisions row 203), loaded by the separate report driver
-- (`tools/Drivers/SemanticsControls.lean`); they follow the census snapshot.
/-- an open planned goal -/
proof_goal wantedGoal : True
/-- a theorem that rests on the goal: proved modulo `wantedGoal` -/
theorem restingWitness : True ∧ True := ⟨wantedGoal, True.intro⟩
/-- a result that no root of the controls reaches; it keeps the module of the step that it uses -/
theorem looseWitness : 1 = 1 := Test.Audit.ReachFixture.step
-- a stand-in that a statement speaks of behind a definition, which the report's titles must name
def standIn : Nat := 0
def behind : Nat := standIn
/-- its statement names `behind` alone, and `behind` is the stand-in -/
theorem standInWitness : behind = behind := rfl
/-- its proof uses the stand-in, and its statement does not speak of it -/
theorem standInProof : 0 = 0 := (rfl : standIn = 0)
-- a sketch: proved modulo its two parts, which no requirement of the controls reaches
/--
info: Test.Audit.SemanticsCensus.sketchedGoal: proved modulo 2 part(s)
proof_goal sketchedGoal.part1 : True
proof_goal sketchedGoal.part2 : True
-/
#guard_msgs in
proof_sketch sketchedGoal : True ∧ True := by
  refine ⟨?_, ?_⟩

-- Placed fixtures (decisions row 207): a goal and a theorem placed at the controls' requirement
-- `R2`, and a sketch whose parts carry its placement.
/-- a goal placed at `R2` -/
@[semantics "fixture-two" (requirement := R2)] proof_goal placedGoal : 1 = 1
/-- a theorem placed at `R2` -/
@[semantics "fixture-two" (requirement := R2)] theorem placedWitness : True := True.intro
/--
info: Test.Audit.SemanticsCensus.placedSketch: proved modulo 1 part(s)
@[semantics "fixture-two" (requirement := R2)] proof_goal placedSketch.part1 : True
-/
#guard_msgs in
@[semantics "fixture-two" (requirement := R2)] proof_sketch placedSketch : True ∧ True := by
  refine ⟨?_, True.intro⟩

-- Acceptance fixtures (decisions row 206), for the report's refusals: a battery namespace whose
-- `stage` is not a `Reach` literal, and one that waits on a requirement the registry lacks.
def notReach.stage : Nat := 1
def notReach.waitsOn : List String := ["R1"]
def unknownWait.stage : Nat := 1
def unknownWait.waitsOn : List String := ["R99"]

end Test.Audit.SemanticsCensus
