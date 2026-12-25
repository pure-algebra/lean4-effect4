import Effect4.Laws.Program.Typed.AdmittedSource

/-! H2 part-one controls for shared exit exclusion and buffered race failures.
The machine's defects (`machineDie`: `badName`, `notImplemented`, `missingService`) are refused at
typed exit boundaries and at an exit type, while ordinary defects and interruptions stay admitted.
The last section runs programs on each side of the premise that the requirement row is empty. -/
set_option autoImplicit false
namespace Test.Program.H2PartOne
open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Sched Effect4.Program.Denote
open Effect4.Program.Typed
abbrev W := Effect4.Program.Typed.World

/-- Base exit membership refuses each defect of the machine at every type (decisions rows 152 and 117). -/
theorem base_machine_refused (w : W) (ty : EffTy) (defect : Defect)
    (made : machineDie (.die defect .empty) = true) : ¬ FitsExit w ty (.failure (Cause.die defect)) :=
  fun h => Bool.noConfusion
    (made.symm.trans (fitsExit_failure_shape h (.die defect .empty) (List.mem_singleton_self _)))

theorem base_badName_refused (w : W) (ty : EffTy) : ¬ FitsExit w ty (.failure (Cause.die .badName)) :=
  base_machine_refused w ty _ rfl

theorem base_notImplemented_refused (w : W) (ty : EffTy) :
    ¬ FitsExit w ty (.failure (Cause.die .notImplemented)) := base_machine_refused w ty _ rfl

theorem clean_still_allows_badName :
    cleanExit (.failure (Cause.die .badName)) = true := rfl

theorem badName_refused (w : W) (ty : EffTy) : ¬ ExitOk w ty (.failure (Cause.die .badName)) :=
  fun typed => base_badName_refused w ty typed.1

theorem notImplemented_refused (w : W) (ty : EffTy) :
    ¬ ExitOk w ty (.failure (Cause.die .notImplemented)) :=
  fun typed => base_notImplemented_refused w ty typed.1

/-- **`E4-TYPED-CE-008`, repaired**: a missing service is refused at every type, a type whose row
holds the key included, so no saved frame has it to carry between two rows. -/
theorem missingService_refused (w : W) (ty : EffTy) (key : ServiceKey) :
    ¬ ExitOk w ty (.failure (Cause.die (.missingService key))) :=
  fun typed => base_machine_refused w ty _ rfl typed.1

theorem bad_current_code_refused (root : ProgramSource) (w : W) (ty : EffTy) :
    ¬ TypedProg root w ty (.pure (.failure (Cause.die .badName))) :=
  fun typed => badName_refused w ty (TypedProg.pure_inv typed)

theorem notImplemented_current_code_refused (root : ProgramSource) (w : W) (ty : EffTy) :
    ¬ TypedProg root w ty (.pure (.failure (Cause.die .notImplemented))) :=
  fun typed => notImplemented_refused w ty (TypedProg.pure_inv typed)

/-- Every other defect stays admitted. -/
theorem ordinary_die_shape (ty : EffTy) (defect : Defect) (free : machineDie (.die defect .empty) = false) :
    NoShapeDefect ty (.failure (Cause.die defect)) := by
  intro reason member
  simp only [Cause.die_reasons, List.mem_singleton] at member
  subst member
  exact free

theorem user_die_admitted (w : W) (ty : EffTy) (payload : Nat) :
    ExitOk w ty (.failure (Cause.die (.user payload))) :=
  strongExit_of_clean w ty _ rfl (ordinary_die_shape ty _ rfl)

theorem user_current_code_admitted (root : ProgramSource) (w : W) (ty : EffTy) (payload : Nat) :
    TypedProg root w ty (.pure (.failure (Cause.die (.user payload)))) :=
  TypedProg.pure (user_die_admitted w ty payload)

theorem interrupt_admitted (w : W) (ty : EffTy) (who : Option FiberId) :
    ExitOk w ty (.failure (Cause.interrupt who)) := by
  apply strongExit_of_clean w ty _ rfl
  apply noShapeDefect_of_interrupts
  intro reason member
  simp only [Cause.interrupt_reasons, List.mem_singleton] at member
  subst member
  rfl

/-! Race failure-buffer controls. The current predicate refuses both forbidden buffers. The
actual raceComplete equality shows why checking only the incoming callback is insufficient. These finite payload
examples make no WorldValid, machine-reachability, or full transition claim. -/
namespace RaceFailureBuffers

def unitTy : EffTy := EffTy.pure .unit
def program : NativeEff := .succeed (.lit .unit)
def child : FiberId := ⟨1⟩
def world : W :=
  { initialWorld unitTy with
    Γ := fun _ => some unitTy
    Θ := fun _ _ => some unitTy }

def race (cause : CauseV) : Effect4.Program.Typed.RRace where
  id := 0
  host := Api.root
  token := 0
  state := {
    unstarted := []
    starting := none
    live := [child]
    remaining := 1
    failures := cause.reasons
    winner := none
    accepted := none
    cleanupNeeded := false
    requests := []
    cleanup := none
    cleanupRequested := false }
  settled := false
  programs := []
  registering := false

theorem new_badName_refused :
    ¬ RacePayload (program : ProgramSource) world (race (Cause.die .badName)) unitTy :=
  fun typed => badName_refused _ _ typed.failures

theorem new_notImplemented_refused :
    ¬ RacePayload (program : ProgramSource) world (race (Cause.die .notImplemented)) unitTy :=
  fun typed => notImplemented_refused _ _ typed.failures

theorem new_admitted (cause : CauseV) (typed : ExitOk world unitTy (.failure cause)) :
    RacePayload (program : ProgramSource) world (race cause) unitTy := by
  refine ⟨rfl, typed, ?_, ?_, ?_, ?_⟩
  · intro pair member; cases member
  · intro exit member; cases member
  · intro wait member; cases member
  · intro id member
    exact ⟨unitTy, rfl, Ty.sub_refl _, Ty.sub_refl _⟩

theorem user_die_admitted (value : Nat) :
    RacePayload (program : ProgramSource) world (race (Cause.die (.user value))) unitTy := by
  exact new_admitted _ (H2PartOne.user_die_admitted world unitTy value)

theorem interrupt_admitted :
    RacePayload (program : ProgramSource) world (race (Cause.interrupt none)) unitTy := by
  exact new_admitted _ (H2PartOne.interrupt_admitted world unitTy none)

/-- The final child can contribute an empty, admitted cause; settlement still publishes all
previously buffered reasons. Thus checking only the new callback exit cannot close the hole. -/
theorem raceComplete_packages_buffer (cause : CauseV) :
    (Supervision.raceComplete (race cause).state child (.failure Cause.empty)).accepted =
      some (.failure cause) := by
  rw [Supervision.raceComplete_failure_last (race cause).state child Cause.empty
    (List.mem_singleton_self _) rfl (Nat.le_refl 1)]
  change (some (.failure ⟨cause.reasons ++ []⟩) : Option ExitV) = some (.failure cause)
  rw [List.append_nil]

theorem last_empty_failure_typed : ExitOk world unitTy (.failure Cause.empty) :=
  strongExit_of_clean world unitTy _ rfl (fun _ member => nomatch member)

theorem raceComplete_publishes_badName :
    (Supervision.raceComplete (race (Cause.die .badName)).state child
      (.failure Cause.empty)).accepted = some (.failure (Cause.die .badName)) :=
  raceComplete_packages_buffer _

theorem raceComplete_publishes_notImplemented :
    (Supervision.raceComplete (race (Cause.die .notImplemented)).state child
      (.failure Cause.empty)).accepted = some (.failure (Cause.die .notImplemented)) :=
  raceComplete_packages_buffer _

end RaceFailureBuffers

/-! ## The premise on the requirement row

A closed program never records a missing service (`m7_no_missingService`,
`src/Effect4/Laws/Program/Typed/AdmittedSource.lean`). The two red programs show why the row must be
empty. The three green ones read a service in a finalizer, after its region, and in a child. -/

/-- A free key whose type code spells a number. -/
def tag : ServiceKey := ⟨⟨100⟩, ⟨4⟩⟩

def rootExit (e : NativeEff) : Option ExitV :=
  ((obs (Api.replay e 4000 [.evaluate Api.root]).machine).exits.find? (·.1 == Api.root)).bind (·.2)

def rowOf (e : NativeEff) : Option (List ServiceKey) :=
  (Program.typeOfProgram (nativeSignature []) e).map (·.requires.elems)

/-- Red: the premise on the row is needed. This program's row holds its key, and it dies. -/
def openRead : NativeEff := .service tag
#guard rowOf openRead = some [tag]
#guard rootExit openRead = some (.failure (Cause.die (.missingService tag)))

/-- Red: a scoped fork outside `scoped` reads the scope service. Its row holds the scope key. -/
def openFork : NativeEff := .withFiber (.forkScoped (.succeed (.lit (.nat 1))) ⟨false, false, .inherit⟩)
#guard rowOf openFork = some [Env.scopeKey]
#guard rootExit openFork = some (.failure (Cause.die (.missingService Env.scopeKey)))

/-- Green, a region left: the release is registered inside the region that provides the key and runs
when the outer scope closes, after the region has restored the context. -/
def releaseAfterRegion : NativeEff :=
  .scoped (.bind (.provideService tag (.lit (.nat 7))
    (.acquireRelease (.succeed (.lit .unit)) (.service tag))) (.succeed (.lit (.nat 1))))
#guard rowOf releaseAfterRegion = some []
#guard rootExit releaseAfterRegion = some (.success (.nat 1))

/-- Green, a finalizer in the region of its body: it reads the key after the body has failed. -/
def finalizerReads : NativeEff :=
  .provideService tag (.lit (.nat 7)) (.onExit (.fail (.lit (.nat 3))) (.service tag))
#guard rowOf finalizerReads = some []
#guard rootExit finalizerReads = some (.failure (Cause.fail (.tag 3)))

/-- Green, a child: it runs in the context of its parent at the fork, and is joined. -/
def childReads : NativeEff :=
  .provideService tag (.lit (.nat 7))
    (.bind (.withFiber (.fork (.service tag) ⟨true, false, .inherit⟩)) (.awaitFiber (.var 0) .joinEffect))
#guard rowOf childReads = some []
#guard rootExit childReads = some (.success (.nat 7))

def childReadsAdmitted : AdmittedProgram childReads (.ofTable []) where
  ty := ⟨.nat, .never, .empty⟩
  typed := by cbv
  formed := (Effect4.Program.Formation.checkInput_eq_none_iff _ _).mp (by decide +kernel)
  signature := by decide +kernel
  columnsType := by decide +kernel

/-- One family of worlds types that run after its load, after its evaluation and after a flush, and
each world extends the ones before it. The two budgets are free. -/
example (fuel compileFuel : Nat) : ∃ worlds : Nat → Typed.World,
    (∀ i j, i ≤ j → hostOrder.le (worlds i) (worlds j)) ∧
      ∀ i, TypedAt childReadsAdmitted fuel compileFuel (worlds i)
        ([.evaluate Api.root, .flush].take i) :=
  m7_admitted childReadsAdmitted rfl fuel compileFuel [.evaluate Api.root, .flush]
    fun _ member => by
      rcases List.mem_cons.mp member with rfl | member
      · trivial
      · cases List.mem_singleton.mp member; trivial

/-- The theorem at that program: no fiber of its run dies of the missing key, at any two budgets. -/
example (fuel compileFuel : Nat) {id : FiberId} {cause : CauseV}
    (recorded : (id, some (.failure cause)) ∈
      (obs (Api.replay childReads fuel [.evaluate Api.root] [] compileFuel).machine).exits) :
    .die (.missingService tag) .empty ∉ cause.reasons :=
  m7_no_missingService childReadsAdmitted rfl fuel _
    (fun _ member => by cases List.mem_singleton.mp member; trivial) recorded tag .empty

end Test.Program.H2PartOne
