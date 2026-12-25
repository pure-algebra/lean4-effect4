import Effect4.Laws.Program.Typed.Results
import Effect4.Laws.Auto.Obligations
import Effect4.Program.Admission

/-!
# Laws.Program.Typed.AdmittedSource — from the API's admission to the typed state

The typed state's milestones range over lawful sources (`ProgramSource`, decisions row 114). The
API admits a program against an application's signature (`AdmittedProgram program app`,
`src/Effect4/Program/Admission.lean`), and admission runs the signature's own located refusal
(`admitSig`, decisions row 21's slice, step 2: the plan is
`git:9455bff50:docs/research/2026-10-04-claude-lead/sigapp-slice-plan.md`). So every admitted program denotes a
lawful source, with no premise.

* `lawfulSig_of_admitted` (proved): an admitted program's signature is lawful. It is the
  certificate's `signature` field read through `admitSig_ok_iff`.
* `AdmittedProgram.source` and `reachable_typed_admitted` (proved): the source an admitted
  program denotes, its rows, its declared services and its named types, and M6's consequence for
  it, at every declaration table (the audit's D3).
* `m7_admitted` (proved): at the empty row table, a program the API admits, with a closed
  requirement row and an answer-free tape, never goes wrong. One world types the run at each tape
  (`TypedAt`), and a later world extends an earlier one. Its named types may be declared.

Placement (`AGENTS.md`). Concepts: `translation-simulation` (M7) and `residual-program-typing`
(admission). Claims: `m7-admitted` and `admitted-source-lawful`, in R9 and R1. Reach: any
`SigApp`, declared services included; for M7 the empty row table. The declared services reach
these statements only through tests until the slice's step 3 (`Author.build` builds at
`SigApp.ofTable table`). It does not establish code generation at `app.signature` (step 4), M7 at a
non-empty row table (DI-57, R6), or structured service carriers (decisions row 118). It unlocks
R1's "every milestone statement takes the signature" for the API's admission, and M6 for every
admitted program with row 117's closed requirement row.
-/

set_option autoImplicit false

namespace Effect4.Program.Typed

open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Sched

/-- **The bridge** (proved; claim `admitted-source-lawful`). An admitted program's signature is
lawful: admission ran `admitSig` (decisions row 21), and `admitSig_ok_iff` reads its `ok` as
`LawfulSig`. `E4-TYPED-CE-041`'s three witnesses, which the table-indexed admission admitted, are
refused now (`Test/Counterexamples/Program/AdmissionUnserved.lean`). -/
theorem lawfulSig_of_admitted {program : NativeEff} {app : SigApp}
    (a : AdmittedProgram program app) : LawfulSig app :=
  (admitSig_ok_iff app).mp a.signature

/-- The source an admitted program denotes: its rows, its declared services and its named types,
lawful by the bridge. -/
def _root_.Effect4.Program.AdmittedProgram.source {program : NativeEff} {app : SigApp}
    (a : AdmittedProgram program app) : ProgramSource :=
  { program, table := app.rows, services := app.services, types := app.types,
    lawful := lawfulSig_of_admitted a }

/-- **M6 for a program the API admits**, at any signature: every machine its admitted tapes reach
is typed when its requirement row is closed at the load (decisions row 117). -/
theorem reachable_typed_admitted {program : NativeEff} {app : SigApp}
    (a : AdmittedProgram program app) (fuel : Nat)
    (tape : List Api.Decision) (closedRow : a.ty.requires = Env.Requirement.empty)
    {compileFuel : Nat} (admitted : AdmittedTape a.source a.ty fuel tape compileFuel) :
    ∃ w, MachineTyped a.source a.ty w (replayR program fuel tape compileFuel).machine :=
  reachable_typed a.source a.ty fuel a.typed closedRow tape admitted

/-- **One world types a run at one tape**: at the empty row table, `w` types the reference
machine (`J`), the exits and the stores that the frame machine records, and the frame machine has
not halted. The reference machine and the frame machine take one tape in step (`run_eq_ref`). -/
structure TypedAt {program : NativeEff} {app : SigApp} (a : AdmittedProgram program app)
    (fuel compileFuel : Nat) (w : World) (tape : List Api.Decision) : Prop where
  /-- the code that each fiber still has to run, and each frame of its stack -/
  code : MachineTyped a.source a.ty w (replayR program fuel tape compileFuel).machine
  /-- the root's exit has the program's type, and each other exit its fiber's -/
  exits : ExitsFit a.ty w (obs (Api.replay program fuel tape [] compileFuel).machine)
  /-- each cell and each promise holds a member of its type -/
  stores : StoresFit a.source w (obs (Api.replay program fuel tape [] compileFuel).machine).stores
  running : (Api.replay program fuel tape [] compileFuel).machine.stuck = none

/-- **M7 for a program the API admits** at the empty row table (R9 at the API's admission): with a
closed requirement row and no host answer, one world types the run at each tape (`TypedAt`). Where
the tape goes on, the later world extends the earlier one, so each fiber, promise and cell keeps
its type. The command budget and the compile budget are free. M7a–c at one tape (`M7Exits`,
`M7Stores`, `M7NoHalt`) are its three fields at the empty continuation. It does not say that a type
in the world is the one that the checker gave a fork or an allocation. -/
theorem m7_admitted {program : NativeEff} {app : SigApp} (a : AdmittedProgram program app)
    (closedRow : a.ty.requires = Env.Requirement.empty) (fuel compileFuel : Nat)
    (tape later : List Api.Decision) (answerFree : ∀ d ∈ tape ++ later, NoHostAnswer d) :
    ∃ w w', hostOrder.le w w' ∧ TypedAt a fuel compileFuel w tape ∧
      TypedAt a fuel compileFuel w' (tape ++ later) := by
  have typedAt : ∀ {w : World} {t : List Api.Decision},
      MachineTyped a.source a.ty w (replayR program fuel t compileFuel).machine →
        TypedAt a fuel compileFuel w t := fun {w t} typed => by
    refine ⟨typed, ?_, ?_, ?_⟩
    · rw [replay_obs_eq program fuel t compileFuel]
      exact (obsTyped_of_machineTyped typed).1
    · rw [replay_obs_eq program fuel t compileFuel]
      exact (obsTyped_of_machineTyped typed).2
    · rw [replay_stuck_eq program fuel t compileFuel]
      exact typed.live.running
  obtain ⟨w, w', le, now, after⟩ := noHostAnswer_typed_along a.source a.ty fuel
    (load_typed a.source a.ty fuel compileFuel a.typed closedRow)
    (decision_preserves a.source a.ty fuel) tape later answerFree
  exact ⟨w, w', le, typedAt now, typedAt after⟩

/-- **An admitted closed program never dies of a missing service** (R9; decisions row 117, part
two). Its requirement row is empty, so no fiber of its run records a failure that names a service
the context lacks, at any command and compile budget and on any answer-free tape. A program whose row
is not empty can (`Test/Program/H2PartOne.lean`, `openRead`). -/
@[semantics "context-requirements" (requirement := R9)]
theorem m7_no_missingService {program : NativeEff} {app : SigApp} (a : AdmittedProgram program app)
    (closedRow : a.ty.requires = Env.Requirement.empty) (fuel : Nat) (tape : List Api.Decision)
    (answerFree : ∀ d ∈ tape, NoHostAnswer d) {compileFuel : Nat} {id : FiberId} {cause : CauseV}
    (recorded : (id, some (.failure cause)) ∈
      (obs (Api.replay program fuel tape [] compileFuel).machine).exits)
    (key : ServiceKey) (ann : ReasonAnnotations Ann) :
    .die (.missingService key) ann ∉ cause.reasons := fun member =>
  nomatch exits_no_machineDie a.source a.ty fuel tape a.typed closedRow
    (admittedTape_of_noHostAnswer a.source a.ty fuel tape answerFree) recorded _ member

end Effect4.Program.Typed
