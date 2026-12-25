/-!
# Tools.ArchitectureRoles — the one hand-written input of the architecture map

`tools/Tools/Architecture.lean` measures the tree and writes `.lake/gen/architecture-map.html`.
Everything measured comes from the tree itself: the import headers through Lean's own parser,
declaration counts from the loaded roots, sizes from disk, the generated groups from
`docs/GENERATED.md`, the pinned packages from `lakefile.toml`. What the tree cannot say is
*what a directory is for* and *which direction imports are supposed to run*. That is this
module: one area per directory with its column, its height in the column and its role; the
layering rule; the imports a document names and accepts. The proof graph the map draws is derived
from the semantics report (`make gen-semantics`), not declared here.

The driver lists a Lean file under no declared area, and a declared path that does not exist,
and draws the map anyway: the map is a report, not a gate (decisions row 375). It exits 0 on
every import it finds against the direction too.
-/

namespace Tools.Architecture

/-- The column of the map a path belongs to. The first four are Lean roots and carry import
edges; the rest are estates measured by file walk. -/
inductive Column
  | runtime | laws | tools | tests | ocaml | ts | host | docs | vendor
deriving BEq, Repr, Inhabited, DecidableEq

def Column.title : Column → String
  | .runtime => "The runtime root · lake library Effect4"
  | .laws => "The proof graph · lake library Effect4Laws"
  | .tools => "The tool roots · ProofGraph, Conform, Tools, Compiler, OCaml5, Effect4Gen"
  | .tests => "The batteries and gates · lake library Test"
  | .ocaml => "The OCaml estate · ocaml/"
  | .ts => "The TypeScript face · ts/eff and the tsgo oracle"
  | .host => "Host gates, scripts and promoted results"
  | .docs => "The authorities and the record"
  | .vendor => "Pinned references"

def Column.isLean : Column → Bool
  | .runtime | .laws | .tools | .tests => true
  | _ => false

def Column.order : Column → Nat
  | .runtime => 0 | .laws => 1 | .tools => 2 | .tests => 3
  | .ocaml => 4 | .ts => 5 | .host => 6 | .docs => 7 | .vendor => 8

/-- One area: a directory, or one file, and what it is for. `layer` is its height in the
column: an import inside a column may only point at the same height or lower. A `detail`
area is listed in the file map but its edges roll up to the enclosing area, so the diagram
stays readable. `measure := false` lists a path without walking it (the vendored sources). -/
structure Area where
  path : String
  column : Column
  layer : Nat
  title : String
  role : String
  detail : Bool := false
  measure : Bool := true
deriving Repr, Inhabited

/-- Every directory with a Lean file, and every estate the map shows, has one row here. -/
def areas : List Area := [
  -- the runtime root, bottom up
  ⟨"src/Effect4/Data", .runtime, 0, "Data", "requirement rows, JSON, lawful optics, ASCII", false, true⟩,
  ⟨"src/Effect4/Store/Carrier", .runtime, 1, "Store/Carrier", "value trees, their byte codec, images, digests and folds below Machine", false, true⟩,
  ⟨"src/Effect4/Store/Domain", .runtime, 4, "Store/Domain", "canonical documents, nodes, persistence, and program wire projections above Schema", false, true⟩,
  ⟨"src/Effect4/Store/Domain/Derived", .runtime, 4, "Store/Domain/Derived", "generated `Canonical` instances (the derived group)", true, true⟩,
  ⟨"src/Effect4/Machine", .runtime, 2, "Machine", "`Cause` and `Exit`, the frame alphabet, the scope machine, the fiber machine (`RunMachine`, `replayEval`), the stores, the wake protocol, the logical clock", false, true⟩,
  ⟨"src/Effect4/Program", .runtime, 3, "Program", "`Eff`, `Ty`, the checker, the native rows and atoms, `compile`, provision and config", false, true⟩,
  ⟨"src/Effect4/Program/Authoring", .runtime, 3, "Program/Authoring", "the authoring surface: modules, lifts, rows, forms; the mask that restores, as a derived form over `bind` (`Mask.lean`, decisions rows 244 to 246); a term at a declared type (`Ascribe.lean`)", true, true⟩,
  ⟨"src/Effect4/Program/Typing", .runtime, 3, "Program/Typing", "the typing rules the checker and the declarative judgement share", true, true⟩,
  ⟨"src/Effect4/Program/Packages", .runtime, 3, "Program/Packages", "the two package tables", true, true⟩,
  ⟨"src/Effect4/Step.lean", .runtime, 4, "Step", "the step language: `Step`, a pure term over a module's cell, in the namespace `Effect4.Modules` (decisions row 330)", false, true⟩,
  ⟨"src/Effect4/Step", .runtime, 4, "Step/", "the step language's elaborators, named inputs, lists and renaming, in the namespace `Effect4.Modules`", true, true⟩,
  ⟨"src/Effect4/Library", .runtime, 4, "Library", "the composed modules, programs over the authoring surface (decisions rows 255 and 332): each module's model, cell, steps and operations, in latest's module map (decisions row 335); the words, the wrappers and the encoding table that they share", false, true⟩,
  ⟨"src/Effect4/Library/Table.lean", .runtime, 4, "Library/Table", "the encoding table of a module's relation: each model identity's handle and its hint, the table's injectivity, and the one change of a step; data that a model reads", true, true⟩,
  ⟨"src/Effect4/Library/Latch", .runtime, 4, "Library/Latch", "the Latch's model, its steps and its registration", true, true⟩,
  ⟨"src/Effect4/Library/Words.lean", .runtime, 4, "Library/Words", "the pieces of a step term that name no module, in `Effect4.Modules`: `idTy`, the words (one application of a native atom each), the removal pass `removeById`, and a list that a term writes out (`listOf`)", true, true⟩,
  ⟨"src/Effect4/Library/Waiting.lean", .runtime, 4, "Library/Waiting", "the shared pieces of a module that waits, in `Effect4.Modules` (decisions rows 221, 238, 240 and 276): the posted helper, the cleanup on interruption, the wait at a mask's restore site, the wrapper in its two forms over a module's `Waiter`, the wrapper at a caller's restore (`waitRetryAt`) and the protected body (`protectedBy`); every binder is minted", true, true⟩,
  ⟨"src/Effect4/Library/Queue", .runtime, 4, "Library/Queue", "the Queue's cell at a message type, its initial value, and its six step terms: one pure term over the cell for each step; its first operations (`Ops.lean`): `bounded`, `offer`, `take`, `poll` and `size`, library programs over the steps and the shared wrapper", true, true⟩,
  ⟨"src/Effect4/Library/Semaphore", .runtime, 4, "Library/Semaphore", "Semaphore's cell, its initial value at a total, and its five step terms: one pure term over the cell for each step (decisions row 265); its first operations (`Ops.lean`): `make`, `take`, `release`, `takeIfAvailable`, `withPermits` and `withPermitsIfAvailable`, library programs over the steps and the shared wrapper (decisions rows 260 and 276)", true, true⟩,
  ⟨"src/Effect4/Library/Pool", .runtime, 4, "Library/Pool", "Pool's cell at a resource type, its initial value at a list of resources, and its six step terms: one pure term over the cell for each step (decisions rows 267 to 269 and 276); its operations (`Ops.lean`): `make`, `use` and the close that `make` registers, library programs over the steps and the shared wrapper (decisions rows 267, 268, 276 and 279)", true, true⟩,
  ⟨"src/Effect4/Library/Stream", .runtime, 4, "Library/Stream", "the stream source record (`Source.lean`), its two step terms (`Steps.lean`), and its operations (`Ops.lean`): `drain`, `runWith`, `runCollect`, `runForEach` and stored array sources (`ArrayDefs.lean`)", true, true⟩,
  ⟨"src/Effect4/Schema", .runtime, 4, "Schema", "the persisted Schema data plane; `Codec` is the type-directed JSON boundary; `Bridge` and `OfShape` are the type and shape arrows", false, true⟩,
  ⟨"src/Effect4/Codegen", .runtime, 5, "Codegen", "the pinned Effect profile: print and read, the template table, forms, bindings, module admission", false, true⟩,
  ⟨"src/Effect4/Ingest", .runtime, 5, "Ingest", "the ingest taxonomy", false, true⟩,
  ⟨"src/Effect4/Api", .runtime, 6, "Api", "the application face: author and build, run, the host session and protocol, supervision, inspection", false, true⟩,
  ⟨"src/Effect4/Run.lean", .runtime, 8, "Run", "the entry module for running a built program: re-exports the run API and the tape (decisions row 332)", false, true⟩,
  ⟨"src/Effect4/Run/Basic.lean", .runtime, 7, "Run/Basic", "the run API over `Api`: commands, the journal, replay", false, true⟩,
  ⟨"src/Effect4/Run/Tape.lean", .runtime, 7, "Run/Tape", "what a tool reads off a run, in `Effect4.Run`: the machine's view, the decision of a journal row, the raw replay of a decision tape (`replayFrom`, `machineOf`, `enoughFor`), the tape of a journal (`tapeFrom`), a funded run and a machine at rest", false, true⟩,
  ⟨"src/Effect4/Author.lean", .runtime, 8, "Author", "the entry module for writing a program or a module: re-exports program authoring, `deriving Modeled`, the step language and the wrappers (decisions row 332)", false, true⟩,
  ⟨"src/Effect4/Emit.lean", .runtime, 8, "Emit", "the entry module for what leaves the tree: re-exports the printer, Schema documents, the codec and the runner's byte boundary (decisions row 332)", false, true⟩,
  ⟨"src/Effect4/Format.lean", .runtime, 8, "Format", "the text of a carrier for `#eval` and for a string: `Repr` and `ToString` read off the canonical print, at low priority; imported on its own", false, true⟩,
  ⟨"src/Effect4/Library.lean", .runtime, 8, "Library", "the entry module of the prebuilt composed modules (decisions rows 332 and 335)", false, true⟩,
  ⟨"src/Effect4.lean", .runtime, 9, "Effect4", "the root: the face and the functional utilities; never Laws", false, true⟩,
  -- the proof graph
  ⟨"src/Effect4/Laws/Effects", .laws, 0, "Laws/Effects", "layer 0 of the typed-state invariant: the protocol-typed predicate on the free monad, its lifts and order, and the signature sum as the coproduct of the free monads; imports the pinned `Effects` only", false, true⟩,
  ⟨"src/Effect4/Laws/Auto", .laws, 1, "Laws/Auto", "the instruments: the censuses, the position gate, `#typed_state`, `#frame_rules`, the obligation ledger, the aesop banks", false, true⟩,
  ⟨"src/Effect4/Laws/Store", .laws, 1, "Laws/Store", "the store's laws", false, true⟩,
  ⟨"src/Effect4/Laws/Data", .laws, 1, "Laws/Data", "the data language's laws", false, true⟩,
  ⟨"src/Effect4/Laws/Store/Folds", .laws, 1, "Laws/Store/Folds", "fold connectors for store values", true, true⟩,
  ⟨"src/Effect4/Laws/Machine", .laws, 2, "Laws/Machine", "store and frame invariants, the store kernel, `Book` and `BMeans`, observations, approximation and scheduling laws", false, true⟩,
  ⟨"src/Effect4/Laws/Machine/Folds", .laws, 2, "Laws/Machine/Folds", "fold connectors for machine stores", true, true⟩,
  ⟨"src/Effect4/Laws/Machine/MaskDiscipline.lean", .laws, 2, "Laws/Machine/MaskDiscipline", "the saved mask's chain on a stack at one fixed base bit (`MaskChain`); the pop from an empty scratch stack, `getCont`, `frameExitState` and the entry of each region keep it, and one base with one stack gives one flag (`saved_mask_pop_discipline`)", true, true⟩,
  ⟨"src/Effect4/Laws/Program", .laws, 3, "Laws/Program", "typing soundness, meaning, the reference scheduler and evaluator, replay agreement, simulation, guards, authoring, the typed state", false, true⟩,
  ⟨"src/Effect4/Laws/Program/Typing", .laws, 3, "Laws/Program/Typing", "the checker sound and complete against `HasTy`; inversion; the term checker's rules in their introduction form (`TermIntro.lean`, decisions row 257)", true, true⟩,
  ⟨"src/Effect4/Laws/Program/Guard", .laws, 3, "Laws/Program/Guard", "the guard family's laws", true, true⟩,
  ⟨"src/Effect4/Laws/Program/Intro", .laws, 3, "Laws/Program/Intro", "the introduction laws by path", true, true⟩,
  ⟨"src/Effect4/Laws/Program/Handles", .laws, 3, "Laws/Program/Handles", "handle validity across the alphabet", true, true⟩,
  ⟨"src/Effect4/Laws/Program/Simulation", .laws, 3, "Laws/Program/Simulation", "the compiled machine paired with the reference, step by step", true, true⟩,
  ⟨"src/Effect4/Laws/Program/Agreement", .laws, 3, "Laws/Program/Agreement", "`run_eq_meaning` and its kin", true, true⟩,
  ⟨"src/Effect4/Laws/Program/Authoring", .laws, 3, "Laws/Program/Authoring", "the authoring surface's laws; the mask's builders keep the scope judgment (`Mask.lean`), and so does an ascription (`Ascribe.lean`)", true, true⟩,
  ⟨"src/Effect4/Laws/Program/Typed", .laws, 3, "Laws/Program/Typed", "the typed-state invariant: the vocabulary, the source table, the skeleton, the frames; the mask that restores: its image, its body and its boundaries (`Mask.lean`)", true, true⟩,
  ⟨"src/Effect4/Laws/Program/Folds", .laws, 3, "Laws/Program/Folds", "fold connectors for the denotations", true, true⟩,
  ⟨"src/Effect4/Laws/Program/ReferenceExpansion.lean", .laws, 3, "Laws/Program/ReferenceExpansion", "the reference expansion leaves no reference: one law of the generated folds at the seven sorts, the budget of the rounds, and `expanded_refs_nil_of_wf` at the bound of `Eff.expandRefs`", true, true⟩,
  ⟨"src/Effect4/Laws/Schema", .laws, 4, "Laws/Schema", "the Schema boundary's laws", false, true⟩,
  ⟨"src/Effect4/Laws/Codegen", .laws, 4, "Laws/Codegen", "printer and reader laws over the template table; module admission and checked production; the mask's two rows and its printed form (`Mask.lean`)", false, true⟩,
  ⟨"src/Effect4/Laws/Api", .laws, 5, "Laws/Api", "the runner, host session, supervision, frontier and fuel laws", false, true⟩,
  ⟨"src/Effect4/Laws/Run.lean", .laws, 5, "Laws/Run", "the run API's laws: `journal_replays`, `replay_unique`, `drive_eq_play`", false, true⟩,
  ⟨"src/Effect4/Laws/Run/Rows.lean", .laws, 5, "Laws/Run/Rows", "what a row of a run keeps and what it changes: playing rows keeps the run's name, budget and profile, a receipt row is inert, `applied_selects` and `control_retires`", false, true⟩,
  ⟨"src/Effect4/Laws/Run/Tape.lean", .laws, 5, "Laws/Run/Tape", "the laws of the tape: `tape_replays`, the four laws of the journal's cut, and `funded_replays`", false, true⟩,
  ⟨"src/Effect4/Laws/Slice/Lattice.lean", .laws, 5, "Laws/Slice/Lattice", "the generic theory of type slices, with no name of `Eff`, `Ty` or the checker: a type slice as the list of its kept sites, a view as a monotone map to one column of types, validity, minimality, the one-pass descent with its cost, the paper's Theorems 4.5, 4.6 and 4.7, and the contribution slice (`SliceView.lattice_minimal`)", false, true⟩,
  ⟨"src/Effect4/Laws/Step.lean", .laws, 5, "Laws/Step", "the shared step laws: what a step term reads and types at, its evaluation and its scope", false, true⟩,
  ⟨"src/Effect4/Laws/Step", .laws, 5, "Laws/Step/", "the shared laws of the step language and of the pieces the composed modules share: reading, typing, scope, the store's connectors, the encoding table's fact, lists, renaming and the wrappers' laws (decisions row 332)", false, true⟩,
  ⟨"src/Effect4/Laws/Library", .laws, 5, "Laws/Library", "the laws of the composed modules (decisions rows 255 and 332): each module's value, reading, typing and agreement laws", false, true⟩,
  ⟨"src/Effect4/Laws/Library/Latch", .laws, 5, "Laws/Library/Latch", "the Latch's step agreement and registration laws", true, true⟩,
  ⟨"src/Effect4/Laws/Step/Table.lean", .laws, 5, "Laws/Step/Table", "the encoding table of a module's relation: each model identity's handle and its hint, the table's injectivity, and the one change of a step", true, true⟩,
  ⟨"src/Effect4/Laws/Step/Reading.lean", .laws, 5, "Laws/Step/Reading", "the judgment `Reads` and the capture `Captured`; what each authoring builder, each native atom and each word of a step term reads; the reading rule of `removeById`", true, true⟩,
  ⟨"src/Effect4/Laws/Step/Checking.lean", .laws, 5, "Laws/Step/Checking", "the judgment `Types`, with `TypesEach` and `CapturedTy` (decisions row 257); what each authoring builder and each word types at; the typing rule of `removeById`; `typeAt`", true, true⟩,
  ⟨"src/Effect4/Laws/Step/Ascribe.lean", .laws, 5, "Laws/Step/Ascribe", "the two builder rules of a term at a declared type (`Authoring.ascribe`): `types_ascribe` with its converse `ascribe_untyped`, and `reads_ascribe`", true, true⟩,
  ⟨"src/Effect4/Laws/Step/Store.lean", .laws, 5, "Laws/Step/Store", "the connectors of a step term to the store: one atomic update, the typed half, and the read law of a cell", true, true⟩,
  ⟨"src/Effect4/Laws/Step/Waiting.lean", .laws, 5, "Laws/Step/Waiting", "the laws of the shared pieces of a module that waits: scope; a name that `bindWith` mints as a caller's term of a row's step; the typing at every scope, with a typed scope, a kept term (`Kept`), a program that answers a type (`Answers`), a program at any effect type (`Has`), and what each builder and each row of a cell answers; the wrapper's typing over a module's part (`Waiter.Typed`) and the protected form's rule (`protectedBy_has`)", true, true⟩,
  ⟨"src/Effect4/Laws/Library/Queue", .laws, 5, "Laws/Library/Queue", "the Queue's capacity statement, its first profile and the profile's closure; the typing of the cell and its steps, the relation to the model, what the Queue's records and passes read, and the six step statements; the laws of the first operations (`Ops.lean`): scope, the attempt laws and the typing at every scope", true, true⟩,
  ⟨"src/Effect4/Laws/Library/Semaphore", .laws, 5, "Laws/Library/Semaphore", "Semaphore's first profile with the profile's closure and two facts of a visit; the typing of the cell and its steps, the relation to the model, and the five step statements (decisions row 265); the laws of the first operations (`Ops.lean`): scope, the typing at every scope and the attempt laws", true, true⟩,
  ⟨"src/Effect4/Laws/Library/Pool", .laws, 5, "Laws/Library/Pool", "Pool's first profile with the profile's closure and the model's facts of an enrolment, a selection, a return, the close's first step and the closer's step; the typing of the cell and its steps, the relation to the model, and the six step statements (decisions rows 267 to 269 and 276); the laws of the operations (`Ops.lean`): scope, the typing at every scope and the attempt laws", true, true⟩,
  ⟨"src/Effect4/Laws/Library/Stream", .laws, 5, "Laws/Library/Stream", "the stream cursor model's whole-loop drain laws (`Model.lean`), the step agreement laws (`Steps.lean`), the step typing laws (`Typing.lean`), and the scope laws of the source and operations (`Ops.lean`), and atomic array extraction (`Array.lean`)", true, true⟩,
  ⟨"src/Effect4/Laws/Author.lean", .laws, 6, "Laws/Author", "the entry module of the laws an author reads: re-exports the semantics attribute, the authoring laws, the run API's laws and the shared step laws (decisions row 332)", false, true⟩,
  ⟨"src/Effect4/Laws/Author", .laws, 6, "Laws/Author/", "`#explain` and `#obligations`: a step's or a theorem's placement, standing and open goals, read from the environment and the semantics registry; meta code (decisions row 332)", true, true⟩,
  ⟨"src/Effect4/Laws.lean", .laws, 7, "Effect4.Laws", "the root of the proof graph", false, true⟩,
  -- the tool roots
  ⟨"tools/ProofGraph", .tools, 0, "ProofGraph", "checked theorem references, rolled-back search, published theorems, the obligation join; below Laws and Conform", false, true⟩,
  ⟨"tools/Conform", .tools, 1, "Conform", "generic conformance: source descriptions, reports and evidence, obligations, the LCNF walkers and semantics, layouts, the mirror census", false, true⟩,
  ⟨"tools/Conform/Core", .tools, 1, "Conform/Core", "reports, evidence, obligations, policy", true, true⟩,
  ⟨"tools/Conform/Lcnf", .tools, 1, "Conform/Lcnf", "the mono-LCNF walkers, validity and semantics", true, true⟩,
  ⟨"tools/Conform/Layout", .tools, 1, "Conform/Layout", "layout coherence: build, check, reflect, native", true, true⟩,
  ⟨"tools/Conform/Source", .tools, 1, "Conform/Source", "the generic source description", true, true⟩,
  ⟨"tools/Conform/Manifest", .tools, 1, "Conform/Manifest", "manifest readers and the mirror", true, true⟩,
  ⟨"tools/Conform/Cli", .tools, 5, "Conform/Cli", "the `--run` drivers over the generic core and the Effect4 adapters", false, true⟩,
  ⟨"tools/Tools", .tools, 2, "Tools", "shared descriptions, stamps, inventory and neutral tool utilities", false, true⟩,
  ⟨"tools/Drivers", .tools, 4, "Drivers", "Effect4 drivers that consume the OCaml5 projection", false, true⟩,
  ⟨"tools/TestSupport", .tools, 2, "TestSupport", "shared immutable fixtures consumed by tooling and batteries; no runtime imports", false, true⟩,
  ⟨"tools/Tools/View", .tools, 2, "Tools/View", "the view: a picture as keyed data, looks as design tokens, the frames of a program built and run with its code, the graph layout, motion as a data join, the laws of its folds", true, true⟩,
  ⟨"tools/Compiler", .tools, 3, "Compiler", "the compiler's entry point: check, emit, describe and inspect over an application or a named group, run over an application's host, the one artifact mechanics (module text, header, address, manifest, host imports), the prelude's closure from a module's own imports, the executable's module closure as data; `lake exe effect4` over the tree's groups", false, true⟩,
  ⟨"tools/Compiler/Code", .tools, 2, "Compiler/Code", "printed TypeScript: the fold of its syntax, the pinned printer and the readable layout as two algebras of it, a generated module's exact imports, address and header block; no view. Below the compiler's other modules, since the view and the tools at layer 2 import it", false, true⟩,
  ⟨"tools/Compiler/GeneratedStamp.lean", .tools, 2, "Compiler/GeneratedStamp", "the one header line every generator writes, and the layout steps at a generated file's boundary; imported by every generator, so below the compiler's other modules", false, true⟩,
  ⟨"src/OCaml5", .tools, 3, "OCaml5", "the Lean half of the OCaml estate: the `Eff` closed world and emitters, the LCNF → OCaml backend, the OCaml language model, the drivers", false, true⟩,
  ⟨"src/OCaml5/Eff", .tools, 3, "OCaml5/Eff", "the closed world, the emitters, the goldens", true, true⟩,
  ⟨"src/OCaml5/Lcnf", .tools, 3, "OCaml5/Lcnf", "the LCNF → OCaml translator, its types, externs and naming", true, true⟩,
  ⟨"src/OCaml5/Ml", .tools, 3, "OCaml5/Ml", "the OCaml syntax the backend prints through, its renderer, profile and checker", true, true⟩,
  ⟨"src/OCaml5/Tools", .tools, 3, "OCaml5/Tools", "the `--run` cuts: the engine, the `Eff` library, the wire goldens, the store goldens", true, true⟩,
  ⟨"tools/Conform/Effect4", .tools, 4, "Conform/Effect4", "the Effect4 adapters: profiles, fixtures, the LCNF and layout worlds, the native target", false, true⟩,
  ⟨"tools/Effect4Gen", .tools, 5, "Effect4Gen", "the deriving generator (`Canonical`, folds, views, rows, atoms, forms) and its projection guard; `guards/` holds the fragments appended to generated files, not modules", false, true⟩,
  ⟨"tools/BankCensusRun.lean", .tools, 5, "BankCensusRun", "the rule-bank census runner (`make bank-census`)", false, true⟩,
  ⟨"tools/conform-red", .tools, 6, "conform-red", "negative probes for Conform, deliberately red, in no root", false, true⟩,
  -- the batteries
  ⟨"Test", .tests, 0, "Test", "`Test/All.lean` is the green battery and the gate's root; the areas mirror the runtime's", false, true⟩,
  ⟨"Test/Audit", .tests, 0, "Test/Audit", "the axiom gate, the runtime coverage join, the censuses, the proof-graph and ledger controls", true, true⟩,
  ⟨"Test/Counterexamples", .tests, 0, "Test/Counterexamples", "the durable attacks, by stable ID", true, true⟩,
  ⟨"Test/contracts", .tests, 0, "Test/contracts", "the packets: what each area promises, as prose", true, true⟩,
  ⟨"Test/fixtures", .tests, 0, "Test/fixtures", "the sample trees and the trust-boundary fixture; its `.lean` files are fixtures, not modules", true, true⟩,
  ⟨"Test/Api", .tests, 0, "Test/Api", "the face's batteries", true, true⟩,
  ⟨"Test/Codegen", .tests, 0, "Test/Codegen", "printer, reader and module batteries", true, true⟩,
  ⟨"Test/Data", .tests, 0, "Test/Data", "rows, JSON and optics", true, true⟩,
  ⟨"Test/Dogfood", .tests, 0, "Test/Dogfood", "the rc.112 probe programs as acceptance tests: one battery per program pins how far it gets (decisions row 206)", true, true⟩,
  ⟨"Test/Ingest", .tests, 0, "Test/Ingest", "the taxonomy", true, true⟩,
  ⟨"Test/Machine", .tests, 0, "Test/Machine", "the machine's batteries and the runtime contracts", true, true⟩,
  ⟨"Test/Program", .tests, 0, "Test/Program", "the program batteries, the generator, the red controls", true, true⟩,
  ⟨"Test/Run", .tests, 0, "Test/Run", "the run API", true, true⟩,
  ⟨"Test/Schema", .tests, 0, "Test/Schema", "the Schema plane", true, true⟩,
  ⟨"Test/Store", .tests, 0, "Test/Store", "the store and its derived instances", true, true⟩,
  -- the OCaml estate
  ⟨"ocaml/gen", .ocaml, 0, "ocaml/gen", "the visible machine, cut from LCNF by `OCaml5.Tools.LcnfGen`", false, true⟩,
  ⟨"ocaml/engine", .ocaml, 1, "ocaml/engine", "the host engine under the generated machine: the store carriers and their property tests, the dispatcher, the log, the API functor", false, true⟩,
  ⟨"ocaml/eff", .ocaml, 0, "ocaml/eff", "`Eff` as an OCaml library: types, wire, JSON, native rows, layout, cut by `OCaml5.Tools.EffGen`", false, true⟩,
  ⟨"ocaml/goldens", .ocaml, 0, "ocaml/goldens", "the wire goldens the OCaml reader is held to", false, true⟩,
  ⟨"ocaml/tools", .ocaml, 0, "ocaml/tools", "the engine's own tools", false, true⟩,
  -- the TypeScript face
  ⟨"ts/eff", .ts, 0, "ts/eff", "the `Eff` IR as a TypeScript library: `read.ts` by hand, the nodes, JSON, profile, forms and wire generated; `ingest/` the foreign recognizers", false, true⟩,
  ⟨"tools/target", .ts, 0, "tools/target", "the tsgo oracle: assignability, rows and atoms against the exports, the profile", false, true⟩,
  -- host gates, scripts, promoted results
  ⟨"ts/prelude", .ts, 0, "ts/prelude", "the host of every printed module: the prelude, its generated atoms, and the generated host-protocol projection", false, true⟩,
  ⟨"Test/Corpus", .tests, 0, "Test/Corpus", "the truth corpus as fixtures: the manifest and the 93 printed programs that the target and reader lanes read", true, true⟩,
  ⟨"tools/tsdiag", .ts, 0, "tools/tsdiag", "the diagnostics lane: tsgo's refusals of the printed corpus against the checker's, as a report", false, true⟩,
  ⟨"scripts", .host, 0, "scripts", "the check and generate scripts the Makefile runs", false, true⟩,
  ⟨"tools/view", .host, 0, "tools/view", "the view's C host: the replay (`draw`), the window (`play`, on SDL3), the painter (`paint.h`), and the one command `v`", false, true⟩,
  ⟨"generated", .host, 0, "generated", "the promoted TSVs: the corpus index, assignability, row citations, tsdiag, the runtime census, the proof shape", false, true⟩,
  -- the authorities and the record
  ⟨"docs/core", .docs, 0, "docs/core", "the authorities: the system map, the host boundary, coherence, the census, decisions, the language cut, the API surface, the LCNF route, the machine's state", false, true⟩,
  ⟨"docs/STATE.md", .docs, 0, "STATE", "one page: what is true at HEAD, what is next, what the owner must decide", false, true⟩,
  ⟨"docs/ARCHITECTURE.md", .docs, 0, "ARCHITECTURE", "the tree and its dependency direction, in prose", false, true⟩,
  ⟨"docs/GENERATED.md", .docs, 0, "GENERATED", "every generated group: producer, inputs, consumers, check, evidence", false, true⟩,
  ⟨"docs/DESIGN-ISSUES.md", .docs, 0, "DESIGN-ISSUES", "the DI register; a ruling exists only when written here", false, true⟩,
  ⟨"AGENTS.md", .docs, 0, "AGENTS", "the operating rules and the vocabulary", false, true⟩,
  ⟨"docs/research", .docs, 0, "docs/research", "history, not authority, and not walked (two gigabytes of evidence trees); the notes that matter are force-added", false, false⟩,
  -- pinned references
  ⟨"vendor/effect-4.0.0-rc.112", .vendor, 0, "effect rc.112", "the behavioral reference every citation points into", false, false⟩,
  ⟨"vendor/termbox2-2.5.0", .vendor, 0, "termbox2", "the terminal library of the view's console, vendored whole (decisions row 336)", false, false⟩,
  ⟨"vendor/SDL3-3.4.16", .vendor, 0, "SDL3", "the view's window library, by pin: the SHA-256, the signing keys, and the fetch and build scripts", false, false⟩,
  ⟨"src/Effect4/Library/Ref", .runtime, 4, "Library/Ref", "the independent Ref model and native operations with typed step callbacks", true, true⟩,
  ⟨"src/Effect4/Laws/Library/Ref", .laws, 5, "Laws/Library/Ref", "the Ref model agreement and typed callback connectors", true, true⟩,
  ⟨"src/Effect4/Library/SynchronizedRef", .runtime, 4, "Library/SynchronizedRef", "construction, read and pure callback modification through Ref and Semaphore", true, true⟩,
  ⟨"src/Effect4/Laws/Library/SynchronizedRef", .laws, 5, "Laws/Library/SynchronizedRef", "typing of the composed operations through shared callback and captured-source laws", true, true⟩,
  ⟨"src/Effect4/Library/PubSub", .runtime, 4, "Library/PubSub", "capacity-one replay-zero natural-message broadcast bookkeeping and independent model", true, true⟩,
  ⟨"src/Effect4/Laws/Library/PubSub", .laws, 5, "Laws/Library/PubSub", "value, reading and typing connections for six bounded bookkeeping sources", true, true⟩,
  ⟨"src/Effect4/Library/Channel", .runtime, 4, "Library/Channel", "batch and completion transformations over stored upstream definitions and captured requests", true, true⟩,
  ⟨"src/Effect4/Laws/Library/Channel", .laws, 5, "Laws/Library/Channel", "scope and conditional protocol transformation laws", true, true⟩,
  ⟨"src/Effect4/Library/Pull", .runtime, 4, "Library/Pull", "batch and completion value builders and outcome handlers over the existing stream protocol", true, true⟩,
  ⟨"src/Effect4/Laws/Library/Pull", .laws, 5, "Laws/Library/Pull", "source scope, constructor typing and protocol selection under the existing denotation", true, true⟩,
  ⟨"src/Effect4/Library/PartitionedSemaphore", .runtime, 4, "Library/PartitionedSemaphore", "PartitionedSemaphore scalar bookkeeping: independent natural-count model, derived record and four typed steps; waiting and delivery remain open", true, true⟩,
  ⟨"src/Effect4/Laws/Library/PartitionedSemaphore", .laws, 5, "Laws/Library/PartitionedSemaphore", "the scalar value, reading and typing connections to the independent model", true, true⟩
]

/-- Lean files that are not modules: fixtures a gate reads as text, and the fragments the
generator appends to its outputs. They are counted as files and never as modules. -/
def notModules : List String := ["Test/fixtures", "tools/Effect4Gen/guards"]

/-- An import against the layering that a document names and accepts. `from` is a prefix of
the importing file's path; `to` a prefix of the imported module's name. -/
structure Accepted where
  fromPath : String
  toModule : String
  reason : String
deriving Repr, Inhabited

def accepted : List Accepted := [
  ⟨"tools/Drivers", "Test.Program.Gen", "the corpus generator is the input of `Tools.Corpus` (ARCHITECTURE.md, the Tools row)"⟩,
  ⟨"tools/Drivers", "Test.Counterexamples.Machine.Semantics.InterruptEscape", "the corpus and codec producers read their programs from the batteries (C1, 2026-10-20)"⟩,
  ⟨"tools/Drivers", "Test.Codegen.TermRows", "the corpus and codec producers read their programs from the batteries (C1, 2026-10-20)"⟩,
  ⟨"tools/Drivers", "Test.Program.MaskContract", "the corpus and codec producers read their programs from the batteries (C1, 2026-10-20)"⟩,
  ⟨"tools/Drivers", "Test.Program.BoundsControls", "the corpus and codec producers read their programs from the batteries (C1, 2026-10-20)"⟩,
  ⟨"tools/Drivers", "Test.Program.QueueMask", "the corpus and codec producers read their programs from the batteries (C1, 2026-10-20)"⟩,
  ⟨"tools/Drivers", "Test.Program.SemaphoreScenarios", "the corpus and codec producers read their programs from the batteries (C1, 2026-10-20)"⟩,
  ⟨"tools/Drivers", "Test.Program.PoolPublicData", "the corpus and codec producers read their programs from the batteries (C1, 2026-10-20)"⟩,
  ⟨"tools/Drivers", "Test.Program.DefinitionsControls", "the corpus and codec producers read their programs from the batteries (C1, 2026-10-20)"⟩,
  ⟨"tools/Drivers", "Test.Program.InvokeControls", "the corpus and codec producers read their programs from the batteries (C1, 2026-10-20)"⟩,
  ⟨"tools/Drivers", "Test.Program.QueueDefs", "the corpus and codec producers read their programs from the batteries (C1, 2026-10-20)"⟩,
  ⟨"tools/Drivers", "Test.Codegen.ServicesPrint", "the corpus and codec producers read their programs from the batteries (C1, 2026-10-20)"⟩,
  ⟨"tools/Drivers", "Test.Api.HostList", "the corpus and codec producers read their programs from the batteries (C1, 2026-10-20)"⟩,
  ⟨"tools/Drivers", "Test.Codegen.SchemaGenerationContract", "the corpus and codec producers read their programs from the batteries (C1, 2026-10-20)"⟩,
  ⟨"tools/Drivers", "Test.Api.PackagesContract", "the truth corpus reads the package fixtures from their one owner (the entry point's fourth slice, 2026-10-20)"⟩,
  ⟨"tools/Compiler/Groups.lean", "Test.Dogfood.Scenario.Todo", "the dogfood to-do, with its host and script, is a group of `lake exe effect4` (the entry point's second slice and the user-side pass, 2026-10-20)"⟩,
  ⟨"tools/Compiler/Groups.lean", "Test.Api.PackagesContract", "the SQLite package's programs are the group `sql` of `lake exe effect4` (the entry point's fourth slice, 2026-10-20)"⟩
]

/-- May a module in `a` import a module in `b`? Inside a Lean column, only the same height
or lower. The runtime imports only itself. The proof graph imports the runtime, itself and
`ProofGraph`. A tool root imports the runtime, the proof graph and lower tools. The
batteries import everything. Columns without import edges never reach this question. -/
def allowed (a b : Area) : Bool :=
  if a.path == b.path then true else
  match a.column, b.column with
  | .runtime, .runtime => b.layer ≤ a.layer
  | .runtime, _ => false
  | .laws, .runtime => true
  | .laws, .laws => b.layer ≤ a.layer
  | .laws, .tools => b.path == "tools/ProofGraph"
  | .laws, _ => false
  | .tools, .runtime => true
  | .tools, .laws => true
  | .tools, .tools => b.layer ≤ a.layer
  | .tools, _ => false
  | .tests, _ => true
  | _, _ => true

/-- Who may import a source file by name (decisions row 332). The class is declared data, not
Lean visibility: an internal module's types may appear in an entry module's signatures. -/
inductive Exposure
  /-- every user of the library: the entry modules -/
  | entry
  /-- a user who calls a prebuilt composed module -/
  | library
  /-- the tree's own modules and its batteries; free to change under the gates -/
  | internal
  /-- a module author, a tool, a reviewer: the proof graph -/
  | proof
  /-- the tool roots: drivers, generators, the proof-graph tooling -/
  | tool
  /-- the batteries and the acceptance programs -/
  | test
deriving BEq, Repr, Inhabited, DecidableEq

def Exposure.word : Exposure → String
  | .entry => "entry" | .library => "module library" | .internal => "internal"
  | .proof => "proof" | .tool => "tool" | .test => "test"

/-- Each path's exposure; the longest declared prefix decides. An entry module is a file: the
five of row 332 re-export what their users import. -/
def exposures : List (String × Exposure) := [
  ("src/Effect4", .internal),
  ("src/Effect4/Author.lean", .entry),
  ("src/Effect4/Run.lean", .entry),
  ("src/Effect4/Emit.lean", .entry),
  ("src/Effect4/Library.lean", .entry),
  ("src/Effect4/Laws/Author.lean", .entry),
  ("src/Effect4/Laws/Author/Explain.lean", .entry),
  ("src/Effect4/Format.lean", .entry),
  ("src/Effect4/Library/Queue", .library),
  ("src/Effect4/Library/Semaphore", .library),
  ("src/Effect4/Library/Pool", .library),
  ("src/Effect4/Library/Stream", .library),
  ("src/Effect4/Library/Latch", .library),
  ("src/Effect4/Laws", .proof),
  ("src/OCaml5", .tool),
  ("tools", .tool),
  ("Test", .test),
  ("src/Effect4/Library/Ref", .library),
  ("src/Effect4/Library/SynchronizedRef", .library),
  ("src/Effect4/Library/PubSub", .library),
  ("src/Effect4/Library/Pull", .library),
  ("src/Effect4/Library/Channel", .library),
  ("src/Effect4/Library/PartitionedSemaphore", .library)
]

/-- The exposure of a path: its longest declared prefix's, if any. -/
def exposureOf (p : String) : Option Exposure :=
  let covers (d : String) : Bool := p == d || p == d ++ ".lean" || p.startsWith (d ++ "/")
  let longest : Option (String × Exposure) :=
    (exposures.filter fun entry => covers entry.1).foldl (init := none) fun best entry =>
      match best with
      | none => some entry
      | some b => if entry.1.length > b.1.length then some entry else some b
  longest.map (·.2)

/-- The files the import gate reads as a library user's: the acceptance programs. -/
def userRoots : List String := ["Test/Dogfood"]

/-- What a user's file may import by name from the tree. The batteries' own support modules are
importable, since an acceptance program is a battery too. -/
def Exposure.userImportable : Exposure → Bool
  | .entry | .library | .test => true
  | _ => false

/-- The roots loaded for declaration counts. A module that defines `main` cannot share an
environment with another such module, so the drivers stay out and are measured from disk. -/
def roots : List String := [
  "Test", "OCaml5", "ProofGraph.Goal", "ProofGraph.Plan", "ProofGraph.Sketch", "ProofGraph.Search",
  "Tools.ProgramStructure", "Tools.WireTags", "Drivers.Styles",
  "Tools.ProfileJson", "Compiler.GeneratedStamp",
  "Conform.Core.Evidence", "Conform.Core.Obligation", "Conform.Core.Policy",
  "Conform.Core.Report", "Conform.Layout.Build", "Conform.Layout.Check", "Conform.Layout.Laws",
  "Conform.Layout.Layout", "Conform.Layout.Native", "Conform.Layout.Reflect", "Conform.Layout.Types",
  "Conform.Lcnf.Semantics",
  "Conform.Lcnf.SemanticsTarget", "Conform.Lcnf.Validity", "Conform.Manifest.Mirror",
  "Conform.Manifest.Readers", "Conform.Source.Description",
  "Conform.Effect4.LayoutWorld",
  "Conform.Effect4.NormalizationInputs", "Conform.Effect4.TargetLeanNative"
]

end Tools.Architecture
