import Lean

/-! Authored concepts and evidence pointers; facts and statuses are read from the environment.
The value below is the ten-concept registry Gemini drafted (2026-10-01), checked by the
coordinator against the tree and adopted with three repairs: the roots load the whole proof
graph, the frontier claim names the theorem its title states, and the M7 capstone is one claim
per ledger goal. A literature `work` is an author-year key of the source index
(`docs/research/2026-10-01-semantics/sources/README.md`) and a `locator` a row id of the
citations audit (`citations-audit.md`); checking keys against the index is owed. -/
namespace Tools.Semantics
open Lean

/-- The proof role a claim plays. The first ten are the owner's lemma list (status note §7b,
line 195); `adequacy`, `simulation` are Codex's (review §6); `compatibility` and
`fundamentalProperty` are the tree's own words for the slice's claims
(`Laws/Program/Typed/Seq.lean:55`, `Laws/Program/Typed/Assembly.lean:1636`). -/
inductive Role
  | inversion | canonicalForms | weakening | substitution | progress | preservation
  | monotonicity | transitivity | antisymmetry | decidability | adequacy | simulation
  | compatibility | fundamentalProperty
deriving Repr, Inhabited, BEq

/-- What the claim points at. Authored; never a status (§3 derives the status). -/
inductive Pointer
  /-- a theorem stating the claim, or a planned goal (`proof_goal`, decisions row 203); its status is
  derived from its proof: goal for a goal, modulo when it rests on goals, proved otherwise (not
  `theorem`, a keyword, which v2 had to escape) -/
  | witness (name : Name)
  /-- a theorem refuting the claim, and the register row that records it -/
  | refutedBy (registerId : String) (witness : Name)
  /-- no witness, no goal, no refutation; the reason is required -/
  | absent (reason : String)
  /-- an external statement with no local evidence -/
  | assumed (source : String) (reason : String)
deriving Repr, Inhabited

/-- A key into seat A's source index (`docs/research/2026-10-01-semantics/sources/README.md`)
with a locator read off that file; never a locator from memory (owner, 21:30). -/
structure LiteratureRef where
  work : String
  locator : String
  relation : String   -- definitionUsed | proofTechnique | adaptedResult | analogy | excludedFeature
deriving Repr, Inhabited

/-- Where a claim stands among what the project proves. The report reads the compiled proofs and
refuses a `step` that no proof uses and a `beside` that one uses (`placeClaims`,
`tools/Tools/Semantics.lean`). The author judges the rest: which claims are headlines, their
sentences, the headline that a claim stands beside, and the reasons. A claim whose pointer names
no theorem keeps the default. -/
inductive Place
  /-- a main result; `sentence` states it in plain words. It says no more than the theorem, so it
  names the premises that limit it -/
  | headline (sentence : String)
  /-- the proof of a headline, or of a claim beside one, uses the theorem -/
  | step
  /-- no such proof uses the theorem; `why` says what the claim adds to the headline -/
  | beside (headline why : String)
deriving Repr, Inhabited, BEq

structure Claim where
  id : String                     -- kebab-case, unique
  concept : String                -- a `Concept.id`
  role : Role
  place : Place := .step
  title : String                  -- words; the statement itself is printed from the environment
  pointer : Pointer
  /-- register rows whose attacked statement is this claim's, kept open beside the status -/
  contestedBy : List String := []
  literature : List LiteratureRef := []
deriving Repr, Inhabited

structure Concept where
  id : String                     -- kebab-case, unique
  title : String
  /-- modules whose untagged theorems default to this concept (`inherited`, provisional) -/
  defaultModules : List Name := []
deriving Repr, Inhabited

/-- An applicability decision (R6): what a concept's claims exclude, by a decisions row.
The row's owner (`who`) is read from the register, not written here. -/
structure Cut where
  concept : String
  decisionRow : Nat
  excluded : String
  reason : String
deriving Repr, Inhabited

/-- Why an open part of a requirement has no planned goal yet. The pass over the open parts
records one state for each part (2026-10-07). A part leaves the list when a planned goal states
it. -/
inductive PartState
  /-- Nobody has asked yet whether the part can be stated. -/
  | untriaged
  /-- Its statement is worded, as a proposed claim. It becomes a planned goal when it is written
  in Lean over definitions that exist. -/
  | proposed
  /-- It waits on a ruling: `on` names the open decisions row or design issue. -/
  | ruling (on : String)
  /-- Its statement needs a definition that the tree does not have: `on` names it. -/
  | definition (on : String)
  /-- It is ruled, and it can be stated after other work lands: `on` names that work. -/
  | work (on : String)
deriving Repr, Inhabited

namespace PartState

/-- The state's name in the report. -/
def word : PartState → String
  | .untriaged => "untriaged"
  | .proposed => "proposed"
  | .ruling _ => "ruling"
  | .definition _ => "definition"
  | .work _ => "work"

/-- What the part waits on, where its state names one. -/
def on : PartState → String
  | .ruling o | .definition o | .work o => o
  | .untriaged | .proposed => ""

end PartState

/-- A part of a requirement row that no planned goal states yet, with why. -/
structure OpenPart where
  text : String
  state : PartState := .untriaged
deriving Repr, Inhabited

/-- A part written as its text alone is not triaged yet. -/
instance : Coe String OpenPart := ⟨fun text => { text }⟩

namespace OpenPart

/-- A part whose statement is worded as a proposed claim. -/
def proposed (text : String) : OpenPart := { text, state := .proposed }
/-- A part that waits on a ruling. -/
def ruling (on text : String) : OpenPart := { text, state := .ruling on }
/-- A part whose statement needs a definition first. -/
def definition (on text : String) : OpenPart := { text, state := .definition on }
/-- A part that can be stated after other work lands. -/
def work (on text : String) : OpenPart := { text, state := .work on }

end OpenPart

/-- A requirement row of the system map (`docs/core/system-map.md` §8) with the plan nodes that
state it in Lean: planned goals or theorems. Its status is derived from theirs. -/
structure Requirement where
  id : String                     -- the row, `R1` … `R14`
  title : String
  top : List Name
  /-- the parts of the row not yet stated as goals, each with its state: what it waits on; while
  one remains, the requirement is open whatever its nodes' statuses -/
  openParts : List OpenPart := []
deriving Repr, Inhabited

/-- A word that headline sentences share, with one plain definition. A sentence that uses the word
uses it in this sense. The report refuses a term that no headline uses, and a term whose Lean name
is no constant (`termErrors`, `tools/Tools/Semantics.lean`). The author checks the definition
against the bodies of these constants. -/
structure Term where
  /-- the word or the phrase, as a sentence writes it; the sentence can write its plural or its
  possessive -/
  word : String
  definition : String
  /-- the Lean definitions that the word stands for -/
  stands : List Name
deriving Repr, Inhabited

structure Registry where
  roots : List Name               -- loaded with `importModules`; stated in the report
  concepts : List Concept
  claims : List Claim
  cuts : List Cut
  /-- the requirements with plan nodes, in the system map's order -/
  requirements : List Requirement := []
  /-- module prefixes whose planned goals join the plan as nodes -/
  planScope : List Name := []
  /-- the acceptance programs (decisions row 206): each battery's namespace, which declares the
  literal `stage` it reaches and the requirements it `waitsOn`; each module is a root -/
  acceptance : List Name := []
  /-- the stand-ins: a definition that a run does not use, with the words that say so. A claim or a
  requirement whose theorem speaks of one, also behind a definition, holds these words in its
  title (`speakingOf`, `tools/Tools/Semantics.lean`) -/
  standIns : List (Name × String) := []
  /-- the words that the headline sentences share, printed above the headlines -/
  terms : List Term := []
deriving Repr, Inhabited

def registry : Registry where
  roots := [`Effect4.Laws, `Effect4.Program.Check, `Effect4.Store.Domain.Cas, `Test.Program.TypedProgBindRed,
    `Test.Dogfood.P1HttpCache, `Test.Dogfood.P2HandlerLayers, `Test.Dogfood.P3WorkerQueue,
    `Test.Dogfood.P4RateLimiter, `Test.Dogfood.P5LedgerService,
    -- the to-do application's banked Ref cache (decisions row 378); the scenarios' claims retired
    -- with row 410
    `Test.Dogfood.Bank,
    -- the tool laws of the checked summaries: the flow's connector, which imports the summary
    -- law (claims dependency-summary-exact and view-reachability-summary-exact; seat FC)
    `Tools.View.FlowReach,
    -- The named incidence laws of the row-first graph view (row 443).
    `Tools.View.LayerGraph]
  acceptance := [`Test.Dogfood.P1HttpCache, `Test.Dogfood.P2HandlerLayers,
    `Test.Dogfood.P3WorkerQueue, `Test.Dogfood.P4RateLimiter, `Test.Dogfood.P5LedgerService]
  -- a program runs on `Program.evaluatorFor`, never on the bare primitive evaluator
  standIns := [(`Effect4.Machine.frameEvaluator, "bare evaluator")]
  -- the words that the headline sentences share; each definition is read against its constants
  terms := [
    { word := "handle"
      definition := "A value that names an object of a run: a fiber, a cell, a deferred, a \
        scope, a memo map or a host resource."
      stands := [`Effect4.Machine.Handle] },
    { word := "accepted program"
      definition := "A program that program admission accepts. It is well formed, and the \
        checker gives it a type. Its host calls and services have a lawful signature. Its answer \
        type and its error type each have a value or are the type never."
      stands := [`Effect4.Program.AdmittedProgram] },
    { word := "reached machine"
      definition := "A machine that a run of a program can hold: some list of decisions leads \
        to it from the loaded program, at any command budgets."
      stands := [`Effect4.Program.Guard.Reachable] },
    { word := "basic program"
      definition := "A program built only from pure steps, failures, sequencing, branches, \
        loops, error handlers, onExit, masks, services, store operations that do not wait and \
        host calls. It can define functions at its root and call them. Each host call is in the \
        table of host calls, and its answer type is no host resource type. It can also make a \
        scope, and it can read the clock, the context and the mask flag. It cannot add a cleanup \
        to a scope or close one. It has no fork, scoped region, layer, sleep or generator."
      stands := [`Effect4.Program.Denote.BlockRows] },
    { word := "host-driven run"
      definition := "A run in which the host only starts the program, flushes its queue and \
        answers its calls. The clock does not move and nothing interrupts the run. No budget \
        cuts it, and at its end no fiber can run."
      stands := [`Effect4.Run.Reached, `Effect4.Run.hostDriven, `Effect4.Run.funded,
        `Effect4.Run.atRest] },
    { word := "meaning"
      definition := "What the text of a program computes with no machine: an exit, the stores \
        and, under a host, the last state of the host. It starts from given stores, values of \
        its variables, services and a mask flag. A whole program starts from empty stores, with \
        no service and no mask. It can also wait at a host call. A budget limits the \
        rounds of each loop and the depth of the calls. The meaning is the result at every budget \
        past some bound, and a program that never ends has none."
      stands := [`Effect4.Program.Denote.meaning, `Effect4.Program.Denote.meaningB,
        `Effect4.Program.Denote.meaningRows, `Effect4.Program.Denote.denoteBlockB] },
    { word := "control tree"
      definition := "The tree that the text of a program stands for: its operations, handlers, \
        masks, loops, forks and calls, with the values of its terms at each environment. It has \
        a branch for each possible answer or loop value, and each path ends. The test, step and \
        result of a loop, a layer and the statements of a generator stand in it as text. So two \
        loops whose tests always agree can have different trees."
      stands := [`Effect4.Program.Control.treeOf, `Effect4.Program.Control.SameTree] },
    { word := "project's model"
      definition := "A description in Lean of what one module does, written by hand. The \
        models of Pool, Queue, Semaphore and Ref describe modules of Effect, and they can differ \
        from its source in stated points. The model of the Ref cache describes no module of \
        Effect. No theorem compares a model with the source of Effect."
      stands := [`Effect4.Pool.Model.State, `Effect4.Queue.Model.State,
        `Effect4.Semaphore.Model.State, `Effect4.Ref.Model.Result, `Effect4.Ref.Cache.Model.read] },
    { word := "well-formed stored value"
      definition := "A stored value in which the content of each part is shorter than 2^64 \
        bytes, and no whole number is stored as a floating-point number. Negative zero is the \
        one exception."
      stands := [`Effect4.Store.Val.WF] }]
  concepts := [
    { id := "store-typing"
      title := "Store Typing: World-indexed semantic value membership (Fits) and store typings"
      defaultModules := [
        `Effect4.Laws.Program.Typed.Membership,
        `Effect4.Laws.Program.Typed.World,
        `Effect4.Laws.Program.Typed.Validity,
        `Effect4.Laws.Library.Queue.Typing,
        -- the typing judgment of a builder's term and the term checker's rules in their
        -- introduction form: each consumer is a node of R4 (seat QTYPES, decisions row 257).
        -- The judgment's file names no module since seat MOVE
        `Effect4.Laws.Step.Checking,
        -- a term at a declared type (`ascribe`): its typing laws' two steps (seat WORKQ)
        `Effect4.Laws.Step.Ascribe,
        `Effect4.Laws.Step.Waiting,
        `Effect4.Laws.Library.Pool.Typing,
        `Effect4.Laws.Library.Pool.Profile,
        `Effect4.Laws.Program.Typing.TermIntro,
        -- Semaphore's typing statements, and its model's profile: the closure is this
        -- concept's node, and the two facts of a visit carry their own tag (seat SEM's
        -- receipt, item 10, row 3, option (b); decisions row 265)
        `Effect4.Laws.Library.Semaphore.Typing,
        `Effect4.Laws.Library.Semaphore.Profile
      ] },
    { id := "residual-program-typing"
      title := "Residual Program Typing: TypedProg, the protocol-indexed judgment on residual programs"
      defaultModules := [
        `Effect4.Laws.Program.Typed.Residual,
        `Effect4.Laws.Program.Typed.Seq,
        `Effect4.Laws.Program.Typed.Assembly
      ] },
    { id := "scope-lifetime-finalization"
      title := "Scope Lifetime & Finalization: Lifetimes, finalizer registration, and LIFO unwinding"
      defaultModules := [
        `Effect4.Laws.Machine.ScopeMachine,
        `Effect4.Laws.Machine.ScopeRestoration,
        `Effect4.Laws.Machine.MaskDiscipline,
        -- the lift of the saved mask's chain to runs: the machine's invariant, its instance
        -- at the compiled program's interpreter, and each entry that returns a machine
        `Effect4.Laws.Machine.MaskRuns,
        `Effect4.Laws.Program.MaskRuns,
        `Effect4.Laws.Api.MaskRuns,
        -- the bracket of a region: its general form over two machines that hold the chain's
        -- invariant, and its pointer at the cuts of a compiled command loop (seat BRACKET)
        `Effect4.Laws.Machine.MaskBracket,
        `Effect4.Laws.Program.MaskBracket
      ] },
    { id := "reactive-scheduling"
      title := "Reactive Scheduling: Multi-fiber execution, decision steps, and configuration invariants"
      defaultModules := [
        `Effect4.Laws.Library.Queue.Invariant,
        `Effect4.Laws.Machine.Scheduling,
        `Effect4.Laws.Machine.Lift,
        `Effect4.Laws.Program.Typed.Scheduler,
        `Effect4.Laws.Library.Queue.Capacity,
        `Effect4.Laws.Library.Queue.Profile
      ] },
    { id := "exact-codecs"
      title := "Exact Codecs: Invertible embeddings for JSON and Schema representations"
      defaultModules := [
        `Effect4.Laws.Schema.Codec,
        `Effect4.Laws.Codegen.ReadPrint,
        `Effect4.Laws.Codegen.Read
      ] },
    { id := "subtyping-algebra"
      title := "Subtyping Algebra: Preorder laws, normalization, and join-semilattice on CTy"
      defaultModules := [
        `Effect4.Laws.Program.TypeAlgebra
      ] },
    { id := "initial-algebras-folds"
      title := "Initial Algebras & Folds: Free syntax objects, catamorphisms, and fold uniqueness"
      defaultModules := [
        `Effect4.Laws.Program.Folds.Ty,
        `Effect4.Laws.Machine.Folds.Val,
        `Effect4.Laws.Machine.Folds.Stores,
        `Effect4.Laws.Program.ReferenceExpansion
      ] },
    { id := "context-requirements"
      title := "Context Requirements: Graded coeffects, requirement rows, and layer discharge"
      defaultModules := [
        `Effect4.Laws.Effects.Protocol
      ] },
    { id := "host-session-protocol"
      title := "Host Session Protocol: Session automaton, external reply ingestion, and boundary capabilities"
      defaultModules := [
        `Effect4.Laws.Program.Handler,
        `Effect4.Laws.Api.HostSession,
        `Effect4.Laws.Api.Built,
        `Effect4.Laws.Tool.Serve,
        `Effect4.Laws.Tool.Wire,
        `Effect4.Laws.Api.Frontier,
        `Effect4.Laws.Api.Guard,
        `Effect4.Laws.Program.RowProtocol
      ] },
    { id := "translation-simulation"
      title := "Translation & Simulation: Semantic preservation, replay relations, and capstone M7"
      defaultModules := [
        `Effect4.Laws.Program.Agreement.Machine,
        `Effect4.Laws.Store.Recovery,
        `Effect4.Laws.Program.Agreement.Segment,
        `Effect4.Laws.Program.HostRuns,
        `Effect4.Laws.Api.HostDrive,
        `Effect4.Laws.Program.Agreement.Loop,
        `Effect4.Laws.Program.LoopAgreement,
        `Effect4.Laws.Program.RuntimeR,
        `Effect4.Laws.Machine.Book,
        -- the shared homes of the composed modules (seat MOVE): the encoding table, the
        -- reading rules of a builder, and the connectors to the store. `step_keeps_cell`
        -- keeps its own tag, `store-typing`
        `Effect4.Laws.Step.Table,
        `Effect4.Laws.Step.Reading,
        `Effect4.Laws.Step.Store,
        `Effect4.Laws.Library.Queue.Relation,
        `Effect4.Laws.Library.Queue.Reading,
        `Effect4.Laws.Library.Queue.Steps,
        `Effect4.Laws.Library.Queue.Ops,
        `Effect4.Laws.Library.Pool.Relation,
        `Effect4.Laws.Library.Pool.Reading,
        `Effect4.Laws.Library.Pool.Steps,
        `Effect4.Laws.Library.Pool.Ops,
        `Effect4.Laws.Library.Semaphore.Relation,
        `Effect4.Laws.Library.Semaphore.Reading,
        `Effect4.Laws.Library.Semaphore.Steps,
        `Effect4.Laws.Library.Semaphore.Ops,
        `Effect4.Laws.Program.ParamRows,
        `Effect4.Laws.Library.Ref.Cache
      ] }
  ]
  claims := [
    -- 1. store-typing
    { id := "fits-mono", concept := "store-typing", role := .monotonicity
      title := "Membership is monotone under host world order"
      pointer := .witness `Effect4.Program.Typed.fits_mono
      literature := [
        { work := "TAPL", locator := "§13.5, pp. 165–169", relation := "proofTechnique" },
        { work := "Ahmed2004", locator := "audit P1", relation := "adaptedResult" }
      ] },
    { id := "fits-subn", concept := "store-typing", role := .preservation
      place := .headline "A value of a type is a value of each of its supertypes, in every state."
      title := "Membership is closed under the checker's subtyping order"
      pointer := .witness `Effect4.Program.Typed.fits_subN
      literature := [
        { work := "TAPL", locator := "§15.1, p. 181", relation := "definitionUsed" }
      ] },
    { id := "fits-normalize", concept := "store-typing", role := .compatibility
      title := "Membership is invariant under type normalization"
      pointer := .witness `Effect4.Program.Typed.fits_normalize
      literature := [
        { work := "Castagna2024", locator := "audit P6", relation := "adaptedResult" }
      ] },
    { id := "fits-scope-inv", concept := "store-typing", role := .inversion
      title := "A member of Ty.scope is a present scope's handle"
      pointer := .witness `Effect4.Program.Typed.fits_scope_inv
      literature := [
        { work := "ATTAPL", locator := "ch. 3, pp. 87–136", relation := "analogy" }
      ] },
    { id := "term-maps-mono", concept := "store-typing", role := .monotonicity
      title := "A binder term's map between member types is monotone under host world order"
      pointer := .witness `Effect4.Program.Typed.TermMaps.mono
      literature := [
        { work := "Ahmed2004", locator := "audit P1", relation := "adaptedResult" }
      ] },
    { id := "term-typed-maps", concept := "store-typing", role := .fundamentalProperty
      title := "Under native atoms, at a world that holds the signature's declarations, a binder term the term typer admits at the environment and the cell's type maps that type into the term's type at every later world, over an environment that fits (the state plan's T3b)"
      pointer := .witness `Effect4.Program.Typed.termMaps_of_typed
      literature := [
        { work := "Ahmed2004", locator := "audit P1", relation := "adaptedResult" }
      ] },
    { id := "fold-typed-atomic-update", concept := "store-typing", role := .compatibility
      place := .beside "m7-admitted"
        "It gathers the laws of the list fold and of an atomic update for a reader. The proof \
        uses its parts."
      title := "The list fold's scope, evaluation, failure, weakening and typing rules; under native atoms and the world's declarations, a checked fold answers a member of its type; a scoped term with declared classes and no stated accumulator type reads back; a checked Ref.modify term is one store step answering B and storing A (decisions row 228)"
      pointer := .witness `Effect4.Program.Typed.fold_typed_atomic_update
      literature := [
        { work := "Ahmed2004", locator := "audit P1", relation := "adaptedResult" }
      ] },
    { id := "handle-identity-laws", concept := "store-typing", role := .canonicalForms
      place := .beside "handles-minted"
        "It adds when two handles are the same one. The headline says only that each exists."
      title := "The identity of a Ref or Deferred handle in a term: sameHandle is total on two Refs or two Deferreds at any payload types, reflexive, symmetric and decides key equality; a fresh cell differs from every handle of a value fitting the earlier world; a later world keeps list membership; a term's handles are its environment's (decisions row 229)"
      pointer := .witness `Effect4.Program.Typed.handle_identity_laws
      literature := [
        { work := "Ahmed2004", locator := "audit P1", relation := "analogy" }
      ] },
    { id := "saved-mask-image-membership", concept := "store-typing", role := .canonicalForms
      place := .beside "saved-mask-restoration"
        "It gives the type of the saved setting, which has exactly two values."
      title := "The mask's saved state: membership at Ty.maskRestore is exactly the two saved images, in Fits and in the shape check; the image is no Boolean, a Boolean is no image, and no subtyping relates the two types; the target is reserved against an external allocation, a host answer column and a service carrier; an image holds no handle, so every world, every store and every environment keep its membership (decisions row 244; no reply admission)"
      pointer := .witness `Effect4.Program.Typed.saved_mask_image_membership },
    { id := "modeled-membership", concept := "store-typing", role := .compatibility
      title := "On the checked domain, every carrier value's encoding inhabits its type at every allocation table, and each Modeled instance inherits this through its equivalence; nothing for identity types, optional fields or refused constructors, and no codec admission"
      pointer := .witness `Effect4.Schema.Model.member },
    { id := "step-language-typed", concept := "store-typing", role := .compatibility
      title := "A stored step translates to its indexed type from native atom typing, typed caller inputs and Step.Facts; records retain formation and normality, and empty-value subtyping follows from the shared construction law; a fold additionally requires the caller type list to match the source scope length; Step.normal derives Facts for a closed step; no run, optional field, allocation or host behavior follows (decisions row 330)"
      pointer := .witness `Effect4.Modules.Step.typed },
    { id := "recursive-types-decided", concept := "store-typing", role := .decidability
      place := .headline "The check of a value's shape against a type, recursive types \
        included, accepts exactly the values that the rules of shape admit. The rules do not ask \
        whether a fiber, a cell, a deferred or a scope exists, or what it holds. They do ask \
        that a host resource is allocated under the name in the type."
      title := "Membership under a declaration table is the one membership judgment, MemberAt, at the reading that asks nothing of a handle (MemberIn): a union holds its sides' members, a declared reference its body's, and a head its step's when every question holds (Val.obligations); the checker Val.hasTyIn, well founded on the value's size and then on the declared names not yet unfolded, with no fuel, decides it on every table, guarded or not, so it computes the least fixed point; nothing of Fits, a world, a parameter or a target (decisions rows 124, 158 and 400)"
      pointer := .witness `Effect4.Program.hasTyIn_iff
      literature := [
        { work := "TAPL", locator := "§21.1–§21.2, pp. 282–284 (audit T110)", relation := "definitionUsed" }
      ] },
    { id := "recursive-types-unfold", concept := "store-typing", role := .inversion
      place := .beside "recursive-types-decided"
        "It adds the unfolding of one declared name, for a reader of the rules."
      title := "Iso-recursive unfolding: a reference to a declared name, app n args at any arguments, has exactly its body's members; a declared name is read by its body; an undeclared reference has no member; handle n is a host handle and no reference (decisions rows 158, 400 and 406)"
      pointer := .witness `Effect4.Program.memberIn_unfold_iff
      literature := [
        { work := "TAPL", locator := "§20.2, p. 275 (audit T110)", relation := "adaptedResult" }
      ] },
    { id := "recursive-types-conservative", concept := "store-typing", role := .compatibility
      place := .beside "recursive-types-decided"
        "It says that an empty table changes no earlier answer."
      title := "On the empty table the checker is Val.hasTy from any set of unfolded names, MemberIn is Val.hasTy's answer, and inhabitance is inhabited, so every statement over them reads the empty table unchanged; nothing of Fits, which reads the world's table (decisions row 400)"
      pointer := .witness `Effect4.Program.tyDecls_conservative },
    { id := "recursive-types-sub", concept := "store-typing", role := .preservation
      place := .beside "recursive-types-decided"
        "It adds that the order of types keeps the members under every table."
      title := "The order stays nominal and sound: Ty.sub, unchanged, keeps the members of every table; MemberIn is the admission fold Val.hasTy.alg with each declared name read from the checker (memberIn_iff_cata), so the fold condition AdmitsSub applies; a declared reference is below itself by name, and no rule compares two bodies; Ty.subN under a table follows with recursive-types-normalize (decisions rows 124 and 158)"
      pointer := .witness `Effect4.Program.memberIn_sub
      literature := [
        { work := "TAPL", locator := "§19.3, p. 251 (audit T107)", relation := "definitionUsed" },
        { work := "TAPL", locator := "§21.11, p. 311 (audit T55)", relation := "excludedFeature" }
      ] },
    { id := "recursive-types-inhabited", concept := "store-typing", role := .decidability
      place := .beside "recursive-types-decided"
        "It gives inhabitance under a table. The headline of inhabitance has no table."
      title := "Inhabitance under a table, the least fixed point by saturation (TyDecls.saturate), a name read at its declaration as the checker reads it, agrees with membership: a type with a member is inhabited (inhabited_of_memberIn), and an inhabited type has a member built at an extension of any allocation table, round by round (exists_memberIn_fresh); a guarded table can still have an empty name (Stream) (decisions rows 124 and 127)"
      pointer := .witness `Effect4.Program.inhabited_iff_memberIn },
    { id := "recursive-types-normalize", concept := "store-typing", role := .compatibility
      place := .beside "recursive-types-decided"
        "It adds that a normal form has the same members under a table."
      title := "Membership under a declaration table is unchanged by type normalization, which keeps a reference as a reference: a value is a member of the normal form exactly when it is a member of the type"
      pointer := .witness `Effect4.Program.memberIn_normalize },
    { id := "guarded-fixed-point-unique", concept := "store-typing", role := .compatibility
      place := .beside "recursive-types-decided"
        "It says that the guarded reading is the only one. The check does not need that."
      title := "On a guarded table, one whose declared names all have a rank in the head references' topological order (TyDecls.rankedNames, by saturation), every fixed point of the admission fold admits exactly the members of each body, so the least fixed point is the greatest: two fixed points agree by recursion on the value's size and, at one value, by the rounds of the ranking (fixedPoint_agree_at); membership is a fixed point of every table (checkerOracle_fixedPoint); on an unguarded table it fails (A = A has the constant oracle true as a fixed point and no member, Test/Program/TyDecls.lean)"
      pointer := .witness `Effect4.Program.guarded_fixedPoint_unique
      literature := [
        { work := "TAPL", locator := "§21.8, p. 299 (audit T55)", relation := "adaptedResult" }
      ] },
    { id := "tydecls-expansion", concept := "store-typing", role := .compatibility
      title := "On a guarded table with expansions that solve it (TyDecls.Expands) and declare only its names, membership at every type is Val.hasTy at the type's expansion (Ty.expand); fixedPoint_agree shows the table's fixed point is unique; nothing of a recursive table (decisions rows 401 and 402)"
      pointer := .witness `Effect4.Program.memberIn_iff_expand },
    { id := "modeled-name", concept := "store-typing", role := .compatibility
      place := .beside "decode-iff"
        "It gives the members of a type that is used by its declared name."
      title := "A derived Modeled type's reference has exactly its code's members under every guarded, expandable table that holds the type's declarations (Modeled.memberIn_ref), so its codec writes members of its name (Modeled.memberIn_image); decisions row 402"
      pointer := .witness `Effect4.Schema.Modeled.memberIn_ref },
    { id := "store-safety", concept := "store-typing", role := .progress
      title := "Store safety by inductive configuration typing: for a checked program with an empty requirement row, the reference replay of an admitted tape ends in a typed machine state, whose stores are typed (reachable_typed, storeTyped_of_typedState); no operational progress"
      pointer := .absent "Machine safety is established by inductive configuration typing rather than operational progress (decisions row 139)"
      literature := [
        { work := "TAPL", locator := "§13.5, pp. 165–169", relation := "excludedFeature" }
      ] },
    { id := "semaphore-profile-closed", concept := "store-typing", role := .preservation
      place := .beside "semaphore-steps-agree"
        "It says that each step keeps the states of the first profile. It is about the model \
        alone."
      title := "Each transition of Semaphore's abstract model keeps the first profile, with no premise on its request (the model's half of semaphore-accounting-preserved; nothing about a program, and no progress of a waiter; decisions rows 259 to 261 and 265)"
      pointer := .witness `Effect4.Semaphore.Model.profile_closed },
    { id := "waiting-wrapper-typed", concept := "store-typing", role := .compatibility
      title := "The waiting wrapper at a caller's restore answers its result type at every typed scope, when the result type is in normal form, the module's part is typed and the restore keeps what its argument answers; the wrapper with no loop answers its hint's type, when the part is typed at it (waitAnswer_answers) (decisions row 275, point 3; no run)"
      pointer := .witness `Effect4.Modules.waitRetryAt_answers },
    { id := "protected-form-typed", concept := "store-typing", role := .compatibility
      title := "The protected form keeps its body's effect type: one mask over an acquisition that answers a type, a body of any effect type at the restore site, and a release that answers a type under the exit's binder; the form has the body's answer, its failure type in normal form and its requirement (decisions row 276, point 1; its users are Semaphore's two protected forms; typing only: no run, no law of the mask and no release at an exit)"
      pointer := .witness `Effect4.Modules.protectedBy_has },
    { id := "pool-use-typed", concept := "store-typing", role := .compatibility
      place := .headline "Using a pooled resource has the type of the body that uses it, with the \
        error type in normal form. The resource type must be in normal form, and the pool's \
        records must be well formed at it."
      title := "Pool's use keeps its body's effect type at every typed scope: for a kept handle at the reference type of Pool's cell and a body of one effect type at every kept resource, the form has the body's answer, its failure type in normal form and its requirement; the lease and the return add no failure and no requirement, and the refusal at a closed pool adds none, since an interruption has no failure type (the protected form's second user; decisions rows 267, 276 and 279; a resource type in normal form whose item record and cell record are formed; typing only: no run, no law of the mask and no return at an exit)"
      pointer := .witness `Effect4.Pool.use_types },
    { id := "pool-make-typed", concept := "store-typing", role := .compatibility
      place := .beside "pool-use-typed"
        "It gives the type of making a pool. The headline takes a pool that is made."
      title := "Pool's make answers the pool's handle at every typed scope, for an acquisition of one effect type whose answer is the resource's type: its failure type is the acquisition's in normal form, so a failed acquisition fails make, and its requirement is the acquisition's with the scope's key, so a pool is made inside a scope (decisions rows 267 and 268; a positive size, and a resource type in normal form whose item record and cell record are formed; typing only: no run and no finalizer's run; an acquisition whose answer type is another type is outside the statement)"
      pointer := .witness `Effect4.Pool.make_types },
    { id := "pool-close-typed", concept := "store-typing", role := .compatibility
      title := "Pool's close answers the unit at every typed scope, with no failure and no requirement, for a kept handle at the reference type of Pool's cell: the close's first step, the posted wake at the counted waiters, and the closer's loop over the closer's step; so it is a release that cannot fail, and make registers it (decisions rows 268 and 276, point 2; a resource type in normal form whose item record and cell record are formed; typing only: no wait along a run, no end of the loop and no finalizer's run)"
      pointer := .witness `Effect4.Pool.close_answers },
    { id := "pool-profile-closed", concept := "store-typing", role := .preservation
      place := .beside "pool-steps-agree"
        "It says that each step keeps the states of the first profile. It is about the model \
        alone."
      title := "Each transition of Pool's abstract model keeps the first profile, with no premise on its request (the model's half of pool-profile-preserved; nothing about a program, and no progress of a waiter; decisions rows 267 to 269)"
      pointer := .witness `Effect4.Pool.Model.profile_closed },
    { id := "pool-lease-enrols", concept := "store-typing", role := .inversion
      place := .beside "pool-steps-agree"
        "It says when a lease must wait. It is about the model alone."
      title := "One lease of Pool's model enrols its request exactly when the pool is open and a lease holds every item (on the profile's states; a helper of the public waiting wrapper; no fairness and no liveness)"
      pointer := .witness `Effect4.Pool.Model.lease_enrols_iff },
    { id := "stream-source-declarations", concept := "store-typing", role := .compatibility
      place := .beside "stream-array-step-agreement"
        "It derives the protocol of a stream source from its declarations."
      title := "An accepted definition-backed Stream source derives its normalized batch/completion protocol, open and close state requests, and unit close answer from the supplied operation declarations; each invocation uses the corresponding declaration name; no body admission, nonempty batch, execution, finalization or host behavior follows"
      pointer := .witness `Effect4.Stream.Source.fromDefinitions_declarations },
    { id := "answer-flow-history", concept := "store-typing", role := .preservation
      place := .beside "finalizer-registration-once"
        "It carries a predicate of frames through a run. Its removal waits for the owner."
      title := "A per-fiber frame predicate that each command keeps, given its local facts at each arm, holds through every admitted history of a program of the direct lexical fragment (PlaceFunding.NativeFlow.history), and a place ledger whose debit reads it stays funded (LocalOn.history_funded); nothing of a crew's answer-class model, its local facts, progress or a host observation"
      pointer := .witness `Effect4.Program.PlaceFunding.NativeFlow.history },
    { id := "handles-minted", concept := "store-typing", role := .preservation
      place := .headline "Take a run, with any table of host calls, whose answers name only \
        handles that exist when they arrive. Then every handle in the machine's values, code and \
        stores names an object that exists. Some bookkeeping is not counted, such as the source \
        of an interruption and the fibers that wait on a deferred."
      title := "Every handle that a replayed machine holds names an object the machine allocated, for every raw program, row table, pair of budgets and tape, when the loaded machine's handles are allocated and each host answer names handles of the machine that it meets; a cause's interruptor is outside (E4-HANDLE-CE-002), and nothing of typing"
      pointer := .witness `Effect4.Program.handles_minted },
    { id := "memo-ids-distinct", concept := "store-typing", role := .preservation
      place := .beside "provide-discharges"
        "It says that a run gives each memo map its own name, which the typing of layers does not \
        see."
      title := "Every reachable native machine has distinct memo map ids, each below the next fresh name, for every raw decision and fuel; nothing of an entry's owner or its sharing"
      pointer := .witness `Effect4.Program.Guard.reachable_memoIdsOk },
    -- 2. residual-program-typing
    { id := "instantiated-formation", concept := "residual-program-typing", role := .compatibility
      place := .beside "program-refusal-located"
        "It says what a successful use of a row has checked. The headline says only when a refusal \
        exists."
      title := "Successful row template use checks instantiated map keys and deferred error columns"
      pointer := .witness `Effect4.Program.rowTy_instantiated_formed },
    { id := "program-refusal-located", concept := "residual-program-typing", role := .decidability
      place := .headline "The checker refuses a program, at a named place and for a named reason, \
        exactly when it gives the program no type."
      title := "A program's located refusal is none exactly when the checker types the program; the refusal names an address and a reason in the typing's alphabet; nothing of how to repair the place"
      pointer := .witness `Effect4.Program.programRefusal_none_iff },
    { id := "seq-typed", concept := "residual-program-typing", role := .compatibility
      title := "Sequencing is typed under denoteR: a typed program guarded on success, followed by a continuation typed at every fitting answer in every later world and with the same error type, is typed"
      pointer := .witness `Effect4.Program.Typed.seq_typed
      literature := [
        { work := "ATTAPL", locator := "ch. 3, pp. 87–136", relation := "adaptedResult" }
      ] },
    { id := "close-typed", concept := "residual-program-typing", role := .preservation
      title := "Closing a typed program with unguard preserves typing"
      pointer := .witness `Effect4.Program.Typed.close_typed
      literature := [
        { work := "deVilhenaPottier2021", locator := "audit P8", relation := "proofTechnique" }
      ] },
    { id := "sound-at-app-signature", concept := "residual-program-typing", role := .compatibility
      place := .beside "m7-admitted"
        "It is type safety of the meaning on the straight fragment and on the fragment with \
        loops, at any application's signature."
      title := "At an application's signature (any table, service declarations at fresh codes), a typed straight program's run with enough fuel finishes with a typed exit (run_typed_app); meaning_typed_app states the meaning form, and meaningB_typed_app the form for a typed looped program that answers an exit (R1)"
      pointer := .witness `Effect4.Program.Denote.run_typed_app },
    { id := "straight-meaning-typed", concept := "residual-program-typing", role := .fundamentalProperty
      title := "Typed straight programs return ExitHasTy from the empty environment and stores"
      pointer := .witness `Effect4.Program.Denote.meaning_typed },
    { id := "denote-typed", concept := "residual-program-typing", role := .fundamentalProperty
      title := "At a well-formed source (SourceWF) and tied world, a checked point's denotation is AmbientProg at its certificate, at every row holding its requirement row, given a typed parameter stack (M5)"
      pointer := .witness `Effect4.Program.Typed.denotesTyped
      contestedBy := ["E4-TYPED-CE-020", "E4-TYPED-CE-021", "E4-TYPED-CE-022", "E4-TYPED-CE-023",
        "E4-TYPED-CE-031"]
      literature := [
        { work := "XiaEtAl2020", locator := "audit P37", relation := "definitionUsed" }
      ] },
    { id := "invocation-arm", concept := "residual-program-typing", role := .fundamentalProperty
      title := "M5's invocation arm: given typed block bodies, a tied world, row coverage and typed children at one unit less fuel, a checked invocation denotes AmbientProg at the declared row, the body's type widened to the declaration (decisions row 328, G3)"
      pointer := .witness `Effect4.Program.Typed.call_arm },
    { id := "rebuild-admission", concept := "residual-program-typing", role := .compatibility
      place := .beside "program-refusal-located"
        "It says that a rebuilt program is checked again, with the host table that it had."
      title := "Successful rebuilding checks the exact candidate under the retained host table and row names (Built.rebuild)"
      pointer := .witness `Effect4.Program.Authoring.rebuild_spec },
    { id := "denote-typed-layer-free", concept := "residual-program-typing",
      role := .fundamentalProperty
      title := "On the layer-free fragment, every source's denotation is typed: M5 for every arm but provideLayer's, assembled by induction on fuel"
      pointer := .witness `Effect4.Program.Typed.denotesTyped_of_layerFree
      literature := [
        { work := "XiaEtAl2020", locator := "audit P37", relation := "definitionUsed" }
      ] },
    { id := "load-typed-layer-free", concept := "residual-program-typing", role := .preservation
      place := .beside "m7-admitted"
        "It is the case with no layer. The proof of the headline covers layers and does not pass \
        through it."
      title := "On the layer-free fragment, a lawful, checked source with an empty requirement row loads into J at every fuel and compile budget"
      pointer := .witness `Effect4.Program.Typed.loadsTyped_of_layerFree },
    { id := "provide-layer-arm", concept := "residual-program-typing", role := .compatibility
      title := "The layer family's arm: at a tied world, given well-formed layer references, typed module layers and typed children, a typed provideLayer point denotes AmbientProg at its type, given row coverage and a typed parameter stack; layerBuild_typed types each built context at the layer's checked error type (decisions rows 176 (b), 185-187)"
      pointer := .witness `Effect4.Program.Typed.provideLayerArm
      contestedBy := ["E4-TYPED-CE-023", "E4-TYPED-CE-031"] },
    { id := "load-typed", concept := "residual-program-typing", role := .preservation
      title := "A lawful, checked, closed source with an empty requirement row loads into J (M5)"
      pointer := .witness `Effect4.Program.Typed.loadsTyped },
    { id := "load-typed-checked", concept := "residual-program-typing", role := .preservation
      title := "Every checked program source with an empty requirement row loads into a typed machine in J; the source carries its lawful signature"
      pointer := .witness `Effect4.Program.Typed.load_typed },
    { id := "bind-closed", concept := "residual-program-typing", role := .compatibility
      title := "TypedProg is closed under bind"
      pointer := .refutedBy "E4-TYPED-CE-030" `Test.Program.TypedProgBindRed.typedProg_not_bind_closed
      literature := [
        { work := "deVilhenaPottier2021", locator := "audit P8", relation := "excludedFeature" }
      ] },
    { id := "guard-bind-typed", concept := "residual-program-typing", role := .compatibility
      title := "The guard compatibility lemma: a guarded program bound into its arms is typed (the general form of seq_typed, row 148)"
      pointer := .witness `Effect4.Program.Typed.guardBind_typed },
    { id := "on-failure-typed", concept := "residual-program-typing", role := .compatibility
      title := "The onFailure shape (catchCause, catchIf, orDie, finalizer cleanup) is typed: a typed program guarded on failure, with its answer below the target's, then a continuation typed at each failing exit in every later world, is typed at the target"
      pointer := .witness `Effect4.Program.Typed.catchGuard_typed },
    { id := "all-guard-typed", concept := "residual-program-typing", role := .compatibility
      title := "The all and onExit guard shapes (exit, matchCause, a finalizer's boundary) are typed"
      pointer := .witness `Effect4.Program.Typed.allGuard_typed },
    { id := "on-exit-typed", concept := "residual-program-typing", role := .compatibility
      place := .beside "m7-admitted"
        "It types the shape that onExit builds. It speaks of the typing judgment alone."
      title := "The onExit shape onExitR builds: the body and the finalizer at their types"
      pointer := .witness `Effect4.Program.Typed.onExit_typed },
    { id := "scoped-body-substitution-boundary", concept := "residual-program-typing", role := .compatibility
      place := .beside "saved-mask-restoration" "It types a restore site and its body."
      title := "A restore node binds nothing; both saved choices run its checked child 0 in its environment; a typed point's body point keeps its type; at a tied world its saved term evaluates to an image; under SourceWF, row coverage and a typed stack it denotes AmbientProg; saved data holds no handle; builder uses bind (rows 245, 246; no target agreement)"
      pointer := .witness `Effect4.Program.Typed.scoped_body_substitution_boundary },
    { id := "admitted-source-lawful", concept := "residual-program-typing", role := .compatibility
      title := "An admitted program's signature, its row table and its service declarations, is lawful: program admission runs admitSig (the bridge from admission to the typed state)"
      pointer := .witness `Effect4.Program.Typed.lawfulSig_of_admitted
      contestedBy := ["E4-TYPED-CE-041"] },
    -- 3. scope-lifetime-finalization
    { id := "finalizer-starts-bounded", concept := "scope-lifetime-finalization", role := .preservation
      place := .beside "finalizer-registration-once"
        "It counts by the place in the program's text. The headline counts by the registration."
      title := "On every reachable native machine, for any program, table and budget, a source's onExit finalizer starts no more often than its finalizer frame is pushed; no progress, source uniqueness or cleanup-log claim"
      pointer := .witness `Effect4.Program.FinalizerRun.starts_le_pushes },
    { id := "finalizer-registration-once", concept := "scope-lifetime-finalization", role := .preservation
      place := .headline "On each fiber, each start of an onExit finalizer uses up one earlier \
        registration of that finalizer, and no registration starts twice. This speaks of starts \
        and not of completion, and it leaves out the finalizers that a scope holds."
      title := "On every reachable native machine, for any program, table and budget, each fiber's part of the trace has a reading, a fold in which a start spends the onExit frame that the fiber's last pop removed: every start spends one earlier registration of its fiber and finalizer, no registration starts twice, and none starts while its frame waits on the stack; a registration is the place of its push in the trace; no completion of a finalizer, no progress, and nothing about a finalizer that a scope holds"
      pointer := .witness `Effect4.Program.Registration.reading_accounts },
    { id := "finalizer-exit-settles", concept := "scope-lifetime-finalization", role := .preservation
      place := .headline "When a fiber has exited, each finalizer that onExit registered on it \
        has started exactly once. Two kinds are excepted and start at most once: a finalizer that \
        an interrupt may skip, and a scoped region's own cleanup."
      title := "On every reachable native machine, a fiber that has exited has started exactly once each onExit registration, except a scoped region's own frame, also where its scope holds finalizers, and a frame whose finalizer an interrupt may skip (its flag is true); both exceptions start at most once; no completion and no progress"
      pointer := .witness `Effect4.Program.Registration.exited_starts_all },
    { id := "scope-registration-once", concept := "scope-lifetime-finalization", role := .preservation
      place := .beside "finalizer-registration-once"
        "It says that a finalizer leaves its scope at most once. No theorem counts the starts of \
        a close."
      title := "A finalizer's key leaves its scope at most once: when a reachable native machine holds the key in its scope and a later machine has lost it, no still later machine holds it there, at every program, table, budget and history; a close takes the scope's registrations last first and leaves none (close_takes); it says nothing of the close walk, which carries no keys: not that it starts each finalizer, nor that it starts one once"
      pointer := .witness `Effect4.Program.ScopeKeys.leaves_for_good },
    { id := "ledger-run", concept := "scope-lifetime-finalization", role := .preservation
      place := .beside "finalizer-registration-once"
        "It is the general law of a count along a run. The headline has its own proof, and no \
        ledger uses the law now."
      title := "For every stack ledger that each native evaluation keeps and whose weight the command loop's two pushed frames do not raise (Kept), a load that satisfies Funded under a cap gives Funded at every reachable machine: consumed plus held is at most produced plus the cap (every program, row table, compile budget and history; it does not prove any ledger's Kept, and the tree holds no instance; no progress or host agreement)"
      pointer := .witness `Effect4.Machine.StackLedger.funded_reachable },
    { id := "close-idempotent", concept := "scope-lifetime-finalization", role := .preservation
      title := "Closing an already-closed scope returns void without re-running finalizers"
      pointer := .witness `Effect4.Scope.close_idempotent
      literature := [
        { work := "PFPL", locator := "ch. 28, §28.1, p. 261", relation := "adaptedResult" }
      ] },
    { id := "close-twice", concept := "scope-lifetime-finalization", role := .preservation
      place := .beside "finalizer-registration-once"
        "It is about the pure function that closes a scope. The machine closes a scope through \
        its own steps."
      title := "A second close runs nothing"
      pointer := .witness `Effect4.Scope.close_twice },
    { id := "close-order-eq", concept := "scope-lifetime-finalization", role := .inversion
      title := "A scope's close order is its finalizers in reverse registration order (LIFO)"
      pointer := .witness `Effect4.Scope.closeOrder_eq
      literature := [
        { work := "ATTAPL", locator := "ch. 3, pp. 87–136", relation := "analogy" }
      ] },
    { id := "close-reentrant-add", concept := "scope-lifetime-finalization", role := .preservation
      place := .beside "finalizer-registration-once"
        "It is about the pure function that adds to a closing scope, and not about a run."
      title := "Adding a finalizer to a scope that is closing sees it closed at once: the finalizer runs immediately with the close's exit"
      pointer := .witness `Effect4.Scope.close_reentrant_add },
    { id := "close-seq-protocol", concept := "scope-lifetime-finalization", role := .fundamentalProperty
      title := "The sequential close walk of admitted finalizers meets the ambient iterator protocol at one row"
      pointer := .witness `Effect4.Program.Typed.closeSeqProtocol
      literature := [
        { work := "deVilhenaPottier2021", locator := "audit P8", relation := "adaptedResult" }
      ] },
    { id := "saved-mask-restoration", concept := "scope-lifetime-finalization", role := .preservation
      place := .headline "A region that changes whether its fiber can be interrupted saves the \
        earlier setting at its entry. An exit that reaches the saved setting restores it, on \
        success, failure and interruption alike."
      title := "The mask's law at the boundaries of regions, on the frame machine: the getter masks and answers the image of the entry flag; a restore site at a true bit is the interruptible region over its body, and at a false bit it is its body's own code; a region's entry sets its own flag at every fiber and saves the earlier flag exactly when it changes it; the saved frame's pass returns that flag on every exit, and with a cause pending an exit that leaves the fiber interruptible fails there with it (decisions rows 227, 244 to 246; no progress, nothing about a module, and no statement for a region that changes no flag)"
      pointer := .witness `Effect4.Program.Typed.saved_mask_restoration },
    { id := "saved-mask-pop-discipline", concept := "scope-lifetime-finalization", role := .preservation
      place := .beside "saved-mask-restoration"
        "It says that one stack fixes one setting, for the frame rules alone."
      title := "At a fixed base bit, popping, getCont, frame exit and region entry keep the chain of restoring frames on a fiber's stack, and fibers with one base and stack share one flag; a local law: nothing of runs, exits, cleanup or delivery"
      pointer := .witness `Effect4.Machine.saved_mask_pop_discipline },
    { id := "saved-mask-chain-runs", concept := "scope-lifetime-finalization", role := .preservation
      place := .beside "saved-mask-restoration"
        "It keeps the chain of saved settings through every replay."
      title := "Every replay of a compiled program, at any tape and fuel, keeps the saved-mask invariant MaskRuns from a machine that holds it, extending its start flags; no typing, admission or table premise; nothing of brackets, exited fibers, cleanup, delivery or liveness"
      pointer := .witness `Effect4.Program.compiled_mask_chain_runs },
    { id := "saved-mask-region-bracket", concept := "scope-lifetime-finalization", role := .preservation
      place := .beside "saved-mask-restoration"
        "It gives the setting at the end of one region of a run, under a premise on the stack."
      title := "At two compiled-loop cuts (flag tables in prefix order) stepping one fiber, given the later stack is own frames over the entry stack and their pop answers nothing, the region ends at its entry stack and flag; nothing of a body keeping that shape, cleanup, delivery, liveness or fibers exiting inside; the mask's client premise stays"
      pointer := .witness `Effect4.Program.compiled_region_bracket },
    { id := "stack-local", concept := "scope-lifetime-finalization", role := .compatibility
      place := .beside "saved-mask-restoration"
        "It says that a step does not read the frames below its own."
      title := "One iteration of the native loop that does not finish is the same iteration with more frames under the fiber's stack: the same result, with those frames under its stack (every program, row table, interpreter, machine, fiber, latch and frame list; one iteration: nothing along a run, after a finish, or of cleanup)"
      pointer := .witness `Effect4.Program.Moves.iteration_under },
    { id := "stepped-fiber-live", concept := "scope-lifetime-finalization", role := .inversion
      title := "At each cut of a compiled command loop, a fiber that a pending command steps has not exited: the guard's queue gives the fiber of each pending Cmd.loop and Cmd.deliver as running, and the guard's state gives each exited fiber as not running (every program and row table, each machine and pending commands that hold GuardState and GuardQueue; false at a hand-written interpreter; no statement that a fiber is stepped, and nothing of a fiber that no pending command steps)"
      pointer := .witness `Effect4.Program.stepped_live },
    { id := "pool-return-front", concept := "scope-lifetime-finalization", role := .inversion
      title := "A return of a lease that holds its item puts the item at the front of the idle items, keeps every item, and leaves the lease holding nothing (a helper of pool-lease-return; no finalizer's run)"
      pointer := .witness `Effect4.Pool.Model.giveBack_front },
    { id := "pool-return-once", concept := "scope-lifetime-finalization", role := .inversion
      place := .beside "pool-steps-agree"
        "It says that a second return changes nothing. It is about the model alone."
      title := "A second return of one lease changes nothing in Pool's model, and it owes no wake (a helper of pool-lease-return, from pool-return-front; the model's step only: no program and no finalizer's run)"
      pointer := .witness `Effect4.Pool.Model.giveBack_once },
    { id := "pool-close-refuses", concept := "scope-lifetime-finalization", role := .inversion
      place := .beside "pool-steps-agree"
        "It says that a closing pool refuses a lease. It is about the model alone."
      title := "After the close's first step of Pool's model a lease is refused and changes no item (close_refuses); no step opens the pool again (step_closing), so later leases are refused too (lease_closed); a helper of pool-close-waits; no wait for a lease and no finalizer's run (decisions row 268)"
      pointer := .witness `Effect4.Pool.Model.close_refuses },
    { id := "pool-drain-waits", concept := "scope-lifetime-finalization", role := .inversion
      place := .beside "pool-steps-agree"
        "It says when a closing pool has drained. It is about the model alone."
      title := "The closer's step of Pool's model answers that the pool is drained exactly when no lease is outstanding, it enrols the closer exactly otherwise, and it changes the waiters alone (a helper of pool-close-waits; one transition: no wait along a run, no progress of the closer and no finalizer's run; decisions rows 268 and 276)"
      pointer := .witness `Effect4.Pool.Model.drain_waits },
    { id := "fork-ledger-static-sites", concept := "scope-lifetime-finalization", role := .simulation
      place := .beside "handles-minted" "It adds where in the program each fiber came from."
      title := "Each fork of the machine (fork, forkIn, forkScoped with an ambient scope, a race's entrant) appends one ledger record: the new fiber, its parent, its daemon flag and the site that the program names; nothing of a forkScoped with no scope"
      pointer := .witness `Effect4.Api.supervision_static_origins },
    -- 4. reactive-scheduling
    { id := "machine-typed-not-halted", concept := "reactive-scheduling", role := .inversion
      place := .beside "m7-admitted"
        "It says that no halted machine is in the typed state, for one state and with no run."
      title := "No halted machine configuration satisfies the MachineTyped invariant"
      pointer := .witness `Effect4.Program.Typed.machineTyped_not_halted
      literature := [
        { work := "PFPL", locator := "ch. 28, §28.2, p. 263", relation := "adaptedResult" }
      ] },
    { id := "flush-fair", concept := "reactive-scheduling", role := .fundamentalProperty
      place := .headline "Each fiber has a list of posted tasks, such as the start of a child. \
        A queue holds the fibers whose list waits to run. When a reached machine flushes this \
        queue, the list of each queued fiber begins to run within as many rounds as the queue is \
        long. No round may start at a halted machine. The command budget must suffice for each \
        round, and it must be at least the length of the queue."
      title := "At every program, row table and machine that decisions reach from the loaded program: where FlushRuns holds for the initial queue (enough command fuel, no halt), every initially armed owner (a fiber whose dispatcher has a scheduled callback, not a ready fiber) is entered within that queue's length in rounds, and the flush decision serves it when the command budget, which is also the decision's count of rounds, is at least that length (a reached queue holds no owner twice and only fibers, Guard.readyOk_reachable; the general law, Machine.Scheduling.flush_fair, holds at each machine whose queue is so, for each evaluator that keeps the queue; no end of a callback, and no host fairness)"
      pointer := .witness `Effect4.Api.flush_fair
      literature := [
        { work := "LynchVaandrager1995", locator := "audit C4", relation := "proofTechnique" }
      ] },
    { id := "random-descent", concept := "reactive-scheduling", role := .fundamentalProperty
      place := .beside "flush-fair"
        "It is a law of abstract tapes, kept for the fragment of decisions row 361."
      title := "Under an equivalence R that is a bisimulation, with the local diamond up to R, all complete tapes from one state have one length and R-related ends (complete_unique); one complete tape bounds every tape (Descent.bounded). Nothing of the machine: the checked fragment of decisions row 361 is its use"
      pointer := .witness `Effect4.Machine.Descent.complete_unique },
    { id := "step-loop-preserves", concept := "reactive-scheduling", role := .preservation
      title := "Dispatching the loop command keeps ConfigTyped at a later world"
      pointer := .witness `Effect4.Program.Typed.loop_preserves
      contestedBy := ["E4-TYPED-CE-025"]
      literature := [
        { work := "WrightFelleisen1994", locator := "audit P36", relation := "adaptedResult" }
      ] },
    { id := "step-deliver-preserves", concept := "reactive-scheduling", role := .preservation
      title := "Dispatching the deliver command keeps ConfigTyped at a later world"
      pointer := .witness `Effect4.Program.Typed.deliver_preserves
      contestedBy := ["E4-TYPED-CE-025"] },
    { id := "store-frame-typing", concept := "reactive-scheduling", role := .preservation
      title := "A store edit satisfying the stated frame, well-formedness, store typing, key and due-owner premises keeps configuration typing"
      pointer := .witness `Effect4.Program.Typed.configTyped_frame
      literature := [
        { work := "deVilhenaPottier2021", locator := "§4.2.4 (frame rule); audit P8", relation := "analogy" }
      ] },
    { id := "waiter-completion-typing", concept := "reactive-scheduling", role := .preservation
      title := "A completion fitting its cell's columns meets a waiter's declared answer and error demand"
      pointer := .witness `Effect4.Program.Typed.completionStrong_await
      literature := [
        { work := "deVilhenaPottier2021", locator := "§3.3 (protocol subsumption); audit P8", relation := "proofTechnique" }
      ] },
    { id := "step-wake-preserves", concept := "reactive-scheduling", role := .preservation
      title := "The wake command keeps configuration typing through its waiter-to-due transfer"
      pointer := .witness `Effect4.Program.Typed.wake_preserves
      literature := [
        { work := "LynchVaandrager1995", locator := "§6 (invariants); audit C4", relation := "proofTechnique" }
      ] },
    { id := "step-launch-preserves", concept := "reactive-scheduling", role := .preservation
      title := "The launch command keeps configuration typing when adding a fresh race entrant"
      pointer := .witness `Effect4.Program.Typed.launch_preserves
      contestedBy := ["E4-TYPED-CE-029"] },
    { id := "step-registration-done-preserves", concept := "reactive-scheduling", role := .preservation
      title := "Completing race registration keeps configuration typing through immediate settlement or parking"
      pointer := .witness `Effect4.Program.Typed.registrationDone_preserves },
    { id := "drivestate-lift", concept := "reactive-scheduling", role := .simulation
      title := "An invariant that every step keeps, with the world moving up its order, is kept by the command loop driveState at every fuel"
      pointer := .witness `Effect4.Machine.Lift.driveState_lift
      literature := [
        { work := "PFPL", locator := "ch. 28, pp. 261–268", relation := "proofTechnique" }
      ] },
    { id := "typed-state-admitted", concept := "reactive-scheduling", role := .preservation
      title := "Every admitted replay of a checked program with an empty requirement row ends in J: host answers admitted at the ghost token table keep the typed state"
      pointer := .witness `Effect4.Program.Typed.reachable_typed },
    { id := "run-work-selection", concept := "reactive-scheduling", role := .compatibility
      place := .beside "outstanding-request-persists"
        "It says when the control planner has a next decision."
      title := "The opt-in control planner selects a decision exactly when the machine is not stuck and the decision flushes a non-empty queue or, with the queue empty, evaluates the first runnable fiber"
      pointer := .witness `Effect4.Run.nextControl_spec },
    { id := "scheduler-progress", concept := "reactive-scheduling", role := .progress
      title := "Every non-halted machine of a typed configuration takes a successor step or waits on a live frontier"
      pointer := .absent "Operational progress is an open obligation; machineTyped_not_halted provides an invariant consequence (stuck = none) without successor existence" },
    { id := "fair-tape-drains-armed", concept := "reactive-scheduling", role := .adequacy
      place := .beside "flush-fair"
        "It says that a fair tape leaves no list of posted tasks waiting to run, when the \
        command budget did not run out and the run is not halted."
      title := "A fair finite tape of a program leaves no armed owner when its public replay is not stuck and does not name the command budget; not general fairness, nor infinite tapes"
      pointer := .witness `Effect4.Api.fairTape_unarmed },
    { id := "frontier-names-work", concept := "reactive-scheduling", role := .inversion
      place := .beside "outstanding-request-persists"
        "It unfolds the definition of a deadlock, which is that each part of the list of waits \
        is empty. It says nothing of a later decision."
      title := "R12-b: at a live, unfinished machine whose tape ran out, the frontier is empty exactly at a deadlock: nothing runnable, nothing armed, no host request, no timer, no compile budget (not progress, not liveness)"
      pointer := .witness `Effect4.Api.frontier_empty_iff_deadlocked },
    { id := "view-names-waits", concept := "reactive-scheduling", role := .inversion
      place := .beside "outstanding-request-persists"
        "It says that the view lists each fiber that has not exited, with what the fiber waits \
        for."
      title := "Every fiber of a live run's machine with no exit is listed in the view as runnable, on a host call, on a timer or in an internal wait (the lists need not be disjoint; nothing of which fiber can end a wait, of progress, or of an internal wait's program address, which the machine does not keep)"
      pointer := .witness `Effect4.Live.view_classifies },
    { id := "decision-keeps-typed", concept := "reactive-scheduling", role := .preservation
      title := "M6b: one tape decision keeps J when its host answer, if any, is admitted"
      pointer := .witness `Effect4.Program.Typed.decision_preserves },
    { id := "fair-scheduling", concept := "reactive-scheduling", role := .adequacy
      title := "Every weakly fair schedule makes progress"
      pointer := .absent "Weak fairness progress is open (R12; decisions row 86)"
      literature := [
        { work := "PFPL", locator := "chs. 39–41, pp. 371–406", relation := "excludedFeature" }
      ] },
    { id := "queue-step-capacity", concept := "reactive-scheduling", role := .preservation
      title := "One step of the Queue's abstract model under suspend keeps the capacity, the strategy and the buffer's bound (a helper of queue-expansion-agrees on its abstract client's side; lengths in the natural-number model, no delivery and no target; decisions rows 219, 233 and 255)"
      pointer := .witness `Effect4.Queue.Model.positive_suspend_step_capacity },
    { id := "queue-first-profile-closed", concept := "reactive-scheduling", role := .preservation
      title := "Each first operation of the Queue's abstract model keeps the first profile, when its request keeps the step's premise (a helper of queue-expansion-agrees: the domain of the step goals; no agreement of a term with the model; decisions rows 219, 233 and 255)"
      pointer := .witness `Effect4.Queue.Model.first_profile_closed },
    { id := "semaphore-visit-selects-earliest", concept := "reactive-scheduling", role := .inversion
      place := .beside "semaphore-steps-agree"
        "It says which waiter a visit selects. It is about the model alone."
      title := "One visit of Semaphore's model selects the earliest fitting waiter at or after its cursor, and that waiter leaves (a helper of semaphore-expansion-agrees' waiting clauses; one visit, no walk and no liveness; decisions row 259)"
      pointer := .witness `Effect4.Semaphore.Model.visit_selects_earliest },
    { id := "semaphore-visit-stops", concept := "reactive-scheduling", role := .inversion
      place := .beside "semaphore-steps-agree"
        "It says when a visit selects nobody. It is about the model alone."
      title := "One visit of Semaphore's model selects nobody exactly when no permit is free or no waiter at or after the cursor fits, and then it changes nothing (a helper of semaphore-expansion-agrees' waiting clauses; one visit, no walk and no liveness; decisions row 259)"
      pointer := .witness `Effect4.Semaphore.Model.visit_stops_iff },
    { id := "queue-first-step-invariant", concept := "reactive-scheduling", role := .preservation
      title := "One step of a first operation whose request keeps Requested keeps the Queue model's first-profile run invariant: profile, buffer bound, tidy, quiet at signalled, both flags (model half of wait-registration-no-gap and waiting-request-obligation-preserved; no program, signal delivery or liveness; decisions rows 219, 233, 255, 275)"
      pointer := .witness `Effect4.Queue.Model.first_step_inv },
    { id := "queue-first-run-flags", concept := "reactive-scheduling", role := .preservation
      place := .beside "queue-steps-agree"
        "It is about lists of steps of the model. The headline is about one step."
      title := "From the empty queue of a positive capacity both flags of the Queue's abstract model hold after every list of first operations whose requests keep their premises at each prefix (the bounded exploration's two flags at every length, on the first profile; decisions rows 219, 233, 255 and 275)"
      pointer := .witness `Effect4.Queue.Model.first_run_flags },
    { id := "pool-select-takes-first", concept := "reactive-scheduling", role := .inversion
      place := .beside "pool-steps-agree"
        "It says that a selection takes the first waiters. It is about the model alone."
      title := "One selection of Pool's model takes the first waiters of the state that it finds, at most its count, and it changes the waiters alone (a helper of pool-wake-selection; one selection, no run and no liveness)"
      pointer := .witness `Effect4.Pool.Model.select_takes_first },
    { id := "replay-fuel-refines", concept := "reactive-scheduling", role := .monotonicity
      place := .headline "Run one program twice with the same table of host calls and the same \
        decisions, the second time with a larger command budget. The budget for compiling the \
        program stays the same. Where the first command budget did not run out, the whole result \
        is the same. So a finished or halted result stays. Where it ran out, the second trace \
        begins with the first."
      title := "More command fuel refines Api.replay at every program, row table, tape and compile fuel: with no commandFuel reason the whole result is unchanged (a finished or stuck result has none, replay_commandFuel), and otherwise the trace is a prefix (the general law, Machine.replay_obs_mono, holds from every machine for each evaluator that keeps the trace; no progress, and nothing of the compile fuel)"
      pointer := .witness `Effect4.Api.replay_mono_fuel },
    { id := "evaluation-moves", concept := "reactive-scheduling", role := .inversion
      title := "One iteration of the native loop moves the evaluated fiber's frame by a word of the frame moves of FrameMove (every program, row table, interpreter, machine, fiber and latch; the frame only: nothing of which word, the fiber's other fields, other fibers, any invariant or progress)"
      pointer := .witness `Effect4.Program.Moves.iteration_moves },
    { id := "outstanding-request-persists", concept := "reactive-scheduling", role := .preservation
      place := .headline "A host request of a reached machine still stands after each decision \
        that does not answer it, unless its fiber is then interrupted or has exited."
      title := "An outstanding host request of a reachable machine stands after every raw decision but its own answer, unless its fiber is then interrupted or has exited (DI-68); no progress and no law of a host"
      pointer := .witness `Effect4.Api.guard_persists },
    { id := "single-fiber-request-persists", concept := "reactive-scheduling", role := .preservation
      place := .beside "outstanding-request-persists"
        "It covers a whole tape, for a run with one fiber and no interruption."
      title := "With one fiber and no interrupt decision, an outstanding host request is unchanged by every tape that does not answer it, at every fuel of each step"
      pointer := .witness `Effect4.Api.guard_persists_single_tape },
    { id := "command-moves", concept := "reactive-scheduling", role := .inversion
      title := "One command of the native loop removes no fiber and keeps each fiber's id; each old fiber's frame moves by a word of command frame edits, each new fiber takes an id the counter passes, and a live successor had a live predecessor (every program, row table, interpreter and pending list; an exitDone of a live fiber needs allowClear, and without allowClear a live successor's word clears no stack; the frame, id and exit only: nothing of stores, queues, races, source ownership or which command runs)"
      pointer := .witness `Effect4.Program.Moves.driveStep_transports },
    -- 5. exact-codecs
    { id := "type-metadata-exact", concept := "exact-codecs", role := .compatibility
      place := .beside "module-defs-round-trip"
        "It says that the printed metadata keeps the stored type."
      title := "Structural TypeScript metadata retains the exact stored Ty declaration"
      pointer := .witness `Effect4.Codegen.Metadata.type_metadata_exact },
    { id := "decode-iff", concept := "exact-codecs", role := .decidability
      place := .headline "JSON decodes to a value exactly when it is that value's encoding, \
        whatever the order of the keys."
      title := "JSON decoding is exact modulo normJ: a JSON value decodes to a value exactly when that value's encoding equals it under normJ; named record values keep optional presence"
      pointer := .witness `Effect4.Schema.decode_iff
      literature := [
        { work := "RendelOstermann2010", locator := "audit P32", relation := "definitionUsed" }
      ] },
    { id := "decode-encode", concept := "exact-codecs", role := .compatibility
      title := "Retraction of JSON encoding on canonical types: at a value that has the type and that codec admission accepts, decoding the encoding gives back the value"
      pointer := .witness `Effect4.Schema.decode_encode
      literature := [
        { work := "FosterEtAl2007", locator := "audit P11", relation := "adaptedResult" }
      ] },
    { id := "of-schema-exact", concept := "exact-codecs", role := .compatibility
      place := .headline "A Schema that reads as a type is the Schema written for exactly that \
        type, apart from a fixed list of annotations. The public writer puts a type in normal \
        form first. So its Schema can differ when the type is not in normal form."
      title := "The Schema reader is exact modulo normS: a representation that reads as a type is, under normS, that type's schema"
      pointer := .witness `Effect4.Schema.Bridge.ofSchema_exact
      literature := [
        { work := "RendelOstermann2010", locator := "audit P32", relation := "adaptedResult" }
      ] },
    { id := "of-schema-schema", concept := "exact-codecs", role := .compatibility
      place := .beside "of-schema-exact"
        "It is the other direction: the Schema of a type reads back as the type."
      title := "Retraction of Schema generation on closed, reserved-free types"
      pointer := .witness `Effect4.Schema.Bridge.ofSchema_schema },
    { id := "document-json-exact", concept := "exact-codecs", role := .compatibility
      place := .beside "of-schema-exact" "It is about the stored JSON of a Schema."
      title := "rc.112's persisted Schema JSON, read into a representation, is that JSON modulo normJ; nothing of rc.112's field admission, which admits fewer documents, or of the bridge's preparation"
      pointer := .witness `Effect4.Representation.ofJson_exact },
    { id := "document-json-complete", concept := "exact-codecs", role := .compatibility
      place := .beside "of-schema-exact"
        "It says that a large enough bound admits each written Schema."
      title := "A JSON value whose normal form is a writer's image is admitted at some nesting bound with that normal form, for a representation (ofJson_complete), a document (document_complete) and a multi-document (multiDocument_complete); nothing at the public reader's fixed bound"
      pointer := .witness `Effect4.Schema.DocumentJson.ofJson_complete },
    { id := "collection-term-print-read", concept := "exact-codecs", role := .compatibility
      title := "Every scoped, unannotated term whose payload classes are covered reads back after structural printing, records and static tuple indices included"
      pointer := .witness `Effect4.Program.readTerm_printTerm },
    { id := "service-identifier-injective", concept := "exact-codecs", role := .compatibility
      place := .beside "module-defs-round-trip" "It says that two services print two names."
      title := "At one signature's scope key and one module's key names, distinct service keys print distinct target Identifier types"
      pointer := .witness `Effect4.Program.keyIdentifier_injective },
    { id := "error-payload-exact", concept := "exact-codecs", role := .compatibility
      place := .beside "decode-iff"
        "It covers the payload of a typed failure, which has its own encoding."
      title := "A typed failure's record payload reads back exactly through the error image: errOf inverts valOfErr at every represented error, the handle-free record frame included (decisions row 120)"
      pointer := .witness `Effect4.Program.errOf_valOfErr },
    { id := "payload-class-decl-exact", concept := "exact-codecs", role := .compatibility
      place := .beside "module-defs-round-trip"
        "It gives the class declarations of an admitted module."
      title := "An admitted module's payload class declarations are exactly the ones the printer writes for the program it reads to (decisions row 120, part E2)"
      pointer := .witness `Effect4.Codegen.admitModule_classDecls },
    { id := "mask-rows-table-premises", concept := "exact-codecs", role := .compatibility
      place := .beside "module-defs-round-trip"
        "It checks that the two printed forms of the mask fit the table of host operations."
      title := "The mask's two printed rows, the getter as the mask that answers its own restore and a restore site as pipe(E, saved), have two reserved heads and keep the row table's nine decided premises at the extended table; a restore site is readable exactly when its saved term is a readable leaf and its body is readable; read_print and read_exact keep their statements (decisions row 245; program syntax only)"
      pointer := .witness `Effect4.Program.mask_rows_table_premises },
    { id := "sketch-wire", concept := "exact-codecs", role := .compatibility
      place := .beside "object-load-exact" "It is the same result for a program with holes."
      title := "A sketch's bytes are its program's and its hole table's canonical bytes: whatever decodes is exactly a well-formed sketch's encoding, and a well-formed sketch reads back; nothing of renumbering a stored sketch when its application gains a row"
      pointer := .witness `Effect4.Program.Sketch.decode_exact },
    { id := "json-read-exact", concept := "exact-codecs", role := .compatibility
      place := .beside "object-load-exact"
        "It is about the JSON form of a stored value. The headline is about its bytes."
      title := "A canonical carrier read from JSON is the carrier whose cases print (ShapeDoc.print) that JSON is (Canonical.ofJson_exact): the reader takes only the cases print, a number as the binary64 of a natural, hex exact, fields in the shape's order, a case's name checked against its tag; JSON whose objects come in any order, and whose lists may be arrays, reads once normalised by the shape (Canonical.ofJsonAnyOrder, Canonical.ofJsonAnyOrder_exact), the named normaliser, and the tools print each list as an array (Canonical.print, the public print; decisions row 418, D2), the encoding ts/eff/eff.gen.ts types; nothing of the round trip, which needs every natural at most 2^53 and no option holding a shape that prints null (the agent's schema form; decisions row 334)"
      pointer := .witness `Effect4.Store.Canonical.ofJson_exact },
    { id := "typed-print-connector", concept := "exact-codecs", role := .compatibility
      place := .beside "module-defs-round-trip"
        "It says when the typed print adds type arguments. The round trip uses the plain print."
      title := "The typed print, the table-driven print with each node's address, writes a call's type arguments where the row check joins the call's request, in the order of the row's variables, and the type arguments of an approved eliminator site where the site's checked context needs them; a program with no such row and no such site (NoJoin) has the typed print that is its print, byte for byte (printTyped_eq_print); it does not say that tsgo accepts a printed call (decisions row 325)"
      pointer := .witness `Effect4.Program.printTyped_eq_print },
    { id := "typed-print-erasure", concept := "exact-codecs", role := .compatibility
      title := "At a readable program and a lawful spelling, erasing the inserted type arguments from a successful typed print gives the plain print byte for byte; not that tsgo accepts the typed print, nor anything of its run"
      pointer := .witness `Effect4.Codegen.eraseJoinArgs_printTyped },
    { id := "typed-print-read", concept := "exact-codecs", role := .compatibility
      title := "At a readable program and a lawful spelling, the typed reader reads a successful typed print back to its program after erasing inserted type arguments; the raw reader refuses a row call at type arguments other than those it reads (readRowCall_typeArgs_ne); no equality of raw foreign spellings follows"
      pointer := .witness `Effect4.Codegen.readTyped_printTyped },
    { id := "binder-names-read", concept := "exact-codecs", role := .compatibility
      place := .beside "module-defs-round-trip"
        "It says that the reader takes any names for the binders."
      title := "At a lawful spelling, the reader takes any binder names: a text that Rename.expr takes to the print of a readable program reads to that program, or to a program whose print is that text (read_renamed); law 12 holds under the renaming (read_exact); nothing of tsgo's acceptance, and the TypeScript reader's agreement is a finite check"
      pointer := .witness `Effect4.Program.read_renamed },
    { id := "module-defs-round-trip", concept := "exact-codecs", role := .compatibility
      place := .headline "The TypeScript syntax tree that is printed for a program reads back \
        to that program, at a lawful table of host operations. The program must be readable: the \
        reader can read back each type, name and term that it states. This is about Lean data, \
        and not about the text of the module or a parser."
      title := "Under a lawful row table, at a program readable (moduleReadable or blockReadable) under its emission's classes, a printed module reads back to that program, definition block, layers and services included; empty blocks and out-of-scope references are refused at print; nothing of tsgo's acceptance or rc.112's run"
      pointer := .witness `Effect4.Api.printModule_roundTrip },
    { id := "modeled-codec", concept := "exact-codecs", role := .compatibility
      place := .beside "decode-iff"
        "It adds the Lean value of a derived type. The codec admits a value only after the same \
        round trip, so the rest follows from the definition."
      title := "Under codec admission at the value, a modeled value's JSON encoding decodes and reads back to that value; admission stays a premise, since naturals above 2^53 have no exact JSON image; no TypeScript codec or target execution"
      pointer := .witness `Effect4.Schema.Modeled.codec_roundtrip },
    { id := "record-field-laws", concept := "exact-codecs", role := .compatibility
      place := .beside "decode-iff"
        "It gives the laws of reading and writing one field of a record."
      title := "For a record with ascending field names, a field reference is a lens on the machine's record frame: reading at its name gives the field's encoding, and setting there writes what the reference's write gives; nothing of optional fields"
      pointer := .witness `Effect4.Schema.FieldRef.frame_laws },
    { id := "workspace-entry-exact", concept := "exact-codecs", role := .compatibility
      place := .beside "workspace-load-own"
        "It says that the reader of an entry answers only for its own value."
      title := "A workspace entry's reader answers only for its own value tree; no claim that the action is accepted or that its execution happened"
      pointer := .witness `Effect4.Tool.WorkspaceEntry.ofVal_exact },
    { id := "codec-profile-retains-value", concept := "exact-codecs", role := .compatibility
      place := .beside "workspace-load-own" "It says that a written JSON reads back as its value."
      title := "A successful guarded JSON write reads back as the original canonical value; writing need not succeed, and no raw JSON text identity or native parser claim"
      pointer := .witness `Effect4.Tool.CodecProfile.write_read },
    { id := "json-read-located", concept := "exact-codecs", role := .compatibility
      place := .beside "decode-iff" "It gives the exactness of the reader that names a place."
      title := "The profile's located JSON reader is exact: for a tree it reads as a carrier, the carrier's print is the tree's binary64 image up to shape order, with no budget; profileLocated_erases gives read on binary64 images when refusal locations drop; nothing of JSON text"
      pointer := .witness `Effect4.Tool.CodecProfile.profileLocated_exact },
    { id := "json-refusal-placed", concept := "exact-codecs", role := .compatibility
      place := .beside "decode-iff" "It says that each refusal names a real place."
      title := "Every refusal of the profile's located reader names a place the input or the shape has: a present value, a missing field under a present parent, or a place in the shape; nothing of which repair the place needs"
      pointer := .witness `Effect4.Tool.CodecProfile.profileLocated_site },
    { id := "json-trees-agree", concept := "exact-codecs", role := .compatibility
      place := .beside "decode-iff" "It relates two trees of numbers inside the number profile."
      title := "Within the profile's limit, a tree over naturals and its binary64 conversion read alike, refusals mapped; nothing above the limit"
      pointer := .witness `Effect4.Tool.CodecProfile.read_toBinary64 },
    { id := "json-text-round-trip", concept := "exact-codecs", role := .compatibility
      place := .beside "decode-iff" "It is about the text of JSON. The headline is about its tree."
      title := "Within the profile, the JSON text grammar parses back what its renderer writes; not the converse, that every text it parses is a rendering"
      pointer := .witness `Effect4.NatJson.parse_render },
    { id := "tool-method-descriptor", concept := "exact-codecs", role := .compatibility
      place := .beside "decode-iff"
        "It says that a tool request has one wire name. No codec law reads it."
      title := "Each tool request's wire name is its key's descriptor name, so the method table has one owner; the hints destructive, idempotent and open-world are set by hand, with no law"
      pointer := .witness `Effect4.Tool.method_name_agrees },
    { id := "cas-node-read-exact", concept := "exact-codecs", role := .compatibility
      title := "A successful node byte read returns the exact node those bytes encode, well formed and at version 0; no admission, hashing, capacity or persistence claim"
      pointer := .witness `Effect4.Store.Node.read_exact },
    { id := "cas-get-exact", concept := "exact-codecs", role := .compatibility
      title := "A successful typed read names the carrier's exact resident node, after version, kind, specification and canonical payload checks; replay stays explicit; no atomicity or admission claim for an arbitrary interpreter"
      pointer := .witness `Effect4.Store.Cas.get_exact },
    { id := "cas-admission-handles", concept := "exact-codecs", role := .preservation
      title := "Every successfully inserted node holds no handle in its content, since the kind's handle rule runs before edge and resident checks; no progress or host persistence claim"
      pointer := .witness `Effect4.Store.putNode_ok_handleFree },
    { id := "cas-advance-head", concept := "exact-codecs", role := .compatibility
      place := .beside "cas-store-sound" "It gives the new head of one moved root."
      title := "An accepted move of a root to a changed target checks the whole expected head and raises its generation by exactly one; no host persistence, crash or progress claim"
      pointer := .witness `Effect4.Store.advance_head },
    { id := "cas-advance-stale", concept := "exact-codecs", role := .compatibility
      place := .beside "cas-store-sound" "It says that a stale head refuses the move first."
      title := "A stale expected head refuses the move before any target or policy check; no host persistence, crash or progress claim"
      pointer := .witness `Effect4.Store.advance_stale },
    { id := "cas-advance-duplicate", concept := "exact-codecs", role := .compatibility
      place := .beside "cas-store-sound"
        "It says that a move to the present target changes nothing."
      title := "Moving a root to its current target, with its current head expected, keeps the exact store and generation; no host persistence, crash or progress claim"
      pointer := .witness `Effect4.Store.advance_duplicate },
    { id := "cas-journal-fast-forward", concept := "exact-codecs", role := .preservation
      place := .beside "cas-store-sound" "It says that a journal root moves only forward."
      title := "An accepted move of a journal root to a changed target reaches the prior head through designated parent fields; no host persistence, crash or progress claim"
      pointer := .witness `Effect4.Store.journal_ff },
    { id := "cas-commit-grows", concept := "exact-codecs", role := .preservation
      title := "An accepted transaction keeps every earlier resident at its digest; no host persistence, crash or progress claim"
      pointer := .witness `Effect4.Store.commit_grows },
    { id := "cas-commit-bytes", concept := "exact-codecs", role := .preservation
      title := "After an accepted transaction, reading an earlier resident returns the same node; no host persistence, crash or progress claim"
      pointer := .witness `Effect4.Store.bytes_never_change },
    { id := "cas-commit-reads", concept := "exact-codecs", role := .compatibility
      title := "After an accepted transaction, every submitted node reads back at its digest; no host persistence, crash or progress claim"
      pointer := .witness `Effect4.Store.commit_reads },
    { id := "cas-interrupted-closed", concept := "exact-codecs", role := .preservation
      place := .beside "cas-store-sound"
        "It is about one operation: an interrupted commit keeps a closed store closed."
      title := "An accepted cut of a transaction from a closed store, after the whole transaction is validated, leaves the store closed; no host persistence, crash or progress claim"
      pointer := .witness `Effect4.Store.interrupted_closed },
    { id := "cas-interrupted-roots", concept := "exact-codecs", role := .compatibility
      place := .beside "cas-store-sound"
        "It reads off the two cases of the model of an interruption. That a real write stops \
        only there is an assumption."
      title := "An accepted cut either keeps the exact old root table or returns exactly the committed store; no host persistence, crash or progress claim"
      pointer := .witness `Effect4.Store.interrupted_roots },
    { id := "cas-result-envelope", concept := "exact-codecs", role := .compatibility
      title := "A node answers a designated query exactly when it is a version-0 result envelope of that query at the common specification, by its query field, never a reference inside the output; no result truth, host determinism or hash injectivity claim"
      pointer := .witness `Effect4.Store.Node.resultQuery?_eq_some_iff },
    { id := "cas-store-sound", concept := "exact-codecs", role := .preservation
      place := .headline "Take a store that is built from the empty store by accepted commits, \
        interrupted commits and checked restores. Each node lies at the hash of its bytes, and \
        each checked reference names a node of the right kind in the store. A query has at most one \
        result, and nothing says that the result is right."
      title := "A store that the canonical event interpreter reaches from the empty one, through accepted commits, interrupted commits and checked restores, is sound (Store.Sound): version, well-formed payloads, well-formed references, no handle in a node, each node at the hash of its bytes, each checked reference resolved at its kind, one result for a query; no result truth, host persistence, progress or hash injectivity claim"
      pointer := .witness `Effect4.Store.Cas.sound },
    { id := "cas-result-once", concept := "exact-codecs", role := .preservation
      place := .beside "cas-store-sound" "It is one rule of a sound store, read off for two nodes."
      title := "Two bindings of a reached store that answer one designated query hold the same node, through commits, interrupted prefixes and checked restoration; no result truth, host determinism, progress or hash injectivity claim"
      pointer := .witness `Effect4.Store.Cas.result_once },
    { id := "cas-resident-injective", concept := "exact-codecs", role := .compatibility
      place := .beside "program-digest-exact"
        "It is about two nodes that one store holds, and it needs no collision case."
      title := "Two nodes resident in one store at equal addresses of their own encodings are equal, given both lookups; no hash injectivity or host persistence claim"
      pointer := .witness `Effect4.Store.address_inj_resident },
    { id := "object-exact", concept := "exact-codecs", role := .compatibility
      title := "Reopening a built program's object gives back that program; no host execution or persistence claim"
      pointer := .witness `Effect4.Program.Object.open_ofBuilt },
    { id := "object-bytes-exact", concept := "exact-codecs", role := .compatibility
      title := "Accepted object bytes are exactly its store node bytes and have a well-formed value; R13; no migration claim"
      pointer := .witness `Effect4.Program.Object.read_exact },
    { id := "object-load-exact", concept := "exact-codecs", role := .compatibility
      place := .headline "A built program with a well-formed stored value is the same after its \
        bytes are written and loaded."
      title := "Saving and loading a built program recovers it when its encoded value is well formed; R13; no host persistence claim"
      pointer := .witness `Effect4.Program.Object.load_bytes },
    { id := "service-view-printed", concept := "exact-codecs", role := .compatibility
      place := .beside "module-defs-round-trip" "It says when a service has a printed form."
      title := "TypeScript service success is domain service formation and TypeScript's naming conditions; R8; no claim on the refusal reported, no target compiler or host observation claim"
      pointer := .witness `Effect4.Program.serviceFaultIn_tsProfile_iff },
    { id := "service-view", concept := "exact-codecs", role := .adequacy
      place := .beside "module-defs-round-trip" "It says when every service has readable entries."
      title := "When the domain services have no fault, every service has readable entries; no target compiler or host observation claim"
      pointer := .witness `Effect4.Program.entriesOf_isSome },
    { id := "method-key-embedding", concept := "exact-codecs", role := .compatibility
      place := .beside "module-defs-round-trip"
        "It gives the key of a printed method and reads it back."
      title := "A service method's authored name prints as its key and the key reads back as the name with no context: the retraction on the admitted names (a plain key or a hazard, and no key that a hazard spells) and exactness with the identity as normaliser; a hazard is a reserved word of TypeScript or __proto__, spelled with the suffix _ (decisions row 449 (6), gap 2); R8; nothing of tsgo's acceptance of a key"
      pointer := .witness `Effect4.Program.methodKey_embedding },
    { id := "program-digest-exact", concept := "exact-codecs", role := .compatibility
      place := .headline "Two well-formed stored values of one Lean type with one address are \
        equal, or their bytes are a collision of the hash."
      title := "A program files in the store under kind program (Content (Eff NativeOp), generated), so two programs with well-formed value trees and one address are equal or a digest collision (address_eq_or_collision); nothing of a piece's key, which moves with its depth"
      pointer := .witness `Effect4.Store.address_eq_or_collision },
    -- 6. subtyping-algebra
    { id := "raw-formation", concept := "subtyping-algebra", role := .decidability
      title := "Raw formation checking agrees with distinct record names, admitted map keys, a deferred's admitted error column, and no type variable outside a template; a declared service carrier is a strict formation site (decisions rows 288, 297)"
      pointer := .witness `Effect4.Program.Formation.checkInput_eq_none_iff },
    { id := "subn-refl", concept := "subtyping-algebra", role := .compatibility
      title := "Normalized subtyping is reflexive: every type is below itself"
      pointer := .witness `Effect4.Program.Ty.subN_refl
      literature := [
        { work := "TAPL", locator := "§15.2, p. 182", relation := "definitionUsed" }
      ] },
    { id := "subn-trans", concept := "subtyping-algebra", role := .transitivity
      title := "Normalized subtyping is transitive: a type below one below a third is below the third"
      pointer := .witness `Effect4.Program.Ty.subN_trans
      literature := [
        { work := "TAPL", locator := "§15.2, p. 182", relation := "proofTechnique" }
      ] },
    { id := "subn-equiv-iff", concept := "subtyping-algebra", role := .decidability
      place := .headline "Two types are subtypes of each other exactly when they have one normal \
        form."
      title := "Kernel of subN is syntactic normal form equality"
      pointer := .witness `Effect4.Program.Ty.subN_equiv_iff
      literature := [
        { work := "TAPL", locator := "§16.3, p. 218", relation := "adaptedResult" }
      ] },
    { id := "normalize-idem", concept := "subtyping-algebra", role := .compatibility
      title := "Normalization is idempotent: normalizing a normal type changes nothing"
      pointer := .witness `Effect4.Program.Ty.normalize_idem },
    { id := "normalize-normal", concept := "subtyping-algebra", role := .canonicalForms
      title := "Normalization lands in the normal form: every type's normal form is Normal, so a record's fields are strictly ascending by their bytes, the schema plane's admission condition for a record; a declared record or failure (eff_record, eff_failure) carries this theorem at its own type as its certificate Name.normal (decisions row 451); nothing of the reader, the surface schema or the host"
      pointer := .witness `Effect4.Program.Ty.normal_normalize },
    { id := "sub-antisymm-canonical", concept := "subtyping-algebra", role := .antisymmetry
      title := "Subtyping is antisymmetric on canonical types: two canonical types each below the other are equal"
      pointer := .witness `Effect4.Program.Ty.sub_antisymm_canonical
      literature := [
        { work := "Castagna2024", locator := "audit P6", relation := "adaptedResult" }
      ] },
    { id := "template-match-complete", concept := "subtyping-algebra", role := .decidability
      place := .beside "program-refusal-located"
        "It says that the template match misses no instance. The checker's soundness does not \
        need that."
      title := "Matching a template by bounds is complete: for a normal, admissible template with no nominal reference, a normal request below some instance that agrees with the seed has a match; nothing under a union head or nominal reference, nor of tsgo's inference"
      pointer := .witness `Effect4.Program.Bounds.matchB_complete },
    { id := "slice-lattice-minimal", concept := "subtyping-algebra", role := .monotonicity
      place := .beside "source-session-coherent"
        "It is a law of slices of a type. No theorem connects it to the checker."
      title := "For a monotone map from type slices to a preorder, every valid slice has a minimal one below it, which one-pass descent reaches; refined queries get smaller minimal slices; joins of valid slices are valid for joined queries; nothing about Eff, Ty or the checker"
      pointer := .witness `Effect4.SliceView.lattice_minimal },
    { id := "union-rule-lift", concept := "subtyping-algebra", role := .compatibility
      place := .beside "module-check"
        "It is the general law of a rule read over union members. The two record rules are its \
        instances."
      title := "A member rule lifted to every type by reading the union members of the normal form and joining the answers: it answers the least answer at never; at one normal union member it is the member rule, up to the join with the least answer; two types with one normal form have one answer; a member rule that is monotone in the order lifts to a monotone rule; a property of a value and an answer that the join keeps on each side passes from the union members to the lifted rule; the join law is an equation at a type, at a pair of types and at a carrier whose order is antisymmetric (lift_union_eq, lift_union_eq_pair, lift_union_eq_of_antisymm), and a map with the four properties of the lifted rule is the lifted rule, at a type and at a pair of types (lift_unique, lift_unique_pair); its order is read in Lean core's classes: a carrier with those classes is a carrier of answers (AnswerOrder.ofCore), and the checker's order on raw types is the order of canonical types by definition (subN_iff_le); the two record rules are its instances, and the fiber rule is the first converted rule (union-rule-extend) (decisions rows 282, 285, 293, 298, 300)"
      pointer := .witness `Effect4.Program.UnionRule.lift_laws },
    { id := "union-rule-extend", concept := "subtyping-algebra", role := .compatibility
      place := .beside "module-check" "It says that a converted rule keeps every earlier answer."
      title := "A converted eliminator is the full fallback of its member rule: it gives the member rule's answer where that answers, the lifted rule over normalized union members elsewhere, and keeps the earlier guarded rule's answers; nothing of checker monotonicity or of what tsgo accepts"
      pointer := .witness `Effect4.Program.UnionRule.Eliminator.extendAll_laws },
    { id := "wiring-readers-conservative", concept := "subtyping-algebra", role := .compatibility
      place := .beside "module-check"
        "It says that the readers under an empty table of names are the old readers."
      title := "At the empty declaration table the union members, the two lifted rules, the field read, the field update, the tag dispatch, the argument fit and the record check under a table are their table-free originals, by definition; nothing at a non-empty table, of Fits, of the term typer or of the machine"
      pointer := .witness `Effect4.Program.wiring_readers_conservative },
    { id := "variance-semiring", concept := "subtyping-algebra", role := .compatibility
      place := .beside "subn-equiv-iff"
        "It gives the algebra of variances, which the walk of a template uses as code."
      title := "The four variances with join and composition form a commutative idempotent semiring with bi as zero and co as one, ordered by inclusion; Bounds.comp_toVar4 and Ty.Variance.select_toVar4 give the walk's composition and Boolean select; no subtyping fact of Ty"
      pointer := .witness `Effect4.Program.Var4.semiring_laws },
    { id := "instantiate-respects-polarity", concept := "subtyping-algebra", role := .monotonicity
      place := .beside "subn-equiv-iff"
        "It relates two instances of a template. The headline relates two given types."
      title := "Instantiation respects polarity: if each parameter's two bindings are related by raw Ty.sub at its polarity in the template (nothing for bivariant, both ways for invariant), the two instances are related; no semantic variance, nothing of tsgo's inference"
      pointer := .witness `Effect4.Program.Ty.sub_instantiate_polarity },
    { id := "checked-types-closed", concept := "subtyping-algebra", role := .inversion
      place := .beside "module-check"
        "It adds that the checked type has no free variable. The rules hold without it."
      title := "A formed program that the checker admits has closed answer and error types, at a closed environment and a signature with closed atoms, service carriers and declared bodies; no premise on a row; typeOfProgram_closed gives the whole-program form; AdmittedProgram.closed needs no premise; the checker without formation does not have it (decisions rows 288 point 6 a, 297)"
      pointer := .witness `Effect4.Program.check_closed },
    -- 7. initial-algebras-folds
    { id := "checker-combine-deps", concept := "initial-algebras-folds", role := .compatibility
      title := "Combining the checker's answers for a program's actual dependencies gives its whole verdict, layer projections for every module and part key included; no admission, native execution or progress claim"
      pointer := .witness `Effect4.Program.Check.combine_deps },
    { id := "checker-placed-verdict", concept := "initial-algebras-folds", role := .compatibility
      title := "A part's verdict placed at a base equals checking that part at the base, annotation table included; no admission, native execution or progress claim"
      pointer := .witness `Effect4.Program.Check.run_placed },
    { id := "checker-part-extension", concept := "initial-algebras-folds", role := .compatibility
      place := .beside "program-refusal-located"
        "It says that a verdict survives a larger signature. The refusal is about one signature."
      title := "A part that types at signature a, where b extends a, gets the same verdict and annotation table at b; negative verdicts and module reuse are excluded; no admission, native execution or progress claim"
      pointer := .witness `Effect4.Program.Check.run_part_extends },
    { id := "checker-explanation-replays", concept := "initial-algebras-folds", role := .compatibility
      place := .beside "program-refusal-located"
        "It adds what an explanation names, which only a reader of a refusal needs."
      title := "A selected explanation that has a part names an actual dependency (or the part input itself) with its exact placed refusal; nothing about an explanation with no part; no admission, native execution or progress claim"
      pointer := .witness `Effect4.Program.Check.explain_replays },
    { id := "handler-fold-root", concept := "initial-algebras-folds", role := .fundamentalProperty
      place := .beside "module-check"
        "It gives the equation of the handler fold at a definition block (decisions row 445)."
      title := "The handler fold reads a definition block and joins all its children"
      pointer := .witness `Effect4.Program.handlersOf_defs },
    { id := "document-json-fold-retraction", concept := "initial-algebras-folds", role := .compatibility
      title := "The JSON fold's reader retracts its writer with no restriction, within the semantic axiom ceiling"
      pointer := .absent "Tools.Document.Json.Document.ofJson_json proves the unrestricted equation. Its existing Lean.Json carrier reaches Classical.choice, so neither the semantic ceiling [propext, Quot.sound] nor the proof-plan gate admits it. The theorem remains in tools/Tools/Document/Json.lean; the trust policy is unchanged." },
    { id := "layer-graph-glue", concept := "initial-algebras-folds", role := .compatibility
      place := .beside "provide-discharges"
        "It gives the graph of a provision for the graph view. A graph has no type."
      title := "The named incidence graph of provide is the overlay of its operands' graphs, for every layer and atom algebra; no boundary hiding or execution claim"
      pointer := .witness `Tools.View.LayerGraph.hypergraph_provide },
    { id := "layer-graph-merge", concept := "initial-algebras-folds", role := .compatibility
      place := .beside "provide-discharges"
        "It says that the graph of a merge does not read the order of its operands."
      title := "Swapping merge's operands keeps the named incidence graph's edge set, for every layer and atom algebra; nothing of positional syntax, construction order or last-wins evaluation"
      pointer := .witness `Tools.View.LayerGraph.hypergraph_merge_comm },
    { id := "hom-eq-cata-eff", concept := "initial-algebras-folds", role := .fundamentalProperty
      title := "Every algebra homomorphism out of Eff equals cata_eff at every node"
      pointer := .witness `Effect4.Program.hom_eq_cata_eff
      literature := [
        { work := "MeijerFokkingaPaterson1991", locator := "audit P24", relation := "definitionUsed" },
        { work := "Gibbons2002", locator := "audit P12", relation := "proofTechnique" }
      ] },
    { id := "program-behaviour", concept := "initial-algebras-folds", role := .compatibility
      place := .beside "control-tree-congruence"
        "It says that a finite program is its own behaviour. No budget and no source program is \
        in it."
      title := "A finite program's behaviour as a coalgebra is the program: the chain of its system's unfoldings is equivalent, in finishes and waits under every host, to its constant chain; every signature and finite program; nothing of a budgeted meaning or of the machine"
      pointer := .witness `Effect4.Program.Chain.ofSystem_program_equiv },
    { id := "inhabited-iff-fits", concept := "initial-algebras-folds", role := .decidability
      place := .headline "With no declared type names, the inhabitance test answers yes exactly \
        for the types that have a value in some state."
      title := "The syntactic inhabited fold holds exactly when some world that declares no name has a value that Fits the type"
      pointer := .witness `Effect4.Program.Typed.inhabited_iff_fits
      literature := [
        { work := "TAPL", locator := "§16.1, p. 210", relation := "adaptedResult" }
      ] },
    { id := "cata-eff-congr-on", concept := "initial-algebras-folds", role := .compatibility
      title := "Two signature algebras that agree on what a program reads give the same fold on that program"
      pointer := .witness `Effect4.Program.cata_eff_congr_on },
    { id := "names-parametric", concept := "initial-algebras-folds", role := .fundamentalProperty
      title := "The abstraction theorem of the fold of Store.Val: two algebras that respect a correspondence of handle names, constructor by constructor, give related results on values related up to it; the signature Store.Val only; nothing of the machine's carriers, a store step or a schedule"
      pointer := .witness `Effect4.Store.Names.cata_val_related },
    { id := "addressed-replacement", concept := "initial-algebras-folds", role := .compatibility
      title := "Successful same-sort path replacement reads back, retains the root sort, and restores the original tree"
      pointer := .witness `Effect4.Program.Node.replaceAt_spec },
    { id := "address-composes", concept := "initial-algebras-folds", role := .compatibility
      title := "An address composes from child lenses: the edit (replaceAt_append), node (at_append) and environment (envAt_append) at p ++ q are those at q inside the node at p; nothing of typing, behaviour, or a moved subtree's variable levels and layer-reference targets"
      pointer := .witness `Effect4.Program.Node.replaceAt_append },
    { id := "path-fold-natural", concept := "initial-algebras-folds", role := .compatibility
      title := "A path fold is natural in its base: folding from q ++ r is folding from r with each yield read below q; an operation-keeping map commutes with the fold (foldMapAt_eff_hom); nothing of judgments, tables or refusal locations"
      pointer := .witness `Effect4.Program.foldMapAt_eff_base },
    { id := "checker-base-natural", concept := "initial-algebras-folds", role := .compatibility
      title := "The checker is natural in its base path: checking at q ++ p is checking at p with each refusal moved below q; subtree tables shift the same way (tableAt_rebase); nothing of the verdict's correctness, a definition block's module check, or cost"
      pointer := .witness `Effect4.Program.Checker.check_rebase },
    { id := "operation-data-scoped", concept := "initial-algebras-folds", role := .decidability
      place := .beside "program-refusal-located" "It decides whether one operation is in scope."
      title := "The scope fold decides a perform node: scoped exactly when its operation's own data (the alphabet's ScopedOp) and its request are"
      pointer := .witness `Effect4.Program.Eff.perform_scoped_iff },
    { id := "reference-expansion-complete", concept := "initial-algebras-folds", role := .substitution
      place := .beside "module-check"
        "It says that the expansion before the check always ends with no reference left."
      title := "A program with well-formed layer references expands, at the bound of expandRefs, to a program with no reference site"
      pointer := .witness `Effect4.Program.expanded_refs_nil_of_wf },
    { id := "sketch-conservative", concept := "initial-algebras-folds", role := .compatibility
      place := .beside "sketch-weakening"
        "It adds that a program with no hole is checked the same, refusals included."
      title := "A program whose operations, read service keys and definitions invoked with programs are all in the application's signature is checked the same with any hole table appended after the application's rows, refusals included, at every environment and path (decisions rows 288, 291)"
      pointer := .witness `Effect4.Program.holes_conservative },
    { id := "sketch-weakening", concept := "initial-algebras-folds", role := .weakening
      place := .headline "A program with holes keeps its type when more holes are declared \
        after its own."
      title := "A whole program with holes that the checker admits stays admitted at its type with more holes declared, definition blocks and layer references included; so does each part, and the checker reads the rows of the holes that the program performs and no later row"
      pointer := .witness `Effect4.Program.sketch_weakening },
    { id := "hole-rule", concept := "initial-algebras-folds", role := .compatibility
      title := "A hole row with a unit request and closed, formed columns types its perform at those columns in normal form, in every environment, at any position of the hole table; no rule is added to HasTy"
      pointer := .witness `Effect4.Program.Sketch.hole_hasTy },
    { id := "defs-conservative", concept := "initial-algebras-folds", role := .compatibility
      place := .beside "module-check"
        "It says that a program with no invocation is checked as before the definition block \
        came."
      title := "A program that invokes no definition is checked the same at any definition block's signature, refusals included, at every environment and path, with no service key assumed typed (decisions row 328, G1)"
      pointer := .witness `Effect4.Program.defs_conservative },
    { id := "invocation-rule", concept := "initial-algebras-folds", role := .compatibility
      place := .beside "module-check"
        "It gives the type of one invocation. The proof of the module check does not single it \
        out."
      title := "At a block's signature the invocation of a definition with no parameters has the type of the row it declares, in normal form, at its request's type; no rule is added to HasTy (decisions row 328, G2)"
      pointer := .witness `Effect4.Program.invoke_hasTy },
    { id := "module-check", concept := "initial-algebras-folds", role := .compatibility
      place := .headline "The checker gives a whole program a type exactly when the typing \
        rules do, its definitions included. A layer reference counts as the layer that it names. \
        Each reference must be well formed: it names an earlier layer in its scope, which is \
        no reference and does not contain this one."
      title := "The whole module's check and the module judgment agree at the root (checkModule_sound, checkModule_complete), and the whole-program check gives a type exactly when the layer references are well formed and the judgment derives it on the expansion (decisions row 328, G2)"
      pointer := .witness `Effect4.Program.wholeProgram_typed_iff },
    { id := "module-replacement", concept := "initial-algebras-folds", role := .substitution
      place := .headline "Any program of the same type in the same environment can replace a \
        part of a typed program, and the whole keeps its type. The new part can use host \
        operations that are added to the table. This is for programs with no layer reference, \
        because a reference can lose the layer that it names."
      title := "In a typed whole program, definition blocks included, a program below the root has an environment and a type at the signature of its part, and every program of that type in that environment stands in its place with the whole program keeping its type, under every extension of the typing signature; the environment and the type are existential; nothing of a program with a layer reference, for which the judgment has no rule"
      pointer := .witness `Effect4.Program.moduleHasTy_replace },
    { id := "typed-replacement", concept := "initial-algebras-folds", role := .substitution
      place := .beside "module-replacement"
        "It is the same law for each kind of node and in every environment, for a program with \
        no definition block."
      title := "A typed node splits at an address of a program into an environment and a type of the focus, and every program of that type in that environment, under every extension of the typing signature, stands in the focus's place with the node keeping its type; one statement over the six typing judgments, with no rule added; the environment and the type are existential, and the focus's type is kept exactly (decisions rows 288, 294)"
      pointer := .witness `Effect4.Program.NodeHasTy.replace },
    { id := "focus-function", concept := "initial-algebras-folds", role := .inversion
      title := "The typing rules invert along a path, as a function: at an address of a program in a typed node, the fold of the step function answers the environment of the focus, the checker answers its type there, and the replacement law holds at that pair with no existential; the step has one case for each arm of Node.child, and Checker.check does not change; one answer costs up to one check of the program (decisions rows 292, 296)"
      pointer := .witness `Effect4.Program.NodeHasTy.replace_envAt },
    { id := "address-table", concept := "initial-algebras-folds", role := .compatibility
      place := .beside "source-session-coherent"
        "It says what the address table of one program holds."
      title := "The address table of a program has one entry for each address of a node, and no other (mem_addresses_iff); an entry of a program holds the environment that the step function answers and the checker's answer there; the distinct refusals of the entries start with the located refusal of explain (refusals_head), and the list is empty exactly when the checker admits the program; an entry after a refused sibling is not reached and holds no answer; the table is a specification, and each entry costs up to one check of the program; no law orders the refusals after the head (decisions row 302)"
      pointer := .witness `Effect4.Program.refusals_nil_iff },
    { id := "edit-splices-table", concept := "initial-algebras-folds", role := .preservation
      title := "In a typed program, replacing the focus by a program of its type in its environment splices the address table: only the subtree's segment changes; nothing of type-changing edits, layer references, refused programs or programs with a block"
      pointer := .witness `Effect4.Program.table_splice },
    { id := "edit-session-coherent", concept := "initial-algebras-folds", role := .preservation
      place := .beside "source-session-coherent" "It is the same result for the plain edit session."
      title := "What an edit session shows after an open and any edits is the checker's answer on its sketch, refusals and type, because its table stays the sketch's: a filling (Sketch.table_fill) or omission (Sketch.table_omit) splices where its condition holds, an edit at no address changes nothing, others recompute; nothing of a run or cost (row 334)"
      pointer := .witness `Effect4.Program.EditSession.reached_view },
    { id := "edit-session-undo", concept := "initial-algebras-folds", role := .compatibility
      place := .beside "source-session-undo" "It is the same result for the plain edit session."
      title := "A filling that applies, then the filling that puts back the old sub-program, restores a coherent edit session exactly, its table included: the path lens's get-put (replaceAt_spec) restores the sketch, and coherence the table; nothing of an omission, of two edits at disjoint addresses, or of undoing a run (decisions row 334)"
      pointer := .witness `Effect4.Program.EditSession.feed_undo },
    { id := "edit-repaint-set", concept := "initial-algebras-folds", role := .preservation
      place := .beside "source-session-coherent" "It says which addresses an edit shows again."
      title := "A spliced filling repaints its subtree and nothing else: the addresses shown again are the new subtree's, at the edited address, and every entry of the new table at another address is an entry of the old table; nothing of an omission, of an edit that computes the table again, or of a drawn page (decisions row 334)"
      pointer := .witness `Effect4.Program.EditSession.feed_repaint },
    { id := "module-address-table", concept := "initial-algebras-folds", role := .compatibility
      place := .beside "source-session-coherent"
        "It adds which part each address of the table reads."
      title := "A sketch's refusal list is empty exactly when the sketch checks, and its address table reads each address in its own part, block included; no order of refusals after the head, and no equation with the program's table off a block"
      pointer := .witness `Effect4.Program.Sketch.refusals_nil_iff },
    { id := "module-annotate-table", concept := "initial-algebras-folds", role := .compatibility
      title := "A sketch's address table, computed part by part (Sketch.annotate: the module check's answer at the root, each body's table at its base in its declared request, the main program's table at [1], all at the block's signature), is its table's specification (Sketch.table), refused sketches and mismatched blocks included; nothing of the cost (decisions rows 328, 333 and 334)"
      pointer := .witness `Effect4.Program.Sketch.annotate_eq_table },
    { id := "module-table-splices", concept := "initial-algebras-folds", role := .preservation
      title := "A filling at a sketch's focus below the root, of the focus's type in the focus's environment at the part's signature, splices the whole program's table: the root keeps the module check's answer, the other parts' entries stay, and the edited part's segment is the splice law's, definition blocks included; nothing of an edit at the root, of an edit that changes the type, or of layer references (decisions rows 328, 333 and 334)"
      pointer := .witness `Effect4.Program.Sketch.table_fill },
    { id := "omit-splices-table", concept := "initial-algebras-folds", role := .preservation
      title := "An omission at a typed sketch's focus below the root, whose hole row declares the focus's closed, normal, formed columns, splices the table: the hole's one entry replaces the subtree's segment, because a typed sketch's table stays under a grown hole table (Sketch.table_more_holes); the edit session splices it (decisions row 334)"
      pointer := .witness `Effect4.Program.Sketch.table_omit },
    { id := "module-holes-conservative", concept := "initial-algebras-folds", role := .compatibility
      place := .beside "source-session-coherent" "It covers a sketch that performs no hole."
      title := "A sketch whose whole program performs no hole, each body and the main program read at the block's signature, is checked by the module check as its program, refusals included (Sketch.check_filled_module); the module check is unchanged under an extension of the signature for such a program (checkModule_restrict); nothing of a program that performs a hole (decisions rows 282 and 328)"
      pointer := .witness `Effect4.Program.Sketch.check_filled_module },
    { id := "call-instance-address", concept := "initial-algebras-folds", role := .inversion
      title := "The call instance at an address is the row check's answer: where callAt answers, the node there is a call of the instance's operation, its request has the instance's request type in the address's environment, and the row check at that type answers the instance's two columns; the instance keeps the row's bindings at the request (rowBindings), which instantiate the two columns where the row check answers (checkRow_rowBindings) (nothing about a run's call at that address: no registration records it; decisions row 310)"
      pointer := .witness `Effect4.Program.callAt_rowTy },
    { id := "annotate-table", concept := "initial-algebras-folds", role := .compatibility
      title := "The address table in one traversal: annotate, the checker's seven functions with a record at each node, answers the address table at every program, entry for entry and in its order; each node's checker arm runs once, and a child's environment comes from the answers before it; past a refused read the subtree is not reached, as in the table; no theorem counts the cost, and the left child's entries are copied at each node (decisions rows 302, 324)"
      pointer := .witness `Effect4.Program.annotate_eq_table },
    { id := "term-slot-environment", concept := "initial-algebras-folds", role := .inversion
      place := .beside "source-session-coherent"
        "It gives the environment of the term in each slot."
      title := "On a typed node, the term in each slot whose rule extends the node's environment has a type at the environment that the slot table answers: the test of catchIf, the test, the step and the result of iterate, and an operation's own term at the instance of its parameter; the proof is the inversion of HasTy at the three constructors; it does not say that the environment is the only one, and it says nothing at a refused node (decisions row 302)"
      pointer := .witness `Effect4.Program.hasTy_extSlotEnv },
    { id := "fold-cache-local-agreement", concept := "initial-algebras-folds", role := .compatibility
      place := .beside "program-refusal-located"
        "It makes a cached type fold safe to use. The proofs read the fold itself."
      title := "Every answer a checked type-fold cache holds is cata_ty of the same layer at its source type (check_agreement); prepared caches check (check_produce), so answer gives the fold at every type (answer_eq); nothing of speed, reuse after an edit, typing, or inherited inputs"
      pointer := .witness `Effect4.Program.TyCache.check_agreement },
    { id := "dependency-summary-exact", concept := "initial-algebras-folds", role := .decidability
      place := .beside "source-session-coherent"
        "It is a law of the tools' table of dependencies. No program is in it."
      title := "A distance table that check accepts on a finite graph with cycles reports a label at a node if and only if a directed path from the node reaches a node that seeds the label: each seed and each child's label has an entry, and each entry is a seed or has a child at a smaller distance, one distance per node and label; #axiom_audit checked runs it over the axiom walk's answers and their captured graph (ProofGraph.checkDependencies); nothing of the capture's fidelity to the environment, of a theorem that a node names, or of speed"
      pointer := .witness `Tools.Graph.Summary.check_summary_exact },
    { id := "view-reachability-summary-exact", concept := "initial-algebras-folds", role := .decidability
      place := .beside "source-session-coherent"
        "It is a law of the tools' graph view. No program is in it."
      title := "A flow's distance table that checkReach accepts (every edge's ends below the position bound, and check on the reach graph) reports a target at a source if and only if Flow.Reach leads from the source to the target; an end at or above the bound is refused, never dropped; ReachTable answers directed queries under this law; nothing of a schedule, a layout, a forest or weak connectedness"
      pointer := .witness `Tools.View.Flow.checkReach_exact },
    { id := "references-move", concept := "initial-algebras-folds", role := .preservation
      place := .beside "module-replacement"
        "It moves a part with its layer references. The headline says nothing of references."
      title := "From a well-formed source (below the root, or no block) into a well-formed host with no outside reference into dst, pasting a self-contained subtree with rebased references, below the root, outside module layers, in one scope, keeps layer references well formed; nothing of typing or runs"
      pointer := .witness `Effect4.Program.references_move },
    { id := "source-annotation-agrees", concept := "initial-algebras-folds", role := .compatibility
      title := "A sketch's one-pass table through its layer references is the specification sourceTable: the root holds the check through the references, other addresses the expansion's entry; that check succeeds exactly as typeOfProgram does (Sketch.sourceCheck_toOption); nothing of sketch admission (admitSig) or of a refusal inside a copy (decisions row 373 (7))"
      pointer := .witness `Effect4.Program.Sketch.sourceAnnotate_eq_sourceTable },
    { id := "source-feed-coherent", concept := "initial-algebras-folds", role := .preservation
      title := "A successful feed under any policy keeps a coherent source table coherent; no admission, native execution or progress claim"
      pointer := .witness `Effect4.Program.SourceSession.feed_coherent },
    { id := "source-feed-edit", concept := "initial-algebras-folds", role := .compatibility
      title := "A successful feed keeps the application and records the exact edit; an invalid edit keeps the source, and a valid edit gives its candidate; no admission, native execution or progress claim"
      pointer := .witness `Effect4.Program.SourceSession.feed_keeps },
    { id := "source-feed-draft", concept := "initial-algebras-folds", role := .compatibility
      place := .beside "source-session-coherent" "It says when a draft edit succeeds."
      title := "From a coherent source with no reference fault, a draft feed of any edit whose candidate has none succeeds and agrees with the expanded edit's observation projected to the source; no admission, native execution or progress claim"
      pointer := .witness `Effect4.Program.SourceSession.feed_draft },
    { id := "source-feed-keep-exact", concept := "initial-algebras-folds", role := .compatibility
      title := "A successful keepExact feed of a non-root edit from a coherent source keeps the root type and the type at the edited address, splicing where the whole-expansion guard allows and rechecking elsewhere; no admission, native execution or progress claim"
      pointer := .witness `Effect4.Program.SourceSession.feed_keepExact },
    { id := "source-feed-root", concept := "initial-algebras-folds", role := .compatibility
      title := "Feeding a root edit that has a candidate is the full checked recheck of the module, actual dependency answers included; no admission, native execution or progress claim"
      pointer := .witness `Effect4.Program.SourceSession.feed_root },
    { id := "source-document-coherent", concept := "initial-algebras-folds", role := .preservation
      title := "Every sealed document's session is coherent with its exact source table, with no separate coherence premise; no admission, native execution or progress claim"
      pointer := .witness `Effect4.Program.Doc.coherent },
    { id := "source-session-draft-transport", concept := "initial-algebras-folds", role := .compatibility
      place := .beside "source-session-coherent" "It says that a list of draft edits succeeds."
      title := "For every application, sketch and edit list, replaying the edits as drafts succeeds with the exactly edited sketch and its source table, refusals and root type; no admission, native execution or progress claim"
      pointer := .witness `Effect4.Program.SourceSession.replay_drafts_view },
    { id := "source-document-replay", concept := "initial-algebras-folds", role := .compatibility
      place := .beside "source-session-coherent"
        "It says that a history replays one action at a time."
      title := "Replaying a history with one action appended runs that action through the same interpreter on the replayed history's state; no admission, native execution or progress claim"
      pointer := .witness `Effect4.Program.Doc.step_replay },
    { id := "source-document-atomic", concept := "initial-algebras-folds", role := .compatibility
      place := .beside "source-session-coherent"
        "It says that a refused action changes no document."
      title := "A refused step offers no replacement document, so the caller keeps the original; no admission, native execution or progress claim"
      pointer := .witness `Effect4.Program.Doc.step_refuses },
    { id := "source-document-step", concept := "initial-algebras-folds", role := .preservation
      title := "A successful step from a coherent document keeps its origin and application, appends one action to its history, and stays coherent; no admission, native execution or progress claim"
      pointer := .witness `Effect4.Program.Doc.step_coherent },
    { id := "source-document-commit", concept := "initial-algebras-folds", role := .compatibility
      title := "A successful keepExact or recheck commit from a coherent document gives a positive root type, and keepExact needs and keeps an initially positive root; no admission, native execution or progress claim"
      pointer := .witness `Effect4.Program.Doc.commit_sound },
    { id := "source-document-local-keep", concept := "initial-algebras-folds", role := .compatibility
      place := .beside "source-session-coherent"
        "It says that a commit that keeps types keeps them at its place and at the root."
      title := "A successful keepExact commit of one change at a non-root place of a coherent document keeps the root type and the type at that place; the feed refuses a keepExact edit at a refused root (SourceSession.feed); no admission, native execution or progress claim"
      pointer := .witness `Effect4.Program.Doc.commit_one_keepExact },
    { id := "source-document-single-transport", concept := "initial-algebras-folds", role := .compatibility
      place := .beside "source-session-coherent" "It relates one commit to one edit of the session."
      title := "A successful keepExact or recheck commit of one change at a path gives the old single-edit observation through its exact replacement edit, keepExact requiring an initially positive root; no admission, native execution or progress claim"
      pointer := .witness `Effect4.Program.Doc.commit_single_sound },
    { id := "source-document-revert", concept := "initial-algebras-folds", role := .compatibility
      place := .beside "source-session-coherent" "It covers a revert of the last action."
      title := "An accepted action followed at once by a revert of its selected entry restores the prior program and keeps the appended hole rows; no admission, native execution or progress claim"
      pointer := .witness `Effect4.Program.Doc.revert_program },
    { id := "kept-fill-reference", concept := "initial-algebras-folds", role := .compatibility
      title := "For a coherent source with a typed root, at a non-root address, keepExact certification of a fill equals the old certification when neither base nor filling has references; no admission, native execution or progress claim"
      pointer := .witness `Effect4.Program.kept_eq_certified },
    { id := "pending-fill-construction", concept := "initial-algebras-folds", role := .preservation
      place := .beside "source-session-coherent"
        "It says that a set of pending fills has no conflict."
      title := "Every sealed pending fill set has conflict-free entries, incomparable at distinct addresses, each certified by the anchor's keepExact feed (FillSet.wellFormed; FillSet.add_wf reads it at add's result); no admission, native execution or progress claim"
      pointer := .witness `Effect4.Program.FillSet.add_wf },
    { id := "pending-fill-publication", concept := "initial-algebras-folds", role := .compatibility
      place := .beside "source-session-coherent"
        "It says that publishing the pending fills gives the sketch that the older route gives."
      title := "A successful publication stepped at its coherent anchor, with a positive reference-free base and reference-free entries, gives the sketch the old materialization gives; no admission, native execution or progress claim"
      pointer := .witness `Effect4.Program.FillSet.publish_eq_materialize },
    { id := "source-session-coherent", concept := "initial-algebras-folds", role := .preservation
      place := .headline "An open document shows the table, the refusals and the type that the \
        checker gives its source."
      title := "Every sealed document shows its exact source table, refusals and root type, with no separate coherence premise; no native execution, progress or cost claim"
      pointer := .witness `Effect4.Program.SourceSession.reached_view },
    { id := "source-session-undo", concept := "initial-algebras-folds", role := .compatibility
      place := .headline "Take an editing session of a program, with drafts accepted. Replace \
        one part of the program by another program, and then put the old part back. The session \
        is then exactly the one from before. This does not cover a part that is replaced by a \
        new hole, because the hole stays declared."
      title := "A draft filling of a sketch as written, then the draft filling that puts back the old sub-program, restores a coherent source session exactly; nothing of an omission, of other feed policies, or of undoing a run (decisions row 373 (7))"
      pointer := .witness `Effect4.Program.SourceSession.feed_undo },
    { id := "control-tree-congruence", concept := "initial-algebras-folds", role := .compatibility
      place := .headline "A part of a program can be exchanged for a part with the same control \
        tree, and the whole keeps its control tree. This is no claim about runs: a layer reference \
        can then name another layer, and the result can change. The part must not lie inside a \
        layer or a generator statement."
      title := "Equality of control trees is a congruence: exchange, at an address, one part of a program for a part with the same control tree, and the whole keeps its control tree; every row table, program and address whose parents are programs, program lists or fiber actions, a definition body included; nothing under a layer or a generator statement, and nothing of types or of runs: a layer reference is a path into the program's text, which the tree does not hold, so an exchange can change what it names (E4-DEN-CE-007), and a yield follows from the count of the operations (E4-DEN-CE-008)"
      pointer := .witness `Effect4.Program.Control.SameTree.replaceAt },
    -- 8. context-requirements
    { id := "layer-provide-assoc-conditional", concept := "context-requirements", role := .compatibility
      place := .beside "provide-discharges" "It adds when two provisions can be regrouped."
      title := "Provide associates when keys read from the inner layer remain provided by the middle or required by the inner"
      pointer := .witness `Effect4.Program.provide_assoc_conditional },
    { id := "layer-provide-tensor-interchange", concept := "context-requirements", role := .compatibility
      place := .beside "provide-discharges" "It adds when provision and merge can be exchanged."
      title := "Provide interchanges with merge when each upper layer requires only keys its own lower layer gives: (a merge b) provide (c merge d) is (a provide c) merge (b provide d)"
      pointer := .witness `Effect4.Program.provide_tensor_interchange },
    { id := "satisfies-empty", concept := "context-requirements", role := .compatibility
      title := "The empty requirement is satisfied by every context"
      pointer := .witness `Effect4.Machine.Env.Context.satisfies_empty
      literature := [
        { work := "PetricekOrchardMycroft2014", locator := "audit C8", relation := "analogy" }
      ] },
    { id := "satisfies-single", concept := "context-requirements", role := .inversion
      place := .beside "provide-discharges" "It reads a requirement of one service."
      title := "A singleton requirement is satisfied iff the key is present in the context"
      pointer := .witness `Effect4.Machine.Env.Context.satisfies_single },
    { id := "satisfies-union", concept := "context-requirements", role := .compatibility
      title := "A context satisfies a union of requirements exactly when it satisfies each part"
      pointer := .witness `Effect4.Machine.Env.Context.satisfies_union },
    { id := "satisfies-weaken", concept := "context-requirements", role := .weakening
      title := "A context that satisfies a requirement row satisfies every row included in it"
      pointer := .witness `Effect4.Machine.Env.Context.satisfies_weaken },
    { id := "emission-requirements-complete", concept := "context-requirements", role := .compatibility
      place := .beside "module-defs-round-trip"
        "It says that the main declaration carries the whole type of the program."
      title := "A checked emission's main declaration carries its answer, error and complete requirement row"
      pointer := .witness `Effect4.Codegen.ModuleEmission.annotation_complete },
    { id := "provide-discharges", concept := "context-requirements", role := .preservation
      place := .headline "In the typing of layers, providing a layer removes each service that it \
        gives from the requirements, unless the layer requires that service itself."
      title := "Providing a layer removes from the requirement row every key the layer outputs and does not itself require"
      pointer := .witness `Effect4.Program.Provision.LayerTy.provide_discharges
      literature := [
        { work := "Leijen2014", locator := "audit P22", relation := "adaptedResult" }
      ] },
    { id := "provide-closed", concept := "context-requirements", role := .fundamentalProperty
      place := .beside "provide-discharges"
        "It is the case in which the provided layer covers every requirement."
      title := "Providing a closed layer whose outputs cover every requirement gives a closed result"
      pointer := .witness `Effect4.Program.Provision.LayerTy.provide_closed },
    { id := "build-total", concept := "context-requirements", role := .progress
      place := .beside "provide-discharges"
        "It says that a typed layer builds, in the specification of a build. No theorem connects \
        a layer to a run yet."
      title := "Build totality: under a typed leaf semantics, a layer the checker types builds under every context satisfying its requirement row, and the built context satisfies its output row (restored, decisions row 147)"
      pointer := .witness `Effect4.Program.Provision.build_total },
    { id := "fresh-layer-map-isolated", concept := "context-requirements", role := .preservation
      place := .beside "provide-discharges"
        "It says that a fresh memo map shares nothing. No theorem connects it to a provided layer \
        yet."
      title := "Store steps that run through a fresh memo map leave it isolated: an entry that its region reads has its owner in that region, and every earlier map is unchanged; nothing of a program-level provideLayer that selects another map (DI-71)"
      pointer := .witness `Effect4.Program.LayerSharing.fresh_never_shares },
    -- 9. host-session-protocol
    { id := "checker-ask-value", concept := "host-session-protocol", role := .compatibility
      title := "Every certified oracle's ask returns exactly the uncached checker's verdict, and semantic traces hold answers, not invocation counts; no admission, native execution or progress claim"
      pointer := .witness `Effect4.Program.Check.Checked.ask_value },
    { id := "checker-oracle-agrees", concept := "host-session-protocol", role := .compatibility
      title := "Every certified checker oracle is the uncached checker, so no arbitrary native callback or forged package passes as an oracle"
      pointer := .witness `Effect4.Program.Check.Oracle.eq_uncached },
    { id := "handler-fit-protocol", concept := "host-session-protocol", role := .compatibility
      place := .beside "provide-discharges"
        "It says that equal handler interfaces give equal protocols. It is about the services of \
        a host."
      title := "Equal successful handler interfaces give equal session protocol rows"
      pointer := .witness `Effect4.Program.Handler.rows_of_interface },
    { id := "handler-fit-imposed", concept := "host-session-protocol", role := .compatibility
      place := .beside "provide-discharges"
        "It says that imposed blocks keep the interface of each service."
      title := "Imposed blocks keep the interface of every successfully constructed application service"
      pointer := .witness `Effect4.Program.Handler.interface_imposed },
    { id := "imposed-wrap-tensor", concept := "host-session-protocol", role := .compatibility
      place := .beside "provide-discharges" "It gives the interface of two joined applications."
      title := "Two applications with the same declarations: the joined service, under any imposed blocks, has the two interfaces in order, when all three constructions succeed; no premise on entry names or wrappers; nothing of clause behaviour, state translation, build or host execution"
      pointer := .witness `Effect4.Program.wrap_tensor },
    { id := "run-admitted-history", concept := "host-session-protocol", role := .compatibility
      title := "Every reached recorded run has its built program's call table and a history of session-admitted native decisions, at its compile budget; no progress or outside-host claim"
      pointer := .witness `Effect4.Run.reached_history },
    { id := "keys-once", concept := "host-session-protocol", role := .preservation
      place := .headline "A run accepts at most one binding, one reply and one application for \
        each key of a host call, and it never applies a retired key. A refused second reply can \
        still stand in its record."
      title := "A reached run binds, submits and applies each key at most once, and applies no retired key"
      pointer := .witness `Effect4.Run.session_keys_once },
    { id := "performed-rows", concept := "host-session-protocol", role := .preservation
      place := .beside "replay-at-call-instance"
        "It ties each held request to an operation that the program's text performs."
      title := "In a recorded, funded run, the operation of each held host request is the operation of some perform node that HeapSites.performSites lists for the run's program (every built program and table; it does not tie the site to the request's origin or request term; nothing of which sites a run reaches, the checked instance or the expansion of layer references)"
      pointer := .witness `Effect4.Run.request_performed },
    { id := "allows-answer", concept := "host-session-protocol", role := .preservation
      title := "Answering an async request is an allowed transition from awaitingAsync"
      pointer := .witness `Effect4.Run.allows_answer
      literature := [
        { work := "Wadler2012", locator := "audit P35", relation := "adaptedResult" }
      ] },
    { id := "reply-commute", concept := "host-session-protocol", role := .compatibility
      place := .beside "keys-once"
        "It adds that two replies with different keys can be submitted in either order."
      title := "Two host replies with distinct keys, each accepted by submit at the same session, commute in session submission; receipt and storage only, not continuation execution"
      pointer := .witness `Effect4.Api.HostSession.reply_commute
      literature := [
        { work := "LynchVaandrager1995", locator := "audit C4", relation := "analogy" }
      ] },
    { id := "session-success-prepared-membership", concept := "host-session-protocol", role := .preservation
      title := "On a machine that is not stuck, a session-accepted successful reply prepares a result on its selected row, a member when that row's answer column is shape-decided, or it is admitted at its call's checked instance (InstanceSuccess; decisions row 323)"
      pointer := .witness `Effect4.Api.HostSession.preflight_success_prepared_fits },
    { id := "reply-at-call-instance", concept := "host-session-protocol", role := .preservation
      title := "On a machine that is not stuck, a success admitted at its call's checked instance, at a row allocating nothing, is a handle-free member of the instance's answer column, prepared unchanged; an admitted failure holds no reserved defect (instance_failure_reservedFree); call addresses: reached_callInstance, and origin_addresses_call for recorded, funded runs; layer expansion keeping them is open (rows 183, 323)"
      pointer := .witness `Effect4.Program.instance_prepared_success },
    { id := "tool-serve-appends", concept := "host-session-protocol", role := .compatibility
      title := "An accepted tool action appends itself to the transcript; no native execution, rollback of external effects or host progress claim"
      pointer := .witness `Effect4.Tool.serve_appends },
    { id := "tool-serve-refuses", concept := "host-session-protocol", role := .preservation
      place := .beside "workspace-load-own"
        "It says that a refused request leaves the state as it was."
      title := "A refused tool request leaves the whole state unchanged; no native execution, rollback of external effects or host progress claim"
      pointer := .witness `Effect4.Tool.serve_refuses },
    { id := "tool-serve-query", concept := "host-session-protocol", role := .preservation
      place := .beside "workspace-load-own" "It says that a query leaves the state as it was."
      title := "Every tool query, dry runs included, leaves the whole state unchanged; no native execution, rollback of external effects or host progress claim"
      pointer := .witness `Effect4.Tool.serve_query },
    { id := "tool-serve-transparent", concept := "host-session-protocol", role := .compatibility
      place := .beside "workspace-load-own" "It says that the cache changes no answer."
      title := "Serving through any certified oracle is serving uncached, checked trace included; no native execution, rollback of external effects or host progress claim"
      pointer := .witness `Effect4.Tool.serve_transparent },
    { id := "tool-transcript-replays", concept := "host-session-protocol", role := .compatibility
      place := .beside "workspace-load-own"
        "It rebuilds a state from its transcript, with no store."
      title := "A tool state's transcript replays from the empty state to its raw state; no native execution, rollback of external effects or host progress claim"
      pointer := .witness `Effect4.Tool.transcript_replays },
    { id := "tool-serve-answers", concept := "host-session-protocol", role := .compatibility
      place := .beside "workspace-load-own" "It pairs each reply with its request."
      title := "Every reply that serve gives pairs with its request; no exact JSON decoding, native driver or host progress claim"
      pointer := .witness `Effect4.Tool.serve_answers },
    { id := "workspace-load-own", concept := "host-session-protocol", role := .compatibility
      place := .headline "After the workspace commits an action, loading the new head gives the \
        state that the action reached."
      title := "After an exchange commits an accepted action, loading the reported head gives the state that serve reaches from the resolved base; no repeated host effect, host progress or hash injectivity claim"
      pointer := .witness `Effect4.Tool.Exchange.load_own },
    { id := "workspace-commits-once", concept := "host-session-protocol", role := .compatibility
      place := .beside "workspace-load-own" "It counts the transactions of one action."
      title := "An accepted action commits one transaction whose last node is its workspace entry and whose one root move publishes that entry; no host acknowledgement or exactly-once host effect claim"
      pointer := .witness `Effect4.Tool.Exchange.apply_commits_once },
    { id := "workspace-refuses", concept := "host-session-protocol", role := .preservation
      place := .beside "workspace-load-own"
        "It covers a query and a refused request, which commit nothing."
      title := "A query or a refused request leaves the store it was given unchanged; no IO rollback claim"
      pointer := .witness `Effect4.Tool.Exchange.apply_refuses },
    { id := "built-admission-exact", concept := "host-session-protocol", role := .compatibility
      place := .beside "program-refusal-located"
        "It says that packing a program for an application only runs program admission. A build \
        from an author's module can also fail earlier."
      title := "Building from a sketch refuses exactly with the full program-admission refusal at the application extended by the sketch's hole rows, and building from a program exactly at the recorded application (Built.ofProgram_error_iff); no native forgery, host execution or progress claim"
      pointer := .witness `Effect4.Api.Built.ofSketch_error_iff },
    { id := "service-session-checked", concept := "host-session-protocol", role := .compatibility
      title := "A service session succeeds exactly when construction and full admission succeed and the signature types every service key the result requires; no host progress or transport support claim (R6 and R13)"
      pointer := .witness `Effect4.Api.Built.session_ok_iff },
    { id := "service-session-retains", concept := "host-session-protocol", role := .compatibility
      place := .beside "live-session-persists"
        "It says what a service session keeps from its application. No record is in it."
      title := "Successful service-session construction retains declarations, bodies, layers and signature declarations, appends rows, and replaces only the main program; no equality of old and new main behaviour (R6 and R13)"
      pointer := .witness `Effect4.Api.Built.session_retains },
    { id := "queue-reactor", concept := "host-session-protocol", role := .compatibility
      place := .beside "rows-loop-driver" "It gives the laws of one host, a queue of replies."
      title := "The queue's `next` answers the head request without consuming it, and a reply row consumes a pending request; Reactor.tensor_left and Reactor.tensor_right retain the other state component (R6 and R13). No general client agreement or host progress."
      pointer := .witness `Effect4.Run.Reactor.queue_spec },
    { id := "live-session-persists", concept := "host-session-protocol", role := .compatibility
      place := .headline "The saved record of a live run restores to the same run."
      title := "Restoring a live session's own saved record gives back its exact run, after full admission and ordered journal replay, keeping recorded row spellings and empty session names; no repeated host effects or host reconnection claim"
      pointer := .witness `Effect4.LiveRecord.restore_save },
    { id := "block-call-instance", concept := "host-session-protocol", role := .preservation
      place := .beside "replay-at-call-instance"
        "It says that each call of a checked program has an instance to check against."
      title := "On a program that the module check admits, the call instance answers at every call, with the call's operation: in a definition's body at the block's signature and its declared request, in a block's main program at the block's signature, and in a program with no block (programCallAt over Eff.partAt); the session's call table is its lookup, and HostSession.instanceAt_complete supplies an instance at each call of an admitted program; Run.reached_callInstance reads that table in a reached run; it does not say that the expansion of layer references keeps a call at its address, nor anything of a run (decisions rows 323, 328, 333)"
      pointer := .witness `Effect4.Program.checkModule_programCallAt },
    { id := "session-failure-shape-free", concept := "host-session-protocol", role := .preservation
      title := "A failing reply that the session accepts carries no reserved defect (`badName`, `notImplemented`)"
      pointer := .witness `Effect4.Api.HostSession.preflight_failure_reservedFree
      contestedBy := ["E4-HOST-CE-008"] },
    { id := "frontier-awaithost", concept := "host-session-protocol", role := .inversion
      title := "Machine awaitingAsync state matches frontier awaitHost reasons"
      pointer := .witness `Effect4.Api.observe_awaitingAsync_iff },
    { id := "host-progress", concept := "host-session-protocol", role := .progress
      title := "Host session progress under external answers"
      pointer := .assumed "docs/core/host-boundary.md" "Host session progress is subject to external driver execution; outside closed runtime" },
    { id := "rows-loop-frontier", concept := "host-session-protocol", role := .simulation
      place := .beside "rows-loop-frontier-host"
        "It is the same wait with the recorded replies as the host."
      title := "In a funded, at-rest, host-driven recorded run of a LoopedDataRows program (no second premise LoopedRows), every waited call is a host row, and past a budget bound the meaning under the reply tape waits there with the stores; a wait is no failure; no progress claim; nothing of forks, scopes or interruptions"
      pointer := .witness `Effect4.Run.rows_loop_frontier },
    { id := "rows-loop-frontier-host", concept := "host-session-protocol", role := .simulation
      place := .headline "Take a host-driven run of a basic program that ends at a call. Take a \
        host that gives the answers of the run and leaves this call unanswered. The meaning of \
        the program under this host then waits at the same call, with the same stores."
      title := "In a funded, at-rest, host-driven recorded run of a BlockRows program (a definition block at the root, or a plain program), under any host whose answers are the run's and which leaves the waited call unanswered, past a budget bound the meaning waits at that call with the machine's stores and the host where the answers left it; the host's silence is a premise; nothing of a clock step or an interruption (rows_loop_frontier_host is its form on LoopedDataRows)"
      pointer := .witness `Effect4.Run.h9_frontier_blocks },
    { id := "rows-divergence-adequate", concept := "host-session-protocol", role := .adequacy
      place := .beside "rows-loop-driver"
        "It is a planned goal about runs that never end. The headline is about runs that exit."
      title := "On the row fragment with loops, a program whose driven run, at every budget and round count, neither exits nor waits on a call has a diverging chain under the reactor; a reactor inside the envelope; a planned goal; it establishes no progress and no fairness"
      pointer := .witness `Effect4.Run.rows_divergence_adequate },
    { id := "replay-at-call-instance", concept := "host-session-protocol", role := .preservation
      place := .headline "Each host reply that a run applied had passed the session's check of \
        its own call at that moment."
      title := "At an applied row of a live run, the session held the reply and preflight admitted it, at instanceAt on the program; a success is PreparedSuccess (membership only for a shape-decided answer column) or a member of the call's checked instance; a failure holds no shape defect; nothing of progress (decisions rows 98, 373 (8))"
      pointer := .witness `Effect4.Live.replay_at_call_instance },
    { id := "run-conforms-postcondition", concept := "host-session-protocol", role := .adequacy
      place := .beside "rows-block-host"
        "It carries a postcondition of the meaning to a run that keeps its host's promises."
      title := "A reached, funded, at-rest, host-driven BlockRows run that conforms to the declared row protocols, and whose root exited, meets every postcondition that the finished leaves of its budgeted meaning satisfy under them at every budget; nothing of non-conforming runs or of the protocols' demands (on StraightRows, with no budget: conforms_sat)"
      pointer := .witness `Effect4.Run.conforms_sat_blocks },
    -- 10. translation-simulation
    { id := "recorded-call-tree-prefix", concept := "translation-simulation", role := .inversion
      place := .beside "rows-loop-frontier-host"
        "It places each recorded call in the call tree, for a program with no loop and no \
        handler."
      title := "Each recorded call binding on a reached run of an external-only StraightRows program without cause handlers, with concrete replies, names a wait in the admitted call tree, using replies submitted in that run; arbitrary command budget, no progress"
      pointer := .witness `Effect4.Run.CallTree.bound_in_tree },
    { id := "run-eq-meaning", concept := "translation-simulation", role := .simulation
      place := .headline "Take a program built only from pure steps, failures, sequencing, \
        branches, catchCause, matchCause, onExit and store operations that do not wait. At every \
        budget past a bound that its text gives, it finishes with its meaning's exit and stores."
      title := "On the Straight fragment, frame machine execution with fuel at least depth e and 2 * steps e + 6 finishes with the denotational meaning's exit and stores"
      pointer := .witness `Effect4.Program.Agreement.run_eq_meaning
      literature := [
        { work := "Leroy2009", locator := "audit C10", relation := "analogy" }
      ] },
    { id := "loop-agreement", concept := "translation-simulation", role := .simulation
      place := .headline "Take a program built only from pure steps, failures, sequencing, \
        branches, loops, catchCause, matchCause, onExit and store operations that do not wait. Let \
        its meaning have an exit. At every budget past some bound, it finishes with that exit and \
        the meaning's stores."
      title := "Every program in the loop-bearing fragment Looped satisfies loop agreement"
      pointer := .witness `Effect4.Program.Agreement.loopAgreement },
    { id := "block-handler-monotone", concept := "translation-simulation", role := .monotonicity
      title := "A block's meaning refines when the call budget grows by one and the parameters approximate pointwise at every context, mask flag and request"
      pointer := .witness `Effect4.Program.Denote.denoteBlockB_approx },
    { id := "block-handler-unfolds", concept := "translation-simulation", role := .compatibility
      place := .beside "rows-block-host"
        "It gives the meaning of one invocation from its body. It speaks of the meaning alone."
      title := "At a fixed host, context, mask flag, request and stores, an invocation converges to an exit exactly when its body, given the argument trees at the caller's budget, converges to that exit"
      pointer := .witness `Effect4.Program.Denote.invoke_unfolds_at_limitB
      literature := [
        { work := "XiaEtAl2020", locator := "audit P37, section 4.2", relation := "analogy" }
      ] },
    { id := "run-eq-ref", concept := "translation-simulation", role := .simulation
      place := .beside "funded-run-replay"
        "It relates the machine and the reference machine with no host table, at every tape."
      title := "Frame machine replay matches term reference replay at empty host table"
      pointer := .witness `Effect4.Program.Sched.run_eq_ref
      literature := [
        { work := "LynchVaandrager1995", locator := "audit C4", relation := "proofTechnique" }
      ] },
    { id := "profile-plus-exact", concept := "translation-simulation", role := .compatibility
      place := .beside "decode-iff"
        "It is a bounded addition that states what a target must do. No run and no generated \
        code uses it."
      title := "The checked integer addition answers exactly when the reference addition answers inside the profile, for two arguments inside it: it refuses outside (DI-56; multiplication is profile-mul-exact); the bound is ProfileData.admitsNat, and a profile with none refuses no sum; nothing about the OCaml row or the TypeScript helper, trusted rows run by controls (decisions rows 108 and 321)"
      pointer := .witness `Effect4.Program.intAddIn_eq_some_iff },
    { id := "profile-mul-exact", concept := "translation-simulation", role := .compatibility
      place := .beside "decode-iff"
        "It is a bounded multiplication that states what a target must do. No run uses it."
      title := "The checked natural multiplication answers exactly for the represented atom product inside the profile's bound (ProfileData.admitsNat); target rows remain trusted implementations with finite controls (DI-56)"
      pointer := .witness `Effect4.Program.mulIn_eq_some_iff },
    { id := "profile-support-located", concept := "translation-simulation", role := .decidability
      place := .beside "decode-iff"
        "It says when every number of a value or of a program is inside the number profile."
      title := "Profile support's located refusal is complete against its judgment: a value's refusal is absent exactly when every number of its tree is inside the profile's bound (ProfileData.supports), and a program's exactly when every literal of the literal fold is (literalRefusal_eq_none_iff, beside it); one Lean judgment, its bound ProfileData's, lowered at the engine's and the kit's ingress; nothing of which face reads a supported value, nor of arithmetic inside a run, which the OCaml face computes exactly since M4 (DI-56; decisions rows 108 and 417 (1); M2)"
      pointer := .witness `Effect4.Program.ProfileData.valueRefusal_eq_none_iff },
    { id := "rows-denotation-straight", concept := "translation-simulation", role := .compatibility
      title := "The call tree over the stores and the host rows extends denote: on Straight it is denote's tree injected on the left of the coproduct (DI-69; the fragment StraightRows admits catchIf, decisions row 310)"
      pointer := .witness `Effect4.Program.Denote.denoteRows_straight },
    { id := "rows-denotation-append", concept := "translation-simulation", role := .compatibility
      place := .beside "rows-loop-driver"
        "It says that more host rows change no meaning, for a program with no loop."
      title := "C2 of DB-01 for host rows, on StraightRows: the meaning of an old program under a host of an appended row table is its meaning under that host restricted to its own rows (nothing outside the fragment, where C2 stays operational; decisions row 310)"
      pointer := .witness `Effect4.Program.Denote.meaningUnder_append },
    { id := "rows-denotation-reference", concept := "translation-simulation", role := .compatibility
      place := .beside "funded-run-replay"
        "It reads the reference machine's term as the call tree, for a program with no loop."
      title := "The reference machine's term of a StraightRows program, its control markers erased, is the program's call tree read into the reference machine's signature, when the compile budget covers the program's depth (a step of rows-denotation-session on the reference route; decisions row 310)"
      pointer := .witness `Effect4.Program.Sched.denoteR_straightRows },
    { id := "run-eq-ref-table", concept := "translation-simulation", role := .simulation
      title := "The frame machine and the reference machine agree at every row table: on every program, decision tape and pair of budgets, the same class and the same observation obs (no premise on the tape; a host answer reaches either machine only as a decision, DI-23; nothing of reply admission, reply typing, a host's conformance or the session's ledger; DI-57, decisions rows 310 and 314)"
      pointer := .witness `Effect4.Program.Sched.run_eq_ref_table },
    { id := "session-eq-ref", concept := "translation-simulation", role := .simulation
      place := .beside "funded-run-replay"
        "It says that a recorded run is also a replay on the reference machine."
      title := "A session's reading is the reference machine's replay of the run's own tape: for a recorded, funded run, the same class and the same observation (proved by session_eq_ref_of_raw from run_eq_ref_table; nothing about a run with a stopped row, the session's ledger or reply admission; DI-57, decisions rows 310 and 314)"
      pointer := .witness `Effect4.Run.session_eq_ref },
    { id := "rows-denotation-session", concept := "translation-simulation", role := .simulation
      title := "The meaning of a StraightRows program under a run's reply tape is the root's exit with the stores, or the frontier: for a recorded run that is funded, at rest and driven by a host (one fiber; nothing about an interruption, a clock step or a handle row; DI-69, decisions row 310)"
      pointer := .witness `Effect4.Run.denoteRows_eq_session },
    { id := "rows-denotation-host", concept := "translation-simulation", role := .simulation
      title := "For a funded, at-rest, host-driven, finished StraightRows run, any host answering as the run did runs the call tree to the root's exit and stores, ending where the answers left it; one fiber; no progress claim; nothing of pending calls, interruptions, clock steps or handle rows"
      pointer := .witness `Effect4.Run.denoteRows_eq_session_host },
    { id := "rows-loop-session", concept := "translation-simulation", role := .simulation
      title := "For a funded, at-rest, host-driven recorded run of a LoopedDataRows program (no second premise LoopedRows), past a budget bound the budgeted meaning under the run's reply tape gives the root's exit with the stores, or none; one fiber; a budget cut is no failure; nothing of waits, scopes, handles, forks or interruptions"
      pointer := .witness `Effect4.Run.h8_loopedRows },
    { id := "rows-loop-host", concept := "translation-simulation", role := .simulation
      title := "For a funded, at-rest, host-driven, finished recorded run of a LoopedDataRows program (no second premise LoopedRows; the instance of rows-block-host at a program with no block), any host whose answers are the run's gives, past a budget bound, the root's exit with the stores and ends where the answers left it; no progress claim; nothing of a run stopped at a call"
      pointer := .witness `Effect4.Run.denoteRowsB_eq_session_host },
    { id := "rows-block-host", concept := "translation-simulation", role := .simulation
      place := .headline "Take a host-driven run of a basic program that ends at an exit. The \
        meaning of the program under a host that gives the same answers then has the same exit, \
        the same stores and the same last state of the host."
      title := "H9 on BlockRows, a definition block at the root or a plain program: a reached, funded, at-rest, host-driven BlockRows run already has a root exit. Under matching host answers, its budgeted meaning eventually has that exit, stores and host state. BlockRows admits the masks, a restore site and the read of the mask flag. One fiber, with an empty initial context and not masked; nothing of an interruption; no progress claim. Context admission and scheduler generalization remain planned (decisions row 379)."
      pointer := .witness `Effect4.Run.h9_blocks },
    { id := "rows-loop-driver", concept := "translation-simulation", role := .simulation
      place := .headline "Let the project's driver run a basic program against a host whose \
        answers are admitted. The driver only starts the program, answers its calls and flushes \
        its queue. If no budget cuts the run and it comes to rest at an exit, its exit, its \
        stores and the state of the host are those of the program's meaning."
      title := "H9 at the driver: open a BlockRows program (a definition block at the root, or a plain program), evaluate its root and drive it with a reactor inside the envelope (Run.runWith); when the run is funded, at rest and its root exited, past a budget bound the reactor read as a host runs the budgeted meaning to the root's exit with the stores and ends at the drive's state (no progress claim; runWith_denotesB is its form on LoopedDataRows, the host-meaning widening, Q9)"
      pointer := .witness `Effect4.Run.runWith_denotes_blocks },
    { id := "call-chain-outcome", concept := "translation-simulation", role := .compatibility
      place := .beside "rows-loop-frontier-host"
        "It says that a wait is no divergence, for call chains alone."
      title := "A call chain that waits under a host from a start state does not diverge there: a frontier is no divergence; every signature, host, start state and chain; the exclusions of a finish are separate theorems (Chain.Finishes.not_diverges, Chain.Finishes.not_waits); nothing of the machine, and no progress"
      pointer := .witness `Effect4.Program.Chain.Waits.not_diverges },
    { id := "rows-loop-straight", concept := "translation-simulation", role := .compatibility
      title := "The budgeted row meaning extends the row meaning: on StraightRows it is denoteRows finished, at every budget (the host-meaning widening, Q1)"
      pointer := .witness `Effect4.Program.Denote.denoteRowsB_straight },
    { id := "rows-loop-looped", concept := "translation-simulation", role := .compatibility
      place := .beside "rows-loop-driver"
        "It says that the meaning with host calls extends the meaning with loops."
      title := "The budgeted row meaning extends the loop meaning: on Looped it is denoteB injected on the left of the coproduct, at the same budget (the host-meaning widening, Q1)"
      pointer := .witness `Effect4.Program.Denote.denoteRowsB_looped },
    { id := "call-chain-equivalence", concept := "translation-simulation", role := .compatibility
      place := .beside "control-tree-runs"
        "It applies the definition of equivalent call chains at one host. The headline gives \
        equal runs from equal control trees."
      title := "Two programs of the row fragment with loops that are equivalent at a row table (EffEquiv, which holds its fragment, at every environment) finish alike under every row host: one reaches an exit, stores and host state at some budget exactly when the other does; nothing of a program outside the fragment (E4-DEN-CE-006), of equal budgets, of waits (Chain.Equiv.waits_iff states them) or of the machine"
      pointer := .witness `Effect4.Program.EffEquiv.hostRunB_iff },
    { id := "control-tree-blocks", concept := "translation-simulation", role := .simulation
      title := "The control tree of a program, read at one fiber with the definitions at its head, is its block meaning on BlockRows, a definition block at the root or a plain program: at every row table, budget, context, mask flag and environment; the block meaning of each part is that reading by definition (denoteBlockB, over flat), so the claim is about where the definitions come from; a mask runs its body at its flag, a finalizer runs masked and the getter answers the flag; a scope, a layer, a generator and a second fiber read as a cut there, never as an exit; nothing of a machine by itself"
      pointer := .witness `Effect4.Program.Control.flatProgram_treeOf },
    { id := "control-tree-runs", concept := "translation-simulation", role := .simulation
      place := .headline "Take two basic programs with one control tree, and a host-driven run \
        of each that ends at an exit. If one host answers both runs from one state, they have \
        the same exit, the same stores and the same last state of the host."
      title := "Two programs with one control tree have equal completed runs: on BlockRows (a definition block at the root, or a plain program), at one row table, for reached, funded, at-rest, host-driven runs that one host answers from one state, the exits, the final stores and the final host states are equal; the budgets and the host-driven tapes are free; nothing of an interruption or a clock step (E4-DEN-CE-008), no claim that a run completes, and nothing of a scoped region, a layer or a second fiber; BlockRows admits masks (a mask is transparent around a program that reads no flag (denoteBlockB_mask), and transparency can fail around one that reads it, E4-DEN-CE-010)"
      pointer := .witness `Effect4.Program.Control.SameTree.completed_blocks },
    { id := "run-tree-meaning", concept := "translation-simulation", role := .simulation
      place := .beside "rows-block-host"
        "It says that the call tree of the tools is the meaning. No run of the machine is in it."
      title := "The call tree ofProgram, which the tools run and whose lowering the native kit runs, is the budgeted meaning's: on the row fragment with loops (LoopedRows) it is denoteRowsB node for node, at every row table and budget; nothing of a generator, a definition block, a call, a service or a context region, of the lowering, or of the machine"
      pointer := .witness `Effect4.Run.Tree.ofProgram_eq_denoteRowsB },
    { id := "run-tree-extends", concept := "translation-simulation", role := .preservation
      place := .beside "rows-block-host"
        "It says that a larger budget only extends the call tree of the tools."
      title := "A larger budget only extends the call tree, for every program and row table: cuts grow into more tree and nothing else changes, so an answer that is not a cut is the answer at every larger budget (settle_sound); no budget is said to suffice"
      pointer := .witness `Effect4.Run.Tree.ofProgram_approx },
    { id := "rows-denotation-driver", concept := "translation-simulation", role := .simulation
      place := .beside "rows-loop-driver"
        "It is the case with no loop, with no bound on the budget of the meaning."
      title := "If a reactor inside the envelope drives a StraightRows program to a funded, at-rest exit, the reactor read as a host runs the call tree to that exit and stores, ending at the drive's state; one fiber; no claim that the drive finishes, suffices or is funded"
      pointer := .witness `Effect4.Run.runWith_denotes },
    { id := "m7-route", concept := "translation-simulation", role := .fundamentalProperty
      title := "From the hypotheses M5 (the typed load) and M6 (every decision keeps typing), runs on M7Fragment (lawful, checked, closed requirement row, empty row table, answer-free tape) have typed exits and typed stores and never halt"
      pointer := .witness `Effect4.Program.Typed.m7_of_ledger
      literature := [
        { work := "WrightFelleisen1994", locator := "audit P36", relation := "analogy" }
      ] },
    { id := "m7-proved", concept := "translation-simulation", role := .adequacy
      place := .beside "m7-admitted"
        "It starts from a typed source and not from admission. It gives one choice of types for \
        the exits and another for the stores."
      title := "On M7Fragment, every exit the observation records fits its fiber's declared type, the observed stores fit a world that describes them, and the frame machine never halts"
      pointer := .witness `Effect4.Program.Typed.m7_proved
      literature := [
        { work := "WrightFelleisen1994", locator := "audit P36", relation := "analogy" }
      ] },
    { id := "m7-admitted", concept := "translation-simulation", role := .fundamentalProperty
      place := .headline "Take an accepted program that requires no service, and a run of it \
        with no host table and no host answer. The machine never halts at an unknown fiber, \
        scope or race. An exit of the program has the program's type. Each fiber, cell and \
        deferred has one type for the whole run. The exits, the stores and the remaining code \
        of the project's reference machine fit these types, which need not be the checker's."
      title := "For a program the API admits, with a closed requirement row, at the empty row table and on an answer-free tape: one family of worlds types the run, a world after each decision that types the reference machine, the exits and the stores (TypedAt), where the frame machine has not halted, and a later world extends an earlier one; every command budget and compile budget; M7a–c at one tape are its fields; the worlds' types are existential"
      pointer := .witness `Effect4.Program.Typed.m7_admitted },
    { id := "closed-row-no-missing-service", concept := "context-requirements", role := .preservation
      place := .headline "No fiber of an accepted program that requires no service exits with \
        the defect of a missing service. This holds on every run with no host table and no host \
        answer."
      title := "For a program the API admits whose requirement row is empty, no exit that the frame machine records at the empty row table on an answer-free tape dies of a missing service; every fiber, every command budget and compile budget; no claim that a run completes"
      pointer := .witness `Effect4.Program.Typed.m7_no_missingService
      contestedBy := ["E4-TYPED-CE-008"] },
    { id := "m7-exit-handles-valid", concept := "translation-simulation", role := .preservation
      place := .beside "m7-admitted"
        "It is about the reference machine, and about successful exits only."
      title := "For a lawful, checked program with a closed requirement row, on every reference machine that an answer-free tape reaches, each recorded success value names only handles that the stores hold (row 139)"
      pointer := .witness `Effect4.Program.Typed.exitHandles_valid },
    { id := "obs-typed-admitted", concept := "translation-simulation", role := .adequacy
      title := "The frame machine's observation, at the empty row table, on every ghost-admitted tape of a checked program with a closed requirement row is typed and the run has not halted"
      pointer := .witness `Effect4.Program.Typed.obs_typed },
    { id := "m7-results-exit-hasty", concept := "translation-simulation", role := .adequacy
      place := .beside "m7-admitted"
        "It states the exit judgment of the meaning, on runs with admitted host answers."
      title := "For a checked program with a closed requirement row, on every ghost-admitted tape, each exit recorded by the frame machine at the empty row table satisfies the meaning layer's exit judgment at its fiber's declared type (T1)"
      pointer := .witness `Effect4.Program.Typed.exits_hasTy },
    { id := "replay-externals", concept := "translation-simulation", role := .preservation
      title := "No replay at the empty row table allocates an external handle"
      pointer := .witness `Effect4.Program.Sched.replay_externals },
    { id := "native-prepared-step", concept := "translation-simulation", role := .compatibility
      place := .beside "funded-run-replay" "It says that the prepared package takes the same steps."
      title := "A prepared package's step is the native decision step at its program and table, for every fuel, machine and decision, with the full machine and the command-sufficiency flag observed; nothing of admission, progress, a lowering relation or the machine against the tree"
      pointer := .witness `Effect4.Program.Prepared.step_eq },
    { id := "run-controls-replay", concept := "translation-simulation", role := .simulation
      place := .beside "funded-run-replay"
        "It is the case in which only the controls of a run are replayed."
      title := "When every added phase progressed, playing journaled control rows gives the raw replay's machine"
      pointer := .witness `Effect4.Run.play_controls_eq_replay },
    { id := "run-tape-replay", concept := "translation-simulation", role := .simulation
      title := "A journal's machine is the raw replay of its tape: the controls that progressed and the reply applications, each as the decision the session hands the machine (machine equality for any run and any journal whose tape reads to its end; no session ledger, no journal that stops at a frontier, no lowered engine; decisions row 254)"
      pointer := .witness `Effect4.Run.tape_replays },
    { id := "funded-run-replay", concept := "translation-simulation", role := .simulation
      place := .headline "Replaying the decisions of a recorded run gives its machine exactly, \
        when no budget cut the run and it took no decision after a halt."
      title := "The machine of a funded run is the raw replay of its tape's decisions, from the program's own load (any recorded run whose journal has no stopped row; nothing about a run with a stopped row, a session ledger or a generated engine; decisions rows 226 and 254)"
      pointer := .witness `Effect4.Run.funded_replays },
    { id := "view-funded", concept := "translation-simulation", role := .compatibility
      place := .beside "funded-run-replay"
        "It says that the view's flag for an uncut run is the premise of the headline."
      title := "The view's funded flag is Run.funded on every live run: the view reads the session's bit and the journal's verdicts, and no replay (a connector to session-eq-ref's premise; it does not say that a run is funded; nothing of a host's budget or of a lowered session)"
      pointer := .witness `Effect4.Live.view_funded },
    { id := "journal-position-replay", concept := "translation-simulation", role := .simulation
      place := .beside "funded-run-replay"
        "It gives the machine at each position of the journal, and not only at its end."
      title := "The machine after a position of a journal's tape is the raw replay of the decisions up to it, from the run's own machine (any run, any rows and any position; nothing about a stopped row's machine, a session ledger or a generated engine)"
      pointer := .witness `Effect4.Run.tapeFrom_position_replays },
    { id := "pool-steps-agree", concept := "translation-simulation", role := .simulation
      place := .headline "On a cell that holds the model's state, each of Pool's six steps gives \
        what the project's model of Effect's Pool gives. Different requests must have different \
        handles."
      title := "Each of Pool's six step terms agrees with the abstract model's step on every model state, through an encoding table that is injective for the lease, the withdrawal and the closer's step: the reply, the stored value through the encoding table, and the selected waiters' records (a part of pool-expansion-agrees; the sixth is the closer's step of decisions row 276, point 2; no order of the wake across helpers, no cancellation law, no wait of the close along a run, no liveness, no wrapper and no host; decisions rows 267 to 269 and 276)"
      pointer := .witness `Effect4.Pool.Model.pool_steps_agree },
    { id := "queue-steps-agree", concept := "translation-simulation", role := .simulation
      place := .headline "On a cell that holds the model's state, each of Queue's six steps \
        gives what the project's model of Effect's Queue gives. The queue is open and bounded, \
        suspends when full, and takes and offers one item at a time. No request waits to peek or \
        for the end of the queue. No request uses the identity of another waiting one, and \
        different requests must have different handles."
      title := "Each of the Queue's six step terms agrees with the abstract model's step on the first profile: reply, stored value and ordered signals. Take and offer assume Requested, offer a fresh identity, take and withdrawals an injective table. No delivery, cancellation law, liveness, wrapper or host (part of queue-expansion-agrees; decisions row 255)"
      pointer := .witness `Effect4.Queue.Model.queue_steps_agree },
    { id := "semaphore-steps-agree", concept := "translation-simulation", role := .simulation
      place := .headline "On a cell that holds the model's state, each of Semaphore's five steps \
        gives what the project's model of Effect's Semaphore gives. Different requests must have \
        different handles."
      title := "Each of Semaphore's five step terms agrees with the abstract model's step on every model state: reply, stored value and selected waiter's record; take and withdraw assume an injective encoding table (part of semaphore-expansion-agrees; no wake order across visits, cancellation law, liveness, wrapper or host; decisions rows 259 to 261 and 265)"
      pointer := .witness `Effect4.Semaphore.Model.semaphore_steps_agree },
    { id := "straight-composition-agreement", concept := "translation-simulation", role := .simulation
      place := .beside "control-tree-congruence"
        "It says that programs related by an older relation of the straight fragment run alike."
      title := "StraightEq programs run to equal exits and stores at their own sufficient budgets (the straight-fragment composition relation)"
      pointer := .witness `Effect4.Program.Denote.StraightEq.run_agrees },
    { id := "mask-printed-form-profile", concept := "translation-simulation", role := .compatibility
      place := .beside "saved-mask-restoration"
        "It gives the type and the printed form of the mask that the library builds."
      title := "The derived mask: its builder is the expansion, typed as its body; restore has no type when the saved type is no subtype of the state's; readable exactly when its body is, then round-trips at a lawful spelling; inside the getter the fiber is masked, then an interruptible caller is interruptible (rows 245, 246; no native or release agreement)"
      pointer := .witness `Effect4.Program.mask_printed_form_profile },
    { id := "step-language-sound", concept := "translation-simulation", role := .simulation
      title := "A stored step translates to a term reading its carrier value from caller terms reading the input encodings and canonical record names; folds require aligned caller value and source scope lengths, and deferred comparisons require DeferredIdentity at the carrier interpretation; captured sources resolve at their original scope; each module separately proves its value equation against an independent model; no optional field, allocation, wrapper, run or host behavior follows (decisions row 330)"
      pointer := .witness `Effect4.Modules.Step.sound },
    { id := "step-frame", concept := "translation-simulation", role := .preservation
      place := .beside "queue-steps-agree"
        "It says that a step keeps each field that it does not write, for any record."
      title := "On an update spine of an input, a field that no overwrite of the step names keeps its value, on carriers for any record and on the machine's record frame for ascending names; nothing of a step that is not a spine"
      pointer := .witness `Effect4.Modules.Step.frame },
    { id := "latch-steps-agree", concept := "translation-simulation", role := .simulation
      place := .beside "semaphore-steps-agree"
        "It is the same result for a Latch. No Latch operation uses the four steps yet."
      title := "Each of the Latch's four steps, written in the step language, agrees in reply and next state with the model of rc.112's Latch class (isOpen, open and release, flushScheduled, closeUnsafe); nothing of await, interruption, the posted flush's fiber or liveness"
      pointer := .witness `Effect4.Latch.Model.latch_steps_agree },
    { id := "latch-registration-agrees", concept := "translation-simulation", role := .simulation
      place := .beside "semaphore-steps-agree"
        "It gives the construction of a Latch, the registration of a waiter and its withdrawal."
      title := "The Latch's construction, await registration and first-match withdrawal give the independent model's reply and next cell, withdrawal assuming an injective table and aligned scope lengths; no interruption delivery, posted-flush execution, liveness or host behaviour follows"
      pointer := .witness `Effect4.Latch.Model.latch_registration_agrees },
    { id := "partitioned-semaphore-bookkeeping", concept := "translation-simulation", role := .simulation
      place := .beside "semaphore-steps-agree"
        "It gives the four steps of PartitionedSemaphore, which is another module."
      title := "PartitionedSemaphore's four scalar step terms read the independent natural-count model: initialization, availability, attempted acquisition, and reservation of the unmet need; reservation assumes insufficient availability and a request within capacity; initialization returns the scalar record, availability returns its count, and attempted acquisition and reservation return their replies with next scalar records, under successful readings of the input images; no waiter registration, identity allocation, wake delivery, cancellation, wrapper, schedule, progress, codec admission or host behavior (decisions rows 330, 331 and 335)"
      pointer := .witness `Effect4.PartitionedSemaphore.Model.bookkeeping_agrees },
    { id := "pubsub-single-steps-agree", concept := "translation-simulation", role := .simulation
      place := .beside "queue-steps-agree"
        "It is the same kind of result for a PubSub of capacity one. No PubSub operation uses \
        the steps yet."
      title := "Six pure PubSub bookkeeping sources read the independent capacity-one, replay-zero, natural-message model: initial, subscription with a fresh logical name, tryPublish, poll, unsubscribe and slide; input sources read their exact images, and folds require aligned value and source scope lengths; observations contain each reply and next model state; no host subscription-object identity relation, handle allocation, delivery, lifetime, backpressure execution, arbitrary capacity or whole module run (decisions rows 330, 331 and 335)"
      pointer := .witness `Effect4.PubSub.Model.single_steps_agree },
    { id := "channel-batch-transform", concept := "translation-simulation", role := .compatibility
      place := .beside "stream-array-step-agreement"
        "It gives the meaning of the batch handler of a Channel."
      title := "The authored Channel batch dispatcher selects the wrapped batch transformation only for an exact Chunk input, selects unchanged completion for End, and propagates input failure with its resulting stores; actual handler elaboration and aligned scopes are premises; the selected handler's complete meaning includes its failure and stores; no execution of stored definition calls, nonempty output, scheduling or host simulation"
      pointer := .witness `Effect4.Channel.Internal.mapEffectOf_protocol },
    { id := "channel-completion-transform", concept := "translation-simulation", role := .compatibility
      place := .beside "stream-array-step-agreement"
        "It gives the meaning of the completion handler of a Channel."
      title := "The authored Channel completion dispatcher selects the wrapped completion transformation only for an exact End input, selects unchanged batches for Chunk, and propagates input failure with its resulting stores; actual handler elaboration and aligned scopes are premises; no execution of stored definition calls, nonempty output, scheduling or host simulation"
      pointer := .witness `Effect4.Channel.Internal.mapDoneEffectOf_protocol },
    { id := "pull-protocol-selection", concept := "translation-simulation", role := .compatibility
      place := .beside "stream-array-step-agreement"
        "It says that a pull runs exactly one of its three handlers."
      title := "Pull's outcome handler selects exactly one batch, completion or failure branch under the existing denotation: an exact Chunk or End value, or the complete input cause, chooses its branch; aligned source and value scopes and successful elaboration of all handlers are premises; the selected handler receives the input's resulting stores, and its full exit and final stores are the result; no scheduler, whole-stream run, nonempty-batch admission, host Done adapter or mixed-Done correspondence (decisions rows 331 and 335)"
      pointer := .witness `Effect4.Pull.matchEffect_protocol },
    { id := "pull-completion-recovery", concept := "translation-simulation", role := .compatibility
      place := .beside "stream-array-step-agreement"
        "It gives the meaning of the recovery of a pull."
      title := "Pull's completion recovery uses the existing bind denotation: after successful elaboration of the input and answer handler, an input failure retains its complete cause and resulting stores, and an input success runs the answer handler at the bound value with those stores; that handler's failure escapes unchanged; exact Chunk and End selection is the helper matchAnswer_meaning, and no scheduler, whole-stream run or host Done correspondence follows (decisions rows 331 and 335)"
      pointer := .witness `Effect4.Pull.catchDone_meaning },
    { id := "stream-array-step-agreement", concept := "translation-simulation", role := .simulation
      place := .headline "One step of an array stream answers all the pending items of its cell \
        and leaves none."
      title := "The Stream array source's atomic batch extraction returns the pending list and clears its allocated backing cell, under aligned source and value scopes, a receiver reading the cell handle, and the cell holding the input image; the stored Step callback reads an independent list model and consumes Ref's operation law; no whole pull, stream run, scheduling, scope finalization, host correspondence, codec admission or handle allocation (decisions rows 331 and 335)"
      pointer := .witness `Effect4.Stream.arrayStep_agrees },
    { id := "ref-steps-agree", concept := "translation-simulation", role := .simulation
      place := .headline "Ref's make, and its twelve other operations on a cell that holds the \
        model's value, do what the project's model of Effect's Ref does. Where an operation takes \
        a function, that function must evaluate at this value to what the model's function gives."
      title := "Each of Ref's thirteen effectful operations agrees with the independent model of latest's Ref (Effect 4.0.1): allocation appends the initial value; on one allocated cell holding the encoded value, with a callback that evaluates to the encoded next value, each operation's reply and final stores are the model's; the laws compare replies and final stores under their allocation and callback-evaluation premises, not write events, so they say nothing of whether an operation writes an unchanged value; no scheduling, whole run, host object identity, callback exception or reentrant mutation (decisions row 335)"
      pointer := .witness `Effect4.Ref.ref_steps_agree },
    { id := "run-agrees-model", concept := "translation-simulation", role := .simulation
      place := .beside "rows-block-host" "It reads a checked model as the host."
      title := "A reached, funded, at-rest, host-driven BlockRows run whose root exited and that a reference model validates has, past a budget bound, the exit, the stores and the final model state that the model's host gives its budgeted meaning; nothing of runs the model does not validate, or of termination (on StraightRows, with no budget: agrees_hostRun)"
      pointer := .witness `Effect4.Run.agrees_hostRun_blocks },
    { id := "cas-restore-roots", concept := "translation-simulation", role := .compatibility
      place := .beside "cas-store-sound" "It says that a restored store keeps the root table."
      title := "Checked restoration into the empty store keeps the exact root table, legacy generations included; no ancestry, generation provenance, hash injectivity, filesystem correctness or host progress claim"
      pointer := .witness `Effect4.Store.restore_roots },
    { id := "cas-restore-closed", concept := "translation-simulation", role := .preservation
      place := .beside "cas-store-sound"
        "It says that a restored store is closed under its references."
      title := "Checked restoration into the empty store, through shared admission, gives a store closed under node references; no ancestry, generation provenance, hash injectivity, filesystem correctness or host progress claim"
      pointer := .witness `Effect4.Store.restore_closed },
    { id := "cas-restore-targets", concept := "translation-simulation", role := .preservation
      place := .beside "cas-store-sound"
        "It says that each restored root names a node that the store holds."
      title := "After checked restoration, every root resolves to a durable resident of its fixed kind; no ancestry, generation provenance, hash injectivity, filesystem correctness or host progress claim"
      pointer := .witness `Effect4.Store.restore_targets },
    { id := "ref-cache-agrees", concept := "translation-simulation", role := .simulation
      place := .headline "The meanings of making, reading and invalidating the Ref cache are \
        what the project's model says, on a cell that holds the model's cached value. The loader \
        of a read must be one host call. This holds for every list of the answers of that call \
        whose successes are values of the cached kind."
      title := "The banked Ref cache's code refines its model on every tape of storage's answers: each of the block's three bodies (make, get, invalidate), at its request with the cell holding the image of a cached value and get's loader read as a row of any table (paramsAsRows), observes the model's answer, the cell at the model's next value and the unread tape, under every reply tape whose successes lie in the image; and every recorded run of a fresh cache read once, funded, at rest and driven by a host, observes the model's read at the run's applied replies, through denoteRows_eq_session; the cache has no waiter, so the wake order is empty; nothing of an invocation by Eff.invoke (HO-2's invoke-unfolds, PROC-6), of several calls in one run, of a loader that writes the cell, of any host's storage, of a fiber-sharing schedule, or of progress (decisions row 378 (1) to (6) and (18))"
      pointer := .witness `Effect4.Ref.Cache.cache_agrees },
    { id := "ref-cache-invalidated-reads-through", concept := "translation-simulation", role := .compatibility
      place := .beside "ref-cache-agrees"
        "It says that a read after an invalidation asks the storage once."
      title := "An invalidated banked cache reads through to storage: under any host, invalidate and then get, its loader a row of the host's table, at a cell holding the image of any cached value, asks the host once at the row and answers its answer, holding a success in the cell; it is the model's read after the model's invalidate, carried to the block's code by the steps of ref-cache-agrees, and unfolded on an invocation by Eff.invoke under provideContext by denoteBlockB and hostRunBlockB_invoke_get; its first reader is the built service's TodoApp_add then TodoApp_list of the cached to-do (hostRunBlockB), under the reference model; nothing of machine replay agreement before block inlining (PROC-6, row 378 (23)), of an application that skips the invalidation, or of a fiber-sharing schedule (decisions row 378 (2), (8) and (23))"
      pointer := .witness `Effect4.Ref.Cache.invalidate_get }
  ]
  cuts := [
    -- 1. store-typing
    { concept := "store-typing", decisionRow := 163
      excluded := "function values and closures in Val: Fits contains no arrow clause"
      reason := "the language cut, docs/research/history/language-cut.md section 1" },
    { concept := "store-typing", decisionRow := 96
      excluded := "raw subtyping in handle arms: comparisons use Equiv under Ty.subN"
      reason := "checker compares and joins in normalized order (decisions row 137, E4-TYPED-CE-009)" },
    { concept := "store-typing", decisionRow := 156
      excluded := "dangling scope handles: ScopeLive presence required at Ty.scope"
      reason := "machine halts on absent scope in prepareScopedExitR (E4-SCHED-CE-020)" },

    -- 2. residual-program-typing
    { concept := "residual-program-typing", decisionRow := 163
      excluded := "stored function values and closures: stored Eff syntax uses first-order program trees, while proof-side RProgram carries Lean function continuations at visible operations"
      reason := "the language cut, docs/research/history/language-cut.md section 1; row 163 excludes stored function values, not functions in the semantic model" },
    { concept := "residual-program-typing", decisionRow := 117
      excluded := "open root requirement rows: M5, M6c and M7 take the premise rootTy.requires = empty"
      reason := "rc.112 runs closed root rows (Effect.ts:17494-17497), while retaining separate per-position obligations" },
    { concept := "residual-program-typing", decisionRow := 148
      excluded := "general bind closure: sequencing is proved per construct via compatibility lemmas"
      reason := "closing marker unguard fixes exit type (E4-TYPED-CE-030)" },

    -- 3. scope-lifetime-finalization
    { concept := "scope-lifetime-finalization", decisionRow := 156
      excluded := "closure or exit of absent scopes: ScopeLive required"
      reason := "machine halts on absent scope in prepareScopedExitR" },
    { concept := "scope-lifetime-finalization", decisionRow := 152
      excluded := "the machine's defects (badName, notImplemented, missingService) in the close walk"
      reason := "ShapeFree exclusion on encoded causes in exit types (row 152)" },

    -- 4. reactive-scheduling
    { concept := "reactive-scheduling", decisionRow := 106
      excluded := "unbounded token indices: QueueOk enforces GuardState.keysBelow"
      reason := "fresh token bounds protect scheduler invariants (decisions row 106)" },
    { concept := "reactive-scheduling", decisionRow := 107
      excluded := "defect-bearing exit boundaries: ExitOk requires NoShapeDefect"
      reason := "the machine's defects (badName, notImplemented, missingService) excluded from typed exits (decisions rows 107 and 117)" },
    { concept := "reactive-scheduling", decisionRow := 134
      excluded := "untyped timer and race columns in configuration typing"
      reason := "E4-TYPED-CE-024 through CE-029 separate timer, waiter, and race keys" },

    -- 5. exact-codecs
    { concept := "exact-codecs", decisionRow := 128
      excluded := "arbitrary syntactic equality: embeddings are exact modulo normJ and normS"
      reason := "JSON object key order and Schema AST annotations do not affect decoding" },
    { concept := "exact-codecs", decisionRow := 179
      excluded := "unconditional metadata preservation: normS erases only nine approved keys"
      reason := "arbitrary effect4/* annotations cannot be silently discarded" },

    -- 6. subtyping-algebra
    { concept := "subtyping-algebra", decisionRow := 137
      excluded := "raw subtyping for checker comparisons: subN normalizes both sides first"
      reason := "raw sub does not distribute products over unions (E4-TYPED-CE-009)" },
    { concept := "subtyping-algebra", decisionRow := 163
      excluded := "arrow subtyping: Ty contains no function constructor"
      reason := "the language cut, docs/research/history/language-cut.md section 1" },

    -- 7. initial-algebras-folds
    { concept := "initial-algebras-folds", decisionRow := 127
      excluded := "recursive-type unfolding in inhabited: inhabited is a fold over finite syntax"
      reason := "Ty is an inductive data type with no infinite equi-recursive unfolding" },

    -- 8. context-requirements
    { concept := "context-requirements", decisionRow := 117
      excluded := "open root requirement rows: M5, M6c and M7 require rootTy.requires = empty"
      reason := "rc.112 runs closed rows (Effect.ts:17494-17497)" },
    { concept := "context-requirements", decisionRow := 104
      excluded := "lexical environment capture in layers: layers build at closed points"
      reason := "Point.layerBuild prevents layer bodies from reading outer environments (E4-PROV-CE-005)" },
    { concept := "context-requirements", decisionRow := 105
      excluded := "mismatched layer values: layer value must fit declared service type"
      reason := "LayerHasTy requires declared service carrier and value subtyping (E4-PROV-CE-006)" },

    -- 9. host-session-protocol
    { concept := "host-session-protocol", decisionRow := 122
      excluded := "in-engine boundary decoding: Decision 12 adopts Route A typed membership"
      reason := "boundary decode checks membership before runtime admission (host-boundary.md section 7)" },
    { concept := "host-session-protocol", decisionRow := 97
      excluded := "internal handle kinds at host boundary: cells, promises, fibers, scopes refused"
      reason := "prevents leaking internal runtime capabilities across boundary (E4-HOST-CE-007)" },

    -- 10. translation-simulation
    { concept := "translation-simulation", decisionRow := 138
      excluded := "non-empty host tables in M7: M7 is stated strictly on M7Fragment with root.table = []"
      reason := "table-aware agreement is deferred to R6 (DI-57)" },
    { concept := "translation-simulation", decisionRow := 95
      excluded := "host answers on decision tapes: M6 and M7 quantify over answer-free tapes"
      reason := "reference machine has no host table and refuses every answer (emptyTable_refuses_every_answer)" },
    { concept := "translation-simulation", decisionRow := 117
      excluded := "open requirement rows: M7Fragment enforces rootTy.requires = empty"
      reason := "rc.112 runs closed rows (Effect.ts:17494-17497)" }
  ]
  requirements := [
    { id := "R1", title := "The signature is a parameter: one located refusal admits Σ_app, and every milestone statement takes it"
      top := [`Conform.Effect4.Typing.check_sound, `Conform.Effect4.Typing.check_complete,
        `Effect4.Program.admitSig_ok_iff, `Effect4.Program.Denote.meaning_typed_app,
        `Effect4.Program.Denote.run_typed_app, `Effect4.Program.Denote.meaningB_typed_app,
        `Effect4.Program.Typed.reachable_typed_admitted]
      openParts := ["program admission at declared services is reached by tests only: authoring, Built, the session and Run.open admit at the table's own signature SigApp.ofTable table, and code generation's admission check is at nativeSignature table (decisions row 21; the slice plan's steps 3 and 4, docs/research/2026-10-04-claude-lead/sigapp-slice-plan.md)",
        "the faces (22 lines) pinned to the built-in signature: Laws/Codegen/Admit, Laws/Codegen/Checked and Laws/Api/ModuleReadable take nativeSignature table (the Σ_app slice; C7, conditional on decisions row 115)",
        "meaning, loop and run soundness at service declarations that rebind a code: restored 2026-10-04 at fresh codes only (SoundAnySignature.lean)",
        .ruling "decisions row 118: waits on a program that needs one" "structured service carriers: LawfulSig admits flat carriers only (decisions row 118, open: waits on a program that needs one)"] },
    { id := "R2", title := "Extension is conservative: C1–C8 over DI-47's relation on Σ_app"
      top := [`Effect4.Program.check_ext, `Effect4.Program.check_restrict, `Effect4.Program.lawful_append,
        `Effect4.Program.Denote.meaningUnder_append]
      openParts := ["C2 for host rows outside the fragment StraightRows: operational; on the fragment it is meaningUnder_append (decisions row 313)",
        "C4 for TypedProg (the generic judgment is proved both ways)",
        "C5: the world projection with its back condition (its red controls are proved)",
        "C7: conditional on decisions row 115", "C8: per form"] },
    { id := "R3", title := "Data: the type language closed under records and variants as Ty growth"
      top := [`Effect4.Program.Formation.checkInput_eq_none_iff, `Effect4.Program.Typed.fits_normalize,
        `Effect4.Program.Typed.fits_subN, `Effect4.Program.Typed.inhabited_iff_fits,
        `Effect4.Program.hom_eq_cata_ty, `Effect4.Schema.decode_iff,
        `Effect4.Schema.Bridge.ofSchema_exact, `Effect4.Program.readTerm_printTerm,
        `Effect4.Codegen.Metadata.type_metadata_exact, `Effect4.Program.errOf_valOfErr]
      openParts := ["variants: the tag select over records landed (decisions row 195 (d)); catchTag's residual, the caught tag subtracted from the error column, waits on decisions row 130",
        .work "the wiring slice of recursive types (decisions row 400)" "recursive types (decisions rows 124 and 400): the foundation is landed beside the core and its seven claims are proved (Effect4.Laws.Program.TyDecls: membership under a table decided, conservative on the empty table, the order sound, invariant under normalization, inhabitance its emptiness test, one fixed point on a guarded table); a declared name with no recursion abbreviates its expansion (tydecls-expansion), and a derived Modeled type is named, its reference meaning its code (modeled-name, decisions row 402); the application's table is SigApp.types, admitted by the signature's located refusal (admitSig_ok_iff: each declaration's local checks, no name with two bodies, guarded; decisions rows 401 (2) and 402 (5)); open: the table in the world, Fits and its callers reading it, the TypeScript and Schema faces printing names, and parameters (regular recursion)",
        "error payloads: the carrier (decisions row 120, part E1) and the face (part E2: one Data.TaggedError class per tag, printed and read back) landed; int and number fields since the aliases Int and Num read back (decisions row 399 (2)); open: catchTag's residual over records (decisions row 130), a field typed by another class (refused by name), a record update of a class instance (it answers a structural object), and a host row answering a payload (R6, parked)",
        .ruling "decisions row 108: the owner places the numbers slice; row 121 is ruled" "int inhabited inside row 108's profile: ruled 2026-10-02 (decisions row 121); carried since decisions row 317, which removes the admission's int scan; the JSON wires since row 316; the computing rows (plus, minus, and lt and eq at int) since row 319; the Lean judgment and OCaml profile bound landed in row 321, and the TypeScript prelude refusal landed in row 322; the host truth record and comparison of an outside-profile result remain open (slice 7)",
        "the Schema image of app, and the JSON images of app, null, undefined and bytes: unlowered or refused by name (decisions rows 121, 158, 160, 161); null, undefined, number and bytes have their Schema image (the types audit, docs/research/2026-10-15-type-roundtrip-audit/README.md §6.1)",
        .work "a program that compares records (decisions row 126)" "equality at records: eq stays refused at records until a program compares them (decisions row 126)"] },
    { id := "R4", title := "State: the world types every cell at any type, with rows as templates"
      top := [`Effect4.Program.Typed.order_refl, `Effect4.Program.Typed.order_trans,
        `Effect4.Program.Typed.refMake_extension, `Effect4.Program.Typed.deferredMake_extension,
        `Effect4.Program.Typed.memoBuild_extension,
        `Effect4.Program.Typed.fold_typed_atomic_update,
        `Effect4.Program.Typed.handle_identity_laws,
        `Effect4.Program.Typed.saved_mask_image_membership,
        `Effect4.Program.Typed.scoped_body_substitution_boundary]
      openParts := [.proposed "pool-profile-preserved (proposed claim; store-typing): along a run of the public operations the cell stays a member of its type and its state stays in the first profile; the model's half is profile_closed on six transitions; the cell's half is the seven typing statements of the cell and of the steps with step_keeps_cell, and each attempt statement of the operations gives the membership of the reply and of the stored value from the membership of the cell before the step; the operations are typed at every scope (use_types, make_types, close_answers), and make's type requires the scope; no statement says that a client writes the cell by the operations alone, none keeps the table injective along a run, and no goal states the run-level claim (decisions rows 267 to 269, 276)",
        "the faces of Ref<A> and Deferred<A, E>, the type arguments' part: landed in the state plan's T5 for a binder term and for Deferred.make: a read-modify-write row's binder term is printed as a function of the cell's current value and read back (part A: printPerform, readPerform); Deferred.make<A, E>() is printed from the operation's own type arguments and read back at every instance whose types are readable (part B: Signature.typeArgsOf and withTypeArgs, printCall, readCall, LawfulTypeArgs; Classes.readTyChecked on Classes.ReadableTy), a bare Deferred.make() is refused by its spelling and never typed at a default, the native row declares no type argument of its own, and an operation's type arguments are program annotations (ScopedOp.typeArgs: raw formation, the integer scan and the module's class table read them; decisions row 212); read_print and read_exact keep their statements; open: Ref.make<A>, which needs an appended constructor (decisions rows 210 and 212); a type argument outside the readable types (a handle type, unknown, a class name: printed where it has a printed form, and refused at reading; int and number: read at nat); a list fold's stated accumulator type, which is printed and not read; and the instance's row in the other estates: the TypeScript profile and the OCaml metadata list Deferred.make once, at the face's instance, so a consumer that needs an instance's answer column derives it from the operation",
        "the target half of handle-identity-laws (decisions row 229): the identity correspondence in each target's relation, in both directions: two handles have equal keys exactly when their host objects are one object; no goal states it, and the laws over Fits and the world's order are handle_identity_laws",
        .proposed "semaphore-accounting-preserved (proposed claim; store-typing): along a run of the public operations the cell stays a member of its type and its state stays in the first profile; the model's half is profile_closed; the cell's half is the six typing statements of the steps with step_keeps_cell, and each attempt statement of the operations gives the membership of the reply and of the stored value from the membership of the cell before the step; no statement gives that first membership from the handles that the table names, and no goal states the run-level claim (decisions rows 260, 261, 265, 276)",
        .proposed "atomic-attempt-isolation (proposed claim; store-typing and reactive-scheduling): an admitted atomic body's ordered dynamic reads and writes, the exact state that a failure or a retry restores, and no step of another fiber between its first access and its commit (decisions rows 80, 223; waits on the body profile's grammar and on row 226's budget or suspension)",
        "the second half of scoped-body-substitution-boundary (residual-program-typing): for a later constructor that does bind a scope, the code after the scope runs only after it, and substitution neither captures it nor copies it into a child body (decisions rows 225, 227); no goal states it: the mask adds no scoped constructor, and its restore node's half is scoped_body_substitution_boundary"] },
    { id := "R5", title := "Services: the service table, layers and provision"
      top := [`Effect4.Program.Provision.build_total]
      openParts := ["lower_refines_build: the machine's build of a layer refines `build` (decisions row 147)",
        "reference keys, Config, minted keys, and context validation at any runtime bridge (system map §8, R5)"] },
    { id := "R6", title := "The host: a lawful HostSpec, receipt and application, DI-57's table-aware reference"
      top := [`Effect4.Program.Typed.reachable_typed,
        `Effect4.Api.HostSession.preflight_success_prepared_fits,
        `Effect4.Api.HostSession.preflight_failure_reservedFree,
        `Effect4.Program.instance_prepared_success,
        `Effect4.Run.origin_addresses_call,
        `Effect4.Run.reached_callInstance,
        `Effect4.Run.session_eq_ref,
        `Effect4.Run.denoteRows_eq_session_host,
        `Effect4.Run.runWith_denotes,
        `Effect4.Run.h8_loopedRows,
        `Effect4.Run.denoteRowsB_eq_session_host,
        `Effect4.Run.runWith_denotesB,
        `Effect4.Live.replay_at_call_instance]
      openParts := [.ruling "decisions row 97: the handle declarations, parked by the owner on 2026-09-30" "admit_sound's value half: executable admission implies the ghost AnswerOk on success values (waits on decisions row 97's handle declarations)",
        .definition "the host as a relation between the machine's calls and its answers (`HostSpec`), in place of a predicate on tapes" "H related to the machine: M6's premise is a predicate on tapes (decisions row 95), not a host relation",
        .ruling "decisions rows 98 to 100: the typed replay route, when the guarantee is claimed, host resources" "receipt and application on the keyed lifecycle, and their converse (host-boundary §4.5; decisions rows 98–100, parked by the owner, 2026-09-30)",
        "admit_sound's failure half at one defect: admission takes a host failure that dies of a missing service, which rc.112's own Context.getUnsafe throws, and the typed exit judgment refuses it (decisions rows 117 and 191)",
        "a world extension meeting C5, a retirement edge, per-row cancellation, one root (DI-58, DI-65)",
        .work "the table-aware reference and the reply correspondence above; decisions row 99 says when it is claimed" "the public typed guarantee for programs using host services (decisions row 99)",
        .proposed "expansion-keeps-call (proposed claim; host-session-protocol): the expansion of a program's layer references keeps a call at its address, so the instance that the session reads on the expanded program is the checker's answer at the call that ran; origin_addresses_call proves the address on the program itself, and a finite evaluation reads the instance (Test/Api/TypedReplies.lean) (decisions row 323)",
        .proposed "tape-replay-at-call-instance (proposed claim; host-session-protocol): the checked replay of a tape (replayCheckedFrom, Api.replay) and the OCaml engine still admit a reply at the row's own columns alone, so a tape that a session recorded with an answer admitted at its call's instance is refused there (decisions row 323)"] },
    { id := "R7", title := "Retained behaviour: a resolved code entry is typed at its reference's type"
      top := []
      openParts := [.ruling "decisions row 82: typed behaviour values" "resolve_typed: a resolved code entry is typed at its reference's type, with capture layout fixed at resolution and identity by allocation or structure (decisions row 82, open)",
        .ruling "decisions row 82: typed behaviour values" "code-valued services with a capture law, R5's through R7 (decisions row 82)",
        "the reserved contract of a retained behaviour: its entry, captures, invocation context and lifetime, designed now for the planned Cache, Pool and callback modules; the value form and its evaluator wait for the first of them (decisions row 234)",
        .proposed "posted-body-entry-typed (proposed claim; residual-program-typing): a checked Eff body supplied at a posting site, with its resolved entry, typed lexical environment and selected service policy, stays typed under world extension (decisions rows 82, 225)"] },
    { id := "R8", title := "Runs and faces as named connections: equal to the reference inside a profile, refused outside it"
      top := [`Effect4.Program.read_print, `Effect4.Program.read_exact,
        `Effect4.Program.Agreement.run_eq_meaning, `Effect4.Program.Agreement.loopAgreement,
        `Effect4.Program.Sched.run_eq_ref, `Effect4.Program.mask_rows_table_premises,
        `Effect4.Program.printTyped_eq_print]
      openParts := [.ruling "decisions row 28: what verified lowering means" "typed lowering open: what verified lowering means (decisions row 28); the OCaml engine is outside M7 until it is ruled",
        .ruling "decisions row 108: the owner places the numbers slice" "numbers open (decisions row 108): each face equal to the reference inside its bounded profile and refusing outside it, intermediates included (DI-56)",
        "K2 holds on the readable domain; since the state plan's T5, part B, a loop's stated cursor type and an operation's type arguments read back through one checked type reader (Classes.readTyChecked, DI-91's fallback (a) in a checked form), and the domain excludes a stated type outside the readable types (Classes.ReadableTy: a collision such as int, a spelling with no reading such as a handle type) and every list fold that states its accumulator's type, which is printed and not read",
        .work "the fiber identity carrier of DI-81, ruled and not landed" "one identity bijection across faces: the fiber identity carrier is ruled, not landed (DI-81)",
        "the TypeScript face against rc.112: finite checks only, by the truth harness and by the keyed lane's runs of the scenarios' scripts on their printed modules (DI-49; decisions row 254); the truth harness compares each entry's exit with the same entry's, the fork run's and the sync run's apart; two Semaphore programs settle on two exits under their two entries, and the two faces give one exit on each; three Pool programs settle on two exits too, and their sync runs are pinned apart from the allocation order on the Lean face (lateSightsSync, tools/Drivers/Truth.lean) (Test/contracts/faces.contract.md, the amendments of 2026-10-06; decisions row 279)",
        "the profile as data, named by each face's law (decisions row 79, R79.5)"] },
    { id := "R9", title := "Never goes wrong: M7a–c on M7Fragment (the empty host table, answer-free tapes)"
      top := [`Effect4.Program.Typed.m7_proved, `Effect4.Program.Typed.m7_admitted,
        `Effect4.Program.Typed.m7_no_missingService]
      openParts := [.work "R6: admission of a host's answer gives AnswerOk (decisions rows 97 and 99)" "runs with host answers, at the program's own row table: every result above is on answer-free tapes at the empty row table, and a host's answer can still die of a missing service"] },
    { id := "R10", title := "Library code inherits theorems: a composed module's law is Agrees profile module expansion"
      top := [`Effect4.Codegen.Forms.andThenEffect_typed,
        `Effect4.Codegen.Forms.andThenContinuation_typed,
        `Effect4.Codegen.Forms.andThenThunk_typed, `Effect4.Codegen.Forms.as_typed,
        `Effect4.Codegen.Forms.asVoid_typed, `Effect4.Codegen.Forms.tapContinuation_typed,
        `Effect4.Codegen.Forms.tapEffect_typed, `Effect4.Codegen.Forms.ensuring_typed,
        `Effect4.Codegen.Forms.void_typed, `Effect4.Codegen.Forms.die_typed,
        `Effect4.Codegen.Forms.yieldKey_typed, `Effect4.Codegen.Forms.matchCause_typed,
        `Effect4.Codegen.Forms.matchCauseEffect_typed,
        `Effect4.Codegen.Forms.yieldNow_typed,
        `Effect4.Codegen.Forms.forkChildDefault_typed,
        `Effect4.Codegen.Forms.forkDetachDefault_typed,
        `Effect4.Codegen.Forms.forkInDefault_typed,
        `Effect4.Codegen.Forms.forkScopedDefault_typed,
        `Effect4.Codegen.Forms.releaseOne_typed,
        `Effect4.Program.mask_printed_form_profile]
      openParts := [.proposed "pool-expansion-agrees (proposed claim; translation-simulation): Pool's expansion agrees with the first profile's public observation, under its premises on the callers, interruption, the close and the work budget; its parts on one atomic step are pool_steps_agree and the eleven attempt statements of the operations, each on every model state (lease_attempt, withdraw_attempt, return_attempt, select_attempt, close_attempt, drain_attempt, make_makes, and four at the names that the operation mints; the lease, the withdrawal and the closer's step take an injective table); the operations, the wake, the close and the refusal at a closed pool are library programs (src/Effect4/Library/Pool/Ops.lean); the wrapper's run for the borrower and for the closer, the wake across helpers and the protected lease's run are not stated; finite controls: ten cases on the Lean machine, on the generated engine and on rc.112, one schedule each (Test/Program/PoolPublic.lean) (decisions rows 79, 226, 267 to 269, 276, 279)",
        "a composed module's law, Agrees profile module expansion (decisions row 79, R79.5; DI-89)",
        "no form has a behaviour law (DI-89)",
        "the agreement half of mask-printed-form-profile (translation-simulation, serving R10 and R11): the compiled derived form against the named release's printed form, equal observation on a named observation under compatible decisions; the three operations more than the native mask are measured on the machine and on the target, not proved, and the cuts at the two checkpoints on the pin rest on Codex's runs; the expansion, the typing, the readability and the two checkpoints on the machine are mask_printed_form_profile (decisions rows 245, 246); no goal states the agreement",
        "none of DI-89's named forms exists: retry, catchTag, forEach, all, Schedule over iterate, the option and result eliminators",
        .ruling "the model probe's D9, not ruled (DI-89)" "per form: reader admission, a readable expansion (C8) and a stable identity (DI-89; the model probe's D9, unruled)",
        "DI-39's six rows not landed",
        "a composite's contract by a stuttering route (post-Phase C §11.4)",
        .proposed "queue-expansion-agrees (proposed claim; translation-simulation): the Queue's expansion agrees with its application-signature clients on the Queue's profile, which defines the public requests, commits, replies, interruptions and terminations before it hides a private cell or a helper identity (decisions rows 79, 219 to 222, 230); its first application on one program is two planned goals, held_within_fed and fed_accounted (Test/Dogfood/Scenario/QueueWorkers.lean), with finite controls on the Lean machine, three engine runs and 25 host runs; no law of a whole run",
        .proposed "semaphore-expansion-agrees (proposed claim; translation-simulation): Semaphore's expansion agrees with the first profile's public observation; it keeps the selected identities and the permit commits, with its premises on the wake's policy, the admitted callers, interruption and the work budget; its parts on one atomic step are semaphore-steps-agree and the nine attempt statements of the operations, each on every model state; the operations, the walk and the protected form are library programs (src/Effect4/Library/Semaphore/Ops.lean); the wrapper's run, the walk across visits and the protected form's run are not stated (decisions rows 79, 226, 259 to 261, 276)",
        .proposed "partitioned-semaphore-expansion-agrees (proposed claim; translation-simulation): latest's finite natural-count profile observes registration, partial reservation, ordered partition selection, cancellation settlement, inline client execution and the final reply under admitted client tapes; partitioned-semaphore-bookkeeping proves only four scalar source readings, including explicit premises for reservation; the waiter model, contextual identity correspondence, delivery and protected acquisition connection remain unstated; no whole-run or progress claim (decisions rows 330, 331, 333 and 335)",
        .proposed "stream-array-run-agrees (proposed claim; translation-simulation): the array source's public pulls return its initial finite sequence once and then End, under the admitted caller and observation profile; stream-array-step-agreement proves the allocated cell's batch transition; whole pulls, repeated opens, finalization and the signed Done/End correspondence remain open (decisions rows 331 and 335)",
        .proposed "synchronized-ref-expansion-agrees (proposed claim; translation-simulation): pure callback modification observes Ref's reply and stored value under Semaphore's protected permit protocol; make_answers, get_answers and modify_answers prove typing under their stated premises; protected acquisition, cancellation, cleanup and composed run agreement remain open; effectful callbacks stay outside this slice (decisions rows 330, 331 and 335)",
        .proposed "pubsub-single-expansion-agrees (proposed claim; translation-simulation): the capacity-one, replay-zero profile observes natural messages and live logical subscriptions; pubsub-single-steps-agree proves six source readings under fresh subscription and scope premises; contextual source-object correspondence, exact numeric host admission, waiting, delivery, cancellation, lifetime and backpressure execution remain open (decisions rows 330, 331 and 335)",
        .proposed "posted-wake-profile-agrees (proposed claim; translation-simulation): one producer's posted delivery, with its dispatch owner, priority, receiver and token, capture time, coalescing and cancellation, agrees with its module expansion; the Queue's producer is first (decisions rows 81, 220, 225; DB-13)",
        .proposed "atomic-attempt-agreement (proposed claim; translation-simulation): the restricted transaction profile against the named release, with flat nesting, immutable payloads and explicit retry; then tx-choice-rollback-union for the retry-only alternative (decisions rows 80, 84, 223, 224)",
        "fair composition of tickets that are enrolled apart is outside the first profile: the opposing-ticket cycle stays a refused case until an enrolment protocol resolves it (decisions row 223)"] },
    { id := "R11", title := "Resources are released: at most once per registration, exactly once in close order"
      top := [`Effect4.ScopeMachine.runState_complete, `Effect4.ScopeMachine.runState_restore,
        `Effect4.ScopeMachine.runState_prefix, `Effect4.Scope.close_twice,
        `Effect4.Scope.close_reentrant_add, `Effect4.Scope.closeOrder_eq,
        `Effect4.Program.Registration.reading_accounts,
        `Effect4.Program.Registration.exited_starts_all,
        `Effect4.Program.ScopeKeys.leaves_for_good,
        `Effect4.Program.Typed.saved_mask_restoration]
      openParts := [.proposed "pool-lease-return and pool-close-waits (proposed claims; scope-lifetime-finalization): a committed lease returns its item at most once, and exactly once where its exit ended; a lease that is refused at a closing pool commits nothing; the close ends only after every lease returned, and each item is then finalized once; the model's facts are giveBack_front, giveBack_once, close_refuses and drain_waits; the forms are stated, scoped and typed: use is the protected form over the lease's loop and the return, and the close is the wrapper over the closer's step, registered by make after the acquisitions (use_types, close_answers, make_types); their steps are return_attempt, close_attempt and drain_attempt; no goal states a clause, and each waits for the carrying fact of a region and for a finalizer's law of a run; finite controls: a lease in its own mask is lost under an interruption, a wait inside a mask of the form's making cannot be interrupted, the stand-in for the mask fails under a masked caller, and a close that does not wait finalizes an item that a borrower still holds (Test/Program/PoolTraces.lean, traces 4, 5 and 8; Test/Program/PoolPublic.lean, PP7) (decisions rows 222, 267, 268, 276, 279)",
        "the close walk open: a close starts each scope finalizer that it was handed at most once (DB-07); a key leaves its scope at most once and a close takes every key (scope-registration-once), but Scope.closeOrder and the walk's code carry finalizers without keys, and no event names the start; frames have this in full (finalizer-registration-once); the repair carries keys through the walk, and it changes the machine; no goal states it",
        "the scoped region's own frame open: finalizer-exit-settles excepts it always, but it starts nothing only when its scope held no finalizer at that step; the machine's step shows this (exitScoped), and the trace does not record the scope; no goal states it",
        "the whole run open: exactly once in close order over closed scopes and structured regions, with a completed-cleanup receipt (DB-07, DI-65)",
        "state retained at a frontier, open scopes closed only by an explicit abandon (the owner's ruling of 2026-09-07)",
        .ruling "the model probe's D8, not ruled (DB-07)" "a scope a finished run leaves open is an observation, as in rc.112 (the model probe's D8, unruled per DB-07)",
        "the carrying fact of a region (scope-lifetime-finalization, serving saved-mask-region-bracket): the stack shape above ++ below is kept along the fiber machine's evaluator arms and commands while the fiber is inside the region, until the command that ends it; the bracket takes the shape as a premise at the later cut; its statement elaborates and a finite probe on eight runs finds no counterexample (docs/research/2026-10-06-seat-BRACKET-carry.lean.txt); the frame machine's own step keeps the shape (step_under); no goal states it",
        .proposed "semaphore-protected-permit (proposed claim; scope-lifetime-finalization): across every prefix of a run a committed activation of Semaphore's protected form releases at most once; an activation whose exit has completed through its cleanup has released exactly once, with enough work for the cleanup or a retained frontier; while the cleanup has not completed, the release obligation stays in the observation, and a frontier is no completed exit; the form is one mask over the take's loop, the hook and the body at the restore site (protectedBy), scoped and typed (protectedBy_has, withPermits_types); no goal states a clause, and each waits for the carrying fact of a region; finite controls: a take in its own mask loses its permit under an interruption, a wait inside a mask of the form's making cannot be interrupted, and the stand-in for the mask fails under a masked caller (Test/Program/SemaphoreTraces.lean, traces 4, 5 and 8); Pool's lease is the second user (decisions rows 222, 259, 276)",
        .proposed "waiting-request-obligation-preserved (proposed claim; reactive-scheduling, serving R10 to R12): a selected request's notification stays in store debt, queued commands, dispatcher work or the receiver's accepted continuation until it is discharged; when cancellation wins and withdraws the request before consumption, the operation consumes nothing; a completed commit stays committed, even when the caller is interrupted before its continuation; an interruption that is only requested, and stays pending under a mask, withdraws nothing; an old token is inert after rearming (decisions rows 221, 222); the Queue model's half of its first clause is proved on the first profile (queue-first-step-invariant), and the wrapper's run stays open"] },
    { id := "R12", title := "Frontiers name what they await"
      top := [`Effect4.Api.fairTape_unarmed, `Effect4.Api.frontier_empty_iff_deadlocked,
        `Effect4.Run.rows_loop_frontier, `Effect4.Run.rows_loop_frontier_host]
      openParts := [.proposed "pool-wake-selection (proposed claim; reactive-scheduling): the helper selects the first count waiters of the state that it finds, and it notifies exactly those, in order; the model's fact is select_takes_first, and one selection is one store step (select_attempt); the helper is a library program, one selection step and then each selected hint in order; the selection is by count, so the law takes the withdrawal as a premise: every entry of the waiters belongs to a request that still waits; finite controls: a selection at the post serves a waiter that left, and with no withdrawal the wake is lost (Test/Program/PoolPublic.lean, PP4; Test/Program/PoolTraces.lean, trace 2) (decisions rows 221, 267)",
        .ruling "a ruling on infinite tapes" "R12-c: liveness on infinite tapes under FairTape (waits on a ruling on infinite tapes)",
        "stability over the allowed internal decisions, with a named progress observation (not stated)",
        "divergence by compatible prefixes (DB-03; not stated)",
        .proposed "driver-continuation-split and driver-suspension-keeps-typed (proposed claims; reactive-scheduling, extending drivestate-lift): a retained driver suspension keeps the commands, the remaining dispatcher tasks, the enclosing flush or clock phase and any atomic owner, and continuing it with budgets n and k equals one run with n + k; until then an owned operation runs under a proved embedded budget (decisions rows 84, 226); a finite control: at a reply application the command loop's leftover commands are not kept, and one run then stands at rest with no exit of the root (the run dropped of Test/Dogfood/Scenario/QueueWorkers.lean; one script at seven budgets)",
        .proposed "embedded-budget-sufficient (proposed claim; reactive-scheduling, serving R10 and R12): the embedded budget of an owned operation covers its registration, its cleanup and its selected delivery, so no cut falls inside the operation; a cut inside is excluded and is no resumption (decisions rows 84, 226); no theorem states a sufficient budget; a finite control measures the least fuel of one helper's task at eight lengths of the receiver's continuation, and at one unit less the remaining work is lost and five later flushes do not end the root (Test/Program/QueueTraces.lean, Test/Program/SemaphoreTraces.lean and Test/Program/PoolTraces.lean, trace 7 of each; Pool's measures seven lengths); no bound is claimed; at a run the premise has one name, funded (src/Effect4/Run/Tape.lean), and funded_replays says what it gives; a journal's verdicts do not decide it",
        .proposed "wait-registration-no-gap (proposed claim; reactive-scheduling): the decision to wait and the registration are one transition, so each eligible waiter is retrying or owns a notification (decisions rows 221, 223; finite controls in docs/research/2026-10-05-claude-lead/tx-probes/TxModel.lean); the Queue model's half is proved on the first profile (queue-first-step-invariant, queue-first-run-flags), and the wrapper's run stays open; an instance at rest on one program is the planned goal queue_settled (Test/Dogfood/Scenario/QueueWorkers.lean)",
        .proposed "posted-task-decision-preserves (proposed claim; reactive-scheduling): a posted task keeps the typed state, with its execution identity, its owner, its receiver's token and a stale delivery (decisions row 225)",
        "posted-wake-debt-progress and a module's request progress: separate claims under named fairness, body-progress and budget premises; dispatcher service (flush_fair) does not give them (decisions rows 220, 225, 230)"] },
    { id := "R13", title := "A run's inputs are data: equal recorded inputs give equal replay observations"
      top := [`Effect4.Run.journal_replays]
      openParts := [.work "Config, route B: designed and not implemented (decisions rows 51 and 83)" "load inputs, the environment snapshot and the seed: designed (the 2026-09-10 Config route B), not implemented (decisions rows 51, 83)",
        .work "Config, route B: it restates the typed load when Config lands" "supplied values fit the admitted load requirements: restates M5 (loadsTyped, the retired ledger's typedState_load) when Config lands",
        "the service half of the signature as a recorded input: Built carries the row table only (decisions row 21)",
        .proposed "clock-unit-compatibility (proposed claim; translation-simulation): exact nanoseconds inside, with every recorded millisecond input kept in meaning by an explicit conversion; public nanosecond readings wait for the target's bigint contract (decisions rows 83, 231)"] },
    { id := "R14", title := "A sketch checks and explains its types: holes and the gap, graduality, the focus, minimal type slices and total marking"
      top := [`Effect4.SliceView.lattice_minimal, `Effect4.Program.holes_conservative,
        `Effect4.Program.sketch_weakening, `Effect4.Program.Sketch.hole_hasTy,
        `Effect4.Program.NodeHasTy.replace, `Effect4.Program.NodeHasTy.replace_envAt,
        `Effect4.Program.check_closed, `Effect4.Program.refusals_nil_iff,
        `Effect4.Program.hasTy_extSlotEnv, `Effect4.Program.callAt_rowTy,
        `Effect4.Program.annotate_eq_table, `Effect4.Program.Sketch.annotate_eq_table,
        `Effect4.Program.Sketch.table_fill, `Effect4.Program.EditSession.reached_view,
        `Effect4.Program.Sketch.check_filled_module]
      openParts := [.definition "the map of positions of a stored sketch" "sketch-renumbering (proposed claim; initial-algebras-folds): a stored sketch is pinned to the row count of its application; when the application gains a row before the hole table, a map of positions renames the program's operations, each operation keeps its row, and the sketch keeps its type; no theorem states it, and Eff has no map on its operations today; a stale hole is not refused as such, since it reads the row that now stands at its position (two red controls, Test/Program/SketchControls.lean); at the authoring surface a hole is its row's spelling, and no position is stale; the consumer is an author who adds a host row while a sketch is open (docs/research/2026-10-06-seat-SKETCH-receipt.md, open obligation 1; decisions row 291)",
        .definition "the admission of a sketch with its hole table, with a located refusal" "sketch-admission (proposed claim; residual-program-typing): a located refusal for a sketch with its hole table: signature admission at the extended application, raw formation of each hole row, and closed columns; Sketch.check is the checker's answer and admits no sketch to a later stage; the checker types a hole whose declared answer repeats a record field, which raw formation refuses; the consumer is the first tool that stores a sketch (the receipt, open obligation 2); since the variable rule, strict formation of a hole row's raw column gives its closed column too (Formation.closed_of_formed)",
        .proposed "column-graduality (proposed claim; context-requirements): under a hole row that declares the answer alone, omitting more gives the same answer, a smaller error and a smaller requirement, where each omitted address has no closed edge above it or its node's error is never; a closed edge is a place where a child's error enters a value type: the body of catchCause, catchIf, matchCause, onExit or exit, and the program of a fork; it is the one fact that a slice view of the error or of the requirement column owes (docs/research/2026-10-06-seat-LATTICE-receipt.md, section 7); read upward it is the completion of a type slice; with three declared columns an omission keeps the whole type where the focus's columns are closed, formed and in normal form (Sketch.check_omit); elsewhere the hole row is read in normal form, and an omission can change the type of the whole or be refused (the controls on a pair and on mapFromEntries, Test/Program/ReplaceControls.lean); a filling has no such premise; a finite census holds it at 4833 single omissions and 1033 whole masks of 201 programs, with none refused, and outside the premise 4 of 49 omissions are refused (docs/research/2026-10-06-seat-CENSUS-receipt.md, section 5.3); no goal states it; slice COLUMN",
        .proposed "marking-agrees (proposed claim; initial-algebras-folds): a checker that marks each local failure answers on every program, its first mark is the located refusal of explain, it has no mark exactly where the program is admitted, and a marked program is admitted modulo its holes when each mark is read as a hole; the first three clauses are proved for the list of refusals of the address table (the claim address-table), which is slow; open: a mark after a refused sibling, where the table's entry is not reached, and the fourth clause; the natural form of the pass is the checker over a monad, which rewrites the 65 fields of the checker's algebra and each proof that unfolds one, so it gets its own design; the one pass that answers every address is landed (annotate, the claim annotate-table), with the table as its specification; a marking pass is that traversal with a mark where it refuses (docs/research/2026-10-06-seat-TRACE-receipt.md, the section on the printer; decisions rows 302, 324); slice PASS",
        .definition "the expected type that an analysing rule passes to a part, as a function" "expected-type-slice (proposed claim; subtyping-algebra): each analysing rule of the checker has a minimal slice of its context that still expects the queried type: the row's declaration, the declared field, the cursor type; not stated",
        .proposed "checker-monotone (proposed claim; subtyping-algebra): with every eliminator and every test by equality reading a union member by member and total at never, and with no loop that binds one parameter at two covariant places, a typed term stays typed at a smaller type under a pointwise smaller environment, and a program stays admitted at a smaller type when a child is replaced by a program of a smaller type; false today at the tests by equality and at a loop with no cursor annotation (seat GAP's probes); the term guard and the guards of the converted rules are gone (slice UNGUARD, slice P2b); the match by bounds is landed, so the clauses on schemes and rows are gone, and its share at a template is proved (Bounds.matchArgsB_monotone; decisions row 303); the list rule, the exit rule, the option rule and the cause rule are converted (decisions row 304); it is the law of filling a hole at a smaller type and of the answer-only column slices, and the guarantee for an omission does not need it; its union groundwork is proved (union-rule-lift): each converted rule owes the three facts of UnionRule.Eliminator, a rule that reads two heads owes four member facts of an upper map, and the record rules owe UnionRule.Below; the fiber rule is converted (union-rule-extend), and a converted rule's full fallback is monotone at every smaller type (Eliminator.extendAll_mono); the TypeScript printer writes the type arguments at a join (typed-print-connector); at a row it needs the row's answer to read each parameter at co or bi (row-answer-polarity, by instantiate-respects-polarity), which every built-in row and atom scheme meets except Ref.make and Ref.set, whose answer reads the parameter invariantly, so the environment half fails there at nat below number (Test/Program/RowPolarity.lean, E4-POL-CE-001, decisions row 342); open: the proof over the whole checker (candidate N, decisions rows 282, 285, 292, 293, 298)",
        .definition "the gap as a leaf of `Ty` (slice GAPLEAF)" "gap-conservative, gap-necessary, gap-graduality and gap-exact-off-cells (proposed claims; subtyping-algebra, with R2 and R3 for the appended leaf): with one gap per hole, the gap check on a program with no gap is the checker; a program with holes that some hole table admits passes the gap check; an omission passes the gap check at a gap type that has the original's type as an instance; off invariant positions a program that passes the gap check is admitted by some hole table; at a cell the content converts by the rule with bounds, since the member-by-member rule accepts pairs with no witness; tested on finite models and not compiled (the study, sections 5.2, 5.5 and 5.6); the leaf Ty.gap is stage 6 of the study's plan, and the coordinator tells the owner before the append lands (decisions rows 282, 288); they replace the part gradual-checker",
        .definition "a data hole that waits at a frontier and takes a reply" "fill-by-term (proposed claim; translation-simulation): a reply of a term's value at a hole's frontier and the filled program have one observation; a data hole waits at a frontier as a host row does today, and a handler for a hole's operation waits for a consumer; designed and not compiled (the study, section 7)"] }
  ]
  planScope := [`Effect4, `Test.Dogfood.Scenario]

end Tools.Semantics
