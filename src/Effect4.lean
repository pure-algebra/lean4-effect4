-- The core alphabet: requirement rows, JSON, optics, and the optic at a key of a JSON
-- object with its laws (the model of every generated `Optic.id<S>().key(…)`).
import Effect4.Data.Row
import Effect4.Data.Ascii
import Effect4.Data.Json
import Effect4.Data.JsonNumber
import Effect4.Data.Optic
import Effect4.Data.JsonOptic
-- The content-addressed store as one trait (docs/research/2026-09-04-cas-trait-plan.md,
-- landed 2026-09-05), in dependency order: the digit strings and the strict UTF-8 of the
-- byte codec; the value tree `Val` with its one exact codec; the SHA-256 digest and the one
-- hex codec; the kind table; the shape language with the spec `Document` and the JSON
-- printer derived from it; the `Canonical` trait, its laws as fields, and the primitives;
-- the node (`version ∷ kind ∷ spec ∷ payload`), the typed `Ref` and the address lattice
-- proved once; the store with admission and roots; words (replay, closure, the layered
-- read, the outbox, verify); traits as annotation nodes; the generated instances of `Json`
-- and of the Schema carriers; the genesis (`Content Document`, so the meta-schema is the
-- zero-spec node); the pin and its generated instance at kind `source`.
import Effect4.Store.Carrier.Digits
import Effect4.Store.Carrier.Utf8
import Effect4.Store.Carrier.Val
-- The shape-free exact-image trait (U0, 2026-09-07): the views of the shared carrier the
-- Machine layer uses without naming a `Shape`; `Canonical.image` is the bridge.
import Effect4.Store.Carrier.Image
import Effect4.Store.Carrier.Image.Containers
-- The dictionary's exact embedding as a carrier, with composition (decisions row 440).
import Effect4.Store.Carrier.Exact
import Effect4.Store.Carrier.Digest
import Effect4.Store.Carrier.Kind
import Effect4.Store.Domain.Shape
import Effect4.Store.Domain.Canonical
import Effect4.Store.Domain.Clock
import Effect4.Store.Domain.RowCanonical
import Effect4.Store.Domain.Node
import Effect4.Store.Domain.Document
import Effect4.Store.Domain.Action
import Effect4.Store.Domain.Store
import Effect4.Store.Domain.Cas
import Effect4.Store.Domain.Word
import Effect4.Store.Domain.Traits
import Effect4.Store.Domain.Derived.Json
import Effect4.Store.Domain.Derived.Schema
import Effect4.Store.Domain.Genesis
import Effect4.Store.Domain.Pin
import Effect4.Store.Domain.PinDerived
-- The error channel everywhere.
import Effect4.Machine.Cause
import Effect4.Machine.Exit
-- The shared value foundation, Machine side (U0): the handle-kind and runtime constructor
-- tables, the `Value.*` spellings, and the generic cause/exit images over the carrier.
import Effect4.Machine.Value
-- The Schema data plane: the persisted carriers, annotations and raw authoring face.
import Effect4.Schema.Payload
import Effect4.Schema.Representation
import Effect4.Schema.Annotations
import Effect4.Schema.Document
import Effect4.Schema.Authoring
-- Service keys, the rc.112 scope state machine, the frame alphabet (`Prim`,
-- `PrimInterp`, `FrameFiber`).
import Effect4.Machine.Key
import Effect4.Machine.Scope
import Effect4.Program.Decision
import Effect4.Machine.Frames
import Effect4.Machine.Fold
-- Fiber ids and the supervision vocabulary the machine speaks.
import Effect4.Machine.Fiber
import Effect4.Machine.Supervision
-- The Effect TypeScript target: the Schema generator.
import Effect4.Codegen.Schema
-- The reference machine (docs/research/2026-09-03-deep-plan.md): one
-- program-carrying fiber machine over the rc.112 frames, the stores it drives,
-- the service map and the fiber context. Promoted from the
-- `workshop/Deep` spike on 2026-09-04; the old fiber and scheduler carriers
-- were retired the same day (`docs/research/2026-09-04-retire-old-machines.md`)
-- and the Flow route (the Effects-flow compile and its simulations) was
-- archived to branch `archive/flow-route` the same day
-- (`docs/research/2026-09-04-prod-cleanup-inventory.md`).
import Effect4.Machine.Fibers
import Effect4.Machine.Alphabets
import Effect4.Machine.Term
import Effect4.Machine.Stores
import Effect4.Machine.Context
-- The codegen targets, and the JSON target's text.
import Effect4.Codegen.Target
import Effect4.Codegen.Template
-- The AST relation (docs/research/2026-09-04-ast-relation-plan.md), lane A1:
-- the Effect TS program syntax `Eff` and its typing, first-order and
-- decidable throughout; the printer, the compile and the parser follow. `Eff`
-- is the one program IR of this library; it compiles to the frame alphabet the
-- Deep machine runs.
import Effect4.Program.Eff
import Effect4.Program.Fold
import Effect4.Program.LayerView
import Effect4.Program.TyFoldExtras
import Effect4.Program.TyClasses
import Effect4.Program.TyDecls
import Effect4.Program.TyExpand
import Effect4.Program.TyHead
import Effect4.Program.Bounds
import Effect4.Program.Polarity
import Effect4.Schema.Template
import Effect4.Schema.TyFaces
-- Lean types tied to `Ty` by the carrier fold, and their deriving step (decisions row 330).
import Effect4.Store.Carrier.Image.Record
import Effect4.Schema.Modeled
import Effect4.Schema.Modeled.Derive
-- The step language over `Ty`: field references, the normal-form certificate and the steps
-- (decisions row 330, slice L2).
import Effect4.Program.TyNormal
import Effect4.Schema.FieldRef
import Effect4.Step
import Effect4.Step.Elab
import Effect4.Step.Elab.Inputs
import Effect4.Step.Lists
-- Fields by name, and the modules' steps written as data (decisions row 330, slice L3).
import Effect4.Schema.FieldRef.Elab
import Effect4.Schema.Identity
import Effect4.Library.Semaphore.Data
import Effect4.Library.Pool.Data
import Effect4.Library.Queue.Data
import Effect4.Library.Latch.Steps
import Effect4.Library.Latch.Registration
import Effect4.Program.Typing
import Effect4.Program.Definitions
import Effect4.Program.Typing.Blame
-- A sketch (decisions row 288): a program with its hole table, and its check. Reachable from
-- this root, imported by no module of the API.
import Effect4.Program.Sketch
import Effect4.Program.Binders
import Effect4.Program.Scoped
import Effect4.Program.Authoring
import Effect4.Program.Authoring.Lifts
import Effect4.Program.Authoring.Rows
import Effect4.Program.Authoring.Atoms
import Effect4.Codegen.Authoring.Forms
import Effect4.Api.TestClock
import Effect4.Program.Authoring.Sugar
import Effect4.Program.Authoring.Declare
import Effect4.Program.Authoring.Loops
import Effect4.Program.Authoring.Mask
import Effect4.Program.Authoring.Defs
import Effect4.Program.Authoring.Module
-- A term at a declared type (`ascribe`): reachable from this root, imported by no module of the API.
import Effect4.Program.Authoring.Ascribe
import Effect4.Codegen.Print
import Effect4.Codegen.PrintTyped
import Effect4.Codegen.Diagnostics
import Effect4.Codegen.Read
import Effect4.Codegen.Metadata
import Effect4.Codegen.Templates
import Effect4.Program.Native
import Effect4.Program.Compile
-- The target profile as data and as specification (DB-09's three parts; S6a): reachable from
-- this root, imported by nothing in the API, so the library-root gate sees it here.
import Effect4.Program.Profile
import Effect4.Program.HostBoundary
-- Profile support, one judgment over the value tree and the program's literals (M2).
import Effect4.Program.ProfileSupport
-- The provision algebra (docs/research/2026-09-04-provision-algebra.md): `Row.diff`, the
-- layer signature `LayerTy` and its laws, the layer term `LayerTerm` over `Eff` bodies,
-- `App` (`Effect.provide`), the build specification (its totality theorem was cut at
-- `b08f3b58`; restoring it is owed under R5), and the compile-route runs of the docs deployment.
import Effect4.Program.Provision
-- Configuration as an algebra: rc.112's `ConfigProvider` in its `makeSource`/`makeOrElse`
-- normal form (a fallback monoid under a path-transformation action), the `Config` reader with
-- its tri-state resolution, dotenv substitution with fuel, and the configuration requirement
-- row (`docs/research/2026-09-04-production-standards-spike.md` §4).
import Effect4.Program.Config
-- The configuration values as an exact image of the shared carrier with their six-frame
-- admission (U0; U1c makes them the carrier plus the admission).
import Effect4.Program.ConfigValue
-- The canonical bytes of a program (2026-09-04; one trait since 2026-09-05): the
-- generated `Canonical (Eff NativeOp)` and its family, then the Wire face over
-- it — `encodeProgram`, `decodeProgram`, the round trip and exactness as
-- theorems, the corpus held to the goldens — so a program crosses the store,
-- the OCaml host and the daemon and comes back as exactly itself. `ocaml/eff`
-- implements the same rule in OCaml.
import Effect4.Store.Domain.Derived.Program
import Effect4.Store.Domain.ProgramWire
-- The application face: one module, the whole pipeline (type, print, compile,
-- run; the Schema syntax), answering syntax and never text. Import this.
import Effect4.Api
import Effect4.Program.Stream
import Effect4.Api.HostSession
import Effect4.Api.Runner
import Effect4.Api.RunnerBytes
-- The application surface (2026-09-17): a built program, its author, its run, its daemons.
import Effect4.Api.Built
import Effect4.Store.Carrier.Fold
import Effect4.Program.FoldOf
import Effect4.Program.Checker
import Effect4.Program.Typing.Agreement
-- The focus at an address (decisions row 292): the sub-program, its environment and its type.
import Effect4.Program.Typing.Focus
-- The address table (decisions row 302): each address with its environment and the checker's
-- answer, the list of refusals, and the environments of the term slots.
import Effect4.Program.Typing.Table
-- The splice of the address table after an edit that keeps its focus's type.
import Effect4.Program.Typing.Splice
import Effect4.Program.Edit
import Effect4.Program.Typing.PartsTable
import Effect4.Program.SketchWire
import Effect4.Store.Domain.ShapeRead
import Effect4.Program.Typing.Call
import Effect4.Program.Typing.Annotate
import Effect4.Api.Author
-- Portable program data, its admission and its generated readings (decisions row 439).
import Effect4.Api.Object
import Effect4.Api.Session
import Effect4.Api.Supervision
import Effect4.Run
-- What a tool reads off a run: the machine's view, the raw replay, the tape, a funded run, rest.
import Effect4.Run.Tape
import Effect4.Run.Method
import Effect4.Run.Runner
-- What the native kit lowers (`ocaml/kit/`): the call tree's runs, the checker, the carriers' images.
import Effect4.Run.Kit
-- The entry modules a user imports (decisions row 332): authoring, emitting, and the prebuilt
-- composed modules. `Effect4.Run` above is the fourth, and `Effect4.Laws.Author` the fifth.
import Effect4.Author
import Effect4.Emit
import Effect4.Library
-- Foreign-source ingestion tables and the forms table. The foreign corpus's spellings are the
-- ingest tool's (`tools/Drivers/StyleSyntax.lean`).
import Effect4.Ingest.Taxonomy
import Effect4.Codegen.Forms
-- The words of a step term that the composed modules share, in the namespace `Effect4.Modules`.
import Effect4.Library.Words
-- The composed modules, programs over the authoring surface (decisions row 255): the Queue's
-- cell and its steps.
import Effect4.Library.Queue.Cell
import Effect4.Library.Queue.Steps
-- The shared pieces of a module that waits (decisions rows 221, 238 and 240), and the Queue's
-- first operations over them.
import Effect4.Library.Waiting
import Effect4.Library.Queue.Ops
import Effect4.Library.Queue.Defs
-- Semaphore's cell and its five steps (decisions row 265).
import Effect4.Library.Semaphore.Cell
import Effect4.Library.Semaphore.Steps
-- Semaphore's first operations, with the protected permit (decisions rows 259 to 261 and 276).
import Effect4.Library.Semaphore.Ops
import Effect4.Library.Semaphore.Defs
-- Pool's cell and its six steps (decisions rows 267 to 269 and 276).
import Effect4.Library.Pool.Cell
import Effect4.Library.Pool.Steps
-- Pool's first operations: `Pool.make`, `Pool.use` and the close that `make` registers
-- (decisions rows 267 to 269, 276 and 279).
import Effect4.Library.Pool.Ops
-- Stream's source, steps and operations (decisions row 309).
import Effect4.Library.Stream.Source
import Effect4.Library.Stream.Steps
import Effect4.Library.Stream.Ops
-- The checked cache of a type fold, for memoized folds (the claim `fold-cache-local-agreement`).
import Effect4.Program.TyCache
-- An application: named programs with typed parameters over one row table (decisions rows 307
-- (9) and 336 (9); the claims packet's slice APP), and claim records and banked entries
-- (decisions row 378 (1), (7) and (23)).
import Effect4.Program.Authoring.Application
import Effect4.Program.Authoring.Claims
-- A path relocated, and the layer references of a moved subtree (decisions row 336 (6)).
import Effect4.Program.Address
-- A sketch checked through its layer references, and its edit session (decisions row 373 (7)).
import Effect4.Program.Typing.Source
import Effect4.Program.Typing.SourceSession
-- An application as one Effect service: its block of definitions (decisions row 378 (20)).
import Effect4.Program.Authoring.ApplicationService
import Effect4.Program.Services
import Effect4.Program.Handler
-- A row namespace as an Effect service: its key and its accessors (decisions row 378 (19),
-- slice E3).
import Effect4.Codegen.RowServices
-- The banked Ref cache: a cache of a list beside storage, and its model (decisions row 378).
import Effect4.Library.Ref.Cache
import Effect4.Library.Ref.CacheModel
-- The program interface's codegen face, in the namespace `Effect4.Api`: printing, reading,
-- module emission and checked reading (the codegen refactor's CR-0, decisions row 392).
import Effect4.Api.Codegen
import Effect4.Library.Stream.ArrayModel
import Effect4.Schema.Prepare
import Effect4.Program.Typing.SourceDocument
import Effect4.Run.LiveRecord
import Effect4.Tool.Origin
import Effect4.Tool.Serve
import Effect4.Tool.Workspace
import Effect4.Tool.Exchange
import Effect4.Tool.Methods
import Effect4.Tool.Native
import Effect4.Tool.Wire
import Effect4.Run.Preview
import Effect4.Program.Typing.Suggest
import Effect4.Program.Check
import Effect4.Program.Typing.FillSet
import Effect4.Format

/-!
# Effect4

The application API and functional utilities for a closed, first-order effectful core.
The separate `Effect4.Laws` root imports the proof graph; this root never reaches it.
-/
