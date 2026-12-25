# Effect4 architecture

The measured map is `make gen-architecture`'s report, `.lake/gen/architecture-map.html`: every
area of the tree at its declared height, the imports between them as the parser reads them, the
typed-state proof stack as it lands, the file map by role, and every import against the direction
this document states. It is regenerated from the tree when wanted and never committed
(`docs/GENERATED.md`, group `architecture`); the roles and the layering it checks against are
declared in `tools/Tools/ArchitectureRoles.lean`. This document is the prose; the map is the
measurement.

## Dependency direction

```text
effects (external: signatures, programs, laws)      typescript (external: syntax, rendering)
        |                                                    |
Data (Row, Json, Optic, Ascii)      Machine (Cause, Exit, FiberId, supervision vocabulary, ServiceKey)
        |                        |                          |                              |
Machine: the frame alphabet (Prim, PrimInterp, FrameFiber) and the Scope state machine
        |
Machine: the fiber machine over the frames; its stores (the memo world included); the service map and the fiber context
        |
Program: Eff (the program IR), typing, printer, native alphabet, compile to frames
        |
Api: the application face (type, compile, run); Api.Codegen, its codegen face (print, read, emit; Schema syntax)
Program (the authoring surface) -> Modules: the words of a step term and the shared waiting wrapper, then the composed modules (the cell, the steps and the first operations of the Queue, of Semaphore and of Pool)

Effect4: Api and the functional utilities, including Config / ConfigValue / Provision
Machine and Program -> Effect4.Laws: the separate proof graph; no reverse import

Schema (carrier, annotations, checker, authoring) -> Codegen (profile, Schema generation)
Store (Val, one byte codec, Canonical, Kind, Ref, node, store, word, traits)
Arch (JSON numbers, structural acceptance of Schema documents)

OCaml5 (lake library, src/OCaml5): the OCaml syntax the LCNF backend prints (with its
generated fold, printer and checker), the LCNF backend, the Eff emitters; imports
Effect4.Machine and Effect4.Api; Tools and Conform.Effect4 consume it -> ocaml/ (the dune workspace)

Tools (lake library, tools/Tools): Effect4-side --run drivers over Program,
Codegen, OCaml5.Eff.World and Test.Program.Gen; runtime and Laws do not import them
Conform (tools/Conform): generic reflection/checking below its Effect4-specific adapters;
OCaml5.Lcnf consumes the generic Source/Lcnf utilities, never Conform.Effect4
```

Arrows point from what is imported to what imports it. `Api` imports the
Program and Schema faces and the codegen's refusal alphabets (`src/Effect4/Codegen/Refusal.lean`),
and no other codegen module. `Api.Codegen` imports `Api` and the codegen, and the root `Effect4`
imports both; callers and selected batteries import `Api` or `Api.Codegen`. From `Program`,
`Machine` imports only the type data a record term stores, `Program.TyCore` and `Program.TyEq`
([record contract](git:98a29895b800556365a2edc9924f3ed12787b820:docs/research/2026-10-03-data-language/record-contract.md)). It never imports
`Eff`, typing or the checker. The persisted Schema data plane stays below Machine. The type-directed
boundary in `Schema/Codec` sits above Program's value admission and uses Machine's
existing value images; `Api` imports that boundary, and its proofs live under
`Laws/Schema/Codec`. Machine does not import the boundary. The external packages are pinned
by exact commit in `lakefile.toml` (`effects`, `typescript`, and `hash` for the
store's SHA-256). Effect4 depends on them, never conversely, and re-declares
none of their carriers. `Codegen.Types` projects normalized core types into the
dependency's structural `TypeRef` and parses the supported legacy type strings at
that boundary. It does not import the renderer; stored `Ty` and `Row` data remain
unchanged. The target carrier retains source annotations and binding distinctions
for validation above the canonical expression reader.

Lean's module system (decisions row 200) covers the core modules outside `Laws` that reach
no package or only `hash`. Such a module opens with `module`, imports with `public import`, and declares in
`@[expose] public section`. A proof edit inside one leaves its importers fresh.
A hand-written module that imports nothing else of the library imports `Effect4.Data.Equality` (row 457).
The tactics compiled to native code (`Effect4Tactics`) do not: they import only Lean, so a core edit leaves them as they are. Seven
specialization sites and their importers stay non-module (decisions row 202, ruled (a)). `Laws`,
the core modules that reach `effects` or `typescript`, `Test`, `tools` and `OCaml5` stay non-module. The audit roots stay non-module too, so the
axiom gate reads every proof body, and the gate refuses a module root.

## Source tree

The retained Schema boundary contains the raw carriers and authoring constructors,
`Bridge` for the program type arrow, `Codec` for type-directed JSON, and `OfShape`
for the Store shape arrow. Row 39 retires the separate field-admission judgment,
program image, annotated-field generator and recursive annotation traversal.
Pure `Store/Domain/Shape` imports no Schema module; `Store/Domain/Canonical` owns
`Canonical.document` through `Schema/OfShape`, and Domain/Node/Genesis retain
schema-node and address construction. (`Schema/Transform` and `Schema/Endpoint`,
the second authoring plane, were deleted on 2026-09-18 under the ontology note §3.)

| Area | Responsibility |
| --- | --- |
| `src/Effect4/Data` | requirement rows, JSON, lawful optics |
| `src/Effect4/Machine` (`Cause.lean`, `Exit.lean`) | `Cause` and `Exit`, the error channel everywhere |
| `src/Effect4/Machine` (`Fiber.lean`, `Supervision.lean`) | `FiberId`; the fork, observer, scope and race vocabulary the machine speaks |
| `src/Effect4/Machine` (`Completion.lean`) | the external answer data and Ref key, below both the scheduler and stores |
| `src/Effect4/Machine` (`Key.lean`) | `ServiceKey`, its universe and transport |
| `src/Effect4/Machine` (`Integers.lean`) | the evaluation of the integer rows (decisions row 319): `intAdd`, `intSub`, `intLt`, `intEq` and `intNeg` on the two integer frames, exact and unbounded; `Profile.grow`, the one addition that can leave a target's profile, where the bound is written once (the integers packet, slices 6 and 7). `NativeAtom.eval` reads it for `plus`, `minus`, and `lt` and `eq` at `int` |
| `src/Effect4/Machine` (`Frames.lean`, `Scope.lean`) | the rc.112 frame alphabet and single-fiber step, and the `Scope` state machine |
| `src/Effect4/Machine` (`Fibers.lean`, `Wake.lean`, `Timer.lean`, `Stores.lean`, `ContextMap.lean`, `Context.lean`) | the reference fiber machine (`RunMachine`, `drive`, `replayEval`, `runSyncExit`), the shared wake protocol (`WakeList`, `Owed`, `WakeMode`; DB-13), the logical clock (`TimerStore`, the `advance` decision; DB-14), the stores including the memo world, the service map and the fiber context |
| `src/Effect4/Laws/Machine` | the frame and store invariants, value images, scope restoration, clause theorems and witnesses; resumable fuel, observation and scheduling laws; composition and execution receipts |
| `src/Effect4/Laws/Machine/Integers.lean` | the integer model and the rows' laws (decisions row 319): `toInt?` and `ofInt`, an exact embedding of `Int` into `Val`; `intAdd_spec`, `intSub_spec`, `intLt_spec` and `intEq_spec`; closure on `int`, no handle in an answer, and conservativity on two naturals. `NativeAtom.sound`, `atomFits`, `atom_progress` and the two handle laws read it |
| `src/Effect4/Laws/Machine/IntegerProfile.lean` | the profile's judgment of the one growing addition (decisions row 321): `Within`, `growIn` and `intAddIn`, the checked addition with the bound as an argument; with both arguments inside the profile it answers exactly when the reference answers inside it (`intAddIn_eq_some_iff`, the pointer of the claim `profile-plus-exact`) |
| `src/Effect4/Program` | `Eff`, `typeOf`, the native operation alphabet, `compile` and `interpOf`; `Ty.lean` owns raw type data, constructive ordering, normalization and checked canonical representatives, with semantic membership laws in the separate Laws graph; `Provision` — the requirement algebra (`Row.diff`), the layer signature `LayerTy` and its laws, the build specification and its totality theorem, and the docs deployment as compile-route runs (`git:98a29895b800556365a2edc9924f3ed12787b820:docs/research/2026-09-04-provision-algebra.md` (untracked working note)); the layer term `LayerTerm` is a member of the `Eff` family since the join of 2026-09-07 (`Eff.lean`), typed in `Typing.lean` and compiled by path (`Compile.lean`'s `compileLayer`: a layer is a subterm, its identity its path, its build `EffName` continuations at Points); `Config` — rc.112's `ConfigProvider` as a fallback monoid under a path-transformation action, the `Config` reader with its tri-state resolution, dotenv substitution with fuel, and the configuration requirement row (`git:98a29895b800556365a2edc9924f3ed12787b820:docs/research/2026-09-04-production-standards-spike.md` (untracked working note)) |
| `src/Effect4/Api` | the application face (`Api.lean`), and its codegen face (`Api/Codegen.lean`): printing, reading, module emission and checked reading, and the Schema syntax, in the namespace `Effect4.Api`. The split keeps the codegen out of the interface's import closure (the codegen refactor's CR-0, decisions row 392) |
| `src/Effect4/Author.lean`, `src/Effect4/Run.lean`, `src/Effect4/Emit.lean`, `src/Effect4/Library.lean`, `src/Effect4/Laws/Author.lean`, `src/Effect4/Laws/Author/Explain.lean` | the five entry modules of decisions row 332, and `#explain` and `#obligations`, imported on their own (row 332, amended 2026-10-09). A user's file imports these and the composed modules' own files. Each re-exports and declares nothing. Each source file's exposure is declared data in `tools/Tools/ArchitectureRoles.lean` (`exposures`), and `#exposure_report` (`git:2233ebd5fec8e7ade9ed7742d6a2364eddea26d6:tools/Tools/Exposure.lean`) reads the acceptance programs' imports against it |
| `src/Effect4/Format.lean` | the text of a carrier, imported on its own: `Repr` and `ToString` at low priority from a carrier's canonical print, so an instance of the carrier's own stays. No module of the core imports it but the root |
| `src/Effect4/Run/Basic.lean` | the run API: a run opened from a built program, its rows, its journal, and the reactor's loop |
| `src/Effect4/Run/Tape.lean` | what a tool reads off a run, in the namespace `Effect4.Run`: executable definitions of the core over the run API (`src/Effect4/Run/Basic.lean`). It holds the machine's view (`MachineView`, `machineView`), and the decision of a journal row (`decisionOf`, `Position`). It holds the raw replay of a decision tape (`replayFrom`, `machineOf`, `enoughFor`). It holds the tape of a journal (`tapeFrom`, `tapeOf`), a funded run (`funded`) and a machine at rest (`atRest`). A tool that inspects a recorded run imports the `Effect4` root alone. The file is no `module` file: it imports `Effect4.Run.Basic` (decisions row 202) |
| `src/Effect4/Laws/Run/Rows.lean` | what a row of a run keeps and what it changes, for every session and every run. Playing rows keeps the run's name, budget and profile. A row that holds a call or receives a reply is inert. A reply application consumes the selected call only (`applied_selects`). A control retires the held calls whose guard it removed (`control_retires`) |
| `src/Effect4/Laws/Run/Tape.lean` | the laws of the tape, beside `play_controls_eq_replay` (`src/Effect4/Laws/Run.lean`). A journal's machine is the raw replay of its tape (`tape_replays`, the pointer of the registry claim `run-tape-replay`). The four laws of the journal's cut hold for every run and every list of rows (`tapeFrom_append`, `tapeFrom_cut`, `tapeFrom_cut_replays`, `tapeFrom_position_replays`). The machine of a funded run is the raw replay of its tape's decisions (`funded_replays`) |
| `src/Effect4/Laws/Slice/Lattice.lean` | the generic theory of type slices, for R14. No statement names `Eff`, `Ty` or the checker. A type slice is the list of its kept sites (`Slice`), ordered by inclusion. A view is a monotone map from the type slices of one program to one column of types (`SliceView`), and it owes that one fact. For every view, validity is upward closed, a minimal valid slice exists below each valid slice, and the one-pass descent returns one with one question for each site (`descend`, `descend_minimal`, `descend_asks`). A refined query has a minimal slice below, and the join of two valid slices is valid. `SliceView.lattice_minimal` is the pointer of the registry claim `slice-lattice-minimal`. The battery is `Test/Program/SliceLattice.lean` |
| `src/Effect4/Program/Sketch.lean` | a sketch (decisions rows 288 and 291): a program with its hole table. A hole is a host row with a unit request and three declared columns (`Row.hole`). The hole table stands after the application's rows (`SigApp.withHoles`), hole `k` is the operation at position `k` after them (`Sketch.hole`), and `Sketch.check` is the checker at the extended typing signature. The two edits of a sketch are `Sketch.fillAt` and `Sketch.omitAt`, over `Node.replaceAt`. `Sketch.focusAt` is the focus at an address of a sketch. The module adds no constructor, no rule of the typing judgment and no wire tag. It is not a Lean module (decisions rows 200 and 202) |
| `src/Effect4/Laws/Program/Sketch.lean` | the laws of a sketch, for R14. A hole table is an extension of the application's typing signature (`SigApp.withHoles_extends`). A program that performs no hole is checked the same with any hole table (`holes_conservative`). More holes keep a sketch admitted, and the checker reads no later row (`sketch_weakening`). A hole has its declared type in every environment (`Sketch.hole_hasTy`). A filling of the focus's type keeps the sketch's type (`Sketch.check_fill`), and so does an omission whose hole row declares that type exactly (`Sketch.check_omit`). The two edits are stated again at the focus that `Sketch.focusAt` answers (`Sketch.check_fill_focusAt`, `Sketch.check_omit_focusAt`), so a tool has every premise in hand. The battery is `Test/Program/SketchControls.lean` |
| `src/Effect4/Laws/Program/Typing/Replace.lean` | the replacement law of the typing judgment, for R14. A typed node splits at an address of a program into an environment and a type of the focus, and a program of that type stands in its place under every extension of the typing signature (`NodeHasTy.replace`, the pointer of the registry claim `typed-replacement`; `hasTy_replace` and its five siblings; `check_replace` at the checker). `NodeHasTy` holds the six judgments by the node's sort and adds no rule. The step `NodeHasTy.child_step` has one case for each arm of the generated `Node.child`. The step lemma also says that the step function answers the child's environment, and `NodeHasTy.replace_envAt` folds it: the pointer of the registry claim `focus-function`, with `NodeHasTy.replace` as its corollary. The battery is `Test/Program/ReplaceControls.lean` |
| `src/Effect4/Laws/Program/Typing/Closed.lean` | the checker gives a formed program closed types (`check_closed`, the pointer of the registry claim `checked-types-closed`; `typeOfProgram_closed`; `AdmittedProgram.closed`), for R14. It holds one lemma for each type operation of the checker, and the annotations of a program as a fold (`Formation.programAnnotations_all`). The law of that fold is in `src/Effect4/Laws/Program/PathFold.lean`: a positional fold, through a homomorphism that reads no position, is the plain fold. The battery is `Test/Program/FormationClosed.lean` |
| `src/Effect4/Program/Typing/Focus.lean` | the focus at an address, for R14 (decisions rows 292 and 296): the sub-program, its typing environment and its type. `NodeEnv` is what a node's typing judgment reads from above, in three shapes. `Node.childEnv` is the step, with one case for each arm of the generated `Node.child`, and `Node.envAt` is its fold along a path. `focusAt` adds the checker's type at a program. It changes no line of the checker and stores nothing |
| `src/Effect4/Laws/Program/Typing/Focus.lean` | the laws of `focusAt`, for R14: its answer is the sub-program at the address, typed there (`focusAt_typed`); on a typed program it answers at every address of a program (`hasTy_focusAt`, `check_focusAt`); the replacement law holds at its answer with no existential (`hasTy_replace_focusAt`, `check_replace_focusAt`). The battery is `Test/Program/FocusControls.lean` |
| `src/Effect4/Program/Typing/Table.lean` | the address table of a program, for R14 (decisions row 302). `Node.addresses` lists every address, in the order of the generated path fold. `table` has one entry for each: the typing environment by `Node.envAt`, and at a program the checker's answer. `refusals` is the distinct refusals of the entries. The slot table (`ExtSlot`, `Node.extSlotTerm`, `Node.extSlotEnv`) answers the term and the environment of the five term slots whose rule extends the node's environment. It is a specification: each entry costs up to one check of the program. It changes no line of the checker |
| `src/Effect4/Laws/Program/Typing/Table.lean` | the laws of the address table, for R14: the address list holds exactly the addresses of a node's nodes (`mem_addresses_iff`, from `Node.mem_foldList_iff` in `src/Effect4/Laws/Program/PathFold.lean`); the head of the refusals is the located refusal of `explain` (`refusals_head`), and the list is empty exactly when the checker admits the program (`refusals_nil_iff`, the pointer of the claim `address-table`); on a typed node the term in a slot has a type at the slot's environment (`hasTy_extSlotEnv`, the pointer of the claim `term-slot-environment`). The battery is `Test/Program/TableControls.lean` |
| `src/Effect4/Program/Typing/Annotate.lean` | the address table in one traversal, for R14 (decisions row 324): `Annotate.check` and its six siblings are the checker's seven functions with a record at each node, and `annotate` answers the table's entries. It changes no line of the checker |
| `src/Effect4/Laws/Program/Typing/Annotate.lean` | the law of the traversal: `annotate` answers the address table at every program (`annotate_eq_table`, the pointer of the claim `annotate-table`), by a mutual induction against `tableAt`. It has no battery: the law covers each line of the seat's (decisions row 324) |
| `src/Effect4/Program/Typing/Call.lean` | the checked instance of a host call at its address (decisions row 310, point 6): `callAt` projects the operation, the request's type, the row's two columns and the row's bindings (`rowBindings`) at that request from the focus at the address; `calls` lists every call of a program with its instance. It changes no line of the checker |
| `src/Effect4/Laws/Program/Typing/Call.lean` | the law of the call instance: where `callAt` answers, the node is a call, and the row check at the request's type answers the instance's columns and its bindings (`callAt_rowTy`, the pointer of the claim `call-instance-address`; `checkRow_rowBindings`). The battery is `Test/Program/CallInstance.lean` |
| `src/Effect4/Program/UnionRule.lean` | one combinator for a rule of the checker that reads a type by its union members (decisions rows 285 and 293). A member rule answers at one union member, or refuses it. `UnionRule.lift` asks it at every union member of the target's normal form and joins the answers, from the least answer of the carrier (`UnionRule.Answer`: a type, or a pair by component). The record field read and the overwrite are its instances (`src/Effect4/Program/Record.lean`). A converted eliminator has two interim parts here (decisions rows 292, 296 and 298): `UnionRule.liftOne`, the guarded rule, and `UnionRule.extend`, the extended rule. The module depends on `Ty` alone and holds no `match` on a type |
| `src/Effect4/Laws/Program/Order.lean` | a join in Lean core's order classes, stated once (decisions row 300): the least upper bound as a rule and the monotone law in a preorder (`Order.max_le`, `Order.max_mono`), and the three equations in a partial order (`Order.max_comm`, `Order.max_idem`, `Order.max_assoc`), which core has for a linear order only. The join equations of `CTy` and `ErrTy` are one application each. It declares no instance |
| `src/Effect4/Laws/Program/Member.lean` | the one judgment of membership of a value in a type. `MemberAt r v t` has one rule for each way in: a union's side, a declared name's body, and a head whose every question holds (`Val.obligations`). A `Reading` holds the name table, the allocation table and the condition at a capability head. `MemberIn` and `Typed.Fits` are two readings. `MemberAt.map` and `MemberAt.congrOver` are the two congruences, and `member_sub` and `member_normalize` are the order laws. `MemberAtoms.lean` holds one theorem over the atom table, `MemberRecord.lean` the record operations, and `MemberTables.lean` the head members at a declared name |
| `src/Effect4/Laws/Program/UnionRule.lean` | the laws of the lifted rule, for R14. `lift_laws` is the pointer of the registry claim `union-rule-lift`: the answer at `never`, at one union member and for one normal form, the monotone law (`lift_mono`, under `Below`), and the transfer of a property from the union members (`lift_transfer`). Its form for membership at a declared name is `member_liftIn_transfer` (`src/Effect4/Laws/Program/MemberTables.lean`). An eliminator of one covariant constructor owes three member facts (`Eliminator`), and its lifted rule answers exactly below the constructor's image (`Eliminator.adjoint`). At types the lifted rule is the one map with its four properties (`lift_unique`). `Eliminator.extend_laws` is the pointer of the registry claim `union-rule-extend`: the contract of a converted eliminator, stated once for every `Eliminator`. The order is read in Lean core's classes (decisions row 300): `AnswerOrder.ofCore` makes a carrier with those classes a carrier of answers, `subN_iff_le` reads the checker's order on raw types as the order of canonical types, and `Eliminator.adjoint_le` states the adjoint form in `≤`. The join law is an equation through one lemma, `lift_union_eq_of`, at a type, at a pair of types and at a carrier whose order is antisymmetric. The batteries are `Test/Program/UnionRule.lean` and `Test/Program/Order.lean` |
| `src/Effect4/Laws/Program/Eliminators.lean` | the member facts of each converted eliminator, one section for each rule (decisions row 298). The fiber rule is the first: `Member.fiber_eliminator`, `Member.fiber_one`, `Member.fiber_closed` and the upper form `fiberTy_upper`, which each use site reads with `fits_subN`. The list rule, the exit rule and the cause rule have their sections, each an extended rule; the cause rule reads two heads and has four member facts of an upper type (`causeUpper`). The option rule is the guarded rule alone, with its connector to the rule that `Decision.arms` held before (`optionTy_eq_normal`; decisions row 304). The battery is `Test/Program/Eliminators.lean` |
| `src/Effect4/Program/Bounds.lean` | the match of a template by bounds (decisions rows 299 and 303). `cands` walks a template and a request together, and gives each occurrence of a parameter the request's type there. `solve` binds each parameter to the join of its lower bounds. `matchB` keeps the bindings where the request is below the template's instance at them, and `matchArgsB` checks an argument list at one list of bindings. `termGuard` and `matchTerm` are the term guard: the interim test at a binder term, which goes with the typed print. The callers are `Scheme.apply` (`src/Effect4/Program/NativeAtom.lean`), `checkRow` and `bindTerm` (`src/Effect4/Program/Typing/Rules.lean`). It imports `Ty` alone |
| `src/Effect4/Laws/Program/Bounds.lean` | the laws of the match by bounds, for R4 and R14: sound by its guard, least, complete (`matchB_complete`, the pointer of the registry claim `template-match-complete`), monotone in the arguments (`matchArgsB_monotone`), one match for one normal form, and the reach of the laws (`TemplateOK`, `templateOKb`). Two conservative laws name the match by first occurrence, which the checker no longer calls; they go with it. The battery is `Test/Program/BoundsControls.lean` |
| `src/Effect4/Laws/Program/Registration`, `ScopeKeys.lean` | at most one start for each registration of a finalizer, for R11. `Book.lean` reads one fiber's events as a stack of open registrations, and `Reading.lean` gives the same reading as a fold of the trace (`readBook`). `Frames.lean`, `Step.lean` and `Command.lean` keep the books along a pop, a step and a command. `Run.lean` holds the claims for every reachable machine (`reading_accounts`, `exited_starts_all`). `ScopeKeys.lean` holds the claim for a scope's finalizers up to the close (`leaves_for_good`) |
| `src/Effect4/Laws/Program` | value typing and progress, denotations, agreement and simulation; the term scheduler, evaluator, replay and observations; `RuntimeR.replay_rel` relates loaded frame/reference machines for every tape and compile/command budget, while `beh_eq_ref` compares their observations under sufficiency receipts. `Program/SigApp.lean` owns `SigApp`. `Program/Typing/SignatureSupport.lean` owns `SigExtends` and fold agreement. `Laws/Program/Signature.lean` retains `LawfulSig` and the typing laws (rows 111–116). `Laws/Program/Typed/` is the typed-state proof graph in import order: `Membership` (values, the one module that cases on `Ty`), `Residual` (the protocol-typed program judgment and the posts), `Adequacy` (the handler-adequacy rules, between `Residual` and `Stack`), `Contracts` and `Stack` (frames closed under world growth, the walk), `Scheduler`, `Assembly` (the assembled state and the ledgers), `ExitConnector` (the bridge to the meaning layer's `ExitHasTy`), `Seq` (the `seqR` sequencing lemma); `M3bWorld`'s ledger report and audit run at the foot of `Assembly.lean`, where its last goal (`preds_savedOk_mono`) is declared |
| `src/Effect4/Laws/Program/DenoteRows.lean`, `DenoteRowsAppend.lean`, `DenoteRowsR.lean`, `Folds/DenoteRows.lean` | the meaning of the row table (DI-69, decisions row 310). `DenoteRows.lean` holds the row table as an alphabet, a family and a signature of the algebra package; the fragment `StraightRows`, which admits `catchIf`; the call tree `denoteRows` over the stores and the rows; a host as a handler and a reply tape as one host. `DenoteRowsAppend.lean` holds C2 for host rows (`meaningUnder_append`). `DenoteRowsR.lean` holds the erasure law: the reference machine's term is the call tree (`denoteR_straightRows`). The fold file generates the two algebras. The battery is `Test/Program/DenoteRowsContract.lean` |
| `src/Effect4/Laws/Program/ControlTree.lean`, `ControlTree/` | the one meaning of a program (owner, 2026-12-25). `ControlTree.lean` holds the fold `treeOf`, and `Equal.lean` the equality of trees with its congruence. `OneFiber.lean` holds the reading at one fiber (`flat`, `flatProgram`) and its monotone law. `Blocks.lean` relates that reading to the block meaning and to `EffEquiv`. `BlockMeaning.lean`, one level up, defines the block meaning as the reading and gives one equation for each program form |
| `src/Effect4/Laws/Program/Agreement/Follows.lean` | one fiber follows a budgeted call tree: the relation (`Follows`), the quiet steps around it (`Steps`), and one law for each shape of the frame machine. The law of a frame (`Follows.frame`) holds the cases of a cut, a wait and a divergence once. `Agreement/Blocks.lean` proves each program form with it |
| `src/Effect4/Laws/Program/Table` | the raw statement at a row table (DI-57, decisions row 310). `Hooks.lean` holds the three hook lemmas: related machines prepare the same store and related code for an answer, at any row table. `Agreement.lean` holds `RunEqRefTable` and its theorem `run_eq_ref_table` (decisions row 314; DI-23 deleted the preloaded answers). `Hooks.lean` also holds that a prepared answer keeps the store invariant. The reference machine takes the row table in `InterpR.lean`, `EvaluateR.lean` and `RuntimeR.lean`, each at a default of the empty table |
| `src/Effect4/Laws/Api/SessionRef.lean`, `SessionMeaning.lean`, `SessionMeaningBlocks.lean` | the session's two statements (decisions row 310). `SessionRef.lean`: a funded run's reading is the reference machine's replay of its tape (`session_eq_ref`, a theorem by `session_eq_ref_of_raw` from `run_eq_ref_table`). `SessionMeaning.lean`: a run's reply tape, the premise `hostDriven`, and the session prefix (`session_settled`). `SessionMeaningBlocks.lean`: what such a run means on definition blocks, on loops and with no loop (`denoteRows_eq_session`). The batteries are `Test/Program/TableReference.lean` and `Test/Api/SessionMeaning.lean`: their lines are the goals' finite evidence |
| `src/Effect4/Step.lean`, `src/Effect4/Step` | the step language: `Step`, a pure term over a module's cell, with its elaborators, named inputs, lists and renaming, in the namespace `Effect4.Modules` (decisions row 330) |
| `src/Effect4/Library` | the composed modules: programs over the authoring surface, in a layer of the runtime root above `Program` (decisions rows 255 and 332). Each module's model stands beside its steps, and the encoding table that a model reads is `Table.lean`. `Queue/` holds the Queue's cell (`Cell.lean`: its type at a message type, and its initial value) and its six step terms (`Steps.lean`). Each step is one pure term over the cell's value. It holds the first operations too (`Ops.lean`): `bounded`, `offer`, `take`, `poll` and `size`, each a library program over the steps. The module exports no row, and it adds no handle type: a queue's handle is its cell's `Ref`. The pieces of a step term that name no module are in `Words.lean`, and the shared pieces of a module that waits are in `Waiting.lean` (their rows below) |
| `src/Effect4/Library/Waiting.lean` | the shared pieces of a module that waits, in the namespace `Effect4.Modules` (decisions rows 221, 238 and 240). It holds the posted helper's options (`posted`) and the builder that posts one helper for each request of a list (`postAll`). It holds the cleanup on interruption (`onInterrupt`), the wait at a mask's restore site (`waitAt`), and the wrapper in its two forms (`waitRetry`, `waitAnswer`) over a module's `Waiter`. It holds the wrapper at a caller's restore (`waitRetryAt`), and the protected body (`protectedBy`): one mask over the acquisition, the hook and the body (decisions row 276). Every binder is minted. The Queue's operations are its first user, Semaphore's are the second and Pool's are the third |
| `src/Effect4/Library/Words.lean` | the pieces of a step term that name no module, in the namespace `Effect4.Modules`. It holds `idTy`, the type of a request's identity and of a hint that carries nothing. It holds the words, one application of a native atom each, and the removal pass `removeById`. It holds a list that a term writes out (`single`, `front`, `listOf`). The Queue, Semaphore and Pool read them here |
| `src/Effect4/Laws/Step` | the shared laws of the step language and of the composed modules (decisions rows 255 and 332). A module's own laws are in `src/Effect4/Laws/Library`. Five files name no module, and each has its row below: `Table.lean`, `Reading.lean`, `Checking.lean`, `Store.lean` and `Waiting.lean`. `Queue/` holds the Queue's abstract transition model (`Model.lean`), its capacity statement (`Capacity.lean`), and its first profile with the profile's closure (`Profile.lean`). It holds the typing statements of the cell and of the steps (`Typing.lean`), and the relation between the cell and the model (`Relation.lean`). It holds what the cell's records and the Queue's passes read (`Reading.lean`), and the six step statements (`Steps.lean`). It holds the laws of the first operations (`Ops.lean`): scope, the attempt laws at each operation's own step term, and the typing of each operation at every scope |
| `src/Effect4/Laws/Step/Table.lean` | the encoding table of a module's relation (`Table`): each model identity's handle and its current hint. It holds `Table.Injective`, and the one change of a step (`Table.renew`). A module's own function of the table stays in the module's folder |
| `src/Effect4/Laws/Step/Reading.lean` | the judgment `Reads`, and the capture of a caller's term under a fold (`Captured`). It holds what each authoring builder, each native atom and each word of a step term reads. It holds the reading rule of `removeById` |
| `src/Effect4/Laws/Step/Checking.lean` | the judgment `Types`, with `TypesEach` and the typed capture `CapturedTy` (decisions row 257). It holds what each authoring builder and each word types at, and the typing rule of `removeById`. It holds the checker's answer at a scope of names (`typeAt`). The checker's rules that it applies are in `TermIntro.lean` (its row below) |
| `src/Effect4/Laws/Step/Store.lean` | the connectors of a step term to the store: one atomic update (`step_updates`), the typed half (`step_keeps_cell`) and the read law of a cell (`cell_read`) |
| `src/Effect4/Laws/Step/Waiting.lean` | the laws of the shared pieces of a module that waits. Each piece keeps the scope judgment. A name that `bindWith` mints is a caller's term of a row's step, for values and for types. The typing at every scope is here too: a typed scope (`TypedScope`), a term that keeps its type under the surface's binders (`Kept`), and a program that answers a type (`Answers`). It holds what each builder and each row of a cell answers, and the typing of the posted helpers, of the cleanup and of the wait. A program at any effect type has its own judgment (`Has`), for a protected body. The wrapper is typed once over a module's part (`Waiter.Typed`, `waitRetryAt_answers`, `waitRetry_answers`), and the protected form has its rule (`protectedBy_has`). A sequence and a scope's registration have their rules at `Has` (`has_andThen`, `has_acquireRelease`). A fiber's own identity and an interruption have theirs at `Answers` (`answers_getId`, `answers_interrupt`) |
| `src/Effect4/Laws/Program/Typing/TermIntro.lean` | the term checker's rules in their introduction form: from the parts' types to the whole's type (decisions row 257). It holds one rule for each node of `argTy`, the native calls at a symbolic type, and a record and a tuple in normal form. It names no module |
| `src/Effect4/Library/Semaphore` | Semaphore's cell (`Cell.lean`: its type, and its initial value at a total) and its five step terms (`Steps.lean`): take or enrol, take if available, release, one visit of the wake's walk, and withdraw (decisions rows 259 to 261 and 265). Each step is one pure term over the cell's value. The words and the removal by identity are shared (`src/Effect4/Library/Words.lean`). It holds the first operations too (`Ops.lean`, decisions rows 260 and 276): `make`, `take`, `release`, `takeIfAvailable`, `withPermits` and `withPermitsIfAvailable`. Each is a library program over the steps and the shared wrapper, and the walk of a release is one too. The module exports no row, and it adds no handle type: a semaphore's handle is its cell's `Ref` |
| `src/Effect4/Laws/Library/Semaphore` | the laws of Semaphore's cell and steps (decisions row 265). It holds the abstract transition model (`Model.lean`), and the first profile with its closure and two facts of a visit (`Profile.lean`). It holds the typing statements of the cell and of the steps (`Typing.lean`), and the relation between the cell and the model (`Relation.lean`). It holds what Semaphore's records and passes read (`Reading.lean`), and the five step statements (`Steps.lean`). It holds the laws of the first operations (`Ops.lean`): scope, the typing at every scope, and the attempt laws, one for each step of an operation. The judgment `Types`, the reading rules, the table and the connectors to the store are the shared files of `src/Effect4/Laws/Step` |
| `src/Effect4/Library/Pool` | Pool's cell and its six step terms (decisions rows 267 to 269 and 276). `Cell.lean` holds an item's type and the cell's type at a resource type, and the initial value at a list of resources. `Steps.lean` holds the steps: lease or enrol, return, one selection of a wake, withdraw, the close's first step and the closer's step. Each step is one pure term over the cell's value. The words, a written list and the removal by identity are shared (`src/Effect4/Library/Words.lean`). It holds the operations too (`Ops.lean`, decisions rows 267, 268, 276 and 279): `make`, `use` and the close that `make` registers. Each is a library program over the steps and the shared wrapper. So is each part: the lease, the return, the wake and the refusal at a closed pool. The module exports no row, and it adds no handle type: a pool's handle is its cell's `Ref` |
| `src/Effect4/Laws/Library/Pool` | the laws of Pool's cell, steps and operations (decisions rows 267 to 269 and 276). It holds the abstract transition model (`Model.lean`), and the first profile with its closure (`Profile.lean`). That file holds the model's facts too: of an enrolment, a selection, a return, the close's first step and the closer's step. It holds the typing statements of the cell and of the steps (`Typing.lean`), and the relation between the cell and the model (`Relation.lean`). It holds what Pool's records and passes read (`Reading.lean`), and the six step statements (`Steps.lean`). It holds the laws of the operations (`Ops.lean`): scope, the typing at every scope, and the attempt laws, one for each step of an operation. The judgment `Types`, the reading rules, the table and the connectors to the store are the shared files of `src/Effect4/Laws/Step` |
| `src/Effect4/Library/Stream` | the first profile of streams (decisions rows 205 and 309). `Source.lean` holds what a source supplies: its open, one pull and its close, given where the program is written, so the module stores no code; `Source.host` is the kernel's three rows at one request. `Steps.lean` holds the cursor's two steps, at the end and at a chunk. `Ops.lean` holds `drain`, the loop of one opened stream; `runWith`, which opens the stream in a scope of its own with its close as the finalizer; and the two public consumers `runCollect` and `runForEach`. The pull answers a union of two tagged pairs, a chunk or the end with its leftover (`pulledTy`, `src/Effect4/Program/Stream.lean`) |
| `src/Effect4/Laws/Library/Stream` | the laws of the stream module. `Model.lean` holds the cursor model and its whole-loop facts: after the end the model reads no answer, and chunks then the end give the concatenation with the leftover (`Cursor.collects`). `Steps.lean` holds the steps' agreement with the model, `Typing.lean` their typing, and `Ops.lean` the scope laws of the source and of the four operations. No statement of a whole run is stated yet (the streams packet, section 3.7) |
| `src/Effect4/Program/Authoring/Mask.lean` | the mask that restores, as a derived form over `bind` (decisions rows 244 to 246): the builders `uninterruptibleMask` and `uninterruptibleMaskWith`. The form adds no constructor and no wire tag |
| `src/Effect4/Laws/Program/Authoring/Mask.lean` | the mask's two builders keep the authoring scope judgment (`uninterruptibleMask_scoped`, `uninterruptibleMaskWith_scoped`) |
| `src/Effect4/Program/Authoring/Ascribe.lean` | a term at a declared type: `ascribe ty e` is a record with one field declared at `ty` that holds `e`, and a read of that field. The record's check decides the form, so it is no cast, and it is not `Ref.make<A>`. The form adds no constructor, no atom and no row. Its first callers are the scenarios' typed empty log cells |
| `src/Effect4/Laws/Program/Authoring/Ascribe.lean` | an ascription keeps the authoring scope judgment (`ascribe_scoped`) |
| `src/Effect4/Laws/Step/Ascribe.lean` | the two builder rules of an ascription, beside the rules of a construction and of a field's read: it has its declared type under each literal flag where its term's type is below it (`types_ascribe`), it has no type otherwise (`ascribe_untyped`), and it reads what its term reads (`reads_ascribe`). It names no module |
| `src/Effect4/Laws/Program/Typed/Mask.lean` | the mask's three claims at the typed state: the saved image's membership (`saved_mask_image_membership`), the body of a restore site (`scoped_body_substitution_boundary`), and the flag at the boundaries of regions (`saved_mask_restoration`). The file states no run-level bracket |
| `src/Effect4/Laws/Codegen/Mask.lean` | the mask's two rows keep the template table's premises (`mask_rows_table_premises`), and the profile of the mask's printed form (`mask_printed_form_profile`) |
| `src/Effect4/Codegen/PrintTyped.lean` | the typed print, slice P2a (decisions row 325): the table-driven print with each node's address (`printTypedAt`); at a call where the annotation answers type arguments, the call carries them on its head. `typeArgsAt` answers a call's bindings where a binding is a join, read off the address table that `annotate` builds once per program (`focusAtTable`), and `printTyped` reads it. The module that ships prints its pieces so, or by the fold where the typed print refuses (`shippedPieces`), and `readModuleTyped` reads them after the named erasure |
| `src/Effect4/Laws/Codegen/PrintTyped.lean` | the connector: at the empty annotation the typed print is the print (`printTypedAt_none`); the table's focus is the focus (`focusAtTable_annotate`), so where no call needs a join and no site needs a type (`NoJoin`) the annotation answers nothing, and the typed print is the print, byte for byte (`printTyped_eq_print`, the pointer of the claim `typed-print-connector`). The battery is `Test/Codegen/PrintTyped.lean` |
| `src/Effect4/Laws/Machine/MaskDiscipline.lean` | the saved mask's chain on a fiber's stack (`MaskChain`): at one fixed base bit, the restoring frames alternate from the negation of the flag. One placed theorem holds the statements (`saved_mask_pop_discipline`). The frame machine's pop from an empty scratch stack, `getCont`, the finished frame's path `Machine.frameExitState` and the entry of each region keep the chain. Two fibers with one base and one stack have one flag. The file states no law of a run. It imports no module of `src/Effect4/Laws/Program` |
| `src/Effect4/Laws/Machine/MaskRuns.lean` | the saved mask's chain at every live fiber of a run (`MaskRuns`), over a table of start flags that is proof data. A step of the frame machine keeps the chain, and a pop that answers nothing ends at an empty stack and at the base. Each command keeps the invariant under the condition on `Cmd.exitDone` (`ClearReady`), and the command loop discharges it through `Machine.Lift`. One placed theorem holds the statements at the frame evaluator (`saved_mask_chain_runs`). The file states no bracket of a region |
| `src/Effect4/Laws/Program/MaskRuns.lean` | the same invariant at the compiled program's interpreter, under the native evaluator (`compiled_mask_chain_runs`, the pointer of the registry claim `saved-mask-chain-runs`), and at the entries of `src/Effect4/Api.lean` and `src/Effect4/Program/Admit.lean` that return a machine |
| `src/Effect4/Laws/Api/MaskRuns.lean` | the same invariant at the host session, the runner with its rows of bytes, and the run API: each entry that returns a machine keeps it, with no premise for the condition |
| `src/Effect4/Laws/Machine/MaskBracket.lean` | the bracket of a region in its general form (`saved_mask_region_bracket`): the chain of the own frames over the entry's stack (`MaskChain.append_iff`), the pop of two lists of frames, a frame step over more frames (`step_under`), and the region's end (`regionEnd`, `RegionEnds`). Two machines that hold `MaskRuns` at tables in the prefix order give the bracket for a fiber that is live at both cuts (`MaskRuns.bracket`) |
| `src/Effect4/Laws/Program/MaskBracket.lean` | the bracket at the cuts of a compiled command loop (`LoopCut`): a fiber that a pending command steps has not exited (`stepped_live`, the pointer of the registry claim `stepped-fiber-live`), each command gives a cut again, and a region ends at its entry's stack and at its entry flag (`compiled_region_bracket`, the pointer of `saved-mask-region-bracket`) |
| `src/Effect4/Laws/Program/ReferenceExpansion.lean` | the reference expansion leaves no reference: a program whose layer references are well formed (`Eff.layerRefsWF`) expands to a program with no reference site, at the bound of `Eff.expandRefs` (`expanded_refs_nil_of_wf`). It holds one law of the generated folds at the seven sorts, with its two instances: one round (`Eff.refSites_expandRound`), and a layer's sites under a longer path (`LayerTerm.refSites_append`). It holds the budget of the rounds (`RefsWithin`). The rank of a path and the facts of the path fold that it uses are in `PathOrder.lean` and `PathFold.lean`. The file states nothing about a run: the compile redirects a reference, and it does not expand |
| `src/Effect4/Schema` | the persisted Schema data plane; `Codec` is the type-directed JSON boundary above Program, with exact value admission and a conservative shared-layout test for subtype agreement |
| `src/Effect4/Codegen`, `src/Effect4/Ingest` | the pinned Effect v4 profile, `print`, the Schema generators (the persisted document, `Schema`, and the typed Schema code, `SchemaCode`) and the annotated-field generator, a module's surface (`Surface`: its data services' Schemas and their decoding layers), the target definitions, the generated fold of the target syntax (`TsFold`) and the JSON text, and the Ingest taxonomy |
| `src/Effect4/Tool` | the authoring tool: requests and replies as first-order data (`Protocol`); the one transition `Tool.serve` over one action interpreter (`Actions`, `Queries`, `Serve`); the tool state as its accepted actions (`Replay`); the wire core `Wire.serveEnvelope` with its JSON profile (`Wire`, `WireTypes`, `CodecProfile`); sessions as entry chains on journal roots (`Session`, `Exchange`); the native boundary (`Native`, abstract in OCaml); and the Tool and Check codec groups (`ToolDerived`, `CheckDerived`, generated) |
| `src/Effect4/Store` | the content-addressed store as one trait (`git:98a29895b800556365a2edc9924f3ed12787b820:docs/research/2026-09-04-cas-trait-plan.md` (untracked working note)): `Val` the value tree and its one exact byte codec, `Canonical α` (shape, `toVal`, `ofVal`, three laws), including `RowCanonical` built from the existing subtype/equivalence images (sorted list bytes, proof-free and exact), with `encode`, `decode`, `digest`, the JSON printer and the spec `Document` all derived, `Kind` and the typed `Ref α`, the node `version ∷ kind ∷ spec ∷ payload` with the meta-schema as the zero-spec genesis, the heterogeneous store with admission and roots, words with closure, the layered read, the outbox and `verify`, and traits as `annotation` nodes that never enter identity; instances are generated by `tools/Effect4Gen` into `Store/Derived/*`, `Store/Domain/Derived/Program.lean`, `Store/Domain/PinDerived.lean` |
| `git:f7d22703:src/Effect4/Arch` | JSON-number facts and structural acceptance of Schema documents; the views are archived on `archive/char-stdlib` |
| `src/OCaml5` | the Lean half of the OCaml estate: the OCaml syntax the route prints, its generated fold, and the printer and checker as algebras of it (`Ml`), the `Eff` closed world and emitters (`Eff`), the LCNF → OCaml backend with its value and type tables (`Lcnf`), the `--run` drivers (`Tools`) |
| `tools/ProofGraph` | shared tooling evidence: exact theorem references, speculative tactic search, checked proof publication; planned goals (`Goal`: `proof_goal`, a theorem whose body is `sorry`, and each theorem's standing, decisions row 203), sketches (`Sketch`, `proof_sketch`) and the plan (`Plan`: edges read from proof terms, derived statuses, `#plan_status`); the one population filter (`Population`); no Effect4 or Aesop dependency; both Laws and Conform consume it |
| `tools/Conform` | generic source descriptions, exact conformance reports, proof bindings through `ProofGraph`, layouts, model builders, specification generation and compiler inspection; `Conform.Effect4` owns project profiles and target fixtures; `git:c67ff096:scripts/check-conform.sh` owns fresh execution receipts |
| `src/Effect4/Program/Object.lean`, `src/Effect4/Program/Services.lean`, `src/Effect4/Api/Object.lean` | `Object` holds `SigApp` and `Eff NativeOp`. `Certificate` holds the displayed fields. ObjectDerived generates their codecs without importing the printer. The API composes admission, node reading, source annotation and service-role reading. Name profiles are executable parameters, never stored program data. The printer supplies TypeScript's profile. `LiveRecord` consumes the object; the object imports no live-session module |
| `tools/Compiler` | the compiler's entry point (lake library `Compiler`; `docs/research/2026-10-20-compiler-entry/README.md`). `Compiler.main` takes one application, and a project's executable calls it by static import. `check` builds the application's service module and prints its certificate (`Compiler.Check`). `emit` writes the checked emission into one folder (`Compiler.Emit`): the module, the import closure of its own imports in the prelude (`Compiler.Prelude`), the canonical bytes, the certificate and a manifest; `ts` is the one target and the default. A package row's host namespace is imported from the prelude's adapter that binds it (`Compiler.hostImports`), so only a module with a SQL row reaches `sql.ts`. The reading boundary admits the module's file first, its row services read as `Api.readFile` reads them (`Api.admitModule`). The manifest's inputs name the executable's Lean module closure with each source's SHA-256 and their address (`Compiler.Elaborated`, `Compiler.Inputs`). `describe` prints that manifest, indented under `--pretty`. `inspect --what` reads rows, types, graph and surface directly from program data (`Compiler.Inspect`). Manifest inspection retains the emission path. `check --out` writes an object; `open FILE` reads and admits it without application lookup. `Compiler.Emit` is the one artifact mechanics: the module text, the header, the address and the manifest. The drivers that print modules call it, and keep their own observations. `lake exe effect4` (`Compiler.Exe`) runs the same commands over the tree's groups (`Compiler.Groups`): the wire corpus, the SQLite package's programs and each example of `examples/` under its application's name (`--group`); a group's folder has one manifest. Beneath it stand the text writer (`Code`) and the stamp that every generator writes (`GeneratedStamp`), at the height of `tools/Tools`, which imports them. A sibling root of `Effect4`, outside the gate |
| `tools/Compiler/Code` | printed TypeScript, in the namespace `Tools.Code`: over the fold of its syntax (`TsFold`, generated into the core, `src/Effect4/Codegen/TsFold.lean`), the pinned printer and the readable layout as two algebras of it (`renderAlg`, `docAlg`), a document and its layout at a width (`Doc`), and a generated module with its exact imports, its address and its header block (`Tools.Code.Module`). The laws: the pinned printer is its algebra's fold (`render_eq_expr`), the layout laid flat is the house print (`flat_fold_expr`), and undoing a layout's breaks gives the flat print (`undo_layout`). It imports no view. `git:2233ebd5fec8e7ade9ed7742d6a2364eddea26d6:tools/Drivers/Emit.lean` writes the generated folder, with each module's reading verdict |
| `tools/Tools` | the Effect4-side `--run` drivers (lake library `Tools`): `TsGen`, the TypeScript estate's generated files (schemas, JSON writers, the profile) from the source description in `Tools.ProgramStructure` through the target projection `OCaml5.Eff.World`; `ProgramStructure` owns the selected ground family/parameter/mutual inventory; `Conform.Source.Description` reads and validates the generic shape, and is shared by Program deriving validation and the wire/engine structural views; `Corpus`, the printed corpus with `Api.roundTrip` beside each program; a sibling root of `Effect4`, outside the gate; its thin drivers are not library dependencies, and its small helper modules are imported only by tooling. The text writer and the generated-file stamp moved to `tools/Compiler` on 2026-10-20 |
| `tools/Tools/View` | the view (decisions rows 336, 337): a picture as keyed data, a page and its drawing and device calls; its SVG as a typed tree on `lean4-whatwg`'s kit (rows 358, 360); a look as design tokens, with its CSS and the stream's look rows; the frames of a program built by edits and of a run, with the code plane beside the tree; the layered graph layout; motion as a data join with transitions; the laws of the view's folds (`cata_fusion`, `cata_prod`, `cata_keeps`, `lines_at`) and of the picture (`lowerCall_move`, `ranks_forward`, `sample_end`). A tool whose laws are statements of the tool (row 334); `tools/view/README.md` is its guide |
| `tools/view` | the view's C host: `draw` replays a stream of device calls to PNG and answers the pointer, `play` is the window on SDL3 (vendored by pin, `vendor/SDL3-3.4.16`), `paint.h` the painter, `v` the one command. It decides no place: every picture is Lean's |
| `ocaml/` | the OCaml estate as one dune workspace: the LCNF route's generated machine (`gen/`), the host engine under it (`engine/`, with the byte layer `engine/bytes/` and the CAS `engine/cas/`), and the `Eff` IR as an OCaml library (`eff/`) (`ocaml/README.md`) |
| `ts/eff` | the `Eff` IR as a TypeScript library (bun): `read.ts`, the one hand-written function (oxc's tree into the printer's fragment, then `Codegen/Read.lean` ported clause for clause, one reader per head); `eff.gen.ts`, `json.gen.ts`, `profile.gen.ts`, the Schema nodes, their JSON and the profile (heads, and each native operation with its `Row`, as nodes) generated by `Tools.TsGen` from the same closed world as `ocaml/eff`; checks `make check-gen` (drift) and `make check-ts` (against `Api.roundTrip` over the corpus `Tools.Corpus` writes) in `make check` |
| `ts/prelude` | the prelude, the host of every printed module: `prelude.ts` and the four files it imports, one of them generated (`prelude-atoms.gen.ts`); the SQLite package's adapter (`sql.ts`), the one file that imports `@effect/sql-sqlite-bun`, which only a module with a SQL row imports; beside them the generated host-protocol projection (`protocol.gen.ts`, `tape.schema.json`). The compiler copies the import closure of an emitted module's own imports beside it (`Compiler.Prelude.closureOf`). The target lane runs its self-test table (`tools/target/prelude.test.ts`) |
| `Test/Corpus` | the truth corpus as data, with no Lean module: the manifest `corpus.json` and one printed module per program under `generated/`, which import the prelude from `ts/prelude`. `tools/Drivers/Truth.lean` writes them (`make gen-truth-corpus`); the target, reader and OCaml lanes read them. The rc.112 differential and its runner were deleted on 2026-10-20 (`git:fa7bdc304:harness/truth`) |
| `tools/tsdiag` | the diagnostics lane (`make check-tsdiag`): the printed corpus under tsgo 7, against the checker's located refusals; it copies the prelude's folder beside the modules, and nothing else of the tree. The codec lane, which no gate runs, is `tools/Drivers/CodecValues.lean` with its check `ts/eff/test/codec/check.ts` |

`src/Effect4/Laws.lean` imports the proof graph. Its files keep the namespaces of
the definitions they extend. `src/Effect4.lean` imports the application face and
functional utilities without reaching Laws. The audit checks both closures against
every library source; `make check-sweep` elaborates `Test/All.lean` freshly so a new
unimported source cannot hide behind a cached build.

**Runtime content holds no proof tooling; imports are not the gate (DI-18, re-ruled 2026-10-01).**
General deriving and reflection live in tool roots (`tools/Tools`, `tools/Effect4Gen`,
`tools/Conform`, `tools/ProofGraph`). Command elaborators and tactic instruments of the law graph
live in `Laws/Auto` and beside the proofs they serve; their implementation modules have explicit
trust-gate admissions, every generated theorem is checked in its consuming module at the ordinary
axiom ceiling, and a module that imports Lean's elaboration APIs is audited like any other. What
the rule protects is the representation: no `Expr`, `Syntax`, metavariable or elaborator closure
is stored program content or a runtime value (`AGENTS.md`'s representation rules,
`docs/DESIGN-BASIS.md` DB-08, the separation gates at the foot of the machine modules). The
runtime root's one metaprogram, `Program/FoldOf.lean`, and a measured check in place of the former
import ban are open under the Codex metaprogramming audit
(`git:98a29895b800556365a2edc9924f3ed12787b820:docs/research/2026-10-01-metaprogramming-audit/brief-codex-metaprogramming.md`, A7). The
typed-state skeleton and frame rules are declarations generated during elaboration, so no printed
source or TSV is read back. `docs/GENERATED.md` owns their build/check entry points.

`Effect4.Laws.Program.Typing` owns declarative typing judgments, generated specifications,
checker-agreement proofs and the input-indexed checking API. Its legacy
`Conform.Effect4.Typing` declaration names remain; module ownership keeps them in the
library audit. Aesop and `Std.Tactic.Do` stay in Laws. `ProofGraph` is below both Laws and
Conform: extracting the shared evidence checker does not introduce a Laws-to-Conform
import or alter the runtime/LCNF root. The six owed encoders (DI-41) remain with
`tools/Effect4Gen`; `deriving Canonical` is still a pilot for later families.

`Program/CheckedTyping.lean` owns the computed `TypedProgram` evidence for the
existing whole-program checker. Execution admission extends it; code generation
reuses it without runner registration limits. `Codegen/Checked.lean` owns module
production receipts indexed by program, row table and export name. A receipt's
declarations print their program pieces by the typed print (decisions row 392, P1). Where
the typed print refuses a piece, the fold prints it (`printEntryWith shippedPieces`).
`uncheckedFile` prints a program that has no receipt by the same writer. The application
module exposes those receipts through `emitModule`, while `printModule` projects syntax.
`Tools.Code.programModule` is the one writer of every lane's module text. The module printer
is one function over a printer of the program pieces (`printModuleWith`), and so is the
module reader (`readModuleWith`). The module laws are stated of any lawful pair
(`readModuleWith_printModuleWith_defs`, `Laws/Codegen/Module.lean`; `PiecesLawful`,
`Laws/Api/ModuleReadable.lean`).
Checker/declarative connections and production/reconstruction theorems live
in `Laws/Program/CheckedTyping.lean` and `Laws/Codegen/Checked.lean`. These are proof
views of the same program and printer, not a second language or source validator.

`Codegen/Bindings.lean` owns import origins, aliases, value/type availability and
nearest-name resolution. `Codegen/SourceBindings.lean` traverses the original target
syntax and records each use with its lexical scope. `Api.checkSourceBindings` returns
evidence indexed by that unchanged module and the caller's permitted import origins.
The corresponding Laws modules connect the computed check to the independent
`Bindings.Resolves` relation. This conservative profile masks local declarations at
block entry, exposes their capabilities after the initializer, and refuses forward
references, opaque declarations and unsafe verbatim name spellings. It is a component
of source admission; binder-annotation agreement and expected package-head origins still
need validation before raw reconstruction can become typed source admission.

`Codegen/Names.lean` owns what a legal target binding name is, for both the lexical
source check and the printer's export-name check. `Codegen/Admit.lean` is the reading
half of the module boundary: `admitModule` composes the lexical check, the raw
reconstruction, the shared `TypedProgram` certificate and a declaration-envelope
comparison against `Program.declarationType` — the printer's own annotation rule — and
keeps all four as `ModuleReading`, indexed by the exact module read. `Laws/Codegen/Admit.lean`
holds the envelope reflection theorem, uniqueness, and the composition with the producer.

`Program/Fragment.lean` owns executable membership in the existing straight
fragment. Both ordinary application admission and `Laws/Program/Denote.lean`
use that same definition. `admitStraightProgram` adds its membership proof to
the existing admission certificate; it does not certify a user specification
or provide whole-program type safety. Execution theorems stay in Laws.

Tests mirror these areas under `Test/`; durable attacks live under
`Test/Counterexamples/` with their stable IDs in
`Test/Counterexamples/REGISTER.md` and their contracts under `Test/contracts/`.

## The OCaml estate

One runtime: the *visible machine*, the Lean `RunMachine` running in OCaml as Lean's
compiler IR translated to typed OCaml (`ocaml/gen`, and `ocaml/engine` under it), so every
fiber, frame and park token is a field of one value that can be inspected, serialised and
messaged through the model's own decision alphabet. `ocaml/eff` is `Eff` as an OCaml
language whose bytes the Lean decoder accepts exactly. The other routes that once stood
beside it, the avatar (the same machine as OCaml 5 effect handlers) with the daemon
`effect4d` that served it, and route 1 (compiled Lean held as an opaque value behind
`Bridge.lean` and `git:5b3eb56b:ocaml/link`), are archived (see "What is not here"). Everything under
`ocaml/` is held to `ocaml/STANDARDS.md`.

## The seam

`Effect4.Api` exposes the operations of
the program pipeline, and `Effect4.Api.Codegen` its codegen operations in the same namespace.
Callers cross this seam; batteries also test modules
at their own boundaries. Program printers answer syntax (`TypeScript.Expr`, `ConstDecl`), never
text. A file writer renders a module to bytes outside the seam (`Compiler.moduleFile` over
`moduleText`, `tools/Compiler/Code/Module.lean`). A text-producing function of the core, such as
`Codegen.Schema.documentSource` or `Codegen.renderJson`, is admitted by exact name in the axiom
gate.

Inside the seam the library keeps its faces distinct and relates them by
theorem: structural syntax (`Eff`) for construction and printing; the frame
alphabet for what rc.112 evaluates; the machine's relational meaning over
explicit decision tapes, with `replayEval` as its fuel-bounded simulator; and
the executable witnesses and host receipts as bounded evidence. No bounded
runner is promoted into the meaning merely because it executes.

The scheduler records accept code, saved-state and frame-event parameters.
`FiberCore` and `FiberEvaluator` are interpretation parameters, with the original
frame machine as the default instance. This shares the command loop without
changing `Eff` as canonical program content. The reference term evaluator and the
Book/BMeans replay connection now live in `Laws/Program/InterpR.lean` and `RuntimeR.lean`.
Their proof-side continuations may contain functions; compiled frames remain data.
The decision tape carries Completion data at every instance. Replay agreement is not
a public resumption guarantee: the command-level `driveState` retains residue, but the
current session projection does not retain the whole suspended driver. The alternatives
are specified by the semantic owner, `docs/core/machine-state.md` §5.

## The faces, and the two ingest contracts

`Program.Ty` provides Effect-facing aliases over its existing constructors: `result`,
`exit`, `fiber`, `cause`, `array` and `readonlyArray`. Nullability helpers compose unions
with opaque `null` and `undefined` handles; duration, date-time and chunk helpers also
use the existing external-handle admission. `take` composes a list with an exit; the
stream binding checks the nonempty-batch requirement. `Api.Val.resultFailure` and
`resultSuccess` expose the existing sum encoding as match patterns. These helpers add
no stored constructors, key ordinals or codec cases. Signed integer values and flat
tuples of arity greater than two remain outside this addition.
`Machine.Value` owns the shared `exitOk`, `exitNil` and Result patterns; the machine
and context value namespaces export them. Wrappers that adapt typed keys or causes
remain beside their owning alphabet.
Shared pattern payloads use the foundational value type, so nested typed handles
are qualified, for example `.exitOk (Val.cell ⟨k⟩)`.

`Effect4.Api.HostSession` extends the program API with checked incremental replay over the
existing machine. Its program/table admission certificate, recorded-call association,
keyed pending replies and application ledger have separate roles. `Api.HostProtocol` owns
the finite transition and record-shape datum projected into the TypeScript prelude and the
v2 tape schema. Receiving a reply only stores it; `applyReply` selects its fiber/token key.
`reply_commute` proves that valid receipts for different keys commute as whole sessions;
it does not commute the effects of resumed programs. `Program.Stream` builds the generic
scoped open/pull/close kernel using existing Eff constructors and external rows. JSON decoding and
actual host resource ownership remain in the selected binding; `Program.HostBoundary` names
the relation being modeled. The session API does not add another stored program language.

`Eff` has several faces — the Lean printer and reader, the TypeScript reader over the printed
image, the two foreign ingest engines, the truth harness, the OCaml conformance face — and each
pair is held by a different kind of evidence; the packet that states them one by one is
`Test/contracts/faces.contract.md` (DI-50), in the format of `Test/contracts/README.md`.

The **two ingest contracts are different contracts, not one implementation with options**
(DI-37, ruled 2026-09-08, written here 2026-09-09), and they differ on three axes:

1. *The admitted language.* The printed image is the sub-language the Lean printer emits; the
   strict-foreign contract admits wild rc.112 source, including spellings the printer never
   produces.
2. *The refusal discipline.* The printed-image reader may treat what it meets as well formed and
   refuse by name where rc.112's surface genuinely loses information; the foreign engines must
   classify every input into a closed, injectively coded taxonomy — a `true` passed into a
   number-shaped service key is refused there, and the printed image never contains one.
3. *The service-key numbering.* The printed image carries each key's own recorded numbers (the
   printer mints `k<name>_<service>` from the key's data and invents nothing), while the foreign
   contract *assigns* ordinals per unit in first-use order from 4, with 0–3 reserved. One source
   unit can therefore have two different key tables, one per contract.

The implemented cross-contract test establishes **conditional fidelity** on the shared admitted
fragment: two foreign-reader lifts match the printed oracle up to key renumbering. It does not
establish that every printed program is foreign-admitted. The readers must first return one
valid verdict each and agree; agreed refusals remain visible, while asymmetric, missing,
malformed or conflicting verdicts fail. An independent positive control prevents two readers
that refuse everything from passing (`ts/eff/ingest/check-corpus.ts`, DI-37, Wave 2 amendment).

## The codegen route and the `Api` export

The experimental Surface emitter route was retired and the `Api` codegen export was **cut**
(DI-27, ruled 2026-09-09, executed 2026-09-10). The `Api.Codegen` module exports no renderer.
The codegen refactor's CR-9 removed `Artefact` and its `render`, which one battery line called
(decisions row 392).

## What is not here

The Surface library (`git:70b1571e:src/Effect4/Surface`, coupled codegen/ingest modules under
`src/Effect4/Codegen` and `src/Effect4/Ingest`, the frozen breaker batteries and
counterexamples under `git:70b1571e:Test/Surface` and `git:70b1571e:Test/Counterexamples/Surface`) is preserved
at `70b1571` on the local branch `archive/surface`.

The Char and StdLib modules, architecture and surface views, observability surface,
layer printer, export-census projections and foldlab vendor evidence are preserved at
`62c04d9` on the local branch `archive/char-stdlib`. Their live consumers were checked
before removal; the Store remains.

The Flow route — the Effects-flow language and runner, the region and frame
simulations, the TypeScript flow lowering, the store families and their trace
harness — is at `606918e` in main's history and on the pushed branch
`archive/flow-route`.

The avatar (`git:14e68353:ocaml/avatar`, the Machine as hand-written OCaml 5 effect handlers with its
descriptions, derived twins and projection guard under `git:ae9b4932:src/OCaml5/Avatar`), the daemon
`effect4d` (`git:14e68353:ocaml/server`) that served it, its wasm host (`git:14e68353:ocaml/wasm`), the fuzz corpus
and tapes rendered against it, and the two gates that held it (`avatar-witnesses`,
`armmap-citations`) are preserved at `14e6835` on the local branch `archive/ocaml5-avatar`.
The ruling that retired it is the engine brief's: one OCaml engine, `ocaml/gen`. The host
over the engine that replaces the daemon is owed by the host-rows slice.

The OCaml 5 reification the avatar was built against, the handler machine's invariants and
witnesses, the js_of_ocaml machine and the native ≈ jsoo relation, jsoo's block IR, the
Term → Code compiler, the CPS pass and its proofs, the Promise host, the `Term` renderer and
the term fuzz (`src/OCaml5/{Runtime,Jsoo,Compile,Ir,Fuzz}`, less `Runtime/Effect` and
`Runtime/Value`), route
1's OCaml half (`git:5b3eb56b:ocaml/link`) and the spike probes (`git:5b3eb56b:ocaml/probes`) are at the same `14e6835`
on `archive/ocaml5-avatar`. `Runtime/Effect`, `Runtime/Value` and the `Lib` carriers that cited
them left on 2026-09-17 (`git:ddb51b6c2:src/OCaml5/Runtime`, `git:ddb51b6c2:src/OCaml5/Lib`).
The `Ml` profile left on 2026-10-15, in the lowering cleanup's LC-3
(`git:3a8eac840:src/OCaml5/Ml/Profile.lean`). Their findings are in the research notes they cite. Route 1's
Lean bridge was removed during the Conform integration and remains available at that
archived revision; truth fixtures cite the immutable historical source.
`Codegen/Print.lean` and `Codegen/Read.lean` retain the `Effect4.Program`
namespace: they operate on `Eff`, while rendered syntax lives with its target.
Shared demo carriers stay beside the library guards that use them; module-local
examples are private. The axiom gate keeps its ownership lookup independent
of the battery support module it audits.

Placement ownership: `Store/Carrier` holds values below Machine; `Store/Domain` holds canonical store operations above Schema, including the program instances and wire face. Fold connectors and their six typing projection agreements belong to Laws. `Codegen/Authoring/Forms` holds the target-profile authoring adapters while retaining their declaration names. `tools/Drivers` sits above OCaml5; `tools/TestSupport` shares the existing CAS and host-row fixtures between tools and tests, and has no runtime importer.
