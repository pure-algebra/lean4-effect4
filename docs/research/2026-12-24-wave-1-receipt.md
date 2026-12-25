# Wave 1 of the roadmap: receipt

**Know first.** The issue's fix for the binders of `eff do` was unsound on its own. A block that
binds a minted name builds a program in which a layer's body reads the wrong variable, where the
written name was refused. The mint now counts closed scopes (`Env.closures`), and `mint_inj` states
that a minted name gives back its stem, its level and that count.

The work follows the issues of the roadmap (`pure-algebra/lean4-effect4#5`), checkpoints CP-01 to
CP-05. Each claim of an issue was run at the base before an edit. The section "What the issues
claim" lists the claims that did not hold.

- Base: `463449b`.
- Branch: `claude-pooks/wizardly-euler-himwoo`.

## What landed

| Slice | Change | Files |
| --- | --- | --- |
| CP-01 | A definition block's bodies and layers are closed to the scope around the block. A body is read at level 1 and a layer at level 0, at every outer level. `Eff.weaken` leaves both as they are. | `tools/Effect4Gen/{binders.json,Authoring.lean,Fold.lean,guards/}`; `src/Effect4/Program/{Binders,Fold,Scoped}.lean` (generated) |
| CP-01 | The constructor table `arms` has a row for each of the 29 constructors. The guard reads the generated `ctorNames`, and the second hand list is gone. | `src/Effect4/Program/Eff.lean`; `tools/Effect4Gen/guards/layerview.lean`; `src/Effect4/Program/LayerView.lean` (generated) |
| CP-01 | A layer's value may be a string (`litVal`). `E4-PROV-CE-004` is retired. | `src/Effect4/Program/Typing/Rules.lean`; `src/Effect4/Program/Provision.lean`; the batteries |
| CP-02 | A named type's body holds no handle of the machine (`DeclReason.internalHandle`, `E4-HOST-CE-015`). The scan reads the arguments of an applied name too. | `src/Effect4/Program/SigApp.lean`; `src/Effect4/Program/Columns.lean`; `src/Effect4/Api/RefusalsDerived.lean` (generated) |
| CP-02 | A frame at an unregistered kind byte is not live (`handleLive`). | `src/Effect4/Program/Admit.lean`; `src/Effect4/Laws/Program/Admit.lean` |
| CP-03 | The executable imports no law module. The host that answers from a list is `Reactor.tape`, in the core. | `src/Effect4/Run/Runner.lean`; `src/Effect4/Laws/Api/HostDrive.lean`; `Test/Api/HostList.lean` |
| CP-03 | `Effect4.Format` prints a carrier from its canonical JSON, where the carrier has no `Repr` or `ToString` of its own. `#eval` shows a built program, an exit and a refusal. | `src/Effect4/Format.lean` |
| CP-03 | `Built`'s projections stand in one file. `Built.emit` and `Application.build` are in the core. `Effect4.Run` re-exports the typed host and the reactors. | `src/Effect4/Api/{Built,Author,Codegen}.lean`; `src/Effect4/Run.lean`; `tools/Compiler/Check.lean` |
| CP-04 | `let x ← e` in an `eff` block binds a minted name (`bindAs`). A mint counts the closed scopes around it (`E4-AUTHOR-CE-003`). | `src/Effect4/Program/Authoring.lean`; `src/Effect4/Program/Authoring/Sugar.lean`; `src/Effect4/Laws/Step/Reading.lean` |
| CP-02 | A delayed cell read as a host answer is refused, by the owner's ruling of 2026-12-25 (`Refusal.delayedRead`, `E4-HOST-CE-016`). It replaces `Refusal.unknownCell`, which nothing produces now. The laws of the driver lose the premise that a reactor answers with exits (`Reactor.ExitsOnly`, deleted). | `src/Effect4/Program/Admit.lean`; `src/Effect4/Laws/Program/Admit.lean`; `src/Effect4/Laws/Api/HostDrive.lean`; `src/Effect4/Laws/Run/Outcome.lean`; `Test/Counterexamples/Machine/Runtime/DelayedRead.lean` |
| CP-05 | The drive's host state after a refused reply is a registered counterexample (`E4-HOST-CE-014`). No declaration changes. | `Test/Counterexamples/Machine/Runtime/DriveRefusal.lean` |

## Placement of the theorems

| Theorem | Concept and requirement | Claim or consumer | Reach | What it does not establish |
| --- | --- | --- | --- | --- |
| `mint_inj` | `translation-simulation`, authoring elaboration, R10 | `mint_ne_of_stem`, `mint_depth_inj` and the lemmas of a wrapper's binders | every two scopes and every two stems | what a term reads at a scope: that is `captured_minted` and `kept_minted` |
| `admitted_exit` | `host-session-protocol`, R6 | `accepted_exit`; `drive_hostAnswered`, and through it `runWith_denotes`, `runWith_denotesB` and `runWith_finishes` | every application, machine and answer | anything of a completion that a program stores in a deferred |
| `accepted_exit` (restated) | `translation-simulation`, R6 | a step of `recorded-call-tree-prefix` | every session; the premise of an empty heap is gone | the call-tree prefix past external-only programs: `ExternalOnly` stays, for clock reads and native stores |
| The laws of the driver (restated) | `translation-simulation`, R6; `host-session-protocol`, R12 | their claims in the registry | every reactor inside the envelope; the premise `ExitsOnly` is gone, in the planned goal `rows_divergence_adequate` too | progress, or a funded run |
| `driveFrom_congr` | `translation-simulation`, R6 | a step of `rows-denotation-driver`; consumers `runWith_tape` and `runWith_tape_guarded` | two reactors that agree on the table's rows; every round count and every state | an answer, progress |
| `runWith_tape` | `translation-simulation`, R6 | a step of `rows-denotation-driver`; reader `list_run` | every built program, list, budget and round count; no premise on the rows' keys | an answer, progress |
| `runWith_tape_guarded` | `translation-simulation`, R6 | a step of `rows-denotation-driver`; reader `todo_runWith_tape` | the same, each host behind the rows' types | that the rows admit the list's exits |
| `mintedIn_iff_MintedIn` (restated) | `host-session-protocol`, R6 | `admitAnswer_minted` | every value and every machine; the check also asks that each raw frame has a registered kind | the declared type of a handle |
| `kept_push` | `store-typing`, R4 | `kept_answer`, `kept_restore`, `kept_cursor` and `kept_payload`, which had a case analysis each | every stem, a block's hint included | a value |
| `kept_bound` | `store-typing`, R4 | the premises of the Queue's, Semaphore's and Pool's typing theorems, at a variable of an `eff` block; two readers in `Test/Program/QueueOps.lean` | every hint, and every typed scope below the binder, the block's next `let` included | a value: that is `captured_bound` |
| `captured_bound` | `translation-simulation`, R10 | the `Captured` premises of the step statements of Queue, Semaphore and Pool, at a variable of an `eff` block; a reader in `Test/Program/PoolRelation.lean` | every hint, and every scope below the binder | a wrapper's typing, a run |
| `mint_ne_of_level` | `translation-simulation`, authoring elaboration, R10 | `kept_push`, `kept_bound` | two scopes at two levels, any stems | two scopes at one level |
| `split_last_mark`, `digits_ne`, `repr_bytes_ne` | the same | steps of `mint_inj` | lists; the decimal digits of every number | a name |
| `findIdx?_lt`, `rowKey_external`, `rowPosition_found`, `ofHost_tapeHost` | `translation-simulation`, R6 | steps of `runWith_tape` | every external row of every table | the position, where two rows share a key |
| `mintedAs_scoped` | `initial-algebras-folds`, R4 | a step of `bindAs_scoped` | every hint and every name | capture |
| `bindAs_scoped` | `initial-algebras-folds`, R4 | a step of the claim `operation-data-scoped`; `authoring_scoped` finds it by name | every hint | capture: that is `mint_inj` |

## What the issues claim

These claims did not hold at the base, or not as written.

| Issue | Claim | What a run or a source shows |
| --- | --- | --- |
| CP-02 | The machine mints the external handle, and the host's number is dropped | Two concurrent acquisitions applied out of order swap their resources, and every row is accepted. The host's number has to be kept beside the machine's index. |
| CP-02 | The two handle holes close together | The declared name was one hole. The delayed read is another, and it needs no name and no handle: a program typed `number` finished with a string (`E4-HOST-CE-016`). Both are closed now. |
| CP-02 | A declared body refuses all five handle constructors | Row 97 is about the machine's own kinds. A host's own `handle` in a named type is legal (row 406 (1)), and it stays so. |
| CP-02 | A reified exit that carries a reserved defect is refused by `Val.hasTy` | The exit codec filters by `Val.hasTy`. The change makes `Schema.encode` refuse an exit that the owner's ruling R5 of 2026-10-19 writes. It is not in this landing. |
| CP-03 | `driveFrom_tape` states the list host's run | The session law asks for a reactor behind its rows' types. So the landing has two statements: `runWith_tape`, and `runWith_tape_guarded` for the session law. |
| CP-04 | `bindWith` with a hint captures nothing | A layer's body starts at level 0 again, so an outer term read the body's own binder there. A stem next to a level with no mark made one name of `x1` at level 1 and `x` at level 11. |
| CP-04 | `Application.Imposed` with `defs` and `init` lets the examples share state across requests | An entry cannot read the imposed state, and a wrapper cannot read the entry's parameters. |
| CP-04 | `make check-ts` checks the seven example folders | No lane reads `generated/examples`. |
| CP-05 | `ClockPolicy` asks one question before a tick | It has to ask four: no call waits, the root has not finished, the run is funded, and no timer target is set. Without them the drive ticks after the root's exit. |

## The rulings owed

Ruling 1 is given and landed. Nothing of rulings 2 to 7 is in this landing.

1. **A delayed cell read as a host answer** (`E4-HOST-CE-016`). **Ruled by the owner on 2026-12-25: refuse.** Admission refuses each one until a cell has a declaration, as row 97 does for a handle. The positive control of `docs/core/host-boundary.md` §4.7 waits for that declaration.
2. **The host's own number for an external handle** (the first clause of row 100, parked). Recommended: it stays parked, and `Kit.replyFault` is repaired alone. No host in the tree holds two unapplied handle replies, so none reaches the wedge (`stored`, `Test/Counterexamples/Machine/Runtime/DriveRefusal.lean`). The Kit route has a smaller fault, and a serial host meets it. `replyFault` (`src/Effect4/Run/Kit.lean`) checks against an empty allocation table, so a second acquisition is never answered. The Lean half is a finite probe at the base. The OCaml half (`ocaml/engine/kit/kit.ml`) is by reading. The full change needs a new version of the host protocol and of the live record. It also needs a way for a `Reactor` to read the map, because a reactor does not receive the run.
3. **A reserved defect inside a reified exit** (row 152 (a) against ruling R5). Recommended: the refusal stands at the host's reply, and the codec stays total.
4. **The drive after a refused reply** (D4, parked; `E4-HOST-CE-014`). Recommended text: a refused reply moves neither the machine nor the state of the host. The bind stays recorded. A later drive does not ask the host again.
5. **The clock** (step 2). Recommended: a last parameter of the drive, `manual` by default, with the four conditions above.
6. **The imposed block** (step 3). Recommended: a list of definitions and an initial program, with `Imposed.ofBlock` for a banked block. A banked body calls its own block by position. So the kept blocks stand first in the module, and a second one that calls itself is refused.
7. **An application's own state** (step 4). Recommended: `Application.states`, each a name, a type and an initial program, which an entry reads by its name. A state's name that repeats, or that is a parameter's name, is refused.

## Proposed rows

An agent does not edit `docs/core/decisions.md`. These are for the coordinator.

- **New, ruled by the owner on 2026-12-25.** Admission refuses a delayed cell read as a host answer until a cell has a declaration (`E4-HOST-CE-016`). The rule holds at the row's columns and at the call's instance. Every answer that a session accepts holds an exit (`accepted_exit`). It stands beside row 97's rule for a handle. It amends point (5) of row 310: a delayed cell read is no open case of DI-69 now.
- **Row 450 (2), amended.** The list host is `Reactor.tape` in the core. `ofHost` and `tapeHost` stay in the law graph, and `runWith_tape` ties the two.
- **Rows 17 and 332, amended.** A carrier with no `Repr` or `ToString` of its own gets one from its canonical JSON, by one import (`Effect4.Format`). A derived instance stays, and many carriers have one (`SigRefusal`, `Row`). So `#eval` shows such a carrier as Lean constructors, and a string shows it as JSON.
- **Rows 401 (2) and 402 (5), amended** (both decided by the coordinator). A declaration's body holds no handle of the machine. The clause also refuses a table whose name no host row reaches. No authored type can name such a handle (`src/Effect4/Schema/Modeled.lean`).
- **New.** A mint holds its stem, its level and the number of closed scopes around it, with a mark between them. A written name still shadows.

## What is not established

- No theorem says that `bindAs` captures nothing. `mint_inj` says that two mints on one path have two names. The rest of the evidence is finite.
- `Test/Audit/ClosureAudit.lean` read the law graph through the executable's imports. It reads the core and the tools now.
- `TypeReason.literalOutsideAlphabet` has no program that produces it, because every literal is a value of the machine now. It stays in the alphabet of refusals. Its removal moves the canonical codec's tags.
- An annotation `let x : T ← e` in an `eff` block is still dropped with no refusal. It was so at the base.
- **A program outside this repository can change its answer.** `var "x"` in a block with `let x ← e` read the block's variable. Now it reads the nearest written `x` around the block, an entry's parameter for one, and it is refused where there is none. The first case is silent. Look for `var` at a name that a block binds. One fixture here had such a read (`Test/Program/PoolPublicData.lean`), and it takes the term now.

## Checks

This table covers the landing up to `41a25f7`. The commits from `fb5467a` to there change generated
files and this receipt alone. The delayed-read refusal (`241565b`, `c9df840`, `62dc2ac`) came
later, and the next table gives its checks.

| Check | Result |
| --- | --- |
| `lake build Effect4 Effect4Laws` at `fb5467a` | pass, 2569 jobs |
| `#axiom_audit` over the changed core modules | 7469 declarations within `[propext, Quot.sound]`, no planned goal |
| `#axiom_audit` over the changed law modules | 3300 declarations within `[propext, Quot.sound]`, no planned goal |
| The batteries (`lake build Test`) at `fb5467a`, the whole-tree axiom gate included | pass, 4300 jobs |
| `make check-ocaml` at `fb5467a` | pass |
| `make check-ts` at `d946c98` | pass |
| `make check-gen` at `d946c98` | pass |
| The truth corpus (`make gen-truth-corpus`) at `2af83ca` | pass, no difference from the commit |
| The language and reference checks of the documents touched | no new finding against the base |

The delayed-read refusal, at `c9df840` with the OCaml that `62dc2ac` commits:

| Check | Result |
| --- | --- |
| `lake build Effect4 Effect4Laws` | pass, 2569 jobs |
| `#axiom_audit` over the changed core modules | 7470 declarations within `[propext, Quot.sound]`, no planned goal |
| `#axiom_audit` over the changed law modules | 4379 declarations within `[propext, Quot.sound]`, none modulo a planned goal; one planned goal, `rows_divergence_adequate` |
| The batteries (`lake build Test`), the whole-tree axiom gate included | pass, 4300 jobs |
| `make check-ts`, `make check-ocaml`, `make check-gen` | pass |

At `c9df840` the committed OCaml still admitted a delayed read; `62dc2ac` repairs that. The commit
after it changes comments, claim titles, documents, two batteries and one OCaml test. The kit still
reports a refused delayed read as `Waiting`, and `ocaml/engine/kit/kit.mli` says so.

`ExternalOnly.empty_heap` (`src/Effect4/Laws/Program/HostSource.lean`) has no consumer now, and the
modules under it serve that law alone. The proof cleanup takes them.

Not run: `make check-gen-full`, `make check-kernel`, the ratchets and the nightly censuses.

The two gates need tools that this container did not have. `check-ts` accepts bun 1.4.2 and node 22.23.2 alone (`ts/eff/ingest/pins.ts`). `check-ocaml` needs ocamlformat 0.29.0 and a yojson below 3. The CI workflow installs bun 1.3.14, and neither OCaml package. So its two gate jobs cannot pass as written. In the three runs read, the build job failed first and both were skipped.

Two results changed the landing. The shape pins of the kit moved to format version 5, because `DeclReason.internalHandle` is a new case of the admission's shape. The TypeScript profile had an old pin of `lean4-typescript` at the base, and it is regenerated.
