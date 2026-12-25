# The core redesign: diagnosis, target and order

**Know first.** The tree proves a lot about a machine and almost nothing about programs. Until this
note, the one registered relation between two programs held between programs that run to 1 and to 2
(`E4-DEN-CE-006`). The redesign gives a program a meaning of its own first. The machine proofs come
second.

The owner set the direction on 2026-12-25: work on the core of the language and on the proof
infrastructure, and do the larger redesign. Questions of the host boundary wait.

- Base: `aca92a6`, branch `claude-pooks/wizardly-euler-himwoo`.
- Method: six readers measured the tree, two designed a redesign, and one attacked both designs. Each
  number below comes from a command or a scratch Lean run of theirs. The counts of theorems come from
  scripts over the sources, so they are approximate.
- The roadmap of the earlier audit is `pure-algebra/lean4-effect4#5`. Section 3 lists the claims of it that did
  not hold.

## 1. The core problems, in order

| # | Problem | Root cause | What it blocks or costs |
| --- | --- | --- | --- |
| 1 | No usable equality of programs | The call trees answer one exit for each construct that they do not cover. The total meaning, `denoteR`, holds the address of a scope's body and not its meaning. | No law of a library form, no rewrite, no resource law about a program. R10 has no theorem of its own shape. |
| 2 | An equality of runs counts steps | The machine counts a suspension as a step, and a yield follows from the count. A theorem that compares runs at each budget separates `suspend e` from `e`. | DI-12 rules that a derived form is an expansion. No expansion can have a theorem under the present observation. |
| 3 | A machine step does not say what it wrote | `driveStep` and `evaluatePrim` return a rebuilt record. | 626 theorems open a step helper again (17,197 lines). Most of them are in the guard, the handles and the finalizer ledgers, and few are in typing. |
| 4 | Each new kind of typing information became a new judgment | The declaration table, the world, the requirement row and the mask are each a second copy of a judgment, not a parameter of one. | Membership of a value in a type has four spellings. The safety theorem admits `die missingService` at an empty requirement row (`E4-TYPED-CE-008`). |
| 5 | `Eff` is the printed surface and the calculus at once | The language cannot raise a cause that a value holds. It cannot register a finalizer program on a scope. | `scoped`, `acquireRelease`, `provideLayer` and each layer combinator are primitives of the machine, with their own names, typing and proofs. |
| 6 | The proof graph does not separate a result from scaffolding | A tag, a docstring or a comment is enough to keep a theorem (decisions row 453). | 143 modules (19,323 lines) are reached by no claim, goal, test or tool. That number is an upper bound (section 4, step 3). |

One claim also has the wrong statement. `once-placed-finalizer` counts the pushes of a source address.
Its premise excludes a finalizer in a loop, a helper or a layer, so it says nothing there. DB-07 asks
for a count by registration.

## 2. The target

- **One meaning.** The control tree (`treeOf`, `src/Effect4/Laws/Program/ControlTree.lean`) is one
  fold over all 29 constructors. A control node holds the meanings of its own bodies.
- **Two relations between programs.** `SameTree` is equality of control trees, and it is a congruence.
  `EffEquiv` is equality of what a host can observe. On the row fragment with loops, the first implies
  the second.
- **The machine implements the meaning.** One theorem for a completed run at one fiber, extended one
  operation at a time. The concurrent statement waits for the first decision of section 5.
- **One judgment for a value in a type**, with the world, the declarations and the allocations as
  parameters. Then one theorem per atom: at typed arguments it answers a member of its result type.
- **One step relation**, if and only if it shortens a hard family of proofs.
- **A smaller calculus.** A library form is its rc.112 definition with an equality theorem, and not a
  constructor.

`denoteR`, the reference machine and their frozen contracts stay as they are. A design that ran the
reference machine on the control tree was dropped. It contradicts `run_eq_ref_table`: no meaning that
identifies `suspend e` with `e` gives the run's exit at each budget
(`probes/NoExactAgreement.lean.txt`).

## 3. What the earlier audit claims

| Issue | Claim | What the tree shows |
| --- | --- | --- |
| CP-06 | 102 dead modules, 12,358 lines, kept alive by tags | 143 modules, 19,323 lines, at `c9df840`. A tag is on 32 of them. The others stay by a docstring, a document or a comment. |
| CP-06 | The list is safe to delete | It is not. A battery reaches `Laws/Program/AtomRules` through a search bank, and `Laws/Author/Explain` through its commands. A frozen contract names theorems of two others. |
| CP-08 | `ofProgram_eq_denoteRowsB` needs about 70 lines | It took about 170, at a larger fragment. |
| CP-08 | The Rocq fact stays outside Lean | `ofProgram_approx` has a Lean proof of about 170 lines. |
| CP-09 | 13 clauses are proved three times | They are stated twice, in `GuardState` and `SchedulerState`. |
| CP-09 | Each invariant repeats the driver's loop | Most go through `src/Effect4/Laws/Machine/Lift.lean`. `Handles`, `Book` and two others do not. The repeated work is the case analysis of one step. |
| CP-10 | `FitsAt` needs a step functor | `Val.obligations` gives it already (`src/Effect4/Program/TyDecls.lean`). One judgment over it gives `Fits` and `MemberIn` (`probes/OneMembership.lean.txt`). |
| CP-11 | A typed `Term.app` retires the premise `atomOf = nativeAtomTy` | It does not. The premise exists because the signature has the atoms' typing as a field. Removing the field retires it from 125 theorems, with no wire change. |
| CP-12 | Fewer `Ref` operations save proofs | `src/Effect4/Laws/Machine/RefKernel.lean` already states each heap row but `refMake` as one kernel. |

## 4. The order

| Step | What | Needs | Done when |
| --- | --- | --- | --- |
| 1 | The control tree, its congruence, and `EffEquiv` with its fragment. **This landing.** | — | section 6 |
| 2 | The tools' call tree is the meaning, and a larger budget extends it. Both are Lean theorems. **This landing.** The control tree is the one meaning (decision 3), and `DenoteCtl.lean` is gone. The callers of the older readings move, each for its own reason. | 1 | the two statements rest on no goal |
| 3 | Headline claims, about programs, types, values and library modules, are the only roots. **The places and the list landed** (section 11). The cuts wait for decision 2. Each other claim names the headline that it serves. The report prints what nothing reaches. Then cuts in batches. | — | each surviving module is reached from a headline, a test, a tool, a contract, a search bank or a command |
| 4 | A test of the step relation. It passed, and the relation landed (section 8). The driver chain of `Handles` went onto `Lift` first. Two families of the release custody wait for decision 2. | — | each family that moves gets shorter |
| 5 | One membership judgment, then one theorem per atom for its result type. **Landed** (section 8). | — | the four spellings are instances of one definition (`MemberAt`) |
| 6 | Safety reads the requirement row. **Landed** (section 8). | — | an admitted program with an empty row never records a missing service (`m7_no_missingService`) |
| 7 | The reading at one fiber, one operation at a time: masks, then scopes and releases, then layers. **The masks landed** (section 9). | 1, 2 | each operation's cut becomes a reading, with its agreement with the machine |
| 8 | The language repair: raise a cause held in a value; one handler; an operation that registers a finalizer. Then `acquireRelease`, `scoped`, `forkScoped` and the layers as expansions. | 7, the first decision | each constructor goes after its equality theorem |
| 9 | Release stated per registration. **Landed** (section 10). It did not wait for step 3. | — | the source-address claim and its goal are gone |
| 10 | `Eff` is only a program: the module block outside it, one form of call, no statement blocks, the signature as data | 8 | one planned break of the stored form |

```mermaid
flowchart LR
  s1["1 one meaning"] --> s2["2 the tools' tree"]
  s1 --> s7["7 one-fiber reading"]
  s2 --> s7
  s7 --> s8["8 language repair"]
  s8 --> s10["10 Eff is a program"]
  s4["4 step relation"]
  s3["3 headline claims"]
  s9["9 release per registration"]
  s5["5 one membership"]
  s6["6 safety reads the row"]
```

Steps 1 to 6 need no decision. Two parts of step 3 do: a law that nothing reaches may go, and so may
the source-address claim. The generated codecs and the typed print proof are a separate lane. They cost
build time and explain none of the six problems.

## 5. What the owner must decide, and when

1. **Before step 8: may two equal concurrent programs differ in where a fiber yields?** Recommended:
   yes. The program of `probes/Yield.lean.txt` answers 0, and it answers 1 after 2050 suspensions are
   put before its last read. Without this, no library form can be an expansion with a theorem. The
   price is that such a theorem speaks of the set of a program's runs.
2. **In step 3: may a law go when nothing reaches it, and may the source-address finalizer claim go?**
   Recommended: yes to both, with the wider roots. This amends rows 453 (3) and 394 (7).
   **The second part is ruled, 2026-12-25.** The claim and the proof that serves it go when a count by
   registration is proved in their place. **Done** (section 10). The first part is open.
3. **In step 2: is the control tree the one meaning, with the block meaning as its reading at one
   fiber?** **Ruled yes by the owner, 2026-12-25.** This amends rows 344, 389 (1) and 394 (3).
4. **Does the Rocq copy of the call tree stay?** No declared fact cites it now. Recommended: retire
   the skeleton and its proof, and keep the store's proofs.
5. **Before step 10: may the stored form of a program break once?** Recommended: yes, in one planned
   break.

## 6. What this landing holds

| Theorem | Concept and requirement | Claim or consumer | Reach | What it does not establish |
| --- | --- | --- | --- | --- |
| `SameTree.replaceAt` | `initial-algebras-folds`, R10 | `control-tree-congruence` | every row table and program; an address through programs, program lists and fiber actions, a definition body included | equality under a layer or a generator statement; of types; of runs |
| `flatProgram_treeOf` | `translation-simulation`, R6 | `control-tree-blocks`; `SameTree.wholeBlock` | every table, budget, context and environment, on `BlockRows` | a meaning for a scope, a mask, a layer, a generator or a second fiber, which read as cuts |
| `SameTree.completed_blocks` | `translation-simulation`, R10 | `control-tree-runs`; the reader `suspension_in_body` | completed runs of `BlockRows` programs that one host alone drives, at any two budgets | that a run completes; a run with a clock step or an interruption |
| `SameTree.effEquiv` | `translation-simulation`, R6 | a step of `call-chain-equivalence` | the row fragment with loops | the converse, which fails (`idle_differs`) |
| `EffEquiv` (restated) | `translation-simulation`, R6 | `call-chain-equivalence`; `effEquiv_runWith` | the relation holds its fragment | anything outside the fragment |
| `ofProgram_eq_denoteRowsB` | `translation-simulation`, R6 | `run-tree-meaning` | `LoopedRows`, wider than the goal was | a generator, a definition block, a call, a service, a context region; the lowering; the machine |
| `ofProgram_approx` | `translation-simulation`, R12 | `run-tree-extends`; `settle_sound` | every program and table | that a budget suffices |

`ControlTree` is a codomain and not a second program representation. Its sort is `Eff`, `treeOf` is a
fold of the generated algebra, and nothing stores a tree.

**What the review changed.** Two readers attacked the first draft, and two more checked them. They
found each arm of the fold faithful to the machine, for all 29 constructors. In the draft, a definition block had the tree of its main program alone. So two blocks with different bodies
had one tree, and they ran to 1 and to 2: the defect of `E4-DEN-CE-006` again. A block now holds the
trees of its bodies. The draft also claimed a tie to the machine that no theorem gave.
`flatProgram_treeOf` and `SameTree.completed_blocks` give it.

**Where equality of control trees stops.** These cases are controls in
`Test/Program/ControlTreeContract.lean`.

- A layer reference is an absolute path into the program's text, and a tree holds neither the text nor
  a layer's identity. So an exchange can change what a reference names, and one build can become two
  (`E4-DEN-CE-007`). The repair is a binder for layers, in step 10. It must carry the identity too.
- A yield follows from the count of the operations. Another fiber or the host's clock can act at a
  yield (`E4-DEN-CE-008`). This is the first decision of section 5.

**A law that is false.** `bind X (succeed answer)` and `X` have one tree at one environment. An
interruption separates them, because a store operation gives its answer to the next frame with no
yield check (`E4-DEN-CE-009`). So the monad's right unit needs a premise in step 8. The relation at
every environment has the same limit for programs that do not type
(`probes/untyped_right_unit.lean.txt`).

No theorem connects the tree of a scope, a mask, a race, a fork, an await or a layer to a run yet.
Step 7 does, one operation at a time.

## 7. Proposed rows for `docs/core/decisions.md`

- **New.** The redesign of the core, by the owner's direction of 2026-12-25: this note's order. The
  control tree lands beside the older meanings, with `EffEquiv` restated and `E4-DEN-CE-006` to
  `E4-DEN-CE-009` registered.
- **Rows 344 (1), 389 (1) and 394 (3), amended by the owner's ruling of 2026-12-25.** The control tree
  is the one meaning, and the block meaning is its reading at one fiber. `Ctl`, `denoteCtl` and the
  claim `rows-meaning-control-instance` are gone: nothing used them. `denoteCtl_inl`, which row 394 (3)
  kept them for, is not in the tree. C4b closes with them. `Folds/Denote.lean` stays while `denote` and
  its budgeted forms do, because the traversal census reads its connectors.
- **Row 411 (1), (3), (4) and (6), amended.** `Tree.ofProgram_approx` and
  `Tree.ofProgram_eq_denoteRowsB` are Lean theorems, and the tree holds no declared fact. Their claims
  are `run-tree-extends` and `run-tree-meaning`.
- **New.** A finalizer is counted by its registration. For an `onExit` frame that is the place of
  the push in the trace. For a scope's finalizer it is the scope with its key. The claims are
  `finalizer-registration-once`, `finalizer-exit-settles` and `scope-registration-once`. The claim
  `once-placed-finalizer` and its proof are retired by the owner's approval of 2026-12-25.
- **Row 394 (7), amended.** The route for `once_placed_outside_census` (the source ledger and the
  release balance on every program) is closed with the goal. The files are at
  `git:4df2dbe:src/Effect4/Laws/Program/FinalizerRun.lean`.
- **Row 453 (3), note.** `census_pushes_once` and `source_funded_reachable` are cut by the owner's
  approval, and not by reach alone.
- **Row 456 (7), amended.** `once_placed_outside_census` is retired without a proof. One planned
  goal remains under `src`: `rows_divergence_adequate`.
- **Row 394 (3), note.** The control tree is the one carrier. The block meaning held a second one (`BlockCarrierB`, `blockAlgB`), and it is gone too. `denote`,
  `denoteRows` and `denoteRowsB` stay as readings on their fragments.
- **Row 379 (2), note.** The block meaning reads the mask flag beside the context (`Ambient`), because
  `getInterruptible` answers it. The ruling is extended and not reversed. `BlockRows` admits the
  masks and a plain program at the root.
- **Row 383, note.** `cata_blockAlgB_approx`, which the row names, is gone. `flat_approx` replaces it.
- **Row 65, note.** The bank `Effect4.Atoms` is deleted. It had rules, but no proof asked for it
  except its own control. A bank needs a consumer beside its control.
  The fixture of the bank `Effect4.CodeClosure` reads `CodeClosure/Correlated.lean` now.
- **Row 132, note.** A person writes a case on `Ty` in two modules now:
  `Laws/Program/Member.lean` and `Laws/Program/Typed/Membership.lean`. The judgment is `MemberAt`.

- **New.** Each registry claim has a place: a headline, a step, or beside a headline with a reason.
  The report checks a step and a claim beside a headline in the compiled proofs. A sentence, a reason
  and the choice of a headline are the author's judgement. A headline sentence says no more than its
  theorem, so it names the premises that limit it.
- **Row 344 (3), note.** `localRunC_compile` is gone. The two session theorems with no loop follow from
  the ones on loops, through `hostRunB_of_straightRows`.
- **Row 445 (1) and row 361, note.** `handler-fold-root` and `random-descent` keep their rows, beside
  `module-check` and `flush-fair`.
- **New.** A law about runs is stated for each evaluator with a named premise, and its claim points at
  the public form. The registry names the stand-ins, and the title of a claim about one says so.
- **New.** The claims `run-conforms-postcondition` and `run-agrees-model` are about `BlockRows`. The
  forms on `StraightRows` stay as corollaries.
- **The tool.** The compiled `semantics-report` stops on `String.hash`. It needs
  `supportInterpreter = true` in `lakefile.toml`.

Questions for the owner, from the same reviews:

- May a law module go when `make unneeded` puts it in its first list? Recommended: yes, in batches,
  each with a build of the batteries. `Program/Typed/Frames.lean` is on the list and runs a check
  under a guard, so that check moves first.
- May `ledger-run` go, now that it has no instance? May
  `answer-flow-history` go? Both have no user but their claim.
- May the close walk carry its keys, with an event for each start? It
  changes the machine. `ReleaseCustody.Execution.history` waits for this answer.
- Row 71: may `hasTy_sub` and `hasTy_normalize` be corollaries of `member_sub` and
  `member_normalize`? Recommended: yes, as one commit. It leaves one walk of the order and one of the
  normal form.

## 8. Steps 4, 5 and 6

An agent designed each step with compiled proofs, and a second one attacked the design.

**One step relation** (`src/Effect4/Laws/Machine/Writes.lean`). A command opens once and then runs
writes, and each write holds what its producer knew. `driveStep_writes` gives it for all 18 commands,
at any code, saved state and evaluator. An invariant is then one case for each write.

| Family | Its file | Lines removed | Lines added |
| --- | --- | --- | --- |
| The handles, driver chain onto `Lift` | `Laws/Machine/Handles.lean` | 278 | 137 |
| The handles, one command | `Laws/Machine/Handles.lean` | 1400 | 353 |
| The frames of a command (`command-moves`) | `Laws/Program/CommandFrames.lean` | 306 | 84 |
| The fork ledger | `Laws/Machine/ForkLedgerInvariant.lean`, `Laws/Program/Guard/ForkLedger.lean` | 139 | 26 |
| The stack ledgers | `Laws/Program/PlaceFunding/` | 325 | 115 |
| The relation | `Laws/Machine/Writes.lean` | — | 971 |

The counts are `git diff --numstat` over `8008740..9aedc41`. They are net 762 lines fewer. Every
headline statement is unchanged. The handles alone would not have paid for the relation: with it, that
file saves 76 lines. It pays from the second family on.

What the relation does not give:

- It is an over-approximation. It proves invariants, and no equality of results.
- It drops tests that `driveStep` made. A fiber that starts may be parked, and a loop command names no
  owner. So the guard cannot read it as it stands.
- It says nothing of the order of the commands left (`driveStep_emitted`).

**One membership judgment** (`src/Effect4/Laws/Program/Member.lean`). `MemberAt r v t` is one inductive
over the checker's own step, `Val.obligations`. A reading `r` holds three things: the table of
declared names, the allocation table, and one condition that the seven capability heads ask. Before,
four spellings said when a value is in a type, and each had its own monotonicity, order and term laws.

| Before | Now |
| --- | --- |
| `Fits w`, a recursion with a fixed point for names (`FitsAt`, `NameFits`) | `MemberAt` at the world's reading |
| `MemberIn`, an inductive under a table | `MemberAt` at the reading that asks nothing |
| `Val.hasTy`, the Boolean check | unchanged; under a table, `Val.hasTyIn` decides the second reading (`hasTyIn_iff`) |
| the pointwise environments `Fits`, `FitsIn`, `FitsWith` | `ListRel` at a membership |

| Theorem | Concept and requirement | Consumer | Reach | What it does not establish |
| --- | --- | --- | --- | --- |
| `MemberAt.map` | `store-typing`, R3 | `fits_mono`, `memberIn_mono` | every change of what is read | that a world is reachable |
| `MemberAt.congrOver` | `store-typing`, R3 | `member_sub`, `member_normalize`, `fits_instantiate_widens` | every change of a type under its head | an order between two bodies of declared names |
| `NativeAtom.answers` | `store-typing`, R4 | `evalTerm_answers`, `nativeAtom_typed` | every native atom at every lawful reading | an atom of another signature |
| `evalTerm_answers` | `store-typing`, R4 | `evalTerm_fits`, `evalTerm_progress`, `evalTerm_hasTy`, `evalTerm_isSome` | every typed term over members, at a table within the reading's | a host row; a term the checker refuses |

Every registry claim keeps its statement. A new constructor of `Ty` now owes one arm of the step and
its congruence. A new atom owes one case of `NativeAtom.owes`. Three costs are real:

- A closed membership no longer reduces by `rfl`. Its proof names the rule: `MemberAt.leaf rfl rfl`,
  `fits_capability` or a `member_*` inversion.
- The premise that a signature's atoms are the native table's (`atomOf = nativeAtomTy`) stays. It goes
  when the signature loses that field, which is a separate step.
- `ShapeFree` stays a condition of the world's reading. So `MemberIn` at an exit type admits a cause
  that `Fits` refuses, as before.

**Safety and the requirement row.** The tree has held the needed fact since 2026-10-12. Each code
position is typed at a row that its fiber's context covers (`AmbientProg`). So the exit
judgment does not read the row. It refuses `die missingService` at every type, and a frame has nothing
to carry between two rows. Three proofs lose a case. The first design also refused such a failure from
a host, which changes the product. That part did not land: rc.112's own `Context.getUnsafe` throws it,
so a reply can carry it. The controls stand in
`Test/Counterexamples/Machine/Runtime/HostReservedDefect.lean`.

Proposed rows: row 117 is closed, part two included. Row 94 gets a note: the bank `StepInv` is gone,
because its one family reads the relation. Row 454 (2) gets a note: `driveStep_transports` is proved
from `driveStep_writes`.

### Step 5, after its review

**Why the name moved.** `Effect4.Program.Member` was already the core namespace of the rules on one
union member (`Member.list`, `Member.option`, `Member.fiber`, `Member.exit`, `Member.cause`). A
membership proof `h` could then resolve `h.list` to a function on types. The core names stay, the
lemma names `member_*` stay, and the module stays `Laws/Program/Member.lean`.

**Two words.** The dictionary already used "reading" for an evidence word and "capability" for a
handle in a reply. The structure `Reading` keeps its Lean name. Its term is "membership reading", and
its condition is the "capability condition". Each of the four entries points to its neighbour.

A second commit makes the two entries say what the definitions say. A lawful reading owes three
things: the condition at `unknown`, its passage between any two exit types, and its passage along the
order. The exit type is the seventh capability head, and it is no handle type.

| Theorem | Concept and requirement | Claim or consumer | Reach | What it does not establish |
| --- | --- | --- | --- | --- |
| `Fits.get?` (back) | `store-typing`; serves R4 | the denotation contract, item 2 | a position in an environment that fits by the shape check | membership in a typed world |
| `evalTerm_fits` (one premise less) | `store-typing`; serves R4 | `evalTerm_fits_native`, which fills `M3bAssembly.evalTerm_fits`; `checked_provideService_arm` | a typed term that evaluates, at a signature whose atoms are the native table's | that the term evaluates (`evalTerm_progress`) |
| `ListFoldRules.preserved` (one premise less) | the claim `fold-typed-atomic-update`, R4 | a field of `fold_typed_atomic_update` | a typed fold that answers | that the fold answers (`typed`) |
| `member_liftIn_transfer` (now tagged) | `store-typing`, R3 | `member_listOfIn`, `member_optionTyIn`, the read and the write in `MemberRecord.lean` | a lifted rule at a table within the reading's, at every lawful reading | anything of a type that the rule refuses |
| `member_fieldAdmitsIn` (now tagged) | `store-typing`, R3 | the record laws of `MemberRecord.lean` | a field written under a table within the reading's | the converse: a member can fit a type that the check refuses |

**What went.** The comparison reads the compiled graph of `Effect4.Laws` before the judgment and
after it. A theorem goes when each of its users goes too. A user that had no consumer before the
judgment stays, and so does what it uses. A name in a claim, a frozen contract, a battery, a search
bank, a tool or a document stays. The graph from before is the reviewer's, at `bc10ffe`, which is older than
`f14752e`. Its extra differences are in the files of step 4, and this commit leaves those files alone.

| Module | Deleted | Lines |
| --- | --- | --- |
| `ErrorQueries.lean` | `queryReasons?_exitErr`, `queryReasons?_typed`, `queryTag_typed`, `queryError_typed` | 61 |
| `Typed.lean` | `Val.hasTy_list_inv`, `Val.hasTy_bool_inv`, `termTy_app`, `evalTerm_app`, `evalTerms_cons`, `termTy_record_inv`, `termTy_fold_inv` | 53 |
| `Typed/Membership.lean` | `fits_string`, `fits_string_inv` | 3 |
| `Typed/RecordValues.lean` | `namedFit_hasTy` | 38 |
| `AtomRules.lean`, `Test/Program/AtomRulesRed.lean` | the bank `Effect4.Atoms`, `pair_inv_closes`, the negative fixture | 76 |

The critic's list was longer, about 50 theorems and 440 lines. The rest of that list has a reason to
stay: a contract or a claim names it, or its user was there before the judgment without a consumer.
`namedFit_check_iff` is one of these: `Record.lookup_required_hasTy` still rewrites with it.

**The bank `Effect4.Atoms`.** Row 65 gives a bank a control that closes only with its clause, and a
bank returns with the lemma that needs it. This bank had five rules and its control, and no proof
asked for it. That was so before the judgment too. The bank is deleted, as `StepInv` was.

**Not done: `hasTy_sub` and `hasTy_normalize` as corollaries.** Row 71 fixes their present route, and
the owner has not ruled. The measurement on this tree, by the same comparison:

- 38 theorems, 393 lines, lose their last use: 20 in `TyView.lean` and `Admits.lean` (186 lines), 18
  in `TypeAlgebra.lean` (207 lines). The two present proofs are 31 lines more.
- It costs about 40 lines: a leaf lemma, a context lemma and two corollaries
  (the reviewer's probe `Collapse.lean` compiles at the base of the review).
- `Ty.hasTy_join_left` and `Ty.hasTy_join_right` use both laws and stand before the judgment in the
  import order. They move after it. Their users, `Admit.lean` and `Residual.lean`, are already after it.
- `Val.hasTy_admitsSub` stays in every case: `Val.hasTy_admitsMono` (a template at wider bindings) reads its
  fields. `cata_admits_sub` goes, and a comment of `tools/Effect4Gen/View.lean` names it.
- The critic's figure is 58 theorems and 629 lines. It also counts what only a theorem without a
  consumer still uses.

**Measured** (`git diff --numstat`, from `4df2dbe`):

| Commit | `src` | `Test` | `docs`, `tools` |
| --- | --- | --- | --- |
| The frozen fact and the premise | +16 -12 | +2 -2 | none |
| The name `MemberAt` and the dictionary | +204 -195 | +3 -3 | +17 -15 |
| The deletions | +16 -226 | +1 -35 | none |
| The two entries, corrected | +13 -9 | none | +2 -2 |
| All four | +241 -434 | +6 -40 | +17 -15 |

## 9. Step 7, the first operation: masks

**Step 7, first operation: masks at one fiber.** A completed run now agrees with the control tree of
its program where the program holds `uninterruptible`, `interruptible`, `restore` and the read of the
mask flag. Four commits do it, and a fifth corrects
texts after the review.

1. `Follows` (`src/Effect4/Laws/Program/Agreement/Follows.lean`) is one relation: a fiber goes where
   its tree goes. It has one law for each shape of the frame machine. The law of a frame holds the
   cases of a cut, a wait and a divergence once.
2. The block meaning is the reading of the control tree at one fiber, by definition. The second fold
   and the theorem that joined the two are gone.
3. The masks. The reading takes an `Ambient`, which is the context and the mask flag.
4. `BlockRows` admits a plain program beside a definition block at the root. So H9 on loops is an
   instance of H9 on blocks, and its own proof is gone.

A mask is transparent around a program that reads no flag (`denoteBlockB_mask`). That can
fail around a program that reads the flag: `getter_sees_mask` is the control (`E4-DEN-CE-010`). The
premise is sufficient, not necessary: a program can read the flag and not show it.

| Theorem | Concept and requirement | Claim or consumer | Reach | What it does not establish |
| --- | --- | --- | --- | --- |
| `Follows.frame` | `translation-simulation`, R6 | the arms of `compilesBlk`, a step of `rows-block-host` | one fiber with host calls, at every host, stack, mask flag and context | a run of the machine, a second fiber or progress |
| `flat_approx` | `translation-simulation`, R10 | `denoteBlockB_approx`, the claim `block-handler-monotone` | every control tree and handler | that a budget suffices |
| `flatProgram_treeOf` | `translation-simulation`, R6 | the claim `control-tree-blocks` | `BlockRows`, at every budget, context, mask flag and environment | anything of a machine |
| `follows_mask` | `translation-simulation`, R6 | the three mask arms of `compilesBlk` | a mask at both flags | an interruption |
| `h9_blocks` | `translation-simulation`, R6 | the claim `rows-block-host` | completed, host-driven runs of `BlockRows`, now with masks and plain programs | that a run completes; a clock step; an interruption |
| `Run.Completed.agree` | `translation-simulation`, R10 | `SameTree.completed_blocks`, the claim `control-tree-runs`; `masked_main_runs_alike` | two completed runs with one block meaning | equal budgets or equal steps |
| `denoteBlockB_mask` | `translation-simulation`, a step of `control-tree-runs` | `masked_main_runs_alike`, `masked_program_runs_alike` | a program and definitions whose trees read no flag (`Flagless`) | a decision of `Flagless`: each program proves it |
| `denoteRowsB_eq_session_host` | `translation-simulation`, R6 | the claim `rows-loop-host` | as before, with no second premise `LoopedRows` | anything of a run stopped at a call |

`masked_run_completes` proves every field of `Run.Completed` for one masked block. So the headline
theorem is not vacuous under a mask.

| Commit | Lines of `src` added | Removed | Net |
| --- | --- | --- | --- |
| One relation (`c126775`) | 780 | 1322 | −542 |
| The reading is the meaning (`c74fe20`) | 774 | 1250 | −476 |
| Masks (`0022018`) | 662 | 344 | +318 |
| Plain programs (`c93210c`) | 266 | 178 | +88 |
| Texts after the review (`11b0c77`) | 3 | 3 | 0 |
| All five against `4df2dbe` | 2139 | 2751 | −612 |

The counts are `git diff --numstat`. `Test` gains 179 lines and loses 4. The first two commits pay
for the masks. A new operation is now one arm of `flat`, one arm of each of its two laws, and one
arm of the agreement.

What stays open:

- Most masked programs in the tree also wait, fork or open a scope. They stay outside `BlockRows`.
- No statement covers a run with an interruption. It cannot be a function of the control tree alone
  (`E4-DEN-CE-009`), so it must speak of a set of outcomes.
- The next operation is the scope. A write of the stores fits `Follows`: the critic proved a one-line
  law for it, which waits for its use. The special handling of `scoped` in `evaluateNative` is
  untested, and that step begins there.
- `compilesAt_loopedDataRows` is still a second induction over the row fragment.

## 10. Step 9: finalizers counted by registration

**Finalizers counted by registration** (step 9; `src/Effect4/Laws/Program/Registration/`,
`src/Effect4/Laws/Program/ScopeKeys.lean`). The old route summed weights by finalizer name over all
fibers. The new one names one registration. For an `onExit` frame it is the fiber and the place of
the push in the trace. `readBook` folds the trace at one fiber, and a start spends the frame that
the fiber's last pop removed. For a scope's finalizer the registration is the scope and the key.

| Theorem | Concept and requirement | Claim or consumer | Reach | What it does not establish |
| --- | --- | --- | --- | --- |
| `reading_accounts` | `scope-lifetime-finalization`, R11 | `finalizer-registration-once` | every reachable machine of every program, table, budget and history; loops, helpers, layers and races too | that a finalizer ends; progress; anything about a scope's finalizers |
| `exited_starts_all` | `scope-lifetime-finalization`, R11 | `finalizer-exit-settles` | the same, at a fiber that has exited | a start for the two exceptions: a `scoped` region's own frame, and a frame whose finalizer an interrupt may skip |
| `leaves_for_good` | `scope-lifetime-finalization`, R11 | `scope-registration-once` | the same, for a key that a reachable machine holds in its scope | that the close walk starts each finalizer, or starts it once |
| `close_takes` | `scope-lifetime-finalization`, R11 | a step of `later_law` | every close of a scope, at any store | a start of what the close took |
| `starts_le_pushes` (same statement, new proof) | `scope-lifetime-finalization`, R11 | `finalizer-starts-bounded` | every reachable machine and source path | a bound on the pushes of one source |
| `LabelledMove`, indexed by its fiber | `scope-lifetime-finalization`, R11 | `move_balanced`; `StackLedger.kept_of_moves` | every labelled frame move | `kept_of_moves` has no instance now |

**What the review changed.** The first draft claimed the bare existence of a pairing. A word exists
in which one registration starts twice, another never starts, and the draft's pairing still holds.
So the claim is now the trace's own reading. `readBook` refuses that word, and the word is a red
control in `Test/Program/RegistrationControls.lean`. The first draft also left a premise open: the
key is below the supply. `key_below` gives it at every reachable machine. The exit claim now names
both of its exceptions in its title.

**What R11 still owes here.** Both are open parts of the requirement row.

- The close walk carries finalizers without their keys, and no event names a start. The repair
  changes the machine.
- The exit claim excepts a `scoped` region's own frame also when its scope holds finalizers. The
  step shows that the frame starts nothing only at an empty scope. The trace does not record it.

**The deletion** (the owner's approval of 2026-12-25). The claim `once-placed-finalizer`, its
planned goal `once_placed_outside_census` and `once_placed_pushes_once` are gone. So is each module
that only that proof used. A script read the set from the compiled environment of this tree. It is
the design's set of 94 modules, with two changes. `FinalizerRun.lean` stays with the new proof. The
one lemma of `Laws/Machine/FinalizerBookkeeping.lean` that had a user is in
`PlaceLedgerConnect.lean`, and the file is gone. `ReleaseCustody.Execution.history`, `ledger-run`
and `answer-flow-history` stay with what they use.

True theorems that go with nothing in their place:

- `FinalizerRun.census_pushes_once`: a source inside the census pushes its frame at most once. No
  theorem now bounds the pushes of a source by a number, for any program.
- `FinalizerSource.source_funded_reachable`: the source ledger holds along every run of a
  once-placed program.
- `PlaceFunding.Local.history_funded` goes too. `LocalOn.history_funded` stays and is the wider
  form.

`ledger-run` has no instance now, and its docstring, its claim and `semantics.md` say so.

What the deletion does not come from: it did not need the new theorems. Without
`once-placed-finalizer`, 89 modules had no user. The new count frees 5 more, and it buys the
stronger statement.

| Commit | `src` added | `src` removed | `Test` added | `Test` removed |
| --- | --- | --- | --- | --- |
| 1. The labelled move names its fiber | 160 | 146 | 6 | 5 |
| 2. The count by registration | 2034 | 61 | 58 | 0 |
| 3. The retired claim and its proof | 162 | 12819 | 7 | 9 |
| 4. The docstrings after the review | 42 | 41 | 0 | 0 |
| All four | 2387 | 13056 | 71 | 14 |

The counts are `git diff --numstat --no-renames` over `4df2dbe..9f8c153`. Documents and the claim
registry add 46 lines and remove 14. The last row reads the two ends, so it is less than the sum.
The proof of `starts_le_pushes` is 141 lines with its header, over the 1760 lines of
`Registration/`.

**What the second review changed.** It found docstrings that named deleted work, and four texts
that said "once" where the theorem says at most once. Commit 4 repairs both. A comparison of the
names in the two compiled environments finds no other deleted name outside `decisions.md`.

`#axiom_audit` over the 38 changed or new law modules and `ReleaseCustody.Execution`: 2402 declarations within `[propext,
Quot.sound]`, 0 modulo planned goals.

## 11. Step 3: headline claims

**Step 3, the first part: headline claims.** The registry says where each claim stands (`Place`,
`tools/ProofGraph/Registry.lean`). A headline states a main result in a plain sentence. A step is
used by the proof of a headline, or by the proof of a claim beside one. A claim beside a headline is
used by no such proof, and it gives a reason.

`placeClaims` (`tools/Tools/Semantics.lean`) reads the compiled proofs. It refuses a step that
nothing uses, and a claim beside a headline that a proof uses. It cannot check a sentence, a reason
or the choice of a headline. The report says so.

| Place | Claims |
| --- | --- |
| headline | 45 |
| beside a headline | 183 |
| step of a headline | 86 |
| step of claims beside a headline alone | 30 |
| no theorem of its own | 6 |

Three claims that the brief asks to put beside a headline are steps: `denote-typed-layer-free`,
`on-failure-typed` and `all-guard-typed`. The proofs of `load-typed-layer-free` and `on-exit-typed` use
them, so the check refuses the other place. Both of those stand beside a headline.

The session theorems with no loop are now instances of the ones on loops. So a run that a host drives
has one chain of theorems: blocks, then loops, then no loop. They stand in one file.

| Theorem | Concept and requirement | Claim or consumer | Reach | What it does not establish |
| --- | --- | --- | --- | --- |
| `denoteRows_eq_session` (new proof) | `translation-simulation`, R6 | the claim `rows-denotation-session`; `get_session` | `StraightRows`, a funded run at rest that a host drives | a run with an interruption, a clock step or a handle row |
| `denoteRows_eq_session_host` (new proof) | `translation-simulation`, R6 | the claim `rows-denotation-host`; the driver law and the validated runs | as above, for a run that exited | that a run finishes |
| `h8_loopedRows`, `denoteRowsB_eq_session_host` (moved) | `translation-simulation`, R6 | the claims `rows-loop-session` and `rows-loop-host` | unchanged | unchanged |

`make unneeded` prints three lists of law modules:

- the modules that nothing needs;
- the modules that only a claim beside a headline needs;
- the modules that stay only because a battery, a tool or an example imports them.

The command's answer at `808df1b`:

```text
Law modules that nothing needs: 31 modules, 4605 lines
79  Effect4.Laws.Library.Semaphore.Reading
15  Effect4.Laws.Program.Typed.Frames
176  Effect4.Laws.Program.NativeScopeFields
112  Effect4.Laws.Program.ReleaseCustody.FrameSequencing
394  Effect4.Laws.Program.ReleaseCustody.NativeSequencing
38  Effect4.Laws.Program.ReleaseCustody.NativeDebit
67  Effect4.Laws.Program.ReleaseCustody.IterationDebit
160  Effect4.Laws.Program.ReleaseCustody.NativeAccounting
555  Effect4.Laws.Program.ReleaseCustody.NativeActionDebit
242  Effect4.Laws.Program.ReleaseCustody.NativePrimitiveDebit
29  Effect4.Laws.Program.ReleaseCustody.ReplySequencing
148  Effect4.Laws.Program.ReleaseCustody.NativeParkDebit
188  Effect4.Laws.Program.ReleaseCustody.NativeScopeDebit
86  Effect4.Laws.Program.ReleaseCustody.NativeIterationDebit
76  Effect4.Laws.Program.ReleaseCustody.NativeMachineShape
281  Effect4.Laws.Program.ReleaseCustody.CommandSequencing
148  Effect4.Laws.Program.ReleaseCustody.LoopCommand
268  Effect4.Laws.Program.ReleaseCustody.AdministrativeKept
225  Effect4.Laws.Program.ReleaseCustody.AdministrativeQueue
147  Effect4.Laws.Program.ReleaseCustody.CommandClosure
97  Effect4.Laws.Program.ReleaseCustody.OuterFrames
281  Effect4.Laws.Program.ReleaseCustody.HistoryLift
65  Effect4.Laws.Program.ReleaseCustody.Execution
123  Effect4.Laws.Program.ApplicationService
83  Effect4.Laws.Api.AuthorBuild
28  Effect4.Laws.Api.Fuel
72  Effect4.Laws.Library.Queue.Reading
157  Effect4.Laws.Library.Queue.Conservation
155  Effect4.Laws.Library.Queue.Execution
56  Effect4.Laws.Program.ValidatedBlocks
54  Effect4.Laws.Library.Stream.Model

Law modules that only claims beside a headline need: 17 modules, 5291 lines
173  Effect4.Laws.Machine.ContextualMessages  [answer-flow-history]
68  Effect4.Laws.Machine.ForkLedger  [fork-ledger-static-sites]
837  Effect4.Laws.Machine.AnswerFlowRun  [answer-flow-history]
247  Effect4.Laws.Program.PlaceFunding.Flow  [answer-flow-history]
307  Effect4.Laws.Program.TyDeclsInhabited  [recursive-types-inhabited]
141  Effect4.Laws.Program.FinalizerRun  [finalizer-starts-bounded]
796  Effect4.Laws.Api.Supervision  [fork-ledger-static-sites]
193  Effect4.Laws.Machine.Descent  [random-descent]
782  Effect4.Laws.Store.JsonText  [json-text-round-trip]
366  Effect4.Laws.Tool.Wire  [tool-method-descriptor, tool-serve-answers]
61  Effect4.Laws.Program.Guard.MemoIds  [memo-ids-distinct]
336  Effect4.Laws.Program.Handler  [handler-fold-root, layer-provide-assoc-conditional, layer-provide-tensor-interchange, handler-fit-protocol, handler-fit-imposed, imposed-wrap-tensor]
52  Effect4.Laws.Program.HeapSites  [performed-rows]
57  Effect4.Laws.Run.CallMap  [performed-rows]
538  Effect4.Laws.Run.Tree  [run-tree-meaning, run-tree-extends]
150  Effect4.Laws.Library.Channel.Protocol  [channel-batch-transform, channel-completion-transform]
187  Effect4.Laws.Program.ProfileSupport  [profile-support-located]

Law modules that stay only because of an import by a battery, tool or example: 14 modules, 2961 lines
58  Effect4.Laws.Machine.ContextValue
40  Effect4.Laws.Program.ReleaseCustody.RuntimeShape
64  Effect4.Laws.Program.ReleaseCustody.Outside
225  Effect4.Laws.Program.ReleaseCustody.CommandRaceDebit
188  Effect4.Laws.Program.ReleaseCustody.ObserverDebit
60  Effect4.Laws.Program.ReleaseCustody.CommandFunding
85  Effect4.Laws.Machine.RaceFirst
31  Effect4.Laws.Program.Guard.Handshake
80  Effect4.Laws.Api.RunnerBytes
25  Effect4.Laws.Program.HostBoundary
212  Effect4.Laws.Api.Preview
125  Effect4.Laws.Program.TypedRun
1058  Effect4.Laws.Program.FillSet  [pending-fill-construction, pending-fill-publication]
710  Effect4.Laws.Program.SourceDocument  [source-document-replay, source-document-atomic, source-document-local-keep, source-document-single-transport, source-document-revert]
```

How to read them:

- The roots are the headlines, the top nodes of the requirements, the planned goals, and what the
  batteries, tools, examples and frozen contracts name.
- An import by one of those files also keeps a module, when the file names nothing of it. So does
  a command or a tactic, in the module or in a module that imports it.
- The third list is the modules that such an import alone keeps. An import can be there for a bank,
  for a command or for nothing. The command does not tell which, so each import needs a reading.
- The first group can go together. Four modules outside it import one in it: `Library/Queue/Steps`,
  `Library/Semaphore/Steps`, `Program/Handler` and `ReleaseCustody/RuntimeShape`. Each compiles with that
  import replaced by the imports behind it. I did not build the graph or the batteries without the
  group.
- `Program/Typed/Frames.lean` runs a command under a guard. Nothing uses what it declares, but the
  guard is a check of the command.
- The lists are of modules. A module that stays can hold theorems that nothing uses.

**The sentences, after the audit.** The first review compared every sentence with the printed statement
of its theorem, and it corrected sixteen sentences. It read no definition behind the statement.
A second audit read all 53 headlines through the definitions, and a second reader checked each
finding. It found 27 sentences that said more than their theorems. The first review missed them for
four reasons:

- A premise sits inside a definition. `hostDriven` excludes a clock step and an interruption, and
  `FirstProfile` excludes three kinds of request.
- A default argument fixes a value. `Api.replay` takes the compile budget equal to the command budget
  when a caller names none.
- A word stands for less than a reader takes. A machine's queue holds dispatchers with a scheduled
  callback, and the sentence said ready fibers.
- A statement unfolds its own definition, or it is about terms that no program uses.

What changed, in this order of preference:

| What was done | Claims |
| --- | --- |
| The theorem is stronger, so a short sentence is true | `handles-minted`, `sketch-weakening`, `module-check`, `rows-loop-driver`, `m7-admitted`, `closed-row-no-missing-service`, and `rows-loop-frontier-host` beside the 27 |
| A stronger theorem of the tree is the headline, and the claim stands beside it | `cas-result-once` and `cas-interrupted-roots` under `cas-store-sound`, `typed-replacement` under `module-replacement` |
| The claim stands beside a headline, with the reason | `frontier-names-work`, `modeled-codec`, `built-admission-exact`, `profile-plus-exact`, `call-chain-equivalence`, `latch-steps-agree`, `pubsub-single-steps-agree` |
| The sentence names each premise that limits it | the other eleven, and `outstanding-request-persists` and `funded-run-replay` beside the 27 |

The laws of a host's run now have one fragment, `BlockRows`. So one term names it in four sentences.
The registry holds nine such terms (`terms`). Each has one definition and the Lean definitions that
it stands for, and the report prints them above the headlines. The report refuses a term that no
headline uses, and a term whose Lean name is no constant. No check compares a sentence or a term with
its theorem, so a new headline needs a reader who opens the definitions.

Two more readers then compared the terms with the bodies of their definitions. Five of the nine terms
were wrong or left out a condition, and each now follows its body:

- A stored value is well formed only when no whole number is stored as a floating-point number.
- A basic program can make a scope and read the clock.
- The budget of a meaning also limits the depth of the calls. A meaning can start from any stores.
- A control tree is not finite, and it holds the test of a loop as text (`loop_text_apart`).
- An accepted program has an answer type and an error type that each have a value or are `never`.

The two readers also led to two stronger theorems. `m7_admitted` gives one family of worlds over the
whole run in place of two worlds at two points. `moduleHasTy_replace` takes a new part that is typed
under an extension of the signature.

| Theorem | Concept and requirement | Claim | Reach | What it does not establish |
| --- | --- | --- | --- | --- |
| `m7_admitted` (stronger) | `translation-simulation`, R9 | `m7-admitted` | an admitted closed program at the empty row table, with no host answer, at each pair of budgets; one family of worlds over the whole run, each extending the ones before it | that a type in the world is the one that the checker gave |
| `m7_no_missingService` (stronger) | `context-requirements`, R9 | `closed-row-no-missing-service` | as above, at each pair of budgets | that a run completes |
| `handles_minted` (stronger) | `store-typing` | `handles-minted` | each row table and pair of budgets | typing; the identifiers that the module excludes |
| `h9_frontier_blocks`, `runWith_denotes_blocks` | `host-session-protocol` and R12; `translation-simulation` and R6 | `rows-loop-frontier-host`, `rows-loop-driver` | `BlockRows`, a funded run at rest that a host drives | a clock step, an interruption, progress |
| `sketch_weakening` (stronger) | `initial-algebras-folds`, R14 | `sketch-weakening` | a whole program, blocks and layer references included | an omission or a filling |
| `wholeProgram_typed_iff` | `initial-algebras-folds`, R1 | `module-check` | each signature and program | a run |
| `moduleHasTy_replace` | `initial-algebras-folds`, R14 | `module-replacement` | a typed whole program with no layer reference; the new part can be typed under an extension of the signature | a program with a layer reference; behaviour |
| `Cas.sound` (no change) | `exact-codecs`, R13 | `cas-store-sound` | each store that the event interpreter reaches | a host's disk; the truth of a result |

**The claims about the bare evaluator.** The scheduler loop takes its evaluator as a parameter. A
program runs on `evaluatorFor`, which adds the host calls and the entry and exit of a scope. Three
claims were proved for `frameEvaluator` alone, the bare primitive evaluator. Two of them are
headlines, and the first form of this step put them in plain words about runs. The definitions
`FlushReady`, `FiredWithin` and `FairTape` hid the evaluator, so the review did not see it.

The three laws hold for a real run. They are generalized in place, and each takes at most one premise
on the evaluator (`src/Effect4/Laws/Machine/Approximation.lean`, `Scheduling.lean` beside it).
`FiberEvaluator.KeepsTrace` says that one evaluation extends the trace. `FiberEvaluator.KeepsQueue`
says that one evaluation keeps the queue as a prefix. Both are proved at each program and row table
(`src/Effect4/Laws/Program/EvaluatorKeeps.lean`).

| Theorem | Concept and requirement | Claim | Reach | What it does not establish |
| --- | --- | --- | --- | --- |
| `Api.replay_mono_fuel` | `reactive-scheduling`, R12 | `replay-fuel-refines` | each program, row table and tape, at one compile budget | a law on the compile budget; progress |
| `Api.flush_fair` | `reactive-scheduling`, R12 | `flush-fair` | each machine that decisions reach from the loaded program, where `FlushRuns` holds, with a command budget of at least the queue's length | that no turn starts at a halted machine; a budget that suffices |
| `Api.fairTape_unarmed` | `reactive-scheduling`, R12 | `fair-tape-drains-armed` | one finite tape | liveness on infinite tapes |

A flush decision makes at most as many rounds as its command budget. A real program with seven armed
owners refuted the first sentence of `flush-fair`, which left that out (`E4-LIVE-CE-003`).

A reached queue holds no fiber twice, and each queued fiber exists. `Guard.readyOk_reachable` proves
both (`src/Effect4/Laws/Program/Guard/ReadyQueue.lean`). So `Api.flush_fair` asks for a reached machine
in place of these two premises.

The registry now names its stand-ins (`standIns`). The report reads each claim's statement through
its definitions. It refuses one that speaks of `frameEvaluator` when the title does not say so.

`run-conforms-postcondition` and `run-agrees-model` now point at the forms on `BlockRows`. The forms
on `StraightRows` are corollaries, and nothing uses them. `ValidatedBlocks.lean` is merged into
`Validated.lean`, so the list above has one module less.

What stays open in step 3:

- the ruling on the lists, then the deletions;
- the six claims with no theorem have no checked place;
- the lists are of modules, so a module that stays can hold unused theorems.
