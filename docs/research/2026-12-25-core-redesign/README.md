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
| 3 | Headline claims, about programs, types, values and library modules, are the only roots. Each other claim names the headline that it serves. The report prints what nothing reaches. Then cuts in batches. | — | each surviving module is reached from a headline, a test, a tool, a contract, a search bank or a command |
| 4 | A test of the step relation. It passed, and the relation landed (section 8). The driver chain of `Handles` went onto `Lift` first. Two families of the release custody wait for decision 2. | — | each family that moves gets shorter |
| 5 | One membership judgment, then one theorem per atom for its result type. **Landed** (section 8). | — | the four spellings are instances of one definition (`Member`) |
| 6 | Safety reads the requirement row. **Landed** (section 8). | — | an admitted program with an empty row never records a missing service (`m7_no_missingService`) |
| 7 | The reading at one fiber, one operation at a time: masks, then scopes and releases, then layers | 1, 2 | each operation's cut becomes a reading, with its agreement with the machine |
| 8 | The language repair: raise a cause held in a value; one handler; an operation that registers a finalizer. Then `acquireRelease`, `scoped`, `forkScoped` and the layers as expansions. | 7, the first decision | each constructor goes after its equality theorem |
| 9 | Release stated per registration, on `StackLedger.funded_reachable` | 3 | the source-address claim and its goal are gone |
| 10 | `Eff` is only a program: the module block outside it, one form of call, no statement blocks, the signature as data | 8 | one planned break of the stored form |

```mermaid
flowchart LR
  s1["1 one meaning"] --> s2["2 the tools' tree"]
  s1 --> s7["7 one-fiber reading"]
  s2 --> s7
  s7 --> s8["8 language repair"]
  s8 --> s10["10 Eff is a program"]
  s4["4 step relation"]
  s3 --> s9["9 release per registration"]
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
   registration is proved in their place. The first part is open.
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
- **Row 456 (7), amended.** Two of its open goals remain: `once_placed_outside_census` and
  `rows_divergence_adequate`.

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

**One membership judgment** (`src/Effect4/Laws/Program/Member.lean`). `Member r v t` is one inductive
over the checker's own step, `Val.obligations`. A reading `r` holds three things: the table of
declared names, the allocation table, and one condition that the seven capability heads ask. Before,
four spellings said when a value is in a type, and each had its own monotonicity, order and term laws.

| Before | Now |
| --- | --- |
| `Fits w`, a recursion with a fixed point for names (`FitsAt`, `NameFits`) | `Member` at the world's reading |
| `MemberIn`, an inductive under a table | `Member` at the reading that asks nothing |
| `Val.hasTy`, the Boolean check | unchanged; under a table, `Val.hasTyIn` decides the second reading (`hasTyIn_iff`) |
| the pointwise environments `Fits`, `FitsIn`, `FitsWith` | `ListRel` at a membership |

| Theorem | Concept and requirement | Consumer | Reach | What it does not establish |
| --- | --- | --- | --- | --- |
| `Member.map` | `store-typing`, R3 | `fits_mono`, `memberIn_mono` | every change of what is read | that a world is reachable |
| `Member.congrOver` | `store-typing`, R3 | `member_sub`, `member_normalize`, `fits_instantiate_widens` | every change of a type under its head | an order between two bodies of declared names |
| `NativeAtom.answers` | `store-typing`, R4 | `evalTerm_answers`, `nativeAtom_typed` | every native atom at every lawful reading | an atom of another signature |
| `evalTerm_answers` | `store-typing`, R4 | `evalTerm_fits`, `evalTerm_progress`, `evalTerm_hasTy`, `evalTerm_isSome` | every typed term over members, at a table within the reading's | a host row; a term the checker refuses |

Every registry claim keeps its statement. A new constructor of `Ty` now owes one arm of the step and
its congruence. A new atom owes one case of `NativeAtom.owes`. Three costs are real:

- A closed membership no longer reduces by `rfl`. Its proof names the rule: `Member.leaf rfl rfl`,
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
from `driveStep_writes`. Row 132 gets a note: a person writes a case on `Ty` in two modules now,
`Laws/Program/Member.lean` and `Laws/Program/Typed/Membership.lean`.
