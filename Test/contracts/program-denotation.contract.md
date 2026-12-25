# Program denotation contract packet

Status: FROZEN / GREEN, breaker-authored 2026-09-05, landed the same day. The three lane
modules landed with their batteries and reports; the stated theorem `run_eq_meaning` is
proved (two further modules, below) on the plain fragment — the straight-line fragment
without `onExit` — and its rows are SEEDED.

Implementation fences (five new modules; no existing module changes beyond the root import
lists):
`src/Effect4/Laws/Program/Typed.lean`,
`src/Effect4/Laws/Machine/StoresLaws.lean`,
`src/Effect4/Laws/Program/Denote.lean`,
`src/Effect4/Laws/Program/Agreement.lean` (the frame machine's local run reaches the meaning),
`src/Effect4/Laws/Program/Agreement/Machine.lean` (the command loop is the local run;
`run_eq_meaning`, in `src/Effect4/Laws/Program/Agreement/Segment.lean` since 2026-10-09),
`src/Effect4/Laws/Program/Progress.lean` (the first join: `Denote.StoreFits`, `progress`)

Lean batteries:
`Test/Program/TypedContract.lean`,
`Test/Machine/Runtime/StoresLawsContract.lean`,
`Test/Program/DenoteContract.lean`,
`Test/Program/AgreementContract.lean`,
`Test/Program/ProgressContract.lean`

Counterexamples: `E4-TYPED-CE-001`, `E4-TYPED-CE-002`, `E4-STORES-CE-001` through
`E4-STORES-CE-003`, `E4-DEN-CE-001` through `E4-DEN-CE-005`, `E4-PROGRESS-CE-001`,
`E4-PROGRESS-CE-002` in `Test/Counterexamples/REGISTER.md`; witnesses are guards in the five
batteries.

Plan: `git:98a29895b800556365a2edc9924f3ed12787b820:docs/research/2026-09-05-slice-1-compile-ground.md` (untracked working note); the
proof graph is its §6 and is cut into `git:98a29895b800556365a2edc9924f3ed12787b820:docs/research/DENOTE-DAG.md` at landing.

Pinned source: `effect@4.0.0-rc.112` under `vendor/effect-4.0.0-rc.112/src/`, read through
the compile's own citations (`src/Effect4/Program/Compile.lean`) and the stores'
(`src/Effect4/Machine/Stores.lean`).

## Claim boundary

This packet freezes three bounded facts and states one theorem it does not prove.

1. A value typing `Val.hasTy` for the native cut, and that a well-typed term of
   `src/Effect4/Program/Typing.lean` evaluates (`src/Effect4/Program/Native.lean`,
   `evalTerm`) to a value of its type, and that a well-typed request of a `sync` row decodes
   to a store operation (`NativeOp.syncOpOf`).
2. A growth order on `Effect4.Machine.Stores`, a validity predicate on values and operations,
   and that a valid operation always steps (`syncOpStep`), grows the store, keeps the heap
   well-formed, and answers a valid value.
3. A denotation of the straight-line fragment of `Eff` (`Denote.Straight`) into
   `Effects.Program` over the store signature, one handler into `StateT Stores Id`, and the
   compositional equations of the resulting `meaning`, derived from the algebra's
   `interpret_bind` and `interpret_perform`.

The theorem it states, proved in `src/Effect4/Laws/Program/Agreement/Machine.lean`, is

```lean
theorem run_eq_meaning (e : NativeEff) (fuel : Nat) (hs : Straight e = true)
    (hd : depth e ≤ fuel) (hfuel : 2 * steps e + 6 ≤ fuel) :
    (Api.run e fuel).outcome = Api.Outcome.finished ∧
      (Api.run e fuel).exit = some (meaning e [] Stores.empty).1 ∧
      (Api.run e fuel).stores = (meaning e [] Stores.empty).2
```

whose executable oracle, one program at a time, is the guard set of
`Test/Program/DenoteContract.lean`. The first landing stated it on `Plain`, a copy of `Straight`
without `onExit` (`E4-DEN-CE-004`); the repair the same evening put `onExit` in, and the
copy was deleted on 2026-09-16 (B5): the theorem and the agreement read `Straight` itself. `depth` and `steps` are the two
computable structural measures of
`src/Effect4/Laws/Program/Agreement.lean` — the fuel the compile's children cost, and a bound on
the local steps a plain program takes. The op budget is not a hypothesis: the first landing
carried `steps e + 2 ≤ defaultBudget` to keep the yield off the proved path, and the repair
the same night took it out — past the budget the root parks on a yield, `flush` fires its
dispatcher round after round, and the run still ends in the meaning (`E4-DEN-CE-005`). It
is a Lean theorem about the Lean machine and the Lean algebra; it says nothing about
rc.112, and it is not an equivalence, a bisimulation, or a trace agreement
(`E4-DEN-CE-003`).

Not modelled here: generators, `whileLoop`, `choose`, the masks, `yieldNow`, `callback`,
`awaitFiber`, `withFiber`, `scoped`, `acquireRelease`, async rows, program rows, a second
fiber, the trace, the cause component of a reified failed exit (`TYPED-FB-CAUSE`), the
payload handles of a completed Deferred, and the types `.int`,
`.except`, `.causeOf`, `.never` and unknown handle targets, which no value of this cut
inhabits at the empty external allocation table (`TYPED-FB-INT`). `.string` and `.option` are inhabited since the DB-15 amendment
below.

## ENSURES

D5 evaluator amendment (2026-09-06): `Api.run` and replay select the frame
evaluator that refreshes source construction against completed fibers. The
straight local interpretation uses `interpAt root []`; straight programs
have no fork or external completion, and start with the empty view. The
Agreement connects that local interpretation to the selected evaluator while
retaining the displayed public theorem and `2 * steps e + 6` bound. Its focused
battery passes 87 guards, including the 2100-bind case that yields twice;
69 dependency receipts and the full D5 gate pass. This amendment changes no
public premise or admitted fragment.

DB-15 amendment (2026-09-08, the host rows slice, decision 3): strings are machine
values on the native route. `Lit.toVal (.str s)` answers `some (.str s)`; `Val.hasTy`
inhabits `.string` with the carrier's `str` frame and `.option t` with `none` and a
`some` of a `t` (`Val.hasTy_string_inv`, `Val.hasTy_option_inv`); `Term.noStr` and
`Terms.noStr` are deleted; `Lit.toVal_isSome`, `evalTerm_isSome` and `evalTerms_isSome`
lose their `str` premise. `E4-TYPED-CE-001` is retired with its ID kept. No other public
premise moves; the frozen statements below read with this amendment applied.

Error-alphabet amendment (2026-09-09, the owner's ruling before host-rows step 5; DB-15):
`Machine.Err` gains one appended constructor `tagged (tag message : String)`, image
`ctor 2 [str tag, str message]`; the two older constructors keep their images and every
golden its bytes. `errOf` reads exactly the two-string list `Val.list [.str t, .str m]` into
it and every other non-numeric value stays `boom`; `errAdmits` admits a tagged failure where
the row's error type admits the pair. `meaning (.fail e)` and `meaning (.yieldError e)` below
are unchanged: they name `errOf` symbolically. `TYPED-FB-CAUSE` (the error column of a
reified exit is not checked) and the `.causeOf` refusal are unchanged; `orDie` on a tagged
error dies as `badName` (`ORDIE-FB-TAGGED`, `E4-HOST-CE-003`).

S2 cutover amendment (2026-09-09, DI-62 and DI-31; supersedes those historical error
refusals): append `Err.text` at tag 3 and `Defect.error` at tag 5, retaining all older
encodings. `supportedErrTy` admits `never`, `nat`, `string`, `prod string string`, and
unions of supported columns. All three failure introductions (`fail`, `yieldError`,
each `CauseTerm.fail`) require that predicate. The admitted value's `errOf` conversion
must have the exact inverse `valOfErr`, for every allocation table; unsupported raw
execution remains defined and can still collapse to `boom`.

Cause-term amendment (2026-09-13, DI-74; found by the generated corpus, `g242` and
`g382`): `CauseTerm.die` requires the same `supportedErrTy` predicate as the three failure
introductions, and `causeOf` evaluates it to `Cause.die (Defect.ofError (errOf v))` — the one
conversion `orDieCause` applies (`Machine.Defect.ofError`): a natural stays a `user` defect, a
string is the text defect rc.112 raises for `Cause.die("hi")`. `CauseTerm.interrupt (some who)`
evaluates the natural `who` types at into the interruptor (`Cause.interrupt(fiberId?: number)`);
the former `Val.fiber` arm, which no typed term reached, is gone. `badName` and a `none` from
`causeOf` are therefore the answers to an ill-typed cause term only: under `Fits`, an admitted
cause term evaluates (`causeOf_isSome_of_causeTy`), its `fail` reasons inhabit the declared
error type (`causeOf_admits`) and a `die` never converts to `badName` (`causeOf_die_typed`), all
in `src/Effect4/Laws/Program/Admit.lean`. `meaning (.failCause c)` is unchanged: it names
`causeOf` symbolically.

`Val.hasTy` now checks every failure reason inside `.causeOf e` and failed `.exitOf a e`
through the shared parameterized cause fold. Defects and interruptions remain outside
`E`. The public two-argument `hasTyCause` wrapper stays fixed; its bridge to the new
membership arm and allocation monotonicity are required obligations. Fiber membership
still checks shape only. `orDieCause` retains natural-to-`user` and raw-`boom`-to-`badName`
behavior; text and two-string errors become `Defect.error` carrying the exact original
error. The SQL truth comparison must reject a changed represented defect payload, not
only compare its reason kind. Historical Boolean `pYieldError` bytes remain in the wire
corpus with an explicit refusal verdict; the typed OCaml API requires the corresponding
closed error witness. Fresh command and axiom receipts own verification status.

Ratified host-rows step 4 amendment (2026-09-09, slice §2.2): `Val.hasTy` gains a
trailing allocation table, defaulting to `[]`. A byte-7 handle must name an allocated
entry with exactly the declared target spelling. The full three-argument signature
and the existing two-argument call are both checked in `Test/Program/TypedContract.lean`.
The `Fits`, term-typing, totality and sync-decoding statements below retain the empty
table and all their existing premises. The new external-answer laws check the returned
value against the allocation table produced by that answer; they do not generalize the
old closed-term statements to arbitrary external environments.

The three lanes owe exactly these public facts. Every theorem is at `propext`/`Quot.sound`.

Lane 1, `Effect4.Program`:

1. `Val.hasTy : Val → Ty → List String → Bool`, with a default empty allocation table,
   the native types of the plan §2.1 and the external handle arm of the amendment above;
   `.union` is the disjunction of its members.
2. `Fits env tys` is `List.Forall₂` of `hasTy`; `Fits.get?`, `Fits.length`, `Fits.append`.
3. (Retired by the DB-15 amendment: `Term.noStr` and `Terms.noStr` are gone; every literal
   evaluates.)
4. `Lit.toVal_hasTy`; `Lit.toVal_isSome` for every literal.
5. `nativeAtom_typed`: a typed atom application answers a value of the answer type.
6. `evalTerm_hasTy`, `evalTerms_hasTy`: under `Fits`, a term that types and evaluates
   evaluates to a value of its type.
7. `evalTerm_isSome`, `evalTerms_isSome`: under `Fits`, a term that types evaluates.
8. `syncOpOf_isSome`: a request value of a `sync` row's request type, at every instance of the
   row's template and at every environment, decodes. The `Ref` and `Deferred` rows are templates since the state plan's
   T3a (`(NativeOp.row op).request.instantiate σ`); the decoder reads any value, so the
   instance never decides the decoding.
   Since the state plan's T3b the eight read-modify-write rows carry a binder term
   (`NativeOp.binder?`, `src/Effect4/Program/Native.lean`). The decoded store operation holds that
   term and the node's environment, so the term reads its outer binders and the cell's current value.
9. `syncOpOf_async_none`.

Lane 2, `Effect4.Machine`:

10. `Stores.le`, reflexive and transitive.
11. `refStep_length`; `syncOpStep_le`.
12. `Val.validIn`, `SyncOp.validIn`, `Stores.WF`; `Stores.empty` is `WF`.
13. `Val.validIn_mono`, `SyncOp.validIn_mono`.
14. `syncOpStep_isSome_of_valid`. The store runs binder terms (decisions row 43), so it has the
    heap table's premise: each heap row's kernel answers on its cell's value.
15. `syncOpStep_wf`.
16. `syncOpStep_answer_valid`.
17. `syncOpStep_read_unchanged` for `refGet`, `deferredIsDone`, `deferredPoll`,
    `scopeIsClosed`.

Lane 3, `Effect4.Program.Denote`:

18. `StoreSig := ⟨SyncOp, fun _ => Val⟩`.
19. `Straight`, closed under subprograms (`Straight.bind` and the six other closure lemmas); `Straight.suspendDecided_iff`, where the fragment meets
    the compile's decided heads (B6).
20. `denote`, one arm per fragment constructor, each docstring naming the `compileEff` arm
    and hook it mirrors; `sync` answers `getD Val.unit`, `succeed` answers `badShapeExit`
    (`E4-DEN-CE-001`).
21. `storeHandler` with the machine's `none` fallback to `Val.unit` (`E4-DEN-CE-002`).
22. `meaning e env s := (interpret storeHandler (denote e env)).run s`.
23. The `meaning_*` equations of the plan §4.2, one per fragment constructor, derived from
    `Effects.interpret_bind`, `interpret_perform`, `interpret_pure`.
24. The oracle guards: for every program of `Test/Program/CompileContract.lean` with
    `Straight = true`, `meaning` agrees with `Api.run` on exit and stores.

The agreement, `Effect4.Program.Agreement` (two modules, landed with the lanes):

25. `depth`, `steps` over `Straight` (`Program/Fragment.lean`; closed under subprograms in
    `Laws/Program/Denote.lean`); `1 ≤ depth e`.
26. `localStep`, `localRun`: the frame machine's `step` over the stores, with a store `sync`
    answered through `syncOpStep` and the machine's `Val.unit` fallback; `localRun_mono`.
27. `localRun_compile`: a plain program compiled at an address of a root, run from any
    outer stack `K`, reaches within `steps e` local steps the fiber holding its meaning's
    exit over its meaning's stores; `localRun_root` at the root, on the empty stack, from
    the empty stores, inside `steps e + 1` steps. `steps` is an upper bound: since the
    2026-09-06 correction (`E4-CHECK-CE-001`) the compile of `exit b` folds when the body
    compiles to an immediate exit, as `Effect.exit` returns `exitSucceed(self)` for an
    `Exit` (`internal/effect.ts:3621-3622`), and that program takes no local step at all.
    `compileEff_exit` is that clause; `compileEff_exit_fold` and `compileEff_exit_frame`
    are its two cases; `meaning_of_asExit` says a plain body whose compiled head is an
    exit has that exit as its meaning at unchanged stores, which is what the fold case of
    `localRun_compile` reaches. The same correction (`E4-CHECK-CE-002`, `-003`) compiles
    `gen` and `whileLoop` to a `Suspend` at their point, answered by `suspendBodyAt`;
    neither is straight; both are `Eff.suspendDecided`, and
    `suspendBodyAt_of_at` is the law of that Boolean's complement (B6). The authorized `E4-CHECK-CE-008`
    correction makes a source `suspend` name its own point. Its thunk returns
    `resolve root (p.child 0)` by `suspendBodyAt_suspend`, retaining any suspension
    in the child. `suspendBodyAt_of_at` excludes source `suspend` too; the
    `localRun_compile` suspend case uses the own-point clause and no longer
    needs a special branch-body case. The final straight agreement statement
    and its budget bound are unchanged.
28. `PlainCode`/`PlainFrame` and `Quiet`: the compile of a plain program is plain code, every
    subterm of a plain root is plain, the hooks of `interpOf` answer plain code, the local
    step keeps the fiber plain, and every `syncOpStep` keeps the stores quiet (no resume
    owed, no waiter), so `Cmd.drainDue` is the identity.
29. Historical first-landing `finalizerOr_plain` excluded OnExit from plain
    stacks. After its admission, `evaluatePrim_contextStep` (`evaluatePrim_localStep` until
    2026-12-23) relates the actual
    program-finalizer path as well as the pure frame step.
30. `drive_seg` (`src/Effect4/Laws/Program/Agreement/Segment.lean`; `drive_localRun` until
    2026-10-09) relates the command loop over the one fiber `Api.load` makes to the local run
    with calls. It takes at most two commands per local step, from any op count and any resume
    token. It owes the exit path, a host call, or a yield with the rest of the run still to do.
    The yield comes when the count reaches `defaultBudget` first. `SegOwes` records the
    bounds. A finished local run is the local run with calls at every reply tape
    (`localRunC_of_localRun`). After the D7 resume step, each further round removes at least
    `defaultBudget - 2` local steps.
31. `run_eq_meaning`, above — since the same evening on `Straight` itself (`Plain`, the
    copy, gained `onExit` that evening and was deleted 2026-09-16, B5); the local step's exit arm `exitFrom` mirrors the
    machine's `finalizerOr`, the fiber carries its interruptible flag, and `maskStack` is the
    restoring frame the mask leaves (`E4-DEN-CE-004` repaired). And since the same night
    with no budget hypothesis (`E4-DEN-CE-005` repaired): `drive_loop_yield` — at the loop
    with the count at the budget the loop enters the injected constant OnSuccess,
    then Yield parks behind a fresh token (`Myield`). Its dispatcher carries
    success unit, and the ordinary stack holds the saved primitive.
    `fire_Myield_answer` fires that dispatcher and enters at count zero;
    `fire_Myield` delivers the success through the saved frame and returns to
    the program at count one;
    `flushAll_Myield` — the rounds of `flush` reach the exited machine, by induction on the
    rounds, each round that yields again having spent at least `defaultBudget - 2` steps of
    the run; `replay_Mexit` — the tape `[evaluate, flush]` ends in the exited machine of the
    meaning on either road. The internal flush bound pays one extra command
    (`2 * n + 6`); the public `2 * steps e + 6` bound remains unchanged.

The first join, `Effect4.Program.Progress` (landed the same evening):

D4 OnExit amendment (2026-09-06, checked): the local exit step uses
`finalizerCode`, with an ordinary success frame around cleanup, and an inner
failure frame only when the body failed. The structural `steps` measure now
adds 5 for OnExit (formerly 4) to cover that source checkpoint. The public
formula `2 * steps e + 6` remains, with a correspondingly larger numerical
premise for those programs. The old arbitrary combined-frame algebra law
`step_ofExit_finalizer` stays valid; it no longer describes the generated
cleanup wrapper. The local/command proof port and repaired-tree gate pass:
282 jobs, 276 modules / 39,572 declarations at the unchanged ceiling/boundary.
This closes the wrapper correction, not the remaining scoped or P3 obligations.

Items 32–35 were restated at a world on 2026-10-04 (decisions row 209, the state plan's T1). The
numeric heap predicate `Stores.HeapNat` and its lemmas are deleted.

32. `Denote.StoreFits w`: the store half at a world. It holds the cell columns
    (`Typed.CellsTyped`) and `Stores.WF`. The cell columns say that the world declares exactly
    the allocated cells and Deferred cells, and that every stored value fits its cell's declared
    type. The typed state's `StoreTyped` shares them. `StoreFits.initial`: the store fits at
    `Typed.initialWorld`.
33. `NativeOp.syncOpOf_cellImplements`: every store operation a request decodes to fulfils its
    row on the cell columns (`Typed.CellImplements`). The heap kernels are one theorem
    (`Typed.kernel_step`) over one table (`Typed.kernel_typed`). `Stores.WF` alone is not enough
    (`E4-PROGRESS-CE-001`).
    A read-modify-write row's pre is that its term maps the cell's type into the row's result
    (`Typed.TermMaps`). `Typed.syncRow_typed` takes that pre from the checker's typing of the term
    (`Typed.termMaps_of_typed`, the claim `term-typed-maps`), at the node's typed environment.
34. `StoreFits.step`: a store step keeps `Stores.WF` when the cell columns are typed at the new
    world. A value that fits is valid in a store whose cell columns are typed
    (`Typed.CellsTyped.fits_validIn`).
35. `progress`: take a `sync` row's `perform` node in an environment typed at a world whose store
    fits. The node denotes one store operation, which steps without a frontier. Its answer has the
    node's type at a later world whose store fits again.
    The statement names no row and no term, so the term rows of T3b change its proof only.
    At a `Ref.modify` the node's answer type is `B`, which the checker binds from the term.

The error-image and allocation lane, `Effect4.Program.ErrorImage` and the laws above `Typed`
(landed 2026-09-09 in `23e5717` as S2's preparation; the instantiation of the folds into
`Val.hasTy`'s `.causeOf` and `.exitOf` arms is S2's cutover and is **not** claimed here):

36. Allocation extension: `Extends`, `extends_append`; `hasTy_mono` — a value typed against an
    allocation table stays typed against any extension of it — and `hasTy_append`, both by
    induction on `Ty`, at `[propext, Quot.sound]`.
37. Environments at an allocation state: `FitsWith`, `FitsIn allocated`, and
    `Fits_iff_FitsIn_nil` — agreement with `Fits` at `[]`, so no statement above moves and
    `Fits` itself is byte-unchanged — with `FitsWith.append`, `FitsIn.append`, `FitsIn.mono`;
    and `fits_childWith` for a compiled `Point`, which lives in
    `src/Effect4/Laws/Program/Admit.lean` because `Point` is declared above `Effect4.Program.Typed`
    and the value-typing laws must not depend on the compiler.
38. The error image: `valOfErr`, and the folds `reasonAdmits` and `causeAdmits` parameterised by
    a payload-membership function (`src/Effect4/Program/ErrorImage.lean`, below `Native`), with
    `reasonAdmits_congr` and `causeAdmits_congr` (no axioms at all) so that two spellings of the
    membership argument are interchangeable in later proofs. The round trips are
    `errOf_valOfErr` and `valOfErr_errOf`, and `errAdmits_eq_reasonAdmits` says the existing
    `errAdmits` **is** that fold at `Val.hasTy`, read the other way; `reasonAdmits_hasTy`,
    `causeAdmits_hasTy`, `hasTyCause`, `hasTyCause_exitErr_fold` and `hasTyCause_exitErr` stand
    beside them.
39. The failure branch of an external answer: `external_error_typed` (`[propext]`) and
    `external_oracle_error_typed`, beside the three success-only admission laws. The failure
    branch of `admitAnswer` is a short proof from `admitted_row` with no induction — the earlier
    description of it as a definitional unfolding is corrected.

The battery for 36–39 is `Test/Program/TypedContract.lean:130-201` (the `@`-ascriptions at their
exact propositions) with its `#print axioms` twin; every declaration is within
`[propext, Quot.sound]` and none reaches `Classical.choice`.

## Algebra and dependency spine

```text
meaning (bind a b) env s     = let (ex, s') := meaning a env s
                               match ex with success v => meaning b (env ++ [v]) s'
                                           | failure c => (failure c, s')
meaning (perform op r) env s = match syncOpStep o s with some (s', v) => (success v, s')
                                                     | none => (success unit, s)
                               where some o = (evalTerm env r).bind (syncOpOf op env)
                               a read-modify-write `o` holds the row's term `f` and `env`;
                               its step evaluates `f` at env ++ [current], once
meaning (suspend b) env s    = meaning b env s
meaning (exit b) env s       = let (ex, s') := meaning b env s; (success (reifyExitVal ex), s')
meaning (catchCause b h)     = on failure c, meaning h (env ++ [exitErr c])
meaning (matchCause b v c)   = both arms, the value or the reified cause appended
meaning (onExit b f)         = the finalizer at env ++ [reifyExitVal ex], then
                               restoreAfterFinalizer ex (finVoid fex)
```

Dependencies: `Effects.Algebra.Laws` (`interpret_bind`, `interpret_perform`), the compile's
helpers `errOf`, `causeOf`, `reifyExitVal`, `NativeOp.syncOpOf`, `evalTerm`, and
`Exit.restoreAfterFinalizer`. Nothing here imports `Effect4.Machine.Fibers`; the machine
appears only in the batteries.

## Counterexample rows

| ID | Status | Attacked statement | Witness | Forced repair |
| --- | --- | --- | --- | --- |
| `E4-TYPED-CE-001` | RETIRED | A term that types always evaluates | retired 2026-09-08 (DB-15): `.lit (.str "x")` evaluates to `Val.str "x"`; the statement is now the theorem `evalTerm_isSome` with no `noStr` premise | none; the ID is kept and never reused |
| `E4-TYPED-CE-002` | SEEDED | `Val.nat` inhabits `.int` because both print as `number` | `Val.hasTy (.nat 1) .int = false`; `Ty.render .nat = Ty.render .int` | `.int` is a refusal of the value typing (`TYPED-FB-INT`); the printer's identification is not the typing's |
| `E4-STORES-CE-001` | SEEDED | `syncOpStep` is total | `syncOpStep (.refGet ⟨0⟩) Stores.empty = none` | `syncOpStep_isSome_of_valid` carries `SyncOp.validIn` |
| `E4-STORES-CE-002` | SEEDED | A valid request's answer is valid without a heap invariant | heap `[Val.cell ⟨9⟩]`: `refGet ⟨0⟩` answers `cell ⟨9⟩`, invalid | `syncOpStep_answer_valid` carries `Stores.WF` |
| `E4-DEN-CE-001` | SEEDED | An ill-formed `sync` term is a defect, as an ill-formed `succeed` is | `.sync (.var 3)` at `[]`: the machine answers `success unit` (`syncValueAt`'s `getD`), `.succeed (.var 3)` answers `die badName` | `denote (.sync t)` uses `getD Val.unit`; `denote (.succeed v)` uses `badShapeExit` |
| `E4-DEN-CE-002` | SEEDED | The store handler may fail on a key the store never minted | `storeHandler.handle (.refGet ⟨5⟩) Stores.empty = (Val.unit, Stores.empty)`, as `stores.syncState` falls back to `syncValue` | the handler's `none` arm is the machine's fallback, never a defect |
| `E4-DEN-CE-003` | SEEDED | The denotation and the machine agree on the trace | the trace of `Api.run pBindSync 400` holds `frame` events; `denote` performs only store operations | `run_eq_meaning` is stated on exit and stores; trace agreement is a later row under a mask |
| `E4-STORES-CE-003` | SEEDED | `Stores.WF` validates the payload handles of a completed Deferred | `deferredCompleteWith ⟨0⟩ (Completion.ofRefGet ⟨9⟩)` on a fresh cell is valid, steps, and leaves a `WF` store whose stored completion reads a cell the heap never minted | `WF` is not widened; the missing-reference boundary remains |
| `E4-STORES-CE-004` | SEEDED | The memo world's refcount law holds by store steps alone | it needs the build-after-miss protocol (`Stores.MemoKeysNodup`); a second `memoBuild` on a present layer leaves an unobserved entry after a release (`StoresLawsContract` §Rows) |
| `E4-DEN-CE-004` | SEEDED | `run_eq_meaning` covers the whole straight-line fragment | `Straight pOnExit = true`; the copy `Plain pOnExit` was `false` at the first landing and `true` since the repair; `Plain` deleted 2026-09-16 (B5) | the finalizer mask is modelled (`exitFrom`, `maskStack`); the theorem is stated on `Straight` |
| `E4-PROGRESS-CE-001` | SEEDED | `progress` needs no more than `Stores.WF` | the heap `[Val.bool true]` is `WF`; `refGet ⟨0⟩` answers `Val.bool true`, not a `.nat`; a world where `Val.cell ⟨0⟩` fits the request has no typed cell columns | `progress` carries `Denote.StoreFits`, the cell columns at a world |
| `E4-PROGRESS-CE-002` | SEEDED | The store half survives every valid step, so `progress` can take a valid request | `refMake (Val.bool true)` is valid on the empty store and steps; no world over the store it leaves has typed cell columns and admits the answer at the row's answer type | `progress` is stated on a typed `perform` node |
| `E4-DEN-CE-005` | SEEDED | The command loop never yields on a plain program | under `[yieldVerdict root true, evaluate, flush]` the first iteration injects a yield and the run still finishes with the meaning; `pLong` (`2100` binds, `4200` steps) yields twice under the ordinary run and still finishes with the meaning | repaired: the theorem carries no budget hypothesis; the yield, the park, the fire and the rounds of `flush` are on the proved path (ENSURES 30–31), `pLong_agrees` is the instance |

## Falsifiers

Each row is a pair of guards in the owning battery: the witness as stated and the
statement the repair makes true. A change that lets a row's attacked statement hold must
change both guards.


## S3 conditional-handler extension (2026-09-10)

`Eff.catchIf` stays outside `Denote.Straight` (DI-07).
Its compiler/reference connection is the existing `Sched.code_intro`, with the same
`run_eq_ref` decision-tape, fuel and empty-table/no-oracle scope. The extension supplies
no `run_eq_meaning` instance and no general bind law. `Test/Program/CatchIfContract.lean`
checks first-Fail selection, the whole-cause miss, replacement on hit and retained writes.

## Pure option elimination amendment (2026-09-16, DI-78)

Two named `NativeAtom` operations extend ordinary `Term.app`; no stored syntax or
wire constructor is added. `isSome` accepts exactly one `option A`, answers Boolean,
and returns false for `none` and true for `some v`. `getOrElse` accepts an
`option A` and a default of type B with `B.normalize ≤ A.normalize`, answers A,
and returns the default for `none` or the payload for `some v`. Other argument
shapes refuse. A raw value with a malformed option wrapper refuses; typed
membership excludes it. No branch refinement is implied by `isSome`.

These operations serve pure term positions, including a loop's test, step and result;
the planned effectful option binder serves program positions. The payload-bound default
rule is deliberately narrower than rc.112's `A | B` inference: an incompatible default
refuses rather than widening the result. In particular, `option never` with a numeric
default refuses. This matches the chosen `option A × A → A` core contract.

Both arguments to `getOrElse` are eager pure terms. The target helper takes an
already evaluated default and calls the pinned Option eliminator; no stored host
callback is introduced. The existing term typing/totality theorems must compile
with the extended inventory. New option membership/selected-value lemmas retain
the allocation table. Existing term handle-containment/validity proofs must
compile: selection may retain an input handle but cannot mint one. General runtime
collection iteration and an effectful option binder remain separate obligations.

Acceptance: none/some equations, nested options, subtype defaults, invalid default
and non-option refusals, allocated handle payloads, eager malformed-default refusal,
and target type/runtime controls. This amendment supplies no whole-host theorem.

## Amendment, 2026-12-25: one membership judgment

This amendment changes items 2 and 37. Every other item keeps its statement.

- **Item 2.** `Program.Fits` is no longer an inductive of its own. It is the shared list relation
  `ListRel` at `Val.hasTy`. `Fits.get?`, `Fits.length` and `Fits.append` keep their names and their
  statements (`src/Effect4/Laws/Program/Typed.lean`). Each is now a corollary of a law of `ListRel`.
- **Item 37.** `Fits` is therefore not byte-unchanged. `Fits` and `FitsIn []` are one relation by
  definition, and `Fits_iff_FitsIn_nil` keeps its statement.
- **Items 5, 6 and 7** keep their statements. Each is now a corollary of one theorem of a term or an
  atom at members: `NativeAtom.answers` and `evalTerm_answers`. The world's judgment has the same
  proof.

The reason is one proof for each law. The shape check, the declared names and the typed world read one
judgment, `MemberAt` (`src/Effect4/Laws/Program/Member.lean`).
