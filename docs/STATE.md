# State of the work

One page: what is true at HEAD, the one focus, what is parked, and what the owner must decide.
Counts, statuses and freshness come from `make status`. History is `git log` and the rows of
`docs/core/decisions.md`. The page before this one is `git:3647d4fdd:docs/STATE.md`.

## What this is

An agent-first language of algebraic effects, with its meaning in Lean. A program is data: a
canonical `Eff` tree with a digest and a typing certificate. It asks a host for every outside
effect, and its run is a journal that replays. Lean is the reference. TypeScript joins Effect's
ecosystem through the printer and the readers. OCaml runs the lowered machine natively.

An author writes a program in Lean (row 420). The tools read, check, view and explore it.

## What an author can do today

| Step | How | State |
| --- | --- | --- |
| Write | `eff do`, `eff_rows`; import `Effect4.Author` | works; seven programs in `examples/` |
| Check | `lake exe effect4 check`, a certificate or a located refusal | works |
| Save and reopen | `check --out FILE`, `open FILE` | works |
| Print TypeScript | `emit --target ts`, checked by tsgo 7 | works |
| Lower to OCaml | `emit --target ocaml` | works |
| Inspect | `inspect --what …`; `generated/examples/`, `generated/reference/` | works |
| **Run** | no public entry | **missing** |

The `run` command left the compiler on 2026-10-22, because its API was not decided (row 449 (2)).
The external to-do (`../effect4-todo`) still calls it, so the to-do does not build against HEAD.

## The focus: the core of the language

The owner, 2026-12-25: do the larger redesign of the core and of the proof infrastructure. The
questions of the host boundary wait. The diagnosis, the target and the ten steps are in
[the redesign note](research/2026-12-25-core-redesign/README.md).

**The finish line.** A program has one meaning that keeps every body. Equality of programs is a
congruence. The machine agrees with that meaning, one operation at a time. A library form is an
expansion with an equality theorem, and not a primitive.

1. **A meaning that keeps every body, and an equality of programs.** Landed 2026-12-25: the control
   tree (`src/Effect4/Laws/Program/ControlTree.lean`), its congruence (`SameTree.replaceAt`), and equal
   completed runs on the block fragment (`SameTree.completed_blocks`).
2. **One meaning.** The owner ruled on 2026-12-25 that the control tree is the meaning of a program.
   The tools' call tree agrees with it on the row fragment with loops
   (`src/Effect4/Laws/Run/Tree.lean`). An older reading goes when its last caller moves.
3. **Results apart from scaffolding.** Each claim has a place since 2026-12-25: a headline, a step, or
   beside a headline with a reason (`tools/ProofGraph/Registry.lean`). The report checks the last two.
   `make unneeded` lists the modules that nothing needs. Their deletion waits for a ruling.
4. **One step relation.** Landed 2026-12-25 (`src/Effect4/Laws/Machine/Writes.lean`): five families of
   proofs read what a command wrote, and no longer take the command apart. Two of the release custody wait for a ruling.
5. **One membership judgment.** Landed 2026-12-25 (`src/Effect4/Laws/Program/Member.lean`): the typed
   world, the declared names and the shape check read one relation of a value and a type. The term
   and atom laws have one proof each.
6. **Safety reads the requirement row.** Landed 2026-12-25: an admitted program with an empty
   requirement row never records a missing service (`m7_no_missingService`).

7. **The reading at one fiber, one operation at a time.** The masks landed 2026-12-25: a completed run
   of a block or a plain program with a mask agrees with the control tree (`h9_blocks`). Scopes are
   next. No statement covers a run with an interruption.

Step 9 landed too, on 2026-12-25 (`src/Effect4/Laws/Program/Registration/`). A registered `onExit`
finalizer starts at most once. An exited fiber has started each one, with two named exceptions
(`exited_starts_all`). The claim by source address and its proof are gone. No theorem says that a
scope's close starts each finalizer.

Steps 8 and 10 follow in the note. Its section 5 says which steps wait for a ruling, and when.

## Parked

Each item keeps its record. None starts before the finish line.

- **An author runs a program**, the focus until 2026-12-25. Its parts are the drive's clock, the
  library block's shape, an application's state across requests, and `run` over that API. The
  record is `git:aca92a6:docs/STATE.md`, row 449 (6), and pages 4, 6 and 7 of
  [the walkthrough](research/2026-10-22-walkthrough/site/index.md).
- **The consolidation order**, [coherence.md](research/2026-10-20-coherence-audit/coherence.md) §9.1:
  M8, M9, M7's rest, M5, the typed host interface, the Lean name manifest and M10. M1 to M4, 4b and
  4c landed.
- **One failure spelling** (row 451 (4)).
- **The minimal authoring root** (row 450 (5)).
- **The typed-editing concept** (row 446 (6)).
- **The host-free loop agreement** (row 453 (7)). C4b and the results that no claim needs are steps 2
  and 3 of the focus.
- **The view kit's pare-back** (row 447 (4) and (5)).
- **Deferred designs**: the store and the log, the carrier packages, the exchange (`coherence.md`
  §9.2).

## What the owner must decide

1. The five decisions of the redesign note, section 5, each when its step starts.
2. Whether `main` on GitHub takes this branch. It stands at 2026-09-10.

The parked work holds more: S-2, D1, S-1, D4 and D5 (`coherence.md` §10), and row 450 (7).

## Process

- A landing owes the narrow build, `#axiom_audit` over its modules, and the behaviour gate it
  reaches (`make check-ts` or `make check-ocaml`).
- Run one `lake` at a time. Commit by explicit paths. Nothing is pushed without the owner.
- Finished branches stand under `refs/archive/heads/`. Restore one with
  `git branch NAME refs/archive/heads/NAME`.
