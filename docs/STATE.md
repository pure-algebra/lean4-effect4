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

## The focus: an author runs a program

Proposed 2026-12-23, for the owner's word. Work outside this section waits until the finish line.

**The finish line.** The external to-do builds against HEAD, and every step of its README passes.
One example that sleeps and calls a host also runs to its end: the rate limiter.

1. **Move the reactor's door to the core.** Landed 2026-12-24 (row 450 (2)). The host that answers
   from a list is `Reactor.tape` (`src/Effect4/Run/Runner.lean`), and the executable imports no law
   module. `Reactor.ofHost` and `tapeHost` stay in the law graph: they read a comodel of the `Effects`
   package, which the core does not import. `Run.runWith_tape` states that
   the two hosts give one run, for every built program.
2. **Give the drive a clock.** `Run.driveFrom` (`src/Effect4/Run/Basic.lean`) stops when only a timer
   can move. A policy parameter advances the clock to the earliest timer, as a journal row. Row 449
   (6), gap 6.
3. **Give a library block one shape.** `Application.Imposed` takes one `Eff` block. It takes a list of
   definitions instead, so an application can impose the Semaphore and the Queue. Row 449 (6), gap 3.
4. **Let an application hold state across requests.** An imposed cell with no definitions of its own
   gives it. Row 449 (6), gap 4.
5. **Put `run` back over that API,** and repair the to-do on it.

Steps 2, 3 and 4 each need one ruling. The evidence is pages 4, 6 and 7 of
[the walkthrough](research/2026-10-22-walkthrough/site/index.md).

## Parked

Each item keeps its record. None starts before the finish line.

- **The consolidation order**, [coherence.md](research/2026-10-20-coherence-audit/coherence.md) §9.1:
  M8, M9, M7's rest, M5, the typed host interface, the Lean name manifest and M10. M1 to M4, 4b and
  4c landed.
- **One failure spelling** (row 451 (4)).
- **The minimal authoring root** (row 450 (5)).
- **The typed-editing concept** (row 446 (6)).
- **The proof graph's next folds** (row 453 (7)): the host-free loop agreement and C4b. The results
  that no claim needs wait too.
- **The view kit's pare-back** (row 447 (4) and (5)).
- **Deferred designs**: the store and the log, the carrier packages, the exchange (`coherence.md`
  §9.2).

## What the owner must decide

1. The focus above.
2. The three rulings of steps 2, 3 and 4, one at a time, when each step starts.
3. Whether `main` on GitHub takes this branch. It stands at 2026-09-10.

The parked work holds more: S-2, D1, S-1, D4 and D5 (`coherence.md` §10), and row 450 (7).

## Process

- A landing owes the narrow build, `#axiom_audit` over its modules, and the behaviour gate it
  reaches (`make check-ts` or `make check-ocaml`).
- Run one `lake` at a time. Commit by explicit paths. Nothing is pushed without the owner.
- Finished branches stand under `refs/archive/heads/`. Restore one with
  `git branch NAME refs/archive/heads/NAME`.
