# Finite scheduling contract

LIVE/fair. Implementation: `Machine/Scheduling.lean`. Battery:
`Test/Machine/Runtime/SchedulingContract.lean`.

Amendment of 2026-12-25, the evaluator. The laws and the predicates `FlushReady`, `FiredWithin`,
`Services` and `FairTape` were stated at the bare frame evaluator alone, and a program runs on
`Program.evaluatorFor`. They now take each code alphabet and each evaluator. `flush_fair` and
the laws under it take one more premise, `FiberEvaluator.KeepsQueue`. It says that the queue that
one evaluation read is a prefix of the queue that it answers. `fairTape_unarmed` takes no premise on
the evaluator. No statement is weaker: `frameEvaluator_keepsQueue` gives the premise at the frame
evaluator, so each earlier statement is an instance. `Program.evaluatorFor_keepsQueue` gives it at
each compiled program. The public forms are `Api.flush_fair` and `Api.fairTape_unarmed`
(`src/Effect4/Laws/Api/Fairness.lean`). The battery proves that the premise is needed: an evaluator
that empties the queue meets `FlushReady`, and its second owner gets no turn (`dropsQueue`).

Amendment of 2026-12-25, the reached machine. `Api.flush_fair` asked that the queue holds no owner
twice, and that each queued owner is a fiber (inside `FlushReady`). Both facts hold at each machine
that decisions reach from a loaded program (`Program.Guard.readyOk_reachable`,
`src/Effect4/Laws/Program/Guard/ReadyQueue.lean`). So the public law now asks for a reached machine
(`Guard.Reachable`) and for `FlushRuns`. `FlushRuns` is `FlushReady` without the test of the owner:
no round starts at a halted machine, and each round has enough command fuel. The public law no
longer speaks of a machine that no history reaches. The general law `flush_fair` does not change,
and it covers those machines. `Api.replay_reachable` gives the premise at each public run, and
`Run.HistoryOf.reachable` gives it at each host session. The battery holds the control: at
`unknownHead` the predicate `FlushRuns` holds, and no real owner gets a turn.

Amendment of 2026-12-25, the words. The queue (`RunMachine.armed`) holds the owners whose dispatcher
has a scheduled callback. An owner need not be a ready fiber, and it can have exited. A turn runs the
tasks posted on that dispatcher. No statement changes.

`QueueKeeps` says the old armed queue is a prefix of the new one. An evaluation arms at most its own
fiber (`ArmsOwn`), so the concrete frame evaluator keeps that prefix. So do `driveState` and a
dispatcher snapshot's tasks, for each evaluator with `KeepsQueue`. Only entering a callback disarms
its owner; newly armed owners join behind the existing queue.

`FiredWithin` follows the actual `flushAllState` control path, using its shared
`fireState` and receipts. It counts callbacks entered, including empty dispatch
snapshots, and stops at the same stuck or fuel boundary. It does not count an
unknown owner as a callback.

`flush_fair` states that every initially armed owner is entered within a round
bound at least the initial queue's length. Its premises are a duplicate-free
initial queue and `FlushReady` for that length: each required callback has a real
owner, no stuck marker and sufficient command fuel. Callback rearming does not
invalidate the bound. This does not guarantee that the entire flush terminates.

`FairTape` requires each armed owner at an executable, non-stuck prefix to have
a later decision that actually services it. A syntactic flush after a fuel
frontier does not satisfy the requirement.

`E4-LIVE-CE-001` / `LIVE-FB-FUEL`: two valid armed owners and two rounds do not
service both at command fuel one. The first command loop exhausts its budget,
leaving the second owner queued. The battery proves the negation of the
unconditional round-bound claim. At fuel forty both owners are serviced.

`E4-LIVE-CE-002` / `LIVE-FB-UNKNOWN-OWNER`: a queue headed by nonexistent owner
seven cannot advance to its real owners. These premises are necessary, not
implicit host assumptions. No host fairness or infinite-run theorem is asserted.

`E4-LIVE-CE-003` / `LIVE-FB-ROUNDS`: a flush decision makes at most as many rounds as its command
fuel (`stepDecisionState`). A program with seven armed owners runs at command fuel five.
`FlushRuns` holds for the seven rounds, and the decision leaves two owners armed. So the public
law `Api.flush_fair` asks for `m.armed.length ≤ fuel`. It concludes at the decision itself
(`Services`), and at as many rounds as the queue is long. The battery is `Test/Api/RunLaws.lean`.
