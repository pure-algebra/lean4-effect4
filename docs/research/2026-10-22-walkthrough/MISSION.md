# Mission: read the tree's programs, blocks, handlers and runs as the algebra they are

## Why
The owner steers Effect4 toward a standard verified library and a decided API for running. Each
ruling on how blocks reference each other, how a handler composes, and what a drive may do has to
be made against the real code, slowly, with the mechanism in view. The walkthrough makes each
mechanism legible from the examples the tree already holds, so the next rulings (the imposed block,
authored state, block dependencies, the clock in `drive`) are made on evidence.

## Success looks like
- Read any example's relations tables and say which definition is which method, which row it
  calls, and where the service's state comes from.
- Explain what `Application.Imposed` does to a method body and why the fit law holds across it.
- State the handler object, its interface, and the three composition laws, with their side
  conditions, from the code.
- Say what `DefSrc.ofBlock` keeps, what a block reference is today, and what a library block
  needs that the tree does not yet give.
- Trace one run of the rate limiter through `Run.open`, the rows, the reactor and the clock, and
  say why `runWith` stops where it does.

## Constraints
- Slow and deliberate: one mechanism a page, read against the real code and a probe's output.
- No quizzes. Each page names what the reader can now say, and a prediction to check against the
  probe's output.
- Everything shown is the tree's data: the tables and figures are folded from the examples at the
  build, and the code excerpts are read from the files.

## Out of scope
- Rulings. The pages end in the open questions and never answer them.
- The proofs' tactics. A law is read by its statement and its side condition.
- The TypeScript printer's internals, beyond what a printed line shows.
