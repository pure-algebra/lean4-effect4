# Resources

## Knowledge

- [Plotkin and Pretnar, *Handling Algebraic Effects* (2013)](https://homepages.inf.ed.ac.uk/gdp/publications/handling-algebraic-effects.pdf)
  Handlers as algebras for operations. Use for: what a clause is, what a handler of a free
  model does, and why a parameter-passing handler is a different form.
- [Ahman and Bauer, *Runners in Action* (2020)](https://arxiv.org/pdf/1910.11629)
  Runners: clauses that answer directly and carry a state. Use for: the handler object of
  `src/Effect4/Program/Handler.lean` and the reactor of `src/Effect4/Run/Basic.lean`.
- [Plotkin and Power, *Tensors of Comodels and Models for Operational Semantics* (2008)](https://homepages.inf.ed.ac.uk/gdp/publications/Tensors_Comodels_Models.pdf)
  The tensor of two comodels on a product state. Use for: `Reactor.tensor` and its left priority.
- Wu, Schrijvers and Hinze, *Effect handlers in scope* (2014), by name.
  Scoped operations. Use for: why the cache's `get` takes a program as a parameter.
- The tree's own notes: `docs/research/2026-10-21-handlers/README.md` (the derivation of the
  handler, the four compositions), `docs/research/2026-10-21-runner-slice/README.md` (the reactor
  as a comodel, the journal as a monoid action), `docs/core/semantics.md` (the concepts and claims).
- Teaching method: Matt Pocock's `teach` skill (mission, zone of proximal development, knowledge
  before skill, reference documents over lessons); worked examples with subgoal labels
  (Margulieux, Morrison; cited by the Raspberry Pi Foundation's note on cognitive load,
  https://www.raspberrypi.org/?p=60991); Bret Victor's explorable explanations
  (https://en.wikipedia.org/wiki/Explorable_explanation): the explanation leads, the reader tests an
  expectation against behaviour.

## Gaps

- No outside text covers the tree's `Application.Imposed` or `DefSrc.ofBlock`; the pages are the
  reference until the design notes land.
