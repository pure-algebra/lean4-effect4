# The Rocq workspace

This directory holds Rocq proofs about Lean's own code. Their definitions are printed from Lean's
compiler IR, never copied by hand. The owner ruled on 2026-10-16 that hard proofs live in Rocq and
that Lean declares them (`declared … from`, `tools/ProofGraph/Declared.lean`). No declared fact cites
this directory now: Lean proves `Tree.ofProgram_approx` itself since 2026-12-25. Whether the
skeleton and its proof stay is the owner's decision.

Two rules hold the workspace:

* a declared fact cites a theorem in this directory, and nowhere else;
* a definition a proof reads is generated (`make gen-rocq`), marked, and regenerable.

The comparison lane extracts the generated `Skeleton.v` through `LaneExtract.v`.
It compares that extraction with the LCNF lowering of `Effect4.Run.Tree` on finite runs.
Both trees share Lean's lowered evaluator and runner. The lane checks their control skeletons, not those shared operations.
The retired study remains in `git:840e2279f:rocq/`, as history.

## Map

| File | What it is | Made by |
| --- | --- | --- |
| `Eff_types.v` | the program types, as `ocaml/eff/eff_types.ml` spells Lean's: `eff`, `term`, `val_`, `exit_`, `row` and the rest | GENERATED: `make gen-rocq` (rocq-of-ocaml over `tools/split_types.ml`'s components) |
| `Skeleton.v` | `Effect4.Run.Tree`'s control skeleton: `tree`, `bind`, `loop`, `whileRounds`, `level`, `statements`, `unfolded`, `ofProgram`, as the functor `Skeleton (E : Eval)`; the evaluator `Tree.Eval` is the module type `Eval` | GENERATED: `make gen-rocq` (`src/OCaml5/Tools/GallinaGen.lean`, printer `OCaml5.Lcnf.Gallina`) |
| `SkeletonApprox.v` | `Approx.ofProgram_approx`: a larger budget only extends the tree, for every program and every evaluator | by hand |
| `Assumptions.v` | the assumptions of each theorem above, over a module declared at `Eval` | by hand |
| `StoreCode.v` | `Effect4.Store`'s code: the value and node codecs, the find, the put and its admission, `Word.apply`, `Word.wf` and `verify`, as the functor `Code (E : Prim)`; the hash, the byte codecs of numbers and strings, the float test, `Node.decode`, the zero digest and the equality deciders are `Prim`'s parameters | GENERATED: `make gen-rocq` (`OCaml5.Lcnf.Gallina`, `storeSpec`) |
| `StoreLaws.v` | the store's laws over `Code`: the hash injective on a sound store's residents, domain separation, the put as a growing map from digest to bytes, a built store ranked by insertion order, `verify` sound | by hand |
| `StoreGrammar.v` | one byte language: the value codec is prefix-free, so values and nodes have one parse each, and a conflict in a sound store is a collision of bytes; the codec laws are a premise | by hand |
| `StoreAssumptions.v` | the assumptions of each store theorem, over a module declared at `Prim` and its laws | by hand |
| `tools/split_types.ml` | the program types' modules (`Ty.t`, `module rec Eff …`) flattened to one type group in the Rocq names (`ty`, `Eff_succeed`), then printed as its components, so rocq-of-ocaml takes it; with `--extract`, the inverse as Rocq extraction directives (`E4.Eff_types.eff` is `Eff_types.Eff.t`), the lane's `EffExtract.v` | by hand |
| `LaneExtract.v` | the lane's producer: `Tree.ofProgram`, with every evaluator operation realized by its lowered definition through `Rocq_gen`; `EffExtract.v` maps the program types to their owner | by hand; `make gen-rocq-lane` generates `ocaml/engine/test/rocq/rocq_run.ml` and `.mli` |
| `_RocqProject` | the load path (`-Q . E4`) and the files, in order | by hand |

```mermaid
flowchart LR
  T["src/Effect4/Run/Tree.lean"] -- "base-phase LCNF<br/>OCaml5.Lcnf.Gallina" --> S["Skeleton.v"]
  O["ocaml/eff/eff_types.ml"] -- "split_types, rocq-of-ocaml" --> E["Eff_types.v"]
  E --> S
  S --> A["SkeletonApprox.v"]
  T -- "proved in Lean" --> L["src/Effect4/Laws/Run/Tree.lean<br/>Tree.ofProgram_approx"]
  W["src/Effect4/Store/**"] -- "base-phase LCNF<br/>OCaml5.Lcnf.Gallina" --> C["StoreCode.v"]
  E --> C
  C --> SL["StoreLaws.v"]
  SL --> G["StoreGrammar.v"]
  S --> X["LaneExtract.v"]
  O -- "split_types --extract" --> X
  X -- "make gen-rocq-lane" --> R["ocaml/engine/test/rocq/rocq_run.ml"]
```

## The printer's rules

`OCaml5.Lcnf.Gallina` prints the base phase, which keeps a `Nat` match as `zero`/`succ` and
local functions in place. Rocq's guard checker reads both. Each constant has one printing rule,
or the printer refuses it by name:

* a declaration of the spec prints as itself;
* a constructor prints by its Rocq name;
* a constant of `Effect4.Run.Tree.Eval` prints as one parameter of `Eval`;
* a constant the store's spec names prints as one parameter of `Prim`;
* a library constant prints by its row of the spec's `prims`. The row is the Rocq function that
  agrees with it on Lean's values (`List.appendTR` is `app`, `Nat.decLt` is `Z.ltb`).

A `Decidable` prints as `bool`, and a proof field or a proof binder is erased, as the compiler
erases it. A `UInt8` or a `UInt64` prints as `int`, like a natural: the store compares them and never
computes with them. Take a function on `List T` that is recursive with a function on `T`, as
`Val.encodeList` is with `Val.encode`. It prints as a local `fix` inside the function on `T`.
Rocq refuses the mutual form over a nested type. The store's closure walk is not printed: specialization makes
its nested `foldl` a mutual recursion on two different arguments, which the guard checker refuses.

A budget counter prints as Rocq `nat`, and every other natural as `int` (Z). Z is exact for a
natural only where no Nat operation reads it. So the printer refuses, by name, a natural printed
as `int` that meets one. The header of `Skeleton.v` lists the counters chosen.

## Commands

Regenerate the three generated files (the opam switch `rocq`, Rocq 9.0.1 with rocq-of-ocaml):

```bash
make gen-rocq
```

Regenerate the comparison lane's runner after `make gen-rocq`. It compiles the generated skeleton
and `LaneExtract.v` in a scratch folder and writes `ocaml/engine/test/rocq/rocq_run.ml` and
`.mli`. A stale `Eff_types.v` fails the compile. `make check-ocaml` builds and runs the lane:

```bash
make gen-rocq-lane
```

Compile the workspace. Run it when `Effect4.Run.Tree` or the printer changes, and record the
result in the owning plan. No gate runs it:

```bash
cd rocq && for f in Eff_types Skeleton SkeletonApprox Assumptions StoreCode StoreLaws StoreGrammar StoreAssumptions; do opam exec --switch=rocq -- rocq compile -Q . E4 $f.v || exit 1; done
```

`Assumptions.v` prints the assumptions of `Approx.ofProgram_approx`. They are the 25 parameters of
`Eval` (23 operations and 2 types), and nothing else. `StoreAssumptions.v` prints those of the
store's theorems: parameters of `Prim` and the three equality laws of `PrimLaws`, and nothing
else.

`git:98a29895b800556365a2edc9924f3ed12787b820:docs/research/2026-10-16-itrees/reproduce.sh` (step 12) compiles a copy of this workspace. It
checks that `Eff_types.v` is its own pipeline's, and that a mutated skeleton fails the proof.
