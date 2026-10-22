# The failure normal form and the schema algebra

Date: 2026-10-22. Status: a map, one landing, one open decision (decisions row 451).

The owner's steer (2026-10-22, by voice): a failure normalizes into one algebraically coherent
arm of the schema's sum. Every failure is a tagged error. The connection between normalization
and the schema is to be set up in the algebra, with its proof connections named.

## 1. What the tree holds

The normal form of a type is `Ty.normalize` (`src/Effect4/Program/Ty.lean`). Its image is the
predicate `Ty.Normal`, a proof-only construction invariant. Three laws connect them:
`normal_normalize` (the image is normal), `Normal.fixed` (a normal type is its own normal form)
and `normalize_idem`. The checker's identity on types is equality of normal forms
(`subN_equiv_iff`, claim `subn-equiv-iff`, concept 6 of `docs/core/semantics.md`).

A record is normal when its fields are strictly ascending by their bytes (`Normal.record`,
`Field.Ascending bytesKey`). The canonical order is `Field.canonBy bytesKey`
(`src/Effect4/Data/FieldOrder.lean`).

The schema plane uses the same order. `Schema.Modeled`'s checked domain refuses a record whose
names are not ascending (`Model.refusalAlg`, `src/Effect4/Schema/Modeled.lean`). `deriving
Modeled` writes an inductive as a union of `_tag` records, each in `canonicalOrder`
(`src/Effect4/Schema/Modeled/Derive.lean`, `columns`). So a modeled inductive is already the
tagged sum in normal form that the owner asks for.

A failure crosses the machine as `Err` (`src/Effect4/Machine/Alphabets.lean`). Two of its arms
carry an authored failure. `Err.tagged tag message` carries the pair `prod (lit tag) string`
(DB-15, DI-15, DI-55). `Err.payload p` carries a record that `payloadRecordTy` admits: a `_tag`
literal and payload-admissible fields (decisions row 120, `src/Effect4/Program/Eff.lean`). The
printer gives such a record one `Data.TaggedError` class, named by its tag (`payloadClass?`,
`src/Effect4/Codegen/Types.lean`), and the surface prints it as
`Schema.Struct({ _tag: Schema.Literal(...), ... })`. The pair prints as
`Schema.Tuple([Schema.Literal(...), Schema.String])`. The reader takes a class's fields in the
canonical order, and `Record.tagOf` reads the tag through `Ty.canon`.

## 2. The defect and the landing

The examples estate's gap 1 (row 449 (6)) said that `bankAccount`'s failure reads back as another
program. It does not: its fields are in canonical order, and its `withdraw` module reads back
equal. The defect needs a failure whose fields are written out of canonical order.

| declaration | type normalized | record term's fields | entry module reads back | service module reads back |
| --- | --- | --- | --- | --- |
| `eff_failure Short where needed, available` before this landing | no | written order | equal | **another program** |
| the same, the type normalized by hand, the term's fields in the written order | yes | written order | equal | **another program** |
| `eff_record` with fields out of order, before this landing | yes | written order | equal | equal |
| `eff_failure Short where needed, available` after this landing | yes | canonical | equal | equal |

The printed text is identical in every row. The cause is the record term. `Term.record fields
names values` carries the field list. The reader of a printed class takes the class's fields in
the canonical order. A plain record prints as an object literal, which the reader takes in the
written order. So a record declaration was not affected.

The landing is in `src/Effect4/Program/Authoring/Declare.lean`. Both commands put their fields
in the canonical order at declaration (`canonicalFields`), a failure's `_tag` among them. Both
normalize the type. Both declare the certificate `Name.normal : Ty.Normal Name.ty`, proved by
`normal_normalize`. The constructor keeps the written parameter order. The battery
`Test/Program/AuthoringDeclare.lean` §7 holds the readers and the control. A declared failure's
service module reads back equal. The hand-built failure in the written order does not.

## 3. The proof connections

Now in the algebra:

- every declared record and failure type is normal, by its own certificate;
- the certificate is one theorem, `normal_normalize`, registered as the claim `normalize-normal`
  (role canonical forms, concept 6);
- a normal record's field order is the schema plane's admission condition for a record. So an
  authored failure type meets the modeled checked domain's record rule by construction.

Proposed, not opened (each needs its consumer before it is stated, `AGENTS.md`):

- `modeled-normal-record`: a payload record type in normal form is in the modeled checked domain
  (`Model.refusalAlg` answers `none`). Consumer: the surface schema's exactness at a failure.
- `tagged-sum-normal`: a union of payload records with distinct tags is its own normal form, and
  `tagIs` selects exactly one arm. Consumer: the elimination form (`catchIf`, DI-09) at a
  declared failure.

## 4. The open decision: one failure spelling

Two spellings of a failure exist. The counts at `841b2cc7e`:

| form | examples | `src`, `Test`, `tools` | printed surface |
| --- | --- | --- | --- |
| `eff_failure X message`, the pair `prod (lit X) string`, `Err.tagged` | 6 | 5 | `Schema.Tuple([Schema.Literal("X"), Schema.String])` in 6 generated files |
| `eff_failure X where …`, the record, `Err.payload`, `Data.TaggedError` | 4 | 6 | `Schema.Struct({ _tag: Schema.Literal("X"), … })` |

`Err.tagged` is read in nine `src` files, and the OCaml estate's generated closure carries it
(`ocaml/gen/closure_gen.ml`, `program_ty_is_tagged`).

One spelling, the owner's direction, is the record `{ _tag: "X", message: string }`: Effect's
`Data.TaggedError("X")<{ message: string }>`. It means six moves. The `message` arm of
`eff_failure` declares a record. `Err.tagged` retires into `Err.payload`. The host's
`failed tag message` answers as a payload. DB-15 is amended. The literal rule of DI-15 and DI-55
stays for pairs as data. The generated families and the OCaml layouts move. This is a
representation change with register rows and golden moves, and it is not landed here.

## 5. What this note does not establish

The landing is finite: the battery's readers and controls, and the regenerated examples. The
certificate is per declaration. Nothing here is a claim about the reader's exactness beyond
`read_print` and `read_exact` as they stand, nor about tsgo, nor about the host.
