import Effect4.Schema.DocumentJson
import Effect4.Laws.Data.NatDecimal
import Effect4.Laws.Schema.Codec
import Effect4.Laws.Auto.Semantics

/-!
# Laws of the persisted-document reader: completeness against the writer's image

`Effect4/Schema/DocumentJson.lean` proves the reader exact by construction: what it admits is the
input modulo `normJ` (`Representation.ofJson_exact`, claim `document-json-exact`), because it
reads through the re-encode guard (`Reencode.guard_exact`). This module proves the other
direction. Every JSON value whose normal form is a writer image is admitted at some nesting bound
(`ofJson_complete`, claim `document-json-complete`), so a refusal at that bound means no
representation writes that JSON, modulo `normJ`. The same holds of documents and multi-documents
(`document_complete`, `multiDocument_complete`).

**The proof is a calculus of one relation.** `Inverts read write a` says that from some depth on,
`read` answers the normal form of `a`'s image, with a value whose image has that normal form. It is
closed under a list (`Inverts.array`), a field (`fieldAs_normal`) and a keyword-shaped node
(`keyword_inverts`), so each node says only how its own fields read. Two facts carry it: `normJ` is
idempotent, and a field of an object's normal form is the field's normal form
(`Laws/Schema/Codec.lean`).

Placement (AGENTS.md, five points):

1. Concept `exact-codecs` (concept 5 of `docs/core/semantics.md`), its required property that a
   read is an exact embedding: total on its domain, a retraction, exact modulo a named normaliser.
   This is the totality on the image: the guard's one obligation (`Reencode.guard_image`).
2. Question: the claim `document-json-complete` (compatibility), whose pointer is `ofJson_complete`.
3. Reach: every `Representation`, `Document` and `MultiDocument`, at some nesting bound, modulo
   `normJ`. Decisions row 396 (2) bounds it.
4. It does not establish that the answer is the written value itself: a non-finite enum or key
   number other than the canonical three is written as its name, so its bits do not come back. It
   establishes nothing at the public reader's fixed bound `depth`, nothing about rc.112's decoder,
   which admits fewer documents, and nothing about the preparation.
5. Unlocks: R3's codec admission for documents that Effect writes. Its consumer is slice A2's
   comparison of the rows' types with rc.112's own documents.
-/

namespace Effect4.Schema.DocumentJson

open Effect4 Effect4.Schema.Codec Effect4.DocumentRefusal

/-! ## The leaves that are text -/

/-- An integer's text reads back. -/
theorem readInteger_repr (i : Int) : readInteger (toString i) = some i := by
  cases i with
  | ofNat n =>
    obtain ⟨b, rest, bytes, digit⟩ := Data.NatDecimal.repr_bytes n
    have value := Data.NatDecimal.decodeBytes_repr n
    rw [bytes] at value
    have text : (toString (Int.ofNat n)) = Nat.repr n := rfl
    unfold readInteger
    rw [text, bytes]
    dsimp only
    rw [ite_eq_right digit, value]
    exact ite_eq_left rfl
  | negSucc n =>
    have text : (toString (Int.negSucc n)) = "-" ++ Nat.repr (n + 1) := rfl
    have bytes : ("-" ++ Nat.repr (n + 1)).toByteArray.data.toList =
        45 :: (Nat.repr (n + 1)).toByteArray.data.toList := by
      simp only [String.toByteArray_append, ByteArray.data_append, Array.toList_append]
      rfl
    unfold readInteger
    rw [text, bytes]
    dsimp only
    rw [ite_eq_left rfl, Data.NatDecimal.decodeBytes_repr]
    exact ite_eq_left rfl

/-- A global symbol's spelling reads back to its key. -/
theorem readSymbol_text (key : GlobalSymbolKey) : readSymbol (symbolText key) = .ok key := by
  obtain ⟨key⟩ := key
  have bytes : ((symbolText ⟨key⟩).toByteArray.data.toList.drop 7).dropLast = key.toByteArray.data.toList := by
    unfold symbolText
    simp only [String.toByteArray_append, ByteArray.data_append, Array.toList_append]
    have opening : "Symbol(".toByteArray.data.toList.length = 7 := rfl
    have closing : ")".toByteArray.data.toList = [41] := rfl
    rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_of_eq opening.symm),
      List.drop_eq_nil_of_le (Nat.le_of_eq opening), List.nil_append, closing,
      List.dropLast_concat]
  unfold readSymbol
  rw [bytes, Store.decodeString_encode]
  simp only [↓reduceIte]
  rfl

/-- A persisted number reads back to a number with the same spelling: a non-finite one is written as its
name, so only the canonical bits come back. -/
theorem readPersistedNumber_written (v : Float64) :
    ∃ v', readPersistedNumber (persistedNumber v) = .ok v' ∧ persistedNumber v' = persistedNumber v := by
  unfold persistedNumber
  by_cases finite : v.isFinite = true
  · rw [ite_eq_left finite]; exact ⟨v, rfl, by rw [ite_eq_left finite]⟩
  · rw [ite_eq_right finite]
    unfold nonFiniteName
    dsimp only
    split
    · split
      · exact ⟨⟨0xFFF0000000000000⟩, rfl, rfl⟩
      · exact ⟨⟨0x7FF0000000000000⟩, rfl, rfl⟩
    · exact ⟨⟨0x7FF8000000000000⟩, rfl, rfl⟩

/-! ## The calculus -/

/-- The entries of an object's normal form. -/
def normal (fs : List (String × Json)) : List (String × Json) :=
  sortE (fs.map fun e => (e.1, normJ e.2))

/-- From some depth on, `read` answers the normal form of `a`'s image, with a value whose image has
that same normal form. -/
def Inverts {α : Type} (read : Nat → Json → Read α) (write : α → Json) (a : α) : Prop :=
  ∃ depth a', normJ (write a') = normJ (write a) ∧
    ∀ n, depth ≤ n → read n (normJ (write a)) = .ok a'

/-- A reader of no children needs no depth. -/
theorem Inverts.leaf {α : Type} {read : Json → Read α} {write : α → Json} {a a' : α}
    (h : read (normJ (write a)) = .ok a') (same : normJ (write a') = normJ (write a)) :
    Inverts (fun _ => read) write a := ⟨0, a', same, fun _ _ => h⟩

/-- A list reads back when each element does. -/
theorem Inverts.array {α : Type} {read : Nat → Json → Read α} {write : α → Json} :
    ∀ {as : List α}, (∀ a ∈ as, Inverts read write a) →
      Inverts (fun n => listOf (read n)) (fun as => .arr (as.map write)) as := by
  have each : ∀ as : List α, (∀ a ∈ as, Inverts read write a) →
      ∃ depth as', (as'.map write).map normJ = (as.map write).map normJ ∧
        ∀ n, depth ≤ n → ∀ i, eachFrom (read n) i ((as.map write).map normJ) = .ok as' := by
    intro as
    induction as with
    | nil => exact fun _ => ⟨0, [], rfl, fun _ _ _ => rfl⟩
    | cons a as ih =>
      intro h
      obtain ⟨d, a', same, reads⟩ := h a List.mem_cons_self
      obtain ⟨ds, as', sames, readss⟩ := ih fun b hb => h b (List.mem_cons_of_mem a hb)
      refine ⟨max d ds, a' :: as', by simp only [List.map_cons, same, sames], fun n hn i => ?_⟩
      simp only [List.map_cons, eachFrom, reads n (by omega), readss n (by omega), Except.mapError]
      rfl
  intro as h
  obtain ⟨d, as', same, reads⟩ := each as h
  refine ⟨d, as', by simp only [normJ_arr, same], fun n hn => ?_⟩
  rw [normJ_arr]
  exact reads n hn 0

/-- A field of a node's normal form reads what the reader finds at the field's own normal form. -/
theorem fieldAs_normal {α : Type} {fs : List (String × Json)} {k : String} {v : Json}
    {f : Json → Read α} {a : α} (once : (fs.map Prod.fst).Nodup)
    (found : List.lookup k fs = some v) (h : f (normJ v) = .ok a) :
    fieldAs (normal fs) k f = .ok a := by
  unfold fieldAs field normal
  rw [lookup_normJ once, found]
  change (f (normJ v)).mapError _ = _
  rw [h]
  rfl

/-- A raw field of a node's normal form is the field's normal form. -/
theorem field_normal {fs : List (String × Json)} {k : String} {v : Json}
    (once : (fs.map Prod.fst).Nodup) (found : List.lookup k fs = some v) :
    field (normal fs) k = .ok (normJ v) := by
  unfold field normal
  rw [lookup_normJ once, found]
  rfl

/-- An object's normal form reads its fields' normal forms alone. -/
theorem normJ_obj_congr {fs gs : List (String × Json)}
    (h : fs.map (fun e => (e.1, normJ e.2)) = gs.map fun e => (e.1, normJ e.2)) :
    normJ (.obj fs) = normJ (.obj gs) := by rw [normJ_obj, normJ_obj, h]

/-- An annotation bag as its object. -/
def bag (ann : Annotations) : Option Json :=
  ann.map fun es => .obj (es.map fun e => (e.key, e.payload))

/-- The bag that the reader answers on a bag's normal form. -/
def normalBag (ann : Annotations) : Annotations :=
  ann.map fun es => (normal (es.map fun e => (e.key, e.payload))).map fun e => ⟨e.1, e.2⟩

/-- A node's annotations read as their bag's normal form. -/
theorem readAnnotations_normal {fs : List (String × Json)} {ann : Annotations}
    (once : (fs.map Prod.fst).Nodup) (found : List.lookup "annotations" fs = bag ann) :
    readAnnotations (normal fs) = .ok (normalBag ann) := by
  unfold readAnnotations optionalAs
  rw [normal, lookup_normJ once, found]
  cases ann with
  | none => rfl
  | some es =>
    simp only [bag, Option.map_some, normJ_obj]
    rfl

/-- The bag that the reader answers has the normal form of the bag that was written. -/
theorem annotationFields_normal (ann : Annotations) :
    (annotationFields (normalBag ann)).map (fun e => (e.1, normJ e.2)) =
      (annotationFields ann).map fun e => (e.1, normJ e.2) := by
  cases ann with
  | none => rfl
  | some es =>
    have idem := normJ_idem (.obj (es.map fun e => (e.key, e.payload)))
    rw [normJ_obj (es.map _)] at idem
    simp only [normalBag, Option.map_some, annotationFields, List.map_cons, List.map_nil, List.map_map]
    rw [show (fun e : AnnotationEntry => (e.key, e.payload)) ∘ (fun e : String × Json => (⟨e.1, e.2⟩ : AnnotationEntry)) = id from rfl, List.map_id]
    rw [normJ_obj (es.map _)]
    exact congrArg (fun j => [("annotations", j)]) idem

/-- The keys of a written node are distinct, whether or not it holds annotations. -/
local macro "distinct_keys" ann:term : tactic =>
  `(tactic| (cases ($ann : Annotations) <;>
    (simp only [tagField, checkTagField, annotationFields, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.append_nil]; decide)))

/-! ## The leaves that are objects -/

/-- A literal's value reads back. -/
theorem literal_inverts (v : LiteralValue) : Inverts (fun _ => readLiteral) literalValue v := by
  refine Inverts.leaf (a' := v) ?_ rfl
  cases v with
  | string v => rfl
  | number v => rfl
  | bigint i =>
    have text : fieldAs (normal [("type", .str "bigint"), ("value", .str (toString i))]) "value" asString =
        .ok (toString i) := fieldAs_normal (by simp only [List.map_cons, List.map_nil]; decide) rfl rfl
    have kind : fieldAs (normal [("type", .str "bigint"), ("value", .str (toString i))]) "type" asString =
        .ok "bigint" := fieldAs_normal (by simp only [List.map_cons, List.map_nil]; decide) rfl rfl
    rw [literalValue, normJ_obj]
    change readLiteral (.obj (normal _)) = _
    simp only [readLiteral, asObject, pure_bind, kind, text]
    change (match readInteger (toString i) with | some i => _ | none => _) = _
    rw [readInteger_repr]
    rfl
  | boolean v => rfl

/-- An enum's value reads back to a value with the same spelling. -/
theorem enumValue_inverts (v : EnumValue) :
    ∃ v', readEnumValue (normJ (enumValue v)) = .ok v' ∧ enumValue v' = enumValue v := by
  cases v with
  | string v => exact ⟨.string v, rfl, rfl⟩
  | number v =>
    obtain ⟨v', reads, same⟩ := readPersistedNumber_written v
    have plain : normJ (persistedNumber v) = persistedNumber v := by
      unfold persistedNumber; split <;> rfl
    refine ⟨.number v', ?_, by simp only [enumValue, same]⟩
    have value : fieldAs (normal [("type", .str "number"), ("value", persistedNumber v)]) "value"
        readPersistedNumber = .ok v' := fieldAs_normal (by simp only [List.map_cons, List.map_nil]; decide) rfl (by rw [plain]; exact reads)
    have kind : fieldAs (normal [("type", .str "number"), ("value", persistedNumber v)]) "type" asString =
        .ok "number" := fieldAs_normal (by simp only [List.map_cons, List.map_nil]; decide) rfl rfl
    rw [enumValue, normJ_obj]
    change readEnumValue (.obj (normal _)) = _
    simp only [readEnumValue, asObject, pure_bind, kind, value]
    rfl

/-- A property's key reads back to a key with the same spelling. -/
theorem propertyKey_inverts (v : PropertyKey) :
    ∃ v', readPropertyKey (normJ (propertyKey v)) = .ok v' ∧ propertyKey v' = propertyKey v := by
  cases v with
  | string v => exact ⟨.string v, rfl, rfl⟩
  | number v =>
    obtain ⟨v', reads, same⟩ := readPersistedNumber_written v
    have plain : normJ (persistedNumber v) = persistedNumber v := by
      unfold persistedNumber; split <;> rfl
    refine ⟨.number v', ?_, by simp only [propertyKey, same]⟩
    have value : fieldAs (normal [("type", .str "number"), ("value", persistedNumber v)]) "value"
        readPersistedNumber = .ok v' := fieldAs_normal (by simp only [List.map_cons, List.map_nil]; decide) rfl (by rw [plain]; exact reads)
    have kind : fieldAs (normal [("type", .str "number"), ("value", persistedNumber v)]) "type" asString =
        .ok "number" := fieldAs_normal (by simp only [List.map_cons, List.map_nil]; decide) rfl rfl
    rw [propertyKey, normJ_obj]
    change readPropertyKey (.obj (normal _)) = _
    simp only [readPropertyKey, asObject, pure_bind, kind, value]
    rfl
  | globalSymbol key =>
    refine ⟨.globalSymbol key, ?_, rfl⟩
    have value : fieldAs (normal [("type", .str "symbol"), ("value", .str (symbolText key))]) "value"
        (fun v => do readSymbol (← asString v)) = .ok key :=
      fieldAs_normal (by simp only [List.map_cons, List.map_nil]; decide) rfl (readSymbol_text key)
    have kind : fieldAs (normal [("type", .str "symbol"), ("value", .str (symbolText key))]) "type" asString =
        .ok "symbol" := fieldAs_normal (by simp only [List.map_cons, List.map_nil]; decide) rfl rfl
    rw [propertyKey, normJ_obj]
    change readPropertyKey (.obj (normal _)) = _
    simp only [readPropertyKey, asObject, pure_bind, kind, value]
    rfl

/-- An enum's entry reads back. -/
theorem enumEntry_inverts (e : EnumEntry) :
    Inverts (fun _ => readEnumEntry) (fun e => .arr [.str e.name, enumValue e.value]) e := by
  obtain ⟨v', reads, same⟩ := enumValue_inverts e.value
  refine Inverts.leaf (a' := ⟨e.name, v'⟩) ?_ (by simp only [same])
  rw [normJ_arr]
  simp only [readEnumEntry, asArray, List.map_cons, List.map_nil, pure_bind, reads]
  rfl

/-! ## The parts of a node, over the representations below it -/

variable {rep : Nat → Json → Read Representation} {write : Representation → Json}

/-- An array element reads back when its representation does. -/
theorem element_inverts {e : Element} (below : Inverts rep write e.type) :
    Inverts (fun n => readElement (rep n)) (fun e => element (e.map write)) e := by
  obtain ⟨isOptional, type, ann⟩ := e
  obtain ⟨d, type', same, reads⟩ := below
  have once : (([("isOptional", .bool isOptional), ("type", write type)] ++ annotationFields ann).map
      Prod.fst).Nodup := by distinct_keys ann
  refine ⟨d, ⟨isOptional, type', normalBag ann⟩, normJ_obj_congr ?_, fun n hn => ?_⟩
  · simp only [ElementOf.map, List.map_append, List.map_cons, List.map_nil, annotationFields_normal, same]
  · have shape : normJ (element (ElementOf.map write ⟨isOptional, type, ann⟩)) = .obj (normal
        ([("isOptional", .bool isOptional), ("type", write type)] ++ annotationFields ann)) := normJ_obj _
    simp only [shape, readElement, asObject, pure_bind,
      fieldAs_normal (k := "isOptional") (f := asBool) once rfl rfl,
      fieldAs_normal (k := "type") once rfl (reads n hn),
      readAnnotations_normal (ann := ann) once (by cases ann <;> rfl)]
    rfl

/-- A property signature reads back when its representation does. -/
theorem property_inverts {p : PropertySignature} (below : Inverts rep write p.type) :
    Inverts (fun n => readProperty (rep n)) (fun p => property (p.map write)) p := by
  obtain ⟨name, type, isOptional, isMutable, ann⟩ := p
  obtain ⟨d, type', same, reads⟩ := below
  obtain ⟨name', named, spelled⟩ := propertyKey_inverts name
  have once : (([("name", propertyKey name), ("type", write type), ("isOptional", .bool isOptional),
      ("isMutable", .bool isMutable)] ++ annotationFields ann).map Prod.fst).Nodup := by distinct_keys ann
  refine ⟨d, ⟨name', type', isOptional, isMutable, normalBag ann⟩, normJ_obj_congr ?_, fun n hn => ?_⟩
  · simp only [PropertySignatureOf.map, List.map_append, List.map_cons, List.map_nil,
      annotationFields_normal, same, spelled]
  · have shape : normJ (property (PropertySignatureOf.map write ⟨name, type, isOptional, isMutable, ann⟩)) =
        .obj (normal ([("name", propertyKey name), ("type", write type), ("isOptional", .bool isOptional),
          ("isMutable", .bool isMutable)] ++ annotationFields ann)) := normJ_obj _
    simp only [shape, readProperty, asObject, pure_bind,
      fieldAs_normal (k := "name") once rfl named,
      fieldAs_normal (k := "type") once rfl (reads n hn),
      fieldAs_normal (k := "isOptional") (f := asBool) once rfl rfl,
      fieldAs_normal (k := "isMutable") (f := asBool) once rfl rfl,
      readAnnotations_normal (ann := ann) once (by cases ann <;> rfl)]
    rfl

/-- An index signature reads back when its two representations do. -/
theorem index_inverts {i : IndexSignature} (parameter : Inverts rep write i.parameter)
    (type : Inverts rep write i.type) :
    Inverts (fun n => readIndex (rep n)) (fun i => index (i.map write)) i := by
  obtain ⟨p, t⟩ := i
  obtain ⟨dp, p', samep, readsp⟩ := parameter
  obtain ⟨dt, t', samet, readst⟩ := type
  have once : (([("parameter", write p), ("type", write t)] : List (String × Json)).map
      Prod.fst).Nodup := by simp only [List.map_cons, List.map_nil]; decide
  refine ⟨max dp dt, ⟨p', t'⟩, normJ_obj_congr ?_, fun n hn => ?_⟩
  · simp only [IndexSignatureOf.map, List.map_cons, List.map_nil, samep, samet]
  · have shape : normJ (index (IndexSignatureOf.map write ⟨p, t⟩)) =
        .obj (normal [("parameter", write p), ("type", write t)]) := normJ_obj _
    simp only [shape, readIndex, asObject, pure_bind,
      fieldAs_normal (k := "parameter") once rfl (readsp n (by omega)),
      fieldAs_normal (k := "type") once rfl (readst n (by omega))]
    rfl

/-- A check's annotation reads back when the schemas it holds do. -/
theorem checkAnnotation_inverts {a : CheckRepresentationAnnotationOf Representation}
    (below : ∀ r, sizeOf r < sizeOf a → Inverts rep write r) :
    Inverts (fun n => readCheckAnnotation (rep n)) (fun a => checkAnnotation (a.map write)) a := by
  obtain ⟨id, payload, schemas⟩ := a
  cases schemas with
  | none =>
    have once : (([("id", .str id), ("payload", payload)] : List (String × Json)).map
        Prod.fst).Nodup := by simp only [List.map_cons, List.map_nil]; decide
    refine ⟨0, ⟨id, normJ payload, none⟩, normJ_obj_congr ?_, fun n _ => ?_⟩
    · simp only [List.map_cons, List.map_nil, normJ_idem]
    · have shape : normJ (checkAnnotation (CheckRepresentationAnnotationOf.map write ⟨id, payload, none⟩)) =
          .obj (normal [("id", .str id), ("payload", payload)]) := normJ_obj _
      have absent : optionalAs (normal [("id", .str id), ("payload", payload)]) "schemas" (listOf (rep n)) =
          .ok none := by
        unfold optionalAs normal
        rw [lookup_normJ once]
        rfl
      simp only [shape, readCheckAnnotation, asObject, pure_bind,
        fieldAs_normal (k := "id") (f := asString) once rfl rfl,
        field_normal (k := "payload") once rfl, absent]
      rfl
  | some schemas =>
    obtain ⟨d, schemas', same, reads⟩ := Inverts.array fun r (member : r ∈ schemas) => below r (by
      have := List.sizeOf_lt_of_mem member
      simp only [CheckRepresentationAnnotationOf.mk.sizeOf_spec, Option.some.sizeOf_spec]
      omega)
    have once : (([("id", .str id), ("payload", payload), ("schemas", .arr (schemas.map write))] :
        List (String × Json)).map Prod.fst).Nodup := by simp only [List.map_cons, List.map_nil]; decide
    refine ⟨d, ⟨id, normJ payload, some schemas'⟩, normJ_obj_congr ?_, fun n hn => ?_⟩
    · simp only [List.map_cons, List.map_nil, normJ_idem, same]
    · have shape : normJ (checkAnnotation (CheckRepresentationAnnotationOf.map write
            ⟨id, payload, some schemas⟩)) =
          .obj (normal [("id", .str id), ("payload", payload), ("schemas", .arr (schemas.map write))]) :=
        normJ_obj _
      have present : optionalAs (normal [("id", .str id), ("payload", payload),
          ("schemas", .arr (schemas.map write))]) "schemas" (listOf (rep n)) = .ok (some schemas') := by
        unfold optionalAs normal
        rw [lookup_normJ once]
        change some <$> (listOf (rep n) (normJ (.arr (schemas.map write)))).mapError _ = _
        rw [show listOf (rep n) (normJ (.arr (schemas.map write))) = .ok schemas' from reads n hn]
        rfl
      simp only [shape, readCheckAnnotation, asObject, pure_bind,
        fieldAs_normal (k := "id") (f := asString) once rfl rfl,
        field_normal (k := "payload") once rfl, present]
      rfl

/-- An absent field reads as `none`. -/
theorem optionalAs_absent {α : Type} {fs : List (String × Json)} {k : String} {f : Json → Read α}
    (once : (fs.map Prod.fst).Nodup) (found : List.lookup k fs = none) :
    optionalAs (normal fs) k f = .ok none := by
  unfold optionalAs normal
  rw [lookup_normJ once, found]
  rfl

/-- A present optional field reads what the reader finds at its normal form. -/
theorem optionalAs_present {α : Type} {fs : List (String × Json)} {k : String} {v : Json}
    {f : Json → Read α} {a : α} (once : (fs.map Prod.fst).Nodup)
    (found : List.lookup k fs = some v) (h : f (normJ v) = .ok a) :
    optionalAs (normal fs) k f = .ok (some a) := by
  unfold optionalAs normal
  rw [lookup_normJ once, found]
  change some <$> (f (normJ v)).mapError _ = _
  rw [h]
  rfl

/-! ## The nodes -/

/-- The reader's bind at an answer. -/
theorem ok_bind {α β : Type} (a : α) (f : α → Read β) : ((Except.ok a : Read α) >>= f) = f a := rfl

/-- A keyword-shaped node reads back when its checks do and its own fields do. `rest` gives the node
that the reader answers, from what the reader finds at each of the node's own keys. -/
theorem keyword_inverts {tag : RepresentationTag} {ann : Annotations} {checks : List Check}
    {extra : List (String × Json)} {r : Representation}
    (written : r.toJson = keyword tag ann (checks.map Check.toJson) extra)
    (fresh : (["_tag", "annotations", "checks"] ++ extra.map Prod.fst).Nodup)
    (below : ∀ c ∈ checks, Inverts readCheck Check.toJson c)
    (rest : ∃ (depth : Nat) (node : Annotations → List Check → Representation)
      (extra' : List (String × Json)),
      (∀ ann checks, (node ann checks).toJson = keyword tag ann (checks.map Check.toJson) extra') ∧
      extra'.map (fun e => (e.1, normJ e.2)) = extra.map (fun e => (e.1, normJ e.2)) ∧
      ∀ n, depth ≤ n → ∀ fs ann checks,
        (∀ {α : Type} {k : String} {v : Json} {f : Json → Read α} {a : α}, (k, v) ∈ extra →
          f (normJ v) = .ok a → fieldAs fs k f = .ok a) →
        fieldAs fs "_tag" asString = .ok tag.tagName → readAnnotations fs = .ok ann →
        fieldAs fs "checks" (listOf (readCheck n)) = .ok checks →
        readRepresentation (n + 1) (.obj fs) = .ok (node ann checks)) :
    Inverts readRepresentation Representation.toJson r := by
  obtain ⟨d, checks', same, reads⟩ := Inverts.array below
  obtain ⟨d', node, extra', written', sameExtra, read⟩ := rest
  have once : (([tagField tag] ++ annotationFields ann ++
      [("checks", Json.arr (checks.map Check.toJson))] ++ extra).map Prod.fst).Nodup := by
    cases ann with
    | none => exact fresh.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _)))
    | some es => exact fresh
  refine ⟨max d d' + 1, node (normalBag ann) checks', ?_, fun n hn => ?_⟩
  · rw [written, written']
    refine normJ_obj_congr ?_
    simp only [List.map_append, List.map_cons, List.map_nil, annotationFields_normal, sameExtra]
    rw [show normJ (.arr (checks'.map Check.toJson)) = normJ (.arr (checks.map Check.toJson)) from same]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [written, keyword, normJ_obj]
    refine read m (by omega) _ _ _ (fun member found => ?_) (fieldAs_normal once rfl rfl)
      (readAnnotations_normal (ann := ann) once ?_)
      (fieldAs_normal once ?_ (reads m (by omega)))
    · exact fieldAs_normal once (Constructive.List.lookup_of_mem_nodup once
        (List.mem_append_right _ member)) found
    · cases ann with
      | some es => rfl
      | none =>
        cases found : List.lookup "annotations" ([tagField tag] ++ annotationFields none ++
            [("checks", Json.arr (checks.map Check.toJson))] ++ extra) with
        | none => rfl
        | some v =>
          have member := Constructive.List.lookup_mem _ _ _ found
          obtain ⟨-, later⟩ := List.nodup_cons.mp fresh
          exact absurd (List.mem_of_ne_of_mem (show ("annotations" : String) ≠ "_tag" by decide)
            (List.mem_map_of_mem (f := Prod.fst) member)) (List.nodup_cons.mp later).1
    · cases ann <;> rfl

/-- Runs the reader at a node whose tag, annotations and checks are read. -/
local macro "read_node" : tactic =>
  `(tactic| simp only [readRepresentation, asObject, pure_bind, ok_bind,
    RepresentationTag.ofTagName_tagName, *])

/-- The written form of a node, by the fold's equation at it. -/
local macro "written_node" : tactic =>
  `(tactic| (intros; simp only [Representation.toJson, cata_representation, cata_pos_list_check_eq,
      cata_pos_list_representation_eq, cata_pos_list_elementOf_representation_eq,
      cata_pos_list_propertySignatureOf_representation_eq,
      cata_pos_list_indexSignatureOf_representation_eq, List.map_map]; rfl))

/-- The written form of a node with a list of parts: the parts' two maps are one. -/
local macro "written_parts" : tactic =>
  `(tactic| (intros; simp only [Representation.toJson, cata_representation, cata_pos_list_check_eq,
      cata_pos_list_representation_eq, cata_pos_list_elementOf_representation_eq,
      cata_pos_list_propertySignatureOf_representation_eq,
      cata_pos_list_indexSignatureOf_representation_eq, writeAlg, List.map_map]; rfl))

/-- Runs the check reader at a node whose fields are read. -/
local macro "read_check" : tactic =>
  `(tactic| simp only [readCheck, asObject, pure_bind, ok_bind, CheckTag.ofTagName_tagName, *])

/-- The written form of a check, by the fold's equation at it. -/
local macro "written_check" : tactic =>
  `(tactic| (intros; simp only [Check.toJson, cata_check, cata_pos_list_check_eq,
      cata_pos_checkRepresentationAnnotationOf_representation_eq,
      cata_pos_option_checkRepresentationAnnotationOf_representation_eq, Option.map]; rfl))

/-- Runs the reader at a plain keyword. -/
local macro "plain_node" node:term "," tag:term "," below:term : tactic =>
  `(tactic|
    (refine keyword_inverts (tag := $tag) (extra := []) (by written_node) (by decide) $below ?_
     refine ⟨0, $node, [], by written_node, rfl, ?_⟩
     intro n _ fs ann checks _ tagged annotated checked
     read_node
     rfl))

/-- A declaration's representation annotation reads back. -/
theorem representationAnnotation_inverts (a : RepresentationAnnotation) :
    Inverts (fun _ => readRepresentationAnnotation) representationAnnotation a := by
  obtain ⟨id, payload⟩ := a
  have once : (([("id", .str id), ("payload", payload)] : List (String × Json)).map
      Prod.fst).Nodup := by simp only [List.map_cons, List.map_nil]; decide
  refine Inverts.leaf (a' := ⟨id, normJ payload⟩) ?_ (normJ_obj_congr ?_)
  · have shape : normJ (representationAnnotation ⟨id, payload⟩) =
        .obj (normal [("id", .str id), ("payload", payload)]) := normJ_obj _
    simp only [shape, readRepresentationAnnotation, asObject, pure_bind,
      fieldAs_normal (k := "id") (f := asString) once rfl rfl, field_normal (k := "payload") once rfl]
    rfl
  · simp only [List.map_cons, List.map_nil, normJ_idem]

/-- A union's mode reads back. -/
theorem mode_inverts (m : UnionMode) :
    Inverts (fun _ j => do readMode (← asString j)) (fun m => .str m.modeName) m := by
  refine Inverts.leaf (a' := m) ?_ rfl
  change readMode m.modeName = _
  unfold readMode
  rw [UnionMode.ofModeName_modeName]
  rfl

/-- A unique symbol's field reads back. -/
theorem symbol_inverts (k : GlobalSymbolKey) :
    Inverts (fun _ j => do readSymbol (← asString j)) (fun k => .str (symbolText k)) k :=
  Inverts.leaf (a' := k) (readSymbol_text k) rfl

/-! A part's representation is smaller than the list that holds the part. -/

theorem element_smaller {e : Element} {es : List Element} (member : e ∈ es) : sizeOf e.type < sizeOf es := by
  refine Nat.lt_trans ?_ (List.sizeOf_lt_of_mem member)
  cases e; simp only [ElementOf.mk.sizeOf_spec]; omega

theorem property_smaller {p : PropertySignature} {ps : List PropertySignature} (member : p ∈ ps) :
    sizeOf p.type < sizeOf ps := by
  refine Nat.lt_trans ?_ (List.sizeOf_lt_of_mem member)
  cases p; simp only [PropertySignatureOf.mk.sizeOf_spec]; omega

theorem index_smaller {i : IndexSignature} {is : List IndexSignature} (member : i ∈ is) :
    sizeOf i.parameter < sizeOf is ∧ sizeOf i.type < sizeOf is := by
  have := List.sizeOf_lt_of_mem member
  constructor <;> refine Nat.lt_trans ?_ this <;>
    (cases i; simp only [IndexSignatureOf.mk.sizeOf_spec]; omega)

mutual
/-- **The reader inverts the writer at every representation**, by its size. -/
theorem representation_inverts (r : Representation) :
    Inverts readRepresentation Representation.toJson r := by
  cases r with
  | declaration representation ann typeParameters checks =>
    obtain ⟨d, rep', sameRep, readRep⟩ := representationAnnotation_inverts representation
    obtain ⟨d', tps', sameTps, readTps⟩ := Inverts.array fun r (_ : r ∈ typeParameters) => representation_inverts r
    obtain ⟨d'', checks', sameChecks, readChecks⟩ := Inverts.array fun c (_ : c ∈ checks) => check_inverts c
    have written : ∀ rep ann tps checks, (Representation.declaration rep ann tps checks).toJson =
        .obj ([tagField .declaration, ("representation", representationAnnotation rep)] ++
          annotationFields ann ++ [("typeParameters", .arr (tps.map Representation.toJson)),
            ("checks", .arr (checks.map Check.toJson))]) := by written_node
    have once : (([tagField .declaration, ("representation", representationAnnotation representation)] ++
        annotationFields ann ++ [("typeParameters", Json.arr (typeParameters.map Representation.toJson)),
          ("checks", Json.arr (checks.map Check.toJson))]).map Prod.fst).Nodup := by distinct_keys ann
    refine ⟨max d (max d' d'') + 1, .declaration rep' (normalBag ann) tps' checks', ?_, fun n hn => ?_⟩
    · rw [written, written]
      refine normJ_obj_congr ?_
      simp only [List.map_append, List.map_cons, List.map_nil, annotationFields_normal, sameRep, sameTps,
        sameChecks]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [written, normJ_obj]
      have tagged := fieldAs_normal (k := "_tag") (f := asString) once rfl rfl
      have annotated := readAnnotations_normal (ann := ann) once (by cases ann <;> rfl)
      have h1 := fieldAs_normal (k := "representation") once rfl (readRep m (by omega))
      have h2 := fieldAs_normal (k := "typeParameters") once (by cases ann <;> rfl) (readTps m (by omega))
      have h3 := fieldAs_normal (k := "checks") once (by cases ann <;> rfl) (readChecks m (by omega))
      change readRepresentation (m + 1) (.obj (normal _)) = _
      read_node
      rfl
  | reference ref =>
    refine ⟨1, .reference ref, rfl, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rfl
  | suspend ann checks thunk =>
    obtain ⟨d, thunk', same, reads⟩ := representation_inverts thunk
    have written : ∀ ann checks (thunk : Representation), (Representation.suspend ann checks thunk).toJson =
        keyword .suspend ann (checks.map Check.toJson) [("thunk", thunk.toJson)] := by
      intro ann checks thunk
      refine Eq.trans (b := .obj ([tagField .suspend] ++ annotationFields ann ++
        [("checks", .arr (checks.map Check.toJson)), ("thunk", thunk.toJson)])) (by written_node) ?_
      rw [keyword, List.append_assoc (_ ++ _) _ _]
      rfl
    refine keyword_inverts (extra := [("thunk", thunk.toJson)]) (written ann checks thunk)
      (by simp only [List.map_cons, List.map_nil]; decide) (fun c _ => check_inverts c)
      ⟨d, fun ann checks => .suspend ann checks thunk', [("thunk", thunk'.toJson)],
        fun ann checks => written ann checks thunk',
        by simp only [List.map_cons, List.map_nil, same], ?_⟩
    intro n hn fs ann checks field tagged annotated checked
    have h1 := field List.mem_cons_self (reads n hn)
    read_node
    rfl
  | null ann checks => plain_node .null, .null, fun c _ => check_inverts c
  | undefined ann checks => plain_node .undefined, .undefined, fun c _ => check_inverts c
  | void ann checks => plain_node .void, .void, fun c _ => check_inverts c
  | never ann checks => plain_node .never, .never, fun c _ => check_inverts c
  | unknown ann checks => plain_node .unknown, .unknown, fun c _ => check_inverts c
  | any ann checks => plain_node .any, .any, fun c _ => check_inverts c
  | string ann checks => plain_node .string, .string, fun c _ => check_inverts c
  | number ann checks => plain_node .number, .number, fun c _ => check_inverts c
  | boolean ann checks => plain_node .boolean, .boolean, fun c _ => check_inverts c
  | bigint ann checks => plain_node .bigint, .bigint, fun c _ => check_inverts c
  | symbol ann checks => plain_node .symbol, .symbol, fun c _ => check_inverts c
  | objectKeyword ann checks => plain_node .objectKeyword, .objectKeyword, fun c _ => check_inverts c
  | literal ann checks value =>
    obtain ⟨d, own, same, reads⟩ := literal_inverts value
    refine keyword_inverts (tag := .literal) (extra := [("literal", literalValue value)]) (by written_node)
      (by simp only [List.map_cons, List.map_nil]; decide) (fun c _ => check_inverts c)
      ⟨d, fun ann checks => .literal ann checks own, [("literal", literalValue own)], by written_node,
        by simp only [List.map_cons, List.map_nil, same], ?_⟩
    intro n hn fs ann checks field tagged annotated checked
    have h1 := field List.mem_cons_self (reads n hn)
    read_node
    rfl
  | uniqueSymbol ann checks key =>
    obtain ⟨d, own, same, reads⟩ := symbol_inverts key
    refine keyword_inverts (tag := .uniqueSymbol) (extra := [("symbol", .str (symbolText key))]) (by written_node)
      (by simp only [List.map_cons, List.map_nil]; decide) (fun c _ => check_inverts c)
      ⟨d, fun ann checks => .uniqueSymbol ann checks own, [("symbol", .str (symbolText own))], by written_node,
        by simp only [List.map_cons, List.map_nil, same], ?_⟩
    intro n hn fs ann checks field tagged annotated checked
    have h1 := field (f := fun j => do readSymbol (← asString j)) List.mem_cons_self (reads n hn)
    read_node
    rfl
  | enum ann checks enums =>
    obtain ⟨d, own, same, reads⟩ := Inverts.array fun e (_ : e ∈ enums) => enumEntry_inverts e
    refine keyword_inverts (tag := .enum) (extra := [("enums", .arr (enums.map fun e => .arr [.str e.name, enumValue e.value]))]) (by written_node)
      (by simp only [List.map_cons, List.map_nil]; decide) (fun c _ => check_inverts c)
      ⟨d, fun ann checks => .enum ann checks own, [("enums", .arr (own.map fun e => .arr [.str e.name, enumValue e.value]))], by written_node,
        by simp only [List.map_cons, List.map_nil, same], ?_⟩
    intro n hn fs ann checks field tagged annotated checked
    have h1 := field List.mem_cons_self (reads n hn)
    read_node
    rfl
  | templateLiteral ann checks parts =>
    obtain ⟨d, own, same, reads⟩ := Inverts.array fun r (_ : r ∈ parts) => representation_inverts r
    refine keyword_inverts (tag := .templateLiteral) (extra := [("parts", .arr (parts.map Representation.toJson))]) (by written_node)
      (by simp only [List.map_cons, List.map_nil]; decide) (fun c _ => check_inverts c)
      ⟨d, fun ann checks => .templateLiteral ann checks own, [("parts", .arr (own.map Representation.toJson))], by written_node,
        by simp only [List.map_cons, List.map_nil, same], ?_⟩
    intro n hn fs ann checks field tagged annotated checked
    have h1 := field List.mem_cons_self (reads n hn)
    read_node
    rfl
  | arrays ann checks elements rest =>
    obtain ⟨d, one, sameOne, readOne⟩ := Inverts.array fun e (member : e ∈ elements) =>
      have := element_smaller member
      element_inverts (representation_inverts e.type)
    obtain ⟨d', two, sameTwo, readTwo⟩ := Inverts.array fun r (_ : r ∈ rest) => representation_inverts r
    refine keyword_inverts (tag := .arrays) (extra := [("elements", .arr (elements.map fun e => element (e.map Representation.toJson))), ("rest", .arr (rest.map Representation.toJson))]) (by written_parts)
      (by simp only [List.map_cons, List.map_nil]; decide) (fun c _ => check_inverts c)
      ⟨max d d', fun ann checks => .arrays ann checks one two, [("elements", .arr (one.map fun e => element (e.map Representation.toJson))), ("rest", .arr (two.map Representation.toJson))], by written_parts,
        by simp only [List.map_cons, List.map_nil, sameOne, sameTwo], ?_⟩
    intro n hn fs ann checks field tagged annotated checked
    have h1 := field List.mem_cons_self (readOne n (by omega))
    have h2 := field (List.mem_cons_of_mem _ List.mem_cons_self) (readTwo n (by omega))
    read_node
    rfl
  | objects ann checks properties indexes =>
    obtain ⟨d, one, sameOne, readOne⟩ := Inverts.array fun p (member : p ∈ properties) =>
      have := property_smaller member
      property_inverts (representation_inverts p.type)
    obtain ⟨d', two, sameTwo, readTwo⟩ := Inverts.array fun i (member : i ∈ indexes) =>
      have := index_smaller member
      index_inverts (representation_inverts i.parameter) (representation_inverts i.type)
    refine keyword_inverts (tag := .objects) (extra := [("propertySignatures", .arr (properties.map fun p => property (p.map Representation.toJson))), ("indexSignatures", .arr (indexes.map fun i => index (i.map Representation.toJson)))]) (by written_parts)
      (by simp only [List.map_cons, List.map_nil]; decide) (fun c _ => check_inverts c)
      ⟨max d d', fun ann checks => .objects ann checks one two, [("propertySignatures", .arr (one.map fun p => property (p.map Representation.toJson))), ("indexSignatures", .arr (two.map fun i => index (i.map Representation.toJson)))], by written_parts,
        by simp only [List.map_cons, List.map_nil, sameOne, sameTwo], ?_⟩
    intro n hn fs ann checks field tagged annotated checked
    have h1 := field List.mem_cons_self (readOne n (by omega))
    have h2 := field (List.mem_cons_of_mem _ List.mem_cons_self) (readTwo n (by omega))
    read_node
    rfl
  | union ann checks types mode =>
    obtain ⟨d, one, sameOne, readOne⟩ := Inverts.array fun r (_ : r ∈ types) => representation_inverts r
    obtain ⟨d', two, sameTwo, readTwo⟩ := mode_inverts mode
    refine keyword_inverts (tag := .union) (extra := [("types", .arr (types.map Representation.toJson)), ("mode", .str mode.modeName)]) (by written_node)
      (by simp only [List.map_cons, List.map_nil]; decide) (fun c _ => check_inverts c)
      ⟨max d d', fun ann checks => .union ann checks one two, [("types", .arr (one.map Representation.toJson)), ("mode", .str two.modeName)], by written_node,
        by simp only [List.map_cons, List.map_nil, sameOne, sameTwo], ?_⟩
    intro n hn fs ann checks field tagged annotated checked
    have h1 := field List.mem_cons_self (readOne n (by omega))
    have h2 := field (f := fun j => do readMode (← asString j)) (List.mem_cons_of_mem _ List.mem_cons_self) (readTwo n (by omega))
    read_node
    rfl
termination_by sizeOf r


/-- The reader inverts the writer at every check. -/
theorem check_inverts (c : Check) : Inverts readCheck Check.toJson c := by
  cases c with
  | filter representation ann aborted =>
    obtain ⟨d, rep', sameRep, readRep⟩ := checkAnnotation_inverts (a := representation)
      fun r (_ : sizeOf r < sizeOf representation) => representation_inverts r
    have written : ∀ rep ann aborted, (Check.filter rep ann aborted).toJson =
        .obj ([checkTagField .filter, ("representation", checkAnnotation (rep.map Representation.toJson))] ++
          annotationFields ann ++ [("aborted", .bool aborted)]) := by written_check
    have once : (([checkTagField .filter,
        ("representation", checkAnnotation (representation.map Representation.toJson))] ++
        annotationFields ann ++ [("aborted", Json.bool aborted)]).map Prod.fst).Nodup := by distinct_keys ann
    refine ⟨d + 1, .filter rep' (normalBag ann) aborted, ?_, fun n hn => ?_⟩
    · rw [written, written]
      refine normJ_obj_congr ?_
      simp only [List.map_append, List.map_cons, List.map_nil, annotationFields_normal, sameRep]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [written, normJ_obj]
      have tagged := fieldAs_normal (k := "_tag") (f := asString) once rfl rfl
      have annotated := readAnnotations_normal (ann := ann) once (by cases ann <;> rfl)
      have h1 := fieldAs_normal (k := "representation") once rfl (readRep m (by omega))
      have h2 := fieldAs_normal (k := "aborted") (f := asBool) once (by cases ann <;> rfl) rfl
      change readCheck (m + 1) (.obj (normal _)) = _
      read_check
      rfl
  | filterGroup representation ann checks =>
    obtain ⟨d, checks', sameChecks, readChecks⟩ := Inverts.array fun c (_ : c ∈ checks) => check_inverts c
    cases representation with
    | none =>
      have written : ∀ ann checks, (Check.filterGroup none ann checks).toJson =
          .obj ([checkTagField .filterGroup] ++ annotationFields ann ++
            [("checks", .arr (checks.map Check.toJson))]) := by written_check
      have once : (([checkTagField .filterGroup] ++ annotationFields ann ++
          [("checks", Json.arr (checks.map Check.toJson))]).map Prod.fst).Nodup := by distinct_keys ann
      refine ⟨d + 1, .filterGroup none (normalBag ann) checks', ?_, fun n hn => ?_⟩
      · rw [written, written]
        refine normJ_obj_congr ?_
        simp only [List.map_append, List.map_cons, List.map_nil, annotationFields_normal, sameChecks]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [written, normJ_obj]
        have tagged := fieldAs_normal (k := "_tag") (f := asString) once rfl rfl
        have annotated := readAnnotations_normal (ann := ann) once (by cases ann <;> rfl)
        have h1 := fieldAs_normal (k := "checks") once (by cases ann <;> rfl) (readChecks m (by omega))
        have h2 := optionalAs_absent (k := "representation")
          (f := readCheckAnnotation (readRepresentation m)) once (by cases ann <;> rfl)
        change readCheck (m + 1) (.obj (normal _)) = _
        read_check
        rfl
    | some a =>
      obtain ⟨d', rep', sameRep, readRep⟩ := checkAnnotation_inverts (a := a)
        fun r (_ : sizeOf r < sizeOf a) => representation_inverts r
      have written : ∀ rep ann checks, (Check.filterGroup (some rep) ann checks).toJson =
          .obj ([checkTagField .filterGroup, ("representation", checkAnnotation (rep.map Representation.toJson))] ++
            annotationFields ann ++ [("checks", .arr (checks.map Check.toJson))]) := by written_check
      have once : (([checkTagField .filterGroup,
          ("representation", checkAnnotation (a.map Representation.toJson))] ++ annotationFields ann ++
          [("checks", Json.arr (checks.map Check.toJson))]).map Prod.fst).Nodup := by distinct_keys ann
      refine ⟨max d d' + 1, .filterGroup (some rep') (normalBag ann) checks', ?_, fun n hn => ?_⟩
      · rw [written, written]
        refine normJ_obj_congr ?_
        simp only [List.map_append, List.map_cons, List.map_nil, annotationFields_normal, sameChecks, sameRep]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [written, normJ_obj]
        have tagged := fieldAs_normal (k := "_tag") (f := asString) once rfl rfl
        have annotated := readAnnotations_normal (ann := ann) once (by cases ann <;> rfl)
        have h1 := fieldAs_normal (k := "checks") once (by cases ann <;> rfl) (readChecks m (by omega))
        have h2 := optionalAs_present (k := "representation") once rfl (readRep m (by omega))
        change readCheck (m + 1) (.obj (normal _)) = _
        read_check
        rfl
termination_by sizeOf c
end

/-! ## Documents -/

/-- A references table reads back: the reader meets the entries in key order. -/
theorem references_inverts (refs : List ReferenceEntry) :
    Inverts (fun n => readReferences (readRepresentation n)) referencesJson refs := by
  have each : ∀ entries : List (String × Json),
      (∀ e ∈ entries, ∃ r : Representation, e.2 = normJ r.toJson) →
      ∃ depth, ∃ refs' : List ReferenceEntry,
        refs'.map (fun e => (e.key, normJ e.representation.toJson)) = entries ∧
        ∀ n, depth ≤ n → readReferences (readRepresentation n) (.obj entries) = .ok refs' := by
    intro entries
    induction entries with
    | nil => exact fun _ => ⟨0, [], rfl, fun _ _ => rfl⟩
    | cons e entries ih =>
      intro images
      obtain ⟨r, image⟩ := images e List.mem_cons_self
      obtain ⟨d, r', same, reads⟩ := representation_inverts r
      obtain ⟨d', refs', sames, readss⟩ := ih fun e he => images e (List.mem_cons_of_mem _ he)
      refine ⟨max d d', ⟨e.1, r'⟩ :: refs', by simp only [List.map_cons, sames, same, ← image], fun n hn => ?_⟩
      have first := reads n (by omega)
      have later := readss n (by omega)
      rw [← image] at first
      simp only [readReferences, asObject, pure_bind] at later
      simp only [readReferences, asObject, pure_bind, List.mapM_cons, first, later]
      rfl
  have form : normJ (referencesJson refs) = .obj (normal (refs.map fun e => (e.key, e.representation.toJson))) :=
    normJ_obj _
  obtain ⟨d, refs', same, reads⟩ := each _ (fun e he => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ((sortE_perm _).mem_iff.mp he)
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨q.representation, rfl⟩ : ∀ e ∈ normal (refs.map fun e => (e.key, e.representation.toJson)), _)
  refine ⟨d, refs', ?_, fun n hn => by rw [form]; exact reads n hn⟩
  rw [form, referencesJson, normJ_obj, List.map_map]
  exact congrArg Json.obj ((congrArg sortE same).trans (sortE_of_sorted (sortE_sorted _)))

/-- **The reader inverts the writer at every document.** -/
theorem document_inverts (d : Document) : Inverts readDocument Document.toJson d := by
  obtain ⟨representation, references⟩ := d
  obtain ⟨d, r', same, reads⟩ := representation_inverts representation
  obtain ⟨d', refs', sames, readss⟩ := references_inverts references
  have once : (([("representation", representation.toJson), ("references", referencesJson references)] :
      List (String × Json)).map Prod.fst).Nodup := by simp only [List.map_cons, List.map_nil]; decide
  refine ⟨max d d', ⟨r', refs'⟩, normJ_obj_congr ?_, fun n hn => ?_⟩
  · simp only [List.map_cons, List.map_nil, same, sames]
  · rw [show normJ (Document.toJson ⟨representation, references⟩) = .obj (normal _) from normJ_obj _]
    simp only [readDocument, asObject, pure_bind,
      fieldAs_normal (k := "representation") once rfl (reads n (by omega)),
      fieldAs_normal (k := "references") once rfl (readss n (by omega))]
    rfl

/-- **The reader inverts the writer at every multi-document.** -/
theorem multiDocument_inverts (d : MultiDocument) : Inverts readMultiDocument MultiDocument.toJson d := by
  obtain ⟨representations, references⟩ := d
  obtain ⟨d, rs', same, reads⟩ := Inverts.array fun r (_ : r ∈ representations) => representation_inverts r
  obtain ⟨d', refs', sames, readss⟩ := references_inverts references
  have once : (([("representations", .arr (representations.map Representation.toJson)),
      ("references", referencesJson references)] : List (String × Json)).map Prod.fst).Nodup := by
    simp only [List.map_cons, List.map_nil]; decide
  refine ⟨max d d', ⟨rs', refs'⟩, normJ_obj_congr ?_, fun n hn => ?_⟩
  · simp only [List.map_cons, List.map_nil, sames]
    rw [show normJ (.arr (rs'.map Representation.toJson)) = _ from same]
  · rw [show normJ (MultiDocument.toJson ⟨representations, references⟩) = .obj (normal _) from normJ_obj _]
    simp only [readMultiDocument, asObject, pure_bind,
      fieldAs_normal (k := "representations") once rfl (reads n (by omega)),
      fieldAs_normal (k := "references") once rfl (readss n (by omega))]
    rfl

/-! ## Completeness -/

/-- **The reader inverts the writer at some bound.** Placement: concept `exact-codecs`, R3, a step of
the claim `document-json-complete`; its consumer is `ofJson_complete`. -/
@[semantics "exact-codecs" (requirement := R3)]
theorem ofJson_image (r : Representation) :
    ∃ fuel r', readRepresentation fuel (normJ r.toJson) = .ok r' ∧
      normJ r'.toJson = normJ r.toJson := by
  obtain ⟨depth, r', same, reads⟩ := representation_inverts r
  exact ⟨depth, r', reads depth (Nat.le_refl _), same⟩

/-- What inverts the writer is admitted by the guard, from any JSON with the image's normal form. -/
theorem Inverts.admitted {α : Type} {read : Nat → Json → Read α} {write : α → Json} {a : α}
    (inverts : Inverts read write a) {j : Json} (h : normJ j = normJ (write a)) :
    ∃ fuel a', Reencode.guard normJ write (read fuel) notTheImage j = .ok a' ∧
      normJ j = normJ (write a') := by
  obtain ⟨depth, a', same, reads⟩ := inverts
  refine ⟨depth, a', ?_, h.trans same.symm⟩
  rw [Reencode.guard_congr h]
  exact Reencode.guard_image (reads depth (Nat.le_refl _)) same

/-- **The reader is complete against the writer's image** (claim `document-json-complete`): a JSON
value with a writer image's normal form is admitted at some bound, and what it answers has that
normal form. Consumer: slice A2's comparison of the rows' types with rc.112's documents. -/
@[semantics "exact-codecs" (requirement := R3)]
theorem ofJson_complete {j : Json} {r : Representation} (h : normJ j = normJ r.toJson) :
    ∃ fuel r', Reencode.guard normJ Representation.toJson (readRepresentation fuel) notTheImage j
        = .ok r' ∧ normJ j = normJ r'.toJson := (representation_inverts r).admitted h

/-- **The document reader is complete against the writer's image**, its references table included. A
part of the claim `document-json-complete`: Effect writes documents, and a bare representation
only inside one. -/
@[semantics "exact-codecs" (requirement := R3)]
theorem document_complete {j : Json} {d : Document} (h : normJ j = normJ d.toJson) :
    ∃ fuel d', Reencode.guard normJ Document.toJson (readDocument fuel) notTheImage j = .ok d' ∧
      normJ j = normJ d'.toJson := (document_inverts d).admitted h

/-- **The multi-document reader is complete against the writer's image.** A part of the claim
`document-json-complete`. -/
@[semantics "exact-codecs" (requirement := R3)]
theorem multiDocument_complete {j : Json} {d : MultiDocument} (h : normJ j = normJ d.toJson) :
    ∃ fuel d', Reencode.guard normJ MultiDocument.toJson (readMultiDocument fuel) notTheImage j
        = .ok d' ∧ normJ j = normJ d'.toJson := (multiDocument_inverts d).admitted h

end Effect4.Schema.DocumentJson
