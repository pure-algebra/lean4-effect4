import Effect4.Laws.Program.MemberAtoms
import Effect4.Laws.Program.MemberTables
import Effect4.Program.Record
import Effect4.Laws.Data.ListRel

/-!
# The record operations at members

A field read, an update and a tag test, given members, answer members: `Record.get`, `Record.set`
and the tag arms, at every lawful reading. The proofs read a declared name through its head members.

Placement (`AGENTS.md`, five points):

1. Concept `store-typing` (concept 1 of `docs/core/semantics.md`).
2. Question: a step of term soundness. The consumer is `evalTerm_answers`
   (`Laws/Program/Typed.lean`).
3. Reach: every record value and target type, at every lawful reading and table within it.
4. Does not establish: anything of a printed record, or of a host's.
5. Unlocks: one term theorem for the shape check and for the world.
-/

set_option autoImplicit false

namespace Effect4.Program
open Effect4 Effect4.Machine Effect4.Program.Typed

/-- A field's membership predicate. -/
abbrev fieldMember (r : Reading) (c : Bool × Ty) : Bool × (Val → Prop) :=
    (c.1, fun x => MemberAt r x c.2)

/-- Fitting argument lists stay paired with their supplied names. -/
theorem zipNames_fits {r : Reading} {values : List Val} {types : List Ty}
    (hfit : FitsWith (MemberAt r) values types) :
    ∀ (names : List String) (arguments : List (String × Ty)),
      Record.zipNames names types = some arguments →
      ∃ es, Record.zipNames names values = some es ∧
        ListRel (fun e a => e.1 = a.1 ∧ MemberAt r e.2 a.2) es arguments := by
  induction hfit with
  | nil =>
    intro names arguments h
    cases names with
    | nil => cases h; exact ⟨[], rfl, .nil⟩
    | cons n ns => cases h
  | cons hv _ ih =>
    intro names arguments h
    cases names with
    | nil => cases h
    | cons n names =>
      obtain ⟨args, hargs, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨es, hes, hrel⟩ := ih names args hargs
      refine ⟨(n, _) :: es, ?_, .cons ⟨rfl, hv⟩ hrel⟩
      simp only [Record.zipNames, hes, Option.map_some]

/-- Paired fitting values and argument types give matching named lookups. -/
theorem firstOf_fits {r : Reading} {es : List (String × Val)} {arguments : List (String × Ty)}
    (hrel : ListRel (fun e a => e.1 = a.1 ∧ MemberAt r e.2 a.2) es arguments) (name : String) :
    match Field.firstOf name es, Field.firstOf name arguments with
    | none, none => True
    | some value, some type => MemberAt r value type
    | _, _ => False := by
  induction hrel with
  | nil => trivial
  | @cons e a es arguments hhead _ ih =>
    by_cases hn : a.1 = name
    · simpa only [Field.firstOf, hhead.1, ite_eq_left hn] using hhead.2
    · simpa only [Field.firstOf, hhead.1, ite_eq_right hn] using ih

/-- Every construction the record check admits under a table returns a value fitting its checked
record type, at a table within the reading's. -/
theorem record_buildIn_fits {r : Reading} (law : r.Lawful) {decls : TyDecls}
    (hw : decls.Within r.types)
    {fields : List (String × Bool × Ty)} {names : List String} {types : List Ty}
    {values : List Val} {answer : Ty}
    (hcheck : Program.Record.checkIn decls fields names types = some answer)
    (hfit : FitsWith (MemberAt r) values types) :
    ∃ value, Record.build names values = some value ∧ MemberAt r value answer := by
  cases hargs : Record.zipNames names types with
  | none =>
    simp only [Program.Record.checkIn, hargs, Option.bind_eq_bind, Option.bind_none] at hcheck
    cases hcheck
  | some arguments =>
    simp only [Program.Record.checkIn, hargs, Option.bind_eq_bind, Option.bind_some] at hcheck
    split at hcheck
    next hchecks =>
      cases hcheck
      obtain ⟨es, hes, hrel⟩ := zipNames_fits hfit names arguments hargs
      have hargsNames := (zipNames_columns names types arguments hargs).1
      have hesNames := (zipNames_columns names values es hes).1
      have hall := Bool.and_eq_true_iff.mp hchecks.2.2
      have hsubsetRaw : es.map Prod.fst ⊆ fields.map Prod.fst := by
        intro name hname
        rw [hesNames, ← hargsNames] at hname
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hname
        have hadmitted := List.all_eq_true.mp hall.1 a ha
        cases hf : Field.firstOf a.1 fields with
        | none => simp only [hf, Option.isSome_none, Bool.false_eq_true] at hadmitted
        | some field => exact List.mem_map.mpr ⟨(a.1, field), Field.firstOf_mem hf, rfl⟩
      let canonical := Field.canonBy Field.bytesKey es
      let predicates := (Ty.canon fields).map (fun q => (q.1, fieldMember r q.2))
      have hsorted : Field.Ascending Field.bytesKey predicates :=
        Field.ascending_map (fieldMember r) (Field.canonBy_ascending fields)
      have hcanonical : Field.Ascending Field.bytesKey canonical := Field.canonBy_ascending es
      have hsubset : canonical.map Prod.fst ⊆ predicates.map Prod.fst := by
        intro name hname
        have hraw : name ∈ es.map Prod.fst :=
          (Field.mem_names_canonBy Field.bytesKey_injective es name).mp hname
        have hf : name ∈ (Ty.canon fields).map Prod.fst :=
          (Field.mem_names_canonBy Field.bytesKey_injective fields name).mpr (hsubsetRaw hraw)
        simpa only [predicates, List.map_map, Function.comp_def] using hf
      have hlookup : ∀ q ∈ predicates, match Field.firstOf q.1 canonical with
          | none => q.2.1 = true
          | some value => q.2.2 value := by
        intro q hq
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
        have hfield := List.all_eq_true.mp hall.2 f (Field.mem_canonBy hf)
        have hvalues := firstOf_fits hrel f.1
        rw [Field.firstOf_canonBy Field.bytesKey_injective]
        cases ht : Field.firstOf f.1 arguments with
        | none =>
          simp only [ht] at hfield hvalues
          cases hv : Field.firstOf f.1 es with
          | none => exact hfield
          | some value => simp only [hv] at hvalues
        | some type =>
          simp only [ht] at hfield hvalues
          cases hv : Field.firstOf f.1 es with
          | none => simp only [hv] at hvalues
          | some value =>
            simp only [hv] at hvalues
            exact member_fieldAdmitsIn law hw hfield hvalues
      refine ⟨Record.frame canonical, ?_, ?_⟩
      · simp only [Record.build, hes, Option.bind_eq_bind, Option.bind_some,
          ite_eq_left hchecks.2.1, canonical]
      · apply (member_normalize law (.record fields) _).mpr
        apply (fun h => member_record.mpr ⟨_, _, rfl, h⟩)
        exact namedFit_of_sublist_lookup predicates canonical
          (Field.names_nodup_of_ascending hsorted)
          (ascending_names_sublist predicates canonical hsorted hcanonical hsubset) hlookup
    next hchecks => cases hcheck

/-- Membership supplies an actual well-shaped, uniquely named frame to lookup.
The result concerns the existing value, not a replacement witness. -/
theorem record_entries_of_fits {r : Reading} {v : Val} {fields : List (String × Bool × Ty)}
    (hfit : MemberAt r v (.record fields)) :
    ∃ es, Record.entries v = some es ∧
      NamedFit ((Ty.canon fields).map (fun q => (q.1, fieldMember r q.2)))
        (es.map (fun e => .str e.1)) (es.map Prod.snd) := by
  obtain ⟨ns, xs, hparts, hnamed⟩ := member_record.mp hfit
  obtain ⟨es, rfl, rfl⟩ := namedFit_columns _ ns xs hnamed
  have hnd : (((Ty.canon fields).map (fun q => (q.1, fieldMember r q.2))).map Prod.fst).Nodup := by
    simpa only [List.map_map, Function.comp_def] using
      Field.canonBy_names_nodup (key := Field.bytesKey) fields
  have hend := (namedFit_names_sublist _ es hnamed).nodup hnd
  refine ⟨es, ?_, hnamed⟩
  simp only [Record.entries, hparts, Option.bind_eq_bind, Option.bind_some, readColumns_frame,
      ite_eq_left hend]

/-- A declared field's actual lookup either returns its member or proves optional absence.
The term evaluator consumes this bridge for both field-read modes. -/
theorem record_lookup_fits {r : Reading} {v : Val} {fields : List (String × Bool × Ty)}
    {name : String} {optional : Bool} {type : Ty}
    (hfit : MemberAt r v (.record fields))
    (hfield : Field.firstOf name (Ty.canon fields) = some (optional, type)) :
    ∃ result, Record.lookup v name = some result ∧
      match result with
      | none => optional = true
      | some value => MemberAt r value type := by
  obtain ⟨es, hentries, hnamed⟩ := record_entries_of_fits hfit
  have hnd : (((Ty.canon fields).map (fun q => (q.1, fieldMember r q.2))).map Prod.fst).Nodup := by
    simpa only [List.map_map, Function.comp_def] using
      Field.canonBy_names_nodup (key := Field.bytesKey) fields
  have hmem := Field.firstOf_mem hfield
  have hq : (name, optional, fun x => MemberAt r x type) ∈
      (Ty.canon fields).map (fun q => (q.1, fieldMember r q.2)) :=
    List.mem_map.mpr ⟨(name, optional, type), hmem, rfl⟩
  refine ⟨Field.firstOf name es, ?_, namedFit_lookup _ es hnd hnamed _ hq⟩
  simp only [Record.lookup, hentries, Option.map_some]

/-- Required lookup finds the existing fitting field.
This is a value-operation premise for `evalTerm_progress`, not whole-program progress. -/
theorem record_lookup_required {r : Reading} {v : Val} {fields : List (String × Bool × Ty)}
    {name : String} {type : Ty}
    (hfit : MemberAt r v (.record fields))
    (hfield : Field.firstOf name (Ty.canon fields) = some (false, type)) :
    ∃ value, Record.lookup v name = some (some value) ∧ MemberAt r value type := by
  obtain ⟨result, hlookup, hresult⟩ := record_lookup_fits hfit hfield
  cases result with
  | none => exact Bool.noConfusion hresult
  | some value => exact ⟨value, hlookup, hresult⟩

/-- Optional lookup wraps presence, including present `undefined` or an inner empty option. -/
theorem record_lookup_optional {r : Reading} {v : Val} {fields : List (String × Bool × Ty)}
    {name : String} {optional : Bool} {type : Ty}
    (hfit : MemberAt r v (.record fields))
    (hfield : Field.firstOf name (Ty.canon fields) = some (optional, type)) :
    ∃ result, Record.lookup v name = some result ∧ MemberAt r (result.elim .none .some)
        (.option type) := by
  obtain ⟨result, hlookup, hresult⟩ := record_lookup_fits hfit hfield
  refine ⟨result, hlookup, ?_⟩
  cases result with
  | none => exact member_option.mpr (.inl rfl)
  | some value => exact member_option.mpr (.inr ⟨value, rfl, hresult⟩)

/-- The single-record field rule returns the actual fitting read result in either mode. -/
theorem record_fieldOf_fits {r : Reading} {value : Val} {target answer : Ty}
    {optional : Bool} {name : String}
    (htype : Program.Record.fieldOf optional name target = some answer)
    (hfit : MemberAt r value target) :
    ∃ out, Record.read optional value name = some out ∧ MemberAt r out answer := by
  cases target with
  | record fields =>
    cases hf : Field.firstOf name fields with
    | none =>
      simp only [Program.Record.fieldOf, hf, Option.bind_eq_bind, Option.bind_none] at htype
      cases htype
    | some field =>
      obtain ⟨mayBeAbsent, type⟩ := field
      have hcanonical : Field.firstOf name (Ty.canon fields) = some (mayBeAbsent, type) := by
        rw [Field.firstOf_canonBy Field.bytesKey_injective]
        exact hf
      cases optional with
      | true =>
        simp only [Program.Record.fieldOf, hf, Option.bind_eq_bind, Option.bind_some,
          ↓reduceIte, Option.some.injEq] at htype
        subst answer
        obtain ⟨result, hlookup, hresult⟩ := record_lookup_optional hfit hcanonical
        refine ⟨result.elim .none .some, ?_, hresult⟩
        simp only [Record.read, hlookup, Option.bind_eq_bind, Option.bind_some,
          ↓reduceIte]
      | false =>
        cases mayBeAbsent with
        | true =>
          simp only [Program.Record.fieldOf, hf, Option.bind_eq_bind, Option.bind_some,
            Bool.false_eq_true, ↓reduceIte] at htype
          cases htype
        | false =>
          simp only [Program.Record.fieldOf, hf, Option.bind_eq_bind, Option.bind_some,
            Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at htype
          subst answer
          obtain ⟨out, hlookup, hresult⟩ := record_lookup_required hfit hcanonical
          refine ⟨out, ?_, hresult⟩
          simp only [Record.read, hlookup, Option.bind_eq_bind, Option.bind_some,
            Bool.false_eq_true, ↓reduceIte]
  | _ => cases htype

/-- A sorted frame fits a record when its names and all declared lookups fit. -/
theorem record_frame_fits {r : Reading} {fields : List (String × Bool × Ty)}
    {es : List (String × Val)}
    (hsorted : Field.Ascending Field.bytesKey es)
    (hsubset : es.map Prod.fst ⊆ (Ty.canon fields).map Prod.fst)
    (hlookup : ∀ q ∈ Ty.canon fields, match Field.firstOf q.1 es with
      | none => q.2.1 = true
      | some value => MemberAt r value q.2.2) : MemberAt r (Record.frame es) (.record fields) := by
  apply (fun h => member_record.mpr ⟨_, _, rfl, h⟩)
  let predicates := (Ty.canon fields).map (fun q => (q.1, fieldMember r q.2))
  have hps : Field.Ascending Field.bytesKey predicates :=
    Field.ascending_map (fieldMember r) (Field.canonBy_ascending fields)
  apply namedFit_of_sublist_lookup predicates es (Field.names_nodup_of_ascending hps)
  · apply ascending_names_sublist predicates es hps hsorted
    simpa only [predicates, List.map_map, Function.comp_def] using hsubset
  · intro q hq
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
    exact hlookup f hf

/-- Overwrite returns a fitting record with the replacement field required at its new type.
No subtype relation to the input record is asserted. -/
theorem record_set_fits {r : Reading} (law : r.Lawful) {value replacement : Val}
    {fields : List (String × Bool × Ty)} {name : String} {replacementType : Ty}
    (hfit : MemberAt r value (.record fields))
    (hreplacement : MemberAt r replacement replacementType) :
    ∃ out, Record.set value name replacement = some out ∧
      MemberAt r out (Ty.record ((name, false, replacementType) ::
        fields.filter (fun q => decide (q.1 ≠ name)))).normalize := by
  obtain ⟨es, hentries, hnamed⟩ := record_entries_of_fits hfit
  let outputFields := (name, false, replacementType) :: fields.filter (fun q => decide (q.1 ≠ name))
  let outputEntries := Field.canonBy Field.bytesKey ((name, replacement) :: es)
  have hsubsetOld : es.map Prod.fst ⊆ (Ty.canon fields).map Prod.fst := by
    have hsub := (namedFit_names_sublist _ es hnamed).subset
    simpa only [List.map_map, Function.comp_def] using hsub
  refine ⟨Record.frame outputEntries, ?_, ?_⟩
  · simp only [Record.set, hentries, Option.bind_eq_bind, Option.bind_some, outputEntries]
  · apply (member_normalize law (.record outputFields) _).mpr
    apply record_frame_fits (Field.canonBy_ascending _)
    · intro n hn
      apply (Field.mem_names_canonBy Field.bytesKey_injective outputFields n).mpr
      have hraw := (Field.mem_names_canonBy Field.bytesKey_injective ((name, replacement) :: es)
          n).mp hn
      rcases List.mem_cons.mp hraw with rfl | hraw
      · exact List.mem_cons_self
      · by_cases hne : n = name
        · subst n
          exact List.mem_cons_self
        · obtain ⟨q, hq, hqn⟩ := List.mem_map.mp (hsubsetOld hraw)
          apply List.mem_cons_of_mem
          refine List.mem_map.mpr ⟨q, ?_, hqn⟩
          exact List.mem_filter.mpr ⟨Field.mem_canonBy hq,
            decide_eq_true (fun h => hne (hqn.symm.trans h))⟩
    · intro q hq
      have hqlookup := Field.firstOf_of_nodup (Field.canonBy_names_nodup outputFields) hq
      rw [Field.firstOf_canonBy Field.bytesKey_injective] at hqlookup
      change Field.firstOf q.1 ((name, false, replacementType) ::
        fields.filter (fun q => decide (q.1 ≠ name))) = some q.2 at hqlookup
      change match Field.firstOf q.1 (Field.canonBy Field.bytesKey ((name, replacement) :: es)) with
        | none => q.2.1 = true
        | some value => MemberAt r value q.2.2
      rw [Field.firstOf_canonBy Field.bytesKey_injective]
      by_cases hn : name = q.1
      · simp only [Field.firstOf, ite_eq_left hn, Option.some.injEq] at hqlookup
        simp only [Field.firstOf, ite_eq_left hn, ← hqlookup]
        exact hreplacement
      · simp only [Field.firstOf, ite_eq_right hn, firstOf_filter_other name q.1 hn] at hqlookup
        have hfield : Field.firstOf q.1 (Ty.canon fields) = some q.2 := by
          rw [Field.firstOf_canonBy Field.bytesKey_injective]
          exact hqlookup
        obtain ⟨result, hlookup, hresult⟩ := record_lookup_fits hfit hfield
        simp only [Record.lookup, hentries, Option.map_some, Option.some.injEq] at hlookup
        simp only [Field.firstOf, ite_eq_right hn, hlookup]
        exact hresult

/-- The record-only overwrite rule returns the actual fitting value. -/
theorem record_setOf_fits {r : Reading} (law : r.Lawful) {value replacement : Val}
    {target answer replacementType : Ty}
    {name : String}
    (htype : Program.Record.setOf name replacementType target = some answer)
    (hfit : MemberAt r value target) (hreplacement : MemberAt r replacement replacementType) :
    ∃ out, Record.set value name replacement = some out ∧ MemberAt r out answer := by
  cases target with
  | record fields =>
    cases htype
    exact record_set_fits law hfit hreplacement
  | _ => cases htype

/-- The field read under a table within the reading's answers a member. -/
theorem record_fieldTypeIn_answers {r : Reading} (law : r.Lawful) {decls : TyDecls}
    (hw : decls.Within r.types) {value : Val} {target answer : Ty} {optional : Bool} {name : String}
    (htype : Program.Record.fieldTypeIn decls optional target name = some answer)
    (hfit : MemberAt r value target) : Answers r (Record.read optional value name) answer :=
  member_liftIn_transfer law hw (P := fun v a => Answers r (Record.read optional v name) a)
    (fun a b => .mono fun _ => .join_left law a b) (fun a b => .mono fun _ => .join_right law a b)
    (fun _ typed fit => record_fieldOf_fits typed fit) htype hfit

/-- The update under a table within the reading's answers a member. -/
theorem record_setTypeIn_answers {r : Reading} (law : r.Lawful) {decls : TyDecls}
    (hw : decls.Within r.types) {value replacement : Val} {target answer replacementType : Ty}
    {name : String}
        (htype : Program.Record.setTypeIn decls target name replacementType = some answer)
    (hfit : MemberAt r value target) (hreplacement : MemberAt r replacement replacementType) :
    Answers r (Record.set value name replacement) answer :=
  member_liftIn_transfer law hw (P := fun v a => Answers r (Record.set v name replacement) a)
    (fun a b => .mono fun _ => .join_left law a b) (fun a b => .mono fun _ => .join_right law a b)
    (fun _ typed fit => record_setOf_fits law typed fit hreplacement) htype hfit

end Effect4.Program
