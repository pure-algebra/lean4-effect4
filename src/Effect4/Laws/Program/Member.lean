import Effect4.Program.TyDecls
import Effect4.Laws.Program.Admits
import Effect4.Laws.Program.TypeAlgebra
import Effect4.Laws.Auto.Semantics

/-!
# Membership of a value in a type: one judgment

`MemberAt r v t` says that the value `v` is a member of the type `t`, as the membership reading `r`
sees it. The shape is the checker's own step (`Val.obligations`,
`src/Effect4/Program/TyDecls.lean`). A membership reading (`Reading`) holds the declaration table,
the machine's allocation table, and one capability condition. The condition is asked at the seven
capability heads alone. Both words are in the dictionary (`docs/core/controlled-english.md`).

The two proof judgments are readings of it. `MemberIn` asks nothing there. `Typed.Fits` asks for
declared handles and services, for live handles, and for an exit without a machine defect
(`Typed.Capability`).

`Effect4.Program.Member` is another name. It is the namespace of the rules on one union member
(`Member.list`, `Member.fiber`, `src/Effect4/Program/Typing/Rules.lean`).

So a law of membership has one proof. `MemberAt.map` is every change of what is read: a later world,
a longer allocation table, a larger table of names. `MemberAt.congrOver` is every change of a type
under its head: subtyping, normalization, a template's bindings. `Reading.Lawful` is what a
condition owes for the order, the atoms and the terms.

Placement (`AGENTS.md`, five points), shared by the declarations below:

1. Concept `store-typing` (concept 1 of `docs/core/semantics.md`).
2. Question: steps of the claims `fits-mono`, `fits-subn`, `fits-normalize` and the claims of
   `MemberIn`. The judgment is no claim of its own.
3. Reach: every value, type, declaration table, allocation table and condition.
4. Does not establish: the checks that a program runs. `Val.hasTyIn` decides the shape reading
   (`hasTyIn_iff`), and the codec's admission and the reply's admission are other judgments
   (`docs/core/controlled-english.md` §4).
5. Unlocks: one theorem over the atom table and one for terms, at every lawful reading.
-/

set_option autoImplicit false

namespace Effect4.Program
open Effect4 Effect4.Machine

/-! ## The step at a longer allocation table -/

/-- A step asks the same questions at a larger allocation table: only a leaf reads the table,
through `Val.hasTy` (`hasTy_mono`). A step of `memberIn_mono`. -/
theorem Val.obligations_mono {v : Val} {t : Ty} {a b : List String} (ext : Extends a b)
    {ps : List (Val × Ty)} (h : Val.obligations v t a = some ps) :
    Val.obligations v t b = some ps := by
  have hleaf : ∀ {u : Ty}, Val.obligations v u a = (if Val.hasTy v u a then some [] else none) →
      Val.obligations v u b = (if Val.hasTy v u b then some [] else none) →
      Val.obligations v u a = some ps → Val.obligations v u b = some ps := by
    intro u ha hb h
    rw [ha] at h
    rw [hb]
    cases hv : Val.hasTy v u a with
    | true =>
      rw [hv, ite_eq_left rfl] at h
      rw [ite_eq_left (hasTy_mono u v a b ext hv)]
      exact h
    | false =>
      rw [hv] at h
      cases h
  cases t
  case option | list | prod | except | exitOf | causeOf | union | record | map | tuple => exact h
  all_goals exact hleaf rfl rfl h

/-! ## The judgment -/

/-- **A membership reading**: what the membership judgment reads besides the value and the type. It
holds the application's declaration table, the machine's allocation table, and the capability
condition. The condition is asked at the seven capability heads. Six are the types whose members are
handles, or can hold handles unseen. The seventh is the exit type, whose failure carries a cause. -/
structure Reading where
  types : TyDecls
  allocated : List String
  capability : Val → Ty → Prop

/-- What a reading asks at a head beside the value's shape. Only the seven capability heads ask. -/
def Reading.asks (r : Reading) (v : Val) : Ty → Prop
  | .handle n => r.capability v (.handle n)
  | .fiberOf a e => r.capability v (.fiberOf a e)
  | .refOf a => r.capability v (.refOf a)
  | .deferredOf a e => r.capability v (.deferredOf a e)
  | .contextOf keys => r.capability v (.contextOf keys)
  | .unknown => r.capability v .unknown
  | .exitOf a e => r.capability v (.exitOf a e)
  | _ => True

/-- **Membership**: the least relation closed under four rules. The shape is the checker's own step
(`Val.obligations`), and the reading's condition is asked at the head. -/
inductive MemberAt (r : Reading) : Val → Ty → Prop
  /-- A member of a union's left side is a member of the union. -/
  | left {v : Val} {a b : Ty} : MemberAt r v a → MemberAt r v (.union a b)
  /-- A member of a union's right side is a member of the union. -/
  | right {v : Val} {a b : Ty} : MemberAt r v b → MemberAt r v (.union a b)
  /-- A member of a declared name's body is a member of every reference to the name. -/
  | unfold {v : Val} {t : Ty} {name : String} {body : Ty} :
      r.types.unfold? t = some (name, body) → MemberAt r v body → MemberAt r v t
  /-- A value whose shape fits a head, with every question of the step answered. -/
  | step {v : Val} {t : Ty} {ps : List (Val × Ty)} :
      r.types.unfold? t = none → Val.obligations v t r.allocated = some ps →
      (∀ p ∈ ps, MemberAt r p.1 p.2) → r.asks v t → MemberAt r v t

theorem Reading.asks_mono {r s : Reading}
    (capability : ∀ v t, r.capability v t → s.capability v t) {v : Val} {t : Ty} (h : r.asks v t) :
    s.asks v t := by
  cases t
  case handle | fiberOf | refOf | deferredOf | contextOf | unknown | exitOf =>
    exact capability _ _ h
  all_goals trivial

/-- **A table within another**: each name it declares, the other declares at the same body. -/
def TyDecls.Within (decls outer : TyDecls) : Prop :=
  ∀ name body, decls.body? name = some body → outer.body? name = some body

/-- The empty table is within every table. -/
theorem TyDecls.within_nil (outer : TyDecls) :
    TyDecls.Within [] outer :=
  fun _ _ h => by cases h

/-- A table is within itself. -/
theorem TyDecls.within_refl (decls : TyDecls) : decls.Within decls :=
  fun _ _ h => h

/-- An empty table is within every table. -/
theorem TyDecls.within_of_nil {decls outer : TyDecls} (h : decls = []) :
    decls.Within outer :=
  h ▸ TyDecls.within_nil outer

/-- A table equal to the world's is within it. -/
theorem TyDecls.within_of_eq {decls outer : TyDecls} (h : decls = outer) :
    decls.Within outer :=
  h ▸ TyDecls.within_refl decls

/-- An unfolding under a table is an unfolding under every table it is within. -/
theorem TyDecls.Within.unfold? {decls outer : TyDecls}
    (hw : decls.Within outer) {t : Ty} {name : String} {body : Ty}
        (hu : decls.unfold? t = some (name, body)) :
    outer.unfold? t = some (name, body) := by
  obtain ⟨n, args, rfl⟩ := TyDecls.ref_of_unfold? hu
  have hb := TyDecls.body?_of_unfold? hu
  have hn : n = name := by
    simp only [TyDecls.unfold?, Ty.refName?, Option.bind_some, Option.map_eq_some_iff] at hu
    obtain ⟨_, _, he⟩ := hu
    exact (Prod.mk.inj he).1
  subst hn
  simp only [TyDecls.unfold?, Ty.refName?, Option.bind_some, hw _ _ hb, Option.map_some]

/-- **Membership is monotone in what it reads**: a longer allocation table, a weaker condition. -/
theorem MemberAt.map {r s : Reading} {v : Val} {t : Ty} (h : MemberAt r v t)
    (types : r.types.Within s.types) (ext : Extends r.allocated s.allocated)
    (capability : ∀ v t, r.capability v t → s.capability v t) : MemberAt s v t := by
  induction h with
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | unfold hu _ ih => exact .unfold (types.unfold? hu) ih
  | @step v t _ _ ho _ hn ih =>
    refine .step ?_ (Val.obligations_mono ext ho) ih (Reading.asks_mono capability hn)
    cases hs : s.types.unfold? t with
    | none => rfl
    | some _ =>
      obtain ⟨_, _, rfl⟩ := TyDecls.ref_of_unfold? hs
      cases ho

/-! ## Reading the rules backwards -/

theorem member_never {r : Reading} {v : Val} : ¬ MemberAt r v .never := by
  intro h
  cases h with
  | unfold hu _ => cases hu
  | step _ ho _ _ => cases ho

theorem member_union {r : Reading} {v : Val} {a b : Ty} :
    MemberAt r v (.union a b) ↔ MemberAt r v a ∨ MemberAt r v b := by
  refine ⟨fun h => ?_, fun h => h.elim .left .right⟩
  cases h with
  | left h => exact .inl h
  | right h => exact .inr h
  | unfold hu _ => cases hu
  | step _ ho _ _ => cases ho

/-- **The iso-recursive unfolding**: a declared reference has its body's members. -/
theorem member_unfold {r : Reading} {v : Val} {t : Ty} {name : String} {body : Ty}
    (hu : r.types.unfold? t = some (name, body)) : MemberAt r v t ↔ MemberAt r v body := by
  refine ⟨fun h => ?_, .unfold hu⟩
  cases h with
  | left _ => cases hu
  | right _ => cases hu
  | unfold hu' hb =>
    rw [hu] at hu'
    cases hu'
    exact hb
  | step hu' _ _ _ =>
    rw [hu] at hu'
    cases hu'

/-- A head that is no reference and no union has exactly its step's members. -/
theorem member_step {r : Reading} {v : Val} {t : Ty} (hr : t.refName? = none)
    (hm : t.isMember = true) :
    MemberAt r v t ↔ (∃ ps, Val.obligations v t r.allocated = some ps ∧
      ∀ p ∈ ps, MemberAt r p.1 p.2) ∧ r.asks v t := by
  have hu : r.types.unfold? t = none := by
    unfold TyDecls.unfold?
    rw [hr]
    rfl
  refine ⟨fun h => ?_, fun ⟨⟨_, ho, ih⟩, hn⟩ => .step hu ho ih hn⟩
  cases h with
  | left _ => cases hm
  | right _ => cases hm
  | unfold hu' _ =>
    rw [hu] at hu'
    cases hu'
  | step _ ho ih hn => exact ⟨⟨_, ho, ih⟩, hn⟩


/-- A reference reads its name alone. -/
theorem MemberAt.app_args {r : Reading} {v : Val} {name : String} {xs ys : List Ty}
    (h : MemberAt r v (.app name xs)) : MemberAt r v (.app name ys) := by
  cases h with
  | unfold hu hb => exact .unfold hu hb
  | step _ ho _ _ => cases ho

/-! ## The step is parametric in the types of its questions

One lemma for each list that a step reads: when two lists of types agree in shape and each type of
the first is related to its partner, the second list asks its questions of the same values, each at
a type related to the first list's. `Ty.Lift` states the agreement at a head, and
`MemberAt.congr` is the one congruence of membership: the order, normalization and a template's
bindings read it at each head. -/

section Parametric
variable {R : Ty → Ty → Prop}

/-- The questions `qs` are asked of values that `ps` asks about, at related types. -/
def Asked (R : Ty → Ty → Prop) (ps qs : List (Val × Ty)) : Prop :=
  ∀ q ∈ qs, ∃ p ∈ ps, p.1 = q.1 ∧ R p.2 q.2

theorem Asked.nil : Asked R [] [] := fun _ h => absurd h List.not_mem_nil

theorem Asked.cons {ps qs : List (Val × Ty)} {x : Val} {a b : Ty} (h : R a b) (t : Asked R ps qs) :
    Asked R ((x, a) :: ps) ((x, b) :: qs) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨_, List.mem_cons_self, rfl, h⟩
  · obtain ⟨p, hp, e⟩ := t q hq
    exact ⟨p, List.mem_cons_of_mem _ hp, e⟩

theorem Asked.map {a b : Ty} (h : R a b) (xs : List Val) :
    Asked R (xs.map fun x => (x, a)) (xs.map fun x => (x, b)) := by
  intro q hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  exact ⟨_, List.mem_map_of_mem hx, rfl, h⟩

theorem namedPairs_asked (cs : List (String × Bool × Ty)) (ns xs : List Val) :
    ∀ {ds : List (String × Bool × Ty)} {ps : List (Val × Ty)},
      cs.map (fun c => (c.1, c.2.1)) = ds.map (fun c => (c.1, c.2.1)) →
      (∀ cd ∈ cs.zip ds, R cd.1.2.2 cd.2.2.2) → namedPairs cs ns xs = some ps →
      ∃ qs, namedPairs ds ns xs = some qs ∧ Asked R ps qs := by
  fun_induction namedPairs cs ns xs with
  | case1 =>
    intro ds ps hh _ h
    cases ds with
    | nil => exact ⟨[], rfl, by cases h; exact .nil⟩
    | cons => cases hh
  | case2 n t cs ih =>
    intro ds ps hh hR h
    match ds, hh with
    | (n', o', t') :: ds, hh =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hh
      obtain ⟨⟨rfl, rfl⟩, hh⟩ := hh
      obtain ⟨qs, hq, hall⟩ := ih (ds := ds) hh (fun cd hcd => hR cd (List.mem_cons_of_mem _ hcd)) h
      exact ⟨qs, by simp only [namedPairs, ite_true]; exact hq, hall⟩
  | case3 => intro ds ps _ _ h; cases h
  | case4 o t cs m ns x xs ih =>
    intro ds ps hh hR h
    match ds, hh with
    | (n', o', t') :: ds, hh =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hh
      obtain ⟨⟨rfl, rfl⟩, hh⟩ := hh
      obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨qs, hq, hall⟩ := ih hh (fun cd hcd => hR cd (List.mem_cons_of_mem _ hcd)) hp
      refine ⟨(x, t') :: qs, ?_, .cons (hR ((m, o, t), (m, o, t')) List.mem_cons_self) hall⟩
      simp only [namedPairs, ite_true, hq, Option.map_some]
  | case5 n t cs m ns x xs hne ih =>
    intro ds ps hh hR h
    match ds, hh with
    | (n', o', t') :: ds, hh =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hh
      obtain ⟨⟨rfl, rfl⟩, hh⟩ := hh
      obtain ⟨qs, hq, hall⟩ := ih hh (fun cd hcd => hR cd (List.mem_cons_of_mem _ hcd)) h
      exact ⟨qs, by simp only [namedPairs, ite_eq_right hne, ite_true]; exact hq, hall⟩
  | case6 => intro ds ps _ _ h; cases h
  | case7 => intro ds ps _ _ h; cases h

theorem itemPairs_asked (ts : List Ty) (xs : List Val) :
    ∀ {us : List Ty} {ps : List (Val × Ty)}, ts.length = us.length →
      (∀ tu ∈ ts.zip us, R tu.1 tu.2) → itemPairs ts xs = some ps →
      ∃ qs, itemPairs us xs = some qs ∧ Asked R ps qs := by
  fun_induction itemPairs ts xs with
  | case1 =>
    intro us ps hl _ h
    cases us with
    | nil => exact ⟨[], rfl, by cases h; exact .nil⟩
    | cons => cases hl
  | case2 t ts x xs ih =>
    intro us ps hl hR h
    match us, hl with
    | u :: us, hl =>
      obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨qs, hq, hall⟩ :=
        ih (Nat.succ.inj hl) (fun tu h => hR tu (List.mem_cons_of_mem _ h)) hp
      exact ⟨(x, u) :: qs, by simp only [itemPairs, hq, Option.map_some],
        .cons (hR (t, u) List.mem_cons_self) hall⟩
  | case3 => intro us ps _ _ h; cases h

theorem entryPairs_asked {k k' t t' : Ty} (hk : R k k') (ht : R t t') (es : List Val) :
    ∀ {ps : List (Val × Ty)}, entryPairs k t es = some ps →
      ∃ qs, entryPairs k' t' es = some qs ∧ Asked R ps qs := by
  fun_induction entryPairs k t es with
  | case1 => intro ps h; cases h; exact ⟨[], rfl, .nil⟩
  | case2 a x es ih =>
    intro ps h
    obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨qs, hq, hall⟩ := ih hp
    exact ⟨(a, k') :: (x, t') :: qs, by simp only [entryPairs, hq, Option.map_some],
      .cons hk (.cons ht hall)⟩
  | case3 => intro ps h; cases h

theorem causeObligations_asked {e e' : Ty} (he : R e e')
    (rs : List (Reason Err Defect FiberId Ann)) :
    ∀ {ps : List (Val × Ty)}, causeObligations e rs = some ps →
      ∃ qs, causeObligations e' rs = some qs ∧ Asked R ps qs := by
  fun_induction causeObligations e rs with
  | case1 => intro ps h; cases h; exact ⟨[], rfl, .nil⟩
  | case2 err ann rs x hx ih =>
    intro ps h
    obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨qs, hq, hall⟩ := ih hp
    exact ⟨(x, e') :: qs, by simp only [causeObligations, hx, hq, Option.map_some], .cons he hall⟩
  | case3 => intro ps h; cases h
  | case4 r rs hne ih =>
    intro ps h
    obtain ⟨qs, hq, hall⟩ := ih h
    refine ⟨qs, ?_, hall⟩
    cases r with
    | fail err ann => exact absurd rfl (hne err ann)
    | die _ _ => exact hq
    | interrupt _ _ => exact hq

/-- **Two types of one head whose children are related.** The heads with questions, one rule
each. -/
inductive Ty.Lift (R : Ty → Ty → Prop) : Ty → Ty → Prop
  | option {a b : Ty} : R a b → Ty.Lift R (.option a) (.option b)
  | list {a b : Ty} : R a b → Ty.Lift R (.list a) (.list b)
  | prod {a b a' b' : Ty} : R a a' → R b b' → Ty.Lift R (.prod a b) (.prod a' b')
  | except {e a e' a' : Ty} : R e e' → R a a' → Ty.Lift R (.except e a) (.except e' a')
  | exitOf {a e a' e' : Ty} : R a a' → R e e' → Ty.Lift R (.exitOf a e) (.exitOf a' e')
  | causeOf {e e' : Ty} : R e e' → Ty.Lift R (.causeOf e) (.causeOf e')
  | map {k t k' t' : Ty} : R k k' → R t t' → Ty.Lift R (.map k t) (.map k' t')
  | tuple {ts us : List Ty} : ts.length = us.length → (∀ tu ∈ ts.zip us, R tu.1 tu.2) →
      Ty.Lift R (.tuple ts) (.tuple us)
  | record {fs gs : List (String × Bool × Ty)} :
      (Ty.canon fs).map (fun c => (c.1, c.2.1)) = (Ty.canon gs).map (fun c => (c.1, c.2.1)) →
      (∀ cd ∈ (Ty.canon fs).zip (Ty.canon gs), R cd.1.2.2 cd.2.2.2) →
      Ty.Lift R (.record fs) (.record gs)

/-- **The step is parametric**: at related types of one head it asks its questions of the same
values, at related types. -/
theorem Val.obligations_lift {t u : Ty} (h : Ty.Lift R t u) {v : Val} {al al' : List String}
    {ps : List (Val × Ty)} (ho : Val.obligations v t al = some ps) :
    ∃ qs, Val.obligations v u al' = some qs ∧ Asked R ps qs := by
  cases h with
  | option h =>
    simp only [Val.obligations] at ho ⊢
    split at ho <;> cases ho
    · exact ⟨_, rfl, .nil⟩
    · exact ⟨_, rfl, .cons h .nil⟩
  | list h =>
    simp only [Val.obligations] at ho ⊢
    split at ho
    · obtain ⟨ids, hi, rfl⟩ := Option.map_eq_some_iff.mp ho
      refine ⟨_, by rw [hi]; rfl, ?_⟩
      intro q hq
      obtain ⟨id, hid, rfl⟩ := List.mem_map.mp hq
      exact ⟨_, List.mem_map_of_mem hid, rfl, h⟩
    · cases ho
      exact ⟨_, rfl, .map h _⟩
    · cases ho
  | prod h h' =>
    simp only [Val.obligations] at ho ⊢
    split at ho <;> cases ho
    exact ⟨_, rfl, .cons h (.cons h' .nil)⟩
  | except h h' =>
    simp only [Val.obligations] at ho ⊢
    split at ho <;> cases ho
    · exact ⟨_, rfl, .cons h .nil⟩
    · exact ⟨_, rfl, .cons h' .nil⟩
  | exitOf h h' =>
    simp only [Val.obligations] at ho ⊢
    split at ho
    · cases ho
      exact ⟨_, rfl, .cons h .nil⟩
    · obtain ⟨c, hc, hp⟩ := Option.bind_eq_some_iff.mp ho
      rw [hc]
      exact causeObligations_asked h' _ hp
    · cases ho
  | causeOf h =>
    simp only [Val.obligations] at ho ⊢
    obtain ⟨c, hc, hp⟩ := Option.bind_eq_some_iff.mp ho
    rw [hc]
    exact causeObligations_asked h _ hp
  | map h h' =>
    simp only [Val.obligations] at ho ⊢
    split at ho
    · split at ho
      · rename_i hs
        rw [ite_eq_left hs]
        exact entryPairs_asked h h' _ ho
      · cases ho
    · cases ho
  | tuple hl h =>
    simp only [Val.obligations] at ho ⊢
    split at ho
    · exact itemPairs_asked _ _ hl h ho
    · cases ho
  | record hn h =>
    simp only [Val.obligations] at ho ⊢
    obtain ⟨parts, hp, hq⟩ := Option.bind_eq_some_iff.mp ho
    rw [hp]
    exact namedPairs_asked _ _ _ hn h hq

end Parametric

/-- What a head of `Ty.Lift` asks does not read its children: only the exit asks. -/
theorem Reading.asks_lift {R : Ty → Ty → Prop} {r : Reading} {t u : Ty} (h : Ty.Lift R t u)
    (exit : ∀ {v a e a' e'}, r.capability v (.exitOf a e) → r.capability v (.exitOf a' e'))
    {v : Val} (hn : r.asks v t) : r.asks v u := by
  cases h with
  | exitOf _ _ => exact exit hn
  | _ => trivial

/-- **The congruence of membership**, across two readings and two types of one head: where each
child of the first type has its members among its partner's, the first type's members are the
second's. -/
theorem MemberAt.congrOver {r s : Reading} {t u : Ty} {v : Val} (hv : MemberAt r v t)
    (h : Ty.Lift (fun a b => ∀ v, MemberAt r v a → MemberAt s v b) t u)
    (asks : r.asks v t → s.asks v u) : MemberAt s v u := by
  have ht : t.refName? = none ∧ t.isMember = true ∧ u.refName? = none ∧ u.isMember = true := by
    cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨ps, ho, ih⟩, hn⟩ := (member_step ht.1 ht.2.1).mp hv
  obtain ⟨qs, hq, hall⟩ := Val.obligations_lift h ho
  refine (member_step ht.2.2.1 ht.2.2.2).mpr ⟨⟨qs, hq, fun q hm => ?_⟩, asks hn⟩
  obtain ⟨p, hp, e, hR⟩ := hall q hm
  rw [← e]
  exact hR _ (ih p hp)

/-- The congruence at one reading: only an exit asks there, and its condition reads no column. -/
theorem MemberAt.congr {r : Reading} {t u : Ty}
    (exit : ∀ {v a e a' e'}, r.capability v (.exitOf a e) → r.capability v (.exitOf a' e'))
    (h : Ty.Lift (fun a b => ∀ v, MemberAt r v a → MemberAt r v b) t u) {v : Val}
    (hv : MemberAt r v t) : MemberAt r v u :=
  hv.congrOver h (Reading.asks_lift h exit)

/-! ## Leaves -/

/-- The heads that the shape alone decides, with no question. -/
def Ty.plainLeaf : Ty → Bool
  | .unit | .nat | .int | .string | .bool | .lit _ | .null | .undefined | .number | .bytes => true
  | _ => false

/-- The heads whose members are handles, or hold them unseen. An exit asks too, and has
questions. -/
def Ty.capabilityLeaf : Ty → Bool
  | .handle _ | .fiberOf _ _ | .refOf _ | .deferredOf _ _ | .contextOf _ | .unknown => true
  | _ => false

private theorem leaf_step {r : Reading} {v : Val} {t : Ty} (hr : t.refName? = none)
    (hm : t.isMember = true) (ho : Val.obligations v t r.allocated =
      if Val.hasTy v t r.allocated then some [] else none) :
    MemberAt r v t ↔ Val.hasTy v t r.allocated = true ∧ r.asks v t := by
  rw [member_step hr hm, ho]
  refine and_congr_left fun _ => ⟨fun ⟨ps, h, _⟩ => ?_, fun h => ?_⟩
  · cases hv : Val.hasTy v t r.allocated with
    | true => rfl
    | false => rw [hv] at h; cases h
  · exact ⟨[], by rw [h]; rfl, fun _ hp => absurd hp List.not_mem_nil⟩

/-- **At a plain leaf membership is the shape check**, at every reading. -/
theorem member_leaf {r : Reading} {v : Val} {t : Ty} (h : t.plainLeaf = true) :
    MemberAt r v t ↔ Val.hasTy v t r.allocated = true := by
  cases t
  case unit | nat | int | string | bool | lit | null | undefined | number | bytes =>
    exact (leaf_step rfl rfl rfl).trans (and_iff_left trivial)
  all_goals cases h

/-! The four scalar leaves, by their images. -/

theorem MemberAt.leaf {r : Reading} {v : Val} {t : Ty} (plain : t.plainLeaf = true)
    (h : Val.hasTy v t r.allocated = true) : MemberAt r v t := (member_leaf plain).mpr h

theorem member_unit {r : Reading} {v : Val} : MemberAt r v .unit ↔ v = .unit := by
  rw [member_leaf rfl]
  simp only [Val.hasTy]
  split
  · exact iff_of_true rfl rfl
  · rename_i h
    exact iff_of_false Bool.false_ne_true h

theorem member_nat {r : Reading} {v : Val} : MemberAt r v .nat ↔ ∃ n, v = .nat n := by
  rw [member_leaf rfl]
  simp only [Val.hasTy]
  split
  · exact iff_of_true rfl ⟨_, rfl⟩
  · rename_i h
    exact iff_of_false Bool.false_ne_true fun ⟨n, hn⟩ => h n hn

theorem member_bool {r : Reading} {v : Val} : MemberAt r v .bool ↔ ∃ b, v = .bool b := by
  rw [member_leaf rfl]
  simp only [Val.hasTy]
  split
  · exact iff_of_true rfl ⟨_, rfl⟩
  · rename_i h
    exact iff_of_false Bool.false_ne_true fun ⟨n, hn⟩ => h n hn

theorem member_string {r : Reading} {v : Val} : MemberAt r v .string ↔ ∃ s, v = .str s := by
  rw [member_leaf rfl]
  simp only [Val.hasTy]
  split
  · exact iff_of_true rfl ⟨_, rfl⟩
  · rename_i h
    exact iff_of_false Bool.false_ne_true fun ⟨n, hn⟩ => h n hn

/-- **At a capability leaf membership is the shape check and the reading's condition.** -/
theorem member_capability {r : Reading} {v : Val} {t : Ty} (h : t.capabilityLeaf = true) :
    MemberAt r v t ↔ Val.hasTy v t r.allocated = true ∧ r.capability v t := by
  cases t
  case handle | fiberOf | refOf | deferredOf | contextOf | unknown => exact leaf_step rfl rfl rfl
  all_goals cases h

/-! ## Laws at a lawful reading -/

/-- **What the order asks of a reading's condition.** Every member meets the condition at `unknown`.
The condition at one exit type gives the condition at every exit type. At a fiber, a cell, a
deferred and a context the condition moves along the checker's order. An invariant column asks for
the order both ways. -/
structure Reading.Lawful (r : Reading) : Prop where
  unknown : ∀ {v t}, MemberAt r v t → r.capability v .unknown
  exitOf : ∀ {v a e a' e'}, r.capability v (.exitOf a e) → r.capability v (.exitOf a' e')
  fiberOf : ∀ {v a e a' e'}, Ty.subN a a' = true → Ty.subN e e' = true →
    r.capability v (.fiberOf a e) → r.capability v (.fiberOf a' e')
  refOf : ∀ {v a a'}, Ty.subN a a' = true → Ty.subN a' a = true →
    r.capability v (.refOf a) → r.capability v (.refOf a')
  deferredOf : ∀ {v a e a' e'}, Ty.subN a a' = true → Ty.subN a' a = true →
    Ty.subN e e' = true → Ty.subN e' e = true →
    r.capability v (.deferredOf a e) → r.capability v (.deferredOf a' e')
  contextOf : ∀ {v available promised}, Effect4.Row.Subset promised available →
    r.capability v (.contextOf available) → r.capability v (.contextOf promised)

/-- The leaf table's rule compares plain leaves alone. -/
theorem Ty.plainLeaf_of_leafHead {t : Ty} {x : Ty.LeafHead} (h : Ty.leafHead t = some x) :
    t.plainLeaf = true := by
  cases t
  case lit | string | nat | int | number | undefined | unit => rfl
  all_goals cases h

/-- **Membership is closed under the order**, at every lawful reading. The cases are `Ty.sub`'s own
arms: a leaf by the shape check (`hasTy_sub`), a head with questions by the congruence, a handle by
the reading's law. -/
theorem member_sub {r : Reading} (law : r.Lawful) {a b : Ty} (hsub : Ty.sub a b = true) :
    ∀ v, MemberAt r v a → MemberAt r v b := by
  fun_induction Ty.sub a b
  case case1 => exact fun _ h => h
  case case2 hl =>
    intro v h
    obtain ⟨_, _, hx, hy, _, _⟩ := Ty.leafRule_eq_true hl
    exact (member_leaf (Ty.plainLeaf_of_leafHead hy)).mpr
      (hasTy_sub _ _ v _ (Ty.sub_of_leafRule hl) ((member_leaf (Ty.plainLeaf_of_leafHead hx)).mp h))
  case case3 => exact fun _ h => absurd h member_never
  case case4 iha ihb =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hsub
    exact fun v h => (member_union.mp h).elim (iha h1 v) (ihb h2 v)
  case case5 iha ihb =>
    exact fun v h => (Bool.or_eq_true_iff.mp hsub).elim (fun hx => .left (iha hx v h))
      (fun hx => .right (ihb hx v h))
  case case6 => exact fun v h => (member_capability rfl).mpr ⟨rfl, law.unknown h⟩
  case case7 ih => exact fun v => .congr law.exitOf (.option (ih hsub))
  case case8 ih => exact fun v => .congr law.exitOf (.list (ih hsub))
  case case9 iha ihb =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hsub
    exact fun v => .congr law.exitOf (.prod (iha h1) (ihb h2))
  case case10 ihe iha =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hsub
    exact fun v => .congr law.exitOf (.except (ihe h1) (iha h2))
  case case11 iha ihe =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hsub
    exact fun v => .congr law.exitOf (.exitOf (iha h1) (ihe h2))
  case case12 ih => exact fun v => .congr law.exitOf (.causeOf (ih hsub))
  case case13 =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hsub
    exact fun v h => (member_capability rfl).mpr (((member_capability rfl).mp h).imp id
      (law.fiberOf (Ty.sub_le_subN h1) (Ty.sub_le_subN h2)))
  case case14 =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hsub
    exact fun v h => (member_capability rfl).mpr (((member_capability rfl).mp h).imp id
      (law.refOf (Ty.sub_le_subN h1) (Ty.sub_le_subN h2)))
  case case15 =>
    obtain ⟨h123, h4⟩ := Bool.and_eq_true_iff.mp hsub
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h123
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
    exact fun v h => (member_capability rfl).mpr (((member_capability rfl).mp h).imp id
      (law.deferredOf (Ty.sub_le_subN h1) (Ty.sub_le_subN h2) (Ty.sub_le_subN h3)
        (Ty.sub_le_subN h4)))
  case case16 ih =>
    obtain ⟨hh, hall⟩ := Bool.and_eq_true_iff.mp hsub
    exact fun v => .congr law.exitOf (.record (of_decide_eq_true hh) fun cd h =>
      ih cd h (List.all_eq_true.mp hall ⟨cd, h⟩ (List.mem_attach _ _)))
  case case17 ihk _ ihv =>
    obtain ⟨hk12, hv⟩ := Bool.and_eq_true_iff.mp hsub
    exact fun v => .congr law.exitOf (.map (ihk (Bool.and_eq_true_iff.mp hk12).1) (ihv hv))
  case case18 ih =>
    obtain ⟨hlen, hall⟩ := Bool.and_eq_true_iff.mp hsub
    exact fun v => .congr law.exitOf (.tuple (of_decide_eq_true hlen) fun tu h =>
      ih tu h (List.all_eq_true.mp hall ⟨tu, h⟩ (List.mem_attach _ _)))
  case case19 =>
    obtain ⟨hnm, _⟩ := Bool.and_eq_true_iff.mp hsub
    obtain ⟨hn, _⟩ := Bool.and_eq_true_iff.mp hnm
    cases of_decide_eq_true hn
    exact fun v => .app_args
  case case20 =>
    exact fun v h => (member_capability rfl).mpr (((member_capability rfl).mp h).imp
      (hasTy_sub _ _ v _ ((Ty.sub_contextOf _ _).trans hsub))
          (law.contextOf (of_decide_eq_true hsub)))
  case case21 => exact Bool.noConfusion hsub

theorem MemberAt.sub {r : Reading} {a b : Ty} {v : Val} (hv : MemberAt r v a) (law : r.Lawful)
    (h : Ty.sub a b = true) : MemberAt r v b := member_sub law h v hv

/-- **The shape reading**: a declaration table, an allocation table, and nothing asked of a
handle. It is what a host value, a codec value and the runtime check are read at. -/
abbrev Reading.shape (types : TyDecls) (allocated : List String) : Reading :=
  ⟨types, allocated, fun _ _ => True⟩

theorem Reading.shape_asks {types : TyDecls} {allocated : List String} {v : Val} {t : Ty} :
    (Reading.shape types allocated).asks v t := by
  cases t <;> trivial

theorem Reading.shape_lawful {types : TyDecls} {allocated : List String} :
    (Reading.shape types allocated).Lawful := by
  constructor <;> intros <;> trivial

/-! ## Reading a union by its members, and a product by its factors -/

theorem member_ofMembers {r : Reading} {v : Val} :
    ∀ xs : List Ty, MemberAt r v (Ty.ofMembers xs) ↔ ∃ t ∈ xs, MemberAt r v t
  | [] => ⟨fun h => absurd h member_never, fun ⟨_, hx, _⟩ => nomatch hx⟩
  | [x] => ⟨fun h => ⟨x, List.mem_cons_self, h⟩, fun ⟨_, hx, h⟩ => List.mem_singleton.mp hx ▸ h⟩
  | x :: y :: ys => by
    show MemberAt r v (.union x (Ty.ofMembers (y :: ys))) ↔ _
    rw [member_union, member_ofMembers (y :: ys)]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

/-- Membership in a type is membership in one of its union members. -/
theorem member_members {r : Reading} {v : Val} (t : Ty) :
    (∃ x ∈ t.members, MemberAt r v x) ↔ MemberAt r v t := by
  induction t with
  | never => exact ⟨fun ⟨_, hx, _⟩ => (nomatch hx), fun h => absurd h member_never⟩
  | union a b iha ihb =>
    simp only [Ty.members, List.mem_append, or_and_right, exists_or, iha, ihb, member_union]
  | _ => simp only [Ty.members, List.mem_singleton, exists_eq_left]

theorem member_factors {r : Reading} {v : Val} (t : Ty) :
    (∃ x ∈ t.factors, MemberAt r v x) ↔ MemberAt r v t := by
  cases t with
  | never => simp only [Ty.factors, List.mem_singleton, exists_eq_left]
  | _ => exact member_members _

/-- The antichain keeps a member above every dropped one, so it keeps membership. -/
theorem member_normalizeRow {r : Reading} (law : r.Lawful) {v : Val} (xs : List Ty) :
    (∃ t ∈ (Ty.normalizeRow xs).elems, MemberAt r v t) ↔ ∃ t ∈ xs, MemberAt r v t := by
  constructor
  · rintro ⟨t, ht, hv⟩
    exact ⟨t, ((Ty.mem_normalizeRow t xs).mp ht).1, hv⟩
  · rintro ⟨t, ht, hv⟩
    obtain ⟨u, hu, htu⟩ := Effect4.Row.antichain_coverage Ty.sub Ty.sub_refl Ty.sub_trans
      (Effect4.Row.normalize xs).elems t ((Effect4.Row.mem_normalize t xs).mpr ht)
    exact ⟨u, hu, member_sub law htu v hv⟩

theorem member_prod {r : Reading} {v : Val} {a b : Ty} :
    MemberAt r v (.prod a b) ↔ ∃ x y, v = .list [x, y] ∧ MemberAt r x a ∧ MemberAt r y b := by
  rw [member_step rfl rfl]
  simp only [Reading.asks, and_true, Val.obligations]
  constructor
  · rintro ⟨ps, ho, h⟩
    split at ho <;> cases ho
    exact ⟨_, _, rfl, h _ List.mem_cons_self, h _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · rintro ⟨x, y, rfl, hx, hy⟩
    refine ⟨_, rfl, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hx
    · exact hy

/-- Distributing a product over its factors keeps membership exactly. -/
theorem member_productMembers {r : Reading} {v : Val} (a b : Ty) :
    (∃ x ∈ Ty.productMembers a b, MemberAt r v x) ↔ MemberAt r v (.prod a b) := by
  rw [member_prod]
  constructor
  · rintro ⟨z, hz, hv⟩
    obtain ⟨x, hx, hz2⟩ := List.mem_flatMap.mp hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz2
    obtain ⟨p, q, rfl, hp, hq⟩ := member_prod.mp hv
    exact ⟨p, q, rfl, (member_factors a).mp ⟨x, hx, hp⟩, (member_factors b).mp ⟨y, hy, hq⟩⟩
  · rintro ⟨p, q, rfl, hp, hq⟩
    obtain ⟨x, hx, hpx⟩ := (member_factors a).mpr hp
    obtain ⟨y, hy, hqy⟩ := (member_factors b).mpr hq
    exact ⟨.prod x y, List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩,
      member_prod.mpr ⟨p, q, rfl, hpx, hqy⟩⟩

/-- A pair tuple and a product ask the same questions. -/
theorem member_tuple_pair {r : Reading} {v : Val} {a b : Ty} :
    MemberAt r v (.tuple [a, b]) ↔ MemberAt r v (.prod a b) := by
  rw [member_step rfl rfl, member_step rfl rfl]
  have ho : Val.obligations v (.tuple [a, b]) r.allocated =
      Val.obligations v (.prod a b) r.allocated := by
    cases v
    case list xs =>
      match xs with
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ => rfl
    all_goals rfl
  rw [ho]
  exact Iff.rfl

/-! ## Membership does not read the spelling of a type -/

section Mapped
variable {R : Ty → Ty → Prop}

/-- Two images of one field list, related field by field, are lifted records. -/
theorem Ty.Lift.record_map {fs fs' gs' : List (String × Bool × Ty)} {f g : Ty → Ty}
    (hf : Ty.canon fs' = (Ty.canon fs).map fun c => (c.1, c.2.1, f c.2.2))
    (hg : Ty.canon gs' = (Ty.canon fs).map fun c => (c.1, c.2.1, g c.2.2))
    (h : ∀ c ∈ fs, R (f c.2.2) (g c.2.2)) : Ty.Lift R (.record fs') (.record gs') := by
  refine .record ?_ fun cd hcd => ?_
  · rw [hf, hg, List.map_map, List.map_map]
    rfl
  · rw [hf, hg, List.zip_map', List.mem_map] at hcd
    obtain ⟨c, hc, rfl⟩ := hcd
    exact h c (Ty.mem_canon hc)

/-- Two images of one item list, related item by item, are lifted tuples. -/
theorem Ty.Lift.tuple_map {ts : List Ty} {f g : Ty → Ty} (h : ∀ t ∈ ts, R (f t) (g t)) :
    Ty.Lift R (.tuple (ts.map f)) (.tuple (ts.map g)) := by
  refine .tuple (by rw [List.length_map, List.length_map]) fun tu htu => ?_
  rw [List.zip_map', List.mem_map] at htu
  obtain ⟨t, ht, rfl⟩ := htu
  exact h t ht

end Mapped

theorem member_normalize_prod {r : Reading} (law : r.Lawful) {a b : Ty} {v : Val}
    (iha : ∀ v, MemberAt r v a.normalize ↔ MemberAt r v a)
    (ihb : ∀ v, MemberAt r v b.normalize ↔ MemberAt r v b) :
    MemberAt r v (Ty.normalize (.prod a b)) ↔ MemberAt r v (.prod a b) := by
  show MemberAt r v (Ty.ofMembers (Ty.normalizeRow
    (Ty.productMembers a.normalize b.normalize)).elems) ↔ _
  rw [member_ofMembers, member_normalizeRow law, member_productMembers, member_prod, member_prod]
  simp only [iha, ihb]

/-- **Membership is invariant under normalization**, at every lawful reading. -/
theorem member_normalize {r : Reading} (law : r.Lawful) (t : Ty) :
    ∀ v, MemberAt r v t.normalize ↔ MemberAt r v t := by
  have both : ∀ {t u : Ty}, Ty.Lift (fun a b => ∀ v, MemberAt r v a → MemberAt r v b) t u →
      Ty.Lift (fun a b => ∀ v, MemberAt r v a → MemberAt r v b) u t →
      ∀ v, MemberAt r v t ↔ MemberAt r v u :=
    fun h h' _ => ⟨.congr law.exitOf h, .congr law.exitOf h'⟩
  have handle : ∀ {t u : Ty} {v : Val}, t.capabilityLeaf = true → u.capabilityLeaf = true →
      Val.hasTy v t r.allocated = Val.hasTy v u r.allocated →
      (r.capability v t ↔ r.capability v u) → (MemberAt r v t ↔ MemberAt r v u) := by
    intro t u v ht hu hs hc
    rw [member_capability ht, member_capability hu, hs, hc]
  have down : ∀ t : Ty, Ty.subN t.normalize t = true := fun t => by
    rw [Ty.subN_normalize_left]
    exact Ty.subN_refl t
  have up : ∀ t : Ty, Ty.subN t t.normalize = true := fun t => by
    rw [Ty.subN_normalize_right]
    exact Ty.subN_refl t
  induction t with
  | never | unknown | unit | nat | int | string | bool | handle | lit | var | null | undefined
  | number | bytes | contextOf => exact fun _ => Iff.rfl
  | option a ih => exact both (.option fun v => (ih v).mp) (.option fun v => (ih v).mpr)
  | list a ih => exact both (.list fun v => (ih v).mp) (.list fun v => (ih v).mpr)
  | except e a ihe iha =>
    exact both (.except (fun v => (ihe v).mp) fun v => (iha v).mp)
      (.except (fun v => (ihe v).mpr) fun v => (iha v).mpr)
  | exitOf a e iha ihe =>
    exact both (.exitOf (fun v => (iha v).mp) fun v => (ihe v).mp)
      (.exitOf (fun v => (iha v).mpr) fun v => (ihe v).mpr)
  | causeOf e ih => exact both (.causeOf fun v => (ih v).mp) (.causeOf fun v => (ih v).mpr)
  | map k t ihk iht =>
    exact both (.map (fun v => (ihk v).mp) fun v => (iht v).mp)
      (.map (fun v => (ihk v).mpr) fun v => (iht v).mpr)
  | fiberOf a e _ _ =>
    exact fun v => handle rfl rfl rfl
      ⟨law.fiberOf (down a) (down e), law.fiberOf (up a) (up e)⟩
  | refOf a _ =>
    exact fun v => handle rfl rfl rfl ⟨law.refOf (down a) (up a), law.refOf (up a) (down a)⟩
  | deferredOf a e _ _ =>
    exact fun v => handle rfl rfl rfl ⟨law.deferredOf (down a) (up a) (down e) (up e),
      law.deferredOf (up a) (down a) (up e) (down e)⟩
  | union a b iha ihb =>
    intro v
    show MemberAt r v (Ty.ofMembers (Ty.normalizeRow
      (a.normalize.members ++ b.normalize.members)).elems) ↔ _
    rw [member_ofMembers, member_normalizeRow law, member_union, ← iha, ← ihb,
      ← member_members a.normalize, ← member_members b.normalize]
    simp only [List.mem_append, or_and_right, exists_or]
  | prod a b iha ihb => exact fun v => member_normalize_prod law iha ihb
  | tuple ts ih =>
    cases Nat.decEq ts.length 2 with
    | isTrue h2 =>
      match ts, h2, ih with
      | [a, b], _, ih =>
        exact fun v => (member_normalize_prod law (ih a List.mem_cons_self)
          (ih b (List.mem_cons_of_mem _ List.mem_cons_self))).trans member_tuple_pair.symm
    | isFalse h2 =>
      rw [Ty.normalize_tuple_of_ne ts h2, Ty.normalizeItems_eq_map]
      have h := both (.tuple_map (ts := ts) (f := Ty.normalize) (g := id)
        fun t ht v => (ih t ht v).mp) (.tuple_map fun t ht v => (ih t ht v).mpr)
      rw [List.map_id] at h
      exact h
  | record fs ih =>
    rw [Ty.normalize_record]
    have hc : Ty.canon ((Ty.canon fs).map fun q => (q.1, Ty.normPayload q.2)) =
        (Ty.canon fs).map fun c => (c.1, c.2.1, c.2.2.normalize) :=
      Field.canonBy_of_ascending _
        (Field.ascending_map Ty.normPayload (Field.canonBy_ascending fs))
    have hid : Ty.canon fs = (Ty.canon fs).map fun c => (c.1, c.2.1, id c.2.2) :=
      (List.map_id _).symm
    exact both (.record_map (f := Ty.normalize) (g := id) hc hid fun c hc v => (ih c hc v).mp)
      (.record_map (f := id) (g := Ty.normalize) hid hc fun c hc v => (ih c hc v).mpr)
  | app name args _ =>
    rw [Ty.normalize_app name _]
    exact fun v => ⟨.app_args, .app_args⟩

/-- **Membership is closed under the checker's order.** -/
theorem MemberAt.subN {r : Reading} {a b : Ty} {v : Val} (hv : MemberAt r v a) (law : r.Lawful)
    (h : Ty.subN a b = true) : MemberAt r v b :=
  (member_normalize law b v).mp (((member_normalize law a v).mpr hv).sub law h)

/-! ## The heads with questions, one reading each

A consumer reads a member at a head through these: each is its step, with the questions spelled by
the head's own read (`Typed.NamedFit`, `ItemsFit`, `EntriesFit`, `CauseFits`). -/

namespace Typed

/-- A tuple's items, one for one (decisions row 159). -/
def ItemsFit : List (Val → Prop) → List Val → Prop
  | [], [] => True
  | P :: ps, x :: xs => P x ∧ ItemsFit ps xs
  | _, _ => False

/-- The entries of a map value: sorted pairs whose keys and values fit (decisions row 125). -/
def EntriesFit (PK PV : Val → Prop) (es : List Val) : Prop :=
  sortedEntries es = true ∧ ∀ e ∈ es, match e with
    | .pair a x => PK a ∧ PV x
    | _ => False

/-- Every typed failure of a cause has an image satisfying `member`; defects and interruptions
are outside the error column. -/
def CauseFits (member : Val → Prop) (c : CauseV) : Prop :=
  ∀ r ∈ c.reasons, match r with
  | .fail e _ => ∃ v, valOfErr e = some v ∧ member v
  | .die _ _ | .interrupt _ _ => True

end Typed
open Typed

section Reads
variable {P : Val → Ty → Prop}

theorem namedFit_iff (cs : List (String × Bool × Ty)) (ns xs : List Val) :
    Typed.NamedFit (cs.map fun c => (c.1, c.2.1, fun x => P x c.2.2)) ns xs ↔
      ∃ ps, namedPairs cs ns xs = some ps ∧ ∀ p ∈ ps, P p.1 p.2 := by
  fun_induction namedPairs cs ns xs with
  | case1 => exact ⟨fun _ => ⟨[], rfl, fun _ h => absurd h List.not_mem_nil⟩, fun _ => trivial⟩
  | case2 _ _ _ ih => exact (and_iff_right rfl).trans ih
  | case3 _ _ _ _ ho =>
    exact ⟨fun h => absurd h.1 ho, fun ⟨_, h, _⟩ => nomatch h⟩
  | case4 o t cs n ns x xs ih =>
    simp only [List.map_cons, Typed.NamedFit, ite_true, ih, Option.map_eq_some_iff]
    constructor
    · rintro ⟨hx, ps, hp, h⟩
      exact ⟨_, ⟨ps, hp, rfl⟩, List.forall_mem_cons.mpr ⟨hx, h⟩⟩
    · rintro ⟨_, ⟨ps, hp, rfl⟩, h⟩
      exact ⟨(List.forall_mem_cons.mp h).1, ps, hp, (List.forall_mem_cons.mp h).2⟩
  | case5 _ _ _ _ _ _ _ hne ih =>
    simp only [List.map_cons, Typed.NamedFit, ite_eq_right hne, true_and]
    exact ih
  | case6 _ _ _ _ _ _ _ _ hne ho =>
    simp only [List.map_cons, Typed.NamedFit, ite_eq_right hne]
    exact ⟨fun h => absurd h.1 ho, fun ⟨_, h, _⟩ => nomatch h⟩
  | case7 cs ns xs h1 h2 h3 =>
    refine ⟨fun h => ?_, fun ⟨_, h, _⟩ => nomatch h⟩
    match cs, ns, xs, h with
    | [], [], [], _ => exact absurd rfl (h1 rfl rfl)
    | (_, _, _) :: _, [], [], _ => exact absurd rfl (h2 _ _ _ _ rfl rfl)
    | (_, _, _) :: _, .str _ :: _, _ :: _, _ => exact absurd rfl (h3 _ _ _ _ _ _ _ _ rfl rfl)

theorem itemsFit_iff (ts : List Ty) (xs : List Val) :
    ItemsFit (ts.map fun t x => P x t) xs ↔
      ∃ ps, itemPairs ts xs = some ps ∧ ∀ p ∈ ps, P p.1 p.2 := by
  fun_induction itemPairs ts xs with
  | case1 => exact ⟨fun _ => ⟨[], rfl, fun _ h => absurd h List.not_mem_nil⟩, fun _ => trivial⟩
  | case2 t ts x xs ih =>
    simp only [List.map_cons, ItemsFit, ih, Option.map_eq_some_iff]
    constructor
    · rintro ⟨hx, ps, hp, h⟩
      exact ⟨_, ⟨ps, hp, rfl⟩, List.forall_mem_cons.mpr ⟨hx, h⟩⟩
    · rintro ⟨_, ⟨ps, hp, rfl⟩, h⟩
      exact ⟨(List.forall_mem_cons.mp h).1, ps, hp, (List.forall_mem_cons.mp h).2⟩
  | case3 ts xs h1 h2 =>
    refine ⟨fun h => ?_, fun ⟨_, h, _⟩ => nomatch h⟩
    match ts, xs, h with
    | [], [], _ => exact absurd rfl (h1 rfl)
    | _ :: _, _ :: _, _ => exact absurd rfl (h2 _ _ _ _ rfl)

theorem entriesFit_iff (k t : Ty) (es : List Val) :
    (∀ e ∈ es, match e with | .pair a x => P a k ∧ P x t | _ => False) ↔
      ∃ ps, entryPairs k t es = some ps ∧ ∀ p ∈ ps, P p.1 p.2 := by
  fun_induction entryPairs k t es with
  | case1 =>
    exact ⟨fun _ => ⟨[], rfl, fun _ h => absurd h List.not_mem_nil⟩,
      fun _ _ h => absurd h List.not_mem_nil⟩
  | case2 a x es ih =>
    simp only [List.forall_mem_cons, ih, Option.map_eq_some_iff]
    constructor
    · rintro ⟨⟨ha, hx⟩, ps, hp, h⟩
      exact ⟨_, ⟨ps, hp, rfl⟩,
        List.forall_mem_cons.mpr ⟨ha, List.forall_mem_cons.mpr ⟨hx, h⟩⟩⟩
    · rintro ⟨_, ⟨ps, hp, rfl⟩, h⟩
      obtain ⟨ha, h⟩ := List.forall_mem_cons.mp h
      exact ⟨⟨ha, (List.forall_mem_cons.mp h).1⟩, ps, hp, (List.forall_mem_cons.mp h).2⟩
  | case3 e es hne =>
    refine ⟨fun h => ?_, fun ⟨_, h, _⟩ => nomatch h⟩
    have he := h e List.mem_cons_self
    cases e
    case pair a x => exact absurd rfl (hne a x)
    all_goals exact he.elim

theorem causeFits_iff (e : Ty) (rs : List (Reason Err Defect FiberId Ann)) :
    CauseFits (fun x => P x e) ⟨rs⟩ ↔
      ∃ ps, causeObligations e rs = some ps ∧ ∀ p ∈ ps, P p.1 p.2 := by
  unfold CauseFits
  fun_induction causeObligations e rs with
  | case1 =>
    exact ⟨fun _ => ⟨[], rfl, fun _ h => absurd h List.not_mem_nil⟩,
      fun _ _ h => absurd h List.not_mem_nil⟩
  | case2 err ann rs x hx ih =>
    simp only [List.forall_mem_cons, hx, Option.some.injEq, exists_eq_left', ih,
      Option.map_eq_some_iff]
    constructor
    · rintro ⟨hx, ps, hp, h⟩
      exact ⟨_, ⟨ps, hp, rfl⟩, List.forall_mem_cons.mpr ⟨hx, h⟩⟩
    · rintro ⟨_, ⟨ps, hp, rfl⟩, h⟩
      exact ⟨(List.forall_mem_cons.mp h).1, ps, hp, (List.forall_mem_cons.mp h).2⟩
  | case3 err ann rs hx =>
    refine ⟨fun h => ?_, fun ⟨_, h, _⟩ => nomatch h⟩
    obtain ⟨_, hv, _⟩ := h _ List.mem_cons_self
    rw [hx] at hv
    cases hv
  | case4 reason rs hne ih =>
    rw [← ih, List.forall_mem_cons]
    refine and_iff_right ?_
    cases reason with
    | fail err ann => exact absurd rfl (hne err ann)
    | die _ _ | interrupt _ _ => trivial

end Reads

theorem member_option {r : Reading} {v : Val} {a : Ty} :
    MemberAt r v (.option a) ↔ v = .none ∨ ∃ x, v = .some x ∧ MemberAt r x a := by
  rw [member_step rfl rfl]
  simp only [Reading.asks, and_true, Val.obligations]
  constructor
  · rintro ⟨ps, ho, h⟩
    split at ho <;> cases ho
    · exact .inl rfl
    · exact .inr ⟨_, rfl, h _ List.mem_cons_self⟩
  · rintro (rfl | ⟨x, rfl, hx⟩)
    · exact ⟨_, rfl, fun _ h => absurd h List.not_mem_nil⟩
    · exact ⟨_, rfl, fun p hp => by cases List.mem_singleton.mp hp; exact hx⟩

/-- A list's members read one decoded element view: a list value's items, or a snapshot's fiber
handles. -/
theorem member_list {r : Reading} {v : Val} {a : Ty} :
    MemberAt r v (.list a) ↔ ∃ xs, Val.asList? v = some xs ∧ ∀ x ∈ xs, MemberAt r x a := by
  have ho : Val.obligations v (.list a) r.allocated =
      (Val.asList? v).map fun xs => xs.map fun x => (x, a) := by
    simp only [Val.obligations, Val.asList?]
    split
    · rw [Option.map_map]
      refine congrArg (Option.map · _) (funext fun ids => ?_)
      rw [Function.comp_apply, List.map_map]
      rfl
    · rfl
    · rename_i hs hl
      split
      · rename_i xs
        exact absurd rfl (hl xs)
      · unfold Val.snapshot?
        split
        · exact absurd rfl (hs _)
        · rfl
  rw [member_step rfl rfl, ho]
  simp only [Reading.asks, and_true, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, ⟨xs, hxs, rfl⟩, h⟩
    exact ⟨xs, hxs, fun x hx => h _ (List.mem_map_of_mem (f := fun x => (x, a)) hx)⟩
  · rintro ⟨xs, hxs, h⟩
    refine ⟨_, ⟨xs, hxs, rfl⟩, fun p hp => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact h x hx

theorem member_except {r : Reading} {v : Val} {e a : Ty} :
    MemberAt r v (.except e a) ↔
      (∃ x, v = .ctor 0 [x] ∧ MemberAt r x e) ∨ ∃ x, v = .ctor 1 [x] ∧ MemberAt r x a := by
  rw [member_step rfl rfl]
  simp only [Reading.asks, and_true, Val.obligations]
  constructor
  · rintro ⟨ps, ho, h⟩
    split at ho <;> cases ho
    · exact .inl ⟨_, rfl, h _ List.mem_cons_self⟩
    · exact .inr ⟨_, rfl, h _ List.mem_cons_self⟩
  · rintro (⟨x, rfl, hx⟩ | ⟨x, rfl, hx⟩) <;>
      exact ⟨_, rfl, fun p hp => by cases List.mem_singleton.mp hp; exact hx⟩

theorem member_causeOf {r : Reading} {v : Val} {e : Ty} :
    MemberAt r v (.causeOf e) ↔
      ∃ c, Val.cause? v = some c ∧ CauseFits (fun x => MemberAt r x e) c := by
  rw [member_step rfl rfl]
  simp only [Reading.asks, and_true, Val.obligations, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨ps, ⟨c, hc, ho⟩, h⟩
    exact ⟨c, hc, (causeFits_iff e c.reasons).mpr ⟨ps, ho, h⟩⟩
  · rintro ⟨c, hc, h⟩
    obtain ⟨ps, ho, h⟩ := (causeFits_iff e c.reasons).mp h
    exact ⟨ps, ⟨c, hc, ho⟩, h⟩

theorem member_exit {r : Reading} {v : Val} {a e : Ty} :
    MemberAt r v (.exitOf a e) ↔ ((∃ x, v = Val.exitOk x ∧ MemberAt r x a) ∨
      ∃ w c, v = Value.exitErr w ∧ causeImage.ofVal w = some c ∧
        CauseFits (fun x => MemberAt r x e) c) ∧ r.capability v (.exitOf a e) := by
  rw [member_step rfl rfl]
  refine and_congr_left fun _ => ?_
  simp only [Val.obligations]
  constructor
  · rintro ⟨ps, ho, h⟩
    split at ho
    · cases ho
      exact .inl ⟨_, rfl, h _ List.mem_cons_self⟩
    · obtain ⟨c, hc, ho⟩ := Option.bind_eq_some_iff.mp ho
      exact .inr ⟨_, c, rfl, hc, (causeFits_iff e c.reasons).mpr ⟨ps, ho, h⟩⟩
    · cases ho
  · rintro (⟨x, rfl, hx⟩ | ⟨w, c, rfl, hc, h⟩)
    · exact ⟨_, rfl, fun p hp => by cases List.mem_singleton.mp hp; exact hx⟩
    · obtain ⟨ps, ho, h⟩ := (causeFits_iff e c.reasons).mp h
      exact ⟨ps, Option.bind_eq_some_iff.mpr ⟨c, hc, ho⟩, h⟩

theorem member_record {r : Reading} {v : Val} {fs : List (String × Bool × Ty)} :
    MemberAt r v (.record fs) ↔ ∃ ns xs, recordParts? v = some (ns, xs) ∧
      Typed.NamedFit ((Ty.canon fs).map fun c => (c.1, c.2.1, fun x => MemberAt r x c.2.2)) ns xs :=
          by
  rw [member_step rfl rfl]
  simp only [Reading.asks, and_true, Val.obligations, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨ps, ⟨⟨ns, xs⟩, hp, ho⟩, h⟩
    exact ⟨ns, xs, hp, (namedFit_iff _ ns xs).mpr ⟨ps, ho, h⟩⟩
  · rintro ⟨ns, xs, hp, h⟩
    obtain ⟨ps, ho, h⟩ := (namedFit_iff _ ns xs).mp h
    exact ⟨ps, ⟨(ns, xs), hp, ho⟩, h⟩

theorem member_map {r : Reading} {v : Val} {k t : Ty} :
    MemberAt r v (.map k t) ↔ ∃ es, v = .list es ∧
      EntriesFit (fun a => MemberAt r a k) (fun x => MemberAt r x t) es := by
  rw [member_step rfl rfl]
  simp only [Reading.asks, and_true, Val.obligations]
  constructor
  · rintro ⟨ps, ho, h⟩
    split at ho
    · split at ho
      · rename_i hs
        exact ⟨_, rfl, hs, (entriesFit_iff k t _).mpr ⟨ps, ho, h⟩⟩
      · cases ho
    · cases ho
  · rintro ⟨es, rfl, hs, h⟩
    obtain ⟨ps, ho, h⟩ := (entriesFit_iff k t es).mp h
    exact ⟨ps, by simp only [hs, ite_true]; exact ho, h⟩

theorem member_tuple {r : Reading} {v : Val} {ts : List Ty} :
    MemberAt r v (.tuple ts) ↔ ∃ xs, v = .list xs ∧
      ItemsFit (ts.map fun t x => MemberAt r x t) xs := by
  rw [member_step rfl rfl]
  simp only [Reading.asks, and_true, Val.obligations]
  constructor
  · rintro ⟨ps, ho, h⟩
    split at ho
    · exact ⟨_, rfl, (itemsFit_iff ts _).mpr ⟨ps, ho, h⟩⟩
    · cases ho
  · rintro ⟨xs, rfl, h⟩
    exact (itemsFit_iff ts xs).mp h

end Effect4.Program
