import Effect4.Laws.Program.Member
import Effect4.Laws.Program.Typed.Declared
/-! The connector of the landing: the present `Fits` is `Member` at the world's reading. It goes with
the present definition in the next commit. -/
set_option autoImplicit false

namespace Effect4.Program.Typed.Proto
open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Typed Effect4.Program.Sched

/-- One membership judgment: the shape step (`Val.obligations`) and a condition at each node. -/
inductive Mem (decls : TyDecls) (alloc : List String) (node : Val → Ty → Prop) : Val → Ty → Prop
  | left {v : Val} {l r : Ty} : Mem decls alloc node v l → Mem decls alloc node v (.union l r)
  | right {v : Val} {l r : Ty} : Mem decls alloc node v r → Mem decls alloc node v (.union l r)
  | unfold {v : Val} {t : Ty} {name : String} {body : Ty} :
      decls.unfold? t = some (name, body) → Mem decls alloc node v body → Mem decls alloc node v t
  | step {v : Val} {t : Ty} {ps : List (Val × Ty)} :
      decls.unfold? t = none → Val.obligations v t alloc = some ps → node v t →
      (∀ p ∈ ps, Mem decls alloc node p.1 p.2) → Mem decls alloc node v t

/-- Every change of the information read is one theorem: a larger allocation table, a weaker node. -/
theorem Mem.map {decls : TyDecls} {a b : List String} {n m : Val → Ty → Prop} (ext : Extends a b)
    (h : ∀ v t, n v t → m v t) {v : Val} {t : Ty} (d : Mem decls a n v t) : Mem decls b m v t := by
  induction d with
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | unfold hu _ ih => exact .unfold hu ih
  | step hu ho hn _ ih => exact .step hu (Val.obligations_mono ext ho) (h _ _ hn) ih

/-- What the world adds at a node: the handle leaves' declarations, `unknown`'s liveness, a
context's carriers, and an exit's shape-freedom. -/
def Declared (w : Typed.World) (v : Val) : Ty → Prop
  | .handle n => FitsAt [] w (fun _ _ => False) v (.handle n)
  | .fiberOf a e => FitsAt [] w (fun _ _ => False) v (.fiberOf a e)
  | .refOf a => FitsAt [] w (fun _ _ => False) v (.refOf a)
  | .deferredOf a e => FitsAt [] w (fun _ _ => False) v (.deferredOf a e)
  | .unknown => Live w v
  | .contextOf ks => FitsAt [] w (fun _ _ => False) v (.contextOf ks)
  | .exitOf _ _ => ∀ written c, v = Value.exitErr written → causeImage.ofVal written = some c → ShapeFree c
  | _ => True

theorem named_of_pairs {P : Val → Ty → Prop} (cs : List (String × Bool × Ty)) (ns xs : List Val) :
    ∀ {ps}, namedPairs cs ns xs = some ps → (∀ p ∈ ps, P p.1 p.2) →
      NamedFit (cs.map fun c => (c.1, c.2.1, fun x => P x c.2.2)) ns xs := by
  fun_induction namedPairs cs ns xs with
  | case1 => intro ps _ _; trivial
  | case2 _ _ _ ih => intro ps h hp; exact ⟨rfl, ih h hp⟩
  | case3 => intro ps h; cases h
  | case4 n o t cs ns x xs ih =>
    intro ps h hp
    obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [List.map_cons, NamedFit, ite_true]
    exact ⟨hp _ List.mem_cons_self, ih hq fun p hm => hp p (List.mem_cons_of_mem _ hm)⟩
  | case5 _ _ _ _ _ _ _ hne ih =>
    intro ps h hp
    simp only [List.map_cons, NamedFit, ite_eq_right hne]
    exact ⟨trivial, ih h hp⟩
  | case6 => intro ps h; cases h
  | case7 => intro ps h; cases h

theorem items_of_pairs {P : Val → Ty → Prop} (ts : List Ty) (xs : List Val) :
    ∀ {ps}, itemPairs ts xs = some ps → (∀ p ∈ ps, P p.1 p.2) →
      ItemsFit (ts.map fun t x => P x t) xs := by
  fun_induction itemPairs ts xs with
  | case1 => intro ps _ _; trivial
  | case2 t ts x xs ih =>
    intro ps h hp
    obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨hp _ List.mem_cons_self, ih hq fun p hm => hp p (List.mem_cons_of_mem _ hm)⟩
  | case3 => intro ps h; cases h

theorem entries_of_pairs {P : Val → Ty → Prop} (k t : Ty) (es : List Val) :
    ∀ {ps}, entryPairs k t es = some ps → (∀ p ∈ ps, P p.1 p.2) →
      ∀ e ∈ es, match e with | .pair a x => P a k ∧ P x t | _ => False := by
  fun_induction entryPairs k t es with
  | case1 => intro ps _ _ e he; cases he
  | case2 a x es ih =>
    intro ps h hp e he
    obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hp _ List.mem_cons_self, hp _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    · exact ih hq (fun p hm => hp p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) e he
  | case3 => intro ps h; cases h

theorem cause_of_pairs {P : Val → Ty → Prop} (e : Ty) (rs : List (Reason Err Defect FiberId Ann)) :
    ∀ {ps}, causeObligations e rs = some ps → (∀ p ∈ ps, P p.1 p.2) →
      ∀ r ∈ rs, match r with
        | .fail e' _ => ∃ v, valOfErr e' = some v ∧ P v e
        | .die _ _ | .interrupt _ _ => True := by
  fun_induction causeObligations e rs with
  | case1 => intro ps _ _ r hr; cases hr
  | case2 e' ann rs x hx ih =>
    intro ps h hp r hr
    obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨x, hx, hp _ List.mem_cons_self⟩
    · exact ih hq (fun p hm => hp p (List.mem_cons_of_mem _ hm)) r hr
  | case3 => intro ps h; cases h
  | case4 r rs hne ih =>
    intro ps h hp r' hr
    rcases List.mem_cons.mp hr with rfl | hr
    · cases r' with
      | fail e' ann => exact absurd rfl (hne e' ann)
      | die _ _ => trivial
      | interrupt _ _ => trivial
    · exact ih h hp r' hr

/-- The step back: the shape answered, the node's condition, and every child a member. -/
theorem fits_step {w : Typed.World} {v : Val} {t : Ty} {ps : List (Val × Ty)}
    (hu : w.types.unfold? t = none) (ho : Val.obligations v t w.state.externals.allocated = some ps)
    (hn : Declared w v t) (ih : ∀ p ∈ ps, Fits w p.1 p.2) : Fits w v t := by
  have leaf : ∀ u, shapeDecides u = true →
      Val.obligations v u w.state.externals.allocated =
        (if Val.hasTy v u w.state.externals.allocated then some [] else none) →
      Val.obligations v u w.state.externals.allocated = some ps → Fits w v u := by
    intro u hs he h
    rw [he] at h
    split at h
    · rename_i hv
      exact fits_of_hasTy_shapeDecides _ _ hs _ _ hv
    · cases h
  cases t with
  | handle | fiberOf | refOf | deferredOf | unknown | contextOf => exact hn
  | unit | nat | int | string | bool | lit | null | undefined | number | bytes =>
    exact leaf _ rfl rfl ho
  | never | var => cases ho
  | union => cases ho
  | app => cases ho
  | option a =>
    simp only [Val.obligations] at ho
    split at ho
    · trivial
    · cases ho; exact ih _ List.mem_cons_self
    · cases ho
  | list a =>
    simp only [Val.obligations] at ho
    split at ho
    · obtain ⟨ids, hi, rfl⟩ := Option.map_eq_some_iff.mp ho
      simp only [Fits, FitsAt, hi]
      exact fun id hid => ih _ (List.mem_map_of_mem (f := fun id => (Val.fiber id, a)) hid)
    · rename_i values hne
      cases ho
      exact fun x hx => ih _ (List.mem_map_of_mem (f := fun x => (x, a)) hx)
    · cases ho
  | prod a b =>
    simp only [Val.obligations] at ho
    split at ho
    · cases ho
      exact ⟨ih _ List.mem_cons_self, ih _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    · cases ho
  | except e a =>
    simp only [Val.obligations] at ho
    split at ho
    · cases ho; exact ih _ List.mem_cons_self
    · cases ho; exact ih _ List.mem_cons_self
    · cases ho
  | exitOf a e =>
    simp only [Val.obligations] at ho
    split at ho
    · cases ho; exact ih _ List.mem_cons_self
    · rename_i written
      obtain ⟨c, hc, hp⟩ := Option.bind_eq_some_iff.mp ho
      simp only [Fits, FitsAt, hc]
      exact ⟨cause_of_pairs (P := Fits w) e _ hp ih, hn written c rfl hc⟩
    · cases ho
  | causeOf e =>
    simp only [Val.obligations] at ho
    obtain ⟨c, hc, hp⟩ := Option.bind_eq_some_iff.mp ho
    simp only [Fits, FitsAt, hc]
    exact cause_of_pairs (P := Fits w) e _ hp ih
  | record fs =>
    simp only [Val.obligations] at ho
    obtain ⟨⟨ns, xs⟩, hr, hp⟩ := Option.bind_eq_some_iff.mp ho
    rw [fits_record w hr]
    exact named_of_pairs (P := Fits w) _ _ _ hp ih
  | map k t =>
    simp only [Val.obligations] at ho
    split at ho
    · split at ho
      · rename_i hs
        exact ⟨hs, entries_of_pairs (P := Fits w) k t _ ho ih⟩
      · cases ho
    · cases ho
  | tuple ts =>
    simp only [Val.obligations] at ho
    split at ho
    · rw [fits_tuple]
      exact items_of_pairs (P := Fits w) _ _ ho ih
    · cases ho

theorem fits_of_mem {w : Typed.World} {v : Val} {t : Ty}
    (d : Mem w.types w.state.externals.allocated (Declared w) v t) : Fits w v t := by
  induction d with
  | left _ ih => exact .inl ih
  | right _ ih => exact .inr ih
  | unfold hu _ ih => exact (fits_unfold hu).mpr ih
  | step hu ho hn _ ih => exact fits_step hu ho hn ih

/-- One level of the forward direction, at any oracle whose names are members. -/
theorem mem_of_fitsAt {decls : TyDecls} {w : Typed.World} {o : String → Val → Prop}
    {node : Val → Ty → Prop} (hnode : ∀ t v, FitsAt decls w o v t → node v t)
    (ho : ∀ name body v, decls.body? name = some body → o name v →
      ∀ args, Mem decls w.state.externals.allocated node v (.app name args)) :
    ∀ (t : Ty) (v : Val), FitsAt decls w o v t → Mem decls w.state.externals.allocated node v t := by
  intro t
  have leaf : ∀ u v, decls.unfold? u = none →
      Val.obligations v u w.state.externals.allocated =
        (if Val.hasTy v u w.state.externals.allocated then some [] else none) →
      (FitsAt decls w o v u → Val.hasTy v u w.state.externals.allocated = true) →
      FitsAt decls w o v u → Mem decls w.state.externals.allocated node v u := by
    intro u v hu he hb h
    exact .step hu (by rw [he, ite_eq_left (hb h)]) (hnode u v h) fun _ hp => absurd hp List.not_mem_nil
  induction t with
  | never | var => intro v h; exact h.elim
  | unit | nat | int | string | bool | handle | fiberOf | lit | refOf | deferredOf | unknown | null
  | undefined | number | bytes | contextOf =>
    intro v h
    exact leaf _ v rfl rfl (fun h => fitsAt_hasTy [] w o (fun _ => rfl) _ v h) h
  | union l r ihl ihr => intro v h; exact h.elim (fun h => .left (ihl v h)) (fun h => .right (ihr v h))
  | app name args _ =>
    intro v h
    simp only [FitsAt] at h
    split at h
    · rename_i body hb
      exact ho name body v hb h args
    · exact h.elim
  | option a ih =>
    intro v h
    have hn := hnode _ v h
    simp only [FitsAt] at h
    split at h
    · exact .step rfl rfl hn fun _ hp => absurd hp List.not_mem_nil
    · exact .step rfl rfl hn fun p hp => by
        rcases List.mem_singleton.mp hp with rfl
        exact ih _ h
    · exact h.elim
  | list a ih =>
    intro v h
    have hn := hnode _ v h
    simp only [FitsAt] at h
    split at h
    · split at h
      · rename_i ids hids
        refine .step rfl (ps := ids.map fun id => (Val.fiber id, a)) ?_ hn ?_
        · unfold Val.obligations
          simp only [hids, Option.map_some]
        · intro q hq
          obtain ⟨id, hid, rfl⟩ := List.mem_map.mp hq
          exact ih _ (h id hid)
      · exact h.elim
    · refine .step rfl rfl hn fun q hq => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
      exact ih x (h x hx)
    · exact h.elim
  | prod a b iha ihb =>
    intro v h
    have hn := hnode _ v h
    simp only [FitsAt] at h
    split at h
    · refine .step rfl rfl hn fun q hq => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact iha _ h.1
      · exact ihb _ h.2
    · exact h.elim
  | except e a ihe iha =>
    intro v h
    have hn := hnode _ v h
    simp only [FitsAt] at h
    split at h
    · exact .step rfl rfl hn fun q hq => by
        rcases List.mem_singleton.mp hq with rfl
        exact ihe _ h
    · exact .step rfl rfl hn fun q hq => by
        rcases List.mem_singleton.mp hq with rfl
        exact iha _ h
    · exact h.elim
  | exitOf a e iha ihe =>
    intro v h
    have hn := hnode _ v h
    simp only [FitsAt] at h
    split at h
    · exact .step rfl rfl hn fun q hq => by
        rcases List.mem_singleton.mp hq with rfl
        exact iha _ h
    · split at h
      · rename_i c hc
        obtain ⟨ps, hps, hall⟩ := causeObligations_of_fit e c.reasons h.1
        refine .step rfl (ps := ps) ?_ hn fun q hq => ?_
        · unfold Val.obligations
          simp only [hc, Option.bind_some]
          exact hps
        · obtain ⟨he, hq⟩ := hall q hq
          rw [he]
          exact ihe q.1 hq
      · exact h.elim
    · exact h.elim
  | causeOf e ih =>
    intro v h
    have hn := hnode _ v h
    simp only [FitsAt] at h
    split at h
    · rename_i c hc
      obtain ⟨ps, hps, hall⟩ := causeObligations_of_fit e c.reasons h
      refine .step rfl (ps := ps) ?_ hn fun q hq => ?_
      · unfold Val.obligations
        simp only [hc, Option.bind_some]
        exact hps
      · obtain ⟨he, hq⟩ := hall q hq
        rw [he]
        exact ih q.1 hq
    · exact h.elim
  | record fs ih =>
    intro v h
    have hn := hnode _ v h
    obtain ⟨ns, xs, hv, hfit⟩ := fitsAt_record_inv decls w o v fs h
    obtain ⟨ps, hps, hall⟩ :=
      namedPairs_of_namedFit (fun t x => FitsAt decls w o x t) (Ty.canon fs) ns xs hfit
    refine .step rfl (ps := ps) ?_ hn fun q hq => ?_
    · unfold Val.obligations
      simp only [hv, Option.bind_some]
      exact hps
    · obtain ⟨⟨c, hc, hce⟩, hq⟩ := hall q hq
      rw [← hce] at hq ⊢
      exact ih c (Ty.mem_canon hc) q.1 hq
  | map k t ihk iht =>
    intro v h
    have hn := hnode _ v h
    simp only [FitsAt] at h
    split at h
    · rename_i es
      obtain ⟨hs, he⟩ := h
      obtain ⟨ps, hps, hall⟩ := entryPairs_of_entries (PK := fun a => FitsAt decls w o a k)
        (PV := fun x => FitsAt decls w o x t) k t es he
      refine .step rfl (ps := ps) ?_ hn fun q hq => ?_
      · unfold Val.obligations
        simp only [hs, ite_true]
        exact hps
      · rcases hall q hq with ⟨he, hq⟩ | ⟨he, hq⟩
        · rw [he]; exact ihk q.1 hq
        · rw [he]; exact iht q.1 hq
    · exact h.elim
  | tuple ts ih =>
    intro v h
    have hn := hnode _ v h
    cases v
    case list xs =>
      rw [fitsAt_tuple] at h
      obtain ⟨ps, hps, hall⟩ := itemPairs_of_itemsFit (fun t x => FitsAt decls w o x t) ts xs h
      refine .step rfl hps hn fun q hq => ?_
      obtain ⟨hm, hq⟩ := hall q hq
      exact ih q.2 hm q.1 hq
    all_goals exact h.elim

theorem declared_of_fitsAt {decls : TyDecls} {w : Typed.World} {o : String → Val → Prop} :
    ∀ t v, FitsAt decls w o v t → Declared w v t := by
  intro t v h
  cases t with
  | handle | fiberOf | refOf | deferredOf | unknown | contextOf => exact h
  | exitOf a e =>
    intro written c hv hc
    subst hv
    simp only [FitsAt, hc] at h
    exact h.2
  | _ => trivial

/-- **`Fits` is the one judgment at the world's node condition.** -/
theorem fits_iff_mem {w : Typed.World} {v : Val} {t : Ty} :
    Fits w v t ↔ Mem w.types w.state.externals.allocated (Declared w) v t := by
  refine ⟨fun h => ?_, fits_of_mem⟩
  have hc : NamesClosed w.types w fun n u =>
      ∀ args, Mem w.types w.state.externals.allocated (Declared w) u (.app n args) := by
    intro n b u hb hu args
    refine .unfold (name := n) (body := b) ?_
      (mem_of_fitsAt declared_of_fitsAt (fun _ _ _ _ hx => hx) b u hu)
    simp only [TyDecls.unfold?, Ty.refName?, Option.bind_some, hb, Option.map_some]
  exact mem_of_fitsAt declared_of_fitsAt (fun _ _ u _ hu => hu _ hc) t v h


end Effect4.Program.Typed.Proto

namespace Effect4.Program.Typed
open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Sched

def Capability (w : World) (v : Val) : Ty → Prop
  | .handle target =>
    match v with
    | .handle kind index => HandleFits w kind index target
    | Value.savedMask (.bool _) => target = Ty.maskRestoreTarget
    | _ => target = Ty.contextTarget ∧
        ∃ ctx, Val.context? v = some ctx ∧ ServicesFit w ctx.services ∧ Live w v
  | .fiberOf a e =>
    match v with
    | Value.fiber index => FiberDeclared w ⟨index⟩ a e
    | _ => False
  | .refOf t =>
    match v with
    | Value.cell index => RefDeclared w ⟨index⟩ t
    | _ => False
  | .deferredOf a e =>
    match v with
    | Value.promise index => PromiseDeclared w ⟨index⟩ a e
    | _ => False
  | .unknown => Live w v
  | .contextOf keys =>
    ∃ ctx, Val.context? v = some ctx ∧ ctx.services.Satisfies keys ∧
      ServicesFit w ctx.services ∧ Live w v ∧
      ∀ key ∈ keys.elems, ∃ carrier value,
        w.serviceTy key = some carrier ∧ ctx.services.getV key = some value ∧
          FlatFits w value carrier
  | .exitOf _ _ => ∀ c, Val.cause? v = some c → ShapeFree c
  | _ => True

abbrev World.reading (w : World) : Reading :=
  ⟨w.types, w.state.externals.allocated, Capability w⟩

theorem proto_iff {r : Reading} {node : Val → Ty → Prop} (h : ∀ v t, node v t ↔ r.asks v t)
    {v : Val} {t : Ty} : Proto.Mem r.types r.allocated node v t ↔ Member r v t := by
  constructor
  · intro d
    induction d with
    | left _ ih => exact .left ih
    | right _ ih => exact .right ih
    | unfold hu _ ih => exact .unfold hu ih
    | step hu ho hn _ ih => exact .step hu ho ih ((h _ _).mp hn)
  · intro d
    induction d with
    | left _ ih => exact .left ih
    | right _ ih => exact .right ih
    | unfold hu _ ih => exact .unfold hu ih
    | step hu ho _ hn ih => exact .step hu ho ((h _ _).mpr hn) ih

theorem declared_iff {w : World} (v : Val) (t : Ty) : Proto.Declared w v t ↔ w.reading.asks v t := by
  cases t with
  | exitOf a e =>
    constructor
    · intro h c hc
      cases Val.cause?_exact hc
      exact h _ c rfl (causeImage.ofVal_toVal c)
    · intro h written c hv hc
      subst hv
      exact h c hc
  | _ => exact Iff.rfl

/-- **The present `Fits` is the new judgment at the world's reading.** -/
theorem fits_iff_member {w : World} {v : Val} {t : Ty} : Fits w v t ↔ Member w.reading v t :=
  Proto.fits_iff_mem.trans (proto_iff (r := w.reading) declared_iff)

end Effect4.Program.Typed
