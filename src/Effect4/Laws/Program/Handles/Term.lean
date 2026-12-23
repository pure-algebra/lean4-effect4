import Effect4.Laws.Program.Handles.Alphabet
import Effect4.Laws.Machine.Map
import Effect4.Laws.Machine.TermHandles

/-!
# The handle invariant at the compiled alphabet — Term

Evaluation of terms within environments and preservation of handle bounds across term evaluations.
-/

namespace Effect4.Program

open Effect4 Effect4.Machine
open Agreement

/-! ## Terms evaluate inside their environment -/

theorem Lit.toVal_keys (l : Lit) (v : Val) (h : l.toVal = some v) : v.keys = [] := by
  cases l with
  | unit => cases h; rfl
  | nat n => cases h; rfl
  | bool b => cases h; rfl
  | str s => cases h; rfl

/-- A list read back names only handles its value names: the value is that list, or the
snapshot that carries it (`Val.asList?_exact`). -/
theorem asList?_keys {v : Val} {vs : List Val} (h : Val.asList? v = some vs) :
    vs.flatMap Val.keys ⊆ v.keys := by
  rcases Val.asList?_exact h with rfl | rfl
  · rw [Val.keys_list]
    exact List.Subset.refl _
  · show vs.flatMap Val.keys ⊆ Val.keys (.list vs) ++ []
    rw [List.append_nil, Val.keys_list]
    exact List.Subset.refl _

theorem flatMap_subset_of_subset {α : Type} {f : α → List Handle} {l l' : List α} (h : l' ⊆ l) :
    l'.flatMap f ⊆ l.flatMap f := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact List.mem_flatMap.mpr ⟨a, h ha, hx⟩

/-- **A term's value names only handles its environment names**: it carries only the environment's
raw handle frames (`RawHandles.evalTerm_handles`), and a value's keys are its frames decoded
(`Val.keys_subset_of_handles`). Consumers: the layer hooks (`Handles/Layer.lean`) and the loop hooks
(`Handles/Hooks.lean`). -/
theorem evalTerm_keys (t : Term) (env : List Val) (v : Val) (h : evalTerm env t = some v) :
    v.keys ⊆ env.flatMap Val.keys :=
  Val.keys_subset_of_handles (RawHandles.evalTerm_handles t env v h)

theorem evalTerm_point_keys (t : Term) (p : Point) (v : Val) (h : evalTerm p.env t = some v) :
    v.keys ⊆ p.keys :=
  List.Subset.trans (evalTerm_keys t p.env v h) p.env_keys_subset

theorem exitOfVal_keys (v : Val) (e : ExitV) (h : exitOfVal v = some e) : exitKeys e ⊆ v.keys := by
  rw [exitImage.ofVal_exact h]
  cases e with
  | success x =>
    show x.keys ⊆ Val.keys (Val.exitOk x)
    rw [Val.keys_exitOk]
    exact List.Subset.refl _
  | failure c => exact List.nil_subset _

theorem awaitCellOf_keys (v : Val) (cell : DeferredKey) (h : NativeOp.awaitCellOf v = some cell) :
    Handle.promise cell ∈ v.keys := by
  unfold NativeOp.awaitCellOf at h
  split at h
  · injection h with h
    subst h
    simp only [Val.keys, Handle.ofCode_promise, Option.toList, List.mem_singleton]
  · exact nomatch h

/-- **A decoded store operation holds the request's handles and the environment's**: a
read-modify-write row hands the store the point's environment, whose values its binder term may
capture (decisions row 43), so the operation's handles are the cell and the environment's
(`SyncOp.keys`); every other row holds handles of its request alone. A step of the handle
invariant; its consumer is the compile's `perform` arm (`compileEff_keys`,
`Handles/Compile.lean`), which bounds the environment by the point's handles
(`Point.env_keys_subset`). -/
theorem syncOpOf_keys (op : NativeOp) (env : List Val) (v : Val) (o : SyncOp)
    (h : NativeOp.syncOpOf op env v = some o) :
    o.keys ⊆ v.keys ++ env.flatMap Val.keys := by
  unfold NativeOp.syncOpOf at h
  split at h <;> cases h <;> sub_tac norm [Val.keysList_eq_flatMap]

theorem tuple?_keys (v : Val) : ∀ vs, Val.tuple? v = some vs → vs.flatMap Val.keys ⊆ v.keys := by
  intro vs h
  rw [Val.tuple?_exact h, Val.tuple, Val.keys_list]
  exact List.Subset.refl _

theorem mapM_fiber_keys (g : Val → Option FiberId) (hg : ∀ v id, g v = some id → Handle.fiber id ∈ v.keys) :
    ∀ (vs : List Val) (ids : List FiberId), vs.mapM g = some ids → ids.map Handle.fiber ⊆ vs.flatMap Val.keys
  | [], ids, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    exact List.nil_subset _
  | v :: vs, ids, h => by
    simp only [List.mapM_cons, bind, pure] at h
    obtain ⟨id, hid, h'⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, hrest, hcons⟩ := Option.bind_eq_some_iff.mp h'
    simp only [Option.some.injEq] at hcons
    subst hcons
    simp only [List.map_cons, List.flatMap_cons]
    exact List.cons_subset.mpr ⟨List.mem_append_left _ (hg v id hid),
      List.Subset.trans (mapM_fiber_keys g hg vs rest hrest) (List.subset_append_right _ _)⟩

end Effect4.Program

/-! ## Registered frames

The raw handle frames of a term's value are its environment's: `RawHandles.evalTerm_handles`, in
`Laws/Machine/TermHandles.lean` since the state plan's T2, below the store laws that read it. -/

set_option autoImplicit false
namespace Effect4.Program.RawHandles
open Effect4 Effect4.Machine Effect4.Program

/-- Registered frames in, registered frames out. -/
theorem evalTerm_registered (t : Term) (env : List Val) (v : Val)
    (registered : ∀ x ∈ env, ∀ code ∈ Store.Val.handles x,
      (HandleKind.ofByte? code.1).isSome = true)
    (h : evalTerm env t = some v) :
    ∀ code ∈ Store.Val.handles v, (HandleKind.ofByte? code.1).isSome = true := by
  intro code member
  obtain ⟨x, hx, hcode⟩ := List.mem_flatMap.mp (evalTerm_handles t env v h member)
  exact registered x hx code hcode

end Effect4.Program.RawHandles
