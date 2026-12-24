import Effect4.Laws.Machine.Edit

/-!
# Laws.Machine.Keeps — what a primitive machine update leaves alone

The unary `Keeps` ladder of slice 5 (M4): `Keeps proj step` says `step` does not change the
projection `proj`. The primitive edits declare their written field in `Edit.writes`.
The update and emit field rows consume the single `Edit.frame` law.
A fiber lookup at another id is unchanged by an update. Transition proofs (M6) compose these
instead of re-reading the whole record. A projection equation licenses reuse only for a predicate that
factors through that projection; coupled fields need their joint relation (monotonicity review,
2026-09-21).
-/

set_option autoImplicit false
namespace Effect4.Machine

universe u v w₁ w₂

/-- `step` leaves the projection `proj` as it was. -/
def Keeps {S : Sort w₁} {P : Sort w₂} (proj : S → P) (step : S → S) : Prop := ∀ s, proj (step s) = proj s

theorem Keeps.comp {S : Sort w₁} {P : Sort w₂} {proj : S → P} {s t : S → S}
    (hs : Keeps proj s) (ht : Keeps proj t) : Keeps proj (t ∘ s) :=
  fun x => (ht (s x)).trans (hs x)

theorem Keeps.id {S : Sort w₁} {P : Sort w₂} (proj : S → P) : Keeps proj (fun s => s) := fun _ => rfl

/-- A left-to-right word keeps a projection when each step keeps it.
The machine edit word consumes this frame rule. -/
theorem Keeps.foldl {S : Type w₁} {P : Sort w₂} {A : Type u}
    (proj : S → P) (step : A → S → S) (word : List A)
    (kept : ∀ entry ∈ word, Keeps proj (step entry)) :
    Keeps proj (fun s => word.foldl (fun held entry => step entry held) s) := by
  intro s
  induction word generalizing s with
  | nil => rfl
  | cons entry rest ih =>
    exact (ih (fun next member => kept next (List.mem_cons_of_mem entry member)) _).trans
      (kept entry List.mem_cons_self s)

namespace RunMachine
variable {ν σ : Type u} {β : Type v} {ε δ ι α χ : Type u} {St : Type (max u v)}
  {κ φ η : Type (max u v)}

/-! ## Replacing a fiber keeps every other field -/

section update
variable (f : RunFiber ν σ β ε δ ι α χ κ φ)

theorem update_keeps_trace : Keeps (fun m : RunMachine ν σ β ε δ ι α χ St κ φ η => m.trace) (·.update f) :=
  fun m => Edit.frame (.update f) .trace m (by intro impossible; cases impossible)

/-- Replacing a fiber keeps the fiber ids, in order. -/
theorem update_keeps_ids :
    Keeps (fun m : RunMachine ν σ β ε δ ι α χ St κ φ η => m.fibers.map (·.id)) (·.update f) := by
  intro m
  simp only [update, List.map_map]
  congr 1
  funext g
  simp only [Function.comp_apply]
  split
  · rename_i h
    exact h.symm
  · rfl

end update

/-! ## The fiber table

Every proof family reads and edits the table through `fiber?` and `update`. Their laws are stated
here once, for any machine; the guard and the typed layer name the instances they use. -/

section table
variable {m : RunMachine ν σ β ε δ ι α χ St κ φ η} {f g : RunFiber ν σ β ε δ ι α χ κ φ} {id : FiberId}

/-- A fiber that a lookup finds has the lookup's id. -/
theorem id_of_fiber? (h : m.fiber? id = some f) : f.id = id :=
  of_decide_eq_true (List.find?_some (p := fun g : RunFiber ν σ β ε δ ι α χ κ φ => decide (g.id = id)) h)

/-- A fiber that a lookup finds is in the table. -/
theorem mem_of_fiber? (h : m.fiber? id = some f) : f ∈ m.fibers := List.mem_of_find?_eq_some h

/-- With distinct ids, a member is what its id looks up. -/
theorem fiber?_of_mem (nodup : (m.fibers.map RunFiber.id).Nodup) (hf : f ∈ m.fibers) :
    m.fiber? f.id = some f := by
  unfold RunMachine.fiber?
  generalize m.fibers = fibers at nodup hf
  induction fibers with
  | nil => cases hf
  | cons x rest ih =>
    rw [List.map_cons, List.nodup_cons] at nodup
    rw [List.find?_cons]
    rcases List.mem_cons.mp hf with rfl | there
    · rw [decide_eq_true rfl]
    · have hne : x.id ≠ f.id := fun h => nodup.1 (h ▸ List.mem_map_of_mem there)
      rw [decide_eq_false hne]
      exact ih nodup.2 there

/-- **A lookup after a replacement** is the old lookup, with the replaced fiber exchanged. -/
theorem fiber?_update (m : RunMachine ν σ β ε δ ι α χ St κ φ η) (g : RunFiber ν σ β ε δ ι α χ κ φ)
    (id : FiberId) :
    (m.update g).fiber? id = (m.fiber? id).map (fun x => if x.id = g.id then g else x) := by
  unfold RunMachine.update RunMachine.fiber?
  rw [List.find?_map]
  have hp : ((fun x : RunFiber ν σ β ε δ ι α χ κ φ => decide (x.id = id)) ∘
      fun x => if x.id = g.id then g else x) = fun x => decide (x.id = id) := by
    funext x
    by_cases hx : x.id = g.id
    · rw [Function.comp_apply, ite_eq_left hx, hx]
    · rw [Function.comp_apply, ite_eq_right hx]
  rw [hp]

/-- The id of a fiber the machine holds finds its replacement. -/
theorem fiber?_update_self (hf : m.fiber? id = some f) (g : RunFiber ν σ β ε δ ι α χ κ φ)
    (hid : g.id = id) : (m.update g).fiber? id = some g := by
  rw [fiber?_update, hf, Option.map_some, ite_eq_left ((id_of_fiber? hf).trans hid.symm)]

/-- A lookup at another id is untouched by replacing a fiber. -/
theorem fiber?_update_other (hne : id ≠ g.id) : (m.update g).fiber? id = m.fiber? id := by
  rw [fiber?_update]
  cases h : m.fiber? id with
  | none => rfl
  | some x => rw [Option.map_some, id_of_fiber? h, ite_eq_right hne]

/-- `update_keeps_ids`, as the equation a rewrite reads. -/
theorem update_ids (m : RunMachine ν σ β ε δ ι α χ St κ φ η) (g : RunFiber ν σ β ε δ ι α χ κ φ) :
    (m.update g).fibers.map RunFiber.id = m.fibers.map RunFiber.id := update_keeps_ids g m

/-- A member after a replacement is the replacement, or an old fiber at another id. -/
theorem mem_update (hx : f ∈ (m.update g).fibers) : f = g ∨ (f ∈ m.fibers ∧ f.id ≠ g.id) := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  by_cases h : y.id = g.id
  · rw [ite_eq_left h]
    exact Or.inl rfl
  · rw [ite_eq_right h]
    exact Or.inr ⟨hy, h⟩

end table

/-! ## Appending to the trace keeps every other field -/

section emit
variable (events : List (RunEvent ν σ β ε δ ι α χ κ η))

-- A lookup through `emit` is `RunMachine.fiber?_emit` (`Laws/Machine/Clauses.lean`).

end emit

section fiberEdits
variable [DecidableEq ε] [DecidableEq δ] [DecidableEq ι] [DecidableEq α]
  [FiberCore ν β ε δ ι α κ φ]

/-- Message interpretation changes only the fiber table and requests only evaluation commands.
Concept: reactive-scheduling, R11, serving command-moves and source-location preservation.
Consumers: guard reservation and native source ownership after settlement.
This states no validity or cause provenance of the edited records. -/
theorem applyFiberEdit_shape (edit : FiberEdit ε δ ι α)
    (m : RunMachine ν σ β ε δ ι α χ St κ φ η) :
    (applyFiberEdit edit m).1 = {m with fibers := (applyFiberEdit edit m).1.fibers} ∧
    ∀ command ∈ (applyFiberEdit edit m).2, ∃ target, command = Cmd.evaluate target := by
  cases edit with
  | observe target observer =>
    simp only [applyFiberEdit, observe, modify]
    split
    all_goals exact ⟨rfl, by intro command member; cases member⟩
  | dropToken token => exact ⟨rfl, by intro command member; cases member⟩
  | interrupt target cause =>
    simp only [applyFiberEdit]
    split
    · exact ⟨rfl, by intro command member; cases member⟩
    · refine ⟨rfl, ?_⟩
      split
      · intro command member
        exact ⟨target, List.mem_singleton.mp member⟩
      · intro command member
        cases member

/-- The whole word has the same footprint, with command order retained by the actual fold. -/
theorem applyFiberEdits_shape (edits : List (FiberEdit ε δ ι α))
    (m : RunMachine ν σ β ε δ ι α χ St κ φ η) :
    (applyFiberEdits edits m).1 = {m with fibers := (applyFiberEdits edits m).1.fibers} ∧
    ∀ command ∈ (applyFiberEdits edits m).2, ∃ target, command = Cmd.evaluate target := by
  unfold applyFiberEdits
  suffices ∀ acc : RunMachine ν σ β ε δ ι α χ St κ φ η × List (Cmd ν σ β ε δ ι α κ),
      (∀ command ∈ acc.2, ∃ target, command = Cmd.evaluate target) →
      let next := edits.foldl (fun held edit =>
        let changed := applyFiberEdit edit held.1
        (changed.1, held.2 ++ changed.2)) acc
      next.1 = {acc.1 with fibers := next.1.fibers} ∧
        ∀ command ∈ next.2, ∃ target, command = Cmd.evaluate target from
    this (m, []) (by intro command member; cases member)
  intro acc commands
  induction edits generalizing acc with
  | nil => exact ⟨rfl, commands⟩
  | cons edit rest ih =>
    have shape := applyFiberEdit_shape edit acc.1
    have appended : ∀ command ∈ acc.2 ++ (applyFiberEdit edit acc.1).2,
        ∃ target, command = Cmd.evaluate target := by
      intro command member
      rcases List.mem_append.mp member with old | new
      · exact commands command old
      · exact shape.2 command new
    have next := ih ((applyFiberEdit edit acc.1).1,
      acc.2 ++ (applyFiberEdit edit acc.1).2) appended
    have replace (fibers : List (RunFiber ν σ β ε δ ι α χ κ φ)) :
        {(applyFiberEdit edit acc.1).1 with fibers} = {acc.1 with fibers} :=
      congrArg (fun held : RunMachine ν σ β ε δ ι α χ St κ φ η => {held with fibers}) shape.1
    exact ⟨next.1.trans (replace _), next.2⟩

theorem applyFiberEdit_state (edit : FiberEdit ε δ ι α)
    (m : RunMachine ν σ β ε δ ι α χ St κ φ η) : (applyFiberEdit edit m).1.state = m.state := by
  have same := congrArg (fun held : RunMachine ν σ β ε δ ι α χ St κ φ η => held.state)
    (applyFiberEdit_shape edit m).1
  exact same

end fiberEdits

end RunMachine
end Effect4.Machine
