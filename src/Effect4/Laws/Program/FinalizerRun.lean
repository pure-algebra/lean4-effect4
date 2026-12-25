import Effect4.Laws.Program.Registration.Run

/-!
# A source's finalizer starts no more often than its frame is pushed

A source is the path of an `onExit` node in the program. The bound sums the books of all fibers: in
one book, each start spends one earlier push of the same finalizer (`book_count`).

Placement (`AGENTS.md`, five points):

1. Concept `scope-lifetime-finalization` (concept 3 of `docs/core/semantics.md`), R11.
2. Question: the claim `finalizer-starts-bounded` (`starts_le_pushes`).
3. Reach: every program, row table, compile budget, decision history and path.
4. Does not establish: a bound on the pushes. A loop or a race can push one source's frame many
   times. No progress, no end of a finalizer and no host behavior follows.
5. Unlocks: a bound by source, for a program that is proved to push the frame once.
-/

set_option autoImplicit false

namespace Effect4.Program.FinalizerRun
open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Moves Effect4.Program.Registration

/-- Select the finalizer name of one stored `onExit` source. -/
def atPath (q : List Nat) : EffName → Bool
  | .fin p => p.path == q
  | _ => false

/-- The event pushes the frame of the source at `q`. -/
def registeredAt (q : List Nat) : REvent → Bool
  | .frame _ (.pushed (.onExit _ name _)) => atPath q name
  | _ => false

/-- The event starts the finalizer of the source at `q`. -/
def startedAt (q : List Nat) : REvent → Bool
  | .frame _ (.ranFinalizer name _) | .finalizerProgram _ name _ => atPath q name
  | _ => false

/-- The fiber of a frame event or of a finalizer's program. The other events count for no source. -/
def owner : REvent → FiberId
  | .frame id _ | .finalizerProgram id _ _ => id
  | _ => ⟨0⟩

theorem any_owner {α : Type} (pick : α → Bool) (x : α) (o id : FiberId) :
    (pick x && o == id) = (if o = id then some x else none).any pick := by
  by_cases h : o = id
  · rw [ite_eq_left h, h, beq_self_eq_true, Bool.and_true, Option.any_some]
  · rw [ite_eq_right h, beq_eq_false_iff_ne.mpr h, Bool.and_false, Option.any_none]

theorem startedAt_owner (q : List Nat) (id : FiberId) (e : REvent) :
    (startedAt q e && owner e == id) = (startedBy id e).any (atPath q) := by
  cases e with
  | frame o event => cases event with
    | ranFinalizer name exit => exact any_owner (atPath q) name o id
    | _ => rfl
  | finalizerProgram o name exit => exact any_owner (atPath q) name o id
  | _ => rfl

theorem registeredAt_owner (q : List Nat) (id : FiberId) (e : REvent) :
    (registeredAt q e && owner e == id) = (registeredBy id e).any fun f => atPath q f.1 := by
  cases e with
  | frame o event => cases event with
    | pushed frame => cases frame with
      | onExit body name flag => exact any_owner (fun f => atPath q f.1) (name, flag) o id
      | _ => rfl
    | _ => rfl
  | _ => rfl

/-- In one book, the starts of the picked finalizers and the picked open registrations are no more
than the picked registrations. -/
theorem book_count {id : FiberId} {word : List REvent} {live turn : List (Nat × EffName × Bool)}
    {spent : List (Nat × Nat)} {lost : List Nat} (book : Book id word live turn spent lost)
    (pick : EffName → Bool) :
    word.countP (fun e => (startedBy id e).any pick) + (live ++ turn).countP (fun e => pick e.2.1) ≤
      word.countP (fun e => (registeredBy id e).any fun f => pick f.1) := by
  induction book with
  | nil => exact Nat.le_refl 0
  | quiet _ quiet ih =>
    simp only [List.countP_append, List.countP_singleton, quiet.1, quiet.2.1, Option.any_none]
      at ih ⊢
    exact ih
  | register _ pushed ih =>
    simp only [List.countP_append, List.countP_cons, List.countP_nil, registeredBy_alone pushed,
      pushed, Option.any_none, Option.any_some, Bool.false_eq_true, ↓reduceIte] at ih ⊢
    omega
  | remove _ popped ih =>
    simp only [List.countP_append, List.countP_cons, List.countP_nil, (removedBy_alone popped).1,
      (removedBy_alone popped).2, Option.any_none] at ih ⊢
    omega
  | start _ started ih =>
    simp only [List.countP_append, List.countP_singleton, List.countP_nil,
      startedBy_alone started, started, Option.any_none, Option.any_some] at ih ⊢
    omega
  | lose _ _ ih =>
    simp only [List.countP_append, List.countP_nil] at ih ⊢
    omega

/-- Counts that are bounded at each owner are bounded. -/
theorem countP_le_of_owner (p q : REvent → Bool) : ∀ (n : Nat) (l : List REvent), l.length ≤ n →
    (∀ id, l.countP (fun x => p x && owner x == id) ≤ l.countP fun x => q x && owner x == id) →
      l.countP p ≤ l.countP q
  | _, [], _, _ => Nat.le_refl _
  | 0, _ :: _, le, _ => absurd le (Nat.not_succ_le_zero _)
  | n + 1, x :: rest, le, each => by
    rw [List.countP_eq_countP_filter_add _ p fun y => owner y == owner x,
      List.countP_eq_countP_filter_add _ q fun y => owner y == owner x]
    refine Nat.add_le_add ?_ (countP_le_of_owner p q n _ ?_ fun id => ?_)
    · rw [List.countP_filter, List.countP_filter]
      exact each _
    · rw [List.filter_cons, beq_self_eq_true]
      exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ le)
    · rw [List.countP_filter, List.countP_filter]
      by_cases same : id = owner x
      · have gone (r : REvent → Bool) : (fun y => (r y && owner y == id) && !(owner y == owner x)) =
            fun _ => false := by
          funext y
          rw [same, Bool.and_assoc, Bool.and_not_self, Bool.and_false]
        rw [gone p, gone q]
        exact Nat.le_refl _
      · have other (r : REvent → Bool) :
            (fun y => (r y && owner y == id) && !(owner y == owner x)) =
              fun y => r y && owner y == id := by
          funext y
          cases there : owner y == id
          · rw [Bool.and_false]; rfl
          · rw [eq_of_beq there, beq_eq_false_iff_ne.mpr same]; exact Bool.and_true _
        rw [other p, other q]
        exact each id

/-- **A source's finalizer starts no more often than its frame is pushed**, on every native decision
prefix. -/
@[semantics "scope-lifetime-finalization" (requirement := R11)]
theorem starts_le_pushes (p : NativeEff) (table : RowTable) (cf : Nat)
    (m : NativeMachine) (q : List Nat) (reached : Guard.Reachable p table cf m) :
    m.trace.countP (startedAt q) ≤ m.trace.countP (registeredAt q) := by
  refine countP_le_of_owner _ _ _ _ (Nat.le_refl _) fun id => ?_
  obtain ⟨_, _, _, book, _⟩ := (settled_reachable p table cf m reached).books id
  rw [funext (startedAt_owner q id), funext (registeredAt_owner q id)]
  exact Nat.le_trans (Nat.le_add_right _ _) (book_count book (atPath q))

end Effect4.Program.FinalizerRun
