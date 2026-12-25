import Effect4.Laws.Program.Registration.Frames
import Effect4.Laws.Program.TracedMoves

/-!
# A trace read as a book of registrations

A registration of a finalizer frame is a place of the trace: the place where a fiber pushes an
`onExit` frame. `Book` reads one fiber's events from the left. It keeps the open registrations as a
stack. A start spends the registration whose frame the fiber's last pop removed.

Placement (`AGENTS.md`, five points):

1. Concept `scope-lifetime-finalization` (concept 3 of `docs/core/semantics.md`), R11.
2. Question: a step of the claim `finalizer-registration-once`. `Book.reads` gives the facts that
   `Book.account` uses.
3. Reach: every trace of the native machine, at one fiber.
4. Does not establish: that a machine's trace has a book.
5. Unlocks: an account by identity, where a sum of weights counts names over all fibers.
-/

set_option autoImplicit false

namespace Effect4.Program.Registration
open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Moves

/-! ## A trace, read at one fiber -/

/-- The finalizer that an event of a fiber starts. The frame machine runs a finalizer in its arm,
and the fiber machine installs a finalizer's program. -/
def startedBy (id : FiberId) : REvent → Option EffName
  | .frame owner (.ranFinalizer name _) | .finalizerProgram owner name _ =>
    if owner = id then some name else none
  | _ => none

/-- The registration that an event of a fiber makes: a pushed `onExit` frame, with its flag. -/
def registeredBy (id : FiberId) : REvent → Option (EffName × Bool)
  | .frame owner (.pushed (.onExit _ name flag)) => if owner = id then some (name, flag) else none
  | _ => none

/-- The `onExit` frame of a fiber that an event removes. -/
def removedBy (id : FiberId) : REvent → Option (EffName × Bool)
  | .frame owner (.popped (.onExit _ name flag)) => if owner = id then some (name, flag) else none
  | _ => none

/-- An event with no part in a fiber's registrations. -/
def Quiet (id : FiberId) (event : REvent) : Prop :=
  startedBy id event = none ∧ registeredBy id event = none ∧ removedBy id event = none

/-- The finalizer of a `scoped` region's own frame: it closes the region's scope, and it starts
nothing when that scope holds nothing. -/
def ClosesRegion (name : EffName) : Prop := ∃ context scope, name = .scopedExit context scope

/-- **The book of one fiber.** It reads the trace from the left. A registration is named by its
place in the trace. `live` holds the registrations whose frame is on the stack, top first. `turn`
holds the one that a pop just removed. `spent` pairs each start with the registration it spends.
`lost` holds the registrations whose frame left the stack with no start. -/
inductive Book (id : FiberId) : List REvent → List (Nat × EffName × Bool) →
    List (Nat × EffName × Bool) → List (Nat × Nat) → List Nat → Prop
  | nil : Book id [] [] [] [] []
  | quiet {word live turn spent lost} (book : Book id word live turn spent lost) {event : REvent}
      (quiet : Quiet id event) : Book id (word ++ [event]) live turn spent lost
  | register {word live spent lost} (book : Book id word live [] spent lost) {event : REvent}
      {frame : EffName × Bool} (pushed : registeredBy id event = some frame) :
      Book id (word ++ [event]) ((word.length, frame) :: live) [] spent lost
  | remove {word live spent lost place frame} 
      (book : Book id word ((place, frame) :: live) [] spent lost)
      {event : REvent} (popped : removedBy id event = some frame) :
      Book id (word ++ [event]) live [(place, frame)] spent lost
  | start {word live spent lost place name flag}
      (book : Book id word live [(place, name, flag)] spent lost) {event : REvent}
      (started : startedBy id event = some name) :
      Book id (word ++ [event]) live [] ((word.length, place) :: spent) lost
  | lose {word live spent lost place name flag}
      (book : Book id word live [(place, name, flag)] spent lost)
      (may : flag = true ∨ ClosesRegion name) : Book id word live [] spent (place :: lost)

/-- Place `n` of a trace holds the registration `frame` of fiber `id`. -/
def RegisteredAt (word : List REvent) (id : FiberId) (n : Nat) (frame : EffName × Bool) : Prop :=
  word[n]?.bind (registeredBy id) = some frame

/-- Place `i` of a trace starts the finalizer `name` on fiber `id`. -/
def StartedAt (word : List REvent) (id : FiberId) (i : Nat) (name : EffName) : Prop :=
  word[i]?.bind (startedBy id) = some name

/-- The places that a book names. -/
abbrev places (live turn : List (Nat × EffName × Bool)) (spent : List (Nat × Nat))
    (lost : List Nat) : List Nat :=
  live.map Prod.fst ++ (turn.map Prod.fst ++ (spent.map Prod.snd ++ lost))

/-- What a book says of its trace. -/
structure Book.Reads (id : FiberId) (word : List REvent) (live turn : List (Nat × EffName × Bool))
    (spent : List (Nat × Nat)) (lost : List Nat) : Prop where
  once : (places live turn spent lost).Nodup
  here : ∀ n, n ∈ places live turn spent lost ↔ ∃ frame, RegisteredAt word id n frame
  open_ : ∀ e ∈ live ++ turn, RegisteredAt word id e.1 e.2
  pairs : ∀ i n, (i, n) ∈ spent → n < i ∧ ∃ name flag, RegisteredAt word id n (name, flag) ∧
    StartedAt word id i name
  starts : (spent.map Prod.fst).Nodup
  every : ∀ i, i ∈ spent.map Prod.fst ↔ ∃ name, StartedAt word id i name
  gone : ∀ n ∈ lost, ∃ name flag, RegisteredAt word id n (name, flag) ∧
    (flag = true ∨ ClosesRegion name)

theorem at_snoc {α : Type} (read : REvent → Option α) (word : List REvent) (event : REvent)
    (n : Nat) (x : α) : (word ++ [event])[n]?.bind read = some x ↔
      word[n]?.bind read = some x ∨ n = word.length ∧ read event = some x := by
  rcases Nat.lt_trichotomy n word.length with less | rfl | more
  · rw [List.getElem?_append_left less]
    exact ⟨.inl, fun h => h.elim id fun h => absurd h.1 (Nat.ne_of_lt less)⟩
  · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_eq_none (Nat.le_refl _)]
    exact ⟨fun h => .inr ⟨rfl, h⟩, fun h => h.elim (fun h => (nomatch h)) (·.2)⟩
  · rw [List.getElem?_append_right (Nat.le_of_lt more), List.getElem?_eq_none (Nat.le_of_lt more),
      List.getElem?_eq_none (Nat.sub_pos_of_lt more)]
    exact ⟨fun h => (nomatch h), fun h => h.elim (fun h => nomatch h)
      fun h => absurd h.1.symm (Nat.ne_of_lt more)⟩

theorem RegisteredAt.below {word : List REvent} {id : FiberId} {n : Nat} {frame : EffName × Bool}
    (held : RegisteredAt word id n frame) : n < word.length := by
  refine Nat.lt_of_not_le fun le => ?_
  rw [RegisteredAt, List.getElem?_eq_none le] at held
  cases held

theorem StartedAt.below {word : List REvent} {id : FiberId} {i : Nat} {name : EffName}
    (held : StartedAt word id i name) : i < word.length := by
  refine Nat.lt_of_not_le fun le => ?_
  rw [StartedAt, List.getElem?_eq_none le] at held
  cases held

/-- An event has one part at most in a fiber's registrations. -/
theorem registeredBy_alone {id : FiberId} {event : REvent} {frame : EffName × Bool}
    (h : registeredBy id event = some frame) : startedBy id event = none := by
  unfold registeredBy at h
  split at h
  · rfl
  · cases h

theorem removedBy_alone {id : FiberId} {event : REvent} {frame : EffName × Bool}
    (h : removedBy id event = some frame) :
    startedBy id event = none ∧ registeredBy id event = none := by
  unfold removedBy at h
  split at h
  · exact ⟨rfl, rfl⟩
  · cases h

theorem startedBy_alone {id : FiberId} {event : REvent} {name : EffName}
    (h : startedBy id event = some name) : registeredBy id event = none := by
  unfold startedBy at h
  split at h
  · rfl
  · rfl
  · cases h

/-- **A book reads its trace.** Each registration has one place in the book, and each start one
pair. -/
theorem Book.reads {id : FiberId} {word : List REvent} {live turn : List (Nat × EffName × Bool)}
    {spent : List (Nat × Nat)} {lost : List Nat} (book : Book id word live turn spent lost) :
    Book.Reads id word live turn spent lost := by
  have old {t : List REvent} {n frame} (e : REvent) (h : RegisteredAt t id n frame) :
      RegisteredAt (t ++ [e]) id n frame := (at_snoc _ _ _ _ _).mpr (.inl h)
  have oldStart {t : List REvent} {n name} (e : REvent) (h : StartedAt t id n name) :
      StartedAt (t ++ [e]) id n name := (at_snoc _ _ _ _ _).mpr (.inl h)
  -- an event that makes no registration keeps the registrations; so for the starts
  have same {t : List REvent} {e : REvent} (none_ : registeredBy id e = none) (n frame) :
      RegisteredAt (t ++ [e]) id n frame ↔ RegisteredAt t id n frame :=
    (at_snoc _ _ _ _ _).trans
      ⟨fun h => h.elim (fun h => h) fun h => (nomatch none_.symm.trans h.2), .inl⟩
  have sameStart {t : List REvent} {e : REvent} (none_ : startedBy id e = none) (n name) :
      StartedAt (t ++ [e]) id n name ↔ StartedAt t id n name :=
    (at_snoc _ _ _ _ _).trans
      ⟨fun h => h.elim (fun h => h) fun h => (nomatch none_.symm.trans h.2), .inl⟩
  induction book with
  | nil => exact ⟨List.nodup_nil, fun n => ⟨fun h => (nomatch h), fun ⟨_, h⟩ => (nomatch h)⟩,
      (fun _ h => nomatch h), (fun _ _ h => nomatch h), List.nodup_nil,
      fun n => ⟨fun h => (nomatch h), fun ⟨_, h⟩ => (nomatch h)⟩, (fun _ h => nomatch h)⟩
  | @quiet word live turn spent lost book e quiet ih =>
    refine ⟨ih.once, fun n => (ih.here n).trans (exists_congr fun f => (same quiet.2.1 n f).symm),
      fun x m => old e (ih.open_ x m), fun i n m => ?_, ih.starts,
      fun i => (ih.every i).trans (exists_congr fun f => (sameStart quiet.1 i f).symm),
      fun n m => ?_⟩
    · obtain ⟨less, name, flag, reg, start⟩ := ih.pairs i n m
      exact ⟨less, name, flag, old e reg, oldStart e start⟩
    · obtain ⟨name, flag, reg, why⟩ := ih.gone n m
      exact ⟨name, flag, old e reg, why⟩
  | @register word live spent lost book e frame pushed ih =>
    have fresh : word.length ∉ places live [] spent lost := fun h =>
      ((ih.here _).mp h).elim fun _ held => Nat.lt_irrefl _ held.below
    have calm := sameStart (t := word) (registeredBy_alone pushed)
    refine ⟨List.nodup_cons.mpr ⟨fresh, ih.once⟩, fun n => ?_, fun x m => ?_, fun i n m => ?_,
      ih.starts, fun i => (ih.every i).trans (exists_congr fun f => (calm i f).symm),
      fun n m => ?_⟩
    · refine (List.mem_cons (a := n) (b := word.length)).trans ⟨fun h => ?_, fun ⟨f, h⟩ => ?_⟩
      · rcases h with rfl | h
        · exact ⟨frame, (at_snoc _ _ _ _ _).mpr (.inr ⟨rfl, pushed⟩)⟩
        · exact ((ih.here n).mp h).imp fun _ => old e
      · rcases (at_snoc _ _ _ _ _).mp h with h | h
        · exact .inr ((ih.here n).mpr ⟨f, h⟩)
        · exact .inl h.1
    · rcases List.mem_cons.mp m with rfl | m
      · exact (at_snoc _ _ _ _ _).mpr (.inr ⟨rfl, pushed⟩)
      · exact old e (ih.open_ x m)
    · obtain ⟨less, name, flag, reg, start⟩ := ih.pairs i n m
      exact ⟨less, name, flag, old e reg, oldStart e start⟩
    · obtain ⟨name, flag, reg, why⟩ := ih.gone n m
      exact ⟨name, flag, old e reg, why⟩
  | @remove word live spent lost place frame book e popped ih =>
    have alone := removedBy_alone popped
    have moved : (places live [(place, frame)] spent lost).Perm
        (places ((place, frame) :: live) [] spent lost) := List.perm_middle
    refine ⟨moved.nodup_iff.mpr ih.once, fun n => moved.mem_iff.trans ((ih.here n).trans
      (exists_congr fun f => (same alone.2 n f).symm)), fun x m => old e (ih.open_ x ?_),
      fun i n m => ?_, ih.starts,
      fun i => (ih.every i).trans (exists_congr fun f => (sameStart alone.1 i f).symm),
      fun n m => ?_⟩
    · rw [List.append_nil]
      rcases List.mem_append.mp m with m | m
      · exact List.mem_cons_of_mem _ m
      · cases List.mem_singleton.mp m; exact List.mem_cons_self
    · obtain ⟨less, name, flag, reg, start⟩ := ih.pairs i n m
      exact ⟨less, name, flag, old e reg, oldStart e start⟩
    · obtain ⟨name, flag, reg, why⟩ := ih.gone n m
      exact ⟨name, flag, old e reg, why⟩
  | @start word live spent lost place name flag book e started ih =>
    have mine : RegisteredAt word id place (name, flag) :=
      ih.open_ (place, name, flag) (List.mem_append_right _ (List.mem_singleton_self _))
    have now : StartedAt (word ++ [e]) id word.length name :=
      (at_snoc _ _ _ _ _).mpr (.inr ⟨rfl, started⟩)
    refine ⟨ih.once, fun n => (ih.here n).trans
      (exists_congr fun f => (same (startedBy_alone started) n f).symm),
      fun x m => old e (ih.open_ x ?_), fun i n m => ?_,
      List.nodup_cons.mpr ⟨fun h => ?_, ih.starts⟩, fun i => ?_, fun n m => ?_⟩
    · rw [List.append_nil] at m; exact List.mem_append_left _ m
    · rcases List.mem_cons.mp m with same | m
      · cases same; exact ⟨mine.below, name, flag, old e mine, now⟩
      · obtain ⟨less, name, flag, reg, start⟩ := ih.pairs i n m
        exact ⟨less, name, flag, old e reg, oldStart e start⟩
    · obtain ⟨_, h⟩ := (ih.every _).mp h
      exact Nat.lt_irrefl _ h.below
    · refine (List.mem_cons (a := i) (b := word.length)).trans ⟨fun h => ?_, fun ⟨f, h⟩ => ?_⟩
      · rcases h with rfl | h
        · exact ⟨name, now⟩
        · exact ((ih.every i).mp h).imp fun _ => oldStart e
      · rcases (at_snoc _ _ _ _ _).mp h with h | h
        · exact .inr ((ih.every i).mpr ⟨f, h⟩)
        · exact .inl h.1
    · obtain ⟨name, flag, reg, why⟩ := ih.gone n m
      exact ⟨name, flag, old e reg, why⟩
  | @lose word live spent lost place name flag book may ih =>
    have moved : (places live [] spent (place :: lost)).Perm
        (places live [(place, name, flag)] spent lost) :=
      List.Perm.append_left _ List.perm_middle
    refine ⟨moved.nodup_iff.mpr ih.once, fun n => moved.mem_iff.trans (ih.here n),
      fun x m => ih.open_ x ?_, ih.pairs, ih.starts, ih.every, fun n m => ?_⟩
    · rw [List.append_nil] at m; exact List.mem_append_left _ m
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨name, flag, ih.open_ (n, name, flag)
          (List.mem_append_right _ (List.mem_singleton_self _)), may⟩
      · exact ih.gone n m

end Effect4.Program.Registration
