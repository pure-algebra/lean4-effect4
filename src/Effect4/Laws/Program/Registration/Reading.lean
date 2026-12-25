import Effect4.Laws.Program.Registration.Book

/-!
# The trace names the registration that each start spends

`readBook` is a fold of the trace at one fiber. A start spends the registration whose frame the
fiber's last pop removed. A start with no such frame has no reading. So the pairing of starts with
registrations is a function of the trace, and no other pairing counts.

Placement (`AGENTS.md`, five points):

1. Concept `scope-lifetime-finalization` (concept 3 of `docs/core/semantics.md`), R11.
2. Question: a step of the claims `finalizer-registration-once` and `finalizer-exit-settles`.
   `Book.reading` says that a book is this fold's answer. Consumer: `reading_accounts`.
3. Reach: every trace and fiber that has a book.
4. Does not establish: that a trace has a book. `settled_reachable` gives one at every reachable
   machine.
5. Unlocks: a claim that names the registration of a start, where a count of names cannot.
-/

set_option autoImplicit false

namespace Effect4.Program.Registration
open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Moves

/-- What one fiber's events say of its registrations. `turn` is the frame that the last pop took. -/
structure Reading where
  size : Nat := 0
  live : List (Nat × EffName × Bool) := []
  turn : Option (Nat × EffName × Bool) := none
  spent : List (Nat × Nat) := []
  lost : List Nat := []
deriving DecidableEq

/-- A frame that no start followed is lost. -/
def Reading.close (r : Reading) : Reading :=
  {r with turn := none, lost := (r.turn.toList.map Prod.fst) ++ r.lost}

/-- One event. A start with no removed frame of its name, and a pop of another frame than the
top one, have no reading. -/
def Reading.next (id : FiberId) (r : Reading) (event : REvent) : Option Reading :=
  match startedBy id event, registeredBy id event, removedBy id event with
  | some name, _, _ => match r.turn with
    | some (place, held, _) => if held = name then
        some {r with size := r.size + 1, turn := none, spent := (r.size, place) :: r.spent}
      else none
    | none => none
  | none, some frame, _ =>
    some {r.close with size := r.size + 1, live := (r.size, frame) :: r.live}
  | none, none, some frame => match r.live with
    | (place, held) :: live => if held = frame then
        some {r.close with size := r.size + 1, live, turn := some (place, frame)}
      else none
    | [] => none
  | none, none, none => some {r with size := r.size + 1}

/-- **The book of a trace.** -/
def readBook (id : FiberId) (word : List REvent) : Option Reading :=
  word.foldl (fun r event => r.bind (·.next id event)) (some {})

theorem readBook_snoc (id : FiberId) (word : List REvent) (event : REvent) :
    readBook id (word ++ [event]) = (readBook id word).bind (·.next id event) :=
  List.foldl_append ..

/-- **A book is the trace's own reading.** -/
theorem Book.reading {id : FiberId} {word : List REvent} {live turn : List (Nat × EffName × Bool)}
    {spent : List (Nat × Nat)} {lost : List Nat} (book : Book id word live turn spent lost) :
    ∃ r, readBook id word = some r ∧ r.size = word.length ∧ r.live = live ∧ r.spent = spent ∧
      (turn = [] ∧ r.close.lost = lost ∨ ∃ e, turn = [e] ∧ r.turn = some e ∧ r.lost = lost) := by
  induction book with
  | nil => exact ⟨{}, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  | quiet _ quiet ih =>
    obtain ⟨r, read, size, live, spent, rest⟩ := ih
    refine ⟨{r with size := r.size + 1}, ?_, by rw [List.length_append, size]; rfl, live, spent,
      rest⟩
    rw [readBook_snoc, read, Option.bind_some, Reading.next, quiet.1, quiet.2.1, quiet.2.2]
  | register _ pushed ih =>
    obtain ⟨r, read, size, live, spent, rest⟩ := ih
    obtain ⟨_, lost⟩ | ⟨_, h, _⟩ := rest
    · refine ⟨{r.close with size := r.size + 1, live := (r.size, _) :: r.live}, ?_,
        by rw [List.length_append, size]; rfl, by rw [size, live], spent, .inl ⟨rfl, lost⟩⟩
      rw [readBook_snoc, read, Option.bind_some, Reading.next, registeredBy_alone pushed, pushed]
    · cases h
  | remove _ popped ih =>
    obtain ⟨r, read, size, live, spent, rest⟩ := ih
    obtain ⟨_, lost⟩ | ⟨_, h, _⟩ := rest
    · refine ⟨{r.close with size := r.size + 1, live := _, turn := some _}, ?_,
        by rw [List.length_append, size]; rfl, rfl, spent, .inr ⟨_, rfl, rfl, lost⟩⟩
      have alone := removedBy_alone popped
      rw [readBook_snoc, read, Option.bind_some, Reading.next, alone.1, alone.2, popped, live]
      exact ite_eq_left rfl
    · cases h
  | start _ started ih =>
    obtain ⟨r, read, size, live, spent, rest⟩ := ih
    obtain ⟨h, _⟩ | ⟨_, h, turn, lost⟩ := rest
    · cases h
    · cases h
      refine ⟨{r with size := r.size + 1, turn := none, spent := (r.size, _) :: r.spent}, ?_,
        by rw [List.length_append, size]; rfl, live, by rw [size, spent], .inl ⟨rfl, lost⟩⟩
      rw [readBook_snoc, read, Option.bind_some, Reading.next, started, turn]
      exact ite_eq_left rfl
  | lose _ _ ih =>
    obtain ⟨r, read, size, live, spent, rest⟩ := ih
    obtain ⟨h, _⟩ | ⟨e, h, turn, lost⟩ := rest
    · cases h
    · cases h
      exact ⟨r, read, size, live, spent, .inl ⟨rfl, by rw [Reading.close, turn, lost]; rfl⟩⟩

end Effect4.Program.Registration
