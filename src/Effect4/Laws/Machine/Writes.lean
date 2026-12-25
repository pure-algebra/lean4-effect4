import Effect4.Laws.Machine.Keeps
import Effect4.Laws.Machine.RaceLookup
import Effect4.Laws.Machine.Approximation

/-!
# What one command wrote

`driveStep` returns a rebuilt machine, so each invariant used to open its helpers again. Here one
relation says what a command wrote, and what its producer knew at each write.

A `StepPlace` is the machine and the work in hand: the commands, the owed resumes and the addressed
messages that the step has not run yet. A command opens once (`Opens`): it installs code, launches a
child, publishes an exit or evaluates a fiber. Then it runs writes (`Write`). `driveStep_writes`
    splits
each of the 18 commands so, for any code, saved state and evaluator. An invariant that each opening
    and
each write keeps is then kept by each command (`Writes.keeps`).

Placement (`AGENTS.md`, five points), shared by the declarations below:

1. Concept `reactive-scheduling` (concept 4 of `docs/core/semantics.md`).
2. Question: steps of the claims `handles-minted`, `command-moves` and `ledger-run`. The relation is
    no
   claim of its own.
3. Reach: every command, machine, interpreter and evaluator. An evaluation is a premise of its
    opening:
   the relation says nothing of what the evaluator does.
4. Does not establish: the converse. A run of writes need not be a step, so the relation proves
   invariants and no equality of results. It drops tests that `driveStep` made and that no consumer
   reads: a fiber that starts may be parked here (`RowWrite.start`), a loop command names no owner
   (`Puts.loop`), and an awaited token is not tied to its observer (`Puts.await`). It says nothing
       of
   the order of the commands left
       (`driveStep_emitted`, `src/Effect4/Laws/Program/CommandQueue.lean`).
5. Unlocks: an invariant of the machine is one case for each write (requirements R9 and R11).
-/
set_option autoImplicit false
namespace Effect4.Machine
open Effect4
universe u v

section
variable {ν σ : Type u} {β : Type v} {ε δ ι α χ : Type u} {St : Type (max u v)}
    {κ φ η : Type (max u v)}

/-- Work that a step holds and has not run: a command, an owed resume, an addressed message. -/
inductive StepWork (ν σ : Type u) (β : Type v) (ε δ ι α : Type u) (κ : Type (max u v)) :
    Type (max u v)
  | cmd (command : Cmd ν σ β ε δ ι α κ)
  | owed (entry : Owed κ)
  | edit (message : FiberEdit ε δ ι α)

/-- The machine and the work in hand. -/
abbrev StepPlace (ν σ : Type u) (β : Type v) (ε δ ι α χ : Type u) (St : Type (max u v))
    (κ φ η : Type (max u v)) :=
  RunMachine ν σ β ε δ ι α χ St κ φ η × List (StepWork ν σ β ε δ ι α κ)

/-- An exit that the step may read: a fiber stored it, or the command in hand delivers it. -/
def Known (m : RunMachine ν σ β ε δ ι α χ St κ φ η) (q : List (StepWork ν σ β ε δ ι α κ))
    (exit : Exit β ε δ ι α) : Prop :=
  (∃ f ∈ m.fibers, f.exit = some exit) ∨ ∃ id o, .cmd (.observe id exit o) ∈ q

/-- An observer that the step may attach. -/
inductive Attaches (m : RunMachine ν σ β ε δ ι α χ St κ φ η) (q : List (StepWork ν σ β ε δ ι α κ)) :
    Observer → Prop
  | race (race : Nat) : Attaches m q (.raceCallback race)
  | child {parent child : FiberId} (asked : .cmd (.trackChild parent child) ∈ q) :
      Attaches m q (.untrackChild parent)
  | next {waiter : FiberId} {f : RunFiber ν σ β ε δ ι α χ κ φ} (found : m.fiber? waiter = some f)
      (token : Nat) :
      Attaches m q (.countdown waiter token)
  | message {target : FiberId} {o : Observer} (asked : .edit (.observe target o) ∈ q) :
      Attaches m q o

/-- A countdown park after a target's exit: its next target, the targets left and the exits
collected. -/
abbrev RunFiber.counted (f : RunFiber ν σ β ε δ ι α χ κ φ) (token : Nat) (next : Option FiberId)
    (left : List FiberId)
    (exits : List (Exit β ε δ ι α)) : RunFiber ν σ β ε δ ι α χ κ φ :=
  {f with pending := f.pending.map fun r =>
    if r.token = token then {r with waitingOn := next, remaining := left, collected := exits}
    else r}

/-- A write of one fiber that leaves its frame, its context and its tasks alone. -/
inductive RowWrite (m : RunMachine ν σ β ε δ ι α χ St κ φ η) (q : List (StepWork ν σ β ε δ ι α κ))
    (f : RunFiber ν σ β ε δ ι α χ κ φ) : RunFiber ν σ β ε δ ι α χ κ φ → Prop
  | keep : RowWrite m q f f
  | start : RowWrite m q f {f with running := true, currentOpCount := 0}
  | stop : RowWrite m q f {f with running := false}
  | unpark : RowWrite m q f {f with parked := .notParked, pending := []}
  | adopt {child : FiberId} {c : RunFiber ν σ β ε δ ι α χ κ φ} (found : m.fiber? child = some c) :
      RowWrite m q f {f with children := f.children ++ [child]}
  | release (child : FiberId) : RowWrite m q f {f with children := f.children.filter fun c =>
    c ≠ child}
  | attach {o : Observer} (known : Attaches m q o) :
      RowWrite m q f {f with observers := f.observers ++ [o]}
  | advance {p : Pending ν β ε δ ι α} (held : p ∈ f.pending) (next : Option FiberId)
      {left : List FiberId}
      (fewer : left ⊆ p.remaining) {exits : List (Exit β ε δ ι α)}
          (known : ∀ e ∈ exits, e ∈ p.collected ∨ Known m q e) :
      RowWrite m q f (f.counted p.token next left exits)

theorem RowWrite.id {m : RunMachine ν σ β ε δ ι α χ St κ φ η} {q : List (StepWork ν σ β ε δ ι α κ)}
    {f g : RunFiber ν σ β ε δ ι α χ κ φ}
    (write : RowWrite m q f g) : g.id = f.id := by cases write <;> rfl

/-- A write of one race that leaves its host, its token and its entrants' programs alone. -/
inductive RaceWrite (m : RunMachine ν σ β ε δ ι α χ St κ φ η) (q : List (StepWork ν σ β ε δ ι α κ))
    (r : Race ν σ β ε δ ι α κ) : Race ν σ β ε δ ι α κ → Prop
  | join {child : FiberId} {c : RunFiber ν σ β ε δ ι α χ κ φ} (found : m.fiber? child = some c) :
      RaceWrite m q r {r with state := {r.state with live := r.state.live ++ [child]}}
  | registered : RaceWrite m q r {r with registering := false}
  | complete (child : FiberId) {exit : Exit β ε δ ι α} (known : Known m q exit) :
      RaceWrite m q r (r.afterExit child exit)
  | settled : RaceWrite m q r {r with settled := true}

/-- A second write of the same fiber replaces the first. -/
theorem RunMachine.update_update (m : RunMachine ν σ β ε δ ι α χ St κ φ η)
    {f g : RunFiber ν σ β ε δ ι α χ κ φ} (same : g.id = f.id) :
    (m.update f).update g = m.update g := by
  simp only [RunMachine.update, List.map_map]
  congr 2
  funext h
  simp only [Function.comp_apply, same]
  split
  · exact ite_eq_left rfl
  · rfl

/-- An event that no evaluation makes. -/
def RunEvent.scheduled : RunEvent ν σ β ε δ ι α χ κ η → Bool
  | .frame _ _ | .finalizerProgram _ _ _ => false
  | _ => true

/-- What an evaluation leaves in hand for its fiber. -/
def Outcome.work (id : FiberId) (yielding : Bool) : Outcome ν σ β ε δ ι α →
    List (StepWork ν σ β ε δ ι α κ)
  | .continue_ => [.cmd (.loop id yielding)]
  | .answered => [.cmd (.deliver id yielding)]
  | .finished exit => [.cmd (.finish id exit)]
  | .parked | .commands | .stuck _ => []

variable [DecidableEq ε] [DecidableEq δ] [DecidableEq ι] [DecidableEq α]
    [core : FiberCore ν β ε δ ι α κ φ]

/-- A command that the step may put in hand, with what it needs to exist. -/
inductive Puts (interp : RunInterp ν σ β ε δ ι α χ St κ) (m : RunMachine ν σ β ε δ ι α χ St κ φ η)
    (q : List (StepWork ν σ β ε δ ι α κ)) : Cmd ν σ β ε δ ι α κ → Prop
  | evaluate (id : FiberId) : Puts interp m q (.evaluate id)
  | loop {id : FiberId} (y : Bool) : Puts interp m q (.loop id y)
  | launch (race : Nat) : Puts interp m q (.launch race)
  | enroll (race : Nat) (child : FiberId) : Puts interp m q (.enrollRace race child)
  | drain : Puts interp m q .drainDue
  | exitDone {f : RunFiber ν σ β ε δ ι α χ κ φ} (found : m.fiber? f.id = some f) :
      Puts interp m q (.exitDone f.id)
  | observe {f : RunFiber ν σ β ε δ ι α χ κ φ} (found : m.fiber? f.id = some f)
      {exit : Exit β ε δ ι α} (stored : f.exit = some exit)
      {o : Observer} (known : o ∈ f.observers ∨ ∃ race, o = .raceCallback race) :
          Puts interp m q (.observe f.id exit o)
  | await (waiter : FiberId) (token : Nat) {exit : Exit β ε δ ι α} (known : Known m q exit)
      (mode : Supervision.ObserverMode) :
      Puts interp m q (.resume waiter token (interp.exitValue exit mode))
  | settle {r : Race ν σ β ε δ ι α κ} (found : m.race? r.id = some r) {exit : Exit β ε δ ι α}
      (accepted : r.state.accepted = some exit) (cleanup : Bool) :
      Puts interp m q (.resume r.host r.token (interp.raceSettle r.id cleanup exit))
  | counted {f : RunFiber ν σ β ε δ ι α χ κ φ} (found : m.fiber? f.id = some f)
      {p : Pending ν β ε δ ι α} (held : p ∈ f.pending) :
      Puts interp m q
          (.resume f.id p.token (countdownPark.resumePrim interp p.resumeWith p.collected))
  | visit {race : Nat} {host : FiberId} {y : Bool} {left seen : List FiberId}
      (asked : .cmd (.raceCancel race host y left seen) ∈ q)
      {target : FiberId} (member : target ∈ left) (who : Option FiberId)
          (extra : ReasonAnnotations α) : Puts interp m q (.interruptTarget target who extra)
  | walk {race : Nat} {host : FiberId} {y : Bool} {left seen left' seen' : List FiberId}
      (asked : .cmd (.raceCancel race host y left seen) ∈ q)
      (fewer : left' ++ seen' ⊆ left ++ seen) :
          Puts interp m q (.raceCancel race host y left' seen')
  | walked {race : Nat} {host : FiberId} {y : Bool} {left seen : List FiberId}
      (asked : .cmd (.raceCancel race host y left seen) ∈ q) :
      Puts interp m q (.afterInterrupt host y (.awaitAll seen))

/-- **One write of a step**, with what its producer knew at that place. -/
inductive Write (interp : RunInterp ν σ β ε δ ι α χ St κ) : StepPlace ν σ β ε δ ι α χ St κ φ η →
    StepPlace ν σ β ε δ ι α χ St κ φ η → Prop
  | emit {m q} (events : List (RunEvent ν σ β ε δ ι α χ κ η))
      (quiet : events.all RunEvent.scheduled = true) : Write interp (m, q) (m.emit events, q)
  | halt {m q} (why : Stuck) : Write interp (m, q) (m.halt why, q)
  | arm {m q} {f : RunFiber ν σ β ε δ ι α χ κ φ} (found : m.fiber? f.id = some f) :
      Write interp (m, q) (m.arm f.id, q)
  | row {m q} {f g : RunFiber ν σ β ε δ ι α χ κ φ} (found : m.fiber? f.id = some f)
      (write : RowWrite m q f g) : Write interp (m, q) (m.update g, q)
  | interrupt {m q} {f : RunFiber ν σ β ε δ ι α χ κ φ} (found : m.fiber? f.id = some f)
      (cause : Cause ε δ ι α) :
      Write interp (m, q) (m.update (interruptWithCause cause f).1, q)
  | dropToken {m q} (token : Nat) : Write interp (m, q) (m.dropToken token, q)
  | race {m q} {r s : Race ν σ β ε δ ι α κ} (found : m.race? r.id = some r)
      (write : RaceWrite m q r s) : Write interp (m, q) (m.updateRace s, q)
  -- The scope store and the resumes it owes.
  | dropFinalizer {m q} {scope key : Nat} {s : St}
      (stepped : interp.dropFinalizer scope key m.state = some s) :
      Write interp (m, q) ({m with state := s}, q)
  | wake {m q} (list : WakeKey) (phase : WakePhase) : Write interp (m, q)
      ({m with state := interp.wakeList list phase m.state}, q)
  | link {m q} {mode : Supervision.ScopeMode} {scope key : Nat} {target : FiberId}
      {f : RunFiber ν σ β ε δ ι α χ κ φ} {s : St}
      (open_ : interp.scopeStatus scope m.state = some none) (found : m.fiber? target = some f)
      (stepped : interp.scopeLinkFiber mode scope target m.state = some (s, key)) :
      Write interp (m, q)
          ({m with state := s}, .edit (.observe target (.dropScopeFinalizer scope key)) :: q)
  | due {m q} : Write interp (m, q)
      ({m with state := (interp.dueResumes m.state).2}, (interp.dueResumes m.state).1.map .owed ++
        q)
  | now {m a b} {d : Owed κ} (mode : d.mode = .now) : Write interp (m, a ++ .owed d :: b)
      (m, a ++ .cmd (.resume d.waiter d.token d.code) :: b)
  | post {m a b} {d : Owed κ} {f : RunFiber ν σ β ε δ ι α χ κ φ} {priority : Nat}
      (mode : d.mode = .scheduled f.id priority) (found : m.fiber? f.id = some f) :
      Write interp (m, a ++ .owed d :: b)
        (m.update {f with
            dispatcher := f.dispatcher.enqueue priority (.resume d.waiter d.token d.code)}, a ++ b)
  | clear {m q} {f : RunFiber ν σ β ε δ ι α χ κ φ} (found : m.fiber? f.id = some f)
      (exited : f.exit.isSome) :
      Write interp (m, q) (m.update (f.cleared interp), q)
  -- StepWork put in hand, and work finished.
  | put {m a b} {c : Cmd ν σ β ε δ ι α κ} (known : Puts interp m (a ++ b) c) :
      Write interp (m, a ++ b) (m, a ++ .cmd c :: b)
  | done {m a b} {w : StepWork ν σ β ε δ ι α κ} : Write interp (m, a ++ w :: b) (m, a ++ b)

/-- A run of writes. -/
inductive Writes (interp : RunInterp ν σ β ε δ ι α χ St κ)
    (x : StepPlace ν σ β ε δ ι α χ St κ φ η) : StepPlace ν σ β ε δ ι α χ St κ φ η → Prop
  | refl : Writes interp x x
  | tail {y z} (first : Writes interp x y) (last : Write interp y z) : Writes interp x z

/-- A property that each write keeps is kept by a run of writes. -/
theorem Writes.keeps {interp : RunInterp ν σ β ε δ ι α χ St κ}
    {I : StepPlace ν σ β ε δ ι α χ St κ φ η → Prop}
    (kept : ∀ x y, Write interp x y → I x → I y) {x y : StepPlace ν σ β ε δ ι α χ St κ φ η}
        (run : Writes interp x y) (h : I x) : I y := by
  induction run with
  | refl => exact h
  | tail _ last ih => exact kept _ _ last ih

/-! ## The helpers -/
section Steps
variable {interp : RunInterp ν σ β ε δ ι α χ St κ} {x : StepPlace ν σ β ε δ ι α χ St κ φ η}
  {m : RunMachine ν σ β ε δ ι α χ St κ φ η} {q a b : List (StepWork ν σ β ε δ ι α κ)}

theorem Writes.tell (run : Writes interp x (m, q)) (events : List (RunEvent ν σ β ε δ ι α χ κ η))
    (quiet : events.all RunEvent.scheduled = true := by rfl) :
    Writes interp x (m.emit events, q) := .tail run (.emit events quiet)
theorem Writes.emit (run : Writes interp x (m, q)) (event : RunEvent ν σ β ε δ ι α χ κ η)
    (quiet : [event].all RunEvent.scheduled = true := by rfl) :
    Writes interp x (m.emit [event], q) := run.tell [event] quiet
theorem Writes.put (run : Writes interp x (m, a ++ b)) {c : Cmd ν σ β ε δ ι α κ}
    (known : Puts interp m (a ++ b) c) :
    Writes interp x (m, a ++ .cmd c :: b) := .tail run (.put known)
theorem Writes.push (run : Writes interp x (m, q)) {c : Cmd ν σ β ε δ ι α κ}
    (known : Puts interp m q c) : Writes interp x (m, q ++ [.cmd c]) :=
  Writes.put (a := q) (b := []) (by rw [List.append_nil]; exact run)
      (by rw [List.append_nil]; exact known)
theorem Writes.done {w : StepWork ν σ β ε δ ι α κ} (run : Writes interp x (m, a ++ w :: b)) :
    Writes interp x (m, a ++ b) := .tail run .done
theorem Writes.row (run : Writes interp x (m, q)) {id : FiberId}
    {f g : RunFiber ν σ β ε δ ι α χ κ φ} (found : m.fiber? id = some f)
    (write : RowWrite m q f g) : Writes interp x (m.update g, q) :=
        .tail run (.row (RunMachine.id_of_fiber? found ▸ found) write)
theorem Writes.modify (run : Writes interp x (m, q)) (id : FiberId)
    {k : RunFiber ν σ β ε δ ι α χ κ φ → RunFiber ν σ β ε δ ι α χ κ φ}
    (write : ∀ f, RowWrite m q f (k f)) : Writes interp x (m.modify id k, q) := by
  unfold RunMachine.modify
  split
  · exact run
  · rename_i f found; exact run.row found (write f)

theorem interruptWithCause_rows (cause : Cause ε δ ι α) (f : RunFiber ν σ β ε δ ι α χ κ φ) :
    (interruptWithCause cause f).1.id = f.id ∧
      ((interruptWithCause cause f).1.pending = f.pending ∨ (interruptWithCause cause f).1.pending
          = []) := by
  unfold interruptWithCause
  dsimp only
  repeat' split
  all_goals simp only [true_or, or_true, and_self]

/-- Writing a fiber again, whether or not the machine holds it. -/
theorem Writes.again {f g : RunFiber ν σ β ε δ ι α χ κ φ} (run : Writes interp x (m.update f, q))
    (write : RowWrite (m.update f) q f g) :
    Writes interp x (m.update g, q) := by
  rw [← RunMachine.update_update m write.id]
  cases held : (m.update f).fiber? f.id with
  | some h =>
    have mem := RunMachine.mem_update (RunMachine.mem_of_fiber? held)
    rcases mem with rfl | ⟨_, other⟩
    · exact run.row held write
    · exact absurd (RunMachine.id_of_fiber? held) other
  | none =>
    have absent : (m.update f).update g = m.update f := by
      have none_ := List.find?_eq_none.mp held
      unfold RunMachine.update at none_ ⊢
      congr 1
      exact (List.map_congr_left fun h mem => ite_eq_right fun eq => none_ h mem
          (decide_eq_true (eq.trans write.id))).trans (List.map_id _)
    rw [absent]; exact run

theorem Writes.interrupt (run : Writes interp x (m, a ++ b)) (target : FiberId)
    (cause : Cause ε δ ι α) :
    Writes interp x
        ((applyFiberEdit (.interrupt target cause) m).1,
          a ++ ((applyFiberEdit (.interrupt target cause) m).2.map .cmd ++ b)) := by
  simp only [applyFiberEdit]
  split
  · exact run
  · rename_i f found
    have wrote := run.tail (.interrupt (RunMachine.id_of_fiber? found ▸ found) cause)
    dsimp only
    split
    · exact wrote.put (.evaluate target)
    · exact wrote

theorem Writes.interrupts (who : FiberId) (extra : ReasonAnnotations α) (targets : List FiberId)
    (acc : RunMachine ν σ β ε δ ι α χ St κ φ η × List (Cmd ν σ β ε δ ι α κ))
        (run : Writes interp x (acc.1, a ++ acc.2.map .cmd)) :
    Writes interp x
        ((interruptEach interp who extra targets acc).1,
          a ++ (interruptEach interp who extra targets acc).2.map .cmd) := by
  unfold interruptEach
  induction targets generalizing acc with
  | nil => exact run
  | cons target rest ih =>
    refine ih _ ?_
    cases found : acc.1.fiber? target with
    | none => simp only [found]; exact run
    | some f =>
      have wrote :=
          (Writes.interrupt (b := []) (by simpa only [List.append_nil] using run) target
            (interruptCause interp (some who) extra f.id)).emit
        (.interruptRecorded (some who) target)
      simp only [applyFiberEdit, found, List.append_nil, List.append_assoc,
        ← List.map_append] at wrote ⊢
      exact wrote

/-- Interrupts keep a fiber's parks or clear them. -/
theorem interruptEach_pending (who : FiberId) (extra : ReasonAnnotations α) (targets : List FiberId)
    (id : FiberId)
    (acc : RunMachine ν σ β ε δ ι α χ St κ φ η × List (Cmd ν σ β ε δ ι α κ))
        {f g : RunFiber ν σ β ε δ ι α χ κ φ}
    (before : acc.1.fiber? id = some f)
        (after : (interruptEach interp who extra targets acc).1.fiber? id = some g) :
    g.pending = f.pending ∨ g.pending = [] := by
  unfold interruptEach at after
  induction targets generalizing acc f with
  | nil => exact .inl (congrArg _ (Option.some.inj (after.symm.trans before)))
  | cons target rest ih =>
    rw [List.foldl_cons] at after
    cases found : acc.1.fiber? target with
    | none => simp only [found] at after; exact ih acc before after
    | some old =>
      simp only [found] at after
      have kept : (interruptRecord interp (some who) extra old).1.id = old.id ∧
          ((interruptRecord interp (some who) extra old).1.pending = old.pending ∨
          (interruptRecord interp (some who) extra old).1.pending = []) :=
              interruptWithCause_rows _ old
      by_cases same : id = target
      · subst same
        cases Option.some.inj (before.symm.trans found)
        have now := RunMachine.fiber?_update_self before _
            (kept.1.trans (RunMachine.id_of_fiber? before))
        rcases ih _ now after with eq | eq
        · rcases kept.2 with old | old
          · exact .inl (eq.trans old)
          · exact .inr (eq.trans old)
        · exact .inr eq
      · exact ih _ ((RunMachine.fiber?_update_other
          (by rw [kept.1, RunMachine.id_of_fiber? found]; exact same)).trans before) after

/-- Addressed messages, applied in order at their current rows. -/
theorem Writes.messages (messages : List (FiberEdit ε δ ι α))
    (acc : RunMachine ν σ β ε δ ι α χ St κ φ η × List (Cmd ν σ β ε δ ι α κ))
    (run : Writes interp x (acc.1, acc.2.map .cmd ++ (messages.map .edit ++ b))) :
    Writes interp x
        ((messages.foldl
          (fun held message =>
            ((applyFiberEdit message held.1).1, held.2 ++ (applyFiberEdit message held.1).2))
              acc).1,
      (messages.foldl
          (fun held message =>
            ((applyFiberEdit message held.1).1, held.2 ++ (applyFiberEdit message held.1).2))
              acc).2.map .cmd ++ b) := by
  induction messages generalizing acc with
  | nil => exact run
  | cons message rest ih =>
    refine ih _ ?_
    rw [List.map_append, List.append_assoc]
    cases message with
    | observe target o =>
      exact (run.modify target fun f => .attach
          (.message (List.mem_append_right _ (List.mem_cons_self ..)))).done
    | dropToken token => exact (run.tail (.dropToken token)).done
    | interrupt target cause => exact (run.done).interrupt target cause

/-- The resumes that a store owes. -/
theorem Writes.drain (due : List (Owed κ)) (run : Writes interp x (m, a ++ due.map .owed)) :
    Writes interp x ((drainOwed m due).1, a ++ (drainOwed m due).2.map .cmd) := by
  induction due generalizing m a with
  | nil => exact run
  | cons d rest ih =>
    unfold drainOwed
    split
    · rename_i mode
      have moved := ih (a := a ++ [.cmd (.resume d.waiter d.token d.code)]) (m := m)
        (by simpa only [List.append_assoc, List.singleton_append] using run.tail (.now mode))
      simpa only [List.append_assoc, List.singleton_append, List.map_cons] using moved
    · rename_i owner priority mode
      refine ih ?_
      unfold RunMachine.postTask
      split
      · exact (run.tail (.halt _)).done
      · rename_i f found
        cases RunMachine.id_of_fiber? found
        have posted := run.tail (.post mode found)
        have held : (m.update
            {f with dispatcher := f.dispatcher.enqueue priority (.resume d.waiter d.token d.code)}).fiber? f.id = _ :=
          RunMachine.fiber?_update_self found _ rfl
        exact (posted.tail
            (.arm (f := {f with
              dispatcher :=
                f.dispatcher.enqueue priority (.resume d.waiter d.token d.code)}) held)).emit _

omit [DecidableEq ε] [DecidableEq δ] [DecidableEq ι] [DecidableEq α] core in
/-- A walk of the targets collects stored exits and leaves some of the targets. -/
theorem countdownWalk_known (targets : List FiberId) (exits : List (Exit β ε δ ι α)) :
    (∀ e ∈ (countdownWalk m targets exits).1, e ∈ exits ∨ ∃ f ∈ m.fibers, f.exit = some e) ∧
      ∀ next left, (countdownWalk m targets exits).2 = some (next, left) → left ⊆ targets := by
  fun_induction countdownWalk m targets exits
  case case1 => exact ⟨fun _ h => .inl h, fun _ _ h => by cases h⟩
  case case2 ih => exact ⟨ih.1, fun n l h => List.subset_cons_of_subset _ (ih.2 n l h)⟩
  case case3 g found exit stored ih =>
    refine ⟨fun e h => ?_, fun n l h => List.subset_cons_of_subset _ (ih.2 n l h)⟩
    rcases ih.1 e h with old | old
    · rcases List.mem_append.mp old with old | new
      · exact .inl old
      · cases List.mem_singleton.mp new; exact .inr ⟨g, RunMachine.mem_of_fiber? found, stored⟩
    · exact .inr old
  case case4 =>
      exact ⟨fun _ h => .inl h,
        fun _ _ h => by cases h; exact List.subset_cons_of_subset _ (List.Subset.refl _)⟩

/-- **One observer**, from its command to the commands that it leaves. -/
theorem Writes.observer {id : FiberId} {exit : Exit β ε δ ι α} (o : Observer)
    (run : Writes interp x (m, [.cmd (.observe id exit o)])) :
    Writes interp x
        ((fireObserver interp id exit (m, []) o).1, (fireObserver interp id exit (m, []) o).2.map
          .cmd) := by
  have fired := run.emit (.observerFired id o)
  have known {n : RunMachine ν σ β ε δ ι α χ St κ φ η} {b} :
      Known n (.cmd (.observe id exit o) :: b) exit :=
    .inr ⟨id, o, List.mem_cons_self ..⟩
  cases o with
  | resumeAwait waiter token mode =>
    exact (fired.put (a := [_]) (b := []) (.await waiter token known mode)).done (a := [])
  | untrackChild parent => exact (fired.modify parent fun f => .release id).done (a := [])
  | dropScopeFinalizer scope key =>
    simp only [fireObserver]
    split
    · exact (fired.tail (.halt _)).done (a := [])
    · rename_i s stepped; exact (fired.tail (.dropFinalizer stepped)).done (a := [])
  | callback key => exact (fired.emit (.callback key exit)).done (a := [])
  | raceCallback raceId =>
    cases found : (m.emit [.observerFired id (.raceCallback raceId)]).race? raceId with
    | none => simp only [fireObserver, found]; exact fired.done (a := [])
    | some r =>
      cases RunMachine.id_of_race? found
      have shape : fireObserver interp id exit (m, []) (.raceCallback r.id) =
          (fun n c => match c.state.accepted, c.settled with
            | some accepted, false =>
              ((n.updateRace {c with settled := true}).emit [.raceSettled c.id accepted],
              if c.registering then []
                  else [.resume c.host c.token
                    (interp.raceSettle c.id c.state.cleanupNeeded accepted)])
            | _, _ =>
              (n, [])) ((m.emit [.observerFired id (.raceCallback r.id)]).updateRace
                (r.afterExit id exit)) (r.afterExit id exit) := by
        simp only [fireObserver, found]; rfl
      rw [shape]
      have completed := fired.tail (.race found (.complete id known))
      have held := RunMachine.race?_updateRace_at (m.emit [.observerFired id (.raceCallback r.id)])
          r.id r (r.afterExit id exit) found rfl
      have key : (r.afterExit id exit).id = r.id := rfl
      generalize r.afterExit id exit = c at completed held key ⊢
      rw [← key] at held
      dsimp only
      split
      · rename_i accepted is_ _
        have settled := (completed.tail (.race held .settled)).emit (.raceSettled c.id accepted)
        split
        · exact settled.done (a := [])
        · refine (settled.put (a := [_]) (b := [])
            (.settle (r := {c with settled := true}) ?_ is_ _)).done (a := [])
          exact RunMachine.race?_updateRace_at _ _ c {c with settled := true} held rfl
      · exact completed.done (a := [])
  | countdown waiter token =>
    simp only [fireObserver]
    split
    · exact fired.done (a := [])
    · rename_i w before
      split
      · exact fired.done (a := [])
      · rename_i p held
        split
        · generalize changed :
            (if (p.failFast && !exit.isSuccess && p.collected.all Exit.isSuccess) = true then
              interruptEach interp waiter (interp.stackAnnotations waiter) p.remaining
                  (m.emit [.observerFired id (.countdown waiter token)], [])
              else (m.emit [.observerFired id (.countdown waiter token)], [])) = next
          have walked :
              Writes interp x
                (next.1, .cmd (.observe id exit (.countdown waiter token)) :: next.2.map .cmd) ∧
              ∀ g, next.1.fiber? waiter = some g → g.pending = w.pending ∨ g.pending = [] := by
            rw [← changed]
            split
            · exact ⟨fired.interrupts (a := [_]) _ _ _ _, fun g after => interruptEach_pending _ _ _
                _ _ before after⟩
            · exact ⟨fired, fun g after => .inl
                (congrArg _ (Option.some.inj (after.symm.trans before)))⟩
          split
          · exact walked.1.done (a := [])
          · rename_i current found
            split
            · exact walked.1.done (a := [])
            · rename_i r there
              have member : p ∈ current.pending := by
                rcases walked.2 current found with eq | eq
                · rw [eq]; exact List.mem_of_find?_eq_some held
                · rw [eq] at there; cases there
              have same : p.token = token :=
                  of_decide_eq_true
                    (List.find?_some (p := fun q : Pending ν β ε δ ι α => decide (q.token = token))
                      held)
              cases same
              cases RunMachine.id_of_fiber? found
              have walk := countdownWalk_known (m := next.1) p.remaining (p.collected ++ [exit])
              have read : ∀ e ∈ (countdownWalk next.1 p.remaining (p.collected ++ [exit])).1,
                  e ∈ p.collected ∨ Known next.1
                      (.cmd (.observe id exit (.countdown current.id p.token)) :: next.2.map .cmd)
                        e := fun e mem => by
                rcases walk.1 e mem with old | stored
                · rcases List.mem_append.mp old with old | new
                  · exact .inl old
                  · cases List.mem_singleton.mp new; exact .inr known
                · exact .inr (.inl stored)
              split
              · rename_i exits all
                rw [all] at read
                have wrote :=
                    walked.1.row found (.advance member none (left := []) (List.nil_subset _) read)
                have held := RunMachine.fiber?_update_self found
                    (current.counted p.token none [] exits) rfl
                have resumed :=
                    (wrote.push (.counted (f := current.counted p.token none [] exits) held
                      (p := {p with waitingOn := none, remaining := [], collected := exits})
                  (List.mem_map.mpr ⟨p, member, ite_eq_left rfl⟩))).done (a := [])
                rw [List.nil_append, List.map_append]
                exact resumed
              · rename_i exits target left all
                rw [all] at read walk
                have wrote :=
                    walked.1.row found (.advance member (some target) (walk.2 _ _ rfl) read)
                have held := RunMachine.fiber?_update_self found
                    (current.counted p.token (some target) left exits) rfl
                have watched :=
                    (wrote.modify target fun f => .attach (.next held p.token)).done (a := [])
                simpa only [List.nil_append, applyFiberEdit, List.append_nil, RunMachine.observe]
                    using watched
        · exact fired.done (a := [])

theorem Writes.linkScope (run : Writes interp x (m, [])) (mode : Supervision.ScopeMode)
    (scope : Nat) (target : FiberId)
    (who : Option FiberId) (extra : ReasonAnnotations α) :
    Writes interp x
        ((linkScope interp m mode scope target who extra).1,
          (linkScope interp m mode scope target who extra).2.map .cmd) := by
  unfold Effect4.Machine.linkScope linkScopeEdits
  split
  · exact run.tail (.halt _)
  · split
    · exact run.tail (.halt _)
    · rename_i t _
      have wrote :=
          Writes.interrupt (a := []) (b := [])
            (run.tell [.scopeClosedOnLink scope target, .interruptRecorded who target]) target
        (interruptCause interp who extra t.id)
      simpa only [applyFiberEdits, List.foldl_cons, List.foldl_nil, List.nil_append,
          List.append_nil] using wrote
  · rename_i open_
    split
    · exact run.tail (.halt _)
    · rename_i t found
      split
      · exact run
      · split
        · exact run.tail (.halt _)
        · rename_i s key stepped
          have wrote :=
              (run.tail (.link open_ found stepped)).emit (.scopeLinked mode scope key target)
          exact (wrote.modify target fun f => .attach (.message (List.mem_cons_self ..))).done
              (a := [])

/-- A published fiber owes its observers, then its clearing. -/
theorem Writes.published {g : RunFiber ν σ β ε δ ι α χ κ φ} {exit : Exit β ε δ ι α}
    (held : m.fiber? g.id = some g) (stored : g.exit = some exit)
    (run : Writes interp x (m, [])) :
    let out : RunMachine ν σ β ε δ ι α χ St κ φ η × List (Cmd ν σ β ε δ ι α κ) :=
        match g.observers with
      | [] => (m.update (g.cleared interp), [.drainDue])
      | os => (m, os.map (Cmd.observe g.id exit) ++ [.exitDone g.id, .drainDue])
    Writes interp x (out.1, out.2.map .cmd) := by
  have each : ∀ (os : List Observer), os ⊆ g.observers → ∀ q, Writes interp x (m, q) →
      Writes interp x (m, q ++ (os.map (Cmd.observe g.id exit)).map .cmd) := by
    intro os
    induction os with
    | nil => intro _ q run; rw [List.map_nil, List.map_nil, List.append_nil]; exact run
    | cons o rest ih =>
      intro sub q run
      have moved :=
          ih (fun y mem => sub (List.mem_cons_of_mem _ mem)) _
            (run.push (.observe held stored (.inl (sub (List.mem_cons_self ..)))))
      rwa [List.append_assoc] at moved
  dsimp only
  split
  · exact (run.tail (.clear held (stored ▸ rfl))).push .drain
  · have all := ((each g.observers (List.Subset.refl _) [] run).push (.exitDone held)).push .drain
    rw [List.nil_append, List.append_assoc] at all
    rw [List.map_append]
    exact all

/-- An evaluation's write-back, its messages and its disposition. A halt drops the pending
commands. -/
theorem Writes.settle (id : FiberId) (rest : List (Cmd ν σ β ε δ ι α κ))
    (it : Iter ν σ β ε δ ι α χ St κ φ η)
    (run : Writes interp x
        (it.machine.update it.fiber, it.edits.map .edit ++ it.nested.map .cmd ++ it.outcome.work id
          it.yielding)) :
    ∃ q, ((settle id rest it).2 = q ++ rest ∨ q = [] ∧ (settle id rest it).2 = []) ∧
        Writes interp x ((settle id rest it).1, q.map .cmd) := by
  have empty : ∀ {n : RunMachine ν σ β ε δ ι α χ St κ φ η} (q), Writes interp x (n, q) →
      Writes interp x (n, []) := fun q => by
    induction q with
    | nil => exact fun run => run
    | cons w q ih => exact fun run => ih (run.done (a := []))
  have outcome : ∀ (it : Iter ν σ β ε δ ι α χ St κ φ η),
      Writes interp x
        (it.machine.update it.fiber, it.nested.map .cmd ++ it.outcome.work id it.yielding) →
      ∃ q, ((settleOutcome id rest it).2 = q ++ rest ∨ q = [] ∧ (settleOutcome id rest it).2 = []) ∧
          Writes interp x ((settleOutcome id rest it).1, q.map .cmd) := by
    intro it run
    unfold settleOutcome
    split
    all_goals rename_i is_; rw [is_] at run
    · exact ⟨_, .inl rfl, by rw [List.map_append]; exact run⟩
    · exact ⟨_, .inl rfl, by rw [List.map_append]; exact run⟩
    · rw [Outcome.work, List.append_nil] at run
      split
      · exact ⟨_, .inl rfl, by rw [List.map_append]; exact (run.again .unpark).push (.loop _)⟩
      · exact ⟨_, .inl rfl, run.again .stop⟩
    · exact ⟨_, .inl rfl, by rw [Outcome.work, List.append_nil] at run; exact run⟩
    · exact ⟨_, .inl rfl, by rw [List.map_append]; exact run⟩
    · exact ⟨[], .inr ⟨rfl, rfl⟩, (empty _ (run.again .stop)).tail (.halt _)⟩
  unfold Effect4.Machine.settle
  split
  · rename_i none_
    rw [none_] at run
    exact outcome it run
  · have applied :=
      Writes.messages it.edits (it.machine.update it.fiber, [])
        (b := it.nested.map .cmd ++ it.outcome.work id it.yielding)
      (by simpa only [List.map_nil, List.nil_append, List.append_assoc] using run)
    dsimp only
    split
    · exact ⟨[], .inr ⟨rfl, rfl⟩, (empty _ applied).tail (.halt _)⟩
    · rename_i owner found
      refine outcome
          {it with
            machine := (applyFiberEdits it.edits (it.machine.update it.fiber)).1
            fiber := owner
            nested := (applyFiberEdits it.edits (it.machine.update it.fiber)).2 ++ it.nested
            edits := []} ?_
      rw [List.map_append, List.append_assoc]
      exact applied.row found .keep

/-! ## The commands -/
variable [evaluator : FiberEvaluator ν σ β ε δ ι α χ St κ φ η]

/-- **What a command writes first.** A command that installs code, publishes an exit or evaluates a
fiber
does that once, at the place where it runs. Every other command stays in hand. -/
inductive Opens (interp : RunInterp ν σ β ε δ ι α χ St κ)
    (m : RunMachine ν σ β ε δ ι α χ St κ φ η) :
    Cmd ν σ β ε δ ι α κ → StepPlace ν σ β ε δ ι α χ St κ φ η → Prop
  | command (c : Cmd ν σ β ε δ ι α κ) : Opens interp m c (m, [.cmd c])
  | resume {f : RunFiber ν σ β ε δ ι α χ κ φ} {token : Nat} {answer : κ}
      (found : m.fiber? f.id = some f) (parked : f.parked = .withGuard token) :
      Opens interp m (.resume f.id token answer)
        (m.update {f with
            parked := .notParked, pending := f.pending.filter fun p => p.token ≠ token, frame :=
              core.answerWith f.frame answer}, [])
  | launch {r : Race ν σ β ε δ ι α κ} {code : κ} {more : List κ}
      {host : RunFiber ν σ β ε δ ι α χ κ φ} (found : m.race? r.id = some r)
      (programs : r.programs = code :: more) (hosted : m.fiber? r.host = some host)
          (record : ForkRecord) (named : record.child = ⟨m.nextId⟩) :
      Opens interp m (.launch r.id) (({m with
        fibers := m.fibers ++
            [RunFiber.make ⟨m.nextId⟩ code true (interp.budgetOf host.context) host.context]
        nextId := m.nextId + 1, forks := m.forks ++ [record]}).updateRace
          {r with programs := more, nextSite := r.nextSite.map fun site => site ++ [1]}, [])
  | settleRace {r : Race ν σ β ε δ ι α κ} {f : RunFiber ν σ β ε δ ι α χ κ φ} {y : Bool}
      (found : m.race? r.id = some r) (hosted : m.fiber? r.host = some f)
      {exit : Exit β ε δ ι α} (accepted : r.state.accepted = some exit) :
      Opens interp m (.registrationDone r.id y)
        ((m.updateRace {r with registering := false}).update
            {f with frame := core.answerWith f.frame (interp.raceSettle r.id r.state.cleanupNeeded exit)}, [])
  | parkRace {r : Race ν σ β ε δ ι α κ} {f : RunFiber ν σ β ε δ ι α χ κ φ} {y : Bool}
      (found : m.race? r.id = some r) (hosted : m.fiber? r.host = some f) :
      Opens interp m (.registrationDone r.id y)
        ((m.updateRace {r with registering := false}).update
          ({f with frame := core.pushAsyncFinalizer (interp.cancelName (interp.raceCancelName r.id) f.id r.token) f.frame}.park
            ⟨r.token, none, [], [], .void, false⟩), [])
  | await {f : RunFiber ν σ β ε δ ι α χ κ φ} {y : Bool} {kind : ParkKind}
      (found : m.fiber? f.id = some f) :
      Opens interp m (.afterInterrupt f.id y kind)
          (m.update {f with
            frame := core.answerWith f.frame (asVoidCode interp (awaitCode interp m kind))}, [])
  | closePar {f : RunFiber ν σ β ε δ ι α χ κ φ} {y : Bool} {targets : List FiberId}
      (found : m.fiber? f.id = some f) :
      Opens interp m (.closeParAwait f.id y targets)
        (m.update {f with
            frame := core.answerWith
              (core.pushIterator interp.closeDoneName interp.voidValue f.frame)
                (interp.parkCode (.awaitAll targets))}, [])
  | finalize {f : RunFiber ν σ β ε δ ι α χ κ φ} {exit : Exit β ε δ ι α}
      (found : m.fiber? f.id = some f) :
      Opens interp m (.finish f.id exit)
        (m.update {f with
          finalizing := some exit, running := false
          frame := core.answerWith (core.setDeferred f.frame false)
              (core.onSuccess (interp.interruptAllCode f.children) (interp.restoreName exit))}, [])
  | publish {f : RunFiber ν σ β ε δ ι α χ κ φ} {exit : Exit β ε δ ι α}
      (found : m.fiber? f.id = some f) :
      Opens interp m (.finish f.id exit) (m.update ({f with running := false}.publish exit), [])
  | exitDone {f : RunFiber ν σ β ε δ ι α χ κ φ} (found : m.fiber? f.id = some f) :
      Opens interp m (.exitDone f.id) (m.update (f.cleared interp), [])
  | loop {f : RunFiber ν σ β ε δ ι α χ κ φ} {y : Bool} {it : Iter ν σ β ε δ ι α χ St κ φ η}
      (found : m.fiber? f.id = some f) (ran : it = iteration interp m f y) :
      Opens interp m (.loop f.id y)
          (it.machine.update it.fiber, it.edits.map .edit ++ it.nested.map .cmd ++ it.outcome.work
            f.id it.yielding)
  | deliver {f : RunFiber ν σ β ε δ ι α χ κ φ} {y : Bool} {it : Iter ν σ β ε δ ι α χ St κ φ η}
      (found : m.fiber? f.id = some f)
      (ran : it = evaluator.evaluate interp m f y) :
      Opens interp m (.deliver f.id y)
          (it.machine.update it.fiber, it.edits.map .edit ++ it.nested.map .cmd ++ it.outcome.work
            f.id it.yielding)

/-- The exit path of a fiber whose loop returned. -/
theorem Writes.exit {f : RunFiber ν σ β ε δ ι α χ κ φ} {exit : Exit β ε δ ι α}
    (found : m.fiber? f.id = some f) :
    ∃ x, Opens interp m (.finish f.id exit) x ∧
        Writes interp x
          ((exitFiber interp m {f with running := false} exit).1,
            (exitFiber interp m {f with running := false} exit).2.map .cmd) := by
  unfold exitFiber
  split
  · exact ⟨_, .finalize found, (Writes.refl.emit (.childrenInterrupted f.id f.children)).push
      (.evaluate f.id)⟩
  · exact ⟨_, .publish found, Writes.published (g := {f with running := false}.publish exit)
      (RunMachine.fiber?_update_self found ({f with running := false}.publish exit) rfl) rfl
      (Writes.refl.emit (.exited f.id exit))⟩

/-- **Every command opens once and then runs writes**, for any code, saved state and evaluator. The
commands after the one in hand stay in place, or a halt drops them. -/
theorem driveStep_writes (interp : RunInterp ν σ β ε δ ι α χ St κ)
    (m : RunMachine ν σ β ε δ ι α χ St κ φ η) (c : Cmd ν σ β ε δ ι α κ)
    (rest : List (Cmd ν σ β ε δ ι α κ)) :
    ∃ x q, ((driveStep interp m c rest).2 = q ++ rest ∨ q = [] ∧ (driveStep interp m c rest).2 = [])
        ∧
      Opens interp m c x ∧ Writes interp x ((driveStep interp m c rest).1, q.map .cmd) := by
  have start : Writes interp (m, [.cmd c]) (m, [.cmd c]) := .refl
  have idle : Writes interp (m, [.cmd c]) (m, []) := start.done (a := [])
  have stale : ∃ x q, (rest = q ++ rest ∨ q = [] ∧ rest = []) ∧ Opens interp m c x ∧
      Writes interp x (m, q.map .cmd) := ⟨_, [], .inl rfl, .command c, idle⟩
  cases c with
  | evaluate id =>
    simp only [driveStep]
    split
    · exact stale
    · rename_i f found
      split
      · exact stale
      · exact ⟨_, [.loop id false], .inl rfl, .command _,
          ((idle.row found .start).emit (.started id)).push (.loop false)⟩
  | loop id y =>
    simp only [driveStep]
    split
    · exact stale
    · rename_i f found
      cases RunMachine.id_of_fiber? found
      exact ⟨_, (Writes.settle f.id rest _ .refl).imp fun _ h => ⟨h.1, .loop found rfl, h.2⟩⟩
  | deliver id y =>
    simp only [driveStep]
    split
    · exact stale
    · rename_i f found
      cases RunMachine.id_of_fiber? found
      exact ⟨_, (Writes.settle f.id rest _ .refl).imp fun _ h => ⟨h.1, .deliver found rfl, h.2⟩⟩
  | resume id token answer =>
    simp only [driveStep]
    split
    · exact stale
    · rename_i f found
      cases RunMachine.id_of_fiber? found
      split
      · rename_i guard parked
        split
        · rename_i same
          cases same
          exact ⟨_, [.evaluate f.id], .inl rfl, .resume found parked,
              (Writes.refl.emit (.resumedWith f.id _ answer)).push (.evaluate _)⟩
        · exact stale
      · exact stale
  | launch raceId =>
    simp only [driveStep]
    split
    · exact stale
    · rename_i r found
      cases RunMachine.id_of_race? found
      split
      · exact stale
      · rename_i code more programs
        split
        · exact stale
        · split
          · exact stale
          · rename_i host hosted
            exact ⟨_, [.evaluate ⟨m.nextId⟩, .enrollRace r.id ⟨m.nextId⟩, .launch r.id], .inl rfl,
              .launch found programs hosted ⟨⟨m.nextId⟩, host.id, true, r.nextSite.getD []⟩ rfl,
              (((((Writes.refl.emit (.forked host.id ⟨m.nextId⟩ true)).emit
                  (.raceLaunched r.id ⟨m.nextId⟩)).push (.evaluate _)).push (.enroll _ _)).push
                    (.launch _))⟩
  | enrollRace raceId child =>
    simp only [driveStep]
    split
    · rename_i r c found held
      cases RunMachine.id_of_race? found
      cases RunMachine.id_of_fiber? held
      have joined := idle.tail (.race found (.join held))
      split
      · rename_i exit stored
        have there : (m.updateRace
            {r with state := {r.state with live := r.state.live ++ [c.id]}}).fiber? c.id = some c :=
              held
        have put := joined.push (.observe there stored (.inr ⟨r.id, rfl⟩))
        exact ⟨_, _, .inl rfl, .command _, put.observer (.raceCallback r.id)⟩
      · exact ⟨_, [], .inl rfl, .command _, joined.modify c.id fun f => .attach (.race r.id)⟩
    · exact stale
  | registrationDone raceId y =>
    simp only [driveStep]
    split
    · exact stale
    · rename_i r found
      cases RunMachine.id_of_race? found
      split
      · exact ⟨_, [], .inl rfl, .command _, idle.tail (.race found .registered)⟩
      · rename_i f hosted
        cases accepted : r.state.accepted with
        | some exit =>
          exact ⟨_, [.loop f.id y], .inl rfl, .settleRace found hosted accepted,
              Writes.refl.push (.loop y)⟩
        | none =>
          simp only [settle, settleOutcome]
          have parked :=
              (Writes.refl (interp := interp)
                (x := ((m.updateRace {r with registering := false}).update
            ({f with frame := core.pushAsyncFinalizer (interp.cancelName (interp.raceCancelName r.id) f.id r.token) f.frame}.park
              ⟨r.token, none, [], [], .void, false⟩), []))).emit (.parkedOn f.id r.token)
          split
          · exact ⟨_, [.loop f.id y], .inl rfl, .parkRace found hosted,
              (Writes.again
                  (m := (m.updateRace {r with registering := false}).emit [.parkedOn f.id r.token])
                    parked .unpark).push (.loop y)⟩
          · exact ⟨_, [], .inl rfl, .parkRace found hosted,
              Writes.again (m := (m.updateRace {r with registering := false}).emit
                  [.parkedOn f.id r.token]) parked .stop⟩
  | interruptTarget target who extra =>
    simp only [driveStep]
    split
    · exact stale
    · rename_i f found
      have wrote :=
          (Writes.interrupt (a := []) (b := []) idle target
            (interruptCause interp who extra f.id)).emit (.interruptRecorded who target)
      simp only [applyFiberEdit, found, List.nil_append, List.append_nil] at wrote
      exact ⟨_, _, .inl rfl, .command _, wrote⟩
  | afterInterrupt host y kind =>
    simp only [driveStep]
    split
    · exact stale
    · rename_i f found
      cases RunMachine.id_of_fiber? found
      exact ⟨_, [.loop f.id y], .inl rfl, .await found, Writes.refl.push (.loop y)⟩
  | raceCancel raceId host y left seen =>
    have walked {n} (h : n = left) : Writes interp (m, [.cmd (.raceCancel raceId host y n seen)])
        (m, [.cmd (.afterInterrupt host y (.awaitAll seen))]) :=
      (h ▸ start.push (.walked (List.mem_cons_self ..))).done (a := [])
    cases left with
    | nil => exact ⟨_, [_], .inl rfl, .command _, walked rfl⟩
    | cons target more =>
      simp only [driveStep]
      split
      · exact ⟨_, [_], .inl rfl, .command _, walked rfl⟩
      · split
        · refine ⟨_, [_, _], .inl rfl, .command _,
            ((start.push (.visit (List.mem_cons_self ..) (List.mem_cons_self ..) _ _)).push
              (.walk (List.mem_cons_self ..) ?_)).done (a := [])⟩
          intro z mem
          rcases List.mem_append.mp mem with left | right
          · exact List.mem_append_left _ (List.mem_cons_of_mem _ left)
          · rcases List.mem_append.mp right with seen | last
            · exact List.mem_append_right _ seen
            · cases List.mem_singleton.mp last; exact List.mem_append_left _ (List.mem_cons_self ..)
        · refine ⟨_, [_], .inl rfl, .command _, (start.push (.walk (List.mem_cons_self ..) ?_)).done
            (a := [])⟩
          exact List.subset_cons_of_subset _ (List.Subset.refl _)
  | trackChild parent child =>
    simp only [driveStep]
    split
    · exact stale
    · rename_i c found
      split
      · exact stale
      · exact ⟨_, [], .inl rfl, .command _,
          ((start.modify parent fun f => .adopt found).modify child fun f => .attach
            (.child (List.mem_cons_self ..))).done (a := [])⟩
  | observe id exit o => exact ⟨_, _, .inl rfl, .command _, start.observer o⟩
  | exitDone id =>
    simp only [driveStep]
    split
    · exact stale
    · rename_i f found
      cases RunMachine.id_of_fiber? found
      exact ⟨_, [], .inl rfl, .exitDone found, .refl⟩
  | closeParAwait host y targets =>
    simp only [driveStep]
    split
    · exact stale
    · rename_i f found
      cases RunMachine.id_of_fiber? found
      exact ⟨_, [.loop f.id y], .inl rfl, .closePar found, Writes.refl.push (.loop y)⟩
  | link mode scope target who extra =>
    exact ⟨_, _, .inl rfl, .command _, idle.linkScope mode scope target who extra⟩
  | finish id exit =>
    simp only [driveStep]
    split
    · exact stale
    · rename_i f found
      cases RunMachine.id_of_fiber? found
      exact (Writes.exit found).imp fun _ h => ⟨_, .inl rfl, h⟩
  | drainDue =>
    have owed := (start.tail .due).done (a := (interp.dueResumes m.state).1.map .owed)
    rw [List.append_nil] at owed
    exact ⟨_, _, .inl rfl, .command _, Writes.drain (a := []) _ owed⟩
  | wake list phase => exact ⟨_, [], .inl rfl, .command _, idle.tail (.wake list phase)⟩
end Steps
end
end Effect4.Machine
