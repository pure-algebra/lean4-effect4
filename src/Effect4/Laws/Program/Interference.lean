import Effect4.Laws.Program.Moves
import Effect4.Laws.Machine.Keeps

/-!
# Laws.Program.Interference — what one evaluation does to the machine's other fibers

One native evaluation runs one fiber. It reads and writes the machine too: it spawns children, adds
an observer to a fiber it waits on, records an interrupt on a target, and filters every fiber's
observers by a cancelled token. This module states that list once:

* **The edits of another fiber** (`OtherEdit`, `OtherEdits`): an observer appended, observers
  filtered, an interrupt recorded (`interruptRecord`). Nothing else of another fiber changes.
* **The machine's interference** (`Interferes m m'`): the id counter does not go back, and every
  fiber of `m'` is a fiber of `m` with the same id under a word of edits, or is new: its id is at
  least `m`'s counter, with its initial program, flags, budget and context retained through edits.
* **The births of an evaluation** (`Births`): it writes no stored fiber, and it appends its newborn
  fibers at consecutive ids, with one fork record each (`evaluatePrim_births`,
  `exitScoped_births`, `evaluateNative_births`, `iteration_births`).
* **The classification** (`Births.interference`): so an evaluation interferes by its births alone.
  Its edits of another fiber are messages, which the settlement applies (`Iter.edits`).

This is Owicki and Gries's non-interference made one theorem for an evaluation: an assertion about
another fiber that each listed edit keeps, and that holds of a spawned fiber, is kept by every
evaluation. `MaskAged` (`Laws/Machine/MaskRuns.lean`) is its instance at the mask's fields.

Placement (AGENTS.md, Trust):

- concept `reactive-scheduling` (`docs/core/semantics.md` §2.4, invariants over execution traces,
  Owicki and Gries); the proposed registry claim is `command-moves`, role structure, of which this
  is the evaluation's half;
- reach: every native evaluation and iteration, at every machine, fiber, interpreter, row table and
  latch. It states the machine's fiber list and id counter; the stores, the races, the queues and
  the trace are outside it, and so is the evaluated fiber's own new state (`Footprint`);
- it does not establish which edits happen, any invariant, or anything of the commands around an
  evaluation (`driveStep`, `settle`);
- consumers: the goals packet's fiber positions (G2) and its per-program assertions at every
  command boundary, then the command-level classification (the research note
  `git:9455bff50:docs/research/2026-10-11-machine-from-the-base/README.md`, §5.2).
-/

set_option autoImplicit false

namespace Effect4.Program.Moves

open Effect4 Effect4.Machine Effect4.Program

/-- The machine's events at the native alphabets. -/
abbrev NRunEvent := RunEvent EffName EffThunk Val Err Defect FiberId Ann Ctx NCode NEvent

/-- The edits one evaluation makes to a fiber other than the one it runs. An interrupt carries the
interpreter it was recorded with. -/
inductive OtherEdit : NFiber → NFiber → Prop
  /-- An observer is appended: a join or a countdown waits on this fiber, or a scope link. -/
  | observe (g : NFiber) (o : Observer) : OtherEdit g { g with observers := g.observers ++ [o] }
  /-- The observers are filtered: a park's cleanup drops a token. -/
  | filterObservers (g : NFiber) (keep : Observer → Bool) :
      OtherEdit g { g with observers := g.observers.filter keep }
  /-- An interrupt is recorded on this fiber. -/
  | interruptCause (g : NFiber) (cause : Cause Err Defect FiberId Ann) :
      OtherEdit g (interruptWithCause cause g).1

/-- The interpreter-based view records the same fresh cause as the native message. -/
theorem OtherEdit.interrupted (interp : NInterp) (g : NFiber) (who : Option FiberId)
    (extra : ReasonAnnotations Ann) : OtherEdit g (interruptRecord interp who extra g).1 :=
  .interruptCause g (Machine.interruptCause interp who extra g.id)

/-- Words of edits of another fiber. -/
inductive OtherEdits : NFiber → NFiber → Prop
  /-- No edit. -/
  | refl (g : NFiber) : OtherEdits g g
  /-- One more edit at the end. -/
  | tail {g h k : NFiber} : OtherEdits g h → OtherEdit h k → OtherEdits g k

/-- Words of edits compose. -/
theorem OtherEdits.trans {g h k : NFiber} (a : OtherEdits g h) (b : OtherEdits h k) :
    OtherEdits g k := by
  induction b with
  | refl => exact a
  | tail _ e ih => exact .tail ih e

/-- The stable run fields of a message, including its unchanged operation counter.
Consumer: environment interference during the Timeout count prefix. -/
theorem OtherEdit.constants {g h : NFiber} (edit : OtherEdit g h) :
    (h.id, h.exit, h.currentOpCount) = (g.id, g.exit, g.currentOpCount) := by
  cases edit with
  | observe => rfl
  | filterObservers => rfl
  | interruptCause cause =>
    unfold interruptWithCause
    dsimp only
    repeat' split
    all_goals rfl

/-- The same stable observation composes along the actual message word. -/
theorem OtherEdits.constants {g h : NFiber} (word : OtherEdits g h) :
    (h.id, h.exit, h.currentOpCount) = (g.id, g.exit, g.currentOpCount) := by
  induction word with
  | refl => rfl
  | tail _ edit ih => exact edit.constants.trans ih

/-- An edit keeps the id. -/
theorem OtherEdit.id {g h : NFiber} (e : OtherEdit g h) : h.id = g.id :=
  congrArg Prod.fst e.constants

/-- A word of edits keeps the id. -/
theorem OtherEdits.id {g h : NFiber} (w : OtherEdits g h) : h.id = g.id :=
  congrArg Prod.fst w.constants

/-- An edit keeps the exit: an exited fiber records no interrupt. -/
theorem OtherEdit.exit {g h : NFiber} (e : OtherEdit g h) : h.exit = g.exit :=
  congrArg (fun observed => observed.2.1) e.constants

/-- A word of edits keeps the exit. -/
theorem OtherEdits.exit {g h : NFiber} (w : OtherEdits g h) : h.exit = g.exit :=
  congrArg (fun observed => observed.2.1) w.constants

/-- Messages retain the command fields of running or exited fibers.
Consumer: Guard queue transport through the shared message interpretation. -/
theorem OtherEdit.controls {g h : NFiber} (edit : OtherEdit g h)
    (eligible : g.running = true ∨ g.exit.isSome = true) :
    h.frame.current = g.frame.current ∧ h.parked = g.parked ∧ h.exit = g.exit ∧
      (g.running = true → h.running = true) := by
  cases edit with
  | observe => exact ⟨rfl, rfl, rfl, fun h => h⟩
  | filterObservers => exact ⟨rfl, rfl, rfl, fun h => h⟩
  | interruptCause cause =>
    cases exited : g.exit with
    | some exit =>
      simp only [interruptWithCause, exited, Option.isSome_some, ↓reduceIte]
      exact ⟨True.intro, True.intro, True.intro, fun h => h⟩
    | none =>
      have running : g.running = true := by
        rcases eligible with running | impossible
        · exact running
        · simp only [exited, Option.isSome_none, Bool.false_eq_true] at impossible
      cases mask : g.frame.interruptible <;>
        simp only [interruptWithCause, exited, mask, running, FiberCore.interruptible,
          FiberCore.recordCause, FiberCore.setDeferred, Option.isSome_none, ↓reduceIte,
          Bool.false_eq_true, and_self, implies_true]

/-- The existing other-fiber edit word composes its command-field observation. -/
theorem OtherEdits.controls {g h : NFiber} (word : OtherEdits g h)
    (eligible : g.running = true ∨ g.exit.isSome = true) :
    h.frame.current = g.frame.current ∧ h.parked = g.parked ∧ h.exit = g.exit ∧
      (g.running = true → h.running = true) := by
  induction word with
  | refl => exact ⟨rfl, rfl, rfl, fun h => h⟩
  | tail prior edit ih =>
    have next := edit.controls (eligible.elim (fun running => Or.inl (ih.2.2.2 running))
      (fun exited => Or.inr (ih.2.2.1 ▸ exited)))
    exact ⟨next.1.trans ih.1, next.2.1.trans ih.2.1, next.2.2.1.trans ih.2.2.1,
      fun running => next.2.2.2 (ih.2.2.2 running)⟩

/-- Environment interference preserves every saved continuation, including interrupted fibers. -/
theorem OtherEdit.stack {g h : NFiber} (edit : OtherEdit g h) : h.frame.stack = g.frame.stack := by
  cases edit with
  | observe => rfl
  | filterObservers => rfl
  | interruptCause cause =>
    unfold interruptWithCause
    dsimp only
    repeat' split
    all_goals rfl

/-- The actual environment edit word preserves the saved continuation stack. -/
theorem OtherEdits.stack {g h : NFiber} (word : OtherEdits g h) : h.frame.stack = g.frame.stack := by
  induction word with
  | refl => rfl
  | tail prior edit ih => exact edit.stack.trans ih

/-- The initial fields of an allocated fiber, retained as proof data.
This witness reuses the machine's code and context; it adds no stored program syntax. -/
structure Birth where
  program : NCode
  flag : Bool
  budget : Nat × Bool
  context : Ctx

/-- A birth names the machine's existing initialization. -/
def Birth.fiber (birth : Birth) (id : FiberId) : NFiber :=
  RunFiber.make id birth.program birth.flag birth.budget birth.context

/-- A total witness table has an irrelevant entry outside the allocated interval. -/
def Birth.empty : Birth := ⟨.success .unit, true, (0, false), emptyCtx⟩

/-- The shared table identifies every fresh fiber's initialization by its allocated id.
The interval and the table survive composition; they serve the whole-machine mask instance. -/
structure Interferes (m m' : NativeMachine) : Prop where
  nextId : m.nextId ≤ m'.nextId
  births : ∃ born : Nat → Birth, ∀ g' ∈ m'.fibers,
    (∃ g ∈ m.fibers, OtherEdits g g') ∨
    (m.nextId ≤ g'.id.value ∧ g'.id.value < m'.nextId ∧
      OtherEdits ((born g'.id.value).fiber g'.id) g')

/-- The existing per-fiber initialization interface forgets the shared table and upper bound. -/
theorem Interferes.fibers {m m' : NativeMachine} (h : Interferes m m') (g' : NFiber)
    (member : g' ∈ m'.fibers) : (∃ g ∈ m.fibers, OtherEdits g g') ∨
    (m.nextId ≤ g'.id.value ∧ ∃ program flag budget context,
      OtherEdits (RunFiber.make g'.id program flag budget context) g') := by
  obtain ⟨born, rows⟩ := h.births
  rcases rows g' member with old | ⟨lower, _, word⟩
  · exact .inl old
  · exact .inr ⟨lower, (born g'.id.value).program, (born g'.id.value).flag,
      (born g'.id.value).budget, (born g'.id.value).context, word⟩

/-- No interference allocates no new fiber. -/
theorem Interferes.refl (m : NativeMachine) : Interferes m m :=
  ⟨Nat.le_refl _, fun _ => Birth.empty, fun g' mem => .inl ⟨g', mem, .refl _⟩⟩

/-- Composition concatenates the allocation intervals and retains each interval's birth table. -/
theorem Interferes.trans {m m' m'' : NativeMachine} (a : Interferes m m') (b : Interferes m' m'') :
    Interferes m m'' := by
  obtain ⟨first, rows⟩ := a.births
  obtain ⟨second, rows'⟩ := b.births
  refine ⟨Nat.le_trans a.nextId b.nextId, fun n => if n < m'.nextId then first n else second n,
    fun g'' mem => ?_⟩
  rcases rows' g'' mem with ⟨g', mem', w'⟩ | ⟨lower, upper, born⟩
  · rcases rows g' mem' with ⟨g, memOld, w⟩ | ⟨lower, upper, born⟩
    · exact .inl ⟨g, memOld, w.trans w'⟩
    · refine .inr ⟨w'.id ▸ lower, ?_, ?_⟩
      · rw [w'.id]
        exact Nat.lt_of_lt_of_le upper b.nextId
      · dsimp only
        rw [w'.id, if_pos upper]
        exact born.trans w'
  · refine .inr ⟨Nat.le_trans a.nextId lower, upper, ?_⟩
    dsimp only
    rw [if_neg (Nat.not_lt.mpr lower)]
    exact born

/-- Replacing a fiber of the machine by an edit of it allocates no birth. -/
theorem Interferes.update {m : NativeMachine} {t t' : NFiber} (mem : t ∈ m.fibers)
    (edit : OtherEdits t t') : Interferes m (m.update t') := by
  refine ⟨Nat.le_refl _, fun _ => Birth.empty, fun g' memNew => ?_⟩
  unfold RunMachine.update at memNew
  obtain ⟨g, memOld, eq⟩ := List.mem_map.mp memNew
  split at eq
  · exact .inl ⟨t, mem, eq ▸ edit⟩
  · exact .inl ⟨g, memOld, eq ▸ .refl _⟩

/-- A park's cleanup filters every fiber's observers. -/
theorem Interferes.filterObservers (m : NativeMachine) (keep : Observer → Bool) :
    Interferes m { m with fibers := m.fibers.map fun g => { g with observers := g.observers.filter keep } } := by
  refine ⟨Nat.le_refl _, fun _ => Birth.empty, fun g' mem => ?_⟩
  obtain ⟨g, memOld, eq⟩ := List.mem_map.mp mem
  exact .inl ⟨g, memOld, eq ▸ .tail (.refl g) (.filterObservers g keep)⟩

/-! ## The classification -/

/-- Every old first lookup survives under the existing word of other-fiber edits.
Consumer: exact stored-stack transport, including machines with duplicate ids. -/
def LookupEdits (before after : NativeMachine) : Prop :=
  ∀ id fiber, before.fiber? id = some fiber →
    ∃ next, after.fiber? id = some next ∧ OtherEdits fiber next

theorem LookupEdits.refl (m : NativeMachine) : LookupEdits m m :=
  fun _ fiber found => ⟨fiber, found, .refl _⟩

theorem LookupEdits.trans {m n o : NativeMachine} (first : LookupEdits m n)
    (second : LookupEdits n o) : LookupEdits m o := by
  intro id fiber found
  obtain ⟨middle, seen, edits⟩ := first id fiber found
  obtain ⟨last, final, more⟩ := second id middle seen
  exact ⟨last, final, edits.trans more⟩

theorem LookupEdits.ofFibers {m n : NativeMachine} (same : n.fibers = m.fibers) :
    LookupEdits m n := by
  intro id fiber found
  exact ⟨fiber, by simpa only [RunMachine.fiber?, same] using found, .refl _⟩

/-- A first-lookup update transports exactly the selected record's word of edits. -/
theorem LookupEdits.update {m : NativeMachine} {target : FiberId} {fiber next : NFiber}
    (found : m.fiber? target = some fiber) (edits : OtherEdits fiber next) :
    LookupEdits m (m.update next) := by
  have key : fiber.id = target := of_decide_eq_true
    (List.find?_some (p := fun g : NFiber => decide (g.id = target)) found)
  intro id old seen
  by_cases same : id = next.id
  · have before : old = fiber := Option.some.inj (by
      rw [same, edits.id, key] at seen
      exact seen.symm.trans found)
    subst old
    refine ⟨next, ?_, edits⟩
    rw [same]
    exact RunMachine.fiber?_update_self next m
      ⟨fiber, List.mem_of_find?_eq_some found, edits.id.symm⟩
  · exact ⟨old, (RunMachine.fiber?_update_other next m id same).trans seen, .refl _⟩

theorem LookupEdits.append (m : NativeMachine) (rows : List NFiber) :
    LookupEdits m {m with fibers := m.fibers ++ rows} := by
  intro id fiber found
  refine ⟨fiber, ?_, .refl _⟩
  unfold RunMachine.fiber? at found
  simp only [RunMachine.fiber?, List.find?_append, found, Option.some_or]

theorem LookupEdits.map (m : NativeMachine) (edit : NFiber → NFiber)
    (word : ∀ fiber, OtherEdits fiber (edit fiber)) :
    LookupEdits m {m with fibers := m.fibers.map edit} := by
  intro id fiber found
  refine ⟨edit fiber, ?_, word fiber⟩
  unfold RunMachine.fiber? at found ⊢
  rw [List.find?_map]
  have predicate : ((fun g : NFiber => decide (g.id = id)) ∘ edit) =
      (fun g : NFiber => decide (g.id = id)) := by
    funext g
    simp only [Function.comp_def, (word g).id]
  rw [predicate, found]
  rfl

/-- The one native census retains births and forward first lookups.
Consumer: NativeStacks projects stack equality without a uniqueness premise. -/
structure InterferesWithLookup (before after : NativeMachine) : Prop where
  backward : Interferes before after
  lookup : LookupEdits before after

theorem InterferesWithLookup.refl (m : NativeMachine) : InterferesWithLookup m m :=
  ⟨.refl _, .refl _⟩

theorem InterferesWithLookup.trans {m n o : NativeMachine}
    (first : InterferesWithLookup m n) (second : InterferesWithLookup n o) :
    InterferesWithLookup m o := ⟨first.backward.trans second.backward, first.lookup.trans second.lookup⟩

/-! ## Births: what an evaluation writes to the fiber table

An evaluation writes no stored fiber. What it does to another fiber is a message (`Iter.edits`), which
the driver interprets after it stores the evaluated fiber (`settle`). So its machine holds the old
rows, then the fibers that it spawned, each at its initialization. -/

/-- The rows of fibers born at consecutive ids from `n`. -/
def birthRows : Nat → List Birth → List NFiber
  | _, [] => []
  | n, birth :: rest => birth.fiber ⟨n⟩ :: birthRows (n + 1) rest

theorem birthRows_append (left right : List Birth) (n : Nat) :
    birthRows n (left ++ right) = birthRows n left ++ birthRows (n + left.length) right := by
  induction left generalizing n with
  | nil => rfl
  | cons birth rest ih =>
    simp only [List.cons_append, birthRows, ih, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

/-- A born row is its table entry at its id. -/
theorem mem_birthRows {born : List Birth} {n : Nat} {g : NFiber} (member : g ∈ birthRows n born) :
    n ≤ g.id.value ∧ g.id.value < n + born.length ∧
      g = ((born[g.id.value - n]?).getD Birth.empty).fiber g.id := by
  induction born generalizing n with
  | nil => cases member
  | cons birth rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · refine ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos _), ?_⟩
      change _ = (((birth :: rest)[n - n]?).getD Birth.empty).fiber _
      rw [Nat.sub_self]
      rfl
    · obtain ⟨lower, upper, entry⟩ := ih later
      refine ⟨Nat.le_of_succ_le lower, by simp only [List.length_cons]; omega, ?_⟩
      have shift : g.id.value - n = (g.id.value - (n + 1)) + 1 := by omega
      rw [shift, List.getElem?_cons_succ]
      exact entry

/-- **The machine gained newborn fibers alone**: the old rows in order, then each birth at the
counter's next ids, with one fork record per birth. -/
def Births (m m' : NativeMachine) : Prop :=
  ∃ born : List Birth, m'.fibers = m.fibers ++ birthRows m.nextId born ∧
    m'.nextId = m.nextId + born.length ∧
    m'.forks.map (·.child) = m.forks.map (·.child) ++ (birthRows m.nextId born).map (·.id)

/-- An edit outside the fiber table, its counter and the fork records bears no fiber. -/
theorem Births.same {m m' : NativeMachine} (fibers : m'.fibers = m.fibers)
    (nextId : m'.nextId = m.nextId)
    (forks : m'.forks.map (·.child) = m.forks.map (·.child) := by rfl) : Births m m' :=
  ⟨[], fibers.trans (List.append_nil _).symm, nextId, forks.trans (List.append_nil _).symm⟩

theorem Births.refl (m : NativeMachine) : Births m m := .same rfl rfl

/-- Births compose in allocation order. -/
theorem Births.trans {m m' m'' : NativeMachine} (first : Births m m') (second : Births m' m'') :
    Births m m'' := by
  obtain ⟨left, rows, next, forks⟩ := first
  obtain ⟨right, rows', next', forks'⟩ := second
  refine ⟨left ++ right, ?_, ?_, ?_⟩
  · rw [rows', rows, next, birthRows_append, List.append_assoc]
  · rw [next', next, List.length_append, Nat.add_assoc]
  · rw [forks', forks, next, birthRows_append, List.map_append, List.append_assoc]

/-- A spawn bears one fiber: the program, the start flag, and the parent's budget and context. -/
theorem Births.spawn (interp : NInterp) (m : NativeMachine) (parent : NFiber) (program : NCode)
    (options : Supervision.ForkOptions) (site : List Nat) :
    Births m (spawn interp m parent program options site).1 :=
  ⟨[⟨program, match options.maskMode with
      | .interruptible => true
      | .uninterruptible => false
      | .inherit => parent.frame.interruptible, interp.budgetOf parent.context, parent.context⟩],
    rfl, rfl, List.map_append⟩

theorem Births.start (m : NativeMachine) (parent : NFiber) (child : FiberId) (immediate : Bool) :
    Births m (start m parent child immediate).1 := by
  unfold Machine.start
  split <;> exact .same rfl rfl

/-- The parallel close bears its finalizers, in close order. -/
theorem Births.forkFinalizers (interp : NInterp) (host : NFiber) :
    ∀ (m : NativeMachine) (programs : List NCode), Births m (forkFinalizers interp m host programs).1
  | m, [] => .refl m
  | m, program :: rest => by
    unfold Machine.forkFinalizers
    exact (Births.spawn interp m host program _ []).trans (Births.forkFinalizers interp host _ rest)

theorem Births.countdownParkEdits (interp : NInterp) (m : NativeMachine)
    (fiber : NFiber) (targets : List FiberId) (resume : Resume EffName) (failFast : Bool) :
    Births m (Machine.countdownParkEdits interp m fiber targets resume failFast).1 := by
  unfold Machine.countdownParkEdits
  dsimp only
  split <;> exact .same rfl rfl

theorem Births.linkScopeEdits (interp : NInterp) (m : NativeMachine)
    (mode : Supervision.ScopeMode) (scope : Nat) (target : FiberId)
    (who : Option FiberId) (extra : ReasonAnnotations Ann) :
    Births m (Machine.linkScopeEdits interp m mode scope target who extra).1 := by
  unfold Machine.linkScopeEdits
  split
  · exact .same rfl rfl
  · split <;> exact .same rfl rfl
  · split
    · exact .same rfl rfl
    · split
      · exact .refl _
      · split <;> exact .same rfl rfl

/-- **Births interfere with no stored fiber**: each old row keeps its lookup, and each new row is
its birth. -/
theorem Births.interference {m m' : NativeMachine} (births : Births m m') :
    InterferesWithLookup m m' := by
  obtain ⟨born, rows, next, _⟩ := births
  refine ⟨⟨next ▸ Nat.le_add_right _ _, fun n => (born[n - m.nextId]?).getD Birth.empty,
    fun g member => ?_⟩, (LookupEdits.append m (birthRows m.nextId born)).trans (.ofFibers rows)⟩
  rw [rows] at member
  rcases List.mem_append.mp member with old | new
  · exact .inl ⟨g, old, .refl _⟩
  · obtain ⟨lower, upper, entry⟩ := mem_birthRows new
    exact .inr ⟨lower, next ▸ upper, entry ▸ .refl _⟩

/-- A spawn records the actual program, start flag, budget and parent's context at the new id. -/
theorem Interferes.spawn (interp : NInterp) (m : NativeMachine) (parent : NFiber) (program : NCode)
    (options : Supervision.ForkOptions) (site : List Nat) :
    Interferes m (spawn interp m parent program options site).1 :=
  (Births.spawn interp m parent program options site).interference.backward

theorem InterferesWithLookup.update {m : NativeMachine} {target : FiberId} {fiber next : NFiber}
    (found : m.fiber? target = some fiber) (edits : OtherEdits fiber next) :
    InterferesWithLookup m (m.update next) :=
  ⟨.update (List.mem_of_find?_eq_some found) edits, .update found edits⟩

theorem InterferesWithLookup.modify (m : NativeMachine) (target : FiberId) (edit : NFiber → NFiber)
    (word : ∀ fiber, OtherEdits fiber (edit fiber)) :
    InterferesWithLookup m (m.modify target edit) := by
  unfold RunMachine.modify
  split
  · exact .refl _
  · rename_i fiber found
    exact .update found (word fiber)

theorem InterferesWithLookup.thenObserve {m n : NativeMachine} (held : InterferesWithLookup m n)
    (target : FiberId) (observer : Observer) :
    InterferesWithLookup m (n.modify target fun fiber => {fiber with observers := fiber.observers ++ [observer]}) :=
  held.trans (.modify n target _ (fun fiber => .tail (.refl _) (.observe fiber observer)))

theorem InterferesWithLookup.filterObservers (m : NativeMachine) (keep : Observer → Bool) :
    InterferesWithLookup m {m with fibers := m.fibers.map fun fiber =>
      {fiber with observers := fiber.observers.filter keep}} :=
  ⟨.filterObservers m keep, LookupEdits.map m _ (fun fiber => .tail (.refl _) (.filterObservers fiber keep))⟩

/-- Each native message changes only the fields named by the structural edit relation.
Consumer: settlement transport and eager administrative adapters. -/
theorem InterferesWithLookup.fiberEdit (edit : FiberEdit Err Defect FiberId Ann)
    (m : NativeMachine) : InterferesWithLookup m (applyFiberEdit edit m).1 := by
  cases edit with
  | observe target observer =>
    exact (InterferesWithLookup.refl m).thenObserve target observer
  | dropToken token => exact .filterObservers m _
  | interrupt target cause =>
    simp only [applyFiberEdit]
    split
    · exact .refl _
    · rename_i fiber found
      exact .update found (.tail (.refl fiber) (.interruptCause fiber cause))

/-- A message word composes the same lookup and allocation transport once. -/
theorem InterferesWithLookup.fiberEdits (edits : List (FiberEdit Err Defect FiberId Ann))
    (m : NativeMachine) : InterferesWithLookup m (applyFiberEdits edits m).1 := by
  unfold applyFiberEdits
  suffices ∀ acc : NativeMachine × List (Cmd EffName EffThunk Val Err Defect FiberId Ann),
      InterferesWithLookup acc.1 (edits.foldl (fun held edit =>
        let next := applyFiberEdit edit held.1
        (next.1, held.2 ++ next.2)) acc).1 from this (m, [])
  intro acc
  induction edits generalizing acc with
  | nil => exact .refl _
  | cons edit rest ih =>
    simp only [List.foldl_cons]
    exact (fiberEdit edit acc.1).trans
      (ih ((applyFiberEdit edit acc.1).1, acc.2 ++ (applyFiberEdit edit acc.1).2))

/-- The eager scope adapter interprets the same structural message word. -/
theorem InterferesWithLookup.linkScope (interp : NInterp) (m : NativeMachine) (mode : Supervision.ScopeMode)
    (scope : Nat) (target : FiberId) (who : Option FiberId) (extra : ReasonAnnotations Ann) :
    InterferesWithLookup m (linkScope interp m mode scope target who extra).1 :=
  (Births.linkScopeEdits interp m mode scope target who extra).interference.trans (fiberEdits _ _)

/-- A scope link projects the actual first-lookup edit classification. -/
theorem Interferes.linkScope (interp : NInterp) (m : NativeMachine) (mode : Supervision.ScopeMode)
    (scope : Nat) (target : FiberId) (interruptor : Option FiberId) (extra : ReasonAnnotations Ann) :
    Interferes m (linkScope interp m mode scope target interruptor extra).1 :=
  (InterferesWithLookup.linkScope interp m mode scope target interruptor extra).backward

/-! ## One evaluation, and what it interferes with -/

/-- The frame machine's step, delegated, appends to the trace alone. -/
theorem stepFrame_births (interp : NInterp) (m : NativeMachine) (f : NFiber) (yielding : Bool) :
    Births m (evaluatePrim.stepFrame interp m f yielding).machine := by
  unfold evaluatePrim.stepFrame evaluatePrim.finishFrame
  dsimp only
  split <;> exact .same rfl rfl

/-- An exit meeting the stack appends to the trace alone. -/
theorem finalizerOr_births (interp : NInterp) (m : NativeMachine) (f : NFiber)
    (yielding : Bool) (exit : ExitV) :
    Births m (evaluatePrim.finalizerOr interp m f yielding exit).machine := by
  cases exit <;> unfold evaluatePrim.finalizerOr <;> dsimp only
  all_goals
    split
    · split
      · exact .same rfl rfl
      · exact stepFrame_births _ _ _ _
    · exact stepFrame_births _ _ _ _

/-- Every `withFiber` action, on the machine. -/
theorem withFiber_births (interp : NInterp) (m : NativeMachine) (f : NFiber) (yielding : Bool)
    (action : NAction) :
    Births m (evaluatePrim.withFiber interp m f yielding action).machine := by
  cases action with
  | fork program options site =>
    simp only [evaluatePrim.withFiber]
    refine Births.trans ?_ (.start _ _ _ _)
    refine Births.trans ?_ (.spawn _ _ _ _ _ _)
    split
    · exact .refl _
    · exact .same rfl rfl
  | forkIn program options scope site =>
    simp only [evaluatePrim.withFiber]
    refine Births.trans ?_ (.start _ _ _ _)
    exact Births.spawn _ _ _ _ _ _
  | forkScoped program options site =>
    simp only [evaluatePrim.withFiber]
    split
    · refine Births.trans ?_ (.start _ _ _ _)
      exact Births.spawn _ _ _ _ _ _
    · exact .refl _
  | ambientScope =>
    simp only [evaluatePrim.withFiber]
    split <;> exact .refl _
  | runIn target scope => exact Births.linkScopeEdits _ _ _ _ _ _ _
  | interrupt target => exact .refl _
  | interruptAs target who =>
    simp only [evaluatePrim.withFiber, evaluatePrim.interruptAs]
    split
    · exact .refl _
    · exact .same rfl rfl
  | interruptScoped target =>
    simp only [evaluatePrim.withFiber]
    split <;> exact .refl _
  | interruptAll targets interruptor => exact .refl _
  | awaitAll targets => exact Births.countdownParkEdits _ _ _ _ _ _
  | awaitAllFailFast targets => exact Births.countdownParkEdits _ _ _ _ _ _
  | snapshotChildren => exact .refl _
  | awaitNewChildren snapshot => exact Births.countdownParkEdits _ _ _ _ _ _
  | raceAll entrants site =>
    simp only [evaluatePrim.withFiber, beginRace]
    exact .same rfl rfl
  | raceAllFirst entrants site =>
    simp only [evaluatePrim.withFiber, beginRace]
    exact .same rfl rfl
  | setInterruptible body flag =>
    cases flag <;> exact .refl _
  | setContext context => exact .same rfl rfl
  | getContext => exact .refl _
  | getId => exact .refl _
  | closeScope scope exit =>
    simp only [evaluatePrim.withFiber]
    split
    · exact .refl _
    · exact .same rfl rfl
    · exact .same rfl rfl
  | closePar finalizers => exact Births.forkFinalizers _ _ _ _
  | refuse cause => exact .refl _
  | dropObservers token => exact .refl _
  | cancelRace race =>
    simp only [evaluatePrim.withFiber]
    split <;> exact .refl _
  | getInterruptible => exact .refl _

/-- **One primitive evaluation**'s interference on the machine's fibers. -/
@[semantics "reactive-scheduling"]
theorem evaluatePrim_births (interp : NInterp) (m : NativeMachine) (f : NFiber)
    (yielding : Bool) :
    Births m (evaluatePrim interp m f yielding).machine := by
  unfold evaluatePrim
  split
  · exact .same rfl rfl
  · dsimp only
    split
    · exact .same rfl rfl
    · exact .same rfl rfl
  · split
    · exact .refl _
    · unfold registerRace
      split
      · exact .refl _
      · exact .same rfl rfl
    · exact Births.countdownParkEdits _ _ _ _ _ _
    · split
      · exact .refl _
      · split
        · exact .refl _
        · exact .same rfl rfl
    · split
      · split
        · exact withFiber_births _ _ _ _ _
        · exact stepFrame_births _ _ _ _
      · split
        · exact .same rfl rfl
        · exact .refl _
      · exact finalizerOr_births _ _ _ _ _
      · exact finalizerOr_births _ _ _ _ _
      · exact stepFrame_births _ _ _ _

/-- The scoped exit writes the stores and the trace alone. -/
theorem exitScoped_births (root : NativeEff) (m : NativeMachine) (f : NFiber)
    (yielding : Bool) (exit : ExitV) :
    Births m (exitScoped root m f yielding exit).machine := by
  unfold exitScoped
  dsimp only
  split
  · split
    · exact .same rfl rfl
    · split <;> exact .same rfl rfl
  · exact evaluatePrim_births _ _ _ _

/-- **One native evaluation**'s interference on the machine's fibers. -/
@[semantics "reactive-scheduling"]
theorem evaluateNative_births (root : NativeEff) (table : RowTable) (m : NativeMachine)
    (f : NFiber) (yielding : Bool) :
    Births m (evaluateNative root m f yielding table).machine := by
  unfold evaluateNative
  split
  · split
    · unfold enterScoped
      exact .same rfl rfl
    · exact evaluatePrim_births _ _ _ _
  · exact exitScoped_births _ _ _ _ _
  · exact exitScoped_births _ _ _ _ _
  · exact evaluatePrim_births _ _ _ _

/-- **One iteration of the native loop**'s interference on the machine's fibers. The pointer of
the evaluation's half of the proposed claim `command-moves`. -/
@[semantics "reactive-scheduling"]
theorem iteration_births (root : NativeEff) (table : RowTable) (interp : NInterp)
    (m : NativeMachine) (f : NFiber) (yielding : Bool) :
    Births m (iteration (evaluator := evaluatorFor root table) interp m f yielding).machine := by
  unfold iteration
  dsimp only
  split
  · rename_i it h
    have injected : Births m it.machine := by
      unfold injectYield at h
      split at h
      · cases h
        exact .same rfl rfl
      · cases h
    exact injected.trans (evaluateNative_births _ _ _ _ _)
  · exact evaluateNative_births _ _ _ _ _

/-! The interference with stored fibers is the births' reading (`Births.interference`). -/

theorem withFiber_interference (interp : NInterp) (m : NativeMachine) (f : NFiber) (yielding : Bool)
    (action : NAction) :
    InterferesWithLookup m (evaluatePrim.withFiber interp m f yielding action).machine :=
  (withFiber_births interp m f yielding action).interference

@[semantics "reactive-scheduling"]
theorem evaluateNative_interference (root : NativeEff) (table : RowTable) (m : NativeMachine)
    (f : NFiber) (yielding : Bool) :
    InterferesWithLookup m (evaluateNative root m f yielding table).machine :=
  (evaluateNative_births root table m f yielding).interference

/-- The pointer of the evaluation's half of the proposed claim `command-moves`. -/
@[semantics "reactive-scheduling"]
theorem iteration_interference (root : NativeEff) (table : RowTable) (interp : NInterp)
    (m : NativeMachine) (f : NFiber) (yielding : Bool) :
    InterferesWithLookup m (iteration (evaluator := evaluatorFor root table) interp m f yielding).machine :=
  (iteration_births root table interp m f yielding).interference

@[semantics "reactive-scheduling"]
theorem evaluateNative_interferes (root : NativeEff) (table : RowTable) (m : NativeMachine)
    (f : NFiber) (yielding : Bool) : Interferes m (evaluateNative root m f yielding table).machine :=
  (evaluateNative_interference root table m f yielding).backward

@[semantics "reactive-scheduling"]
theorem iteration_interferes (root : NativeEff) (table : RowTable) (interp : NInterp)
    (m : NativeMachine) (f : NFiber) (yielding : Bool) :
    Interferes m (iteration (evaluator := evaluatorFor root table) interp m f yielding).machine :=
  (iteration_interference root table interp m f yielding).backward

end Effect4.Program.Moves
