import Effect4.Library.Words
import Effect4.Laws.Step.Table
import Effect4.Laws.Data.ListRel
import Effect4.Laws.Program.Authoring.Folds
import Effect4.Laws.Program.Typed.HandleIdentity
import Effect4.Laws.Data.NatDecimal

/-!
# Reading a step term: the values of the authoring builders and of the words (row 255)

A step statement of a composed module says that a step's source term reads a value. This file
holds the judgment and what each builder of a step term reads, from what its arguments read.
It names no module.

- **A source term reads a value at a scope** (`Reads`): it elaborates there, and its tree has
  the value. A step statement holds at every scope, for every caller's term that reads the
  step's arguments.
- **A caller's term under a step's folds** (`Captured`) keeps its value under the two binders
  that a fold mints. A variable that an author wrote has it (`captured_var`), and so has a
  minted name that differs from the fold's two names (`captured_minted`).
- **The builders**: a literal, an application, a record's read, overwrite and construction,
  and a fold with minted binders (`reads_foldWith`, `reads_foldWith_model`).
- **The atoms**: the value of each native atom that a step term uses (`atom_…`).
- **The words** of `src/Effect4/Library/Words.lean`: what each reads (`reads_…`).
- **The removal by identity** (`reads_removeById`): the pass `removeById` reads the filter by
  identity, on the encoding of every list of entries whose `id` field reads the table's handle
  (`src/Effect4/Laws/Step/Table.lean`).

The rules of a fold's two binders are the scope reader's. The two names that `foldWith` mints
at a scope are two names (`mint_acc_ne_item`), so under the binders the accumulator's name
reads the accumulator and the element's name the element (`reads_minted_acc`,
`reads_minted_item`). A caller's term keeps its value there by its own premise (`Captured`).

Placement. Concept `translation-simulation`, requirement R10. Every lemma here is a helper of
a module's step statements: the Queue's six (`src/Effect4/Laws/Library/Queue/Steps.lean`) and
Semaphore's five (`src/Effect4/Laws/Library/Semaphore/Steps.lean`), parts of the proposed
claims `queue-expansion-agrees` and `semaphore-expansion-agrees`. Its consumer is the proof of
a step statement, through the module's own reading lemmas. The lemmas establish nothing of a
model's step by themselves. The typed twin of this file is
`src/Effect4/Laws/Step/Checking.lean`.
-/

set_option autoImplicit false

namespace Effect4.Modules

open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Authoring
open Effect4.Constructive.List (foldl_keep)

/-! ## Reading a source term -/

/-- **A source term reads a value at a scope**: it elaborates under the scope's names, and its
tree evaluates to the value in an environment. -/
def Reads (src : TermSrc) (env : Env) (path : List Nat) (vals : List Val) (v : Val) : Prop :=
  ∃ t, src env path = .ok t ∧ evalTerm vals t = some v

/-- **A caller's term under a step's folds.** It reads one value at the scope. It reads the
same value under the two binders that a fold of that scope mints, whatever they hold. A
variable that an author wrote is such a term, and so is a literal. -/
structure Captured (src : TermSrc) (env : Env) (path : List Nat) (vals : List Val) (v : Val) :
    Prop where
  atScope : Reads src env path vals v
  underFold : ∀ acc item : Val,
    Reads src (env.push [env.mint "acc", env.mint "item"]) path (vals ++ [acc, item]) v

/-! ## Reading: the base facts -/

/-- A reading at another value that is the same value. -/
theorem Reads.to {src : TermSrc} {env : Env} {path : List Nat} {vals : List Val} {v w : Val}
    (h : Reads src env path vals v) (same : v = w) : Reads src env path vals w := same ▸ h

/-- A source's tree is one tree: what it reads, its tree evaluates to. -/
theorem Reads.eval {src : TermSrc} {env : Env} {path : List Nat} {vals : List Val} {v : Val}
    (h : Reads src env path vals v) {t : Term} (tree : src env path = .ok t) :
    evalTerm vals t = some v := by
  obtain ⟨t', tree', value⟩ := h
  rw [tree] at tree'
  cases tree'
  exact value

theorem reads_lit (value : Lit) (env : Env) (path : List Nat) (vals : List Val) {v : Val}
    (h : value.toVal = some v) : Reads (lit value) env path vals v := ⟨.lit value, rfl, h⟩

theorem reads_nat (n : Nat) (env : Env) (path : List Nat) (vals : List Val) :
    Reads (nat n) env path vals (Val.nat n) := reads_lit _ env path vals rfl

theorem reads_bool (b : Bool) (env : Env) (path : List Nat) (vals : List Val) :
    Reads (bool b) env path vals (Val.bool b) := reads_lit _ env path vals rfl

/-- The sources read the values, one by one. -/
abbrev ReadsAll (srcs : List TermSrc) (env : Env) (path : List Nat) (vals : List Val)
    (vs : List Val) : Prop :=
  ListRel (fun src v => Reads src env path vals v) srcs vs

/-- A list whose elements are related to their answers is read to the answers. -/
theorem mapM_ok {α β ε : Type} (f : α → Except ε β) (xs : List α) (ys : List β)
    (h : ListRel (fun x y => f x = .ok y) xs ys) : xs.mapM f = .ok ys := by
  refine Constructive.List.mapM_ok_iff.mpr ?_
  induction h with
  | nil => rfl
  | cons answer _ rest => rw [List.map_cons, List.map_cons, answer, rest]

theorem evalTerms_ok (vals : List Val) :
    ∀ (ts : List Term) (vs : List Val), ListRel (fun t v => evalTerm vals t = some v) ts vs →
      evalTerms vals (termsOfList ts) = some vs
  | [], _, h => by cases h; rfl
  | t :: ts, _, h => by
    cases h with
    | cons ht rest =>
      rename_i v vs
      show (evalTerm vals t).bind (fun v => (evalTerms vals (termsOfList ts)).bind
        fun rest => some (v :: rest)) = _
      rw [ht, Option.bind_some, evalTerms_ok vals ts vs rest, Option.bind_some]

/-- The trees of sources that read values, with the values of the trees. -/
theorem ReadsAll.trees {srcs : List TermSrc} {env : Env} {path : List Nat} {vals vs : List Val}
    (h : ReadsAll srcs env path vals vs) :
    ∃ ts, ListRel (fun (src : TermSrc) t => src env path = .ok t) srcs ts ∧
      ListRel (fun t v => evalTerm vals t = some v) ts vs := by
  induction h with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons head _ ih =>
    obtain ⟨t, tree, value⟩ := head
    obtain ⟨ts, trees, values⟩ := ih
    exact ⟨t :: ts, .cons tree trees, .cons value values⟩

/-- **An application reads its atom's answer** on the values that its arguments read. -/
theorem reads_app {atom : String} {args : List TermSrc} {env : Env} {path : List Nat}
    {vals vs : List Val} {v : Val} (hargs : ReadsAll args env path vals vs)
    (answer : nativeAtom atom vs = some v) : Reads (app atom args) env path vals v := by
  obtain ⟨ts, trees, values⟩ := hargs.trees
  refine ⟨.app atom (termsOfList ts), ?_, ?_⟩
  · show (args.mapM (fun src => src env path) >>= fun xs =>
      Except.ok (Term.app atom (termsOfList xs))) = _
    rw [mapM_ok _ args ts trees]
    rfl
  · show (evalTerms vals (termsOfList ts)).bind (nativeAtom atom) = _
    rw [evalTerms_ok vals ts vs values]
    exact answer

/-- A required field reads what the record holds under the name. -/
theorem reads_field {target : TermSrc} {env : Env} {path : List Nat} {vals : List Val}
    {record v : Val} {name : String} (htarget : Reads target env path vals record)
    (held : Machine.Record.read false record name = some v) :
    Reads (field target name) env path vals v := by
  obtain ⟨t, tree, value⟩ := htarget
  refine ⟨.field .required t name, ?_, ?_⟩
  · show (target env path >>= fun x => Except.ok (Term.field .required x name)) = _
    rw [tree]
    rfl
  · show (evalTerm vals t).bind (fun x => Machine.Record.read false x name) = _
    rw [value]
    exact held

/-- An overwrite reads the record with the field replaced. -/
theorem reads_recordSet {target replacement : TermSrc} {env : Env} {path : List Nat}
    {vals : List Val} {record next written : Val} {name : String}
    (htarget : Reads target env path vals record)
    (hreplacement : Reads replacement env path vals next)
    (set : Machine.Record.set record name next = some written) :
    Reads (recordSet target name replacement) env path vals written := by
  obtain ⟨t, tree, value⟩ := htarget
  obtain ⟨r, tree', value'⟩ := hreplacement
  refine ⟨.recordSet t name r, ?_, ?_⟩
  · show (target env path >>= fun x => replacement env path >>= fun y =>
      Except.ok (Term.recordSet x name y)) = _
    rw [tree, tree']
    rfl
  · show (evalTerm vals t).bind (fun x => (evalTerm vals r).bind fun y =>
      Machine.Record.set x name y) = _
    rw [value, value']
    exact set

/-- A relation on the images of a map is the relation through the map. -/
theorem Pointwise.of_map {α β γ : Type} {r : β → γ → Prop} {f : α → β} :
    ∀ {xs : List α} {ys : List γ}, ListRel r (xs.map f) ys →
      ListRel (fun x y => r (f x) y) xs ys :=
  fun h => ListRel.of_map_left h

/-- A record construction reads the record that its present values build. -/
theorem reads_record {fields : List (String × Bool × Ty)} {present : List (String × TermSrc)}
    {env : Env} {path : List Nat} {vals vs : List Val} {built : Val}
    (hvalues : ReadsAll (present.map Prod.snd) env path vals vs)
    (build : Machine.Record.build (present.map Prod.fst) vs = some built) :
    Reads (record fields present) env path vals built := by
  obtain ⟨ts, trees, values⟩ := hvalues.trees
  have elaborated : present.mapM (fun entry => entry.2 env path) = .ok ts :=
    mapM_ok _ present ts (Pointwise.of_map trees)
  refine ⟨.record fields (present.map Prod.fst) (termsOfList ts), ?_, ?_⟩
  · show (present.mapM (fun entry => entry.2 env path) >>= fun xs =>
      Except.ok (Term.record fields (present.map Prod.fst) (termsOfList xs))) = _
    rw [elaborated]
    rfl
  · show (evalTerms vals (termsOfList ts)).bind
      (fun xs => Machine.Record.build (present.map Prod.fst) xs) = _
    rw [evalTerms_ok vals ts vs values]
    exact build

/-! ## Reading under a fold's two binders -/

theorem resolve_go_last (x : String) :
    ∀ (names : Names) (k : Nat) (acc : Option Nat),
      Names.resolve.go x (names ++ [x]) k acc = some (k + names.length)
  | [], k, acc => by
    show Names.resolve.go x [] (k + 1) (if x = x then some k else acc) = _
    rw [ite_eq_left rfl]
    rfl
  | y :: ys, k, acc => by
    show Names.resolve.go x (ys ++ [x]) (k + 1) (if y = x then some k else acc) = _
    rw [resolve_go_last x ys (k + 1), List.length_cons]
    congr 1
    omega

/-- The last name of a scope resolves to the last level. -/
theorem resolve_last (names : Names) (x : String) :
    Names.resolve (names ++ [x]) x = some names.length := by
  unfold Names.resolve
  rw [resolve_go_last x names 0 none, Nat.zero_add]

/-- Two lists that end alike after a last mark: where neither tail holds the mark, the tails are
equal and so are the lists before it. A step of `mint_inj`. -/
theorem split_last_mark {α : Type} {mark : α} {xs ys d e : List α} (hd : mark ∉ d) (he : mark ∉ e)
    (same : xs ++ [mark] ++ d = ys ++ [mark] ++ e) : xs = ys ∧ d = e := by
  rw [List.append_assoc, List.append_assoc] at same
  rcases List.append_eq_append_iff.mp same with ⟨mid, hy, rest⟩ | ⟨mid, hx, rest⟩
  · cases mid with
    | nil => exact ⟨by rw [hy, List.append_nil], (List.cons.inj rest).2⟩
    | cons m mid =>
      have after : d = mid ++ ([mark] ++ e) := (List.cons.inj rest).2
      exact absurd (after ▸ List.mem_append_right mid List.mem_cons_self) hd
  · cases mid with
    | nil => exact ⟨by rw [hx, List.append_nil], (List.cons.inj rest).2.symm⟩
    | cons m mid =>
      have after : e = mid ++ ([mark] ++ d) := (List.cons.inj rest).2
      exact absurd (after ▸ List.mem_append_right mid List.mem_cons_self) he

/-- **A minted name is read back**: two mints with one name have one stem, one level and one count
of closed scopes. The last two marks of the name stand between digits, and no digit is the mark, so
a stem may hold any character. So no binder that the surface mints takes the place of another one
around it: the inner one stands at a deeper level, or behind one more closed scope
(`Env.closed`).

Placement. Concept `translation-simulation`, requirement R10, authoring elaboration: a helper of the
step statements' use by a wrapper, as the section on minted names below. It establishes nothing of
what a term reads: that is `captured_minted` and `kept_minted`. Its consumers are the lemmas below
that tell two mints apart. -/
theorem mint_inj {env outer : Env} {stem other : String} (same : env.mint stem = outer.mint other) :
    stem = other ∧ env.names.length = outer.names.length ∧ env.closures = outer.closures := by
  have digits (n : Nat) : (37 : UInt8) ∉ (Nat.repr n).toByteArray.data.toList :=
    fun held => Data.NatDecimal.repr_bytes_ne (by decide) n 37 held rfl
  have text {a b : String} (h : a.toByteArray.data.toList = b.toByteArray.data.toList) : a = b :=
    String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp h))
  have bytes := congrArg (fun s : String => s.toByteArray.data.toList) same
  simp only [Env.mint, String.toByteArray_append, ByteArray.data_append, Array.toList_append]
    at bytes
  have mark : ("%" : String).toByteArray.data.toList = [37] := by decide
  rw [mark] at bytes
  obtain ⟨front, closures⟩ := split_last_mark (digits _) (digits _) bytes
  obtain ⟨stems, levels⟩ := split_last_mark (digits _) (digits _) front
  exact ⟨text (List.append_cancel_left stems), Data.NatDecimal.repr_inj (text levels),
    Data.NatDecimal.repr_inj (text closures)⟩

/-- Two stems give two names, at any two scopes. A reading of `mint_inj`; its consumers are the lemmas
below for a fold's two names and for a row's binder. -/
theorem mint_ne_of_stem {stem other : String} (apart : stem ≠ other) (env outer : Env) :
    env.mint stem ≠ outer.mint other :=
  fun same => apart (mint_inj same).1

/-- A mint at a deeper level has another name, whatever the two stems. A reading of `mint_inj`; its
consumers are `kept_push` and `kept_bound` (`src/Effect4/Laws/Step/Waiting.lean`). -/
theorem mint_ne_of_level {env outer : Env} (deeper : outer.names.length < env.names.length)
    (stem other : String) : env.mint stem ≠ outer.mint other :=
  fun same => Nat.ne_of_gt deeper (mint_inj same).2.1

/-- The two names that a fold mints at a scope are two names. -/
theorem mint_acc_ne_item (env : Env) : env.mint "acc" ≠ env.mint "item" :=
  mint_ne_of_stem (by decide) env env

/-- A name that resolves at a scope is the variable at its level. A step of every lemma that
reads a name: a fold's binder, an author's variable and a minted name. -/
theorem minted_tree {name : String} {env : Env} {i : Nat}
    (bound : env.names.resolve name = some i) (path : List Nat) :
    minted name env path = .ok (.var i) := by
  show (match env.names.resolve name with
    | some i => Except.ok (Term.var i)
    | none => Except.error (Located.mk path (Reason.unbound name))) = _
  rw [bound]

/-- Under a fold's two binders, the accumulator's name is the variable at the scope's depth.
The tree that both the value and the type of the accumulator are read from. -/
theorem minted_acc_tree (env : Env) (path : List Nat) :
    minted (env.mint "acc") (env.push [env.mint "acc", env.mint "item"]) path =
      .ok (.var env.names.length) := by
  have resolved : Names.resolve (env.names ++ [env.mint "acc", env.mint "item"])
      (env.mint "acc") = some env.names.length := by
    have split : env.names ++ [env.mint "acc", env.mint "item"] =
        (env.names ++ [env.mint "acc"]) ++ [env.mint "item"] := by
      rw [List.append_assoc]
      rfl
    rw [split, Names.resolve_append_ne (fun same => mint_acc_ne_item env same.symm),
      resolve_last]
  exact minted_tree resolved path

/-- Under a fold's two binders, the element's name is the variable one above the scope's
depth. -/
theorem minted_item_tree (env : Env) (path : List Nat) :
    minted (env.mint "item") (env.push [env.mint "acc", env.mint "item"]) path =
      .ok (.var (env.names.length + 1)) := by
  have resolved : Names.resolve (env.names ++ [env.mint "acc", env.mint "item"])
      (env.mint "item") = some (env.names.length + 1) := by
    have split : env.names ++ [env.mint "acc", env.mint "item"] =
        (env.names ++ [env.mint "acc"]) ++ [env.mint "item"] := by
      rw [List.append_assoc]
      rfl
    rw [split, resolve_last, List.length_append]
    rfl
  exact minted_tree resolved path

/-- Under a fold's two binders, the accumulator's name reads the accumulator. -/
theorem reads_minted_acc {env : Env} {vals : List Val} (depth : vals.length = env.names.length)
    (path : List Nat) (acc item : Val) :
    Reads (minted (env.mint "acc")) (env.push [env.mint "acc", env.mint "item"]) path
      (vals ++ [acc, item]) acc := by
  refine ⟨.var env.names.length, minted_acc_tree env path, ?_⟩
  show (vals ++ [acc, item])[env.names.length]? = some acc
  rw [← depth, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- Under a fold's two binders, the element's name reads the element. -/
theorem reads_minted_item {env : Env} {vals : List Val} (depth : vals.length = env.names.length)
    (path : List Nat) (acc item : Val) :
    Reads (minted (env.mint "item")) (env.push [env.mint "acc", env.mint "item"]) path
      (vals ++ [acc, item]) item := by
  refine ⟨.var (env.names.length + 1), minted_item_tree env path, ?_⟩
  show (vals ++ [acc, item])[env.names.length + 1]? = some item
  rw [← depth, List.getElem?_append_right (Nat.le_succ _)]
  have one : vals.length + 1 - vals.length = 1 := by omega
  rw [one]
  rfl

/-- A name that the surface mints is reserved: an author cannot write it. -/
theorem mint_reserved (env : Env) (stem : String) : Name.reserved (env.mint stem) = true := by
  have parts : env.mint stem = "_%" ++
      (stem ++ ("%" ++ (Nat.repr env.names.length ++ ("%" ++ Nat.repr env.closures)))) := by
    simp only [Env.mint, reservedPrefix, String.append_assoc]
  have bytes : (env.mint stem).toUTF8.data.toList = 95 :: 37 ::
      (stem ++ ("%" ++ (Nat.repr env.names.length ++
        ("%" ++ Nat.repr env.closures)))).toByteArray.data.toList := by
    show (env.mint stem).toByteArray.data.toList = _
    have prefixBytes : ("_%" : String).toByteArray.data.toList = [95, 37] := by decide
    rw [parts, String.toByteArray_append, ByteArray.data_append, Array.toList_append, prefixBytes]
    rfl
  unfold Name.reserved
  rw [bytes]
  rfl

/-- A variable that an author wrote, bound at a scope, is the variable at its level. -/
theorem var_tree {x : String} {env : Env} {i : Nat} (written : Name.reserved x = false)
    (bound : env.names.resolve x = some i) (path : List Nat) :
    var x env path = .ok (.var i) := by
  show (if Name.reserved x = true then _ else minted x env path) = _
  rw [written, ite_eq_right Bool.false_ne_true]
  exact minted_tree bound path

/-- **A variable that an author wrote is a caller's term under a step's folds**: it reads its
value at the scope, and the same value under the two binders that a fold mints. -/
theorem captured_var {x : String} {env : Env} {path : List Nat} {vals : List Val} {i : Nat}
    {v : Val} (written : Name.reserved x = false) (bound : env.names.resolve x = some i)
    (held : vals[i]? = some v) : Captured (var x) env path vals v := by
  have tree : var x env path = .ok (.var i) := var_tree written bound path
  refine ⟨⟨.var i, tree, held⟩, fun acc item => ⟨.var i, ?_, ?_⟩⟩
  · rw [var_push_minted_pair (mint_reserved env "acc") (mint_reserved env "item") written env
      path]
    exact tree
  · obtain ⟨inside, -⟩ := List.getElem?_eq_some_iff.mp held
    show (vals ++ [acc, item])[i]? = some v
    rw [List.getElem?_append_left inside]
    exact held

/-! ## A minted name under a fold's two binders

A wrapper binds a request's identity with `bindWith`, whose name is minted. `var` refuses a
minted name, so `captured_var` does not cover it. A minted name keeps its level under a fold's
two binders where it differs from both of the fold's names. Two mints differ where their stems
differ, or their levels, or the closed scopes around them (`mint_inj`). A name that an author
wrote is no minted name (`written_ne_mint`).

Placement. Concept `translation-simulation`, requirement R10: a helper of the step statements'
use by a wrapper, the open parts `queue-expansion-agrees` and `semaphore-expansion-agrees`.
Reach: one read under a fold's two binders. It establishes no wrapper typing, no cleanup, no
scheduling and no host law. Its consumer is a wrapper's law: the `Captured` premises of a
module's step statements (`src/Effect4/Laws/Library/Queue/Steps.lean`,
`src/Effect4/Laws/Library/Semaphore/Steps.lean`). -/

/-- Two binders of other names leave a name's level. -/
theorem resolve_under_pair {name first second : String} {names : Names} {i : Nat}
    (bound : Names.resolve names name = some i) (notFirst : first ≠ name)
    (notSecond : second ≠ name) : Names.resolve (names ++ [first, second]) name = some i := by
  have split : names ++ [first, second] = (names ++ [first]) ++ [second] := by
    rw [List.append_assoc]
    rfl
  rw [split, Names.resolve_append_ne notSecond, Names.resolve_append_ne notFirst]
  exact bound

/-- **A minted name is a caller's term under a step's folds**, where it differs from the two
names that a fold of the scope mints. It resolves to a level of the scope, and the values hold
`v` there. It reads `v` at the scope, and `v` under the fold's two binders. -/
theorem captured_minted {name : String} {env : Env} {path : List Nat} {vals : List Val}
    {i : Nat} {v : Val} (bound : env.names.resolve name = some i) (held : vals[i]? = some v)
    (notAcc : env.mint "acc" ≠ name) (notItem : env.mint "item" ≠ name) :
    Captured (minted name) env path vals v := by
  have pushed : (env.push [env.mint "acc", env.mint "item"]).names.resolve name = some i :=
    resolve_under_pair bound notAcc notItem
  refine ⟨⟨.var i, minted_tree bound path, held⟩,
    fun acc item => ⟨.var i, minted_tree pushed path, ?_⟩⟩
  obtain ⟨inside, -⟩ := List.getElem?_eq_some_iff.mp held
  show (vals ++ [acc, item])[i]? = some v
  rw [List.getElem?_append_left inside]
  exact held

/-- A fold's accumulator name is no name that `bindWith` mints, at any two scopes. -/
theorem mint_acc_ne_answer (env outer : Env) : env.mint "acc" ≠ outer.mint "answer" :=
  mint_ne_of_stem (by decide) env outer

/-- A fold's element name is no name that `bindWith` mints, at any two scopes. -/
theorem mint_item_ne_answer (env outer : Env) : env.mint "item" ≠ outer.mint "answer" :=
  mint_ne_of_stem (by decide) env outer

/-- A name that an author wrote is no minted name. A step of the resolution premise: a row's
binder that an author wrote leaves a minted name's level. -/
theorem written_ne_mint {x : String} (written : Name.reserved x = false) (env : Env)
    (stem : String) : x ≠ env.mint stem := by
  intro same
  rw [same, mint_reserved] at written
  exact Bool.noConfusion written

/-- **The names that one stem mints at two depths are two names** (`mint_inj`). A step of the
resolution premise: a second `bindWith` leaves the level of the name that a first one minted. -/
theorem mint_depth_inj {env outer : Env} {stem : String}
    (same : env.mint stem = outer.mint stem) : env.names.length = outer.names.length :=
  (mint_inj same).2.1

/-- **The name that `bindWith` mints is a caller's term under a step's folds**, at every scope
where it is bound: `outer` is the scope of the `bindWith`, and `env` the scope of the step. -/
theorem captured_answer {outer env : Env} {path : List Nat} {vals : List Val} {i : Nat}
    {v : Val} (bound : env.names.resolve (outer.mint "answer") = some i)
    (held : vals[i]? = some v) :
    Captured (minted (outer.mint "answer")) env path vals v :=
  captured_minted bound held (mint_acc_ne_answer env outer) (mint_item_ne_answer env outer)

/-- **A fold with minted binders reads its fold.** The list and the initial value read at the
scope. The body, under the two binders, has one tree, and the fold of its values over the
list's elements answers. -/
theorem reads_foldWith {list init : TermSrc} {body : TermSrc → TermSrc → TermSrc} {env : Env}
    {path : List Nat} {vals items : List Val} {start v : Val} {bodyTree : Term}
    (hlist : Reads list env path vals (Val.list items)) (hinit : Reads init env path vals start)
    (tree : body (minted (env.mint "acc")) (minted (env.mint "item"))
      (env.push [env.mint "acc", env.mint "item"]) path = .ok bodyTree)
    (folded : items.foldlM (fun acc item => evalTerm (vals ++ [acc, item]) bodyTree) start =
      some v) :
    Reads (foldWith list init body) env path vals v := by
  obtain ⟨l, listTree, listValue⟩ := hlist
  obtain ⟨i, initTree, initValue⟩ := hinit
  refine ⟨.fold none l i bodyTree, ?_, ?_⟩
  · show (list env path >>= fun x => init env path >>= fun y =>
      body (minted (env.mint "acc")) (minted (env.mint "item"))
        (env.push [env.mint "acc", env.mint "item"]) path >>= fun z =>
          Except.ok (Term.fold none x y z)) = _
    rw [listTree, initTree, tree]
    rfl
  · rw [evalTerm_fold, listValue, Option.bind_some]
    show (some items).bind (fun xs => (evalTerm vals i).bind fun s =>
      xs.foldlM (fun acc item => evalTerm (vals ++ [acc, item]) bodyTree) s) = _
    rw [Option.bind_some, initValue, Option.bind_some]
    exact folded

/-- A fold over the encoding of a model list, with a model of its accumulator: where the body
reads the model's step on every accumulator and element, the fold reads the model's fold. The
witness gives the body's tree where the list is empty. -/
theorem reads_foldWith_model {α β : Type} {list init : TermSrc}
    {body : TermSrc → TermSrc → TermSrc} {env : Env} {path : List Nat} {vals : List Val}
    (item : α → Val) (acc : β → Val) (f : β → α → β) (xs : List α) (b0 : β) (witness : α)
    (hlist : Reads list env path vals (Val.list (xs.map item)))
    (hinit : Reads init env path vals (acc b0))
    (hbody : ∀ (b : β) (x : α),
      Reads (body (minted (env.mint "acc")) (minted (env.mint "item")))
        (env.push [env.mint "acc", env.mint "item"]) path (vals ++ [acc b, item x])
        (acc (f b x))) :
    Reads (foldWith list init body) env path vals (acc (xs.foldl f b0)) := by
  obtain ⟨bodyTree, tree, -⟩ := hbody b0 witness
  refine reads_foldWith hlist hinit tree ?_
  clear hlist hinit
  induction xs generalizing b0 with
  | nil => rfl
  | cons x xs ih =>
    show (evalTerm (vals ++ [acc b0, item x]) bodyTree).bind
      (fun next => (xs.map item).foldlM
        (fun a i => evalTerm (vals ++ [a, i]) bodyTree) next) = _
    rw [(hbody b0 x).eval tree, Option.bind_some]
    exact ih (f b0 x)

/-! ## The atoms of a step, on the values a step reads -/

theorem atom_nil : nativeAtom "nil" [] = some (Val.list []) := rfl
theorem atom_none : nativeAtom "none" [] = some Store.Val.none := rfl
theorem atom_some (a : Val) : nativeAtom "some" [a] = some (Store.Val.some a) := rfl
theorem atom_length (xs : List Val) :
    nativeAtom "length" [Val.list xs] = some (Val.nat xs.length) := rfl
theorem atom_isZero (n : Nat) :
    nativeAtom "isZero" [Val.nat n] = some (Val.bool (decide (n = 0))) := rfl
theorem atom_not (b : Bool) : nativeAtom "not" [Val.bool b] = some (Val.bool (!b)) := rfl
theorem atom_and (a b : Bool) :
    nativeAtom "and" [Val.bool a, Val.bool b] = some (Val.bool (a && b)) := rfl
theorem atom_or (a b : Bool) :
    nativeAtom "or" [Val.bool a, Val.bool b] = some (Val.bool (a || b)) := rfl
theorem atom_ite (c : Bool) (a b : Val) :
    nativeAtom "ite" [Val.bool c, a, b] = some (if c then a else b) := rfl
theorem atom_take (xs : List Val) (n : Nat) :
    nativeAtom "take" [Val.list xs, Val.nat n] = some (Val.list (xs.take n)) := rfl
theorem atom_drop (xs : List Val) (n : Nat) :
    nativeAtom "drop" [Val.list xs, Val.nat n] = some (Val.list (xs.drop n)) := rfl
theorem atom_append (xs ys : List Val) :
    nativeAtom "append" [Val.list xs, Val.list ys] = some (Val.list (xs ++ ys)) := rfl
theorem atom_cons (x : Val) (xs : List Val) :
    nativeAtom "cons" [x, Val.list xs] = some (Val.list (x :: xs)) := rfl
theorem atom_lt (a b : Nat) :
    nativeAtom "lt" [Val.nat a, Val.nat b] = some (Val.bool (decide (a < b))) := rfl
theorem atom_sub (a b : Nat) :
    nativeAtom "sub" [Val.nat a, Val.nat b] = some (Val.nat (a - b)) := rfl
theorem atom_add (a b : Nat) :
    nativeAtom "add" [Val.nat a, Val.nat b] = some (Val.nat (a + b)) := rfl
theorem atom_get (xs : List Val) (i : Nat) :
    nativeAtom "get" [Val.list xs, Val.nat i] =
      some (match xs[i]? with
        | some v => Store.Val.some v
        | none => Store.Val.none) := rfl
theorem atom_pair (a b : Val) : nativeAtom "pair" [a, b] = some (Val.list [a, b]) := rfl
theorem atom_sameHandle (k k' : DeferredKey) :
    nativeAtom "sameHandle" [Val.promise k, Val.promise k'] =
      some (Val.bool (decide (k = k'))) :=
  Effect4.Program.Typed.sameHandle_promises k k'

/-! ## The words of a step term -/

section Words

variable {env : Env} {path : List Nat} {vals : List Val}

theorem reads_nilT : Reads nilT env path vals (Val.list []) := reads_app .nil atom_nil

theorem reads_noneT : Reads noneT env path vals Store.Val.none := reads_app .nil atom_none

theorem reads_some {a : TermSrc} {v : Val} (ha : Reads a env path vals v) :
    Reads (app "some" [a]) env path vals (Store.Val.some v) :=
  reads_app (.cons ha .nil) (atom_some v)

theorem reads_len {xs : TermSrc} {items : List Val} (hxs : Reads xs env path vals (Val.list items)) :
    Reads (len xs) env path vals (Val.nat items.length) :=
  reads_app (.cons hxs .nil) (atom_length items)

theorem reads_notT {b : TermSrc} {value : Bool} (hb : Reads b env path vals (Val.bool value)) :
    Reads (notT b) env path vals (Val.bool (!value)) :=
  reads_app (.cons hb .nil) (atom_not value)

theorem reads_andT {a b : TermSrc} {x y : Bool} (ha : Reads a env path vals (Val.bool x))
    (hb : Reads b env path vals (Val.bool y)) :
    Reads (andT a b) env path vals (Val.bool (x && y)) :=
  reads_app (.cons ha (.cons hb .nil)) (atom_and x y)

theorem reads_orT {a b : TermSrc} {x y : Bool} (ha : Reads a env path vals (Val.bool x))
    (hb : Reads b env path vals (Val.bool y)) :
    Reads (orT a b) env path vals (Val.bool (x || y)) :=
  reads_app (.cons ha (.cons hb .nil)) (atom_or x y)

theorem reads_ifT {c t f : TermSrc} {test : Bool} {x y : Val}
    (hc : Reads c env path vals (Val.bool test)) (ht : Reads t env path vals x)
    (hf : Reads f env path vals y) :
    Reads (ifT c t f) env path vals (if test then x else y) :=
  reads_app (.cons hc (.cons ht (.cons hf .nil))) (atom_ite test x y)

theorem reads_same {a b : TermSrc} {k k' : DeferredKey}
    (ha : Reads a env path vals (Val.promise k)) (hb : Reads b env path vals (Val.promise k')) :
    Reads (same a b) env path vals (Val.bool (decide (k = k'))) :=
  reads_app (.cons ha (.cons hb .nil)) (atom_sameHandle k k')

theorem reads_take {xs n : TermSrc} {items : List Val} {count : Nat}
    (hxs : Reads xs env path vals (Val.list items)) (hn : Reads n env path vals (Val.nat count)) :
    Reads (app "take" [xs, n]) env path vals (Val.list (items.take count)) :=
  reads_app (.cons hxs (.cons hn .nil)) (atom_take items count)

theorem reads_drop {xs n : TermSrc} {items : List Val} {count : Nat}
    (hxs : Reads xs env path vals (Val.list items)) (hn : Reads n env path vals (Val.nat count)) :
    Reads (app "drop" [xs, n]) env path vals (Val.list (items.drop count)) :=
  reads_app (.cons hxs (.cons hn .nil)) (atom_drop items count)

theorem reads_noneOf {xs : TermSrc} {items : List Val}
    (hxs : Reads xs env path vals (Val.list items)) :
    Reads (noneOf xs) env path vals (Val.list []) :=
  reads_take hxs (reads_nat 0 env path vals)

theorem reads_append {xs ys : TermSrc} {front back : List Val}
    (hxs : Reads xs env path vals (Val.list front)) (hys : Reads ys env path vals (Val.list back)) :
    Reads (app "append" [xs, ys]) env path vals (Val.list (front ++ back)) :=
  reads_app (.cons hxs (.cons hys .nil)) (atom_append front back)

theorem reads_snoc {xs x : TermSrc} {items : List Val} {v : Val}
    (hxs : Reads xs env path vals (Val.list items)) (hx : Reads x env path vals v) :
    Reads (snoc xs x) env path vals (Val.list (items ++ [v])) :=
  reads_append hxs (reads_app (.cons hx (.cons reads_nilT .nil)) (atom_cons v []))

theorem reads_lt {a b : TermSrc} {x y : Nat} (ha : Reads a env path vals (Val.nat x))
    (hb : Reads b env path vals (Val.nat y)) :
    Reads (app "lt" [a, b]) env path vals (Val.bool (decide (x < y))) :=
  reads_app (.cons ha (.cons hb .nil)) (atom_lt x y)

/-- `eq` on two numbers reads whether they are one number. -/
theorem reads_eq {a b : TermSrc} {x y : Nat} (ha : Reads a env path vals (Val.nat x))
    (hb : Reads b env path vals (Val.nat y)) :
    Reads (app "eq" [a, b]) env path vals (Val.bool (decide (x = y))) :=
  reads_app (.cons ha (.cons hb .nil)) rfl

theorem reads_sub {a b : TermSrc} {x y : Nat} (ha : Reads a env path vals (Val.nat x))
    (hb : Reads b env path vals (Val.nat y)) :
    Reads (app "sub" [a, b]) env path vals (Val.nat (x - y)) :=
  reads_app (.cons ha (.cons hb .nil)) (atom_sub x y)

theorem reads_head {xs : TermSrc} {items : List Val}
    (hxs : Reads xs env path vals (Val.list items)) :
    Reads (app "get" [xs, nat 0]) env path vals
      (match items[0]? with
        | some v => Store.Val.some v
        | none => Store.Val.none) :=
  reads_app (.cons hxs (.cons (reads_nat 0 env path vals) .nil)) (atom_get items 0)

theorem reads_pair {a b : TermSrc} {x y : Val} (ha : Reads a env path vals x)
    (hb : Reads b env path vals y) : Reads (app "pair" [a, b]) env path vals (Val.tuple [x, y]) :=
  reads_app (.cons ha (.cons hb .nil)) (atom_pair x y)

theorem reads_add {a b : TermSrc} {x y : Nat} (ha : Reads a env path vals (Val.nat x))
    (hb : Reads b env path vals (Val.nat y)) :
    Reads (app "add" [a, b]) env path vals (Val.nat (x + y)) :=
  reads_app (.cons ha (.cons hb .nil)) (atom_add x y)

theorem reads_isZero {n : TermSrc} {x : Nat} (hn : Reads n env path vals (Val.nat x)) :
    Reads (app "isZero" [n]) env path vals (Val.bool (decide (x = 0))) :=
  reads_app (.cons hn .nil) (atom_isZero x)

theorem reads_unit : Reads unit env path vals Val.unit := reads_lit .unit env path vals rfl

end Words

/-! ## The removal by identity, on the encoding of any list of entries -/

section Removal

variable {env : Env} {path : List Nat} {vals : List Val}

/-- **The removal pass reads the filter by identity.** The entries are the encoding of a list,
and each entry's `id` field reads the table's handle of the entry's identity. On an injective
table the pass `removeById` reads the encoding of the entries of another identity. The
statement names no type of a module: the Queue's two removals and Semaphore's are its
instances (`reads_removeTaker`, `reads_removeOffer`, `reads_removeWaiter`). -/
theorem reads_removeById {α : Type} {entries id : TermSrc} (tb : Table)
    (injective : tb.Injective) (encode : α → Val) (identity : α → Nat)
    (hasId : ∀ x, Machine.Record.read false (encode x) "id" =
      some (Val.promise (tb.handle (identity x))))
    (witness : α) (xs : List α) (i : Nat) (depth : vals.length = env.names.length)
    (hentries : Reads entries env path vals (Val.list (xs.map encode)))
    (hid : Captured id env path vals (Val.promise (tb.handle i))) :
    Reads (removeById entries id) env path vals
      (Val.list ((xs.filter (fun x => identity x != i)).map encode)) := by
  have folded : Reads (removeById entries id) env path vals
      (Val.list ((xs.foldl (fun kept x => if identity x = i then kept else kept ++ [x]) []).map
        encode)) :=
    reads_foldWith_model encode (fun kept : List α => Val.list (kept.map encode))
      (fun kept x => if identity x = i then kept else kept ++ [x]) xs [] witness hentries
      (reads_noneOf hentries) fun kept x => by
        refine (reads_ifT
          ((reads_same (reads_field (reads_minted_item depth path _ (encode x)) (hasId x))
            (hid.underFold _ (encode x))).to (by rw [injective.decides]))
          (reads_minted_acc depth path _ (encode x))
          (reads_snoc (reads_minted_acc depth path _ (encode x))
            (reads_minted_item depth path _ (encode x)))).to ?_
        by_cases same : identity x = i
        · rw [decide_eq_true same, ite_eq_left rfl, ite_eq_left same]
        · rw [decide_eq_false same, ite_eq_right Bool.false_ne_true, ite_eq_right same, List.map_append]
          rfl
  exact folded.to (by rw [foldl_keep, List.nil_append]; rfl)

end Removal

/-! ## Lists that a term writes out, and a fold inside a fold's body

The words `single` and `front` of `src/Effect4/Library/Words.lean`, and the depth premise of a
fold that stands in another fold's body. Their first consumer is Pool
(`src/Effect4/Laws/Library/Pool/`): a returned item at the front of the idle items, and the
front idle stamp that the lease's folds read in their bodies. -/

section Lists

variable {env : Env} {path : List Nat} {vals : List Val}

theorem reads_single {x : TermSrc} {v : Val} (hx : Reads x env path vals v) :
    Reads (single x) env path vals (Val.list [v]) :=
  reads_app (.cons hx (.cons reads_nilT .nil)) (atom_cons v [])

theorem reads_front {x xs : TermSrc} {v : Val} {items : List Val} (hx : Reads x env path vals v)
    (hxs : Reads xs env path vals (Val.list items)) :
    Reads (front x xs) env path vals (Val.list (v :: items)) :=
  reads_append (reads_single hx) hxs

end Lists

/-- Under two more binders a scope's values are as many as its names: the depth premise of a
fold that stands in another fold's body. It serves the values and the types alike. -/
theorem depth_under {α : Type} {env : Env} {xs : List α} (depth : xs.length = env.names.length)
    (first second : String) (a b : α) :
    (xs ++ [a, b]).length = (env.push [first, second]).names.length := by
  show (xs ++ [a, b]).length = (env.names ++ [first, second]).length
  rw [List.length_append, List.length_append, depth]
  rfl

/-! ## A field of a caller's term under a fold, and a list that a term writes out

A step may read a field of a caller's record in a fold's body: Pool's return step reads the
leased item's two stamps so (`src/Effect4/Laws/Library/Pool/Ops.lean`). The word `listOf` writes
a list out from terms: Pool's initial value writes its items and its idle stamps so. -/

/-- A field's read of a caller's term is a caller's term: the read stands under the binders
with its target. The reading twin of `capturedTy_field`
(`src/Effect4/Laws/Step/Checking.lean`). -/
theorem captured_field {target : TermSrc} {name : String} {env : Env} {path : List Nat}
    {vals : List Val} {whole v : Val} (htarget : Captured target env path vals whole)
    (declared : Machine.Record.read false whole name = some v) :
    Captured (field target name) env path vals v :=
  ⟨reads_field htarget.atScope declared,
    fun acc item => reads_field (htarget.underFold acc item) declared⟩

/-- The list of the given terms reads the list of what each term reads (the word `listOf`). -/
theorem reads_listOf {env : Env} {path : List Nat} {vals : List Val} :
    ∀ {xs : List TermSrc} {vs : List Val},
      ReadsAll xs env path vals vs → Reads (listOf xs) env path vals (Val.list vs)
  | [], _, h => by
    cases h
    exact reads_nilT
  | [x], _, h => by
    cases h with
    | cons hx rest =>
      cases rest
      exact reads_single hx
  | x :: y :: more, _, h => by
    cases h with
    | cons hx rest => exact reads_front hx (reads_listOf (xs := y :: more) rest)

end Effect4.Modules
