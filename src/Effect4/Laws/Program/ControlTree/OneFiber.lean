import Effect4.Laws.Program.ControlTree

/-!
# The reading of a control tree at one fiber

`flat` reads a control tree at one fiber: store operations and host rows stay calls, and a guard, a
finalizer, a context region and a loop run. A call of a definition goes to a handler. The budget
bounds the loops. An operation that needs a scope, a mask or the scheduler is a cut, `none`, and
never an exit. `flatBlock` gives the handler of a definition block, and `flatProgram` reads it off
the block's own tree.

The block meaning is this reading (`denoteBlockB`, `src/Effect4/Laws/Program/BlockMeaning.lean`).
One more operation in the reading is one arm of `flat`, and one arm of `flat_approx`.

Placement (`AGENTS.md`, five points), shared by the declarations below:

1. Concept `translation-simulation`: the one meaning, read by one fiber.
2. Questions: the claims `block-handler-monotone` (R10), whose step is `flat_approx`, and
   `rows-block-host` (R6), whose meaning is this reading.
3. Reach: every tree, budget, parameter list, handler and context.
4. Does not establish: a meaning for a cut, or anything of a machine.
5. Unlocks: the agreement of `src/Effect4/Laws/Program/Agreement/Blocks.lean`.
-/

set_option autoImplicit false

namespace Effect4.Program.Denote

open Effect4 Effect4.Machine Effect4.Program

/-- The context update follows `updateThenK`, including its identity case. -/
def provided (u : Env.ContextUpdate) (ctx : Ctx) : Ctx :=
  if updateKeepsIdentity u ctx.services then ctx else Ctx.withServices (u.apply ctx.services)

/-- A passed program reads the context at its invocation and its request. -/
abbrev ParamTreeB (table : RowTable) : Type :=
  Ctx → Val → Effects.Program (RowsSig table) (Option ExitV)

end Effect4.Program.Denote

namespace Effect4.Program.Control

open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Denote Effect4.Program.Sched

variable {table : RowTable}

/-- A budgeted call tree over the stores and the host rows. -/
abbrev CallTree (table : RowTable) := Effects.Program (RowsSig table) (Option ExitV)

/-- The exit of a service read. -/
def serviceExit (ctx : Ctx) (key : ServiceKey) : ExitV :=
  match ctx.services.getV key with
  | some v => .success v
  | none => .failure (Cause.die (Defect.missingService key))

/-- **The turns of a loop** at a budget: the test, the body, the step, and the rest of the turns. -/
def turns (header : LoopHeader) (body : Val → CallTree table) : Nat → Val → CallTree table
  | 0, _ => pure none
  | j + 1, c => match evalTerm (header.env ++ [c]) header.test with
    | some (Val.bool true) => thenOpt (body c) fun
      | .failure cause => pure (some (.failure cause))
      | .success a => match evalTerm (header.env ++ [c, a]) header.step with
        | some next => turns header body j next
        | none => pure (some badShapeExit)
    | some (Val.bool false) => match evalTerm (header.env ++ [c]) header.result with
      | some v => pure (some (.success v))
      | none => pure (some badShapeExit)
    | _ => pure (some badShapeExit)

/-- **The reading of a tree at one fiber**: store operations and host rows stay calls, and control
is run. `none` is a cut, and never an exit: a loop with no budget left, or an operation that needs
a scope, a mask or the scheduler. A definition block runs its main program, and its calls go to the
handler: the machine takes the definitions of the root alone. -/
def flat (k : Nat) (params : List (ParamTreeB table))
    (call : Nat → Val → List (ParamTreeB table) → Ctx → CallTree table) :
    ControlTree table → Ctx → CallTree table
  | .done ex, _ => pure (some ex)
  | .call o g, ctx => .vis o fun a => flat k params call (g a) ctx
  | .ctl c b g, ctx =>
    thenOpt (match c, b with
      | .guard _, b => flat k params call (b ()) ctx
      | .ensuring, b => thenOpt (flat k params call (b none) ctx) fun ex =>
          thenOpt (flat k params call (b (some ex)) ctx) fun fex =>
            pure (some (Exit.restoreAfterFinalizer ex (finVoid fex)))
      | .provide u, b => flat k params call (b ()) (provided u ctx)
      | .context, _ => pure (some (.success (Val.context ctx)))
      | .service key, _ => pure (some (serviceExit ctx key))
      | .loop h c, b => turns h (fun c => flat k params call (b c) ctx) k c
      | .call j v n, b => call j v ((List.range n).map fun i ctx' w =>
          flat k params call (b (i, w)) ctx') ctx
      | .param i v, _ => match params[i]? with
        | some f => f ctx v
        | none => pure (some badShapeExit)
      | .block _ _ _, b => flat k params call (b none) ctx
      | _, _ => pure none) fun ex => flat k params call (g ex) ctx

/-- What a call of a definition runs: the definition's tree at its request, one unit lower. -/
def calls (bodies : Nat → Val → ControlTree table) :
    Nat → Nat → Val → List (ParamTreeB table) → Ctx → CallTree table
  | 0, _, _, _, _ => pure none
  | k + 1, j, v, args, ctx => flat k args (calls bodies k) (bodies j v) ctx

/-- **The reading of a definition block at one fiber.** -/
def flatBlock (bodies : Nat → Val → ControlTree table) (k : Nat)
    (params : List (ParamTreeB table)) : ControlTree table → Ctx → CallTree table :=
  flat k params (calls bodies k)

/-- The definitions that stand at the head of a tree. A tree with no block there has none. -/
def headDefinitions : ControlTree table → Nat → Val → ControlTree table
  | .ctl (.block _ _ _) body _ => fun i v => body (some (i, [v]))
  | _ => fun _ _ => .done badShapeExit

/-- **The reading of a whole program at one fiber**: the head of the tree gives the definitions, and
the whole tree is read with them. So what follows a block at the head is read too
(`tail_after_block`, `Test/Program/ControlTreeContract.lean`). -/
def flatProgram (k : Nat) (tree : ControlTree table) : Ctx → CallTree table :=
  flatBlock (headDefinitions tree) k [] tree

/-! ## Sequencing -/

/-- Associativity of sequencing over cuts. Consumer: `flat_bind`. -/
theorem thenOpt_assoc (p : CallTree table) (f g : ExitV → CallTree table) :
    thenOpt (thenOpt p f) g = thenOpt p fun ex => thenOpt (f ex) g := by
  unfold thenOpt
  rw [bind_assoc]
  congr 1; funext o; cases o <;> rfl

variable (k : Nat) (params : List (ParamTreeB table))
  (call : Nat → Val → List (ParamTreeB table) → Ctx → CallTree table)

/-- The reading of a sequence is the sequence of the readings. Consumer: `denoteBlockB_bind`. -/
theorem flat_bind (t : ControlTree table) (f : ExitV → ControlTree table) (ctx : Ctx) :
    flat k params call (t.bind f) ctx =
      thenOpt (flat k params call t ctx) fun ex => flat k params call (f ex) ctx := by
  induction t generalizing ctx with
  | done ex => rfl
  | call o g ih => exact congrArg (Effects.Program.vis o) (funext fun a => ih a ctx)
  | ctl c b g _ ih =>
    cases c <;> exact (congrArg (thenOpt _) (funext fun ex => ih ex ctx)).trans
      (thenOpt_assoc _ _ _).symm

/-- A guard reads as its body, then what follows. Consumer: the handler equations. -/
theorem flat_guarded (kind : GuardKind) (b : ControlTree table) (f : ExitV → ControlTree table)
    (ctx : Ctx) : flat k params call (guarded kind b f) ctx =
      thenOpt (flat k params call b ctx) fun ex => flat k params call (f ex) ctx := by
  cases b <;> rfl

/-- A term's value, read. Consumer: the equations of `denoteBlockB`. -/
theorem flat_withValue (o : Option Val) (f : Val → ControlTree table) (ctx : Ctx) :
    flat k params call (withValue o f) ctx =
      match o with
      | some v => flat k params call (f v) ctx
      | none => pure (some badShapeExit) := by
  cases o <;> rfl

/-- The trees of a program list are the trees of its programs. Consumers: the equation of an
invocation, and `flatProgram_treeOf`. -/
theorem treesOf_eq_map : ∀ es : Effs NativeOp, treesOf table es = es.toList.map (treeOf table)
  | .nil => rfl
  | .cons e es => congrArg (treeOf table e :: ·) (treesOf_eq_map es)

/-- The programs that a call passes, read one by one. Consumer: `denoteBlockB_invoke_succ`. -/
theorem flat_arguments (trees : List (TreeAt table)) (env : List Val) :
    ((List.range trees.length).map fun i ctx w =>
        flat k params call (nthTree trees i (env ++ [w])) ctx) =
      trees.map fun tree ctx w => flat k params call (tree (env ++ [w])) ctx := by
  refine List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range]) ?_
  intro i h _
  rw [List.length_map, List.length_range] at h
  rw [List.getElem_map, List.getElem_map, List.getElem_range]
  unfold nthTree
  rw [List.getElem?_eq_getElem h]

/-! ## A larger budget extends a reading -/

/-- Two parameter lists of one length, each program below its partner at every context and
request. -/
def ParamsBelow (ps qs : List (ParamTreeB table)) : Prop :=
  ps.length = qs.length ∧ ∀ (j : Nat) (f g : ParamTreeB table), ps[j]? = some f → qs[j]? = some g →
    ∀ ctx w, Effects.Program.Approx (f ctx w) (g ctx w)

theorem turns_approx (header : LoopHeader) {body body' : Val → CallTree table}
    (h : ∀ c, Effects.Program.Approx (body c) (body' c)) : ∀ {j j' : Nat}, j ≤ j' → ∀ c,
      Effects.Program.Approx (turns header body j c) (turns header body' j' c)
  | 0, _, _, _ => .cut _
  | _ + 1, 0, le, _ => absurd le (Nat.not_succ_le_zero _)
  | j + 1, j' + 1, le, c => by
    unfold turns
    split
    · refine approx_thenOpt (h c) fun ex => ?_
      cases ex with
      | failure cause => exact .refl _
      | success a =>
        dsimp only
        split
        · exact turns_approx header h (Nat.le_of_succ_le_succ le) _
        · exact .refl _
    · exact .refl _
    · exact .refl _

/-- Step of `block-handler-monotone`, R10. Consumer: `denoteBlockB_approx`.
A reading at a budget is below the reading at a larger one, with larger programs passed and a
larger handler. An operation that is a cut is below everything. -/
@[semantics "translation-simulation" (requirement := R10)]
theorem flat_approx {k k' : Nat} (hk : k ≤ k') {ps qs : List (ParamTreeB table)}
    (hp : ParamsBelow ps qs)
    {call call' : Nat → Val → List (ParamTreeB table) → Ctx → CallTree table}
    (hc : ∀ j v as bs, ParamsBelow as bs → ∀ ctx,
      Effects.Program.Approx (call j v as ctx) (call' j v bs ctx)) (tree : ControlTree table) :
    ∀ ctx, Effects.Program.Approx (flat k ps call tree ctx) (flat k' qs call' tree ctx) := by
  induction tree with
  | done ex => exact fun _ => .refl _
  | call o g ih => exact fun ctx => .vis o fun a => ih a ctx
  | ctl c b g hb hg =>
    intro ctx
    have rest := fun ex => hg ex ctx
    cases c with
    | guard _ => exact approx_thenOpt (hb () ctx) rest
    | ensuring =>
      refine approx_thenOpt (approx_thenOpt (hb none ctx) fun ex => ?_) rest
      exact approx_thenOpt (hb (some ex) ctx) fun _ => .refl _
    | provide u => exact approx_thenOpt (hb () _) rest
    | block _ _ _ => exact approx_thenOpt (hb none ctx) rest
    | loop header c =>
      exact approx_thenOpt (turns_approx header (fun c => hb c ctx) hk c) rest
    | call j v n =>
      refine approx_thenOpt (hc j v _ _ ⟨by rw [List.length_map, List.length_map], ?_⟩ ctx) rest
      intro i f f' hf hf' ctx w
      rw [List.getElem?_map] at hf hf'
      obtain ⟨_, found, rfl⟩ := Option.map_eq_some_iff.mp hf
      obtain ⟨_, found', rfl⟩ := Option.map_eq_some_iff.mp hf'
      cases found.symm.trans found'
      exact hb _ ctx
    | param i v =>
      refine approx_thenOpt ?_ rest
      have same : ps[i]? = none ↔ qs[i]? = none := by
        rw [List.getElem?_eq_none_iff, List.getElem?_eq_none_iff, hp.1]
      cases hf : ps[i]? with
      | none => rw [same.mp hf]; exact .refl _
      | some f =>
        cases hg : qs[i]? with
        | none => rw [same.mpr hg] at hf; cases hf
        | some g => exact hp.2 i f g hf hg ctx v
    | _ => exact approx_thenOpt (.refl _) rest

end Effect4.Program.Control
