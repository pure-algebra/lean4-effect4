import Effect4.Laws.Program.ControlTree

/-!
# The reading of a control tree at one fiber

`flat` reads a control tree at one fiber: store operations and host rows stay calls, and a guard,
a finalizer, a mask, a context region and a loop run. A call of a definition goes to a handler. The
budget bounds the loops. An operation that needs a scope or the scheduler is a cut, `none`, and
never an exit. `flatBlock` gives the handler of a definition block, and `flatProgram` reads it off
the block's own tree.

The block meaning is this reading (`denoteBlockB`, `src/Effect4/Laws/Program/BlockMeaning.lean`).
One more operation in the reading is one arm of `flat`, one arm of `flat_approx` and one arm of
`flat_steady`.

Placement (`AGENTS.md`, five points), shared by the declarations below:

1. Concept `translation-simulation`: the one meaning, read by one fiber.
2. Questions: the claims `block-handler-monotone` (R10), whose step is `flat_approx`, and
   `rows-block-host` (R6), whose meaning is this reading.
3. Reach: every tree, budget, parameter list, handler, context and mask flag.
4. Does not establish: a meaning for a cut, or anything of a machine.
5. Unlocks: the agreement of `src/Effect4/Laws/Program/Agreement/Blocks.lean`.
-/

set_option autoImplicit false

namespace Effect4.Program.Denote

open Effect4 Effect4.Machine Effect4.Program

/-- The context update follows `updateThenK`, including its identity case. -/
def provided (u : Env.ContextUpdate) (ctx : Ctx) : Ctx :=
  if updateKeepsIdentity u ctx.services then ctx else Ctx.withServices (u.apply ctx.services)

/-- **What a program on one fiber can read of where it runs**: its context and its mask flag. The
flag is part of it, since `getInterruptible` answers it. -/
structure Ambient where
  ctx : Ctx
  interruptible : Bool

/-- Where the main fiber starts: no service, and not masked. -/
def Ambient.root : Ambient := ⟨emptyCtx, true⟩

/-- Inside a mask with this flag. -/
def Ambient.withMask (here : Ambient) (flag : Bool) : Ambient := { here with interruptible := flag }

/-- Inside a context region with this update. -/
def Ambient.provide (here : Ambient) (u : Env.ContextUpdate) : Ambient :=
  { here with ctx := provided u here.ctx }

/-- A passed program reads where it is invoked, and its request. -/
abbrev ParamTreeB (table : RowTable) : Type :=
  Ambient → Val → Effects.Program (RowsSig table) (Option ExitV)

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

/-- What one fiber answers to a fiber action by itself: its mask flag. Any other action is a cut. -/
def actExit (here : Ambient) : FiberAct → Option ExitV
  | .getMask => some (.success (Val.savedMask here.interruptible))
  | _ => none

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
a scope or the scheduler. A finalizer runs masked. A definition block runs its main program, and its
calls go to the handler: the machine takes the definitions of the root alone. -/
def flat (k : Nat) (params : List (ParamTreeB table))
    (call : Nat → Val → List (ParamTreeB table) → Ambient → CallTree table) :
    ControlTree table → Ambient → CallTree table
  | .done ex, _ => pure (some ex)
  | .call o g, here => .vis o fun a => flat k params call (g a) here
  | .ctl c b g, here =>
    thenOpt (match c, b with
      | .guard _, b => flat k params call (b ()) here
      | .ensuring, b => thenOpt (flat k params call (b none) here) fun ex =>
          thenOpt (flat k params call (b (some ex)) (here.withMask false)) fun fex =>
            pure (some (Exit.restoreAfterFinalizer ex (finVoid fex)))
      | .mask flag, b => flat k params call (b ()) (here.withMask flag)
      | .act action, _ => pure (actExit here action)
      | .provide u, b => flat k params call (b ()) (here.provide u)
      | .context, _ => pure (some (.success (Val.context here.ctx)))
      | .service key, _ => pure (some (serviceExit here.ctx key))
      | .loop h c, b => turns h (fun c => flat k params call (b c) here) k c
      | .call j v n, b => call j v ((List.range n).map fun i here' w =>
          flat k params call (b (i, w)) here') here
      | .param i v, _ => match params[i]? with
        | some f => f here v
        | none => pure (some badShapeExit)
      | .block _ _ _, b => flat k params call (b none) here
      | _, _ => pure none) fun ex => flat k params call (g ex) here

/-- What a call of a definition runs: the definition's tree at its request, one unit lower. -/
def calls (bodies : Nat → Val → ControlTree table) :
    Nat → Nat → Val → List (ParamTreeB table) → Ambient → CallTree table
  | 0, _, _, _, _ => pure none
  | k + 1, j, v, args, here => flat k args (calls bodies k) (bodies j v) here

/-- **The reading of a definition block at one fiber.** -/
def flatBlock (bodies : Nat → Val → ControlTree table) (k : Nat)
    (params : List (ParamTreeB table)) : ControlTree table → Ambient → CallTree table :=
  flat k params (calls bodies k)

/-- The definitions that stand at the head of a tree. A tree with no block there has none. -/
def headDefinitions : ControlTree table → Nat → Val → ControlTree table
  | .ctl (.block _ _ _) body _ => fun i v => body (some (i, [v]))
  | _ => fun _ _ => .done badShapeExit

/-- **The reading of a whole program at one fiber**: the head of the tree gives the definitions, and
the whole tree is read with them. So what follows a block at the head is read too
(`tail_after_block`, `Test/Program/ControlTreeContract.lean`). -/
def flatProgram (k : Nat) (tree : ControlTree table) : Ambient → CallTree table :=
  flatBlock (headDefinitions tree) k [] tree

/-! ## Sequencing -/

/-- Associativity of sequencing over cuts. Consumer: `flat_bind`. -/
theorem thenOpt_assoc (p : CallTree table) (f g : ExitV → CallTree table) :
    thenOpt (thenOpt p f) g = thenOpt p fun ex => thenOpt (f ex) g := by
  unfold thenOpt
  rw [bind_assoc]
  congr 1; funext o; cases o <;> rfl

variable (k : Nat) (params : List (ParamTreeB table))
  (call : Nat → Val → List (ParamTreeB table) → Ambient → CallTree table)

/-- The reading of a sequence is the sequence of the readings. Consumer: `denoteBlockB_bind`. -/
theorem flat_bind (t : ControlTree table) (f : ExitV → ControlTree table) (here : Ambient) :
    flat k params call (t.bind f) here =
      thenOpt (flat k params call t here) fun ex => flat k params call (f ex) here := by
  induction t generalizing here with
  | done ex => rfl
  | call o g ih => exact congrArg (Effects.Program.vis o) (funext fun a => ih a here)
  | ctl c b g _ ih =>
    cases c <;> exact (congrArg (thenOpt _) (funext fun ex => ih ex here)).trans
      (thenOpt_assoc _ _ _).symm

/-- A guard reads as its body, then what follows. Consumer: the handler equations. -/
theorem flat_guarded (kind : GuardKind) (b : ControlTree table) (f : ExitV → ControlTree table)
    (here : Ambient) : flat k params call (guarded kind b f) here =
      thenOpt (flat k params call b here) fun ex => flat k params call (f ex) here := by
  cases b <;> rfl

/-- A term's value, read. Consumer: the equations of `denoteBlockB`. -/
theorem flat_withValue (o : Option Val) (f : Val → ControlTree table) (here : Ambient) :
    flat k params call (withValue o f) here =
      match o with
      | some v => flat k params call (f v) here
      | none => pure (some badShapeExit) := by
  cases o <;> rfl

/-- The trees of a program list are the trees of its programs. Consumers: the equation of an
invocation, and `flatProgram_treeOf`. -/
theorem treesOf_eq_map : ∀ es : Effs NativeOp, treesOf table es = es.toList.map (treeOf table)
  | .nil => rfl
  | .cons e es => congrArg (treeOf table e :: ·) (treesOf_eq_map es)

/-- The programs that a call passes, read one by one. Consumer: `denoteBlockB_invoke_succ`. -/
theorem flat_arguments (trees : List (TreeAt table)) (env : List Val) :
    ((List.range trees.length).map fun i here w =>
        flat k params call (nthTree trees i (env ++ [w])) here) =
      trees.map fun tree here w => flat k params call (tree (env ++ [w])) here := by
  refine List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range]) ?_
  intro i h _
  rw [List.length_map, List.length_range] at h
  rw [List.getElem_map, List.getElem_map, List.getElem_range]
  unfold nthTree
  rw [List.getElem?_eq_getElem h]

/-! ## A larger budget extends a reading -/

/-- Two parameter lists of one length, each program below its partner at every context, mask flag
and request. -/
def ParamsBelow (ps qs : List (ParamTreeB table)) : Prop :=
  ps.length = qs.length ∧ ∀ (j : Nat) (f g : ParamTreeB table), ps[j]? = some f → qs[j]? = some g →
    ∀ here w, Effects.Program.Approx (f here w) (g here w)

/-- `flat_approx`, of the turns of a loop. Consumer: `flat_approx`. -/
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
    {call call' : Nat → Val → List (ParamTreeB table) → Ambient → CallTree table}
    (hc : ∀ j v as bs, ParamsBelow as bs → ∀ here,
      Effects.Program.Approx (call j v as here) (call' j v bs here)) (tree : ControlTree table) :
    ∀ here, Effects.Program.Approx (flat k ps call tree here) (flat k' qs call' tree here) := by
  induction tree with
  | done ex => exact fun _ => .refl _
  | call o g ih => exact fun here => .vis o fun a => ih a here
  | ctl c b g hb hg =>
    intro here
    have rest := fun ex => hg ex here
    cases c with
    | guard _ => exact approx_thenOpt (hb () here) rest
    | ensuring =>
      refine approx_thenOpt (approx_thenOpt (hb none here) fun ex => ?_) rest
      exact approx_thenOpt (hb (some ex) _) fun _ => .refl _
    | mask flag => exact approx_thenOpt (hb () _) rest
    | provide u => exact approx_thenOpt (hb () _) rest
    | block _ _ _ => exact approx_thenOpt (hb none here) rest
    | loop header c =>
      exact approx_thenOpt (turns_approx header (fun c => hb c here) hk c) rest
    | call j v n =>
      refine approx_thenOpt (hc j v _ _ ⟨by rw [List.length_map, List.length_map], ?_⟩ here) rest
      intro i f f' hf hf' here w
      rw [List.getElem?_map] at hf hf'
      obtain ⟨_, found, rfl⟩ := Option.map_eq_some_iff.mp hf
      obtain ⟨_, found', rfl⟩ := Option.map_eq_some_iff.mp hf'
      cases found.symm.trans found'
      exact hb _ here
    | param i v =>
      refine approx_thenOpt ?_ rest
      have same : ps[i]? = none ↔ qs[i]? = none := by
        rw [List.getElem?_eq_none_iff, List.getElem?_eq_none_iff, hp.1]
      cases hf : ps[i]? with
      | none => rw [same.mp hf]; exact .refl _
      | some f =>
        cases hg : qs[i]? with
        | none => rw [same.mpr hg] at hf; cases hf
        | some g => exact hp.2 i f g hf hg here v
    | _ => exact approx_thenOpt (.refl _) rest

/-! ## A tree that reads no flag -/

/-- No node of the tree reads the mask flag. -/
def Flagless : ControlTree table → Prop
  | .done _ => True
  | .call _ g => ∀ a, Flagless (g a)
  | .ctl c b g => c ≠ .act .getMask ∧ (∀ x, Flagless (b x)) ∧ ∀ ex, Flagless (g ex)

/-- The reading does not depend on the mask flag. -/
def Steady (f : Ambient → CallTree table) : Prop := ∀ ctx i j, f ⟨ctx, i⟩ = f ⟨ctx, j⟩

/-- A tree that reads no flag has one reading at both flags, when the programs passed and the
handler do. Consumers: `calls_steady` and `denoteBlockB_mask`. -/
theorem flat_steady {k : Nat} {params : List (ParamTreeB table)}
    {call : Nat → Val → List (ParamTreeB table) → Ambient → CallTree table}
    (hp : ∀ f ∈ params, ∀ w, Steady (f · w))
    (hc : ∀ j v as, (∀ f ∈ as, ∀ w, Steady (f · w)) → Steady (call j v as)) :
    ∀ t : ControlTree table, Flagless t → Steady (flat k params call t) := by
  intro t
  induction t with
  | done ex => exact fun _ _ _ _ => rfl
  | call o g ih =>
    exact fun h ctx i j => congrArg (Effects.Program.vis o) (funext fun a => ih a (h a) ctx i j)
  | ctl c b g hb hg =>
    rintro ⟨free, body, next⟩ ctx i j
    have rest := funext fun ex => hg ex (next ex) ctx i j
    unfold flat
    refine congr (congrArg thenOpt ?_) rest
    cases c with
    | guard _ => exact hb () (body ()) ctx i j
    | ensuring => exact congrArg (thenOpt · _) (hb none (body none) ctx i j)
    | provide u => exact hb () (body ()) _ i j
    | block _ _ _ => exact hb none (body none) ctx i j
    | loop header c =>
      exact congrArg (turns header · k c) (funext fun c => hb c (body c) ctx i j)
    | call n v m =>
      refine hc n v _ (fun f member w => ?_) ctx i j
      obtain ⟨index, _, rfl⟩ := List.mem_map.mp member
      exact hb _ (body _)
    | param n v =>
      dsimp only
      cases found : params[n]? with
      | none => rfl
      | some f => exact hp f (List.mem_of_getElem? found) v ctx i j
    | act action =>
      cases action with
      | getMask => exact absurd rfl free
      | _ => rfl
    | _ => rfl

/-- `flat_steady`, of a call of a definition that reads no flag. Consumer: `denoteBlockB_mask`. -/
theorem calls_steady {bodies : Nat → Val → ControlTree table}
    (h : ∀ j v, Flagless (bodies j v)) : ∀ k j v args,
      (∀ f ∈ args, ∀ w, Steady (f · w)) → Steady (calls bodies k j v args)
  | 0, _, _, _, _ => fun _ _ _ => rfl
  | k + 1, j, v, _, hp => flat_steady hp (calls_steady h k) _ (h j v)

end Effect4.Program.Control
