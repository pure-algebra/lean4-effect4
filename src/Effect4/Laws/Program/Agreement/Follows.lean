import Effect4.Laws.Program.Agreement.LoopCalls
import Effect4.Laws.Program.ControlTree.OneFiber
import Effect4.Laws.Auto.Semantics

/-!
# A fiber follows a tree: one relation, and its composition laws

`Follows` says where one fiber goes when a budgeted call tree is the meaning of its code, at every
store and host state. It is `RunsToDO` with those two quantified. Its laws are the frame machine's
shapes, one time each: an exit (`exit`), quiet steps before (`pre`) and after (`leave`), one step
that pays one unit of the budget (`turn`), and a frame (`frame`). An arm of the compile agreement is
then its steps and nothing else. The cases of a cut, a wait and a divergence are in `frame` alone.

Placement (`AGENTS.md`, five points), shared by the declarations below:

1. Concept `translation-simulation`: a simulation relation, closed under the machine's frames.
2. Question: the claim `rows-block-host`, requirement R6. Consumer: each arm of `CompilesAt`
   (`src/Effect4/Laws/Program/Agreement/Blocks.lean`).
3. Reach: one fiber with host calls, at every host, stack, mask flag and context.
4. Does not establish: a run of the machine, a second fiber, an interruption, or progress.
5. Unlocks: the arm of one more operation is its push, its body and its pop.
-/

set_option autoImplicit false

namespace Effect4.Program.Agreement

open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Denote

variable {table : RowTable}

/-- Where code runs on one fiber: what a program can read there (`Ambient`: the context and the
mask flag), and the frames under it. -/
structure Spot extends Ambient where
  frames : List NCode

/-- The fiber with this code at a spot. -/
abbrev Spot.fiber (here : Spot) (code : NCode) : NFiber :=
  fiberOf code here.frames here.interruptible

/-! ## Quiet steps -/

/-- **Quiet steps**: at every store, local steps with no host call and no write take one fiber to
another. The count is free. -/
def Steps (table : RowTable) (root : NativeEff) (fr : NFiber) (ctx : Ctx) (fr' : NFiber)
    (ctx' : Ctx) : Prop :=
  ∀ s, ∃ c, ReachesQ (table := table) root c fr s fr' s ctx ctx'

theorem Steps.trans {root : NativeEff} {fr fr' fr'' : NFiber} {ctx ctx' ctx'' : Ctx}
    (h : Steps table root fr ctx fr' ctx') (h' : Steps table root fr' ctx' fr'' ctx'') :
    Steps table root fr ctx fr'' ctx'' :=
  fun s => let ⟨_, q⟩ := h s; let ⟨_, q'⟩ := h' s; ⟨_, ReachesQ.trans q q'⟩

/-- One step of the frame machine. -/
theorem Steps.step {root : NativeEff} {fr fr' : NFiber} {ctx : Ctx}
    (h : ∀ s, localStep root fr s = .running fr' s) (hc : IsCall fr.current = false := by rfl)
    (hw : ∀ t, fr.current ≠ Prim.withFiber t := by intro _ h; cases h) :
    Steps table root fr ctx fr' ctx :=
  fun s => ⟨1, ReachesQ.step (h s) hc hw⟩

/-- One step that reads or changes the fiber's context or its mask. -/
theorem Steps.context {root : NativeEff} {fr fr' : NFiber} {ctx ctx' : Ctx}
    (h : ∀ s, contextStep root fr s ctx = (.running fr' s, ctx'))
    (hc : IsCall fr.current = false := by rfl) : Steps table root fr ctx fr' ctx' :=
  fun s => ⟨1, ReachesQ.contextStep (h s) hc⟩

/-- An exit that meets a frame with an answer. -/
theorem Steps.pop {root : NativeEff} {ex : ExitV} {K : List NCode} {i : Bool} {fr' : NFiber}
    {ctx : Ctx} (h : ∀ s, localStep root (fiberOf (Prim.ofExit ex) K i) s = .running fr' s) :
    Steps table root (fiberOf (Prim.ofExit ex) K i) ctx fr' ctx :=
  .step h (isCall_ofExit ex) (by intro _ h; cases ex <;> cases h)

/-- An exit that passes a frame: it has the same next step without the frame. -/
theorem Steps.pass {root : NativeEff} (ex : ExitV) {K K' : List NCode} {i i' : Bool} {ctx : Ctx}
    (h : ∀ s, localStep root (fiberOf (Prim.ofExit ex) K i) s =
      localStep root (fiberOf (Prim.ofExit ex) K' i') s) :
    Steps table root (fiberOf (Prim.ofExit ex) K i) ctx (fiberOf (Prim.ofExit ex) K' i') ctx :=
  fun s => ⟨0, fun _ r => ReachesC.same s r h (isCall_ofExit ex) (isCall_ofExit ex)
    (by intro _ h; cases ex <;> cases h) (by intro _ h; cases ex <;> cases h)⟩

/-- **The frame that a mask left**: an exit passes it, and the fiber takes the saved flag. -/
theorem Steps.unmask {root : NativeEff} (ex : ExitV) (K : List NCode) (flag i : Bool) (ctx : Ctx) :
    Steps table root (fiberOf (Prim.ofExit ex) (maskFrames flag i K) flag) ctx
      (fiberOf (Prim.ofExit ex) K i) ctx := by
  cases flag <;> cases i
  · exact .pass ex fun _ => rfl
  · exact .pass ex (step_ofExit_pass_setInterruptible root ex K false true)
  · exact .pass ex (step_ofExit_pass_setInterruptible root ex K true false)
  · exact .pass ex fun _ => rfl

/-- `Steps.unmask`, of the mask over a finalizer. -/
theorem Steps.finalized {root : NativeEff} (ex : ExitV) (K : List NCode) (i : Bool) (ctx : Ctx) :
    Steps table root (fiberOf (Prim.ofExit ex) (maskStack i K) false) ctx
      (fiberOf (Prim.ofExit ex) K i) ctx :=
  maskFrames_false i K ▸ .unmask ex K false i ctx

/-! ## The relation -/

/-- **A fiber follows a tree**: it goes where the tree goes, at every store and host state. An exit
of the tree is reached at the spot `back`. -/
def Follows {σ : Type} (host : Effects.Comodel (RowSig table) σ) (root : NativeEff) (k : Nat)
    (fr : NFiber) (ctx : Ctx) (tree : Effects.Program (RowsSig table) (Option ExitV))
    (back : Spot) : Prop :=
  ∀ (s : Stores) (r : σ),
    RunsToDO host root back.frames back.interruptible k fr s r (runRowsO host tree s r) ctx back.ctx

section laws

variable {σ : Type} {host : Effects.Comodel (RowSig table) σ} {root : NativeEff} {k : Nat}
  {fr fr' : NFiber} {ctx ctx' : Ctx} {mid back : Spot}
  {tree : Effects.Program (RowsSig table) (Option ExitV)}

/-- An exit is the tree of its exit, where it stands. -/
theorem Follows.exit (ex : ExitV) :
    Follows host root k (back.fiber (Prim.ofExit ex)) back.ctx (pure (some ex)) back :=
  fun s r => .inl ⟨0, ReachesC.refl host root _ s r back.ctx⟩

/-- A cut at budget zero asks nothing of the fiber. -/
theorem Follows.cut : Follows host root 0 fr ctx (pure none) back :=
  fun s r => .inl ⟨0, _, s, r, ctx, Nat.le_refl 0, ReachesC.refl host root _ s r ctx⟩

/-- Code out of the compile's budget diverges, so it follows any tree. -/
theorem Follows.of_zero {e : NativeEff} {p : Point} {K : List NCode} {i : Bool} (hf : p.fuel = 0) :
    Follows host root k (fiberOf (compileEff e p) K i) ctx tree back := fun s r =>
  RunsToDO.of_diverges ⟨0, _, s, r, ctx, ReachesC.refl host root _ s r ctx,
    p, K, i, hf, by rw [compileEff_at_zero e hf]⟩

theorem Follows.mono {j : Nat} (hj : j ≤ k) (h : Follows host root k fr ctx tree back) :
    Follows host root j fr ctx tree back := fun s r => RunsToDO.mono hj (h s r)

/-- Quiet steps before the fiber change nothing that the tree shows. -/
theorem Follows.pre (h : Steps table root fr ctx fr' ctx')
    (h' : Follows host root k fr' ctx' tree back) : Follows host root k fr ctx tree back :=
  fun s r => let ⟨_, q⟩ := h s; RunsToDO.pre (q host r) (h' s r)

/-- One step pays one unit of the budget. A call and a turn of a loop need it. -/
theorem Follows.turn (h : ∀ s, localStep root fr s = .running fr' s)
    (h' : Follows host root k fr' ctx tree back) (hc : IsCall fr.current = false := by rfl)
    (hw : ∀ t, fr.current ≠ Prim.withFiber t := by intro _ h; cases h) :
    Follows host root (k + 1) fr ctx tree back :=
  fun s r => RunsToDO.pre_add (ReachesC.step (h s) hc hw r) (h' s r)

/-- **A frame**: the fiber follows its tree to the spot `mid`, and from there each exit follows the
rest to `back`. A cut, a wait and a divergence of the first part are the whole's. -/
theorem Follows.frame {rest : ExitV → Effects.Program (RowsSig table) (Option ExitV)}
    (h : Follows host root k fr ctx tree mid)
    (h' : ∀ ex, Follows host root k (mid.fiber (Prim.ofExit ex)) mid.ctx (rest ex) back) :
    Follows host root k fr ctx (thenOpt tree rest) back := by
  intro s r
  have first := h s r
  rw [runRowsO_thenOpt]
  rcases ran : runRowsO host tree s r with ⟨_ | ex, s', r'⟩ | ⟨row, request, s', r'⟩
    <;> rw [ran] at first
  · exact first
  · rcases first with ⟨_, reach⟩ | lost
    · exact RunsToDO.pre reach (h' ex s' r')
    · exact RunsToDO.of_diverges lost
  · exact first

/-- Quiet steps after the exit move only the spot where the exit stands. -/
theorem Follows.leave (h : Follows host root k fr ctx tree mid)
    (h' : ∀ ex, Steps table root (mid.fiber (Prim.ofExit ex)) mid.ctx
      (back.fiber (Prim.ofExit ex)) back.ctx) : Follows host root k fr ctx tree back := by
  have whole := h.frame (rest := fun ex => pure (some ex)) fun ex => .pre (h' ex) (.exit ex)
  rwa [thenOpt_done] at whole

end laws

end Effect4.Program.Agreement
