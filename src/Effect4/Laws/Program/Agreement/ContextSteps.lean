import Effect4.Laws.Program.Agreement.Follows
import Effect4.Laws.Program.BlockMeaning
import Effect4.Laws.Auto.Semantics

/-!
# Context brackets of the hosted local run

Concept: translation-simulation. Claim: rows-block-host, requirement R6.
Consumer: `follows_region`, the context arms of `CompilesAt`.
Reach: every invocation context, mask flag and final exit of one fiber.
These brackets establish neither scheduler progress nor host conformance.
-/
set_option autoImplicit false

namespace Effect4.Program.Agreement

open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Denote

/-- Step of rows-block-host/R6; consumer: the context bracket.
The body restores its original mask before the restoring finalizer runs. -/
def contextBodyStack (u : Env.ContextUpdate) (q : Point) (old : Ctx)
    (K : List NCode) (i : Bool) : List NCode :=
  (if i then [Prim.setInterruptible false] else []) ++
    (if updateKeepsIdentity u old.services then maskStack i K else
      Prim.onExit (Prim.withFiber (.restoreRegion (.program q) i)) (.restoreCtx old) false ::
        maskStack i K)

/-- The steps from a masked region to its body, at the flag that the region saved. -/
theorem region_restored {table : RowTable} (root : NativeEff) (q : Point) (K : List NCode)
    (i : Bool) (ctx : Ctx) :
    Steps table root (fiberOf (.withFiber (.restoreRegion (.program q) i)) K false) ctx
      (fiberOf (resolve root q) ((if i then [Prim.setInterruptible false] else []) ++ K) i)
      ctx := by
  cases i
  · exact .context fun s => contextStep_restoreRegion_false root q K false s ctx
  · exact .context fun s => contextStep_restoreRegion_true root q K false s ctx

/-- Step of rows-block-host/R6; consumer: `follows_region`.
The entrance changes only context and control frames. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem contextBracket_enter {table : RowTable} (root : NativeEff) (u : Env.ContextUpdate)
    (q : Point) (old : Ctx) (K : List NCode) (i : Bool) :
    Steps table root (fiberOf (updateContextAt u (.program q)) K i) old
      (fiberOf (resolve root q) (contextBodyStack u q old K i) i) (provided u old) := by
  refine .trans (.step (step_push_onSuccess root _ _ K i)) ?_
  refine .trans (.context fun s => contextStep_captureMask root _ i s old) ?_
  refine .trans (fr' := fiberOf (.withFiber (.provideMasked u (.program q) i)) K i)
    (.step fun s => by cases i <;> rfl) ?_
  refine .trans (.context fun s => contextStep_provideMasked root u q i K i s old) ?_
  refine .trans (.step (step_push_onSuccess root _ _ _ _)) ?_
  refine .trans (.context fun s => contextStep_getCtx root _ false s old) ?_
  refine .trans (.step (step_success_onSuccess root _ _ _ _ _)) ?_
  change Steps table root (fiberOf (updateThenK root u (.program q) i (.context old)) _ _) _ _ _
  rw [updateThenK_context]
  unfold contextBodyStack provided
  cases updateKeepsIdentity u old.services with
  | true => exact region_restored root q _ i old
  | false =>
    refine .trans (.step (step_push_onSuccess root _ _ _ _)) ?_
    refine .trans (.context fun s => contextStep_setCtx root _ _ false s old) ?_
    refine .trans (.step (step_success_onSuccess root _ _ _ _ _)) ?_
    refine .trans (.step (step_push_onExit root _ (.restoreCtx old) false _ _)) ?_
    exact region_restored root q _ i _

/-- Step of rows-block-host/R6; consumer: `follows_region`.
The restoring finalizer returns both success and failure to the invocation context. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem contextBracket_leave {table : RowTable} (root : NativeEff) (u : Env.ContextUpdate)
    (q : Point) (old : Ctx) (K : List NCode) (i : Bool) (ex : ExitV) :
    Steps table root (fiberOf (Prim.ofExit ex) (contextBodyStack u q old K i) i) (provided u old)
      (fiberOf (Prim.ofExit ex) K i) old := by
  unfold contextBodyStack provided
  cases updateKeepsIdentity u old.services with
  | true => exact .pass ex fun s => by cases i <;> cases ex <;> rfl
  | false =>
    refine .trans (fr' := fiberOf (finalizerCode (interpAt root []) ex (.withFiber (.setCtx old)))
      (maskStack i K) false) (.pop fun s => by cases i <;> cases ex <;> rfl)
        (.trans ?_ (.finalized ex K i old))
    refine .trans (.step (step_push_onSuccess root _ _ _ _)) ?_
    cases ex with
    | success value =>
      refine .trans (.context fun s => contextStep_setCtx root old _ false s _) ?_
      exact .step (step_success_onSuccess root _ _ _ _ _)
    | failure cause =>
      refine .trans (.step (step_push_onFailure root _ _ _ _)) ?_
      refine .trans (.context fun s => contextStep_setCtx root old _ false s _) ?_
      refine .trans (.pass (.success .unit) (step_success_pass_onFailure root _ _ _ _ _)) ?_
      exact .step (step_success_onSuccess root _ _ _ _ _)

end Effect4.Program.Agreement
