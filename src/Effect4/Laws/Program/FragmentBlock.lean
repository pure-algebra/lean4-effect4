import Effect4.Laws.Program.Folds.DenoteRowsB

/-!
# The block fragment

Concept: translation-simulation. Claim: rows-block-host, a simulation serving R6 and R10.
The fragment admits a plain program or one root block, with loops, host rows, calls and program
parameters.
It admits context reads, services, supplied contexts, masks and the read of the mask flag. It admits
each `.sync` operation, so a program can make a scope and read the clock. It excludes nested blocks,
layers, scoped regions, the actions on a scope, forks and interruption.
The goals serve `compilesBlk` and `PlainHooks.of_blockRows`; they establish no progress.
-/

set_option autoImplicit false

namespace Effect4.Program.Denote

open Effect4 Effect4.Machine Effect4.Program

/-- The definition bodies of a root block. Consumer: `bodiesOf_blockRows`,
a step of rows-block-host (R6); this projection claims no execution property. -/
def bodiesOf : NativeEff → List NativeEff
  | .defs _ bodies _ _ => bodies.toList
  | _ => []

/-- The fragment fold reads programs and their lists as Boolean values. -/
abbrev BodyRowsCarrier : EffFam → Type
  | .eff => Bool
  | .effs => Bool
  | .action => Bool
  | _ => Unit

/-- The body fragment extends `LoopedDataRows` with calls, parameters and invocation arguments. -/
def bodyRowsAlg (table : RowTable) : EffAlgebra NativeOp BodyRowsCarrier where
  eff_succeed _ := true
  eff_fail _ := true
  eff_failCause _ := true
  eff_sync _ := true
  eff_suspend body := body
  eff_perform op _ := match op with
    | .call _ | .param _ => true
    | .external j => dataRow table j
    | _ => match op.kind with
      | .sync => true
      | _ => false
  eff_bind a b := a && b
  eff_gen _ := false
  eff_catchCause a b := a && b
  eff_matchCause a b c := a && b && c
  eff_onExit a b := a && b
  eff_exit body := body
  eff_uninterruptible body := body
  eff_interruptible body := body
  eff_yieldNow _ := false
  eff_awaitFiber _ _ := false
  eff_withFiber action := action
  eff_scoped _ := false
  eff_acquireRelease _ _ := false
  eff_provideLayer _ _ _ := false
  eff_service _ := true
  eff_provideService _ _ body := body
  eff_catchIf _ a b := a && b
  eff_select _ _ a b := a && b
  eff_iterate _ _ _ _ _ body := body
  eff_restore _ body := body
  eff_defs _ _ _ _ := false
  eff_invoke _ _ args := args
  eff_provideContext _ body := body
  stmt_bindYield _ := ()
  stmt_yieldDiscard _ := ()
  stmt_ret _ := ()
  stmt_ifElse _ _ _ := ()
  stmt_whileTrue _ := ()
  stmt_breakLoop := ()
  stmts_nil := ()
  stmts_cons _ _ := ()
  effs_nil := true
  effs_cons head tail := head && tail
  action_fork _ _ := false
  action_forkIn _ _ _ := false
  action_forkScoped _ _ := false
  action_runIn _ _ := false
  action_interrupt _ := false
  action_interruptScoped _ := false
  action_interruptAll _ _ := false
  action_awaitAll _ := false
  action_awaitAllFailFast _ := false
  action_snapshotChildren := false
  action_awaitNewChildren _ := false
  action_raceAll _ := false
  action_getId := false
  action_closeScope _ _ := false
  action_getInterruptible := true
  action_raceAllFirst _ := false
  action_context _ := true
  layer_succeed _ _ := ()
  layer_effect _ _ := ()
  layer_effectDiscard _ := ()
  layer_provide _ _ := ()
  layer_provideMerge _ _ := ()
  layer_merge _ _ := ()
  layer_fresh _ := ()
  layer_orDie _ := ()
  layer_ref _ := ()
  layer_mergeAll _ := ()
  layers_nil := ()
  layers_cons _ _ := ()

/-- A body has loops and block calls, with no nested definition block. -/
def BodyRows (table : RowTable) (e : NativeEff) : Bool := cata_eff (bodyRowsAlg table) e

/-- An admitted program, or a block of them at the root with no layers. -/
def BlockRows (table : RowTable) : NativeEff → Bool
  | .defs _ bodies main .nil => cata_effs (bodyRowsAlg table) bodies && BodyRows table main
  | e => BodyRows table e

/-- Step of rows-block-host (R6), consumed by `bodiesOf_blockRows`.
The spine fold certifies each definition body; it establishes no execution claim. -/
theorem bodyRows_effs_mem (table : RowTable) : ∀ (es : Effs NativeOp),
    cata_effs (bodyRowsAlg table) es = true →
    ∀ e ∈ es.toList, BodyRows table e = true
  | .nil, _, _, h => False.elim (List.not_mem_nil h)
  | .cons head tail, h, e, he => by
    change (BodyRows table head && cata_effs (bodyRowsAlg table) tail) = true at h
    have hs : BodyRows table head = true ∧ cata_effs (bodyRowsAlg table) tail = true := by
      simpa only [Bool.and_eq_true] using h
    change e ∈ head :: tail.toList at he
    rcases List.mem_cons.mp he with he | he
    · subst e
      exact hs.1
    · exact bodyRows_effs_mem table tail hs.2 e he

/-- Step of rows-block-host (R6), consumed by `compilesBlk` at a definition call.
Every body of an admitted root block lies in `BodyRows`; no termination follows. -/
@[semantics "translation-simulation" (requirement := R6)]
theorem bodiesOf_blockRows (table : RowTable) (root : NativeEff)
    (hroot : BlockRows table root = true) :
    ∀ body ∈ bodiesOf root, BodyRows table body = true := by
  cases root with
  | defs decls bodies main layers =>
    cases layers with
    | nil => exact bodyRows_effs_mem table bodies (Bool.and_eq_true_iff.mp hroot).1
    | cons _ _ => cases hroot
  | _ => exact fun _ member => absurd member List.not_mem_nil

/-- An admitted program is admitted at the root. Consumer: `denoteRowsB_eq_session_host`. -/
theorem blockRows_of_bodyRows {table : RowTable} {e : NativeEff} (h : BodyRows table e = true) :
    BlockRows table e = true := by
  cases e with
  | defs _ _ _ _ => cases h
  | _ => exact h

/-- The block fragment holds the row fragment with loops. Consumers: `hostRunB_exits` and
`denoteRowsB_eq_session_host`. -/
theorem bodyRows_of_loopedDataRows {table : RowTable} :
    ∀ e : NativeEff, LoopedDataRows table e = true → BodyRows table e = true
  | .succeed _, _ | .fail _, _ | .failCause _, _ | .sync _, _ => rfl
  | .suspend b, h | .exit b, h | .iterate _ _ _ _ _ b, h => bodyRows_of_loopedDataRows b h
  | .perform op _, h => by
    cases op with
    | call _ => exact absurd h Bool.false_ne_true
    | param _ => exact absurd h Bool.false_ne_true
    | _ => exact h
  | .bind a b, h | .catchCause a b, h | .onExit a b, h | .catchIf _ a b, h
  | .select _ _ a b, h => by
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr
      ⟨bodyRows_of_loopedDataRows a ha, bodyRows_of_loopedDataRows b hb⟩
  | .matchCause a b c, h => by
    obtain ⟨hab, hc⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨bodyRows_of_loopedDataRows a ha, bodyRows_of_loopedDataRows b hb⟩,
      bodyRows_of_loopedDataRows c hc⟩
  | .gen _, h | .uninterruptible _, h | .interruptible _, h | .yieldNow _, h
  | .awaitFiber _ _, h | .withFiber _, h | .scoped _, h | .acquireRelease _ _, h
  | .provideLayer _ _ _, h | .service _, h | .provideService _ _ _, h
  | .restore _ _, h | .defs _ _ _ _, h | .invoke _ _ _, h | .provideContext _ _, h =>
    absurd h Bool.false_ne_true

end Effect4.Program.Denote
