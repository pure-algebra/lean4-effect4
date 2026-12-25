import Effect4.Laws.Program.Authoring.Lifts
import Effect4.Laws.Program.Authoring.Rows
import Effect4.Program.Authoring.Sugar

/-!
# Laws.Program.Authoring.Sugar — the hand-written surface preserves scope

`Program/Authoring/Sugar.lean` is the only hand-written part of the authoring surface (the
binders over a fresh name and the derived forms; the row wrappers and their lemmas are
generated, `Authoring/Rows.lean`). Each definition gets the same lemma the generated lifts carry,
named so `authoring_scoped` finds it, and each is one application of the lemmas of the
lifts it is made of. `elaborate_scoped` is the consequence for authors: a program that
elaborates is closed at level `0`.
-/

set_option autoImplicit false

namespace Effect4.Program.Authoring

open Effect4.Program

/-- Whatever name is minted, `k` of it is scoped: the lemma `authoring_scoped` applies to a
binder the surface names for itself, here and in the generated forms. -/
theorem minting_scoped {Op : Type} [ScopedOp Op] (stem : String) {k : String → Src Op}
    (h : ∀ x : String, (k x).Scoped) : (minting stem k).Scoped :=
  ⟨fun env p e he => (h (env.mint stem)).holds env p e he⟩

theorem bindWith_scoped {Op : Type} [ScopedOp Op] {first : Src Op} {rest : TermSrc → Src Op}
    (h0 : first.Scoped) (h1 : ∀ r : TermSrc, r.Scoped → (rest r).Scoped) :
    (bindWith first rest).Scoped :=
  minting_scoped _ fun x => bind_scoped x h0 (h1 _ (minted_scoped x))

/-- A block's variable is scoped: `mintedAs` changes a refusal and no tree. A step of `bindAs_scoped`. -/
theorem mintedAs_scoped (hint name : String) : (mintedAs hint name).Scoped := by
  refine ⟨fun env p t read => ?_⟩
  unfold mintedAs at read
  cases plain : minted name env p with
  | error _ => rw [plain] at read; exact nomatch read
  | ok found =>
    rw [plain] at read
    cases read
    exact (minted_scoped name).holds env p _ plain

/-- An `eff` block's `let` keeps the scope judgment. `authoring_scoped` finds it by its name, for each
program that is written as a block. Concept `initial-algebras-folds`, requirement R4: a step of the
claim `operation-data-scoped`. It does not say that the binder captures nothing: that is
`mint_inj`. -/
theorem bindAs_scoped {Op : Type} [ScopedOp Op]
    (hint : String) {first : Src Op} {rest : TermSrc → Src Op}
    (h0 : first.Scoped) (h1 : ∀ r : TermSrc, r.Scoped → (rest r).Scoped) :
    (bindAs hint first rest).Scoped :=
  minting_scoped _ fun x => bind_scoped x h0 (h1 _ (mintedAs_scoped hint x))

theorem bindName_scoped {Op : Type} [ScopedOp Op]
    (name : String) {first : Src Op} {rest : TermSrc → Src Op}
    (h0 : first.Scoped) (h1 : ∀ r : TermSrc, r.Scoped → (rest r).Scoped) :
    (bindName name first rest).Scoped :=
  ⟨fun env p e h => (bind_scoped name h0 (h1 _ (var_scoped name))).holds env p e h⟩

/-- The option selection over a minted name keeps the scope judgment: the second arm's argument
is the scoped reader of that name. One application of `selectOption_scoped`. Its consumers are
the authored programs that use the form, the composed modules' wrappers first. -/
theorem selectOptionWith_scoped {Op : Type} [ScopedOp Op] {scrutinee : TermSrc} {arm0 : Src Op}
    {arm1 : TermSrc → Src Op} (h0 : scrutinee.Scoped) (h1 : arm0.Scoped)
    (h2 : ∀ payload : TermSrc, payload.Scoped → (arm1 payload).Scoped) :
    (selectOptionWith scrutinee arm0 arm1).Scoped :=
  minting_scoped _ fun x => selectOption_scoped x h0 h1 (h2 _ (minted_scoped x))

/-- The exit hook over a minted name keeps the scope judgment. One application of
`onExit_scoped`, with the same consumers. -/
theorem onExitWith_scoped {Op : Type} [ScopedOp Op] {body : Src Op} {finalizer : TermSrc → Src Op}
    (h0 : body.Scoped) (h1 : ∀ exit : TermSrc, exit.Scoped → (finalizer exit).Scoped) :
    (onExitWith body finalizer).Scoped :=
  minting_scoped _ fun x => onExit_scoped x h0 (h1 _ (minted_scoped x))

theorem acquireWith_scoped {acquire : Src NativeOp} {release : TermSrc → Src NativeOp}
    (h0 : acquire.Scoped) (h1 : ∀ r : TermSrc, r.Scoped → (release r).Scoped) :
    (acquireWith acquire release).Scoped :=
  minting_scoped _ fun r => minting_scoped _ fun x =>
    acquireRelease_scoped r x h0 (h1 _ (minted_scoped r))

theorem selectTagWith_scoped {scrutinee : TermSrc} (tag : String)
    {hit miss : TermSrc → Src NativeOp} (h0 : scrutinee.Scoped)
    (h1 : ∀ p : TermSrc, p.Scoped → (hit p).Scoped)
    (h2 : ∀ r : TermSrc, r.Scoped → (miss r).Scoped) :
    (selectTagWith scrutinee tag hit miss).Scoped :=
  minting_scoped _ fun p => minting_scoped _ fun r =>
    selectTag_scoped p r tag h0 (h1 _ (minted_scoped p)) (h2 _ (minted_scoped r))

theorem OfNat.ofNat_scoped {n : Nat} : (OfNat.ofNat n : TermSrc).Scoped := nat_scoped n

theorem ite_scoped {Op : Type} [ScopedOp Op] (c : Prop) [Decidable c] {t e : Src Op}
    (ht : t.Scoped) (he : e.Scoped) : (if c then t else e).Scoped :=
  if h : c then by rw [ite_eq_left h]; exact ht else by rw [ite_eq_right h]; exact he

theorem flatMap_scoped {Op : Type} [ScopedOp Op] (answer : String) {first rest : Src Op}
    (h0 : first.Scoped) (h1 : rest.Scoped) : (flatMap answer first rest).Scoped :=
  bind_scoped answer h0 h1

theorem andThen_scoped {Op : Type} [ScopedOp Op]
    {first rest : Src Op} (h0 : first.Scoped) (h1 : rest.Scoped) :
    (andThen first rest).Scoped :=
  minting_scoped _ fun x => bind_scoped x h0 h1

theorem map_scoped {Op : Type} [ScopedOp Op] (atom : String) {effect : Src Op} (h : effect.Scoped) :
    (map atom effect).Scoped :=
  bindWith_scoped h fun _ hr =>
    succeed_scoped (app_scoped atom (TermSrc.Scoped_cons hr TermSrc.Scoped_nil))

theorem ifElse_scoped {Op : Type} [ScopedOp Op] {test : TermSrc} {thenB elseB : Src Op}
    (h0 : test.Scoped) (h1 : thenB.Scoped) (h2 : elseB.Scoped) :
    (ifElse test thenB elseB).Scoped :=
  selectBool_scoped h0 h1 h2

/-- Scope safety by construction: a program that elaborates is closed at level `0`. -/
theorem elaborate_scoped {Op : Type} [ScopedOp Op] {src : Src Op} (h : src.Scoped) {e : Eff Op}
    (he : elaborate src = .ok e) : Eff.scopedAt 0 e = true :=
  h.holds {} [] e he

end Effect4.Program.Authoring
