import Effect4.Laws.Program.Typing.CheckSound

/-!
# Conform.Effect4.Typing.Sound — the checker's projections and the rules agree

`effTy` is the success of the fold checker at the root (`Program/Typing.lean`), and the fold
checker is sound and complete against `HasTy` at every path (`CheckSound.lean`). So every
theorem this module used to prove by two mutual inductions of six theorems each is a corollary:
soundness and completeness of `effTy` and the five siblings, the algorithm and the rules as
one relation (`effTy_eq_hasTy`), `WellTyped` as inhabitation of the judgment, determinism, and
weakening on the relation. The names are the ones the proof graph has always used.

The last section states the projection's equations at the arms other proofs unfold
(`effTy_bind`, `effTy_onExit`, `effTy_succeed`): the fold's arm, the projection pushed through
its connectives, and the children's checks at their paths read back as `effTy` through
`check_toOption_eq_effTy`.
-/

namespace Conform.Effect4.Typing

open _root_.Effect4
open _root_.Effect4.Program
open _root_.Effect4.Program.Checker
open _root_.Effect4.Laws.Auto (toOption_eq_some)
open _root_.Effect4.Machine.Env (Requirement)

variable {Op : Type}

/-! ## The projection at any path -/

/-- The success projection at any path is `effTy`. -/
theorem check_toOption_eq_effTy (sig : Signature Op) (env : TyEnv) (p : List Nat) (e : Eff Op) :
    (check sig env p e).toOption = effTy sig env e :=
  check_toOption sig env p [] e

/-- An `ok` at any path is an `effTy` answer. -/
theorem ok_effTy {sig : Signature Op} {env : TyEnv} {p : List Nat} {e : Eff Op} {t : EffTy}
    (h : check sig env p e = .ok t) : effTy sig env e = some t := by
  rw [← check_toOption_eq_effTy sig env p e, h]; rfl

/-- An `effTy` answer is an `ok` at every path. -/
theorem effTy_ok {sig : Signature Op} {env : TyEnv} {e : Eff Op} {t : EffTy}
    (h : effTy sig env e = some t) (p : List Nat) : check sig env p e = .ok t :=
  check_complete sig e env t (check_sound sig e env [] t (toOption_eq_some.mp h)) p

/-! ## Soundness and completeness, per sort -/

theorem effTy_sound (sig : Signature Op) (e : Eff Op) :
    ∀ (env : TyEnv) (t : EffTy), effTy sig env e = some t → HasTy sig env e t :=
  fun env t h => check_sound sig e env [] t (toOption_eq_some.mp h)

theorem effTy_complete (sig : Signature Op) (e : Eff Op) :
    ∀ (env : TyEnv) (t : EffTy), HasTy sig env e t → effTy sig env e = some t :=
  fun env t hd => ok_effTy (check_complete sig e env t hd [])

theorem layerTy_sound (sig : Signature Op) (layer : LayerTerm Op) :
    ∀ (s : LayerTy), layerTy sig layer = some s → LayerHasTy sig layer s :=
  fun s h => checkLayer_sound sig layer [] s (toOption_eq_some.mp h)

/-! ## The three consequences -/

/-- The algorithm and the rules define the same relation, arm for arm. -/
theorem effTy_eq_hasTy (sig : Signature Op) (env : TyEnv) (e : Eff Op) (t : EffTy) :
    effTy sig env e = some t ↔ HasTy sig env e t :=
  ⟨effTy_sound sig e env t, effTy_complete sig e env t⟩

/-- `WellTyped` — the algorithm answers at the empty environment — is inhabitation of the
judgment. -/
theorem wellTyped_iff (sig : Signature Op) (program : Eff Op) :
    WellTyped sig program ↔ ∃ t, HasTy sig [] program t := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
    exact ⟨t, effTy_sound sig program [] t ht⟩
  · rintro ⟨t, ht⟩
    exact Option.isSome_iff_exists.mpr ⟨t, effTy_complete sig program [] t ht⟩

/-- The judgment is deterministic: a program has at most one type. -/
theorem hasTy_unique (sig : Signature Op) (env : TyEnv) (e : Eff Op) {t₁ t₂ : EffTy}
    (h₁ : HasTy sig env e t₁) (h₂ : HasTy sig env e t₂) : t₁ = t₂ :=
  Option.some.inj ((effTy_complete sig e env t₁ h₁).symm.trans (effTy_complete sig e env t₂ h₂))

/-- Weakening, restated on the relation: inserting an environment slot the shifted program
does not use changes no derivation (`effTy_weaken`), at a signature that types an operation alike
once its term is weakened (`Signature.WeakenNatural`). -/
theorem hasTy_weaken [ScopedOp Op] (sig : Signature Op) (hw : sig.WeakenNatural)
    (pre post : TyEnv) (inserted : Ty) (program : Eff Op) (t : EffTy) :
    HasTy sig (pre ++ inserted :: post) (Eff.weaken pre.length program) t ↔
      HasTy sig (pre ++ post) program t := by
  rw [← effTy_eq_hasTy, ← effTy_eq_hasTy, effTy_weaken sig hw]

/-! ## The projection's equations at the arms other proofs unfold -/

theorem effTy_succeed (sig : Signature Op) (env : TyEnv) (value : Term) :
    effTy sig env (.succeed value) = (termTy sig env value).map EffTy.pure := by
  rw [effTy]
  simp only [check, toOption_bind, toOption_pure, toOption_term?]
  cases termTy sig env value <;> rfl

theorem effTy_bind (sig : Signature Op) (env : TyEnv) (first rest : Eff Op) :
    effTy sig env (.bind first rest) =
      (do
        let f ← effTy sig env first
        let r ← effTy sig (env ++ [f.answer]) rest
        some ⟨r.answer, f.error.join r.error, f.requires.union r.requires⟩) := by
  rw [effTy]
  simp only [check, toOption_bind, toOption_pure, check_toOption_eq_effTy, Option.bind_eq_bind]

theorem effTy_onExit (sig : Signature Op) (env : TyEnv) (body finalizer : Eff Op) :
    effTy sig env (.onExit body finalizer) =
      (do
        let b ← effTy sig env body
        let f ← effTy sig (env ++ [.exitOf b.answer b.error]) finalizer
        some ⟨b.answer, b.error.join f.error, b.requires.union f.requires⟩) := by
  rw [effTy]
  simp only [check, toOption_bind, toOption_pure, check_toOption_eq_effTy, Option.bind_eq_bind]

theorem effTy_scoped (sig : Signature Op) (env : TyEnv) (body : Eff Op) :
    effTy sig env (.scoped body) =
      (effTy sig env body).map (fun t => { t with requires := bodyRequires sig t }) := by
  rw [effTy]
  simp only [check, toOption_bind, toOption_pure, check_toOption_eq_effTy]
  cases effTy sig env body <;> rfl

end Conform.Effect4.Typing
