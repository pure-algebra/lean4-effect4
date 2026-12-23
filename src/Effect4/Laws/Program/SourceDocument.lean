import Effect4.Program.Typing.SourceDocument
import Effect4.Laws.Program.SourceTable
import Effect4.Laws.Auto.Obligations
/-!
Placement: initial-algebras-folds; source-session-coherent and typed-replacement, R14.
Question: checked-edit-atomic and validating document replay.
Reach: sealed documents, exact snapshots, accepted action histories, and the stated policy premises.
Exclusions: admission, progress, native execution, and positive-root conclusions for draft.
Consumers: the tool's atomic wrapper, ordered fill publication, and document replay.
A keepExact edit at a refused root is refused (`SourceSession.feed`), so an accepted one starts from a typed root.

`Doc.step_coherent`, `Doc.commit_sound`, `Doc.commit_one_keepExact` and `Doc.commit_single_sound`
rest on the feed's laws `SourceSession.feed_coherent` and `SourceSession.feed_keepExact`
(`Laws/Program/SourceTable.lean`). Two earlier feeds refuted them: the splice of a filling holding
an ill-formed reference (`git:d048b9a1b`, `commit_sound_refuted`, `commit_single_sound_refuted`,
`commit_one_keepExact_refuted`), and a kept-exact splice at a refused root (`git:76a71a03e`,
`keep_omit_refused`). The feed now splices only where `SourceSession.canSplice` holds at a typed
root.
-/
set_option autoImplicit false
namespace Effect4.Program
open _root_.Effect4.Program.Check

@[semantics "initial-algebras-folds" (requirement := R14)]
theorem Doc.step_replay (origin : DocOrigin) (history : List DocAction) (action : DocAction) :
    replayDoc origin (history ++ [action]) =
      ((DocInternal.replayStep Oracle.uncached
        (DocInternal.replayState origin history) action).value).map (·.session) := by
  unfold replayDoc
  rw [DocInternal.replayState_snoc]

@[semantics "initial-algebras-folds" (requirement := R14)]
theorem Doc.step_refuses {o : Oracle} {d : Doc} {snap : Snap} {action : DocAction}
    {why : DocRefusal} (h : (d.step o snap action).value = .error why) :
    (((d.step o snap action).value.map Prod.fst).toOption.getD d) = d := by
  rw [h]
  rfl

/-! ## What an accepted step keeps -/

/-- **A snapshot that checks is the current snapshot.** A step of `source-document-step`. Its
consumer is `Doc.step_coherent`. -/
@[semantics "initial-algebras-folds" (requirement := R14)]
theorem Doc.check_ok {d : Doc} {at_ : Snap} (h : d.check at_ = .ok ()) : at_ = d.snap := by
  unfold Doc.check at h
  split at h
  · cases h
  · rename_i hdoc
    split at h
    · cases h
    · rename_i hrev
      obtain ⟨doc, rev⟩ := at_
      simp only [ne_eq, Decidable.not_not] at hdoc hrev
      subst hdoc
      subst hrev
      rfl

namespace DocInternal

/-- A batch keeps the application: each feed does (`SourceSession.feed_keeps`). A step of
`source-document-step`. Its consumer is `apply_app`. -/
@[semantics "initial-algebras-folds" (requirement := R14)]
theorem batch_app {o : Oracle} {policy : FeedPolicy} :
    ∀ (items : List (Place × Change)) (s : SourceSession) (idx : Nat) (fresh : Fresh),
      (batch o policy s idx items).value = .ok fresh → fresh.session.app = s.app
  | [], s, idx, fresh, h => by
    simp only [batch, Checked.pure_value] at h
    cases h
    rfl
  | (place, change) :: rest, s, idx, fresh, h => by
    unfold batch at h
    split at h
    · cases h
    · split at h
      · cases h
      · rw [Checked.bind_value] at h
        split at h
        · cases h
        · rename_i next step hf
          rw [Checked.bind_value] at h
          split at h
          · cases h
          · rename_i later hlater
            rw [Checked.pure_value] at h
            cases h
            exact (batch_app rest next (idx + 1) later hlater).trans
              (SourceSession.feed_keeps hf).1

/-- A revert's inverses keep the application. A step of `source-document-step`. Its consumer is
`apply_app`. -/
@[semantics "initial-algebras-folds" (requirement := R14)]
theorem undoItems_app {o : Oracle} {policy : FeedPolicy} :
    ∀ (items : List UndoItem) (s : SourceSession) (idx : Nat) (fresh : Fresh),
      (undoItems o policy s idx items).value = .ok fresh → fresh.session.app = s.app
  | [], s, idx, fresh, h => by
    simp only [undoItems, Checked.pure_value] at h
    cases h
    rfl
  | item :: rest, s, idx, fresh, h => by
    unfold undoItems at h
    split at h
    · cases h
    · rw [Checked.bind_value] at h
      split at h
      · cases h
      · rename_i next step hf
        rw [Checked.bind_value] at h
        split at h
        · cases h
        · rename_i later hlater
          rw [Checked.pure_value] at h
          cases h
          exact (undoItems_app rest next (idx + 1) later hlater).trans
            (SourceSession.feed_keeps hf).1

/-- The sole interpreter keeps the application. A step of `source-document-step`. Its consumer
is `Doc.step_coherent`. -/
@[semantics "initial-algebras-folds" (requirement := R14)]
theorem apply_app {o : Oracle} {st : State} {a : DocAction} {fresh : Fresh}
    (h : (apply o st a).value = .ok fresh) : fresh.session.app = st.session.app := by
  unfold apply at h
  split at h
  · cases h
  · exact batch_app _ _ _ _ h
  · rw [Checked.bind_value] at h
    split at h
    · cases h
    · rename_i next step hf
      rw [Checked.pure_value] at h
      cases h
      exact (SourceSession.feed_keeps hf).1
  · split at h
    · cases h
    · exact undoItems_app _ _ _ _ h

end DocInternal

/-- **A successful step from a coherent document keeps its origin and application, appends one
action, and stays coherent.** The pointer of `source-document-step`. It rests on
`SourceSession.feed_coherent`. -/
@[semantics "initial-algebras-folds" (requirement := R14)]
theorem Doc.step_coherent {o : Oracle} {d next : Doc} {snap : Snap} {action : DocAction}
    {receipt : Receipt} (hc : d.session.Coherent)
    (h : (d.step o snap action).value = .ok (next,receipt)) :
    snap = d.snap ∧ next.origin = d.origin ∧ next.history = d.history ++ [action] ∧
      next.session.Coherent ∧ next.session.app = d.session.app := by
  obtain ⟨hcheck, fresh, happ, horigin, hhist, hsess, -⟩ := Doc.step_ok h
  refine ⟨Doc.check_ok hcheck, horigin, hhist, ?_, ?_⟩
  · rw [hsess]
    exact DocInternal.apply_coherent hc happ
  · rw [hsess]
    exact DocInternal.apply_app happ

/-! ## A commit's root -/

namespace SourceSession

/-- A recheck feed is the recheck route. A step of `source-document-commit`. Its consumer is
`feed_recheck_typed`. -/
@[semantics "initial-algebras-folds" (requirement := R14)]
theorem feed_recheck_ok {o : Oracle} {s : SourceSession} {e : Edit} {r : SourceSession × Edit.Step}
    (h : (s.feed o .recheck e).value = .ok r) :
    ∃ old c, s.sketch.edit s.app e = some c ∧ (s.recheck o .recheck c e old).value = .ok r := by
  unfold feed at h
  split at h
  · rename_i old c hat hedit
    refine ⟨old, c, hedit, ?_⟩
    split at h
    · exact h
    · exact h
  · cases h

/-- **An accepted recheck holds a typed, coherent session.** A step of
`source-document-commit`. Its consumer is `DocInternal.batch_recheck_final`. -/
@[semantics "initial-algebras-folds" (requirement := R14)]
theorem feed_recheck_typed {o : Oracle} {s next : SourceSession} {e : Edit} {step : Edit.Step}
    (h : (s.feed o .recheck e).value = .ok (next, step)) :
    next.Coherent ∧ ∃ ty, next.sketch.sourceCheck next.app = .ok ty := by
  obtain ⟨old, c, -, hr⟩ := feed_recheck_ok h
  have hr1 := recheck_ok hr
  obtain ⟨rfl, -⟩ := Prod.mk.inj hr1
  refine ⟨recheck_coherent s c, ?_⟩
  unfold recheck at hr
  rw [Checked.bind_value, Checked.pure_value, Checked.ask_value] at hr
  cases hv : (run (.module s.app c.holes c.program)).result with
  | error why =>
    simp only [finish, hv] at hr
    cases hr
  | ok ty =>
    exact ⟨ty, hv⟩

/-- **A kept-exact feed keeps the root's type**, on every route: a splice keeps the root entry
first, and a recheck is checked by `finish`. A step of `source-document-commit`. Its consumer is
`DocInternal.batch_keepExact_viewType`. -/
@[semantics "initial-algebras-folds" (requirement := R14)]
theorem feed_keepExact_viewType {o : Oracle} {s next : SourceSession} {e : Edit}
    {step : Edit.Step} (hc : s.Coherent) (h : (s.feed o .keepExact e).value = .ok (next, step)) :
    next.view.type = s.view.type := by
  cases hp : e.path with
  | nil =>
    rcases feed_ok_cases h with ⟨-, hpol, -⟩ | ⟨old, c, -, hedit, -⟩
    · cases hpol
    · rw [feed_root o .keepExact s e c hp hedit] at h
      obtain ⟨hr1, ty, hres, hview, -⟩ := recheck_keepExact_ok h
      obtain ⟨rfl, -⟩ := Prod.mk.inj hr1
      rw [view_type (recheck_coherent s c), hview]
      have hsc : c.sourceCheck s.app = .ok ty := hres
      rw [hsc]
      rfl
  | cons i r =>
    have hne : e.path ≠ [] := by
      rw [hp]
      exact List.cons_ne_nil i r
    obtain ⟨old, c, key, focus, hat, hedit, hfocus, hkey, hres, hspl, hrec⟩ :=
      feed_keepExact_ok hne h
    cases hagree : (s.canSplice c e && s.view.type.isSome) with
    | true =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hspl hagree)
      show (Table.typedAt (Table.splice s.table e.path _) []).map (·.2) =
        (Table.typedAt s.table []).map (·.2)
      obtain ⟨rest, hhead⟩ := Sketch.sourceTable_head s.sketch s.app
      rw [table_eq hc, hhead, Table.typedAt_splice_root rfl hne]
    | false =>
      obtain ⟨hr1, ty, hres', hview, -⟩ := recheck_keepExact_ok (hrec hagree)
      obtain ⟨rfl, -⟩ := Prod.mk.inj hr1
      rw [view_type (recheck_coherent s c), hview]
      have hsc : c.sourceCheck s.app = .ok ty := hres'
      rw [hsc]
      rfl

/-- On a coherent session, the root's entry holds the check through the references. A step of
`source-document-single-transport`. Its consumer is `Doc.commit_single_sound`. -/
@[semantics "initial-algebras-folds" (requirement := R14)]
theorem typedAt_root {s : SourceSession} {T : EffTy} (hc : s.Coherent)
    (hT : s.sketch.sourceCheck s.app = .ok T) : Table.typedAt s.table [] = some ([], T) := by
  obtain ⟨rest, hhead⟩ := Sketch.sourceTable_head s.sketch s.app
  rw [table_eq hc, hhead, hT]
  unfold Table.typedAt
  rw [List.find?_cons]
  rfl

end SourceSession

namespace DocInternal

/-- A kept-exact batch keeps coherence and the root's type, given feeds that keep coherence. A
step of `source-document-commit`. Its consumer is `Doc.commit_sound`. -/
@[semantics "initial-algebras-folds" (requirement := R14)]
theorem batch_keepExact_viewType {o : Oracle}
    (hfeed : ∀ {s next : SourceSession} {e : Edit} {step : Edit.Step}, s.Coherent →
      (s.feed o .keepExact e).value = .ok (next, step) → next.Coherent) :
    ∀ (items : List (Place × Change)) (s : SourceSession) (idx : Nat) (fresh : Fresh),
      s.Coherent → (batch o .keepExact s idx items).value = .ok fresh →
      fresh.session.Coherent ∧ fresh.session.view.type = s.view.type
  | [], s, idx, fresh, hc, h => by
    simp only [batch, Checked.pure_value] at h
    cases h
    exact ⟨hc, rfl⟩
  | (place, change) :: rest, s, idx, fresh, hc, h => by
    unfold batch at h
    split at h
    · cases h
    · split at h
      · cases h
      · rw [Checked.bind_value] at h
        split at h
        · cases h
        · rename_i next step hf
          rw [Checked.bind_value] at h
          split at h
          · cases h
          · rename_i later hlater
            rw [Checked.pure_value] at h
            cases h
            obtain ⟨hc', hv⟩ := batch_keepExact_viewType hfeed rest next (idx + 1) later
              (hfeed hc hf) hlater
            exact ⟨hc', hv.trans (SourceSession.feed_keepExact_viewType hc hf)⟩

/-- **A nonempty recheck batch ends in a typed, coherent session**: its last feed's recheck. A
step of `source-document-commit`. Its consumer is `Doc.commit_sound`. -/
@[semantics "initial-algebras-folds" (requirement := R14)]
theorem batch_recheck_final {o : Oracle} :
    ∀ (items : List (Place × Change)) (s : SourceSession) (idx : Nat) (fresh : Fresh),
      items ≠ [] → (batch o .recheck s idx items).value = .ok fresh →
      fresh.session.Coherent ∧ ∃ ty, fresh.session.sketch.sourceCheck fresh.session.app = .ok ty
  | [], _, _, _, hne, _ => absurd rfl hne
  | (place, change) :: rest, s, idx, fresh, _, h => by
    unfold batch at h
    split at h
    · cases h
    · split at h
      · cases h
      · rw [Checked.bind_value] at h
        split at h
        · cases h
        · rename_i next step hf
          rw [Checked.bind_value] at h
          split at h
          · cases h
          · rename_i later hlater
            rw [Checked.pure_value] at h
            cases h
            cases rest with
            | nil =>
              simp only [batch, Checked.pure_value] at hlater
              cases hlater
              exact SourceSession.feed_recheck_typed hf
            | cons it more =>
              exact batch_recheck_final (it :: more) next (idx + 1) later (List.cons_ne_nil _ _)
                hlater

/-- The edit a change makes stands at the resolved address. A step of
`source-document-local-keep`. Its consumers are `Doc.commit_one_keepExact` and
`Doc.commit_single_sound`. -/
@[semantics "initial-algebras-folds" (requirement := R14)]
theorem editOf_path {s : SourceSession} {path : List Nat} {change : Change} {e : Edit}
    (h : editOf s path change = .ok e) : e.path = path := by
  cases change with
  | fill q =>
    cases h
    rfl
  | omitHole name =>
    simp only [editOf] at h
    cases hf : s.focusAt path with
    | none =>
      rw [hf] at h
      cases h
    | some focus =>
      rw [hf] at h
      cases h
      rfl

/-- **A single-item commit is one feed**: the place resolves, the change makes its edit, the feed
answers, and the commit's session is the feed's. A step of `source-document-local-keep`. Its
consumers are `Doc.commit_one_keepExact` and `Doc.commit_single_sound`. -/
@[semantics "initial-algebras-folds" (requirement := R14)]
theorem batch_single {o : Oracle} {policy : FeedPolicy} {s : SourceSession}
    {place : Place} {change : Change} {fresh : Fresh}
    (h : (batch o policy s 0 [(place, change)]).value = .ok fresh) :
    ∃ path q e step, place.resolve s.app s.sketch = .ok (path, q) ∧
      editOf s path change = .ok e ∧ (s.feed o policy e).value = .ok (fresh.session, step) := by
  unfold batch at h
  split at h
  · cases h
  · rename_i path q hres
    split at h
    · cases h
    · rename_i e hed
      rw [Checked.bind_value] at h
      split at h
      · cases h
      · rename_i next step hf
        rw [Checked.bind_value] at h
        simp only [batch, Checked.pure_value] at h
        cases h
        exact ⟨path, q, e, step, hres, hed, hf⟩

end DocInternal

/-- **A successful keepExact or recheck commit is positive**, with initial positivity required
for keepExact: a kept-exact batch keeps the root's type, and a recheck batch ends in a typed
recheck. The pointer of `source-document-commit`. It rests on `SourceSession.feed_coherent`. -/
@[semantics "initial-algebras-folds" (requirement := R14)]
theorem Doc.commit_sound {o : Oracle} {d next : Doc} {snap : Snap}
    {items : List (Place × Change)} {policy : FeedPolicy} {receipt : Receipt}
    (hc : d.session.Coherent)
    (hpolicy : policy = .keepExact ∨ policy = .recheck)
    (hpositive : policy = .keepExact → ∃ T, d.session.sketch.sourceCheck d.session.app = .ok T)
    (h : (d.step o snap (.commit items policy)).value = .ok (next,receipt)) :
    snap = d.snap ∧ next.origin = d.origin ∧ next.snap.revision = d.snap.revision + 1 ∧
      next.session.Coherent ∧ next.session.app = d.session.app ∧
      ∃ T', next.session.sketch.sourceCheck next.session.app = .ok T' ∧
        (policy = .keepExact → d.session.sketch.sourceCheck d.session.app = .ok T') := by
  obtain ⟨hsnap, horigin, hhist, hcoh, happ⟩ := Doc.step_coherent hc h
  obtain ⟨-, fresh, happly, -, -, hsess, -⟩ := Doc.step_ok h
  refine ⟨hsnap, horigin, ?_, hcoh, happ, ?_⟩
  · show next.history.length = d.history.length + 1
    rw [hhist, List.length_append, List.length_singleton]
  · cases items with
    | nil =>
      simp only [DocInternal.apply, Checked.pure_value] at happly
      cases happly
    | cons it rest =>
      rcases hpolicy with rfl | rfl
      · obtain ⟨T, hT⟩ := hpositive rfl
        obtain ⟨-, hview⟩ := DocInternal.batch_keepExact_viewType
          (fun hs hf => SourceSession.feed_coherent hs hf) _ _ _ _ hc happly
        refine ⟨T, ?_, fun _ => hT⟩
        have hv := SourceSession.view_type hcoh
        rw [hsess, hview, SourceSession.view_type hc, hT, ← hsess] at hv
        cases hsc : next.session.sketch.sourceCheck next.session.app with
        | ok t =>
          rw [hsc] at hv
          cases hv
          rfl
        | error r =>
          rw [hsc] at hv
          cases hv
      · obtain ⟨-, ty, hty⟩ := DocInternal.batch_recheck_final _ _ _ _ (List.cons_ne_nil _ _) happly
        exact ⟨ty, by rw [hsess]; exact hty, fun hk => nomatch hk⟩

/-- **A single kept edit retains both exact observations.** The pointer of
`source-document-local-keep`. It rests on `SourceSession.feed_keepExact`. A kept edit at a refused
root is refused, so the root it keeps is typed. -/
@[semantics "initial-algebras-folds" (requirement := R14)]
theorem Doc.commit_one_keepExact {o : Oracle} {d next : Doc} {snap : Snap}
    {place : Place} {change : Change} {receipt : Receipt} {path : List Nat} {expected : NativeEff}
    (hc : d.session.Coherent) (hp : path ≠ [])
    (hplace : place.resolve d.session.app d.session.sketch = .ok (path,expected))
    (h : (d.step o snap (.commit [(place,change)] .keepExact)).value = .ok (next,receipt)) :
    next.session.view.type = d.session.view.type ∧
      Table.typedAt next.session.table path = Table.typedAt d.session.table path := by
  obtain ⟨-, fresh, happly, -, -, hsess, -⟩ := Doc.step_ok h
  obtain ⟨path', q, e, step, hres, hed, hf⟩ := DocInternal.batch_single happly
  have hres' : place.resolve d.session.app d.session.sketch = .ok (path', q) := hres
  rw [hplace, Except.ok.injEq, Prod.mk.injEq] at hres'
  obtain ⟨rfl, rfl⟩ := hres'
  have hepath : e.path = path := DocInternal.editOf_path hed
  have hk := SourceSession.feed_keepExact (e := e) hc (by rw [hepath]; exact hp) hf
  rw [hepath] at hk
  rw [hsess]
  exact ⟨hk.1, hk.2.1⟩

/-- **The old single-edit observations, with the required initial positive-root premise.** The
pointer of `source-document-single-transport`. It rests on `SourceSession.feed_coherent` and
`SourceSession.feed_keepExact`. -/
@[semantics "initial-algebras-folds" (requirement := R14)]
theorem Doc.commit_single_sound {o : Oracle} {d next : Doc} {snap : Snap}
    {path : List Nat} {expected : NativeEff} {change : Change} {policy : FeedPolicy}
    {receipt : Receipt} (hc : d.session.Coherent)
    (hpolicy : policy = .keepExact ∨ policy = .recheck)
    (hpositive : policy = .keepExact → ∃ T, d.session.sketch.sourceCheck d.session.app = .ok T)
    (h : (d.step o snap (.commit [(.at_ path expected,change)] policy)).value = .ok (next,receipt)) :
    snap = d.snap ∧ next.id = d.id ∧ next.revision = d.revision + 1 ∧
      next.session.Coherent ∧ next.session.app = d.session.app ∧
      (∃ e, DocInternal.editOf d.session path change = .ok e ∧
        d.session.sketch.edit d.session.app e = some next.session.sketch) ∧
      ∃ T', next.session.sketch.sourceCheck d.session.app = .ok T' ∧
        (policy = .keepExact → d.session.sketch.sourceCheck d.session.app = .ok T' ∧
          Table.typedAt next.session.table path = Table.typedAt d.session.table path) := by
  obtain ⟨hsnap, horigin, hrev, hcoh, happ, T', hT', hkeep⟩ := Doc.commit_sound hc hpolicy hpositive h
  obtain ⟨-, fresh, happly, -, -, hsess, -⟩ := Doc.step_ok h
  obtain ⟨path', q, e, step, hres, hed, hf⟩ := DocInternal.batch_single happly
  have hpath : path' = path := by
    simp only [Place.resolve] at hres
    split at hres
    · cases hres
      rfl
    · cases hres
  subst hpath
  rw [← hsess] at hf
  have hedit : d.session.sketch.edit d.session.app e = some next.session.sketch := by
    show d.runtime.session.sketch.edit d.runtime.session.app e = some next.session.sketch
    rcases SourceSession.feed_ok_cases hf with ⟨-, hpol, -⟩ |
        ⟨old, c, -, hc', hr | ⟨key, focus, -, -, -, -, -, -, hr⟩⟩
    · rcases hpolicy with rfl | rfl <;> cases hpol
    · rw [hc']
      obtain ⟨hn, -⟩ := Prod.mk.inj hr
      rw [hn]
    · rw [hc']
      obtain ⟨hn, -⟩ := Prod.mk.inj hr
      rw [hn]
  have hT'' : next.session.sketch.sourceCheck d.session.app = .ok T' := by
    rw [← happ]
    exact hT'
  refine ⟨hsnap, ?_, hrev, hcoh, happ, ⟨e, hed, hedit⟩, T', hT'', fun hk => ⟨hkeep hk, ?_⟩⟩
  · show next.origin.id = d.origin.id
    rw [horigin]
  · subst hk
    cases path' with
    | nil =>
      have hd := hkeep rfl
      rw [SourceSession.typedAt_root hcoh hT', SourceSession.typedAt_root hc hd]
    | cons i r =>
      have hepath : e.path = i :: r := DocInternal.editOf_path hed
      have hk := SourceSession.feed_keepExact (e := e) hc
        (by rw [hepath]; exact List.cons_ne_nil i r) hf
      rw [hepath] at hk
      exact hk.2.1

/-! ## A revert restores the program

An action's ledger entry holds, for each edit, the sub-program that the edit replaced. Restoring the
entry's items from the last gives back the program that the action read. -/

namespace DocInternal
open Effect4.Program.Check

/-- One undo item at the program: the replaced sub-program back at its address. -/
def UndoItem.restore (p : NativeEff) (item : UndoItem) : Option NativeEff :=
  ((Node.eff p).replaceAt item.path (.eff item.before)).bind Node.eff?

/-- An accepted feed records the item that restores the program it read. A step of
`source-document-revert`; its consumers are `batch_restores` and `undoItems_restores`. -/
@[semantics "initial-algebras-folds" (requirement := R14)]
theorem record_restores {o : Oracle} {policy : FeedPolicy} {s next : SourceSession} {e : Edit}
    {step : Edit.Step} (h : (s.feed o policy e).value = .ok (next, step)) :
    (record next step).foldlM UndoItem.restore next.sketch.program = some s.sketch.program := by
  obtain ⟨-, same, still, moved⟩ := SourceSession.feed_keeps h
  rcases SourceSession.feed_ok_cases h with ⟨-, -, hr⟩ | ⟨old, c, found, hedit, hr⟩
  · cases hr; rfl
  · have replaced : step.replaced = some old := by
      rcases hr with hr | ⟨_, _, _, _, _, _, _, _, hr⟩ <;> cases hr <;> rfl
    obtain ⟨q, put⟩ := Sketch.edit_replaceAt hedit
    obtain ⟨there, -, back⟩ := Node.replaceAt_spec put
    unfold record
    rw [replaced, same, moved c hedit, there]
    simp only [List.foldlM_cons, List.foldlM_nil, UndoItem.restore, back _ found, Option.bind_some,
      Node.eff?, bind, pure]

/-- A step records at most one item, so its order is its reverse. A step of
`source-document-revert`. -/
@[semantics "initial-algebras-folds" (requirement := R14)]
theorem record_reverse (s : SourceSession) (step : Edit.Step) :
    (record s step).reverse = record s step := by
  unfold record
  split <;> rfl

/-- What two runs of feeds leave, undone from the last, is where the first started. A step of
`source-document-revert`. -/
@[semantics "initial-algebras-folds" (requirement := R14)]
theorem restores_append {p q r : NativeEff} {xs ys : List UndoItem}
    (first : xs.reverse.foldlM UndoItem.restore q = some p)
    (later : ys.reverse.foldlM UndoItem.restore r = some q) :
    (xs ++ ys).reverse.foldlM UndoItem.restore r = some p := by
  rw [List.reverse_append, List.foldlM_append, later]
  exact first

/-- A batch's ledger entry, read from the last item, restores the program the batch read. A step of
`source-document-revert`; its consumer is `apply_restores`. -/
@[semantics "initial-algebras-folds" (requirement := R14)]
theorem batch_restores {o : Oracle} {policy : FeedPolicy} :
    ∀ (items : List (Place × Change)) (s : SourceSession) (index : Nat) (fresh : Fresh),
      (batch o policy s index items).value = .ok fresh →
      fresh.entry.items.reverse.foldlM UndoItem.restore fresh.session.sketch.program =
        some s.sketch.program
  | [], s, index, fresh, h => by cases h; rfl
  | (place, change) :: rest, s, index, fresh, h => by
    unfold batch at h
    split at h
    · cases h
    · split at h
      · cases h
      · rw [Checked.bind_value] at h
        split at h
        · cases h
        · next hfeed =>
          rw [Checked.bind_value] at h
          split at h
          · cases h
          · next later hlater =>
            cases h
            refine restores_append ?_ (batch_restores rest _ _ later hlater)
            rw [record_reverse]
            exact record_restores hfeed

/-- A revert's own ledger entry restores the program it read, so a revert reverts. A step of
`source-document-revert`; its consumer is `apply_restores`. -/
@[semantics "initial-algebras-folds" (requirement := R14)]
theorem undoItems_restores {o : Oracle} {policy : FeedPolicy} :
    ∀ (items : List UndoItem) (s : SourceSession) (index : Nat) (fresh : Fresh),
      (undoItems o policy s index items).value = .ok fresh →
      fresh.entry.items.reverse.foldlM UndoItem.restore fresh.session.sketch.program =
        some s.sketch.program
  | [], s, index, fresh, h => by cases h; rfl
  | item :: rest, s, index, fresh, h => by
    unfold undoItems at h
    split at h
    · cases h
    · rw [Checked.bind_value] at h
      split at h
      · cases h
      · next hfeed =>
        rw [Checked.bind_value] at h
        split at h
        · cases h
        · next later hlater =>
          cases h
          refine restores_append ?_ (undoItems_restores rest _ _ later hlater)
          rw [record_reverse]
          exact record_restores hfeed

/-- Undoing a list of items restores each at the program and keeps the hole rows. A step of
`source-document-revert`. -/
@[semantics "initial-algebras-folds" (requirement := R14)]
theorem undoItems_program {o : Oracle} {policy : FeedPolicy} :
    ∀ (items : List UndoItem) (s : SourceSession) (index : Nat) (fresh : Fresh),
      (undoItems o policy s index items).value = .ok fresh →
      items.foldlM UndoItem.restore s.sketch.program = some fresh.session.sketch.program ∧
        fresh.session.sketch.holes = s.sketch.holes
  | [], s, index, fresh, h => by cases h; exact ⟨rfl, rfl⟩
  | item :: rest, s, index, fresh, h => by
    unfold undoItems at h
    split at h
    · cases h
    · next hplace =>
      rw [Checked.bind_value] at h
      split at h
      · cases h
      · next next step hfeed =>
        rw [Checked.bind_value] at h
        split at h
        · cases h
        · next later hlater =>
          cases h
          obtain ⟨program, holes⟩ := undoItems_program rest _ _ later hlater
          have there : (Node.eff s.sketch.program).at_ item.path = some (.eff item.product) := by
            simp only [Place.resolve] at hplace
            split at hplace
            · assumption
            · cases hplace
          obtain ⟨p, put⟩ := Node.replaceAt_eff item.before there
          have same := (SourceSession.feed_keeps hfeed).2.2.2 _ (Sketch.fillAt_of_replaceAt put)
          rw [same] at program holes
          refine ⟨?_, holes⟩
          rw [List.foldlM_cons]
          simp only [UndoItem.restore, put, Option.bind_some, Node.eff?, bind]
          exact program

/-- **Every accepted action leaves the ledger entry that undoes it**, at the program: a commit, a
draft and a revert alike. A step of `source-document-revert`. -/
@[semantics "initial-algebras-folds" (requirement := R14)]
theorem apply_restores {o : Oracle} {st : State} {action : DocAction} {fresh : Fresh}
    (h : (apply o st action).value = .ok fresh) :
    fresh.entry.items.reverse.foldlM UndoItem.restore fresh.session.sketch.program =
      some st.session.sketch.program := by
  cases action with
  | commit items policy =>
    cases items with
    | nil => cases h
    | cons item rest => exact batch_restores _ _ _ _ h
  | draft edit =>
    simp only [apply] at h
    rw [Checked.bind_value] at h
    split at h
    · cases h
    · next hfeed =>
      cases h
      dsimp only
      rw [record_reverse]
      exact record_restores hfeed
  | revert index =>
    simp only [apply] at h
    split at h
    · cases h
    · exact undoItems_restores _ _ _ _ h

/-- The replayed state holds one ledger entry for each accepted action. A step of
`source-document-revert`: the entry at the history's length is the next action's. -/
@[semantics "initial-algebras-folds" (requirement := R14)]
theorem replayState_entries (origin : DocOrigin) :
    ∀ (n : Nat) (history : List DocAction) (st : State), history.length = n →
      replayState origin history = .ok st → st.entries.length = history.length := by
  intro n
  induction n with
  | zero =>
    intro history st size h
    cases history with
    | nil => cases h; rfl
    | cons _ _ => cases size
  | succ n ih =>
    intro history st size h
    rcases List.eq_nil_or_concat history with rfl | ⟨earlier, last, rfl⟩
    · cases size
    · rw [List.concat_eq_append] at size h ⊢
      rw [replayState_snoc] at h
      cases before : replayState origin earlier with
      | error why => rw [before] at h; cases h
      | ok st' =>
        rw [before] at h
        have count := ih earlier st' (by simpa only [List.length_append, List.length_cons,
          List.length_nil, Nat.zero_add, Nat.add_right_cancel_iff] using size) before
        change advance st' (apply Oracle.uncached st' last).value = .ok st at h
        cases answered : (apply Oracle.uncached st' last).value with
        | error why => rw [answered] at h; cases h
        | ok fresh =>
          rw [answered] at h
          cases h
          simp only [List.length_append, List.length_cons, List.length_nil, count]

end DocInternal

open DocInternal in
/-- **An immediate revert restores the program** (the pointer of `source-document-revert`): the
revert of the action just accepted gives the program before it, for a commit, a draft or a revert,
under every policy. The hole rows that the action appended stay, because a row's index is its
name. It needs no coherence, and it says nothing of a revert after later actions. -/
@[semantics "initial-algebras-folds" (requirement := R14)]
theorem Doc.revert_program {o : Check.Oracle} {before after back : Doc} {snap : Snap}
    {action : DocAction} {receipt inverse : Receipt}
    (ha : (before.step o snap action).value = .ok (after,receipt))
    (hr : (after.step o after.snap (.revert before.history.length)).value = .ok (back,inverse)) :
    back.session.sketch.program = before.session.sketch.program ∧
      back.session.sketch.holes = after.session.sketch.holes := by
  obtain ⟨-, fresh, applied, origin, history, session, -⟩ := Doc.step_ok ha
  obtain ⟨-, undone, reverted, -, -, last, -⟩ := Doc.step_ok hr
  have entries : after.runtime.entries = before.runtime.entries ++ [fresh.entry] := by
    have replay := sealRuntime before applied
    rw [← origin, ← history, after.replayedState] at replay
    exact congrArg State.entries (Except.ok.inj replay)
  have count := replayState_entries before.origin _ before.history before.runtime rfl before.replayedState
  simp only [apply] at reverted
  rw [entries, ← count, List.getElem?_concat_length] at reverted
  obtain ⟨program, holes⟩ := undoItems_program _ _ _ _ reverted
  have undo := apply_restores applied
  rw [← session] at undo
  rw [last]
  exact ⟨Option.some.inj (program.symm.trans undo), holes⟩

end Effect4.Program
