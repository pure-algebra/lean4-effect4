import Effect4.Laws.Program.NativeStores
import Effect4.Laws.Machine.StoresLaws
import Effect4.Laws.Machine.ScopeIdentity
import Effect4.Laws.Program.Guard.Core
import Effect4.Laws.Auto.Semantics

/-!
# A scope registration leaves its scope at most once

A registration of a scope finalizer is its key, which the store's supply allocates
(E4-CHECK-CE-016). Every store operation gives a later store with no old key back (`later_law`). A
close hands over exactly the registrations of its scope, last first, and it leaves none
(`close_takes`).

Placement (`AGENTS.md`, five points):

1. Concept `scope-lifetime-finalization` (concept 3 of `docs/core/semantics.md`), R11.
2. Question: the claim `scope-registration-once` (`leaves_for_good`). `rows_law` also serves
   `ReleaseCustody.Execution.history`.
3. Reach: every program, row table, compile budget and decision history of the native machine.
4. Does not establish: that a close starts each finalizer it was handed, or starts it once. The
   close walk carries finalizers without their keys, and no event names a start.
5. Unlocks: the scope half of DB-07 up to the close, for a close walk that carries keys.
-/

set_option autoImplicit false

namespace Effect4.Program.ScopeKeys
open Effect4 Effect4.Machine Effect4.Program ScopeIdentity

/-- The scope `scope` holds the registration `key`. -/
def Holds (s : Stores) (scope key : Nat) : Prop :=
  ∃ entry ∈ s.scopes.entries, entry.key = scope ∧ key ∈ entry.scope.finalizerKeys

/-- **A later store holds no old registration that the earlier one had lost.** Each registration in
the later store was there before, or its key comes from the supply since. -/
def Later (s t : Stores) : Prop :=
  s.nextName ≤ t.nextName ∧ ∀ scope key, Holds t scope key → Holds s scope key ∨ s.nextName ≤ key

theorem Later.refl (s : Stores) : Later s s := ⟨Nat.le_refl _, fun _ _ h => .inl h⟩

theorem Later.trans {s t u : Stores} (first : Later s t) (second : Later t u) : Later s u :=
  ⟨Nat.le_trans first.1 second.1, fun scope key h =>
    (second.2 scope key h).elim (first.2 scope key) fun le => .inr (Nat.le_trans first.1 le)⟩

/-- Scopes with no new key, and a supply that does not fall. -/
theorem Later.of_rows {s t : Stores} (names : s.nextName ≤ t.nextName)
    (rows : ∀ e ∈ t.scopes.entries, ∀ k ∈ e.scope.finalizerKeys,
      Holds s e.key k ∨ s.nextName ≤ k) : Later s t :=
  ⟨names, fun _ _ ⟨e, member, same, held⟩ => same ▸ rows e member _ held⟩

/-- One scope written back, whose keys are its old ones or new ones. -/
theorem Later.write {s t : Stores} {scope : Nat} {entry : ScopeEntry} {next : ScopeV}
    (found : s.scopes.entryAt scope = some entry) (names : s.nextName ≤ t.nextName)
    (scopes : t.scopes = s.scopes.setEntry {entry with scope := next})
    (keys : ∀ k ∈ next.finalizerKeys, k ∈ entry.scope.finalizerKeys ∨ s.nextName ≤ k) :
    Later s t := by
  refine .of_rows names fun e member k held => ?_
  rw [scopes] at member
  rcases ScopeStore.mem_setEntry member with rfl | old
  · exact (keys k held).imp_left fun h => ⟨entry, List.mem_of_find?_eq_some found, rfl, h⟩
  · exact .inl ⟨e, old, rfl, held⟩

theorem remove_later (s : Stores) (scope key : Nat) {t : Stores}
    (scopes : t.scopes = s.scopes.removeFinalizer scope key) (names : t.nextName = s.nextName) :
    Later s t := by
  unfold ScopeStore.removeFinalizer at scopes
  split at scopes
  · exact .of_rows (Nat.le_of_eq names.symm) fun e member k held =>
      .inl ⟨e, scopes ▸ member, rfl, held⟩
  · rename_i entry found
    exact .write found (Nat.le_of_eq names.symm) scopes fun k held =>
      .inl (((Scope.removeUnsafe_finalizers_sublist entry.scope key).map Prod.fst).subset held)

/-- The keys after an `add` at the supply. -/
theorem add_keys {s : Stores} (scope : ScopeV) (fin : FinName) {key : Nat}
    (new : s.nextName ≤ key) :
    ∀ k ∈ (scope.addUnsafe key fin).finalizerKeys, k ∈ scope.finalizerKeys ∨ s.nextName ≤ k :=
  fun _ held => (List.mem_cons.mp (Scope.addUnsafe_keys_subset scope key fin held)).elim
    (fun h => .inr (h ▸ new)) .inl

theorem sync_later {o : SyncOp} {s t : Stores} {v : Val} (step : syncOpStep o s = some (t, v)) :
    Later s t := by
  cases syncOpStep_scopeWrite step with
  | kept scopes names =>
    exact .of_rows names fun e member k held => .inl ⟨e, scopes ▸ member, rfl, held⟩
  | make strategy scopes names =>
    refine .of_rows (names ▸ Nat.le_succ _) fun e member k held => ?_
    rw [scopes] at member
    rcases List.mem_append.mp member with old | new
    · exact .inl ⟨e, old, rfl, held⟩
    · cases List.mem_singleton.mp new; cases held
  | add scope entry fin found _ scopes names =>
    exact .write found (names ▸ Nat.le_succ _) scopes (add_keys entry.scope fin (Nat.le_refl _))
  | remove scope key scopes names => exact remove_later s scope key scopes names
  | fork parent entry strategy found scopes names =>
    have grown : s.nextName ≤ t.nextName := names ▸ Nat.le_add_right _ _
    refine .of_rows grown fun e member k held => ?_
    unfold ScopeStore.forkChild Scope.fork at scopes
    rw [found] at scopes
    dsimp only at scopes
    rw [scopes] at member
    split at member
    · rcases List.mem_append.mp member with old | new
      · rcases ScopeStore.mem_setEntry old with rfl | old
        · exact .inl ⟨entry, List.mem_of_find?_eq_some found, rfl, held⟩
        · exact .inl ⟨e, old, rfl, held⟩
      · cases List.mem_singleton.mp new; cases held
    · rcases List.mem_append.mp member with old | new
      · rcases ScopeStore.mem_setEntry old with rfl | old
        · exact (add_keys entry.scope _ (Nat.le_succ _) k held).imp_left fun h =>
            ⟨entry, List.mem_of_find?_eq_some found, rfl, h⟩
        · exact .inl ⟨e, old, rfl, held⟩
      · cases List.mem_singleton.mp new
        exact (add_keys (s := s) (Scope.make strategy) _ (Nat.le_succ _) k held).imp_left
          (nomatch ·)

/-- A close hands over the scope's registrations, last first, and it leaves none in the scope. The
third part is a step of `later_law`. -/
@[semantics "scope-lifetime-finalization" (requirement := R11)]
theorem close_takes {scope : Nat} {exit : ExitV} {s t : Stores} {strategy : FinalizerStrategy}
    {order : List FinName} (step : scopeCloseSnapshot scope exit s = some (t, strategy, order)) :
    (∃ entry, s.scopes.entryAt scope = some entry ∧
      order = (entry.scope.finalizers.map Prod.snd).reverse) ∧
      (∀ key, ¬ Holds t scope key) ∧ Later s t := by
  unfold scopeCloseSnapshot at step
  cases found : s.scopes.entryAt scope with
  | none => rw [found] at step; cases step
  | some entry =>
    rw [found] at step
    cases step
    have scopes : s.scopes.closeState scope exit =
        s.scopes.setEntry {entry with scope := entry.scope.closeState exit} := by
      unfold ScopeStore.closeState; rw [found]
    have key : entry.key = scope := ScopeStore.key_of_entryAt found
    have none_ : (entry.scope.closeState exit).finalizerKeys = [] := by
      unfold Scope.finalizerKeys; rw [Scope.closeState_finalizers]; rfl
    refine ⟨⟨entry, rfl, rfl⟩, fun k ⟨e, member, same, held⟩ => ?_, ?_⟩
    · change e ∈ (s.scopes.closeState scope exit).entries at member
      rw [scopes] at member
      obtain ⟨old, _, there⟩ := List.mem_map.mp member
      dsimp only at there
      split at there
      · subst there; rw [none_] at held; cases held
      · rename_i other; subst there; exact other (same.trans key.symm)
    · exact .write found (Nat.le_refl _) scopes fun k held => by rw [none_] at held; cases held

/-- Every store operation of the machine moves the scopes forward. -/
theorem later_law (s : Stores) : NativeStores.Law (Later s) where
  frame t next held scopes _ names := held.trans
    (.of_rows (Nat.le_of_eq names.symm) fun e member k h => .inl ⟨e, scopes ▸ member, rfl, h⟩)
  sync _ _ _ _ held step := held.trans (sync_later step)
  enter t held := by
    refine held.trans (.of_rows (Nat.le_succ _) fun e member k h => ?_)
    rcases List.mem_append.mp member with old | new
    · exact .inl ⟨e, old, rfl, h⟩
    · cases List.mem_singleton.mp new; cases h
  link mode scope id t next key held step := by
    refine held.trans ?_
    dsimp only [stores] at step
    cases found : t.scopes.entryAt scope with
    | none => rw [found] at step; cases step
    | some entry =>
      rw [found] at step
      dsimp only at step
      have same := (Prod.mk.inj (Option.some.inj step)).1
      subst same
      refine .of_rows (Nat.le_succ _) fun e member k h => ?_
      dsimp only at member
      unfold ScopeStore.addFinalizer Scope.addExit at member
      rw [found] at member
      dsimp only at member
      rcases ScopeStore.mem_setEntry member with rfl | old
      · dsimp only at h
        split at h
        · exact .inl ⟨entry, List.mem_of_find?_eq_some found, rfl, h⟩
        · exact (add_keys entry.scope _ (Nat.le_refl _) k h).imp_left fun h =>
            ⟨entry, List.mem_of_find?_eq_some found, rfl, h⟩
      · exact .inl ⟨e, old, rfl, h⟩
  drop scope key t held := held.trans (remove_later t scope key rfl rfl)
  close scope exit masked t next program held step := by
    unfold storesCloseScopeUnsafe at step
    cases taken : scopeCloseSnapshot scope exit t with
    | none => rw [taken] at step; cases step
    | some result =>
      obtain ⟨u, strategy, order⟩ := result
      rw [taken] at step
      cases step
      exact held.trans (close_takes taken).2.2

/-- A history leads to a later store, from any machine. A step of `leaves_for_good`. -/
theorem later_prefix (root : NativeEff) (table : RowTable) (m : NativeMachine)
    (history : Guard.Prefix) : Later m.state (Guard.executePrefix root table m history).state := by
  letI := evaluatorFor root table
  have law := later_law m.state
  suffices ∀ n : NativeMachine, Later m.state n.state →
      Later m.state (Guard.executePrefix root table n history).state from this m (.refl _)
  induction history with
  | nil => exact fun n held => held
  | cons step rest ih =>
    exact fun n held => ih _ (Lift.machineFact_stepDecision (interpOf root table)
      (fun n => Later m.state n.state)
      (fun n c more _ held => law.command root table n c more held)
      (law.edits root table) step.1 n step.2 held)

/-! ## A held key is an allocated key -/

/-- A close keeps the identities of the scopes and removes the registrations of its own scope. -/
theorem close_unsafe (scope : Nat) (exit : ExitV) (masked : Bool)
    {state next : Stores} {program : Option Machine.Program} (held : Rows state)
    (step : storesCloseScopeUnsafe scope exit masked state = some (next, program)) : Rows next := by
  cases found : state.scopes.entryAt scope with
  | none =>
    simp only [storesCloseScopeUnsafe, scopeCloseSnapshot, found] at step
    cases step
  | some entry =>
    simp only [storesCloseScopeUnsafe, scopeCloseSnapshot, found, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at step
    obtain ⟨rfl, _⟩ := step
    exact Rows.of_allocated (held.allocated.closeState scope exit)
      (ScopeStore.keysBelow_closeState held.2.2)

/-- The scope rows meet the native store law: each allocation and close keeps the identities unique
and the registrations fresh. Consumers: `key_below` and `ReleaseCustody.Execution.history`. -/
theorem rows_law : NativeStores.Law Rows where
  frame state next held scopes _ names := by
    unfold Rows Stores.ScopeKeysFresh
    rw [scopes, names]
    exact held
  sync _ _ _ _ held step :=
    Rows.of_allocated (syncOpStep_allocated held.allocated step)
      (syncOpStep_keysFresh held.2.2 step)
  enter _ held := Rows.of_allocated (held.allocated.make .sequential)
    ((ScopeStore.keysBelow_make held.2.2).mono (Nat.le_succ _))
  link mode scope id _ _ _ held step := Rows.of_allocated
    (scopeLinkFiber_allocated mode scope id held.allocated step)
    (Effect4.Machine.scopeLinkFiber_keysFresh mode scope id held.2.2 step)
  drop scope key _ held := Rows.of_allocated (held.allocated.removeFinalizer scope key)
    (ScopeStore.keysBelow_removeFinalizer held.2.2)
  close scope exit masked _ _ _ held step := close_unsafe scope exit masked held step

/-- A registration's key is below the supply at every reachable machine. -/
theorem key_below (root : NativeEff) (table : RowTable) (compileFuel : Nat) (m : NativeMachine)
    (reached : Guard.Reachable root table compileFuel m) {scope key : Nat}
    (held : Holds m.state scope key) : key < m.state.nextName := by
  letI := evaluatorFor root table
  have rows := Guard.reachable_lift_pure root table compileFuel (fun m => Rows m.state)
    ⟨List.nodup_nil, (fun _ h => nomatch h), fun _ h => nomatch h⟩
    (fun n fuel d held => Lift.machineFact_stepDecision (interpOf root table)
      (fun n => Rows n.state)
      (fun n c more _ held => rows_law.command root table n c more held)
      (rows_law.edits root table) fuel n d held) m reached
  obtain ⟨entry, member, _, inside⟩ := held
  exact rows.2.2 entry member key inside

/-- **A scope registration leaves its scope at most once.** A reachable machine holds the key in its
scope. A later machine has lost it. Then no still later machine holds it there again. -/
@[semantics "scope-lifetime-finalization" (requirement := R11)]
theorem leaves_for_good (root : NativeEff) (table : RowTable) (compileFuel : Nat)
    (m : NativeMachine) (reached : Guard.Reachable root table compileFuel m) {scope key : Nat}
    (held : Holds m.state scope key) (first second : Guard.Prefix)
    (gone : ¬ Holds (Guard.executePrefix root table m first).state scope key) :
    ¬ Holds (Guard.executePrefix root table (Guard.executePrefix root table m first)
      second).state scope key :=
  fun back => ((later_prefix root table _ second).2 scope key back).elim gone
    (Nat.not_le_of_lt (Nat.lt_of_lt_of_le (key_below root table compileFuel m reached held)
      (later_prefix root table m first).1))

end Effect4.Program.ScopeKeys
