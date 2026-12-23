import Effect4.Laws.Machine.StoresLaws
import Effect4.Laws.Auto.RuleSets

/-!
# Scope entry identities through native store steps

Concept: scope-lifetime-finalization, R11; helper of registration custody.
Consumer: `Program.ReleaseCustody.Execution.history` and its native evaluator clauses.
The invariant reads distinct scope-entry keys and their bound by the fresh-name supply.
Registration keys remain the separate `Stores.ScopeKeysFresh` predicate.
Reach: actual native store steps, with the invariant as premise.
No completed-run, cleanup multiplicity, progress or host claim follows from this helper alone.
-/

set_option autoImplicit false
namespace Effect4.Machine.ScopeIdentity
open Effect4

/-- Every allocated scope has one distinct identity below the supply. -/
def Allocated (scopes : ScopeStore) (next : Nat) : Prop :=
  (scopes.entries.map ScopeEntry.key).Nodup ∧
    ∀ entry ∈ scopes.entries, entry.key < next

theorem Allocated.mono {scopes : ScopeStore} {n m : Nat} (h : Allocated scopes n)
    (le : n ≤ m) : Allocated scopes m :=
  ⟨h.1, fun e he => Nat.lt_of_lt_of_le (h.2 e he) le⟩

theorem keys_setEntry (s : ScopeStore) (entry : ScopeEntry) :
    ((s.setEntry entry).entries.map ScopeEntry.key) = s.entries.map ScopeEntry.key := by
  simp only [ScopeStore.setEntry, List.map_map]
  apply List.map_congr_left
  intro e _
  dsimp only [Function.comp_apply]
  split
  · next h => exact h.symm
  · rfl

theorem Allocated.of_keys {s t : ScopeStore} {n : Nat} (h : Allocated s n)
    (same : t.entries.map ScopeEntry.key = s.entries.map ScopeEntry.key) : Allocated t n := by
  refine ⟨same ▸ h.1, ?_⟩
  intro e he
  have member : e.key ∈ s.entries.map ScopeEntry.key := by
    rw [← same]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  obtain ⟨old, member, key⟩ := List.mem_map.mp member
  rw [← key]
  exact h.2 old member

theorem Allocated.setEntry {s : ScopeStore} {n : Nat} (h : Allocated s n)
    (entry : ScopeEntry) : Allocated (s.setEntry entry) n :=
  h.of_keys (keys_setEntry s entry)

theorem Allocated.append {s : ScopeStore} {n : Nat} (h : Allocated s n)
    (scope : ScopeV) : Allocated ⟨s.entries ++ [⟨n, scope⟩]⟩ (n + 1) := by
  constructor
  · simp only [List.map_append, List.map_cons, List.map_nil]
    apply List.nodup_append.mpr
    refine ⟨h.1, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha b hb eq
    obtain ⟨entry, member, key⟩ := List.mem_map.mp ha
    have fresh := h.2 entry member
    have bkey := List.mem_singleton.mp hb
    omega
  · intro entry member
    rcases List.mem_append.mp member with old | fresh
    · exact Nat.lt_trans (h.2 entry old) (Nat.lt_succ_self n)
    · cases List.mem_singleton.mp fresh
      exact Nat.lt_succ_self n

theorem Allocated.make {s : ScopeStore} {n : Nat} (h : Allocated s n)
    (strategy : FinalizerStrategy) : Allocated (s.make n strategy) (n + 1) :=
  h.append (Scope.make strategy)

theorem Allocated.removeFinalizer {s : ScopeStore} {n : Nat} (h : Allocated s n)
    (scope key : Nat) : Allocated (s.removeFinalizer scope key) n := by
  unfold ScopeStore.removeFinalizer
  split
  · exact h
  · exact h.setEntry _

theorem Allocated.closeState {s : ScopeStore} {n : Nat} (h : Allocated s n)
    (scope : Nat) (exit : ExitV) : Allocated (s.closeState scope exit) n := by
  unfold ScopeStore.closeState
  split
  · exact h
  · exact h.setEntry _

theorem Allocated.forkChild {s : ScopeStore} {n : Nat} (h : Allocated s n)
    (parent shared : Nat) (strategy : FinalizerStrategy) :
    Allocated (s.forkChild parent n shared strategy) (n + 1) := by
  unfold ScopeStore.forkChild
  split
  · exact h.mono (Nat.le_succ n)
  · exact (h.setEntry _).append _

/-- The empty store owns no scope identities. -/
theorem empty : Allocated Stores.empty.scopes Stores.empty.nextName :=
  ⟨List.nodup_nil, fun _ member => nomatch member⟩

theorem syncOpStep_allocated {s s' : Stores} {o : SyncOp} {v : Val} (hs : Allocated s.scopes s.nextName)
    (h : syncOpStep o s = some (s', v)) : Allocated s'.scopes s'.nextName := by
  cases syncOpStep_scopeWrite h with
  | kept scopes le => rw [scopes]; exact hs.mono le
  | make strategy scopes names => rw [scopes, names]; exact hs.make _
  | add scope entry finalizer _ _ scopes names =>
    rw [scopes, names]
    exact (hs.setEntry _).mono (Nat.le_succ _)
  | remove scope key scopes names => rw [scopes, names]; exact hs.removeFinalizer _ _
  | fork parent entry strategy _ scopes names =>
    -- the child takes the supply; both allocated names stay below the new supply
    rw [scopes, names]
    exact (hs.forkChild _ _ _).mono (Nat.le_succ _)

/-- Native store steps keep every finalizer registration key below the actual supply.
Consumer: `Program.Sched.storesOk_syncOpStep` and `ReleaseCustody.Execution.history`.
It reads what an operation writes of the scopes (`syncOpStep_scopeWrite`). -/
theorem syncOpStep_keysFresh {s s' : Stores} {o : SyncOp} {v : Val} (hs : s.ScopeKeysFresh)
    (h : syncOpStep o s = some (s', v)) : s'.ScopeKeysFresh := by
  unfold Stores.ScopeKeysFresh at hs ⊢
  cases syncOpStep_scopeWrite h with
  | kept scopes le => rw [scopes]; exact hs.mono le
  | make strategy scopes names =>
    rw [scopes, names]
    exact (ScopeStore.keysBelow_make hs).mono (Nat.le_succ _)
  | add scope entry finalizer found _ scopes names =>
    -- the registration key is the supply's own value, and the supply advances past it
    rw [scopes, names]
    exact ScopeStore.keysBelow_addUnsafe_entry hs found
  | remove scope key scopes names => rw [scopes, names]; exact ScopeStore.keysBelow_removeFinalizer hs
  | fork parent entry strategy _ scopes names =>
    -- the shared key is the supply's successor, and the supply advances past both keys
    rw [scopes, names]
    exact ScopeStore.keysBelow_forkChild (m := s.nextName + 2) (shared := s.nextName + 1)
      hs (Nat.le_add_right _ _) (Nat.lt_succ_self _)

/-- Administrative registration retains the allocated scope identities. -/
theorem Allocated.addFinalizer {s : ScopeStore} {n : Nat} (h : Allocated s n)
    (scope key : Nat) (fin : FinName) : Allocated (s.addFinalizer scope key fin).1 n := by
  unfold ScopeStore.addFinalizer
  split
  · exact h
  · exact h.setEntry _

/-- Linking a fiber retains scope identities and advances the actual allocation supply.
Consumer: `ReleaseCustody.Execution.history`, at its native `link` command. -/
theorem scopeLinkFiber_allocated (mode : Supervision.ScopeMode) (scope : Nat) (fiber : FiberId)
    {s next : Stores} {key : Nat} (held : Allocated s.scopes s.nextName)
    (step : stores.scopeLinkFiber mode scope fiber s = some (next, key)) :
    Allocated next.scopes next.nextName := by
  dsimp only [stores] at step
  cases found : s.scopes.entryAt scope with
  | none => rw [found] at step; cases step
  | some entry =>
    rw [found] at step
    dsimp only at step
    rw [← (Prod.mk.inj (Option.some.inj step)).1]
    exact (held.addFinalizer scope s.nextName _).mono (Nat.le_succ _)

/-- Scope identities and registration keys remain below the actual fresh-name supply.
Consumer: ReleaseCustody.Execution.ScopeRows and its shared store-preservation instance. -/
def Rows (state : Stores) : Prop :=
  (state.scopes.entries.map ScopeEntry.key).Nodup ∧
    (∀ entry ∈ state.scopes.entries, entry.key < state.nextName) ∧ state.ScopeKeysFresh

/-- Read the allocated identities from the joint store predicate. Consumer: native store hooks. -/
theorem Rows.allocated {state : Stores} (held : Rows state) : Allocated state.scopes state.nextName :=
  ⟨held.1, held.2.1⟩

/-- Combine identity allocation with the separate registration-key judgment. Consumer: native store hooks. -/
theorem Rows.of_allocated {state : Stores} (allocated : Allocated state.scopes state.nextName)
    (fresh : state.ScopeKeysFresh) : Rows state := ⟨allocated.1, allocated.2, fresh⟩

end Effect4.Machine.ScopeIdentity
