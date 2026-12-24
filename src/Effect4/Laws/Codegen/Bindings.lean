import Effect4.Codegen.Bindings

/-!
# Import resolution laws

The declarative resolution relation follows lexical order and cannot skip a
shadowing name. Import admission establishes uniqueness, legal local spellings,
and declared origin membership. Neither conclusion is a host typing judgment.
-/

namespace Effect4.Codegen.Bindings

/-- A name denotes the first binding with that name, in an available space. -/
inductive Resolves : List Binding → String → Space → Binding → Prop where
  | here {binding : Binding} {rest : List Binding} {name : String} {space : Space}
      (same : binding.name = name) (available : binding.available space = true) :
      Resolves (binding :: rest) name space binding
  | there {head binding : Binding} {rest : List Binding} {name : String} {space : Space}
      (different : head.name ≠ name) (resolved : Resolves rest name space binding) :
      Resolves (head :: rest) name space binding

/-- The executable lookup decides the independent nearest-name relation. -/
theorem resolve_iff {env : List Binding} {name : String} {space : Space}
    {binding : Binding} : resolve env name space = some binding ↔
      Resolves env name space binding := by
  induction env with
  | nil =>
      simp [resolve]
      intro resolution
      cases resolution
  | cons head rest ih =>
      by_cases same : head.name = name
      · by_cases available : head.available space = true
        · simp only [resolve, same, ↓reduceIte, available]
          constructor
          · intro equal
            cases equal
            exact .here same available
          · intro resolution
            cases resolution with
            | here => rfl
            | there different => exact (different same).elim
        · have disabled : head.available space = false := Bool.eq_false_iff.mpr available
          constructor
          · intro resolved
            simp [resolve, same, disabled] at resolved
          · intro resolution
            cases resolution with
            | here _ enabled => simp [disabled] at enabled
            | there different => exact (different same).elim
      · simp only [resolve, same, ite_false]
        constructor
        · intro result
          exact .there same (ih.mp result)
        · intro resolution
          cases resolution with
          | here equal => exact (same equal).elim
          | there _ found => exact ih.mpr found

theorem Resolves.mem {env : List Binding} {name : String} {space : Space}
    {binding : Binding} (resolution : Resolves env name space binding) :
    binding ∈ env := by
  induction resolution with
  | here => exact List.mem_cons_self
  | there _ _ ih => exact List.mem_cons_of_mem _ ih

theorem Resolves.name {env : List Binding} {name : String} {space : Space}
    {binding : Binding} (resolution : Resolves env name space binding) :
    binding.name = name := by
  induction resolution with
  | here same => exact same
  | there _ _ ih => exact ih

theorem Resolves.available {env : List Binding} {name : String} {space : Space}
    {binding : Binding} (resolution : Resolves env name space binding) :
    binding.available space = true := by
  induction resolution with
  | here _ available => exact available
  | there _ _ ih => exact ih

/-- Declarative import conditions, stated without calling the checker. -/
structure LawfulImports (allowed : List Origin) (imports : List TypeScript.Import) : Prop where
  unique : ((ofImports imports).map (·.name)).Nodup
  legal : ∀ binding ∈ ofImports imports, TypeScript.targetIdentifier binding.name = true
  permitted : ∀ binding ∈ ofImports imports, binding.origin ∈ allowed

theorem lawfulImports_iff (allowed : List Origin) (imports : List TypeScript.Import) :
    lawfulImports allowed imports = true ↔ LawfulImports allowed imports := by
  simp only [lawfulImports, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨unique, entries⟩
    exact ⟨unique, fun binding mem => (entries binding mem).1,
      fun binding mem => (entries binding mem).2⟩
  · intro admitted
    exact ⟨admitted.unique, fun binding mem =>
      ⟨admitted.legal binding mem, admitted.permitted binding mem⟩⟩

end Effect4.Codegen.Bindings
