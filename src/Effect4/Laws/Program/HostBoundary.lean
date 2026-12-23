import Effect4.Program.HostBoundary

/-! Proof graph for the boundary classifications and the Resource model's existing
terminal observation. No theorem in this file certifies a JavaScript binding or proves
allocation-aware machine/host refinement; that connection is S6b-2's obligation. -/

set_option autoImplicit false

namespace Effect4.Program

open Effect4 Effect4.Machine

namespace Profile.Choice

theorem lawful : LawfulHostSpec Scalar.profile spec where
  rep_scalar_bound := Scalar.lawful.rep_scalar_bound
  step_retains := by
    rintro row request before completion after ⟨_, _, hstep⟩
    rcases hstep with ⟨_, hafter⟩ | ⟨_, hafter⟩
    · exact Or.inl hafter
    · exact Or.inr hafter

end Profile.Choice

end Effect4.Program
