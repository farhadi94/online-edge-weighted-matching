import UL.Stmt.clm_excess_ac_props
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_clm_excess_ac_props`. -/
theorem W_clm_excess_ac_props.{u_1} :
    ∃ ι : Type u_1, ∃ _ : Fintype ι, ∃ d : ι → ℝ, ∃ c : ℝ,
      d ∈ stdSimplex ℝ ι ∧ 0 ≤ c := by
  refine ⟨PUnit.{u_1 + 1}, inferInstance, fun _ => 1, 1 / 2, ?_, by norm_num⟩
  exact ⟨fun _ => zero_le_one, by simp⟩

end UL
