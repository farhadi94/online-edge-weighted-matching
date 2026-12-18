import UL.Stmt.clm_price_curve_sum
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_clm_price_curve_sum`. -/
theorem W_clm_price_curve_sum.{u_1} :
    ∃ ι : Type u_1, ∃ _ : Fintype ι, ∃ d : ι → ℝ,
      d ∈ stdSimplex ℝ ι := by
  refine ⟨PUnit.{u_1 + 1}, inferInstance, fun _ => 1, ?_⟩
  exact ⟨fun _ => zero_le_one, by simp⟩

end UL
