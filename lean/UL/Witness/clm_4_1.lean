import UL.Stmt.clm_4_1
set_option autoImplicit false

namespace UL

theorem W_clm_4_1 :
    ∃ t : ℝ, ∃ x : ℝ, ∃ η : ℝ,
      0 < t ∧ t ≤ 1 ∧ 0 ≤ x ∧ x + t ≤ 1 ∧ ValidSmoothingParam t η := by
  refine ⟨1 / 2, 1 / 4, 1 / 2, ?_⟩
  norm_num [ValidSmoothingParam]

end UL
