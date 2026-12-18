import Mathlib
import UL.Stmt.clm_b2_averaging_and_mu_test
set_option autoImplicit false

namespace UL

theorem W_clm_b2_averaging_and_mu_test :
    ∃ M : ℝ, ∃ t₁ : ℝ, ∃ a_hat : ℝ,
      (0 ≤ M) ∧
      (M < 1) ∧
      (0 ≤ t₁) ∧
      (t₁ ≤ M) ∧
      (0 ≤ a_hat) ∧
      (0 < a_hat → a_hat ≤ 1 - M / (1 - t₁) ∧ a_hat ≤ 1 / 2) := by
  refine ⟨66 / 100, 2 / 100, 32 / 100, ?_⟩
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ => ⟨by norm_num, by norm_num⟩⟩

end UL
