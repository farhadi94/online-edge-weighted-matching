import Mathlib
import UL.Stmt.clm_b2_predecessor_paths
set_option autoImplicit false

namespace UL

theorem W_clm_b2_predecessor_paths :
    ∃ t_lo : ℝ, ∃ t_hi : ℝ, ∃ κ : ℝ, ∃ η : ℝ, ∃ a_hat : ℝ,
      0 ≤ t_lo ∧
      t_lo < t_hi ∧
      t_hi ≤ ClmB2PredecessorPaths.M ∧
      0 ≤ κ ∧
      κ ≤ 1 ∧
      0 ≤ η ∧
      0 ≤ a_hat ∧
      a_hat ≤ 1 / 2 ∧
      (0 < η → η * t_hi < a_hat * (1 - t_hi)) ∧
      (0 < a_hat → a_hat ≤ 1 - ClmB2PredecessorPaths.M / (1 - t_hi)) ∧
      (∃ n : ℤ, a_hat = (n : ℝ) / (10 : ℝ) ^ 10) := by
  refine ⟨0, 2 / 100, 63 / 100, 60 / 100, 32 / 100, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num [ClmB2PredecessorPaths.M],
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ => by norm_num, fun _ => by norm_num [ClmB2PredecessorPaths.M],
    ⟨3200000000, by norm_num⟩⟩

end UL
