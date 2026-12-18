import Mathlib
import UL.Stmt.clm_c_marked_branches
set_option autoImplicit false

namespace UL

theorem W_clm_c_marked_branches :
    ∃ K : ℕ, ∃ x : ℝ, ∃ t : ℝ, ∃ η : ℝ, ∃ j : ℕ,
      (0 < K) ∧
      (0 ≤ x) ∧
      (0 ≤ t) ∧
      (x + t ≤ 1) ∧
      (∃ n : ℤ, x = (n : ℝ) / ((encE * K : ℕ) : ℝ)) ∧
      (∃ n : ℤ, t = (n : ℝ) / ((encE * K : ℕ) : ℝ)) ∧
      (0 ≤ η) ∧
      (0 < η → ∃ qη : ℕ, 0 < qη ∧ (qη : ℝ) * η = 9) ∧
      (j ≤ meshN) := by
  refine ⟨1, 0, 0, 0, 0, ?_⟩
  exact ⟨Nat.zero_lt_one, le_rfl, le_rfl, by norm_num,
    ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, le_rfl,
    fun h => absurd h (lt_irrefl 0), Nat.zero_le meshN⟩

end UL
