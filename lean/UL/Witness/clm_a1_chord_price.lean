import UL.Stmt.clm_a1_chord_price
set_option autoImplicit false

namespace UL

theorem W_clm_a1_chord_price :
    ∃ h : ℝ, ∃ H_minus : ℝ, ∃ H : ℝ, ∃ l : ℝ, ∃ m : ℝ,
      ∃ U : ℝ, ∃ V : ℝ, ∃ α : ℝ, ∃ β : ℝ,
        (0 ≤ h) ∧ (h ≤ H_minus) ∧ (H_minus ≤ H) ∧
        (0 ≤ l) ∧ (0 ≤ m) ∧ (0 ≤ U) ∧ (0 ≤ V) ∧ (0 ≤ α) ∧ (0 ≤ β) :=
  ⟨1 / 10, 1 / 5, 1 / 5, 0, 0, 1 / 2, 1 / 2, 1 / 2, 0,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

end UL
