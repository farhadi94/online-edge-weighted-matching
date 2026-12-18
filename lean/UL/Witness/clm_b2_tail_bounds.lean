import UL.Stmt.clm_b2_tail_bounds
set_option autoImplicit false

namespace UL

theorem W_clm_b2_tail_bounds :
    ∃ M : ℝ, ∃ t : ℝ, ∃ a_hat : ℝ, ∃ m : ℕ, ∃ d : Fin m → ℝ, ∃ B : Option (Fin m),
      ∃ θ : ℝ, ∃ e : Bool,
        (0 ≤ t) ∧ (t < 1) ∧ (∀ (j : Fin m), 0 ≤ d j) ∧ (∀ (j : Fin m), d j ≤ M) ∧
        (∑ j, d j = 1 - t) ∧ (0 ≤ a_hat) ∧
        (0 < a_hat → a_hat ≤ 1 - M / (1 - t) ∧ a_hat ≤ 1 / 2) ∧ (0 ≤ θ) ∧ (θ ≤ 1) := by
  refine ⟨66 / 100, 1 / 10, 25 / 100, 2, ![5 / 10, 4 / 10], some 0, 3 / 10, false, ?_⟩
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, by norm_num, ?_, by norm_num, by norm_num⟩
  · intro j
    fin_cases j <;> norm_num
  · intro j
    fin_cases j <;> norm_num
  · simp [Fin.sum_univ_two]
    norm_num
  · intro _
    constructor <;> norm_num

end UL
