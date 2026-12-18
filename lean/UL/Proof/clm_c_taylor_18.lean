import UL.Stmt.clm_c_taylor_18
set_option autoImplicit false

namespace UL

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_c_taylor_18 : S_clm_c_taylor_18 := by
  intro q hq
  have hsum_le : ∑ k ∈ Finset.range 19, q ^ k / (Nat.factorial k : ℝ) ≤ Real.exp q :=
    Real.sum_le_exp_of_nonneg hq 19
  have hterm_nonneg : ∀ k ∈ Finset.range 19, 0 ≤ q ^ k / (Nat.factorial k : ℝ) := by
    intro k _
    positivity
  have h1_le : (1 : ℝ) ≤ ∑ k ∈ Finset.range 19, q ^ k / (Nat.factorial k : ℝ) := by
    have h0 : (1 : ℝ) = q ^ 0 / (Nat.factorial 0 : ℝ) := by simp
    rw [h0]
    exact Finset.single_le_sum hterm_nonneg (by decide : 0 ∈ Finset.range 19)
  have hsum_pos : 0 < ∑ k ∈ Finset.range 19, q ^ k / (Nat.factorial k : ℝ) := by
    linarith
  have hinv : (Real.exp q)⁻¹ ≤ (∑ k ∈ Finset.range 19, q ^ k / (Nat.factorial k : ℝ))⁻¹ :=
    inv_anti₀ hsum_pos hsum_le
  rw [← Real.exp_neg q] at hinv
  linarith

end UL
