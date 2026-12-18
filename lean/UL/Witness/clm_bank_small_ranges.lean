import Mathlib
import UL.Stmt.clm_bank_small_ranges
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_clm_bank_small_ranges`. -/
theorem W_clm_bank_small_ranges.{u_1} :
    ∃ ι : Type u_1, ∃ _ : Fintype ι, ∃ d : ι → ℝ,
      (d ∈ stdSimplex ℝ ι) ∧
      (28 / 100 ≤ UL.psi d (9 / 100)) ∧
      (∀ (j : ι), d j ≤ UL.sec7M) := by
  refine ⟨ULift.{u_1} (Fin 2), inferInstance, fun _ => (1 / 2 : ℝ), ?_, ?_, ?_⟩
  · refine ⟨fun _ => by norm_num, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_ulift, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  · unfold psi totalExcess
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_ulift, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  · intro _
    unfold sec7M sec7MQ
    norm_num

end UL
