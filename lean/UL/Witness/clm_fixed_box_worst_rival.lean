import Mathlib
import UL.Stmt.clm_fixed_box_worst_rival
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_clm_fixed_box_worst_rival`. -/
theorem W_clm_fixed_box_worst_rival.{u_1} :
    ∃ ι : Type u_1, ∃ _ : Fintype ι, ∃ _ : DecidableEq ι,
      ∃ box : FixedBox, ∃ d : ι → ℝ, ∃ i : ι,
        box.Valid ∧ 0 < box.h ∧ d ∈ box.region ι ∧ 0 < d i := by
  refine ⟨ULift.{u_1} (Fin 2), inferInstance, inferInstance,
    ⟨1 / 10, 1 / 10, 1 / 10, 0, 0, 1, 1, 0, 0⟩,
    fun _ => (1 / 2 : ℝ), ULift.up 0, ?_, ?_, ?_, ?_⟩
  · norm_num [FixedBox.Valid]
  · norm_num
  · refine ⟨⟨fun _ => by norm_num, ?_⟩, fun _ => ?_, ?_, ?_, ?_, fun h => ?_⟩
    · rw [Fintype.sum_equiv Equiv.ulift _ (fun _ => (1 / 2 : ℝ)) (fun _ => rfl)]
      norm_num
    · norm_num [sec7M, sec7MQ]
    · exact Finset.sum_nonneg fun _ _ => le_max_right _ 0
    · unfold totalExcess
      rw [Fintype.sum_equiv Equiv.ulift _ (fun _ => max ((1 / 2 : ℝ) - 1 / 10) 0) (fun _ => rfl)]
      norm_num
    · unfold totalExcess
      rw [Fintype.sum_equiv Equiv.ulift _ (fun _ => max ((1 / 2 : ℝ) - 1 / 10) 0) (fun _ => rfl)]
      norm_num
    · norm_num at h
  · norm_num

end UL
