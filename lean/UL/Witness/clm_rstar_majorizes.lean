import Mathlib
import UL.Stmt.clm_rstar_majorizes
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_clm_rstar_majorizes`. -/
theorem W_clm_rstar_majorizes.{u_1} :
    ∃ ι : Type u_1, ∃ _ : Fintype ι, ∃ _ : DecidableEq ι,
      ∃ tr : LayerTriple, ∃ d : ι → ℝ, ∃ i : ι,
        tr.Valid ∧ d ∈ stdSimplex ℝ ι ∧ 0 < d i := by
  refine ⟨ULift.{u_1} (Fin 2), inferInstance, inferInstance, bankTriple,
    fun _ => (1 / 2 : ℝ), ULift.up 0, ?_, ?_, by norm_num⟩
  · unfold LayerTriple.Valid bankTriple
    norm_num
  · refine ⟨fun _ => by norm_num, ?_⟩
    rw [Fintype.sum_equiv Equiv.ulift _ (fun _ => (1 / 2 : ℝ)) (fun _ => rfl)]
    norm_num

end UL
