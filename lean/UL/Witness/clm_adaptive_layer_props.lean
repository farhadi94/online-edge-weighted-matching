import Mathlib
import UL.Stmt.clm_adaptive_layer_props
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_clm_adaptive_layer_props`. -/
theorem W_clm_adaptive_layer_props.{u_1} :
    ∃ ι : Type u_1, ∃ _ : Fintype ι, ∃ d : ι → ℝ, ∃ tr : LayerTriple,
      d ∈ stdSimplex ℝ ι ∧
      (∀ j : ι, d j ≤ sec7M) ∧
      tr.Valid ∧
      tr.g * sec7M < 1 - sec7M := by
  refine ⟨ULift.{u_1} (Fin 2), inferInstance, fun _ => (1 / 2 : ℝ), bankTriple, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ => by norm_num, ?_⟩
    rw [Fintype.sum_equiv Equiv.ulift _ (fun _ => (1 / 2 : ℝ)) (fun _ => rfl)]
    norm_num
  · intro _
    unfold sec7M sec7MQ
    norm_num
  · unfold LayerTriple.Valid bankTriple
    norm_num
  · unfold bankTriple sec7M sec7MQ
    norm_num

end UL
