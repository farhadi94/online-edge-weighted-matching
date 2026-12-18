import Mathlib
import UL.Stmt.clm_count_region_props
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_clm_count_region_props`. -/
theorem W_clm_count_region_props :
    ∃ tr : LayerTriple, ∃ reg : CountRegion,
      (reg.n0Lo ≤ reg.n0Hi) ∧ (reg.n1Lo ≤ reg.n1Hi) ∧ (reg.PosDenom tr) := by
  refine ⟨smallTriple, ⟨2, 3, 2, 2, 0, 0⟩, by norm_num, by norm_num, ?_⟩
  rintro ⟨n₀, n₁⟩ ⟨⟨hn0Lo, _⟩, ⟨hn1Lo, _⟩⟩
  unfold countRegionDenom smallTriple
  dsimp only
  linarith

end UL
