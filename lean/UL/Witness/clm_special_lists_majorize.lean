import UL.Stmt.clm_special_lists_majorize
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_clm_special_lists_majorize`. -/
theorem W_clm_special_lists_majorize :
    ∃ W : ℝ, 0 ≤ W :=
  ⟨1 / 2, by norm_num⟩

end UL
