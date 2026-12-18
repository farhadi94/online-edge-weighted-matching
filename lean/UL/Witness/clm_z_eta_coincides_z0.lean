import UL.Stmt.clm_z_eta_coincides_z0
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_clm_z_eta_coincides_z0`. -/
theorem W_clm_z_eta_coincides_z0 :
    ∃ t : ℝ, 0 < t ∧ t ≤ sec7M := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  unfold sec7M sec7MQ
  norm_num

end UL
