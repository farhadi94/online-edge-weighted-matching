import UL.Stmt.clm_e3
import UL.Stmt.clm_e3_hi
set_option autoImplicit false

namespace UL

/-- (E3) at `γ = 0.60001`: the test is unmarked (`σ = 0`), so it does not involve `γ` at all and
(E3) at `0.6` gives it at every target. -/
theorem P_clm_e3_hi.{u} (h_clm_e3 : S_clm_e3.{u}) : S_clm_e3_hi.{u} := by
  intro V _ _ d hd hdM i hi t b q hq X hX ν hν B hB
  have h := h_clm_e3 d hd hdM i hi q hq X hX ν hν B hB
  simpa only [lawTestValueWithGamma, testValueFromExpWithGamma, zero_mul] using h

end UL
