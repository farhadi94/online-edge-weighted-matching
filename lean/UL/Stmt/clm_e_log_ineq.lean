import Mathlib
set_option autoImplicit false

namespace UL

/-- Claim E.4 (paper p.44). Exactly the paper's statement, as a Prop. -/
def S_clm_e_log_ineq : Prop :=
  ∀ u : ℝ, Real.log (1 - u + u ^ 2) ≥ -u - u ^ 2

end UL
