import Mathlib
set_option autoImplicit false

namespace UL

/-- Claim C.1 (paper p.39). Exactly the paper's statement, as a Prop. -/
def S_clm_c_taylor_18 : Prop :=
  ∀ (q : ℝ) (hq : 0 ≤ q),
    1 - (∑ k ∈ Finset.range 19, q ^ k / (Nat.factorial k : ℝ))⁻¹ ≤ 1 - Real.exp (-q)

end UL
