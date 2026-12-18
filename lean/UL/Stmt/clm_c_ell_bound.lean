import Mathlib
set_option autoImplicit false

namespace UL

/-- Claim C.7 (paper p.40). Exactly the paper's statement, as a Prop. -/
def S_clm_c_ell_bound : Prop :=
  ∀ (q : ℝ), 0 ≤ q →
    let D : ℤ := 2 ^ 44
    let v : ℤ := (List.range' 1 28).reverse.foldl (fun v j => D + ⌊(v : ℝ) * q / (j : ℝ)⌋) D
    1 - Real.exp (-q) ≥ 1 - (⌈(D : ℝ) ^ 2 / (v : ℝ)⌉ : ℝ) / (D : ℝ)

end UL
