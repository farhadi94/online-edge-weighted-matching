import Mathlib
import UL.Def.def_excess_ac
import UL.Def.def_price_curve
set_option autoImplicit false

namespace UL

/-- Price curve budget balance (paper p.23). Exactly the paper's statement, as a Prop. -/
def S_clm_price_curve_sum : Prop :=
  ∀ {ι : Type*} [Fintype ι] (d : ι → ℝ),
    d ∈ stdSimplex ℝ ι →
    (∀ (c l : ℝ), 0 ≤ c → l ≤ totalExcess d c →
      ∑ j : ι, (max (d j - c) 0 - l * d j) = totalExcess d c - l ∧
      0 ≤ totalExcess d c - l) ∧
    (∀ {κ : Type*} [Fintype κ] (α c l : κ → ℝ),
      ValidPriceCurve α c →
      (∀ k : κ, l k ≤ totalExcess d (c k)) →
      ∑ j : ι, d j ≤ ∑ j : ι, priceCurve α c l (d j) ∧ ∑ j : ι, d j = 1)

end UL
