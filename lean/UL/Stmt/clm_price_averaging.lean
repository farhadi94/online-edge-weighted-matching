import Mathlib
import UL.Def.def_prices_allowances
set_option autoImplicit false

namespace UL

/-- Price averaging inequality (25) (paper p.27). Exactly the paper's statement, as a Prop. -/
def S_clm_price_averaging : Prop :=
  ∀ {K : Type*} (s : Finset K) (L : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ))
    (lam p : K → ℝ) (zVec DVec : K → ℝ × ℝ) (z D : ℝ × ℝ) (t : ℝ)
    (hlam_nonneg : ∀ k ∈ s, 0 ≤ lam k)
    (hlam_sum : ∑ k ∈ s, lam k = 1)
    (hz_sum : ∑ k ∈ s, lam k • zVec k = z)
    (hD_sum : ∑ k ∈ s, lam k • DVec k = D)
    (hp_le : ∀ k ∈ s, 0 < lam k → p k ≤ t / sec7M)
    (hprice : ∀ i ∈ s, ∀ k ∈ s, 0 < lam i → 0 < lam k →
      PriceIneq L t (zVec i) (zVec k) (DVec i) (DVec k) (p i) (p k)),
    let pbar : ℝ := avgPrice s lam p
    t + pairDot (L z) D ≤ pbar ∧ pbar ≤ t / sec7M

end UL
