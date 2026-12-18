import Mathlib
import UL.Def.def_adaptive_layer
import UL.Def.def_count_region
set_option autoImplicit false

namespace UL

/-- Count region corner nonnegativity and budget balance (paper p.25). Exactly the paper's statement, as a Prop. -/
def S_clm_count_region_props : Prop :=
  ∀ (tr : LayerTriple) (reg : CountRegion),
    reg.n0Lo ≤ reg.n0Hi →
    reg.n1Lo ≤ reg.n1Hi →
    reg.PosDenom tr →
    ((∃ Φα Φβ : (ℝ × ℝ) →ᵃ[ℝ] ℝ,
        ∀ p ∈ reg.rect,
          Φα p = countRegionDenom tr p.1 p.2 * reg.alpha (countRegionZ tr p.1 p.2) ∧
          Φβ p = countRegionDenom tr p.1 p.2 * reg.beta (countRegionZ tr p.1 p.2)) ∧
      ((∀ p ∈ ({reg.n0Lo, reg.n0Hi} ×ˢ {reg.n1Lo, reg.n1Hi} : Set (ℝ × ℝ)),
          0 ≤ reg.alpha (countRegionZ tr p.1 p.2) ∧
          0 ≤ reg.beta (countRegionZ tr p.1 p.2)) →
        reg.Nonneg tr)) ∧
    (tr.Valid →
      reg.Nonneg tr →
      ∀ {ι : Type*} [Fintype ι] (d : ι → ℝ),
        d ∈ stdSimplex ℝ ι →
        (layerN0 tr d, layerN1 tr d) ∈ reg.rect →
        1 ≤ ∑ j : ι, reg.priceCurve tr (layerH tr d, layerU tr d) (d j))

end UL
