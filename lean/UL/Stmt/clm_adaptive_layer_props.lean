import Mathlib
import UL.Def.def_excess_ac
import UL.Def.def_adaptive_layer
import UL.Def.def_sec7_constants
set_option autoImplicit false

namespace UL

/-- Properties of moving-threshold layer parameters (paper p.24). Exactly the paper's statement, as a Prop. -/
def S_clm_adaptive_layer_props : Prop :=
  ∀ {ι : Type*} [Fintype ι] (d : ι → ℝ),
    d ∈ stdSimplex ℝ ι →
    (∀ j : ι, d j ≤ sec7M) →
    ∀ (tr : LayerTriple),
      tr.Valid →
      tr.g * sec7M < 1 - sec7M →
      let H : ℝ := layerH tr d
      let h : ℝ := layerLowerH tr d
      let U : ℝ := layerU tr d
      let n₀ : ℝ := layerN0 tr d
      let n₁ : ℝ := layerN1 tr d
      (∃! H' : ℝ, IsLayerThreshold tr d H') ∧
        ContinuousOn (layerH tr) {d' : ι → ℝ | d' ∈ stdSimplex ℝ ι ∧ ∀ j : ι, d' j ≤ sec7M} ∧
        0 < totalExcess d H ∧
        H < sec7M ∧
        n₀ = ∑ j : ι, layerDelta0 h (d j) ∧
        n₁ = ∑ j : ι, layerDelta1 h H (d j) ∧
        (Int.ceil n₁ : ℝ) ≤ n₀ ∧
        1 ≤ n₁ ∧
        2 ≤ n₀ ∧
        H = (1 + tr.ν - tr.wbar) / ((1 + tr.ν) * tr.g * n₀ + (1 - tr.g) * n₁) ∧
        U = 1 - tr.g * H * n₀

end UL
