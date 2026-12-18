import Mathlib
import UL.Def.def_sec7_constants
import UL.Def.def_psi
import UL.Def.def_adaptive_layer
set_option autoImplicit false

namespace UL

/-- Coverage of bank and small parameter ranges (paper p.25). Exactly the paper's statement, as a Prop. -/
def S_clm_bank_small_ranges : Prop :=
  ∀ {ι : Type*} [Fintype ι] (d : ι → ℝ),
    d ∈ stdSimplex ℝ ι →
    (28 / 100 : ℝ) ≤ psi d (9 / 100) →
    (∀ j : ι, d j ≤ sec7M) →
    let H : ℝ := layerH bankTriple d
    let n₀ : ℝ := layerN0 bankTriple d
    let H_small : ℝ := layerH smallTriple d
    let n₀_small : ℝ := layerN0 smallTriple d
    (9 / 100 : ℝ) ≤ H ∧
      (n₀ ≤ 6 →
        (23 / 30 : ℝ) * H < H_small ∧
        (115 / 1000 : ℝ) ≤ (23 / 30 : ℝ) * H ∧
        (9 / 100 : ℝ) < (115 / 1000 : ℝ) ∧
        n₀_small ≤ 6)

end UL
