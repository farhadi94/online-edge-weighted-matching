import Mathlib
import UL.Def.def_4_1
import UL.Def.def_5_2
set_option autoImplicit false

namespace UL

/-- Gain and potential Lipschitz bounds (28) (paper p.27). Exactly the paper's statement, as a Prop. -/
def S_clm_gain_potential_lipschitz : Prop :=
  ∀ (t η : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (hη : ValidSmoothingParam t η)
    (v : ℝ) (hv : v ∈ meshPoints)
    (T : CostTable) (hT : T.Valid) (τ : Fin 4) (e : Fin 2)
    (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) maxExposure)
    (x x1 : ℝ) (hx0 : 0 ≤ x) (hxx1 : x < x1) (hx't : x1 ≤ 1 - t),
    let h₀ : ℝ := 1 - v
    let G_B : ℝ → ℝ := fun u => T.eval τ e q u
    let Z : ℝ → ℝ := fun x₀ => smoothedControl t x₀ η (1 - v)
    let P : ℝ → ℝ := fun x₀ =>
      let v₁ : ℝ := 1 - ((x₀ + t) * (1 - v) - Z x₀) / x₀
      let v₀ : ℝ := 1 - ((1 - (x₀ + t)) * (1 - v)) / (1 - x₀)
      x₀ * G_B v₁ + (1 - x₀) * G_B v₀
    0 ≤ Z x1 - Z x ∧
    Z x1 - Z x ≤ h₀ * (x1 - x) ∧
    |P x1 - P x| ≤ h₀ * (x1 - x)

end UL
