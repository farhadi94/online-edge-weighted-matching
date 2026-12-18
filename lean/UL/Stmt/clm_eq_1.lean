import Mathlib
set_option autoImplicit false

namespace UL

section

open MeasureTheory
open scoped ENNReal

/-- Equation (1) (paper p.6). Exactly the paper's statement, as a Prop. -/
def S_clm_eq_1 : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Ω → ℝ) (hmeas : Measurable R) (hnn : ∀ ω, 0 ≤ R ω),
    (∀ ω, R ω =
      ∫ w in Set.Ioi (0 : ℝ), ({w : ℝ | w ≤ R ω}).indicator (fun _ => (1 : ℝ)) w) ∧
    (∫⁻ ω, ENNReal.ofReal (R ω) ∂P =
      ∫⁻ w in Set.Ioi (0 : ℝ), P {ω | w ≤ R ω})

end

end UL
