import Mathlib
set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace UL

/-- [Hoe63] (paper p.43). Exactly the paper's statement, as a Prop. -/
def S_cit_hoe63 : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ}, 0 < r → ∀ {X : Fin r → Ω → ℝ},
    (∀ k, AEMeasurable (X k) P) →
    iIndepFun X P →
    (∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) →
    ∀ {u : ℝ}, 0 < u →
    let Xbar : Ω → ℝ := fun ω ↦ (1 / (r : ℝ)) * ∑ k, X k ω
    P.real {ω | |Xbar ω - P[Xbar]| > u} ≤ 2 * Real.exp (-2 * (r : ℝ) * u ^ 2)

end UL
