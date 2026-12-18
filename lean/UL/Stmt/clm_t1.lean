import Mathlib
set_option autoImplicit false

namespace UL

section
open MeasureTheory
open scoped ProbabilityTheory

/-- (T1) (paper p.7). Exactly the paper's statement, as a Prop. -/
def S_clm_t1 : Prop :=
  ∀ (I : Set ℝ) (f : ℝ → ℝ) (hf : ConvexOn ℝ I f),
    ConvexOn ℝ {p : ℝ × ℝ | 0 < p.1 ∧ p.2 / p.1 ∈ I} (fun p => p.1 * f (p.2 / p.1)) ∧
    (Set.Icc (0 : ℝ) 1 ⊆ I →
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P]
        (A : Set Ω), MeasurableSet A →
        ∀ (G G' : MeasurableSpace Ω), G ≤ G' → G' ≤ mΩ →
          ∫ ω, f ((P⟦A | G⟧) ω) ∂P ≤ ∫ ω, f ((P⟦A | G'⟧) ω) ∂P)

end

end UL
