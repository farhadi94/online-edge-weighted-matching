import Mathlib
set_option autoImplicit false

namespace UL

/-- Lemma 7.2 (paper p.22). Exactly the paper's statement, as a Prop. -/
def S_lem_7_2 : Prop :=
  ∀ {ι : Type*} [Fintype ι] [Nonempty ι]
    (δ M : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hM : 0 < M)
    (u : (ι → ℝ) → ι → ℝ),
    (∀ d ∈ stdSimplex ℝ ι, ∀ i, δ * d i ≤ u d i) →
    (∀ d ∈ stdSimplex ℝ ι, ∀ i, M * u d i ≤ d i) →
    (∀ d ∈ stdSimplex ℝ ι, 1 ≤ ∑ i, u d i) →
    IsClosed {r : stdSimplex ℝ ι × stdSimplex ℝ ι |
      ∀ i, δ * (r.1 : ι → ℝ) i ≤ (r.2 : ι → ℝ) i ∧
        (r.2 : ι → ℝ) i ≤ u (r.1 : ι → ℝ) i} →
    ∀ p ∈ stdSimplex ℝ ι, ∃ d ∈ stdSimplex ℝ ι,
      ∀ i, δ * d i ≤ p i ∧ p i ≤ u d i

end UL
