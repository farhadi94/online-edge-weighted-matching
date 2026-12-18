import Mathlib
set_option autoImplicit false

namespace UL

/-- Claim B.3 (paper p.39). Exactly the paper's statement, as a Prop. -/
def S_clm_appb_overlap_affine : Prop :=
  ∀ (x₀ x₁ : ℝ) (f : ℝ → ℝ) (g₁ g₂ : ℝ →ᵃ[ℝ] ℝ) (a b c d : ℝ),
    x₀ < x₁ →
    g₁ x₀ = a →
    g₁ x₁ = b →
    g₂ x₀ = c →
    g₂ x₁ = d →
    (∀ x ∈ Set.Icc x₀ x₁, g₁ x ≤ f x) →
    (∀ x ∈ Set.Icc x₀ x₁, g₂ x ≤ f x) →
    a < 0 →
    0 ≤ b →
    d < 0 →
    0 ≤ c →
    b * c ≥ a * d →
    ∀ x ∈ Set.Icc x₀ x₁, 0 ≤ f x

end UL
