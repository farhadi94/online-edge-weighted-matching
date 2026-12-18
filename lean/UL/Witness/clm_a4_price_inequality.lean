import UL.Stmt.clm_a4_price_inequality
set_option autoImplicit false

namespace UL

theorem W_clm_a4_price_inequality :
    ∃ g : ℝ, ∃ ν : ℝ, ∃ wbar : ℝ, ∃ c : Fin 4, ∃ i₀ : ℝ, ∃ i₁ : ℝ, ∃ k₀ : ℝ, ∃ k₁ : ℝ,
      ∃ t₀ : ℝ, ∃ t₁ : ℝ, ∃ L : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ, ∃ pᵢ : ℝ →ᵃ[ℝ] ℝ, ∃ pₖ : ℝ →ᵃ[ℝ] ℝ,
      (0 < g) ∧ (g < 1) ∧ (0 ≤ ν) ∧ (ν < wbar) ∧ (wbar < 1 + ν) ∧
      (1 ≤ i₀) ∧ (0 ≤ i₁) ∧ (1 ≤ k₀) ∧ (0 ≤ k₁) ∧ (0 ≤ t₀) ∧ (t₀ < t₁) ∧
      (t₀ = 0 → c = 0 ∧ pᵢ 0 = 0 ∧ pₖ 0 = 0) := by
  refine ⟨(23 : ℝ) / 100, (23 : ℝ) / 100, (28 : ℝ) / 100, 0, 6, 1, 6, 1, 0, (1 : ℝ) / 100,
    AffineMap.const ℝ (ℝ × ℝ) (0, 0), AffineMap.const ℝ ℝ 0, AffineMap.const ℝ ℝ 0, ?_⟩
  norm_num

end UL
