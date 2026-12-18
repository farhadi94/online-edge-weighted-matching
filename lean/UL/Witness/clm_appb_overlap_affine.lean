import UL.Stmt.clm_appb_overlap_affine
set_option autoImplicit false

namespace UL

theorem W_clm_appb_overlap_affine :
    ∃ x₀ : ℝ, ∃ x₁ : ℝ, ∃ f : ℝ → ℝ, ∃ g₁ : ℝ →ᵃ[ℝ] ℝ, ∃ g₂ : ℝ →ᵃ[ℝ] ℝ,
      ∃ a : ℝ, ∃ b : ℝ, ∃ c : ℝ, ∃ d : ℝ, ∃ x : ℝ,
        (x₀ < x₁) ∧
        (g₁ x₀ = a) ∧
        (g₁ x₁ = b) ∧
        (g₂ x₀ = c) ∧
        (g₂ x₁ = d) ∧
        (∀ x ∈ Set.Icc x₀ x₁, g₁ x ≤ f x) ∧
        (∀ x ∈ Set.Icc x₀ x₁, g₂ x ≤ f x) ∧
        (a < 0) ∧
        (0 ≤ b) ∧
        (d < 0) ∧
        (0 ≤ c) ∧
        (b * c ≥ a * d) ∧
        (x ∈ Set.Icc x₀ x₁) := by
  refine ⟨0, 1, fun _ => 2, AffineMap.lineMap (-1) 2, AffineMap.lineMap 2 (-1),
    -1, 2, 2, -1, 1 / 2, ?_⟩
  refine ⟨by norm_num, by simp, by simp, by simp, by simp, ?_, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · intro x hx
    simp only [AffineMap.lineMap_apply_ring]
    linarith [hx.1, hx.2]
  · intro x hx
    simp only [AffineMap.lineMap_apply_ring]
    linarith [hx.1, hx.2]
  · constructor <;> norm_num

end UL
