import Mathlib
import UL.Stmt.clm_c_grid_compression
set_option autoImplicit false

namespace UL

theorem W_clm_c_grid_compression :
    ∃ K : ℕ, ∃ T₀ : ℕ, ∃ T₁ : ℕ, ∃ wFirst₀ : ℕ, ∃ wFirst₁ : ℕ, ∃ u₀ : ℕ, ∃ u₁ : ℕ,
      ∃ firstPred : Bool, ∃ s : ℕ, ∃ s₀ : ℕ, ∃ s₁ : ℕ, ∃ η : ℝ, ∃ c : ℝ,
      ∃ sᵣ : Fin 2 → ℝ, ∃ F : Fin 2 → Fin 4 → Bool → ℝ → ℝ,
      ∃ G : Fin 2 → Fin 4 → Bool → ℝ → ℝ, ∃ τ : Fin 4, ∃ bit : Bool, ∃ m : ℕ,
        (0 < K) ∧
        (T₀ < T₁) ∧
        (T₁ ≤ encE) ∧
        (wFirst₀ + u₀ = K * (encE - T₀)) ∧
        (wFirst₁ + u₁ = K * (encE - T₁)) ∧
        ((T₁ : ℤ) - (T₀ : ℤ) ∣ (u₀ : ℤ) - (u₁ : ℤ)) ∧
        (0 < ClmCGridCompression.commonDivisor T₀ T₁ u₀ u₁) ∧
        (s ≤ ClmCGridCompression.commonDivisor T₀ T₁ u₀ u₁) ∧
        (s₀ ≤ s) ∧
        (s ≤ s₁) ∧
        (s₁ ≤ ClmCGridCompression.commonDivisor T₀ T₁ u₀ u₁) ∧
        (s₀ < s₁) ∧
        (0 ≤ η) ∧
        (0 < η → η * ((T₁ : ℝ) / (encE : ℝ)) ≤ 1 - (T₁ : ℝ) / (encE : ℝ)) ∧
        (0 ≤ c) ∧
        (c ≤ 4) ∧
        (∀ r : Fin 2, 0 ≤ sᵣ r ∧ sᵣ r ≤ 1) ∧
        (∀ (j : Fin 2) (τ' : Fin 4) (e : Bool), ∀ u ∈ Set.Icc (0 : ℝ) 1,
          0 ≤ F j τ' e u ∧ F j τ' e u ≤ 1) ∧
        (∀ (j : Fin 2) (τ' : Fin 4) (e : Bool),
          ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (G j τ' e)) ∧
        (∀ (j : Fin 2) (τ' : Fin 4) (e : Bool) (z₁ z₂ : ℝ),
          0 ≤ z₁ → z₁ ≤ z₂ → z₂ ≤ 1 →
          0 ≤ G j τ' e z₂ - G j τ' e z₁ ∧ G j τ' e z₂ - G j τ' e z₁ ≤ z₂ - z₁) ∧
        (∀ (j : Fin 2) (τ' : Fin 4) (e : Bool), ∀ u ∈ Set.Icc (0 : ℝ) 1,
          0 ≤ G j τ' e u ∧ G j τ' e u ≤ 1) ∧
        (m ≤ meshN) := by
  refine ⟨1, 0, 1, encE - 2, encE - 3, 2, 2, true, 1, 0, 2, 0, 0,
    fun _ => 0, fun _ _ _ _ => 0, fun _ _ _ _ => 0, 0, false, 0, ?_⟩
  refine ⟨Nat.zero_lt_one, Nat.zero_lt_one, by decide, by decide, by decide,
    by simp, by decide, by decide, Nat.zero_le 1, by decide, by decide, by decide,
    le_rfl, fun h => absurd h (lt_irrefl 0), le_rfl, by norm_num,
    fun _ => ⟨le_rfl, zero_le_one⟩, fun _ _ _ _ _ => ⟨le_rfl, zero_le_one⟩,
    fun _ _ _ => convexOn_const 0 (convex_Icc 0 1), ?_,
    fun _ _ _ _ _ => ⟨le_rfl, zero_le_one⟩, Nat.zero_le meshN⟩
  intro _ _ _ z₁ z₂ _ hz₁₂ _
  exact ⟨by norm_num, by linarith⟩

end UL
