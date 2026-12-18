import Mathlib
import UL.Stmt.clm_a4_locating_rounded_lists
set_option autoImplicit false

namespace UL

theorem W_clm_a4_locating_rounded_lists :
    ∃ m : ℕ, ∃ a₀ : ℝ, ∃ a₁ : ℝ, ∃ d₁ : ℝ, ∃ g : ℝ, ∃ ν : ℝ, ∃ wbar : ℝ,
      ∃ H_min : ℝ, ∃ H_max : ℝ, ∃ HV_min : ℝ, ∃ HV_max : ℝ,
      ∃ α : ℝ × ℝ → ℝ, ∃ β : ℝ × ℝ → ℝ,
      (ClmA4LocatingRoundedLists.isGridMult (ClmA4LocatingRoundedLists.omega m) a₀) ∧
      (ClmA4LocatingRoundedLists.isGridMult (ClmA4LocatingRoundedLists.omega m) a₁) ∧
      (0 ≤ a₀) ∧
      (0 ≤ a₁) ∧
      (d₁ = 0 ∨ d₁ = ClmA4LocatingRoundedLists.omega m) ∧
      (0 < g) ∧
      (g < 1) ∧
      (0 ≤ ν) ∧
      (ν < wbar) ∧
      (wbar < 1 + ν) ∧
      (0 ≤ H_min) ∧
      (H_min ≤ H_max) ∧
      (0 ≤ HV_min) ∧
      (HV_min ≤ HV_max) ∧
      (ClmA4LocatingRoundedLists.isAffine2 α) ∧
      (ClmA4LocatingRoundedLists.isAffine2 β) ∧
      (∀ (n₀ n₁ : ℝ),
        a₀ ≤ n₀ →
        n₀ ≤ a₀ + ClmA4LocatingRoundedLists.omega m →
        a₁ ≤ n₁ →
        n₁ ≤ a₁ + d₁ →
        0 < (1 + ν) * g * n₀ + (1 - g) * n₁ ∧
        0 ≤ α (ClmA4LocatingRoundedLists.rectH g ν wbar n₀ n₁,
                 ClmA4LocatingRoundedLists.rectU g ν wbar n₀ n₁) ∧
        0 ≤ β (ClmA4LocatingRoundedLists.rectH g ν wbar n₀ n₁,
                 ClmA4LocatingRoundedLists.rectU g ν wbar n₀ n₁)) := by
  refine ⟨0, 6, 2, 1, 23 / 100, 23 / 100, 28 / 100, 0, 1, 0, 2, (fun _ => 0), (fun _ => 0), ?_⟩
  refine ⟨⟨6, by norm_num [ClmA4LocatingRoundedLists.omega]⟩,
    ⟨2, by norm_num [ClmA4LocatingRoundedLists.omega]⟩,
    by norm_num, by norm_num,
    Or.inr (by norm_num [ClmA4LocatingRoundedLists.omega]),
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨0, 0, 0, fun _ => by ring⟩, ⟨0, 0, 0, fun _ => by ring⟩, ?_⟩
  intro n₀ n₁ hn₀ _ hn₁ _
  exact ⟨by linarith, le_rfl, le_rfl⟩

end UL
