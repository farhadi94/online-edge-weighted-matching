import Mathlib
import UL.Stmt.clm_a4_fee_inequality
set_option autoImplicit false

namespace UL

theorem W_clm_a4_fee_inequality :
    ∃ (M : ℝ) (t₀ : ℝ) (t₁ : ℝ) (n : ℕ)
      (r_i : ℝ → Fin n → ℝ) (r_k : ℝ → Fin n → ℝ)
      (p_i : ℝ → ℝ) (p_k : ℝ → ℝ) (f_i : ℝ) (f_k : ℝ),
      (0 ≤ t₀) ∧ (t₀ < t₁) ∧ (t₁ ≤ M) ∧
      (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ (l : Fin n),
        r_i ((1 - lam) * t₀ + lam * t₁) l = (1 - lam) * r_i t₀ l + lam * r_i t₁ l) ∧
      (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ (l : Fin n),
        r_k ((1 - lam) * t₀ + lam * t₁) l = (1 - lam) * r_k t₀ l + lam * r_k t₁ l) ∧
      (∀ lam ∈ Set.Icc (0 : ℝ) 1,
        p_i ((1 - lam) * t₀ + lam * t₁) = (1 - lam) * p_i t₀ + lam * p_i t₁) ∧
      (∀ lam ∈ Set.Icc (0 : ℝ) 1,
        p_k ((1 - lam) * t₀ + lam * t₁) = (1 - lam) * p_k t₀ + lam * p_k t₁) ∧
      (∀ t ∈ Set.Icc t₀ t₁, p_i t ∈ Set.Icc (0 : ℝ) (t / M)) ∧
      (∀ t ∈ Set.Icc t₀ t₁, p_k t ∈ Set.Icc (0 : ℝ) (t / M)) ∧
      (0 ≤ f_i) ∧ (0 ≤ f_k) := by
  refine ⟨1, 0, 1 / 2, 1, (fun t _ => 1 - t), (fun t _ => (1 - t) / 2),
    (fun t => t), (fun t => t / 2), 1, 1, ?_⟩
  refine ⟨le_rfl, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · intro _ _ _; ring
  · intro _ _ _; ring
  · intro _ _; rfl
  · intro _ _; ring
  · intro t ht; exact ⟨ht.1, by linarith⟩
  · intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.1]⟩

end UL
