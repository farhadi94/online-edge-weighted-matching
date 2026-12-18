import Mathlib
set_option autoImplicit false

namespace UL

/-- Claim A.1.1 (paper p.34). Exactly the paper's statement, as a Prop. -/
def S_clm_a1_fixed_cuts : Prop :=
  ∀ (h H_minus H l m U V α β : ℝ),
    0 ≤ h → h ≤ H_minus → H_minus ≤ H →
    0 ≤ l → 0 ≤ m → 0 ≤ U → 0 ≤ V → 0 ≤ α → 0 ≤ β →
    let M : ℝ := 66 / 100
    let D : ℕ → ℝ → ℝ := fun k t =>
      if k = 0 then 0
      else min (1 - t)
        (min ((k : ℝ) * h + U - max (t - h) 0) ((k : ℝ) * H + V - max (t - H) 0))
    let r : ℕ → ℝ → ℝ := fun k t => D k t - D (k - 1) t
    let cuts : Set ℝ :=
      {x ∈ Set.Ioo (0 : ℝ) M |
        x = h ∨ x = H_minus ∨ x = H ∨
        x = 2 / 100 ∨ x = 5 / 100 ∨ x = 8 / 100 ∨
        ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) * h < 1 ∧
          (x = 1 - (k : ℝ) * h - U ∨
           x = 1 - (k : ℝ) * H - V ∨
           x = ((k : ℝ) + 1) * h + U - (k : ℝ) * H - V)}
    (∀ k : ℕ, 1 ≤ k → 1 ≤ (k : ℝ) * h → ∀ t ∈ Set.Ioc (0 : ℝ) M,
      1 - t < (k : ℝ) * h + U - max (t - h) 0 ∧
      1 - t < (k : ℝ) * H + V - max (t - H) 0) ∧
    (∃ (n : ℕ) (pts : Fin (n + 1) → ℝ),
      StrictMono pts ∧ pts 0 = 0 ∧ pts (Fin.last n) = M ∧
      (∀ x : ℝ, x ∈ cuts ↔ ∃ i : Fin (n + 1), 0 < (i : ℕ) ∧ (i : ℕ) < n ∧ pts i = x)) ∧
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ M → Disjoint (Set.Ioo a b) cuts →
      (b ≤ 2 / 100 ∨ (2 / 100 ≤ a ∧ b ≤ 5 / 100) ∨
        (5 / 100 ≤ a ∧ b ≤ 8 / 100) ∨ 8 / 100 ≤ a) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ t₁ ∈ Set.Ioo a b, ∀ t₂ ∈ Set.Ioo a b,
        (D k t₁ = 1 - t₁ ↔ D k t₂ = 1 - t₂) ∧
        (D k t₁ = (k : ℝ) * h + U - max (t₁ - h) 0 ↔
          D k t₂ = (k : ℝ) * h + U - max (t₂ - h) 0) ∧
        (D k t₁ = (k : ℝ) * H + V - max (t₁ - H) 0 ↔
          D k t₂ = (k : ℝ) * H + V - max (t₂ - H) 0)) ∧
      ((b ≤ h ∧
          (∀ k : ℕ, 1 ≤ k → ∀ t ∈ Set.Icc a b,
            (k : ℝ) * h + U - max (t - h) 0 = (k : ℝ) * h + U ∧
            (k : ℝ) * H + V - max (t - H) 0 = (k : ℝ) * H + V)) ∨
        ((h ≤ a ∧ b ≤ H) ∧
          (∀ k : ℕ, 1 ≤ k → ∀ t ∈ Set.Icc a b,
            (k : ℝ) * h + U - max (t - h) 0 = ((k : ℝ) + 1) * h + U - t ∧
            (k : ℝ) * H + V - max (t - H) 0 = (k : ℝ) * H + V)) ∨
        (H ≤ a ∧
          (∀ k : ℕ, 1 ≤ k → ∀ t ∈ Set.Icc a b,
            (k : ℝ) * h + U - max (t - h) 0 = ((k : ℝ) + 1) * h + U - t ∧
            (k : ℝ) * H + V - max (t - H) 0 = ((k : ℝ) + 1) * H + V - t))) ∧
      (∃ kstar : ℕ, 1 ≤ kstar ∧
        (∀ k : ℕ, k < kstar → ∃ c : ℝ, ∀ t ∈ Set.Icc a b, D k t = c) ∧
        (∀ k : ℕ, kstar ≤ k → ∃ c : ℝ, ∀ t ∈ Set.Icc a b, D k t = c - t)) ∧
      (∃ k₁ : ℕ, 1 ≤ k₁ ∧
        (∃ c₀ : ℝ, ∀ t ∈ Set.Icc a b, r k₁ t = c₀ - t) ∧
        (∀ k : ℕ, 1 ≤ k → ((∃ c₀ : ℝ, ∀ t ∈ Set.Icc a b, r k t = c₀ - t) ↔ k = k₁)) ∧
        (∀ k : ℕ, 1 ≤ k → k ≠ k₁ → ∃ c : ℝ, ∀ t ∈ Set.Icc a b, r k t = c)))

end UL
