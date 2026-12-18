import Mathlib
set_option autoImplicit false

namespace UL

/-- Claim A.4.3 (paper p.36). Exactly the paper's statement, as a Prop. -/
def S_clm_a4_fee_inequality : Prop :=
  ∀ (M t₀ t₁ : ℝ)
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁ : t₁ ≤ M)
    (n : ℕ) (r_i r_k : ℝ → Fin n → ℝ)
    (hr_i : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ l : Fin n,
      r_i ((1 - lam) * t₀ + lam * t₁) l = (1 - lam) * r_i t₀ l + lam * r_i t₁ l)
    (hr_k : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ l : Fin n,
      r_k ((1 - lam) * t₀ + lam * t₁) l = (1 - lam) * r_k t₀ l + lam * r_k t₁ l)
    (p_i p_k : ℝ → ℝ)
    (hp_i : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      p_i ((1 - lam) * t₀ + lam * t₁) = (1 - lam) * p_i t₀ + lam * p_i t₁)
    (hp_k : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      p_k ((1 - lam) * t₀ + lam * t₁) = (1 - lam) * p_k t₀ + lam * p_k t₁)
    (hpi_mem : ∀ t ∈ Set.Icc t₀ t₁, p_i t ∈ Set.Icc (0 : ℝ) (t / M))
    (hpk_mem : ∀ t ∈ Set.Icc t₀ t₁, p_k t ∈ Set.Icc (0 : ℝ) (t / M))
    (f_i f_k : ℝ) (hf_i : 0 ≤ f_i) (hf_k : 0 ≤ f_k),
    let d_ik : ℝ → ℝ := fun t => (∑ l : Fin n, |r_i t l - r_k t l|) / 12
    let q_left : ℝ := if t₀ = 0 then |p_i t₁ - p_k t₁| / t₁ else |p_i t₀ - p_k t₀| / t₀
    ConvexOn ℝ (Set.Icc t₀ t₁) d_ik ∧
    (∀ t ∈ Set.Icc t₀ t₁, d_ik t ≤ max (d_ik t₀) (d_ik t₁)) ∧
    (MonotoneOn (fun t => (p_i t - p_k t) / t) (Set.Icc t₀ t₁ ∩ Set.Ioi 0) ∨
      AntitoneOn (fun t => (p_i t - p_k t) / t) (Set.Icc t₀ t₁ ∩ Set.Ioi 0)) ∧
    (t₀ = 0 →
      Filter.Tendsto (fun t => |p_i t - p_k t| / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds q_left)) ∧
    (∀ t ∈ Set.Icc t₀ t₁, 0 < t →
      |p_i t - p_k t| / t ≤ max q_left (|p_i t₁ - p_k t₁| / t₁)) ∧
    (∀ t ∈ Set.Icc t₀ t₁,
      max (1 / 2 : ℝ) (1 - t₁ / M) ≤ max (1 / 2 : ℝ) (1 - t / M)) ∧
    (max (d_ik t₀) (d_ik t₁) * max q_left (|p_i t₁ - p_k t₁| / t₁) ≤
        3 * min f_i f_k * max (1 / 2 : ℝ) (1 - t₁ / M) →
      ∀ t ∈ Set.Icc t₀ t₁, 0 < t →
        d_ik t * |p_i t / t - p_k t / t| ≤
          3 * min f_i f_k * max (1 / 2 : ℝ) (1 - t / M))

end UL
