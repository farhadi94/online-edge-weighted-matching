import UL.Stmt.lem_8_1
import UL.Stmt.clm_rounded_count_properties
set_option autoImplicit false

namespace UL

section Helpers

open Finset

private lemma sum_affine_pair (S : Finset (ℝ × ℝ)) (w : ℝ × ℝ → ℝ)
    {x₀ x₁ : ℝ}
    (hw1 : ∑ k ∈ S, w k = 1) (hx1 : ∑ k ∈ S, w k * k.1 = x₀)
    (hx2 : ∑ k ∈ S, w k * k.2 = x₁) (c₀ c₁ c₂ : ℝ) :
    ∑ k ∈ S, w k * (c₀ + c₁ * k.1 + c₂ * k.2) = c₀ + c₁ * x₀ + c₂ * x₁ := by
  calc
    ∑ k ∈ S, w k * (c₀ + c₁ * k.1 + c₂ * k.2)
      = ∑ k ∈ S, (w k * c₀ + c₁ * (w k * k.1) + c₂ * (w k * k.2)) := by
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = (∑ k ∈ S, w k * c₀) + (∑ k ∈ S, c₁ * (w k * k.1)) +
          (∑ k ∈ S, c₂ * (w k * k.2)) := by
          simp only [Finset.sum_add_distrib]
    _ = (∑ k ∈ S, w k) * c₀ + c₁ * (∑ k ∈ S, w k * k.1) +
          c₂ * (∑ k ∈ S, w k * k.2) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = c₀ + c₁ * x₀ + c₂ * x₁ := by rw [hw1, hx1, hx2, one_mul]

/-- Any layer-slot occupancy function `roundedPhi l` is affine on every grid interval
`[p * ω, (p + 1) * ω]` when `1 / ω = M_ω` is a positive integer (e.g., a power of 2). -/
private lemma roundedPhi_affine_on_grid_interval (l : ℕ) (hl : 1 ≤ l) {M_ω : ℕ} (hM : 0 < M_ω)
    (p : ℤ) :
    let ω : ℝ := (1 : ℝ) / (M_ω : ℝ)
    ∃ c d : ℝ, ∀ y ∈ Set.Icc ((p : ℝ) * ω) (((p : ℝ) + 1) * ω),
      roundedPhi l y = c * y + d := by
  intro ω
  have hM_pos : (0 : ℝ) < (M_ω : ℝ) := Nat.cast_pos.mpr hM
  have hω_pos : 0 < ω := div_pos zero_lt_one hM_pos
  have hl_ne : l ≠ 0 := Nat.ne_of_gt hl
  by_cases hleft : p + 1 ≤ ((l : ℤ) - 1) * (M_ω : ℤ)
  · refine ⟨0, 0, fun y hy => ?_⟩
    have hy_le : y ≤ (l : ℝ) - 1 := by
      have hcast : ((p : ℝ) + 1) ≤ ((l : ℝ) - 1) * (M_ω : ℝ) := by exact_mod_cast hleft
      have hmul : ((p : ℝ) + 1) * ω ≤ ((l : ℝ) - 1) := by
        calc ((p : ℝ) + 1) * ω ≤ (((l : ℝ) - 1) * (M_ω : ℝ)) * (1 / (M_ω : ℝ)) :=
              mul_le_mul_of_nonneg_right hcast hω_pos.le
          _ = (l : ℝ) - 1 := by field_simp [hM_pos.ne']
      exact le_trans hy.2 hmul
    simp [roundedPhi, hl_ne, max_eq_right (by linarith : y - (l : ℝ) + 1 ≤ 0)]
  · by_cases hright : (l : ℤ) * (M_ω : ℤ) ≤ p
    · refine ⟨0, 1, fun y hy => ?_⟩
      have hle_y : (l : ℝ) ≤ y := by
        have hcast : (l : ℝ) * (M_ω : ℝ) ≤ (p : ℝ) := by exact_mod_cast hright
        have hmul : (l : ℝ) ≤ (p : ℝ) * ω := by
          calc (l : ℝ) = ((l : ℝ) * (M_ω : ℝ)) * (1 / (M_ω : ℝ)) := by
                field_simp [hM_pos.ne']
            _ ≤ (p : ℝ) * ω := mul_le_mul_of_nonneg_right hcast hω_pos.le
        exact le_trans hmul hy.1
      simp [roundedPhi, hl_ne, max_eq_left (by linarith : 0 ≤ y - (l : ℝ) + 1),
        min_eq_left (by linarith : (1 : ℝ) ≤ y - (l : ℝ) + 1)]
    · refine ⟨1, 1 - (l : ℝ), fun y hy => ?_⟩
      push_neg at hleft hright
      have h1 : ((l : ℤ) - 1) * (M_ω : ℤ) ≤ p := Int.lt_add_one_iff.mp hleft
      have h2 : p + 1 ≤ (l : ℤ) * (M_ω : ℤ) := hright
      have hc1 : ((l : ℝ) - 1) * (M_ω : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1
      have hc2 : (p : ℝ) + 1 ≤ (l : ℝ) * (M_ω : ℝ) := by exact_mod_cast h2
      have hlow : (l : ℝ) - 1 ≤ y := by
        have hmul : (l : ℝ) - 1 ≤ (p : ℝ) * ω := by
          calc (l : ℝ) - 1 = (((l : ℝ) - 1) * (M_ω : ℝ)) * (1 / (M_ω : ℝ)) := by
                field_simp [hM_pos.ne']
            _ ≤ (p : ℝ) * ω := mul_le_mul_of_nonneg_right hc1 hω_pos.le
        exact le_trans hmul hy.1
      have hhigh : y ≤ (l : ℝ) := by
        have hmul : ((p : ℝ) + 1) * ω ≤ (l : ℝ) := by
          calc ((p : ℝ) + 1) * ω ≤ ((l : ℝ) * (M_ω : ℝ)) * (1 / (M_ω : ℝ)) :=
                mul_le_mul_of_nonneg_right hc2 hω_pos.le
            _ = (l : ℝ) := by field_simp [hM_pos.ne']
        exact le_trans hy.2 hmul
      simp [roundedPhi, hl_ne, max_eq_left (by linarith : 0 ≤ y - (l : ℝ) + 1),
        min_eq_right (by linarith : y - (l : ℝ) + 1 ≤ 1)]
      ring

private lemma roundedPhi_sum_eq
    (S : Finset (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ)
    {y₀ y₁ : ℝ}
    (hρ_sum : ∑ k ∈ S, ρ k = 1)
    (hρ_y0 : ∑ k ∈ S, ρ k * k.1 = y₀)
    (hρ_y1 : ∑ k ∈ S, ρ k * k.2 = y₁)
    {M_ω : ℕ} (hM : 0 < M_ω)
    (p₀ p₁ : ℤ)
    (hy₀ : y₀ ∈ Set.Icc ((p₀ : ℝ) * (1 / (M_ω : ℝ))) (((p₀ : ℝ) + 1) * (1 / (M_ω : ℝ))))
    (hy₁ : y₁ ∈ Set.Icc ((p₁ : ℝ) * (1 / (M_ω : ℝ))) (((p₁ : ℝ) + 1) * (1 / (M_ω : ℝ))))
    (hk₀ : ∀ k ∈ S, k.1 ∈ Set.Icc ((p₀ : ℝ) * (1 / (M_ω : ℝ))) (((p₀ : ℝ) + 1) * (1 / (M_ω : ℝ))))
    (hk₁ : ∀ k ∈ S, k.2 ∈ Set.Icc ((p₁ : ℝ) * (1 / (M_ω : ℝ))) (((p₁ : ℝ) + 1) * (1 / (M_ω : ℝ))))
    (l : ℕ) (hl : 1 ≤ l) :
    (∑ k ∈ S, ρ k * roundedPhi l k.1 = roundedPhi l y₀) ∧
    (∑ k ∈ S, ρ k * roundedPhi l k.2 = roundedPhi l y₁) := by
  rcases roundedPhi_affine_on_grid_interval l hl hM p₀ with ⟨c₀, d₀, haff₀⟩
  rcases roundedPhi_affine_on_grid_interval l hl hM p₁ with ⟨c₁, d₁, haff₁⟩
  constructor
  · calc ∑ k ∈ S, ρ k * roundedPhi l k.1
        = ∑ k ∈ S, ρ k * (c₀ * k.1 + d₀) := by
            refine Finset.sum_congr rfl fun k hk => by rw [haff₀ k.1 (hk₀ k hk)]
      _ = ∑ k ∈ S, (c₀ * (ρ k * k.1) + ρ k * d₀) := by
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = c₀ * (∑ k ∈ S, ρ k * k.1) + (∑ k ∈ S, ρ k) * d₀ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = c₀ * y₀ + d₀ := by rw [hρ_y0, hρ_sum, one_mul]
      _ = roundedPhi l y₀ := (haff₀ y₀ hy₀).symm
  · calc ∑ k ∈ S, ρ k * roundedPhi l k.2
        = ∑ k ∈ S, ρ k * (c₁ * k.2 + d₁) := by
            refine Finset.sum_congr rfl fun k hk => by rw [haff₁ k.2 (hk₁ k hk)]
      _ = ∑ k ∈ S, (c₁ * (ρ k * k.2) + ρ k * d₁) := by
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = c₁ * (∑ k ∈ S, ρ k * k.2) + (∑ k ∈ S, ρ k) * d₁ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = c₁ * y₁ + d₁ := by rw [hρ_y1, hρ_sum, one_mul]
      _ = roundedPhi l y₁ := (haff₁ y₁ hy₁).symm

/-- Bridge from `(⌊y/ω⌋, ⌊y/ω⌋+1)` rounding to `Set.Icc` containment. -/
private lemma mem_grid_Icc_of_floor {M_ω : ℕ} (hM : 0 < M_ω) (y : ℝ) :
    let ω : ℝ := (1 : ℝ) / (M_ω : ℝ)
    let p : ℤ := ⌊y / ω⌋
    y ∈ Set.Icc ((p : ℝ) * ω) (((p : ℝ) + 1) * ω) ∧
      ((p : ℝ) * ω) ∈ Set.Icc ((p : ℝ) * ω) (((p : ℝ) + 1) * ω) ∧
      (((p : ℝ) + 1) * ω) ∈ Set.Icc ((p : ℝ) * ω) (((p : ℝ) + 1) * ω) := by
  intro ω p
  have hM_pos : (0 : ℝ) < (M_ω : ℝ) := Nat.cast_pos.mpr hM
  have hω_pos : 0 < ω := div_pos zero_lt_one hM_pos
  have h1 : (p : ℝ) ≤ y / ω := Int.floor_le (y / ω)
  have h2 : y / ω < (p : ℝ) + 1 := Int.lt_floor_add_one (y / ω)
  have hy1 : (p : ℝ) * ω ≤ y := by
    calc (p : ℝ) * ω ≤ (y / ω) * ω := mul_le_mul_of_nonneg_right h1 hω_pos.le
      _ = y := by field_simp [hω_pos.ne']
  have hy2 : y ≤ ((p : ℝ) + 1) * ω := by
    calc y = (y / ω) * ω := by field_simp [hω_pos.ne']
      _ ≤ ((p : ℝ) + 1) * ω := mul_le_mul_of_nonneg_right h2.le hω_pos.le
  have hstep : (p : ℝ) * ω ≤ ((p : ℝ) + 1) * ω :=
    mul_le_mul_of_nonneg_right (by linarith) hω_pos.le
  exact ⟨⟨hy1, hy2⟩, ⟨le_rfl, hstep⟩, ⟨hstep, le_rfl⟩⟩

private theorem lem_8_1_core
    (g ν wbar H U V n₀ n₁ t : ℝ)
    (hg0 : 0 < g) (hg1 : g < 1) (hν0 : 0 ≤ ν) (hDstar_pos : 0 < roundedDStar ν wbar)
    (hH_pos : 0 < H) (ht_pos : 0 < t) (ht_lt1 : t < 1)
    (hV_eq : V = wbar - ν * U)
    (hn₀_eq : n₀ = (1 - U) / (g * H))
    (hn₁_eq : n₁ = (U - V) / ((1 - g) * H))
    (c : RoundedCase) (secondLeH : Prop)
    (hc_cond : roundedCaseCond g H n₁ t secondLeH c)
    (hc3_t : c = .case3 → t = H + V)
    (S : Finset (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ)
    (hρ_sum : ∑ k ∈ S, ρ k = 1)
    (y₀ y₁ : ℝ)
    (hy₀_def : y₀ = n₀ - min 1 (t / (g * H)))
    (hy₁_def : y₁ = n₁ - min 1 (max (t - g * H) 0 / ((1 - g) * H)))
    (hy₀_nonneg : 0 ≤ y₀)
    (hy₁_pos_01 : c = .case0 ∨ c = .case1 → 0 < y₁)
    (hρ_y0 : ∑ k ∈ S, ρ k * k.1 = y₀)
    (hρ_y1 : ∑ k ∈ S, ρ k * k.2 = y₁)
    (hk_ge_1 : ∀ k ∈ S, 1 ≤ k.1)
    (hk_k1_nonneg : ∀ k ∈ S, 0 ≤ k.2)
    (hk_k1_ge_1 : c ≠ .case3 → ∀ k ∈ S, 1 ≤ k.2)
    {M_ω : ℕ} (hM : 0 < M_ω)
    (p₀ p₁ : ℤ)
    (hy₀_grid : y₀ ∈ Set.Icc ((p₀ : ℝ) * (1 / (M_ω : ℝ))) (((p₀ : ℝ) + 1) * (1 / (M_ω : ℝ))))
    (hy₁_grid : y₁ ∈ Set.Icc ((p₁ : ℝ) * (1 / (M_ω : ℝ))) (((p₁ : ℝ) + 1) * (1 / (M_ω : ℝ))))
    (hk₀_grid : ∀ k ∈ S, k.1 ∈ Set.Icc ((p₀ : ℝ) * (1 / (M_ω : ℝ))) (((p₀ : ℝ) + 1) * (1 / (M_ω : ℝ))))
    (hk₁_grid : ∀ k ∈ S, k.2 ∈ Set.Icc ((p₁ : ℝ) * (1 / (M_ω : ℝ))) (((p₁ : ℝ) + 1) * (1 / (M_ω : ℝ)))) :
    let lamk : ℝ × ℝ → ℝ := fun k => ρ k * H / roundedH g ν wbar c k t
    let z : ℝ × ℝ := (H, U)
    let Dtz : ℝ × ℝ := (max (t - g * H) 0 - t * U, max (t - H) 0 - t * V)
    let E_star : ℝ := V - max (t - H) 0
    let r_star : ℕ → ℝ := fun l =>
      if l = 0 then 0
      else (if l = 1 then E_star else 0) +
        H * (g * roundedPhi l y₀ + (1 - g) * roundedPhi l y₁)
    (∀ k ∈ S, 0 < roundedH g ν wbar c k t) ∧
    (∑ k ∈ S, lamk k = 1) ∧
    (∑ k ∈ S, lamk k * (roundedZ g ν wbar c k t).1 = z.1 ∧
     ∑ k ∈ S, lamk k * (roundedZ g ν wbar c k t).2 = z.2) ∧
    (∑ k ∈ S, lamk k * (roundedD g ν wbar c k t).1 = Dtz.1 ∧
     ∑ k ∈ S, lamk k * (roundedD g ν wbar c k t).2 = Dtz.2) ∧
    (∀ l : ℕ, ∑ k ∈ S, lamk k * roundedREntry g ν wbar c k t l = r_star l) := by
  intro lamk z Dtz E_star r_star
  have hgH_pos : 0 < g * H := mul_pos hg0 hH_pos
  have h1g_pos : 0 < 1 - g := sub_pos.mpr hg1
  have h1gH_pos : 0 < (1 - g) * H := mul_pos h1g_pos hH_pos
  have hU_eq : U = 1 - g * H * n₀ := by
    rw [hn₀_eq]
    field_simp [hgH_pos.ne']
    ring
  have hDstar_eq : roundedDStar ν wbar = H * ((1 + ν) * g * n₀ + (1 - g) * n₁) := by
    have hUV : U - V = (1 - g) * H * n₁ := by
      rw [hn₁_eq]
      field_simp [h1gH_pos.ne']
    have hV_sub : V = wbar - ν * (1 - g * H * n₀) := by rw [hV_eq, hU_eq]
    rw [roundedDStar]
    linarith [hU_eq, hUV, hV_sub]
  -- Step 1: Positivity of H_k
  have hHk_pos : ∀ k ∈ S, 0 < roundedH g ν wbar c k t := by
    intro k hk
    have hk0 : 1 ≤ k.1 := hk_ge_1 k hk
    have hk1_0 : 0 ≤ k.2 := hk_k1_nonneg k hk
    cases c with
    | case0 =>
      have hk1 : 1 ≤ k.2 := hk_k1_ge_1 (by decide) k hk
      have hy1 : 0 < y₁ := hy₁_pos_01 (Or.inl rfl)
      have ht_le : t ≤ g * H := hc_cond.2
      have hy0_eq : y₀ = n₀ - t / (g * H) := by
        rw [hy₀_def, min_eq_right ((div_le_one hgH_pos).mpr ht_le)]
      have hy1_eq : y₁ = n₁ := by
        rw [hy₁_def, max_eq_right (sub_nonpos.mpr ht_le), zero_div, min_eq_right zero_le_one, sub_zero]
      have huy_pos : 0 < roundedUk g ν (y₀, y₁) := by
        rw [roundedUk]
        have : 0 ≤ (1 + ν) * g * y₀ := by positivity
        have : 0 < (1 - g) * y₁ := mul_pos h1g_pos hy1
        linarith
      have hnum_eq : roundedDStar ν wbar - (1 + ν) * t = H * roundedUk g ν (y₀, y₁) := by
        rw [hDstar_eq, roundedUk, hy0_eq, hy1_eq]
        field_simp [hgH_pos.ne']
        ring
      have hnum_pos : 0 < roundedDStar ν wbar - (1 + ν) * t := by
        rw [hnum_eq]
        exact mul_pos hH_pos huy_pos
      have huk_pos : 0 < roundedUk g ν k := by
        rw [roundedUk]
        have : 0 ≤ (1 + ν) * g * k.1 := by positivity
        have : 0 < (1 - g) * k.2 := mul_pos h1g_pos (by linarith)
        linarith
      rw [roundedH]
      exact div_pos hnum_pos huk_pos
    | case1 =>
      have hk1 : 1 ≤ k.2 := hk_k1_ge_1 (by decide) k hk
      have hy1 : 0 < y₁ := hy₁_pos_01 (Or.inr rfl)
      have ht_gt : g * H < t := hc_cond.1
      have ht_le : t ≤ H := hc_cond.2
      have hy0_eq : y₀ = n₀ - 1 := by
        rw [hy₀_def, min_eq_left ((one_le_div hgH_pos).mpr ht_gt.le)]
      have hy1_eq : y₁ = n₁ - (t - g * H) / ((1 - g) * H) := by
        rw [hy₁_def, max_eq_left (sub_nonneg.mpr ht_gt.le),
          min_eq_right ((div_le_one h1gH_pos).mpr (by linarith))]
      have huy_pos : 0 < roundedUk g ν (y₀, y₁) + ν * g := by
        rw [roundedUk]
        have : 0 ≤ (1 + ν) * g * y₀ := by positivity
        have : 0 < (1 - g) * y₁ := mul_pos h1g_pos hy1
        have : 0 ≤ ν * g := mul_nonneg hν0 hg0.le
        linarith
      have hnum_eq : roundedDStar ν wbar - t = H * (roundedUk g ν (y₀, y₁) + ν * g) := by
        rw [hDstar_eq, roundedUk, hy0_eq, hy1_eq]
        field_simp [h1gH_pos.ne']
        ring
      have hnum_pos : 0 < roundedDStar ν wbar - t := by
        rw [hnum_eq]
        exact mul_pos hH_pos huy_pos
      have hden_pos : 0 < roundedUk g ν k + ν * g := by
        rw [roundedUk]
        have : 0 ≤ (1 + ν) * g * k.1 := by positivity
        have : 0 < (1 - g) * k.2 := mul_pos h1g_pos (by linarith)
        have : 0 ≤ ν * g := mul_nonneg hν0 hg0.le
        linarith
      rw [roundedH]
      exact div_pos hnum_pos hden_pos
    | case2 =>
      have hden_pos : 0 < roundedUk g ν k + 1 + ν * g := by
        rw [roundedUk]
        have : 0 ≤ (1 + ν) * g * k.1 := by positivity
        have : 0 ≤ (1 - g) * k.2 := mul_nonneg h1g_pos.le hk1_0
        have : 0 ≤ ν * g := mul_nonneg hν0 hg0.le
        linarith
      rw [roundedH]
      exact div_pos hDstar_pos hden_pos
    | case3 =>
      have hnum_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
      have hden_pos : 0 < g * k.1 + (1 - g) * k.2 := by
        have : 0 < g * k.1 := mul_pos hg0 (by linarith)
        have : 0 ≤ (1 - g) * k.2 := mul_nonneg h1g_pos.le hk1_0
        linarith
      rw [roundedH]
      exact div_pos hnum_pos hden_pos
  -- Step 2: 1 / H_k is affine in k and averages to 1 / H
  have hinv_sum : ∑ k ∈ S, ρ k / roundedH g ν wbar c k t = 1 / H := by
    cases c with
    | case0 =>
      have ht_le : t ≤ g * H := hc_cond.2
      have hy0_eq : y₀ = n₀ - t / (g * H) := by
        rw [hy₀_def, min_eq_right ((div_le_one hgH_pos).mpr ht_le)]
      have hy1_eq : y₁ = n₁ := by
        rw [hy₁_def, max_eq_right (sub_nonpos.mpr ht_le), zero_div, min_eq_right zero_le_one, sub_zero]
      have hy1 : 0 < y₁ := hy₁_pos_01 (Or.inl rfl)
      have huy_pos : 0 < roundedUk g ν (y₀, y₁) := by
        rw [roundedUk]
        have h1 : 0 ≤ (1 + ν) * g * y₀ := by positivity
        have h2 : 0 < (1 - g) * y₁ := mul_pos h1g_pos hy1
        linarith only [h1, h2]
      have hnum_eq : roundedDStar ν wbar - (1 + ν) * t = H * roundedUk g ν (y₀, y₁) := by
        rw [hDstar_eq, roundedUk, hy0_eq, hy1_eq]
        field_simp [hgH_pos.ne']
        ring
      let denom := roundedDStar ν wbar - (1 + ν) * t
      have hterm : ∀ k ∈ S, ρ k / roundedH g ν wbar .case0 k t =
          ρ k * (0 + ((1 + ν) * g / denom) * k.1 + ((1 - g) / denom) * k.2) := by
        intro k _
        rw [roundedH, roundedUk]
        change ρ k / (denom / ((1 + ν) * g * k.1 + (1 - g) * k.2)) = _
        rw [div_div_eq_mul_div]
        ring
      rw [Finset.sum_congr rfl hterm, sum_affine_pair S ρ hρ_sum hρ_y0 hρ_y1]
      have hsum_eq : 0 + (1 + ν) * g / denom * y₀ + (1 - g) / denom * y₁ =
          roundedUk g ν (y₀, y₁) / denom := by
        rw [roundedUk]; ring
      rw [hsum_eq]
      dsimp [denom]
      rw [hnum_eq]
      calc roundedUk g ν (y₀, y₁) / (H * roundedUk g ν (y₀, y₁))
          = (1 * roundedUk g ν (y₀, y₁)) / (H * roundedUk g ν (y₀, y₁)) := by ring
        _ = 1 / H := mul_div_mul_right 1 H huy_pos.ne'
    | case1 =>
      have ht_gt : g * H < t := hc_cond.1
      have ht_le : t ≤ H := hc_cond.2
      have hy0_eq : y₀ = n₀ - 1 := by
        rw [hy₀_def, min_eq_left ((one_le_div hgH_pos).mpr ht_gt.le)]
      have hy1_eq : y₁ = n₁ - (t - g * H) / ((1 - g) * H) := by
        rw [hy₁_def, max_eq_left (sub_nonneg.mpr ht_gt.le),
          min_eq_right ((div_le_one h1gH_pos).mpr (by linarith only [ht_le]))]
      have hy1 : 0 < y₁ := hy₁_pos_01 (Or.inr rfl)
      have huy_pos : 0 < roundedUk g ν (y₀, y₁) + ν * g := by
        rw [roundedUk]
        have h1 : 0 ≤ (1 + ν) * g * y₀ := by positivity
        have h2 : 0 < (1 - g) * y₁ := mul_pos h1g_pos hy1
        have h3 : 0 ≤ ν * g := mul_nonneg hν0 hg0.le
        linarith only [h1, h2, h3]
      have hnum_eq : roundedDStar ν wbar - t = H * (roundedUk g ν (y₀, y₁) + ν * g) := by
        rw [hDstar_eq, roundedUk, hy0_eq, hy1_eq]
        field_simp [h1gH_pos.ne']
        ring
      let denom := roundedDStar ν wbar - t
      have hterm : ∀ k ∈ S, ρ k / roundedH g ν wbar .case1 k t =
          ρ k * ((ν * g / denom) + ((1 + ν) * g / denom) * k.1 + ((1 - g) / denom) * k.2) := by
        intro k _
        rw [roundedH, roundedUk]
        change ρ k / (denom / ((1 + ν) * g * k.1 + (1 - g) * k.2 + ν * g)) = _
        rw [div_div_eq_mul_div]
        ring
      rw [Finset.sum_congr rfl hterm, sum_affine_pair S ρ hρ_sum hρ_y0 hρ_y1]
      have hsum_eq : ν * g / denom + (1 + ν) * g / denom * y₀ + (1 - g) / denom * y₁ =
          (roundedUk g ν (y₀, y₁) + ν * g) / denom := by
        rw [roundedUk]; ring
      rw [hsum_eq]
      dsimp [denom]
      rw [hnum_eq]
      calc (roundedUk g ν (y₀, y₁) + ν * g) / (H * (roundedUk g ν (y₀, y₁) + ν * g))
          = (1 * (roundedUk g ν (y₀, y₁) + ν * g)) /
              (H * (roundedUk g ν (y₀, y₁) + ν * g)) := by ring
        _ = 1 / H := mul_div_mul_right 1 H huy_pos.ne'
    | case2 =>
      have ht_gt : H < t := hc_cond.1
      have hgH_lt : g * H < t := lt_of_le_of_lt
        (by simpa using mul_le_mul_of_nonneg_right hg1.le hH_pos.le) ht_gt
      have hy0_eq : y₀ = n₀ - 1 := by
        rw [hy₀_def, min_eq_left ((one_le_div hgH_pos).mpr hgH_lt.le)]
      have hy1_eq : y₁ = n₁ - 1 := by
        rw [hy₁_def, max_eq_left (sub_nonneg.mpr hgH_lt.le),
          min_eq_left ((one_le_div h1gH_pos).mpr (by linarith only [ht_gt]))]
      have hnum_eq : roundedDStar ν wbar = H * (roundedUk g ν (y₀, y₁) + 1 + ν * g) := by
        rw [hDstar_eq, roundedUk, hy0_eq, hy1_eq]
        ring
      have huy_ne : roundedUk g ν (y₀, y₁) + 1 + ν * g ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hnum_eq
        exact hDstar_pos.ne' hnum_eq
      let denom := roundedDStar ν wbar
      have hterm : ∀ k ∈ S, ρ k / roundedH g ν wbar .case2 k t =
          ρ k * (((1 + ν * g) / denom) + ((1 + ν) * g / denom) * k.1 + ((1 - g) / denom) * k.2) := by
        intro k _
        rw [roundedH, roundedUk]
        change ρ k / (denom / ((1 + ν) * g * k.1 + (1 - g) * k.2 + 1 + ν * g)) = _
        rw [div_div_eq_mul_div]
        ring
      rw [Finset.sum_congr rfl hterm, sum_affine_pair S ρ hρ_sum hρ_y0 hρ_y1]
      have hsum_eq : (1 + ν * g) / denom + (1 + ν) * g / denom * y₀ + (1 - g) / denom * y₁ =
          (roundedUk g ν (y₀, y₁) + 1 + ν * g) / denom := by
        rw [roundedUk]; ring
      rw [hsum_eq]
      dsimp [denom]
      rw [hnum_eq]
      calc (roundedUk g ν (y₀, y₁) + 1 + ν * g) / (H * (roundedUk g ν (y₀, y₁) + 1 + ν * g))
          = (1 * (roundedUk g ν (y₀, y₁) + 1 + ν * g)) /
              (H * (roundedUk g ν (y₀, y₁) + 1 + ν * g)) := by ring
        _ = 1 / H := mul_div_mul_right 1 H huy_ne
    | case3 =>
      have ht_gt : H < t := hc_cond.1
      have hgH_lt : g * H < t := lt_of_le_of_lt
        (by simpa using mul_le_mul_of_nonneg_right hg1.le hH_pos.le) ht_gt
      have hy0_eq : y₀ = n₀ - 1 := by
        rw [hy₀_def, min_eq_left ((one_le_div hgH_pos).mpr hgH_lt.le)]
      have hy1_eq : y₁ = n₁ - 1 := by
        rw [hy₁_def, max_eq_left (sub_nonneg.mpr hgH_lt.le),
          min_eq_left ((one_le_div h1gH_pos).mpr (by linarith only [ht_gt]))]
      have ht_HV : t = H + V := hc3_t rfl
      have hnum_eq : 1 - t = H * (g * y₀ + (1 - g) * y₁) := by
        rw [hy0_eq, hy1_eq, hn₀_eq, hn₁_eq, ht_HV]
        field_simp [hgH_pos.ne', h1gH_pos.ne']
        ring
      let denom := 1 - t
      have hdenom_ne : denom ≠ 0 := (sub_pos.mpr ht_lt1).ne'
      have huy_ne : g * y₀ + (1 - g) * y₁ ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hnum_eq
        exact hdenom_ne hnum_eq
      have hterm : ∀ k ∈ S, ρ k / roundedH g ν wbar .case3 k t =
          ρ k * (0 + (g / denom) * k.1 + ((1 - g) / denom) * k.2) := by
        intro k _
        rw [roundedH]
        change ρ k / (denom / (g * k.1 + (1 - g) * k.2)) = _
        rw [div_div_eq_mul_div]
        ring
      rw [Finset.sum_congr rfl hterm, sum_affine_pair S ρ hρ_sum hρ_y0 hρ_y1]
      have hsum_eq : 0 + g / denom * y₀ + (1 - g) / denom * y₁ =
          (g * y₀ + (1 - g) * y₁) / denom := by ring
      rw [hsum_eq]
      dsimp [denom]
      rw [hnum_eq]
      calc (g * y₀ + (1 - g) * y₁) / (H * (g * y₀ + (1 - g) * y₁))
          = (1 * (g * y₀ + (1 - g) * y₁)) / (H * (g * y₀ + (1 - g) * y₁)) := by ring
        _ = 1 / H := mul_div_mul_right 1 H huy_ne
  have hlam_sum : ∑ k ∈ S, lamk k = 1 := by
    have hcongr : ∀ k ∈ S, lamk k = H * (ρ k / roundedH g ν wbar c k t) := by
      intro k _
      dsimp [lamk]
      ring
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, hinv_sum]
    field_simp [hH_pos.ne']
  have hlamH_eq : ∀ k ∈ S, lamk k * roundedH g ν wbar c k t = ρ k * H := by
    intro k hk
    have hne : roundedH g ν wbar c k t ≠ 0 := (hHk_pos k hk).ne'
    dsimp [lamk]
    field_simp [hne]
  have hlam_H : ∑ k ∈ S, lamk k * roundedH g ν wbar c k t = H := by
    rw [Finset.sum_congr rfl hlamH_eq, ← Finset.sum_mul, hρ_sum, one_mul]
  have hlam_Hk0 : ∑ k ∈ S, lamk k * (roundedH g ν wbar c k t * k.1) = H * y₀ := by
    have hcongr : ∀ k ∈ S, lamk k * (roundedH g ν wbar c k t * k.1) = H * (ρ k * k.1) := by
      intro k hk
      calc lamk k * (roundedH g ν wbar c k t * k.1)
          = (lamk k * roundedH g ν wbar c k t) * k.1 := by ring
        _ = (ρ k * H) * k.1 := by rw [hlamH_eq k hk]
        _ = H * (ρ k * k.1) := by ring
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, hρ_y0]
  have hlam_J0 : ∑ k ∈ S, lamk k * roundedJ0 g ν wbar c k t = max (t - g * H) 0 := by
    cases c with
    | case0 =>
      have ht_le : t ≤ g * H := hc_cond.2
      simp [roundedJ0, max_eq_right (sub_nonpos.mpr ht_le)]
    | case1 =>
      have ht_gt : g * H < t := hc_cond.1
      have hcongr : ∀ k ∈ S, lamk k * roundedJ0 g ν wbar .case1 k t =
          lamk k * t - g * (lamk k * roundedH g ν wbar .case1 k t) := by
        intro k _; rw [roundedJ0]; ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, hlam_sum, hlam_H, one_mul, max_eq_left (sub_nonneg.mpr ht_gt.le)]
    | case2 =>
      have ht_gt : H < t := hc_cond.1
      have hgH_lt : g * H < t := lt_of_le_of_lt
        (by simpa using mul_le_mul_of_nonneg_right hg1.le hH_pos.le) ht_gt
      have hcongr : ∀ k ∈ S, lamk k * roundedJ0 g ν wbar .case2 k t =
          lamk k * t - g * (lamk k * roundedH g ν wbar .case2 k t) := by
        intro k _; rw [roundedJ0]; ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, hlam_sum, hlam_H, one_mul, max_eq_left (sub_nonneg.mpr hgH_lt.le)]
    | case3 =>
      have ht_gt : H < t := hc_cond.1
      have hgH_lt : g * H < t := lt_of_le_of_lt
        (by simpa using mul_le_mul_of_nonneg_right hg1.le hH_pos.le) ht_gt
      have hcongr : ∀ k ∈ S, lamk k * roundedJ0 g ν wbar .case3 k t =
          lamk k * t - g * (lamk k * roundedH g ν wbar .case3 k t) := by
        intro k _; rw [roundedJ0]; ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, hlam_sum, hlam_H, one_mul, max_eq_left (sub_nonneg.mpr hgH_lt.le)]
  have hlam_J1 : ∑ k ∈ S, lamk k * roundedJ1 g ν wbar c k t = max (t - H) 0 := by
    cases c with
    | case0 =>
      have ht_le : t ≤ g * H := hc_cond.2
      have : t ≤ H := le_trans ht_le (by simpa using mul_le_mul_of_nonneg_right hg1.le hH_pos.le)
      simp [roundedJ1, max_eq_right (sub_nonpos.mpr this)]
    | case1 =>
      have ht_le : t ≤ H := hc_cond.2
      simp [roundedJ1, max_eq_right (sub_nonpos.mpr ht_le)]
    | case2 =>
      have ht_gt : H < t := hc_cond.1
      have hcongr : ∀ k ∈ S, lamk k * roundedJ1 g ν wbar .case2 k t =
          lamk k * t - lamk k * roundedH g ν wbar .case2 k t := by
        intro k _; rw [roundedJ1]; ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hlam_sum, hlam_H, one_mul, max_eq_left (sub_nonneg.mpr ht_gt.le)]
    | case3 =>
      have ht_gt : H < t := hc_cond.1
      have hcongr : ∀ k ∈ S, lamk k * roundedJ1 g ν wbar .case3 k t =
          lamk k * t - lamk k * roundedH g ν wbar .case3 k t := by
        intro k _; rw [roundedJ1]; ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hlam_sum, hlam_H, one_mul, max_eq_left (sub_nonneg.mpr ht_gt.le)]
  have hlam_U : ∑ k ∈ S, lamk k * roundedU g ν wbar c k t = U := by
    have hcongr : ∀ k ∈ S, lamk k * roundedU g ν wbar c k t =
        (1 - t) * lamk k - g * (lamk k * (roundedH g ν wbar c k t * k.1)) +
          lamk k * roundedJ0 g ν wbar c k t := by
      intro k _; rw [roundedU]; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hlam_sum, hlam_Hk0, hlam_J0, mul_one]
    have hgHy0 : g * H * y₀ = g * H * n₀ - min (g * H) t := by
      rw [hy₀_def]
      have : g * H * min 1 (t / (g * H)) = min (g * H) t := by
        by_cases h : t ≤ g * H
        · rw [min_eq_right ((div_le_one hgH_pos).mpr h), min_eq_right h]
          field_simp [hgH_pos.ne']
        · push_neg at h
          rw [min_eq_left ((one_le_div hgH_pos).mpr h.le), min_eq_left h.le, mul_one]
      linarith only [this]
    have hmin_max : min (g * H) t + max (t - g * H) 0 = t := by
      rcases le_total t (g * H) with h | h
      · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
      · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
    linarith only [hU_eq, hgHy0, hmin_max]
  have hlam_V : ∑ k ∈ S, lamk k * roundedV g ν wbar c k t = V := by
    have hcongr : ∀ k ∈ S, lamk k * roundedV g ν wbar c k t =
        lamk k * wbar - ν * (lamk k * roundedU g ν wbar c k t) := by
      intro k _; rw [roundedV]; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      hlam_sum, hlam_U, one_mul, hV_eq]
  have hlam_z : (∑ k ∈ S, lamk k * (roundedZ g ν wbar c k t).1 = z.1 ∧
                 ∑ k ∈ S, lamk k * (roundedZ g ν wbar c k t).2 = z.2) :=
    ⟨hlam_H, hlam_U⟩
  have hlam_D : (∑ k ∈ S, lamk k * (roundedD g ν wbar c k t).1 = Dtz.1 ∧
                 ∑ k ∈ S, lamk k * (roundedD g ν wbar c k t).2 = Dtz.2) := by
    constructor
    · have hcongr : ∀ k ∈ S, lamk k * (roundedD g ν wbar c k t).1 =
          lamk k * roundedJ0 g ν wbar c k t - t * (lamk k * roundedU g ν wbar c k t) := by
        intro k _; rw [roundedD]; ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, hlam_J0, hlam_U]
    · have hcongr : ∀ k ∈ S, lamk k * (roundedD g ν wbar c k t).2 =
          lamk k * roundedJ1 g ν wbar c k t - t * (lamk k * roundedV g ν wbar c k t) := by
        intro k _; rw [roundedD]; ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, hlam_J1, hlam_V]
  have hlam_E : ∑ k ∈ S, lamk k * roundedExcess g ν wbar c k t = E_star := by
    cases c with
    | case0 =>
      have hcongr : ∀ k ∈ S, lamk k * roundedExcess g ν wbar .case0 k t =
          lamk k * roundedV g ν wbar .case0 k t - lamk k * roundedJ1 g ν wbar .case0 k t := by
        intro k _; rw [roundedExcess]; ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, hlam_V, hlam_J1]
    | case1 =>
      have hcongr : ∀ k ∈ S, lamk k * roundedExcess g ν wbar .case1 k t =
          lamk k * roundedV g ν wbar .case1 k t - lamk k * roundedJ1 g ν wbar .case1 k t := by
        intro k _; rw [roundedExcess]; ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, hlam_V, hlam_J1]
    | case2 =>
      have hcongr : ∀ k ∈ S, lamk k * roundedExcess g ν wbar .case2 k t =
          lamk k * roundedV g ν wbar .case2 k t - lamk k * roundedJ1 g ν wbar .case2 k t := by
        intro k _; rw [roundedExcess]; ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, hlam_V, hlam_J1]
    | case3 =>
      have ht_gt : H < t := hc_cond.1
      have ht_HV : t = H + V := hc3_t rfl
      simp [roundedExcess, E_star, max_eq_left (sub_nonneg.mpr ht_gt.le)]
      linarith only [ht_HV]
  have hlam_r : ∀ l : ℕ, ∑ k ∈ S, lamk k * roundedREntry g ν wbar c k t l = r_star l := by
    intro l
    by_cases hl0 : l = 0
    · simp [roundedREntry, r_star, hl0]
    · have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
      rcases roundedPhi_sum_eq S ρ hρ_sum hρ_y0 hρ_y1 hM p₀ p₁ hy₀_grid hy₁_grid hk₀_grid hk₁_grid
        l hl1 with ⟨hphi0, hphi1⟩
      have hcongr : ∀ k ∈ S, lamk k * roundedREntry g ν wbar c k t l =
          (if l = 1 then lamk k * roundedExcess g ν wbar c k t else 0) +
            H * g * (ρ k * roundedPhi l k.1) + H * (1 - g) * (ρ k * roundedPhi l k.2) := by
        intro k hk
        rw [roundedREntry, if_neg hl0]
        split_ifs with hl_one
        · calc lamk k * (roundedExcess g ν wbar c k t +
                roundedH g ν wbar c k t * (g * roundedPhi l k.1 + (1 - g) * roundedPhi l k.2))
              = lamk k * roundedExcess g ν wbar c k t +
                (lamk k * roundedH g ν wbar c k t) * (g * roundedPhi l k.1 + (1 - g) * roundedPhi l k.2) := by ring
            _ = lamk k * roundedExcess g ν wbar c k t +
                (ρ k * H) * (g * roundedPhi l k.1 + (1 - g) * roundedPhi l k.2) := by rw [hlamH_eq k hk]
            _ = lamk k * roundedExcess g ν wbar c k t +
                H * g * (ρ k * roundedPhi l k.1) + H * (1 - g) * (ρ k * roundedPhi l k.2) := by ring
        · calc lamk k * (0 + roundedH g ν wbar c k t * (g * roundedPhi l k.1 + (1 - g) * roundedPhi l k.2))
              = (lamk k * roundedH g ν wbar c k t) * (g * roundedPhi l k.1 + (1 - g) * roundedPhi l k.2) := by ring
            _ = (ρ k * H) * (g * roundedPhi l k.1 + (1 - g) * roundedPhi l k.2) := by rw [hlamH_eq k hk]
            _ = 0 + H * g * (ρ k * roundedPhi l k.1) + H * (1 - g) * (ρ k * roundedPhi l k.2) := by ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hphi0, hphi1]
      dsimp [r_star]
      rw [if_neg hl0]
      by_cases hl1' : l = 1
      · simp only [if_pos hl1', hlam_E]; ring
      · simp only [if_neg hl1', Finset.sum_const_zero, zero_add]; ring
  exact ⟨hHk_pos, hlam_sum, hlam_z, hlam_D, hlam_r⟩

private lemma sum_ulift_equiv {ι : Type*} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (f : ι → ℝ) :
    (∑ x : ULift (Fin (Fintype.card ι)), f (e.symm x.down)) = ∑ j : ι, f j :=
  Equiv.sum_comp (Equiv.ulift.trans e.symm) f

private lemma clm_transport (h_clm : S_clm_rounded_count_properties) :
    S_clm_rounded_count_properties := by
  unfold S_clm_rounded_count_properties at h_clm ⊢
  intro ι _ _ d hd_nonneg hd_sum hd_le_M i ht_pos g ν wbar H hg_pos hg_lt
    hν_nonneg hν_lt_wbar hH_pos hH_root hgH_lt c hc m ϑ hϑ0 hϑ1
  classical
  let n : ℕ := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let d' : ULift (Fin n) → ℝ := fun x => d (e.symm x.down)
  let i' : ULift (Fin n) := ULift.up (e i)
  have hsum_d : ∑ x : ULift (Fin n), d' x = 1 := by
    change (∑ x : ULift (Fin (Fintype.card ι)), d (e.symm x.down)) = 1
    rw [sum_ulift_equiv e d, hd_sum]
  have hsum_U : ∑ x : ULift (Fin n), max (d' x - g * H) 0 = ∑ j : ι, max (d j - g * H) 0 :=
    sum_ulift_equiv e (fun j => max (d j - g * H) 0)
  have hsum_V : ∑ x : ULift (Fin n), max (d' x - H) 0 = ∑ j : ι, max (d j - H) 0 :=
    sum_ulift_equiv e (fun j => max (d j - H) 0)
  have hH_root' : (∑ x : ULift (Fin n), max (d' x - H) 0) +
      ν * (∑ x : ULift (Fin n), max (d' x - g * H) 0) = wbar := by
    rw [hsum_V, hsum_U]
    exact hH_root
  have ht_eq : d' i' = d i := by
    dsimp only [d', i']
    rw [e.symm_apply_apply]
  have ht_pos' : 0 < d' i' := ht_eq ▸ ht_pos
  have hsec_iff : (∀ x : ULift (Fin n), x ≠ i' → d' x ≤ H) ↔ (∀ j : ι, j ≠ i → d j ≤ H) := by
    constructor
    · intro h j hj
      have hx : ULift.up (e j) ≠ i' := fun heq => by
        have h1 : e j = e i := congrArg ULift.down heq
        exact hj (e.injective h1)
      have hle := h (ULift.up (e j)) hx
      dsimp only [d'] at hle
      rwa [e.symm_apply_apply] at hle
    · intro h x hx
      have hj : e.symm x.down ≠ i := fun heq => by
        apply hx
        apply ULift.ext
        have : e (e.symm x.down) = e i := congrArg e heq
        simpa [i'] using this
      exact h (e.symm x.down) hj
  have hsec_eq : (∀ x : ULift (Fin n), x ≠ i' → d' x ≤ H) = (∀ j : ι, j ≠ i → d j ≤ H) :=
    propext hsec_iff
  have hc' : roundedCaseCond g H
      (((∑ x : ULift (Fin n), max (d' x - g * H) 0) -
        (∑ x : ULift (Fin n), max (d' x - H) 0)) / ((1 - g) * H))
      (d' i') (∀ x : ULift (Fin n), x ≠ i' → d' x ≤ H) c := by
    rw [hsum_U, hsum_V, ht_eq, hsec_eq]
    exact hc
  have hres := h_clm (ι := ULift (Fin n)) d' (fun x => hd_nonneg (e.symm x.down)) hsum_d
    (fun x => hd_le_M (e.symm x.down)) i' ht_pos' g ν wbar H hg_pos hg_lt
    hν_nonneg hν_lt_wbar hH_pos hH_root' hgH_lt c hc' m ϑ hϑ0 hϑ1
  have hcard_eq : (Finset.univ.erase i').card = (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Finset.card_univ, Fintype.card_ulift, Fintype.card_fin]
  dsimp only at hres ⊢
  rw [hsum_U, hsum_V, ht_eq, hcard_eq, hsec_eq] at hres
  convert hres

end Helpers

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_lem_8_1 (h_clm_rounded_count_properties : S_clm_rounded_count_properties) : S_lem_8_1 := by
  unfold S_lem_8_1
  intro ι _ _ d hd_nonneg hd_sum hd_le_M i ht_pos g ν wbar H hg_pos hg_lt
    hν_nonneg hν_lt_wbar hH_pos hH_root hgH_lt c hc m
  classical
  intro t U V n₀ n₁ Δ₀ Δ₁ y₀ y₁ ωInv q₀ q₁ f₀ f₁ lo₀ hi₀ lo₁ hi₁ pDown pMid pUp K ρ lam
  have hgH_pos : 0 < g * H := mul_pos hg_pos hH_pos
  have ht_lt1 : t < 1 := by
    have hM : t ≤ 66 / 100 := hd_le_M i
    linarith
  have hU_lt_one : U < 1 := by
    have hle : ∀ j ∈ (Finset.univ : Finset ι), max (d j - g * H) 0 ≤ d j := fun j _ =>
      max_le (sub_le_self _ hgH_pos.le) (hd_nonneg j)
    have hlt_i : max (d i - g * H) 0 < d i := by
      rw [max_lt_iff]
      exact ⟨sub_lt_self _ hgH_pos, ht_pos⟩
    have hsum_lt : ∑ j ∈ (Finset.univ : Finset ι), max (d j - g * H) 0 <
        ∑ j ∈ (Finset.univ : Finset ι), d j :=
      Finset.sum_lt_sum hle ⟨i, Finset.mem_univ i, hlt_i⟩
    simpa [U, hd_sum] using hsum_lt
  have hV_le_U : V ≤ U := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hgH_le_H : g * H ≤ H := by nlinarith
    exact max_le_max (by linarith) le_rfl
  have hDstar_pos : 0 < roundedDStar ν wbar := by
    rw [roundedDStar, ← hH_root]
    change 0 < 1 + ν - (V + ν * U)
    have h1 : 0 < 1 - V := by linarith
    have h2 : 0 ≤ ν * (1 - U) := mul_nonneg hν_nonneg (by linarith)
    linarith
  have hV_eq : V = wbar - ν * U := by linarith [hH_root]
  have hωInv_pos : 0 < ωInv := by
    dsimp only [ωInv]
    positivity
  have hf0_eq : f₀ = Int.fract (y₀ * ωInv) := by
    dsimp only [f₀, q₀]
    rw [Int.fract]
  have hf1_eq : f₁ = Int.fract (y₁ * ωInv) := by
    dsimp only [f₁, q₁]
    rw [Int.fract]
  have hf0_nonneg : 0 ≤ f₀ := hf0_eq ▸ Int.fract_nonneg (y₀ * ωInv)
  have hf0_lt : f₀ < 1 := hf0_eq ▸ Int.fract_lt_one (y₀ * ωInv)
  have hf1_nonneg : 0 ≤ f₁ := hf1_eq ▸ Int.fract_nonneg (y₁ * ωInv)
  have hf1_lt : f₁ < 1 := hf1_eq ▸ Int.fract_lt_one (y₁ * ωInv)
  have hlo_lt_hi0 : lo₀ < hi₀ := by
    dsimp only [lo₀, hi₀]
    apply div_lt_div_of_pos_right _ hωInv_pos
    exact_mod_cast Int.lt_succ_self q₀
  have hlo_lt_hi1 : lo₁ < hi₁ := by
    dsimp only [lo₁, hi₁]
    apply div_lt_div_of_pos_right _ hωInv_pos
    exact_mod_cast Int.lt_succ_self q₁
  have h_down_ne_mid : pDown ≠ pMid := by
    dsimp only [pDown, pMid]
    split_ifs
    · intro h
      have h2 := congrArg Prod.snd h
      exact hlo_lt_hi1.ne h2
    · intro h
      have h1 := congrArg Prod.fst h
      exact hlo_lt_hi0.ne h1
  have h_down_ne_up : pDown ≠ pUp := by
    dsimp only [pDown, pUp]
    intro h
    have h1 := congrArg Prod.fst h
    exact hlo_lt_hi0.ne h1
  have h_mid_ne_up : pMid ≠ pUp := by
    dsimp only [pMid, pUp]
    split_ifs
    · intro h
      have h1 := congrArg Prod.fst h
      exact hlo_lt_hi0.ne h1
    · intro h
      have h2 := congrArg Prod.snd h
      exact hlo_lt_hi1.ne h2
  have hsum_K : ∀ (F : ℝ × ℝ → ℝ),
      ∑ k ∈ K, ρ k * F k =
        (1 - max f₀ f₁) * F pDown + |f₀ - f₁| * F pMid + min f₀ f₁ * F pUp := by
    intro F
    let K₁ : Finset (ℝ × ℝ) := {pDown}
    let K₂ : Finset (ℝ × ℝ) := if f₀ ≠ f₁ then {pMid} else ∅
    let K₃ : Finset (ℝ × ℝ) := if 0 < min f₀ f₁ then {pUp} else ∅
    have hK_eq : K = (K₁ ∪ K₂) ∪ K₃ := rfl
    have hdisj12 : Disjoint K₁ K₂ := by
      dsimp only [K₁, K₂]
      split_ifs
      · exact Finset.disjoint_singleton.mpr h_down_ne_mid
      · exact Finset.disjoint_empty_right _
    have hdisj123 : Disjoint (K₁ ∪ K₂) K₃ := by
      rw [Finset.disjoint_union_left]
      refine ⟨?_, ?_⟩
      · dsimp only [K₁, K₃]
        split_ifs
        · exact Finset.disjoint_singleton.mpr h_down_ne_up
        · exact Finset.disjoint_empty_right _
      · dsimp only [K₂, K₃]
        split_ifs
        · exact Finset.disjoint_singleton.mpr h_mid_ne_up
        · exact Finset.disjoint_empty_right _
        · exact Finset.disjoint_empty_left _
        · exact Finset.disjoint_empty_left _
    rw [hK_eq, Finset.sum_union hdisj123, Finset.sum_union hdisj12]
    have h1 : ∑ k ∈ K₁, ρ k * F k = (1 - max f₀ f₁) * F pDown := by
      dsimp only [K₁]
      rw [Finset.sum_singleton]
      have hρ_down : ρ pDown = 1 - max f₀ f₁ := by
        dsimp only [ρ]
        rw [if_pos rfl, if_neg (fun h => h_down_ne_mid h.2), if_neg (fun h => h_down_ne_up h.2)]
        ring
      rw [hρ_down]
    have h2 : ∑ k ∈ K₂, ρ k * F k = |f₀ - f₁| * F pMid := by
      dsimp only [K₂]
      split_ifs with hne
      · rw [Finset.sum_singleton]
        have hρ_mid : ρ pMid = |f₀ - f₁| := by
          dsimp only [ρ]
          rw [if_neg h_down_ne_mid.symm, if_pos ⟨hne, rfl⟩,
            if_neg (fun h => h_mid_ne_up h.2)]
          ring
        rw [hρ_mid]
      · push_neg at hne
        simp [hne]
    have h3 : ∑ k ∈ K₃, ρ k * F k = min f₀ f₁ * F pUp := by
      dsimp only [K₃]
      split_ifs with hmin
      · rw [Finset.sum_singleton]
        have hρ_up : ρ pUp = min f₀ f₁ := by
          dsimp only [ρ]
          rw [if_neg h_down_ne_up.symm, if_neg (fun h => h_mid_ne_up.symm h.2),
            if_pos ⟨hmin, rfl⟩]
          ring
        rw [hρ_up]
      · have hmin0 : min f₀ f₁ = 0 := le_antisymm (not_lt.mp hmin) (le_min hf0_nonneg hf1_nonneg)
        simp [hmin0]
    rw [h1, h2, h3]
  have hρ_sum : ∑ k ∈ K, ρ k = 1 := by
    have hcongr : ∑ k ∈ K, ρ k = ∑ k ∈ K, ρ k * (fun _ => (1 : ℝ)) k := by
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hcongr, hsum_K]
    by_cases hle : f₀ ≤ f₁
    · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    · have hlt : f₁ < f₀ := lt_of_not_ge hle
      rw [max_eq_left hlt.le, min_eq_right hlt.le, abs_of_pos (sub_pos.mpr hlt)]
      ring
  have hρ_y0 : ∑ k ∈ K, ρ k * k.1 = y₀ := by
    rw [hsum_K Prod.fst]
    have hlin : (1 - max f₀ f₁) * pDown.1 + |f₀ - f₁| * pMid.1 + min f₀ f₁ * pUp.1 =
        (1 - f₀) * lo₀ + f₀ * hi₀ := by
      dsimp only [pDown, pMid, pUp]
      by_cases hle : f₀ ≤ f₁
      · rw [if_pos hle, max_eq_right hle, min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
        ring
      · have hlt : f₁ < f₀ := lt_of_not_ge hle
        rw [if_neg hle, max_eq_left hlt.le, min_eq_right hlt.le, abs_of_pos (sub_pos.mpr hlt)]
        ring
    rw [hlin]
    dsimp only [lo₀, hi₀, f₀]
    push_cast
    field_simp [hωInv_pos.ne']
    ring
  have hρ_y1 : ∑ k ∈ K, ρ k * k.2 = y₁ := by
    rw [hsum_K Prod.snd]
    have hlin : (1 - max f₀ f₁) * pDown.2 + |f₀ - f₁| * pMid.2 + min f₀ f₁ * pUp.2 =
        (1 - f₁) * lo₁ + f₁ * hi₁ := by
      dsimp only [pDown, pMid, pUp]
      by_cases hle : f₀ ≤ f₁
      · rw [if_pos hle, max_eq_right hle, min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
        ring
      · have hlt : f₁ < f₀ := lt_of_not_ge hle
        rw [if_neg hle, max_eq_left hlt.le, min_eq_right hlt.le, abs_of_pos (sub_pos.mpr hlt)]
        ring
    rw [hlin]
    dsimp only [lo₁, hi₁, f₁]
    push_cast
    field_simp [hωInv_pos.ne']
    ring
  have hcount_raw := (clm_transport h_clm_rounded_count_properties) d hd_nonneg hd_sum hd_le_M i ht_pos
    g ν wbar H hg_pos hg_lt hν_nonneg hν_lt_wbar hH_pos hH_root hgH_lt c hc m
  have hcount : ∀ (ϑ : ℝ), 0 ≤ ϑ → ϑ < 1 →
      0 ≤ ((⌊y₀ * ωInv⌋ + if ϑ < Int.fract (y₀ * ωInv) then (1 : ℤ) else 0 : ℤ) : ℝ) / ωInv ∧
      0 ≤ ((⌊y₁ * ωInv⌋ + if ϑ < Int.fract (y₁ * ωInv) then (1 : ℤ) else 0 : ℤ) : ℝ) / ωInv ∧
      1 ≤ ((⌊y₀ * ωInv⌋ + if ϑ < Int.fract (y₀ * ωInv) then (1 : ℤ) else 0 : ℤ) : ℝ) / ωInv ∧
      ((c = .case0 ∨ c = .case1 ∨ c = .case2) →
        1 ≤ ((⌊y₁ * ωInv⌋ + if ϑ < Int.fract (y₁ * ωInv) then (1 : ℤ) else 0 : ℤ) : ℝ) / ωInv) ∧
      (c = .case3 → t = H + V) := by
    intro ϑ hϑ0 hϑ1
    have hp := hcount_raw ϑ hϑ0 hϑ1
    dsimp only at hp ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h1 : 1 ≤ ((⌊y₀ * ωInv⌋ + if ϑ < Int.fract (y₀ * ωInv) then (1 : ℤ) else 0 : ℤ) : ℝ) / ωInv := by
        convert hp.2.2.2.1
      linarith
    · convert hp.1
    · convert hp.2.2.2.1
    · intro hc012
      convert hp.2.2.2.2.1 hc012
    · intro hc3
      exact (hp.2.2.2.2.2 hc3).2
  have hc3_t : c = .case3 → t = H + V := fun hc3 =>
    (hcount 0 le_rfl zero_lt_one).2.2.2.2 hc3
  have hpDown_props := hcount (max f₀ f₁) (le_max_of_le_left hf0_nonneg) (max_lt hf0_lt hf1_lt)
  have hlo₀_eq : ((⌊y₀ * ωInv⌋ + if max f₀ f₁ < Int.fract (y₀ * ωInv) then (1 : ℤ) else 0 : ℤ) : ℝ) / ωInv = lo₀ := by
    have hnot : ¬ (max f₀ f₁ < Int.fract (y₀ * ωInv)) := by
      rw [← hf0_eq]
      exact not_lt.mpr (le_max_left f₀ f₁)
    rw [if_neg hnot, add_zero]
  have hlo₁_eq : ((⌊y₁ * ωInv⌋ + if max f₀ f₁ < Int.fract (y₁ * ωInv) then (1 : ℤ) else 0 : ℤ) : ℝ) / ωInv = lo₁ := by
    have hnot : ¬ (max f₀ f₁ < Int.fract (y₁ * ωInv)) := by
      rw [← hf1_eq]
      exact not_lt.mpr (le_max_right f₀ f₁)
    rw [if_neg hnot, add_zero]
  have hlo₀_ge_1 : 1 ≤ lo₀ := by
    simpa only [hlo₀_eq] using hpDown_props.2.2.1
  have hlo₁_ge_1 : (c = .case0 ∨ c = .case1 ∨ c = .case2) → 1 ≤ lo₁ := by
    intro hc012
    simpa only [hlo₁_eq] using hpDown_props.2.2.2.1 hc012
  have hy₀_ge_1 : 1 ≤ y₀ := by
    have hfl : (q₀ : ℝ) ≤ y₀ * ωInv := Int.floor_le (y₀ * ωInv)
    have hlo_le : lo₀ ≤ y₀ := by
      dsimp only [lo₀]
      rw [div_le_iff₀ hωInv_pos]
      exact hfl
    exact le_trans hlo₀_ge_1 hlo_le
  have hy₀_nonneg : 0 ≤ y₀ := le_trans zero_le_one hy₀_ge_1
  have hy₁_pos_01 : c = .case0 ∨ c = .case1 → 0 < y₁ := by
    intro hc01
    have hc012 : c = .case0 ∨ c = .case1 ∨ c = .case2 := by
      rcases hc01 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    have hfl : (q₁ : ℝ) ≤ y₁ * ωInv := Int.floor_le (y₁ * ωInv)
    have hlo_le : lo₁ ≤ y₁ := by
      dsimp only [lo₁]
      rw [div_le_iff₀ hωInv_pos]
      exact hfl
    exact lt_of_lt_of_le zero_lt_one (le_trans (hlo₁_ge_1 hc012) hlo_le)
  have hk_cases : ∀ k ∈ K, k = pDown ∨ (f₀ ≠ f₁ ∧ k = pMid) ∨ (0 < min f₀ f₁ ∧ k = pUp) := by
    intro k hk
    dsimp only [K] at hk
    rw [Finset.mem_union, Finset.mem_union] at hk
    rcases hk with (hk1 | hk2) | hk3
    · rw [Finset.mem_singleton] at hk1
      exact Or.inl hk1
    · split_ifs at hk2 with hne
      · rw [Finset.mem_singleton] at hk2
        exact Or.inr (Or.inl ⟨hne, hk2⟩)
      · simp at hk2
    · split_ifs at hk3 with hmin
      · rw [Finset.mem_singleton] at hk3
        exact Or.inr (Or.inr ⟨hmin, hk3⟩)
      · simp at hk3
  have hk_vartheta : ∀ k ∈ K, ∃ ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧
      k.1 = ((⌊y₀ * ωInv⌋ + if ϑ < Int.fract (y₀ * ωInv) then (1 : ℤ) else 0 : ℤ) : ℝ) / ωInv ∧
      k.2 = ((⌊y₁ * ωInv⌋ + if ϑ < Int.fract (y₁ * ωInv) then (1 : ℤ) else 0 : ℤ) : ℝ) / ωInv ∧
      (k.1 = lo₀ ∨ k.1 = hi₀) ∧ (k.2 = lo₁ ∨ k.2 = hi₁) := by
    intro k hk
    rcases hk_cases k hk with rfl | ⟨hne, rfl⟩ | ⟨hmin, rfl⟩
    · refine ⟨max f₀ f₁, le_max_of_le_left hf0_nonneg, max_lt hf0_lt hf1_lt, ?_, ?_,
        Or.inl rfl, Or.inl rfl⟩
      · exact hlo₀_eq.symm
      · exact hlo₁_eq.symm
    · refine ⟨min f₀ f₁, le_min hf0_nonneg hf1_nonneg, lt_of_le_of_lt (min_le_left _ _) hf0_lt,
        ?_, ?_, ?_, ?_⟩
      · dsimp only [pMid]
        by_cases hle : f₀ ≤ f₁
        · have hlt : f₀ < f₁ := lt_of_le_of_ne hle hne
          rw [if_pos hle, min_eq_left hle]
          have hnot : ¬ (f₀ < Int.fract (y₀ * ωInv)) := by rw [← hf0_eq]; exact lt_irrefl _
          rw [if_neg hnot, add_zero]
        · have hlt : f₁ < f₀ := lt_of_not_ge hle
          rw [if_neg hle, min_eq_right hlt.le]
          have hyes : f₁ < Int.fract (y₀ * ωInv) := by rw [← hf0_eq]; exact hlt
          rw [if_pos hyes]
      · dsimp only [pMid]
        by_cases hle : f₀ ≤ f₁
        · have hlt : f₀ < f₁ := lt_of_le_of_ne hle hne
          rw [if_pos hle, min_eq_left hle]
          have hyes : f₀ < Int.fract (y₁ * ωInv) := by rw [← hf1_eq]; exact hlt
          rw [if_pos hyes]
        · have hlt : f₁ < f₀ := lt_of_not_ge hle
          rw [if_neg hle, min_eq_right hlt.le]
          have hnot : ¬ (f₁ < Int.fract (y₁ * ωInv)) := by rw [← hf1_eq]; exact lt_irrefl _
          rw [if_neg hnot, add_zero]
      · dsimp only [pMid]
        split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
      · dsimp only [pMid]
        split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    · refine ⟨0, le_rfl, zero_lt_one, ?_, ?_, Or.inr rfl, Or.inr rfl⟩
      · have hyes : 0 < Int.fract (y₀ * ωInv) := by
          rw [← hf0_eq]
          exact lt_of_lt_of_le hmin (min_le_left _ _)
        rw [if_pos hyes]
      · have hyes : 0 < Int.fract (y₁ * ωInv) := by
          rw [← hf1_eq]
          exact lt_of_lt_of_le hmin (min_le_right _ _)
        rw [if_pos hyes]
  have hk_ge_1 : ∀ k ∈ K, 1 ≤ k.1 := by
    intro k hk
    rcases hk_vartheta k hk with ⟨ϑ, hϑ0, hϑ1, hk1, _, _, _⟩
    rw [hk1]
    exact (hcount ϑ hϑ0 hϑ1).2.2.1
  have hk_k1_nonneg : ∀ k ∈ K, 0 ≤ k.2 := by
    intro k hk
    rcases hk_vartheta k hk with ⟨ϑ, hϑ0, hϑ1, _, hk2, _, _⟩
    rw [hk2]
    exact (hcount ϑ hϑ0 hϑ1).2.1
  have hk_k1_ge_1 : c ≠ .case3 → ∀ k ∈ K, 1 ≤ k.2 := by
    intro hc_ne k hk
    have hc012 : c = .case0 ∨ c = .case1 ∨ c = .case2 := by
      cases c with
      | case0 => exact Or.inl rfl
      | case1 => exact Or.inr (Or.inl rfl)
      | case2 => exact Or.inr (Or.inr rfl)
      | case3 => exact absurd rfl hc_ne
    rcases hk_vartheta k hk with ⟨ϑ, hϑ0, hϑ1, _, hk2, _, _⟩
    rw [hk2]
    exact (hcount ϑ hϑ0 hϑ1).2.2.2.1 hc012
  let M_ω : ℕ := 2 ^ m
  have hM : 0 < M_ω := by positivity
  have hM_cast : (M_ω : ℝ) = ωInv := by
    dsimp only [M_ω, ωInv]
    push_cast
    rfl
  have hω_div : ∀ x : ℝ, x / (1 / (M_ω : ℝ)) = x * ωInv := by
    intro x
    rw [hM_cast]
    field_simp [hωInv_pos.ne']
  have hω_mul : ∀ z : ℤ, (z : ℝ) * (1 / (M_ω : ℝ)) = (z : ℝ) / ωInv := by
    intro z
    rw [hM_cast, mul_one_div]
  have hω_mul_succ : ∀ z : ℤ, ((z : ℝ) + 1) * (1 / (M_ω : ℝ)) = ((z + 1 : ℤ) : ℝ) / ωInv := by
    intro z
    rw [hM_cast, mul_one_div]
    push_cast
    rfl
  have hgrid0 := mem_grid_Icc_of_floor hM y₀
  have hgrid1 := mem_grid_Icc_of_floor hM y₁
  dsimp only at hgrid0 hgrid1
  rw [hω_div y₀] at hgrid0
  rw [hω_div y₁] at hgrid1
  have hy₀_grid : y₀ ∈ Set.Icc ((q₀ : ℝ) * (1 / (M_ω : ℝ))) (((q₀ : ℝ) + 1) * (1 / (M_ω : ℝ))) := hgrid0.1
  have hy₁_grid : y₁ ∈ Set.Icc ((q₁ : ℝ) * (1 / (M_ω : ℝ))) (((q₁ : ℝ) + 1) * (1 / (M_ω : ℝ))) := hgrid1.1
  have hk₀_grid : ∀ k ∈ K, k.1 ∈ Set.Icc ((q₀ : ℝ) * (1 / (M_ω : ℝ))) (((q₀ : ℝ) + 1) * (1 / (M_ω : ℝ))) := by
    intro k hk
    rcases hk_vartheta k hk with ⟨_, _, _, _, _, hk0_lohi, _⟩
    rcases hk0_lohi with hlo | hhi
    · rw [hlo]
      dsimp only [lo₀]
      rw [← hω_mul q₀]
      exact hgrid0.2.1
    · rw [hhi]
      dsimp only [hi₀]
      rw [← hω_mul_succ q₀]
      exact hgrid0.2.2
  have hk₁_grid : ∀ k ∈ K, k.2 ∈ Set.Icc ((q₁ : ℝ) * (1 / (M_ω : ℝ))) (((q₁ : ℝ) + 1) * (1 / (M_ω : ℝ))) := by
    intro k hk
    rcases hk_vartheta k hk with ⟨_, _, _, _, _, _, hk1_lohi⟩
    rcases hk1_lohi with hlo | hhi
    · rw [hlo]
      dsimp only [lo₁]
      rw [← hω_mul q₁]
      exact hgrid1.2.1
    · rw [hhi]
      dsimp only [hi₁]
      rw [← hω_mul_succ q₁]
      exact hgrid1.2.2
  obtain ⟨hHk_pos, hlam_sum, hlam_z, hlam_D, hlam_r⟩ :=
    lem_8_1_core g ν wbar H U V n₀ n₁ t hg_pos hg_lt hν_nonneg hDstar_pos
      hH_pos ht_pos ht_lt1 hV_eq rfl rfl c (∀ j, j ≠ i → d j ≤ H) hc hc3_t
      K ρ hρ_sum y₀ y₁ rfl rfl hy₀_nonneg hy₁_pos_01 hρ_y0 hρ_y1
      hk_ge_1 hk_k1_nonneg hk_k1_ge_1 hM q₀ q₁ hy₀_grid hy₁_grid hk₀_grid hk₁_grid
  refine ⟨hHk_pos, hlam_sum, ?_, ?_, ?_⟩
  · refine Prod.ext ?_ ?_
    · simpa [Prod.fst_sum, Prod.smul_fst, smul_eq_mul] using hlam_z.1
    · simpa [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using hlam_z.2
  · refine Prod.ext ?_ ?_
    · simpa [Prod.fst_sum, Prod.smul_fst, smul_eq_mul] using hlam_D.1
    · simpa [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using hlam_D.2
  · intro l hl
    have hl_ne : l ≠ 0 := Nat.ne_of_gt hl
    simpa [hl_ne] using hlam_r l

end UL
