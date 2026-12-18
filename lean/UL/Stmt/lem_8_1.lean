import Mathlib
import UL.Def.def_rounded_thresholds
set_option autoImplicit false

namespace UL

/-- Lemma 8.1 (paper p.26). Exactly the paper's statement, as a Prop. -/
def S_lem_8_1 : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hd_nonneg : ∀ j, 0 ≤ d j) (hd_sum : ∑ j, d j = 1)
    (hd_le_M : ∀ j, d j ≤ 66 / 100) (i : ι) (ht_pos : 0 < d i)
    (g ν wbar H : ℝ) (hg_pos : 0 < g) (hg_lt : g < 1)
    (hν_nonneg : 0 ≤ ν) (hν_lt_wbar : ν < wbar) (hH_pos : 0 < H)
    (hH_root : (∑ j, max (d j - H) 0) + ν * (∑ j, max (d j - g * H) 0) = wbar)
    (hgH_lt : g * H < 34 / 100)
    (c : RoundedCase)
    (hc : roundedCaseCond g H
      (((∑ j, max (d j - g * H) 0) - (∑ j, max (d j - H) 0)) / ((1 - g) * H))
      (d i) (∀ j, j ≠ i → d j ≤ H) c)
    (m : ℕ),
    open Classical in
    let t : ℝ := d i
    let U : ℝ := ∑ j, max (d j - g * H) 0
    let V : ℝ := ∑ j, max (d j - H) 0
    let n₀ : ℝ := (1 - U) / (g * H)
    let n₁ : ℝ := (U - V) / ((1 - g) * H)
    let Δ₀ : ℝ := min 1 (t / (g * H))
    let Δ₁ : ℝ := min 1 (max (t - g * H) 0 / ((1 - g) * H))
    let y₀ : ℝ := n₀ - Δ₀
    let y₁ : ℝ := n₁ - Δ₁
    let ωInv : ℝ := (2 ^ m : ℝ)
    let q₀ : ℤ := ⌊y₀ * ωInv⌋
    let q₁ : ℤ := ⌊y₁ * ωInv⌋
    let f₀ : ℝ := y₀ * ωInv - (q₀ : ℝ)
    let f₁ : ℝ := y₁ * ωInv - (q₁ : ℝ)
    let lo₀ : ℝ := (q₀ : ℝ) / ωInv
    let hi₀ : ℝ := ((q₀ + 1 : ℤ) : ℝ) / ωInv
    let lo₁ : ℝ := (q₁ : ℝ) / ωInv
    let hi₁ : ℝ := ((q₁ + 1 : ℤ) : ℝ) / ωInv
    let pDown : ℝ × ℝ := (lo₀, lo₁)
    let pMid : ℝ × ℝ := if f₀ ≤ f₁ then (lo₀, hi₁) else (hi₀, lo₁)
    let pUp : ℝ × ℝ := (hi₀, hi₁)
    let K : Finset (ℝ × ℝ) :=
      {pDown} ∪ (if f₀ ≠ f₁ then {pMid} else ∅) ∪ (if 0 < min f₀ f₁ then {pUp} else ∅)
    let ρ : ℝ × ℝ → ℝ := fun k =>
      (if k = pDown then 1 - max f₀ f₁ else 0) +
      (if f₀ ≠ f₁ ∧ k = pMid then |f₀ - f₁| else 0) +
      (if 0 < min f₀ f₁ ∧ k = pUp then min f₀ f₁ else 0)
    let lam : ℝ × ℝ → ℝ := fun k => ρ k * H / roundedH g ν wbar c k t
    (∀ k ∈ K, 0 < roundedH g ν wbar c k t) ∧
      ∑ k ∈ K, lam k = 1 ∧
      ∑ k ∈ K, lam k • roundedZ g ν wbar c k t = (H, U) ∧
      ∑ k ∈ K, lam k • roundedD g ν wbar c k t =
        (max (t - g * H) 0 - t * U, max (t - H) 0 - t * V) ∧
      ∀ l : ℕ, 1 ≤ l →
        ∑ k ∈ K, lam k * roundedREntry g ν wbar c k t l =
          (if l = 1 then V - max (t - H) 0 else 0) +
            H * (g * roundedPhi l y₀ + (1 - g) * roundedPhi l y₁)

end UL
