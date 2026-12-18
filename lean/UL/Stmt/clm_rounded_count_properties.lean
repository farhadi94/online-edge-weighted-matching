import Mathlib
import UL.Def.def_rounded_thresholds
set_option autoImplicit false

namespace UL

/-- Rounded count and case invariants (paper p.26). Exactly the paper's statement, as a Prop. -/
def S_clm_rounded_count_properties : Prop :=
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
    (m : ℕ) (ϑ : ℝ) (hϑ_nonneg : 0 ≤ ϑ) (hϑ_lt : ϑ < 1),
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
    let k₀ : ℝ :=
      ((⌊y₀ * ωInv⌋ + if ϑ < Int.fract (y₀ * ωInv) then (1 : ℤ) else 0 : ℤ) : ℝ) / ωInv
    let k₁ : ℝ :=
      ((⌊y₁ * ωInv⌋ + if ϑ < Int.fract (y₁ * ωInv) then (1 : ℤ) else 0 : ℤ) : ℝ) / ωInv
    0 ≤ k₁ ∧
      (Nat.ceil k₁ : ℝ) ≤ k₀ ∧
      (y₀ ≤ ((Finset.univ.erase i).card : ℝ) ∧ k₀ ≤ ((Finset.univ.erase i).card : ℝ)) ∧
      1 ≤ k₀ ∧
      ((c = .case0 ∨ c = .case1 ∨ c = .case2) → 1 ≤ k₁) ∧
      (c = .case3 → (∀ j, j ≠ i → d j ≤ H) ∧ t = H + V)

end UL
