import UL.Stmt.clm_fixed_box_props
import UL.Stmt.clm_price_curve_sum
import UL.Stmt.clm_excess_ac_props
set_option autoImplicit false

namespace UL

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_fixed_box_props (h_clm_price_curve_sum : S_clm_price_curve_sum) (h_clm_excess_ac_props : S_clm_excess_ac_props) : S_clm_fixed_box_props := by
  unfold S_clm_fixed_box_props
  intro box hvalid
  rcases hvalid with ⟨hh, hHm, _, hα, hβ⟩
  constructor
  · intro ι _ d hd
    rcases hd with ⟨hd_simp, hd_M, hl, hU, hV, hm⟩
    have hd_sum : ∑ j : ι, d j = 1 := hd_simp.2
    constructor
    · have hpoint : ∀ j : ι,
          d j + box.α * (max (d j - box.h) 0 - box.l * d j) +
            box.β * (max (d j - box.H_minus) 0 - box.m * d j) ≤
          box.priceCurve (d j) := fun j => le_max_right _ _
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpoint j
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hd_sum,
        mul_one] at hsum
      have ha_term : 0 ≤ box.α * (∑ j : ι, max (d j - box.h) 0 - box.l) :=
        mul_nonneg hα (sub_nonneg.mpr hl)
      have hb_term : 0 ≤ box.β * (∑ j : ι, max (d j - box.H_minus) 0 - box.m) := by
        rcases eq_or_lt_of_le hβ with hβ0 | hβ_pos
        · simp [← hβ0]
        · exact mul_nonneg hβ_pos.le (sub_nonneg.mpr (hm hβ_pos))
      change 1 ≤ ∑ j : ι, box.priceCurve (d j)
      linarith
    · intro j
      refine le_min (hd_M j) (le_min ?_ ?_)
      · have h1 : d j - box.h ≤ totalExcess d box.h :=
          (le_max_left (d j - box.h) 0).trans
            (Finset.single_le_sum (fun k _ => le_max_right (d k - box.h) 0) (Finset.mem_univ j))
        linarith
      · have h1 : d j - box.H ≤ totalExcess d box.H :=
          (le_max_left (d j - box.H) 0).trans
            (Finset.single_le_sum (fun k _ => le_max_right (d k - box.H) 0) (Finset.mem_univ j))
        linarith
  · have hinge_mono : ∀ {c : ℝ}, 0 ≤ c →
        MonotoneOn (fun t : ℝ => max (t - c) 0 / t) (Set.Ioi 0) := by
      intro c hc t₁ ht₁ t₂ ht₂ h12
      have h1 : 0 < t₁ := ht₁
      have h2 : 0 < t₂ := ht₂
      have hrew : ∀ {t : ℝ}, 0 < t → max (t - c) 0 / t = max (1 - c / t) 0 := by
        intro t ht
        rw [← max_div_div_right ht.le, sub_div, div_self ht.ne', zero_div]
      dsimp only
      rw [hrew h1, hrew h2]
      have hc_div : c / t₂ ≤ c / t₁ := div_le_div_of_nonneg_left hc h1 h12
      exact max_le_max (sub_le_sub_left hc_div 1) le_rfl
    intro t₁ ht₁ t₂ ht₂ h12
    have h1 : 0 < t₁ := ht₁
    have h2 : 0 < t₂ := ht₂
    have hB : ∀ {t : ℝ}, 0 < t →
        box.priceCurve t / t =
        max sec7Delta
          (1 + box.α * (max (t - box.h) 0 / t - box.l) +
            box.β * (max (t - box.H_minus) 0 / t - box.m)) := by
      intro t ht
      unfold FixedBox.priceCurve
      rw [← max_div_div_right ht.le, mul_div_cancel_right₀ _ ht.ne',
        add_div, add_div, div_self ht.ne',
        mul_div_assoc, mul_div_assoc, sub_div, sub_div,
        mul_div_cancel_right₀ _ ht.ne', mul_div_cancel_right₀ _ ht.ne']
    dsimp only
    rw [hB h1, hB h2]
    have hm1 := hinge_mono hh ht₁ ht₂ h12
    have hm2 := hinge_mono (hh.trans hHm) ht₁ ht₂ h12
    gcongr

end UL
