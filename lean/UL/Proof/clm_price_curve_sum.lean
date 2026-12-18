import UL.Stmt.clm_price_curve_sum
set_option autoImplicit false

namespace UL

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_price_curve_sum : S_clm_price_curve_sum := by
  unfold S_clm_price_curve_sum
  intro ι _ d hd
  have hsum : ∑ j : ι, d j = 1 := hd.2
  have hsingle : ∀ (c l : ℝ),
      ∑ j : ι, (max (d j - c) 0 - l * d j) = totalExcess d c - l := by
    intro c l
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]
    rfl
  refine ⟨?_, ?_⟩
  · intro c l _ hl
    exact ⟨hsingle c l, sub_nonneg.mpr hl⟩
  · intro κ _ α c l hvalid hl
    have h1 :
        ∑ j : ι, (d j + ∑ k : κ, α k * (max (d j - c k) 0 - l k * d j)) ≤
          ∑ j : ι, priceCurve α c l (d j) :=
      Finset.sum_le_sum fun j _ => le_max_right _ _
    have h2 :
        ∑ j : ι, (d j + ∑ k : κ, α k * (max (d j - c k) 0 - l k * d j)) =
          (∑ j : ι, d j) + ∑ k : κ, α k * (totalExcess d (c k) - l k) := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, hsingle (c k) (l k)]
    have h3 : 0 ≤ ∑ k : κ, α k * (totalExcess d (c k) - l k) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hvalid.1 k) (sub_nonneg.mpr (hl k))
    exact ⟨by linarith, hsum⟩

end UL
