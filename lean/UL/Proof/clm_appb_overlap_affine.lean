import UL.Stmt.clm_appb_overlap_affine
set_option autoImplicit false

namespace UL

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_appb_overlap_affine : S_clm_appb_overlap_affine := by
  unfold S_clm_appb_overlap_affine
  intro x₀ x₁ f g₁ g₂ a b c d hx₀₁ hg₁₀ hg₁₁ hg₂₀ hg₂₁ hf₁ hf₂ ha _hb _hd hc hbcad x hx
  have hx_seg : x ∈ AffineMap.lineMap x₀ x₁ '' Set.Icc (0 : ℝ) 1 := by
    rw [← segment_eq_image_lineMap, segment_eq_Icc hx₀₁.le]
    exact hx
  obtain ⟨t, ht, rfl⟩ := hx_seg
  have hg₁t : g₁ (AffineMap.lineMap x₀ x₁ t) = (1 - t) * a + t * b := by
    rw [AffineMap.apply_lineMap, hg₁₀, hg₁₁, AffineMap.lineMap_apply_ring]
  have hg₂t : g₂ (AffineMap.lineMap x₀ x₁ t) = (1 - t) * c + t * d := by
    rw [AffineMap.apply_lineMap, hg₂₀, hg₂₁, AffineMap.lineMap_apply_ring]
  by_cases h1 : 0 ≤ g₁ (AffineMap.lineMap x₀ x₁ t)
  · exact h1.trans (hf₁ _ hx)
  · by_cases h2 : 0 ≤ g₂ (AffineMap.lineMap x₀ x₁ t)
    · exact h2.trans (hf₂ _ hx)
    · exfalso
      rw [not_le, hg₁t] at h1
      rw [not_le, hg₂t] at h2
      have h_id : c * ((1 - t) * a + t * b) + (-a) * ((1 - t) * c + t * d) =
          t * (b * c - a * d) := by ring
      have h_lhs : c * ((1 - t) * a + t * b) + (-a) * ((1 - t) * c + t * d) < 0 :=
        add_neg_of_nonpos_of_neg
          (mul_nonpos_of_nonneg_of_nonpos hc h1.le)
          (mul_neg_of_pos_of_neg (neg_pos.mpr ha) h2)
      have h_rhs : 0 ≤ t * (b * c - a * d) := mul_nonneg ht.1 (sub_nonneg.mpr hbcad)
      linarith

end UL
