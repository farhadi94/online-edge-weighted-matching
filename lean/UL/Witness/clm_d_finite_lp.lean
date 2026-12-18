import UL.Stmt.clm_d_finite_lp
set_option autoImplicit false

namespace UL

theorem W_clm_d_finite_lp :
    ∃ rules : List ClmDFiniteLP.RegionRule, ClmDFiniteLP.ValidRegionCollection rules := by
  let fb : ClmDFiniteLP.FixedBoxRegion := ⟨1 / 100, 1 / 100, 1, 0, 0, 1, 1, 0, 0⟩
  refine ⟨[ClmDFiniteLP.RegionRule.fixed fb], ?_, ?_, ?_⟩
  · intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    dsimp [ClmDFiniteLP.RegionRule.Valid, ClmDFiniteLP.FixedBoxRegion.Valid, fb]
    norm_num
  · intro n d hd hle
    refine ⟨ClmDFiniteLP.RegionRule.fixed fb, List.mem_singleton.mpr rfl, hle, ?_, ?_, ?_, ?_⟩
    · simpa [fb, ClmDFiniteLP.excess] using
        (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => le_max_right (d j - (fb.h : ℝ)) 0)
    · calc ClmDFiniteLP.excess d (fb.h : ℝ)
          = ∑ j : Fin (n + 1), max (d j - (fb.h : ℝ)) 0 := rfl
        _ ≤ ∑ j : Fin (n + 1), d j := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hj0 : 0 ≤ d j := hd.1 j
            have hh0 : (0 : ℝ) ≤ (fb.h : ℝ) := by norm_num [fb]
            exact max_le (by linarith) hj0
        _ = 1 := hd.2
        _ ≤ (fb.U : ℝ) := by norm_num [fb]
    · calc ClmDFiniteLP.excess d (fb.H : ℝ)
          = ∑ j : Fin (n + 1), max (d j - (fb.H : ℝ)) 0 := rfl
        _ ≤ ∑ j : Fin (n + 1), d j := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hj0 : 0 ≤ d j := hd.1 j
            have hH0 : (0 : ℝ) ≤ (fb.H : ℝ) := by norm_num [fb]
            exact max_le (by linarith) hj0
        _ = 1 := hd.2
        _ ≤ (fb.V : ℝ) := by norm_num [fb]
    · intro hβ
      norm_num [fb] at hβ
  · intro n d hd r hr _
    rw [List.mem_singleton] at hr
    subst hr
    have hcurve : ∀ t : ℝ, 0 ≤ t →
        (ClmDFiniteLP.RegionRule.fixed fb).curve t = t := fun t ht => by
      simp [ClmDFiniteLP.RegionRule.curve, ClmDFiniteLP.FixedBoxRegion.curve,
        movingPriceEval, movingPriceD, fb, frozenDelta, ClmDFiniteLP.deltaQ]
      linarith
    refine ⟨fun i => ?_, ?_⟩
    · rw [hcurve (d i) (hd.1 i)]
      have hdi : 0 ≤ d i := hd.1 i
      refine ⟨?_, ?_⟩
      · simp only [ClmDFiniteLP.delta, ClmDFiniteLP.deltaQ, frozenDelta]
        norm_num
        linarith
      · simp only [ClmDFiniteLP.capM, ClmDFiniteLP.capMQ]
        norm_num
        linarith
    · exact le_of_eq (by
        calc (1 : ℝ) = ∑ i : Fin (n + 1), d i := hd.2.symm
          _ = ∑ i : Fin (n + 1), (ClmDFiniteLP.RegionRule.fixed fb).curve (d i) := by
              refine Finset.sum_congr rfl fun i _ => (hcurve (d i) (hd.1 i)).symm)

end UL
