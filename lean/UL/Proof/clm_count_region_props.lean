import UL.Stmt.clm_count_region_props
import UL.Stmt.clm_adaptive_layer_props
set_option autoImplicit false

namespace UL

section Helpers

/-- Expand an affine function `f : (ℝ × ℝ) →ᵃ[ℝ] ℝ` in coordinates as
`f (x, y) = f (0, 0) + f.linear (1, 0) * x + f.linear (0, 1) * y`. -/
private lemma affine_apply_eq (f : (ℝ × ℝ) →ᵃ[ℝ] ℝ) (x y : ℝ) :
    f (x, y) = f (0, 0) + f.linear (1, 0) * x + f.linear (0, 1) * y := by
  have hadd : f (x, y) = f ((x, y) +ᵥ ((0 : ℝ), (0 : ℝ))) := by simp
  rw [hadd, f.map_vadd]
  have hxy : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hxy, map_add, map_smul, map_smul]
  simp
  ring

/-- Affine map on `(n₀, n₁)` obtained from `f(H, U)` by substituting equation (20) and multiplying
through by the count-region denominator `countRegionDenom tr n₀ n₁`. -/
private noncomputable def clearDenomAffine (tr : LayerTriple) (f : (ℝ × ℝ) →ᵃ[ℝ] ℝ) :
    (ℝ × ℝ) →ᵃ[ℝ] ℝ :=
  let c₀ : ℝ := f (0, 0)
  let c₁ : ℝ := f.linear (1, 0)
  let c₂ : ℝ := f.linear (0, 1)
  let Dstar : ℝ := 1 + tr.ν - tr.wbar
  let Saff : (ℝ × ℝ) →ᵃ[ℝ] ℝ :=
    ((1 + tr.ν) * tr.g) • (AffineMap.fst : (ℝ × ℝ) →ᵃ[ℝ] ℝ) +
      (1 - tr.g) • (AffineMap.snd : (ℝ × ℝ) →ᵃ[ℝ] ℝ)
  (c₀ + c₂) • Saff + (-c₂ * tr.g * Dstar) • (AffineMap.fst : (ℝ × ℝ) →ᵃ[ℝ] ℝ) +
    AffineMap.const ℝ (ℝ × ℝ) (c₁ * Dstar)

/-- On any point with nonzero `countRegionDenom`, `clearDenomAffine tr f` equals
`countRegionDenom tr p.1 p.2 * f (countRegionZ tr p.1 p.2)`. -/
private lemma clearDenomAffine_apply (tr : LayerTriple) (f : (ℝ × ℝ) →ᵃ[ℝ] ℝ)
    {p : ℝ × ℝ} (hdenom : countRegionDenom tr p.1 p.2 ≠ 0) :
    clearDenomAffine tr f p = countRegionDenom tr p.1 p.2 * f (countRegionZ tr p.1 p.2) := by
  rw [countRegionZ, affine_apply_eq f (countRegionH tr p.1 p.2) (countRegionU tr p.1 p.2),
    countRegionU, countRegionH]
  dsimp only [clearDenomAffine]
  simp only [AffineMap.coe_add, AffineMap.coe_smul, AffineMap.coe_fst, AffineMap.coe_snd,
    AffineMap.coe_const, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.const_apply]
  dsimp only [countRegionDenom] at hdenom ⊢
  field_simp [hdenom]
  ring

/-- Any affine function on `ℝ × ℝ` that is nonnegative at the four corners of a nonempty closed
rectangle `reg.rect` is nonnegative on all of `reg.rect`. -/
private lemma affine_nonneg_of_corners (Φ : (ℝ × ℝ) →ᵃ[ℝ] ℝ) (reg : CountRegion)
    (hn0 : reg.n0Lo ≤ reg.n0Hi) (hn1 : reg.n1Lo ≤ reg.n1Hi)
    (hcorners : ∀ p ∈ ({reg.n0Lo, reg.n0Hi} ×ˢ {reg.n1Lo, reg.n1Hi} : Set (ℝ × ℝ)), 0 ≤ Φ p) :
    ∀ p ∈ reg.rect, 0 ≤ Φ p := by
  have hconv : Convex ℝ {p : ℝ × ℝ | 0 ≤ Φ p} := by
    simpa using (concaveOn_id (convex_univ : Convex ℝ Set.univ)).comp_affineMap Φ |>.convex_ge 0
  have hhull :
      convexHull ℝ ({reg.n0Lo, reg.n0Hi} ×ˢ {reg.n1Lo, reg.n1Hi} : Set (ℝ × ℝ)) ⊆
        {p : ℝ × ℝ | 0 ≤ Φ p} :=
    convexHull_min hcorners hconv
  have hrect :
      reg.rect = convexHull ℝ ({reg.n0Lo, reg.n0Hi} ×ˢ {reg.n1Lo, reg.n1Hi}) := by
    rw [CountRegion.rect, convexHull_prod, convexHull_pair, convexHull_pair,
      segment_eq_Icc hn0, segment_eq_Icc hn1]
  intro p hp
  exact hhull (hrect ▸ hp)

/-- Corner nonnegativity on a positive-denominator count region for any affine function `f(H, U)`. -/
private lemma countRegion_nonneg_of_corners (tr : LayerTriple) (reg : CountRegion)
    (hn0 : reg.n0Lo ≤ reg.n0Hi) (hn1 : reg.n1Lo ≤ reg.n1Hi)
    (hpos : reg.PosDenom tr) (f : (ℝ × ℝ) →ᵃ[ℝ] ℝ)
    (hcorners : ∀ p ∈ ({reg.n0Lo, reg.n0Hi} ×ˢ {reg.n1Lo, reg.n1Hi} : Set (ℝ × ℝ)),
      0 ≤ f (countRegionZ tr p.1 p.2)) :
    ∀ p ∈ reg.rect, 0 ≤ f (countRegionZ tr p.1 p.2) := by
  have hcorner_mem : ∀ p ∈ ({reg.n0Lo, reg.n0Hi} ×ˢ {reg.n1Lo, reg.n1Hi} : Set (ℝ × ℝ)),
      p ∈ reg.rect := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    refine ⟨?_, ?_⟩
    · rcases hx with rfl | rfl <;> [exact ⟨le_rfl, hn0⟩; exact ⟨hn0, le_rfl⟩]
    · rcases hy with rfl | rfl <;> [exact ⟨le_rfl, hn1⟩; exact ⟨hn1, le_rfl⟩]
  have hΦ_corners : ∀ p ∈ ({reg.n0Lo, reg.n0Hi} ×ˢ {reg.n1Lo, reg.n1Hi} : Set (ℝ × ℝ)),
      0 ≤ clearDenomAffine tr f p := by
    intro p hp
    have hp_pos : 0 < countRegionDenom tr p.1 p.2 := hpos p (hcorner_mem p hp)
    rw [clearDenomAffine_apply tr f hp_pos.ne']
    exact mul_nonneg hp_pos.le (hcorners p hp)
  have hΦ_rect := affine_nonneg_of_corners (clearDenomAffine tr f) reg hn0 hn1 hΦ_corners
  intro p hp
  have hp_pos : 0 < countRegionDenom tr p.1 p.2 := hpos p hp
  have hmul : 0 ≤ countRegionDenom tr p.1 p.2 * f (countRegionZ tr p.1 p.2) := by
    rw [← clearDenomAffine_apply tr f hp_pos.ne']
    exact hΦ_rect p hp
  exact (mul_nonneg_iff_of_pos_left hp_pos).mp hmul

/-- If `(layerN0 tr d, layerN1 tr d)` lies in a positive-denominator count region, then `d` admits
a moving-threshold solution `IsLayerThreshold tr d (layerH tr d)`. -/
private lemma isLayerThreshold_of_mem_posDenom {ι : Type*} [Fintype ι]
    (tr : LayerTriple) (reg : CountRegion) (hpos : reg.PosDenom tr)
    (d : ι → ℝ) (hmem : (layerN0 tr d, layerN1 tr d) ∈ reg.rect) :
    IsLayerThreshold tr d (layerH tr d) := by
  by_cases hex : ∃ H' : ℝ, IsLayerThreshold tr d H'
  · have hH : layerH tr d = Classical.choose hex := by unfold layerH; exact dif_pos hex
    rw [hH]
    exact Classical.choose_spec hex
  · exfalso
    have hH0 : layerH tr d = 0 := by unfold layerH; exact dif_neg hex
    have hn0 : layerN0 tr d = 0 := by simp [layerN0, hH0]
    have hn1 : layerN1 tr d = 0 := by simp [layerN1, hH0]
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ reg.rect := by simpa [hn0, hn1] using hmem
    have hlt : (0 : ℝ) < countRegionDenom tr 0 0 := hpos (0, 0) h00
    simp [countRegionDenom] at hlt

/-- Budget balance on a positive-denominator count region: for any simplex profile `d` whose counts
`(layerN0 tr d, layerN1 tr d)` lie in `reg.rect`, the total price `∑ j, B(d j)` is at least `1`. -/
private lemma countRegion_budget_balance {ι : Type*} [Fintype ι]
    (tr : LayerTriple) (reg : CountRegion) (hpos : reg.PosDenom tr)
    (d : ι → ℝ) (hd : d ∈ stdSimplex ℝ ι) (hmem : (layerN0 tr d, layerN1 tr d) ∈ reg.rect) :
    1 ≤ ∑ j : ι, reg.priceCurve tr (layerH tr d, layerU tr d) (d j) := by
  have hthresh : IsLayerThreshold tr d (layerH tr d) :=
    isLayerThreshold_of_mem_posDenom tr reg hpos d hmem
  set H : ℝ := layerH tr d
  set U : ℝ := layerU tr d
  have hsum_d : ∑ j : ι, d j = 1 := hd.2
  have hU_sum : ∑ j : ι, max (d j - tr.g * H) 0 = U := rfl
  have hV_sum : ∑ j : ι, max (d j - H) 0 = countRegionV tr U := by
    have hV_eq : totalExcess d H + tr.ν * totalExcess d (tr.g * H) = tr.wbar := hthresh.2
    have hU_eq : totalExcess d (tr.g * H) = U := rfl
    rw [hU_eq] at hV_eq
    dsimp only [countRegionV, totalExcess] at hV_eq ⊢
    linarith
  have hD1 : ∑ j : ι, (countRegionD tr (d j) (H, U)).1 = 0 := by
    dsimp only [countRegionD]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_d, one_mul, hU_sum, sub_self]
  have hD2 : ∑ j : ι, (countRegionD tr (d j) (H, U)).2 = 0 := by
    dsimp only [countRegionD]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_d, one_mul, hV_sum, sub_self]
  have hsum_lower :
      ∑ j : ι, (d j + ((reg.L (H, U)).1 * (countRegionD tr (d j) (H, U)).1 +
          (reg.L (H, U)).2 * (countRegionD tr (d j) (H, U)).2)) ≤
        ∑ j : ι, reg.priceCurve tr (H, U) (d j) :=
    Finset.sum_le_sum fun j _ => le_max_right _ _
  have hsum_eq :
      ∑ j : ι, (d j + ((reg.L (H, U)).1 * (countRegionD tr (d j) (H, U)).1 +
          (reg.L (H, U)).2 * (countRegionD tr (d j) (H, U)).2)) = 1 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_d, hD1, hD2, mul_zero, add_zero]
  exact hsum_eq ▸ hsum_lower

end Helpers

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_count_region_props (h_clm_adaptive_layer_props : S_clm_adaptive_layer_props) : S_clm_count_region_props := by
  intro tr reg hn0 hn1 hpos
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ⟨clearDenomAffine tr reg.alpha, clearDenomAffine tr reg.beta, ?_⟩
    intro p hp
    have hdenom : countRegionDenom tr p.1 p.2 ≠ 0 := (hpos p hp).ne'
    exact ⟨clearDenomAffine_apply tr reg.alpha hdenom, clearDenomAffine_apply tr reg.beta hdenom⟩
  · intro hcorners p hp
    exact
      ⟨countRegion_nonneg_of_corners tr reg hn0 hn1 hpos reg.alpha
          (fun q hq => (hcorners q hq).1) p hp,
       countRegion_nonneg_of_corners tr reg hn0 hn1 hpos reg.beta
          (fun q hq => (hcorners q hq).2) p hp⟩
  · intro _htr _hnn ι _ d hd hmem
    exact countRegion_budget_balance tr reg hpos d hd hmem

end UL
