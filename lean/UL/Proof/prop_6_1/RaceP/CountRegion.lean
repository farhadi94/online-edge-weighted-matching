import UL.Proof.prop_6_1.RaceP.Basics
import UL.Def.def_adaptive_layer
import UL.Def.def_count_region
import UL.Def.def_count_rounding
import UL.Def.def_rounded_thresholds
import UL.Def.def_worst_case_list_rstar
import UL.Def.def_prices_allowances
import UL.Stmt.clm_v1
import UL.Stmt.clm_v4
import UL.Stmt.clm_v5
import UL.Stmt.lem_8_1
import UL.Stmt.lem_8_2
import UL.Stmt.clm_adaptive_layer_props
import UL.Stmt.clm_count_region_props
import UL.Stmt.clm_rstar_majorizes
import UL.Stmt.clm_price_averaging
import UL.Stmt.clm_all_vertices_small
set_option autoImplicit false

namespace UL.Proof_prop_6_1_RaceP

open MeasureTheory

/-! ### Segment correspondence between `ClmV4` and `ClmV5` -/

def segToAux (r : ClmV4.SegRow) : ClmV5.AuxSeg where
  omegaNum := r.h
  case := r.roundedCase
  k0Num := r.i
  k1Num := r.k
  t0Num := r.t0
  t1Num := r.t1
  p0Num := r.p0
  p1Num := r.p1
  feeNum := r.fee
  tiltNum := r.tilt

def V4V5Bridge : Prop :=
  ∀ (fam : ClmV4.Family) (seg : ClmV4.SegRow),
    seg ∈ ClmV4.segsOf fam →
    ClmV5.auxSegPasses fam.triple (segToAux seg)

lemma segToAux_t0 (r : ClmV4.SegRow) : ClmV5.segT0 (segToAux r) = r.tLoReal := rfl
lemma segToAux_t1 (r : ClmV4.SegRow) : ClmV5.segT1 (segToAux r) = r.tHiReal := rfl
lemma segToAux_p0 (r : ClmV4.SegRow) : ClmV5.segP0 (segToAux r) = r.pLoReal := rfl
lemma segToAux_p1 (r : ClmV4.SegRow) : ClmV5.segP1 (segToAux r) = r.pHiReal := rfl
lemma segToAux_allowance (r : ClmV4.SegRow) : ClmV5.segAllowance (segToAux r) = r.feeReal := rfl
lemma segToAux_k (r : ClmV4.SegRow) : ClmV5.segK (segToAux r) = r.kPair := rfl

lemma segToAux_priceAt (r : ClmV4.SegRow) (t : ℝ) :
    ClmV5.segPriceAt (segToAux r) t = r.priceAt t := by
  unfold ClmV5.segPriceAt ClmV4.SegRow.priceAt
  rw [segToAux_t0, segToAux_t1, segToAux_p0, segToAux_p1]
  ring

/-! ### Family triples and adaptive layer continuity -/

lemma family_triple_valid (fam : ClmV4.Family) : fam.triple.Valid := by
  cases fam <;> simp [ClmV4.Family.triple, bankTriple, smallTriple, LayerTriple.Valid] <;> norm_num

lemma family_triple_g_mul_M_lt (fam : ClmV4.Family) :
    fam.triple.g * sec7M < 1 - sec7M := by
  rw [sec7M_eq]
  cases fam <;> simp [ClmV4.Family.triple, bankTriple, smallTriple] <;> norm_num

lemma layerH_isLayerThreshold {ι : Type} [Fintype ι]
    (h_adapt : S_clm_adaptive_layer_props.{0})
    (tr : LayerTriple) (htr : tr.Valid) (hgM : tr.g * sec7M < 1 - sec7M)
    {d : ι → ℝ} (hd : d ∈ smallSet ι) :
    IsLayerThreshold tr d (layerH tr d) := by
  have hex : ∃ H' : ℝ, IsLayerThreshold tr d H' :=
    (h_adapt d hd.1 hd.2 tr htr hgM).1.exists
  unfold layerH
  rw [dif_pos hex]
  exact Classical.choose_spec hex

lemma continuousOn_layerH {ι : Type} [Fintype ι]
    (h_adapt : S_clm_adaptive_layer_props.{0})
    (tr : LayerTriple) (htr : tr.Valid) (hgM : tr.g * sec7M < 1 - sec7M) :
    ContinuousOn (layerH tr) (smallSet ι) := by
  by_cases hne : (smallSet ι).Nonempty
  · rcases hne with ⟨d₀, hd₀⟩
    exact (h_adapt d₀ hd₀.1 hd₀.2 tr htr hgM).2.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact continuousOn_empty _

lemma continuousOn_layerU {ι : Type} [Fintype ι]
    (h_adapt : S_clm_adaptive_layer_props.{0})
    (tr : LayerTriple) (htr : tr.Valid) (hgM : tr.g * sec7M < 1 - sec7M) :
    ContinuousOn (layerU tr) (smallSet ι) := by
  unfold layerU layerLowerH
  exact continuousOn_totalExcess_comp
    (continuousOn_const.mul (continuousOn_layerH h_adapt tr htr hgM))

lemma continuousOn_layerV {ι : Type} [Fintype ι]
    (h_adapt : S_clm_adaptive_layer_props.{0})
    (tr : LayerTriple) (htr : tr.Valid) (hgM : tr.g * sec7M < 1 - sec7M) :
    ContinuousOn (layerV tr) (smallSet ι) := by
  unfold layerV
  exact continuousOn_totalExcess_comp (continuousOn_layerH h_adapt tr htr hgM)

lemma continuousOn_layerN0 {ι : Type} [Fintype ι]
    (h_adapt : S_clm_adaptive_layer_props.{0})
    (tr : LayerTriple) (htr : tr.Valid) (hgM : tr.g * sec7M < 1 - sec7M) :
    ContinuousOn (layerN0 tr) (smallSet ι) := by
  unfold layerN0
  refine ContinuousOn.div
    (ContinuousOn.sub continuousOn_const (continuousOn_layerU h_adapt tr htr hgM))
    (ContinuousOn.mul continuousOn_const (continuousOn_layerH h_adapt tr htr hgM)) ?_
  intro d hd
  have hH : 0 < layerH tr d := (layerH_isLayerThreshold h_adapt tr htr hgM hd).1
  exact (mul_pos htr.1 hH).ne'

lemma continuousOn_layerN1 {ι : Type} [Fintype ι]
    (h_adapt : S_clm_adaptive_layer_props.{0})
    (tr : LayerTriple) (htr : tr.Valid) (hgM : tr.g * sec7M < 1 - sec7M) :
    ContinuousOn (layerN1 tr) (smallSet ι) := by
  unfold layerN1
  refine ContinuousOn.div
    (ContinuousOn.sub (continuousOn_layerU h_adapt tr htr hgM)
      (continuousOn_layerV h_adapt tr htr hgM))
    (ContinuousOn.mul continuousOn_const (continuousOn_layerH h_adapt tr htr hgM)) ?_
  intro d hd
  have hH : 0 < layerH tr d := (layerH_isLayerThreshold h_adapt tr htr hgM hd).1
  exact (mul_pos (sub_pos.mpr htr.2.1) hH).ne'

def countRegionSet (ι : Type) [Fintype ι] (fam : ClmV4.Family) (cell : ClmV4.CellRow) :
    Set (ι → ℝ) :=
  {d : ι → ℝ |
    d ∈ smallSet ι ∧
    (9 / 100 : ℝ) ≤ layerH fam.triple d ∧
    ClmV4.cellCovers cell fam.triple d (layerH fam.triple d)}

lemma isClosed_countRegionSet (ι : Type) [Fintype ι]
    (h_adapt : S_clm_adaptive_layer_props.{0})
    (fam : ClmV4.Family) (cell : ClmV4.CellRow) :
    IsClosed (countRegionSet ι fam cell) := by
  let tr := fam.triple
  have htr := family_triple_valid fam
  have hgM := family_triple_g_mul_M_lt fam
  have hS : IsClosed (smallSet ι) := isClosed_smallSet ι
  have hcH := continuousOn_layerH (ι := ι) h_adapt tr htr hgM
  have hcN0 := continuousOn_layerN0 (ι := ι) h_adapt tr htr hgM
  have hcN1 := continuousOn_layerN1 (ι := ι) h_adapt tr htr hgM
  have h1 : IsClosed (smallSet ι ∩ (layerH tr) ⁻¹' Set.Ici (9 / 100 : ℝ)) :=
    hcH.preimage_isClosed_of_isClosed hS isClosed_Ici
  have h2 : IsClosed (smallSet ι ∩ (layerN0 tr) ⁻¹'
      Set.Icc cell.toCountRegion.n0Lo cell.toCountRegion.n0Hi) :=
    hcN0.preimage_isClosed_of_isClosed hS isClosed_Icc
  have h3 : IsClosed (smallSet ι ∩ (layerN1 tr) ⁻¹'
      Set.Icc cell.toCountRegion.n1Lo cell.toCountRegion.n1Hi) :=
    hcN1.preimage_isClosed_of_isClosed hS isClosed_Icc
  have hle_closed : ∀ x : ι, IsClosed (smallSet ι ∩ {d : ι → ℝ | d x ≤ layerH tr d}) := by
    intro x
    have hcf : ContinuousOn (fun d : ι → ℝ => d x - layerH tr d) (smallSet ι) :=
      ContinuousOn.sub (continuous_apply x).continuousOn hcH
    have hcl := hcf.preimage_isClosed_of_isClosed hS (isClosed_Iic (a := (0 : ℝ)))
    convert hcl using 1
    ext d; simp
  let secSet : Set (ι → ℝ) :=
    if cell.b < 2 * ClmV4.countDenom then
      ⋂ (x1 : ι) (x2 : ι) (_ : x1 ≠ x2),
        ((smallSet ι ∩ {d | d x1 ≤ layerH tr d}) ∪ (smallSet ι ∩ {d | d x2 ≤ layerH tr d}))
    else Set.univ
  have h4 : IsClosed secSet := by
    dsimp only [secSet]
    split_ifs
    · exact isClosed_iInter fun x1 => isClosed_iInter fun x2 => isClosed_iInter fun _ =>
        (hle_closed x1).union (hle_closed x2)
    · exact isClosed_univ
  have heq : countRegionSet ι fam cell =
      (smallSet ι ∩ (layerH tr) ⁻¹' Set.Ici (9 / 100 : ℝ)) ∩
      (smallSet ι ∩ (layerN0 tr) ⁻¹' Set.Icc cell.toCountRegion.n0Lo cell.toCountRegion.n0Hi) ∩
      (smallSet ι ∩ (layerN1 tr) ⁻¹' Set.Icc cell.toCountRegion.n1Lo cell.toCountRegion.n1Hi) ∩
      secSet := by
    ext d
    simp only [countRegionSet, ClmV4.cellCovers, CountRegion.rect, Set.mem_setOf_eq,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici, Set.mem_prod, layerN0, layerN1,
      layerU, layerV, layerLowerH, tr, secSet]
    constructor
    · rintro ⟨hdS, hH9, ⟨⟨hn0, hn1⟩, hsec⟩⟩
      refine ⟨⟨⟨⟨hdS, hH9⟩, ⟨hdS, hn0⟩⟩, ⟨hdS, hn1⟩⟩, ?_⟩
      split_ifs with hb
      · simp only [Set.mem_iInter, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
        intro x1 x2 hne
        by_contra h
        push_neg at h
        exact hne (hsec hb x1 x2 (h.1 hdS) (h.2 hdS))
      · trivial
    · rintro ⟨⟨⟨⟨hdS, hH9⟩, ⟨_, hn0⟩⟩, ⟨_, hn1⟩⟩, hsec⟩
      refine ⟨hdS, hH9, ⟨hn0, hn1⟩, fun hb x1 x2 hx1 hx2 => ?_⟩
      rw [if_pos hb] at hsec
      simp only [Set.mem_iInter, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq] at hsec
      by_contra hne
      rcases hsec x1 x2 hne with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  rw [heq]
  exact ((h1.inter h2).inter h3).inter h4

lemma continuous_mkAffineCoeff (c ch cu : ℤ) :
    Continuous (fun z : ℝ × ℝ => ClmV4.mkAffineCoeff c ch cu z) := by
  change Continuous (fun z : ℝ × ℝ =>
    ((c : ℝ) + (ch : ℝ) * z.1 + (cu : ℝ) * z.2) / (ClmV4.coeffDenom : ℝ))
  exact ((continuous_const.add (continuous_const.mul continuous_fst)).add
    (continuous_const.mul continuous_snd)).div_const _

lemma continuousOn_countRegion_priceCurve (ι : Type) [Fintype ι]
    (h_adapt : S_clm_adaptive_layer_props.{0})
    (fam : ClmV4.Family) (cell : ClmV4.CellRow) (i : ι) :
    ContinuousOn
      (fun d : ι → ℝ =>
        cell.toCountRegion.priceCurve fam.triple (layerH fam.triple d, layerU fam.triple d) (d i))
      (countRegionSet ι fam cell) := by
  let tr := fam.triple
  have htr := family_triple_valid fam
  have hgM := family_triple_g_mul_M_lt fam
  have hsub : countRegionSet ι fam cell ⊆ smallSet ι := fun _ h => h.1
  refine ContinuousOn.mono ?_ hsub
  have hcH := continuousOn_layerH (ι := ι) h_adapt tr htr hgM
  have hcU := continuousOn_layerU (ι := ι) h_adapt tr htr hgM
  have hcz : ContinuousOn (fun d : ι → ℝ => (layerH tr d, layerU tr d)) (smallSet ι) :=
    hcH.prodMk hcU
  have hct : ContinuousOn (fun d : ι → ℝ => d i) (smallSet ι) :=
    (continuous_apply i).continuousOn
  have hcα : ContinuousOn (fun d : ι → ℝ => cell.toCountRegion.alpha (layerH tr d, layerU tr d))
      (smallSet ι) :=
    (continuous_mkAffineCoeff cell.c0 cell.h0 cell.u0).comp_continuousOn hcz
  have hcβ : ContinuousOn (fun d : ι → ℝ => cell.toCountRegion.beta (layerH tr d, layerU tr d))
      (smallSet ι) :=
    (continuous_mkAffineCoeff cell.c1 cell.h1 cell.u1).comp_continuousOn hcz
  have hcD1 : ContinuousOn
      (fun d : ι → ℝ => max (d i - tr.g * layerH tr d) 0 - d i * layerU tr d) (smallSet ι) :=
    ContinuousOn.sub
      (continuousOn_max_real
        (ContinuousOn.sub hct (ContinuousOn.mul continuousOn_const hcH)) continuousOn_const)
      (ContinuousOn.mul hct hcU)
  have hcD2 : ContinuousOn
      (fun d : ι → ℝ => max (d i - layerH tr d) 0 - d i * (tr.wbar - tr.ν * layerU tr d))
      (smallSet ι) :=
    ContinuousOn.sub
      (continuousOn_max_real (ContinuousOn.sub hct hcH) continuousOn_const)
      (ContinuousOn.mul hct
        (ContinuousOn.sub continuousOn_const (ContinuousOn.mul continuousOn_const hcU)))
  unfold CountRegion.priceCurve CountRegion.L countRegionD countRegionV
  exact continuousOn_max_real (ContinuousOn.mul continuousOn_const hct)
    (ContinuousOn.add hct (ContinuousOn.add (ContinuousOn.mul hcα hcD1) (ContinuousOn.mul hcβ hcD2)))

/-! ### Common-uniform rounding support and ceiling bounds -/

lemma roundCountProb_pos_of_Ico_subset {ω y₀ y₁ a b : ℝ} {k : ℝ × ℝ}
    (hab : a < b) (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hsub : Set.Ico a b ⊆ {ϑ : ℝ | roundCountPair ω y₀ y₁ ϑ = k}) :
    0 < roundCountProb ω y₀ y₁ k := by
  unfold roundCountProb roundUniformMeasure
  have hle : volume (Set.Ico a b) ≤
      (volume.restrict (Set.Ico (0 : ℝ) 1)) {ϑ : ℝ | roundCountPair ω y₀ y₁ ϑ = k} := by
    calc volume (Set.Ico a b)
        = volume (Set.Ico a b ∩ Set.Ico (0 : ℝ) 1) := by
          rw [Set.inter_eq_left.mpr (Set.Ico_subset_Ico ha0 hb1)]
      _ = (volume.restrict (Set.Ico (0 : ℝ) 1)) (Set.Ico a b) :=
          (Measure.restrict_apply measurableSet_Ico).symm
      _ ≤ (volume.restrict (Set.Ico (0 : ℝ) 1)) {ϑ : ℝ | roundCountPair ω y₀ y₁ ϑ = k} :=
          measure_mono hsub
  have hpos : 0 < volume (Set.Ico a b) := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have htop : (volume.restrict (Set.Ico (0 : ℝ) 1)) {ϑ : ℝ | roundCountPair ω y₀ y₁ ϑ = k} ≠ ⊤ := by
    have h1 : (volume.restrict (Set.Ico (0 : ℝ) 1)) {ϑ : ℝ | roundCountPair ω y₀ y₁ ϑ = k} ≤
        (volume.restrict (Set.Ico (0 : ℝ) 1)) Set.univ := measure_mono (Set.subset_univ _)
    rw [Measure.restrict_apply_univ, Real.volume_Ico] at h1
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  exact ENNReal.toReal_pos (lt_of_lt_of_le hpos hle).ne' htop

lemma lem81_K_subset_roundCountSupport {ω y₀ y₁ : ℝ} {m : ℕ}
    (hω_pos : 0 < ω) (hω_inv : 1 / ω = (2 : ℝ) ^ m) :
    open Classical in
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
    K ⊆ roundCountSupport ω y₀ y₁ := by
  classical
  intro ωInv q₀ q₁ f₀ f₁ lo₀ hi₀ lo₁ hi₁ pDown pMid pUp K
  have hωInv_pos : 0 < ωInv := by positivity
  have hdiv_eq : ∀ x : ℝ, x / ω = x * ωInv := by
    intro x
    rw [div_eq_mul_one_div, hω_inv]
  have hmul_eq : ∀ x : ℝ, x / ωInv = x * ω := by
    intro x
    have h1 : ω = 1 / ωInv := by
      have : 1 / ω = ωInv := hω_inv
      field_simp at this ⊢
      linarith
    rw [h1, mul_one_div]
  have hq0 : ⌊y₀ / ω⌋ = q₀ := by rw [hdiv_eq]
  have hq1 : ⌊y₁ / ω⌋ = q₁ := by rw [hdiv_eq]
  have hf0 : Int.fract (y₀ / ω) = f₀ := by
    rw [Int.fract, hdiv_eq]
  have hf1 : Int.fract (y₁ / ω) = f₁ := by
    rw [Int.fract, hdiv_eq]
  have hf0_0 : 0 ≤ f₀ := hf0 ▸ Int.fract_nonneg _
  have hf0_1 : f₀ < 1 := hf0 ▸ Int.fract_lt_one _
  have hf1_0 : 0 ≤ f₁ := hf1 ▸ Int.fract_nonneg _
  have hf1_1 : f₁ < 1 := hf1 ▸ Int.fract_lt_one _
  have hlo0 : lo₀ = (q₀ : ℝ) * ω := hmul_eq _
  have hhi0 : hi₀ = ((q₀ + 1 : ℤ) : ℝ) * ω := hmul_eq _
  have hlo1 : lo₁ = (q₁ : ℝ) * ω := hmul_eq _
  have hhi1 : hi₁ = ((q₁ + 1 : ℤ) : ℝ) * ω := hmul_eq _
  have hmem_grid : ∀ x y : ℝ,
      (x = lo₀ ∨ x = hi₀) → (y = lo₁ ∨ y = hi₁) →
      0 < roundCountProb ω y₀ y₁ (x, y) →
      (x, y) ∈ roundCountSupport ω y₀ y₁ := by
    intro x y hx hy hpos
    unfold roundCountSupport
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      hq0, hq1]
    refine ⟨⟨?_, ?_⟩, hpos⟩
    · rcases hx with rfl | rfl <;> [exact Or.inl hlo0; exact Or.inr hhi0]
    · rcases hy with rfl | rfl <;> [exact Or.inl hlo1; exact Or.inr hhi1]
  have hcoord0 : ∀ ϑ : ℝ, roundCountCoord ω y₀ ϑ = if ϑ < f₀ then hi₀ else lo₀ := by
    intro ϑ
    unfold roundCountCoord
    rw [hq0, hf0]
    split_ifs <;> simp [hlo0, hhi0]
  have hcoord1 : ∀ ϑ : ℝ, roundCountCoord ω y₁ ϑ = if ϑ < f₁ then hi₁ else lo₁ := by
    intro ϑ
    unfold roundCountCoord
    rw [hq1, hf1]
    split_ifs <;> simp [hlo1, hhi1]
  intro k hk
  simp only [K, Finset.mem_union, Finset.mem_singleton] at hk
  rcases hk with (rfl | hmid) | hup
  · refine hmem_grid lo₀ lo₁ (Or.inl rfl) (Or.inl rfl) ?_
    refine roundCountProb_pos_of_Ico_subset (a := max f₀ f₁) (b := 1)
      (max_lt hf0_1 hf1_1) (le_trans hf0_0 (le_max_left _ _)) le_rfl ?_
    intro ϑ hϑ
    have h0 : ¬ ϑ < f₀ := not_lt.mpr (le_trans (le_max_left _ _) hϑ.1)
    have h1 : ¬ ϑ < f₁ := not_lt.mpr (le_trans (le_max_right _ _) hϑ.1)
    simp [roundCountPair, hcoord0, hcoord1, h0, h1]
  · split_ifs at hmid with hne
    · rw [Finset.mem_singleton] at hmid
      subst hmid
      dsimp only [pMid]
      split_ifs with hle
      · have hlt : f₀ < f₁ := lt_of_le_of_ne hle hne
        refine hmem_grid lo₀ hi₁ (Or.inl rfl) (Or.inr rfl) ?_
        refine roundCountProb_pos_of_Ico_subset hlt hf0_0 hf1_1.le ?_
        intro ϑ hϑ
        have h0 : ¬ ϑ < f₀ := not_lt.mpr hϑ.1
        simp [roundCountPair, hcoord0, hcoord1, h0, hϑ.2]
      · have hlt : f₁ < f₀ := lt_of_not_ge hle
        refine hmem_grid hi₀ lo₁ (Or.inr rfl) (Or.inl rfl) ?_
        refine roundCountProb_pos_of_Ico_subset hlt hf1_0 hf0_1.le ?_
        intro ϑ hϑ
        have h1 : ¬ ϑ < f₁ := not_lt.mpr hϑ.1
        simp [roundCountPair, hcoord0, hcoord1, hϑ.2, h1]
    · simp at hmid
  · split_ifs at hup with hpos
    · rw [Finset.mem_singleton] at hup
      subst hup
      refine hmem_grid hi₀ hi₁ (Or.inr rfl) (Or.inr rfl) ?_
      refine roundCountProb_pos_of_Ico_subset hpos le_rfl
        (le_trans (min_le_left _ _) hf0_1.le) ?_
      intro ϑ hϑ
      have h0 : ϑ < f₀ := lt_of_lt_of_le hϑ.2 (min_le_left _ _)
      have h1 : ϑ < f₁ := lt_of_lt_of_le hϑ.2 (min_le_right _ _)
      simp [roundCountPair, hcoord0, hcoord1, h0, h1]
    · simp at hup

lemma ceil_round_lo_le (y : ℝ) (m : ℕ) :
    Nat.ceil ((⌊y * (2 ^ m : ℝ)⌋ : ℝ) / (2 ^ m : ℝ)) ≤ Nat.ceil y := by
  have hp : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  refine Nat.ceil_mono ?_
  rw [div_le_iff₀ hp]
  exact Int.floor_le _

lemma ceil_round_hi_le (y : ℝ) (m : ℕ)
    (hf : 0 < y * (2 ^ m : ℝ) - (⌊y * (2 ^ m : ℝ)⌋ : ℝ)) :
    Nat.ceil (((⌊y * (2 ^ m : ℝ)⌋ + 1 : ℤ) : ℝ) / (2 ^ m : ℝ)) ≤ Nat.ceil y := by
  have hp : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  refine Nat.ceil_le.mpr ?_
  rw [div_le_iff₀ hp]
  have hlt : (⌊y * (2 ^ m : ℝ)⌋ : ℝ) < ((Nat.ceil y : ℤ) * (2 ^ m : ℤ) : ℤ) := by
    push_cast
    have h1 : (⌊y * (2 ^ m : ℝ)⌋ : ℝ) < y * (2 ^ m : ℝ) := by linarith
    have h2 : y * (2 ^ m : ℝ) ≤ (Nat.ceil y : ℝ) * (2 ^ m : ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil y) hp.le
    exact lt_of_lt_of_le h1 h2
  have hlt_int : ⌊y * (2 ^ m : ℝ)⌋ < (Nat.ceil y : ℤ) * (2 ^ m : ℤ) := by
    exact_mod_cast hlt
  have hle_int : ⌊y * (2 ^ m : ℝ)⌋ + 1 ≤ (Nat.ceil y : ℤ) * (2 ^ m : ℤ) := by omega
  have hle_real : ((⌊y * (2 ^ m : ℝ)⌋ + 1 : ℤ) : ℝ) ≤
      (((Nat.ceil y : ℤ) * (2 ^ m : ℤ) : ℤ) : ℝ) := by exact_mod_cast hle_int
  simpa using hle_real

/-! ### `roundedPhi`, `roundedRList`, and `layerRStarList` identities -/

lemma sum_range_roundedPhi {y : ℝ} (hy : 0 ≤ y) (N : ℕ) :
    ∑ idx ∈ Finset.range N, roundedPhi (idx + 1) y = min (N : ℝ) y := by
  induction N with
  | zero => simp [hy]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [roundedPhi, Nat.succ_ne_zero, ↓reduceIte]
    push_cast
    have hsub : y - ((N : ℝ) + 1) + 1 = y - (N : ℝ) := by ring
    rw [hsub]
    rcases le_total y (N : ℝ) with h1 | h1
    · rw [min_eq_right h1, max_eq_right (by linarith), min_eq_right (by norm_num),
        min_eq_right (by linarith), add_zero]
    · rcases le_total y ((N : ℝ) + 1) with h2 | h2
      · rw [min_eq_left h1, max_eq_left (by linarith), min_eq_right (by linarith),
          min_eq_right h2]
        ring
      · rw [min_eq_left h1, max_eq_left (by linarith), min_eq_left (by linarith),
          min_eq_left h2]

lemma roundedPhi_eq_zero_of_ceil_le {y : ℝ} {l : ℕ} (hl : Nat.ceil y ≤ l) :
    roundedPhi (l + 1) y = 0 := by
  have hy : y ≤ (l : ℝ) := le_trans (Nat.le_ceil y) (by exact_mod_cast hl)
  simp only [roundedPhi, Nat.succ_ne_zero, ↓reduceIte]
  push_cast
  rw [max_eq_right (by linarith), min_eq_right (by norm_num)]

lemma roundedRList_getD (g ν wbar : ℝ) (c : RoundedCase) (k : ℝ × ℝ) (t : ℝ) (l : ℕ) :
    (roundedRList g ν wbar c k t).getD l 0 = roundedREntry g ν wbar c k t (l + 1) := by
  unfold roundedRList
  set N := max 1 (max (Nat.ceil k.1) (Nat.ceil k.2))
  by_cases hl : l < N
  · simp [List.getD_eq_getElem?_getD, hl]
  · have hge : N ≤ l := Nat.le_of_not_lt hl
    have hl1 : 1 ≤ l := le_trans (le_max_left _ _) hge
    have hk1 : Nat.ceil k.1 ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hge
    have hk2 : Nat.ceil k.2 ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hge
    have hlen : ¬ l < ((List.range N).map (fun idx => roundedREntry g ν wbar c k t (idx + 1))).length := by
      simpa using hl
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlen)]
    simp only [roundedREntry, Nat.succ_ne_zero, ↓reduceIte,
      show l + 1 ≠ 1 by omega, roundedPhi_eq_zero_of_ceil_le hk1,
      roundedPhi_eq_zero_of_ceil_le hk2]
    ring

lemma rstarList_getD (E H g y₀ y₁ : ℝ) (l : ℕ) :
    (rstarList E H g y₀ y₁).getD l 0 = rstarEntry E H g y₀ y₁ (l + 1) := by
  unfold rstarList
  set N := max 1 (max (Nat.ceil y₀) (Nat.ceil y₁))
  by_cases hl : l < N
  · simp [List.getD_eq_getElem?_getD, hl]
  · have hge : N ≤ l := Nat.le_of_not_lt hl
    have hl1 : 1 ≤ l := le_trans (le_max_left _ _) hge
    have hy0 : Nat.ceil y₀ ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hge
    have hy1 : Nat.ceil y₁ ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hge
    have hlen : ((List.range N).map (fun idx => rstarEntry E H g y₀ y₁ (idx + 1))).length ≤ l := by
      simpa using hge
    rw [List.getD_eq_default _ _ hlen]
    have hphi : ∀ y, rstarPhi (l + 1) y = roundedPhi (l + 1) y := fun _ => rfl
    simp only [rstarEntry, Nat.succ_ne_zero, ↓reduceIte,
      show l + 1 ≠ 1 by omega, hphi, roundedPhi_eq_zero_of_ceil_le hy0,
      roundedPhi_eq_zero_of_ceil_le hy1]
    ring

lemma roundedRList_sum {g ν wbar : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (hν : 0 ≤ ν)
    (c : RoundedCase) {k : ℝ × ℝ} (hk0 : 0 < k.1) (hk1 : 0 ≤ k.2) (t : ℝ) :
    (roundedRList g ν wbar c k t).sum = 1 - t := by
  unfold roundedRList
  set N := max 1 (max (Nat.ceil k.1) (Nat.ceil k.2))
  have hN1 : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hNk0 : k.1 ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil k.1) (by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _))
  have hNk1 : k.2 ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil k.2) (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _))
  rw [list_range_map_sum]
  have hsplit : ∑ idx ∈ Finset.range N, roundedREntry g ν wbar c k t (idx + 1) =
      roundedExcess g ν wbar c k t +
        roundedH g ν wbar c k t *
          (g * ∑ idx ∈ Finset.range N, roundedPhi (idx + 1) k.1 +
            (1 - g) * ∑ idx ∈ Finset.range N, roundedPhi (idx + 1) k.2) := by
    simp only [roundedREntry, Nat.succ_ne_zero, ↓reduceIte, Nat.add_eq_right]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    simp [Finset.mem_range.mpr hN1]
  rw [hsplit, sum_range_roundedPhi hk0.le, sum_range_roundedPhi hk1,
    min_eq_right hNk0, min_eq_right hNk1]
  have hgk_pos : 0 < g * k.1 + (1 - g) * k.2 := by nlinarith
  have huk_pos : 0 < roundedUk g ν k := by
    unfold roundedUk
    have h1 : 0 < (1 + ν) * g := mul_pos (by linarith) hg0
    nlinarith
  cases c with
  | case0 =>
    simp only [roundedExcess, roundedV, roundedU, roundedJ0, roundedJ1]
    set Hk := roundedH g ν wbar .case0 k t
    have hHm : Hk * ((1 + ν) * g * k.1 + (1 - g) * k.2) = 1 + ν - wbar - (1 + ν) * t := by
      dsimp only [Hk, roundedH, roundedDStar, roundedUk]
      exact div_mul_cancel₀ _ huk_pos.ne'
    calc wbar - ν * (1 - g * Hk * k.1 - t + 0) - 0 + Hk * (g * k.1 + (1 - g) * k.2)
        = wbar - ν + ν * t + Hk * ((1 + ν) * g * k.1 + (1 - g) * k.2) := by ring
      _ = wbar - ν + ν * t + (1 + ν - wbar - (1 + ν) * t) := by rw [hHm]
      _ = 1 - t := by ring
  | case1 =>
    have hd : 0 < roundedUk g ν k + ν * g := by nlinarith
    simp only [roundedExcess, roundedV, roundedU, roundedJ0, roundedJ1]
    set Hk := roundedH g ν wbar .case1 k t
    have hHm : Hk * ((1 + ν) * g * k.1 + (1 - g) * k.2 + ν * g) = 1 + ν - wbar - t := by
      dsimp only [Hk, roundedH, roundedDStar, roundedUk] at hd ⊢
      exact div_mul_cancel₀ _ hd.ne'
    calc wbar - ν * (1 - g * Hk * k.1 - t + (t - g * Hk)) - 0 + Hk * (g * k.1 + (1 - g) * k.2)
        = wbar - ν + Hk * ((1 + ν) * g * k.1 + (1 - g) * k.2 + ν * g) := by ring
      _ = wbar - ν + (1 + ν - wbar - t) := by rw [hHm]
      _ = 1 - t := by ring
  | case2 =>
    have hd : 0 < roundedUk g ν k + 1 + ν * g := by nlinarith
    simp only [roundedExcess, roundedV, roundedU, roundedJ0, roundedJ1]
    set Hk := roundedH g ν wbar .case2 k t
    have hHm : Hk * ((1 + ν) * g * k.1 + (1 - g) * k.2 + 1 + ν * g) = 1 + ν - wbar := by
      dsimp only [Hk, roundedH, roundedDStar, roundedUk] at hd ⊢
      exact div_mul_cancel₀ _ hd.ne'
    calc wbar - ν * (1 - g * Hk * k.1 - t + (t - g * Hk)) - (t - Hk) +
            Hk * (g * k.1 + (1 - g) * k.2)
        = wbar - ν - t + Hk * ((1 + ν) * g * k.1 + (1 - g) * k.2 + 1 + ν * g) := by ring
      _ = wbar - ν - t + (1 + ν - wbar) := by rw [hHm]
      _ = 1 - t := by ring
  | case3 =>
    simp only [roundedExcess, roundedH]
    field_simp [hgk_pos.ne']
    ring

lemma rstarList_all_pos {E H g y₀ y₁ : ℝ}
    (hE : 0 ≤ E) (hH : 0 < H) (hg0 : 0 < g) (hg1 : g < 1) (hy0 : 1 ≤ y₀) :
    ∀ x ∈ rstarList E H g y₀ y₁, 0 < x := by
  intro x hx
  simp only [rstarList, List.mem_map, List.mem_range] at hx
  rcases hx with ⟨idx, hidx, rfl⟩
  have hcy0 : 1 ≤ Nat.ceil y₀ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.le_ceil y₀
    rw [h0, Nat.cast_zero] at this
    linarith)
  have hidx' : idx < Nat.ceil y₀ ∨ idx < Nat.ceil y₁ := by
    have : max 1 (max (Nat.ceil y₀) (Nat.ceil y₁)) = max (Nat.ceil y₀) (Nat.ceil y₁) :=
      max_eq_right (le_trans hcy0 (le_max_left _ _))
    rw [this, lt_max_iff] at hidx
    exact hidx
  have hphi_nn : ∀ y : ℝ, 0 ≤ rstarPhi (idx + 1) y := fun y => by
    simp only [rstarPhi, Nat.succ_ne_zero, ↓reduceIte]
    exact le_min (by norm_num) (le_max_right _ _)
  have hphi_pos : ∀ y : ℝ, idx < Nat.ceil y → 0 < rstarPhi (idx + 1) y := fun y hy => by
    have hlt : (idx : ℝ) < y := Nat.lt_ceil.mp hy
    simp only [rstarPhi, Nat.succ_ne_zero, ↓reduceIte]
    push_cast
    exact lt_min (by norm_num) (lt_of_lt_of_le (by linarith) (le_max_left _ _))
  have hEterm : 0 ≤ (if idx + 1 = 1 then E else 0) := by split_ifs <;> linarith
  simp only [rstarEntry, Nat.succ_ne_zero, ↓reduceIte]
  rcases hidx' with h0 | h1
  · have hp0 := hphi_pos y₀ h0
    have hp1 := hphi_nn y₁
    have hinner : 0 < g * rstarPhi (idx + 1) y₀ + (1 - g) * rstarPhi (idx + 1) y₁ := by nlinarith
    linarith [mul_pos hH hinner]
  · have hp0 := hphi_nn y₀
    have hp1 := hphi_pos y₁ h1
    have hinner : 0 < g * rstarPhi (idx + 1) y₀ + (1 - g) * rstarPhi (idx + 1) y₁ := by nlinarith
    linarith [mul_pos hH hinner]

/-! ### Case selection and `n₁ ≤ 2` for `cell.b < 64` -/

lemma cell_n1Hi_le_two_of_b_lt {cell : ClmV4.CellRow}
    (hrect : cell.toCountRegion.IsCountRectangle cell.omega)
    (hb : cell.b < 2 * ClmV4.countDenom) :
    cell.toCountRegion.n1Hi ≤ 2 := by
  rcases hrect with ⟨hω_pos, ⟨m, hm⟩, _, ⟨ib, hib⟩, _, hside⟩
  have hcd : (ClmV4.countDenom : ℝ) = 32 := by unfold ClmV4.countDenom; norm_num
  have hω_eq : cell.omega = (cell.h : ℝ) / 32 := by
    unfold ClmV4.CellRow.omega; rw [hcd]
  have hh_pos_r : (0 : ℝ) < (cell.h : ℝ) := by linarith [hω_pos, hω_eq]
  have hh_mul : (cell.h : ℤ) * (2 ^ m : ℤ) = 32 := by
    have h1 : (1 : ℝ) / ((cell.h : ℝ) / 32) = (2 : ℝ) ^ m := by rwa [← hω_eq]
    have h2 : (cell.h : ℝ) * (2 : ℝ) ^ m = 32 := by
      field_simp [hh_pos_r.ne'] at h1
      linarith
    exact_mod_cast h2
  have hb_eq : (cell.b : ℤ) = ib * (cell.h : ℤ) := by
    have h1 : (cell.b : ℝ) / 32 = (ib : ℝ) * ((cell.h : ℝ) / 32) := by
      simpa [ClmV4.CellRow.toCountRegion, hcd, hω_eq] using hib
    have h2 : (cell.b : ℝ) = (ib : ℝ) * (cell.h : ℝ) := by linarith
    exact_mod_cast h2
  have hh_pos : (0 : ℤ) < (cell.h : ℤ) := by exact_mod_cast hh_pos_r
  have hb_lt : (cell.b : ℤ) < 64 := by
    unfold ClmV4.countDenom at hb; omega
  have h64 : (64 : ℤ) = (2 * 2 ^ m : ℤ) * (cell.h : ℤ) := by
    calc (64 : ℤ) = 2 * 32 := rfl
      _ = 2 * ((cell.h : ℤ) * 2 ^ m) := by rw [hh_mul]
      _ = (2 * 2 ^ m : ℤ) * (cell.h : ℤ) := by ring
  have hib_lt : ib < 2 * 2 ^ m := by
    nlinarith
  have hib_le : ib + 1 ≤ 2 * 2 ^ m := by omega
  have hbh_le : (cell.b : ℤ) + (cell.h : ℤ) ≤ 64 := by
    nlinarith
  have hside_le : cell.sideB ≤ cell.h := by
    unfold ClmV4.CellRow.sideB
    split_ifs <;> omega
  have hsum_le : ((cell.b + cell.sideB : ℕ) : ℝ) ≤ 64 := by
    have : (cell.b + cell.sideB : ℕ) ≤ 64 := by omega
    exact_mod_cast this
  simp only [ClmV4.CellRow.toCountRegion, hcd]
  linarith

lemma exists_occCase {ι : Type} [Fintype ι]
    {cell : ClmV4.CellRow} {tr : LayerTriple} {d : ι → ℝ} {H : ℝ}
    (hrect : cell.toCountRegion.IsCountRectangle cell.omega)
    (hcov : ClmV4.cellCovers cell tr d H)
    (i : ι) (ht : 0 < d i) :
    ∃ c : RoundedCase,
      ClmV4.occCase cell tr H (d i) (∀ x1 x2 : ι, H < d x1 → H < d x2 → x1 = x2) c ∧
      roundedCaseCond tr.g H
        ((totalExcess d (tr.g * H) - totalExcess d H) / ((1 - tr.g) * H))
        (d i) (∀ j : ι, j ≠ i → d j ≤ H) c := by
  by_cases h0 : d i ≤ tr.g * H
  · exact ⟨.case0, ⟨ht, h0⟩, ⟨ht, h0⟩⟩
  · have h0' : tr.g * H < d i := lt_of_not_ge h0
    by_cases h1 : d i ≤ H
    · exact ⟨.case1, ⟨h0', h1⟩, ⟨h0', h1⟩⟩
    · have h1' : H < d i := lt_of_not_ge h1
      by_cases hb : 2 * ClmV4.countDenom ≤ cell.b
      · refine ⟨.case2, ⟨h1', hb⟩, ⟨h1', ?_⟩⟩
        have hn1_lo := hcov.1.2.1
        have hlo : (2 : ℝ) ≤ cell.toCountRegion.n1Lo := by
          simp only [ClmV4.CellRow.toCountRegion, ClmV4.countDenom] at hb ⊢
          have : (64 : ℝ) ≤ (cell.b : ℝ) := by exact_mod_cast hb
          norm_num; linarith
        exact le_trans hlo hn1_lo
      · have hb' : cell.b < 2 * ClmV4.countDenom := Nat.lt_of_not_ge hb
        have hsec := hcov.2 hb'
        refine ⟨.case3, ⟨h1', hb', hsec⟩, ⟨h1', ?_⟩⟩
        have hn1_hi : (totalExcess d (tr.g * H) - totalExcess d H) / ((1 - tr.g) * H) ≤ 2 :=
          le_trans hcov.1.2.2 (cell_n1Hi_le_two_of_b_lt hrect hb')
        rcases lt_or_eq_of_le hn1_hi with hlt | heq
        · exact Or.inl hlt
        · refine Or.inr ⟨heq, fun j hji => ?_⟩
          by_contra hgt
          exact hji (hsec j i (lt_of_not_ge hgt) h1')

/-! ### Main count-region bounds and feasibility -/

lemma countRegion_vertex_upper_and_marked {ι : Type} [Fintype ι] [DecidableEq ι]
    (h_clm_v1 : S_clm_v1)
    (h_clm_v4 : S_clm_v4)
    (h_bridge : V4V5Bridge)
    (h_lem_7_1 : S_lem_7_1.{0})
    (h_lem_8_1 : S_lem_8_1.{0})
    (h_lem_8_2 : S_lem_8_2.{0})
    (h_adapt : S_clm_adaptive_layer_props.{0})
    (h_rstar : S_clm_rstar_majorizes.{0})
    (h_pavg : S_clm_price_averaging.{0})
    (fam : ClmV4.Family) {cell : ClmV4.CellRow} (hcell : cell ∈ ClmV4.cellsOf fam)
    {d : ι → ℝ} (hd_mem : d ∈ countRegionSet ι fam cell)
    (i : ι) (hi : 0 < d i) :
    let tr := fam.triple
    let B := cell.toCountRegion.priceCurve tr (layerH tr d, layerU tr d) (d i)
    B ≤ d i / sec7M ∧
    (sec7Kappa (d i) * d i < B →
      ∃ bUpper ∈ Set.Icc B 1,
        meshTestPasses paperCostTable i d
          (fun π => sec7Control (d i) (predecessorMass d π.precedes i))
          bUpper (1 - bUpper) 1) := by
  classical
  dsimp only
  set tr := fam.triple
  set reg := cell.toCountRegion
  set H := layerH tr d
  set U := layerU tr d
  set V := layerV tr d
  set t := d i
  rcases hd_mem with ⟨hdS, hH9, hcov⟩
  rcases hdS with ⟨hd, hd_le⟩
  have htr := family_triple_valid fam
  have hgM := family_triple_g_mul_M_lt fam
  have hH_thr : IsLayerThreshold tr d H :=
    layerH_isLayerThreshold h_adapt tr htr hgM ⟨hd, hd_le⟩
  have hH_pos : 0 < H := hH_thr.1
  have hH_root : V + tr.ν * U = tr.wbar := hH_thr.2
  have had := h_adapt d hd hd_le tr htr hgM
  have hH_lt_M : H < sec7M := had.2.2.2.1
  have hn0_ge2 : 2 ≤ layerN0 tr d := had.2.2.2.2.2.2.2.2.1
  have hgH_lt : tr.g * H < 34 / 100 := by
    have h1 : tr.g * H < tr.g * sec7M := mul_lt_mul_of_pos_left hH_lt_M htr.1
    rw [sec7M_eq] at h1 hgM
    dsimp only [tr] at h1 ⊢
    linarith
  have hcell_v4 := h_clm_v4.2.1 fam cell hcell
  have hrect : reg.IsCountRectangle cell.omega := hcell_v4.1
  rcases hrect with ⟨hω_pos, ⟨m, hm⟩, hrect_rest⟩
  obtain ⟨c, hocc, hcc⟩ := exists_occCase ⟨hω_pos, ⟨m, hm⟩, hrect_rest⟩ hcov i hi
  have hd_le_66 : ∀ j, d j ≤ 66 / 100 := fun j => by simpa [sec7M_eq] using hd_le j
  have h81 := h_lem_8_1 d hd.1 hd.2 hd_le_66 i hi tr.g tr.ν tr.wbar H
    htr.1 htr.2.1 htr.2.2.1 htr.2.2.2.1 hH_pos hH_root hgH_lt c hcc m
  -- Name the rounding quantities matching `S_lem_8_1`
  let n₀ : ℝ := (1 - U) / (tr.g * H)
  let n₁ : ℝ := (U - V) / ((1 - tr.g) * H)
  let Δ₀ : ℝ := min 1 (t / (tr.g * H))
  let Δ₁ : ℝ := min 1 (max (t - tr.g * H) 0 / ((1 - tr.g) * H))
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
  let lam : ℝ × ℝ → ℝ := fun k => ρ k * H / roundedH tr.g tr.ν tr.wbar c k t
  dsimp only at h81
  rcases h81 with ⟨hHk_pos, hlam_sum, hz_sum, hD_sum, hr_entry⟩
  -- Relate `y₀, y₁` to `layerDelta0, layerDelta1` and `layerRivalY0, layerRivalY1`
  have hH_sub : H - tr.g * H = (1 - tr.g) * H := by ring
  have hy0_eq : layerRivalY0 tr d t = y₀ := rfl
  have hy1_eq : layerRivalY1 tr d t = y₁ := by
    simp only [layerRivalY1, rstarY1, layerDelta1, layerLowerH, layerN1, y₁, n₁, Δ₁,
      H, U, V, hH_sub]
  have hΔ1_eq : layerDelta1 (tr.g * H) H t = Δ₁ := by
    simp only [layerDelta1, Δ₁, hH_sub]
  have hK_sub : K ⊆ roundCountSupport cell.omega y₀ y₁ :=
    lem81_K_subset_roundCountSupport hω_pos hm
  -- `lam` nonnegativity
  have hf0_0 : 0 ≤ f₀ := sub_nonneg.mpr (Int.floor_le _)
  have hf0_1 : f₀ < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
  have hf1_0 : 0 ≤ f₁ := sub_nonneg.mpr (Int.floor_le _)
  have hf1_1 : f₁ < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
  have hlam_nn : ∀ k ∈ K, 0 ≤ lam k := by
    intro k hk
    have hρ : 0 ≤ ρ k := by
      dsimp only [ρ]
      refine add_nonneg (add_nonneg ?_ ?_) ?_
      · split_ifs
        · linarith [max_lt hf0_1 hf1_1]
        · exact le_rfl
      · split_ifs <;> [exact abs_nonneg _; exact le_rfl]
      · split_ifs with h <;> [exact h.1.le; exact le_rfl]
    exact div_nonneg (mul_nonneg hρ hH_pos.le) (hHk_pos k hk).le
  -- Apply `S_clm_v4` (4)
  have hv4_4 := h_clm_v4.2.2.2.2.2 fam cell hcell d H hd hd_le hH_thr hH9 hcov i hi c hocc
  rcases hv4_4 with ⟨t0, t1, hgrid, ht0_le, ht_le_t1, ht0_lt, hlookup, hpair⟩
  have hsupp_eq :
      roundCountSupport cell.omega
        ((1 - totalExcess d (tr.g * H)) / (tr.g * H) - layerDelta0 (tr.g * H) t)
        ((totalExcess d (tr.g * H) - totalExcess d H) / ((1 - tr.g) * H) -
          layerDelta1 (tr.g * H) H t) =
      roundCountSupport cell.omega y₀ y₁ := by
    rw [hΔ1_eq]
    rfl
  rw [hsupp_eq] at hlookup hpair
  -- Choose matching segment row for each `k ∈ K`
  let dummySeg : ClmV4.SegRow := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  let segOf : ℝ × ℝ → ClmV4.SegRow := fun k =>
    if hk : k ∈ K then Classical.choose (hlookup k (hK_sub hk)) else dummySeg
  have hseg_spec : ∀ k ∈ K,
      segOf k ∈ ClmV4.segsOf fam ∧ (segOf k).matchesKey cell.h c k t0 t1 := by
    intro k hk
    simp only [segOf, dif_pos hk]
    exact Classical.choose_spec (hlookup k (hK_sub hk))
  let p : ℝ × ℝ → ℝ := fun k => (segOf k).priceAt t
  let f : ℝ × ℝ → ℝ := fun k => (segOf k).feeReal
  have ht_mem : ∀ k ∈ K, t ∈ Set.Icc (segOf k).tLoReal (segOf k).tHiReal := by
    intro k hk
    rcases (hseg_spec k hk).2 with ⟨_, _, _, _, h0, h1⟩
    simp only [Set.mem_Icc, ClmV4.SegRow.tLoReal, ClmV4.SegRow.tHiReal, h0, h1]
    exact ⟨ht0_le, ht_le_t1⟩
  have hp_valid : ∀ k ∈ K, ValidAuxPrice t (p k) := by
    intro k hk
    exact ((h_clm_v4.2.2.1 fam (segOf k) (hseg_spec k hk).1).2.2.2.2.2.2.2 t (ht_mem k hk)).2.1
  -- Apply `S_clm_price_averaging`
  let L_aff : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
    { toFun := reg.L
      linear := reg.alpha.linear.prod reg.beta.linear
      map_vadd' := fun p v => Prod.ext (reg.alpha.map_vadd p v) (reg.beta.map_vadd p v) }
  have hL_eq : ∀ z : ℝ × ℝ, L_aff z = reg.L z := fun _ => rfl
  have hpavg := h_pavg K L_aff lam p
    (fun k => roundedZ tr.g tr.ν tr.wbar c k t)
    (fun k => roundedD tr.g tr.ν tr.wbar c k t)
    (H, U) (max (t - tr.g * H) 0 - t * U, max (t - H) 0 - t * V) t
    hlam_nn hlam_sum hz_sum hD_sum
    (fun k hk _ => (hp_valid k hk).2)
    (fun k1 hk1 k2 hk2 _ _ => by
      have hs1 := hseg_spec k1 hk1
      have hs2 := hseg_spec k2 hk2
      exact (hpair k1 (hK_sub hk1) (segOf k1) hs1.1 hs1.2
        k2 (hK_sub hk2) (segOf k2) hs2.1 hs2.2).2.1)
  set pbar := avgPrice K lam p
  have hV_eq : countRegionV tr U = V := by
    unfold countRegionV; linarith [hH_root]
  have hlin_le : t + ((reg.L (H, U)).1 * (countRegionD tr t (H, U)).1 +
      (reg.L (H, U)).2 * (countRegionD tr t (H, U)).2) ≤ pbar := by
    have := hpavg.1
    simpa only [countRegionD, hV_eq, pairDot, hL_eq] using this
  have hpbar_le : pbar ≤ t / sec7M := hpavg.2
  have hB_le : reg.priceCurve tr (H, U) t ≤ t / sec7M := by
    unfold CountRegion.priceCurve
    exact max_le (sec7Delta_mul_le_div_sec7M hi.le) (le_trans hlin_le hpbar_le)
  refine ⟨hB_le, ?_⟩
  intro hB_gt
  -- Since `δ < κ(t)` and `t > 0`, `B` equals the linear branch, hence `B ≤ pbar`.
  have hδ_lt : sec7Delta * t < reg.priceCurve tr (H, U) t := by
    have h1 : sec7Delta * t < sec7Kappa t * t :=
      mul_lt_mul_of_pos_right (sec7Delta_lt_sec7Kappa t) hi
    exact lt_trans h1 hB_gt
  have hB_le_pbar : reg.priceCurve tr (H, U) t ≤ pbar := by
    unfold CountRegion.priceCurve at hδ_lt ⊢
    rcases max_choice (sec7Delta * t)
      (t + ((reg.L (H, U)).1 * (countRegionD tr t (H, U)).1 +
        (reg.L (H, U)).2 * (countRegionD tr t (H, U)).2)) with h | h
    · rw [h] at hδ_lt; exact absurd hδ_lt (lt_irrefl _)
    · rw [h]; exact hlin_le
  -- Apply `S_lem_8_2`
  let r : ℝ × ℝ → List ℝ := fun k => roundedRList tr.g tr.ν tr.wbar c k t
  let rStar : List ℝ := layerRStarList tr d t
  have hK_card : K.card ≤ 3 := by
    let A : Finset (ℝ × ℝ) := {pDown}
    let B : Finset (ℝ × ℝ) := if f₀ ≠ f₁ then {pMid} else ∅
    let C : Finset (ℝ × ℝ) := if 0 < min f₀ f₁ then {pUp} else ∅
    have h1 : K.card ≤ (A ∪ B).card + C.card := Finset.card_union_le (A ∪ B) C
    have h2 : (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
    have hA : A.card = 1 := Finset.card_singleton pDown
    have hB : B.card ≤ 1 := by dsimp only [B]; split_ifs <;> simp
    have hC : C.card ≤ 1 := by dsimp only [C]; split_ifs <;> simp
    omega
  have hr_nn : ∀ k ∈ K, ∀ w ∈ r k, 0 ≤ w := by
    intro k hk w hw
    have hs := hseg_spec k hk
    rcases hs.2 with ⟨_, _, hrc, hkp, _, _⟩
    have hv := ((h_clm_v4.2.2.1 fam (segOf k) hs.1).2.2.2.2.2.2.2 t (ht_mem k hk)).2.2
    rw [hrc, hkp] at hv
    exact hv w hw
  have hr_sum : ∀ k ∈ K, (r k).sum = 1 - t := by
    intro k hk
    have hs := hseg_spec k hk
    have hvi := (h_clm_v4.2.2.1 fam (segOf k) hs.1).2.2.2.2.1
    rcases hs.2 with ⟨_, _, _, hkp, _, _⟩
    have hk0 : 0 < k.1 := by
      rw [← hkp]
      simp only [ClmV4.SegRow.kPair, ClmV4.countDenom] at hvi ⊢
      have : (32 : ℝ) ≤ ((segOf k).i : ℝ) := by exact_mod_cast hvi
      norm_num; linarith
    have hk1 : 0 ≤ k.2 := by
      rw [← hkp]
      simp only [ClmV4.SegRow.kPair]
      positivity
    exact roundedRList_sum htr.1 htr.2.1 htr.2.2.1 c hk0 hk1 t
  have hrStar_eq : ∀ l : ℕ, ∑ k ∈ K, lam k * (r k).getD l 0 = rStar.getD l 0 := by
    intro l
    have hlhs : ∑ k ∈ K, lam k * (r k).getD l 0 =
        ∑ k ∈ K, lam k * roundedREntry tr.g tr.ν tr.wbar c k t (l + 1) :=
      Finset.sum_congr rfl fun k _ => by rw [roundedRList_getD]
    refine hlhs.trans (Eq.trans (hr_entry (l + 1) (Nat.succ_pos l)) ?_)
    have hrhs : rStar.getD l 0 =
        rstarEntry (layerRivalExcess tr d t) (layerH tr d) tr.g y₀ y₁ (l + 1) := by
      simp only [rStar, layerRStarList, rstarList_getD, hy0_eq, hy1_eq]
    rw [hrhs]
    simp only [rstarEntry, roundedPhi, rstarPhi, Nat.succ_ne_zero, ↓reduceIte,
      layerRivalExcess, rstarExcess]
    split_ifs <;> first | rfl | contradiction
  have hf_valid : ∀ k ∈ K, ValidAuxAllowance (f k) := by
    intro k hk
    exact (h_clm_v4.2.2.1 fam (segOf k) (hseg_spec k hk).1).2.2.1
  have heta_eq : sec7Eta ((t1 : ℝ) / (ClmV4.spendDenom : ℝ)) = sec7Eta t := by
    by_cases hc3 : c = .case3
    · subst hc3
      have hHt : H < t := hocc.1
      have ht8 : (8 / 100 : ℝ) < t := by linarith
      have ht18 : (8 / 100 : ℝ) < (t1 : ℝ) / (ClmV4.spendDenom : ℝ) := lt_of_lt_of_le ht8 ht_le_t1
      rw [sec7Eta_eq_zero_of_gt ht18, sec7Eta_eq_zero_of_gt ht8]
    · exact sec7Eta_eq_of_commonGridSeg hgrid (ht0_lt hc3) ht_le_t1
  have htest : ∀ k ∈ K,
      AuxListTestPassesWithEta paperCostTable (sec7Eta t) t (p k) (f k) (r k) := by
    intro k hk
    have hs := hseg_spec k hk
    rcases hs.2 with ⟨_, _, hrc, hkp, _, ht1_eq⟩
    have hpass := h_bridge fam (segOf k) hs.1 t (by
      rw [segToAux_t0, segToAux_t1]; exact ht_mem k hk) hi
    rw [segToAux_priceAt, segToAux_allowance, segToAux_k] at hpass
    have hcase : (segToAux (segOf k)).case = c := hrc
    have hse : ClmV5.segEta (segToAux (segOf k)) = sec7Eta t := by
      unfold ClmV5.segEta
      rw [segToAux_t1]
      simp only [ClmV4.SegRow.tHiReal, ht1_eq]
      exact heta_eq
    rw [hcase, hkp, hse] at hpass
    exact hpass
  have hfee : ∀ k1 ∈ K, ∀ k2 ∈ K, k1 ≠ k2 →
      FeeIneq t (r k1) (r k2) (p k1) (p k2) (f k1) (f k2) := by
    intro k1 hk1 k2 hk2 hne
    have hs1 := hseg_spec k1 hk1
    have hs2 := hseg_spec k2 hk2
    exact (hpair k1 (hK_sub hk1) (segOf k1) hs1.1 hs1.2
      k2 (hK_sub hk2) (segOf k2) hs2.1 hs2.2).2.2 hne
  have hη : ValidSmoothingParam t (sec7Eta t) := validSmoothingParam_sec7Eta hi.le
  obtain ⟨pStar, hpbar_le_pStar, hpStar_valid, hpStar_pass⟩ :=
    h_lem_8_2 paperCostTable h_clm_v1 t hi (hd_le i) (sec7Eta t) hη
      K hK_card r rStar lam p f hr_nn hr_sum hlam_nn hlam_sum hrStar_eq
      hp_valid hf_valid htest hfee
  have hr_len_le : ∀ k ∈ K, (r k).length ≤ rStar.length := by
    intro k hk
    have hceil : Nat.ceil k.1 ≤ Nat.ceil y₀ ∧ Nat.ceil k.2 ≤ Nat.ceil y₁ := by
      simp only [K, Finset.mem_union, Finset.mem_singleton] at hk
      rcases hk with (rfl | hmid) | hup
      · exact ⟨ceil_round_lo_le y₀ m, ceil_round_lo_le y₁ m⟩
      · split_ifs at hmid with hne
        · rw [Finset.mem_singleton] at hmid; subst hmid
          dsimp only [pMid]
          split_ifs with hle
          · have : 0 < f₁ := lt_of_le_of_lt hf0_0 (lt_of_le_of_ne hle hne)
            exact ⟨ceil_round_lo_le y₀ m, ceil_round_hi_le y₁ m this⟩
          · have : 0 < f₀ := lt_of_le_of_lt hf1_0 (lt_of_not_ge hle)
            exact ⟨ceil_round_hi_le y₀ m this, ceil_round_lo_le y₁ m⟩
        · simp at hmid
      · split_ifs at hup with hpos
        · rw [Finset.mem_singleton] at hup; subst hup
          exact ⟨ceil_round_hi_le y₀ m (lt_of_lt_of_le hpos (min_le_left _ _)),
            ceil_round_hi_le y₁ m (lt_of_lt_of_le hpos (min_le_right _ _))⟩
        · simp at hup
    simp only [r, roundedRList, rStar, layerRStarList, rstarList, List.length_map,
      List.length_range, hy0_eq, hy1_eq]
    exact max_le_max le_rfl (max_le_max hceil.1 hceil.2)
  have hpass_rStar := hpStar_pass rStar.length le_rfl hr_len_le
  -- Every entry of `rStar` is strictly positive, so filtering `0 < ·` leaves `rStar` unchanged.
  have hE_nn : 0 ≤ layerRivalExcess tr d t := by
    simp only [layerRivalExcess, rstarExcess, layerV, totalExcess, t]
    exact sub_nonneg.mpr (Finset.single_le_sum
      (f := fun j : ι => max (d j - layerH tr d) 0)
      (fun j _ => le_max_right _ _) (Finset.mem_univ i))
  have hy0_ge1 : 1 ≤ y₀ := by
    have hΔ0_le : Δ₀ ≤ 1 := min_le_left _ _
    have hn0_eq : layerN0 tr d = n₀ := rfl
    linarith
  have hrStar_pos : ∀ x ∈ rStar, 0 < x :=
    rstarList_all_pos (y₁ := layerRivalY1 tr d t) hE_nn hH_pos htr.1 htr.2.1 (by rwa [hy0_eq])
  have hrStar_filter :
      rStar = (open Classical in rStar.filter (fun x => decide (0 < x))) := by
    symm
    exact List.filter_eq_self.mpr fun x hx => decide_eq_true (hrStar_pos x hx)
  -- `rStar` is a rival list of sum `1 - t` and majorizes `rivalList d i`.
  have hrm := h_rstar tr htr d hd i hi
  have hrStar_isRival : IsRivalList (1 - t) (rStar : Multiset ℝ) := by
    refine ⟨fun x hx => (hrStar_pos x (Multiset.mem_coe.mp hx)).le, ?_⟩
    simpa using hrm.2.2.2.2.1
  have hrStar_maj : ∀ {m' : ℕ} (a : Fin m' → ℝ), (List.ofFn a : Multiset ℝ) = rivalList d i →
      Majorizes (fun k : Fin rStar.length => rStar[k]) a :=
    fun a ha => majorizes_rivalList_of_equiv hrm.2.2.2.2.2.1 a ha
  have hpStar_le1 : pStar ≤ 1 := by
    calc pStar ≤ t / sec7M := hpStar_valid.2
      _ ≤ sec7M / sec7M := div_le_div_of_nonneg_right (hd_le i) sec7M_pos.le
      _ = 1 := div_self sec7M_pos.ne'
  have hbc : ValidBenchmarkCoeffs pStar (1 - pStar) :=
    ⟨hpStar_valid.1, hpStar_le1, by linarith, le_rfl⟩
  refine ⟨pStar, ⟨le_trans hB_le_pbar hpbar_le_pStar, hpStar_le1⟩, ?_⟩
  exact lem_7_1_a_of_rivalProfile h_lem_7_1 h_clm_v1 hd hi
    rStar rStar hrStar_filter hrStar_isRival hrStar_maj hη hbc hpass_rStar

lemma countRegion_bounds {ι : Type} [Fintype ι] [DecidableEq ι]
    (h_clm_v1 : S_clm_v1)
    (h_clm_v4 : S_clm_v4)
    (h_bridge : V4V5Bridge)
    (h_lem_7_1 : S_lem_7_1.{0})
    (h_lem_8_1 : S_lem_8_1.{0})
    (h_lem_8_2 : S_lem_8_2.{0})
    (h_adapt : S_clm_adaptive_layer_props.{0})
    (h_cr_props : S_clm_count_region_props.{0})
    (h_rstar : S_clm_rstar_majorizes.{0})
    (h_pavg : S_clm_price_averaging.{0})
    (fam : ClmV4.Family) {cell : ClmV4.CellRow} (hcell : cell ∈ ClmV4.cellsOf fam)
    {d : ι → ℝ} (hd_mem : d ∈ countRegionSet ι fam cell) :
    let tr := fam.triple
    (∀ i : ι,
      sec7Delta * d i ≤ cell.toCountRegion.priceCurve tr (layerH tr d, layerU tr d) (d i) ∧
      cell.toCountRegion.priceCurve tr (layerH tr d, layerU tr d) (d i) ≤ d i / sec7M) ∧
    1 ≤ ∑ i : ι, cell.toCountRegion.priceCurve tr (layerH tr d, layerU tr d) (d i) := by
  dsimp only
  set tr := fam.triple
  have htr := family_triple_valid fam
  have hvalid : cell.toCountRegion.Valid tr := (h_clm_v4.2.1 fam cell hcell).2.1
  refine ⟨fun i => ⟨le_max_left _ _, ?_⟩, ?_⟩
  · rcases eq_or_lt_of_le (hd_mem.1.1.1 i) with h0 | hpos
    · have hH_pos : 0 < layerH tr d :=
        (layerH_isLayerThreshold h_adapt tr htr (family_triple_g_mul_M_lt fam) hd_mem.1).1
      have hgH_nn : 0 ≤ tr.g * layerH tr d := (mul_pos htr.1 hH_pos).le
      rw [← h0]
      simp only [CountRegion.priceCurve, countRegionD, mul_zero, zero_sub, zero_mul, sub_zero,
        max_eq_right (neg_nonpos.mpr hgH_nn), max_eq_right (neg_nonpos.mpr hH_pos.le),
        add_zero, max_self, zero_div, le_refl]
    · exact (countRegion_vertex_upper_and_marked h_clm_v1 h_clm_v4 h_bridge
        h_lem_7_1 h_lem_8_1 h_lem_8_2 h_adapt h_rstar h_pavg fam hcell hd_mem i hpos).1
  · exact (h_cr_props tr cell.toCountRegion hvalid.1 hvalid.2.1 hvalid.2.2.1).2
      htr hvalid.2.2.2 d hd_mem.1.1 hd_mem.2.2.1

lemma countRegion_feasible {ι : Type} [Fintype ι] [DecidableEq ι]
    (h_clm_v1 : S_clm_v1)
    (h_clm_v4 : S_clm_v4)
    (h_bridge : V4V5Bridge)
    (h_lem_7_1 : S_lem_7_1.{0})
    (h_lem_8_1 : S_lem_8_1.{0})
    (h_lem_8_2 : S_lem_8_2.{0})
    (h_adapt : S_clm_adaptive_layer_props.{0})
    (h_rstar : S_clm_rstar_majorizes.{0})
    (h_pavg : S_clm_price_averaging.{0})
    (h_small : S_clm_all_vertices_small.{0})
    (fam : ClmV4.Family) {cell : ClmV4.CellRow} (hcell : cell ∈ ClmV4.cellsOf fam)
    {d : ι → ℝ} (hd_mem : d ∈ countRegionSet ι fam cell)
    (i : ι) (hi : 0 < d i)
    (b : ℝ)
    (hb : b ∈ Set.Icc (sec7Delta * d i)
      (cell.toCountRegion.priceCurve fam.triple (layerH fam.triple d, layerU fam.triple d) (d i))) :
    ∃ Z : PermanentOrder ι → ℝ → ℝ,
      (∀ π : PermanentOrder ι, IsControl (d i) (alg1PredMass d π i) (Z π)) ∧
      ∀ s ∈ ({0, 1 - b} : Set ℝ), ∀ σ ∈ ({0, 1} : Set ℝ),
        meshTestPasses paperCostTable i d Z b s σ := by
  obtain ⟨hB_le, hmarked⟩ := countRegion_vertex_upper_and_marked h_clm_v1 h_clm_v4 h_bridge
    h_lem_7_1 h_lem_8_1 h_lem_8_2 h_adapt h_rstar h_pavg fam hcell hd_mem i hi
  obtain ⟨Z, hZc, hZt⟩ := (h_small d hd_mem.1.1 hd_mem.1.2).1 i hi _
    (le_max_left _ _) hB_le hmarked b hb
  refine ⟨Z, fun π => ?_, hZt⟩
  rw [← predecessorMass_eq_alg1PredMass]
  exact hZc π

end UL.Proof_prop_6_1_RaceP
