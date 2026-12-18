import UL.Stmt.clm_b2_score_reduction
import UL.Stmt.lem_4_2
import UL.Stmt.lem_5_1
set_option autoImplicit false

namespace UL

open MeasureTheory

namespace Proof_clm_b2_score_reduction_Race2

/-! ### Exposure cap and cost-table regularity -/

lemma exposureCap_eq_maxExposure : exposureCap = maxExposure := by
  norm_num [exposureCap, maxExposure, maxExposureQ, exposureKnotsQ]

lemma exposureUpdate_zero_eq {q t : ℝ} (hq : q ≤ exposureCap) :
    exposureUpdate q t 0 = q := by
  simp [exposureUpdate, hq]

lemma indepCoverageUpdate_zero_eq (X t : ℝ) :
    indepCoverageUpdate X t 0 = X := by
  simp [indepCoverageUpdate]

lemma costTable_continuousOn (T : CostTable) (hT : T.Valid)
    (τ : Fin 4) (e : Fin 2) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) exposureCap) :
    ContinuousOn (fun v => T.eval τ e q v) (Set.Icc (0 : ℝ) 1) := by
  have hq' : q ∈ Set.Icc (0 : ℝ) maxExposure := by rwa [← exposureCap_eq_maxExposure]
  have hlip := (hT.2.2 τ e q hq').2.2
  refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun u hu v hv => ?_).continuousOn
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total u v with huv | hvu
  · have ⟨h0, h1⟩ := hlip u v hu.1 huv hv.2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have ⟨h0, h1⟩ := hlip v u hv.1 hvu hu.2
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

lemma J_convexOn_and_nonneg (T : CostTable) (hT : T.Valid)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) exposureCap) (τ : Fin 4) (e : Fin 2) :
    let J : ℝ → ℝ := fun v => T.eval τ e q v - T.evalBaseline q * v
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) J ∧ ∀ v ∈ Set.Icc (0 : ℝ) 1, 0 ≤ J v := by
  have hq' : q ∈ Set.Icc (0 : ℝ) maxExposure := by rwa [← exposureCap_eq_maxExposure]
  have ⟨hbounds, hconv, _⟩ := hT.2.2 τ e q hq'
  refine ⟨?_, fun v hv => sub_nonneg.mpr (hbounds v hv).2.1⟩
  have hlin : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun v => T.evalBaseline q * v) := by
    refine ⟨convex_Icc 0 1, fun u _ v _ α β _ _ _ => ?_⟩
    simp only [smul_eq_mul]
    linarith
  simpa [sub_eq_add_neg] using hconv.sub hlin

lemma J_continuousOn (T : CostTable) (hT : T.Valid)
    (τ : Fin 4) (e : Fin 2) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) exposureCap) :
    ContinuousOn (fun v => T.eval τ e q v - T.evalBaseline q * v) (Set.Icc (0 : ℝ) 1) :=
  (costTable_continuousOn T hT τ e hq).sub (continuousOn_const.mul continuousOn_id)

/-! ### Controls and mesh bounds -/

lemma meshN_eq : meshN = 20 := rfl

lemma meshPoint_zero : meshPoint 0 = 0 := by simp [meshPoint]

lemma meshPoint_meshN : meshPoint meshN = 1 := by simp [meshPoint, meshN_eq]

lemma meshPoint_mono {j k : ℕ} (h : j ≤ k) : meshPoint j ≤ meshPoint k := by
  unfold meshPoint
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num [meshN_eq])

lemma meshPoint_lt {j k : ℕ} (h : j < k) : meshPoint j < meshPoint k := by
  unfold meshPoint
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (by norm_num [meshN_eq])

lemma meshPoints_subset_Icc : meshPoints ⊆ Set.Icc (0 : ℝ) 1 := by
  intro v ⟨k, hk, hv⟩
  rw [hv]
  exact ⟨by simpa [meshPoint_zero] using meshPoint_mono (Nat.zero_le k),
    by simpa [meshPoint_meshN] using meshPoint_mono hk⟩

lemma isControl_bounds {t x : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    t * r ≤ Z r ∧ Z r ≤ min t ((x + t) * r) := by
  have hseg : ∀ k < meshN, ∀ u w : ℝ,
      u ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)) →
      w ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)) →
      u ≤ w → 0 ≤ Z w - Z u ∧ Z w - Z u ≤ (x + t) * (w - u) := by
    intro k hk u w hu hw huw
    obtain ⟨a, b, hab⟩ := hZ.1.2 k hk
    have hlt : meshPoint k < meshPoint (k + 1) := meshPoint_lt (Nat.lt_succ_self k)
    let m : ℝ := (meshPoint k + meshPoint (k + 1)) / 2
    have hm : m ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1)) := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hderiv_eq : deriv Z m = a := by
      have hev : Z =ᶠ[nhds m] (fun s => a * s + b) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hm) fun s hs => hab s ⟨hs.1.le, hs.2.le⟩
      have hd : HasDerivAt (fun s => a * s + b) a m := by
        simpa using ((hasDerivAt_id m).const_mul a).add_const b
      exact (hd.congr_of_eventuallyEq hev).deriv
    have ⟨ha0, ha1⟩ := hZ.2.2.2.1 k hk m hm
    rw [hderiv_eq] at ha0 ha1
    have hdiff : Z w - Z u = a * (w - u) := by
      rw [hab w hw, hab u hu]; ring
    rw [hdiff]
    exact ⟨mul_nonneg ha0 (sub_nonneg.mpr huw),
      mul_le_mul_of_nonneg_right ha1 (sub_nonneg.mpr huw)⟩
  have hrange : ∀ d k : ℕ, k + d ≤ meshN → ∀ u w : ℝ,
      meshPoint k ≤ u → u ≤ w → w ≤ meshPoint (k + d) →
      0 ≤ Z w - Z u ∧ Z w - Z u ≤ (x + t) * (w - u) := by
    intro d
    induction d with
    | zero =>
      intro k _ u w hku huw hw
      have heq : u = w := le_antisymm huw (by simpa using hw.trans hku)
      simp [heq]
    | succ d ih =>
      intro k hkd u w hku huw hw
      by_cases hwd : w ≤ meshPoint (k + d)
      · exact ih k (by omega) u w hku huw hwd
      · push_neg at hwd
        by_cases hud : meshPoint (k + d) ≤ u
        · exact hseg (k + d) (by omega) u w ⟨hud, huw.trans (by simpa [Nat.add_assoc] using hw)⟩
            ⟨hwd.le, by simpa [Nat.add_assoc] using hw⟩ huw
        · push_neg at hud
          have ⟨h1lo, h1hi⟩ := ih k (by omega) u (meshPoint (k + d)) hku hud.le le_rfl
          have ⟨h2lo, h2hi⟩ := hseg (k + d) (by omega) (meshPoint (k + d)) w
            ⟨le_rfl, meshPoint_mono (Nat.le_succ _)⟩
            ⟨hwd.le, by simpa [Nat.add_assoc] using hw⟩ hwd.le
          constructor <;> linarith
  have ⟨hlo1, hhi1⟩ := hrange meshN 0 (by omega) 0 r
    (by simp [meshPoint_zero]) hr.1 (by simpa [meshPoint_meshN] using hr.2)
  have ⟨hlo2, _⟩ := hrange meshN 0 (by omega) r 1
    (by simpa [meshPoint_zero] using hr.1) hr.2 (by simp [meshPoint_meshN])
  rw [hZ.2.1] at hhi1
  rw [hZ.2.2.1] at hlo2
  exact ⟨hZ.2.2.2.2 r hr, le_min (by linarith) (by linarith)⟩

lemma predMass_bounds {V : Type*} [Fintype V] {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V)
    (π : PermanentOrder V) (i : V) :
    0 ≤ alg1PredMass d π i ∧ alg1PredMass d π i + d i ≤ 1 := by
  classical
  constructor
  · exact Finset.sum_nonneg fun j _ => by split_ifs; exact hd.1 j; exact le_rfl
  · have hsplit : alg1PredMass d π i + d i =
        ∑ j : V, if π.rank j < π.rank i ∨ j = i then d j else 0 := by
      unfold alg1PredMass
      have h1 : (∑ j : V, if π.rank j < π.rank i ∨ j = i then d j else 0) =
          (∑ j : V, if π.rank j < π.rank i then d j else 0) +
          (∑ j : V, if j = i then d j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst hji; simp
        · by_cases hlt : π.rank j < π.rank i <;> simp [hji, hlt]
      simp [h1]
    rw [hsplit]
    calc (∑ j : V, if π.rank j < π.rank i ∨ j = i then d j else 0)
        ≤ ∑ j : V, d j := Finset.sum_le_sum fun j _ => by
          split_ifs
          · exact le_rfl
          · exact hd.1 j
      _ = 1 := hd.2

/-! ### Pointwise posterior operator properties (Part 2) -/

lemma pointwise_part2 (T : CostTable) (hT : T.Valid)
    (x t : ℝ) (hx : 0 ≤ x) (ht : 0 < t) (hxt : x + t ≤ 1)
    (Z : ℝ → ℝ) (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hZ_lo : t * (1 - v) ≤ Z (1 - v)) (hZ_hi : Z (1 - v) ≤ min t ((x + t) * (1 - v))) :
    branchCoverage0 x t Z 0 v ∈ Set.Icc (0 : ℝ) 1 ∧
    (0 < x → branchCoverage1 x t Z v ∈ Set.Icc (0 : ℝ) 1) ∧
    posteriorOp x t Z 0 id v = v ∧
    (∀ f : ℝ → ℝ, ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f →
      0 ≤ posteriorOp x t Z 0 f v - f v) ∧
    (∀ q ∈ Set.Icc (0 : ℝ) exposureCap, ∀ (τ : Fin 4) (e : Fin 2),
      let J : ℝ → ℝ := fun u => T.eval τ e q u - T.evalBaseline q * u
      (posteriorOp x t Z 0 J v - J v =
        posteriorOp x t Z 0 (fun u => T.eval τ e q u) v - T.eval τ e q v) ∧
      0 ≤ posteriorOp x t Z 0 J v - J v ∧
      ∀ (γ κ X : ℝ),
        localScoreWithGamma γ T τ e e x t Z q X (κ * t) (1 - κ * t) 0 v / t =
          κ * J v - (1 - κ * t) * ((posteriorOp x t Z 0 J v - J v) / t) +
            κ * T.evalBaseline q * (v - X)) := by
  have h1x_pos : 0 < 1 - x := by linarith
  have h1x_ne : (1 - x) ≠ 0 := ne_of_gt h1x_pos
  have hr0 : 0 ≤ 1 - v := by linarith [hv.2]
  have hr1 : 1 - v ≤ 1 := by linarith [hv.1]
  have hZt : Z (1 - v) ≤ t := (le_min_iff.mp hZ_hi).1
  have hZxt : Z (1 - v) ≤ (x + t) * (1 - v) := (le_min_iff.mp hZ_hi).2
  have hv0_mem : branchCoverage0 x t Z 0 v ∈ Set.Icc (0 : ℝ) 1 := by
    unfold branchCoverage0
    constructor
    · simp only [sub_zero, one_mul]
      have hnum_le : (1 - (x + t)) * (1 - v) + Z (1 - v) ≤ 1 - x := by nlinarith
      linarith [(div_le_one h1x_pos).mpr hnum_le]
    · simp only [sub_zero, one_mul]
      have hnum_nonneg : 0 ≤ (1 - (x + t)) * (1 - v) + Z (1 - v) := by nlinarith
      linarith [div_nonneg hnum_nonneg h1x_pos.le]
  have hv1_mem : 0 < x → branchCoverage1 x t Z v ∈ Set.Icc (0 : ℝ) 1 := by
    intro hxpos
    unfold branchCoverage1
    constructor
    · have hnum_le : (x + t) * (1 - v) - Z (1 - v) ≤ x := by nlinarith
      linarith [(div_le_one hxpos).mpr hnum_le]
    · have hnum_nonneg : 0 ≤ (x + t) * (1 - v) - Z (1 - v) := by linarith
      linarith [div_nonneg hnum_nonneg hxpos.le]
  have hmean : posteriorOp x t Z 0 id v = v := by
    unfold posteriorOp branchCoverage1 branchCoverage0
    simp only [id_eq, sub_zero, one_mul]
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · have hZeq : Z (1 - v) = t * (1 - v) := le_antisymm (by linarith) hZ_lo
      simp only [zero_mul, zero_add, sub_zero, one_mul, div_one, hZeq]
      ring
    · have hxne : x ≠ 0 := ne_of_gt hxpos
      field_simp [hxne, h1x_ne]
      ring
  have hjensen : ∀ f : ℝ → ℝ, ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f →
      0 ≤ posteriorOp x t Z 0 f v - f v := by
    intro f hf
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · have hZeq : Z (1 - v) = t * (1 - v) := le_antisymm (by linarith) hZ_lo
      have hv0_eq : branchCoverage0 0 t Z 0 v = v := by
        unfold branchCoverage0
        simp only [zero_add, sub_zero, one_mul, div_one, hZeq]
        ring
      simp [posteriorOp, hv0_eq]
    · have hconv := hf.2 (hv1_mem hxpos) hv0_mem hxpos.le (sub_nonneg.mpr (by linarith : x ≤ 1)) (by ring)
      simp only [smul_eq_mul] at hconv
      have hcomb : x * branchCoverage1 x t Z v + (1 - x) * branchCoverage0 x t Z 0 v = v := by
        simpa [posteriorOp] using hmean
      rw [hcomb] at hconv
      have : f v ≤ posteriorOp x t Z 0 f v := by simpa [posteriorOp] using hconv
      linarith
  refine ⟨hv0_mem, hv1_mem, hmean, hjensen, ?_⟩
  intro q hq τ e
  let J : ℝ → ℝ := fun u => T.eval τ e q u - T.evalBaseline q * u
  have hgap : posteriorOp x t Z 0 J v - J v =
      posteriorOp x t Z 0 (fun u => T.eval τ e q u) v - T.eval τ e q v := by
    have hm : x * branchCoverage1 x t Z v + (1 - x) * branchCoverage0 x t Z 0 v = v := by
      simpa [posteriorOp] using hmean
    dsimp [posteriorOp, J]
    linear_combination -T.evalBaseline q * hm
  have hJconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) J :=
    (J_convexOn_and_nonneg T hT hq τ e).1
  refine ⟨hgap, hjensen J hJconv, ?_⟩
  intro γ κ X
  have hqeq : exposureUpdate q t 0 = q := exposureUpdate_zero_eq hq.2
  have hXeq : indepCoverageUpdate X t 0 = X := indepCoverageUpdate_zero_eq X t
  unfold localScoreWithGamma
  rw [hqeq, hXeq, hgap]
  dsimp [J]
  have htne : t ≠ 0 := ne_of_gt ht
  field_simp [htne]
  ring

/-! ### Continuity and integrability on `[0, 1]` -/

lemma integrable_of_continuousOn_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ v ∂μ, v ∈ Set.Icc (0 : ℝ) 1) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    Integrable g μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hmeas : AEStronglyMeasurable g μ := by
    have h := hg.aestronglyMeasurable (μ := μ) measurableSet_Icc
    rwa [Measure.restrict_eq_self_of_ae_mem hsupp] at h
  exact Integrable.of_bound hmeas C (hsupp.mono fun v hv => hC v hv)

lemma posteriorOp_continuousOn {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (hxt : x + t ≤ 1)
    {Z : ℝ → ℝ} (hZ : IsControl t x Z) {G : ℝ → ℝ} (hG : ContinuousOn G (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (posteriorOp x t Z 0 G) (Set.Icc (0 : ℝ) 1) := by
  have hZr_cont : ContinuousOn (fun v => Z (1 - v)) (Set.Icc (0 : ℝ) 1) :=
    hZ.1.1.comp (continuousOn_const.sub continuousOn_id) fun v hv =>
      ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have h0_cont : ContinuousOn (branchCoverage0 x t Z 0) (Set.Icc (0 : ℝ) 1) := by
    unfold branchCoverage0
    exact continuousOn_const.sub
      (((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).add
        (continuousOn_const.mul hZr_cont)).div_const _)
  have h0_maps : Set.MapsTo (branchCoverage0 x t Z 0) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := by
    intro v hv
    have hr : 1 - v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have ⟨hlo, hhi⟩ := isControl_bounds hZ hr
    have hr0 : 0 ≤ 1 - v := hr.1
    have hv0 : 0 ≤ v := hv.1
    have h1x_pos : 0 < 1 - x := by linarith
    have hZt : Z (1 - v) ≤ t := (le_min_iff.mp hhi).1
    have h1xt : 0 ≤ 1 - (x + t) := by linarith
    have hnum_le : (1 - (x + t)) * (1 - v) + Z (1 - v) ≤ 1 - x := by
      have : 0 ≤ (1 - (x + t)) * v := mul_nonneg h1xt hv0
      linarith
    have hnum_nonneg : 0 ≤ (1 - (x + t)) * (1 - v) + Z (1 - v) := by
      have h1 : 0 ≤ (1 - (x + t)) * (1 - v) := mul_nonneg h1xt hr0
      have h2 : 0 ≤ t * (1 - v) := mul_nonneg ht.le hr0
      linarith
    unfold branchCoverage0
    simp only [sub_zero, one_mul]
    exact ⟨by linarith [(div_le_one h1x_pos).mpr hnum_le],
      by linarith [div_nonneg hnum_nonneg h1x_pos.le]⟩
  have hterm0 : ContinuousOn (fun v => (1 - x) * G (branchCoverage0 x t Z 0 v)) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (hG.comp h0_cont h0_maps)
  have hterm1 : ContinuousOn (fun v => x * G (branchCoverage1 x t Z v)) (Set.Icc (0 : ℝ) 1) := by
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · simpa using continuousOn_const
    · have h1_cont : ContinuousOn (branchCoverage1 x t Z) (Set.Icc (0 : ℝ) 1) := by
        unfold branchCoverage1
        exact continuousOn_const.sub
          (((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).sub hZr_cont).div_const _)
      have h1_maps : Set.MapsTo (branchCoverage1 x t Z) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := by
        intro v hv
        have hr : 1 - v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
        have ⟨hlo, hhi⟩ := isControl_bounds hZ hr
        have hv0 : 0 ≤ v := hv.1
        have hZxt : Z (1 - v) ≤ (x + t) * (1 - v) := (le_min_iff.mp hhi).2
        have hnum_le : (x + t) * (1 - v) - Z (1 - v) ≤ x := by
          have : 0 ≤ x * v := mul_nonneg hxpos.le hv0
          linarith
        have hnum_nonneg : 0 ≤ (x + t) * (1 - v) - Z (1 - v) := by linarith
        unfold branchCoverage1
        exact ⟨by linarith [(div_le_one hxpos).mpr hnum_le],
          by linarith [div_nonneg hnum_nonneg hxpos.le]⟩
      exact continuousOn_const.mul (hG.comp h1_cont h1_maps)
  exact hterm1.add hterm0

/-! ### Probability measure and measurability of key orderings -/

lemma isProbabilityMeasure_uniformUnitMeasure : IsProbabilityMeasure uniformUnitMeasure := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · simp [Real.volume_Icc]
  · simp [Real.volume_Icc]

lemma isProbabilityMeasure_keyMeasureWithPhantom (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasureWithPhantom V) := by
  haveI := isProbabilityMeasure_uniformUnitMeasure
  haveI : IsProbabilityMeasure (keyMeasure V) := by
    dsimp [keyMeasure]; infer_instance
  dsimp [keyMeasureWithPhantom]
  infer_instance

lemma measurable_keyClassOfKey : Measurable keyClassOfKey := by
  unfold keyClassOfKey
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const

lemma measurable_permanentOrderOfKeys (V : Type*) [Fintype V] [DecidableEq V] :
    Measurable (permanentOrderOfKeys : (V → ℝ) → PermanentOrder V) := by
  intro s _
  have hs : (permanentOrderOfKeys : (V → ℝ) → PermanentOrder V) ⁻¹' s =
      ⋃ π ∈ s, {θ : V → ℝ | permanentOrderOfKeys θ = π} := by
    ext θ; simp
  rw [hs]
  refine Set.Finite.measurableSet_biUnion (Set.toFinite s) fun π _ => ?_
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hchar : {θ : V → ℝ | permanentOrderOfKeys θ = π} =
      (⋂ i : V, {θ : V → ℝ | keyClassOfKey (θ i) = π.keyClass i}) ∩
      (⋂ j : V, ⋂ i : V,
        if π.rank j < π.rank i then
          {θ : V → ℝ | θ j < θ i ∨ (θ j = θ i ∧ e₀ j < e₀ i)}
        else Set.univ) := by
    ext θ
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro hθ
      subst hθ
      refine ⟨fun _ => rfl, fun j i => ?_⟩
      split_ifs with hji
      · change (permanentOrderOfKeys θ).rank j < (permanentOrderOfKeys θ).rank i at hji
        unfold permanentOrderOfKeys at hji
        dsimp only at hji
        let f : V → Lex (ℝ × Fin (Fintype.card V)) := fun v => toLex (θ v, e₀ v)
        let h_inj : Function.Injective f := fun a b hab =>
          e₀.injective (Prod.ext_iff.mp (ofLex.injective hab)).2
        letI : LinearOrder V := LinearOrder.lift' f h_inj
        let iso : Fin (Fintype.card V) ≃o V := monoEquivOfFin V rfl
        have hlt : iso (iso.toEquiv.symm j) < iso (iso.toEquiv.symm i) := iso.lt_iff_lt.mpr hji
        have hlt' : f j < f i := by
          have hj : iso (iso.toEquiv.symm j) = j := iso.toEquiv.apply_symm_apply j
          have hi : iso (iso.toEquiv.symm i) = i := iso.toEquiv.apply_symm_apply i
          rw [hj, hi] at hlt
          exact hlt
        exact Prod.Lex.lt_iff.mp hlt'
      · trivial
    · rintro ⟨hcls, hord⟩
      have hrank : (permanentOrderOfKeys θ).rank = π.rank := by
        let f : V → Lex (ℝ × Fin (Fintype.card V)) := fun v => toLex (θ v, e₀ v)
        let h_inj : Function.Injective f := fun a b hab =>
          e₀.injective (Prod.ext_iff.mp (ofLex.injective hab)).2
        letI : LinearOrder V := LinearOrder.lift' f h_inj
        let iso : Fin (Fintype.card V) ≃o V := monoEquivOfFin V rfl
        have hstrict : StrictMono π.rank.symm := by
          intro a b hab
          have hpair := hord (π.rank.symm a) (π.rank.symm b)
          have hlt' : π.rank (π.rank.symm a) < π.rank (π.rank.symm b) := by simpa using hab
          rw [if_pos hlt'] at hpair
          change f (π.rank.symm a) < f (π.rank.symm b)
          exact Prod.Lex.lt_iff.mpr hpair
        have hsymm : π.rank.symm = iso.toEquiv := by
          let o1 : Fin (Fintype.card V) ≃o V :=
            StrictMono.orderIsoOfSurjective π.rank.symm hstrict π.rank.symm.surjective
          let g : Fin (Fintype.card V) ≃o Fin (Fintype.card V) := o1.trans iso.symm
          have hg_le : ∀ e : Fin (Fintype.card V) ≃o Fin (Fintype.card V), ∀ k, k ≤ e k := by
            intro e k
            obtain ⟨m, hm⟩ := k
            induction m using Nat.strong_induction_on with
            | _ m ih =>
              by_contra hlt
              push_neg at hlt
              have hval : (e ⟨m, hm⟩).val < m := hlt
              have hrec := ih (e ⟨m, hm⟩).val hval (e ⟨m, hm⟩).isLt
              have h1 : (e ⟨m, hm⟩).val ≤ (e (e ⟨m, hm⟩)).val := hrec
              have h2 : e (e ⟨m, hm⟩) < e ⟨m, hm⟩ := e.strictMono hlt
              exact not_lt_of_ge h1 h2
          have hg_eq : ∀ k, g k = k := fun k =>
            le_antisymm (by simpa using hg_le g.symm (g k)) (hg_le g k)
          refine Equiv.ext fun k => ?_
          have := congrArg iso (hg_eq k)
          simpa [g, o1] using this
        ext v
        have hsymm' : iso.toEquiv.symm = π.rank := by
          calc iso.toEquiv.symm = π.rank.symm.symm := by rw [hsymm]
            _ = π.rank := Equiv.symm_symm π.rank
        exact congrArg Fin.val (congrFun (congrArg DFunLike.coe hsymm') v)
      have hkc : (permanentOrderOfKeys θ).keyClass = π.keyClass := funext hcls
      exact (PermanentOrder.equivSubtype V).injective (Subtype.ext (Prod.ext hrank hkc))
  rw [hchar]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun i => ?_
    exact (measurable_keyClassOfKey.comp (measurable_pi_apply i)) (MeasurableSet.singleton _)
  · refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun i => ?_
    split_ifs
    · exact (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)).union
        ((measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)).inter
          (MeasurableSet.const _))
    · exact MeasurableSet.univ

lemma measurable_extendedPermanentOrder (V : Type*) [Fintype V] [DecidableEq V] :
    Measurable (fun p : (V → ℝ) × ℝ => extendedPermanentOrder p.1 p.2) := by
  have hext : Measurable (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) := by
    refine measurable_pi_lambda _ fun w => ?_
    cases w with
    | base v => exact (measurable_pi_apply v).comp measurable_fst
    | phantom => exact measurable_snd
  exact (measurable_permanentOrderOfKeys (WithPhantom V)).comp hext

lemma measurable_rivalIndicatorWithPhantom {V : Type*} [Fintype V] [DecidableEq V]
    (B : WithPhantom V) (i : V) :
    Measurable (fun p : (V → ℝ) × ℝ =>
      rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i) := by
  cases B with
  | base j =>
    have hcomp : (fun p : (V → ℝ) × ℝ =>
        rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 (.base j) i) =
      (fun π : PermanentOrder V =>
        open Classical in if π.precedes j i then (1 : Fin 2) else 0) ∘
      (fun p : (V → ℝ) × ℝ => permanentOrderOfKeys p.1) := by
      funext p; simp [rivalIndicatorWithPhantom, rivalPrecedes]
    rw [hcomp]
    exact (measurable_of_countable _).comp ((measurable_permanentOrderOfKeys V).comp measurable_fst)
  | phantom =>
    have hcomp : (fun p : (V → ℝ) × ℝ =>
        rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 .phantom i) =
      fun p : (V → ℝ) × ℝ => if p.2 < p.1 i then (1 : Fin 2) else 0 := by
      funext p; simp [rivalIndicatorWithPhantom, rivalPrecedes]
    rw [hcomp]
    exact Measurable.ite (measurableSet_lt measurable_snd ((measurable_pi_apply i).comp measurable_fst))
      measurable_const measurable_const

lemma integrable_of_finite_key_factor {V : Type*} [Fintype V] [DecidableEq V]
    (B : WithPhantom V) (i : V)
    (g : PermanentOrder V × PermanentOrder (WithPhantom V) × Fin 2 → ℝ) :
    Integrable (fun p : (V → ℝ) × ℝ =>
      g (permanentOrderOfKeys p.1, extendedPermanentOrder p.1 p.2,
        rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i))
      (keyMeasureWithPhantom V) := by
  haveI := isProbabilityMeasure_keyMeasureWithPhantom V
  have hmap : Measurable (fun p : (V → ℝ) × ℝ =>
      (permanentOrderOfKeys p.1, extendedPermanentOrder p.1 p.2,
        rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i)) :=
    ((measurable_permanentOrderOfKeys V).comp measurable_fst).prodMk
      ((measurable_extendedPermanentOrder V).prodMk (measurable_rivalIndicatorWithPhantom B i))
  have hg : Measurable g := measurable_of_countable g
  have hmeas : Measurable (fun p : (V → ℝ) × ℝ =>
      g (permanentOrderOfKeys p.1, extendedPermanentOrder p.1 p.2,
        rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i)) := hg.comp hmap
  let S : Finset ℝ := Finset.univ.image (fun x => ‖g x‖)
  have hne : S.Nonempty := ⟨‖g (Classical.arbitrary _)‖, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  refine Integrable.of_bound hmeas.aestronglyMeasurable (S.max' hne) ?_
  exact Filter.Eventually.of_forall fun p =>
    Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

end Proof_clm_b2_score_reduction_Race2

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_b2_score_reduction (h_lem_4_2 : S_lem_4_2) (h_lem_5_1 : S_lem_5_1) : S_clm_b2_score_reduction := by
  intro T hT
  have _ := h_lem_4_2
  have _ := h_lem_5_1
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1)
    intro q hq
    refine ⟨?_, ?_⟩
    · intro t X
      have hqeq := Proof_clm_b2_score_reduction_Race2.exposureUpdate_zero_eq (t := t) hq.2
      exact ⟨hqeq,
        Proof_clm_b2_score_reduction_Race2.indepCoverageUpdate_zero_eq X t,
        by rw [hqeq],
        fun τ e v => by rw [hqeq]⟩
    · intro τ e
      exact Proof_clm_b2_score_reduction_Race2.J_convexOn_and_nonneg T hT hq τ e
  · -- Part (2)
    intro x t hx ht hxt Z v hv hZ_lo hZ_hi
    exact Proof_clm_b2_score_reduction_Race2.pointwise_part2 T hT x t hx ht hxt Z v hv hZ_lo hZ_hi
  · -- Part (3)
    intro V _ _ γ κ hκ i d hd ht Z hZ
    dsimp only
    set t : ℝ := d i with ht_def
    have hq_nonneg : ∀ q ∈ Set.Icc (0 : ℝ) exposureCap, 0 ≤ T.evalBaseline q := fun q hq =>
      (hT.2.1 q (by rwa [← Proof_clm_b2_score_reduction_Race2.exposureCap_eq_maxExposure])).1
    have hpart3ab :
        ∀ (q : ℝ), q ∈ Set.Icc (0 : ℝ) exposureCap → ∀ (X : ℝ)
          (ν : PermanentOrder (WithPhantom V) → Measure ℝ),
          (∀ πExt, IsProbabilityMeasure (ν πExt)) →
          (∀ πExt, ∀ᵐ v ∂(ν πExt), v ∈ Set.Icc (0 : ℝ) 1) →
          (∀ πExt, X ≤ ∫ v : ℝ, v ∂(ν πExt)) →
          let J_of : PermanentOrder V → Fin 2 → ℝ → ℝ :=
            fun π eB u => T.eval (π.keyClass i) eB q u - T.evalBaseline q * u
          let eq34 : PermanentOrder V → Fin 2 → ℝ → ℝ :=
            fun π eB v =>
              κ * J_of π eB v -
                (1 - κ * t) *
                  ((posteriorOp (alg1PredMass d π i) t (Z π) 0 (J_of π eB) v - J_of π eB v) / t)
          (∀ (B : WithPhantom V) (p : (V → ℝ) × ℝ),
            let π := permanentOrderOfKeys p.1
            let πExt := extendedPermanentOrder p.1 p.2
            let eB := rivalIndicatorWithPhantom π p.1 p.2 B i
            let x := alg1PredMass d π i
            (∀ᵐ v ∂(ν πExt), 0 ≤ posteriorOp x t (Z π) 0 (J_of π eB) v - J_of π eB v) ∧
            (0 ≤ ∫ v : ℝ, posteriorOp x t (Z π) 0 (J_of π eB) v - J_of π eB v ∂(ν πExt)) ∧
            (∫ v : ℝ, eq34 π eB v ∂(ν πExt)) ≤
              (∫ v : ℝ,
                localScoreWithGamma γ T (π.keyClass i) eB eB x t (Z π) q X
                  (κ * t) (1 - κ * t) 0 v
                ∂(ν πExt)) / t) ∧
          (∀ (B : WithPhantom V),
            (∫ p : (V → ℝ) × ℝ,
              (let π := permanentOrderOfKeys p.1
               let πExt := extendedPermanentOrder p.1 p.2
               let eB := rivalIndicatorWithPhantom π p.1 p.2 B i
               ∫ v : ℝ, eq34 π eB v ∂(ν πExt))
              ∂(keyMeasureWithPhantom V)) ≤
              lawExpectedLocalScoreWithGamma γ T i d Z q X ν (κ * t) (1 - κ * t) 0 B B / t) ∧
          (∀ B ∈ rivalsOf i,
            lawExpectedLocalScoreWithGamma γ T i d Z q X ν (κ * t) (1 - κ * t) 0 B B / t ≤
              lawTestValueWithGamma γ T i d Z q X ν (κ * t) (1 - κ * t) 0 B / t) := by
      intro q hq X ν hprob hsupp hmean
      dsimp only
      let J_of : PermanentOrder V → Fin 2 → ℝ → ℝ :=
        fun π eB u => T.eval (π.keyClass i) eB q u - T.evalBaseline q * u
      let eq34 : PermanentOrder V → Fin 2 → ℝ → ℝ :=
        fun π eB v =>
          κ * J_of π eB v -
            (1 - κ * t) *
              ((posteriorOp (alg1PredMass d π i) t (Z π) 0 (J_of π eB) v - J_of π eB v) / t)
      have h3a : ∀ (B : WithPhantom V) (p : (V → ℝ) × ℝ),
          let π := permanentOrderOfKeys p.1
          let πExt := extendedPermanentOrder p.1 p.2
          let eB := rivalIndicatorWithPhantom π p.1 p.2 B i
          let x := alg1PredMass d π i
          (∀ᵐ v ∂(ν πExt), 0 ≤ posteriorOp x t (Z π) 0 (J_of π eB) v - J_of π eB v) ∧
          (0 ≤ ∫ v : ℝ, posteriorOp x t (Z π) 0 (J_of π eB) v - J_of π eB v ∂(ν πExt)) ∧
          (∫ v : ℝ, eq34 π eB v ∂(ν πExt)) ≤
            (∫ v : ℝ,
              localScoreWithGamma γ T (π.keyClass i) eB eB x t (Z π) q X
                (κ * t) (1 - κ * t) 0 v
              ∂(ν πExt)) / t := by
        intro B p
        dsimp only
        set π := permanentOrderOfKeys p.1
        set πExt := extendedPermanentOrder p.1 p.2
        set eB := rivalIndicatorWithPhantom π p.1 p.2 B i
        set x := alg1PredMass d π i
        haveI := hprob πExt
        have ⟨hx0, hxt⟩ := Proof_clm_b2_score_reduction_Race2.predMass_bounds hd π i
        have hae_gap : ∀ᵐ v ∂(ν πExt), 0 ≤ posteriorOp x t (Z π) 0 (J_of π eB) v - J_of π eB v :=
          (hsupp πExt).mono fun v hv => by
            have hr : 1 - v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
            have ⟨hlo, hhi⟩ := Proof_clm_b2_score_reduction_Race2.isControl_bounds (hZ π) hr
            exact (Proof_clm_b2_score_reduction_Race2.pointwise_part2 T hT x t hx0 ht hxt (Z π) v hv hlo hhi).2.2.2.2 q hq (π.keyClass i) eB |>.2.1
        have hint_gap : 0 ≤ ∫ v : ℝ, posteriorOp x t (Z π) 0 (J_of π eB) v - J_of π eB v ∂(ν πExt) :=
          integral_nonneg_of_ae hae_gap
        have hJcont := Proof_clm_b2_score_reduction_Race2.J_continuousOn T hT (π.keyClass i) eB hq
        have hPJcont := Proof_clm_b2_score_reduction_Race2.posteriorOp_continuousOn hx0 ht hxt (hZ π) hJcont
        have heq34_cont : ContinuousOn (eq34 π eB) (Set.Icc (0 : ℝ) 1) :=
          (continuousOn_const.mul hJcont).sub
            (continuousOn_const.mul ((hPJcont.sub hJcont).div_const _))
        have heq34_int : Integrable (eq34 π eB) (ν πExt) :=
          Proof_clm_b2_score_reduction_Race2.integrable_of_continuousOn_Icc (hsupp πExt) heq34_cont
        have hlin_int : Integrable (fun v : ℝ => κ * T.evalBaseline q * (v - X)) (ν πExt) :=
          Proof_clm_b2_score_reduction_Race2.integrable_of_continuousOn_Icc (hsupp πExt)
            (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
        have hid_int : Integrable (fun v : ℝ => v) (ν πExt) :=
          Proof_clm_b2_score_reduction_Race2.integrable_of_continuousOn_Icc (hsupp πExt) continuousOn_id
        have hcongr :
            (fun v : ℝ => localScoreWithGamma γ T (π.keyClass i) eB eB x t (Z π) q X
              (κ * t) (1 - κ * t) 0 v / t) =ᵐ[ν πExt]
            (fun v : ℝ => eq34 π eB v + κ * T.evalBaseline q * (v - X)) :=
          (hsupp πExt).mono fun v hv => by
            have hr : 1 - v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
            have ⟨hlo, hhi⟩ := Proof_clm_b2_score_reduction_Race2.isControl_bounds (hZ π) hr
            exact (Proof_clm_b2_score_reduction_Race2.pointwise_part2 T hT x t hx0 ht hxt (Z π) v hv hlo hhi).2.2.2.2 q hq (π.keyClass i) eB |>.2.2 γ κ X
        have hscore_eq :
            (∫ v : ℝ, localScoreWithGamma γ T (π.keyClass i) eB eB x t (Z π) q X
              (κ * t) (1 - κ * t) 0 v ∂(ν πExt)) / t =
            (∫ v : ℝ, eq34 π eB v ∂(ν πExt)) +
              κ * T.evalBaseline q * ((∫ v : ℝ, v ∂(ν πExt)) - X) := by
          rw [← integral_div, integral_congr_ae hcongr, integral_add heq34_int hlin_int,
            integral_const_mul, integral_sub hid_int (integrable_const X), integral_const]
          simp [probReal_univ]
        have hnonneg : 0 ≤ κ * T.evalBaseline q * ((∫ v : ℝ, v ∂(ν πExt)) - X) :=
          mul_nonneg (mul_nonneg hκ (hq_nonneg q hq)) (sub_nonneg.mpr (hmean πExt))
        exact ⟨hae_gap, hint_gap, by linarith⟩
      refine ⟨h3a, ?_, ?_⟩
      · intro B
        have hint_lhs := Proof_clm_b2_score_reduction_Race2.integrable_of_finite_key_factor B i
          (fun tr => ∫ v : ℝ, eq34 tr.1 tr.2.2 v ∂(ν tr.2.1))
        have hint_rhs := Proof_clm_b2_score_reduction_Race2.integrable_of_finite_key_factor B i
          (fun tr => (∫ v : ℝ,
            localScoreWithGamma γ T (tr.1.keyClass i) tr.2.2 tr.2.2
              (alg1PredMass d tr.1 i) t (Z tr.1) q X (κ * t) (1 - κ * t) 0 v
            ∂(ν tr.2.1)) / t)
        have hrew : lawExpectedLocalScoreWithGamma γ T i d Z q X ν (κ * t) (1 - κ * t) 0 B B / t =
            ∫ p : (V → ℝ) × ℝ,
              (let π := permanentOrderOfKeys p.1
               let πExt := extendedPermanentOrder p.1 p.2
               let eB := rivalIndicatorWithPhantom π p.1 p.2 B i
               (∫ v : ℝ,
                 localScoreWithGamma γ T (π.keyClass i) eB eB (alg1PredMass d π i) t (Z π) q X
                   (κ * t) (1 - κ * t) 0 v
                 ∂(ν πExt)) / t)
              ∂(keyMeasureWithPhantom V) := by
          unfold lawExpectedLocalScoreWithGamma
          exact (integral_div t _).symm
        rw [hrew]
        exact integral_mono hint_lhs hint_rhs fun p => (h3a B p).2.2
      · intro B hB
        have hqeq := Proof_clm_b2_score_reduction_Race2.exposureUpdate_zero_eq (t := t) hq.2
        have hXeq := Proof_clm_b2_score_reduction_Race2.indepCoverageUpdate_zero_eq X t
        have hscore_expand :
            lawExpectedLocalScoreWithGamma γ T i d Z q X ν (κ * t) (1 - κ * t) 0 B B =
              (lawRivalExpectedCost T q i ν B - T.evalBaseline q * X) -
                (1 - κ * t) * (lawPosteriorExpectedCost T q i d Z ν 0 B - T.evalBaseline q * X) := by
          haveI := Proof_clm_b2_score_reduction_Race2.isProbabilityMeasure_keyMeasureWithPhantom V
          have hinner : ∀ p : (V → ℝ) × ℝ,
              (let π := permanentOrderOfKeys p.1
               let πExt := extendedPermanentOrder p.1 p.2
               let eB := rivalIndicatorWithPhantom π p.1 p.2 B i
               ∫ v : ℝ,
                 localScoreWithGamma γ T (π.keyClass i) eB eB (alg1PredMass d π i) t (Z π) q X
                   (κ * t) (1 - κ * t) 0 v
                 ∂(ν πExt)) =
              (let π := permanentOrderOfKeys p.1
               let πExt := extendedPermanentOrder p.1 p.2
               let eB := rivalIndicatorWithPhantom π p.1 p.2 B i
               (∫ v : ℝ, T.eval (π.keyClass i) eB q v ∂(ν πExt)) -
                 (1 - κ * t) *
                   (∫ v : ℝ, posteriorOp (alg1PredMass d π i) t (Z π) 0
                     (fun u => T.eval (π.keyClass i) eB q u) v ∂(ν πExt)) -
                 κ * t * (T.evalBaseline q * X)) := by
            intro p
            dsimp only
            set π := permanentOrderOfKeys p.1
            set πExt := extendedPermanentOrder p.1 p.2
            set eB := rivalIndicatorWithPhantom π p.1 p.2 B i
            haveI := hprob πExt
            have ⟨hx0, hxt⟩ := Proof_clm_b2_score_reduction_Race2.predMass_bounds hd π i
            have hFcont := Proof_clm_b2_score_reduction_Race2.costTable_continuousOn T hT (π.keyClass i) eB hq
            have hPFcont := Proof_clm_b2_score_reduction_Race2.posteriorOp_continuousOn hx0 ht hxt (hZ π) hFcont
            have hFint := Proof_clm_b2_score_reduction_Race2.integrable_of_continuousOn_Icc (hsupp πExt) hFcont
            have hPFint := Proof_clm_b2_score_reduction_Race2.integrable_of_continuousOn_Icc (hsupp πExt) hPFcont
            have hpt : (fun v : ℝ =>
                localScoreWithGamma γ T (π.keyClass i) eB eB (alg1PredMass d π i) t (Z π) q X
                  (κ * t) (1 - κ * t) 0 v) =
                (fun v : ℝ =>
                  (T.eval (π.keyClass i) eB q v -
                    (1 - κ * t) * posteriorOp (alg1PredMass d π i) t (Z π) 0
                      (fun u => T.eval (π.keyClass i) eB q u) v) -
                  κ * t * (T.evalBaseline q * X)) := by
              funext v
              unfold localScoreWithGamma
              rw [hqeq, hXeq]
              ring
            have hstep1 : Integrable (fun v : ℝ =>
                T.eval (π.keyClass i) eB q v -
                  (1 - κ * t) * posteriorOp (alg1PredMass d π i) t (Z π) 0
                    (fun u => T.eval (π.keyClass i) eB q u) v) (ν πExt) :=
              hFint.sub (hPFint.const_mul (1 - κ * t))
            rw [hpt, integral_sub hstep1 (integrable_const _),
              integral_sub hFint (hPFint.const_mul _), integral_const_mul, integral_const]
            simp [probReal_univ]
          have hF_outer := Proof_clm_b2_score_reduction_Race2.integrable_of_finite_key_factor B i
            (fun tr => ∫ v : ℝ, T.eval (tr.1.keyClass i) tr.2.2 q v ∂(ν tr.2.1))
          have hPF_outer := Proof_clm_b2_score_reduction_Race2.integrable_of_finite_key_factor B i
            (fun tr => ∫ v : ℝ, posteriorOp (alg1PredMass d tr.1 i) t (Z tr.1) 0
              (fun u => T.eval (tr.1.keyClass i) tr.2.2 q u) v ∂(ν tr.2.1))
          have hstep_outer : Integrable (fun p : (V → ℝ) × ℝ =>
              (let π := permanentOrderOfKeys p.1
               let πExt := extendedPermanentOrder p.1 p.2
               let eB := rivalIndicatorWithPhantom π p.1 p.2 B i
               (∫ v : ℝ, T.eval (π.keyClass i) eB q v ∂(ν πExt)) -
                 (1 - κ * t) *
                   (∫ v : ℝ, posteriorOp (alg1PredMass d π i) t (Z π) 0
                     (fun u => T.eval (π.keyClass i) eB q u) v ∂(ν πExt))))
              (keyMeasureWithPhantom V) :=
            hF_outer.sub (hPF_outer.const_mul (1 - κ * t))
          unfold lawExpectedLocalScoreWithGamma
          have hcongr_outer :
              (∫ p : (V → ℝ) × ℝ,
                (let π := permanentOrderOfKeys p.1
                 let πExt := extendedPermanentOrder p.1 p.2
                 ∫ v : ℝ,
                   localScoreWithGamma γ T (π.keyClass i)
                     (rivalIndicatorWithPhantom π p.1 p.2 B i)
                     (rivalIndicatorWithPhantom π p.1 p.2 B i)
                     (alg1PredMass d π i) (d i) (Z π) q X (κ * t) (1 - κ * t) 0 v
                   ∂(ν πExt))
                ∂(keyMeasureWithPhantom V)) =
              ∫ p : (V → ℝ) × ℝ,
                (let π := permanentOrderOfKeys p.1
                 let πExt := extendedPermanentOrder p.1 p.2
                 let eB := rivalIndicatorWithPhantom π p.1 p.2 B i
                 ((∫ v : ℝ, T.eval (π.keyClass i) eB q v ∂(ν πExt)) -
                   (1 - κ * t) *
                     (∫ v : ℝ, posteriorOp (alg1PredMass d π i) t (Z π) 0
                       (fun u => T.eval (π.keyClass i) eB q u) v ∂(ν πExt))) -
                   κ * t * (T.evalBaseline q * X))
                ∂(keyMeasureWithPhantom V) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
            exact hinner p
          rw [hcongr_outer, integral_sub hstep_outer (integrable_const _),
            integral_sub hF_outer (hPF_outer.const_mul _), integral_const_mul, integral_const]
          simp only [probReal_univ, one_smul]
          have hpost_eq : lawPosteriorExpectedCost T q i d Z ν 0 B =
              ∫ p : (V → ℝ) × ℝ,
                (let π := permanentOrderOfKeys p.1
                 let πExt := extendedPermanentOrder p.1 p.2
                 let eB := rivalIndicatorWithPhantom π p.1 p.2 B i
                 ∫ v : ℝ, posteriorOp (alg1PredMass d π i) t (Z π) 0
                   (fun u => T.eval (π.keyClass i) eB q u) v ∂(ν πExt))
                ∂(keyMeasureWithPhantom V) := by
            unfold lawPosteriorExpectedCost
            simp only [ht_def.symm, hqeq]
          rw [hpost_eq]
          unfold lawRivalExpectedCost
          ring
        have htest_expand :
            lawTestValueWithGamma γ T i d Z q X ν (κ * t) (1 - κ * t) 0 B =
              ((rivalsOf i).sup'
                ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
                (fun A => lawRivalExpectedCost T q i ν A) - T.evalBaseline q * X) -
                (1 - κ * t) * (lawPosteriorExpectedCost T q i d Z ν 0 B - T.evalBaseline q * X) := by
          unfold lawTestValueWithGamma testValueFromExpWithGamma
          simp only [ht_def.symm, hqeq, hXeq]
          ring
        have hsup : lawRivalExpectedCost T q i ν B ≤
            (rivalsOf i).sup'
              ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
              (fun A => lawRivalExpectedCost T q i ν A) :=
          Finset.le_sup' (f := fun A => lawRivalExpectedCost T q i ν A) hB
        exact div_le_div_of_nonneg_right (by linarith) ht.le
    refine ⟨hpart3ab, ?_⟩
    intro heq34_pos q hq X hX ν hν B hB
    have hprob : ∀ πExt, IsProbabilityMeasure (ν πExt) := fun πExt => (hν πExt).1.1
    have hsupp : ∀ πExt, ∀ᵐ v ∂(ν πExt), v ∈ Set.Icc (0 : ℝ) 1 := fun πExt =>
      (hν πExt).1.2.mono fun v hv => Proof_clm_b2_score_reduction_Race2.meshPoints_subset_Icc hv
    have hmean : ∀ πExt, X ≤ ∫ v : ℝ, v ∂(ν πExt) := fun πExt => (hν πExt).2.1
    have h0 := heq34_pos q hq X hX ν hν B hB
    have h1 := (hpart3ab q hq X ν hprob hsupp hmean).2.1 B
    have h2 := (hpart3ab q hq X ν hprob hsupp hmean).2.2 B hB
    have hdiv : 0 ≤ lawTestValueWithGamma γ T i d Z q X ν (κ * t) (1 - κ * t) 0 B / t :=
      h0.trans (h1.trans h2)
    have hmul : 0 ≤ lawTestValueWithGamma γ T i d Z q X ν (κ * t) (1 - κ * t) 0 B / t * t :=
      mul_nonneg hdiv ht.le
    rwa [div_mul_cancel₀ _ (ne_of_gt ht)] at hmul

end UL
