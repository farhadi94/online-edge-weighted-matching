import UL.Proof.clm_e1.Spec
set_option autoImplicit false

namespace UL.Proof_clm_e1

open MeasureTheory

universe u v

/-! ### 1. Constants and mesh-point identities -/

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

private lemma targetGamma_eq : UL.targetGamma = 3 / 5 := by
  norm_num [UL.targetGamma, UL.targetGammaQ]

private lemma sec7Delta_eq : UL.sec7Delta = 49 / 100 := by
  norm_num [UL.sec7Delta, UL.sec7DeltaQ]

private lemma sec7M_eq : UL.sec7M = 33 / 50 := by
  norm_num [UL.sec7M, UL.sec7MQ]

private lemma exposureCap_eq : UL.exposureCap = 7 / 2 := rfl

private lemma maxExposure_eq : UL.maxExposure = 7 / 2 := by
  norm_num [UL.maxExposure, UL.maxExposureQ, UL.exposureKnotsQ]

private lemma meshPoint_mem_Icc (k : Fin 21) :
    UL.meshPoint k.val ∈ Set.Icc (0 : ℝ) 1 := by
  have hk : (k.val : ℝ) ≤ 20 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  simp only [UL.meshPoint, UL.meshN, Set.mem_Icc]
  push_cast
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k.val]

private lemma meshPoint_fin_injective :
    Function.Injective (fun k : Fin 21 => UL.meshPoint k.val) := by
  intro a b hab
  simp only [UL.meshPoint, UL.meshN] at hab
  push_cast at hab
  have h : (a.val : ℝ) = (b.val : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective h)

private lemma one_sub_meshPoint (k : Fin 21) :
    1 - UL.meshPoint k.val = UL.meshPoint (20 - k.val) := by
  have hk : k.val ≤ 20 := Nat.le_of_lt_succ k.isLt
  simp only [UL.meshPoint, UL.meshN, Nat.cast_sub hk]
  push_cast
  ring

private lemma meshInterp_meshPoint (f : ℕ → ℝ) {k : ℕ} (hk : k ≤ 20) :
    UL.meshInterp f (UL.meshPoint k) = f k := by
  have hN : (UL.meshN : ℝ) = 20 := by norm_num [UL.meshN]
  have hmul : (UL.meshN : ℝ) * UL.meshPoint k = (k : ℝ) := by
    simp only [UL.meshPoint, hN]
    ring
  rw [UL.meshInterp, Finset.sum_eq_single k]
  · simp [hmul]
  · intro j _ hjk
    rw [hmul]
    have habs : (1 : ℝ) ≤ |(k : ℝ) - (j : ℝ)| := by
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have h1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        exact (by linarith : (1 : ℝ) ≤ (k : ℝ) - (j : ℝ)).trans (le_abs_self _)
      · have h1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
        exact (by linarith : (1 : ℝ) ≤ -((k : ℝ) - (j : ℝ))).trans (neg_le_abs _)
    rw [max_eq_left (by linarith), mul_zero]
  · intro hnot
    exfalso
    apply hnot
    simp only [Finset.mem_range, UL.meshN]
    omega

private lemma basicControl_posMass_meshPoint {t : ℝ} (ht0 : 0 ≤ t)
    (pos : Fin 2) (k : Fin 21) :
    UL.basicControl t (posMass t pos) (1 - UL.meshPoint k.val) =
      z0Val t pos (UL.meshPoint k.val) := by
  have hv := meshPoint_mem_Icc k
  rw [UL.basicControl, UL.smoothedControl, one_sub_meshPoint k,
    meshInterp_meshPoint _ (by omega), ← one_sub_meshPoint k, sub_sub_cancel]
  simp only [UL.smoothedControlBreakpoint, ↓reduceIte, posMass, z0Val]
  fin_cases pos
  · simp only [Fin.zero_eta, ↓reduceIte, zero_mul]
    rw [min_eq_right (mul_nonneg ht0 hv.1), add_zero]
  · simp only [Fin.mk_one, fin2_one_ne_zero, ↓reduceIte, min_def]
    split_ifs <;> linarith

private lemma posteriorOp_zero_posMass {t : ℝ} (ht0 : 0 ≤ t)
    (pos : Fin 2) (G : ℝ → ℝ) (k : Fin 21) :
    UL.posteriorOp (posMass t pos) t (UL.basicControl t (posMass t pos)) 0 G
        (UL.meshPoint k.val) =
      post0 t pos G (UL.meshPoint k.val) := by
  have hZ := basicControl_posMass_meshPoint ht0 pos k
  simp only [UL.posteriorOp, UL.branchCoverage1, UL.branchCoverage0, post0, hZ]
  set v := UL.meshPoint k.val
  fin_cases pos
  · simp only [Fin.zero_eta, posMass, z0Val, ↓reduceIte, zero_mul, zero_add, sub_zero,
      one_mul, div_one]
    congr 1
    ring
  · simp only [Fin.mk_one, posMass, z0Val, fin2_one_ne_zero, ↓reduceIte, sub_add_cancel,
      one_mul, sub_self, zero_mul, zero_add, sub_zero, sub_sub_cancel]
    congr 1
    · by_cases h1t : 1 - t = 0
      · simp [h1t]
      · congr 2
        rw [show (1 : ℝ) - (1 - v - min t (1 - v)) / (1 - t) =
            ((1 - t) - (1 - v - min t (1 - v))) / (1 - t) by field_simp [h1t]]
        congr 1
        simp only [min_def]
        split_ifs <;> linarith
    · by_cases ht : t = 0
      · simp [ht]
      · congr 2
        rw [show (1 : ℝ) - min t (1 - v) / t = (t - min t (1 - v)) / t by field_simp [ht]]
        congr 1
        simp only [min_def, max_def]
        split_ifs <;> linarith

private lemma posteriorOp_one_posMass {t : ℝ} (ht0 : 0 ≤ t)
    (pos : Fin 2) (G : ℝ → ℝ) (k : Fin 21) :
    UL.posteriorOp (posMass t pos) t (UL.basicControl t (posMass t pos)) 1 G
        (UL.meshPoint k.val) =
      post1 t pos G (UL.meshPoint k.val) := by
  have hZ := basicControl_posMass_meshPoint ht0 pos k
  simp only [UL.posteriorOp, UL.branchCoverage1, UL.branchCoverage0, post1, hZ]
  set v := UL.meshPoint k.val
  fin_cases pos
  · simp only [Fin.zero_eta, posMass, z0Val, ↓reduceIte, zero_mul, zero_add, sub_zero,
      sub_self, add_zero, one_mul, div_one]
    congr 1
    ring
  · simp only [Fin.mk_one, posMass, z0Val, fin2_one_ne_zero, ↓reduceIte, sub_add_cancel,
      one_mul, sub_self, zero_mul, add_zero, zero_div, sub_zero, sub_sub_cancel]
    congr 1
    by_cases h1t : 1 - t = 0
    · simp [h1t]
    · congr 2
      rw [show (1 : ℝ) - (1 - v - min t (1 - v)) / (1 - t) =
          ((1 - t) - (1 - v - min t (1 - v))) / (1 - t) by field_simp [h1t]]
      congr 1
      simp only [min_def]
      split_ifs <;> linarith

private lemma z0Val_one (pos : Fin 2) {v : ℝ} (hv0 : 0 ≤ v) :
    z0Val 1 pos v = 1 - v := by
  fin_cases pos
  · simp [z0Val]
  · simp [z0Val, min_eq_right (by linarith : 1 - v ≤ 1)]

private lemma post0_one (pos : Fin 2) (G : ℝ → ℝ) {v : ℝ} (hv0 : 0 ≤ v) :
    post0 1 pos G v = G v := by
  fin_cases pos
  · simp [post0]
  · simp only [post0, Fin.mk_one, fin2_one_ne_zero, ↓reduceIte, sub_self, zero_mul,
      zero_add, one_mul, div_one]
    rw [show (1 : ℝ) + v - 1 = v by ring, max_eq_right hv0]

private lemma post1_one (pos : Fin 2) (G : ℝ → ℝ) (v : ℝ) :
    post1 1 pos G v = G 1 := by
  fin_cases pos
  · simp [post1]
  · simp [post1]

private lemma mul_z0Val_M_le {t b v : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hbt : b * (33 / 50) ≤ t) (hv1 : v ≤ 1) (e : Fin 2) :
    b * z0Val (33 / 50) e v ≤ z0Val t e v := by
  fin_cases e
  · simp only [z0Val, Fin.zero_eta, ↓reduceIte]
    nlinarith
  · simp only [z0Val, Fin.mk_one, fin2_one_ne_zero, ↓reduceIte]
    refine le_min ?_ ?_
    · nlinarith [min_le_left (33 / 50 : ℝ) (1 - v)]
    · nlinarith [min_le_right (33 / 50 : ℝ) (1 - v)]

/-! ### 2. Predecessor mass and single-rival extraction -/

private lemma predecessorMass_eq_alg1PredMass {V : Type u} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (π : UL.PermanentOrder V) (i : V) :
    UL.predecessorMass d π.precedes i = UL.alg1PredMass d π i := by
  unfold UL.predecessorMass UL.alg1PredMass
  have hcongr : ∀ s : Finset V,
      (open Classical in ∑ j ∈ s, if π.precedes j i then d j else 0) =
        ∑ j ∈ s, if π.rank j < π.rank i then d j else 0 := by
    intro s
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : π.rank j < π.rank i
    · simp [UL.PermanentOrder.precedes, h]
    · simp [UL.PermanentOrder.precedes, h]
  rw [hcongr, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  simp

private lemma single_rival_of_lt_one {V : Type u} [Fintype V] [DecidableEq V]
    {d : V → ℝ} {i : V} {t : ℝ}
    (hd : d ∈ stdSimplex ℝ V) (hdi : d i = t) (ht1 : t < 1)
    (hlist : open Classical in
      (UL.rivalList d i).filter (· ≠ 0) = (UL.singleRivalMultiset (1 - t)).filter (· ≠ 0)) :
    ∃ r₁ : V, r₁ ≠ i ∧ d r₁ = 1 - t ∧ ∀ j : V, j ≠ i → j ≠ r₁ → d j = 0 := by
  have hne : (1 : ℝ) - t ≠ 0 := by linarith
  have hmem_rhs : open Classical in
      (1 - t) ∈ (UL.singleRivalMultiset (1 - t)).filter (· ≠ 0) := by
    classical
    simp [UL.singleRivalMultiset, UL.singleRivalList, hne]
  have hmem_lhs : open Classical in
      (1 - t) ∈ (UL.rivalList d i).filter (· ≠ 0) := by
    rwa [hlist]
  have hmem_rl : (1 - t) ∈ UL.rivalList d i := by
    classical
    exact (Multiset.mem_filter.mp hmem_lhs).1
  simp only [UL.rivalList, Multiset.mem_map, Finset.mem_val, Finset.mem_erase,
    Finset.mem_univ, and_true] at hmem_rl
  rcases hmem_rl with ⟨r₁, hr₁i, hdr₁⟩
  refine ⟨r₁, hr₁i, hdr₁, fun j hji hjr => ?_⟩
  have hsum_all : ∑ x : V, d x = 1 := hd.2
  have hsum1 : ∑ x ∈ (Finset.univ : Finset V).erase i, d x = 1 - t := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hsum_all, hdi]
  have hr₁_mem : r₁ ∈ (Finset.univ : Finset V).erase i :=
    Finset.mem_erase.mpr ⟨hr₁i, Finset.mem_univ r₁⟩
  have hsum2 : ∑ x ∈ ((Finset.univ : Finset V).erase i).erase r₁, d x = 0 := by
    rw [Finset.sum_erase_eq_sub hr₁_mem, hsum1, hdr₁, sub_self]
  have hj_mem : j ∈ ((Finset.univ : Finset V).erase i).erase r₁ :=
    Finset.mem_erase.mpr ⟨hjr, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hd.1 x)).mp hsum2 j hj_mem

private lemma alg1PredMass_of_single_rival {V : Type u} [Fintype V] [DecidableEq V]
    {d : V → ℝ} {i r₁ : V} {t : ℝ}
    (hdr₁ : d r₁ = 1 - t)
    (hzero : ∀ j : V, j ≠ i → j ≠ r₁ → d j = 0)
    (π : UL.PermanentOrder V) (θ : V → ℝ) (θ_ph : ℝ) :
    UL.alg1PredMass d π i =
      posMass t (UL.rivalIndicatorWithPhantom π θ θ_ph (.base r₁) i) := by
  rw [UL.alg1PredMass, Finset.sum_eq_single r₁]
  · simp only [UL.rivalIndicatorWithPhantom, UL.rivalPrecedes, UL.PermanentOrder.precedes,
      posMass, hdr₁]
    by_cases h : π.rank r₁ < π.rank i <;> simp [h]
  · intro j _ hjr
    by_cases hji : j = i
    · subst hji; simp
    · simp [hzero j hji hjr]
  · intro hnot
    exact absurd (Finset.mem_univ r₁) hnot

private lemma alg1PredMass_of_eq_one {V : Type u} [Fintype V] [DecidableEq V]
    {d : V → ℝ} {i : V} (hd : d ∈ stdSimplex ℝ V) (hdi : d i = 1)
    (π : UL.PermanentOrder V) :
    UL.alg1PredMass d π i = 0 := by
  have hsum1 : ∑ x ∈ (Finset.univ : Finset V).erase i, d x = 0 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hd.2, hdi, sub_self]
  have hzero : ∀ j : V, j ≠ i → d j = 0 := fun j hji =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hd.1 x)).mp hsum1 j
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  rw [UL.alg1PredMass]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hji : j = i
  · subst hji; simp
  · simp [hzero j hji]

/-! ### 3. Mesh law integration -/

private lemma integral_of_isMeshLaw {μ : Measure ℝ} (hμ : UL.IsMeshLaw μ) (f : ℝ → ℝ) :
    ∫ v : ℝ, f v ∂μ =
      ∑ k : Fin 21, μ.real {UL.meshPoint k.val} * f (UL.meshPoint k.val) := by
  haveI : IsProbabilityMeasure μ := hμ.1
  let g : ℝ → ℝ := fun v =>
    ∑ k : Fin 21, Set.indicator {UL.meshPoint k.val} (fun _ => f (UL.meshPoint k.val)) v
  have hae : f =ᵐ[μ] g := by
    filter_upwards [hμ.2] with v hv
    rcases hv with ⟨m, hm, rfl⟩
    let k₀ : Fin 21 := ⟨m, by simp only [UL.meshN] at hm; omega⟩
    dsimp only [g]
    rw [Finset.sum_eq_single k₀]
    · simp [k₀]
    · intro k _ hkk₀
      have hne : UL.meshPoint k₀.val ≠ UL.meshPoint k.val :=
        fun heq => hkk₀ (meshPoint_fin_injective heq).symm
      simp [k₀, Set.indicator_of_notMem, hne]
    · intro hnot
      exact absurd (Finset.mem_univ k₀) hnot
  rw [integral_congr_ae hae]
  dsimp only [g]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul]
  · intro k _
    exact (integrable_indicator_iff (measurableSet_singleton _)).mpr
      (integrableOn_const (measure_ne_top μ _))

private lemma isMeshVec_of_isMeshLawFor {q X : ℝ} {μ : Measure ℝ}
    (hμ : UL.IsMeshLawFor q X μ) :
    IsMeshVec X (UL.exposureUpper q) (fun k : Fin 21 => μ.real {UL.meshPoint k.val}) := by
  haveI : IsProbabilityMeasure μ := hμ.1.1
  refine ⟨fun _ => measureReal_nonneg, ?_, ?_, ?_⟩
  · have h1 := integral_of_isMeshLaw hμ.1 (fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h1
    exact h1.symm
  · have hid := integral_of_isMeshLaw hμ.1 (fun v => v)
    rw [← hid]
    exact hμ.2.1
  · have hid := integral_of_isMeshLaw hμ.1 (fun v => v)
    rw [← hid]
    exact hμ.2.2

/-! ### 4. Measurability and exact arc probabilities -/

private lemma uniformUnitMeasure_eq :
    UL.uniformUnitMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [UL.uniformUnitMeasure, ProbabilityTheory.cond, Real.volume_Icc]
  simp

private lemma isProb_uniformUnitMeasure : IsProbabilityMeasure UL.uniformUnitMeasure := by
  refine ⟨?_⟩
  rw [uniformUnitMeasure_eq, Measure.restrict_apply_univ, Real.volume_Icc]
  simp

private lemma noAtoms_uniformUnitMeasure : NoAtoms UL.uniformUnitMeasure := by
  rw [uniformUnitMeasure_eq]
  infer_instance

private lemma isProb_keyMeasure (W : Type u) [Fintype W] :
    IsProbabilityMeasure (UL.keyMeasure W) := by
  haveI := isProb_uniformUnitMeasure
  dsimp only [UL.keyMeasure]
  infer_instance

private lemma isProb_keyMeasureWithPhantom (V : Type u) [Fintype V] :
    IsProbabilityMeasure (UL.keyMeasureWithPhantom V) := by
  haveI := isProb_uniformUnitMeasure
  haveI := isProb_keyMeasure V
  dsimp only [UL.keyMeasureWithPhantom]
  infer_instance

private lemma uniformUnitMeasure_Iio {x : ℝ} (hx1 : x ≤ 1) :
    UL.uniformUnitMeasure (Set.Iio x) = ENNReal.ofReal x := by
  rw [uniformUnitMeasure_eq, Measure.restrict_apply measurableSet_Iio]
  have hinter : Set.Iio x ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 x := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨hyx, hy0, _⟩; exact ⟨hy0, hyx⟩
    · rintro ⟨hy0, hyx⟩; exact ⟨hyx, hy0, by linarith⟩
  rw [hinter, Real.volume_Ico, sub_zero]

private lemma uniformUnitMeasure_Ici {x : ℝ} (hx0 : 0 ≤ x) :
    UL.uniformUnitMeasure (Set.Ici x) = ENNReal.ofReal (1 - x) := by
  rw [uniformUnitMeasure_eq, Measure.restrict_apply measurableSet_Ici]
  have hinter : Set.Ici x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc x 1 := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    constructor
    · rintro ⟨hxy, _, hy1⟩; exact ⟨hxy, hy1⟩
    · rintro ⟨hxy, hy1⟩; exact ⟨hxy, by linarith, hy1⟩
  rw [hinter, Real.volume_Icc]

private lemma measurable_keyClassOfKey : Measurable UL.keyClassOfKey := by
  unfold UL.keyClassOfKey
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const

private lemma measurableSet_keyBin (τ : Fin 4) : MeasurableSet (UL.keyBin τ) := by
  fin_cases τ
  · exact measurableSet_Ico
  · exact measurableSet_Ico
  · exact measurableSet_Ico
  · exact measurableSet_Icc

private lemma keyBin_subset_Icc (τ : Fin 4) : UL.keyBin τ ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  fin_cases τ <;> simp only [UL.keyBin, Set.mem_Ico, Set.mem_Icc] at hx ⊢ <;>
    constructor <;> linarith

private lemma keyClassOfKey_eq_iff {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (τ : Fin 4) :
    UL.keyClassOfKey x = τ ↔ x ∈ UL.keyBin τ := by
  rcases hx with ⟨hx0, hx1⟩
  fin_cases τ <;>
    simp only [UL.keyClassOfKey, UL.keyBin, Set.mem_Ico, Set.mem_Icc, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk] <;>
    split_ifs <;>
    constructor <;> intro h <;>
    first | (exfalso; revert h; decide) | (constructor <;> linarith) | rfl | linarith

private lemma permanentOrderOfKeys_rank_lt_iff {W : Type u} [Fintype W]
    (θ : W → ℝ) (j i : W) :
    (UL.permanentOrderOfKeys θ).rank j < (UL.permanentOrderOfKeys θ).rank i ↔
      θ j < θ i ∨ (θ j = θ i ∧ Fintype.equivFin W j < Fintype.equivFin W i) := by
  let e₀ : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let f : W → Lex (ℝ × Fin (Fintype.card W)) := fun w => toLex (θ w, e₀ w)
  have h_inj : Function.Injective f := fun a b hab => by
    have h1 : (θ a, e₀ a) = (θ b, e₀ b) := ofLex.injective hab
    exact e₀.injective (Prod.ext_iff.mp h1).2
  letI lo : LinearOrder W := LinearOrder.lift' f h_inj
  let iso : Fin (Fintype.card W) ≃o W := monoEquivOfFin W rfl
  change iso.symm j < iso.symm i ↔ _
  rw [iso.symm.lt_iff_lt]
  change f j < f i ↔ _
  exact Prod.Lex.lt_iff

private lemma measurableSet_rank_lt {W : Type u} [Fintype W] (j i : W) :
    MeasurableSet {θ : W → ℝ |
      (UL.permanentOrderOfKeys θ).rank j < (UL.permanentOrderOfKeys θ).rank i} := by
  have heq : {θ : W → ℝ |
      (UL.permanentOrderOfKeys θ).rank j < (UL.permanentOrderOfKeys θ).rank i} =
      {θ : W → ℝ | θ j < θ i} ∪
        ({θ : W → ℝ | θ j = θ i} ∩
          { _θ : W → ℝ | Fintype.equivFin W j < Fintype.equivFin W i}) := by
    ext θ
    simp [permanentOrderOfKeys_rank_lt_iff]
  rw [heq]
  refine (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)).union ?_
  refine (measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)).inter ?_
  exact MeasurableSet.const _

private lemma equivFin_val_eq_card {W : Type u} [Fintype W] {n : ℕ}
    (e : W ≃ Fin n) (x : W) :
    (e x).val = (Finset.univ.filter (fun y : W => e y < e x)).card := by
  symm
  calc (Finset.univ.filter (fun y : W => e y < e x)).card
      = (Finset.Iio (e x)).card := by
        refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
        · intro y hy
          exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hy).2
        · intro y₁ _ y₂ _ h
          exact e.injective h
        · intro z hz
          refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
          exact Finset.mem_Iio.mp hz
    _ = (e x).val := by simp

private lemma equivFin_eq_of_lt_iff {W : Type u} [Fintype W] {n : ℕ}
    (e₁ e₂ : W ≃ Fin n) (h : ∀ j i : W, e₁ j < e₁ i ↔ e₂ j < e₂ i) :
    e₁ = e₂ := by
  ext x
  rw [equivFin_val_eq_card e₁ x, equivFin_val_eq_card e₂ x]
  congr 1
  ext y
  simp [h y x]

private lemma measurable_permanentOrderOfKeys {W : Type u} [Fintype W] :
    Measurable (UL.permanentOrderOfKeys (V := W)) := by
  refine measurable_to_countable fun θ₀ => ?_
  generalize UL.permanentOrderOfKeys θ₀ = π
  have heq : UL.permanentOrderOfKeys ⁻¹' {π} =
      (⋂ j : W, ⋂ i : W,
        if π.rank j < π.rank i then
          {θ : W → ℝ | (UL.permanentOrderOfKeys θ).rank j < (UL.permanentOrderOfKeys θ).rank i}
        else
          {θ : W → ℝ | (UL.permanentOrderOfKeys θ).rank j < (UL.permanentOrderOfKeys θ).rank i}ᶜ) ∩
      (⋂ i : W, {θ : W → ℝ | UL.keyClassOfKey (θ i) = π.keyClass i}) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_setOf_eq]
    constructor
    · intro hθ
      constructor
      · intro j i
        split_ifs with hji
        · simp [hθ, hji]
        · simp [hθ, hji]
      · intro i
        have := congrArg (fun p : UL.PermanentOrder W => p.keyClass i) hθ
        exact this
    · rintro ⟨hrk, hkc⟩
      have hlt : ∀ j i : W,
          (UL.permanentOrderOfKeys θ).rank j < (UL.permanentOrderOfKeys θ).rank i ↔
            π.rank j < π.rank i := by
        intro j i
        have hji := hrk j i
        by_cases hp : π.rank j < π.rank i
        · simp only [hp, ↓reduceIte, Set.mem_setOf_eq] at hji
          exact ⟨fun _ => hp, fun _ => hji⟩
        · simp only [hp, ↓reduceIte, Set.mem_compl_iff, Set.mem_setOf_eq] at hji
          exact ⟨fun h => absurd h hji, fun h => absurd h hp⟩
      have hrk_eq : (UL.permanentOrderOfKeys θ).rank = π.rank :=
        equivFin_eq_of_lt_iff _ _ hlt
      have hkc_eq : (UL.permanentOrderOfKeys θ).keyClass = π.keyClass :=
        funext hkc
      apply (UL.PermanentOrder.equivSubtype W).injective
      apply Subtype.ext
      exact Prod.ext hrk_eq hkc_eq
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun i => ?_
    split_ifs
    · exact measurableSet_rank_lt j i
    · exact (measurableSet_rank_lt j i).compl
  · refine MeasurableSet.iInter fun i => ?_
    exact (measurable_keyClassOfKey.comp (measurable_pi_apply i)) (measurableSet_singleton _)

private lemma measurable_extendKeysWithPhantom {V : Type u} :
    Measurable (fun p : (V → ℝ) × ℝ => UL.extendKeysWithPhantom p.1 p.2) := by
  refine measurable_pi_lambda _ fun w => ?_
  cases w with
  | base v => exact (measurable_pi_apply v).comp measurable_fst
  | phantom => exact measurable_snd

private lemma measurable_extendedPermanentOrder {V : Type u} [Fintype V] :
    Measurable (fun p : (V → ℝ) × ℝ => UL.extendedPermanentOrder p.1 p.2) :=
  measurable_permanentOrderOfKeys.comp measurable_extendKeysWithPhantom

private lemma measurable_rivalIndicatorWithPhantom {V : Type u} [Fintype V]
    (B : UL.WithPhantom V) (i : V) :
    Measurable (fun p : (V → ℝ) × ℝ =>
      UL.rivalIndicatorWithPhantom (UL.permanentOrderOfKeys p.1) p.1 p.2 B i) := by
  unfold UL.rivalIndicatorWithPhantom
  refine Measurable.ite ?_ measurable_const measurable_const
  cases B with
  | base j =>
    exact measurable_fst (measurableSet_rank_lt j i)
  | phantom =>
    exact measurableSet_lt measurable_snd ((measurable_pi_apply i).comp measurable_fst)

private lemma integrable_comp_of_finite {Ω : Type u} {α : Type v}
    [MeasurableSpace Ω] [MeasurableSpace α] [DiscreteMeasurableSpace α] [Finite α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → α} (hg : Measurable g) (f : α → ℝ) :
    Integrable (fun x => f (g x)) μ := by
  haveI : Fintype α := Fintype.ofFinite α
  refine Integrable.of_bound (Measurable.of_discrete.comp hg).aestronglyMeasurable
    (∑ a : α, ‖f a‖) (Filter.Eventually.of_forall fun x => ?_)
  exact Finset.single_le_sum (fun a _ => norm_nonneg (f a)) (Finset.mem_univ (g x))

private lemma measurePreserving_extendKeysWithPhantom (V : Type u) [Fintype V] :
    MeasurePreserving (fun p : (V → ℝ) × ℝ => UL.extendKeysWithPhantom p.1 p.2)
      (UL.keyMeasureWithPhantom V) (UL.keyMeasure (UL.WithPhantom V)) := by
  haveI := isProb_uniformUnitMeasure
  haveI := isProb_keyMeasure V
  refine ⟨measurable_extendKeysWithPhantom, ?_⟩
  dsimp only [UL.keyMeasure]
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_extendKeysWithPhantom (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (V → ℝ) × ℝ => UL.extendKeysWithPhantom p.1 p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun x : V => s (.base x)) ×ˢ s .phantom := by
    ext ⟨θ, θ_ph⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      exact ⟨fun x => h (.base x), h .phantom⟩
    · rintro ⟨hb, hp⟩ w
      cases w with
      | base x => exact hb x
      | phantom => exact hp
  rw [hpre, UL.keyMeasureWithPhantom, Measure.prod_prod, UL.keyMeasure, Measure.pi_pi]
  have hprod : (∏ w : UL.WithPhantom V, UL.uniformUnitMeasure (s w)) =
      UL.uniformUnitMeasure (s .phantom) * ∏ x : V, UL.uniformUnitMeasure (s (.base x)) := by
    rw [← Fintype.prod_equiv (UL.WithPhantom.equivOption V).symm
      (fun o : Option V => UL.uniformUnitMeasure (s ((UL.WithPhantom.equivOption V).symm o)))
      (fun w => UL.uniformUnitMeasure (s w)) (fun _ => rfl)]
    rw [Fintype.prod_option]
    rfl
  rw [hprod, mul_comm]

private lemma measurePreserving_eval_two {W : Type u} [Fintype W] [DecidableEq W]
    {a b : W} (hab : a ≠ b) :
    MeasurePreserving (fun θ : W → ℝ => (θ a, θ b))
      (UL.keyMeasure W) (UL.uniformUnitMeasure.prod UL.uniformUnitMeasure) := by
  haveI := isProb_uniformUnitMeasure
  have hm : Measurable (fun θ : W → ℝ => (θ a, θ b)) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  refine ⟨hm, ?_⟩
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply hm (hs.prod ht)]
  let F : W → Set ℝ := fun w => if w = a then s else if w = b then t else Set.univ
  have hpre : (fun θ : W → ℝ => (θ a, θ b)) ⁻¹' (s ×ˢ t) = Set.univ.pi F := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, F]
    constructor
    · rintro ⟨ha, hb⟩ w
      split_ifs with hwa hwb
      · rwa [hwa]
      · rwa [hwb]
      · trivial
    · intro h
      have ha := h a
      have hb := h b
      simp only [↓reduceIte] at ha
      simp only [hab.symm, ↓reduceIte] at hb
      exact ⟨ha, hb⟩
  rw [hpre, UL.keyMeasure, Measure.pi_pi]
  rw [← Finset.prod_subset (Finset.subset_univ ({a, b} : Finset W))]
  · rw [Finset.prod_pair hab]
    simp [F, hab.symm]
  · intro w _ hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    simp [F, hw.1, hw.2]

private def prodThreeMeasEquiv : ℝ × (ℝ × ℝ) ≃ᵐ (Fin 3 → ℝ) where
  toFun q := ![q.1, q.2.1, q.2.2]
  invFun f := (f 0, f 1, f 2)
  left_inv q := by rcases q with ⟨x, y, z⟩; rfl
  right_inv f := by
    ext k
    fin_cases k <;> rfl
  measurable_toFun := by
    refine measurable_pi_lambda _ fun k => ?_
    fin_cases k
    · exact measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd
  measurable_invFun :=
    (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))

private lemma measurePreserving_eval_three {W : Type u} [Fintype W] [DecidableEq W]
    {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    MeasurePreserving (fun θ : W → ℝ => (θ a, θ b, θ c))
      (UL.keyMeasure W)
      (UL.uniformUnitMeasure.prod (UL.uniformUnitMeasure.prod UL.uniformUnitMeasure)) := by
  haveI := isProb_uniformUnitMeasure
  have hm3 : Measurable (fun θ : W → ℝ => (![θ a, θ b, θ c] : Fin 3 → ℝ)) := by
    refine measurable_pi_lambda _ fun k => ?_
    fin_cases k
    · exact measurable_pi_apply a
    · exact measurable_pi_apply b
    · exact measurable_pi_apply c
  have hmp_fin : MeasurePreserving (fun θ : W → ℝ => (![θ a, θ b, θ c] : Fin 3 → ℝ))
      (UL.keyMeasure W) (Measure.pi fun _ : Fin 3 => UL.uniformUnitMeasure) := by
    refine ⟨hm3, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply hm3 (MeasurableSet.univ_pi hs)]
    let F : W → Set ℝ := fun w =>
      if w = a then s 0 else if w = b then s 1 else if w = c then s 2 else Set.univ
    have hpre : (fun θ : W → ℝ => (![θ a, θ b, θ c] : Fin 3 → ℝ)) ⁻¹' Set.univ.pi s =
        Set.univ.pi F := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_univ_pi, F]
      constructor
      · intro h w
        split_ifs with hwa hwb hwc
        · simpa [hwa] using h 0
        · simpa [hwb] using h 1
        · simpa [hwc] using h 2
        · trivial
      · intro h k
        fin_cases k
        · simpa using h a
        · simpa [hab.symm] using h b
        · simpa [hac.symm, hbc.symm] using h c
    rw [hpre, UL.keyMeasure, Measure.pi_pi]
    rw [← Finset.prod_subset (Finset.subset_univ ({a, b, c} : Finset W))]
    · rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc, Fin.prod_univ_three]
      simp [F, hab.symm, hac.symm, hbc.symm, mul_assoc]
    · intro w _ hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [F, hw.1, hw.2.1, hw.2.2]
  have hmp_eq : MeasurePreserving prodThreeMeasEquiv
      (UL.uniformUnitMeasure.prod (UL.uniformUnitMeasure.prod UL.uniformUnitMeasure))
      (Measure.pi fun _ : Fin 3 => UL.uniformUnitMeasure) := by
    refine ⟨prodThreeMeasEquiv.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply prodThreeMeasEquiv.measurable (MeasurableSet.univ_pi hs)]
    have hpre : prodThreeMeasEquiv ⁻¹' Set.univ.pi s = s 0 ×ˢ (s 1 ×ˢ s 2) := by
      ext ⟨x, y, z⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, prodThreeMeasEquiv,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      constructor
      · intro h; exact ⟨h 0, h 1, h 2⟩
      · rintro ⟨h0, h1, h2⟩ k; fin_cases k <;> assumption
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_three, mul_assoc]
  exact (hmp_eq.symm prodThreeMeasEquiv).comp hmp_fin

private lemma uniform_prod_diag :
    (UL.uniformUnitMeasure.prod UL.uniformUnitMeasure) {q : ℝ × ℝ | q.1 = q.2} = 0 := by
  haveI := isProb_uniformUnitMeasure
  haveI := noAtoms_uniformUnitMeasure
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  simp

private lemma keyMeasureWithPhantom_tie_zero {V : Type u} [Fintype V] [DecidableEq V]
    {a b : UL.WithPhantom V} (hab : a ≠ b) :
    UL.keyMeasureWithPhantom V
      {p | UL.extendKeysWithPhantom p.1 p.2 a = UL.extendKeysWithPhantom p.1 p.2 b} = 0 := by
  have hmp := (measurePreserving_eval_two hab).comp (measurePreserving_extendKeysWithPhantom V)
  have hmeas : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have := hmp.measure_preimage hmeas.nullMeasurableSet
  simpa [Function.comp_def, Set.preimage, uniform_prod_diag] using this

private def sideSet (e : Fin 2) (x : ℝ) : Set ℝ :=
  if e = 0 then Set.Ici x else Set.Iio x

private def sideProb (e : Fin 2) (x : ℝ) : ℝ :=
  if e = 0 then 1 - x else x

private lemma sideProb_nonneg (e : Fin 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ sideProb e x := by
  fin_cases e <;> simp only [sideProb, Fin.zero_eta, Fin.mk_one, fin2_one_ne_zero, ↓reduceIte] <;>
    linarith [hx.1, hx.2]

private lemma uniformUnitMeasure_sideSet (e : Fin 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    UL.uniformUnitMeasure (sideSet e x) = ENNReal.ofReal (sideProb e x) := by
  fin_cases e
  · simpa [sideSet, sideProb] using uniformUnitMeasure_Ici hx.1
  · simpa [sideSet, sideProb] using uniformUnitMeasure_Iio hx.2

private lemma measurableSet_mem_sideSet {Ω : Type u} [MeasurableSpace Ω]
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) (e : Fin 2) :
    MeasurableSet {ω : Ω | f ω ∈ sideSet e (g ω)} := by
  fin_cases e
  · simpa [sideSet] using measurableSet_le hg hf
  · simpa [sideSet] using measurableSet_lt hf hg

private lemma rivalIndicator_eq_iff_sideSet {V : Type u} [Fintype V]
    (p : (V → ℝ) × ℝ) (B : UL.WithPhantom V) (i : V) (e : Fin 2)
    (hne : UL.extendKeysWithPhantom p.1 p.2 B ≠ UL.extendKeysWithPhantom p.1 p.2 (.base i)) :
    UL.rivalIndicatorWithPhantom (UL.permanentOrderOfKeys p.1) p.1 p.2 B i = e ↔
      UL.extendKeysWithPhantom p.1 p.2 B ∈ sideSet e (p.1 i) := by
  have hprec : UL.rivalPrecedes (UL.permanentOrderOfKeys p.1) p.1 p.2 B i ↔
      UL.extendKeysWithPhantom p.1 p.2 B < p.1 i := by
    cases B with
    | base j =>
      simp only [UL.extendKeysWithPhantom] at hne ⊢
      simp only [UL.rivalPrecedes, UL.PermanentOrder.precedes, permanentOrderOfKeys_rank_lt_iff,
        hne, false_and, or_false]
    | phantom =>
      rfl
  simp only [UL.rivalIndicatorWithPhantom, hprec]
  fin_cases e
  · simp only [Fin.zero_eta, sideSet, ↓reduceIte, Set.mem_Ici]
    by_cases hlt : UL.extendKeysWithPhantom p.1 p.2 B < p.1 i
    · simp [hlt, not_le.mpr hlt]
    · simp [hlt, not_lt.mp hlt]
  · simp only [Fin.mk_one, sideSet, fin2_one_ne_zero, ↓reduceIte, Set.mem_Iio]
    by_cases hlt : UL.extendKeysWithPhantom p.1 p.2 B < p.1 i <;> simp [hlt]

private lemma intervalIntegral_quad (a b c₀ c₁ c₂ : ℝ) :
    ∫ x in a..b, (c₀ + c₁ * x + c₂ * x ^ 2) =
      (c₀ * b + c₁ * b ^ 2 / 2 + c₂ * b ^ 3 / 3) -
      (c₀ * a + c₁ * a ^ 2 / 2 + c₂ * a ^ 3 / 3) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => c₀ * x + c₁ * x ^ 2 / 2 + c₂ * x ^ 3 / 3)
        (c₀ + c₁ * x + c₂ * x ^ 2) x := by
    intro x _
    have h0 : HasDerivAt (fun x : ℝ => c₀ * x) (c₀ * 1) x :=
      (hasDerivAt_id x).const_mul c₀
    have h1 : HasDerivAt (fun x : ℝ => c₁ * x ^ 2 / 2) (c₁ * ((2 : ℕ) * x ^ (2 - 1)) / 2) x :=
      ((hasDerivAt_pow 2 x).const_mul c₁).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => c₂ * x ^ 3 / 3) (c₂ * ((3 : ℕ) * x ^ (3 - 1)) / 3) x :=
      ((hasDerivAt_pow 3 x).const_mul c₂).div_const 3
    convert (h0.add h1).add h2 using 1
    push_cast
    ring
  have hcont : Continuous (fun x : ℝ => c₀ + c₁ * x + c₂ * x ^ 2) := by fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)

private lemma setLIntegral_keyBin_ofReal (τ : Fin 4) {f : ℝ → ℝ}
    (hf : Continuous f) (hf0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) :
    ∫⁻ x in UL.keyBin τ, ENNReal.ofReal (f x) ∂volume =
      ENNReal.ofReal (∫ x in UL.keyCutPoint τ.castSucc..UL.keyCutPoint τ.succ, f x) := by
  have hint : IntegrableOn f (UL.keyBin τ) volume :=
    (hf.integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set (keyBin_subset_Icc τ)
  have hae : 0 ≤ᵐ[volume.restrict (UL.keyBin τ)] f :=
    (ae_restrict_mem (measurableSet_keyBin τ)).mono fun x hx => hf0 x (keyBin_subset_Icc τ hx)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hae]
  congr 1
  fin_cases τ
  · change ∫ x in Set.Ico (0 : ℝ) (9 / 100), f x = ∫ x in (0 : ℝ)..(9 / 100), f x
    rw [← integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num)]
  · change ∫ x in Set.Ico (9 / 100 : ℝ) (24 / 100), f x = ∫ x in (9 / 100 : ℝ)..(24 / 100), f x
    rw [← integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num)]
  · change ∫ x in Set.Ico (24 / 100 : ℝ) (1 / 2), f x = ∫ x in (24 / 100 : ℝ)..(1 / 2), f x
    rw [← integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num)]
  · change ∫ x in Set.Icc (1 / 2 : ℝ) 1, f x = ∫ x in (1 / 2 : ℝ)..1, f x
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]

private lemma uniform_prod_arc0 (τ : Fin 4) (e : Fin 2) :
    (UL.uniformUnitMeasure.prod UL.uniformUnitMeasure)
      {q : ℝ × ℝ | UL.keyClassOfKey q.1 = τ ∧ q.2 ∈ sideSet e q.1} =
      ENNReal.ofReal ((arcW0 τ e : ℝ) / 20000) := by
  haveI := isProb_uniformUnitMeasure
  have hS : MeasurableSet {q : ℝ × ℝ | UL.keyClassOfKey q.1 = τ ∧ q.2 ∈ sideSet e q.1} :=
    ((measurable_keyClassOfKey.comp measurable_fst) (measurableSet_singleton τ)).inter
      (measurableSet_mem_sideSet measurable_snd measurable_fst e)
  rw [Measure.prod_apply hS]
  conv_lhs => rw [show (∫⁻ x, UL.uniformUnitMeasure
      (Prod.mk x ⁻¹' {q : ℝ × ℝ | UL.keyClassOfKey q.1 = τ ∧ q.2 ∈ sideSet e q.1})
      ∂UL.uniformUnitMeasure) =
      ∫⁻ x in Set.Icc (0 : ℝ) 1, UL.uniformUnitMeasure
      (Prod.mk x ⁻¹' {q : ℝ × ℝ | UL.keyClassOfKey q.1 = τ ∧ q.2 ∈ sideSet e q.1}) ∂volume by
    rw [uniformUnitMeasure_eq]]
  have hcongr : ∫⁻ x in Set.Icc (0 : ℝ) 1, UL.uniformUnitMeasure
      (Prod.mk x ⁻¹' {q : ℝ × ℝ | UL.keyClassOfKey q.1 = τ ∧ q.2 ∈ sideSet e q.1}) ∂volume =
      ∫⁻ x in Set.Icc (0 : ℝ) 1,
        (UL.keyBin τ).indicator (fun x => ENNReal.ofReal (sideProb e x)) x ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    by_cases hτ : x ∈ UL.keyBin τ
    · have hk : UL.keyClassOfKey x = τ := (keyClassOfKey_eq_iff hx τ).mpr hτ
      have hpre : Prod.mk x ⁻¹' {q : ℝ × ℝ | UL.keyClassOfKey q.1 = τ ∧ q.2 ∈ sideSet e q.1} =
          sideSet e x := by
        ext y; simp [hk]
      rw [hpre, Set.indicator_of_mem hτ, uniformUnitMeasure_sideSet e hx]
    · have hk : UL.keyClassOfKey x ≠ τ := fun h => hτ ((keyClassOfKey_eq_iff hx τ).mp h)
      have hpre : Prod.mk x ⁻¹' {q : ℝ × ℝ | UL.keyClassOfKey q.1 = τ ∧ q.2 ∈ sideSet e q.1} =
          ∅ := by
        ext y; simp [hk]
      rw [hpre, Set.indicator_of_notMem hτ, measure_empty]
  rw [hcongr, lintegral_indicator (measurableSet_keyBin τ),
    Measure.restrict_restrict (measurableSet_keyBin τ),
    Set.inter_eq_left.mpr (keyBin_subset_Icc τ)]
  have hcont : Continuous (sideProb e) := by
    fin_cases e <;> unfold sideProb <;> simp <;> fun_prop
  rw [setLIntegral_keyBin_ofReal τ hcont (fun x hx => sideProb_nonneg e hx)]
  congr 1
  have hval : ∀ a b : ℝ, ∫ x in a..b, sideProb e x =
      if e = 0 then (b - b ^ 2 / 2) - (a - a ^ 2 / 2) else b ^ 2 / 2 - a ^ 2 / 2 := by
    intro a b
    fin_cases e
    · have h := intervalIntegral_quad a b 1 (-1) 0
      simp only [Fin.zero_eta, ↓reduceIte]
      convert h using 1
      · congr 1; ext x; simp [sideProb]; ring
      · ring
    · have h := intervalIntegral_quad a b 0 1 0
      simp only [Fin.mk_one, fin2_one_ne_zero, ↓reduceIte]
      convert h using 1
      · congr 1; ext x; simp [sideProb]
      · ring
  rw [hval]
  fin_cases τ <;> fin_cases e <;>
    norm_num [UL.keyCutPoint, arcW0]

private lemma uniform_prod_arc1 (τ : Fin 4) (eB pos : Fin 2) :
    (UL.uniformUnitMeasure.prod (UL.uniformUnitMeasure.prod UL.uniformUnitMeasure))
      {q : ℝ × (ℝ × ℝ) |
        UL.keyClassOfKey q.1 = τ ∧ q.2.1 ∈ sideSet eB q.1 ∧ q.2.2 ∈ sideSet pos q.1} =
      ENNReal.ofReal ((arcW1 τ eB pos : ℝ) / 3000000) := by
  haveI := isProb_uniformUnitMeasure
  have hS : MeasurableSet {q : ℝ × (ℝ × ℝ) |
      UL.keyClassOfKey q.1 = τ ∧ q.2.1 ∈ sideSet eB q.1 ∧ q.2.2 ∈ sideSet pos q.1} :=
    ((measurable_keyClassOfKey.comp measurable_fst) (measurableSet_singleton τ)).inter
      ((measurableSet_mem_sideSet (measurable_fst.comp measurable_snd) measurable_fst eB).inter
        (measurableSet_mem_sideSet (measurable_snd.comp measurable_snd) measurable_fst pos))
  rw [Measure.prod_apply hS]
  conv_lhs => rw [show (∫⁻ x, (UL.uniformUnitMeasure.prod UL.uniformUnitMeasure)
      (Prod.mk x ⁻¹' {q : ℝ × (ℝ × ℝ) |
        UL.keyClassOfKey q.1 = τ ∧ q.2.1 ∈ sideSet eB q.1 ∧ q.2.2 ∈ sideSet pos q.1})
      ∂UL.uniformUnitMeasure) =
      ∫⁻ x in Set.Icc (0 : ℝ) 1, (UL.uniformUnitMeasure.prod UL.uniformUnitMeasure)
      (Prod.mk x ⁻¹' {q : ℝ × (ℝ × ℝ) |
        UL.keyClassOfKey q.1 = τ ∧ q.2.1 ∈ sideSet eB q.1 ∧ q.2.2 ∈ sideSet pos q.1}) ∂volume by
    rw [uniformUnitMeasure_eq]]
  have hcongr : ∫⁻ x in Set.Icc (0 : ℝ) 1, (UL.uniformUnitMeasure.prod UL.uniformUnitMeasure)
      (Prod.mk x ⁻¹' {q : ℝ × (ℝ × ℝ) |
        UL.keyClassOfKey q.1 = τ ∧ q.2.1 ∈ sideSet eB q.1 ∧ q.2.2 ∈ sideSet pos q.1}) ∂volume =
      ∫⁻ x in Set.Icc (0 : ℝ) 1,
        (UL.keyBin τ).indicator
          (fun x => ENNReal.ofReal (sideProb eB x * sideProb pos x)) x ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    by_cases hτ : x ∈ UL.keyBin τ
    · have hk : UL.keyClassOfKey x = τ := (keyClassOfKey_eq_iff hx τ).mpr hτ
      have hpre : Prod.mk x ⁻¹' {q : ℝ × (ℝ × ℝ) |
          UL.keyClassOfKey q.1 = τ ∧ q.2.1 ∈ sideSet eB q.1 ∧ q.2.2 ∈ sideSet pos q.1} =
          sideSet eB x ×ˢ sideSet pos x := by
        ext ⟨y, z⟩; simp [hk]
      rw [hpre, Set.indicator_of_mem hτ, Measure.prod_prod,
        uniformUnitMeasure_sideSet eB hx, uniformUnitMeasure_sideSet pos hx,
        ← ENNReal.ofReal_mul (sideProb_nonneg eB hx)]
    · have hk : UL.keyClassOfKey x ≠ τ := fun h => hτ ((keyClassOfKey_eq_iff hx τ).mp h)
      have hpre : Prod.mk x ⁻¹' {q : ℝ × (ℝ × ℝ) |
          UL.keyClassOfKey q.1 = τ ∧ q.2.1 ∈ sideSet eB q.1 ∧ q.2.2 ∈ sideSet pos q.1} = ∅ := by
        ext ⟨y, z⟩; simp [hk]
      rw [hpre, Set.indicator_of_notMem hτ, measure_empty]
  rw [hcongr, lintegral_indicator (measurableSet_keyBin τ),
    Measure.restrict_restrict (measurableSet_keyBin τ),
    Set.inter_eq_left.mpr (keyBin_subset_Icc τ)]
  have hcont : Continuous (fun x => sideProb eB x * sideProb pos x) := by
    fin_cases eB <;> fin_cases pos <;> unfold sideProb <;> simp <;> fun_prop
  rw [setLIntegral_keyBin_ofReal τ hcont
    (fun x hx => mul_nonneg (sideProb_nonneg eB hx) (sideProb_nonneg pos hx))]
  congr 1
  have hval : ∀ a b : ℝ, ∫ x in a..b, sideProb eB x * sideProb pos x =
      if eB = 0 then
        if pos = 0 then (b - b ^ 2 + b ^ 3 / 3) - (a - a ^ 2 + a ^ 3 / 3)
        else (b ^ 2 / 2 - b ^ 3 / 3) - (a ^ 2 / 2 - a ^ 3 / 3)
      else
        if pos = 0 then (b ^ 2 / 2 - b ^ 3 / 3) - (a ^ 2 / 2 - a ^ 3 / 3)
        else b ^ 3 / 3 - a ^ 3 / 3 := by
    intro a b
    fin_cases eB <;> fin_cases pos
    · have h := intervalIntegral_quad a b 1 (-2) 1
      simp only [Fin.zero_eta, ↓reduceIte]
      convert h using 1
      · congr 1; ext x; simp [sideProb]; ring
      · ring
    · have h := intervalIntegral_quad a b 0 1 (-1)
      simp only [Fin.zero_eta, Fin.mk_one, fin2_one_ne_zero, ↓reduceIte]
      convert h using 1
      · congr 1; ext x; simp [sideProb]; ring
      · ring
    · have h := intervalIntegral_quad a b 0 1 (-1)
      simp only [Fin.zero_eta, Fin.mk_one, fin2_one_ne_zero, ↓reduceIte]
      convert h using 1
      · congr 1; ext x; simp [sideProb]; ring
      · ring
    · have h := intervalIntegral_quad a b 0 0 1
      simp only [Fin.mk_one, fin2_one_ne_zero, ↓reduceIte]
      convert h using 1
      · congr 1; ext x; simp [sideProb]; ring
      · ring
  rw [hval]
  fin_cases τ <;> fin_cases eB <;> fin_cases pos <;>
    norm_num [UL.keyCutPoint, arcW1]

private noncomputable def arc0 {V : Type u} [Fintype V]
    (i : V) (B : UL.WithPhantom V) (p : (V → ℝ) × ℝ) : Fin 4 × Fin 2 :=
  (UL.keyClassOfKey (p.1 i),
    UL.rivalIndicatorWithPhantom (UL.permanentOrderOfKeys p.1) p.1 p.2 B i)

private noncomputable def arc1 {V : Type u} [Fintype V]
    (i : V) (B R : UL.WithPhantom V) (p : (V → ℝ) × ℝ) : Fin 4 × (Fin 2 × Fin 2) :=
  (UL.keyClassOfKey (p.1 i),
    UL.rivalIndicatorWithPhantom (UL.permanentOrderOfKeys p.1) p.1 p.2 B i,
    UL.rivalIndicatorWithPhantom (UL.permanentOrderOfKeys p.1) p.1 p.2 R i)

private lemma measurable_arc0 {V : Type u} [Fintype V] (i : V) (B : UL.WithPhantom V) :
    Measurable (arc0 i B) :=
  (measurable_keyClassOfKey.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
    (measurable_rivalIndicatorWithPhantom B i)

private lemma measurable_arc1 {V : Type u} [Fintype V] (i : V) (B R : UL.WithPhantom V) :
    Measurable (arc1 i B R) :=
  (measurable_keyClassOfKey.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
    ((measurable_rivalIndicatorWithPhantom B i).prodMk
      (measurable_rivalIndicatorWithPhantom R i))

private lemma measureReal_arc0 {V : Type u} [Fintype V] [DecidableEq V]
    {i : V} {B : UL.WithPhantom V} (hB : B ∈ UL.rivalsOf i) (c : Fin 4 × Fin 2) :
    (UL.keyMeasureWithPhantom V).real (arc0 i B ⁻¹' {c}) =
      (arcW0 c.1 c.2 : ℝ) / 20000 := by
  have hBi : B ≠ .base i := (Finset.mem_erase.mp hB).1
  let S : Set (ℝ × ℝ) := {q | UL.keyClassOfKey q.1 = c.1 ∧ q.2 ∈ sideSet c.2 q.1}
  let proj : (V → ℝ) × ℝ → ℝ × ℝ := fun p =>
    (UL.extendKeysWithPhantom p.1 p.2 (.base i), UL.extendKeysWithPhantom p.1 p.2 B)
  have htie : UL.keyMeasureWithPhantom V
      {p | UL.extendKeysWithPhantom p.1 p.2 B = UL.extendKeysWithPhantom p.1 p.2 (.base i)} = 0 :=
    keyMeasureWithPhantom_tie_zero hBi
  have hae : (arc0 i B ⁻¹' {c} : Set ((V → ℝ) × ℝ)) =ᵐ[UL.keyMeasureWithPhantom V]
      proj ⁻¹' S := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun p hp => ?_) htie
    by_contra hne
    apply hp
    change (p ∈ arc0 i B ⁻¹' {c}) = (p ∈ proj ⁻¹' S)
    apply propext
    have hne' : UL.extendKeysWithPhantom p.1 p.2 B ≠
        UL.extendKeysWithPhantom p.1 p.2 (.base i) := hne
    constructor
    · intro h
      have hc : arc0 i B p = c := Set.mem_singleton_iff.mp (Set.mem_preimage.mp h)
      exact ⟨congrArg Prod.fst hc,
        (rivalIndicator_eq_iff_sideSet p B i c.2 hne').mp (congrArg Prod.snd hc)⟩
    · intro h
      have hS' : UL.keyClassOfKey (p.1 i) = c.1 ∧
          UL.extendKeysWithPhantom p.1 p.2 B ∈ sideSet c.2 (p.1 i) := h
      exact Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr
        (Prod.ext hS'.1 ((rivalIndicator_eq_iff_sideSet p B i c.2 hne').mpr hS'.2)))
  have hmp : MeasurePreserving proj (UL.keyMeasureWithPhantom V)
      (UL.uniformUnitMeasure.prod UL.uniformUnitMeasure) :=
    (measurePreserving_eval_two hBi.symm).comp (measurePreserving_extendKeysWithPhantom V)
  have hS : MeasurableSet S :=
    ((measurable_keyClassOfKey.comp measurable_fst) (measurableSet_singleton c.1)).inter
      (measurableSet_mem_sideSet measurable_snd measurable_fst c.2)
  rw [Measure.real, measure_congr hae, hmp.measure_preimage hS.nullMeasurableSet,
    uniform_prod_arc0, ENNReal.toReal_ofReal (by positivity)]

private lemma measureReal_arc1 {V : Type u} [Fintype V] [DecidableEq V]
    {i : V} {B R : UL.WithPhantom V}
    (hB : B ∈ UL.rivalsOf i) (hR : R ∈ UL.rivalsOf i) (hBR : B ≠ R)
    (c : Fin 4 × (Fin 2 × Fin 2)) :
    (UL.keyMeasureWithPhantom V).real (arc1 i B R ⁻¹' {c}) =
      (arcW1 c.1 c.2.1 c.2.2 : ℝ) / 3000000 := by
  have hBi : B ≠ .base i := (Finset.mem_erase.mp hB).1
  have hRi : R ≠ .base i := (Finset.mem_erase.mp hR).1
  let S : Set (ℝ × (ℝ × ℝ)) :=
    {q | UL.keyClassOfKey q.1 = c.1 ∧ q.2.1 ∈ sideSet c.2.1 q.1 ∧ q.2.2 ∈ sideSet c.2.2 q.1}
  let proj : (V → ℝ) × ℝ → ℝ × (ℝ × ℝ) := fun p =>
    (UL.extendKeysWithPhantom p.1 p.2 (.base i),
      UL.extendKeysWithPhantom p.1 p.2 B,
      UL.extendKeysWithPhantom p.1 p.2 R)
  let N : Set ((V → ℝ) × ℝ) :=
    {p | UL.extendKeysWithPhantom p.1 p.2 B = UL.extendKeysWithPhantom p.1 p.2 (.base i)} ∪
    {p | UL.extendKeysWithPhantom p.1 p.2 R = UL.extendKeysWithPhantom p.1 p.2 (.base i)}
  have hN : UL.keyMeasureWithPhantom V N = 0 :=
    measure_union_null (keyMeasureWithPhantom_tie_zero hBi) (keyMeasureWithPhantom_tie_zero hRi)
  have hae : (arc1 i B R ⁻¹' {c} : Set ((V → ℝ) × ℝ)) =ᵐ[UL.keyMeasureWithPhantom V]
      proj ⁻¹' S := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun p hp => ?_) hN
    by_contra hne
    simp only [N, Set.mem_union, Set.mem_setOf_eq, not_or] at hne
    apply hp
    change (p ∈ arc1 i B R ⁻¹' {c}) = (p ∈ proj ⁻¹' S)
    apply propext
    constructor
    · intro h
      have hc : arc1 i B R p = c := Set.mem_singleton_iff.mp (Set.mem_preimage.mp h)
      exact ⟨congrArg Prod.fst hc,
        (rivalIndicator_eq_iff_sideSet p B i c.2.1 hne.1).mp (congrArg (fun x => x.2.1) hc),
        (rivalIndicator_eq_iff_sideSet p R i c.2.2 hne.2).mp (congrArg (fun x => x.2.2) hc)⟩
    · intro h
      have hS' : UL.keyClassOfKey (p.1 i) = c.1 ∧
          UL.extendKeysWithPhantom p.1 p.2 B ∈ sideSet c.2.1 (p.1 i) ∧
          UL.extendKeysWithPhantom p.1 p.2 R ∈ sideSet c.2.2 (p.1 i) := h
      exact Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr
        (Prod.ext hS'.1 (Prod.ext
          ((rivalIndicator_eq_iff_sideSet p B i c.2.1 hne.1).mpr hS'.2.1)
          ((rivalIndicator_eq_iff_sideSet p R i c.2.2 hne.2).mpr hS'.2.2))))
  have hmp : MeasurePreserving proj (UL.keyMeasureWithPhantom V)
      (UL.uniformUnitMeasure.prod (UL.uniformUnitMeasure.prod UL.uniformUnitMeasure)) :=
    (measurePreserving_eval_three hBi.symm hRi.symm hBR).comp
      (measurePreserving_extendKeysWithPhantom V)
  have hS : MeasurableSet S :=
    ((measurable_keyClassOfKey.comp measurable_fst) (measurableSet_singleton c.1)).inter
      ((measurableSet_mem_sideSet (measurable_fst.comp measurable_snd) measurable_fst c.2.1).inter
        (measurableSet_mem_sideSet (measurable_snd.comp measurable_snd) measurable_fst c.2.2))
  rw [Measure.real, measure_congr hae, hmp.measure_preimage hS.nullMeasurableSet,
    uniform_prod_arc1, ENNReal.toReal_ofReal (by positivity)]

private lemma arcW0_pos (τ : Fin 4) (e : Fin 2) : (0 : ℝ) < (arcW0 τ e : ℝ) := by
  fin_cases τ <;> fin_cases e <;> norm_num [arcW0]

private lemma arcW1_pos (τ : Fin 4) (eB pos : Fin 2) : (0 : ℝ) < (arcW1 τ eB pos : ℝ) := by
  fin_cases τ <;> fin_cases eB <;> fin_cases pos <;> norm_num [arcW1]

private lemma sum_arcW0 :
    (∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ) / 20000) = 1 := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_two]
  norm_num [arcW0]

private lemma sum_arcW1 :
    (∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, (arcW1 τ eB pos : ℝ) / 3000000) = 1 := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_two]
  norm_num [arcW1]

/-! ### 5. Averaging mesh laws over finite measurable arcs -/

private noncomputable def avgMeshVec {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) (E : Set Ω) (w : Ω → Fin 21 → ℝ) (k : Fin 21) : ℝ :=
  (μ.real E)⁻¹ * ∫ x in E, w x k ∂μ

private lemma isMeshVec_avgMeshVec {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {E : Set Ω}
    (hEm : MeasurableSet E) (hEpos : 0 < μ.real E)
    {X hi : ℝ} {w : Ω → Fin 21 → ℝ}
    (hw_int : ∀ k : Fin 21, Integrable (fun x => w x k) μ)
    (hw_vec : ∀ x : Ω, IsMeshVec X hi (w x)) :
    IsMeshVec X hi (avgMeshVec μ E w) := by
  have hEne : μ.real E ≠ 0 := hEpos.ne'
  have hmean_eq : (∑ k : Fin 21, avgMeshVec μ E w k * UL.meshPoint k.val) =
      (μ.real E)⁻¹ * ∫ x in E, (∑ k : Fin 21, w x k * UL.meshPoint k.val) ∂μ := by
    simp only [avgMeshVec, mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [integral_finset_sum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_mul_const]
    · intro k _
      exact ((hw_int k).mul_const _).integrableOn
  have hsum_int : IntegrableOn (fun x => ∑ k : Fin 21, w x k * UL.meshPoint k.val) E μ :=
    (integrable_finset_sum _ fun k _ => (hw_int k).mul_const _).integrableOn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    exact mul_nonneg (inv_nonneg.mpr hEpos.le)
      (setIntegral_nonneg hEm fun x _ => (hw_vec x).1 k)
  · simp only [avgMeshVec, ← Finset.mul_sum]
    rw [← integral_finset_sum _ (fun k _ => (hw_int k).integrableOn)]
    have h1 : (fun x => ∑ k : Fin 21, w x k) = fun _ => (1 : ℝ) :=
      funext fun x => (hw_vec x).2.1
    rw [h1, setIntegral_const, smul_eq_mul, mul_one, inv_mul_cancel₀ hEne]
  · rw [hmean_eq]
    have hle : ∫ _x in E, X ∂μ ≤
        ∫ x in E, (∑ k : Fin 21, w x k * UL.meshPoint k.val) ∂μ :=
      setIntegral_mono_on (integrableOn_const (measure_ne_top μ E)) hsum_int hEm
        (fun x _ => (hw_vec x).2.2.1)
    rw [setIntegral_const, smul_eq_mul] at hle
    calc X = (μ.real E)⁻¹ * (μ.real E * X) := by rw [inv_mul_cancel_left₀ hEne]
      _ ≤ (μ.real E)⁻¹ * ∫ x in E, (∑ k : Fin 21, w x k * UL.meshPoint k.val) ∂μ :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hEpos.le)
  · rw [hmean_eq]
    have hle : ∫ x in E, (∑ k : Fin 21, w x k * UL.meshPoint k.val) ∂μ ≤
        ∫ _x in E, hi ∂μ :=
      setIntegral_mono_on hsum_int (integrableOn_const (measure_ne_top μ E)) hEm
        (fun x _ => (hw_vec x).2.2.2)
    rw [setIntegral_const, smul_eq_mul] at hle
    calc (μ.real E)⁻¹ * ∫ x in E, (∑ k : Fin 21, w x k * UL.meshPoint k.val) ∂μ
        ≤ (μ.real E)⁻¹ * (μ.real E * hi) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hEpos.le)
      _ = hi := inv_mul_cancel_left₀ hEne hi

private lemma integral_arc_sum {Ω : Type u} [MeasurableSpace Ω]
    {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {arc : Ω → C} (harc : Measurable arc)
    (hpos : ∀ c : C, 0 < μ.real (arc ⁻¹' {c}))
    {w : Ω → Fin 21 → ℝ} (hw_int : ∀ k : Fin 21, Integrable (fun x => w x k) μ)
    (g : C → Fin 21 → ℝ) :
    ∫ x, (∑ k : Fin 21, w x k * g (arc x) k) ∂μ =
      ∑ c : C, μ.real (arc ⁻¹' {c}) *
        ∑ k : Fin 21, avgMeshVec μ (arc ⁻¹' {c}) w k * g c k := by
  have hpt : (fun x => ∑ k : Fin 21, w x k * g (arc x) k) =
      fun x => ∑ c : C, (arc ⁻¹' {c}).indicator (fun y => ∑ k : Fin 21, w y k * g c k) x := by
    funext x
    rw [Finset.sum_eq_single (arc x)]
    · simp
    · intro c _ hc
      rw [Set.indicator_of_notMem]
      simp [Ne.symm hc]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  rw [hpt, integral_finset_sum]
  · refine Finset.sum_congr rfl fun c _ => ?_
    have hcm : MeasurableSet (arc ⁻¹' {c}) := harc (measurableSet_singleton c)
    rw [integral_indicator hcm,
      integral_finset_sum _ (fun k _ => ((hw_int k).mul_const _).integrableOn)]
    simp only [avgMeshVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_mul_const, ← mul_assoc, mul_inv_cancel_left₀ (hpos c).ne']
  · intro c _
    have hcm : MeasurableSet (arc ⁻¹' {c}) := harc (measurableSet_singleton c)
    exact (integrable_indicator_iff hcm).mpr
      (integrable_finset_sum _ fun k _ => (hw_int k).mul_const _).integrableOn

private noncomputable def lawWeights {V : Type u} [Fintype V]
    (ν : UL.PermanentOrder (UL.WithPhantom V) → Measure ℝ)
    (p : (V → ℝ) × ℝ) (k : Fin 21) : ℝ :=
  (ν (UL.extendedPermanentOrder p.1 p.2)).real {UL.meshPoint k.val}

private lemma integrable_lawWeights {V : Type u} [Fintype V]
    (ν : UL.PermanentOrder (UL.WithPhantom V) → Measure ℝ) (k : Fin 21) :
    Integrable (fun p => lawWeights ν p k) (UL.keyMeasureWithPhantom V) := by
  haveI := isProb_keyMeasureWithPhantom V
  exact integrable_comp_of_finite measurable_extendedPermanentOrder
    (fun πExt => (ν πExt).real {UL.meshPoint k.val})

private lemma integral_law_arc0 {V : Type u} [Fintype V] [DecidableEq V]
    {i : V} {B : UL.WithPhantom V} (hB : B ∈ UL.rivalsOf i)
    {q X : ℝ} {ν : UL.PermanentOrder (UL.WithPhantom V) → Measure ℝ}
    (hν : ∀ πExt, UL.IsMeshLawFor q X (ν πExt))
    (F : (V → ℝ) × ℝ → ℝ → ℝ) (g : Fin 4 → Fin 2 → Fin 21 → ℝ)
    (hFg : ∀ p (k : Fin 21), F p (UL.meshPoint k.val) = g (arc0 i B p).1 (arc0 i B p).2 k) :
    ∫ p, (∫ v, F p v ∂(ν (UL.extendedPermanentOrder p.1 p.2))) ∂(UL.keyMeasureWithPhantom V) =
      ∑ τ : Fin 4, ∑ e : Fin 2, ((arcW0 τ e : ℝ) / 20000) *
        ∑ k : Fin 21,
          avgMeshVec (UL.keyMeasureWithPhantom V) (arc0 i B ⁻¹' {(τ, e)})
            (lawWeights ν) k * g τ e k := by
  haveI := isProb_keyMeasureWithPhantom V
  have hinner : ∀ p : (V → ℝ) × ℝ,
      ∫ v, F p v ∂(ν (UL.extendedPermanentOrder p.1 p.2)) =
        ∑ k : Fin 21, lawWeights ν p k * g (arc0 i B p).1 (arc0 i B p).2 k := by
    intro p
    rw [integral_of_isMeshLaw (hν _).1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hFg p k]
    rfl
  simp_rw [hinner]
  have hpos : ∀ c : Fin 4 × Fin 2,
      0 < (UL.keyMeasureWithPhantom V).real (arc0 i B ⁻¹' {c}) := by
    intro c
    rw [measureReal_arc0 hB c]
    exact div_pos (arcW0_pos c.1 c.2) (by norm_num)
  rw [integral_arc_sum (UL.keyMeasureWithPhantom V) (measurable_arc0 i B) hpos
    (integrable_lawWeights ν) (fun c k => g c.1 c.2 k)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun e _ => ?_
  rw [measureReal_arc0 hB (τ, e)]

private lemma integral_law_arc1 {V : Type u} [Fintype V] [DecidableEq V]
    {i : V} {B R : UL.WithPhantom V}
    (hB : B ∈ UL.rivalsOf i) (hR : R ∈ UL.rivalsOf i) (hBR : B ≠ R)
    {q X : ℝ} {ν : UL.PermanentOrder (UL.WithPhantom V) → Measure ℝ}
    (hν : ∀ πExt, UL.IsMeshLawFor q X (ν πExt))
    (F : (V → ℝ) × ℝ → ℝ → ℝ) (g : Fin 4 → Fin 2 → Fin 2 → Fin 21 → ℝ)
    (hFg : ∀ p (k : Fin 21),
      F p (UL.meshPoint k.val) = g (arc1 i B R p).1 (arc1 i B R p).2.1 (arc1 i B R p).2.2 k) :
    ∫ p, (∫ v, F p v ∂(ν (UL.extendedPermanentOrder p.1 p.2))) ∂(UL.keyMeasureWithPhantom V) =
      ∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, ((arcW1 τ eB pos : ℝ) / 3000000) *
        ∑ k : Fin 21,
          avgMeshVec (UL.keyMeasureWithPhantom V) (arc1 i B R ⁻¹' {(τ, eB, pos)})
            (lawWeights ν) k * g τ eB pos k := by
  haveI := isProb_keyMeasureWithPhantom V
  have hinner : ∀ p : (V → ℝ) × ℝ,
      ∫ v, F p v ∂(ν (UL.extendedPermanentOrder p.1 p.2)) =
        ∑ k : Fin 21,
          lawWeights ν p k * g (arc1 i B R p).1 (arc1 i B R p).2.1 (arc1 i B R p).2.2 k := by
    intro p
    rw [integral_of_isMeshLaw (hν _).1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hFg p k]
    rfl
  simp_rw [hinner]
  have hpos : ∀ c : Fin 4 × (Fin 2 × Fin 2),
      0 < (UL.keyMeasureWithPhantom V).real (arc1 i B R ⁻¹' {c}) := by
    intro c
    rw [measureReal_arc1 hB hR hBR c]
    exact div_pos (arcW1_pos c.1 c.2.1 c.2.2) (by norm_num)
  rw [integral_arc_sum (UL.keyMeasureWithPhantom V) (measurable_arc1 i B R) hpos
    (integrable_lawWeights ν) (fun c k => g c.1 c.2.1 c.2.2 k)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun eB _ => Finset.sum_congr rfl fun pos _ => ?_
  rw [measureReal_arc1 hB hR hBR (τ, eB, pos)]

private lemma isMeshVec_arc0 {V : Type u} [Fintype V] [DecidableEq V]
    {i : V} {B : UL.WithPhantom V} (hB : B ∈ UL.rivalsOf i)
    {q X : ℝ} {ν : UL.PermanentOrder (UL.WithPhantom V) → Measure ℝ}
    (hν : ∀ πExt, UL.IsMeshLawFor q X (ν πExt)) (τ : Fin 4) (e : Fin 2) :
    IsMeshVec X (UL.exposureUpper q)
      (avgMeshVec (UL.keyMeasureWithPhantom V) (arc0 i B ⁻¹' {(τ, e)}) (lawWeights ν)) := by
  haveI := isProb_keyMeasureWithPhantom V
  refine isMeshVec_avgMeshVec (measurable_arc0 i B (measurableSet_singleton _)) ?_
    (integrable_lawWeights ν) (fun p => isMeshVec_of_isMeshLawFor (hν _))
  rw [measureReal_arc0 hB (τ, e)]
  exact div_pos (arcW0_pos τ e) (by norm_num)

private lemma isMeshVec_arc1 {V : Type u} [Fintype V] [DecidableEq V]
    {i : V} {B R : UL.WithPhantom V}
    (hB : B ∈ UL.rivalsOf i) (hR : R ∈ UL.rivalsOf i) (hBR : B ≠ R)
    {q X : ℝ} {ν : UL.PermanentOrder (UL.WithPhantom V) → Measure ℝ}
    (hν : ∀ πExt, UL.IsMeshLawFor q X (ν πExt)) (τ : Fin 4) (eB pos : Fin 2) :
    IsMeshVec X (UL.exposureUpper q)
      (avgMeshVec (UL.keyMeasureWithPhantom V) (arc1 i B R ⁻¹' {(τ, eB, pos)})
        (lawWeights ν)) := by
  haveI := isProb_keyMeasureWithPhantom V
  refine isMeshVec_avgMeshVec (measurable_arc1 i B R (measurableSet_singleton _)) ?_
    (integrable_lawWeights ν) (fun p => isMeshVec_of_isMeshLawFor (hν _))
  rw [measureReal_arc1 hB hR hBR (τ, eB, pos)]
  exact div_pos (arcW1_pos τ eB pos) (by norm_num)

private lemma sum_arc0_const {p : Fin 4 → Fin 2 → Fin 21 → ℝ}
    (hp : ∀ τ e, ∑ k : Fin 21, p τ e k = 1) (r : ℝ) :
    (∑ τ : Fin 4, ∑ e : Fin 2, ((arcW0 τ e : ℝ) / 20000) * ∑ k : Fin 21, p τ e k * r) = r := by
  have h1 : ∀ τ e, (∑ k : Fin 21, p τ e k * r) = r := fun τ e => by
    rw [← Finset.sum_mul, hp τ e, one_mul]
  simp_rw [h1, ← Finset.sum_mul, sum_arcW0, one_mul]

private lemma sum_arc1_const {p : Fin 4 → Fin 2 → Fin 2 → Fin 21 → ℝ}
    (hp : ∀ τ eB pos, ∑ k : Fin 21, p τ eB pos k = 1) (r : ℝ) :
    (∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2,
      ((arcW1 τ eB pos : ℝ) / 3000000) * ∑ k : Fin 21, p τ eB pos k * r) = r := by
  have h1 : ∀ τ eB pos, (∑ k : Fin 21, p τ eB pos k * r) = r := fun τ eB pos => by
    rw [← Finset.sum_mul, hp τ eB pos, one_mul]
  simp_rw [h1, ← Finset.sum_mul, sum_arcW1, one_mul]

private lemma sum_arc0_div (f : Fin 4 → Fin 2 → ℝ) :
    (∑ τ : Fin 4, ∑ e : Fin 2, ((arcW0 τ e : ℝ) / 20000) * f τ e) =
      (∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ) * f τ e) / 20000 := by
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]

private lemma sum_arc1_div (f : Fin 4 → Fin 2 → Fin 2 → ℝ) :
    (∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, ((arcW1 τ eB pos : ℝ) / 3000000) * f τ eB pos) =
      (∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, (arcW1 τ eB pos : ℝ) * f τ eB pos) / 3000000 := by
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]

/-! ### 6. Assembling all test cases -/

private lemma phantom_mem_rivalsOf {V : Type u} [Fintype V] [DecidableEq V] (i : V) :
    (UL.WithPhantom.phantom : UL.WithPhantom V) ∈ UL.rivalsOf i :=
  Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩

private lemma base_mem_rivalsOf {V : Type u} [Fintype V] [DecidableEq V]
    {i r : V} (hri : r ≠ i) :
    UL.WithPhantom.base r ∈ UL.rivalsOf i :=
  Finset.mem_erase.mpr ⟨fun h => hri (UL.WithPhantom.base.inj h), Finset.mem_univ _⟩

private lemma unmarked_terminal_pass {γ : ℝ} {V : Type u} [Fintype V] [DecidableEq V]
    (hvalid : UL.paperCostTable.Valid)
    {i : V} {d : V → ℝ} {Z : UL.PermanentOrder V → ℝ → ℝ}
    {b : ℝ} (hb0 : 0 ≤ b) :
    UL.meshTestPassesWithGamma γ UL.paperCostTable i d Z b 0 0 := by
  intro q hq X _hX ν hν B _hB
  have hq' : q ∈ Set.Icc (0 : ℝ) UL.maxExposure := by
    rwa [maxExposure_eq, ← exposureCap_eq]
  have ha0 : 0 ≤ UL.paperCostTable.evalBaseline q := (hvalid.2.1 q hq').1
  have hph : (UL.WithPhantom.phantom : UL.WithPhantom V) ∈ UL.rivalsOf i :=
    phantom_mem_rivalsOf i
  let p : Fin 4 → Fin 2 → Fin 21 → ℝ := fun τ e =>
    avgMeshVec (UL.keyMeasureWithPhantom V)
      (arc0 i .phantom ⁻¹' {(τ, e)}) (lawWeights ν)
  have hp : ∀ τ e, IsMeshVec X (UL.exposureUpper q) (p τ e) :=
    isMeshVec_arc0 hph hν
  have hold : UL.lawRivalExpectedCost UL.paperCostTable q i ν .phantom =
      ∑ τ : Fin 4, ∑ e : Fin 2, ((arcW0 τ e : ℝ) / 20000) *
        ∑ k : Fin 21, p τ e k * UL.paperCostTable.eval τ e q (UL.meshPoint k.val) :=
    integral_law_arc0 hph hν _ _ (fun _ _ => rfl)
  have hold_ge : UL.paperCostTable.evalBaseline q * X ≤
      UL.lawRivalExpectedCost UL.paperCostTable q i ν .phantom := by
    rw [hold, ← sum_arc0_const (fun τ e => (hp τ e).2.1) (UL.paperCostTable.evalBaseline q * X)]
    refine Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun e _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_mul, (hp τ e).2.1, one_mul]
    calc UL.paperCostTable.evalBaseline q * X
        ≤ UL.paperCostTable.evalBaseline q * ∑ k : Fin 21, p τ e k * UL.meshPoint k.val :=
          mul_le_mul_of_nonneg_left (hp τ e).2.2.1 ha0
      _ = ∑ k : Fin 21, p τ e k * (UL.paperCostTable.evalBaseline q * UL.meshPoint k.val) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k : Fin 21, p τ e k * UL.paperCostTable.eval τ e q (UL.meshPoint k.val) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ ((hp τ e).1 k)
          exact ((hvalid.2.2 τ e q hq').1 _ (meshPoint_mem_Icc k)).2.1
  have hsup : UL.lawRivalExpectedCost UL.paperCostTable q i ν .phantom ≤
      (UL.rivalsOf i).sup' ⟨.phantom, hph⟩
        (fun A => UL.lawRivalExpectedCost UL.paperCostTable q i ν A) :=
    Finset.le_sup' (fun A => UL.lawRivalExpectedCost UL.paperCostTable q i ν A) hph
  simp only [UL.lawTestValueWithGamma, UL.testValueFromExpWithGamma, zero_mul, add_zero,
    zero_add, sub_zero]
  exact mul_nonneg hb0 (by linarith)

private lemma marked_terminal_pass {γ : ℝ} {V : Type u} [Fintype V] [DecidableEq V]
    (hterm : DiscTerminalG γ)
    {i : V} {d : V → ℝ} {Z : UL.PermanentOrder V → ℝ → ℝ}
    {t b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hbt : b * (33 / 50) ≤ t)
    {A : UL.WithPhantom V} (hA : A ∈ UL.rivalsOf i)
    (hZ : ∀ (x : (V → ℝ) × ℝ) (k : Fin 21),
      Z (UL.permanentOrderOfKeys x.1) (1 - UL.meshPoint k.val) =
        z0Val t (UL.rivalIndicatorWithPhantom (UL.permanentOrderOfKeys x.1) x.1 x.2 A i)
          (UL.meshPoint k.val)) :
    UL.meshTestPassesWithGamma γ UL.paperCostTable i d Z b 0 1 := by
  intro q hq X hX ν hν B _hB
  have hq' : q ∈ Set.Icc (0 : ℝ) (7 / 2) := by rwa [← exposureCap_eq]
  let p : Fin 4 → Fin 2 → Fin 21 → ℝ := fun τ e =>
    avgMeshVec (UL.keyMeasureWithPhantom V) (arc0 i A ⁻¹' {(τ, e)}) (lawWeights ν)
  have hp : ∀ τ e, IsMeshVec X (UL.exposureUpper q) (p τ e) := isMeshVec_arc0 hA hν
  have hgain : UL.lawExpectedGain Z ν =
      ∑ τ : Fin 4, ∑ e : Fin 2, ((arcW0 τ e : ℝ) / 20000) *
        ∑ k : Fin 21, p τ e k * z0Val t e (UL.meshPoint k.val) :=
    integral_law_arc0 hA hν _ _ hZ
  have hgain_ge : b * (∑ τ : Fin 4, ∑ e : Fin 2, ((arcW0 τ e : ℝ) / 20000) *
        ∑ k : Fin 21, p τ e k * z0Val (33 / 50) e (UL.meshPoint k.val)) ≤
      UL.lawExpectedGain Z ν := by
    rw [hgain, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [← mul_assoc, mul_comm b, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_assoc, mul_comm b, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_z0Val_M_le hb0 hb1 hbt (meshPoint_mem_Icc k).2 e) ((hp τ e).1 k)
  have hold : UL.lawRivalExpectedCost UL.paperCostTable q i ν A =
      ∑ τ : Fin 4, ∑ e : Fin 2, ((arcW0 τ e : ℝ) / 20000) *
        ∑ k : Fin 21, p τ e k * UL.paperCostTable.eval τ e q (UL.meshPoint k.val) :=
    integral_law_arc0 hA hν _ _ (fun _ _ => rfl)
  have hsup : UL.lawRivalExpectedCost UL.paperCostTable q i ν A ≤
      (UL.rivalsOf i).sup' ⟨.phantom, phantom_mem_rivalsOf i⟩
        (fun A' => UL.lawRivalExpectedCost UL.paperCostTable q i ν A') :=
    Finset.le_sup' (fun A' => UL.lawRivalExpectedCost UL.paperCostTable q i ν A') hA
  have hdisc : 0 ≤ ∑ τ : Fin 4, ∑ e : Fin 2, ((arcW0 τ e : ℝ) / 20000) *
      ∑ k : Fin 21, p τ e k * termScoreG γ τ e q X (UL.meshPoint k.val) := by
    rw [sum_arc0_div]
    exact div_nonneg (hterm q hq' X hX p hp) (by norm_num)
  have hcomb : (∑ τ : Fin 4, ∑ e : Fin 2, ((arcW0 τ e : ℝ) / 20000) *
        ∑ k : Fin 21, p τ e k * termScoreG γ τ e q X (UL.meshPoint k.val)) =
      (∑ τ : Fin 4, ∑ e : Fin 2, ((arcW0 τ e : ℝ) / 20000) *
        ∑ k : Fin 21, p τ e k * z0Val (33 / 50) e (UL.meshPoint k.val)) - γ +
      UL.lawRivalExpectedCost UL.paperCostTable q i ν A -
      UL.paperCostTable.evalBaseline q * X := by
    rw [hold]
    simp only [termScoreG, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [sum_arc0_const (fun τ e => (hp τ e).2.1) γ,
      sum_arc0_const (fun τ e => (hp τ e).2.1) (UL.paperCostTable.evalBaseline q * X)]
  simp only [UL.lawTestValueWithGamma, UL.testValueFromExpWithGamma,
    one_mul, add_zero, zero_mul, sub_zero]
  nlinarith

private lemma unmarked_cont_same {γ : ℝ} {V : Type u} [Fintype V] [DecidableEq V]
    (hunm0 : DiscUnmarked0)
    {i : V} {d : V → ℝ} {Z : UL.PermanentOrder V → ℝ → ℝ}
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hdi : d i = t)
    {q X : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) UL.exposureCap)
    (hX : X ∈ Set.Icc (UL.exposureLower q) (UL.exposureUpper q))
    {ν : UL.PermanentOrder (UL.WithPhantom V) → Measure ℝ}
    (hν : ∀ πExt, UL.IsMeshLawFor q X (ν πExt))
    {B : UL.WithPhantom V} (hB : B ∈ UL.rivalsOf i)
    (hP0 : ∀ (x : (V → ℝ) × ℝ) (G : ℝ → ℝ) (k : Fin 21),
      UL.posteriorOp (UL.alg1PredMass d (UL.permanentOrderOfKeys x.1) i) t
        (Z (UL.permanentOrderOfKeys x.1)) 0 G (UL.meshPoint k.val) =
        post0 t (UL.rivalIndicatorWithPhantom (UL.permanentOrderOfKeys x.1) x.1 x.2 B i)
          G (UL.meshPoint k.val)) :
    0 ≤ UL.lawTestValueWithGamma γ UL.paperCostTable i d Z q X ν
      (49 / 100 * t) (1 - 49 / 100 * t) 0 B := by
  have hq' : q ∈ Set.Icc (0 : ℝ) (7 / 2) := by rwa [← exposureCap_eq]
  have hqNew : UL.exposureUpdate q t 0 = q := by
    simp only [UL.exposureUpdate, zero_mul, add_zero]
    exact min_eq_right hq.2
  have hxNew : UL.indepCoverageUpdate X t 0 = X := by
    simp [UL.indepCoverageUpdate]
  let p : Fin 4 → Fin 2 → Fin 21 → ℝ := fun τ e =>
    avgMeshVec (UL.keyMeasureWithPhantom V) (arc0 i B ⁻¹' {(τ, e)}) (lawWeights ν)
  have hp : ∀ τ e, IsMeshVec X (UL.exposureUpper q) (p τ e) := isMeshVec_arc0 hB hν
  have hold : UL.lawRivalExpectedCost UL.paperCostTable q i ν B =
      ∑ τ : Fin 4, ∑ e : Fin 2, ((arcW0 τ e : ℝ) / 20000) *
        ∑ k : Fin 21, p τ e k * UL.paperCostTable.eval τ e q (UL.meshPoint k.val) :=
    integral_law_arc0 hB hν _ _ (fun _ _ => rfl)
  have hnew : UL.lawPosteriorExpectedCost UL.paperCostTable q i d Z ν 0 B =
      ∑ τ : Fin 4, ∑ e : Fin 2, ((arcW0 τ e : ℝ) / 20000) *
        ∑ k : Fin 21, p τ e k *
          post0 t e (UL.paperCostTable.eval τ e q) (UL.meshPoint k.val) := by
    simp only [UL.lawPosteriorExpectedCost, hdi, hqNew]
    exact integral_law_arc0 hB hν _ _ (fun x k => hP0 x _ k)
  have hsup : UL.lawRivalExpectedCost UL.paperCostTable q i ν B ≤
      (UL.rivalsOf i).sup' ⟨.phantom, phantom_mem_rivalsOf i⟩
        (fun A => UL.lawRivalExpectedCost UL.paperCostTable q i ν A) :=
    Finset.le_sup' (fun A => UL.lawRivalExpectedCost UL.paperCostTable q i ν A) hB
  have hdisc : 0 ≤ ∑ τ : Fin 4, ∑ e : Fin 2, ((arcW0 τ e : ℝ) / 20000) *
      ∑ k : Fin 21, p τ e k * unmScore τ e e t q X (UL.meshPoint k.val) := by
    rw [sum_arc0_div]
    exact div_nonneg (hunm0 t ht q hq' X hX p hp) (by norm_num)
  have hcomb : (∑ τ : Fin 4, ∑ e : Fin 2, ((arcW0 τ e : ℝ) / 20000) *
        ∑ k : Fin 21, p τ e k * unmScore τ e e t q X (UL.meshPoint k.val)) =
      (49 / 100 * t) * (UL.lawRivalExpectedCost UL.paperCostTable q i ν B -
        UL.paperCostTable.evalBaseline q * X) -
      (1 - 49 / 100 * t) * (UL.lawPosteriorExpectedCost UL.paperCostTable q i d Z ν 0 B -
        UL.lawRivalExpectedCost UL.paperCostTable q i ν B) := by
    rw [hold, hnew,
      ← sum_arc0_const (fun τ e => (hp τ e).2.1) (UL.paperCostTable.evalBaseline q * X)]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun k _ => ?_
    simp only [unmScore]
    ring
  simp only [UL.lawTestValueWithGamma, UL.testValueFromExpWithGamma, hdi, hqNew, hxNew,
    zero_mul, zero_add, add_sub_cancel, one_mul]
  linarith

private lemma unmarked_cont_diff {γ : ℝ} {V : Type u} [Fintype V] [DecidableEq V]
    (hunm1 : DiscUnmarked1)
    {i : V} {d : V → ℝ} {Z : UL.PermanentOrder V → ℝ → ℝ}
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hdi : d i = t)
    {q X : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) UL.exposureCap)
    (hX : X ∈ Set.Icc (UL.exposureLower q) (UL.exposureUpper q))
    {ν : UL.PermanentOrder (UL.WithPhantom V) → Measure ℝ}
    (hν : ∀ πExt, UL.IsMeshLawFor q X (ν πExt))
    {B R : UL.WithPhantom V} (hB : B ∈ UL.rivalsOf i) (hR : R ∈ UL.rivalsOf i) (hBR : B ≠ R)
    (hP0 : ∀ (x : (V → ℝ) × ℝ) (G : ℝ → ℝ) (k : Fin 21),
      UL.posteriorOp (UL.alg1PredMass d (UL.permanentOrderOfKeys x.1) i) t
        (Z (UL.permanentOrderOfKeys x.1)) 0 G (UL.meshPoint k.val) =
        post0 t (UL.rivalIndicatorWithPhantom (UL.permanentOrderOfKeys x.1) x.1 x.2 R i)
          G (UL.meshPoint k.val)) :
    0 ≤ UL.lawTestValueWithGamma γ UL.paperCostTable i d Z q X ν
      (49 / 100 * t) (1 - 49 / 100 * t) 0 B := by
  have hq' : q ∈ Set.Icc (0 : ℝ) (7 / 2) := by rwa [← exposureCap_eq]
  have hqNew : UL.exposureUpdate q t 0 = q := by
    simp only [UL.exposureUpdate, zero_mul, add_zero]
    exact min_eq_right hq.2
  have hxNew : UL.indepCoverageUpdate X t 0 = X := by
    simp [UL.indepCoverageUpdate]
  let p : Fin 4 → Fin 2 → Fin 2 → Fin 21 → ℝ := fun τ eB pos =>
    avgMeshVec (UL.keyMeasureWithPhantom V) (arc1 i B R ⁻¹' {(τ, eB, pos)}) (lawWeights ν)
  have hp : ∀ τ eB pos, IsMeshVec X (UL.exposureUpper q) (p τ eB pos) :=
    isMeshVec_arc1 hB hR hBR hν
  have hold : UL.lawRivalExpectedCost UL.paperCostTable q i ν B =
      ∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, ((arcW1 τ eB pos : ℝ) / 3000000) *
        ∑ k : Fin 21, p τ eB pos k * UL.paperCostTable.eval τ eB q (UL.meshPoint k.val) :=
    integral_law_arc1 hB hR hBR hν _ _ (fun _ _ => rfl)
  have hnew : UL.lawPosteriorExpectedCost UL.paperCostTable q i d Z ν 0 B =
      ∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, ((arcW1 τ eB pos : ℝ) / 3000000) *
        ∑ k : Fin 21, p τ eB pos k *
          post0 t pos (UL.paperCostTable.eval τ eB q) (UL.meshPoint k.val) := by
    simp only [UL.lawPosteriorExpectedCost, hdi, hqNew]
    exact integral_law_arc1 hB hR hBR hν _ _ (fun x k => hP0 x _ k)
  have hsup : UL.lawRivalExpectedCost UL.paperCostTable q i ν B ≤
      (UL.rivalsOf i).sup' ⟨.phantom, phantom_mem_rivalsOf i⟩
        (fun A => UL.lawRivalExpectedCost UL.paperCostTable q i ν A) :=
    Finset.le_sup' (fun A => UL.lawRivalExpectedCost UL.paperCostTable q i ν A) hB
  have hdisc : 0 ≤ ∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, ((arcW1 τ eB pos : ℝ) / 3000000) *
      ∑ k : Fin 21, p τ eB pos k * unmScore τ eB pos t q X (UL.meshPoint k.val) := by
    rw [sum_arc1_div]
    exact div_nonneg (hunm1 t ht q hq' X hX p hp) (by norm_num)
  have hcomb : (∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, ((arcW1 τ eB pos : ℝ) / 3000000) *
        ∑ k : Fin 21, p τ eB pos k * unmScore τ eB pos t q X (UL.meshPoint k.val)) =
      (49 / 100 * t) * (UL.lawRivalExpectedCost UL.paperCostTable q i ν B -
        UL.paperCostTable.evalBaseline q * X) -
      (1 - 49 / 100 * t) * (UL.lawPosteriorExpectedCost UL.paperCostTable q i d Z ν 0 B -
        UL.lawRivalExpectedCost UL.paperCostTable q i ν B) := by
    rw [hold, hnew,
      ← sum_arc1_const (fun τ eB pos => (hp τ eB pos).2.1)
        (UL.paperCostTable.evalBaseline q * X)]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun eB _ =>
      Finset.sum_congr rfl fun pos _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [unmScore]
    ring
  simp only [UL.lawTestValueWithGamma, UL.testValueFromExpWithGamma, hdi, hqNew, hxNew,
    zero_mul, zero_add, add_sub_cancel, one_mul]
  linarith

private lemma marked_cont_same {γ : ℝ} {V : Type u} [Fintype V] [DecidableEq V]
    (hmk0 : DiscMarked0G γ)
    {i : V} {d : V → ℝ} {Z : UL.PermanentOrder V → ℝ → ℝ}
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hdi : d i = t)
    {q X : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) UL.exposureCap)
    (hX : X ∈ Set.Icc (UL.exposureLower q) (UL.exposureUpper q))
    {ν : UL.PermanentOrder (UL.WithPhantom V) → Measure ℝ}
    (hν : ∀ πExt, UL.IsMeshLawFor q X (ν πExt))
    {B : UL.WithPhantom V} (hB : B ∈ UL.rivalsOf i)
    (hZ : ∀ (x : (V → ℝ) × ℝ) (k : Fin 21),
      Z (UL.permanentOrderOfKeys x.1) (1 - UL.meshPoint k.val) =
        z0Val t (UL.rivalIndicatorWithPhantom (UL.permanentOrderOfKeys x.1) x.1 x.2 B i)
          (UL.meshPoint k.val))
    (hP1 : ∀ (x : (V → ℝ) × ℝ) (G : ℝ → ℝ) (k : Fin 21),
      UL.posteriorOp (UL.alg1PredMass d (UL.permanentOrderOfKeys x.1) i) t
        (Z (UL.permanentOrderOfKeys x.1)) 1 G (UL.meshPoint k.val) =
        post1 t (UL.rivalIndicatorWithPhantom (UL.permanentOrderOfKeys x.1) x.1 x.2 B i)
          G (UL.meshPoint k.val)) :
    0 ≤ UL.lawTestValueWithGamma γ UL.paperCostTable i d Z q X ν
      (49 / 100 * t) (1 - 49 / 100 * t) 1 B := by
  have hq' : q ∈ Set.Icc (0 : ℝ) (7 / 2) := by rwa [← exposureCap_eq]
  have hqNew : UL.exposureUpdate q t 1 = min (7 / 2 : ℝ) (q + t) := by
    simp [UL.exposureUpdate, exposureCap_eq]
  have hxNew : UL.indepCoverageUpdate X t 1 = X + t * (1 - X) := by
    simp [UL.indepCoverageUpdate]
  let p : Fin 4 → Fin 2 → Fin 21 → ℝ := fun τ e =>
    avgMeshVec (UL.keyMeasureWithPhantom V) (arc0 i B ⁻¹' {(τ, e)}) (lawWeights ν)
  have hp : ∀ τ e, IsMeshVec X (UL.exposureUpper q) (p τ e) := isMeshVec_arc0 hB hν
  have hgain : UL.lawExpectedGain Z ν =
      ∑ τ : Fin 4, ∑ e : Fin 2, ((arcW0 τ e : ℝ) / 20000) *
        ∑ k : Fin 21, p τ e k * z0Val t e (UL.meshPoint k.val) :=
    integral_law_arc0 hB hν _ _ hZ
  have hold : UL.lawRivalExpectedCost UL.paperCostTable q i ν B =
      ∑ τ : Fin 4, ∑ e : Fin 2, ((arcW0 τ e : ℝ) / 20000) *
        ∑ k : Fin 21, p τ e k * UL.paperCostTable.eval τ e q (UL.meshPoint k.val) :=
    integral_law_arc0 hB hν _ _ (fun _ _ => rfl)
  have hnew : UL.lawPosteriorExpectedCost UL.paperCostTable q i d Z ν 1 B =
      ∑ τ : Fin 4, ∑ e : Fin 2, ((arcW0 τ e : ℝ) / 20000) *
        ∑ k : Fin 21, p τ e k *
          post1 t e (UL.paperCostTable.eval τ e (min (7 / 2 : ℝ) (q + t)))
            (UL.meshPoint k.val) := by
    simp only [UL.lawPosteriorExpectedCost, hdi, hqNew]
    exact integral_law_arc0 hB hν _ _ (fun x k => hP1 x _ k)
  have hsup : UL.lawRivalExpectedCost UL.paperCostTable q i ν B ≤
      (UL.rivalsOf i).sup' ⟨.phantom, phantom_mem_rivalsOf i⟩
        (fun A => UL.lawRivalExpectedCost UL.paperCostTable q i ν A) :=
    Finset.le_sup' (fun A => UL.lawRivalExpectedCost UL.paperCostTable q i ν A) hB
  have hdisc : 0 ≤ ∑ τ : Fin 4, ∑ e : Fin 2, ((arcW0 τ e : ℝ) / 20000) *
      ∑ k : Fin 21, p τ e k * mkScoreG γ τ e e t q X 0 (UL.meshPoint k.val) := by
    rw [sum_arc0_div]
    exact div_nonneg (hmk0 t ht q hq' X hX p hp) (by norm_num)
  have hcomb : (∑ τ : Fin 4, ∑ e : Fin 2, ((arcW0 τ e : ℝ) / 20000) *
        ∑ k : Fin 21, p τ e k * mkScoreG γ τ e e t q X 0 (UL.meshPoint k.val)) =
      (UL.lawExpectedGain Z ν - γ * (49 / 100 * t)) +
      (UL.lawRivalExpectedCost UL.paperCostTable q i ν B -
        UL.paperCostTable.evalBaseline q * X) -
      (1 - 49 / 100 * t) * (UL.lawPosteriorExpectedCost UL.paperCostTable q i d Z ν 1 B -
        UL.paperCostTable.evalBaseline (min (7 / 2 : ℝ) (q + t)) * (X + t * (1 - X))) := by
    rw [hgain, hold, hnew,
      ← sum_arc0_const (fun τ e => (hp τ e).2.1) (γ * (49 / 100 * t)),
      ← sum_arc0_const (fun τ e => (hp τ e).2.1) (UL.paperCostTable.evalBaseline q * X),
      ← sum_arc0_const (fun τ e => (hp τ e).2.1)
        (UL.paperCostTable.evalBaseline (min (7 / 2 : ℝ) (q + t)) * (X + t * (1 - X)))]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun k _ => ?_
    simp only [mkScoreG]
    ring
  simp only [UL.lawTestValueWithGamma, UL.testValueFromExpWithGamma,
    hdi, hqNew, hxNew, one_mul, add_sub_cancel]
  linarith

private lemma marked_cont_diff {γ : ℝ} {V : Type u} [Fintype V] [DecidableEq V]
    (hmk1 : DiscMarked1G γ)
    {i : V} {d : V → ℝ} {Z : UL.PermanentOrder V → ℝ → ℝ}
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hdi : d i = t)
    {q X : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) UL.exposureCap)
    (hX : X ∈ Set.Icc (UL.exposureLower q) (UL.exposureUpper q))
    {ν : UL.PermanentOrder (UL.WithPhantom V) → Measure ℝ}
    (hν : ∀ πExt, UL.IsMeshLawFor q X (ν πExt))
    {B R : UL.WithPhantom V} (hB : B ∈ UL.rivalsOf i) (hR : R ∈ UL.rivalsOf i) (hBR : B ≠ R)
    (hZ : ∀ (x : (V → ℝ) × ℝ) (k : Fin 21),
      Z (UL.permanentOrderOfKeys x.1) (1 - UL.meshPoint k.val) =
        z0Val t (UL.rivalIndicatorWithPhantom (UL.permanentOrderOfKeys x.1) x.1 x.2 R i)
          (UL.meshPoint k.val))
    (hP1 : ∀ (x : (V → ℝ) × ℝ) (G : ℝ → ℝ) (k : Fin 21),
      UL.posteriorOp (UL.alg1PredMass d (UL.permanentOrderOfKeys x.1) i) t
        (Z (UL.permanentOrderOfKeys x.1)) 1 G (UL.meshPoint k.val) =
        post1 t (UL.rivalIndicatorWithPhantom (UL.permanentOrderOfKeys x.1) x.1 x.2 R i)
          G (UL.meshPoint k.val)) :
    0 ≤ UL.lawTestValueWithGamma γ UL.paperCostTable i d Z q X ν
      (49 / 100 * t) (1 - 49 / 100 * t) 1 B := by
  have hq' : q ∈ Set.Icc (0 : ℝ) (7 / 2) := by rwa [← exposureCap_eq]
  rcases hmk1 t ht q hq' with ⟨α, ⟨hα0, hα1⟩, hα_ineq⟩
  have hqNew : UL.exposureUpdate q t 1 = min (7 / 2 : ℝ) (q + t) := by
    simp [UL.exposureUpdate, exposureCap_eq]
  have hxNew : UL.indepCoverageUpdate X t 1 = X + t * (1 - X) := by
    simp [UL.indepCoverageUpdate]
  let p : Fin 4 → Fin 2 → Fin 2 → Fin 21 → ℝ := fun τ eB pos =>
    avgMeshVec (UL.keyMeasureWithPhantom V) (arc1 i B R ⁻¹' {(τ, eB, pos)}) (lawWeights ν)
  have hp : ∀ τ eB pos, IsMeshVec X (UL.exposureUpper q) (p τ eB pos) :=
    isMeshVec_arc1 hB hR hBR hν
  have hgain : UL.lawExpectedGain Z ν =
      ∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, ((arcW1 τ eB pos : ℝ) / 3000000) *
        ∑ k : Fin 21, p τ eB pos k * z0Val t pos (UL.meshPoint k.val) :=
    integral_law_arc1 hB hR hBR hν _ _ hZ
  have holdB : UL.lawRivalExpectedCost UL.paperCostTable q i ν B =
      ∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, ((arcW1 τ eB pos : ℝ) / 3000000) *
        ∑ k : Fin 21, p τ eB pos k * UL.paperCostTable.eval τ eB q (UL.meshPoint k.val) :=
    integral_law_arc1 hB hR hBR hν _ _ (fun _ _ => rfl)
  have holdR : UL.lawRivalExpectedCost UL.paperCostTable q i ν R =
      ∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, ((arcW1 τ eB pos : ℝ) / 3000000) *
        ∑ k : Fin 21, p τ eB pos k * UL.paperCostTable.eval τ pos q (UL.meshPoint k.val) :=
    integral_law_arc1 hB hR hBR hν _ _ (fun _ _ => rfl)
  have hnew : UL.lawPosteriorExpectedCost UL.paperCostTable q i d Z ν 1 B =
      ∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, ((arcW1 τ eB pos : ℝ) / 3000000) *
        ∑ k : Fin 21, p τ eB pos k *
          post1 t pos (UL.paperCostTable.eval τ eB (min (7 / 2 : ℝ) (q + t)))
            (UL.meshPoint k.val) := by
    simp only [UL.lawPosteriorExpectedCost, hdi, hqNew]
    exact integral_law_arc1 hB hR hBR hν _ _ (fun x k => hP1 x _ k)
  have hsupB : UL.lawRivalExpectedCost UL.paperCostTable q i ν B ≤
      (UL.rivalsOf i).sup' ⟨.phantom, phantom_mem_rivalsOf i⟩
        (fun A => UL.lawRivalExpectedCost UL.paperCostTable q i ν A) :=
    Finset.le_sup' (fun A => UL.lawRivalExpectedCost UL.paperCostTable q i ν A) hB
  have hsupR : UL.lawRivalExpectedCost UL.paperCostTable q i ν R ≤
      (UL.rivalsOf i).sup' ⟨.phantom, phantom_mem_rivalsOf i⟩
        (fun A => UL.lawRivalExpectedCost UL.paperCostTable q i ν A) :=
    Finset.le_sup' (fun A => UL.lawRivalExpectedCost UL.paperCostTable q i ν A) hR
  have hsup_mix : (1 - α) * UL.lawRivalExpectedCost UL.paperCostTable q i ν B +
      α * UL.lawRivalExpectedCost UL.paperCostTable q i ν R ≤
      (UL.rivalsOf i).sup' ⟨.phantom, phantom_mem_rivalsOf i⟩
        (fun A => UL.lawRivalExpectedCost UL.paperCostTable q i ν A) := by
    nlinarith
  have hdisc : 0 ≤ ∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, ((arcW1 τ eB pos : ℝ) / 3000000) *
      ∑ k : Fin 21, p τ eB pos k * mkScoreG γ τ eB pos t q X α (UL.meshPoint k.val) := by
    rw [sum_arc1_div]
    exact div_nonneg (hα_ineq X hX p hp) (by norm_num)
  have hcomb : (∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, ((arcW1 τ eB pos : ℝ) / 3000000) *
        ∑ k : Fin 21, p τ eB pos k * mkScoreG γ τ eB pos t q X α (UL.meshPoint k.val)) =
      (UL.lawExpectedGain Z ν - γ * (49 / 100 * t)) +
      ((1 - α) * UL.lawRivalExpectedCost UL.paperCostTable q i ν B +
        α * UL.lawRivalExpectedCost UL.paperCostTable q i ν R -
        UL.paperCostTable.evalBaseline q * X) -
      (1 - 49 / 100 * t) * (UL.lawPosteriorExpectedCost UL.paperCostTable q i d Z ν 1 B -
        UL.paperCostTable.evalBaseline (min (7 / 2 : ℝ) (q + t)) * (X + t * (1 - X))) := by
    rw [hgain, holdB, holdR, hnew,
      ← sum_arc1_const (fun τ eB pos => (hp τ eB pos).2.1) (γ * (49 / 100 * t)),
      ← sum_arc1_const (fun τ eB pos => (hp τ eB pos).2.1)
        (UL.paperCostTable.evalBaseline q * X),
      ← sum_arc1_const (fun τ eB pos => (hp τ eB pos).2.1)
        (UL.paperCostTable.evalBaseline (min (7 / 2 : ℝ) (q + t)) * (X + t * (1 - X)))]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun eB _ =>
      Finset.sum_congr rfl fun pos _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [mkScoreG]
    ring
  simp only [UL.lawTestValueWithGamma, UL.testValueFromExpWithGamma,
    hdi, hqNew, hxNew, one_mul, add_sub_cancel]
  linarith

/-- (E1) at an arbitrary target `γ`. -/
def E1At (γ : ℝ) : Prop :=
  (∀ (t : ℝ), 0 < t → t ≤ 1 →
    let W : ℝ := 1 - t
    let b : ℝ := UL.sec7Delta * t
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℝ) (i : V),
      d ∈ stdSimplex ℝ V →
      d i = t →
      (open Classical in
        (UL.rivalList d i).filter (· ≠ 0) = (UL.singleRivalMultiset W).filter (· ≠ 0)) →
      ∀ s ∈ ({0, 1 - b} : Set ℝ), ∀ σ ∈ ({0, 1} : Set ℝ),
        UL.meshTestPassesWithGamma γ UL.paperCostTable i d
          (fun π => UL.basicControl t (UL.predecessorMass d π.precedes i))
          b s σ) ∧
  (∀ {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℝ) (i : V),
    d ∈ stdSimplex ℝ V →
    d i = UL.sec7M →
    (open Classical in
      (UL.rivalList d i).filter (· ≠ 0) =
        (UL.singleRivalMultiset (1 - UL.sec7M)).filter (· ≠ 0)) →
    UL.meshTestPassesWithGamma γ UL.paperCostTable i d
      (fun π => UL.basicControl UL.sec7M (UL.predecessorMass d π.precedes i))
      1 0 1)

theorem e1At_of_disc {γ : ℝ}
    (hvalid : UL.paperCostTable.Valid)
    (hterm : DiscTerminalG γ)
    (hunm0 : DiscUnmarked0)
    (hunm1 : DiscUnmarked1)
    (hmk0 : DiscMarked0G γ)
    (hmk1 : DiscMarked1G γ) :
    E1At.{u, v} γ := by
  constructor
  · intro t ht0 ht1
    dsimp only
    intro V _ _ d i hd hdi hlist s hs σ hσ
    rw [sec7Delta_eq] at hs ⊢
    let Z : UL.PermanentOrder V → ℝ → ℝ :=
      fun π => UL.basicControl t (UL.predecessorMass d π.precedes i)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs hσ
    rcases hs with rfl | rfl
    · rcases hσ with rfl | rfl
      · exact unmarked_terminal_pass hvalid (by linarith)
      · rcases lt_or_eq_of_le ht1 with ht_lt | rfl
        · rcases single_rival_of_lt_one hd hdi ht_lt hlist with ⟨r₁, hr₁i, hdr₁, hzero⟩
          refine marked_terminal_pass hterm (t := t) (by linarith) (by linarith) (by linarith)
            (base_mem_rivalsOf hr₁i) (fun x k => ?_)
          dsimp only
          rw [predecessorMass_eq_alg1PredMass,
            alg1PredMass_of_single_rival hdr₁ hzero _ x.1 x.2,
            basicControl_posMass_meshPoint ht0.le]
        · refine marked_terminal_pass hterm (t := 1) (by norm_num) (by norm_num) (by norm_num)
            (phantom_mem_rivalsOf i) (fun x k => ?_)
          dsimp only
          rw [predecessorMass_eq_alg1PredMass, alg1PredMass_of_eq_one hd hdi]
          have h0 : (0 : ℝ) = posMass 1 0 := by simp [posMass]
          rw [h0, basicControl_posMass_meshPoint (by norm_num),
            z0Val_one 0 (meshPoint_mem_Icc k).1,
            z0Val_one _ (meshPoint_mem_Icc k).1]
    · intro q hq X hX ν hν B hB
      rcases lt_or_eq_of_le ht1 with ht_lt | rfl
      · rcases single_rival_of_lt_one hd hdi ht_lt hlist with ⟨r₁, hr₁i, hdr₁, hzero⟩
        have hZ : ∀ (x : (V → ℝ) × ℝ) (k : Fin 21),
            Z (UL.permanentOrderOfKeys x.1) (1 - UL.meshPoint k.val) =
              z0Val t (UL.rivalIndicatorWithPhantom (UL.permanentOrderOfKeys x.1) x.1 x.2
                (.base r₁) i) (UL.meshPoint k.val) := by
          intro x k
          dsimp only [Z]
          rw [predecessorMass_eq_alg1PredMass,
            alg1PredMass_of_single_rival hdr₁ hzero _ x.1 x.2,
            basicControl_posMass_meshPoint ht0.le]
        have hP0 : ∀ (x : (V → ℝ) × ℝ) (G : ℝ → ℝ) (k : Fin 21),
            UL.posteriorOp (UL.alg1PredMass d (UL.permanentOrderOfKeys x.1) i) t
              (Z (UL.permanentOrderOfKeys x.1)) 0 G (UL.meshPoint k.val) =
              post0 t (UL.rivalIndicatorWithPhantom (UL.permanentOrderOfKeys x.1) x.1 x.2
                (.base r₁) i) G (UL.meshPoint k.val) := by
          intro x G k
          dsimp only [Z]
          rw [predecessorMass_eq_alg1PredMass,
            alg1PredMass_of_single_rival hdr₁ hzero _ x.1 x.2,
            posteriorOp_zero_posMass ht0.le]
        have hP1 : ∀ (x : (V → ℝ) × ℝ) (G : ℝ → ℝ) (k : Fin 21),
            UL.posteriorOp (UL.alg1PredMass d (UL.permanentOrderOfKeys x.1) i) t
              (Z (UL.permanentOrderOfKeys x.1)) 1 G (UL.meshPoint k.val) =
              post1 t (UL.rivalIndicatorWithPhantom (UL.permanentOrderOfKeys x.1) x.1 x.2
                (.base r₁) i) G (UL.meshPoint k.val) := by
          intro x G k
          dsimp only [Z]
          rw [predecessorMass_eq_alg1PredMass,
            alg1PredMass_of_single_rival hdr₁ hzero _ x.1 x.2,
            posteriorOp_one_posMass ht0.le]
        by_cases hBR : B = .base r₁
        · subst hBR
          rcases hσ with rfl | rfl
          · exact unmarked_cont_same hunm0 ⟨ht0, ht1⟩ hdi hq hX hν hB hP0
          · exact marked_cont_same hmk0 ⟨ht0, ht1⟩ hdi hq hX hν hB hZ hP1
        · rcases hσ with rfl | rfl
          · exact unmarked_cont_diff hunm1 ⟨ht0, ht1⟩ hdi hq hX hν hB
              (base_mem_rivalsOf hr₁i) hBR hP0
          · exact marked_cont_diff hmk1 ⟨ht0, ht1⟩ hdi hq hX hν hB
              (base_mem_rivalsOf hr₁i) hBR hZ hP1
      · have h0 : (0 : ℝ) = posMass 1 0 := by simp [posMass]
        have hZ : ∀ (x : (V → ℝ) × ℝ) (k : Fin 21),
            Z (UL.permanentOrderOfKeys x.1) (1 - UL.meshPoint k.val) =
              z0Val 1 (UL.rivalIndicatorWithPhantom (UL.permanentOrderOfKeys x.1) x.1 x.2 B i)
                (UL.meshPoint k.val) := by
          intro x k
          dsimp only [Z]
          rw [predecessorMass_eq_alg1PredMass, alg1PredMass_of_eq_one hd hdi, h0,
            basicControl_posMass_meshPoint (by norm_num),
            z0Val_one 0 (meshPoint_mem_Icc k).1,
            z0Val_one _ (meshPoint_mem_Icc k).1]
        have hP0 : ∀ (x : (V → ℝ) × ℝ) (G : ℝ → ℝ) (k : Fin 21),
            UL.posteriorOp (UL.alg1PredMass d (UL.permanentOrderOfKeys x.1) i) 1
              (Z (UL.permanentOrderOfKeys x.1)) 0 G (UL.meshPoint k.val) =
              post0 1 (UL.rivalIndicatorWithPhantom (UL.permanentOrderOfKeys x.1) x.1 x.2 B i)
                G (UL.meshPoint k.val) := by
          intro x G k
          dsimp only [Z]
          rw [predecessorMass_eq_alg1PredMass, alg1PredMass_of_eq_one hd hdi]
          have hp := posteriorOp_zero_posMass (t := 1) (by norm_num) 0 G k
          rw [← h0] at hp
          rw [hp, post0_one 0 G (meshPoint_mem_Icc k).1,
            post0_one _ G (meshPoint_mem_Icc k).1]
        have hP1 : ∀ (x : (V → ℝ) × ℝ) (G : ℝ → ℝ) (k : Fin 21),
            UL.posteriorOp (UL.alg1PredMass d (UL.permanentOrderOfKeys x.1) i) 1
              (Z (UL.permanentOrderOfKeys x.1)) 1 G (UL.meshPoint k.val) =
              post1 1 (UL.rivalIndicatorWithPhantom (UL.permanentOrderOfKeys x.1) x.1 x.2 B i)
                G (UL.meshPoint k.val) := by
          intro x G k
          dsimp only [Z]
          rw [predecessorMass_eq_alg1PredMass, alg1PredMass_of_eq_one hd hdi]
          have hp := posteriorOp_one_posMass (t := 1) (by norm_num) 0 G k
          rw [← h0] at hp
          rw [hp, post1_one 0 G, post1_one _ G]
        rcases hσ with rfl | rfl
        · exact unmarked_cont_same hunm0 ⟨ht0, le_rfl⟩ hdi hq hX hν hB hP0
        · exact marked_cont_same hmk0 ⟨ht0, le_rfl⟩ hdi hq hX hν hB hZ hP1
  · intro V _ _ d i hd hdi hlist
    rw [sec7M_eq] at hdi hlist ⊢
    rcases single_rival_of_lt_one hd hdi (by norm_num) hlist with ⟨r₁, hr₁i, hdr₁, hzero⟩
    refine marked_terminal_pass hterm (t := 33 / 50) (by norm_num) (by norm_num) (by norm_num)
      (base_mem_rivalsOf hr₁i) (fun x k => ?_)
    dsimp only
    rw [predecessorMass_eq_alg1PredMass,
      alg1PredMass_of_single_rival hdr₁ hzero _ x.1 x.2,
      basicControl_posMass_meshPoint (by norm_num)]

theorem s_clm_e1_of_disc
    (hvalid : UL.paperCostTable.Valid)
    (hterm : DiscTerminal)
    (hunm0 : DiscUnmarked0)
    (hunm1 : DiscUnmarked1)
    (hmk0 : DiscMarked0)
    (hmk1 : DiscMarked1) :
    UL.S_clm_e1.{u, v} := by
  have h := e1At_of_disc.{u, v} hvalid hterm hunm0 hunm1 hmk0 hmk1
  rw [← targetGamma_eq] at h
  exact h

end UL.Proof_clm_e1
