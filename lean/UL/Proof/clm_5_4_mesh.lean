import UL.Stmt.clm_5_4_mesh
import UL.Stmt.lem_4_2
import UL.Stmt.lem_5_1
set_option autoImplicit false

namespace UL

namespace Proof_clm_5_4_mesh

open MeasureTheory

/-! ### Mesh geometry and piecewise-linear interpolation -/

private lemma exposureCap_eq_maxExposure : exposureCap = maxExposure := by
  norm_num [exposureCap, maxExposure, maxExposureQ, exposureKnotsQ]

private lemma meshN_pos : (0 : ℝ) < (meshN : ℝ) := by norm_num [meshN]

private lemma meshPoint_sub_succ (k : ℕ) :
    meshPoint (k + 1) - meshPoint k = 1 / (meshN : ℝ) := by
  simp only [meshPoint, Nat.cast_add, Nat.cast_one]
  ring

private lemma meshPoint_lt_succ (k : ℕ) : meshPoint k < meshPoint (k + 1) := by
  have h := meshPoint_sub_succ k
  have hp : (0 : ℝ) < 1 / (meshN : ℝ) := by norm_num [meshN]
  linarith

private lemma meshPoint_zero : meshPoint 0 = 0 := by norm_num [meshPoint, meshN]
private lemma meshPoint_meshN : meshPoint meshN = 1 := by norm_num [meshPoint, meshN]

private lemma meshPoint_mem_Icc {k : ℕ} (hk : k ≤ meshN) :
    meshPoint k ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact div_nonneg (Nat.cast_nonneg k) (by norm_num [meshN])
  · rw [meshPoint, div_le_one meshN_pos]
    exact_mod_cast hk

private lemma exists_mesh_interval {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k : ℕ, k < meshN ∧ v ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)) := by
  by_cases h1 : v = 1
  · refine ⟨meshN - 1, by norm_num [meshN], ?_⟩
    subst h1
    norm_num [meshPoint, meshN]
  · have hvlt : v < 1 := lt_of_le_of_ne hv.2 h1
    let k : ℕ := Nat.floor ((meshN : ℝ) * v)
    have h0 : 0 ≤ (meshN : ℝ) * v := mul_nonneg (by norm_num [meshN]) hv.1
    have hlt : (meshN : ℝ) * v < (meshN : ℝ) := by
      have := meshN_pos; nlinarith
    have hk : k < meshN := Nat.floor_lt' (by norm_num [meshN]) |>.mpr hlt
    refine ⟨k, hk, ?_, ?_⟩
    · rw [meshPoint, div_le_iff₀ meshN_pos, mul_comm]
      exact Nat.floor_le h0
    · rw [meshPoint, le_div_iff₀ meshN_pos, mul_comm]
      push_cast
      exact le_of_lt (Nat.lt_floor_add_one _)

/-! ### 2. `meshLotteryWeight`, `meshInterp`, and `meshLotteryMeasure` -/

private lemma ae_eq_const_dirac (f : ℝ → ℝ) (a : ℝ) :
    (fun _ : ℝ => f a) =ᵐ[Measure.dirac a] f := by
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (t := ({a} : Set ℝ)ᶜ) ?_ ?_
  · intro x hx hxa
    exact hx (by rw [Set.mem_singleton_iff.mp hxa])
  · rw [Measure.dirac_apply' a (measurableSet_singleton a).compl, Set.indicator_apply]
    simp

private lemma integrable_dirac_real (f : ℝ → ℝ) (a : ℝ) : Integrable f (Measure.dirac a) :=
  (integrable_const (f a)).congr (ae_eq_const_dirac f a)

private lemma integral_dirac_real (f : ℝ → ℝ) (a : ℝ) :
    ∫ x, f x ∂(Measure.dirac a) = f a := by
  rw [← integral_congr_ae (ae_eq_const_dirac f a), integral_const, smul_eq_mul, Measure.real]
  simp

private lemma meshLotteryWeight_nonneg (j : ℕ) (v : ℝ) :
    0 ≤ Clm54Mesh.meshLotteryWeight j v :=
  le_max_left _ _

private lemma meshLotteryWeight_le_one (j : ℕ) (v : ℝ) :
    Clm54Mesh.meshLotteryWeight j v ≤ 1 := by
  unfold Clm54Mesh.meshLotteryWeight
  exact max_le zero_le_one (by linarith [abs_nonneg ((meshN : ℝ) * v - (j : ℝ))])

private lemma continuous_meshLotteryWeight (j : ℕ) :
    Continuous (Clm54Mesh.meshLotteryWeight j) := by
  unfold Clm54Mesh.meshLotteryWeight
  fun_prop

private lemma meshLotteryWeight_on_interval {k j : ℕ} {v : ℝ}
    (hv : v ∈ Set.Icc (meshPoint k) (meshPoint (k + 1))) :
    Clm54Mesh.meshLotteryWeight j v =
      if j = k then (meshPoint (k + 1) - v) / (meshPoint (k + 1) - meshPoint k)
      else if j = k + 1 then (v - meshPoint k) / (meshPoint (k + 1) - meshPoint k)
      else 0 := by
  have hN : (meshN : ℝ) = 20 := by norm_num [meshN]
  have hv0 : (k : ℝ) ≤ 20 * v := by
    have := hv.1; rw [meshPoint, hN] at this; linarith
  have hv1 : 20 * v ≤ (k : ℝ) + 1 := by
    have := hv.2; rw [meshPoint, hN, Nat.cast_add, Nat.cast_one] at this; linarith
  have hsub : meshPoint (k + 1) - meshPoint k = 1 / 20 := by
    rw [meshPoint_sub_succ, hN]
  unfold Clm54Mesh.meshLotteryWeight
  rw [hN]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, meshPoint, hN, Nat.cast_add, Nat.cast_one]
    rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    ring
  · by_cases hjk1 : j = k + 1
    · subst hjk1
      simp only [hjk, ↓reduceIte, meshPoint, hN, Nat.cast_add, Nat.cast_one]
      rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      ring
    · simp only [hjk, hjk1, ↓reduceIte]
      have hcases : j + 1 ≤ k ∨ k + 2 ≤ j := by omega
      rcases hcases with hle | hge
      · have hle' : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hle
        rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
      · have hge' : (k : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hge
        rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]

private lemma sum_meshLotteryWeight_mul {k : ℕ} (hk : k < meshN) {v : ℝ}
    (hv : v ∈ Set.Icc (meshPoint k) (meshPoint (k + 1))) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (meshN + 1), Clm54Mesh.meshLotteryWeight j v * f j) =
      ((meshPoint (k + 1) - v) / (meshPoint (k + 1) - meshPoint k)) * f k +
      ((v - meshPoint k) / (meshPoint (k + 1) - meshPoint k)) * f (k + 1) := by
  have hk_mem : k ∈ Finset.range (meshN + 1) := Finset.mem_range.mpr (by omega)
  have hk1_mem : k + 1 ∈ Finset.range (meshN + 1) := Finset.mem_range.mpr (by omega)
  have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (meshN + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> assumption
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by omega)]
    rw [meshLotteryWeight_on_interval hv, meshLotteryWeight_on_interval hv]
    simp
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [meshLotteryWeight_on_interval hv]
    simp [hj.1, hj.2]

private lemma meshInterp_eq_sum_weight (f : ℕ → ℝ) (v : ℝ) :
    meshInterp f v = ∑ j ∈ Finset.range (meshN + 1), Clm54Mesh.meshLotteryWeight j v * f j := by
  unfold meshInterp Clm54Mesh.meshLotteryWeight
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma meshInterp_on_interval {k : ℕ} (hk : k < meshN) {v : ℝ}
    (hv : v ∈ Set.Icc (meshPoint k) (meshPoint (k + 1))) (f : ℕ → ℝ) :
    meshInterp f v =
      ((meshPoint (k + 1) - v) / (meshPoint (k + 1) - meshPoint k)) * f k +
      ((v - meshPoint k) / (meshPoint (k + 1) - meshPoint k)) * f (k + 1) := by
  rw [meshInterp_eq_sum_weight, sum_meshLotteryWeight_mul hk hv]

private lemma continuous_meshInterp (f : ℕ → ℝ) : Continuous (meshInterp f) := by
  unfold meshInterp
  exact continuous_finset_sum _ fun k _ => by fun_prop

private lemma continuous_costTable_eval (T : CostTable) (τ : Fin 4) (e : Fin 2) (q : ℝ) :
    Continuous (fun v => T.eval τ e q v) := by
  unfold CostTable.eval exposureInterp CostTable.evalAtKnot
  split_ifs
  · exact continuous_meshInterp _
  · exact continuous_meshInterp _
  · refine continuous_finset_sum _ fun j _ => ?_
    split_ifs
    · exact (continuous_const.mul (continuous_meshInterp _)).add
        (continuous_const.mul (continuous_meshInterp _))
    · exact continuous_const

/-! ### Mesh lottery measure -/

private lemma integrable_meshLotteryWeight (μ : Measure ℝ) [IsFiniteMeasure μ] (j : ℕ) :
    Integrable (Clm54Mesh.meshLotteryWeight j) μ :=
  Integrable.of_bound (continuous_meshLotteryWeight j).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (meshLotteryWeight_nonneg j v)]
      exact meshLotteryWeight_le_one j v)

private lemma integrable_of_continuousOn_Icc' {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ v ∂μ, v ∈ Set.Icc (0 : ℝ) 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) : Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have haesm : AEStronglyMeasurable f μ := by
    have h1 : AEStronglyMeasurable f (μ.restrict (Set.Icc (0 : ℝ) 1)) :=
      hf.aestronglyMeasurable measurableSet_Icc
    rwa [Measure.restrict_eq_self_of_ae_mem hsupp] at h1
  refine Integrable.of_bound haesm C ?_
  filter_upwards [hsupp] with v hv
  exact hC v hv

private lemma integral_meshLotteryMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] (f : ℝ → ℝ) :
    ∫ v, f v ∂(Clm54Mesh.meshLotteryMeasure μ) =
      ∫ v, (∑ j ∈ Finset.range (meshN + 1),
        Clm54Mesh.meshLotteryWeight j v * f (meshPoint j)) ∂μ := by
  unfold Clm54Mesh.meshLotteryMeasure
  have hint : ∀ j ∈ Finset.range (meshN + 1),
      Integrable f (ENNReal.ofReal (∫ v, Clm54Mesh.meshLotteryWeight j v ∂μ) •
        Measure.dirac (meshPoint j)) := by
    intro j _
    exact (integrable_dirac_real f (meshPoint j)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finset_sum_measure hint]
  rw [integral_finset_sum _ (fun j _ => (integrable_meshLotteryWeight μ j).mul_const _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hnn : 0 ≤ ∫ v, Clm54Mesh.meshLotteryWeight j v ∂μ :=
    integral_nonneg (meshLotteryWeight_nonneg j)
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hnn,
    integral_dirac_real, integral_mul_const]

private lemma isMeshLaw_meshLotteryMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ v ∂μ, v ∈ Set.Icc (0 : ℝ) 1) :
    IsMeshLaw (Clm54Mesh.meshLotteryMeasure μ) := by
  refine ⟨⟨?_⟩, ?_⟩
  · unfold Clm54Mesh.meshLotteryMeasure
    simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    have hnn : ∀ j ∈ Finset.range (meshN + 1),
        0 ≤ ∫ v, Clm54Mesh.meshLotteryWeight j v ∂μ :=
      fun j _ => integral_nonneg (meshLotteryWeight_nonneg j)
    rw [← ENNReal.ofReal_sum_of_nonneg hnn,
      ← integral_finset_sum _ (fun j _ => integrable_meshLotteryWeight μ j)]
    have hsum : (fun v => ∑ j ∈ Finset.range (meshN + 1), Clm54Mesh.meshLotteryWeight j v)
        =ᵐ[μ] fun _ => (1 : ℝ) := by
      filter_upwards [hsupp] with v hv
      obtain ⟨k, hk, hvk⟩ := exists_mesh_interval hv
      have h := sum_meshLotteryWeight_mul hk hvk (fun _ => (1 : ℝ))
      simp only [mul_one] at h
      rw [h]
      have hne : meshPoint (k + 1) - meshPoint k ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt (meshPoint_lt_succ k))
      field_simp
      ring
    rw [integral_congr_ae hsum, integral_const, smul_eq_mul, probReal_univ, one_mul,
      ENNReal.ofReal_one]
  · rw [ae_iff]
    have hfin : meshPoints.Finite := by
      refine (Set.finite_Iic meshN).image meshPoint |>.subset ?_
      rintro v ⟨k, hk, rfl⟩
      exact ⟨k, hk, rfl⟩
    have hm : MeasurableSet {a : ℝ | a ∉ meshPoints} := hfin.measurableSet.compl
    unfold Clm54Mesh.meshLotteryMeasure
    simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Measure.dirac_apply' _ hm, Set.indicator_of_notMem]
    · simp
    · simp only [Set.mem_setOf_eq, not_not]
      exact ⟨j, Nat.le_of_lt_succ (Finset.mem_range.mp hj), rfl⟩

/-! ### Piecewise affineness, concavity, and Algorithm 1 factorization -/

private lemma control_bounds {t x : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z) :
    ∀ r ∈ Set.Icc (0 : ℝ) 1, t * r ≤ Z r ∧ Z r ≤ (x + t) * r ∧ Z r ≤ t := by
  rcases hZ with ⟨⟨_, haff⟩, hZ0, hZ1, hderiv, hlow⟩
  have hslope : ∀ k < meshN, ∀ u ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)),
      ∀ v ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)), u ≤ v →
        0 ≤ Z v - Z u ∧ Z v - Z u ≤ (x + t) * (v - u) := by
    intro k hk u hu v hv huv
    obtain ⟨a, b, hab⟩ := haff k hk
    let m := (meshPoint k + meshPoint (k + 1)) / 2
    have hlt := meshPoint_lt_succ k
    have hm : m ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1)) := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have heq : Z =ᶠ[nhds m] fun r => a * r + b := by
      filter_upwards [isOpen_Ioo.mem_nhds hm] with r hr
      exact hab r ⟨hr.1.le, hr.2.le⟩
    have hd : deriv Z m = a := by
      rw [heq.deriv_eq]
      have h1 : HasDerivAt (fun r : ℝ => a * r + b) a m := by
        simpa using ((hasDerivAt_id m).const_mul a).add_const b
      exact h1.deriv
    have ⟨ha0, hay⟩ := hderiv k hk m hm
    rw [hd] at ha0 hay
    rw [hab u hu, hab v hv]
    have hdiff : a * v + b - (a * u + b) = a * (v - u) := by ring
    rw [hdiff]
    exact ⟨mul_nonneg ha0 (sub_nonneg.mpr huv), mul_le_mul_of_nonneg_right hay (sub_nonneg.mpr huv)⟩
  have hknot_le : ∀ k ≤ meshN, Z (meshPoint k) ≤ (x + t) * meshPoint k := by
    intro k
    induction k with
    | zero => intro _; rw [meshPoint_zero, hZ0, mul_zero]
    | succ k ih =>
      intro hk
      have hlt := meshPoint_lt_succ k
      have hs := (hslope k (by omega) (meshPoint k) ⟨le_rfl, hlt.le⟩
        (meshPoint (k + 1)) ⟨hlt.le, le_rfl⟩ hlt.le).2
      have hih := ih (by omega)
      linarith
  have hknot_mono : ∀ k ≤ meshN, Z (meshPoint k) ≤ t := by
    intro k hk
    have aux : ∀ d, k + d ≤ meshN → Z (meshPoint k) ≤ Z (meshPoint (k + d)) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hlt := meshPoint_lt_succ (k + d)
        have hs := (hslope (k + d) (by omega) (meshPoint (k + d)) ⟨le_rfl, hlt.le⟩
          (meshPoint (k + d + 1)) ⟨hlt.le, le_rfl⟩ hlt.le).1
        have hih := ih (by omega)
        rw [show k + (d + 1) = k + d + 1 by omega]
        linarith
    have h := aux (meshN - k) (by omega)
    rw [Nat.add_sub_of_le hk, meshPoint_meshN, hZ1] at h
    exact h
  intro r hr
  obtain ⟨k, hk, hrk⟩ := exists_mesh_interval hr
  have hlt := meshPoint_lt_succ k
  have hs1 := (hslope k hk (meshPoint k) ⟨le_rfl, hlt.le⟩ r hrk hrk.1).2
  have hs2 := (hslope k hk r hrk (meshPoint (k + 1)) ⟨hlt.le, le_rfl⟩ hrk.2).1
  have hk1 := hknot_le k hk.le
  have hk2 := hknot_mono (k + 1) (by omega)
  exact ⟨hlow r hr, by linarith, by linarith⟩

private lemma branch0_mem_Icc {x t σ v : ℝ} {Z : ℝ → ℝ}
    (hx : 0 ≤ x) (ht : 0 < t) (hxt : x + t ≤ 1) (hZ : IsControl t x Z)
    (hσ : IsRelevanceBit σ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    branchCoverage0 x t Z σ v ∈ Set.Icc (0 : ℝ) 1 := by
  have hr : 1 - v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  obtain ⟨hZlow, _, hZt⟩ := control_bounds hZ (1 - v) hr
  have hZ0 : 0 ≤ Z (1 - v) := le_trans (mul_nonneg ht.le hr.1) hZlow
  have h1x : 0 < 1 - x := by linarith
  have h1y : 0 ≤ 1 - (x + t) := by linarith
  have h1σ : 0 ≤ 1 - σ ∧ 1 - σ ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
  unfold branchCoverage0
  dsimp only
  have hnum_nn : 0 ≤ (1 - (x + t)) * (1 - v) + (1 - σ) * Z (1 - v) :=
    add_nonneg (mul_nonneg h1y hr.1) (mul_nonneg h1σ.1 hZ0)
  have hnum_le : (1 - (x + t)) * (1 - v) + (1 - σ) * Z (1 - v) ≤ 1 - x := by
    have h1 : (1 - (x + t)) * (1 - v) ≤ 1 - (x + t) := by nlinarith [hr.2]
    have h2 : (1 - σ) * Z (1 - v) ≤ t := by nlinarith [h1σ.2, hZt, hZ0]
    linarith
  constructor
  · have : ((1 - (x + t)) * (1 - v) + (1 - σ) * Z (1 - v)) / (1 - x) ≤ 1 :=
      (div_le_one h1x).mpr hnum_le
    linarith
  · have : 0 ≤ ((1 - (x + t)) * (1 - v) + (1 - σ) * Z (1 - v)) / (1 - x) :=
      div_nonneg hnum_nn h1x.le
    linarith

private lemma branch1_mem_Icc {x t v : ℝ} {Z : ℝ → ℝ}
    (hx : 0 < x) (hZ : IsControl t x Z) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    branchCoverage1 x t Z v ∈ Set.Icc (0 : ℝ) 1 := by
  have hr : 1 - v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  obtain ⟨hZlow, hZy, _⟩ := control_bounds hZ (1 - v) hr
  unfold branchCoverage1
  dsimp only
  have hnum_nn : 0 ≤ (x + t) * (1 - v) - Z (1 - v) := by linarith
  have hnum_le : (x + t) * (1 - v) - Z (1 - v) ≤ x := by nlinarith [hr.2]
  constructor
  · have : ((x + t) * (1 - v) - Z (1 - v)) / x ≤ 1 := (div_le_one hx).mpr hnum_le
    linarith
  · have : 0 ≤ ((x + t) * (1 - v) - Z (1 - v)) / x := div_nonneg hnum_nn hx.le
    linarith

private lemma eval_affine (T : CostTable) (τ : Fin 4) (e : Fin 2) (q : ℝ)
    {k : ℕ} (hk : k < meshN) :
    ∃ a c : ℝ, ∀ v ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)),
      T.eval τ e q v = a * v + c := by
  have hknot : ∀ j : Fin 12, ∃ a c : ℝ, ∀ v ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)),
      T.evalAtKnot τ e j v = a * v + c := by
    intro j
    unfold CostTable.evalAtKnot
    set f : ℕ → ℝ := fun m => if hm : m < 21 then T.F τ e j ⟨m, hm⟩ else 0
    set d := meshPoint (k + 1) - meshPoint k
    refine ⟨(f (k + 1) - f k) / d, (meshPoint (k + 1) * f k - meshPoint k * f (k + 1)) / d, ?_⟩
    intro v hv
    rw [meshInterp_on_interval hk hv]
    dsimp [d]
    ring
  choose aj cj hjk using hknot
  unfold CostTable.eval exposureInterp
  by_cases h0 : q ≤ exposureKnot 0
  · simp only [h0, ↓reduceIte]; exact ⟨aj 0, cj 0, hjk 0⟩
  · by_cases h11 : exposureKnot 11 ≤ q
    · simp only [h0, h11, ↓reduceIte]; exact ⟨aj 11, cj 11, hjk 11⟩
    · simp only [h0, h11, ↓reduceIte]
      refine ⟨∑ j : Fin 11, if exposureKnot j.castSucc ≤ q ∧ q < exposureKnot j.succ then
          let u := (q - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc)
          (1 - u) * aj j.castSucc + u * aj j.succ else 0,
        ∑ j : Fin 11, if exposureKnot j.castSucc ≤ q ∧ q < exposureKnot j.succ then
          let u := (q - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc)
          (1 - u) * cj j.castSucc + u * cj j.succ else 0, ?_⟩
      intro v hv
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [hjk j.castSucc v hv, hjk j.succ v hv]; ring
      · ring

private lemma Z_one_sub_affine {t x : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z)
    {k : ℕ} (hk : k < meshN) :
    ∃ a c : ℝ, ∀ v ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)), Z (1 - v) = a * v + c := by
  have hk' : meshN - 1 - k < meshN := by omega
  obtain ⟨a, b, hab⟩ := hZ.1.2 (meshN - 1 - k) hk'
  refine ⟨-a, a + b, fun v hv => ?_⟩
  have hmem : 1 - v ∈ Set.Icc (meshPoint (meshN - 1 - k)) (meshPoint (meshN - 1 - k + 1)) := by
    have hN : (meshN : ℝ) = 20 := by norm_num [meshN]
    have h1 : ((meshN - 1 - k : ℕ) : ℝ) = 19 - (k : ℝ) := by
      have : k ≤ 19 := by simp [meshN] at hk; omega
      have : meshN - 1 - k + k = 19 := by simp [meshN]; omega
      have : ((meshN - 1 - k + k : ℕ) : ℝ) = 19 := by exact_mod_cast this
      push_cast at this; linarith
    have hv1 := hv.1; have hv2 := hv.2
    simp only [meshPoint, hN, Nat.cast_add, Nat.cast_one] at hv1 hv2 ⊢
    rw [h1]
    constructor <;> linarith
  rw [hab (1 - v) hmem]
  ring

private lemma convexOn_comp_affine {s t : Set ℝ} {g f : ℝ → ℝ}
    (hs : Convex ℝ s) (hg : ConvexOn ℝ t g)
    (a c : ℝ) (hf : ∀ v ∈ s, f v = a * v + c) (hmap : ∀ v ∈ s, f v ∈ t) :
    ConvexOn ℝ s (fun v => g (f v)) := by
  refine ⟨hs, fun u hu v hv p q hp hq hpq => ?_⟩
  simp only [smul_eq_mul]
  have huv : p * u + q * v ∈ s := hs hu hv hp hq hpq
  have hfeq : f (p * u + q * v) = p * f u + q * f v := by
    rw [hf _ huv, hf u hu, hf v hv]
    have : c = (p + q) * c := by rw [hpq, one_mul]
    linarith
  rw [hfeq]
  simpa [smul_eq_mul] using hg.2 (hmap u hu) (hmap v hv) hp hq hpq

private lemma exposureUpdate_mem {q t σ : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) exposureCap)
    (ht : 0 ≤ t) (hσ : IsRelevanceBit σ) :
    exposureUpdate q t σ ∈ Set.Icc (0 : ℝ) maxExposure := by
  rw [← exposureCap_eq_maxExposure]
  unfold exposureUpdate
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  exact ⟨le_min (by norm_num [exposureCap]) (by nlinarith [hq.1]), min_le_left _ _⟩

private lemma posteriorOp_convexOn {T : CostTable} (hT : T.Valid)
    {x t σ q : ℝ} {Z : ℝ → ℝ} (hx : 0 ≤ x) (ht : 0 < t) (hxt : x + t ≤ 1)
    (hZ : IsControl t x Z) (hσ : IsRelevanceBit σ) (hq : q ∈ Set.Icc (0 : ℝ) exposureCap)
    (τ : Fin 4) (eB : Fin 2) {k : ℕ} (hk : k < meshN) :
    ConvexOn ℝ (Set.Icc (meshPoint k) (meshPoint (k + 1)))
      (fun v => posteriorOp x t Z σ (fun u => T.eval τ eB (exposureUpdate q t σ) u) v) := by
  have hG : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun u => T.eval τ eB (exposureUpdate q t σ) u) :=
    (hT.2.2 τ eB _ (exposureUpdate_mem hq ht.le hσ)).2.1
  have hsub : ∀ v ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)), v ∈ Set.Icc (0 : ℝ) 1 :=
    fun v hv => ⟨le_trans (meshPoint_mem_Icc hk.le).1 hv.1,
      le_trans hv.2 (meshPoint_mem_Icc (by omega)).2⟩
  obtain ⟨aZ, cZ, hZaff⟩ := Z_one_sub_affine hZ hk
  have hb0 : ∃ a0 c0 : ℝ, ∀ v ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)),
      branchCoverage0 x t Z σ v = a0 * v + c0 := by
    refine ⟨((1 - (x + t)) - (1 - σ) * aZ) / (1 - x),
      1 - ((1 - (x + t)) + (1 - σ) * cZ) / (1 - x), fun v hv => ?_⟩
    unfold branchCoverage0; dsimp only; rw [hZaff v hv]; ring
  obtain ⟨a0, c0, hb0⟩ := hb0
  have hc0 := convexOn_comp_affine (convex_Icc _ _) hG a0 c0 hb0
    (fun v hv => branch0_mem_Icc hx ht hxt hZ hσ (hsub v hv))
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · refine hc0.congr fun v _ => ?_
    simp [posteriorOp]
  · have hb1 : ∃ a1 c1 : ℝ, ∀ v ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)),
        branchCoverage1 x t Z v = a1 * v + c1 := by
      refine ⟨(x + t + aZ) / x, 1 - (x + t - cZ) / x, fun v hv => ?_⟩
      unfold branchCoverage1; dsimp only; rw [hZaff v hv]; ring
    obtain ⟨a1, c1, hb1⟩ := hb1
    have hc1 := convexOn_comp_affine (convex_Icc _ _) hG a1 c1 hb1
      (fun v hv => branch1_mem_Icc hxpos hZ (hsub v hv))
    have h1x : 0 ≤ 1 - x := by linarith
    simpa [posteriorOp, smul_eq_mul] using (hc1.smul hxpos.le).add (hc0.smul h1x)

private lemma localScore_concaveOn {T : CostTable} (hT : T.Valid)
    (γ : ℝ) (τ : Fin 4) (eA eB : Fin 2) {q x t X b s σ : ℝ} {Z : ℝ → ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) exposureCap)
    (hx : 0 ≤ x) (ht : 0 < t) (hxt : x + t ≤ 1) (hZ : IsControl t x Z)
    (hbs : ValidBenchmarkCoeffs b s) (hσ : IsRelevanceBit σ)
    {k : ℕ} (hk : k < meshN) :
    ConcaveOn ℝ (Set.Icc (meshPoint k) (meshPoint (k + 1)))
      (fun v => localScoreWithGamma γ T τ eA eB x t Z q X b s σ v) := by
  obtain ⟨aF, cF, hF⟩ := eval_affine T τ eA q hk
  obtain ⟨aZ, cZ, hZa⟩ := Z_one_sub_affine hZ hk
  have hP := posteriorOp_convexOn hT hx ht hxt hZ hσ hq τ eB hk
  refine ⟨convex_Icc _ _, fun u hu v hv p r hp hr hpr => ?_⟩
  simp only [smul_eq_mul]
  have huv : p * u + r * v ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)) :=
    convex_Icc _ _ hu hv hp hr hpr
  have hPuv := hP.2 hu hv hp hr hpr
  simp only [smul_eq_mul] at hPuv
  unfold localScoreWithGamma
  dsimp only
  rw [hZa _ huv, hZa u hu, hZa v hv, hF _ huv, hF u hu, hF v hv]
  have hs0 : 0 ≤ s := hbs.2.2.1
  have hmul : s * posteriorOp x t Z σ (T.eval τ eB (exposureUpdate q t σ)) (p * u + r * v) ≤
      s * (p * posteriorOp x t Z σ (T.eval τ eB (exposureUpdate q t σ)) u +
        r * posteriorOp x t Z σ (T.eval τ eB (exposureUpdate q t σ)) v) :=
    mul_le_mul_of_nonneg_left hPuv hs0
  have hlin : ∀ (A C : ℝ), p * (A * u + C) + r * (A * v + C) = A * (p * u + r * v) + C := by
    intro A C; linear_combination C * hpr
  have hdiff :
      (σ * (aZ * (p * u + r * v) + cZ - γ * b) +
        (b + s) * (aF * (p * u + r * v) + cF - T.evalBaseline q * X) -
        s * (posteriorOp x t Z σ (T.eval τ eB (exposureUpdate q t σ)) (p * u + r * v) -
          T.evalBaseline (exposureUpdate q t σ) * indepCoverageUpdate X t σ)) -
      (p * (σ * (aZ * u + cZ - γ * b) +
          (b + s) * (aF * u + cF - T.evalBaseline q * X) -
          s * (posteriorOp x t Z σ (T.eval τ eB (exposureUpdate q t σ)) u -
            T.evalBaseline (exposureUpdate q t σ) * indepCoverageUpdate X t σ)) +
       r * (σ * (aZ * v + cZ - γ * b) +
          (b + s) * (aF * v + cF - T.evalBaseline q * X) -
          s * (posteriorOp x t Z σ (T.eval τ eB (exposureUpdate q t σ)) v -
            T.evalBaseline (exposureUpdate q t σ) * indepCoverageUpdate X t σ))) =
      s * (p * posteriorOp x t Z σ (T.eval τ eB (exposureUpdate q t σ)) u +
          r * posteriorOp x t Z σ (T.eval τ eB (exposureUpdate q t σ)) v) -
        s * posteriorOp x t Z σ (T.eval τ eB (exposureUpdate q t σ)) (p * u + r * v) := by
    linear_combination
      -(σ * (cZ - γ * b) + (b + s) * (cF - T.evalBaseline q * X) +
        s * (T.evalBaseline (exposureUpdate q t σ) * indepCoverageUpdate X t σ)) * hpr
  linarith

private lemma continuousOn_Z_one_sub {t x : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z) :
    ContinuousOn (fun v => Z (1 - v)) (Set.Icc (0 : ℝ) 1) :=
  hZ.1.1.comp (continuous_const.sub continuous_id).continuousOn
    (fun _ hv => ⟨by linarith [hv.2], by linarith [hv.1]⟩)

private lemma continuousOn_posteriorOp (T : CostTable) (τ : Fin 4) (eB : Fin 2)
    (qNew : ℝ) {x t σ : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z) :
    ContinuousOn (fun v => posteriorOp x t Z σ (fun u => T.eval τ eB qNew u) v)
      (Set.Icc (0 : ℝ) 1) := by
  have hZc := continuousOn_Z_one_sub hZ
  have hGc := continuous_costTable_eval T τ eB qNew
  have hb1 : ContinuousOn (branchCoverage1 x t Z) (Set.Icc (0 : ℝ) 1) := by
    unfold branchCoverage1; dsimp only
    exact continuousOn_const.sub
      (((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).sub hZc).div_const x)
  have hb0 : ContinuousOn (branchCoverage0 x t Z σ) (Set.Icc (0 : ℝ) 1) := by
    unfold branchCoverage0; dsimp only
    exact continuousOn_const.sub
      (((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).add
        (continuousOn_const.mul hZc)).div_const (1 - x))
  unfold posteriorOp
  exact (continuousOn_const.mul (hGc.comp_continuousOn hb1)).add
    (continuousOn_const.mul (hGc.comp_continuousOn hb0))

private lemma continuousOn_localScore (γ : ℝ) (T : CostTable) (τ : Fin 4) (eA eB : Fin 2)
    {x t : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z) (q X b s σ : ℝ) :
    ContinuousOn (fun v => localScoreWithGamma γ T τ eA eB x t Z q X b s σ v)
      (Set.Icc (0 : ℝ) 1) := by
  unfold localScoreWithGamma; dsimp only
  exact ((continuousOn_const.mul ((continuousOn_Z_one_sub hZ).sub continuousOn_const)).add
    (continuousOn_const.mul
      ((continuous_costTable_eval T τ eA q).continuousOn.sub continuousOn_const))).sub
    (continuousOn_const.mul
      ((continuousOn_posteriorOp T τ eB (exposureUpdate q t σ) (σ := σ) hZ).sub continuousOn_const))

private lemma integral_meshLottery_eq_of_affine {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ v ∂μ, v ∈ Set.Icc (0 : ℝ) 1) {f : ℝ → ℝ}
    (haff : ∀ k < meshN, ∃ a c : ℝ, ∀ v ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)),
      f v = a * v + c) :
    ∫ v, f v ∂(Clm54Mesh.meshLotteryMeasure μ) = ∫ v, f v ∂μ := by
  rw [integral_meshLotteryMeasure]
  refine integral_congr_ae ?_
  filter_upwards [hsupp] with v hv
  obtain ⟨k, hk, hvk⟩ := exists_mesh_interval hv
  rw [sum_meshLotteryWeight_mul hk hvk (fun j => f (meshPoint j))]
  obtain ⟨a, c, hac⟩ := haff k hk
  have hlt := meshPoint_lt_succ k
  have hne : meshPoint (k + 1) - meshPoint k ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
  rw [hac _ ⟨le_rfl, hlt.le⟩, hac _ ⟨hlt.le, le_rfl⟩, hac v hvk]
  field_simp; ring

private lemma integral_meshLottery_le_of_concave {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ v ∂μ, v ∈ Set.Icc (0 : ℝ) 1) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hconc : ∀ k < meshN, ConcaveOn ℝ (Set.Icc (meshPoint k) (meshPoint (k + 1))) f) :
    ∫ v, f v ∂(Clm54Mesh.meshLotteryMeasure μ) ≤ ∫ v, f v ∂μ := by
  rw [integral_meshLotteryMeasure]
  refine integral_mono_ae
    (integrable_finset_sum _ fun j _ => (integrable_meshLotteryWeight μ j).mul_const _)
    (integrable_of_continuousOn_Icc' hsupp hcont) ?_
  filter_upwards [hsupp] with v hv
  obtain ⟨k, hk, hvk⟩ := exists_mesh_interval hv
  rw [sum_meshLotteryWeight_mul hk hvk (fun j => f (meshPoint j))]
  have hlt := meshPoint_lt_succ k
  have hpos : 0 < meshPoint (k + 1) - meshPoint k := sub_pos.mpr hlt
  set w0 := (meshPoint (k + 1) - v) / (meshPoint (k + 1) - meshPoint k)
  set w1 := (v - meshPoint k) / (meshPoint (k + 1) - meshPoint k)
  have hw0 : 0 ≤ w0 := div_nonneg (sub_nonneg.mpr hvk.2) hpos.le
  have hw1 : 0 ≤ w1 := div_nonneg (sub_nonneg.mpr hvk.1) hpos.le
  have hw : w0 + w1 = 1 := by dsimp [w0, w1]; field_simp; ring
  have hmean : w0 * meshPoint k + w1 * meshPoint (k + 1) = v := by
    dsimp [w0, w1]; field_simp; ring
  have h := (hconc k hk).2 (⟨le_rfl, hlt.le⟩) (⟨hlt.le, le_rfl⟩) hw0 hw1 hw
  simpa [smul_eq_mul, hmean] using h

private lemma integral_meshLottery_ge_of_convex {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ v ∂μ, v ∈ Set.Icc (0 : ℝ) 1) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hconv : ∀ k < meshN, ConvexOn ℝ (Set.Icc (meshPoint k) (meshPoint (k + 1))) f) :
    ∫ v, f v ∂μ ≤ ∫ v, f v ∂(Clm54Mesh.meshLotteryMeasure μ) := by
  have h := integral_meshLottery_le_of_concave hsupp hcont.neg (fun k hk => (hconv k hk).neg)
  simp only [Pi.neg_apply, integral_neg] at h
  linarith

-- Measurability of `permanentOrderOfKeys` and `rivalIndicatorWithPhantom`:
private lemma measurable_keyClassOfKey : Measurable keyClassOfKey := by
  unfold keyClassOfKey
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    measurable_const

private lemma permanentOrderOfKeys_rank_lt_iff {V : Type*} [Fintype V] (θ : V → ℝ) (u v : V) :
    (permanentOrderOfKeys θ).rank u < (permanentOrderOfKeys θ).rank v ↔
      θ u < θ v ∨ (θ u = θ v ∧ Fintype.equivFin V u < Fintype.equivFin V v) := by
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let f : V → Lex (ℝ × Fin (Fintype.card V)) := fun w => toLex (θ w, e₀ w)
  let h_inj : Function.Injective f := fun a b hab => by
    have h1 : (θ a, e₀ a) = (θ b, e₀ b) := ofLex.injective hab
    exact e₀.injective (Prod.ext_iff.mp h1).2
  letI : LinearOrder V := LinearOrder.lift' f h_inj
  let iso : Fin (Fintype.card V) ≃o V := monoEquivOfFin V rfl
  change iso.symm u < iso.symm v ↔ _
  rw [iso.symm.lt_iff_lt]
  change f u < f v ↔ _
  exact Prod.Lex.lt_iff

private lemma permanentOrder_ext {V : Type*} [Fintype V] {π₁ π₂ : PermanentOrder V}
    (hr : ∀ u v, π₁.rank u < π₁.rank v ↔ π₂.rank u < π₂.rank v)
    (hc : π₁.keyClass = π₂.keyClass) : π₁ = π₂ := by
  have hrank : π₁.rank = π₂.rank := by
    let e : Fin (Fintype.card V) ≃o Fin (Fintype.card V) :=
      { toEquiv := π₁.rank.symm.trans π₂.rank
        map_rel_iff' := by
          intro a b
          simp only [Equiv.coe_trans, Function.comp_apply, le_iff_lt_or_eq]
          constructor
          · rintro (h | h)
            · left
              have := (hr (π₁.rank.symm a) (π₁.rank.symm b)).mpr h
              simpa using this
            · right; exact π₁.rank.symm.injective (π₂.rank.injective h)
          · rintro (h | rfl)
            · left
              exact (hr _ _).mp (by simpa using h)
            · right; rfl }
    have he : e = OrderIso.refl _ := Subsingleton.elim _ _
    ext v
    have hv : e (π₁.rank v) = π₁.rank v := by rw [he]; rfl
    simpa [e] using congrArg Fin.val hv.symm
  cases π₁; cases π₂; simp_all

private lemma measurable_permanentOrderOfKeys (V : Type*) [Fintype V] :
    Measurable (permanentOrderOfKeys (V := V)) := by
  classical
  intro s _
  have hs : s = ⋃ π ∈ (s.toFinite.toFinset), ({π} : Set (PermanentOrder V)) := by
    ext π; simp only [Set.Finite.mem_toFinset, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
      exists_eq_right']
  rw [hs, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Finset.countable_toSet _) fun π _ => ?_
  have hset : permanentOrderOfKeys ⁻¹' {π} =
      (⋂ u : V, ⋂ v : V,
        {θ : V → ℝ | (θ u < θ v ∨ (θ u = θ v ∧ Fintype.equivFin V u < Fintype.equivFin V v)) ↔
          π.rank u < π.rank v}) ∩
      (⋂ u : V, {θ : V → ℝ | keyClassOfKey (θ u) = π.keyClass u}) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_setOf_eq]
    constructor
    · rintro rfl
      exact ⟨fun u v => (permanentOrderOfKeys_rank_lt_iff θ u v).symm, fun _ => rfl⟩
    · rintro ⟨h1, h2⟩
      exact permanentOrder_ext
        (fun u v => (permanentOrderOfKeys_rank_lt_iff θ u v).trans (h1 u v))
        (funext h2)
  rw [hset]
  refine (MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_).inter
    (MeasurableSet.iInter fun u => ?_)
  · have hlt : MeasurableSet {θ : V → ℝ |
        θ u < θ v ∨ (θ u = θ v ∧ Fintype.equivFin V u < Fintype.equivFin V v)} :=
      (measurableSet_lt (measurable_pi_apply u) (measurable_pi_apply v)).union
        ((measurableSet_eq_fun (measurable_pi_apply u) (measurable_pi_apply v)).inter
          (MeasurableSet.const _))
    by_cases hp : π.rank u < π.rank v
    · simpa [hp] using hlt
    · have : {θ : V → ℝ |
          (θ u < θ v ∨ θ u = θ v ∧ Fintype.equivFin V u < Fintype.equivFin V v) ↔
            π.rank u < π.rank v} =
          {θ : V → ℝ |
            θ u < θ v ∨ θ u = θ v ∧ Fintype.equivFin V u < Fintype.equivFin V v}ᶜ := by
        ext θ; simp [hp]
      rw [this]; exact hlt.compl
  · exact (measurable_keyClassOfKey.comp (measurable_pi_apply u)) (measurableSet_singleton _)

private lemma measurable_extendKeysWithPhantom (V : Type*) :
    Measurable (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) := by
  refine measurable_pi_lambda _ fun w => ?_
  cases w with
  | base v => exact (measurable_pi_apply v).comp measurable_fst
  | phantom => exact measurable_snd

private lemma measurable_rivalIndicatorWithPhantom {V : Type*} [Fintype V]
    (A : WithPhantom V) (i : V) :
    Measurable (fun p : (V → ℝ) × ℝ =>
      rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 A i) := by
  unfold rivalIndicatorWithPhantom
  refine Measurable.ite ?_ measurable_const measurable_const
  cases A with
  | base j =>
    change MeasurableSet {p : (V → ℝ) × ℝ |
      (permanentOrderOfKeys p.1).rank j < (permanentOrderOfKeys p.1).rank i}
    exact ((measurable_permanentOrderOfKeys V).comp measurable_fst)
      (by trivial : MeasurableSet {π : PermanentOrder V | π.rank j < π.rank i})
  | phantom =>
    exact measurableSet_lt measurable_snd ((measurable_pi_apply i).comp measurable_fst)

private lemma isProb_uniformUnit : IsProbabilityMeasure uniformUnitMeasure :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])

private lemma isProb_keyMeasure (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasure V) := by
  haveI := isProb_uniformUnit
  dsimp [keyMeasure]; infer_instance

private lemma isProb_keyMeasureWithPhantom (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasureWithPhantom V) := by
  haveI := isProb_uniformUnit
  haveI := isProb_keyMeasure V
  dsimp [keyMeasureWithPhantom]; infer_instance

private lemma integrable_of_comp_finite {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Finite α] {μ : Measure Ω} [IsFiniteMeasure μ]
    {g : Ω → α} (hg : Measurable g) (F : α → ℝ) : Integrable (fun ω => F (g ω)) μ := by
  classical
  haveI := Fintype.ofFinite α
  have hF : Measurable F := Measurable.of_discrete
  let C : ℝ := ∑ a : α, |F a|
  refine Integrable.of_bound (hF.comp hg).aestronglyMeasurable C (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun a _ => abs_nonneg (F a)) (Finset.mem_univ (g ω))

private lemma predMass_bounds {V : Type*} [Fintype V] {d : V → ℝ}
    (hd : d ∈ stdSimplex ℝ V) (π : PermanentOrder V) (i : V) :
    0 ≤ alg1PredMass d π i ∧ alg1PredMass d π i + d i ≤ 1 := by
  classical
  refine ⟨Finset.sum_nonneg fun j _ => by split_ifs; exacts [hd.1 j, le_rfl], ?_⟩
  have hsplit : (∑ j : V, d j) = d i + ∑ j ∈ Finset.univ.erase i, d j :=
    (Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)).symm
  have hle : alg1PredMass d π i ≤ ∑ j ∈ Finset.univ.erase i, d j := by
    unfold alg1PredMass
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [lt_self_iff_false, ↓reduceIte, zero_add]
    exact Finset.sum_le_sum fun j _ => by split_ifs; exacts [le_rfl, hd.1 j]
  linarith [hd.2]

-- Restriction of a phantom-extended permanent order to `V`:
private noncomputable def restrictOrder {V : Type*} [Fintype V]
    (πExt : PermanentOrder (WithPhantom V)) : PermanentOrder V :=
  let f : V → Fin (Fintype.card (WithPhantom V)) := fun v => πExt.rank (.base v)
  have hf : Function.Injective f := fun _ _ h =>
    WithPhantom.base.inj (πExt.rank.injective h)
  letI : LinearOrder V := LinearOrder.lift' f hf
  let iso : Fin (Fintype.card V) ≃o V := monoEquivOfFin V rfl
  { rank := iso.toEquiv.symm
    keyClass := fun v => πExt.keyClass (.base v)
    mono := by
      intro j i hji
      have h1 : j < i := iso.symm.lt_iff_lt.mp hji
      exact πExt.mono h1 }

private lemma restrictOrder_extended {V : Type*} [Fintype V] {θ : V → ℝ}
    (hinj : Function.Injective θ) (θ_ph : ℝ) :
    restrictOrder (extendedPermanentOrder θ θ_ph) = permanentOrderOfKeys θ := by
  refine permanentOrder_ext (fun u v => ?_) rfl
  let πExt := extendedPermanentOrder θ θ_ph
  let f : V → Fin (Fintype.card (WithPhantom V)) := fun w => πExt.rank (.base w)
  have hf : Function.Injective f := fun _ _ h =>
    WithPhantom.base.inj (πExt.rank.injective h)
  letI : LinearOrder V := LinearOrder.lift' f hf
  let iso : Fin (Fintype.card V) ≃o V := monoEquivOfFin V rfl
  change iso.symm u < iso.symm v ↔ _
  rw [iso.symm.lt_iff_lt]
  change πExt.rank (.base u) < πExt.rank (.base v) ↔ _
  rw [show πExt = permanentOrderOfKeys (extendKeysWithPhantom θ θ_ph) from rfl,
    permanentOrderOfKeys_rank_lt_iff, permanentOrderOfKeys_rank_lt_iff]
  simp only [extendKeysWithPhantom]
  constructor
  · rintro (h | ⟨heq, hlt⟩)
    · exact Or.inl h
    · exact absurd (hinj heq ▸ hlt) (lt_irrefl _)
  · rintro (h | ⟨heq, hlt⟩)
    · exact Or.inl h
    · exact absurd (hinj heq ▸ hlt) (lt_irrefl _)

private lemma ae_injective_keyMeasure (V : Type*) [Fintype V] :
    ∀ᵐ θ ∂(keyMeasure V), Function.Injective θ := by
  classical
  haveI := isProb_uniformUnit
  haveI : NoAtoms uniformUnitMeasure := by
    refine ⟨fun x => ?_⟩
    rw [uniformUnitMeasure, ProbabilityTheory.cond, Measure.smul_apply,
      Measure.restrict_apply (measurableSet_singleton x)]
    have : volume ({x} ∩ Set.Icc (0 : ℝ) 1) = 0 :=
      measure_mono_null Set.inter_subset_left (measure_singleton x)
    simp [this]
  rw [ae_iff]
  have hsub : {θ : V → ℝ | ¬ Function.Injective θ} ⊆
      ⋃ p : {p : V × V // p.1 ≠ p.2}, {θ : V → ℝ | θ p.1.1 = θ p.1.2} := by
    intro θ hθ
    simp only [Set.mem_setOf_eq, Function.Injective, not_forall] at hθ
    obtain ⟨u, v, huv, hne⟩ := hθ
    exact Set.mem_iUnion.mpr ⟨⟨(u, v), hne⟩, huv⟩
  refine measure_mono_null hsub (measure_iUnion_null fun ⟨⟨u, v⟩, hne⟩ => ?_)
  dsimp only [keyMeasure]
  let P : V → Prop := fun j => j = u
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => ℝ) P
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : V => uniformUnitMeasure) P
  have hset : {θ : V → ℝ | θ u = θ v} =
      e ⁻¹' {q : ({j : V // P j} → ℝ) × ({j : V // ¬ P j} → ℝ) |
        q.1 ⟨u, rfl⟩ = q.2 ⟨v, hne.symm⟩} := by
    ext θ; rfl
  have hm : MeasurableSet {q : ({j : V // P j} → ℝ) × ({j : V // ¬ P j} → ℝ) |
      q.1 ⟨u, rfl⟩ = q.2 ⟨v, hne.symm⟩} :=
    measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_fst)
      ((measurable_pi_apply _).comp measurable_snd)
  rw [hset, hmp.measure_preimage hm.nullMeasurableSet, Measure.prod_apply_symm hm]
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun q2 => ?_)
  have heval := measurePreserving_eval (fun _ : {j : V // P j} => uniformUnitMeasure) ⟨u, rfl⟩
  have hslice : (fun q1 : {j : V // P j} → ℝ => (q1, q2)) ⁻¹'
      {q : ({j : V // P j} → ℝ) × ({j : V // ¬ P j} → ℝ) |
        q.1 ⟨u, rfl⟩ = q.2 ⟨v, hne.symm⟩} =
      (fun q1 : {j : V // P j} → ℝ => q1 ⟨u, rfl⟩) ⁻¹' ({q2 ⟨v, hne.symm⟩} : Set ℝ) := by
    ext q1; rfl
  simp only [Pi.zero_apply]
  rw [hslice]
  convert (heval.measure_preimage (measurableSet_singleton (q2 ⟨v, hne.symm⟩)).nullMeasurableSet).trans
    (measure_singleton _)

-- Factorization of `alg1Run n history`: `value` and `record` depend on `keys` ONLY through `order`!
private structure Alg1Fact (n : ℕ) (st : SelectionState n) where
  C : Type
  [mC : MeasurableSpace C]
  μC : Measure C
  [probC : IsProbabilityMeasure μC]
  e : @MeasurableEquiv ((Option (Fin n) → ℝ) × C) st.Ω
    (@Prod.instMeasurableSpace _ _ _ mC) st.instMeasurableSpace
  mp : @MeasurePreserving _ _ (@Prod.instMeasurableSpace _ _ _ mC) st.instMeasurableSpace
    e ((keyMeasure (Option (Fin n))).prod μC) st.μ
  keys_eq : ∀ θ c, st.keys (e (θ, c)) = θ
  order_eq : ∀ θ c, st.order (e (θ, c)) = permanentOrderOfKeys θ
  valF : PermanentOrder (Option (Fin n)) → C → Option (Fin n) → ℝ
  recF : PermanentOrder (Option (Fin n)) → C → Option (Fin n) → VertexRecord n
  val_eq : ∀ θ c, st.value (e (θ, c)) = valF (permanentOrderOfKeys θ) c
  rec_eq : ∀ θ c, st.record (e (θ, c)) = recF (permanentOrderOfKeys θ) c
  meas_val : ∀ i, @Measurable _ _ st.instMeasurableSpace _ (fun ω => st.value ω i)
  meas_rec : ∀ i, @Measurable _ _ st.instMeasurableSpace _ (fun ω => st.record ω i)
  fin_val : ∀ i, (Set.range (fun ω => st.value ω i)).Finite
  fin_rec : ∀ i, (Set.range (fun ω => st.record ω i)).Finite

private lemma alg1Run_fact (n : ℕ) (history : List (Arrival n × SelectionAction n)) :
    Nonempty (Alg1Fact n (alg1Run n history)) := by
  induction history using List.reverseRecOn with
  | nil =>
    let e0 : ((Option (Fin n) → ℝ) × Unit) ≃ᵐ (Option (Fin n) → ℝ) :=
      { toEquiv := Equiv.prodUnique (Option (Fin n) → ℝ) Unit
        measurable_toFun := measurable_fst
        measurable_invFun := measurable_id.prodMk measurable_const }
    refine ⟨{
      C := Unit
      μC := Measure.dirac ()
      e := e0
      mp := by
        haveI := isProb_keyMeasure (Option (Fin n))
        exact measurePreserving_fst (μ := keyMeasure (Option (Fin n))) (ν := Measure.dirac ())
      keys_eq := fun _ _ => rfl
      order_eq := fun _ _ => rfl
      valF := fun _ _ _ => 0
      recF := fun π _ _ => initRecord π
      val_eq := fun _ _ => rfl
      rec_eq := fun _ _ => rfl
      meas_val := fun _ => measurable_const
      meas_rec := fun _ =>
        (Measurable.of_discrete (f := initRecord (n := n))).comp (measurable_permanentOrderOfKeys _)
      fin_val := fun _ => (Set.finite_singleton 0).subset (by rintro _ ⟨_, rfl⟩; rfl)
      fin_rec := fun _ => (Set.finite_range (initRecord (n := n))).subset
        (by rintro _ ⟨θ, rfl⟩; exact ⟨permanentOrderOfKeys θ, rfl⟩) }⟩
  | append_singleton hs p ih =>
    rcases p with ⟨a, act⟩
    rcases ih with ⟨F⟩
    rw [alg1Run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change Nonempty (Alg1Fact n (alg1Step (alg1Run n hs) a act))
    set st := alg1Run n hs
    letI := st.instMeasurableSpace
    letI := st.isProbabilityMeasure
    letI := F.mC
    letI := F.probC
    haveI := isProb_keyMeasure (Option (Fin n))
    let K := (Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)
    let μK : Measure K := (keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n)))
    let e' : ((Option (Fin n) → ℝ) × (F.C × K)) ≃ᵐ st.Ω × K :=
      (MeasurableEquiv.prodAssoc).symm.trans (F.e.prodCongr (MeasurableEquiv.refl K))
    have hmp' : MeasurePreserving e' ((keyMeasure (Option (Fin n))).prod (F.μC.prod μK))
        (st.μ.prod μK) :=
      (F.mp.prod (MeasurePreserving.id μK)).comp
        (measurePreserving_prodAssoc (keyMeasure (Option (Fin n))) F.μC μK).symm
    let qF : PermanentOrder (Option (Fin n)) → F.C → Option (Fin n) → ℝ → ℝ :=
      fun π c i ξ =>
        condProb st.μ (fun ω' => st.record ω' i) (F.recF π c i)
          {ω' | st.value ω' i < F.valF π c i} +
        ξ * condProb st.μ (fun ω' => st.record ω' i) (F.recF π c i)
          {ω' | st.value ω' i = F.valF π c i}
    let entryF : PermanentOrder (Option (Fin n)) → F.C × K → Option (Fin n) → Bool :=
      fun π ck i =>
        open Classical in
        if 0 < act.d i then
          let x := alg1PredMass act.d π i
          let y := x + act.d i
          let U := qF π ck.1 i (ck.2.1 i)
          if ck.2.2 i < deriv (act.Z i π) U / y then true else false
        else false
    let winF : PermanentOrder (Option (Fin n)) → F.C × K → Option (Option (Fin n)) :=
      fun π ck =>
        π.scanOrder.foldl (fun cur i => if entryF π ck i then some i else cur) none
    have hentry_eq : ∀ θ c k,
        alg1EntryBit st act (F.e (θ, c)) k.1 k.2 = entryF (permanentOrderOfKeys θ) (c, k) := by
      intro θ c k; funext i
      simp only [alg1EntryBit, entryF, qF, SelectionState.condQuantile, UL.condQuantile,
        F.order_eq, F.rec_eq, F.val_eq]
    have hwin_eq : ∀ θ c k,
        alg1Winner st act (F.e (θ, c)) k.1 k.2 = winF (permanentOrderOfKeys θ) (c, k) := by
      intro θ c k
      simp only [alg1Winner, winF, F.order_eq, hentry_eq]
    have hmeas_order : Measurable st.order := by
      have : st.order = (fun q : (Option (Fin n) → ℝ) × F.C => permanentOrderOfKeys q.1) ∘ F.e.symm := by
        funext ω
        have h := F.order_eq (F.e.symm ω).1 (F.e.symm ω).2
        simpa using h
      rw [this]
      exact ((measurable_permanentOrderOfKeys _).comp measurable_fst).comp F.e.symm.measurable
    have hmeas_fin_fun : ∀ (i : Option (Fin n)) (g : VertexRecord n → ℝ → ℝ),
        Measurable (fun ω : st.Ω => g (st.record ω i) (st.value ω i)) := by
      intro i g
      classical
      let S := (F.fin_val i).toFinset
      have heq : (fun ω => g (st.record ω i) (st.value ω i)) =
          fun ω => ∑ r ∈ S, if st.value ω i = r then g (st.record ω i) r else 0 := by
        funext ω
        have hmem : st.value ω i ∈ S := (F.fin_val i).mem_toFinset.mpr ⟨ω, rfl⟩
        simp [hmem]
      rw [heq]
      refine Finset.measurable_sum S fun r _ => ?_
      exact Measurable.ite (measurableSet_eq_fun (F.meas_val i) measurable_const)
        ((Measurable.of_discrete (f := fun h => g h r)).comp (F.meas_rec i)) measurable_const
    have hmeas_entry : ∀ i, Measurable (fun q : st.Ω × K => alg1EntryBit st act q.1 q.2.1 q.2.2 i) := by
      intro i
      classical
      unfold alg1EntryBit
      by_cases hdi : 0 < act.d i
      · simp only [hdi, ↓reduceIte]
        have hU : Measurable (fun q : st.Ω × K => st.condQuantile i q.1 (q.2.1 i)) := by
          unfold SelectionState.condQuantile UL.condQuantile
          exact ((hmeas_fin_fun i (fun h r =>
              condProb st.μ (fun ω' => st.record ω' i) h {ω' | st.value ω' i < r})).comp
              measurable_fst).add
            (((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).mul
              ((hmeas_fin_fun i (fun h r =>
                condProb st.μ (fun ω' => st.record ω' i) h {ω' | st.value ω' i = r})).comp
                measurable_fst))
        have hD : Measurable (fun q : st.Ω × K =>
            deriv (act.Z i (st.order q.1)) (st.condQuantile i q.1 (q.2.1 i))) := by
          have heq : (fun q : st.Ω × K =>
              deriv (act.Z i (st.order q.1)) (st.condQuantile i q.1 (q.2.1 i))) =
              fun q => ∑ π : PermanentOrder (Option (Fin n)),
                if st.order q.1 = π then deriv (act.Z i π) (st.condQuantile i q.1 (q.2.1 i)) else 0 := by
            funext q; simp
          rw [heq]
          refine Finset.measurable_sum _ fun π _ => ?_
          exact Measurable.ite
            ((hmeas_order.comp measurable_fst) (measurableSet_singleton π))
            ((measurable_deriv (act.Z i π)).comp hU) measurable_const
        have hy : Measurable (fun q : st.Ω × K => alg1PredMass act.d (st.order q.1) i + act.d i) :=
          (Measurable.of_discrete (f := fun π => alg1PredMass act.d π i + act.d i)).comp
            (hmeas_order.comp measurable_fst)
        exact Measurable.ite
          (measurableSet_lt ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
            (hD.div hy))
          measurable_const measurable_const
      · simp only [hdi, ↓reduceIte]; exact measurable_const
    have hmeas_entry_all : Measurable (fun q : st.Ω × K => alg1EntryBit st act q.1 q.2.1 q.2.2) :=
      measurable_pi_lambda _ hmeas_entry
    letI : MeasurableSpace (Option (Option (Fin n))) := ⊤
    haveI : DiscreteMeasurableSpace (Option (Option (Fin n))) := ⟨fun _ => trivial⟩
    have hmeas_win : Measurable (fun q : st.Ω × K => alg1Winner st act q.1 q.2.1 q.2.2) := by
      let f : PermanentOrder (Option (Fin n)) × (Option (Fin n) → Bool) → Option (Option (Fin n)) :=
        fun p => p.1.scanOrder.foldl (fun cur i => if p.2 i then some i else cur) none
      exact (Measurable.of_discrete (f := f)).comp
        ((hmeas_order.comp measurable_fst).prodMk hmeas_entry_all)
    refine ⟨{
      C := F.C × K
      μC := F.μC.prod μK
      e := e'
      mp := hmp'
      keys_eq := fun θ ck => F.keys_eq θ ck.1
      order_eq := fun θ ck => F.order_eq θ ck.1
      valF := fun π ck i =>
        if winF π ck = some i then max (F.valF π ck.1 i) (vertexWeight a i) else F.valF π ck.1 i
      recF := fun π ck i =>
        ⟨(F.recF π ck.1 i).order,
          (F.recF π ck.1 i).steps ++
            [⟨alg1EntryBefore π (entryF π ck) i, alg1EarlierWinner π (winF π ck) i⟩]⟩
      val_eq := fun θ ck => by
        funext i
        change (if alg1Winner st act (F.e (θ, ck.1)) ck.2.1 ck.2.2 = some i then
          max (st.value (F.e (θ, ck.1)) i) (vertexWeight a i) else st.value (F.e (θ, ck.1)) i) = _
        rw [hwin_eq, F.val_eq]
      rec_eq := fun θ ck => by
        funext i
        change VertexRecord.mk (st.record (F.e (θ, ck.1)) i).order
          ((st.record (F.e (θ, ck.1)) i).steps ++
            [⟨alg1EntryBefore (st.order (F.e (θ, ck.1)))
                (alg1EntryBit st act (F.e (θ, ck.1)) ck.2.1 ck.2.2) i,
              alg1EarlierWinner (st.order (F.e (θ, ck.1)))
                (alg1Winner st act (F.e (θ, ck.1)) ck.2.1 ck.2.2) i⟩]) = _
        rw [F.order_eq, F.rec_eq, hentry_eq, hwin_eq]
      meas_val := fun i => by
        change Measurable (fun q : st.Ω × K =>
          if alg1Winner st act q.1 q.2.1 q.2.2 = some i then
            max (st.value q.1 i) (vertexWeight a i) else st.value q.1 i)
        exact Measurable.ite (hmeas_win (measurableSet_singleton (some i)))
          (((F.meas_val i).comp measurable_fst).max measurable_const)
          ((F.meas_val i).comp measurable_fst)
      meas_rec := fun i => by
        haveI : Finite (StepRecord n) := Finite.of_equiv _ (StepRecord.equivProd n).symm
        haveI : Countable (VertexRecord n) := Countable.of_equiv _ (VertexRecord.equivProd n).symm
        haveI : DiscreteMeasurableSpace (VertexRecord n × PermanentOrder (Option (Fin n)) ×
            (Option (Fin n) → Bool) × Option (Option (Fin n))) :=
          ⟨fun s => s.to_countable.measurableSet⟩
        let g : VertexRecord n × PermanentOrder (Option (Fin n)) ×
            (Option (Fin n) → Bool) × Option (Option (Fin n)) → VertexRecord n :=
          fun t => ⟨t.1.order, t.1.steps ++
            [⟨alg1EntryBefore t.2.1 t.2.2.1 i, alg1EarlierWinner t.2.1 t.2.2.2 i⟩]⟩
        exact (Measurable.of_discrete (f := g)).comp
          (((F.meas_rec i).comp measurable_fst).prodMk
            ((hmeas_order.comp measurable_fst).prodMk (hmeas_entry_all.prodMk hmeas_win)))
      fin_val := fun i => by
        refine ((F.fin_val i).union ((F.fin_val i).image (fun r => max r (vertexWeight a i)))).subset ?_
        rintro _ ⟨q, rfl⟩
        change (if _ then _ else _) ∈ _
        split_ifs
        · exact Or.inr ⟨st.value q.1 i, ⟨q.1, rfl⟩, rfl⟩
        · exact Or.inl ⟨q.1, rfl⟩
      fin_rec := fun i => by
        haveI : Finite (StepRecord n) := Finite.of_equiv _ (StepRecord.equivProd n).symm
        let S : Set (VertexRecord n × StepRecord n) :=
          Set.range (fun ω => st.record ω i) ×ˢ Set.univ
        refine ((F.fin_rec i).prod Set.finite_univ).image
          (fun p : VertexRecord n × StepRecord n => ⟨p.1.order, p.1.steps ++ [p.2]⟩) |>.subset ?_
        rintro _ ⟨q, rfl⟩
        exact ⟨(st.record q.1 i, _), ⟨⟨q.1, rfl⟩, trivial⟩, rfl⟩ }⟩

private lemma keyMeasure_order_pos {V : Type*} [Fintype V] (π : PermanentOrder V) :
    keyMeasure V {θ | permanentOrderOfKeys θ = π} ≠ 0 := by
  classical
  haveI := isProb_uniformUnit
  let N : ℕ := Fintype.card V
  let lo : KeyClass → ℝ := fun c => keyCutPoint c.castSucc
  let hi : KeyClass → ℝ := fun c => keyCutPoint c.succ
  have hbin : ∀ c : KeyClass, 0 ≤ lo c ∧ lo c < hi c ∧ hi c ≤ 1 := by
    intro c; fin_cases c <;> norm_num [lo, hi, keyCutPoint]
  have hbin_cls : ∀ (c : KeyClass) (x : ℝ), lo c < x → x < hi c → keyClassOfKey x = c := by
    intro c x h1 h2
    fin_cases c <;> norm_num [lo, hi, keyCutPoint] at h1 h2 <;>
      unfold keyClassOfKey <;> split_ifs <;> first | rfl | linarith
  have hbin_ord : ∀ {c1 c2 : KeyClass}, c1 < c2 → hi c1 ≤ lo c2 := by
    intro c1 c2 h
    fin_cases c1 <;> fin_cases c2 <;>
      first | (exfalso; revert h; decide) | norm_num [lo, hi, keyCutPoint]
  let I : V → Set ℝ := fun v =>
    let c := π.keyClass v
    let r : ℝ := (π.rank v).val
    let step := (hi c - lo c) / (N : ℝ)
    Set.Ioo (lo c + r * step) (lo c + (r + 1) * step)
  have hsub : Set.univ.pi I ⊆ {θ | permanentOrderOfKeys θ = π} := by
    intro θ hθ
    have hmem : ∀ v, θ v ∈ I v := fun v => hθ v (Set.mem_univ v)
    have hNpos : ∀ v : V, (0 : ℝ) < (N : ℝ) := fun v => by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨v⟩
    have hin : ∀ v, lo (π.keyClass v) < θ v ∧ θ v < hi (π.keyClass v) := by
      intro v
      have hv := hmem v
      have hNp := hNpos v
      have hstep : 0 < (hi (π.keyClass v) - lo (π.keyClass v)) / (N : ℝ) :=
        div_pos (sub_pos.mpr (hbin _).2.1) hNp
      have hr0 : (0 : ℝ) ≤ (π.rank v).val := Nat.cast_nonneg _
      have hr1 : ((π.rank v).val : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast (π.rank v).isLt
      simp only [I, Set.mem_Ioo] at hv
      rcases hv with ⟨hv1, hv2⟩
      constructor
      · nlinarith
      · have : ((π.rank v).val + 1 : ℝ) * ((hi (π.keyClass v) - lo (π.keyClass v)) / N) ≤
            hi (π.keyClass v) - lo (π.keyClass v) := by
          rw [mul_div_assoc', div_le_iff₀ hNp]
          nlinarith [(hbin (π.keyClass v)).2.1]
        linarith
    have hlt_of_rank : ∀ u v, π.rank u < π.rank v → θ u < θ v := by
      intro u v huv
      rcases lt_or_eq_of_le (π.mono huv) with hc | hc
      · linarith [(hin u).2, hbin_ord hc, (hin v).1]
      · have hu := hmem u; have hv := hmem v
        have hNp := hNpos u
        have hstep : 0 < (hi (π.keyClass u) - lo (π.keyClass u)) / (N : ℝ) :=
          div_pos (sub_pos.mpr (hbin _).2.1) hNp
        have hr : ((π.rank u).val : ℝ) + 1 ≤ (π.rank v).val := by exact_mod_cast huv
        simp only [I, Set.mem_Ioo] at hu hv
        rw [← hc] at hv
        rcases hu with ⟨_, hu2⟩; rcases hv with ⟨hv1, _⟩
        nlinarith
    refine permanentOrder_ext (fun u v => ?_) (funext fun v => hbin_cls _ _ (hin v).1 (hin v).2)
    rw [permanentOrderOfKeys_rank_lt_iff]
    constructor
    · intro h
      by_contra hge
      rcases lt_or_eq_of_le (not_lt.mp hge) with hvu | heq
      · have := hlt_of_rank v u hvu
        rcases h with h1 | ⟨h1, _⟩ <;> linarith
      · have := π.rank.injective heq
        subst this
        rcases h with h1 | ⟨_, h1⟩ <;> exact lt_irrefl _ h1
    · intro h; exact Or.inl (hlt_of_rank u v h)
  have hpos : 0 < keyMeasure V (Set.univ.pi I) := by
    dsimp [keyMeasure]
    rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro v _
    refine ne_of_gt ?_
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨v⟩
    set c := π.keyClass v
    set step := (hi c - lo c) / (N : ℝ)
    have hstep : 0 < step := div_pos (sub_pos.mpr (hbin c).2.1) hNp
    have hr0 : (0 : ℝ) ≤ (π.rank v).val := Nat.cast_nonneg _
    have hr1 : ((π.rank v).val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (π.rank v).isLt
    have hIsub : I v ⊆ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      simp only [I, Set.mem_Ioo] at hx
      rcases hx with ⟨hx1, hx2⟩
      have htop : ((π.rank v).val + 1 : ℝ) * step ≤ hi c - lo c := by
        dsimp [step]; rw [mul_div_assoc', div_le_iff₀ hNp]; nlinarith [(hbin c).2.1]
      exact ⟨by nlinarith [(hbin c).1], by linarith [(hbin c).2.2]⟩
    rw [uniformUnitMeasure, ProbabilityTheory.cond, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      inv_one, one_smul, Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hIsub,
      Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  exact ne_of_gt (lt_of_lt_of_le hpos (measure_mono hsub))

private theorem core (hlem51 : S_lem_5_1) : S_clm_5_4_mesh := by
  intro T hT
  have hpart2b :
      ∀ {V : Type} [Fintype V] [DecidableEq V] (γ : ℝ) (i : V)
        (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ),
        d ∈ stdSimplex ℝ V → 0 < d i →
        (∀ π : PermanentOrder V, IsControl (d i) (alg1PredMass d π i) (Z π)) →
        ∀ (q X b s σ : ℝ), q ∈ Set.Icc (0 : ℝ) exposureCap →
          ValidBenchmarkCoeffs b s → IsRelevanceBit σ →
          ∀ (ν : PermanentOrder (WithPhantom V) → Measure ℝ),
            (∀ πExt, IsProbabilityMeasure (ν πExt) ∧ ∀ᵐ v ∂(ν πExt), v ∈ Set.Icc (0 : ℝ) 1) →
            let ν_mesh := fun πExt => Clm54Mesh.meshLotteryMeasure (ν πExt)
            (∀ πExt, IsMeshLaw (ν_mesh πExt) ∧ (∫ v, v ∂(ν_mesh πExt)) = (∫ v, v ∂(ν πExt))) ∧
            (∀ A : WithPhantom V,
              lawRivalExpectedCost T q i ν_mesh A = lawRivalExpectedCost T q i ν A) ∧
            (∀ A B : WithPhantom V,
              lawExpectedLocalScoreWithGamma γ T i d Z q X ν_mesh b s σ A B ≤
                lawExpectedLocalScoreWithGamma γ T i d Z q X ν b s σ A B) ∧
            (∀ B : WithPhantom V,
              lawTestValueWithGamma γ T i d Z q X ν_mesh b s σ B ≤
                lawTestValueWithGamma γ T i d Z q X ν b s σ B) ∧
            (X ∈ Set.Icc (exposureLower q) (exposureUpper q) →
              (∀ πExt, (∫ v, v ∂(ν πExt)) ∈ Set.Icc X (exposureUpper q)) →
              meshTestPassesWithGamma γ T i d Z b s σ →
              lawTestPassesWithGamma γ T i d Z q X ν b s σ) := by
    intro V _ _ γ i d Z hd hdi hZ q X b s σ hq hbs hσ ν hν
    dsimp only
    haveI := isProb_keyMeasureWithPhantom V
    have hmesh : ∀ πExt, IsMeshLaw (Clm54Mesh.meshLotteryMeasure (ν πExt)) ∧
        (∫ v, v ∂(Clm54Mesh.meshLotteryMeasure (ν πExt))) = (∫ v, v ∂(ν πExt)) := by
      intro πExt
      haveI := (hν πExt).1
      exact ⟨isMeshLaw_meshLotteryMeasure _ (hν πExt).2,
        integral_meshLottery_eq_of_affine (hν πExt).2 (fun _ _ => ⟨1, 0, fun v _ => by ring⟩)⟩
    have hold : ∀ A : WithPhantom V,
        lawRivalExpectedCost T q i (fun πExt => Clm54Mesh.meshLotteryMeasure (ν πExt)) A =
          lawRivalExpectedCost T q i ν A := by
      intro A
      unfold lawRivalExpectedCost
      congr 1; funext p; dsimp only
      haveI := (hν (extendedPermanentOrder p.1 p.2)).1
      exact integral_meshLottery_eq_of_affine (hν _).2
        (fun k hk => eval_affine T _ _ q hk)
    have hgain : lawExpectedGain Z (fun πExt => Clm54Mesh.meshLotteryMeasure (ν πExt)) =
        lawExpectedGain Z ν := by
      unfold lawExpectedGain
      congr 1; funext p; dsimp only
      haveI := (hν (extendedPermanentOrder p.1 p.2)).1
      exact integral_meshLottery_eq_of_affine (hν _).2
        (fun k hk => Z_one_sub_affine (hZ _) hk)
    have hm_π : Measurable (fun p : (V → ℝ) × ℝ => permanentOrderOfKeys p.1) :=
      (measurable_permanentOrderOfKeys V).comp measurable_fst
    have hm_πE : Measurable (fun p : (V → ℝ) × ℝ => extendedPermanentOrder p.1 p.2) :=
      (measurable_permanentOrderOfKeys (WithPhantom V)).comp (measurable_extendKeysWithPhantom V)
    have hscore : ∀ A B : WithPhantom V,
        lawExpectedLocalScoreWithGamma γ T i d Z q X
            (fun πExt => Clm54Mesh.meshLotteryMeasure (ν πExt)) b s σ A B ≤
          lawExpectedLocalScoreWithGamma γ T i d Z q X ν b s σ A B := by
      intro A B
      unfold lawExpectedLocalScoreWithGamma
      let tag := fun p : (V → ℝ) × ℝ =>
        (permanentOrderOfKeys p.1, extendedPermanentOrder p.1 p.2,
          rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 A i,
          rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i)
      have htag : Measurable tag :=
        hm_π.prodMk (hm_πE.prodMk
          ((measurable_rivalIndicatorWithPhantom A i).prodMk
            (measurable_rivalIndicatorWithPhantom B i)))
      refine integral_mono
        (integrable_of_comp_finite htag fun t =>
          ∫ v, localScoreWithGamma γ T (t.1.keyClass i) t.2.2.1 t.2.2.2
            (alg1PredMass d t.1 i) (d i) (Z t.1) q X b s σ v
            ∂(Clm54Mesh.meshLotteryMeasure (ν t.2.1)))
        (integrable_of_comp_finite htag fun t =>
          ∫ v, localScoreWithGamma γ T (t.1.keyClass i) t.2.2.1 t.2.2.2
            (alg1PredMass d t.1 i) (d i) (Z t.1) q X b s σ v ∂(ν t.2.1))
        fun p => ?_
      dsimp only
      haveI := (hν (extendedPermanentOrder p.1 p.2)).1
      obtain ⟨hx0, hxt⟩ := predMass_bounds hd (permanentOrderOfKeys p.1) i
      exact integral_meshLottery_le_of_concave (hν _).2
        (continuousOn_localScore _ _ _ _ _ (hZ _) _ _ _ _ _)
        (fun k hk => localScore_concaveOn hT _ _ _ _ hq hx0 hdi hxt (hZ _) hbs hσ hk)
    have hpost : ∀ B : WithPhantom V,
        lawPosteriorExpectedCost T q i d Z ν σ B ≤
          lawPosteriorExpectedCost T q i d Z
            (fun πExt => Clm54Mesh.meshLotteryMeasure (ν πExt)) σ B := by
      intro B
      unfold lawPosteriorExpectedCost; dsimp only
      let tag := fun p : (V → ℝ) × ℝ =>
        (permanentOrderOfKeys p.1, extendedPermanentOrder p.1 p.2,
          rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i)
      have htag : Measurable tag :=
        hm_π.prodMk (hm_πE.prodMk (measurable_rivalIndicatorWithPhantom B i))
      refine integral_mono
        (integrable_of_comp_finite htag fun t =>
          ∫ v, posteriorOp (alg1PredMass d t.1 i) (d i) (Z t.1) σ
            (fun u => T.eval (t.1.keyClass i) t.2.2 (exposureUpdate q (d i) σ) u) v ∂(ν t.2.1))
        (integrable_of_comp_finite htag fun t =>
          ∫ v, posteriorOp (alg1PredMass d t.1 i) (d i) (Z t.1) σ
            (fun u => T.eval (t.1.keyClass i) t.2.2 (exposureUpdate q (d i) σ) u) v
            ∂(Clm54Mesh.meshLotteryMeasure (ν t.2.1)))
        fun p => ?_
      dsimp only
      haveI := (hν (extendedPermanentOrder p.1 p.2)).1
      obtain ⟨hx0, hxt⟩ := predMass_bounds hd (permanentOrderOfKeys p.1) i
      exact integral_meshLottery_ge_of_convex (hν _).2
        (continuousOn_posteriorOp _ _ _ _ (hZ _))
        (fun k hk => posteriorOp_convexOn hT hx0 hdi hxt (hZ _) hσ hq _ _ hk)
    have htv : ∀ B : WithPhantom V,
        lawTestValueWithGamma γ T i d Z q X
            (fun πExt => Clm54Mesh.meshLotteryMeasure (ν πExt)) b s σ B ≤
          lawTestValueWithGamma γ T i d Z q X ν b s σ B := by
      intro B
      unfold lawTestValueWithGamma testValueFromExpWithGamma
      dsimp only
      rw [hgain, show (fun A => lawRivalExpectedCost T q i
          (fun πExt => Clm54Mesh.meshLotteryMeasure (ν πExt)) A) =
          (fun A => lawRivalExpectedCost T q i ν A) from funext hold]
      nlinarith [hpost B, hbs.2.2.1]
    refine ⟨hmesh, hold, hscore, htv, fun hX hmean hmp B hB => ?_⟩
    have h0 := hmp q hq X hX (fun πExt => Clm54Mesh.meshLotteryMeasure (ν πExt))
      (fun πExt => ⟨(hmesh πExt).1, by rw [(hmesh πExt).2]; exact hmean πExt⟩) B hB
    exact le_trans h0 (htv B)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, hpart2b⟩, ?_⟩
  · intro τ eA q _ k hk; exact eval_affine T τ eA q hk
  · intro x t hx ht hxt Z hZ σ hσ k hk
    obtain ⟨aZ, cZ, hZa⟩ := Z_one_sub_affine hZ hk
    refine ⟨⟨aZ, cZ, hZa⟩, ?_, ?_, ?_⟩
    · refine ⟨((1 - (x + t)) - (1 - σ) * aZ) / (1 - x),
        1 - ((1 - (x + t)) + (1 - σ) * cZ) / (1 - x), fun v hv => ?_⟩
      unfold branchCoverage0; dsimp only; rw [hZa v hv]; ring
    · intro _
      refine ⟨(x + t + aZ) / x, 1 - (x + t - cZ) / x, fun v hv => ?_⟩
      unfold branchCoverage1; dsimp only; rw [hZa v hv]; ring
    · intro τ eB q hq; exact posteriorOp_convexOn hT hx ht hxt hZ hσ hq τ eB hk
  · intro γ τ eA eB q hq x t hx ht hxt Z hZ X b s σ hbs hσ k hk
    have hc := localScore_concaveOn (X := X) hT γ τ eA eB hq hx ht hxt hZ hbs hσ hk
    refine ⟨hc, fun v hv => ?_⟩
    dsimp only
    have hlt := meshPoint_lt_succ k
    have hpos : 0 < meshPoint (k + 1) - meshPoint k := sub_pos.mpr hlt
    have hw0 : 0 ≤ (meshPoint (k + 1) - v) / (meshPoint (k + 1) - meshPoint k) :=
      div_nonneg (sub_nonneg.mpr hv.2) hpos.le
    have hw1 : 0 ≤ (v - meshPoint k) / (meshPoint (k + 1) - meshPoint k) :=
      div_nonneg (sub_nonneg.mpr hv.1) hpos.le
    have hw : (meshPoint (k + 1) - v) / (meshPoint (k + 1) - meshPoint k) +
        (v - meshPoint k) / (meshPoint (k + 1) - meshPoint k) = 1 := by field_simp; ring
    have hm : (meshPoint (k + 1) - v) / (meshPoint (k + 1) - meshPoint k) * meshPoint k +
        (v - meshPoint k) / (meshPoint (k + 1) - meshPoint k) * meshPoint (k + 1) = v := by
      field_simp; ring
    obtain ⟨aF, cF, hF⟩ := eval_affine T τ eA q hk
    refine ⟨hw0, hw1, hw, hm, ?_, ?_⟩
    · rw [hF _ ⟨le_rfl, hlt.le⟩, hF _ ⟨hlt.le, le_rfl⟩, hF v hv]; field_simp; ring
    · have h := hc.2 ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hw0 hw1 hw
      simpa [smul_eq_mul, hm] using h
  · intro γ τ eA eB q hq x t hx ht hxt Z hZ X b s σ hbs hσ μ hμ hsupp
    haveI := hμ
    dsimp only
    exact ⟨isMeshLaw_meshLotteryMeasure μ hsupp,
      integral_meshLottery_eq_of_affine hsupp (fun _ _ => ⟨1, 0, fun v _ => by ring⟩),
      integral_meshLottery_eq_of_affine hsupp (fun k hk => eval_affine T τ eA q hk),
      integral_meshLottery_le_of_concave hsupp
        (continuousOn_localScore _ _ _ _ _ hZ _ _ _ _ _)
        (fun k hk => localScore_concaveOn hT _ _ _ _ hq hx ht hxt hZ hbs hσ hk)⟩
  · -- Part (3): bridge `alg1Run n history` to `lawTestPassesWithGamma` via `alg1Run_fact`!
    intro n history i w hw d Z hd hdi hZ γ b s σ hbs hσ hmesh
    set st := alg1Run n history
    letI := st.instMeasurableSpace
    letI := st.isProbabilityMeasure
    obtain ⟨F⟩ : Nonempty (Alg1Fact n st) := alg1Run_fact n history
    letI := F.mC
    letI := F.probC
    haveI := isProb_uniformUnit
    haveI := isProb_keyMeasure (Option (Fin n))
    haveI := isProb_keyMeasureWithPhantom (Option (Fin n))
    let g : PermanentOrder (Option (Fin n)) → F.C → ℝ := fun π c =>
      condProb st.μ (fun ω' => st.record ω' i) (F.recF π c i) {ω' | w ≤ st.value ω' i}
    have hg_eq : ∀ θ c, st.condCoverage i w (F.e (θ, c)) = g (permanentOrderOfKeys θ) c := by
      intro θ c
      simp only [SelectionState.condCoverage, UL.condCoverage, g, F.rec_eq]
    have hg_mem : ∀ π c, g π c ∈ Set.Icc (0 : ℝ) 1 := by
      intro π c
      unfold g condProb
      set S := {ω' : st.Ω | st.record ω' i = F.recF π c i}
      refine ⟨ENNReal.toReal_nonneg, ?_⟩
      by_cases hS : st.μ S = 0
      · simp [ProbabilityTheory.cond, hS]
      · haveI : IsProbabilityMeasure (ProbabilityTheory.cond st.μ S) :=
          ProbabilityTheory.cond_isProbabilityMeasure_of_finite hS (measure_ne_top _ _)
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have hθ_of : ∀ π : PermanentOrder (Option (Fin n)), ∃ θ, permanentOrderOfKeys θ = π := by
      intro π
      by_contra h
      push_neg at h
      have : {θ | permanentOrderOfKeys θ = π} = ∅ := Set.eq_empty_iff_forall_notMem.mpr h
      exact keyMeasure_order_pos π (by simp [this])
    have hg_meas : ∀ π, Measurable (g π) := by
      intro π
      obtain ⟨θ₀, hθ₀⟩ := hθ_of π
      have heq : g π = fun c => st.condCoverage i w (F.e (θ₀, c)) := by
        funext c; rw [hg_eq, hθ₀]
      rw [heq]
      have hcov : Measurable (st.condCoverage i w) :=
        (Measurable.of_discrete (f := fun r =>
          condProb st.μ (fun ω' => st.record ω' i) r {ω' | w ≤ st.value ω' i})).comp (F.meas_rec i)
      exact hcov.comp (F.e.measurable.comp measurable_prodMk_left)
    have hg_fin : ∀ π, (Set.range (g π)).Finite := by
      intro π
      obtain ⟨θ₀, hθ₀⟩ := hθ_of π
      refine ((F.fin_rec i).image (fun r =>
        condProb st.μ (fun ω' => st.record ω' i) r {ω' | w ≤ st.value ω' i})).subset ?_
      rintro _ ⟨c, rfl⟩
      exact ⟨st.record (F.e (θ₀, c)) i, ⟨F.e (θ₀, c), rfl⟩, by simp [g, F.rec_eq, hθ₀]⟩
    let ν₀ : PermanentOrder (Option (Fin n)) → Measure ℝ := fun π => F.μC.map (g π)
    let ν : PermanentOrder (WithPhantom (Option (Fin n))) → Measure ℝ :=
      fun πExt => ν₀ (restrictOrder πExt)
    have hν_prob : ∀ πExt, IsProbabilityMeasure (ν πExt) ∧
        ∀ᵐ v ∂(ν πExt), v ∈ Set.Icc (0 : ℝ) 1 := by
      intro πExt
      refine ⟨Measure.isProbabilityMeasure_map (hg_meas _).aemeasurable, ?_⟩
      exact (ae_map_iff (hg_meas _).aemeasurable measurableSet_Icc).mpr
        (Filter.Eventually.of_forall (hg_mem _))
    have hint_ν₀ : ∀ (π : PermanentOrder (Option (Fin n))) (φ : ℝ → ℝ),
        ∫ v, φ v ∂(ν₀ π) = ∫ c, φ (g π c) ∂F.μC := by
      intro π φ
      classical
      let S := (hg_fin π).toFinset
      let φ' : ℝ → ℝ := fun v => ∑ r ∈ S, if v = r then φ r else 0
      have hφ'_meas : Measurable φ' :=
        Finset.measurable_sum S fun r _ =>
          Measurable.ite (measurableSet_singleton r) measurable_const measurable_const
      have hφ_eq : ∀ c, φ (g π c) = φ' (g π c) := fun c => by
        have hm : g π c ∈ S := (hg_fin π).mem_toFinset.mpr ⟨c, rfl⟩
        simp [φ', hm]
      have hae : φ =ᵐ[ν₀ π] φ' := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (t := (S : Set ℝ)ᶜ) ?_ ?_
        · intro v hv hmem
          apply hv
          have : v ∈ S := hmem
          simp [φ', this]
        · rw [Measure.map_apply (hg_meas π) S.measurableSet.compl]
          have : g π ⁻¹' (S : Set ℝ)ᶜ = ∅ := by
            ext c; simp [S]
          simp [this]
      rw [integral_congr_ae hae, integral_map (hg_meas π).aemeasurable hφ'_meas.aestronglyMeasurable]
      simp_rw [← hφ_eq]
    -- Mean of `ν₀ π` equals `m_π` in Lemma 5.1:
    have hmean_eq : ∀ π : PermanentOrder (Option (Fin n)),
        ∫ v, v ∂(ν₀ π) =
          ∫ ω, st.condCoverage i w ω ∂(ProbabilityTheory.cond st.μ {ω | st.order ω = π}) := by
      intro π
      rw [hint_ν₀]
      set A : Set (Option (Fin n) → ℝ) := {θ | permanentOrderOfKeys θ = π}
      have hAm : MeasurableSet A := measurable_permanentOrderOfKeys _ (measurableSet_singleton π)
      have hApos : keyMeasure (Option (Fin n)) A ≠ 0 := keyMeasure_order_pos π
      have hpre : F.e ⁻¹' {ω | st.order ω = π} = A ×ˢ Set.univ := by
        ext ⟨θ, c⟩; simp [A, F.order_eq]
      have hSmeas : MeasurableSet {ω : st.Ω | st.order ω = π} := by
        have : {ω : st.Ω | st.order ω = π} = F.e.symm ⁻¹' (A ×ˢ Set.univ) := by
          ext ω; simp [A, ← F.order_eq (F.e.symm ω).1 (F.e.symm ω).2]
        rw [this]
        exact F.e.symm.measurable (hAm.prod MeasurableSet.univ)
      rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
      have hμS : st.μ {ω | st.order ω = π} = keyMeasure (Option (Fin n)) A := by
        have h1 := F.mp.measure_preimage hSmeas.nullMeasurableSet
        rw [hpre, Measure.prod_prod, measure_univ, mul_one] at h1
        exact h1.symm
      have himg : F.e '' (A ×ˢ Set.univ) = {ω | st.order ω = π} := by
        rw [← hpre, Set.image_preimage_eq _ F.e.surjective]
      have hsi := F.mp.setIntegral_image_emb F.e.measurableEmbedding
        (st.condCoverage i w) (A ×ˢ Set.univ)
      rw [himg] at hsi
      rw [hsi, hμS, ENNReal.toReal_inv]
      have hset : ∫ q in A ×ˢ (Set.univ : Set F.C), st.condCoverage i w (F.e q)
            ∂((keyMeasure (Option (Fin n))).prod F.μC) =
          (keyMeasure (Option (Fin n)) A).toReal * ∫ c, g π c ∂F.μC := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
        have hcongr : (fun q : (Option (Fin n) → ℝ) × F.C => st.condCoverage i w (F.e q))
            =ᵐ[((keyMeasure (Option (Fin n))).restrict A).prod F.μC] fun q => g π q.2 := by
          rw [Filter.EventuallyEq, ae_iff]
          refine measure_mono_null (t := Aᶜ ×ˢ Set.univ) ?_ ?_
          · rintro ⟨θ, c⟩ hne
            simp only [Set.mem_prod, Set.mem_compl_iff, Set.mem_univ, and_true]
            intro hθ
            apply hne
            rw [hg_eq, hθ]
          · rw [Measure.prod_prod, Measure.restrict_apply hAm.compl, Set.compl_inter_self,
              measure_empty, zero_mul]
        have hg_int : Integrable (fun q : (Option (Fin n) → ℝ) × F.C => g π q.2)
            (((keyMeasure (Option (Fin n))).restrict A).prod F.μC) :=
          Integrable.of_bound ((hg_meas π).comp measurable_snd).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun q => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hg_mem π q.2).1]; exact (hg_mem π q.2).2)
        rw [integral_congr_ae hcongr, integral_prod _ hg_int]
        simp [integral_const, Measure.real, smul_eq_mul]
      rw [hset, ← mul_assoc,
        inv_mul_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hApos, measure_ne_top _ _⟩), one_mul]
    -- General Fubini identity matching `st.withPhantomMeasure` with `keyMeasureWithPhantom` + `ν`:
    have hae_inj : ∀ᵐ p ∂(keyMeasureWithPhantom (Option (Fin n))), Function.Injective p.1 :=
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_injective_keyMeasure _)
    have hbridge : ∀ (B : OfflineWithPhantom n)
        (Ψ : PermanentOrder (Option (Fin n)) → Fin 2 → ℝ → ℝ),
        ∫ p : st.Ω × ℝ,
          Ψ (st.order p.1) (st.rivalIndicator i B p) (st.condCoverage i w p.1)
          ∂st.withPhantomMeasure =
        ∫ p : (Option (Fin n) → ℝ) × ℝ,
          (∫ v : ℝ,
            Ψ (permanentOrderOfKeys p.1)
              (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i) v
            ∂(ν (extendedPermanentOrder p.1 p.2)))
          ∂(keyMeasureWithPhantom (Option (Fin n))) := by
      intro B Ψ
      classical
      let eP : (((Option (Fin n) → ℝ) × F.C) × ℝ) ≃ᵐ st.Ω × ℝ :=
        F.e.prodCongr (MeasurableEquiv.refl ℝ)
      have hmpP : MeasurePreserving eP
          (((keyMeasure (Option (Fin n))).prod F.μC).prod uniformUnitMeasure)
          st.withPhantomMeasure :=
        F.mp.prod (MeasurePreserving.id uniformUnitMeasure)
      rw [← hmpP.integral_comp eP.measurableEmbedding]
      -- Swap `F.C` and `ℝ`: `((Θ × C) × ℝ) ≃ᵐ (Θ × ℝ) × C`
      let eSwap : (((Option (Fin n) → ℝ) × ℝ) × F.C) ≃ᵐ
          (((Option (Fin n) → ℝ) × F.C) × ℝ) :=
        MeasurableEquiv.prodAssoc.trans
          (((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm).trans
            MeasurableEquiv.prodAssoc.symm)
      have hmpSwap : MeasurePreserving eSwap
          ((keyMeasureWithPhantom (Option (Fin n))).prod F.μC)
          (((keyMeasure (Option (Fin n))).prod F.μC).prod uniformUnitMeasure) :=
        (measurePreserving_prodAssoc (keyMeasure (Option (Fin n))) F.μC uniformUnitMeasure).symm.comp
          (((MeasurePreserving.id _).prod Measure.measurePreserving_swap).comp
            (measurePreserving_prodAssoc (keyMeasure (Option (Fin n))) uniformUnitMeasure F.μC))
      rw [← hmpSwap.integral_comp eSwap.measurableEmbedding]
      have hfun : ∀ (q : ((Option (Fin n) → ℝ) × ℝ) × F.C),
          Ψ (st.order (eP (eSwap q)).1) (st.rivalIndicator i B (eP (eSwap q)))
            (st.condCoverage i w (eP (eSwap q)).1) =
          Ψ (permanentOrderOfKeys q.1.1)
            (rivalIndicatorWithPhantom (permanentOrderOfKeys q.1.1) q.1.1 q.1.2 B i)
            (g (permanentOrderOfKeys q.1.1) q.2) := by
        rintro ⟨⟨θ, θph⟩, c⟩
        change Ψ (st.order (F.e (θ, c))) (st.rivalIndicator i B (F.e (θ, c), θph))
          (st.condCoverage i w (F.e (θ, c))) = _
        simp only [F.order_eq, hg_eq, SelectionState.rivalIndicator, rivalIndicatorWithPhantom,
          F.keys_eq]
      simp_rw [hfun]
      -- Integrability: integrand factors through a finite discrete type!
      let Rfin : Finset ℝ :=
        Finset.univ.biUnion fun π : PermanentOrder (Option (Fin n)) => (hg_fin π).toFinset
      have hRmem : ∀ π c, g π c ∈ Rfin := fun π c =>
        Finset.mem_biUnion.mpr ⟨π, Finset.mem_univ _, (hg_fin π).mem_toFinset.mpr ⟨c, rfl⟩⟩
      let tag : ((Option (Fin n) → ℝ) × ℝ) × F.C →
          PermanentOrder (Option (Fin n)) × Fin 2 × {r : ℝ // r ∈ Rfin} :=
        fun q => (permanentOrderOfKeys q.1.1,
          rivalIndicatorWithPhantom (permanentOrderOfKeys q.1.1) q.1.1 q.1.2 B i,
          ⟨g (permanentOrderOfKeys q.1.1) q.2, hRmem _ _⟩)
      have hg_joint : Measurable (fun q : ((Option (Fin n) → ℝ) × ℝ) × F.C =>
          g (permanentOrderOfKeys q.1.1) q.2) := by
        have heq : (fun q : ((Option (Fin n) → ℝ) × ℝ) × F.C =>
            g (permanentOrderOfKeys q.1.1) q.2) =
            fun q => ∑ π : PermanentOrder (Option (Fin n)),
              if permanentOrderOfKeys q.1.1 = π then g π q.2 else 0 := by
          funext q; simp
        rw [heq]
        refine Finset.measurable_sum _ fun π _ => ?_
        exact Measurable.ite
          (((measurable_permanentOrderOfKeys _).comp (measurable_fst.comp measurable_fst))
            (measurableSet_singleton π))
          ((hg_meas π).comp measurable_snd) measurable_const
      haveI : DiscreteMeasurableSpace {r : ℝ // r ∈ Rfin} :=
        ⟨fun s => (Set.toFinite s).measurableSet⟩
      have htag : Measurable tag :=
        ((measurable_permanentOrderOfKeys _).comp (measurable_fst.comp measurable_fst)).prodMk
          (((measurable_rivalIndicatorWithPhantom B i).comp measurable_fst).prodMk
            hg_joint.subtype_mk)
      have hint : Integrable (fun q : ((Option (Fin n) → ℝ) × ℝ) × F.C =>
          Ψ (permanentOrderOfKeys q.1.1)
            (rivalIndicatorWithPhantom (permanentOrderOfKeys q.1.1) q.1.1 q.1.2 B i)
            (g (permanentOrderOfKeys q.1.1) q.2))
          ((keyMeasureWithPhantom (Option (Fin n))).prod F.μC) :=
        integrable_of_comp_finite htag (fun t => Ψ t.1 t.2.1 t.2.2.1)
      rw [integral_prod _ hint]
      refine integral_congr_ae ?_
      filter_upwards [hae_inj] with p hp
      dsimp only [ν]
      rw [restrictOrder_extended hp p.2, hint_ν₀]
    have hgain_eq : stateExpectedGain st i w Z = lawExpectedGain Z ν := by
      have h1 := hbridge .phantom (fun π _ v => Z π (1 - v))
      have hlhs : ∫ p : st.Ω × ℝ, Z (st.order p.1) (1 - st.condCoverage i w p.1)
          ∂st.withPhantomMeasure = stateExpectedGain st i w Z := by
        unfold stateExpectedGain SelectionState.withPhantomMeasure
        haveI : Finite (StepRecord n) := Finite.of_equiv _ (StepRecord.equivProd n).symm
        haveI : Countable (VertexRecord n) := Countable.of_equiv _ (VertexRecord.equivProd n).symm
        haveI : DiscreteMeasurableSpace (PermanentOrder (Option (Fin n)) × VertexRecord n) :=
          ⟨fun s => s.to_countable.measurableSet⟩
        have hmo : Measurable st.order := by
          have : st.order = (fun q : (Option (Fin n) → ℝ) × F.C => permanentOrderOfKeys q.1) ∘
              F.e.symm := by
            funext ω; simpa using F.order_eq (F.e.symm ω).1 (F.e.symm ω).2
          rw [this]
          exact ((measurable_permanentOrderOfKeys _).comp measurable_fst).comp F.e.symm.measurable
        have hφ : Measurable (fun ω : st.Ω => Z (st.order ω) (1 - st.condCoverage i w ω)) :=
          (Measurable.of_discrete (f := fun t : PermanentOrder (Option (Fin n)) × VertexRecord n =>
            Z t.1 (1 - condProb st.μ (fun ω' => st.record ω' i) t.2
              {ω' | w ≤ st.value ω' i}))).comp (hmo.prodMk (F.meas_rec i))
        have hmp := measurePreserving_fst (μ := st.μ) (ν := uniformUnitMeasure)
        rw [← integral_map measurable_fst.aemeasurable hφ.aestronglyMeasurable, hmp.map_eq]
      exact hlhs.symm.trans h1
    set q := exposure history i w
    set X := indepCoverage history i w
    have hold_eq : ∀ A : OfflineWithPhantom n,
        rivalExpectedCost T st q i w A = lawRivalExpectedCost T q i ν A :=
      fun A => hbridge A (fun π e v => T.eval (π.keyClass i) e q v)
    have hpost_eq : ∀ B : OfflineWithPhantom n,
        statePosteriorExpectedCost T st q i w d Z σ B =
          lawPosteriorExpectedCost T q i d Z ν σ B :=
      fun B => hbridge B (fun π e v =>
        posteriorOp (alg1PredMass d π i) (d i) (Z π) σ
          (fun u => T.eval (π.keyClass i) e (exposureUpdate q (d i) σ) u) v)
    have hq_mem : q ∈ Set.Icc (0 : ℝ) exposureCap := by
      refine ⟨le_min (by norm_num [exposureCap]) ?_, min_le_left _ _⟩
      refine List.sum_nonneg fun t ht => ?_
      simp only [relevantSelectionProbs, List.mem_filterMap] at ht
      rcases ht with ⟨p, _, hp⟩
      split_ifs at hp with hcond
      · simp only [Option.some.injEq] at hp; linarith [hcond.2]
    obtain ⟨hℓX, hm_bounds⟩ := hlem51 n history i w hw
    have hmean_mem : ∀ πExt, (∫ v, v ∂(ν πExt)) ∈ Set.Icc X (exposureUpper q) := by
      intro πExt
      dsimp only [ν]
      rw [hmean_eq]
      exact hm_bounds (restrictOrder πExt)
    have hX_mem : X ∈ Set.Icc (exposureLower q) (exposureUpper q) := by
      obtain ⟨π₀⟩ := (inferInstance : Nonempty (PermanentOrder (Option (Fin n))))
      have h0 := hm_bounds π₀
      exact ⟨hℓX, le_trans h0.1 h0.2⟩
    have hlaw := (hpart2b γ i d Z hd hdi hZ q X b s σ hq_mem hbs hσ ν hν_prob).2.2.2.2
      hX_mem hmean_mem hmesh
    intro B hB
    have hB0 := hlaw B hB
    unfold stateTestValueWithGamma
    unfold lawTestValueWithGamma at hB0
    rwa [hgain_eq, funext hold_eq, funext hpost_eq]

end Proof_clm_5_4_mesh

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_5_4_mesh (h_lem_4_2 : S_lem_4_2) (h_lem_5_1 : S_lem_5_1) : S_clm_5_4_mesh := by
  let _ := h_lem_4_2
  exact Proof_clm_5_4_mesh.core h_lem_5_1

end UL
