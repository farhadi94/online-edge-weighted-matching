import Mathlib
import UL.Stmt.clm_5_3_automatic
import UL.Stmt.lem_4_2
import UL.Stmt.lem_5_1
import UL.Stmt.rem_5_5
set_option autoImplicit false

namespace UL.Proof_clm_5_3_automatic

open UL MeasureTheory

lemma exposureCap_eq_maxExposure : exposureCap = maxExposure := by
  norm_num [exposureCap, maxExposure, maxExposureQ, exposureKnotsQ]

lemma isProb_uniformUnit : IsProbabilityMeasure uniformUnitMeasure := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · simp [Real.volume_Icc]
  · simp [Real.volume_Icc]

lemma isProb_keyMeasure (V : Type*) [Fintype V] : IsProbabilityMeasure (keyMeasure V) := by
  haveI := isProb_uniformUnit
  unfold keyMeasure
  infer_instance

lemma isProb_keyMeasureWithPhantom (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasureWithPhantom V) := by
  haveI := isProb_uniformUnit
  haveI := isProb_keyMeasure V
  unfold keyMeasureWithPhantom
  infer_instance

lemma isProb_withPhantomMeasure {n : ℕ} (st : SelectionState n) :
    letI := st.instMeasurableSpace
    IsProbabilityMeasure st.withPhantomMeasure := by
  letI := st.instMeasurableSpace
  haveI := st.isProbabilityMeasure
  haveI := isProb_uniformUnit
  unfold SelectionState.withPhantomMeasure
  infer_instance

lemma continuous_meshInterp (f : ℕ → ℝ) : Continuous (meshInterp f) := by
  unfold meshInterp
  refine continuous_finset_sum _ fun k _ => ?_
  fun_prop

lemma continuous_eval (T : CostTable) (τ : Fin 4) (e : Fin 2) (q : ℝ) :
    Continuous (fun v => T.eval τ e q v) := by
  unfold CostTable.eval exposureInterp
  have hk : ∀ j : Fin 12, Continuous (fun v => T.evalAtKnot τ e j v) :=
    fun j => continuous_meshInterp _
  split_ifs
  · exact hk 0
  · exact hk 11
  · refine continuous_finset_sum _ fun j _ => ?_
    split_ifs
    · exact (continuous_const.mul (hk j.castSucc)).add (continuous_const.mul (hk j.succ))
    · exact continuous_const

lemma meshPoint_mem_Icc {k : ℕ} (hk : k ≤ meshN) : meshPoint k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold meshPoint meshN at *
  constructor
  · positivity
  · rw [div_le_one (by norm_num)]
    exact_mod_cast hk

lemma meshPoints_subset_Icc : meshPoints ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro v ⟨k, hk, rfl⟩
  exact meshPoint_mem_Icc hk

/-- Every control `Z` for `(t, x)` satisfies `t * r ≤ Z r ≤ min t ((x + t) * r)` on `[0, 1]`. -/
lemma isControl_bounds {t x : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z) :
    ∀ r ∈ Set.Icc (0 : ℝ) 1, t * r ≤ Z r ∧ Z r ≤ t ∧ Z r ≤ (x + t) * r := by
  rcases hZ with ⟨⟨_, hlin⟩, hZ0, hZ1, hderiv, hlow⟩
  have hseg : ∀ k < meshN, ∀ r₁ ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)),
      ∀ r₂ ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)), r₁ ≤ r₂ →
        0 ≤ Z r₂ - Z r₁ ∧ Z r₂ - Z r₁ ≤ (x + t) * (r₂ - r₁) := by
    intro k hk r₁ hr₁ r₂ hr₂ h12
    obtain ⟨a, b, hab⟩ := hlin k hk
    have hlt : meshPoint k < meshPoint (k + 1) := by
      unfold meshPoint meshN
      push_cast
      linarith
    let m : ℝ := (meshPoint k + meshPoint (k + 1)) / 2
    have hm : m ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1)) := by
      dsimp [m]; constructor <;> linarith
    have hev : Z =ᶠ[nhds m] fun r => a * r + b := by
      filter_upwards [isOpen_Ioo.mem_nhds hm] with r hr
      exact hab r ⟨hr.1.le, hr.2.le⟩
    have hdm : deriv Z m = a := by
      rw [hev.deriv_eq]
      have hd : HasDerivAt (fun r : ℝ => a * r + b) a m := by
        simpa using ((hasDerivAt_id m).const_mul a).add_const b
      exact hd.deriv
    have ha := hderiv k hk m hm
    rw [hdm] at ha
    rw [hab r₁ hr₁, hab r₂ hr₂]
    constructor <;> nlinarith
  have hknot_lo : ∀ k ≤ meshN, Z (meshPoint k) ≤ (x + t) * meshPoint k := by
    intro k hk
    induction k with
    | zero =>
      have : meshPoint 0 = 0 := by simp [meshPoint]
      rw [this, hZ0, mul_zero]
    | succ k ih =>
      have hk' : k < meshN := hk
      have hlt : meshPoint k ≤ meshPoint (k + 1) := by
        unfold meshPoint meshN; push_cast; linarith
      have hs := (hseg k hk' (meshPoint k) ⟨le_rfl, hlt⟩ (meshPoint (k + 1)) ⟨hlt, le_rfl⟩ hlt).2
      have hih := ih (Nat.le_of_lt hk')
      linarith
  have hknot_hi : ∀ m ≤ meshN, Z (meshPoint (meshN - m)) ≤ t := by
    intro m hm
    induction m with
    | zero =>
      have : meshPoint meshN = 1 := by norm_num [meshPoint, meshN]
      simp [this, hZ1]
    | succ m ih =>
      have hk : meshN - (m + 1) < meshN := by omega
      have hsucc : meshN - (m + 1) + 1 = meshN - m := by omega
      have hlt : meshPoint (meshN - (m + 1)) ≤ meshPoint (meshN - (m + 1) + 1) := by
        unfold meshPoint meshN; push_cast; linarith
      have hs := (hseg _ hk _ ⟨le_rfl, hlt⟩ _ ⟨hlt, le_rfl⟩ hlt).1
      rw [hsucc] at hs
      have hih := ih (by omega)
      linarith
  intro r hr
  refine ⟨hlow r hr, ?_⟩
  by_cases hr1 : r = 1
  · subst hr1
    rw [hZ1]
    refine ⟨le_rfl, ?_⟩
    have := hknot_lo meshN le_rfl
    have hm1 : meshPoint meshN = 1 := by norm_num [meshPoint, meshN]
    simpa [hm1, hZ1] using this
  · have hrlt : r < 1 := lt_of_le_of_ne hr.2 hr1
    let k : ℕ := Nat.floor ((meshN : ℝ) * r)
    have hNr0 : 0 ≤ (meshN : ℝ) * r := mul_nonneg (by positivity) hr.1
    have hNrlt : (meshN : ℝ) * r < (meshN : ℝ) := by
      have : (0 : ℝ) < meshN := by norm_num [meshN]
      nlinarith
    have hk : k < meshN := Nat.floor_lt hNr0 |>.mpr hNrlt
    have hrk : r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)) := by
      have hNpos : (0 : ℝ) < meshN := by norm_num [meshN]
      constructor
      · rw [meshPoint, div_le_iff₀ hNpos]
        linarith [Nat.floor_le hNr0]
      · rw [meshPoint, le_div_iff₀ hNpos]
        push_cast
        linarith [Nat.lt_floor_add_one ((meshN : ℝ) * r)]
    have hlt : meshPoint k ≤ meshPoint (k + 1) := hrk.1.trans hrk.2
    have hs1 := (hseg k hk (meshPoint k) ⟨le_rfl, hlt⟩ r hrk hrk.1).2
    have hs2 := (hseg k hk r hrk (meshPoint (k + 1)) ⟨hlt, le_rfl⟩ hrk.2).1
    have hlo := hknot_lo k hk.le
    have hhi := hknot_hi (meshN - (k + 1)) (by omega)
    have hidx : meshN - (meshN - (k + 1)) = k + 1 := by omega
    rw [hidx] at hhi
    exact ⟨by linarith, by linarith⟩

lemma clause3_pointwise {T : CostTable} (hT : T.Valid)
    {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hxt : x + t ≤ 1)
    {Z : ℝ → ℝ} (hZ : IsControl t x Z) :
    (x = 0 → ∀ r ∈ Set.Icc (0 : ℝ) 1, Z r = t * r) ∧
    (∀ v ∈ Set.Icc (0 : ℝ) 1,
      (x = 0 → branchCoverage0 x t Z 0 v = v) ∧
      (0 < x → branchCoverage1 x t Z v ∈ Set.Icc (0 : ℝ) 1) ∧
      branchCoverage0 x t Z 0 v ∈ Set.Icc (0 : ℝ) 1 ∧
      posteriorOp x t Z 0 id v = v ∧
      (∀ (G : ℝ → ℝ) (aNew : ℝ), (∀ u ∈ Set.Icc (0 : ℝ) 1, aNew * u ≤ G u) →
        aNew * v ≤ posteriorOp x t Z 0 G v) ∧
      (∀ (τ : Fin 4) (eB : Fin 2) (qNew : ℝ), qNew ∈ Set.Icc (0 : ℝ) maxExposure →
        T.evalBaseline qNew * v ≤ posteriorOp x t Z 0 (T.eval τ eB qNew) v)) := by
  have hb := isControl_bounds hZ
  have hx0Z : x = 0 → ∀ r ∈ Set.Icc (0 : ℝ) 1, Z r = t * r := by
    intro hx0 r hr
    have ⟨h1, _, h3⟩ := hb r hr
    rw [hx0, zero_add] at h3
    linarith
  refine ⟨hx0Z, fun v hv => ?_⟩
  have hr : 1 - v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have ⟨hZlo, hZt, hZy⟩ := hb (1 - v) hr
  have h1x : 0 < 1 - x := by linarith
  have hv0_x0 : x = 0 → branchCoverage0 x t Z 0 v = v := by
    intro hx0
    simp only [branchCoverage0, hx0, zero_add, sub_zero, one_mul, div_one]
    rw [hx0Z hx0 (1 - v) hr]
    ring
  have hv1_mem : 0 < x → branchCoverage1 x t Z v ∈ Set.Icc (0 : ℝ) 1 := by
    intro hxp
    simp only [branchCoverage1, Set.mem_Icc]
    constructor
    · rw [sub_nonneg, div_le_one hxp]; nlinarith [hr.2]
    · rw [sub_le_self_iff]; exact div_nonneg (by linarith) hxp.le
  have hv0_mem : branchCoverage0 x t Z 0 v ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [branchCoverage0, sub_zero, one_mul, Set.mem_Icc]
    constructor
    · rw [sub_nonneg, div_le_one h1x]; nlinarith [hr.2]
    · rw [sub_le_self_iff]; apply div_nonneg _ h1x.le; nlinarith [hr.1]
  have hmean : posteriorOp x t Z 0 id v = v := by
    rcases eq_or_lt_of_le hx with rfl | hxp
    · simp [posteriorOp, hv0_x0 rfl]
    · simp only [posteriorOp, id_eq, branchCoverage1, branchCoverage0, sub_zero, one_mul]
      have hxne : x ≠ 0 := hxp.ne'
      have h1xne : 1 - x ≠ 0 := h1x.ne'
      field_simp
      ring
  have hG : ∀ (G : ℝ → ℝ) (aNew : ℝ), (∀ u ∈ Set.Icc (0 : ℝ) 1, aNew * u ≤ G u) →
      aNew * v ≤ posteriorOp x t Z 0 G v := by
    intro G aNew hGle
    rcases eq_or_lt_of_le hx with rfl | hxp
    · simp only [posteriorOp, zero_mul, zero_add, sub_zero, one_mul, hv0_x0 rfl]
      exact hGle v hv
    · have h1 := hGle _ (hv1_mem hxp)
      have h0 := hGle _ hv0_mem
      have hm : x * branchCoverage1 x t Z v + (1 - x) * branchCoverage0 x t Z 0 v = v := hmean
      simp only [posteriorOp]
      calc aNew * v
          = aNew * (x * branchCoverage1 x t Z v + (1 - x) * branchCoverage0 x t Z 0 v) :=
            congrArg (aNew * ·) hm.symm
        _ = x * (aNew * branchCoverage1 x t Z v) +
              (1 - x) * (aNew * branchCoverage0 x t Z 0 v) := by ring
        _ ≤ x * G (branchCoverage1 x t Z v) +
              (1 - x) * G (branchCoverage0 x t Z 0 v) := by
            exact add_le_add (mul_le_mul_of_nonneg_left h1 hxp.le)
              (mul_le_mul_of_nonneg_left h0 h1x.le)
  refine ⟨hv0_x0, hv1_mem, hv0_mem, hmean, hG, fun τ eB qNew hqNew => ?_⟩
  exact hG _ _ fun u hu => ((hT.2.2 τ eB qNew hqNew).1 u hu).2.1

lemma posteriorOp_eval_mem_Icc {T : CostTable} (hT : T.Valid)
    {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hxt : x + t ≤ 1)
    {Z : ℝ → ℝ} (hZ : IsControl t x Z)
    (τ : Fin 4) (eB : Fin 2) {qNew : ℝ} (hqNew : qNew ∈ Set.Icc (0 : ℝ) maxExposure)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    posteriorOp x t Z 0 (T.eval τ eB qNew) v ∈ Set.Icc (0 : ℝ) 1 := by
  have hc := (clause3_pointwise hT ht hx hxt hZ).2 v hv
  have h0 := (hT.2.2 τ eB qNew hqNew).1 _ hc.2.2.1
  have h0_nn : 0 ≤ T.eval τ eB qNew (branchCoverage0 x t Z 0 v) := h0.1.trans h0.2.1
  rcases eq_or_lt_of_le hx with rfl | hxp
  · simp only [posteriorOp, zero_mul, zero_add, sub_zero, one_mul]
    exact ⟨h0_nn, h0.2.2⟩
  · have h1 := (hT.2.2 τ eB qNew hqNew).1 _ (hc.2.1 hxp)
    have h1_nn : 0 ≤ T.eval τ eB qNew (branchCoverage1 x t Z v) := h1.1.trans h1.2.1
    simp only [posteriorOp, Set.mem_Icc]
    constructor <;> nlinarith [h0.2.2, h1.2.2]

lemma continuousOn_posteriorOp_eval (T : CostTable) (τ : Fin 4) (eB : Fin 2)
    (qNew x t : ℝ) {Z : ℝ → ℝ} (hZ : ContinuousOn Z (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun v => posteriorOp x t Z 0 (T.eval τ eB qNew) v) (Set.Icc (0 : ℝ) 1) := by
  have hZ1 : ContinuousOn (fun v : ℝ => Z (1 - v)) (Set.Icc (0 : ℝ) 1) :=
    hZ.comp (continuous_const.sub continuous_id).continuousOn fun v hv =>
      ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hb1 : ContinuousOn (fun v => branchCoverage1 x t Z v) (Set.Icc (0 : ℝ) 1) := by
    unfold branchCoverage1
    exact continuousOn_const.sub
      (((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).sub hZ1).div_const x)
  have hb0 : ContinuousOn (fun v => branchCoverage0 x t Z 0 v) (Set.Icc (0 : ℝ) 1) := by
    unfold branchCoverage0
    exact continuousOn_const.sub
      (((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).add
        (continuousOn_const.mul hZ1)).div_const (1 - x))
  have hev := continuous_eval T τ eB qNew
  unfold posteriorOp
  exact (continuousOn_const.mul (hev.comp_continuousOn hb1)).add
    (continuousOn_const.mul (hev.comp_continuousOn hb0))

lemma predMass_bounds {V : Type*} [Fintype V] {d : V → ℝ}
    (hd : d ∈ stdSimplex ℝ V) (π : PermanentOrder V) (i : V) :
    0 ≤ alg1PredMass d π i ∧ alg1PredMass d π i + d i ≤ 1 := by
  classical
  constructor
  · refine Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact hd.1 j
    · exact le_rfl
  · have hsum : alg1PredMass d π i + d i ≤ ∑ j : V, d j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_comm]
      refine add_le_add le_rfl ?_
      unfold alg1PredMass
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [lt_self_iff_false, ↓reduceIte, zero_add]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · exact le_rfl
      · exact hd.1 j
    linarith [hd.2]

lemma testValueFromExp_affine_s {Rival : Type*} (γ : ℝ) (T : CostTable)
    (rivals : Finset Rival) (hr : rivals.Nonempty)
    (q X t b s σ expGain : ℝ) (expOld expNew : Rival → ℝ) (B : Rival)
    (hbs : ValidBenchmarkCoeffs b s)
    (h0 : 0 ≤ testValueFromExpWithGamma γ T rivals hr q X t b 0 σ expGain expOld expNew B)
    (h1 : 0 ≤ testValueFromExpWithGamma γ T rivals hr q X t b (1 - b) σ expGain expOld expNew B) :
    0 ≤ testValueFromExpWithGamma γ T rivals hr q X t b s σ expGain expOld expNew B := by
  rcases hbs with ⟨_, hb1, hs0, hs1⟩
  by_cases hbeq : b = 1
  · have hseq : s = 0 := by linarith
    rwa [hseq]
  · have hpos : 0 < 1 - b := by linarith [lt_of_le_of_ne hb1 hbeq]
    simp only [testValueFromExpWithGamma] at h0 h1 ⊢
    set C0 := σ * (expGain - γ * b)
    set C1 := rivals.sup' hr expOld - T.evalBaseline q * X
    set C2 := expNew B - T.evalBaseline (exposureUpdate q t σ) * indepCoverageUpdate X t σ
    have hcomb : (1 - b) * (C0 + (b + s) * C1 - s * C2) =
        (1 - b - s) * (C0 + (b + 0) * C1 - 0 * C2) +
        s * (C0 + (b + (1 - b)) * C1 - (1 - b) * C2) := by ring
    have hnn : 0 ≤ (1 - b) * (C0 + (b + s) * C1 - s * C2) := by
      rw [hcomb]
      exact add_nonneg (mul_nonneg (by linarith) h0) (mul_nonneg hs0 h1)
    nlinarith

lemma testValueFromExp_unmarked_cont_deriv {Rival : Type*} (γ : ℝ) (T : CostTable)
    (rivals : Finset Rival) (hr : rivals.Nonempty)
    (q X t expGain : ℝ) (expOld expNew : Rival → ℝ) (B : Rival) (b : ℝ) :
    HasDerivAt
      (fun bVal => testValueFromExpWithGamma γ T rivals hr q X t bVal (1 - bVal) 0
        expGain expOld expNew B)
      (expNew B - T.evalBaseline (exposureUpdate q t 0) * indepCoverageUpdate X t 0) b := by
  set C1 := rivals.sup' hr expOld - T.evalBaseline q * X
  set C2 := expNew B - T.evalBaseline (exposureUpdate q t 0) * indepCoverageUpdate X t 0
  have hfun : (fun bVal => testValueFromExpWithGamma γ T rivals hr q X t bVal (1 - bVal) 0
      expGain expOld expNew B) = fun bVal => (C1 - C2) + bVal * C2 := by
    ext bVal
    simp only [testValueFromExpWithGamma, C1, C2]
    ring
  rw [hfun]
  have hd := ((hasDerivAt_id b).mul_const C2).const_add (C1 - C2)
  simpa only [one_mul, id_eq] using hd

/-! #### Measurability of `permanentOrderOfKeys` and `alg1Run` -/

lemma measurable_keyClassOfKey : Measurable keyClassOfKey := by
  unfold keyClassOfKey
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const

lemma measurable_permanentOrderOfKeys {V : Type*} [Fintype V] :
    Measurable (permanentOrderOfKeys (V := V)) := by
  classical
  refine measurable_to_countable' fun π => ?_
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hchar : {θ : V → ℝ | permanentOrderOfKeys θ = π} =
      (⋂ i : V, {θ : V → ℝ | keyClassOfKey (θ i) = π.keyClass i}) ∩
      (⋂ j : V, ⋂ i : V,
        if π.rank j < π.rank i then
          {θ : V → ℝ | θ j < θ i ∨ (θ j = θ i ∧ e₀ j < e₀ i)}
        else Set.univ) := by
    ext θ
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    let f : V → Lex (ℝ × Fin (Fintype.card V)) := fun v => toLex (θ v, e₀ v)
    have h_inj : Function.Injective f := fun a b hab => by
      have h1 : (θ a, e₀ a) = (θ b, e₀ b) := ofLex.injective hab
      exact e₀.injective (Prod.ext_iff.mp h1).2
    letI : LinearOrder V := LinearOrder.lift' f h_inj
    let iso : Fin (Fintype.card V) ≃o V := monoEquivOfFin V rfl
    constructor
    · intro h
      have hkc : keyClassOfKeys θ = π.keyClass := congrArg PermanentOrder.keyClass h
      have hrk : iso.toEquiv.symm = π.rank := congrArg PermanentOrder.rank h
      refine ⟨fun i => congrFun hkc i, fun j i => ?_⟩
      split_ifs with hij
      · have hlt : j < i := by
          have := iso.strictMono
            (by simpa [hrk] using hij : iso.toEquiv.symm j < iso.toEquiv.symm i)
          simpa using this
        change f j < f i at hlt
        exact Prod.Lex.lt_iff.mp hlt
      · trivial
    · rintro ⟨hkc, hord⟩
      have hmono : StrictMono (π.rank.symm : Fin (Fintype.card V) → V) := by
        intro a b hab
        have hlt_rk : π.rank (π.rank.symm a) < π.rank (π.rank.symm b) := by simpa using hab
        have hlex := hord (π.rank.symm a) (π.rank.symm b)
        rw [if_pos hlt_rk] at hlex
        change f (π.rank.symm a) < f (π.rank.symm b)
        exact Prod.Lex.lt_iff.mpr hlex
      let πiso : Fin (Fintype.card V) ≃o V :=
        { toEquiv := π.rank.symm, map_rel_iff' := fun {a b} => hmono.le_iff_le }
      have hiso_eq : πiso = iso := Subsingleton.elim _ _
      have hrk_eq : iso.toEquiv.symm = π.rank := by
        refine Equiv.ext fun v => ?_
        have h1 : iso.symm v = πiso.symm v := by rw [hiso_eq]
        change iso.symm v = π.rank v
        rw [h1]
        exact πiso.symm_apply_eq.mpr (by simp [πiso])
      have hkc_eq : keyClassOfKeys θ = π.keyClass := funext hkc
      cases π
      change ({ rank := iso.toEquiv.symm, keyClass := keyClassOfKeys θ, mono := _ } :
        PermanentOrder V) = _
      congr 1
  change MeasurableSet {θ : V → ℝ | permanentOrderOfKeys θ = π}
  rw [hchar]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun i =>
      (measurable_keyClassOfKey.comp (measurable_pi_apply i)) (MeasurableSet.singleton _)
  · refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun i => ?_
    split_ifs
    · exact (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)).union
        ((measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)).inter
          (MeasurableSet.const _))
    · exact MeasurableSet.univ

lemma measurable_extendedPermanentOrder {V : Type*} [Fintype V] :
    Measurable (fun p : (V → ℝ) × ℝ => extendedPermanentOrder p.1 p.2) := by
  refine measurable_permanentOrderOfKeys.comp (measurable_pi_lambda _ fun w => ?_)
  cases w with
  | base v => exact (measurable_pi_apply v).comp measurable_fst
  | phantom => exact measurable_snd

lemma measurable_rivalIndicatorWithPhantom {V : Type*} [Fintype V]
    (B : WithPhantom V) (i : V) :
    Measurable (fun p : (V → ℝ) × ℝ =>
      rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i) := by
  unfold rivalIndicatorWithPhantom
  cases B with
  | base j =>
    simp only [rivalPrecedes]
    exact Measurable.ite
      ((measurable_permanentOrderOfKeys.comp measurable_fst)
        (show MeasurableSet {π : PermanentOrder V | π.precedes j i} from trivial))
      measurable_const measurable_const
  | phantom =>
    simp only [rivalPrecedes]
    exact Measurable.ite
      (measurableSet_lt measurable_snd ((measurable_pi_apply i).comp measurable_fst))
      measurable_const measurable_const

lemma integrable_of_finite_comp {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Finite α] (μ : Measure Ω) [IsFiniteMeasure μ]
    {g : Ω → α} (hg : Measurable g) (φ : α → ℝ) :
    Integrable (fun ω => φ (g ω)) μ := by
  classical
  haveI : Fintype α := Fintype.ofFinite α
  have hm : Measurable (fun ω => φ (g ω)) := (Measurable.of_discrete).comp hg
  let C : ℝ := ∑ a : α, ‖φ a‖
  refine Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall fun ω => ?_)
  exact Finset.single_le_sum (fun a _ => norm_nonneg (φ a)) (Finset.mem_univ (g ω))

lemma integrable_of_continuousOn_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ v ∂μ, v ∈ Set.Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    Integrable f μ := by
  have h := hf.integrableOn_compact (μ := μ) isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hsupp] at h

structure StateMeas {n : ℕ} (st : SelectionState n) : Prop where
  keys : @Measurable _ _ st.instMeasurableSpace _ st.keys
  order : @Measurable _ _ st.instMeasurableSpace _ st.order
  value : ∀ i, @Measurable _ _ st.instMeasurableSpace _ (fun ω => st.value ω i)
  record : ∀ i, @Measurable _ _ st.instMeasurableSpace _ (fun ω => st.record ω i)
  value_fin : ∀ i, ∃ S : Finset ℝ, ∀ ω, st.value ω i ∈ S

lemma alg1Run_meas (n : ℕ) (history : List (Arrival n × SelectionAction n)) :
    StateMeas (alg1Run n history) := by
  have hstep : ∀ (st : SelectionState n) (a : Arrival n) (act : SelectionAction n),
      StateMeas st → StateMeas (alg1Step st a act) := by
    intro st a act ih
    letI := st.instMeasurableSpace
    have hχ : ∀ j : Option (Fin n),
        Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
          alg1EntryBit st act q.1 q.2.1 q.2.2 j) := fun j => by
      by_cases hd : 0 < act.d j
      · simp only [alg1EntryBit, hd, ↓reduceIte]
        obtain ⟨S, hS⟩ := ih.value_fin j
        have hcp : ∀ (P : ℝ → ℝ → Prop),
            Measurable (fun ω : st.Ω =>
              condProb st.μ (fun ω' => st.record ω' j) (st.record ω j)
                {ω' | P (st.value ω' j) (st.value ω j)}) := fun P => by
          have heq : (fun ω : st.Ω =>
              condProb st.μ (fun ω' => st.record ω' j) (st.record ω j)
                {ω' | P (st.value ω' j) (st.value ω j)}) =
              fun ω => ∑ r ∈ S, if st.value ω j = r then
                condProb st.μ (fun ω' => st.record ω' j) (st.record ω j)
                  {ω' | P (st.value ω' j) r} else 0 := by
            ext ω
            rw [Finset.sum_eq_single (st.value ω j)]
            · simp
            · intro r _ hr; simp [Ne.symm hr]
            · intro h; exact absurd (hS ω) h
          rw [heq]
          refine Finset.measurable_sum _ fun r _ => ?_
          exact Measurable.ite
            (measurableSet_eq_fun (ih.value j) measurable_const)
            ((Measurable.of_discrete (f := fun rec : VertexRecord n =>
              condProb st.μ (fun ω' => st.record ω' j) rec
                {ω' | P (st.value ω' j) r})).comp (ih.record j))
            measurable_const
        have hU : Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
            st.condQuantile j q.1 (q.2.1 j)) := by
          unfold SelectionState.condQuantile UL.condQuantile
          exact ((hcp (· < ·)).comp measurable_fst).add
            (((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)).mul
              ((hcp (· = ·)).comp measurable_fst))
        have hderiv : Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
            deriv (act.Z j (st.order q.1)) (st.condQuantile j q.1 (q.2.1 j)) /
              (alg1PredMass act.d (st.order q.1) j + act.d j)) := by
          have heq : (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
              deriv (act.Z j (st.order q.1)) (st.condQuantile j q.1 (q.2.1 j)) /
                (alg1PredMass act.d (st.order q.1) j + act.d j)) =
              fun q => ∑ π : PermanentOrder (Option (Fin n)),
                if st.order q.1 = π then
                  deriv (act.Z j π) (st.condQuantile j q.1 (q.2.1 j)) /
                    (alg1PredMass act.d π j + act.d j)
                else 0 := by
            ext q
            rw [Finset.sum_eq_single (st.order q.1)]
            · simp
            · intro π _ hπ; simp [Ne.symm hπ]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [heq]
          refine Finset.measurable_sum _ fun π _ => ?_
          exact Measurable.ite
            ((ih.order.comp measurable_fst) (MeasurableSet.singleton π))
            (((measurable_deriv _).comp hU).div_const _)
            measurable_const
        have hζ : Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
            q.2.2 j) := (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
        exact Measurable.ite (measurableSet_lt hζ hderiv) measurable_const measurable_const
      · simp only [alg1EntryBit, hd, ↓reduceIte]
        exact measurable_const
    have hχ_vec : Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
        alg1EntryBit st act q.1 q.2.1 q.2.2) := measurable_pi_lambda _ hχ
    have hpair : Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
        (st.order q.1, alg1EntryBit st act q.1 q.2.1 q.2.2)) :=
      (ih.order.comp measurable_fst).prodMk hχ_vec
    haveI : DiscreteMeasurableSpace (PermanentOrder (Option (Fin n)) × (Option (Fin n) → Bool)) :=
      ⟨fun s => (Set.toFinite s).measurableSet⟩
    letI : MeasurableSpace (Option (Option (Fin n))) := ⊤
    haveI : DiscreteMeasurableSpace (Option (Option (Fin n))) := ⟨fun _ => trivial⟩
    have hJ : Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
        alg1Winner st act q.1 q.2.1 q.2.2) := by
      let win : PermanentOrder (Option (Fin n)) × (Option (Fin n) → Bool) →
          Option (Option (Fin n)) :=
        fun p => p.1.scanOrder.foldl (fun cur i => if p.2 i then some i else cur) none
      exact (Measurable.of_discrete (f := win)).comp hpair
    refine ⟨ih.keys.comp measurable_fst, ih.order.comp measurable_fst, ?_, ?_, ?_⟩
    · intro i
      exact Measurable.ite (hJ (show MeasurableSet {some i} from trivial))
        (((ih.value i).comp measurable_fst).max measurable_const)
        ((ih.value i).comp measurable_fst)
    · intro i
      let upd : VertexRecord n × (PermanentOrder (Option (Fin n)) × (Option (Fin n) → Bool)) →
          VertexRecord n := fun ⟨r, π, χ⟩ =>
        let J := π.scanOrder.foldl (fun cur j => if χ j then some j else cur) none
        ⟨r.order, r.steps ++ [⟨alg1EntryBefore π χ i, alg1EarlierWinner π J i⟩]⟩
      have hupd : Measurable upd := by
        intro s _
        have h1 : MeasurableSet (upd ⁻¹' s) := by
          have : upd ⁻¹' s = ⋃ (p : PermanentOrder (Option (Fin n)) × (Option (Fin n) → Bool)),
              {r : VertexRecord n | upd (r, p) ∈ s} ×ˢ {p} := by
            ext ⟨r, p⟩; simp
          rw [this]
          exact MeasurableSet.iUnion fun p =>
            (show MeasurableSet {r : VertexRecord n | upd (r, p) ∈ s} from trivial).prod
              (MeasurableSet.singleton p)
        exact h1
      exact hupd.comp (((ih.record i).comp measurable_fst).prodMk hpair)
    · intro i
      classical
      obtain ⟨S, hS⟩ := ih.value_fin i
      refine ⟨insert (vertexWeight a i) S, fun q => ?_⟩
      change (if alg1Winner st act q.1 q.2.1 q.2.2 = some i then
          max (st.value q.1 i) (vertexWeight a i) else st.value q.1 i) ∈ _
      split_ifs
      · rcases max_choice (st.value q.1 i) (vertexWeight a i) with h | h <;> rw [h]
        · exact Finset.mem_insert_of_mem (hS q.1)
        · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hS q.1)
  have hinit : StateMeas (alg1Init n) :=
    ⟨measurable_id, measurable_permanentOrderOfKeys, fun _ => measurable_const,
      fun _ => (Measurable.of_discrete (f := @initRecord n)).comp measurable_permanentOrderOfKeys,
      fun _ => ⟨{0}, fun _ => by simp [alg1Init]⟩⟩
  unfold alg1Run
  have hfold : ∀ (l : List (Arrival n × SelectionAction n)) (st : SelectionState n),
      StateMeas st → StateMeas (l.foldl (fun st p => alg1Step st p.1 p.2) st) := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons p ps ih => intro st h; exact ih _ (hstep st p.1 p.2 h)
  exact hfold history (alg1Init n) hinit

lemma condCoverage_mem_Icc {n : ℕ} (st : SelectionState n)
    (i : Option (Fin n)) (w : ℝ) (ω : st.Ω) :
    st.condCoverage i w ω ∈ Set.Icc (0 : ℝ) 1 := by
  letI := st.instMeasurableSpace
  haveI := st.isProbabilityMeasure
  unfold SelectionState.condCoverage UL.condCoverage condProb
  set S : Set st.Ω := {ω' | st.record ω' i = st.record ω i}
  set E : Set st.Ω := {ω' | w ≤ st.value ω' i}
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  by_cases hS : st.μ S = 0
  · simp [ProbabilityTheory.cond, hS]
  · have hle : ProbabilityTheory.cond st.μ S E ≤ 1 := by
      unfold ProbabilityTheory.cond
      simp only [Measure.smul_apply, smul_eq_mul]
      calc (st.μ S)⁻¹ * st.μ.restrict S E
          ≤ (st.μ S)⁻¹ * st.μ.restrict S Set.univ :=
            mul_le_mul' le_rfl (measure_mono (Set.subset_univ E))
        _ = (st.μ S)⁻¹ * st.μ S := by rw [Measure.restrict_apply_univ]
        _ = 1 := ENNReal.inv_mul_cancel hS (measure_ne_top _ _)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

lemma exposure_mem_Icc {n : ℕ} (history : List (Arrival n × SelectionAction n))
    (i : Option (Fin n)) (w : ℝ) :
    exposure history i w ∈ Set.Icc (0 : ℝ) exposureCap := by
  unfold exposure exposureOfProbs
  refine ⟨le_min (by norm_num [exposureCap]) ?_, min_le_left _ _⟩
  refine List.sum_nonneg fun x hx => ?_
  unfold relevantSelectionProbs at hx
  rw [List.mem_filterMap] at hx
  rcases hx with ⟨p, _, hp⟩
  split_ifs at hp with h
  simp only [Option.some.injEq] at hp
  linarith [h.2]

lemma measurable_state_rivalIndicator {n : ℕ} {st : SelectionState n} (hm : StateMeas st)
    (i : Option (Fin n)) (B : OfflineWithPhantom n) :
    letI := st.instMeasurableSpace
    Measurable (st.rivalIndicator i B) := by
  letI := st.instMeasurableSpace
  unfold SelectionState.rivalIndicator
  cases B with
  | base j =>
    simp only [rivalPrecedes]
    exact Measurable.ite
      ((hm.order.comp measurable_fst)
        (show MeasurableSet {π : PermanentOrder (Option (Fin n)) | π.precedes j i} from trivial))
      measurable_const measurable_const
  | phantom =>
    simp only [rivalPrecedes]
    exact Measurable.ite
      (measurableSet_lt measurable_snd
        (((measurable_pi_apply i).comp hm.keys).comp measurable_fst))
      measurable_const measurable_const

lemma measurable_state_condCoverage {n : ℕ} {st : SelectionState n} (hm : StateMeas st)
    (i : Option (Fin n)) (w : ℝ) :
    letI := st.instMeasurableSpace
    Measurable (st.condCoverage i w) := by
  letI := st.instMeasurableSpace
  exact (Measurable.of_discrete (f := fun rec : VertexRecord n =>
    condProb st.μ (fun ω' => st.record ω' i) rec {ω' | w ≤ st.value ω' i})).comp (hm.record i)

lemma measurable_state_fn_of_Icc {n : ℕ} {st : SelectionState n} (hm : StateMeas st)
    (i : Option (Fin n)) (w : ℝ) (B : OfflineWithPhantom n)
    (F : PermanentOrder (Option (Fin n)) → Fin 2 → ℝ → ℝ) :
    letI := st.instMeasurableSpace
    Measurable (fun p : st.Ω × ℝ =>
      F (st.order p.1) (st.rivalIndicator i B p) (st.condCoverage i w p.1)) := by
  letI := st.instMeasurableSpace
  -- Since `st.condCoverage i w` factors through the discrete space `VertexRecord n`,
  -- ANY `F π e : ℝ → ℝ` (even non-measurable!) gives a measurable composition!
  have heq : (fun p : st.Ω × ℝ =>
      F (st.order p.1) (st.rivalIndicator i B p) (st.condCoverage i w p.1)) =
      fun p => ∑ π : PermanentOrder (Option (Fin n)), ∑ e : Fin 2,
        if st.order p.1 = π ∧ st.rivalIndicator i B p = e then
          F π e (st.condCoverage i w p.1) else 0 := by
    ext p
    rw [Finset.sum_eq_single (st.order p.1)]
    · rw [Finset.sum_eq_single (st.rivalIndicator i B p)]
      · simp
      · intro e _ he; simp [Ne.symm he]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro π _ hπ; simp [Ne.symm hπ]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq]
  refine Finset.measurable_sum _ fun π _ => Finset.measurable_sum _ fun e _ => ?_
  refine Measurable.ite ?_ ?_ measurable_const
  · exact ((hm.order.comp measurable_fst) (MeasurableSet.singleton π)).inter
      ((measurable_state_rivalIndicator hm i B) (MeasurableSet.singleton e))
  · exact (Measurable.of_discrete (f := fun r : VertexRecord n =>
      F π e (condProb st.μ (fun ω' => st.record ω' i) r {ω' | w ≤ st.value ω' i}))).comp
      ((hm.record i).comp measurable_fst)

lemma integral_fst_withPhantom {n : ℕ} (st : SelectionState n) (f : st.Ω → ℝ) :
    letI := st.instMeasurableSpace
    Integrable f st.μ →
    (∫ p : st.Ω × ℝ, f p.1 ∂st.withPhantomMeasure) = ∫ ω : st.Ω, f ω ∂st.μ := by
  letI := st.instMeasurableSpace
  intro hf
  haveI := st.isProbabilityMeasure
  haveI := isProb_uniformUnit
  unfold SelectionState.withPhantomMeasure
  rw [integral_prod _ (hf.comp_fst _)]
  simp

lemma mean_ge_X_of_lem_5_1 (h51 : S_lem_5_1) {n : ℕ}
    (history : List (Arrival n × SelectionAction n))
    (i : Option (Fin n)) {w : ℝ} (hw : 0 < w) :
    let st := alg1Run n history
    letI := st.instMeasurableSpace
    indepCoverage history i w ≤ ∫ ω : st.Ω, st.condCoverage i w ω ∂st.μ := by
  intro st
  letI := st.instMeasurableSpace
  haveI := st.isProbabilityMeasure
  have hm := alg1Run_meas n history
  have hv_meas : Measurable (st.condCoverage i w) := measurable_state_condCoverage hm i w
  have hv_int : Integrable (st.condCoverage i w) st.μ :=
    Integrable.of_bound hv_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
      have h := condCoverage_mem_Icc st i w ω
      rw [Real.norm_of_nonneg h.1]; exact h.2)
  have hpart : (∫ ω : st.Ω, st.condCoverage i w ω ∂st.μ) =
      ∑ π : PermanentOrder (Option (Fin n)),
        ∫ ω in {ω | st.order ω = π}, st.condCoverage i w ω ∂st.μ := by
    rw [← integral_biUnion_finset]
    · have huniv : (⋃ π ∈ (Finset.univ : Finset (PermanentOrder (Option (Fin n)))),
          {ω : st.Ω | st.order ω = π}) = Set.univ := by
        ext ω; simp
      rw [huniv, setIntegral_univ]
    · intro π _
      exact hm.order (MeasurableSet.singleton π)
    · intro π₁ _ π₂ _ hne
      exact Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.symm.trans h2)
    · intro π _
      exact hv_int.integrableOn
  have hterm : ∀ π : PermanentOrder (Option (Fin n)),
      (st.μ {ω | st.order ω = π}).toReal * indepCoverage history i w ≤
        ∫ ω in {ω | st.order ω = π}, st.condCoverage i w ω ∂st.μ := by
    intro π
    set S : Set st.Ω := {ω | st.order ω = π}
    by_cases hS : st.μ S = 0
    · simp [hS, setIntegral_measure_zero _ hS]
    · have hcond := ((h51 n history i w hw).2 π).1
      have hcond_eq : (∫ ω, st.condCoverage i w ω ∂ProbabilityTheory.cond st.μ S) =
          (st.μ S).toReal⁻¹ * ∫ ω in S, st.condCoverage i w ω ∂st.μ := by
        unfold ProbabilityTheory.cond
        rw [integral_smul_measure, ENNReal.toReal_inv]
        rfl
      rw [hcond_eq] at hcond
      have hpos : 0 < (st.μ S).toReal := ENNReal.toReal_pos hS (measure_ne_top _ _)
      have := mul_le_mul_of_nonneg_left hcond hpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this
  have hsum_prob : (∑ π : PermanentOrder (Option (Fin n)),
      (st.μ {ω | st.order ω = π}).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun π _ => measure_ne_top _ _)]
    rw [← measure_biUnion_finset]
    · have huniv : (⋃ π ∈ (Finset.univ : Finset (PermanentOrder (Option (Fin n)))),
          {ω : st.Ω | st.order ω = π}) = Set.univ := by ext ω; simp
      rw [huniv, measure_univ, ENNReal.toReal_one]
    · intro π₁ _ π₂ _ hne
      exact Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.symm.trans h2)
    · intro π _
      exact hm.order (MeasurableSet.singleton π)
  rw [hpart]
  calc indepCoverage history i w
      = (∑ π : PermanentOrder (Option (Fin n)),
          (st.μ {ω | st.order ω = π}).toReal) * indepCoverage history i w := by
        rw [hsum_prob, one_mul]
    _ = ∑ π : PermanentOrder (Option (Fin n)),
          (st.μ {ω | st.order ω = π}).toReal * indepCoverage history i w := by
        rw [Finset.sum_mul]
    _ ≤ ∑ π : PermanentOrder (Option (Fin n)),
          ∫ ω in {ω | st.order ω = π}, st.condCoverage i w ω ∂st.μ :=
        Finset.sum_le_sum fun π _ => hterm π

/-- Complete proof of `S_clm_5_3_automatic.{u}` from `S_lem_5_1` for arbitrary universe `u`. -/
theorem full_check.{u} (h51 : S_lem_5_1) : S_clm_5_3_automatic.{u} := by
  intro T hT γ
  have hc1a : ∀ (n : ℕ) (st : SelectionState n) (q X : ℝ) (i : Option (Fin n)) (w : ℝ)
      (d : Option (Fin n) → ℝ) (Z : PermanentOrder (Option (Fin n)) → ℝ → ℝ)
      (b s σ : ℝ),
      ValidBenchmarkCoeffs b s →
      stateTestPassesWithGamma γ T st q X i w d Z b 0 σ →
      stateTestPassesWithGamma γ T st q X i w d Z b (1 - b) σ →
      stateTestPassesWithGamma γ T st q X i w d Z b s σ := by
    intro n st q X i w d Z b s σ hbs h0 h1 B hB
    exact testValueFromExp_affine_s γ T (rivalsOf i) _ q X (d i) b s σ _ _ _ B hbs (h0 B hB) (h1 B hB)
  have hc2 : ∀ (n : ℕ) (history : List (Arrival n × SelectionAction n))
      (i : Option (Fin n)) (w : ℝ), 0 < w →
      ∀ (d : Option (Fin n) → ℝ) (Z : PermanentOrder (Option (Fin n)) → ℝ → ℝ)
        (b : ℝ),
        let st := alg1Run n history
        let q : ℝ := exposure history i w
        let X : ℝ := indepCoverage history i w
        (∀ B : OfflineWithPhantom n,
          stateTestValueWithGamma γ T st q X i w d Z b 0 0 B =
            b * ((rivalsOf i).sup'
              ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
              (fun A => rivalExpectedCost T st q i w A) -
              T.evalBaseline q * X)) ∧
        (0 ≤ b → stateTestPassesWithGamma γ T st q X i w d Z b 0 0) := by
    intro n history i w hw d Z b
    dsimp only
    set st := alg1Run n history
    set q := exposure history i w
    set X := indepCoverage history i w
    have heq : ∀ B : OfflineWithPhantom n,
        stateTestValueWithGamma γ T st q X i w d Z b 0 0 B =
          b * ((rivalsOf i).sup'
            ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
            (fun A => rivalExpectedCost T st q i w A) -
            T.evalBaseline q * X) := by
      intro B
      simp [stateTestValueWithGamma, testValueFromExpWithGamma]
    refine ⟨heq, fun hb B _ => ?_⟩
    rw [heq B]
    refine mul_nonneg hb (sub_nonneg.mpr ?_)
    letI := st.instMeasurableSpace
    haveI := st.isProbabilityMeasure
    haveI : IsProbabilityMeasure st.withPhantomMeasure := isProb_withPhantomMeasure st
    have hm := alg1Run_meas n history
    have hq : q ∈ Set.Icc (0 : ℝ) maxExposure := by
      rw [← exposureCap_eq_maxExposure]; exact exposure_mem_Icc history i w
    have ha : 0 ≤ T.evalBaseline q := (hT.2.1 q hq).1
    have hph_mem : (.phantom : OfflineWithPhantom n) ∈ rivalsOf i :=
      Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩
    refine le_trans ?_ (Finset.le_sup' (fun A => rivalExpectedCost T st q i w A) hph_mem)
    have hv_int : Integrable (st.condCoverage i w) st.μ :=
      Integrable.of_bound (measurable_state_condCoverage hm i w).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω => by
          have h := condCoverage_mem_Icc st i w ω
          rw [Real.norm_of_nonneg h.1]; exact h.2)
    have hF_int : Integrable (fun p : st.Ω × ℝ =>
        T.eval ((st.order p.1).keyClass i) (st.rivalIndicator i .phantom p) q
          (st.condCoverage i w p.1)) st.withPhantomMeasure :=
      Integrable.of_bound
        (measurable_state_fn_of_Icc hm i w .phantom
          (fun π e v => T.eval (π.keyClass i) e q v)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p => by
          have h := (hT.2.2 ((st.order p.1).keyClass i) (st.rivalIndicator i .phantom p) q hq).1 _
            (condCoverage_mem_Icc st i w p.1)
          rw [Real.norm_of_nonneg (h.1.trans h.2.1)]; exact h.2.2)
    have hv_int_p : Integrable (fun p : st.Ω × ℝ =>
        T.evalBaseline q * st.condCoverage i w p.1) st.withPhantomMeasure := by
      haveI := isProb_uniformUnit
      exact (hv_int.comp_fst uniformUnitMeasure).const_mul _
    calc T.evalBaseline q * X
        ≤ T.evalBaseline q * ∫ ω, st.condCoverage i w ω ∂st.μ :=
          mul_le_mul_of_nonneg_left (mean_ge_X_of_lem_5_1 h51 history i hw) ha
      _ = ∫ p : st.Ω × ℝ, T.evalBaseline q * st.condCoverage i w p.1 ∂st.withPhantomMeasure := by
          rw [integral_const_mul, integral_fst_withPhantom st _ hv_int]
      _ ≤ rivalExpectedCost T st q i w .phantom := by
          refine integral_mono hv_int_p hF_int fun p => ?_
          exact ((hT.2.2 _ _ q hq).1 _ (condCoverage_mem_Icc st i w p.1)).2.1
  refine ⟨hc1a, ?_, hc2, ?_, ?_, ?_, ?_⟩
  · -- 1b
    intro n history i w hw d Z b s hbs h1
    exact hc1a n _ _ _ i w d Z b s 0 hbs ((hc2 n history i w hw d Z b).2 hbs.1) h1
  · -- 3a
    intro q t X
    exact ⟨fun hq => by simp [exposureUpdate, min_eq_right hq],
           by simp [indepCoverageUpdate]⟩
  · -- 3b
    intro t x ht hx hxt Z hZ
    exact clause3_pointwise hT ht hx hxt hZ
  · -- 4
    intro n history i w hw d hd hdi Z hZ
    dsimp only
    set st := alg1Run n history
    letI := st.instMeasurableSpace
    haveI := st.isProbabilityMeasure
    haveI := isProb_uniformUnit
    haveI : IsProbabilityMeasure st.withPhantomMeasure := isProb_withPhantomMeasure st
    have hm := alg1Run_meas n history
    set q := exposure history i w
    set X := indepCoverage history i w
    set qNew := exposureUpdate q (d i) 0
    set XNew := indepCoverageUpdate X (d i) 0
    have hq_cap : q ∈ Set.Icc (0 : ℝ) exposureCap := exposure_mem_Icc history i w
    have hqNew_eq : qNew = q := by simp [qNew, exposureUpdate, min_eq_right hq_cap.2]
    have hXNew_eq : XNew = X := by simp [XNew, indepCoverageUpdate]
    have hq_max : q ∈ Set.Icc (0 : ℝ) maxExposure := by rwa [← exposureCap_eq_maxExposure]
    have hqNew_max : qNew ∈ Set.Icc (0 : ℝ) maxExposure := hqNew_eq ▸ hq_max
    have hv_int : Integrable (st.condCoverage i w) st.μ :=
      Integrable.of_bound (measurable_state_condCoverage hm i w).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω => by
          have h := condCoverage_mem_Icc st i w ω
          rw [Real.norm_of_nonneg h.1]; exact h.2)
    have hP_int : ∀ B : OfflineWithPhantom n,
        Integrable (fun p : st.Ω × ℝ =>
          posteriorOp (alg1PredMass d (st.order p.1) i) (d i) (Z (st.order p.1)) 0
            (fun u => T.eval ((st.order p.1).keyClass i) (st.rivalIndicator i B p) qNew u)
            (st.condCoverage i w p.1)) st.withPhantomMeasure := fun B =>
      Integrable.of_bound
        (measurable_state_fn_of_Icc hm i w B
          (fun π e v => posteriorOp (alg1PredMass d π i) (d i) (Z π) 0
            (fun u => T.eval (π.keyClass i) e qNew u) v)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p => by
          have hpm := predMass_bounds hd (st.order p.1) i
          have h := posteriorOp_eval_mem_Icc hT hdi hpm.1 hpm.2 (hZ (st.order p.1))
            ((st.order p.1).keyClass i) (st.rivalIndicator i B p) hqNew_max
            (condCoverage_mem_Icc st i w p.1)
          rw [Real.norm_of_nonneg h.1]; exact h.2)
    have hF_int : ∀ B : OfflineWithPhantom n,
        Integrable (fun p : st.Ω × ℝ =>
          T.eval ((st.order p.1).keyClass i) (st.rivalIndicator i B p) q
            (st.condCoverage i w p.1)) st.withPhantomMeasure := fun B =>
      Integrable.of_bound
        (measurable_state_fn_of_Icc hm i w B
          (fun π e v => T.eval (π.keyClass i) e q v)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p => by
          have h := (hT.2.2 ((st.order p.1).keyClass i) (st.rivalIndicator i B p) q hq_max).1 _
            (condCoverage_mem_Icc st i w p.1)
          rw [Real.norm_of_nonneg (h.1.trans h.2.1)]; exact h.2.2)
    have hB_all : ∀ B : OfflineWithPhantom n,
        (∀ b : ℝ,
          HasDerivAt
            (fun bVal => stateTestValueWithGamma γ T st q X i w d Z bVal (1 - bVal) 0 B)
            (statePosteriorExpectedCost T st q i w d Z 0 B - T.evalBaseline qNew * XNew) b ∧
          deriv
            (fun bVal => stateTestValueWithGamma γ T st q X i w d Z bVal (1 - bVal) 0 B) b =
            statePosteriorExpectedCost T st q i w d Z 0 B - T.evalBaseline qNew * XNew) ∧
        T.evalBaseline qNew * (∫ ω : st.Ω, st.condCoverage i w ω ∂st.μ) ≤
          statePosteriorExpectedCost T st q i w d Z 0 B ∧
        T.evalBaseline qNew * XNew ≤
          T.evalBaseline qNew * (∫ ω : st.Ω, st.condCoverage i w ω ∂st.μ) ∧
        0 ≤ statePosteriorExpectedCost T st q i w d Z 0 B - T.evalBaseline qNew * XNew ∧
        Monotone (fun b => stateTestValueWithGamma γ T st q X i w d Z b (1 - b) 0 B) := by
      intro B
      have hder : ∀ b : ℝ, HasDerivAt
          (fun bVal => stateTestValueWithGamma γ T st q X i w d Z bVal (1 - bVal) 0 B)
          (statePosteriorExpectedCost T st q i w d Z 0 B - T.evalBaseline qNew * XNew) b :=
        fun b => testValueFromExp_unmarked_cont_deriv γ T (rivalsOf i) _ q X (d i) _ _ _ B b
      have hle1 : T.evalBaseline qNew * (∫ ω : st.Ω, st.condCoverage i w ω ∂st.μ) ≤
          statePosteriorExpectedCost T st q i w d Z 0 B := by
        calc T.evalBaseline qNew * (∫ ω, st.condCoverage i w ω ∂st.μ)
            = ∫ p : st.Ω × ℝ, T.evalBaseline qNew * st.condCoverage i w p.1
                ∂st.withPhantomMeasure := by
              rw [integral_const_mul, integral_fst_withPhantom st _ hv_int]
          _ ≤ statePosteriorExpectedCost T st q i w d Z 0 B := by
              refine integral_mono ((hv_int.comp_fst uniformUnitMeasure).const_mul _) (hP_int B) ?_
              intro p
              have hpm := predMass_bounds hd (st.order p.1) i
              exact ((clause3_pointwise hT hdi hpm.1 hpm.2 (hZ _)).2 _
                (condCoverage_mem_Icc st i w p.1)).2.2.2.2.2 _ _ qNew hqNew_max
      have hle2 : T.evalBaseline qNew * XNew ≤
          T.evalBaseline qNew * (∫ ω : st.Ω, st.condCoverage i w ω ∂st.μ) := by
        rw [hXNew_eq]
        exact mul_le_mul_of_nonneg_left (mean_ge_X_of_lem_5_1 h51 history i hw)
          (hT.2.1 qNew hqNew_max).1
      have hnn : 0 ≤ statePosteriorExpectedCost T st q i w d Z 0 B -
          T.evalBaseline qNew * XNew := sub_nonneg.mpr (hle2.trans hle1)
      have hmono : Monotone (fun b => stateTestValueWithGamma γ T st q X i w d Z b (1 - b) 0 B) :=
        monotone_of_deriv_nonneg (fun b => (hder b).differentiableAt)
          (fun b => by rw [(hder b).deriv]; exact hnn)
      exact ⟨fun b => ⟨hder b, (hder b).deriv⟩, hle1, hle2, hnn, hmono⟩
    refine ⟨hqNew_eq, hXNew_eq, hB_all, ?_, ?_⟩
    · intro b0 b1 hb h0 B hB
      exact (h0 B hB).trans ((hB_all B).2.2.2.2 hb)
    · intro b s hbs
      have hle : ∀ B ∈ rivalsOf i,
          stateExpectedLocalScoreWithGamma γ T st q X i w d Z b s 0 B B ≤
            stateTestValueWithGamma γ T st q X i w d Z b s 0 B := by
        intro B hB
        have h1 : Integrable (fun p : st.Ω × ℝ =>
            (b + s) * (T.eval ((st.order p.1).keyClass i) (st.rivalIndicator i B p) q
              (st.condCoverage i w p.1) - T.evalBaseline q * X)) st.withPhantomMeasure :=
          ((hF_int B).sub (integrable_const _)).const_mul _
        have h2 : Integrable (fun p : st.Ω × ℝ =>
            s * (posteriorOp (alg1PredMass d (st.order p.1) i) (d i) (Z (st.order p.1)) 0
              (fun u => T.eval ((st.order p.1).keyClass i) (st.rivalIndicator i B p) qNew u)
              (st.condCoverage i w p.1) - T.evalBaseline qNew * XNew)) st.withPhantomMeasure :=
          ((hP_int B).sub (integrable_const _)).const_mul _
        have hls : stateExpectedLocalScoreWithGamma γ T st q X i w d Z b s 0 B B =
            (b + s) * (rivalExpectedCost T st q i w B - T.evalBaseline q * X) -
            s * (statePosteriorExpectedCost T st q i w d Z 0 B -
              T.evalBaseline qNew * XNew) := by
          unfold stateExpectedLocalScoreWithGamma localScoreWithGamma
          simp only [zero_mul, zero_add]
          change (∫ p : st.Ω × ℝ,
              (b + s) * (T.eval ((st.order p.1).keyClass i) (st.rivalIndicator i B p) q
                (st.condCoverage i w p.1) - T.evalBaseline q * X) -
              s * (posteriorOp (alg1PredMass d (st.order p.1) i) (d i) (Z (st.order p.1)) 0
                (fun u => T.eval ((st.order p.1).keyClass i) (st.rivalIndicator i B p) qNew u)
                (st.condCoverage i w p.1) - T.evalBaseline qNew * XNew)
              ∂st.withPhantomMeasure) = _
          rw [integral_sub h1 h2, integral_const_mul, integral_const_mul,
            integral_sub (hF_int B) (integrable_const _),
            integral_sub (hP_int B) (integrable_const _),
            integral_const, integral_const, probReal_univ, one_smul, one_smul]
          rfl
        rw [hls]
        simp only [stateTestValueWithGamma, testValueFromExpWithGamma, zero_mul, zero_add]
        have hsup : rivalExpectedCost T st q i w B ≤
            (rivalsOf i).sup'
              ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
              (fun A => rivalExpectedCost T st q i w A) :=
          Finset.le_sup' (fun A => rivalExpectedCost T st q i w A) hB
        change (b + s) * (rivalExpectedCost T st q i w B - T.evalBaseline q * X) -
            s * (statePosteriorExpectedCost T st q i w d Z 0 B - T.evalBaseline qNew * XNew) ≤
          (b + s) * (_ - T.evalBaseline q * X) -
            s * (statePosteriorExpectedCost T st q i w d Z 0 B - T.evalBaseline qNew * XNew)
        nlinarith
      exact ⟨hle, fun hnn B hB => (hnn B hB).trans (hle B hB)⟩
  · -- 5
    intro V _ _ i d Z
    haveI : IsProbabilityMeasure (keyMeasureWithPhantom V) := isProb_keyMeasureWithPhantom V
    haveI : DiscreteMeasurableSpace
        (PermanentOrder V × PermanentOrder (WithPhantom V) × Fin 2) :=
      ⟨fun s => (Set.toFinite s).measurableSet⟩
    have htrip_meas : ∀ B : WithPhantom V,
        Measurable (fun p : (V → ℝ) × ℝ =>
          (permanentOrderOfKeys p.1, extendedPermanentOrder p.1 p.2,
            rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i)) := fun B =>
      (measurable_permanentOrderOfKeys.comp measurable_fst).prodMk
        (measurable_extendedPermanentOrder.prodMk (measurable_rivalIndicatorWithPhantom B i))
    have h5a : ∀ (q X : ℝ) (ν : PermanentOrder (WithPhantom V) → Measure ℝ) (b s σ : ℝ),
        ValidBenchmarkCoeffs b s →
        lawTestPassesWithGamma γ T i d Z q X ν b 0 σ →
        lawTestPassesWithGamma γ T i d Z q X ν b (1 - b) σ →
        lawTestPassesWithGamma γ T i d Z q X ν b s σ := by
      intro q X ν b s σ hbs h0 h1 B hB
      exact testValueFromExp_affine_s γ T (rivalsOf i) _ q X (d i) b s σ _ _ _ B hbs
        (h0 B hB) (h1 B hB)
    have h5b : ∀ (b s σ : ℝ),
        ValidBenchmarkCoeffs b s →
        meshTestPassesWithGamma γ T i d Z b 0 σ →
        meshTestPassesWithGamma γ T i d Z b (1 - b) σ →
        meshTestPassesWithGamma γ T i d Z b s σ := by
      intro b s σ hbs h0 h1 q hq X hX ν hν
      exact h5a q X ν b s σ hbs (h0 q hq X hX ν hν) (h1 q hq X hX ν hν)
    have h5d : ∀ q ∈ Set.Icc (0 : ℝ) exposureCap,
        ∀ (X : ℝ) (ν : PermanentOrder (WithPhantom V) → Measure ℝ),
          (∀ πExt : PermanentOrder (WithPhantom V),
            IsProbabilityMeasure (ν πExt) ∧
            (∀ᵐ v ∂(ν πExt), v ∈ Set.Icc (0 : ℝ) 1) ∧
            X ≤ ∫ v : ℝ, v ∂(ν πExt)) →
          ∀ b : ℝ,
            (∀ B : WithPhantom V,
              lawTestValueWithGamma γ T i d Z q X ν b 0 0 B =
                b * ((rivalsOf i).sup'
                  ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
                  (fun A => lawRivalExpectedCost T q i ν A) -
                  T.evalBaseline q * X)) ∧
            (0 ≤ b → lawTestPassesWithGamma γ T i d Z q X ν b 0 0) := by
      intro q hq X ν hν b
      have heq : ∀ B : WithPhantom V,
          lawTestValueWithGamma γ T i d Z q X ν b 0 0 B =
            b * ((rivalsOf i).sup'
              ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
              (fun A => lawRivalExpectedCost T q i ν A) -
              T.evalBaseline q * X) := fun B => by
        simp [lawTestValueWithGamma, testValueFromExpWithGamma]
      refine ⟨heq, fun hb B _ => ?_⟩
      rw [heq B]
      refine mul_nonneg hb (sub_nonneg.mpr ?_)
      have hq_max : q ∈ Set.Icc (0 : ℝ) maxExposure := by rwa [← exposureCap_eq_maxExposure]
      have ha : 0 ≤ T.evalBaseline q := (hT.2.1 q hq_max).1
      have hph_mem : (.phantom : WithPhantom V) ∈ rivalsOf i :=
        Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩
      refine le_trans ?_ (Finset.le_sup' (fun A => lawRivalExpectedCost T q i ν A) hph_mem)
      have hout_int : Integrable (fun p : (V → ℝ) × ℝ =>
          ∫ v : ℝ, T.eval ((permanentOrderOfKeys p.1).keyClass i)
            (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 .phantom i) q v
            ∂(ν (extendedPermanentOrder p.1 p.2))) (keyMeasureWithPhantom V) :=
        integrable_of_finite_comp _ (htrip_meas .phantom)
          (fun t => ∫ v : ℝ, T.eval (t.1.keyClass i) t.2.2 q v ∂(ν t.2.1))
      calc T.evalBaseline q * X
          = ∫ _p : (V → ℝ) × ℝ, T.evalBaseline q * X ∂(keyMeasureWithPhantom V) := by
            rw [integral_const, probReal_univ, one_smul]
        _ ≤ lawRivalExpectedCost T q i ν .phantom := by
            refine integral_mono (integrable_const _) hout_int fun p => ?_
            set πExt := extendedPermanentOrder p.1 p.2
            have ⟨hprob, hsupp, hmean⟩ := hν πExt
            haveI := hprob
            have hid_int : Integrable (fun v : ℝ => v) (ν πExt) :=
              integrable_of_continuousOn_Icc hsupp continuousOn_id
            have hF_int : Integrable (fun v : ℝ =>
                T.eval ((permanentOrderOfKeys p.1).keyClass i)
                  (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 .phantom i) q v)
                (ν πExt) :=
              integrable_of_continuousOn_Icc hsupp (continuous_eval _ _ _ _).continuousOn
            calc T.evalBaseline q * X
                ≤ T.evalBaseline q * ∫ v : ℝ, v ∂(ν πExt) :=
                  mul_le_mul_of_nonneg_left hmean ha
              _ = ∫ v : ℝ, T.evalBaseline q * v ∂(ν πExt) := (integral_const_mul _ _).symm
              _ ≤ _ := by
                  refine integral_mono_ae (hid_int.const_mul _) hF_int ?_
                  filter_upwards [hsupp] with v hv
                  exact ((hT.2.2 _ _ q hq_max).1 v hv).2.1
    have h5e : ∀ b : ℝ, 0 ≤ b → meshTestPassesWithGamma γ T i d Z b 0 0 := by
      intro b hb q hq X _ ν hν
      refine (h5d q hq X ν (fun πExt => ?_) b).2 hb
      exact ⟨(hν πExt).1.1, (hν πExt).1.2.mono fun _ hv => meshPoints_subset_Icc hv,
        (hν πExt).2.1⟩
    refine ⟨h5a, h5b, fun b s hbs h1 => h5b b s 0 hbs (h5e b hbs.1) h1, h5d, h5e, ?_⟩
    intro hd hdi hZ
    have h5f : ∀ q ∈ Set.Icc (0 : ℝ) exposureCap,
        ∀ (X : ℝ) (ν : PermanentOrder (WithPhantom V) → Measure ℝ),
          (∀ πExt : PermanentOrder (WithPhantom V),
            IsProbabilityMeasure (ν πExt) ∧
            (∀ᵐ v ∂(ν πExt), v ∈ Set.Icc (0 : ℝ) 1) ∧
            X ≤ ∫ v : ℝ, v ∂(ν πExt)) →
          let qNew : ℝ := exposureUpdate q (d i) 0
          let XNew : ℝ := indepCoverageUpdate X (d i) 0
          qNew = q ∧ XNew = X ∧
          (∀ B : WithPhantom V,
            (∀ b : ℝ,
              HasDerivAt
                (fun bVal => lawTestValueWithGamma γ T i d Z q X ν bVal (1 - bVal) 0 B)
                (lawPosteriorExpectedCost T q i d Z ν 0 B - T.evalBaseline qNew * XNew) b ∧
              deriv
                (fun bVal => lawTestValueWithGamma γ T i d Z q X ν bVal (1 - bVal) 0 B) b =
                lawPosteriorExpectedCost T q i d Z ν 0 B - T.evalBaseline qNew * XNew) ∧
            0 ≤ lawPosteriorExpectedCost T q i d Z ν 0 B - T.evalBaseline qNew * XNew ∧
            Monotone (fun b => lawTestValueWithGamma γ T i d Z q X ν b (1 - b) 0 B)) ∧
          (∀ b0 b1 : ℝ, b0 ≤ b1 →
            lawTestPassesWithGamma γ T i d Z q X ν b0 (1 - b0) 0 →
            lawTestPassesWithGamma γ T i d Z q X ν b1 (1 - b1) 0) := by
      intro q hq X ν hν
      dsimp only
      set qNew := exposureUpdate q (d i) 0
      set XNew := indepCoverageUpdate X (d i) 0
      have hqNew_eq : qNew = q := by simp [qNew, exposureUpdate, min_eq_right hq.2]
      have hXNew_eq : XNew = X := by simp [XNew, indepCoverageUpdate]
      have hqNew_max : qNew ∈ Set.Icc (0 : ℝ) maxExposure := by
        rw [hqNew_eq, ← exposureCap_eq_maxExposure]; exact hq
      have hB_all : ∀ B : WithPhantom V,
          (∀ b : ℝ,
            HasDerivAt
              (fun bVal => lawTestValueWithGamma γ T i d Z q X ν bVal (1 - bVal) 0 B)
              (lawPosteriorExpectedCost T q i d Z ν 0 B - T.evalBaseline qNew * XNew) b ∧
            deriv
              (fun bVal => lawTestValueWithGamma γ T i d Z q X ν bVal (1 - bVal) 0 B) b =
              lawPosteriorExpectedCost T q i d Z ν 0 B - T.evalBaseline qNew * XNew) ∧
          0 ≤ lawPosteriorExpectedCost T q i d Z ν 0 B - T.evalBaseline qNew * XNew ∧
          Monotone (fun b => lawTestValueWithGamma γ T i d Z q X ν b (1 - b) 0 B) := by
        intro B
        have hder : ∀ b : ℝ, HasDerivAt
            (fun bVal => lawTestValueWithGamma γ T i d Z q X ν bVal (1 - bVal) 0 B)
            (lawPosteriorExpectedCost T q i d Z ν 0 B - T.evalBaseline qNew * XNew) b :=
          fun b => testValueFromExp_unmarked_cont_deriv γ T (rivalsOf i) _ q X (d i) _ _ _ B b
        have hout_int : Integrable (fun p : (V → ℝ) × ℝ =>
            ∫ v : ℝ, posteriorOp (alg1PredMass d (permanentOrderOfKeys p.1) i) (d i)
              (Z (permanentOrderOfKeys p.1)) 0
              (fun u => T.eval ((permanentOrderOfKeys p.1).keyClass i)
                (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i) qNew u) v
              ∂(ν (extendedPermanentOrder p.1 p.2))) (keyMeasureWithPhantom V) :=
          integrable_of_finite_comp _ (htrip_meas B)
            (fun t => ∫ v : ℝ, posteriorOp (alg1PredMass d t.1 i) (d i) (Z t.1) 0
              (fun u => T.eval (t.1.keyClass i) t.2.2 qNew u) v ∂(ν t.2.1))
        have hnn : 0 ≤ lawPosteriorExpectedCost T q i d Z ν 0 B - T.evalBaseline qNew * XNew := by
          refine sub_nonneg.mpr ?_
          calc T.evalBaseline qNew * XNew
              = ∫ _p : (V → ℝ) × ℝ, T.evalBaseline qNew * XNew ∂(keyMeasureWithPhantom V) := by
                rw [integral_const, probReal_univ, one_smul]
            _ ≤ lawPosteriorExpectedCost T q i d Z ν 0 B := by
                refine integral_mono (integrable_const _) hout_int fun p => ?_
                set π := permanentOrderOfKeys p.1
                set πExt := extendedPermanentOrder p.1 p.2
                set eB := rivalIndicatorWithPhantom π p.1 p.2 B i
                have ⟨hprob, hsupp, hmean⟩ := hν πExt
                haveI := hprob
                have hpm := predMass_bounds hd π i
                have hid_int : Integrable (fun v : ℝ => v) (ν πExt) :=
                  integrable_of_continuousOn_Icc hsupp continuousOn_id
                have hP_int : Integrable (fun v : ℝ =>
                    posteriorOp (alg1PredMass d π i) (d i) (Z π) 0
                      (fun u => T.eval (π.keyClass i) eB qNew u) v) (ν πExt) :=
                  integrable_of_continuousOn_Icc hsupp
                    (continuousOn_posteriorOp_eval T _ _ _ _ _ (hZ π).1.1)
                calc T.evalBaseline qNew * XNew
                    = T.evalBaseline qNew * X := by rw [hXNew_eq]
                  _ ≤ T.evalBaseline qNew * ∫ v : ℝ, v ∂(ν πExt) :=
                      mul_le_mul_of_nonneg_left hmean (hT.2.1 qNew hqNew_max).1
                  _ = ∫ v : ℝ, T.evalBaseline qNew * v ∂(ν πExt) := (integral_const_mul _ _).symm
                  _ ≤ _ := by
                      refine integral_mono_ae (hid_int.const_mul _) hP_int ?_
                      filter_upwards [hsupp] with v hv
                      exact ((clause3_pointwise hT hdi hpm.1 hpm.2 (hZ π)).2 v hv).2.2.2.2.2
                        _ _ qNew hqNew_max
        have hmono : Monotone (fun b => lawTestValueWithGamma γ T i d Z q X ν b (1 - b) 0 B) :=
          monotone_of_deriv_nonneg (fun b => (hder b).differentiableAt)
            (fun b => by rw [(hder b).deriv]; exact hnn)
        exact ⟨fun b => ⟨hder b, (hder b).deriv⟩, hnn, hmono⟩
      exact ⟨hqNew_eq, hXNew_eq, hB_all,
        fun b0 b1 hb h0 B hB => (h0 B hB).trans ((hB_all B).2.2 hb)⟩
    refine ⟨h5f, ?_, ?_⟩
    · intro b0 b1 hb h0 q hq X hX ν hν
      refine (h5f q hq X ν (fun πExt =>
        ⟨(hν πExt).1.1, (hν πExt).1.2.mono fun _ hv => meshPoints_subset_Icc hv,
          (hν πExt).2.1⟩)).2.2.2 b0 b1 hb (h0 q hq X hX ν hν)
    · intro b s hbs
      have hlaw : ∀ q ∈ Set.Icc (0 : ℝ) exposureCap,
          ∀ (X : ℝ) (ν : PermanentOrder (WithPhantom V) → Measure ℝ),
            (∀ πExt : PermanentOrder (WithPhantom V),
              IsProbabilityMeasure (ν πExt) ∧
              (∀ᵐ v ∂(ν πExt), v ∈ Set.Icc (0 : ℝ) 1)) →
            (∀ B ∈ rivalsOf i,
              lawExpectedLocalScoreWithGamma γ T i d Z q X ν b s 0 B B ≤
                lawTestValueWithGamma γ T i d Z q X ν b s 0 B) ∧
            ((∀ B ∈ rivalsOf i, 0 ≤ lawExpectedLocalScoreWithGamma γ T i d Z q X ν b s 0 B B) →
              lawTestPassesWithGamma γ T i d Z q X ν b s 0) := by
        intro q _ X ν hν
        set qNew := exposureUpdate q (d i) 0
        set XNew := indepCoverageUpdate X (d i) 0
        have hle : ∀ B ∈ rivalsOf i,
            lawExpectedLocalScoreWithGamma γ T i d Z q X ν b s 0 B B ≤
              lawTestValueWithGamma γ T i d Z q X ν b s 0 B := by
          intro B hB
          have hinner : ∀ p : (V → ℝ) × ℝ,
              (∫ v : ℝ, localScoreWithGamma γ T ((permanentOrderOfKeys p.1).keyClass i)
                (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i)
                (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i)
                (alg1PredMass d (permanentOrderOfKeys p.1) i) (d i) (Z (permanentOrderOfKeys p.1))
                q X b s 0 v ∂(ν (extendedPermanentOrder p.1 p.2))) =
              (b + s) * ((∫ v : ℝ, T.eval ((permanentOrderOfKeys p.1).keyClass i)
                (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i) q v
                ∂(ν (extendedPermanentOrder p.1 p.2))) - T.evalBaseline q * X) -
              s * ((∫ v : ℝ, posteriorOp (alg1PredMass d (permanentOrderOfKeys p.1) i) (d i)
                (Z (permanentOrderOfKeys p.1)) 0
                (fun u => T.eval ((permanentOrderOfKeys p.1).keyClass i)
                  (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i) qNew u) v
                ∂(ν (extendedPermanentOrder p.1 p.2))) - T.evalBaseline qNew * XNew) := by
            intro p
            set π := permanentOrderOfKeys p.1
            set πExt := extendedPermanentOrder p.1 p.2
            set eB := rivalIndicatorWithPhantom π p.1 p.2 B i
            have ⟨hprob, hsupp⟩ := hν πExt
            haveI := hprob
            have hFi : Integrable (fun v : ℝ => T.eval (π.keyClass i) eB q v) (ν πExt) :=
              integrable_of_continuousOn_Icc hsupp (continuous_eval _ _ _ _).continuousOn
            have hPi : Integrable (fun v : ℝ =>
                posteriorOp (alg1PredMass d π i) (d i) (Z π) 0
                  (fun u => T.eval (π.keyClass i) eB qNew u) v) (ν πExt) :=
              integrable_of_continuousOn_Icc hsupp
                (continuousOn_posteriorOp_eval T _ _ _ _ _ (hZ π).1.1)
            unfold localScoreWithGamma
            simp only [zero_mul, zero_add]
            change (∫ v : ℝ,
                (b + s) * (T.eval (π.keyClass i) eB q v - T.evalBaseline q * X) -
                s * (posteriorOp (alg1PredMass d π i) (d i) (Z π) 0
                  (fun u => T.eval (π.keyClass i) eB qNew u) v - T.evalBaseline qNew * XNew)
                ∂(ν πExt)) = _
            have hi1 : Integrable (fun v : ℝ =>
                (b + s) * (T.eval (π.keyClass i) eB q v - T.evalBaseline q * X)) (ν πExt) :=
              (hFi.sub (integrable_const _)).const_mul _
            have hi2 : Integrable (fun v : ℝ =>
                s * (posteriorOp (alg1PredMass d π i) (d i) (Z π) 0
                  (fun u => T.eval (π.keyClass i) eB qNew u) v - T.evalBaseline qNew * XNew))
                (ν πExt) :=
              (hPi.sub (integrable_const _)).const_mul _
            rw [integral_sub hi1 hi2,
              integral_const_mul, integral_const_mul,
              integral_sub hFi (integrable_const _),
              integral_sub hPi (integrable_const _),
              integral_const, integral_const, probReal_univ, one_smul, one_smul]
          have hFo : Integrable (fun p : (V → ℝ) × ℝ =>
              ∫ v : ℝ, T.eval ((permanentOrderOfKeys p.1).keyClass i)
                (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i) q v
                ∂(ν (extendedPermanentOrder p.1 p.2))) (keyMeasureWithPhantom V) :=
            integrable_of_finite_comp _ (htrip_meas B)
              (fun t => ∫ v : ℝ, T.eval (t.1.keyClass i) t.2.2 q v ∂(ν t.2.1))
          have hPo : Integrable (fun p : (V → ℝ) × ℝ =>
              ∫ v : ℝ, posteriorOp (alg1PredMass d (permanentOrderOfKeys p.1) i) (d i)
                (Z (permanentOrderOfKeys p.1)) 0
                (fun u => T.eval ((permanentOrderOfKeys p.1).keyClass i)
                  (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i) qNew u) v
                ∂(ν (extendedPermanentOrder p.1 p.2))) (keyMeasureWithPhantom V) :=
            integrable_of_finite_comp _ (htrip_meas B)
              (fun t => ∫ v : ℝ, posteriorOp (alg1PredMass d t.1 i) (d i) (Z t.1) 0
                (fun u => T.eval (t.1.keyClass i) t.2.2 qNew u) v ∂(ν t.2.1))
          have hls : lawExpectedLocalScoreWithGamma γ T i d Z q X ν b s 0 B B =
              (b + s) * (lawRivalExpectedCost T q i ν B - T.evalBaseline q * X) -
              s * (lawPosteriorExpectedCost T q i d Z ν 0 B - T.evalBaseline qNew * XNew) := by
            unfold lawExpectedLocalScoreWithGamma
            simp_rw [hinner]
            have ho1 : Integrable (fun p : (V → ℝ) × ℝ =>
                (b + s) * ((∫ v : ℝ, T.eval ((permanentOrderOfKeys p.1).keyClass i)
                  (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i) q v
                  ∂(ν (extendedPermanentOrder p.1 p.2))) - T.evalBaseline q * X))
                (keyMeasureWithPhantom V) :=
              (hFo.sub (integrable_const _)).const_mul _
            have ho2 : Integrable (fun p : (V → ℝ) × ℝ =>
                s * ((∫ v : ℝ, posteriorOp (alg1PredMass d (permanentOrderOfKeys p.1) i) (d i)
                  (Z (permanentOrderOfKeys p.1)) 0
                  (fun u => T.eval ((permanentOrderOfKeys p.1).keyClass i)
                    (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i) qNew u) v
                  ∂(ν (extendedPermanentOrder p.1 p.2))) - T.evalBaseline qNew * XNew))
                (keyMeasureWithPhantom V) :=
              (hPo.sub (integrable_const _)).const_mul _
            rw [integral_sub ho1 ho2,
              integral_const_mul, integral_const_mul,
              integral_sub hFo (integrable_const _),
              integral_sub hPo (integrable_const _),
              integral_const, integral_const, probReal_univ, one_smul, one_smul]
            rfl
          rw [hls]
          simp only [lawTestValueWithGamma, testValueFromExpWithGamma, zero_mul, zero_add]
          have hsup : lawRivalExpectedCost T q i ν B ≤
              (rivalsOf i).sup'
                ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
                (fun A => lawRivalExpectedCost T q i ν A) :=
            Finset.le_sup' (fun A => lawRivalExpectedCost T q i ν A) hB
          change (b + s) * (lawRivalExpectedCost T q i ν B - T.evalBaseline q * X) -
              s * (lawPosteriorExpectedCost T q i d Z ν 0 B - T.evalBaseline qNew * XNew) ≤
            (b + s) * (_ - T.evalBaseline q * X) -
              s * (lawPosteriorExpectedCost T q i d Z ν 0 B - T.evalBaseline qNew * XNew)
          nlinarith
        exact ⟨hle, fun hnn B hB => (hnn B hB).trans (hle B hB)⟩
      refine ⟨hlaw, fun hall q hq X hX ν hν => ?_⟩
      exact (hlaw q hq X ν (fun πExt =>
        ⟨(hν πExt).1.1, (hν πExt).1.2.mono fun _ hv => meshPoints_subset_Icc hv⟩)).2
        (hall q hq X hX ν hν)

end UL.Proof_clm_5_3_automatic

namespace UL

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_5_3_automatic (h_lem_4_2 : S_lem_4_2) (h_lem_5_1 : S_lem_5_1) (h_rem_5_5 : S_rem_5_5) : S_clm_5_3_automatic :=
  Proof_clm_5_3_automatic.full_check h_lem_5_1

end UL
