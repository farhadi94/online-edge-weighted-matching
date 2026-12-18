import UL.Proof.clm_e2.Spec
import UL.Proof.clm_b1_cuts.H1

set_option autoImplicit false

/-! Measure-theoretic reduction of `S_clm_e2` (`meshTestPasses` on `r⁰(1 - t)`)
to the finite-dimensional predicate `DiscretePointOK`. -/

namespace UL.Proof_clm_e2

open MeasureTheory

/-! ### 1. Basic control, mesh points, predecessor mass, and constants -/

private lemma sec7M_eq : sec7M = 33 / 50 := by
  norm_num [sec7M, sec7MQ]

private lemma targetGamma_eq : targetGamma = 3 / 5 := by
  norm_num [targetGamma, targetGammaQ]

private lemma meshPoint_eq (k : ℕ) : meshPoint k = (k : ℝ) / 20 := by
  simp [meshPoint, meshN]

private lemma meshPoint_injective : Function.Injective meshPoint := by
  intro a b hab
  simp only [meshPoint_eq] at hab
  have h : (a : ℝ) = (b : ℝ) := by linarith
  exact_mod_cast h

private lemma one_sub_meshPoint (j : Fin 21) :
    1 - meshPoint j.val = meshPoint (20 - j.val) := by
  rw [meshPoint_eq, meshPoint_eq, Nat.cast_sub (by omega : j.val ≤ 20)]
  push_cast
  ring

private lemma meshInterp_meshPoint (f : ℕ → ℝ) {k : ℕ} (hk : k ≤ meshN) :
    meshInterp f (meshPoint k) = f k := by
  have hN : (meshN : ℝ) ≠ 0 := by norm_num [meshN]
  unfold meshInterp
  rw [Finset.sum_eq_single k]
  · simp [meshPoint, mul_div_cancel₀ _ hN]
  · intro m _ hmk
    rw [meshPoint, mul_div_cancel₀ _ hN]
    have h1 : (1 : ℝ) ≤ |(k : ℝ) - (m : ℝ)| := by
      rcases lt_or_gt_of_ne hmk with hlt | hgt
      · have hle : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        exact (by linarith : (1 : ℝ) ≤ (k : ℝ) - (m : ℝ)).trans (le_abs_self _)
      · have hle : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
        exact (by linarith : (1 : ℝ) ≤ -((k : ℝ) - (m : ℝ))).trans (neg_le_abs _)
    rw [max_eq_left (by linarith), mul_zero]
  · intro hk'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk'

private lemma basicControl_one_sub_meshPoint (t x : ℝ) (j : Fin 21) :
    basicControl t x (1 - meshPoint j.val) = gainVal t x j := by
  unfold basicControl smoothedControl
  rw [one_sub_meshPoint j, meshInterp_meshPoint _ (by simp [meshN])]
  rw [← one_sub_meshPoint j, sub_sub_cancel]
  unfold smoothedControlBreakpoint gainVal
  simp only [↓reduceIte, meshPoint_eq]
  set v : ℝ := (j.val : ℝ) / 20
  have h1 : t * (1 - v) + t * v = t := by ring
  have h2 : t * (1 - v) + x * (1 - v) = (x + t) * (1 - v) := by ring
  rcases le_total (t * v) (x * (1 - v)) with h | h
  · rw [min_eq_left h, min_eq_left (by linarith), h1]
  · rw [min_eq_right h, min_eq_right (by linarith), h2]

private lemma posteriorOp_eq_postVal (x t : ℝ) (Z : ℝ → ℝ) (σ : ℝ) (G : ℝ → ℝ) (v : ℝ) :
    posteriorOp x t Z σ G v = postVal x t (Z (1 - v)) σ v G := by
  simp only [posteriorOp, postVal, branchCoverage1, branchCoverage0]
  rw [show 1 - (x + t) = 1 - x - t by ring]

private lemma alg1PredMass_eq_predecessorMass {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (π : PermanentOrder V) (i : V) :
    alg1PredMass d π i = predecessorMass d π.precedes i := by
  unfold alg1PredMass predecessorMass PermanentOrder.precedes
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [lt_irrefl, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : π.rank j < π.rank i <;> simp [h]

private lemma eval_fin2_eq (g : Fin 2 → ℝ) (e : Fin 2) :
    g e = g 0 + (e.val : ℝ) * (g 1 - g 0) := by
  fin_cases e <;> simp

/-! ### 2. Mesh laws and `IsMeshProbVec` -/

private lemma integral_of_isMeshLaw {μ : Measure ℝ} (hμ : IsMeshLaw μ) (f : ℝ → ℝ) :
    ∫ v, f v ∂μ = ∑ j : Fin 21, μ.real {meshPoint j.val} * f (meshPoint j.val) := by
  haveI : IsProbabilityMeasure μ := hμ.1
  have hae : f =ᵐ[μ] fun v =>
      ∑ j : Fin 21, ({meshPoint j.val} : Set ℝ).indicator (fun _ => f (meshPoint j.val)) v := by
    filter_upwards [hμ.2] with v hv
    rcases hv with ⟨k, hk, rfl⟩
    let j₀ : Fin 21 := ⟨k, by simp [meshN] at hk; omega⟩
    rw [Finset.sum_eq_single j₀]
    · simp [j₀]
    · intro j _ hj
      refine Set.indicator_of_notMem ?_ _
      intro hmem
      exact hj (Fin.ext (meshPoint_injective (Set.mem_singleton_iff.mp hmem)).symm)
    · intro h
      exact absurd (Finset.mem_univ j₀) h
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin 21)),
      Integrable (({meshPoint j.val} : Set ℝ).indicator (fun _ => f (meshPoint j.val))) μ :=
    fun j _ => (integrable_const (f (meshPoint j.val))).indicator
      (measurableSet_singleton (meshPoint j.val))
  rw [integral_congr_ae hae, integral_finset_sum Finset.univ hint]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator (measurableSet_singleton (meshPoint j.val)),
    setIntegral_const, smul_eq_mul]

private lemma measureReal_univ_of_prob {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] : μ.real Set.univ = 1 := by
  rw [Measure.real_def, measure_univ, ENNReal.toReal_one]

private lemma isMeshProbVec_of_isMeshLawFor {q X : ℝ} {μ : Measure ℝ}
    (hμ : IsMeshLawFor q X μ) :
    IsMeshProbVec X (min 1 q) (fun j => μ.real {meshPoint j.val}) := by
  haveI : IsProbabilityMeasure μ := hμ.1.1
  have hsum : ∑ j : Fin 21, μ.real {meshPoint j.val} = 1 := by
    have h1 := integral_of_isMeshLaw hμ.1 (fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, smul_eq_mul, measureReal_univ_of_prob μ] at h1
    exact h1.symm
  have hmean : ∑ j : Fin 21, μ.real {meshPoint j.val} * ((j.val : ℝ) / 20) = ∫ v, v ∂μ := by
    have h1 := integral_of_isMeshLaw hμ.1 (fun v => v)
    simp only [meshPoint_eq] at h1
    exact h1.symm
  refine ⟨fun _ => ENNReal.toReal_nonneg, hsum, ?_, ?_⟩
  · rw [hmean]; exact hμ.2.1
  · rw [hmean]; simpa [exposureUpper] using hμ.2.2

private lemma isMeshProbVec_dummy {X u : ℝ} (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hXu : X ≤ u) :
    IsMeshProbVec X u (fun j : Fin 21 => if j = 0 then 1 - X else if j = 20 then X else 0) := by
  have hsub : ({(0 : Fin 21), 20} : Finset (Fin 21)) ⊆ Finset.univ := Finset.subset_univ _
  have hne : (0 : Fin 21) ≠ 20 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only
    split_ifs <;> linarith
  · rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hne]
      simp [hne.symm]
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [hj.1, hj.2]
  · rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hne]
      norm_num [hne.symm]
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [hj.1, hj.2]
  · rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hne]
      norm_num [hne.symm]
      exact hXu
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [hj.1, hj.2]

/-! ### 3. Key measures, `extendKeysWithPhantom`, marginals, and a.e. injectivity -/

private lemma uniformUnitMeasure_eq_u01 : uniformUnitMeasure = ClmB1Cuts.u01 := by
  unfold uniformUnitMeasure ClmB1Cuts.u01 ProbabilityTheory.cond
  rw [Real.volume_Icc]
  norm_num

private lemma isProbabilityMeasure_keyMeasureWithPhantom (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasureWithPhantom V) := by
  unfold keyMeasureWithPhantom keyMeasure
  rw [uniformUnitMeasure_eq_u01]
  infer_instance

private lemma measurable_extendKeysWithPhantom (V : Type*) :
    Measurable (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) := by
  refine measurable_pi_lambda _ fun w => ?_
  cases w with
  | base v => exact (measurable_pi_apply v).comp measurable_fst
  | phantom => exact measurable_snd

private lemma measurePreserving_extendKeysWithPhantom (V : Type*) [Fintype V] :
    MeasurePreserving (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2)
      (keyMeasureWithPhantom V)
      (Measure.pi (fun _ : WithPhantom V => ClmB1Cuts.u01)) := by
  refine ⟨measurable_extendKeysWithPhantom V, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (measurable_extendKeysWithPhantom V) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun v : V => s (.base v)) ×ˢ s .phantom := by
    ext ⟨θ, θph⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h; exact ⟨fun v => h (.base v), h .phantom⟩
    · rintro ⟨h1, h2⟩ (v | _)
      · exact h1 v
      · exact h2
  rw [hpre, keyMeasureWithPhantom, keyMeasure, uniformUnitMeasure_eq_u01,
    Measure.prod_prod, Measure.pi_pi]
  rw [← (WithPhantom.equivOption V).symm.prod_comp (fun w => ClmB1Cuts.u01 (s w)),
    Fintype.prod_option, mul_comm]
  rfl

private lemma measurePreserving_pi_comp_emb {W ι : Type*} [Fintype W] [Fintype ι]
    (emb : ι → W) (hinj : Function.Injective emb) :
    MeasurePreserving (fun (φ : W → ℝ) (k : ι) => φ (emb k))
      (Measure.pi (fun _ : W => ClmB1Cuts.u01))
      (Measure.pi (fun _ : ι => ClmB1Cuts.u01)) := by
  classical
  have hm : Measurable (fun (φ : W → ℝ) (k : ι) => φ (emb k)) :=
    measurable_pi_lambda _ fun k => measurable_pi_apply (emb k)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let t : W → Set ℝ := fun w => if h : ∃ k : ι, emb k = w then s h.choose else Set.univ
  have hpre : (fun (φ : W → ℝ) (k : ι) => φ (emb k)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext φ
    simp only [Set.mem_preimage, Set.mem_univ_pi, t]
    constructor
    · intro h w
      split_ifs with hw
      · have hk := h hw.choose
        rwa [hw.choose_spec] at hk
      · trivial
    · intro h k
      have hk := h (emb k)
      have hex : ∃ k' : ι, emb k' = emb k := ⟨k, rfl⟩
      rw [dif_pos hex] at hk
      rwa [hinj hex.choose_spec] at hk
  rw [hpre, Measure.pi_pi]
  have hsub : (∏ w : W, ClmB1Cuts.u01 (t w)) =
      ∏ w ∈ Finset.univ.image emb, ClmB1Cuts.u01 (t w) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun w _ hw => ?_
    have hnot : ¬ ∃ k : ι, emb k = w := by
      simpa [Finset.mem_image] using hw
    simp [t, hnot, measure_univ]
  rw [hsub, Finset.prod_image (fun a _ b _ h => hinj h)]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hex : ∃ k' : ι, emb k' = emb k := ⟨k, rfl⟩
  simp only [t, dif_pos hex, hinj hex.choose_spec]

private lemma measurePreserving_option_split (n : ℕ) :
    MeasurePreserving (fun ψ : Option (Fin n) → ℝ => (ψ none, fun r : Fin n => ψ (some r)))
      (Measure.pi (fun _ : Option (Fin n) => ClmB1Cuts.u01))
      (ClmB1Cuts.u01.prod (Measure.pi (fun _ : Fin n => ClmB1Cuts.u01))) := by
  let fwd : ℝ × (Fin n → ℝ) → Option (Fin n) → ℝ := fun p o =>
    match o with
    | none => p.1
    | some r => p.2 r
  let bwd : (Option (Fin n) → ℝ) → ℝ × (Fin n → ℝ) := fun ψ =>
    (ψ none, fun r => ψ (some r))
  have hfwd_m : Measurable fwd := by
    refine measurable_pi_lambda _ fun o => ?_
    cases o with
    | none => exact measurable_fst
    | some r => exact (measurable_pi_apply r).comp measurable_snd
  have hbwd_m : Measurable bwd :=
    (measurable_pi_apply none).prodMk
      (measurable_pi_lambda _ fun r => measurable_pi_apply (some r))
  have hfwd_eq : Measure.map fwd
      (ClmB1Cuts.u01.prod (Measure.pi (fun _ : Fin n => ClmB1Cuts.u01))) =
      Measure.pi (fun _ : Option (Fin n) => ClmB1Cuts.u01) := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply hfwd_m (MeasurableSet.univ_pi hs)]
    have hpre : fwd ⁻¹' Set.univ.pi s = s none ×ˢ Set.univ.pi (fun r : Fin n => s (some r)) := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, fwd]
      constructor
      · intro h; exact ⟨h none, fun r => h (some r)⟩
      · rintro ⟨h1, h2⟩ (_ | r)
        · exact h1
        · exact h2 r
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Fintype.prod_option]
  refine ⟨hbwd_m, ?_⟩
  change Measure.map bwd _ = _
  rw [← hfwd_eq, Measure.map_map hbwd_m hfwd_m]
  have hcomp : bwd ∘ fwd = id := by
    ext ⟨x, y⟩ <;> rfl
  rw [hcomp, Measure.map_id]

private lemma measurePreserving_marginal_option {W : Type*} [Fintype W] {n : ℕ}
    (emb : Option (Fin n) → W) (hinj : Function.Injective emb) :
    MeasurePreserving (fun φ : W → ℝ => (φ (emb none), fun r : Fin n => φ (emb (some r))))
      (Measure.pi (fun _ : W => ClmB1Cuts.u01))
      (ClmB1Cuts.u01.prod (Measure.pi (fun _ : Fin n => ClmB1Cuts.u01))) :=
  (measurePreserving_option_split n).comp (measurePreserving_pi_comp_emb emb hinj)

private lemma pi_u01_eq_coord_null {W : Type*} [Fintype W] {u v : W} (huv : u ≠ v) :
    Measure.pi (fun _ : W => ClmB1Cuts.u01) {φ : W → ℝ | φ u = φ v} = 0 := by
  let emb : Option (Fin 1) → W := fun o =>
    match o with
    | none => u
    | some _ => v
  have hinj : Function.Injective emb := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some _ => exact absurd hab huv
    | some r =>
      cases b with
      | none => exact absurd hab.symm huv
      | some s => exact congrArg some (Subsingleton.elim r s)
  have hmp := measurePreserving_marginal_option emb hinj
  let D : Set (ℝ × (Fin 1 → ℝ)) := {q | q.1 = q.2 0}
  have hD : MeasurableSet D :=
    measurableSet_eq_fun measurable_fst ((measurable_pi_apply 0).comp measurable_snd)
  have hpre : {φ : W → ℝ | φ u = φ v} =
      (fun φ : W → ℝ => (φ (emb none), fun r : Fin 1 => φ (emb (some r)))) ⁻¹' D := rfl
  rw [hpre, ← Measure.map_apply hmp.measurable hD, hmp.map_eq, Measure.prod_apply hD]
  have hslice : ∀ x : ℝ,
      Measure.pi (fun _ : Fin 1 => ClmB1Cuts.u01) (Prod.mk x ⁻¹' D) = 0 := by
    intro x
    have hs : Prod.mk x ⁻¹' D = Set.univ.pi (fun _ : Fin 1 => ({x} : Set ℝ)) := by
      ext y
      simp only [Set.mem_preimage, D, Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_singleton_iff]
      constructor
      · intro h r; fin_cases r; exact h.symm
      · intro h; exact (h 0).symm
    rw [hs, Measure.pi_pi, Fin.prod_univ_one, Proof_clm_b1_cuts.u01_singleton]
  simp [hslice]

private lemma ae_injective_extendKeysWithPhantom (V : Type*) [Fintype V] :
    ∀ᵐ p ∂(keyMeasureWithPhantom V), Function.Injective (extendKeysWithPhantom p.1 p.2) := by
  classical
  let bad : Set (WithPhantom V → ℝ) := {φ | ¬ Function.Injective φ}
  have hbad_eq : bad = ⋃ u : WithPhantom V, ⋃ v : WithPhantom V,
      if u = v then ∅ else {φ : WithPhantom V → ℝ | φ u = φ v} := by
    ext φ
    simp only [bad, Set.mem_setOf_eq, Function.Injective, not_forall, Set.mem_iUnion]
    constructor
    · rintro ⟨u, v, huv, hne⟩
      exact ⟨u, v, by simp [hne, huv]⟩
    · rintro ⟨u, v, h⟩
      by_cases hne : u = v
      · simp [hne] at h
      · simp only [hne, ↓reduceIte, Set.mem_setOf_eq] at h
        exact ⟨u, v, h, hne⟩
  have hbad_meas : MeasurableSet bad := by
    rw [hbad_eq]
    refine MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v => ?_
    split_ifs
    · exact MeasurableSet.empty
    · exact measurableSet_eq_fun (measurable_pi_apply u) (measurable_pi_apply v)
  have hbad_null : Measure.pi (fun _ : WithPhantom V => ClmB1Cuts.u01) bad = 0 := by
    rw [hbad_eq]
    refine measure_iUnion_null fun u => measure_iUnion_null fun v => ?_
    split_ifs with h
    · exact measure_empty
    · exact pi_u01_eq_coord_null h
  rw [ae_iff]
  have hmp := measurePreserving_extendKeysWithPhantom V
  change keyMeasureWithPhantom V
    ((fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) ⁻¹' bad) = 0
  rw [← Measure.map_apply hmp.measurable hbad_meas, hmp.map_eq, hbad_null]

/-! ### 4. `permanentOrderOfKeys` characterization, measurability, and integrability -/

private lemma permanentOrderOfKeys_keyClass {W : Type*} [Fintype W] (θ : W → ℝ) (w : W) :
    (permanentOrderOfKeys θ).keyClass w = keyClassOfKey (θ w) := rfl

private lemma permanentOrderOfKeys_rank_lt_iff {W : Type*} [Fintype W] (θ : W → ℝ) (u v : W) :
    (permanentOrderOfKeys θ).rank u < (permanentOrderOfKeys θ).rank v ↔
      θ u < θ v ∨ (θ u = θ v ∧ Fintype.equivFin W u < Fintype.equivFin W v) := by
  let e₀ : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let f : W → Lex (ℝ × Fin (Fintype.card W)) := fun w => toLex (θ w, e₀ w)
  have h_inj : Function.Injective f := fun a b hab => by
    have h1 : (θ a, e₀ a) = (θ b, e₀ b) := ofLex.injective hab
    exact e₀.injective (Prod.ext_iff.mp h1).2
  letI : LinearOrder W := LinearOrder.lift' f h_inj
  let iso : Fin (Fintype.card W) ≃o W := monoEquivOfFin W rfl
  change iso.symm u < iso.symm v ↔ _
  rw [iso.symm.lt_iff_lt]
  change f u < f v ↔ _
  exact Prod.Lex.lt_iff

private lemma permanentOrderOfKeys_precedes_iff_of_inj {W : Type*} [Fintype W]
    {θ : W → ℝ} (hinj : Function.Injective θ) (u v : W) :
    (permanentOrderOfKeys θ).precedes u v ↔ θ u < θ v := by
  unfold PermanentOrder.precedes
  rw [permanentOrderOfKeys_rank_lt_iff]
  constructor
  · rintro (hlt | ⟨heq, hlt⟩)
    · exact hlt
    · exact absurd (hinj heq ▸ hlt) (lt_irrefl _)
  · exact Or.inl

private lemma rivalPrecedes_iff_of_inj {V : Type*} [Fintype V]
    {θ : V → ℝ} {θph : ℝ} (hinj : Function.Injective θ) (A : WithPhantom V) (i : V) :
    rivalPrecedes (permanentOrderOfKeys θ) θ θph A i ↔
      extendKeysWithPhantom θ θph A < θ i := by
  cases A with
  | base j => exact permanentOrderOfKeys_precedes_iff_of_inj hinj j i
  | phantom => rfl

private lemma strictMono_fin_id_le {n : ℕ} (g : Fin n → Fin n) (hg : StrictMono g) :
    ∀ k : Fin n, k.val ≤ (g k).val := by
  have haux : ∀ m : ℕ, ∀ hm : m < n, m ≤ (g ⟨m, hm⟩).val := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have h1 := ih (Nat.lt_of_succ_lt hm)
      have h2 : (g ⟨m, Nat.lt_of_succ_lt hm⟩).val < (g ⟨m + 1, hm⟩).val :=
        hg (show (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin n) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
      omega
  intro k
  exact haux k.val k.isLt

private lemma equiv_fin_eq_of_lt {W : Type*} {n : ℕ} (e₁ e₂ : W ≃ Fin n)
    (h : ∀ u v : W, e₁ u < e₁ v → e₂ u < e₂ v) : e₁ = e₂ := by
  let σ : Fin n ≃ Fin n := e₁.symm.trans e₂
  have hσ : StrictMono σ := by
    intro a b hab
    exact h (e₁.symm a) (e₁.symm b) (by simpa using hab)
  have hσ_symm : StrictMono σ.symm := by
    intro a b hab
    by_contra hle
    have hle' : σ.symm b ≤ σ.symm a := not_lt.mp hle
    have := hσ.monotone hle'
    simp only [Equiv.apply_symm_apply] at this
    exact not_lt_of_ge this hab
  ext u
  have h1 := strictMono_fin_id_le σ hσ (e₁ u)
  have h2 := strictMono_fin_id_le σ.symm hσ_symm (σ (e₁ u))
  simp only [Equiv.symm_apply_apply] at h2
  have heq : (σ (e₁ u)).val = (e₁ u).val := le_antisymm h2 h1
  simpa [σ] using heq.symm

private lemma permanentOrderOfKeys_eq_iff {W : Type*} [Fintype W]
    (θ : W → ℝ) (π : PermanentOrder W) :
    permanentOrderOfKeys θ = π ↔
      (∀ w : W, keyClassOfKey (θ w) = π.keyClass w) ∧
      (∀ u v : W, π.rank u < π.rank v →
        θ u < θ v ∨ (θ u = θ v ∧ Fintype.equivFin W u < Fintype.equivFin W v)) := by
  constructor
  · rintro rfl
    exact ⟨fun w => rfl, fun u v h => (permanentOrderOfKeys_rank_lt_iff θ u v).mp h⟩
  · rintro ⟨hcls, hrk⟩
    apply (PermanentOrder.equivSubtype W).injective
    apply Subtype.ext
    apply Prod.ext
    · exact (equiv_fin_eq_of_lt π.rank (permanentOrderOfKeys θ).rank fun u v h =>
        (permanentOrderOfKeys_rank_lt_iff θ u v).mpr (hrk u v h)).symm
    · exact funext hcls

private lemma measurable_permanentOrderOfKeys (W : Type*) [Fintype W] :
    Measurable (permanentOrderOfKeys (V := W)) := by
  intro s _
  have hs : permanentOrderOfKeys ⁻¹' s = ⋃ π ∈ s, permanentOrderOfKeys ⁻¹' {π} := by
    ext θ; simp
  rw [hs]
  refine MeasurableSet.biUnion (Set.to_countable s) fun π _ => ?_
  have hpre : permanentOrderOfKeys ⁻¹' ({π} : Set (PermanentOrder W)) =
      (⋂ w : W, {θ : W → ℝ | keyClassOfKey (θ w) = π.keyClass w}) ∩
      (⋂ u : W, ⋂ v : W,
        if π.rank u < π.rank v then
          {θ : W → ℝ | θ u < θ v} ∪
            ({θ : W → ℝ | θ u = θ v} ∩
              {θ : W → ℝ | Fintype.equivFin W u < Fintype.equivFin W v})
        else Set.univ) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, permanentOrderOfKeys_eq_iff,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    refine and_congr_right fun _ => forall_congr' fun u => forall_congr' fun v => ?_
    split_ifs with h <;> simp [h]
  rw [hpre]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun w =>
      (Proof_clm_b1_cuts.keyClassOfKey_measurableSet (π.keyClass w)).preimage
        (measurable_pi_apply w)
  · refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_
    split_ifs
    · exact (measurableSet_lt (measurable_pi_apply u) (measurable_pi_apply v)).union
        ((measurableSet_eq_fun (measurable_pi_apply u) (measurable_pi_apply v)).inter
          (MeasurableSet.const _))
    · exact MeasurableSet.univ

private lemma measurable_extendedPermanentOrder (V : Type*) [Fintype V] :
    Measurable (fun p : (V → ℝ) × ℝ => extendedPermanentOrder p.1 p.2) :=
  (measurable_permanentOrderOfKeys (WithPhantom V)).comp (measurable_extendKeysWithPhantom V)

private lemma measurableSet_rivalIndicator_eq {V : Type*} [Fintype V]
    (A : WithPhantom V) (i : V) (e : Fin 2) :
    MeasurableSet {p : (V → ℝ) × ℝ |
      rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 A i = e} := by
  have hprec : MeasurableSet {p : (V → ℝ) × ℝ |
      rivalPrecedes (permanentOrderOfKeys p.1) p.1 p.2 A i} := by
    cases A with
    | base j =>
      have hm : Measurable (fun p : (V → ℝ) × ℝ => permanentOrderOfKeys p.1) :=
        (measurable_permanentOrderOfKeys V).comp measurable_fst
      exact hm (show MeasurableSet {π : PermanentOrder V | π.precedes j i} from trivial)
    | phantom =>
      exact measurableSet_lt measurable_snd ((measurable_pi_apply i).comp measurable_fst)
  fin_cases e
  · have heq : {p : (V → ℝ) × ℝ |
        rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 A i = 0} =
        {p : (V → ℝ) × ℝ | rivalPrecedes (permanentOrderOfKeys p.1) p.1 p.2 A i}ᶜ := by
      ext p; simp [rivalIndicatorWithPhantom]
    exact heq ▸ hprec.compl
  · have heq : {p : (V → ℝ) × ℝ |
        rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 A i = 1} =
        {p : (V → ℝ) × ℝ | rivalPrecedes (permanentOrderOfKeys p.1) p.1 p.2 A i} := by
      ext p; simp [rivalIndicatorWithPhantom]
    exact heq ▸ hprec

private lemma integrable_of_finite_fibers {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → α}
    (hg : ∀ a : α, MeasurableSet {ω | g ω = a}) (f : α → ℝ) :
    Integrable (fun ω => f (g ω)) μ := by
  classical
  cases nonempty_fintype α
  have heq : (fun ω => f (g ω)) =
      fun ω => ∑ a : α, ({ω' | g ω' = a}).indicator (fun _ => f a) ω := by
    ext ω
    rw [Finset.sum_eq_single (g ω)]
    · simp
    · intro a _ ha
      exact Set.indicator_of_notMem (show ω ∉ {ω' | g ω' = a} from Ne.symm ha) _
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [heq]
  exact integrable_finset_sum _ fun a _ => (integrable_const (f a)).indicator (hg a)

/-! ### 5. Arc encoding and exact arc probabilities -/

private def mkArc (pos τ : Fin 4) (e : Fin 2) : Fin 32 :=
  ⟨pos.val * 8 + τ.val * 2 + e.val, by omega⟩

private lemma arcPos_mkArc (pos τ : Fin 4) (e : Fin 2) : arcPos (mkArc pos τ e) = pos := by
  ext; dsimp [arcPos, mkArc]; omega

private lemma arcTau_mkArc (pos τ : Fin 4) (e : Fin 2) : arcTau (mkArc pos τ e) = τ := by
  ext; dsimp [arcTau, mkArc]; omega

private lemma arcBit_mkArc (pos τ : Fin 4) (e : Fin 2) : arcBit (mkArc pos τ e) = e := by
  ext; dsimp [arcBit, mkArc]; omega

private lemma mkArc_eq_iff (pos τ : Fin 4) (e : Fin 2) (a : Fin 32) :
    mkArc pos τ e = a ↔ pos = arcPos a ∧ τ = arcTau a ∧ e = arcBit a := by
  constructor
  · rintro rfl
    exact ⟨(arcPos_mkArc _ _ _).symm, (arcTau_mkArc _ _ _).symm, (arcBit_mkArc _ _ _).symm⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ext; dsimp [mkArc, arcPos, arcTau, arcBit]; omega

private def posOfBits (two b0 b1 : Bool) : Fin 4 :=
  match two, b0, b1 with
  | false, false, _ => 0
  | false, true, _ => 1
  | true, false, false => 0
  | true, true, true => 1
  | true, true, false => 2
  | true, false, true => 3

private lemma posBit0Nat_posOfBits (two b0 b1 : Bool) :
    posBit0Nat two (posOfBits two b0 b1) = if b0 then 1 else 0 := by
  cases two <;> cases b0 <;> cases b1 <;> rfl

private lemma posBit1Nat_posOfBits_true (b0 b1 : Bool) :
    posBit1Nat true (posOfBits true b0 b1) = if b1 then 1 else 0 := by
  cases b0 <;> cases b1 <;> rfl

private lemma posOfBits_false_eq_iff (b0 b1 : Bool) (pos : Fin 4) :
    posOfBits false b0 b1 = pos ↔ pos.val < 2 ∧ (b0 = true ↔ posBit0Nat false pos = 1) := by
  cases b0 <;> cases b1 <;> fin_cases pos <;> decide

private lemma posOfBits_true_eq_iff (b0 b1 : Bool) (pos : Fin 4) :
    posOfBits true b0 b1 = pos ↔
      (b0 = true ↔ posBit0Nat true pos = 1) ∧ (b1 = true ↔ posBit1Nat true pos = 1) := by
  cases b0 <;> cases b1 <;> fin_cases pos <;> decide

private lemma posBit0Nat_le_one (two : Bool) (pos : Fin 4) : posBit0Nat two pos ≤ 1 := by
  cases two <;> fin_cases pos <;> decide

private lemma posBit1Nat_le_one (two : Bool) (pos : Fin 4) : posBit1Nat two pos ≤ 1 := by
  cases two <;> fin_cases pos <;> decide

private lemma ite_fin2_eq_iff (P : Prop) [Decidable P] (e : Fin 2) :
    (if P then (1 : Fin 2) else 0) = e ↔ (P ↔ e.val = 1) := by
  by_cases h : P <;> fin_cases e <;> simp [h]

private noncomputable def arcOfPhi {V : Type*} (two : Bool) (i r₀ r₁ : V)
    (B : WithPhantom V) (φ : WithPhantom V → ℝ) : Fin 32 :=
  open Classical in
  mkArc
    (posOfBits two (decide (φ (.base r₀) < φ (.base i))) (decide (φ (.base r₁) < φ (.base i))))
    (keyClassOfKey (φ (.base i)))
    (if φ B < φ (.base i) then 1 else 0)

private noncomputable def arcOfKeys {V : Type*} (two : Bool) (i r₀ r₁ : V)
    (B : WithPhantom V) (p : (V → ℝ) × ℝ) : Fin 32 :=
  arcOfPhi two i r₀ r₁ B (extendKeysWithPhantom p.1 p.2)

private lemma measurableSet_arcOfPhi_eq {V : Type*} (two : Bool) (i r₀ r₁ : V)
    (B : WithPhantom V) (a : Fin 32) :
    MeasurableSet {φ : WithPhantom V → ℝ | arcOfPhi two i r₀ r₁ B φ = a} := by
  have hlt : ∀ A : WithPhantom V, ∀ b : Nat,
      MeasurableSet {φ : WithPhantom V → ℝ | φ A < φ (.base i) ↔ b = 1} := by
    intro A b
    by_cases hb : b = 1
    · simp only [hb, iff_true]
      exact measurableSet_lt (measurable_pi_apply A) (measurable_pi_apply (WithPhantom.base i))
    · simp only [hb, iff_false, not_lt]
      exact measurableSet_le (measurable_pi_apply (WithPhantom.base i)) (measurable_pi_apply A)
  have hcls : MeasurableSet {φ : WithPhantom V → ℝ | keyClassOfKey (φ (.base i)) = arcTau a} :=
    (Proof_clm_b1_cuts.keyClassOfKey_measurableSet (arcTau a)).preimage
      (measurable_pi_apply (WithPhantom.base i))
  cases two
  · have heq : {φ : WithPhantom V → ℝ | arcOfPhi false i r₀ r₁ B φ = a} =
        ({φ | (arcPos a).val < 2} ∩
          {φ | φ (.base r₀) < φ (.base i) ↔ posBit0Nat false (arcPos a) = 1}) ∩
        ({φ | keyClassOfKey (φ (.base i)) = arcTau a} ∩
          {φ | φ B < φ (.base i) ↔ (arcBit a).val = 1}) := by
      ext φ
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, arcOfPhi, mkArc_eq_iff,
        posOfBits_false_eq_iff, decide_eq_true_eq, ite_fin2_eq_iff]
    rw [heq]
    exact ((MeasurableSet.const _).inter (hlt _ _)).inter (hcls.inter (hlt _ _))
  · have heq : {φ : WithPhantom V → ℝ | arcOfPhi true i r₀ r₁ B φ = a} =
        ({φ | φ (.base r₀) < φ (.base i) ↔ posBit0Nat true (arcPos a) = 1} ∩
          {φ | φ (.base r₁) < φ (.base i) ↔ posBit1Nat true (arcPos a) = 1}) ∩
        ({φ | keyClassOfKey (φ (.base i)) = arcTau a} ∩
          {φ | φ B < φ (.base i) ↔ (arcBit a).val = 1}) := by
      ext φ
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, arcOfPhi, mkArc_eq_iff,
        posOfBits_true_eq_iff, decide_eq_true_eq, ite_fin2_eq_iff]
    rw [heq]
    exact ((hlt _ _).inter (hlt _ _)).inter (hcls.inter (hlt _ _))

private lemma measurableSet_arcOfKeys_eq {V : Type*} (two : Bool) (i r₀ r₁ : V)
    (B : WithPhantom V) (a : Fin 32) :
    MeasurableSet {p : (V → ℝ) × ℝ | arcOfKeys two i r₀ r₁ B p = a} :=
  (measurableSet_arcOfPhi_eq two i r₀ r₁ B a).preimage (measurable_extendKeysWithPhantom V)

private def keyCutNum : Fin 5 → Int
  | 0 => 0
  | 1 => 9
  | 2 => 24
  | 3 => 50
  | 4 => 100

private lemma keyCutPoint_eq_num (c : Fin 5) :
    keyCutPoint c = (keyCutNum c : ℝ) / 100 := by
  fin_cases c <;> norm_num [keyCutPoint, keyCutNum]

private def termScaled (an bn : Int) (k m j : Nat) : Int :=
  let d := k + j + 1
  (if j % 2 = 0 then (1 : Int) else -1) * (m.choose j : Int) *
    ((12 / d : Nat) : Int) * (100 : Int) ^ (4 - d) * (bn ^ d - an ^ d)

private def polyIntScaled (an bn : Int) (k m : Nat) : Int :=
  match m with
  | 0 => termScaled an bn k 0 0
  | 1 => termScaled an bn k 1 0 + termScaled an bn k 1 1
  | 2 => termScaled an bn k 2 0 + termScaled an bn k 2 1 + termScaled an bn k 2 2
  | 3 => termScaled an bn k 3 0 + termScaled an bn k 3 1 + termScaled an bn k 3 2 +
         termScaled an bn k 3 3
  | _ => 0

private def arcPolyScaled (c : Fin 4) (k m : Nat) : Int :=
  polyIntScaled (keyCutNum c.castSucc) (keyCutNum c.succ) k m

private def arcExpectedScaled (two : Bool) (opp : Fin 3) (a : Fin 32) : Int :=
  let pos := arcPos a
  let c := arcTau a
  let e := (arcBit a).val
  let b0 := posBit0Nat two pos
  let b1 := posBit1Nat two pos
  match two, opp with
  | false, 0 =>
    if pos.val < 2 ∧ e = b0 then arcPolyScaled c b0 (1 - b0) else 0
  | false, _ =>
    if pos.val < 2 then arcPolyScaled c (b0 + e) (2 - (b0 + e)) else 0
  | true, 0 =>
    if e = b0 then arcPolyScaled c (b0 + b1) (2 - (b0 + b1)) else 0
  | true, 1 =>
    if e = b1 then arcPolyScaled c (b0 + b1) (2 - (b0 + b1)) else 0
  | true, 2 =>
    arcPolyScaled c (b0 + b1 + e) (3 - (b0 + b1 + e))

private lemma termScaled_div (an bn : Int) (k m j : Nat) (hd : k + j + 1 ≤ 4) :
    (termScaled an bn k m j : ℝ) / 1200000000 =
      (-1 : ℝ) ^ j * (m.choose j : ℝ) *
        (((bn : ℝ) / 100) ^ (k + j + 1) - ((an : ℝ) / 100) ^ (k + j + 1)) /
        ((k + j + 1 : ℕ) : ℝ) := by
  have hsgn : ((if j % 2 = 0 then (1 : Int) else -1 : Int) : ℝ) = (-1 : ℝ) ^ j := by
    rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
    · simp [pow_mul]
    · have hmod : (2 * q + 1) % 2 = 1 := by omega
      simp [hmod, pow_add, pow_mul]
  have hd_cases : k + j + 1 = 1 ∨ k + j + 1 = 2 ∨ k + j + 1 = 3 ∨ k + j + 1 = 4 := by omega
  unfold termScaled
  dsimp only
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat, hsgn]
  rcases hd_cases with h | h | h | h <;> rw [h] <;> norm_num <;> ring

private lemma classPolyIntegral_eq_arcPolyScaled (c : Fin 4) (k m : Nat) (hkm : k + m ≤ 3) :
    ClmB1Cuts.classPolyIntegral (keyCutPoint c.castSucc) (keyCutPoint c.succ) k m =
      (arcPolyScaled c k m : ℝ) / 1200000000 := by
  rw [keyCutPoint_eq_num, keyCutPoint_eq_num]
  unfold ClmB1Cuts.classPolyIntegral arcPolyScaled
  have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm with rfl | rfl | rfl | rfl
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, polyIntScaled]
    rw [← termScaled_div _ _ k 0 0 (by omega)]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, polyIntScaled]
    rw [← termScaled_div _ _ k 1 0 (by omega), ← termScaled_div _ _ k 1 1 (by omega)]
    push_cast; ring
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, polyIntScaled]
    rw [← termScaled_div _ _ k 2 0 (by omega), ← termScaled_div _ _ k 2 1 (by omega),
      ← termScaled_div _ _ k 2 2 (by omega)]
    push_cast; ring
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, polyIntScaled]
    rw [← termScaled_div _ _ k 3 0 (by omega), ← termScaled_div _ _ k 3 1 (by omega),
      ← termScaled_div _ _ k 3 2 (by omega), ← termScaled_div _ _ k 3 3 (by omega)]
    push_cast; ring

private lemma arcWeight_mul_eq_expectedScaled (two : Bool) (opp : Fin 3) :
    ∀ a : Fin 32,
      (arcWeight two opp a : Int) * 1200000000 =
        arcExpectedScaled two opp a * (arcDen two opp : Int) := by
  cases two <;> fin_cases opp <;> decide

private lemma arcExpectedScaled_div_eq (two : Bool) (opp : Fin 3) (a : Fin 32) :
    (arcExpectedScaled two opp a : ℝ) / 1200000000 =
      (arcWeight two opp a : ℝ) / (arcDen two opp : ℝ) := by
  have hden : (arcDen two opp : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (arcDen_pos two opp).ne'
  rw [div_eq_div_iff (by norm_num : (1200000000 : ℝ) ≠ 0) hden]
  have h := arcWeight_mul_eq_expectedScaled two opp a
  have hR : ((arcWeight two opp a : Int) * 1200000000 : ℝ) =
      (arcExpectedScaled two opp a : ℝ) * (arcDen two opp : Int) := by
    exact_mod_cast h
  simpa using hR.symm

private lemma prob_class_subset_emb {W : Type*} [Fintype W] {n : ℕ}
    (emb : Option (Fin n) → W) (hinj : Function.Injective emb)
    (c : Fin 4) (S : Finset (Fin n)) (hn : n ≤ 3) :
    (Measure.pi (fun _ : W => ClmB1Cuts.u01)).real
      {φ : W → ℝ | keyClassOfKey (φ (emb none)) = c ∧
        ∀ r : Fin n, φ (emb (some r)) < φ (emb none) ↔ r ∈ S} =
      (arcPolyScaled c S.card (n - S.card) : ℝ) / 1200000000 := by
  have hmp := measurePreserving_marginal_option emb hinj
  let E : Set (ℝ × (Fin n → ℝ)) :=
    {q | keyClassOfKey q.1 = c ∧ ∀ r : Fin n, q.2 r < q.1 ↔ r ∈ S}
  have hE : MeasurableSet E :=
    ((Proof_clm_b1_cuts.keyClassOfKey_measurableSet c).preimage measurable_fst).inter
      (Proof_clm_b1_cuts.measurableSet_subset_cond n S)
  have hcard : S.card ≤ n := by simpa using S.card_le_univ
  calc (Measure.pi (fun _ : W => ClmB1Cuts.u01)).real
        ((fun φ : W → ℝ => (φ (emb none), fun r : Fin n => φ (emb (some r)))) ⁻¹' E)
      = (ClmB1Cuts.u01.prod (Measure.pi (fun _ : Fin n => ClmB1Cuts.u01))).real E := by
        rw [Measure.real_def, Measure.real_def, ← Measure.map_apply hmp.measurable hE, hmp.map_eq]
    _ = ClmB1Cuts.classPolyIntegral (keyCutPoint c.castSucc) (keyCutPoint c.succ)
          S.card (n - S.card) := by
        rw [Proof_clm_b1_cuts.joint_class_subset_prob_eq,
          Proof_clm_b1_cuts.integral_pow_mul_one_sub_pow]
    _ = (arcPolyScaled c S.card (n - S.card) : ℝ) / 1200000000 :=
        classPolyIntegral_eq_arcPolyScaled c S.card (n - S.card) (by omega)

private lemma prob_arcOfKeys_eq_phi {V : Type*} [Fintype V] (two : Bool) (i r₀ r₁ : V)
    (B : WithPhantom V) (a : Fin 32) :
    (keyMeasureWithPhantom V).real {p | arcOfKeys two i r₀ r₁ B p = a} =
      (Measure.pi (fun _ : WithPhantom V => ClmB1Cuts.u01)).real
        {φ | arcOfPhi two i r₀ r₁ B φ = a} := by
  have hmp := measurePreserving_extendKeysWithPhantom V
  have hm := measurableSet_arcOfPhi_eq two i r₀ r₁ B a
  rw [Measure.real_def, Measure.real_def]
  change (keyMeasureWithPhantom V
    ((fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) ⁻¹'
      {φ | arcOfPhi two i r₀ r₁ B φ = a})).toReal = _
  rw [← Measure.map_apply hmp.measurable hm, hmp.map_eq]

private lemma prob_arcOfKeys_false_0 {V : Type*} [Fintype V] {i r₀ : V} (hr0i : r₀ ≠ i)
    (a : Fin 32) :
    (keyMeasureWithPhantom V).real {p | arcOfKeys false i r₀ r₀ (.base r₀) p = a} =
      (arcWeight false 0 a : ℝ) / (arcDen false 0 : ℝ) := by
  rw [prob_arcOfKeys_eq_phi, ← arcExpectedScaled_div_eq]
  set pos := arcPos a
  set c := arcTau a
  set e := arcBit a
  set b0 := posBit0Nat false pos
  have hb0 : b0 ≤ 1 := posBit0Nat_le_one false pos
  have he : e.val ≤ 1 := by omega
  change _ = ((if pos.val < 2 ∧ e.val = b0 then arcPolyScaled c b0 (1 - b0) else 0 : Int) : ℝ) /
    1200000000
  by_cases hcond : pos.val < 2 ∧ e.val = b0
  · rw [if_pos hcond]
    let emb : Option (Fin 1) → WithPhantom V := fun o =>
      match o with
      | none => .base i
      | some _ => .base r₀
    have hinj : Function.Injective emb := by
      rintro (_ | r) (_ | s) h
      · rfl
      · exact absurd (WithPhantom.base.inj h).symm hr0i
      · exact absurd (WithPhantom.base.inj h) hr0i
      · exact congrArg some (Subsingleton.elim r s)
    let S : Finset (Fin 1) := Finset.univ.filter (fun _ => b0 = 1)
    have hScard : S.card = b0 := by
      rw [Finset.card_filter, Fin.sum_univ_one]
      split_ifs with h <;> omega
    have hset : {φ : WithPhantom V → ℝ | arcOfPhi false i r₀ r₀ (.base r₀) φ = a} =
        {φ | keyClassOfKey (φ (emb none)) = c ∧
          ∀ r : Fin 1, φ (emb (some r)) < φ (emb none) ↔ r ∈ S} := by
      ext φ
      simp only [Set.mem_setOf_eq, arcOfPhi, mkArc_eq_iff, posOfBits_false_eq_iff,
        decide_eq_true_eq, ite_fin2_eq_iff, S, Finset.mem_filter, Finset.mem_univ, true_and, emb]
      constructor
      · rintro ⟨⟨_, h0⟩, hc, _⟩
        exact ⟨hc, fun r => by fin_cases r; exact h0⟩
      · rintro ⟨hc, hr⟩
        have h0 := hr 0
        exact ⟨⟨hcond.1, h0⟩, hc, by rwa [show (arcBit a).val = b0 from hcond.2]⟩
    rw [hset, prob_class_subset_emb emb hinj c S (by omega), hScard]
  · rw [if_neg hcond, Int.cast_zero, zero_div]
    have hset : {φ : WithPhantom V → ℝ | arcOfPhi false i r₀ r₀ (.base r₀) φ = a} = ∅ := by
      ext φ
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, arcOfPhi, mkArc_eq_iff,
        posOfBits_false_eq_iff, decide_eq_true_eq, ite_fin2_eq_iff]
      rintro ⟨⟨hp, h0⟩, _, heq⟩
      apply hcond
      refine ⟨hp, ?_⟩
      have hiff : e.val = 1 ↔ b0 = 1 := heq.symm.trans h0
      omega
    rw [hset, measureReal_empty]

private lemma prob_arcOfKeys_false_1 {V : Type*} [Fintype V] {i r₀ : V} {B : WithPhantom V}
    (hr0i : r₀ ≠ i) (hBi : B ≠ .base i) (hBr0 : B ≠ .base r₀) (a : Fin 32) :
    (keyMeasureWithPhantom V).real {p | arcOfKeys false i r₀ r₀ B p = a} =
      (arcWeight false 1 a : ℝ) / (arcDen false 1 : ℝ) := by
  rw [prob_arcOfKeys_eq_phi, ← arcExpectedScaled_div_eq]
  set pos := arcPos a
  set c := arcTau a
  set e := arcBit a
  set b0 := posBit0Nat false pos
  have hb0 : b0 ≤ 1 := posBit0Nat_le_one false pos
  have he : e.val ≤ 1 := by omega
  change _ = ((if pos.val < 2 then arcPolyScaled c (b0 + e.val) (2 - (b0 + e.val)) else 0 : Int) : ℝ) /
    1200000000
  by_cases hcond : pos.val < 2
  · rw [if_pos hcond]
    let emb : Option (Fin 2) → WithPhantom V := fun o =>
      match o with
      | none => .base i
      | some 0 => .base r₀
      | some 1 => B
    have hinj : Function.Injective emb := by
      rintro (_ | r) (_ | s) h
      · rfl
      · fin_cases s
        · exact absurd (WithPhantom.base.inj h).symm hr0i
        · exact absurd h.symm hBi
      · fin_cases r
        · exact absurd (WithPhantom.base.inj h) hr0i
        · exact absurd h hBi
      · fin_cases r <;> fin_cases s
        · rfl
        · exact absurd h.symm hBr0
        · exact absurd h hBr0
        · rfl
    let S : Finset (Fin 2) := Finset.univ.filter (fun r => if r = 0 then b0 = 1 else e.val = 1)
    have hScard : S.card = b0 + e.val := by
      rw [Finset.card_filter, Fin.sum_univ_two]
      simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
      split_ifs <;> omega
    have hset : {φ : WithPhantom V → ℝ | arcOfPhi false i r₀ r₀ B φ = a} =
        {φ | keyClassOfKey (φ (emb none)) = c ∧
          ∀ r : Fin 2, φ (emb (some r)) < φ (emb none) ↔ r ∈ S} := by
      ext φ
      simp only [Set.mem_setOf_eq, arcOfPhi, mkArc_eq_iff, posOfBits_false_eq_iff,
        decide_eq_true_eq, ite_fin2_eq_iff, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, h0⟩, hc, he'⟩
        refine ⟨hc, fun r => ?_⟩
        fin_cases r
        · simpa [emb] using h0
        · simpa [emb] using he'
      · rintro ⟨hc, hr⟩
        exact ⟨⟨hcond, by simpa [emb] using hr 0⟩, hc, by simpa [emb] using hr 1⟩
    rw [hset, prob_class_subset_emb emb hinj c S (by omega), hScard]
  · rw [if_neg hcond, Int.cast_zero, zero_div]
    have hset : {φ : WithPhantom V → ℝ | arcOfPhi false i r₀ r₀ B φ = a} = ∅ := by
      ext φ
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, arcOfPhi, mkArc_eq_iff,
        posOfBits_false_eq_iff]
      rintro ⟨⟨hp, _⟩, _, _⟩
      exact hcond hp
    rw [hset, measureReal_empty]

private lemma prob_arcOfKeys_true_0 {V : Type*} [Fintype V] {i r₀ r₁ : V}
    (hr0i : r₀ ≠ i) (hr1i : r₁ ≠ i) (hr01 : r₀ ≠ r₁) (a : Fin 32) :
    (keyMeasureWithPhantom V).real {p | arcOfKeys true i r₀ r₁ (.base r₀) p = a} =
      (arcWeight true 0 a : ℝ) / (arcDen true 0 : ℝ) := by
  rw [prob_arcOfKeys_eq_phi, ← arcExpectedScaled_div_eq]
  set pos := arcPos a
  set c := arcTau a
  set e := arcBit a
  set b0 := posBit0Nat true pos
  set b1 := posBit1Nat true pos
  have hb0 : b0 ≤ 1 := posBit0Nat_le_one true pos
  have hb1 : b1 ≤ 1 := posBit1Nat_le_one true pos
  have he : e.val ≤ 1 := by omega
  change _ = ((if e.val = b0 then arcPolyScaled c (b0 + b1) (2 - (b0 + b1)) else 0 : Int) : ℝ) /
    1200000000
  by_cases hcond : e.val = b0
  · rw [if_pos hcond]
    let emb : Option (Fin 2) → WithPhantom V := fun o =>
      match o with
      | none => .base i
      | some 0 => .base r₀
      | some 1 => .base r₁
    have hinj : Function.Injective emb := by
      rintro (_ | r) (_ | s) h
      · rfl
      · fin_cases s
        · exact absurd (WithPhantom.base.inj h).symm hr0i
        · exact absurd (WithPhantom.base.inj h).symm hr1i
      · fin_cases r
        · exact absurd (WithPhantom.base.inj h) hr0i
        · exact absurd (WithPhantom.base.inj h) hr1i
      · fin_cases r <;> fin_cases s
        · rfl
        · exact absurd (WithPhantom.base.inj h) hr01
        · exact absurd (WithPhantom.base.inj h).symm hr01
        · rfl
    let S : Finset (Fin 2) := Finset.univ.filter (fun r => if r = 0 then b0 = 1 else b1 = 1)
    have hScard : S.card = b0 + b1 := by
      rw [Finset.card_filter, Fin.sum_univ_two]
      simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
      split_ifs <;> omega
    have hset : {φ : WithPhantom V → ℝ | arcOfPhi true i r₀ r₁ (.base r₀) φ = a} =
        {φ | keyClassOfKey (φ (emb none)) = c ∧
          ∀ r : Fin 2, φ (emb (some r)) < φ (emb none) ↔ r ∈ S} := by
      ext φ
      simp only [Set.mem_setOf_eq, arcOfPhi, mkArc_eq_iff, posOfBits_true_eq_iff,
        decide_eq_true_eq, ite_fin2_eq_iff, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h0, h1⟩, hc, _⟩
        refine ⟨hc, fun r => ?_⟩
        fin_cases r
        · simpa [emb] using h0
        · simpa [emb] using h1
      · rintro ⟨hc, hr⟩
        have h0 : φ (.base r₀) < φ (.base i) ↔ b0 = 1 := by simpa [emb] using hr 0
        have h1 : φ (.base r₁) < φ (.base i) ↔ b1 = 1 := by simpa [emb] using hr 1
        exact ⟨⟨h0, h1⟩, hc, by rwa [show (arcBit a).val = b0 from hcond]⟩
    rw [hset, prob_class_subset_emb emb hinj c S (by omega), hScard]
  · rw [if_neg hcond, Int.cast_zero, zero_div]
    have hset : {φ : WithPhantom V → ℝ | arcOfPhi true i r₀ r₁ (.base r₀) φ = a} = ∅ := by
      ext φ
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, arcOfPhi, mkArc_eq_iff,
        posOfBits_true_eq_iff, decide_eq_true_eq, ite_fin2_eq_iff]
      rintro ⟨⟨h0, _⟩, _, heq⟩
      have hiff : e.val = 1 ↔ b0 = 1 := heq.symm.trans h0
      exact hcond (by omega)
    rw [hset, measureReal_empty]

private lemma prob_arcOfKeys_true_1 {V : Type*} [Fintype V] {i r₀ r₁ : V}
    (hr0i : r₀ ≠ i) (hr1i : r₁ ≠ i) (hr01 : r₀ ≠ r₁) (a : Fin 32) :
    (keyMeasureWithPhantom V).real {p | arcOfKeys true i r₀ r₁ (.base r₁) p = a} =
      (arcWeight true 1 a : ℝ) / (arcDen true 1 : ℝ) := by
  rw [prob_arcOfKeys_eq_phi, ← arcExpectedScaled_div_eq]
  set pos := arcPos a
  set c := arcTau a
  set e := arcBit a
  set b0 := posBit0Nat true pos
  set b1 := posBit1Nat true pos
  have hb0 : b0 ≤ 1 := posBit0Nat_le_one true pos
  have hb1 : b1 ≤ 1 := posBit1Nat_le_one true pos
  have he : e.val ≤ 1 := by omega
  change _ = ((if e.val = b1 then arcPolyScaled c (b0 + b1) (2 - (b0 + b1)) else 0 : Int) : ℝ) /
    1200000000
  by_cases hcond : e.val = b1
  · rw [if_pos hcond]
    let emb : Option (Fin 2) → WithPhantom V := fun o =>
      match o with
      | none => .base i
      | some 0 => .base r₀
      | some 1 => .base r₁
    have hinj : Function.Injective emb := by
      rintro (_ | r) (_ | s) h
      · rfl
      · fin_cases s
        · exact absurd (WithPhantom.base.inj h).symm hr0i
        · exact absurd (WithPhantom.base.inj h).symm hr1i
      · fin_cases r
        · exact absurd (WithPhantom.base.inj h) hr0i
        · exact absurd (WithPhantom.base.inj h) hr1i
      · fin_cases r <;> fin_cases s
        · rfl
        · exact absurd (WithPhantom.base.inj h) hr01
        · exact absurd (WithPhantom.base.inj h).symm hr01
        · rfl
    let S : Finset (Fin 2) := Finset.univ.filter (fun r => if r = 0 then b0 = 1 else b1 = 1)
    have hScard : S.card = b0 + b1 := by
      rw [Finset.card_filter, Fin.sum_univ_two]
      simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
      split_ifs <;> omega
    have hset : {φ : WithPhantom V → ℝ | arcOfPhi true i r₀ r₁ (.base r₁) φ = a} =
        {φ | keyClassOfKey (φ (emb none)) = c ∧
          ∀ r : Fin 2, φ (emb (some r)) < φ (emb none) ↔ r ∈ S} := by
      ext φ
      simp only [Set.mem_setOf_eq, arcOfPhi, mkArc_eq_iff, posOfBits_true_eq_iff,
        decide_eq_true_eq, ite_fin2_eq_iff, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h0, h1⟩, hc, _⟩
        refine ⟨hc, fun r => ?_⟩
        fin_cases r
        · simpa [emb] using h0
        · simpa [emb] using h1
      · rintro ⟨hc, hr⟩
        have h0 : φ (.base r₀) < φ (.base i) ↔ b0 = 1 := by simpa [emb] using hr 0
        have h1 : φ (.base r₁) < φ (.base i) ↔ b1 = 1 := by simpa [emb] using hr 1
        exact ⟨⟨h0, h1⟩, hc, by rwa [show (arcBit a).val = b1 from hcond]⟩
    rw [hset, prob_class_subset_emb emb hinj c S (by omega), hScard]
  · rw [if_neg hcond, Int.cast_zero, zero_div]
    have hset : {φ : WithPhantom V → ℝ | arcOfPhi true i r₀ r₁ (.base r₁) φ = a} = ∅ := by
      ext φ
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, arcOfPhi, mkArc_eq_iff,
        posOfBits_true_eq_iff, decide_eq_true_eq, ite_fin2_eq_iff]
      rintro ⟨⟨_, h1⟩, _, heq⟩
      have hiff : e.val = 1 ↔ b1 = 1 := heq.symm.trans h1
      exact hcond (by omega)
    rw [hset, measureReal_empty]

private lemma prob_arcOfKeys_true_2 {V : Type*} [Fintype V] {i r₀ r₁ : V} {B : WithPhantom V}
    (hr0i : r₀ ≠ i) (hr1i : r₁ ≠ i) (hr01 : r₀ ≠ r₁)
    (hBi : B ≠ .base i) (hBr0 : B ≠ .base r₀) (hBr1 : B ≠ .base r₁) (a : Fin 32) :
    (keyMeasureWithPhantom V).real {p | arcOfKeys true i r₀ r₁ B p = a} =
      (arcWeight true 2 a : ℝ) / (arcDen true 2 : ℝ) := by
  rw [prob_arcOfKeys_eq_phi, ← arcExpectedScaled_div_eq]
  set pos := arcPos a
  set c := arcTau a
  set e := arcBit a
  set b0 := posBit0Nat true pos
  set b1 := posBit1Nat true pos
  have hb0 : b0 ≤ 1 := posBit0Nat_le_one true pos
  have hb1 : b1 ≤ 1 := posBit1Nat_le_one true pos
  have he : e.val ≤ 1 := by omega
  change _ = (arcPolyScaled c (b0 + b1 + e.val) (3 - (b0 + b1 + e.val)) : ℝ) / 1200000000
  let emb : Option (Fin 3) → WithPhantom V := fun o =>
    match o with
    | none => .base i
    | some 0 => .base r₀
    | some 1 => .base r₁
    | some 2 => B
  have hinj : Function.Injective emb := by
    rintro (_ | r) (_ | s) h
    · rfl
    · fin_cases s
      · exact absurd (WithPhantom.base.inj h).symm hr0i
      · exact absurd (WithPhantom.base.inj h).symm hr1i
      · exact absurd h.symm hBi
    · fin_cases r
      · exact absurd (WithPhantom.base.inj h) hr0i
      · exact absurd (WithPhantom.base.inj h) hr1i
      · exact absurd h hBi
    · fin_cases r <;> fin_cases s
      · rfl
      · exact absurd (WithPhantom.base.inj h) hr01
      · exact absurd h.symm hBr0
      · exact absurd (WithPhantom.base.inj h).symm hr01
      · rfl
      · exact absurd h.symm hBr1
      · exact absurd h hBr0
      · exact absurd h hBr1
      · rfl
  let S : Finset (Fin 3) := Finset.univ.filter (fun r =>
    if r = 0 then b0 = 1 else if r = 1 then b1 = 1 else e.val = 1)
  have hScard : S.card = b0 + b1 + e.val := by
    rw [Finset.card_filter, Fin.sum_univ_three]
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [↓reduceIte, h10, h20, h21]
    split_ifs <;> omega
  have hset : {φ : WithPhantom V → ℝ | arcOfPhi true i r₀ r₁ B φ = a} =
      {φ | keyClassOfKey (φ (emb none)) = c ∧
        ∀ r : Fin 3, φ (emb (some r)) < φ (emb none) ↔ r ∈ S} := by
    ext φ
    simp only [Set.mem_setOf_eq, arcOfPhi, mkArc_eq_iff, posOfBits_true_eq_iff,
      decide_eq_true_eq, ite_fin2_eq_iff, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h0, h1⟩, hc, he'⟩
      refine ⟨hc, fun r => ?_⟩
      fin_cases r
      · simpa [emb] using h0
      · simpa [emb] using h1
      · simpa [emb] using he'
    · rintro ⟨hc, hr⟩
      exact ⟨⟨by simpa [emb] using hr 0, by simpa [emb] using hr 1⟩, hc,
        by simpa [emb] using hr 2⟩
  rw [hset, prob_class_subset_emb emb hinj c S (by omega), hScard]

/-! ### 6. Extracting nonzero rivals from `rivalList` -/

private lemma finset_map_eq_cons_zero {V : Type*} [DecidableEq V]
    (T : Finset V) (d : V → ℝ) (a : ℝ) (h : T.val.map d = a ::ₘ 0) :
    ∃ r₀ : V, T = {r₀} ∧ d r₀ = a := by
  have ha : a ∈ T.val.map d := by rw [h]; exact Multiset.mem_cons_self a 0
  rcases Multiset.mem_map.mp ha with ⟨r₀, hr₀, hdr₀⟩
  have hcons : T.val = r₀ ::ₘ T.val.erase r₀ := (Multiset.cons_erase hr₀).symm
  have hmap : a ::ₘ (T.val.erase r₀).map d = a ::ₘ 0 :=
    calc a ::ₘ (T.val.erase r₀).map d
        = d r₀ ::ₘ (T.val.erase r₀).map d := by rw [hdr₀]
      _ = (r₀ ::ₘ T.val.erase r₀).map d := (Multiset.map_cons d r₀ _).symm
      _ = T.val.map d := by rw [← hcons]
      _ = a ::ₘ 0 := h
  have herase0 : (T.val.erase r₀).map d = 0 := (Multiset.cons_inj_right a).mp hmap
  have hTe : T.erase r₀ = ∅ := by
    apply Finset.val_inj.mp
    rw [Finset.erase_val, Finset.empty_val]
    exact Multiset.map_eq_zero.mp herase0
  refine ⟨r₀, ?_, hdr₀⟩
  ext x
  simp only [Finset.mem_singleton]
  constructor
  · intro hx
    by_contra hne
    have : x ∈ T.erase r₀ := Finset.mem_erase.mpr ⟨hne, hx⟩
    rw [hTe] at this
    exact Finset.notMem_empty x this
  · rintro rfl
    exact hr₀

private lemma finset_map_eq_pair {V : Type*} [DecidableEq V]
    (T : Finset V) (d : V → ℝ) (a b : ℝ) (h : T.val.map d = a ::ₘ b ::ₘ 0) :
    ∃ r₀ r₁ : V, r₀ ≠ r₁ ∧ T = {r₀, r₁} ∧ d r₀ = a ∧ d r₁ = b := by
  have ha : a ∈ T.val.map d := by rw [h]; exact Multiset.mem_cons_self a _
  rcases Multiset.mem_map.mp ha with ⟨r₀, hr₀, hdr₀⟩
  have hcons : T.val = r₀ ::ₘ T.val.erase r₀ := (Multiset.cons_erase hr₀).symm
  have hmap : a ::ₘ (T.val.erase r₀).map d = a ::ₘ b ::ₘ 0 :=
    calc a ::ₘ (T.val.erase r₀).map d
        = d r₀ ::ₘ (T.val.erase r₀).map d := by rw [hdr₀]
      _ = (r₀ ::ₘ T.val.erase r₀).map d := (Multiset.map_cons d r₀ _).symm
      _ = T.val.map d := by rw [← hcons]
      _ = a ::ₘ b ::ₘ 0 := h
  have hrem : (T.erase r₀).val.map d = b ::ₘ 0 := by
    rw [Finset.erase_val]
    exact (Multiset.cons_inj_right a).mp hmap
  rcases finset_map_eq_cons_zero (T.erase r₀) d b hrem with ⟨r₁, hTe, hdr₁⟩
  have hr₁_mem : r₁ ∈ T.erase r₀ := by rw [hTe]; exact Finset.mem_singleton_self r₁
  have hr01 : r₀ ≠ r₁ := (Finset.mem_erase.mp hr₁_mem).1.symm
  refine ⟨r₀, r₁, hr01, ?_, hdr₀, hdr₁⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hxr0 : x = r₀
    · exact Or.inl hxr0
    · right
      have : x ∈ T.erase r₀ := Finset.mem_erase.mpr ⟨hxr0, hx⟩
      rwa [hTe, Finset.mem_singleton] at this
  · rintro (rfl | rfl)
    · exact hr₀
    · exact (Finset.mem_erase.mp hr₁_mem).2

/-! ### 7. Unified reduction from `lawTestValueWithGamma` to `DiscreteOppOK` -/

private lemma integrable_of_finite_fibers2 {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [Finite β] {μ : Measure Ω} [IsFiniteMeasure μ]
    {g₁ : Ω → α} {g₂ : Ω → β}
    (h₁ : ∀ a : α, MeasurableSet {ω | g₁ ω = a})
    (h₂ : ∀ b : β, MeasurableSet {ω | g₂ ω = b})
    (f : α → β → ℝ) :
    Integrable (fun ω => f (g₁ ω) (g₂ ω)) μ := by
  have h12 : ∀ x : α × β, MeasurableSet {ω | (g₁ ω, g₂ ω) = x} := by
    rintro ⟨a, b⟩
    have heq : {ω | (g₁ ω, g₂ ω) = (a, b)} = {ω | g₁ ω = a} ∩ {ω | g₂ ω = b} := by
      ext ω; simp [Prod.ext_iff]
    exact heq ▸ (h₁ a).inter (h₂ b)
  have h := integrable_of_finite_fibers (μ := μ) h12 (fun x : α × β => f x.1 x.2)
  exact h

private lemma integrable_of_finite_fibers3 {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Finite α] [Finite β] [Finite γ] {μ : Measure Ω} [IsFiniteMeasure μ]
    {g₁ : Ω → α} {g₂ : Ω → β} {g₃ : Ω → γ}
    (h₁ : ∀ a : α, MeasurableSet {ω | g₁ ω = a})
    (h₂ : ∀ b : β, MeasurableSet {ω | g₂ ω = b})
    (h₃ : ∀ c : γ, MeasurableSet {ω | g₃ ω = c})
    (f : α → β → γ → ℝ) :
    Integrable (fun ω => f (g₁ ω) (g₂ ω) (g₃ ω)) μ := by
  have h23 : ∀ x : β × γ, MeasurableSet {ω | (g₂ ω, g₃ ω) = x} := by
    rintro ⟨b, c⟩
    have heq : {ω | (g₂ ω, g₃ ω) = (b, c)} = {ω | g₂ ω = b} ∩ {ω | g₃ ω = c} := by
      ext ω; simp [Prod.ext_iff]
    exact heq ▸ (h₂ b).inter (h₃ c)
  have h := integrable_of_finite_fibers2 (μ := μ) h₁ h23 (fun a (x : β × γ) => f a x.1 x.2)
  exact h

private lemma measurableSet_permOrder_fst_eq {V : Type*} [Fintype V] (π : PermanentOrder V) :
    MeasurableSet {p : (V → ℝ) × ℝ | permanentOrderOfKeys p.1 = π} :=
  ((measurable_permanentOrderOfKeys V).comp measurable_fst)
    (show MeasurableSet ({π} : Set (PermanentOrder V)) from trivial)

private lemma measurableSet_extPermOrder_eq {V : Type*} [Fintype V]
    (πExt : PermanentOrder (WithPhantom V)) :
    MeasurableSet {p : (V → ℝ) × ℝ | extendedPermanentOrder p.1 p.2 = πExt} :=
  (measurable_extendedPermanentOrder V)
    (show MeasurableSet ({πExt} : Set (PermanentOrder (WithPhantom V))) from trivial)

private lemma integrable_key_ext {V : Type*} [Fintype V]
    (f : PermanentOrder (WithPhantom V) → ℝ) :
    Integrable (fun p : (V → ℝ) × ℝ => f (extendedPermanentOrder p.1 p.2))
      (keyMeasureWithPhantom V) := by
  haveI : IsProbabilityMeasure (keyMeasureWithPhantom V) :=
    isProbabilityMeasure_keyMeasureWithPhantom V
  have h := integrable_of_finite_fibers (μ := keyMeasureWithPhantom V)
    (measurableSet_extPermOrder_eq (V := V)) f
  exact h

private lemma integrable_key_pair {V : Type*} [Fintype V]
    (f : PermanentOrder V → PermanentOrder (WithPhantom V) → ℝ) :
    Integrable (fun p : (V → ℝ) × ℝ =>
      f (permanentOrderOfKeys p.1) (extendedPermanentOrder p.1 p.2))
      (keyMeasureWithPhantom V) := by
  haveI : IsProbabilityMeasure (keyMeasureWithPhantom V) :=
    isProbabilityMeasure_keyMeasureWithPhantom V
  have h := integrable_of_finite_fibers2 (μ := keyMeasureWithPhantom V)
    (measurableSet_permOrder_fst_eq (V := V)) (measurableSet_extPermOrder_eq (V := V)) f
  exact h

private lemma integrable_key_triple {V : Type*} [Fintype V] (A : WithPhantom V) (i : V)
    (f : PermanentOrder V → PermanentOrder (WithPhantom V) → Fin 2 → ℝ) :
    Integrable (fun p : (V → ℝ) × ℝ =>
      f (permanentOrderOfKeys p.1) (extendedPermanentOrder p.1 p.2)
        (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 A i))
      (keyMeasureWithPhantom V) := by
  haveI : IsProbabilityMeasure (keyMeasureWithPhantom V) :=
    isProbabilityMeasure_keyMeasureWithPhantom V
  have h := integrable_of_finite_fibers3 (μ := keyMeasureWithPhantom V)
    (measurableSet_permOrder_fst_eq (V := V)) (measurableSet_extPermOrder_eq (V := V))
    (measurableSet_rivalIndicator_eq A i) f
  exact h

private lemma integral_comb_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (σ c β₀ β₁ s : ℝ) (fG f0 f1 fB fN : Ω → ℝ)
    (hG : Integrable fG P) (h0 : Integrable f0 P) (h1 : Integrable f1 P)
    (hB : Integrable fB P) (hN : Integrable fN P) :
    ∫ p, (σ * (fG p - c) + (β₀ * f0 p + β₁ * f1 p + (1 - β₀ - β₁) * fB p) - s * fN p) ∂P =
      σ * ((∫ p, fG p ∂P) - c) +
        (β₀ * (∫ p, f0 p ∂P) + β₁ * (∫ p, f1 p ∂P) + (1 - β₀ - β₁) * (∫ p, fB p ∂P)) -
        s * (∫ p, fN p ∂P) := by
  have hc : Integrable (fun _ : Ω => c) P := integrable_const c
  have hi1 : Integrable (fun p => σ * (fG p - c)) P := (hG.sub hc).const_mul σ
  have hi2a : Integrable (fun p => β₀ * f0 p) P := h0.const_mul β₀
  have hi2b : Integrable (fun p => β₁ * f1 p) P := h1.const_mul β₁
  have hi2c : Integrable (fun p => (1 - β₀ - β₁) * fB p) P := hB.const_mul (1 - β₀ - β₁)
  have hi2ab : Integrable (fun p => β₀ * f0 p + β₁ * f1 p) P := hi2a.add hi2b
  have hi2 : Integrable (fun p => β₀ * f0 p + β₁ * f1 p + (1 - β₀ - β₁) * fB p) P :=
    hi2ab.add hi2c
  have hi12 : Integrable
      (fun p => σ * (fG p - c) + (β₀ * f0 p + β₁ * f1 p + (1 - β₀ - β₁) * fB p)) P :=
    hi1.add hi2
  have hi3 : Integrable (fun p => s * fN p) P := hN.const_mul s
  rw [integral_sub hi12 hi3, integral_add hi1 hi2,
    integral_add hi2ab hi2c, integral_add hi2a hi2b,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_sub hG hc,
    integral_const, measureReal_univ_of_prob P, one_smul]

private lemma sum_comb_eq (σ β₀ β₁ s : ℝ) (A C O0 O1 OB N : Fin 21 → ℝ) :
    σ * ((∑ j, A j) - (∑ j, C j)) +
      (β₀ * (∑ j, O0 j) + β₁ * (∑ j, O1 j) + (1 - β₀ - β₁) * (∑ j, OB j)) -
      s * (∑ j, N j) =
    ∑ j, (σ * (A j - C j) + (β₀ * O0 j + β₁ * O1 j + (1 - β₀ - β₁) * OB j) - s * N j) := by
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma pointwise_tiltedScore_eq
    (γ : ℝ) (two mark : Bool) (ratio t q β₀ β₁ : ℝ) (hβ1_false : two = false → β₁ = 0)
    (a : Fin 32) (j : Fin 21) (e0 e1 : Fin 2)
    (he0 : e0.val = posBit0Nat two (arcPos a))
    (he1 : two = true → e1.val = posBit1Nat two (arcPos a))
    (wj : ℝ) :
    (if mark then (1 : ℝ) else 0) *
        (wj * gainVal t (posMass two t (arcPos a)) j - wj * (γ * (ratio * t))) +
      (β₀ * (wj * paperCostTable.eval (arcTau a) e0 q ((j.val : ℝ) / 20)) +
        β₁ * (wj * paperCostTable.eval (arcTau a) e1 q ((j.val : ℝ) / 20)) +
        (1 - β₀ - β₁) *
          (wj * paperCostTable.eval (arcTau a) (arcBit a) q ((j.val : ℝ) / 20))) -
      (1 - ratio * t) *
        (wj * postVal (posMass two t (arcPos a)) t
          (gainVal t (posMass two t (arcPos a)) j) (if mark then (1 : ℝ) else 0)
          ((j.val : ℝ) / 20)
          (fun u => paperCostTable.eval (arcTau a) (arcBit a)
            (min (7 / 2) (q + (if mark then (1 : ℝ) else 0) * t)) u)) =
    wj * tiltedScoreG γ two mark ratio t q β₀ β₁ a j := by
  have halg : ∀ (F : Fin 2 → ℝ) (σ z b pv : ℝ),
      σ * (wj * z - wj * (γ * b)) +
        (β₀ * (wj * F e0) + β₁ * (wj * F e1) + (1 - β₀ - β₁) * (wj * F (arcBit a))) -
        (1 - b) * (wj * pv) =
      wj * (σ * (z - γ * b) + F (arcBit a) +
        (β₀ * ((posBit0Nat two (arcPos a) : ℝ) - ((arcBit a).val : ℝ)) +
          β₁ * ((posBit1Nat two (arcPos a) : ℝ) - ((arcBit a).val : ℝ))) * (F 1 - F 0) -
        (1 - b) * pv) := by
    intro F σ z b pv
    rw [eval_fin2_eq F e0, eval_fin2_eq F e1, eval_fin2_eq F (arcBit a)]
    cases two
    · rw [hβ1_false rfl, he0]; ring
    · rw [he0, he1 rfl]; ring
  unfold tiltedScoreG
  dsimp only
  exact halg (fun k => paperCostTable.eval (arcTau a) k q ((j.val : ℝ) / 20))
    (if mark then (1 : ℝ) else 0) (gainVal t (posMass two t (arcPos a)) j) (ratio * t)
    (postVal (posMass two t (arcPos a)) t
      (gainVal t (posMass two t (arcPos a)) j) (if mark then (1 : ℝ) else 0)
      ((j.val : ℝ) / 20)
      (fun u => paperCostTable.eval (arcTau a) (arcBit a)
        (min (7 / 2) (q + (if mark then (1 : ℝ) else 0) * t)) u))

private lemma exists_meshProbVec_of_arc_partition
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (two : Bool) (opp : Fin 3) (q X : ℝ)
    (hq0 : 0 ≤ q) (hX : X ∈ Set.Icc (1 - Real.exp (-q)) (min 1 q))
    (w : Ω → Fin 21 → ℝ) (arcOf : Ω → Fin 32)
    (hw_vec : ∀ p, IsMeshProbVec X (min 1 q) (w p))
    (hw_int : ∀ j : Fin 21, Integrable (fun p => w p j) P)
    (harc_meas : ∀ a : Fin 32, MeasurableSet {p | arcOf p = a})
    (hprob : ∀ a : Fin 32,
      P.real {p | arcOf p = a} = (arcWeight two opp a : ℝ) / (arcDen two opp : ℝ))
    (score : Fin 32 → Fin 21 → ℝ) :
    ∃ pVec : Fin 32 → Fin 21 → ℝ,
      (∀ a : Fin 32, IsMeshProbVec X (min 1 q) (pVec a)) ∧
      (∫ p, (∑ j : Fin 21, w p j * score (arcOf p) j) ∂P) =
        ∑ a : Fin 32, ((arcWeight two opp a : ℝ) / (arcDen two opp : ℝ)) *
          ∑ j : Fin 21, pVec a j * score a j := by
  let S : Fin 32 → Set Ω := fun a => {p | arcOf p = a}
  let ga : Fin 32 → Ω → ℝ := fun a p => ∑ j : Fin 21, w p j * score a j
  have hga_int : ∀ a : Fin 32, Integrable (ga a) P := fun a =>
    integrable_finset_sum Finset.univ fun j _ => (hw_int j).mul_const (score a j)
  have hg_part : (∫ p, (∑ j : Fin 21, w p j * score (arcOf p) j) ∂P) =
      ∑ a : Fin 32, ∑ j : Fin 21, (∫ p in S a, w p j ∂P) * score a j := by
    have hdecomp : (fun p => ∑ j : Fin 21, w p j * score (arcOf p) j) =
        fun p => ∑ a : Fin 32, (S a).indicator (ga a) p := by
      ext p
      rw [Finset.sum_eq_single (arcOf p)]
      · simp [S, ga]
      · intro a _ ha
        exact Set.indicator_of_notMem (show p ∉ S a from Ne.symm ha) _
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdecomp, integral_finset_sum Finset.univ (fun a _ => (hga_int a).indicator (harc_meas a))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_indicator (harc_meas a)]
    dsimp only [ga]
    rw [integral_finset_sum Finset.univ
      (fun j _ => ((hw_int j).mul_const (score a j)).integrableOn)]
    refine Finset.sum_congr rfl fun j _ => by rw [integral_mul_const]
  let pVec : Fin 32 → Fin 21 → ℝ := fun a j =>
    if 0 < arcWeight two opp a then
      (P.real (S a))⁻¹ * ∫ p in S a, w p j ∂P
    else
      if j = 0 then 1 - X else if j = 20 then X else 0
  refine ⟨pVec, ?_, ?_⟩
  · intro a
    by_cases ha : 0 < arcWeight two opp a
    · have hPa_pos : 0 < P.real (S a) := by
        dsimp only [S]
        rw [hprob a]
        exact div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr (arcDen_pos two opp))
      have hPa_ne : P.real (S a) ≠ 0 := hPa_pos.ne'
      have hmean_eq :
          ∑ j : Fin 21, pVec a j * ((j.val : ℝ) / 20) =
            (P.real (S a))⁻¹ * ∫ p in S a, (∑ j : Fin 21, w p j * ((j.val : ℝ) / 20)) ∂P := by
        simp only [pVec, if_pos ha, mul_assoc, ← Finset.mul_sum]
        congr 1
        rw [integral_finset_sum Finset.univ
          (fun j _ => ((hw_int j).mul_const ((j.val : ℝ) / 20)).integrableOn)]
        exact Finset.sum_congr rfl fun j _ => by rw [integral_mul_const]
      have hmean_int : IntegrableOn (fun p => ∑ j : Fin 21, w p j * ((j.val : ℝ) / 20)) (S a) P :=
        (integrable_finset_sum Finset.univ
          (fun j _ => (hw_int j).mul_const ((j.val : ℝ) / 20))).integrableOn
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j
        simp only [pVec, if_pos ha]
        exact mul_nonneg (inv_nonneg.mpr hPa_pos.le)
          (setIntegral_nonneg (harc_meas a) fun p _ => (hw_vec p).1 j)
      · simp only [pVec, if_pos ha, ← Finset.mul_sum]
        have hsum_int : (∫ p in S a, (∑ j : Fin 21, w p j) ∂P) =
            ∑ j : Fin 21, ∫ p in S a, w p j ∂P :=
          integral_finset_sum Finset.univ (fun j _ => (hw_int j).integrableOn)
        rw [← hsum_int]
        have h1 : (fun p => ∑ j : Fin 21, w p j) = fun _ => (1 : ℝ) :=
          funext fun p => (hw_vec p).2.1
        rw [h1, setIntegral_const, smul_eq_mul, mul_one, inv_mul_cancel₀ hPa_ne]
      · rw [hmean_eq]
        have hlo : (∫ _ in S a, X ∂P) ≤
            ∫ p in S a, (∑ j : Fin 21, w p j * ((j.val : ℝ) / 20)) ∂P :=
          setIntegral_mono_on (integrable_const X).integrableOn hmean_int (harc_meas a)
            (fun p _ => (hw_vec p).2.2.1)
        rw [setIntegral_const, smul_eq_mul] at hlo
        calc X = (P.real (S a))⁻¹ * (P.real (S a) * X) := by
              rw [← mul_assoc, inv_mul_cancel₀ hPa_ne, one_mul]
          _ ≤ (P.real (S a))⁻¹ *
                ∫ p in S a, (∑ j : Fin 21, w p j * ((j.val : ℝ) / 20)) ∂P :=
              mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hPa_pos.le)
      · rw [hmean_eq]
        have hhi : (∫ p in S a, (∑ j : Fin 21, w p j * ((j.val : ℝ) / 20)) ∂P) ≤
            ∫ _ in S a, min 1 q ∂P :=
          setIntegral_mono_on hmean_int (integrable_const _).integrableOn (harc_meas a)
            (fun p _ => (hw_vec p).2.2.2)
        rw [setIntegral_const, smul_eq_mul] at hhi
        calc (P.real (S a))⁻¹ *
                ∫ p in S a, (∑ j : Fin 21, w p j * ((j.val : ℝ) / 20)) ∂P
            ≤ (P.real (S a))⁻¹ * (P.real (S a) * min 1 q) :=
              mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hPa_pos.le)
          _ = min 1 q := by rw [← mul_assoc, inv_mul_cancel₀ hPa_ne, one_mul]
    · have hexp : Real.exp (-q) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hX0 : 0 ≤ X := by linarith [hX.1]
      have hX1 : X ≤ 1 := hX.2.trans (min_le_left _ _)
      have hp : pVec a = fun j => if j = 0 then 1 - X else if j = 20 then X else 0 :=
        funext fun j => if_neg ha
      rw [hp]
      exact isMeshProbVec_dummy hX0 hX1 hX.2
  · rw [hg_part]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : 0 < arcWeight two opp a
    · have hPa_eq : P.real (S a) = (arcWeight two opp a : ℝ) / (arcDen two opp : ℝ) := hprob a
      have hPa_ne : P.real (S a) ≠ 0 := by
        rw [hPa_eq]
        exact (div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr (arcDen_pos two opp))).ne'
      rw [← hPa_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [pVec, if_pos ha]
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hPa_ne, one_mul]
    · have ha0 : arcWeight two opp a = 0 := by omega
      have hPa_real : P.real (S a) = 0 := by
        dsimp only [S]
        rw [hprob a, ha0, Nat.cast_zero, zero_div]
      rw [Measure.real_def] at hPa_real
      have hPa_zero : P (S a) = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp hPa_real).resolve_right (measure_ne_top P (S a))
      rw [ha0, Nat.cast_zero, zero_div, zero_mul]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Measure.restrict_eq_zero.mpr hPa_zero, integral_zero_measure, zero_mul]

private lemma lawTestValue_nonneg_of_discreteOpp {γ : ℝ}
    {V : Type*} [Fintype V] [DecidableEq V]
    (two mark : Bool) (opp : Fin 3) (ratio t q X : ℝ)
    (hq : q ∈ Set.Icc (0 : ℝ) (7 / 2))
    (hX : X ∈ Set.Icc (1 - Real.exp (-q)) (min 1 q))
    (d : V → ℝ) (i r₀ r₁ : V) (B : WithPhantom V)
    (hdi : d i = t) (hr0i : r₀ ≠ i) (hr1i : r₁ ≠ i) (hB : B ∈ rivalsOf i)
    (hmass : ∀ θ : V → ℝ, Function.Injective θ →
      alg1PredMass d (permanentOrderOfKeys θ) i =
        posMass two t (open Classical in
          posOfBits two (decide (θ r₀ < θ i)) (decide (θ r₁ < θ i))))
    (hprob : ∀ a : Fin 32,
      (keyMeasureWithPhantom V).real {p | arcOfKeys two i r₀ r₁ B p = a} =
        (arcWeight two opp a : ℝ) / (arcDen two opp : ℝ))
    (ν : PermanentOrder (WithPhantom V) → Measure ℝ)
    (hν : ∀ πExt, IsMeshLawFor q X (ν πExt))
    (hdisc : DiscreteOppOKG γ two mark opp ratio t q) :
    0 ≤ lawTestValueWithGamma γ paperCostTable i d
      (fun π => basicControl t (predecessorMass d π.precedes i))
      q X ν (ratio * t) (1 - ratio * t) (if mark then 1 else 0) B := by
  rcases hdisc with ⟨β₀, β₁, hβ0, hβ1, hβsum, hβ1_false, hmain⟩
  let P : Measure ((V → ℝ) × ℝ) := keyMeasureWithPhantom V
  haveI : IsProbabilityMeasure P := isProbabilityMeasure_keyMeasureWithPhantom V
  let σ : ℝ := if mark then 1 else 0
  let b : ℝ := ratio * t
  let s : ℝ := 1 - b
  let q' : ℝ := min (7 / 2) (q + σ * t)
  let Z : PermanentOrder V → ℝ → ℝ :=
    fun π => basicControl t (predecessorMass d π.precedes i)
  let w : (V → ℝ) × ℝ → Fin 21 → ℝ :=
    fun p j => (ν (extendedPermanentOrder p.1 p.2)).real {meshPoint j.val}
  let arcOf : (V → ℝ) × ℝ → Fin 32 := arcOfKeys two i r₀ r₁ B
  have hw_vec : ∀ p, IsMeshProbVec X (min 1 q) (w p) :=
    fun p => isMeshProbVec_of_isMeshLawFor (hν _)
  have hw_int : ∀ j : Fin 21, Integrable (fun p => w p j) P := fun j =>
    integrable_key_ext (V := V) (fun πExt => (ν πExt).real {meshPoint j.val})
  -- Integrands for gain, old rival costs, and posterior cost
  let FGain : PermanentOrder V → PermanentOrder (WithPhantom V) → ℝ :=
    fun π πExt => ∫ v : ℝ, Z π (1 - v) ∂(ν πExt)
  let FOld : PermanentOrder V → PermanentOrder (WithPhantom V) → Fin 2 → ℝ :=
    fun π πExt e => ∫ v : ℝ, paperCostTable.eval (π.keyClass i) e q v ∂(ν πExt)
  let FNew : PermanentOrder V → PermanentOrder (WithPhantom V) → Fin 2 → ℝ :=
    fun π πExt e => ∫ v : ℝ, posteriorOp (alg1PredMass d π i) t (Z π) σ
      (fun u => paperCostTable.eval (π.keyClass i) e q' u) v ∂(ν πExt)
  let fGain : (V → ℝ) × ℝ → ℝ := fun p =>
    FGain (permanentOrderOfKeys p.1) (extendedPermanentOrder p.1 p.2)
  let fOld : WithPhantom V → (V → ℝ) × ℝ → ℝ := fun A p =>
    FOld (permanentOrderOfKeys p.1) (extendedPermanentOrder p.1 p.2)
      (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 A i)
  let fNew : (V → ℝ) × ℝ → ℝ := fun p =>
    FNew (permanentOrderOfKeys p.1) (extendedPermanentOrder p.1 p.2)
      (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i)
  have hfGain_int : Integrable fGain P := integrable_key_pair (V := V) FGain
  have hfOld_int : ∀ A : WithPhantom V, Integrable (fOld A) P := fun A =>
    integrable_key_triple A i FOld
  have hfNew_int : Integrable fNew P := integrable_key_triple B i FNew
  -- Lower bound `sup'` of old rival costs by the convex combination `(β₀, β₁, 1 - β₀ - β₁)`
  have hne_riv : (rivalsOf i).Nonempty :=
    ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
  have hr0_mem : WithPhantom.base r₀ ∈ rivalsOf i :=
    Finset.mem_erase.mpr ⟨fun h => hr0i (WithPhantom.base.inj h), Finset.mem_univ _⟩
  have hr1_mem : WithPhantom.base r₁ ∈ rivalsOf i :=
    Finset.mem_erase.mpr ⟨fun h => hr1i (WithPhantom.base.inj h), Finset.mem_univ _⟩
  let oldCost : WithPhantom V → ℝ := fun A => lawRivalExpectedCost paperCostTable q i ν A
  have hconv : ∀ (x0 x1 xB M c0 c1 : ℝ),
      0 ≤ c0 → 0 ≤ c1 → c0 + c1 ≤ 1 → x0 ≤ M → x1 ≤ M → xB ≤ M →
      c0 * x0 + c1 * x1 + (1 - c0 - c1) * xB ≤ M := by
    intro x0 x1 xB M c0 c1 hc0 hc1 hcs h0 h1 hB'
    nlinarith only [hc0, hc1, hcs, h0, h1, hB']
  have hsup_lb :
      β₀ * oldCost (.base r₀) + β₁ * oldCost (.base r₁) + (1 - β₀ - β₁) * oldCost B ≤
        (rivalsOf i).sup' hne_riv oldCost :=
    hconv _ _ _ _ β₀ β₁ hβ0 hβ1 hβsum
      (Finset.le_sup' oldCost hr0_mem)
      (Finset.le_sup' oldCost hr1_mem)
      (Finset.le_sup' oldCost hB)
  -- Combine expectations into a single integral over `P`
  let fComb : (V → ℝ) × ℝ → ℝ := fun p =>
    σ * (fGain p - γ * b) +
      (β₀ * fOld (.base r₀) p + β₁ * fOld (.base r₁) p + (1 - β₀ - β₁) * fOld B p) -
      s * fNew p
  have hcomb_eq :=
    integral_comb_eq P σ (γ * b) β₀ β₁ s
      fGain (fOld (.base r₀)) (fOld (.base r₁)) (fOld B) fNew
      hfGain_int (hfOld_int _) (hfOld_int _) (hfOld_int _) hfNew_int
  -- Pointwise a.e. identification with the tilted score
  let g : (V → ℝ) × ℝ → ℝ := fun p =>
    ∑ j : Fin 21, w p j * tiltedScoreG γ two mark ratio t q β₀ β₁ (arcOf p) j
  have hae : fComb =ᵐ[P] g := by
    filter_upwards [ae_injective_extendKeysWithPhantom V] with p hpinj
    have hθinj : Function.Injective p.1 := fun u v huv =>
      WithPhantom.base.inj (hpinj (show extendKeysWithPhantom p.1 p.2 (.base u) =
        extendKeysWithPhantom p.1 p.2 (.base v) from huv))
    let π := permanentOrderOfKeys p.1
    have hpos_eq : arcPos (arcOf p) =
        (open Classical in
          posOfBits two (decide (p.1 r₀ < p.1 i)) (decide (p.1 r₁ < p.1 i))) := by
      by_cases h0 : p.1 r₀ < p.1 i <;> by_cases h1 : p.1 r₁ < p.1 i <;>
        simp [arcOf, arcOfKeys, arcOfPhi, arcPos_mkArc, extendKeysWithPhantom, h0, h1]
    have hτ_eq : π.keyClass i = arcTau (arcOf p) := by
      simp [π, permanentOrderOfKeys_keyClass, arcOf, arcOfKeys, arcOfPhi, arcTau_mkArc,
        extendKeysWithPhantom]
    have heB_eq : rivalIndicatorWithPhantom π p.1 p.2 B i = arcBit (arcOf p) := by
      simp [rivalIndicatorWithPhantom, π, rivalPrecedes_iff_of_inj hθinj,
        arcOf, arcOfKeys, arcOfPhi, arcBit_mkArc, extendKeysWithPhantom]
    have he0_eq : (rivalIndicatorWithPhantom π p.1 p.2 (.base r₀) i).val =
        posBit0Nat two (arcPos (arcOf p)) := by
      rw [hpos_eq, posBit0Nat_posOfBits]
      by_cases h : p.1 r₀ < p.1 i <;>
        simp [rivalIndicatorWithPhantom, π, rivalPrecedes_iff_of_inj hθinj,
          extendKeysWithPhantom, h]
    have he1_eq : two = true →
        (rivalIndicatorWithPhantom π p.1 p.2 (.base r₁) i).val =
          posBit1Nat two (arcPos (arcOf p)) := by
      intro htwo
      rw [hpos_eq, htwo, posBit1Nat_posOfBits_true]
      by_cases h : p.1 r₁ < p.1 i <;>
        simp [rivalIndicatorWithPhantom, π, rivalPrecedes_iff_of_inj hθinj,
          extendKeysWithPhantom, h]
    have hx_eq : alg1PredMass d π i = posMass two t (arcPos (arcOf p)) := by
      rw [hpos_eq]
      exact hmass p.1 hθinj
    have hx'_eq : predecessorMass d π.precedes i = posMass two t (arcPos (arcOf p)) := by
      rw [← alg1PredMass_eq_predecessorMass, hx_eq]
    have hconst_sum : γ * b = ∑ j : Fin 21, w p j * (γ * b) := by
      rw [← Finset.sum_mul, (hw_vec p).2.1, one_mul]
    have hfG : fGain p = ∑ j : Fin 21, w p j * Z π (1 - meshPoint j.val) :=
      integral_of_isMeshLaw (hν (extendedPermanentOrder p.1 p.2)).1 (fun v => Z π (1 - v))
    have hfO : ∀ A : WithPhantom V, fOld A p =
        ∑ j : Fin 21, w p j * paperCostTable.eval (π.keyClass i)
          (rivalIndicatorWithPhantom π p.1 p.2 A i) q (meshPoint j.val) :=
      fun A => integral_of_isMeshLaw (hν (extendedPermanentOrder p.1 p.2)).1
        (fun v => paperCostTable.eval (π.keyClass i)
          (rivalIndicatorWithPhantom π p.1 p.2 A i) q v)
    have hfN : fNew p =
        ∑ j : Fin 21, w p j * posteriorOp (alg1PredMass d π i) t (Z π) σ
          (fun u => paperCostTable.eval (π.keyClass i)
            (rivalIndicatorWithPhantom π p.1 p.2 B i) q' u) (meshPoint j.val) :=
      integral_of_isMeshLaw (hν (extendedPermanentOrder p.1 p.2)).1
        (fun v => posteriorOp (alg1PredMass d π i) t (Z π) σ
          (fun u => paperCostTable.eval (π.keyClass i)
            (rivalIndicatorWithPhantom π p.1 p.2 B i) q' u) v)
    dsimp only [fComb, g]
    rw [hfG, hfO (.base r₀), hfO (.base r₁), hfO B, hfN, hconst_sum, sum_comb_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hz : Z π (1 - meshPoint j.val) = gainVal t (posMass two t (arcPos (arcOf p))) j := by
      dsimp only [Z]
      rw [hx'_eq, basicControl_one_sub_meshPoint]
    have hpost : posteriorOp (alg1PredMass d π i) t (Z π) σ
          (fun u => paperCostTable.eval (π.keyClass i)
            (rivalIndicatorWithPhantom π p.1 p.2 B i) q' u) (meshPoint j.val) =
        postVal (posMass two t (arcPos (arcOf p))) t
          (gainVal t (posMass two t (arcPos (arcOf p))) j) σ ((j.val : ℝ) / 20)
          (fun u => paperCostTable.eval (arcTau (arcOf p)) (arcBit (arcOf p)) q' u) := by
      rw [posteriorOp_eq_postVal, hz, hx_eq, hτ_eq, heB_eq, meshPoint_eq]
    rw [hz, hpost, hτ_eq, heB_eq, meshPoint_eq]
    dsimp only [σ, b, s, q']
    exact pointwise_tiltedScore_eq γ two mark ratio t q β₀ β₁ hβ1_false (arcOf p) j
      (rivalIndicatorWithPhantom π p.1 p.2 (.base r₀) i)
      (rivalIndicatorWithPhantom π p.1 p.2 (.base r₁) i)
      he0_eq he1_eq (w p j)
  -- Partition `∫ p, g p ∂P` over arcs `a : Fin 32` and apply `DiscreteOppOK`
  rcases exists_meshProbVec_of_arc_partition P two opp q X hq.1 hX w arcOf
      hw_vec hw_int (measurableSet_arcOfKeys_eq two i r₀ r₁ B) hprob
      (tiltedScoreG γ two mark ratio t q β₀ β₁) with ⟨pVec, hpVec, hg_disc⟩
  have hdisc_ineq := hmain X hX pVec hpVec
  have hcomb_disc :
      (∫ p, fComb p ∂P) =
        ∑ a : Fin 32, ((arcWeight two opp a : ℝ) / (arcDen two opp : ℝ)) *
          ∑ j : Fin 21, pVec a j * tiltedScoreG γ two mark ratio t q β₀ β₁ a j :=
    (integral_congr_ae hae).trans hg_disc
  have hpost_eq : lawPosteriorExpectedCost paperCostTable q i d Z ν σ B = ∫ p, fNew p ∂P := by
    simp only [lawPosteriorExpectedCost, hdi, exposureUpdate, exposureCap, fNew, FNew, q', P]
  have hgain_eq : lawExpectedGain Z ν = ∫ p, fGain p ∂P := rfl
  have hold_eq : ∀ A, oldCost A = ∫ p, fOld A p ∂P := fun _ => rfl
  unfold lawTestValueWithGamma testValueFromExpWithGamma
  dsimp only
  rw [hdi]
  change 0 ≤ σ * (lawExpectedGain Z ν - γ * b) +
      (b + s) * ((rivalsOf i).sup' hne_riv oldCost - paperCostTable.evalBaseline q * X) -
      s * (lawPosteriorExpectedCost paperCostTable q i d Z ν σ B -
        paperCostTable.evalBaseline (exposureUpdate q t σ) * indepCoverageUpdate X t σ)
  have hbs : b + s = 1 := by dsimp [s]; ring
  have hq' : exposureUpdate q t σ = q' := rfl
  have hres : reserveTerm mark ratio t q X =
      s * paperCostTable.evalBaseline q' * indepCoverageUpdate X t σ -
        paperCostTable.evalBaseline q * X := rfl
  rw [hbs, one_mul, hq', hgain_eq, hpost_eq, mul_sub s, ← mul_assoc s]
  rw [hold_eq (.base r₀), hold_eq (.base r₁), hold_eq B] at hsup_lb
  have hcomb_eq' : (∫ p, fComb p ∂P) =
      σ * ((∫ p, fGain p ∂P) - γ * b) +
        (β₀ * (∫ p, fOld (.base r₀) p ∂P) + β₁ * (∫ p, fOld (.base r₁) p ∂P) +
          (1 - β₀ - β₁) * (∫ p, fOld B p ∂P)) -
        s * (∫ p, fNew p ∂P) := hcomb_eq
  rw [← hcomb_disc, hcomb_eq', hres] at hdisc_ineq
  have hfinal : ∀ (G M O N aX saX : ℝ),
      0 ≤ (G + O - N) + (saX - aX) → O ≤ M → 0 ≤ G + (M - aX) - (N - saX) := by
    intro G M O N aX saX h1 h2
    linarith only [h1, h2]
  exact hfinal _ _ _ _ _ _ hdisc_ineq hsup_lb

/-! ### 8. Main theorem -/

/-- If `DiscretePointOK` holds for `two = decide (t < 17 / 50)` at all `q ∈ [0, 7/2]`,
then the basic control `Z₀` passes the continuation mesh test `(ratio * t, 1 - ratio * t, σ)`
on every selection vector `d ∈ stdSimplex ℝ V` with `d i = t` and nonzero rival list matching
`r⁰(1 - t)`. -/
theorem meshTestPassesWithGamma_of_discrete {γ : ℝ}
    (t : ℝ) (ht0 : 0 < t) (htM : t ≤ sec7M)
    {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℝ) (i : V)
    (hd : d ∈ stdSimplex ℝ V) (hdi : d i = t)
    (hriv : open Classical in
      (rivalList d i).filter (· ≠ 0) = (rZeroMultiset (1 - t)).filter (· ≠ 0))
    (mark : Bool) (ratio : ℝ)
    (hdisc_two : t < 17 / 50 →
      ∀ q ∈ Set.Icc (0 : ℝ) (7 / 2), DiscretePointOKG γ true mark ratio t q)
    (hdisc_one : 17 / 50 ≤ t →
      ∀ q ∈ Set.Icc (0 : ℝ) (7 / 2), DiscretePointOKG γ false mark ratio t q) :
    meshTestPassesWithGamma γ paperCostTable i d
      (fun π => basicControl t (predecessorMass d π.precedes i))
      (ratio * t) (1 - ratio * t) (if mark then 1 else 0) := by
  have _ := And.intro ht0 hd
  intro q hq X hX ν hν B hB
  have hq' : q ∈ Set.Icc (0 : ℝ) (7 / 2) := by simpa [exposureCap] using hq
  have hX' : X ∈ Set.Icc (1 - Real.exp (-q)) (min 1 q) := by
    simpa [exposureLower, exposureUpper] using hX
  have hBi : B ≠ .base i := (Finset.mem_erase.mp hB).1
  let T : Finset V := ((Finset.univ : Finset V).erase i).filter (fun j => d j ≠ 0)
  have hT_map : T.val.map d = (open Classical in (rivalList d i).filter (· ≠ 0)) := by
    unfold rivalList
    rw [Multiset.filter_map]
    simp only [T, Finset.filter_val]
    congr 1
  have hT_eq : T.val.map d = (open Classical in (rZeroMultiset (1 - t)).filter (· ≠ 0)) :=
    hT_map.trans hriv
  have htM' : t ≤ 33 / 50 := by rwa [sec7M_eq] at htM
  by_cases ht : t < 17 / 50
  · -- Two-rival case: `r⁰(1 - t) = [33/50, 1 - t - 33/50]`
    have hmin : min sec7M (1 - t) = 33 / 50 := by
      rw [sec7M_eq]; exact min_eq_left (by linarith)
    have hmax : max (1 - t - sec7M) 0 = 1 - t - 33 / 50 := by
      rw [sec7M_eq]; exact max_eq_left (by linarith)
    have hne0 : (33 / 50 : ℝ) ≠ 0 := by norm_num
    have hne1 : (1 - t - 33 / 50 : ℝ) ≠ 0 := by linarith
    have hrhs : (open Classical in (rZeroMultiset (1 - t)).filter (· ≠ 0)) =
        (33 / 50 : ℝ) ::ₘ (1 - t - 33 / 50) ::ₘ 0 := by
      have hrz : rZeroMultiset (1 - t) = (33 / 50 : ℝ) ::ₘ (1 - t - 33 / 50) ::ₘ 0 := by
        unfold rZeroMultiset rZeroList
        rw [hmin, hmax]
        rfl
      rw [hrz]
      rw [Multiset.filter_cons_of_pos]
      · rw [Multiset.filter_cons_of_pos]
        · rw [Multiset.filter_zero]
        · exact hne1
      · exact hne0
    rcases finset_map_eq_pair T d (33 / 50) (1 - t - 33 / 50) (hT_eq.trans hrhs) with
      ⟨r₀, r₁, hr01, hTpair, hdr0, hdr1⟩
    have hr0_T : r₀ ∈ T := by rw [hTpair]; simp
    have hr1_T : r₁ ∈ T := by rw [hTpair]; simp
    have hr0i : r₀ ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hr0_T).1).1
    have hr1i : r₁ ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hr1_T).1).1
    have hd_zero : ∀ j : V, j ≠ i → j ≠ r₀ → j ≠ r₁ → d j = 0 := by
      intro j hji hj0 hj1
      by_contra hdj
      have hjT : j ∈ T := by
        simp only [T, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨hji, hdj⟩
      rw [hTpair] at hjT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hjT
      exact hjT.elim hj0 hj1
    have hmass : ∀ θ : V → ℝ, Function.Injective θ →
        alg1PredMass d (permanentOrderOfKeys θ) i =
          posMass true t (open Classical in
            posOfBits true (decide (θ r₀ < θ i)) (decide (θ r₁ < θ i))) := by
      intro θ hθ
      unfold alg1PredMass
      rw [← Finset.sum_subset (Finset.subset_univ ({r₀, r₁} : Finset V))]
      · rw [Finset.sum_pair hr01]
        have hp0 : (permanentOrderOfKeys θ).rank r₀ < (permanentOrderOfKeys θ).rank i ↔
            θ r₀ < θ i := permanentOrderOfKeys_precedes_iff_of_inj hθ r₀ i
        have hp1 : (permanentOrderOfKeys θ).rank r₁ < (permanentOrderOfKeys θ).rank i ↔
            θ r₁ < θ i := permanentOrderOfKeys_precedes_iff_of_inj hθ r₁ i
        by_cases h0 : θ r₀ < θ i <;> by_cases h1 : θ r₁ < θ i <;>
          simp [hp0, hp1, h0, h1, hdr0, hdr1, posOfBits, posMass] <;> ring
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        by_cases hji : j = i
        · subst hji; simp
        · simp [hd_zero j hji hj.1 hj.2]
    have hpt := hdisc_two ht q hq'
    by_cases hBr0 : B = .base r₀
    · subst hBr0
      exact lawTestValue_nonneg_of_discreteOpp true mark 0 ratio t q X hq' hX'
        d i r₀ r₁ (.base r₀) hdi hr0i hr1i hB hmass
        (prob_arcOfKeys_true_0 hr0i hr1i hr01) ν hν (hpt 0 (Or.inl rfl))
    · by_cases hBr1 : B = .base r₁
      · subst hBr1
        exact lawTestValue_nonneg_of_discreteOpp true mark 1 ratio t q X hq' hX'
          d i r₀ r₁ (.base r₁) hdi hr0i hr1i hB hmass
          (prob_arcOfKeys_true_1 hr0i hr1i hr01) ν hν (hpt 1 (Or.inl rfl))
      · exact lawTestValue_nonneg_of_discreteOpp true mark 2 ratio t q X hq' hX'
          d i r₀ r₁ B hdi hr0i hr1i hB hmass
          (prob_arcOfKeys_true_2 hr0i hr1i hr01 hBi hBr0 hBr1) ν hν (hpt 2 (Or.inl rfl))
  · -- One-rival case: `r⁰(1 - t) = [1 - t, 0]`
    have ht_ge : 17 / 50 ≤ t := not_lt.mp ht
    have hmin : min sec7M (1 - t) = 1 - t := by
      rw [sec7M_eq]; exact min_eq_right (by linarith)
    have hmax : max (1 - t - sec7M) 0 = 0 := by
      rw [sec7M_eq]; exact max_eq_right (by linarith)
    have hne0 : (1 - t : ℝ) ≠ 0 := by linarith
    have hrhs : (open Classical in (rZeroMultiset (1 - t)).filter (· ≠ 0)) =
        (1 - t : ℝ) ::ₘ 0 := by
      have hrz : rZeroMultiset (1 - t) = (1 - t : ℝ) ::ₘ 0 ::ₘ 0 := by
        unfold rZeroMultiset rZeroList
        rw [hmin, hmax]
        rfl
      rw [hrz]
      rw [Multiset.filter_cons_of_pos]
      · rw [Multiset.filter_cons_of_neg]
        · rw [Multiset.filter_zero]
        · exact not_not.mpr rfl
      · exact hne0
    rcases finset_map_eq_cons_zero T d (1 - t) (hT_eq.trans hrhs) with ⟨r₀, hTsing, hdr0⟩
    have hr0_T : r₀ ∈ T := by rw [hTsing]; simp
    have hr0i : r₀ ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hr0_T).1).1
    have hd_zero : ∀ j : V, j ≠ i → j ≠ r₀ → d j = 0 := by
      intro j hji hj0
      by_contra hdj
      have hjT : j ∈ T := by
        simp only [T, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨hji, hdj⟩
      rw [hTsing, Finset.mem_singleton] at hjT
      exact hj0 hjT
    have hmass : ∀ θ : V → ℝ, Function.Injective θ →
        alg1PredMass d (permanentOrderOfKeys θ) i =
          posMass false t (open Classical in
            posOfBits false (decide (θ r₀ < θ i)) (decide (θ r₀ < θ i))) := by
      intro θ hθ
      unfold alg1PredMass
      rw [Finset.sum_eq_single r₀]
      · have hp0 : (permanentOrderOfKeys θ).rank r₀ < (permanentOrderOfKeys θ).rank i ↔
            θ r₀ < θ i := permanentOrderOfKeys_precedes_iff_of_inj hθ r₀ i
        by_cases h0 : θ r₀ < θ i <;> simp [hp0, h0, hdr0, posOfBits, posMass]
      · intro j _ hj0
        by_cases hji : j = i
        · subst hji; simp
        · simp [hd_zero j hji hj0]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    have hpt := hdisc_one ht_ge q hq'
    by_cases hBr0 : B = .base r₀
    · subst hBr0
      exact lawTestValue_nonneg_of_discreteOpp false mark 0 ratio t q X hq' hX'
        d i r₀ r₀ (.base r₀) hdi hr0i hr0i hB hmass
        (prob_arcOfKeys_false_0 hr0i) ν hν (hpt 0 (Or.inr (by decide)))
    · exact lawTestValue_nonneg_of_discreteOpp false mark 1 ratio t q X hq' hX'
        d i r₀ r₀ B hdi hr0i hr0i hB hmass
        (prob_arcOfKeys_false_1 hr0i hBi hBr0) ν hν (hpt 1 (Or.inr (by decide)))

/-- `meshTestPassesWithGamma_of_discrete` at the paper's target `γ = 3/5`. -/
theorem meshTestPasses_of_discrete
    (t : ℝ) (ht0 : 0 < t) (htM : t ≤ sec7M)
    {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℝ) (i : V)
    (hd : d ∈ stdSimplex ℝ V) (hdi : d i = t)
    (hriv : open Classical in
      (rivalList d i).filter (· ≠ 0) = (rZeroMultiset (1 - t)).filter (· ≠ 0))
    (mark : Bool) (ratio : ℝ)
    (hdisc_two : t < 17 / 50 →
      ∀ q ∈ Set.Icc (0 : ℝ) (7 / 2), DiscretePointOKG (3 / 5) true mark ratio t q)
    (hdisc_one : 17 / 50 ≤ t →
      ∀ q ∈ Set.Icc (0 : ℝ) (7 / 2), DiscretePointOKG (3 / 5) false mark ratio t q) :
    meshTestPasses paperCostTable i d
      (fun π => basicControl t (predecessorMass d π.precedes i))
      (ratio * t) (1 - ratio * t) (if mark then 1 else 0) := by
  have h := meshTestPassesWithGamma_of_discrete (γ := 3 / 5) t ht0 htM d i hd hdi hriv mark ratio
    hdisc_two hdisc_one
  rw [← targetGamma_eq] at h
  exact h

end UL.Proof_clm_e2
