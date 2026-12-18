import UL.Stmt.clm_e_grad_est
import UL.Stmt.cit_hoe63
import UL.Proof.clm_e_grad_est.H1

set_option autoImplicit false

namespace UL.Proof_clm_e_grad_est

open MeasureTheory ProbabilityTheory UL.Proof_lem_5_1

/-! ### 1. Single-replay expectation identities -/

lemma single_mean_pre {n : ℕ} {T : CostTable} (hT : T.Valid)
    (history : List (Arrival n × SelectionAction n))
    (i : Option (Fin n)) (w : ℝ) (B : OfflineWithPhantom n) :
    let st := alg1Run n history
    let q := exposure history i w
    letI := replayStepMeasurableSpace history
    (∫ x : ReplayStepOmega history,
      T.eval ((st.order x.1.1).keyClass i)
        (st.rivalIndicator i B (x.1.1, x.2)) q (st.condCoverage i w x.1.1)
      ∂(replayStepMeasure history)) = rivalExpectedCost T st q i w B := by
  let st := alg1Run n history
  let q := exposure history i w
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  haveI := isProbabilityMeasure_uniformUnitMeasure
  haveI := isProbabilityMeasure_keyMeasure (Option (Fin n))
  let ν := (keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n)))
  haveI : IsProbabilityMeasure ν := inferInstance
  haveI : IsProbabilityMeasure st.withPhantomMeasure := by
    dsimp [SelectionState.withPhantomMeasure]; infer_instance
  letI := replayStepMeasurableSpace history
  haveI := isProbabilityMeasure_replayStepMeasure history
  let g : st.Ω × ℝ → ℝ := fun p =>
    T.eval ((st.order p.1).keyClass i) (st.rivalIndicator i B p) q (st.condCoverage i w p.1)
  have hq := exposure_mem_Icc history i w
  have hg_meas : Measurable g := measurable_eval_rival_run T history q i w B
  have hg_Icc : ∀ p, g p ∈ Set.Icc (0 : ℝ) 1 := by
    intro p
    have hv := condCoverage_mem_Icc' st.μ (fun ω' => st.record ω' i) (fun ω' => st.value ω' i) w p.1
    have hb := (hT.2.2 ((st.order p.1).keyClass i) (st.rivalIndicator i B p) q hq).1
      (st.condCoverage i w p.1) hv
    exact ⟨le_trans hb.1 hb.2.1, hb.2.2⟩
  have hproj_meas : Measurable (fun x : ReplayStepOmega history => (x.1.1, x.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hf_int : Integrable (fun x : ReplayStepOmega history => g (x.1.1, x.2))
      (replayStepMeasure history) :=
    Integrable.of_bound (hg_meas.comp hproj_meas).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_Icc _).1]; exact (hg_Icc _).2)
  have hg_int : Integrable g st.withPhantomMeasure :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_Icc p).1]; exact (hg_Icc p).2)
  have hinner_int : Integrable (fun y : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
      ∫ θ_ph : ℝ, g (y.1, θ_ph) ∂uniformUnitMeasure) (st.μ.prod ν) := by
    dsimp [replayStepMeasure] at hf_int
    exact hf_int.integral_prod_left
  change (∫ x : ReplayStepOmega history, g (x.1.1, x.2) ∂(replayStepMeasure history)) =
    ∫ p : st.Ω × ℝ, g p ∂st.withPhantomMeasure
  dsimp [replayStepMeasure, SelectionState.withPhantomMeasure]
  rw [integral_prod _ hf_int, integral_prod _ hinner_int]
  simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
  exact (integral_prod _ hg_int).symm

lemma single_mean_post {n : ℕ} (T : CostTable)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (ξ : SelectionAction n)
    (i : Option (Fin n)) (w : ℝ) (B : OfflineWithPhantom n) :
    let st' := alg1Step (alg1Run n history) a ξ
    let q' := exposure (history ++ [(a, ξ)]) i w
    letI := replayStepMeasurableSpace history
    (∫ x : ReplayStepOmega history,
      T.eval ((st'.order x.1).keyClass i)
        (st'.rivalIndicator i B x) q' (st'.condCoverage i w x.1)
      ∂(replayStepMeasure history)) = rivalExpectedCost T st' q' i w B := rfl

/-! ### 2. Hoeffding bound for a single rival empirical mean -/

lemma hoeffding_single_mean.{u} (h_cit_hoe63 : S_cit_hoe63.{u}) {n : ℕ}
    (history : List (Arrival n × SelectionAction n))
    {f : ReplayStepOmega history → ℝ}
    (hf_meas : @Measurable (ReplayStepOmega history) ℝ (replayStepMeasurableSpace history) _ f)
    (hf_Icc : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {r : ℕ} (hr : 0 < r) {u₀ : ℝ} (hu : 0 < u₀) :
    letI := replayStepMeasurableSpace history
    let P := replaySeqMeasure history
    let μ := ∫ x : ReplayStepOmega history, f x ∂(replayStepMeasure history)
    P.real {reps | |(∑ m ∈ Finset.range r, f (reps m)) / (r : ℝ) - μ| > u₀} ≤
      2 * Real.exp (-2 * (r : ℝ) * u₀ ^ 2) := by
  letI : MeasurableSpace (ReplayStepOmega history) := replayStepMeasurableSpace history
  haveI := isProbabilityMeasure_replayStepMeasure history
  haveI := isProbabilityMeasure_replaySeqMeasure history
  let P := replaySeqMeasure history
  let X : Fin r → (ℕ → ReplayStepOmega history) → ℝ := fun k reps => f (reps k.val)
  have hX_meas : ∀ k : Fin r, Measurable (X k) :=
    fun k => hf_meas.comp (measurable_pi_apply k.val)
  have hX_indep : iIndepFun X P := by
    have hpi : iIndepFun (fun m : ℕ => fun reps : ℕ → ReplayStepOmega history => f (reps m)) P := by
      dsimp [P, replaySeqMeasure]
      exact ProbabilityTheory.iIndepFun_infinitePi
        (X := fun _ x => f x) (fun _ => hf_meas)
    exact hpi.precomp Fin.val_injective
  let Ω' : Type u := ULift.{u} (ℕ → ReplayStepOmega history)
  letI mΩ' : MeasurableSpace Ω' :=
    MeasurableSpace.comap (ULift.down : Ω' → ℕ → ReplayStepOmega history)
      (@MeasurableSpace.pi _ _ fun _ => replayStepMeasurableSpace history)
  have hm_down : Measurable (ULift.down : Ω' → ℕ → ReplayStepOmega history) :=
    Measurable.of_comap_le le_rfl
  have hm_up : Measurable (ULift.up : (ℕ → ReplayStepOmega history) → Ω') :=
    measurable_iff_comap_le.mpr (by
      dsimp only [mΩ']
      rw [MeasurableSpace.comap_comp]
      have hcomp : (ULift.down : Ω' → ℕ → ReplayStepOmega history) ∘ ULift.up = id := rfl
      rw [hcomp, MeasurableSpace.comap_id])
  let P' : Measure Ω' := Measure.map ULift.up P
  haveI : IsProbabilityMeasure P' := Measure.isProbabilityMeasure_map hm_up.aemeasurable
  let X' : Fin r → Ω' → ℝ := fun k ω' => X k ω'.down
  have hX'_meas : ∀ k : Fin r, AEMeasurable (X' k) P' :=
    fun k => ((hX_meas k).comp hm_down).aemeasurable
  have hX'_indep : iIndepFun X' P' := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hpre_inter : ULift.up ⁻¹' (⋂ k ∈ S, X' k ⁻¹' sets k) = ⋂ k ∈ S, X k ⁻¹' sets k := by
      ext reps; simp [X']
    have hpre_one : ∀ k, ULift.up ⁻¹' (X' k ⁻¹' sets k) = X k ⁻¹' sets k := by
      intro k; ext reps; simp [X']
    have hm_inter : MeasurableSet (⋂ k ∈ S, X' k ⁻¹' sets k) :=
      MeasurableSet.biInter S.countable_toSet fun k hk =>
        ((hX_meas k).comp hm_down) (hsets k hk)
    dsimp only [P']
    rw [Measure.map_apply hm_up hm_inter, hpre_inter]
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul.mp hX_indep S hsets]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hm_k : MeasurableSet (X' k ⁻¹' sets k) :=
      show MeasurableSet (ULift.down ⁻¹' (X k ⁻¹' sets k)) from
        hm_down ((hX_meas k) (hsets k hk))
    rw [Measure.map_apply hm_up hm_k, hpre_one k]
  have hX'_Icc : ∀ k : Fin r, ∀ᵐ ω' ∂P', X' k ω' ∈ Set.Icc (0 : ℝ) 1 :=
    fun k => ae_of_all _ fun ω' => hf_Icc (ω'.down k.val)
  have hhoe := h_cit_hoe63 (Ω := Ω') (P := P') (X := X') hr hX'_meas hX'_indep hX'_Icc hu
  let Xbar : (ℕ → ReplayStepOmega history) → ℝ := fun reps => (1 / (r : ℝ)) * ∑ k : Fin r, X k reps
  let Xbar' : Ω' → ℝ := fun ω' => (1 / (r : ℝ)) * ∑ k : Fin r, X' k ω'
  have hXbar'_meas : Measurable Xbar' :=
    measurable_const.mul (Finset.measurable_sum _ fun k _ => (hX_meas k).comp hm_down)
  have hXbar_eq_int : ∫ ω', Xbar' ω' ∂P' = ∫ reps, Xbar reps ∂P :=
    integral_map hm_up.aemeasurable hXbar'_meas.aestronglyMeasurable
  have hprob_eq : P'.real {ω' | |Xbar' ω' - P'[Xbar']| > u₀} =
      P.real {reps | |Xbar reps - P[Xbar]| > u₀} := by
    have hm_set : MeasurableSet {ω' : Ω' | |Xbar' ω' - P'[Xbar']| > u₀} :=
      measurableSet_lt measurable_const (hXbar'_meas.sub measurable_const).abs
    change ((Measure.map ULift.up P) {ω' : Ω' | |Xbar' ω' - P'[Xbar']| > u₀}).toReal =
      (P {reps | |Xbar reps - P[Xbar]| > u₀}).toReal
    rw [Measure.map_apply hm_up hm_set]
    have hset_eq : ULift.up ⁻¹' {ω' : Ω' | |Xbar' ω' - P'[Xbar']| > u₀} =
        {reps | |Xbar reps - P[Xbar]| > u₀} := by
      ext reps
      change |Xbar' (ULift.up reps) - ∫ ω', Xbar' ω' ∂P'| > u₀ ↔
        |Xbar reps - ∫ r', Xbar r' ∂P| > u₀
      rw [hXbar_eq_int]
    rw [hset_eq]
  dsimp only at hhoe
  rw [show (fun ω : Ω' => (1 / (r : ℝ)) * ∑ k : Fin r, X' k ω) = Xbar' from rfl, hprob_eq] at hhoe
  have hXbar_eq : ∀ reps, Xbar reps = (∑ m ∈ Finset.range r, f (reps m)) / (r : ℝ) := by
    intro reps
    simp only [Xbar, X, Fin.sum_univ_eq_sum_range (fun m : ℕ => f (reps m))]
    ring
  have hmean_k : ∀ k : Fin r, ∫ reps, X k reps ∂P =
      ∫ x : ReplayStepOmega history, f x ∂(replayStepMeasure history) := by
    intro k
    have hmap : Measure.map (fun reps : ℕ → ReplayStepOmega history => reps k.val) P =
        replayStepMeasure history := by
      dsimp [P, replaySeqMeasure]
      exact (measurePreserving_eval_infinitePi
        (fun _ : ℕ => replayStepMeasure history) k.val).map_eq
    rw [← hmap, integral_map (measurable_pi_apply k.val).aemeasurable hf_meas.aestronglyMeasurable]
  have hX_int : ∀ k : Fin r, Integrable (X k) P := fun k =>
    Integrable.of_bound (hX_meas k).aestronglyMeasurable 1
      (ae_of_all _ fun reps => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_Icc _).1]; exact (hf_Icc _).2)
  have hmean : ∫ reps, Xbar reps ∂P =
      ∫ x : ReplayStepOmega history, f x ∂(replayStepMeasure history) := by
    simp only [Xbar, integral_const_mul]
    rw [integral_finset_sum _ (fun k _ => hX_int k)]
    simp_rw [hmean_k, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp [hrne]
  rw [hmean] at hhoe
  simp_rw [hXbar_eq] at hhoe
  exact hhoe

/-! ### 3. Finite `sup'` and `max` difference inequalities, rival cardinality -/

lemma abs_sup'_sub_sup'_le_imp {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f g : α → ℝ) {u : ℝ} (h : u < |s.sup' hs f - s.sup' hs g|) :
    ∃ x ∈ s, u < |f x - g x| := by
  rcases le_total (s.sup' hs g) (s.sup' hs f) with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
    rcases Finset.exists_mem_eq_sup' hs f with ⟨x, hx, hfx⟩
    refine ⟨x, hx, ?_⟩
    have hgx : g x ≤ s.sup' hs g := Finset.le_sup' g hx
    have : u < f x - g x := by linarith
    exact lt_of_lt_of_le this (le_abs_self _)
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at h
    rcases Finset.exists_mem_eq_sup' hs g with ⟨x, hx, hgx⟩
    refine ⟨x, hx, ?_⟩
    have hfx : f x ≤ s.sup' hs f := Finset.le_sup' f hx
    have : u < -(f x - g x) := by linarith
    exact lt_of_lt_of_le this (neg_le_abs _)

lemma abs_max_sub_max_imp {a₁ a₂ b₁ b₂ u : ℝ} (h : u < |max a₁ a₂ - max b₁ b₂|) :
    u < |a₁ - b₁| ∨ u < |a₂ - b₂| := by
  by_contra hnot
  push_neg at hnot
  have h1 := abs_le.mp hnot.1
  have h2 := abs_le.mp hnot.2
  have : |max a₁ a₂ - max b₁ b₂| ≤ u := abs_le.mpr ⟨by
    have hlo : max b₁ b₂ - u ≤ max a₁ a₂ := sub_le_iff_le_add.mpr (max_le
      (by linarith [le_max_left a₁ a₂])
      (by linarith [le_max_right a₁ a₂]))
    linarith,
    by
    have hhi : max a₁ a₂ ≤ max b₁ b₂ + u := max_le
      (by linarith [le_max_left b₁ b₂])
      (by linarith [le_max_right b₁ b₂])
    linarith⟩
  linarith

lemma card_rivalsOf {n : ℕ} (i : Option (Fin n)) : (rivalsOf i).card = n + 1 := by
  unfold rivalsOf
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hcard : Fintype.card (WithPhantom (Option (Fin n))) = n + 2 := by
    rw [Fintype.card_congr (WithPhantom.equivOption (Option (Fin n)))]
    simp [Fintype.card_option]
  omega

/-! ### 4. Part 2a: Tail bound via Hoeffding + union bound -/

private lemma measurable_proj_pre {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {g : α × γ → ℝ} (hg : Measurable g) :
    Measurable (fun x : (α × β) × γ => g (x.1.1, x.2)) :=
  hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

private lemma measurable_eval_rival_pre {n : ℕ} (T : CostTable)
    (history : List (Arrival n × SelectionAction n))
    (q : ℝ) (i : Option (Fin n)) (w : ℝ) (B : OfflineWithPhantom n) :
    let st := alg1Run n history
    @Measurable (ReplayStepOmega history) ℝ (replayStepMeasurableSpace history) _
      (fun x => T.eval ((st.order x.1.1).keyClass i)
        (st.rivalIndicator i B (x.1.1, x.2)) q (st.condCoverage i w x.1.1)) := by
  letI := (alg1Run n history).instMeasurableSpace
  exact measurable_proj_pre (β := (Option (Fin n) → ℝ) × (Option (Fin n) → ℝ))
    (measurable_eval_rival_run T history q i w B)

lemma part2_tail_bound.{u} (h_cit_hoe63 : S_cit_hoe63.{u}) {n : ℕ}
    {T : CostTable} (hT : T.Valid) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n)
    (w : ℝ) {r : ℕ} (hr : 0 < r) (i : Option (Fin n)) {u : ℝ} (hu : 0 ≤ u) :
    letI := replayStepMeasurableSpace history
    (replaySeqMeasure history).real
      {reps | |empGradLevelIntegrand T γ history a ξ r reps i w -
        gradLevelIntegrand T γ history a ξ i w| > u} ≤
      min 1 (4 * ((n : ℝ) + 1) * Real.exp (-2 * (r : ℝ) * u ^ 2)) := by
  letI := replayStepMeasurableSpace history
  haveI := isProbabilityMeasure_replaySeqMeasure history
  set P := replaySeqMeasure history
  have hprob_le1 : P.real
      {reps | |empGradLevelIntegrand T γ history a ξ r reps i w -
        gradLevelIntegrand T γ history a ξ i w| > u} ≤ 1 := by
    calc P.real _ ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
  refine le_min hprob_le1 ?_
  by_cases hu0 : u = 0
  · subst hu0
    have : (1 : ℝ) ≤ 4 * ((n : ℝ) + 1) * Real.exp (-2 * (r : ℝ) * 0 ^ 2) := by
      simp; linarith
    exact le_trans hprob_le1 this
  · have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    cases i with
    | none =>
      have hemp : {reps : ℕ → ReplayStepOmega history |
          |empGradLevelIntegrand T γ history a ξ r reps none w -
            gradLevelIntegrand T γ history a ξ none w| > u} = ∅ := by
        ext reps
        simp [empGradLevelIntegrand, gradLevelIntegrand,
          empPrePotentialLevel, empPostPotentialLevel,
          levelPotentialIntegrand, postLevelPotentialIntegrand, not_lt_of_ge hupos.le]
      rw [hemp, measureReal_empty]
      positivity
    | some j =>
      set i₀ : Option (Fin n) := some j
      let st := alg1Run n history
      let st' := alg1Step st a ξ
      let q := exposure history i₀ w
      let q' := exposure (history ++ [(a, ξ)]) i₀ w
      have hrun : alg1Run n (history ++ [(a, ξ)]) = st' := by
        simp [alg1Run, List.foldl_append, st, st']
      let Epre : OfflineWithPhantom n → Set (ℕ → ReplayStepOmega history) := fun B =>
        {reps | |empPreRivalCost T history i₀ w B r reps -
          rivalExpectedCost T st q i₀ w B| > u}
      let Epost : OfflineWithPhantom n → Set (ℕ → ReplayStepOmega history) := fun B =>
        {reps | |empPostRivalCost T history a ξ i₀ w B r reps -
          rivalExpectedCost T st' q' i₀ w B| > u}
      have hsub : {reps | |empGradLevelIntegrand T γ history a ξ r reps i₀ w -
            gradLevelIntegrand T γ history a ξ i₀ w| > u} ⊆
          (⋃ B ∈ rivalsOf i₀, Epre B) ∪ (⋃ B ∈ rivalsOf i₀, Epost B) := by
        intro reps hreps
        simp only [Set.mem_setOf_eq, empGradLevelIntegrand, gradLevelIntegrand,
          sub_sub_sub_cancel_right] at hreps
        rcases abs_max_sub_max_imp hreps with h1 | h2
        · left
          simp only [empPrePotentialLevel, levelPotentialIntegrand, potentialLevel,
            stateLevelPotential, sub_sub_sub_cancel_right, i₀] at h1
          rcases abs_sup'_sub_sup'_le_imp (rivalsOf i₀) _ _ _ h1 with ⟨B, hB, hBu⟩
          exact Set.mem_biUnion hB hBu
        · right
          simp only [empPostPotentialLevel, postLevelPotentialIntegrand, levelPotentialIntegrand,
            potentialLevel, stateLevelPotential, hrun, sub_sub_sub_cancel_right, i₀] at h2
          rcases abs_sup'_sub_sup'_le_imp (rivalsOf i₀) _ _ _ h2 with ⟨B, hB, hBu⟩
          exact Set.mem_biUnion hB hBu
      have hbound_pre : ∀ B ∈ rivalsOf i₀,
          P.real (Epre B) ≤ 2 * Real.exp (-2 * (r : ℝ) * u ^ 2) := by
        intro B _
        let f : ReplayStepOmega history → ℝ := fun x =>
          T.eval ((st.order x.1.1).keyClass i₀)
            (st.rivalIndicator i₀ B (x.1.1, x.2)) q (st.condCoverage i₀ w x.1.1)
        have hf_meas : @Measurable (ReplayStepOmega history) ℝ
            (replayStepMeasurableSpace history) _ f :=
          measurable_eval_rival_pre T history q i₀ w B
        have hq := exposure_mem_Icc history i₀ w
        have hf_Icc : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := by
          intro x
          letI := st.instMeasurableSpace
          letI := st.isProbabilityMeasure
          have hv := condCoverage_mem_Icc' st.μ (fun ω' => st.record ω' i₀)
            (fun ω' => st.value ω' i₀) w x.1.1
          have hb := (hT.2.2 ((st.order x.1.1).keyClass i₀)
            (st.rivalIndicator i₀ B (x.1.1, x.2)) q hq).1
            (st.condCoverage i₀ w x.1.1) hv
          exact ⟨le_trans hb.1 hb.2.1, hb.2.2⟩
        have hhoe := hoeffding_single_mean h_cit_hoe63 history hf_meas hf_Icc hr hupos
        rw [single_mean_pre hT history i₀ w B] at hhoe
        exact hhoe
      have hbound_post : ∀ B ∈ rivalsOf i₀,
          P.real (Epost B) ≤ 2 * Real.exp (-2 * (r : ℝ) * u ^ 2) := by
        intro B _
        let f : ReplayStepOmega history → ℝ := fun x =>
          T.eval ((st'.order x.1).keyClass i₀)
            (st'.rivalIndicator i₀ B x) q' (st'.condCoverage i₀ w x.1)
        have hf_meas : @Measurable (ReplayStepOmega history) ℝ
            (replayStepMeasurableSpace history) _ f := by
          have hm := measurable_eval_rival_run T (history ++ [(a, ξ)]) q' i₀ w B
          rw [hrun] at hm
          exact hm
        have hq' := exposure_mem_Icc (history ++ [(a, ξ)]) i₀ w
        have hf_Icc : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := by
          intro x
          letI := st'.instMeasurableSpace
          letI := st'.isProbabilityMeasure
          have hv := condCoverage_mem_Icc' st'.μ (fun ω' => st'.record ω' i₀)
            (fun ω' => st'.value ω' i₀) w x.1
          have hb := (hT.2.2 ((st'.order x.1).keyClass i₀)
            (st'.rivalIndicator i₀ B x) q' hq').1
            (st'.condCoverage i₀ w x.1) hv
          exact ⟨le_trans hb.1 hb.2.1, hb.2.2⟩
        have hhoe := hoeffding_single_mean h_cit_hoe63 history hf_meas hf_Icc hr hupos
        rw [single_mean_post T history a ξ i₀ w B] at hhoe
        exact hhoe
      calc P.real {reps | |empGradLevelIntegrand T γ history a ξ r reps i₀ w -
              gradLevelIntegrand T γ history a ξ i₀ w| > u}
          ≤ P.real ((⋃ B ∈ rivalsOf i₀, Epre B) ∪ (⋃ B ∈ rivalsOf i₀, Epost B)) :=
            measureReal_mono hsub
        _ ≤ P.real (⋃ B ∈ rivalsOf i₀, Epre B) + P.real (⋃ B ∈ rivalsOf i₀, Epost B) :=
            measureReal_union_le _ _
        _ ≤ (∑ B ∈ rivalsOf i₀, P.real (Epre B)) + (∑ B ∈ rivalsOf i₀, P.real (Epost B)) :=
            add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _)
        _ ≤ (∑ _ ∈ rivalsOf i₀, 2 * Real.exp (-2 * (r : ℝ) * u ^ 2)) +
            (∑ _ ∈ rivalsOf i₀, 2 * Real.exp (-2 * (r : ℝ) * u ^ 2)) :=
            add_le_add (Finset.sum_le_sum hbound_pre) (Finset.sum_le_sum hbound_post)
        _ = 4 * ((n : ℝ) + 1) * Real.exp (-2 * (r : ℝ) * u ^ 2) := by
            simp only [Finset.sum_const, card_rivalsOf i₀, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
            ring

/-! ### 5. Part 2b: Second-moment bound by layer-cake integration -/

lemma part2_second_moment.{u} (h_cit_hoe63 : S_cit_hoe63.{u}) {n : ℕ}
    {T : CostTable} (hT : T.Valid) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n)
    (hV : 0 < maxOfferedWeight history a)
    (w : ℝ) {r : ℕ} (hr : 0 < r) (i : Option (Fin n)) :
    letI := replayStepMeasurableSpace history
    (∫ reps : ℕ → ReplayStepOmega history,
      (empGradLevelIntegrand T γ history a ξ r reps i w -
        gradLevelIntegrand T γ history a ξ i w) ^ 2
      ∂(replaySeqMeasure history)) ≤ (gradEstH n : ℝ) / (r : ℝ) := by
  letI := replayStepMeasurableSpace history
  haveI := isProbabilityMeasure_replaySeqMeasure history
  set P := replaySeqMeasure history
  let D : (ℕ → ReplayStepOmega history) → ℝ := fun reps =>
    empGradLevelIntegrand T γ history a ξ r reps i w - gradLevelIntegrand T γ history a ξ i w
  let Z : (ℕ → ReplayStepOmega history) → ℝ := fun reps => (D reps) ^ 2
  have hD_meas : Measurable D :=
    (measurable_empGradLevelIntegrand_fixed_w T γ history a ξ r i w).sub measurable_const
  have hZ_meas : Measurable Z := hD_meas.pow_const 2
  have hZ_nonneg : ∀ reps, 0 ≤ Z reps := fun reps => sq_nonneg (D reps)
  have hZ_le : ∀ reps, Z reps ≤ 16 := by
    intro reps
    have h1 := empGradLevelIntegrand_abs_le_two hT hγ0 hγ1 history a ξ hV hr reps i w
    have h2 := gradLevelIntegrand_abs_le_two hT hγ0 hγ1 history a ξ hV i w
    have hD_abs : |D reps| ≤ 4 := by
      calc |D reps| ≤ |empGradLevelIntegrand T γ history a ξ r reps i w| +
              |gradLevelIntegrand T γ history a ξ i w| := abs_sub _ _
        _ ≤ 2 + 2 := add_le_add h1 h2
        _ = 4 := by norm_num
    nlinarith [sq_abs (D reps), abs_nonneg (D reps)]
  set M : ℝ := 4 * ((n : ℝ) + 1)
  have hM_ge4 : 4 ≤ M := by simp [M]
  have hM_pos : 0 < M := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  set s₀ : ℝ := Real.log M / (2 * (r : ℝ))
  have hs₀_pos : 0 < s₀ := div_pos (Real.log_pos (by linarith)) (by positivity)
  have htail_sq : ∀ s : ℝ, 0 < s →
      P {reps | s < Z reps} ≤ ENNReal.ofReal (min 1 (M * Real.exp (-2 * (r : ℝ) * s))) := by
    intro s hs
    have hset : {reps | s < Z reps} =
        {reps | |empGradLevelIntegrand T γ history a ξ r reps i w -
          gradLevelIntegrand T γ history a ξ i w| > Real.sqrt s} := by
      ext reps
      simp only [Set.mem_setOf_eq, Z, D, gt_iff_lt]
      constructor
      · intro h
        have := Real.sqrt_lt_sqrt hs.le h
        rwa [Real.sqrt_sq_eq_abs] at this
      · intro h
        have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg s) h
        rw [Real.mul_self_sqrt hs.le, ← sq, sq_abs] at hsq
        exact hsq
    have htb := part2_tail_bound h_cit_hoe63 hT γ history a ξ w hr i (Real.sqrt_nonneg s)
    rw [Real.sq_sqrt hs.le] at htb
    rw [hset]
    calc P _ = ENNReal.ofReal (P.real _) := (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
      _ ≤ ENNReal.ofReal (min 1 (M * Real.exp (-2 * (r : ℝ) * s))) := ENNReal.ofReal_le_ofReal htb
  have hlc : (∫⁻ reps, ENNReal.ofReal (Z reps) ∂P) =
      ∫⁻ s in Set.Ioi (0 : ℝ), P {reps | s < Z reps} := by
    have h := lintegral_eq_lintegral_meas_lt P (ae_of_all _ hZ_nonneg) hZ_meas.aemeasurable
    simpa only [ENNReal.ofReal_eq_coe_nnreal] using h
  have hlin_le : (∫⁻ reps, ENNReal.ofReal (Z reps) ∂P) ≤
      ENNReal.ofReal ((1 + Real.log M) / (2 * (r : ℝ))) := by
    rw [hlc]
    calc ∫⁻ s in Set.Ioi (0 : ℝ), P {reps | s < Z reps}
        ≤ ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (min 1 (M * Real.exp (-2 * (r : ℝ) * s))) := by
          refine setLIntegral_mono' measurableSet_Ioi fun s hs => htail_sq s hs
      _ = (∫⁻ s in Set.Ioc (0 : ℝ) s₀, ENNReal.ofReal (min 1 (M * Real.exp (-2 * (r : ℝ) * s)))) +
          (∫⁻ s in Set.Ioi s₀, ENNReal.ofReal (min 1 (M * Real.exp (-2 * (r : ℝ) * s)))) := by
          rw [← Set.Ioc_union_Ioi_eq_Ioi hs₀_pos.le,
            lintegral_union measurableSet_Ioi (Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2)]
      _ ≤ (∫⁻ _ in Set.Ioc (0 : ℝ) s₀, (1 : ENNReal)) +
          (∫⁻ s in Set.Ioi s₀, ENNReal.ofReal (M * Real.exp (-2 * (r : ℝ) * s))) := by
          refine add_le_add ?_ ?_
          · refine setLIntegral_mono' measurableSet_Ioc fun s _ => ?_
            simp
          · refine setLIntegral_mono' measurableSet_Ioi fun s _ => ?_
            exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = ENNReal.ofReal s₀ + ENNReal.ofReal (1 / (2 * (r : ℝ))) := by
          congr 1
          · simp [Real.volume_Ioc]
          · have hder : ∀ s ∈ Set.Ici s₀,
                HasDerivAt (fun x : ℝ => -(M / (2 * (r : ℝ))) * Real.exp (-2 * (r : ℝ) * x))
                  (M * Real.exp (-2 * (r : ℝ) * s)) s := by
              intro s _
              have h1 : HasDerivAt (fun x : ℝ => -2 * (r : ℝ) * x) (-2 * (r : ℝ)) s := by
                simpa using (hasDerivAt_id s).const_mul (-2 * (r : ℝ))
              have h2 := h1.exp.const_mul (-(M / (2 * (r : ℝ))))
              convert h2 using 1
              field_simp [hr_pos.ne']
            have htend : Filter.Tendsto
                (fun x : ℝ => -(M / (2 * (r : ℝ))) * Real.exp (-2 * (r : ℝ) * x))
                Filter.atTop (nhds 0) := by
              have h1 : Filter.Tendsto (fun x : ℝ => -2 * (r : ℝ) * x) Filter.atTop Filter.atBot :=
                Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
              have h2 : Filter.Tendsto (fun x : ℝ => Real.exp (-2 * (r : ℝ) * x))
                  Filter.atTop (nhds 0) := Real.tendsto_exp_atBot.comp h1
              simpa using h2.const_mul (-(M / (2 * (r : ℝ))))
            have hint : IntegrableOn (fun s : ℝ => M * Real.exp (-2 * (r : ℝ) * s))
                (Set.Ioi s₀) volume :=
              integrableOn_Ioi_deriv_of_nonneg' hder
                (fun s _ => by positivity) htend
            rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun s => by positivity)]
            have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hder (fun s _ => by positivity) htend
            rw [hval]
            congr 1
            have hexp : Real.exp (-2 * (r : ℝ) * s₀) = M⁻¹ := by
              have harg : -2 * (r : ℝ) * s₀ = -Real.log M := by
                dsimp [s₀]; field_simp [hr_pos.ne']
              rw [harg, Real.exp_neg, Real.exp_log hM_pos]
            rw [hexp]
            field_simp [hM_pos.ne', hr_pos.ne']
            ring
      _ = ENNReal.ofReal ((1 + Real.log M) / (2 * (r : ℝ))) := by
          rw [← ENNReal.ofReal_add hs₀_pos.le (by positivity)]
          congr 1; dsimp [s₀]; ring
  have hlog_le : (1 + Real.log M) / (2 * (r : ℝ)) ≤ (gradEstH n : ℝ) / (r : ℝ) := by
    have hpow : 4 * (n + 1) ≤ 2 ^ Nat.clog 2 (4 * (n + 1)) :=
      Nat.le_pow_clog (by norm_num : 1 < 2) (4 * (n + 1))
    have hpowR : M ≤ (2 : ℝ) ^ Nat.clog 2 (4 * (n + 1)) := by
      have hcast : ((4 * (n + 1) : ℕ) : ℝ) ≤ ((2 ^ Nat.clog 2 (4 * (n + 1)) : ℕ) : ℝ) := by
        exact_mod_cast hpow
      simpa [M] using hcast
    have hlog2 : Real.log 2 ≤ 1 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
        _ = 1 := Real.log_exp 1
    have hlogM : Real.log M ≤ (Nat.clog 2 (4 * (n + 1)) : ℝ) := by
      calc Real.log M ≤ Real.log ((2 : ℝ) ^ Nat.clog 2 (4 * (n + 1))) :=
            Real.log_le_log hM_pos hpowR
        _ = (Nat.clog 2 (4 * (n + 1)) : ℝ) * Real.log 2 := Real.log_pow _ _
        _ ≤ (Nat.clog 2 (4 * (n + 1)) : ℝ) * 1 := by gcongr
        _ = (Nat.clog 2 (4 * (n + 1)) : ℝ) := mul_one _
    have hH : (gradEstH n : ℝ) = 1 + (Nat.clog 2 (4 * (n + 1)) : ℝ) := by
      simp [gradEstH]
    rw [hH]
    have hnum : (1 + Real.log M) / 2 ≤ 1 + (Nat.clog 2 (4 * (n + 1)) : ℝ) := by
      have hc0 : (0 : ℝ) ≤ (Nat.clog 2 (4 * (n + 1)) : ℝ) := Nat.cast_nonneg _
      linarith
    calc (1 + Real.log M) / (2 * (r : ℝ))
        = ((1 + Real.log M) / 2) / (r : ℝ) := by ring
      _ ≤ (1 + (Nat.clog 2 (4 * (n + 1)) : ℝ)) / (r : ℝ) :=
          div_le_div_of_nonneg_right hnum hr_pos.le
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hZ_nonneg) hZ_meas.aestronglyMeasurable]
  calc (∫⁻ reps, ENNReal.ofReal (Z reps) ∂P).toReal
      ≤ (ENNReal.ofReal ((1 + Real.log M) / (2 * (r : ℝ)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_le
    _ = (1 + Real.log M) / (2 * (r : ℝ)) :=
        ENNReal.toReal_ofReal (div_nonneg (by linarith [Real.log_pos (by linarith : 1 < M)]) (by positivity))
    _ ≤ (gradEstH n : ℝ) / (r : ℝ) := hlog_le

end UL.Proof_clm_e_grad_est
