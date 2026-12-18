import UL.Stmt.clm_e_grad_est
import UL.Stmt.lem_5_1
import UL.Proof.lem_5_1.H0

set_option autoImplicit false

namespace UL.Proof_clm_e_grad_est

open MeasureTheory ProbabilityTheory UL.Proof_lem_5_1

/-! ### 1. Probability measure instances -/

lemma isProbabilityMeasure_replayStepMeasure {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) :
    @IsProbabilityMeasure (ReplayStepOmega history) (replayStepMeasurableSpace history)
      (replayStepMeasure history) := by
  let st := alg1Run n history
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  haveI := isProbabilityMeasure_uniformUnitMeasure
  haveI := isProbabilityMeasure_keyMeasure (Option (Fin n))
  dsimp [replayStepMeasure, replayStepMeasurableSpace]
  infer_instance

lemma isProbabilityMeasure_replaySeqMeasure {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) :
    @IsProbabilityMeasure (ℕ → ReplayStepOmega history)
      (@MeasurableSpace.pi _ _ fun _ => replayStepMeasurableSpace history)
      (replaySeqMeasure history) := by
  letI : MeasurableSpace (ReplayStepOmega history) := replayStepMeasurableSpace history
  haveI := isProbabilityMeasure_replayStepMeasure history
  dsimp [replaySeqMeasure]
  infer_instance

lemma isProbabilityMeasure_levelMeasure {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) :
    IsProbabilityMeasure (levelMeasure history a) := by
  unfold levelMeasure
  split_ifs with hV
  · haveI := isProbabilityMeasure_uniformUnitMeasure
    have hm : (offeredWeightsFinset history a).card - 1 + 1 =
        (offeredWeightsFinset history a).card := by
      have hmem0 : (0 : ℝ) ∈ offeredWeightsFinset history a := Finset.mem_insert_self 0 _
      have hmemV : maxOfferedWeight history a ∈ offeredWeightsFinset history a :=
        Finset.max'_mem _ (Finset.insert_nonempty _ _)
      have hcard : 2 ≤ (offeredWeightsFinset history a).card :=
        Finset.one_lt_card.mpr ⟨0, hmem0, _, hmemV, hV.ne⟩
      omega
    have hmeas : Measurable (fun p : Fin ((offeredWeightsFinset history a).card - 1) × ℝ =>
        offerCuts history a (p.1.castSucc.cast hm) +
        p.2 * (offerCuts history a (p.1.succ.cast hm) -
          offerCuts history a (p.1.castSucc.cast hm))) := by
      have h1 : Measurable (fun p : Fin ((offeredWeightsFinset history a).card - 1) × ℝ =>
          offerCuts history a (p.1.castSucc.cast hm)) :=
        (measurable_of_countable (fun k : Fin ((offeredWeightsFinset history a).card - 1) =>
          offerCuts history a (k.castSucc.cast hm))).comp measurable_fst
      have h2 : Measurable (fun p : Fin ((offeredWeightsFinset history a).card - 1) × ℝ =>
          offerCuts history a (p.1.succ.cast hm) - offerCuts history a (p.1.castSucc.cast hm)) :=
        (measurable_of_countable (fun k : Fin ((offeredWeightsFinset history a).card - 1) =>
          offerCuts history a (k.succ.cast hm) - offerCuts history a (k.castSucc.cast hm))).comp measurable_fst
      exact h1.add (measurable_snd.mul h2)
    exact Measure.isProbabilityMeasure_map hmeas.aemeasurable
  · infer_instance

lemma isProbabilityMeasure_gradEstMeasure {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ) :
    @IsProbabilityMeasure (GradEstOmega history B) (gradEstMeasurableSpace history B)
      (gradEstMeasure history a B) := by
  letI := replayStepMeasurableSpace history
  haveI := isProbabilityMeasure_levelMeasure history a
  haveI := isProbabilityMeasure_replaySeqMeasure history
  dsimp [gradEstMeasure, gradEstMeasurableSpace]
  infer_instance

/-! ### 2. Basic helper properties of `offeredWeightsFinset`, `offerCuts`, `CostTable` -/

lemma offeredWeightsFinset_nonneg {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) :
    ∀ x ∈ offeredWeightsFinset history a, (0 : ℝ) ≤ x := by
  intro x hx
  simp only [offeredWeightsFinset, Finset.mem_insert, Finset.mem_biUnion,
    List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and] at hx
  rcases hx with rfl | ⟨arr, _, i, rfl⟩
  · exact le_rfl
  · cases i with
    | none => exact le_rfl
    | some j => exact arr.weight_nonneg j

lemma vertexWeight_mem_offeredWeights_of_mem {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n)
    {arr : Arrival n} (harr : arr ∈ history.map Prod.fst ++ [a]) (i : Option (Fin n)) :
    vertexWeight arr i ∈ offeredWeightsFinset history a := by
  simp only [offeredWeightsFinset, Finset.mem_insert, Finset.mem_biUnion,
    List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr ⟨arr, harr, i, rfl⟩

lemma vertexWeight_mem_offeredWeights {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (i : Option (Fin n)) :
    vertexWeight a i ∈ offeredWeightsFinset history a :=
  vertexWeight_mem_offeredWeights_of_mem history a (by simp) i

lemma vertexWeight_bounds {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (i : Option (Fin n)) :
    0 ≤ vertexWeight a i ∧ vertexWeight a i ≤ maxOfferedWeight history a :=
  ⟨offeredWeightsFinset_nonneg history a _ (vertexWeight_mem_offeredWeights history a i),
   Finset.le_max' _ _ (vertexWeight_mem_offeredWeights history a i)⟩

lemma valueSupport_subset_offeredWeights {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (i : Option (Fin n)) :
    valueSupport history i ⊆ offeredWeightsFinset history a := by
  intro x hx
  simp only [valueSupport, Finset.mem_insert, List.mem_toFinset, List.mem_map] at hx
  rcases hx with rfl | ⟨e, he, rfl⟩
  · exact Finset.mem_insert_self 0 _
  · exact vertexWeight_mem_offeredWeights_of_mem history a
      (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) he)) i

lemma valueSupport_append_subset_offeredWeights {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (ξ : SelectionAction n)
    (i : Option (Fin n)) :
    valueSupport (history ++ [(a, ξ)]) i ⊆ offeredWeightsFinset history a := by
  intro x hx
  simp only [valueSupport, Finset.mem_insert, List.mem_toFinset, List.mem_map,
    List.mem_append, List.mem_singleton] at hx
  rcases hx with rfl | ⟨e, he | rfl, rfl⟩
  · exact Finset.mem_insert_self 0 _
  · exact vertexWeight_mem_offeredWeights_of_mem history a
      (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) he)) i
  · exact vertexWeight_mem_offeredWeights history a i

lemma alg1Run_value_mem_offered {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n)
    (ω : (alg1Run n history).Ω) (i : Option (Fin n)) :
    (alg1Run n history).value ω i ∈ offeredWeightsFinset history a :=
  valueSupport_subset_offeredWeights history a i ((alg1Run_invariants n history).val_mem ω i)

lemma alg1Step_value_mem_offered {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (ξ : SelectionAction n)
    (ω : (alg1Step (alg1Run n history) a ξ).Ω) (i : Option (Fin n)) :
    (alg1Step (alg1Run n history) a ξ).value ω i ∈ offeredWeightsFinset history a := by
  have hrun : alg1Run n (history ++ [(a, ξ)]) = alg1Step (alg1Run n history) a ξ := by
    simp [alg1Run, List.foldl_append]
  have hmem := (alg1Run_invariants n (history ++ [(a, ξ)])).val_mem
  rw [hrun] at hmem
  exact valueSupport_append_subset_offeredWeights history a ξ i (hmem ω i)

lemma maxExposure_eq_exposureCap : maxExposure = exposureCap := by
  norm_num [maxExposure, maxExposureQ, exposureKnotsQ, exposureCap]

lemma exposure_mem_Icc {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (i : Option (Fin n)) (w : ℝ) :
    exposure history i w ∈ Set.Icc (0 : ℝ) maxExposure := by
  rw [maxExposure_eq_exposureCap]
  dsimp [exposure, exposureOfProbs]
  have hsum : 0 ≤ (relevantSelectionProbs history i w).sum := by
    refine List.sum_nonneg fun t ht => ?_
    simp only [relevantSelectionProbs, List.mem_filterMap] at ht
    rcases ht with ⟨p, _, hp⟩
    split_ifs at hp with hc
    · simp only [Option.some.injEq] at hp
      exact hp ▸ hc.2.le
  exact ⟨le_min (by norm_num [exposureCap]) hsum, min_le_left _ _⟩

lemma indepCoverage_mem_Icc {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (i : Option (Fin n)) (w : ℝ) :
    indepCoverage history i w ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [indepCoverage, indepCoverageOfProbs]
  have hmem_Icc : ∀ t ∈ relevantSelectionProbs history i w, 0 ≤ 1 - t ∧ 1 - t ≤ 1 := by
    intro t ht
    simp only [relevantSelectionProbs, List.mem_filterMap] at ht
    rcases ht with ⟨p, _, hp⟩
    split_ifs at hp with hc
    · simp only [Option.some.injEq] at hp
      rw [← hp]
      have hle1 : p.2.d i ≤ 1 := by
        have hsum := p.2.d_mem_simplex.2
        have hnn := p.2.d_mem_simplex.1
        calc p.2.d i ≤ ∑ j : Option (Fin n), p.2.d j :=
              Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
          _ = 1 := hsum
      exact ⟨by linarith, by linarith [hc.2]⟩
  have hprod : ∀ l : List ℝ, (∀ t ∈ l, 0 ≤ t ∧ t ≤ 1) → 0 ≤ l.prod ∧ l.prod ≤ 1 := by
    intro l hl
    induction l with
    | nil => simp
    | cons hd tl ih =>
      have h1 := hl hd (by simp)
      have h2 := ih (fun t ht => hl t (by simp [ht]))
      simp only [List.prod_cons]
      exact ⟨mul_nonneg h1.1 h2.1, mul_le_one₀ h1.2 h2.1 h2.2⟩
  have hp := hprod ((relevantSelectionProbs history i w).map (fun t => 1 - t)) (by
    intro x hx
    rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
    exact hmem_Icc t ht)
  exact ⟨by linarith [hp.2], by linarith [hp.1]⟩

lemma condCoverage_mem_Icc' {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H : Ω → α) (R : Ω → ℝ) (w : ℝ) (ω : Ω) :
    UL.condCoverage μ H R w ω ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [UL.condCoverage, condProb]
  constructor
  · exact ENNReal.toReal_nonneg
  · have hle : ProbabilityTheory.cond μ {ω' | H ω' = H ω} {ω' | w ≤ R ω'} ≤ 1 := by
      by_cases h0 : μ {ω' | H ω' = H ω} = 0
      · simp [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr h0]
      · haveI : IsProbabilityMeasure (ProbabilityTheory.cond μ {ω' | H ω' = H ω}) :=
          ProbabilityTheory.cond_isProbabilityMeasure h0
        calc ProbabilityTheory.cond μ {ω' | H ω' = H ω} {ω' | w ≤ R ω'}
            ≤ ProbabilityTheory.cond μ {ω' | H ω' = H ω} Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle

lemma continuous_meshInterp (f : ℕ → ℝ) : Continuous (meshInterp f) := by
  unfold meshInterp
  refine continuous_finset_sum _ fun k _ => ?_
  refine continuous_const.mul (continuous_const.max (continuous_const.sub ?_))
  exact ((continuous_const.mul continuous_id).sub continuous_const).abs

lemma continuous_costTable_eval (T : CostTable) (τ : Fin 4) (e : Fin 2) (q : ℝ) :
    Continuous (fun v => T.eval τ e q v) := by
  unfold CostTable.eval exposureInterp
  split_ifs
  · exact continuous_meshInterp _
  · exact continuous_meshInterp _
  · refine continuous_finset_sum _ fun j _ => ?_
    split_ifs
    · exact (continuous_const.mul (continuous_meshInterp _)).add
        (continuous_const.mul (continuous_meshInterp _))
    · exact continuous_const

lemma costTable_eval_zero_zero {T : CostTable} (hT : T.Valid) (τ : Fin 4) (e : Fin 2) :
    T.eval τ e 0 0 = 0 := by
  unfold CostTable.eval exposureInterp
  have hk0 : exposureKnot 0 = 0 := by norm_num [exposureKnot, exposureKnotsQ]
  rw [if_pos hk0.ge]
  unfold CostTable.evalAtKnot meshInterp
  dsimp only
  rw [Finset.sum_eq_single 0]
  · simp [hT.1 τ e]
  · intro k _ hk0'
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℕ) ≤ k := Nat.pos_of_ne_zero hk0'
      have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
      rw [abs_of_nonneg (by linarith)]
      exact hkr
    simp only [mul_zero, zero_sub, abs_neg]
    rw [max_eq_left (by linarith), mul_zero]
  · intro h; simp [meshN] at h

lemma exposure_eq_zero_of_gt {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n)
    (i : Option (Fin n)) {w : ℝ} (hw : maxOfferedWeight history a < w) :
    exposure history i w = 0 := by
  have hnil : relevantSelectionProbs history i w = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro t ht
    simp only [relevantSelectionProbs, List.mem_filterMap] at ht
    rcases ht with ⟨p, hp, hpt⟩
    split_ifs at hpt with hc
    · have hle : vertexWeight p.1 i ≤ maxOfferedWeight history a :=
        Finset.le_max' _ _ (vertexWeight_mem_offeredWeights_of_mem history a
          (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) hp)) i)
      exact absurd hc.1 (not_le_of_gt (lt_of_le_of_lt hle hw))
  simp [exposure, hnil, exposureOfProbs, exposureCap]
  norm_num

lemma exposure_append_eq_zero_of_gt {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (ξ : SelectionAction n)
    (i : Option (Fin n)) {w : ℝ} (hw : maxOfferedWeight history a < w) :
    exposure (history ++ [(a, ξ)]) i w = 0 := by
  have hnil : relevantSelectionProbs (history ++ [(a, ξ)]) i w = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro t ht
    simp only [relevantSelectionProbs, List.mem_filterMap, List.mem_append,
      List.mem_singleton] at ht
    rcases ht with ⟨p, hp | rfl, hpt⟩
    · split_ifs at hpt with hc
      · have hle : vertexWeight p.1 i ≤ maxOfferedWeight history a :=
          Finset.le_max' _ _ (vertexWeight_mem_offeredWeights_of_mem history a
            (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) hp)) i)
        exact absurd hc.1 (not_le_of_gt (lt_of_le_of_lt hle hw))
    · split_ifs at hpt with hc
      · have hle := (vertexWeight_bounds history a i).2
        exact absurd hc.1 (not_le_of_gt (lt_of_le_of_lt hle hw))
  simp [exposure, hnil, exposureOfProbs, exposureCap]
  norm_num

lemma indepCoverage_eq_zero_of_gt {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n)
    (i : Option (Fin n)) {w : ℝ} (hw : maxOfferedWeight history a < w) :
    indepCoverage history i w = 0 := by
  have hnil : relevantSelectionProbs history i w = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro t ht
    simp only [relevantSelectionProbs, List.mem_filterMap] at ht
    rcases ht with ⟨p, hp, hpt⟩
    split_ifs at hpt with hc
    · have hle : vertexWeight p.1 i ≤ maxOfferedWeight history a :=
        Finset.le_max' _ _ (vertexWeight_mem_offeredWeights_of_mem history a
          (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) hp)) i)
      exact absurd hc.1 (not_le_of_gt (lt_of_le_of_lt hle hw))
  simp [indepCoverage, hnil, indepCoverageOfProbs]

lemma indepCoverage_append_eq_zero_of_gt {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (ξ : SelectionAction n)
    (i : Option (Fin n)) {w : ℝ} (hw : maxOfferedWeight history a < w) :
    indepCoverage (history ++ [(a, ξ)]) i w = 0 := by
  have hnil : relevantSelectionProbs (history ++ [(a, ξ)]) i w = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro t ht
    simp only [relevantSelectionProbs, List.mem_filterMap, List.mem_append,
      List.mem_singleton] at ht
    rcases ht with ⟨p, hp | rfl, hpt⟩
    · split_ifs at hpt with hc
      · have hle : vertexWeight p.1 i ≤ maxOfferedWeight history a :=
          Finset.le_max' _ _ (vertexWeight_mem_offeredWeights_of_mem history a
            (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) hp)) i)
        exact absurd hc.1 (not_le_of_gt (lt_of_le_of_lt hle hw))
    · split_ifs at hpt with hc
      · have hle := (vertexWeight_bounds history a i).2
        exact absurd hc.1 (not_le_of_gt (lt_of_le_of_lt hle hw))
  simp [indepCoverage, hnil, indepCoverageOfProbs]

lemma condCoverage_eq_zero_of_gt_history {n : ℕ}
    (entries : List (Arrival n × SelectionAction n))
    (i : Option (Fin n)) {w : ℝ}
    (hgt : ∀ x ∈ valueSupport entries i, x < w) (ω : (alg1Run n entries).Ω) :
    (alg1Run n entries).condCoverage i w ω = 0 := by
  unfold SelectionState.condCoverage UL.condCoverage condProb
  have hemp : {ω' : (alg1Run n entries).Ω | w ≤ (alg1Run n entries).value ω' i} = ∅ := by
    ext ω'
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hgt _ ((alg1Run_invariants n entries).val_mem ω' i)
  rw [hemp, measure_empty, ENNReal.toReal_zero]

/-! ### 3. Measurability of rival cost integrands and conditional coverage -/

lemma measurable_condCoverage_run {n : ℕ}
    (entries : List (Arrival n × SelectionAction n)) (i : Option (Fin n)) (w : ℝ) :
    @Measurable (alg1Run n entries).Ω ℝ (alg1Run n entries).instMeasurableSpace _
      ((alg1Run n entries).condCoverage i w) := by
  let st := alg1Run n entries
  letI := st.instMeasurableSpace
  change Measurable (fun ω : st.Ω =>
    condProb st.μ (fun ω' => st.record ω' i) (st.record ω i) {ω' | w ≤ st.value ω' i})
  exact (measurable_from_top (f := fun h : VertexRecord n =>
    condProb st.μ (fun ω' => st.record ω' i) h {ω' | w ≤ st.value ω' i})).comp
    ((alg1Run_invariants n entries).meas_record i)

lemma measurable_rivalIndicator_run {n : ℕ}
    (entries : List (Arrival n × SelectionAction n))
    (i : Option (Fin n)) (B : OfflineWithPhantom n) :
    @Measurable ((alg1Run n entries).Ω × ℝ) (Fin 2)
      (@Prod.instMeasurableSpace _ _ (alg1Run n entries).instMeasurableSpace _) _
      ((alg1Run n entries).rivalIndicator i B) := by
  let st := alg1Run n entries
  letI := st.instMeasurableSpace
  have hkeys : ∀ entries' : List (Arrival n × SelectionAction n),
      @Measurable (alg1Run n entries').Ω (Option (Fin n) → ℝ)
        (alg1Run n entries').instMeasurableSpace _ (alg1Run n entries').keys := by
    intro entries'
    induction entries' using List.reverseRecOn with
    | nil => exact measurable_id
    | append_singleton es e ih =>
      have hrun : alg1Run n (es ++ [e]) = alg1Step (alg1Run n es) e.1 e.2 := by
        simp [alg1Run, List.foldl_append]
      rw [hrun]
      exact ih.comp measurable_fst
  have hpred : MeasurableSet {p : st.Ω × ℝ |
      rivalPrecedes (st.order p.1) (st.keys p.1) p.2 B i} := by
    cases B with
    | base j =>
      exact ((alg1Run_invariants n entries).meas_order.comp measurable_fst)
        (show MeasurableSet {π : PermanentOrder (Option (Fin n)) | π.precedes j i} from trivial)
    | phantom =>
      exact measurableSet_lt measurable_snd
        ((measurable_pi_apply i).comp ((hkeys entries).comp measurable_fst))
  refine measurable_of_discrete_countable fun e => ?_
  fin_cases e
  · change MeasurableSet {p : st.Ω × ℝ | st.rivalIndicator i B p = 0}
    have : {p : st.Ω × ℝ | st.rivalIndicator i B p = 0} =
        {p : st.Ω × ℝ | rivalPrecedes (st.order p.1) (st.keys p.1) p.2 B i}ᶜ := by
      ext p; simp [SelectionState.rivalIndicator]
    rw [this]; exact hpred.compl
  · change MeasurableSet {p : st.Ω × ℝ | st.rivalIndicator i B p = 1}
    have : {p : st.Ω × ℝ | st.rivalIndicator i B p = 1} =
        {p : st.Ω × ℝ | rivalPrecedes (st.order p.1) (st.keys p.1) p.2 B i} := by
      ext p; simp [SelectionState.rivalIndicator]
    rw [this]; exact hpred

lemma measurable_eval_rival_run {n : ℕ} (T : CostTable)
    (entries : List (Arrival n × SelectionAction n))
    (q : ℝ) (i : Option (Fin n)) (w : ℝ) (B : OfflineWithPhantom n) :
    let st := alg1Run n entries
    @Measurable (st.Ω × ℝ) ℝ
      (@Prod.instMeasurableSpace _ _ st.instMeasurableSpace _) _
      (fun p => T.eval ((st.order p.1).keyClass i) (st.rivalIndicator i B p) q
        (st.condCoverage i w p.1)) := by
  let st := alg1Run n entries
  letI := st.instMeasurableSpace
  have hcls : Measurable (fun p : st.Ω × ℝ => (st.order p.1).keyClass i) :=
    (measurable_from_top (f := fun π : PermanentOrder (Option (Fin n)) => π.keyClass i)).comp
      ((alg1Run_invariants n entries).meas_order.comp measurable_fst)
  have hrib : Measurable (fun p : st.Ω × ℝ => st.rivalIndicator i B p) :=
    measurable_rivalIndicator_run entries i B
  have hv : Measurable (fun p : st.Ω × ℝ => st.condCoverage i w p.1) :=
    (measurable_condCoverage_run entries i w).comp measurable_fst
  have heq : (fun p : st.Ω × ℝ =>
      T.eval ((st.order p.1).keyClass i) (st.rivalIndicator i B p) q (st.condCoverage i w p.1)) =
      fun p => ∑ τ : Fin 4, ∑ e : Fin 2,
        if (st.order p.1).keyClass i = τ ∧ st.rivalIndicator i B p = e then
          T.eval τ e q (st.condCoverage i w p.1)
        else 0 := by
    funext p
    rw [Finset.sum_eq_single ((st.order p.1).keyClass i)]
    · rw [Finset.sum_eq_single (st.rivalIndicator i B p)]
      · simp
      · intro e _ he; simp [he.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro τ _ hτ
      exact Finset.sum_eq_zero fun e _ => by simp [hτ.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  dsimp only
  rw [heq]
  refine Finset.measurable_sum _ fun τ _ => Finset.measurable_sum _ fun e _ => ?_
  exact Measurable.ite
    ((measurableSet_eq_fun hcls measurable_const).inter
      (measurableSet_eq_fun hrib measurable_const))
    ((continuous_costTable_eval T τ e q).measurable.comp hv)
    measurable_const

/-! ### 4. Bounds on `stateLevelPotential`, `potentialLevel`, and `dominatedPotential` -/

lemma phantom_mem_rivalsOf {n : ℕ} (i : Option (Fin n)) :
    (WithPhantom.phantom : OfflineWithPhantom n) ∈ rivalsOf i := by
  unfold rivalsOf
  rw [Finset.mem_erase]
  constructor
  · intro h; cases h
  · exact Finset.mem_univ _

lemma rivalExpectedCost_mem_Icc {n : ℕ} {T : CostTable} (hT : T.Valid)
    (entries : List (Arrival n × SelectionAction n))
    (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) maxExposure)
    (i : Option (Fin n)) (w : ℝ) (B : OfflineWithPhantom n) :
    rivalExpectedCost T (alg1Run n entries) q i w B ∈ Set.Icc (0 : ℝ) 1 := by
  let st := alg1Run n entries
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  haveI := isProbabilityMeasure_uniformUnitMeasure
  haveI : IsProbabilityMeasure st.withPhantomMeasure := by
    dsimp [SelectionState.withPhantomMeasure]; infer_instance
  let f : st.Ω × ℝ → ℝ := fun p =>
    T.eval ((st.order p.1).keyClass i) (st.rivalIndicator i B p) q (st.condCoverage i w p.1)
  have hf_meas : Measurable f := measurable_eval_rival_run T entries q i w B
  have hf_Icc : ∀ p, f p ∈ Set.Icc (0 : ℝ) 1 := by
    intro p
    have hv := condCoverage_mem_Icc' st.μ (fun ω' => st.record ω' i) (fun ω' => st.value ω' i) w p.1
    have hb := (hT.2.2 ((st.order p.1).keyClass i) (st.rivalIndicator i B p) q hq).1
      (st.condCoverage i w p.1) hv
    exact ⟨le_trans hb.1 hb.2.1, hb.2.2⟩
  have hf_int : Integrable f st.withPhantomMeasure :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_Icc p).1]; exact (hf_Icc p).2)
  change (∫ p, f p ∂st.withPhantomMeasure) ∈ Set.Icc (0 : ℝ) 1
  constructor
  · exact integral_nonneg fun p => (hf_Icc p).1
  · calc ∫ p, f p ∂st.withPhantomMeasure
        ≤ ∫ _, (1 : ℝ) ∂st.withPhantomMeasure :=
          integral_mono hf_int (integrable_const 1) fun p => (hf_Icc p).2
      _ = 1 := by simp

lemma potentialLevel_bounds_all {n : ℕ} {T : CostTable} (hT : T.Valid)
    (entries : List (Arrival n × SelectionAction n))
    (i : Option (Fin n)) (w : ℝ) :
    potentialLevel T entries i w ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold potentialLevel stateLevelPotential
  set hne : (rivalsOf i).Nonempty :=
    ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
  have hq := exposure_mem_Icc entries i w
  have hX := indepCoverage_mem_Icc entries i w
  have ha := hT.2.1 (exposure entries i w) hq
  have haX0 : 0 ≤ T.evalBaseline (exposure entries i w) * indepCoverage entries i w :=
    mul_nonneg ha.1 hX.1
  have haX1 : T.evalBaseline (exposure entries i w) * indepCoverage entries i w ≤ 1 :=
    mul_le_one₀ ha.2 hX.1 hX.2
  have hsup0 : 0 ≤ (rivalsOf i).sup' hne
      (fun B => rivalExpectedCost T (alg1Run n entries) (exposure entries i w) i w B) := by
    have hph := (rivalExpectedCost_mem_Icc hT entries _ hq i w .phantom).1
    exact le_trans hph (Finset.le_sup' (f := fun B =>
      rivalExpectedCost T (alg1Run n entries) (exposure entries i w) i w B)
      (phantom_mem_rivalsOf i))
  have hsup1 : (rivalsOf i).sup' hne
      (fun B => rivalExpectedCost T (alg1Run n entries) (exposure entries i w) i w B) ≤ 1 :=
    Finset.sup'_le hne _ fun B _ => (rivalExpectedCost_mem_Icc hT entries _ hq i w B).2
  exact ⟨by linarith, by linarith⟩

lemma integral_condCoverage_ge_indepCoverage (h_lem_5_1 : S_lem_5_1) {n : ℕ}
    (entries : List (Arrival n × SelectionAction n))
    (i : Option (Fin n)) {w : ℝ} (hw : 0 < w) :
    let st := alg1Run n entries
    letI := st.instMeasurableSpace
    indepCoverage entries i w ≤ ∫ ω, st.condCoverage i w ω ∂st.μ := by
  let st := alg1Run n entries
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  let v : st.Ω → ℝ := st.condCoverage i w
  let X : ℝ := indepCoverage entries i w
  have hv_meas : Measurable v := measurable_condCoverage_run entries i w
  have hv_Icc : ∀ ω, v ω ∈ Set.Icc (0 : ℝ) 1 :=
    condCoverage_mem_Icc' st.μ (fun ω' => st.record ω' i) (fun ω' => st.value ω' i) w
  have hv_int : Integrable v st.μ :=
    Integrable.of_bound hv_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hv_Icc ω).1]; exact (hv_Icc ω).2)
  have h51 := (h_lem_5_1 n entries i w hw).2
  have hpart : (Set.univ : Set st.Ω) = ⋃ π : PermanentOrder (Option (Fin n)), {ω | st.order ω = π} := by
    ext ω; simp
  have hdisj : Pairwise fun π₁ π₂ : PermanentOrder (Option (Fin n)) =>
      Disjoint {ω : st.Ω | st.order ω = π₁} {ω : st.Ω | st.order ω = π₂} := by
    intro π₁ π₂ hne
    refine Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.symm.trans h2)
  have hms : ∀ π : PermanentOrder (Option (Fin n)), MeasurableSet {ω : st.Ω | st.order ω = π} :=
    fun π => (alg1Run_invariants n entries).meas_order (MeasurableSet.singleton π)
  have hdecomp : ∫ ω, v ω ∂st.μ =
      ∑ π : PermanentOrder (Option (Fin n)), ∫ ω in {ω | st.order ω = π}, v ω ∂st.μ := by
    rw [← setIntegral_univ, hpart,
      integral_iUnion_fintype hms hdisj (fun _ => hv_int.integrableOn)]
  have hprob_sum : ∑ π : PermanentOrder (Option (Fin n)),
      st.μ.real {ω | st.order ω = π} = 1 := by
    have : ∑ π : PermanentOrder (Option (Fin n)), st.μ {ω | st.order ω = π} = 1 := by
      rw [← measure_biUnion_finset (hdisj.set_pairwise _) (fun π _ => hms π)]
      have hun : (⋃ π ∈ (Finset.univ : Finset (PermanentOrder (Option (Fin n)))),
          {ω : st.Ω | st.order ω = π}) = Set.univ := by ext ω; simp
      rw [hun, measure_univ]
    have hfin : ∀ π : PermanentOrder (Option (Fin n)), st.μ {ω | st.order ω = π} ≠ ⊤ :=
      fun π => measure_ne_top st.μ _
    rw [show (1 : ℝ) = (1 : ENNReal).toReal from rfl, ← this,
      ENNReal.toReal_sum (fun π _ => hfin π)]
    rfl
  change X ≤ ∫ ω, v ω ∂st.μ
  rw [hdecomp]
  calc X = ∑ π : PermanentOrder (Option (Fin n)), st.μ.real {ω | st.order ω = π} * X := by
        rw [← Finset.sum_mul, hprob_sum, one_mul]
    _ ≤ ∑ π : PermanentOrder (Option (Fin n)), ∫ ω in {ω | st.order ω = π}, v ω ∂st.μ := by
        refine Finset.sum_le_sum fun π _ => ?_
        by_cases h0 : st.μ {ω | st.order ω = π} = 0
        · simp [Measure.real, h0, setIntegral_measure_zero _ h0]
        · have hge := (h51 π).1
          have hcond_eq : ∫ ω, v ω ∂(ProbabilityTheory.cond st.μ {ω | st.order ω = π}) =
              (st.μ.real {ω | st.order ω = π})⁻¹ *
                ∫ ω in {ω | st.order ω = π}, v ω ∂st.μ := by
            rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
            rfl
          rw [hcond_eq] at hge
          have hpos : 0 < st.μ.real {ω | st.order ω = π} :=
            ENNReal.toReal_pos h0 (measure_ne_top st.μ _)
          have := mul_le_mul_of_nonneg_left hge hpos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this

lemma potentialLevel_nonneg (h_lem_5_1 : S_lem_5_1) {n : ℕ} {T : CostTable} (hT : T.Valid)
    (entries : List (Arrival n × SelectionAction n))
    (i : Option (Fin n)) {w : ℝ} (hw : 0 < w) :
    0 ≤ potentialLevel T entries i w := by
  let st := alg1Run n entries
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  haveI := isProbabilityMeasure_uniformUnitMeasure
  haveI : IsProbabilityMeasure st.withPhantomMeasure := by
    dsimp [SelectionState.withPhantomMeasure]; infer_instance
  unfold potentialLevel stateLevelPotential
  set q := exposure entries i w
  set X := indepCoverage entries i w
  have hq := exposure_mem_Icc entries i w
  have ha0 : 0 ≤ T.evalBaseline q := (hT.2.1 q hq).1
  have hph_mem : (WithPhantom.phantom : OfflineWithPhantom n) ∈ rivalsOf i :=
    phantom_mem_rivalsOf i
  suffices h : T.evalBaseline q * X ≤ rivalExpectedCost T st q i w .phantom by
    have hsup := Finset.le_sup' (f := fun B => rivalExpectedCost T st q i w B) hph_mem
    linarith
  have hv_meas : Measurable (st.condCoverage i w) := measurable_condCoverage_run entries i w
  have hv_Icc : ∀ ω, st.condCoverage i w ω ∈ Set.Icc (0 : ℝ) 1 :=
    condCoverage_mem_Icc' st.μ (fun ω' => st.record ω' i) (fun ω' => st.value ω' i) w
  have hlo_int : Integrable (fun p : st.Ω × ℝ => T.evalBaseline q * st.condCoverage i w p.1)
      st.withPhantomMeasure :=
    Integrable.of_bound
      ((measurable_const.mul (hv_meas.comp measurable_fst)).aestronglyMeasurable) 1
      (ae_of_all _ fun p => by
        have h1 := (hT.2.1 q hq)
        have h2 := hv_Icc p.1
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1.1 h2.1)]
        exact mul_le_one₀ h1.2 h2.1 h2.2)
  have hhi_meas : Measurable (fun p : st.Ω × ℝ =>
      T.eval ((st.order p.1).keyClass i) (st.rivalIndicator i .phantom p) q
        (st.condCoverage i w p.1)) :=
    measurable_eval_rival_run T entries q i w .phantom
  have hhi_int : Integrable (fun p : st.Ω × ℝ =>
      T.eval ((st.order p.1).keyClass i) (st.rivalIndicator i .phantom p) q
        (st.condCoverage i w p.1)) st.withPhantomMeasure :=
    Integrable.of_bound hhi_meas.aestronglyMeasurable 1 (ae_of_all _ fun p => by
      have hb := (hT.2.2 ((st.order p.1).keyClass i) (st.rivalIndicator i .phantom p) q hq).1
        (st.condCoverage i w p.1) (hv_Icc p.1)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_trans hb.1 hb.2.1)]
      exact hb.2.2)
  calc T.evalBaseline q * X
      ≤ T.evalBaseline q * ∫ ω, st.condCoverage i w ω ∂st.μ :=
        mul_le_mul_of_nonneg_left (integral_condCoverage_ge_indepCoverage h_lem_5_1 entries i hw) ha0
    _ = ∫ ω, T.evalBaseline q * st.condCoverage i w ω ∂st.μ := (integral_const_mul _ _).symm
    _ = ∫ p : st.Ω × ℝ, T.evalBaseline q * st.condCoverage i w p.1 ∂st.withPhantomMeasure := by
        dsimp [SelectionState.withPhantomMeasure]
        rw [integral_prod _ hlo_int]
        simp
    _ ≤ rivalExpectedCost T st q i w .phantom := by
        unfold rivalExpectedCost
        refine integral_mono hlo_int hhi_int fun p => ?_
        exact ((hT.2.2 ((st.order p.1).keyClass i) (st.rivalIndicator i .phantom p) q hq).1
          (st.condCoverage i w p.1) (hv_Icc p.1)).2.1

lemma potentialLevel_eq_zero_of_gt {n : ℕ} {T : CostTable} (hT : T.Valid)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n)
    (i : Option (Fin n)) {w : ℝ} (hw : maxOfferedWeight history a < w) :
    potentialLevel T history i w = 0 := by
  unfold potentialLevel stateLevelPotential
  rw [exposure_eq_zero_of_gt history a i hw, indepCoverage_eq_zero_of_gt history a i hw]
  have hzero : ∀ B : OfflineWithPhantom n, rivalExpectedCost T (alg1Run n history) 0 i w B = 0 := by
    intro B
    unfold rivalExpectedCost
    have hv0 : ∀ ω, (alg1Run n history).condCoverage i w ω = 0 :=
      condCoverage_eq_zero_of_gt_history history i (fun x hx =>
        lt_of_le_of_lt (Finset.le_max' _ _ (valueSupport_subset_offeredWeights history a i hx)) hw)
    simp [hv0, costTable_eval_zero_zero hT]
  simp [hzero]

lemma potentialLevel_append_eq_zero_of_gt {n : ℕ} {T : CostTable} (hT : T.Valid)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (ξ : SelectionAction n)
    (i : Option (Fin n)) {w : ℝ} (hw : maxOfferedWeight history a < w) :
    potentialLevel T (history ++ [(a, ξ)]) i w = 0 := by
  unfold potentialLevel stateLevelPotential
  rw [exposure_append_eq_zero_of_gt history a ξ i hw,
    indepCoverage_append_eq_zero_of_gt history a ξ i hw]
  have hzero : ∀ B : OfflineWithPhantom n,
      rivalExpectedCost T (alg1Run n (history ++ [(a, ξ)])) 0 i w B = 0 := by
    intro B
    unfold rivalExpectedCost
    have hv0 : ∀ ω, (alg1Run n (history ++ [(a, ξ)])).condCoverage i w ω = 0 :=
      condCoverage_eq_zero_of_gt_history (history ++ [(a, ξ)]) i (fun x hx =>
        lt_of_le_of_lt
          (Finset.le_max' _ _ (valueSupport_append_subset_offeredWeights history a ξ i hx)) hw)
    simp [hv0, costTable_eval_zero_zero hT]
  simp [hzero]

/-! ### 5. Finite piecewise-constant decomposition in `w` and joint measurability -/

/-- Helper characterizing `offerCuts`: the strictly increasing enumeration `u : Fin (m + 1) → ℝ`
of `offeredWeightsFinset history a` when `0 < maxOfferedWeight history a`. -/
lemma offerCuts_spec {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n)
    (hV : 0 < maxOfferedWeight history a) :
    let S := offeredWeightsFinset history a
    let m := S.card - 1
    let hm : m + 1 = S.card := by
      have hmem0 : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
      have hmemV : maxOfferedWeight history a ∈ S := Finset.max'_mem S (Finset.insert_nonempty _ _)
      have hcard : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨0, hmem0, _, hmemV, hV.ne⟩
      omega
    let u : Fin (m + 1) → ℝ := fun idx => offerCuts history a (idx.cast hm)
    StrictMono u ∧
      u 0 = 0 ∧
      u (Fin.last m) = maxOfferedWeight history a ∧
      (∀ x ∈ S, ∀ (k : Fin m) (w : ℝ), w ∈ Set.Ioc (u k.castSucc) (u k.succ) →
        (w ≤ x ↔ u k.succ ≤ x)) := by
  set S := offeredWeightsFinset history a
  set V := maxOfferedWeight history a
  set m := S.card - 1
  have hmem0 : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
  have hmemV : V ∈ S := Finset.max'_mem S (Finset.insert_nonempty _ _)
  have hcard : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨0, hmem0, V, hmemV, hV.ne⟩
  have hm : m + 1 = S.card := Nat.sub_add_cancel (by omega)
  let u : Fin (m + 1) → ℝ := fun idx => offerCuts history a (idx.cast hm)
  have hu_strict : StrictMono u := fun i j hij =>
    (offerCuts history a).strictMono (show i.cast hm < j.cast hm from hij)
  have hrange : Set.range (offerCuts history a) = (S : Set ℝ) :=
    Finset.range_orderEmbOfFin S rfl
  have hu0 : u 0 = 0 := by
    have h0_mem : u 0 ∈ S := Finset.orderEmbOfFin_mem S rfl _
    have h0_range : (0 : ℝ) ∈ Set.range (offerCuts history a) := by
      rw [hrange]; exact hmem0
    rcases h0_range with ⟨j0, hj0⟩
    have hle0 : u 0 ≤ 0 := calc
      u 0 ≤ u (j0.cast hm.symm) := hu_strict.monotone (Fin.zero_le _)
      _ = offerCuts history a j0 := by simp [u]
      _ = 0 := hj0
    exact le_antisymm hle0 (offeredWeightsFinset_nonneg history a _ h0_mem)
  have hu_last : u (Fin.last m) = V := by
    have hlast_mem : u (Fin.last m) ∈ S := Finset.orderEmbOfFin_mem S rfl _
    have hV_range : V ∈ Set.range (offerCuts history a) := by
      rw [hrange]; exact hmemV
    rcases hV_range with ⟨jV, hjV⟩
    have hVle : V ≤ u (Fin.last m) := calc
      V = offerCuts history a jV := hjV.symm
      _ = u (jV.cast hm.symm) := by simp [u]
      _ ≤ u (Fin.last m) := hu_strict.monotone (Fin.le_last _)
    exact le_antisymm (Finset.le_max' S _ hlast_mem) hVle
  refine ⟨hu_strict, hu0, hu_last, ?_⟩
  intro x hx k w hw
  constructor
  · intro hwx
    have hx_range : x ∈ Set.range (offerCuts history a) := by
      rw [hrange]; exact hx
    rcases hx_range with ⟨jx, hjx⟩
    have hux : u (jx.cast hm.symm) = x := by simp [u, hjx]
    by_contra hnot
    have hlt : u (jx.cast hm.symm) < u k.succ := by linarith
    have hidx : jx.cast hm.symm < k.succ := hu_strict.lt_iff_lt.mp hlt
    have hle : jx.cast hm.symm ≤ k.castSucc := by
      exact Fin.le_def.mpr (Nat.lt_succ_iff.mp (Fin.lt_def.mp hidx))
    have : x ≤ u k.castSucc := hux ▸ hu_strict.monotone hle
    linarith [hw.1]
  · intro hkx
    exact le_trans hw.2 hkx

lemma eq_on_same_cut_class {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (ξ : SelectionAction n)
    (i : Option (Fin n)) {w₁ w₂ : ℝ}
    (hiff : ∀ x ∈ offeredWeightsFinset history a, w₁ ≤ x ↔ w₂ ≤ x) :
    exposure history i w₁ = exposure history i w₂ ∧
    exposure (history ++ [(a, ξ)]) i w₁ = exposure (history ++ [(a, ξ)]) i w₂ ∧
    indepCoverage history i w₁ = indepCoverage history i w₂ ∧
    indepCoverage (history ++ [(a, ξ)]) i w₁ = indepCoverage (history ++ [(a, ξ)]) i w₂ ∧
    (alg1Run n history).condCoverage i w₁ = (alg1Run n history).condCoverage i w₂ ∧
    (alg1Step (alg1Run n history) a ξ).condCoverage i w₁ =
      (alg1Step (alg1Run n history) a ξ).condCoverage i w₂ := by
  have hrel_pre : relevantSelectionProbs history i w₁ = relevantSelectionProbs history i w₂ := by
    unfold relevantSelectionProbs
    refine List.filterMap_congr fun p hp => ?_
    have hmem := vertexWeight_mem_offeredWeights_of_mem history a
      (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) hp)) i
    simp [IsRelevantArrival, hiff _ hmem]
  have hrel_post : relevantSelectionProbs (history ++ [(a, ξ)]) i w₁ =
      relevantSelectionProbs (history ++ [(a, ξ)]) i w₂ := by
    unfold relevantSelectionProbs
    refine List.filterMap_congr fun p hp => ?_
    have hmem : vertexWeight p.1 i ∈ offeredWeightsFinset history a := by
      rcases List.mem_append.mp hp with hp | hp
      · exact vertexWeight_mem_offeredWeights_of_mem history a
          (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) hp)) i
      · simp only [List.mem_singleton] at hp
        subst hp
        exact vertexWeight_mem_offeredWeights history a i
    simp [IsRelevantArrival, hiff _ hmem]
  have hcov_pre : (alg1Run n history).condCoverage i w₁ = (alg1Run n history).condCoverage i w₂ := by
    funext ω
    unfold SelectionState.condCoverage UL.condCoverage condProb
    have hset : {ω' : (alg1Run n history).Ω | w₁ ≤ (alg1Run n history).value ω' i} =
        {ω' : (alg1Run n history).Ω | w₂ ≤ (alg1Run n history).value ω' i} := by
      ext ω'
      exact hiff _ (alg1Run_value_mem_offered history a ω' i)
    rw [hset]
  have hcov_post : (alg1Step (alg1Run n history) a ξ).condCoverage i w₁ =
      (alg1Step (alg1Run n history) a ξ).condCoverage i w₂ := by
    funext ω
    unfold SelectionState.condCoverage UL.condCoverage condProb
    have hset : {ω' : (alg1Step (alg1Run n history) a ξ).Ω |
          w₁ ≤ (alg1Step (alg1Run n history) a ξ).value ω' i} =
        {ω' : (alg1Step (alg1Run n history) a ξ).Ω |
          w₂ ≤ (alg1Step (alg1Run n history) a ξ).value ω' i} := by
      ext ω'
      exact hiff _ (alg1Step_value_mem_offered history a ξ ω' i)
    rw [hset]
  exact ⟨by simp [exposure, hrel_pre], by simp [exposure, hrel_post],
    by simp [indepCoverage, hrel_pre], by simp [indepCoverage, hrel_post],
    hcov_pre, hcov_post⟩

/-- Generic measurability lemma for any function `f : ℝ × α → β` that is constant in `w` on each
piece of the finite partition `Iic 0`, `Ioc (u k) (u (k+1))`, `Ioi V` (and measurable in `α` at
each fixed `w`). -/
lemma measurable_of_const_on_cuts {n : ℕ} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n)
    (hV : 0 < maxOfferedWeight history a)
    {f : ℝ × α → β}
    (hconst : ∀ w₁ w₂ : ℝ, (∀ x ∈ offeredWeightsFinset history a, w₁ ≤ x ↔ w₂ ≤ x) →
      ∀ z : α, f (w₁, z) = f (w₂, z))
    (hmeas : ∀ w : ℝ, Measurable (fun z : α => f (w, z))) :
    Measurable f := by
  classical
  have hspec := offerCuts_spec history a hV
  set S := offeredWeightsFinset history a
  set V := maxOfferedWeight history a
  set m := S.card - 1
  have hmem0 : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
  have hmemV : V ∈ S := Finset.max'_mem S (Finset.insert_nonempty _ _)
  have hcard : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨0, hmem0, V, hmemV, hV.ne⟩
  have hm : m + 1 = S.card := Nat.sub_add_cancel (by omega)
  let u : Fin (m + 1) → ℝ := fun idx => offerCuts history a (idx.cast hm)
  obtain ⟨hu_strict, hu0, hu_last, hu_iff⟩ := hspec
  have hu0' : u 0 = 0 := hu0
  have hu_last' : u (Fin.last m) = V := hu_last
  intro s hs
  have hpre : f ⁻¹' s =
      ({p : ℝ × α | p.1 ≤ 0} ∩ (fun p => f (0, p.2)) ⁻¹' s) ∪
      ({p : ℝ × α | V < p.1} ∩ (fun p => f (V + 1, p.2)) ⁻¹' s) ∪
      ⋃ k : Fin m, ({p : ℝ × α | p.1 ∈ Set.Ioc (u k.castSucc) (u k.succ)} ∩
        (fun p => f (u k.succ, p.2)) ⁻¹' s) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iUnion]
    by_cases hw0 : p.1 ≤ 0
    · have h1 : f p = f (0, p.2) :=
        hconst p.1 0 (fun x hx => by
          have hx0 := offeredWeightsFinset_nonneg history a x hx
          exact ⟨fun _ => hx0, fun _ => le_trans hw0 hx0⟩) p.2
      have hnV : ¬ V < p.1 := by linarith
      have hnk : ∀ k : Fin m, p.1 ∉ Set.Ioc (u k.castSucc) (u k.succ) := fun k hk => by
        have h0le : 0 ≤ u k.castSucc := hu0' ▸ hu_strict.monotone (Fin.zero_le _)
        linarith [hk.1]
      simp [hw0, hnV, hnk, h1]
    · by_cases hwV : V < p.1
      · have h1 : f p = f (V + 1, p.2) :=
          hconst p.1 (V + 1) (fun x hx => by
            have hxV : x ≤ V := Finset.le_max' S x hx
            exact ⟨fun h => absurd (lt_of_le_of_lt hxV hwV) (not_lt_of_ge h),
              fun h => absurd (lt_of_le_of_lt hxV (by linarith)) (not_lt_of_ge h)⟩) p.2
        have hnk : ∀ k : Fin m, p.1 ∉ Set.Ioc (u k.castSucc) (u k.succ) := fun k hk => by
          have hleV : u k.succ ≤ V := by
            calc u k.succ ≤ u (Fin.last m) := hu_strict.monotone (Fin.le_last _)
              _ = V := hu_last'
          linarith [hk.2]
        simp [hw0, hwV, hnk, h1]
      · push_neg at hw0 hwV
        have hex : ∃ k : Fin m, p.1 ∈ Set.Ioc (u k.castSucc) (u k.succ) := by
          let P : ℕ → Prop := fun j => ∃ hj : j < m + 1, p.1 ≤ u ⟨j, hj⟩
          have hP_ex : ∃ j, P j := ⟨m, by omega, by
            change p.1 ≤ u (Fin.last m)
            rw [hu_last']
            exact hwV⟩
          let j0 := Nat.find hP_ex
          have hj0 := Nat.find_spec hP_ex
          have hj0_lt : j0 < m + 1 := hj0.1
          have hj0_pos : 0 < j0 := by
            by_contra h0
            have hz : j0 = 0 := by omega
            have hle0 : p.1 ≤ u 0 := by
              have := hj0.2
              have hfin : (⟨j0, hj0_lt⟩ : Fin (m + 1)) = 0 := by ext; exact hz
              rwa [hfin] at this
            linarith [hu0']
          refine ⟨⟨j0 - 1, by omega⟩, ?_, ?_⟩
          · have hnot : ¬ P (j0 - 1) := Nat.find_min hP_ex (by omega)
            by_contra hle
            exact hnot ⟨by omega, le_of_not_gt hle⟩
          · convert hj0.2 using 2; ext; dsimp [Fin.succ]; omega
        simp only [not_le.mpr hw0, false_and, not_lt.mpr hwV, false_or]
        constructor
        · intro hfp
          rcases hex with ⟨k, hk⟩
          exact ⟨k, hk, by rwa [← hconst p.1 (u k.succ) (fun x hx => hu_iff x hx k p.1 hk) p.2]⟩
        · rintro ⟨k, hk, hfuk⟩
          rwa [hconst p.1 (u k.succ) (fun x hx => hu_iff x hx k p.1 hk) p.2]
  rw [hpre]
  refine ((MeasurableSet.inter (measurableSet_le measurable_fst measurable_const)
      (((hmeas 0).comp measurable_snd) hs)).union
    (MeasurableSet.inter (measurableSet_lt measurable_const measurable_fst)
      (((hmeas (V + 1)).comp measurable_snd) hs))).union ?_
  refine MeasurableSet.iUnion fun k => MeasurableSet.inter ?_ ?_
  · exact measurable_fst measurableSet_Ioc
  · exact ((hmeas (u k.succ)).comp measurable_snd) hs

private lemma rivalExpectedCost_congr {n : ℕ} (T : CostTable) (st : SelectionState n)
    {q₁ q₂ : ℝ} (hq : q₁ = q₂) (i : Option (Fin n)) {w₁ w₂ : ℝ}
    (hcov : st.condCoverage i w₁ = st.condCoverage i w₂) (B : OfflineWithPhantom n) :
    rivalExpectedCost T st q₁ i w₁ B = rivalExpectedCost T st q₂ i w₂ B := by
  subst hq
  dsimp only [rivalExpectedCost]
  simp only [hcov]

private lemma stateLevelPotential_congr {n : ℕ} (T : CostTable) (st : SelectionState n)
    {q₁ q₂ X₁ X₂ : ℝ} (hq : q₁ = q₂) (hX : X₁ = X₂) (i : Option (Fin n)) {w₁ w₂ : ℝ}
    (hcov : st.condCoverage i w₁ = st.condCoverage i w₂) :
    stateLevelPotential T st q₁ X₁ i w₁ = stateLevelPotential T st q₂ X₂ i w₂ := by
  subst hq; subst hX
  dsimp only [stateLevelPotential]
  congr 1
  exact Finset.sup'_congr _ rfl fun B _ => rivalExpectedCost_congr T st rfl i hcov B

lemma measurable_of_const_on_cuts_1 {n : ℕ} {β : Type*} [MeasurableSpace β]
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n)
    (hV : 0 < maxOfferedWeight history a)
    {f : ℝ → β}
    (hconst : ∀ w₁ w₂ : ℝ, (∀ x ∈ offeredWeightsFinset history a, w₁ ≤ x ↔ w₂ ≤ x) →
      f w₁ = f w₂) :
    Measurable f := by
  have hm : Measurable (fun p : ℝ × Bool => f p.1) :=
    measurable_of_const_on_cuts history a hV
      (f := fun p : ℝ × Bool => f p.1)
      (fun w₁ w₂ hiff _ => hconst w₁ w₂ hiff)
      (fun w => by
        intro s _
        by_cases h : f w ∈ s
        · convert MeasurableSet.univ; ext _; simp [h]
        · convert MeasurableSet.empty; ext _; simp [h])
  exact hm.comp (measurable_id.prodMk (measurable_const (a := false)))

lemma measurable_levelPotentialIntegrand {n : ℕ} (T : CostTable)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (ξ : SelectionAction n)
    (hV : 0 < maxOfferedWeight history a) (i : Option (Fin n)) :
    Measurable (fun w => levelPotentialIntegrand T history i w) := by
  refine measurable_of_const_on_cuts_1 history a hV fun w₁ w₂ hiff => ?_
  cases i with
  | none => rfl
  | some j =>
    obtain ⟨hq, _, hX, _, hcov, _⟩ := eq_on_same_cut_class history a ξ (some j) hiff
    exact stateLevelPotential_congr T (alg1Run n history) hq hX (some j) hcov

lemma measurable_postLevelPotentialIntegrand {n : ℕ} (T : CostTable)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (ξ : SelectionAction n)
    (hV : 0 < maxOfferedWeight history a) (i : Option (Fin n)) :
    Measurable (fun w => postLevelPotentialIntegrand T history a ξ i w) := by
  have hrun : alg1Run n (history ++ [(a, ξ)]) = alg1Step (alg1Run n history) a ξ := by
    simp [alg1Run, List.foldl_append]
  refine measurable_of_const_on_cuts_1 history a hV fun w₁ w₂ hiff => ?_
  cases i with
  | none => rfl
  | some j =>
    obtain ⟨_, hq', _, hX', _, hcov'⟩ := eq_on_same_cut_class history a ξ (some j) hiff
    dsimp only [postLevelPotentialIntegrand, levelPotentialIntegrand, potentialLevel]
    rw [hrun]
    exact stateLevelPotential_congr T (alg1Step (alg1Run n history) a ξ) hq' hX' (some j) hcov'

lemma measurable_gradLevelIntegrand {n : ℕ} (T : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (ξ : SelectionAction n)
    (hV : 0 < maxOfferedWeight history a) (i : Option (Fin n)) :
    Measurable (fun w => gradLevelIntegrand T γ history a ξ i w) := by
  unfold gradLevelIntegrand
  exact ((measurable_levelPotentialIntegrand T history a ξ hV i).max
    (measurable_postLevelPotentialIntegrand T history a ξ hV i)).sub measurable_const

private lemma measurable_sup'_finset {α β : Type*} [MeasurableSpace α]
    (s : Finset β) (hs : s.Nonempty) (f : β → α → ℝ) (hf : ∀ b ∈ s, Measurable (f b)) :
    Measurable (fun x => s.sup' hs (fun b => f b x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton b =>
    simpa using hf b (Finset.mem_singleton_self b)
  | cons b t hbt ht ih =>
    have heq : (fun x => (Finset.cons b t hbt).sup' (Finset.cons_nonempty hbt) (fun c => f c x)) =
        fun x => max (f b x) (t.sup' ht (fun c => f c x)) := by
      funext x
      exact Finset.sup'_cons ht (fun c => f c x)
    rw [heq]
    exact (hf b (Finset.mem_cons_self b t)).max
      (ih (fun c hc => hf c (Finset.mem_cons_of_mem hc)))

lemma measurable_empGradLevelIntegrand_fixed_w {n : ℕ} (T : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (ξ : SelectionAction n)
    (r : ℕ) (i : Option (Fin n)) (w : ℝ) :
    letI := replayStepMeasurableSpace history
    Measurable (fun reps : ℕ → ReplayStepOmega history =>
      empGradLevelIntegrand T γ history a ξ r reps i w) := by
  letI := replayStepMeasurableSpace history
  have hpre : Measurable (fun reps : ℕ → ReplayStepOmega history =>
      empPrePotentialLevel T history i w r reps) := by
    cases i with
    | none => exact measurable_const
    | some j =>
      unfold empPrePotentialLevel
      refine (measurable_sup'_finset _ _ _ fun B _ => ?_).sub measurable_const
      unfold empPreRivalCost
      refine (Finset.measurable_sum _ fun m _ => ?_).div_const _
      have hm_single := measurable_eval_rival_run T history (exposure history (some j) w) (some j) w B
      let proj : ReplayStepOmega history → (alg1Run n history).Ω × ℝ := fun x => (x.1.1, x.2)
      letI := (alg1Run n history).instMeasurableSpace
      have hproj : Measurable proj := (measurable_fst.comp measurable_fst).prodMk measurable_snd
      exact (hm_single.comp hproj).comp (measurable_pi_apply m)
  have hpost : Measurable (fun reps : ℕ → ReplayStepOmega history =>
      empPostPotentialLevel T history a ξ i w r reps) := by
    cases i with
    | none => exact measurable_const
    | some j =>
      have hrun : alg1Run n (history ++ [(a, ξ)]) = alg1Step (alg1Run n history) a ξ := by
        simp [alg1Run, List.foldl_append]
      unfold empPostPotentialLevel
      refine (measurable_sup'_finset _ _ _ fun B _ => ?_).sub measurable_const
      unfold empPostRivalCost
      refine (Finset.measurable_sum _ fun m _ => ?_).div_const _
      have hm_single := measurable_eval_rival_run T (history ++ [(a, ξ)])
        (exposure (history ++ [(a, ξ)]) (some j) w) (some j) w B
      rw [hrun] at hm_single
      exact hm_single.comp (measurable_pi_apply m)
  unfold empGradLevelIntegrand
  exact (hpre.max hpost).sub measurable_const

lemma measurable_empGradLevelIntegrand {n : ℕ} (T : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (ξ : SelectionAction n)
    (hV : 0 < maxOfferedWeight history a) (r : ℕ) (i : Option (Fin n)) :
    letI := replayStepMeasurableSpace history
    Measurable (fun p : ℝ × (ℕ → ReplayStepOmega history) =>
      empGradLevelIntegrand T γ history a ξ r p.2 i p.1) := by
  letI := replayStepMeasurableSpace history
  refine measurable_of_const_on_cuts history a hV ?_
    (measurable_empGradLevelIntegrand_fixed_w T γ history a ξ r i)
  intro w₁ w₂ hiff reps
  cases i with
  | none =>
    simp [empGradLevelIntegrand, empPrePotentialLevel, empPostPotentialLevel]
  | some j =>
    obtain ⟨hq, hq', hX, hX', hcov, hcov'⟩ := eq_on_same_cut_class history a ξ (some j) hiff
    simp [empGradLevelIntegrand, empPrePotentialLevel, empPostPotentialLevel,
      empPreRivalCost, empPostRivalCost, hq, hq', hX, hX', hcov, hcov']

/-! ### 6. Pointwise bounds on `gradLevelIntegrand`, `empGradLevelIntegrand`, and Part 1 -/

lemma empRivalCost_mem_Icc_pre {n : ℕ} {T : CostTable} (hT : T.Valid)
    (history : List (Arrival n × SelectionAction n)) (i : Option (Fin n)) (w : ℝ)
    (B : OfflineWithPhantom n) {r : ℕ} (hr : 0 < r) (reps : ℕ → ReplayStepOmega history) :
    empPreRivalCost T history i w B r reps ∈ Set.Icc (0 : ℝ) 1 := by
  let st := alg1Run n history
  have hq := exposure_mem_Icc history i w
  unfold empPreRivalCost
  have hterm : ∀ m,
      T.eval ((st.order (reps m).1.1).keyClass i)
        (st.rivalIndicator i B ((reps m).1.1, (reps m).2))
        (exposure history i w)
        (st.condCoverage i w (reps m).1.1) ∈ Set.Icc (0 : ℝ) 1 := by
    intro m
    letI := st.instMeasurableSpace
    letI := st.isProbabilityMeasure
    have hv := condCoverage_mem_Icc' st.μ (fun ω' => st.record ω' i) (fun ω' => st.value ω' i) w (reps m).1.1
    have hb := (hT.2.2 ((st.order (reps m).1.1).keyClass i)
      (st.rivalIndicator i B ((reps m).1.1, (reps m).2)) (exposure history i w) hq).1
      (st.condCoverage i w (reps m).1.1) hv
    exact ⟨le_trans hb.1 hb.2.1, hb.2.2⟩
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun m _ => (hterm m).1) hrpos.le
  · calc (∑ m ∈ Finset.range r, _) / (r : ℝ)
        ≤ (∑ _ ∈ Finset.range r, (1 : ℝ)) / (r : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => (hterm m).2) hrpos.le
      _ = 1 := by simp [hrpos.ne']

lemma empRivalCost_mem_Icc_post {n : ℕ} {T : CostTable} (hT : T.Valid)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (ξ : SelectionAction n)
    (i : Option (Fin n)) (w : ℝ) (B : OfflineWithPhantom n) {r : ℕ} (hr : 0 < r)
    (reps : ℕ → ReplayStepOmega history) :
    empPostRivalCost T history a ξ i w B r reps ∈ Set.Icc (0 : ℝ) 1 := by
  let st' := alg1Step (alg1Run n history) a ξ
  have hq := exposure_mem_Icc (history ++ [(a, ξ)]) i w
  unfold empPostRivalCost
  have hterm : ∀ m,
      T.eval ((st'.order (reps m).1).keyClass i)
        (st'.rivalIndicator i B (reps m))
        (exposure (history ++ [(a, ξ)]) i w)
        (st'.condCoverage i w (reps m).1) ∈ Set.Icc (0 : ℝ) 1 := by
    intro m
    letI := st'.instMeasurableSpace
    letI := st'.isProbabilityMeasure
    have hv := condCoverage_mem_Icc' st'.μ (fun ω' => st'.record ω' i) (fun ω' => st'.value ω' i) w (reps m).1
    have hb := (hT.2.2 ((st'.order (reps m).1).keyClass i)
      (st'.rivalIndicator i B (reps m)) (exposure (history ++ [(a, ξ)]) i w) hq).1
      (st'.condCoverage i w (reps m).1) hv
    exact ⟨le_trans hb.1 hb.2.1, hb.2.2⟩
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun m _ => (hterm m).1) hrpos.le
  · calc (∑ m ∈ Finset.range r, _) / (r : ℝ)
        ≤ (∑ _ ∈ Finset.range r, (1 : ℝ)) / (r : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => (hterm m).2) hrpos.le
      _ = 1 := by simp [hrpos.ne']

lemma empGradLevelIntegrand_abs_le_two {n : ℕ} {T : CostTable} (hT : T.Valid)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (ξ : SelectionAction n)
    (hV : 0 < maxOfferedWeight history a)
    {r : ℕ} (hr : 0 < r) (reps : ℕ → ReplayStepOmega history)
    (i : Option (Fin n)) (w : ℝ) :
    |empGradLevelIntegrand T γ history a ξ r reps i w| ≤ 2 := by
  have hpre : empPrePotentialLevel T history i w r reps ∈ Set.Icc (-1 : ℝ) 1 := by
    cases i with
    | none => simp [empPrePotentialLevel]
    | some j =>
      unfold empPrePotentialLevel
      set hne : (rivalsOf (some j)).Nonempty :=
        ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
      have hq := exposure_mem_Icc history (some j) w
      have hX := indepCoverage_mem_Icc history (some j) w
      have ha := hT.2.1 _ hq
      have h0 : 0 ≤ (rivalsOf (some j)).sup' hne
          (fun B => empPreRivalCost T history (some j) w B r reps) :=
        le_trans (empRivalCost_mem_Icc_pre hT history (some j) w .phantom hr reps).1
          (Finset.le_sup' (f := fun B => empPreRivalCost T history (some j) w B r reps)
            (phantom_mem_rivalsOf (some j)))
      have h1 : (rivalsOf (some j)).sup' hne
          (fun B => empPreRivalCost T history (some j) w B r reps) ≤ 1 :=
        Finset.sup'_le hne _ fun B _ => (empRivalCost_mem_Icc_pre hT history (some j) w B hr reps).2
      have haX0 : 0 ≤ T.evalBaseline (exposure history (some j) w) * indepCoverage history (some j) w :=
        mul_nonneg ha.1 hX.1
      have haX1 : T.evalBaseline (exposure history (some j) w) * indepCoverage history (some j) w ≤ 1 :=
        mul_le_one₀ ha.2 hX.1 hX.2
      exact ⟨by linarith, by linarith⟩
  have hpost : empPostPotentialLevel T history a ξ i w r reps ∈ Set.Icc (-1 : ℝ) 1 := by
    cases i with
    | none => simp [empPostPotentialLevel]
    | some j =>
      unfold empPostPotentialLevel
      set hne : (rivalsOf (some j)).Nonempty :=
        ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
      have hq := exposure_mem_Icc (history ++ [(a, ξ)]) (some j) w
      have hX := indepCoverage_mem_Icc (history ++ [(a, ξ)]) (some j) w
      have ha := hT.2.1 _ hq
      have h0 : 0 ≤ (rivalsOf (some j)).sup' hne
          (fun B => empPostRivalCost T history a ξ (some j) w B r reps) :=
        le_trans (empRivalCost_mem_Icc_post hT history a ξ (some j) w .phantom hr reps).1
          (Finset.le_sup' (f := fun B => empPostRivalCost T history a ξ (some j) w B r reps)
            (phantom_mem_rivalsOf (some j)))
      have h1 : (rivalsOf (some j)).sup' hne
          (fun B => empPostRivalCost T history a ξ (some j) w B r reps) ≤ 1 :=
        Finset.sup'_le hne _ fun B _ => (empRivalCost_mem_Icc_post hT history a ξ (some j) w B hr reps).2
      have haX0 : 0 ≤ T.evalBaseline (exposure (history ++ [(a, ξ)]) (some j) w) *
          indepCoverage (history ++ [(a, ξ)]) (some j) w := mul_nonneg ha.1 hX.1
      have haX1 : T.evalBaseline (exposure (history ++ [(a, ξ)]) (some j) w) *
          indepCoverage (history ++ [(a, ξ)]) (some j) w ≤ 1 := mul_le_one₀ ha.2 hX.1 hX.2
      exact ⟨by linarith, by linarith⟩
  have hwi := vertexWeight_bounds history a i
  have hgw0 : 0 ≤ γ * vertexWeight a i / maxOfferedWeight history a :=
    div_nonneg (mul_nonneg hγ0 hwi.1) hV.le
  have hgw1 : γ * vertexWeight a i / maxOfferedWeight history a ≤ 1 :=
    (div_le_one hV).mpr (by nlinarith)
  unfold empGradLevelIntegrand
  rw [abs_le]
  constructor
  · linarith [le_max_left (empPrePotentialLevel T history i w r reps)
      (empPostPotentialLevel T history a ξ i w r reps), hpre.1]
  · linarith [max_le hpre.2 hpost.2]

lemma gradLevelIntegrand_abs_le_two {n : ℕ} {T : CostTable} (hT : T.Valid)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (ξ : SelectionAction n)
    (hV : 0 < maxOfferedWeight history a)
    (i : Option (Fin n)) (w : ℝ) :
    |gradLevelIntegrand T γ history a ξ i w| ≤ 2 := by
  have hpre : levelPotentialIntegrand T history i w ∈ Set.Icc (-1 : ℝ) 1 := by
    cases i with
    | none => simp [levelPotentialIntegrand]
    | some j => exact potentialLevel_bounds_all hT history (some j) w
  have hpost : postLevelPotentialIntegrand T history a ξ i w ∈ Set.Icc (-1 : ℝ) 1 := by
    cases i with
    | none => simp [postLevelPotentialIntegrand, levelPotentialIntegrand]
    | some j => exact potentialLevel_bounds_all hT (history ++ [(a, ξ)]) (some j) w
  have hwi := vertexWeight_bounds history a i
  have hgw0 : 0 ≤ γ * vertexWeight a i / maxOfferedWeight history a :=
    div_nonneg (mul_nonneg hγ0 hwi.1) hV.le
  have hgw1 : γ * vertexWeight a i / maxOfferedWeight history a ≤ 1 :=
    (div_le_one hV).mpr (by nlinarith)
  unfold gradLevelIntegrand
  rw [abs_le]
  constructor
  · linarith [le_max_left (levelPotentialIntegrand T history i w)
      (postLevelPotentialIntegrand T history a ξ i w), hpre.1]
  · linarith [max_le hpre.2 hpost.2]

lemma dominatedPotential_eq_setIntegral_Ioc (h_lem_5_1 : S_lem_5_1) {n : ℕ}
    {T : CostTable} (hT : T.Valid)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (ξ : SelectionAction n)
    (hV : 0 < maxOfferedWeight history a) (i : Option (Fin n)) :
    dominatedPotential T history a ξ i =
      ∫ w in Set.Ioc (0 : ℝ) (maxOfferedWeight history a),
        max (levelPotentialIntegrand T history i w)
          (postLevelPotentialIntegrand T history a ξ i w) := by
  unfold dominatedPotential
  set f : ℝ → ℝ := fun w =>
    max (levelPotentialIntegrand T history i w)
      (postLevelPotentialIntegrand T history a ξ i w)
  have hf_zero : ∀ w ∈ Set.Ioi (maxOfferedWeight history a), f w = 0 := by
    intro w hw
    cases i with
    | none => simp [f, levelPotentialIntegrand, postLevelPotentialIntegrand]
    | some j =>
      simp [f, levelPotentialIntegrand, postLevelPotentialIntegrand,
        potentialLevel_eq_zero_of_gt hT history a (some j) hw,
        potentialLevel_append_eq_zero_of_gt hT history a ξ (some j) hw]
  have hf_meas : Measurable f :=
    (measurable_levelPotentialIntegrand T history a ξ hV i).max
      (measurable_postLevelPotentialIntegrand T history a ξ hV i)
  have hf_Icc : ∀ w ∈ Set.Ioc (0 : ℝ) (maxOfferedWeight history a), f w ∈ Set.Icc (0 : ℝ) 1 := by
    intro w hw
    cases i with
    | none => simp [f, levelPotentialIntegrand, postLevelPotentialIntegrand]
    | some j =>
      have h10 := potentialLevel_nonneg h_lem_5_1 hT history (some j) hw.1
      have h11 := (potentialLevel_bounds_all hT history (some j) w).2
      have h21 := (potentialLevel_bounds_all hT (history ++ [(a, ξ)]) (some j) w).2
      exact ⟨le_trans h10 (le_max_left _ _), max_le h11 h21⟩
  have hsplit : Set.Ioi (0 : ℝ) =
      Set.Ioc 0 (maxOfferedWeight history a) ∪ Set.Ioi (maxOfferedWeight history a) :=
    (Set.Ioc_union_Ioi_eq_Ioi hV.le).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) (maxOfferedWeight history a))
      (Set.Ioi (maxOfferedWeight history a)) :=
    Set.disjoint_left.mpr fun w hw1 hw2 => not_lt_of_ge hw1.2 hw2
  have hi1 : IntegrableOn f (Set.Ioc 0 (maxOfferedWeight history a)) volume := by
    refine IntegrableOn.of_bound (by simp [Real.volume_Ioc]) hf_meas.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_Icc w hw).1]
    exact (hf_Icc w hw).2
  have hi2 : IntegrableOn f (Set.Ioi (maxOfferedWeight history a)) volume :=
    (integrableOn_zero).congr_fun (fun w hw => (hf_zero w hw).symm) measurableSet_Ioi
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hi1 hi2]
  have hz : ∫ w in Set.Ioi (maxOfferedWeight history a), f w = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero hf_zero
  rw [hz, add_zero]

lemma part1_exactGrad_bounds (h_lem_5_1 : S_lem_5_1) {n : ℕ}
    {T : CostTable} (hT : T.Valid) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (ξ : SelectionAction n)
    (hV : 0 < maxOfferedWeight history a) :
    (∀ i : Option (Fin n), |exactGrad T γ history a ξ i| ≤ 1) ∧
      exactGrad T γ history a ξ none = 0 := by
  have hnone : exactGrad T γ history a ξ none = 0 := by
    simp [exactGrad, dominatedPotential, levelPotentialIntegrand, postLevelPotentialIntegrand,
      vertexWeight]
  refine ⟨fun i => ?_, hnone⟩
  unfold exactGrad
  rw [dominatedPotential_eq_setIntegral_Ioc h_lem_5_1 hT history a ξ hV i]
  set f : ℝ → ℝ := fun w =>
    max (levelPotentialIntegrand T history i w)
      (postLevelPotentialIntegrand T history a ξ i w)
  have hf_meas : Measurable f :=
    (measurable_levelPotentialIntegrand T history a ξ hV i).max
      (measurable_postLevelPotentialIntegrand T history a ξ hV i)
  have hf_Icc : ∀ w ∈ Set.Ioc (0 : ℝ) (maxOfferedWeight history a), f w ∈ Set.Icc (0 : ℝ) 1 := by
    intro w hw
    cases i with
    | none => simp [f, levelPotentialIntegrand, postLevelPotentialIntegrand]
    | some j =>
      have h10 := potentialLevel_nonneg h_lem_5_1 hT history (some j) hw.1
      have h11 := (potentialLevel_bounds_all hT history (some j) w).2
      have h21 := (potentialLevel_bounds_all hT (history ++ [(a, ξ)]) (some j) w).2
      exact ⟨le_trans h10 (le_max_left _ _), max_le h11 h21⟩
  have hf_int : IntegrableOn f (Set.Ioc 0 (maxOfferedWeight history a)) volume := by
    refine IntegrableOn.of_bound (by simp [Real.volume_Ioc]) hf_meas.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_Icc w hw).1]
    exact (hf_Icc w hw).2
  have hD0 : 0 ≤ ∫ w in Set.Ioc (0 : ℝ) (maxOfferedWeight history a), f w :=
    setIntegral_nonneg measurableSet_Ioc fun w hw => (hf_Icc w hw).1
  have hDV : ∫ w in Set.Ioc (0 : ℝ) (maxOfferedWeight history a), f w ≤
      maxOfferedWeight history a := by
    calc ∫ w in Set.Ioc (0 : ℝ) (maxOfferedWeight history a), f w
        ≤ ∫ _ in Set.Ioc (0 : ℝ) (maxOfferedWeight history a), (1 : ℝ) :=
          setIntegral_mono_on hf_int
            (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc
            fun w hw => (hf_Icc w hw).2
      _ = maxOfferedWeight history a := by simp [hV.le]
  have hwi := vertexWeight_bounds history a i
  have hgw0 : 0 ≤ γ * vertexWeight a i := mul_nonneg hγ0 hwi.1
  have hgwV : γ * vertexWeight a i ≤ maxOfferedWeight history a := by nlinarith
  rw [abs_div, abs_of_pos hV, div_le_one hV, abs_le]
  exact ⟨by linarith, by linarith⟩

/-! ### 7. Characterization of `levelMeasure` and unbiasedness `𝔼_w[Y_i] = g_i` -/

lemma levelMeasure_eq_smul_restrict {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n)
    (hV : 0 < maxOfferedWeight history a) :
    levelMeasure history a =
      ENNReal.ofReal (1 / maxOfferedWeight history a) •
        volume.restrict (Set.Ioc (0 : ℝ) (maxOfferedWeight history a)) := by
  classical
  set S := offeredWeightsFinset history a
  set V := maxOfferedWeight history a
  set m := S.card - 1
  have hmem0 : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
  have hmemV : V ∈ S := Finset.max'_mem S (Finset.insert_nonempty _ _)
  have hcard : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨0, hmem0, V, hmemV, hV.ne⟩
  have hm : m + 1 = S.card := Nat.sub_add_cancel (by omega)
  let u : Fin (m + 1) → ℝ := fun idx => offerCuts history a (idx.cast hm)
  obtain ⟨hu_strict, hu0, hu_last, _⟩ := offerCuts_spec history a hV
  have hu0' : u 0 = 0 := hu0
  have hu_last' : u (Fin.last m) = V := hu_last
  let φ : Fin m × ℝ → ℝ := fun p => u p.1.castSucc + p.2 * (u p.1.succ - u p.1.castSucc)
  have hφ_meas : Measurable φ :=
    (measurable_of_countable (fun k : Fin m => u k.castSucc) |>.comp measurable_fst).add
      (measurable_snd.mul
        (measurable_of_countable (fun k : Fin m => u k.succ - u k.castSucc) |>.comp measurable_fst))
  have hdef : levelMeasure history a =
      Measure.map φ ((levelIntervalPMF history a hV).toMeasure.prod uniformUnitMeasure) := by
    unfold levelMeasure
    rw [dif_pos hV]
  rw [hdef]
  haveI := isProbabilityMeasure_uniformUnitMeasure
  ext s hs
  rw [Measure.map_apply hφ_meas hs]
  rw [Measure.prod_apply (hφ_meas hs)]
  rw [lintegral_fintype]
  have hterm : ∀ k : Fin m,
      uniformUnitMeasure (Prod.mk k ⁻¹' (φ ⁻¹' s)) *
        (levelIntervalPMF history a hV).toMeasure {k} =
      ENNReal.ofReal (1 / V) * volume (s ∩ Set.Ioc (u k.castSucc) (u k.succ)) := by
    intro k
    have hΔ : 0 < u k.succ - u k.castSucc := sub_pos.mpr (hu_strict k.castSucc_lt_succ)
    set Δ := u k.succ - u k.castSucc
    have hpmf : (levelIntervalPMF history a hV).toMeasure {k} = ENNReal.ofReal (Δ / V) := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
      simp only [levelIntervalPMF, PMF.ofFintype_apply]
      rfl
    have haff : uniformUnitMeasure (Prod.mk k ⁻¹' (φ ⁻¹' s)) =
        ENNReal.ofReal (1 / Δ) * volume (s ∩ Set.Ioc (u k.castSucc) (u k.succ)) := by
      have hset_eq : Prod.mk k ⁻¹' (φ ⁻¹' s) = (φ ∘ Prod.mk k) ⁻¹' s := rfl
      rw [uniformUnitMeasure_eq_restrict_Ioc, hset_eq,
        Measure.restrict_apply ((hφ_meas.comp measurable_prodMk_left) hs)]
      set g : ℝ → ℝ := fun t => u k.castSucc + Δ * t
      have hpre_eq : (φ ∘ Prod.mk k) ⁻¹' s ∩ Set.Ioc (0 : ℝ) 1 =
          g ⁻¹' (s ∩ Set.Ioc (u k.castSucc) (u k.succ)) := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Function.comp_apply, φ, g]
        have hcomm : u k.castSucc + t * Δ = u k.castSucc + Δ * t := by ring
        rw [hcomm]
        constructor
        · rintro ⟨hs', ht0, ht1⟩
          exact ⟨hs', by nlinarith, by nlinarith⟩
        · rintro ⟨hs', h1, h2⟩
          exact ⟨hs', by nlinarith, by nlinarith⟩
      rw [hpre_eq]
      have hvol_scale : ∀ t : Set ℝ, MeasurableSet t →
          volume (g ⁻¹' t) = ENNReal.ofReal (Δ⁻¹) * volume t := by
        intro t ht
        have h1 : g ⁻¹' t = (fun x : ℝ => Δ * x) ⁻¹' ((fun y : ℝ => u k.castSucc + y) ⁻¹' t) := rfl
        rw [h1, Real.volume_preimage_mul_left hΔ.ne',
          measure_preimage_add volume]
        rw [abs_of_pos (inv_pos.mpr hΔ)]
      rw [hvol_scale _ (hs.inter measurableSet_Ioc), one_div]
    rw [haff, hpmf, mul_comm _ (ENNReal.ofReal (Δ / V)), ← mul_assoc,
      ← ENNReal.ofReal_mul (div_nonneg hΔ.le hV.le)]
    have hmul : (Δ / V) * (1 / Δ) = 1 / V := by field_simp [hΔ.ne', hV.ne']
    rw [hmul]
  have hsum_eq : (∑ k : Fin m, uniformUnitMeasure (Prod.mk k ⁻¹' (φ ⁻¹' s)) *
      (levelIntervalPMF history a hV).toMeasure {k}) =
      ENNReal.ofReal (1 / V) * ∑ k : Fin m, volume (s ∩ Set.Ioc (u k.castSucc) (u k.succ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hterm k
  rw [hsum_eq]
  have hdisj : Pairwise fun k₁ k₂ : Fin m =>
      Disjoint (s ∩ Set.Ioc (u k₁.castSucc) (u k₁.succ))
        (s ∩ Set.Ioc (u k₂.castSucc) (u k₂.succ)) := by
    intro k₁ k₂ hne
    refine Set.disjoint_left.mpr fun w hw1 hw2 => ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : k₁.succ ≤ k₂.castSucc := Fin.le_def.mpr (Nat.succ_le_of_lt hlt)
      linarith [hu_strict.monotone hle, hw1.2.2, hw2.2.1]
    · have hle : k₂.succ ≤ k₁.castSucc := Fin.le_def.mpr (Nat.succ_le_of_lt hgt)
      linarith [hu_strict.monotone hle, hw2.2.2, hw1.2.1]
  have hunion : (⋃ k : Fin m, (s ∩ Set.Ioc (u k.castSucc) (u k.succ))) =
      s ∩ Set.Ioc (0 : ℝ) V := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨k, hws, h1, h2⟩
      have hlo : (0 : ℝ) ≤ u k.castSucc := by
        calc (0 : ℝ) = u 0 := hu0'.symm
          _ ≤ u k.castSucc := hu_strict.monotone (Fin.zero_le _)
      have hhi : u k.succ ≤ V := by
        calc u k.succ ≤ u (Fin.last m) := hu_strict.monotone (Fin.le_last _)
          _ = V := hu_last'
      exact ⟨hws, lt_of_le_of_lt hlo h1, le_trans h2 hhi⟩
    · rintro ⟨hws, hw0, hwV⟩
      let P : ℕ → Prop := fun j => ∃ hj : j < m + 1, w ≤ u ⟨j, hj⟩
      have hP_ex : ∃ j, P j := ⟨m, by omega, by
        change w ≤ u (Fin.last m)
        rw [hu_last']
        exact hwV⟩
      let j0 := Nat.find hP_ex
      have hj0 := Nat.find_spec hP_ex
      have hj0_lt : j0 < m + 1 := hj0.1
      have hj0_pos : 0 < j0 := by
        by_contra h0
        have hz : j0 = 0 := by omega
        have hle0 : w ≤ u 0 := by
          have := hj0.2
          have hfin : (⟨j0, hj0_lt⟩ : Fin (m + 1)) = 0 := by ext; exact hz
          rwa [hfin] at this
        linarith [hu0']
      refine ⟨⟨j0 - 1, by omega⟩, hws, ?_, ?_⟩
      · have hnot : ¬ P (j0 - 1) := Nat.find_min hP_ex (by omega)
        by_contra hle
        exact hnot ⟨by omega, le_of_not_gt hle⟩
      · convert hj0.2 using 2; ext; dsimp [Fin.succ]; omega
  have hunion' : (⋃ k ∈ (Finset.univ : Finset (Fin m)),
      (s ∩ Set.Ioc (u k.castSucc) (u k.succ))) = s ∩ Set.Ioc (0 : ℝ) V := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using hunion
  rw [← measure_biUnion_finset (hdisj.set_pairwise _) (fun k _ => hs.inter measurableSet_Ioc),
    hunion']
  simp [Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul]

lemma integral_gradLevelIntegrand_eq_exactGrad (h_lem_5_1 : S_lem_5_1) {n : ℕ}
    {T : CostTable} (hT : T.Valid) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (ξ : SelectionAction n)
    (hV : 0 < maxOfferedWeight history a) (i : Option (Fin n)) :
    ∫ w, gradLevelIntegrand T γ history a ξ i w ∂(levelMeasure history a) =
      exactGrad T γ history a ξ i := by
  rw [levelMeasure_eq_smul_restrict history a hV, integral_smul_measure,
    ENNReal.toReal_ofReal (div_nonneg zero_le_one hV.le), smul_eq_mul]
  set f : ℝ → ℝ := fun w =>
    max (levelPotentialIntegrand T history i w)
      (postLevelPotentialIntegrand T history a ξ i w)
  set c : ℝ := γ * vertexWeight a i / maxOfferedWeight history a
  have hf_meas : Measurable f :=
    (measurable_levelPotentialIntegrand T history a ξ hV i).max
      (measurable_postLevelPotentialIntegrand T history a ξ hV i)
  have hf_int : IntegrableOn f (Set.Ioc 0 (maxOfferedWeight history a)) volume := by
    refine IntegrableOn.of_bound (by simp [Real.volume_Ioc]) hf_meas.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    cases i with
    | none => simp [f, levelPotentialIntegrand, postLevelPotentialIntegrand]
    | some j =>
      have h10 := potentialLevel_nonneg h_lem_5_1 hT history (some j) hw.1
      have h11 := (potentialLevel_bounds_all hT history (some j) w).2
      have h21 := (potentialLevel_bounds_all hT (history ++ [(a, ξ)]) (some j) w).2
      dsimp only [f, levelPotentialIntegrand, postLevelPotentialIntegrand]
      rw [Real.norm_eq_abs, abs_of_nonneg (le_trans h10 (le_max_left _ _))]
      exact max_le h11 h21
  have hc_int : IntegrableOn (fun _ : ℝ => c) (Set.Ioc 0 (maxOfferedWeight history a)) volume :=
    integrableOn_const (by simp [Real.volume_Ioc])
  change (1 / maxOfferedWeight history a) *
      (∫ w in Set.Ioc 0 (maxOfferedWeight history a), (f w - c)) = _
  rw [integral_sub hf_int hc_int]
  rw [← dominatedPotential_eq_setIntegral_Ioc h_lem_5_1 hT history a ξ hV i]
  simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hV.le, c, exactGrad]
  field_simp [hV.ne']

end UL.Proof_clm_e_grad_est
