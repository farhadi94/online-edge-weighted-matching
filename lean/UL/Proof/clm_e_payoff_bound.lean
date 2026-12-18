import UL.Stmt.clm_v1
import UL.Stmt.clm_e_payoff_bound
import UL.Stmt.clm_e_q_bounds
import UL.Stmt.clm_e_grad_est
import UL.Stmt.clm_e_log_ineq
import UL.Stmt.cit_ahk12
set_option autoImplicit false

namespace UL

open MeasureTheory

section ClmEPayoffBoundRace1

/-! ## 1. Basic probability instances and parameter lemmas -/

private lemma isProb_uniformUnit : IsProbabilityMeasure uniformUnitMeasure := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_ <;>
    simp [Real.volume_Icc]

private lemma isProb_keyMeasure (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasure V) := by
  haveI := isProb_uniformUnit
  dsimp [keyMeasure]
  infer_instance

private lemma isProb_replayStep {n : ℕ} (history : List (Arrival n × SelectionAction n)) :
    letI := replayStepMeasurableSpace history
    IsProbabilityMeasure (replayStepMeasure history) := by
  letI := (alg1Run n history).instMeasurableSpace
  haveI := (alg1Run n history).isProbabilityMeasure
  haveI := isProb_uniformUnit
  haveI := isProb_keyMeasure (Option (Fin n))
  dsimp [replayStepMeasure, replayStepMeasurableSpace]
  infer_instance

private lemma isProb_replaySeq {n : ℕ} (history : List (Arrival n × SelectionAction n)) :
    letI := replayStepMeasurableSpace history
    IsProbabilityMeasure (replaySeqMeasure history) := by
  letI := replayStepMeasurableSpace history
  haveI := isProb_replayStep history
  dsimp [replaySeqMeasure]
  infer_instance

private lemma isProb_levelMeasure {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) :
    IsProbabilityMeasure (levelMeasure history a) := by
  haveI := isProb_uniformUnit
  dsimp [levelMeasure]
  split_ifs with hV
  · refine Measure.isProbabilityMeasure_map ?_
    refine (measurable_from_prod_countable_right fun k => ?_).aemeasurable
    exact Continuous.measurable (by continuity)
  · infer_instance

private lemma isProb_gradEst {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ) :
    letI := gradEstMeasurableSpace history B
    IsProbabilityMeasure (gradEstMeasure history a B) := by
  letI := replayStepMeasurableSpace history
  haveI := isProb_levelMeasure history a
  haveI := isProb_replaySeq history
  dsimp [gradEstMeasure, gradEstMeasurableSpace]
  infer_instance

private lemma isProb_mwSample {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ) (hB : 0 < B) :
    letI := mwSampleMeasurableSpace history B
    IsProbabilityMeasure (mwSampleMeasure history a B hB) := by
  letI := gradEstMeasurableSpace history B
  haveI := isProb_gradEst history a B
  dsimp [mwSampleMeasure, mwSampleMeasurableSpace]
  infer_instance

private lemma gradEstH_pos (n : ℕ) : 0 < gradEstH n := by
  simp [gradEstH]

private lemma gradEstC_pos (n B : ℕ) : 0 < gradEstC n B := by
  dsimp [gradEstC]
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) (gradEstH_pos n)) (Nat.succ_pos _)

private lemma mwSteps_pos (n B : ℕ) (hB : 0 < B) : 0 < mwSteps n B := by
  dsimp [mwSteps]
  exact Nat.mul_pos (Nat.mul_pos (gradEstH_pos n) (gradEstC_pos n B)) (pow_pos hB 2)

private lemma mwEta_pos (n B : ℕ) (hB : 0 < B) : 0 < mwEta n B := by
  have hC : (0 : ℚ) < (gradEstC n B : ℚ) := by exact_mod_cast gradEstC_pos n B
  have hBq : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB
  dsimp [mwEta, mwEtaQ]
  exact_mod_cast (div_pos (by norm_num : (0 : ℚ) < 1) (mul_pos hC hBq))

private lemma mwArrivalB_pos {n : ℕ} (history : List (Arrival n × SelectionAction n))
    {ε : ℝ} (hε : 0 < ε) : 0 < mwArrivalB history ε := by
  dsimp [mwArrivalB, mwParamB]
  refine Nat.ceil_pos.mpr ?_
  have hj : (0 : ℝ) < ((history.length + 1 : ℕ) : ℝ) := by positivity
  positivity

private lemma maxOfferedWeight_nonneg {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) :
    0 ≤ maxOfferedWeight history a :=
  Finset.le_max' _ _ (Finset.mem_insert_self 0 _)

private lemma log_succ_le_gradEstH (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ (gradEstH n : ℝ) := by
  have hle : 4 * (n + 1) ≤ 2 ^ Nat.clog 2 (4 * (n + 1)) := Nat.le_pow_clog (by norm_num) _
  have hle' : (n : ℝ) + 1 ≤ (2 : ℝ) ^ Nat.clog 2 (4 * (n + 1)) := by
    have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (4 * (n + 1)) := by omega
    exact_mod_cast h1
  have hlog : Real.log ((n : ℝ) + 1) ≤ (Nat.clog 2 (4 * (n + 1)) : ℝ) * Real.log 2 := by
    calc Real.log ((n : ℝ) + 1)
        ≤ Real.log ((2 : ℝ) ^ Nat.clog 2 (4 * (n + 1))) :=
          Real.log_le_log (by positivity) hle'
      _ = (Nat.clog 2 (4 * (n + 1)) : ℝ) * Real.log 2 := Real.log_pow 2 _
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hnn : (0 : ℝ) ≤ (Nat.clog 2 (4 * (n + 1)) : ℝ) := Nat.cast_nonneg _
  have hH : (gradEstH n : ℝ) = 1 + (Nat.clog 2 (4 * (n + 1)) : ℝ) := by
    simp [gradEstH]
  nlinarith

private lemma mw_regret_rate (n B : ℕ) (hB : 1 ≤ B) :
    (gradEstH n : ℝ) / (mwEta n B * (mwSteps n B : ℝ)) +
      2 * mwEta n B * (gradEstC n B : ℝ) = 3 / (B : ℝ) := by
  have hH : (gradEstH n : ℝ) ≠ 0 := by exact_mod_cast (gradEstH_pos n).ne'
  have hC : (gradEstC n B : ℝ) ≠ 0 := by exact_mod_cast (gradEstC_pos n B).ne'
  have hBr : (B : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hB)
  simp only [mwEta, mwEtaQ, mwSteps, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_natCast,
    Nat.cast_mul, Nat.cast_pow]
  field_simp [hH, hC, hBr]
  ring

private def optEquivFin (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) where
  toFun
    | none => 0
    | some i => i.succ
  invFun k := Fin.cases none some k
  left_inv x := by cases x <;> simp
  right_inv k := by refine Fin.cases ?_ ?_ k <;> simp

/-! ## 2. Cost-table helpers and case `V = 0` -/

private lemma maxExposure_eq_exposureCap : maxExposure = exposureCap := by
  norm_num [maxExposure, maxExposureQ, exposureKnotsQ, exposureCap]

private lemma costTable_eval_zero_zero {T : CostTable} (hT : T.Valid) (τ : Fin 4) (e : Fin 2) :
    T.eval τ e 0 0 = 0 := by
  have hknot : exposureKnot 0 = 0 := by simp [exposureKnot, exposureKnotsQ]
  have hmesh : T.evalAtKnot τ e 0 0 = 0 := by
    dsimp [CostTable.evalAtKnot, meshInterp]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk0 : k = 0
    · subst hk0
      simp [hT.1 τ e]
    · have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      have hmax : max (0 : ℝ) (1 - |(meshN : ℝ) * 0 - (k : ℝ)|) = 0 := by
        rw [mul_zero, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
        exact max_eq_left (by linarith)
      rw [hmax, mul_zero]
  simp [CostTable.eval, exposureInterp, hknot, hmesh]

private lemma alg1Run_value_zero_of_all_zero {n : ℕ}
    (history : List (Arrival n × SelectionAction n))
    (hz : ∀ p ∈ history, ∀ i : Fin n, p.1.weight i = 0) :
    ∀ ω : (alg1Run n history).Ω, ∀ v : Option (Fin n), (alg1Run n history).value ω v = 0 := by
  induction history using List.reverseRecOn with
  | nil => intro ω v; rfl
  | append_singleton xs p ih =>
    have hxs : ∀ q ∈ xs, ∀ i : Fin n, q.1.weight i = 0 :=
      fun q hq => hz q (List.mem_append_left _ hq)
    have hp : ∀ i : Fin n, p.1.weight i = 0 :=
      hz p (List.mem_append_right _ (List.mem_singleton_self _))
    have hrun : alg1Run n (xs ++ [p]) = alg1Step (alg1Run n xs) p.1 p.2 := by
      simp [alg1Run, List.foldl_append]
    rw [hrun]
    intro ω v
    dsimp [alg1Step]
    have hprev := ih hxs ω.1 v
    have hw : vertexWeight p.1 v = 0 := by cases v with | none => rfl | some i => exact hp i
    rw [hprev, hw, max_self, ite_self]

private lemma potentialLevel_zero_of_all_zero {n : ℕ} (hT : paperCostTable.Valid)
    (history : List (Arrival n × SelectionAction n))
    (hz : ∀ p ∈ history, ∀ i : Fin n, p.1.weight i = 0)
    (i : Option (Fin n)) {w : ℝ} (hw : 0 < w) :
    potentialLevel paperCostTable history i w = 0 := by
  have hrel : relevantSelectionProbs history i w = [] := by
    dsimp [relevantSelectionProbs]
    rw [List.filterMap_eq_nil_iff]
    intro p hp
    have hvw : vertexWeight p.1 i = 0 := by
      cases i with | none => rfl | some j => exact hz p hp j
    simp [IsRelevantArrival, hvw, not_le_of_gt hw]
  have hexp : exposure history i w = 0 := by
    norm_num [exposure, exposureOfProbs, hrel, exposureCap]
  have hind : indepCoverage history i w = 0 := by
    simp [indepCoverage, indepCoverageOfProbs, hrel]
  have hcond : ∀ ω : (alg1Run n history).Ω, (alg1Run n history).condCoverage i w ω = 0 := by
    intro ω
    have hempty : {ω' : (alg1Run n history).Ω | w ≤ (alg1Run n history).value ω' i} = ∅ := by
      ext ω'; simp [alg1Run_value_zero_of_all_zero history hz ω' i, not_le_of_gt hw]
    simp [SelectionState.condCoverage, UL.condCoverage, condProb, hempty]
  have hcost : ∀ B, rivalExpectedCost paperCostTable (alg1Run n history) 0 i w B = 0 := by
    intro B; simp [rivalExpectedCost, hcond, costTable_eval_zero_zero hT]
  simp [potentialLevel, stateLevelPotential, hexp, hind, hcost]

private lemma all_zero_of_maxOfferedWeight_eq_zero {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n)
    (hV : maxOfferedWeight history a = 0) :
    (∀ p ∈ history, ∀ i : Fin n, p.1.weight i = 0) ∧ (∀ i : Fin n, a.weight i = 0) := by
  classical
  have hmem_le : ∀ arr ∈ history.map Prod.fst ++ [a], ∀ i : Fin n, arr.weight i = 0 := by
    intro arr harr i
    have hmem : arr.weight i ∈ offeredWeightsFinset history a := by
      dsimp [offeredWeightsFinset]
      refine Finset.mem_insert_of_mem ?_
      refine Finset.mem_biUnion.mpr ⟨arr, List.mem_toFinset.mpr harr, ?_⟩
      exact Finset.mem_image.mpr ⟨some i, Finset.mem_univ _, rfl⟩
    have hle : arr.weight i ≤ maxOfferedWeight history a := Finset.le_max' _ _ hmem
    linarith [arr.weight_nonneg i]
  exact ⟨fun p hp => hmem_le p.1 (List.mem_append_left _ (List.mem_map_of_mem hp)),
    hmem_le a (List.mem_append_right _ (List.mem_singleton_self _))⟩

private lemma payoff_bound_of_V_eq_zero {n : ℕ} (hT : paperCostTable.Valid)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n)
    (hV : maxOfferedWeight history a = 0) (ε : ℝ) (hε : 0 < ε)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (p : Option (Fin n) → ℝ) (s : Fin n → ℝ) :
    let B : ℕ := mwArrivalB history ε
    letI := mwSampleMeasurableSpace history B
    let μ := mwArrivalSampleMeasure history a ε hε
    let xi := mwArrivalChosenAction paperCostTable appEGamma history a ε actionOf
    (∫ sample, rowGamePayoffWith paperCostTable appEGamma history a (xi sample)
      (fun i => p (some i)) s ∂μ) ≥
      (∫ sample, appEQGamePayoff paperCostTable history a (xi sample) p ∂μ) ∧
    (∫ sample, appEQGamePayoff paperCostTable history a (xi sample) p ∂μ) ≥
      -6 * maxOfferedWeight history a / (B : ℝ) := by
  obtain ⟨hh, ha⟩ := all_zero_of_maxOfferedWeight_eq_zero history a hV
  have hxi : ∀ sample,
      mwArrivalChosenAction paperCostTable appEGamma history a ε actionOf sample =
        allDummyAction := fun _ => by simp [mwArrivalChosenAction, mwChosenAction, hV]
  have hh' : ∀ q ∈ history ++ [(a, (allDummyAction : SelectionAction n))],
      ∀ i : Fin n, q.1.weight i = 0 := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hh q hq
    · rcases List.mem_singleton.mp hq with rfl; exact ha
  have hpot : ∀ i, potential paperCostTable history i = 0 := fun i =>
    setIntegral_eq_zero_of_forall_eq_zero fun w hw =>
      potentialLevel_zero_of_all_zero hT history hh i hw
  have hpot' : ∀ i, potential paperCostTable (history ++ [(a, allDummyAction)]) i = 0 := fun i =>
    setIntegral_eq_zero_of_forall_eq_zero fun w hw =>
      potentialLevel_zero_of_all_zero hT _ hh' i hw
  have hdom : ∀ i, dominatedPotential paperCostTable history a allDummyAction i = 0 := by
    intro i
    refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
    cases i with
    | none => simp [levelPotentialIntegrand, postLevelPotentialIntegrand]
    | some j =>
      simp [levelPotentialIntegrand, postLevelPotentialIntegrand,
        potentialLevel_zero_of_all_zero hT history hh (some j) hw,
        potentialLevel_zero_of_all_zero hT _ hh' (some j) hw]
  have hgain : rowGameGain history a allDummyAction = 0 := by
    dsimp [rowGameGain]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun q => ?_)
    have hv0 := alg1Run_value_zero_of_all_zero history hh q.1
    have hv1 : ∀ i : Fin n, (alg1Step (alg1Run n history) a allDummyAction).value q (some i) = 0 := by
      intro i; dsimp [alg1Step]; simp [hv0, vertexWeight, ha i]
    simp [hv0, hv1]
  have hP0 : rowGamePayoffWith paperCostTable appEGamma history a allDummyAction
      (fun i => p (some i)) s = 0 := by
    simp [rowGamePayoffWith, rowGameNewPotential, hgain, hpot, hpot', ha]
  have hQ0 : appEQGamePayoff paperCostTable history a allDummyAction p = 0 := by
    have hgain' : expectedGain history a allDummyAction = 0 := hgain
    have hqp : ∀ v, qGamePotential paperCostTable history v = 0 := fun v => by
      cases v <;> simp [qGamePotential, hpot]
    have hvw : ∀ v, vertexWeight a v = 0 := fun v => by
      cases v <;> simp [vertexWeight, ha]
    simp [appEQGamePayoff, qGamePayoff, hgain', hqp, hdom, hvw]
  simp [hxi, hP0, hQ0, hV]

/-! ## 3. Measurability and uniform boundedness of `gradEstimator` -/

private noncomputable def historyWeightsFinset {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) : Finset ℝ :=
  open Classical in
  insert 0
    ((history.map Prod.fst).toFinset.biUnion fun arr =>
      (Finset.univ : Finset (Option (Fin n))).image (vertexWeight arr))

private lemma zero_mem_historyWeightsFinset {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) :
    (0 : ℝ) ∈ historyWeightsFinset history :=
  Finset.mem_insert_self 0 _

private lemma vertexWeight_mem_historyWeightsFinset {n : ℕ}
    {history : List (Arrival n × SelectionAction n)} {p : Arrival n × SelectionAction n}
    (hp : p ∈ history) (i : Option (Fin n)) :
    vertexWeight p.1 i ∈ historyWeightsFinset history := by
  classical
  refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨p.1, ?_, ?_⟩)
  · exact List.mem_toFinset.mpr (List.mem_map_of_mem hp)
  · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

private lemma historyWeightsFinset_subset_offeredWeights {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) :
    historyWeightsFinset history ⊆ offeredWeightsFinset history a := by
  classical
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Finset.mem_insert_self 0 _
  · rcases Finset.mem_biUnion.mp hx with ⟨arr, harr, hx⟩
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨arr, ?_, hx⟩)
    rw [List.mem_toFinset] at harr ⊢
    exact List.mem_append_left _ harr

private lemma vertexWeight_mem_offeredWeights {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (i : Option (Fin n)) :
    vertexWeight a i ∈ offeredWeightsFinset history a := by
  classical
  refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, ?_, ?_⟩)
  · exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_singleton_self _))
  · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

private lemma vertexWeight_le_maxOfferedWeight {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (i : Option (Fin n)) :
    vertexWeight a i ≤ maxOfferedWeight history a :=
  Finset.le_max' _ _ (vertexWeight_mem_offeredWeights history a i)

private lemma vertexWeight_nonneg {n : ℕ} (a : Arrival n) (i : Option (Fin n)) :
    0 ≤ vertexWeight a i := by
  cases i with
  | none => exact le_rfl
  | some j => exact a.weight_nonneg j

private lemma exposure_mem_Icc {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (i : Option (Fin n)) (w : ℝ) :
    exposure history i w ∈ Set.Icc (0 : ℝ) maxExposure := by
  rw [maxExposure_eq_exposureCap]
  refine ⟨le_min (by norm_num [exposureCap]) ?_, min_le_left _ _⟩
  refine List.sum_nonneg fun x hx => ?_
  dsimp [relevantSelectionProbs] at hx
  rcases List.mem_filterMap.mp hx with ⟨p, _, hp⟩
  split_ifs at hp with h
  simp only [Option.some.injEq] at hp; subst hp; exact h.2.le

private lemma indepCoverage_mem_Icc {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (i : Option (Fin n)) (w : ℝ) :
    indepCoverage history i w ∈ Set.Icc (0 : ℝ) 1 := by
  have hprod : ∀ ts : List ℝ, (∀ t ∈ ts, 0 ≤ t ∧ t ≤ 1) →
      0 ≤ (ts.map (fun t => 1 - t)).prod ∧ (ts.map (fun t => 1 - t)).prod ≤ 1 := by
    intro ts hts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have ht := hts t (List.mem_cons_self ..)
      have hrest := ih (fun u hu => hts u (List.mem_cons_of_mem _ hu))
      simp only [List.map_cons, List.prod_cons]
      exact ⟨mul_nonneg (by linarith [ht.2]) hrest.1, by nlinarith [ht.1, ht.2, hrest.1, hrest.2]⟩
  have hts : ∀ t ∈ relevantSelectionProbs history i w, 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    dsimp [relevantSelectionProbs] at ht
    rcases List.mem_filterMap.mp ht with ⟨p, _, hp⟩
    split_ifs at hp with h
    simp only [Option.some.injEq] at hp; subst hp
    refine ⟨h.2.le, ?_⟩
    have hle : p.2.d i ≤ ∑ v : Option (Fin n), p.2.d v :=
      Finset.single_le_sum (fun v _ => p.2.d_mem_simplex.1 v) (Finset.mem_univ i)
    linarith [p.2.d_mem_simplex.2]
  have hp := hprod _ hts
  dsimp [indepCoverage, indepCoverageOfProbs]
  exact ⟨by linarith [hp.2], by linarith [hp.1]⟩

private lemma condCoverage_mem_Icc {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Ω → α) (R : Ω → ℝ) (w : ℝ) (ω : Ω) :
    condCoverage μ H R w ω ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [condCoverage, condProb]
  constructor
  · exact ENNReal.toReal_nonneg
  · by_cases hs : μ {ω' | H ω' = H ω} = 0
    · simp [ProbabilityTheory.cond, hs]
    · haveI : IsProbabilityMeasure (ProbabilityTheory.cond μ {ω' | H ω' = H ω}) :=
        ProbabilityTheory.cond_isProbabilityMeasure_of_finite hs (measure_ne_top _ _)
      have hle : ProbabilityTheory.cond μ {ω' | H ω' = H ω} {ω' | w ≤ R ω'} ≤ 1 := by
        simpa using (measure_mono (Set.subset_univ {ω' | w ≤ R ω'}) (μ := ProbabilityTheory.cond μ {ω' | H ω' = H ω}))
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

private lemma measurable_to_discrete {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace β] [Countable β] {f : α → β}
    (hf : ∀ b : β, MeasurableSet (f ⁻¹' {b})) : Measurable f := by
  intro s _
  rw [show f ⁻¹' s = ⋃ b ∈ s, f ⁻¹' {b} by ext x; simp]
  exact MeasurableSet.biUnion (Set.to_countable s) fun b _ => hf b

private lemma strictMono_bij_fin_unique {α : Type*} [LinearOrder α] [Fintype α]
    {m : ℕ} (hm : m = Fintype.card α) (f g : Fin m → α)
    (hf : StrictMono f) (hg : StrictMono g) : f = g := by
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg.injective, by simp [hm]⟩
  let eg : Fin m ≃ α := Equiv.ofBijective g hg_bij
  have hmono : StrictMono (eg.symm ∘ f) := by
    intro a b hab
    by_contra hnot
    have hle : eg.symm (f b) ≤ eg.symm (f a) := le_of_not_gt hnot
    have hgb : f b ≤ f a := by
      have h1 : eg (eg.symm (f b)) ≤ eg (eg.symm (f a)) := hg.monotone hle
      rwa [eg.apply_symm_apply, eg.apply_symm_apply] at h1
    exact absurd hgb (not_le_of_gt (hf hab))
  have hge : ∀ k : ℕ, ∀ hk : k < m, k ≤ (eg.symm (f ⟨k, hk⟩)).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.lt_of_succ_lt hk)
      have h2 : (eg.symm (f ⟨k, Nat.lt_of_succ_lt hk⟩)).val < (eg.symm (f ⟨k + 1, hk⟩)).val :=
        hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      omega
  have hle : ∀ d : ℕ, ∀ x : Fin m, m - 1 - x.val = d → (eg.symm (f x)).val ≤ x.val := by
    intro d
    induction d with
    | zero => intro x hx; have := (eg.symm (f x)).isLt; omega
    | succ d ih =>
      intro x hx
      have hxm : x.val + 1 < m := by omega
      have h1 : (eg.symm (f ⟨x.val + 1, hxm⟩)).val ≤ x.val + 1 := ih ⟨x.val + 1, hxm⟩ (by dsimp; omega)
      have h2 : (eg.symm (f x)).val < (eg.symm (f ⟨x.val + 1, hxm⟩)).val :=
        hmono (show x < ⟨x.val + 1, hxm⟩ from Fin.lt_def.mpr (Nat.lt_succ_self x.val))
      omega
  ext x
  have heq : eg.symm (f x) = x := Fin.ext (le_antisymm (hle (m - 1 - x.val) x rfl) (hge x.val x.isLt))
  have := congrArg eg heq
  simpa [eg] using this

private lemma measurable_keyClassOfKey : Measurable keyClassOfKey := by
  change Measurable (fun θ : ℝ =>
    if θ < 9 / 100 then (0 : KeyClass)
    else if θ < 24 / 100 then 1
    else if θ < 1 / 2 then 2
    else 3)
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const

private lemma countable_vertexRecord (n : ℕ) : Countable (VertexRecord n) := by
  haveI : Fintype (StepRecord n) := Fintype.ofEquiv _ (StepRecord.equivProd n).symm
  exact Countable.of_equiv _ (VertexRecord.equivProd n).symm

private lemma measurable_permanentOrderOfKeys (V : Type*) [Fintype V] [DecidableEq V] :
    Measurable (permanentOrderOfKeys (V := V)) := by
  refine measurable_to_discrete fun π => ?_
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hset : {θ : V → ℝ | permanentOrderOfKeys θ = π} =
      (⋂ j : V, ⋂ i : V,
        if π.rank j < π.rank i then
          {θ : V → ℝ | θ j < θ i ∨ (θ j = θ i ∧ e₀ j < e₀ i)}
        else Set.univ) ∩
      (⋂ i : V, {θ : V → ℝ | keyClassOfKey (θ i) = π.keyClass i}) := by
    ext θ
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    let f : V → Lex (ℝ × Fin (Fintype.card V)) := fun v => toLex (θ v, e₀ v)
    have h_inj : Function.Injective f := fun a b hab =>
      e₀.injective (Prod.ext_iff.mp (ofLex.injective hab)).2
    letI : LinearOrder V := LinearOrder.lift' f h_inj
    constructor
    · intro h
      have hrk : (permanentOrderOfKeys θ).rank = π.rank := congrArg PermanentOrder.rank h
      have hkc : (permanentOrderOfKeys θ).keyClass = π.keyClass :=
        congrArg PermanentOrder.keyClass h
      constructor
      · intro j i
        split_ifs with hlt
        · have hji : j < i := by
            have h1 : (permanentOrderOfKeys θ).rank j < (permanentOrderOfKeys θ).rank i := by
              rw [hrk]; exact hlt
            have h2 : (monoEquivOfFin V rfl).symm j < (monoEquivOfFin V rfl).symm i := h1
            have h3 := (monoEquivOfFin V rfl).lt_iff_lt.mpr h2
            simpa only [OrderIso.apply_symm_apply] using h3
          have hflt : f j < f i := hji
          exact Prod.Lex.lt_iff.mp hflt
        · trivial
      · intro i
        simpa [permanentOrderOfKeys, keyClassOfKeys] using congrFun hkc i
    · rintro ⟨hord, hkc⟩
      have hstrict : StrictMono π.rank.symm := by
        intro k₁ k₂ hk
        have hlt : π.rank (π.rank.symm k₁) < π.rank (π.rank.symm k₂) := by simpa using hk
        have hor := hord (π.rank.symm k₁) (π.rank.symm k₂)
        rw [if_pos hlt] at hor
        change f (π.rank.symm k₁) < f (π.rank.symm k₂)
        exact Prod.Lex.lt_iff.mpr hor
      have hsymm_eq : (monoEquivOfFin V rfl : Fin (Fintype.card V) → V) = π.rank.symm :=
        strictMono_bij_fin_unique rfl _ _ (monoEquivOfFin V rfl).strictMono hstrict
      have hrk_eq : (permanentOrderOfKeys θ).rank = π.rank := by
        refine Equiv.ext fun v => π.rank.symm.injective ?_
        rw [Equiv.symm_apply_apply]
        have := congrFun hsymm_eq ((monoEquivOfFin V rfl).symm v)
        simpa [permanentOrderOfKeys] using this.symm
      have hk_eq : (permanentOrderOfKeys θ).keyClass = π.keyClass := funext hkc
      cases hpo : permanentOrderOfKeys θ with
      | mk r' k' m' =>
        cases π with
        | mk r k m =>
          rw [hpo] at hrk_eq hk_eq
          dsimp only at hrk_eq hk_eq
          subst hrk_eq; subst hk_eq; rfl
  change MeasurableSet {θ : V → ℝ | permanentOrderOfKeys θ = π}
  rw [hset]
  refine (MeasurableSet.iInter fun j => MeasurableSet.iInter fun i => ?_).inter
    (MeasurableSet.iInter fun i => ?_)
  · split_ifs
    · have h1 : MeasurableSet {θ : V → ℝ | θ j < θ i} :=
        measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
      have h2 : MeasurableSet {θ : V → ℝ | θ j = θ i ∧ e₀ j < e₀ i} :=
        (measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)).inter
          (MeasurableSet.const _)
      exact h1.union h2
    · exact MeasurableSet.univ
  · exact (measurable_keyClassOfKey.comp (measurable_pi_apply i)) (measurableSet_singleton _)

private lemma alg1Step_props {n : ℕ} (st : SelectionState n) (arr : Arrival n)
    (act : SelectionAction n) (F G : Finset ℝ) (hFG : F ⊆ G) (harr : ∀ i, vertexWeight arr i ∈ G)
    (hkeys : letI := st.instMeasurableSpace; Measurable st.keys)
    (horder : letI := st.instMeasurableSpace; Measurable st.order)
    (hval : letI := st.instMeasurableSpace; ∀ i : Option (Fin n), Measurable (fun ω => st.value ω i))
    (hrec : letI := st.instMeasurableSpace; ∀ i : Option (Fin n), Measurable (fun ω => st.record ω i))
    (hmem : ∀ ω i, st.value ω i ∈ F) :
    let st' := alg1Step st arr act
    letI := st'.instMeasurableSpace
    Measurable st'.keys ∧
    Measurable st'.order ∧
    (∀ i : Option (Fin n), Measurable (fun ω => st'.value ω i)) ∧
    (∀ i : Option (Fin n), Measurable (fun ω => st'.record ω i)) ∧
    (∀ ω i, st'.value ω i ∈ G) := by
  letI := st.instMeasurableSpace
  haveI : Countable (VertexRecord n) := countable_vertexRecord n
  letI : MeasurableSpace (Option (Option (Fin n))) := ⊤
  haveI : DiscreteMeasurableSpace (Option (Option (Fin n))) := ⟨fun _ => trivial⟩
  have hcond_meas : ∀ i : Option (Fin n),
      Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
        st.condQuantile i q.1 (q.2.1 i)) := by
    intro i
    let mF : ℕ := Fintype.card F
    let eF : F ≃ Fin mF := Fintype.equivFin F
    have hidx_meas : Measurable (fun ω : st.Ω => eF ⟨st.value ω i, hmem ω i⟩) := by
      refine measurable_to_discrete fun k => ?_
      have hset : (fun ω : st.Ω => eF ⟨st.value ω i, hmem ω i⟩) ⁻¹' {k} =
          {ω : st.Ω | st.value ω i = (eF.symm k).1} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
        constructor
        · intro h; have := congrArg (fun x => (eF.symm x).1) h; simpa using this
        · intro h; apply eF.symm.injective; ext; simpa using h
      rw [hset]
      exact measurableSet_eq_fun (hval i) measurable_const
    have hpair : Measurable (fun ω : st.Ω =>
        (st.record ω i, eF ⟨st.value ω i, hmem ω i⟩)) :=
      (hrec i).prodMk hidx_meas
    have hlt_meas : Measurable (fun ω : st.Ω =>
        condProb st.μ (fun ω' => st.record ω' i) (st.record ω i)
          {ω' | st.value ω' i < st.value ω i}) := by
      let φ : VertexRecord n × Fin mF → ℝ := fun r =>
        condProb st.μ (fun ω' => st.record ω' i) r.1 {ω' | st.value ω' i < (eF.symm r.2).1}
      have heq_f : (fun ω : st.Ω =>
          condProb st.μ (fun ω' => st.record ω' i) (st.record ω i)
            {ω' | st.value ω' i < st.value ω i}) =
          fun ω => φ (st.record ω i, eF ⟨st.value ω i, hmem ω i⟩) := by
        ext ω; simp [φ]
      rw [heq_f]
      exact (measurable_of_countable φ).comp hpair
    have heq_meas : Measurable (fun ω : st.Ω =>
        condProb st.μ (fun ω' => st.record ω' i) (st.record ω i)
          {ω' | st.value ω' i = st.value ω i}) := by
      let φ : VertexRecord n × Fin mF → ℝ := fun r =>
        condProb st.μ (fun ω' => st.record ω' i) r.1 {ω' | st.value ω' i = (eF.symm r.2).1}
      have heq_f : (fun ω : st.Ω =>
          condProb st.μ (fun ω' => st.record ω' i) (st.record ω i)
            {ω' | st.value ω' i = st.value ω i}) =
          fun ω => φ (st.record ω i, eF ⟨st.value ω i, hmem ω i⟩) := by
        ext ω; simp [φ]
      rw [heq_f]
      exact (measurable_of_countable φ).comp hpair
    exact (hlt_meas.comp measurable_fst).add
      (((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).mul
        (heq_meas.comp measurable_fst))
  have hbit_meas : ∀ i : Option (Fin n),
      Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
        alg1EntryBit st act q.1 q.2.1 q.2.2 i) := by
    intro i
    dsimp [alg1EntryBit]
    by_cases hd : 0 < act.d i
    · simp only [hd, ↓reduceIte]
      have hderiv_meas : Measurable
          (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
            deriv (act.Z i (st.order q.1)) (st.condQuantile i q.1 (q.2.1 i)) /
              (alg1PredMass act.d (st.order q.1) i + act.d i)) := by
        have hrew : (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
            deriv (act.Z i (st.order q.1)) (st.condQuantile i q.1 (q.2.1 i)) /
              (alg1PredMass act.d (st.order q.1) i + act.d i)) =
            fun q => ∑ π : PermanentOrder (Option (Fin n)),
              if st.order q.1 = π then
                deriv (act.Z i π) (st.condQuantile i q.1 (q.2.1 i)) /
                  (alg1PredMass act.d π i + act.d i)
              else 0 := by
          ext q; simp
        rw [hrew]
        refine Finset.measurable_sum _ fun π _ => ?_
        refine Measurable.ite (measurableSet_eq_fun (horder.comp measurable_fst) measurable_const)
          ?_ measurable_const
        exact ((measurable_deriv (act.Z i π)).comp (hcond_meas i)).div measurable_const
      have hζ_meas : Measurable
          (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) => q.2.2 i) :=
        (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
      exact Measurable.ite (measurableSet_lt hζ_meas hderiv_meas) measurable_const measurable_const
    · simp only [hd, ↓reduceIte]; exact measurable_const
  have hwin_meas : Measurable
      (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
        alg1Winner st act q.1 q.2.1 q.2.2) := by
    have hstep : ∀ (π : PermanentOrder (Option (Fin n))),
        Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
          π.scanOrder.foldl
            (fun cur j => if alg1EntryBit st act q.1 q.2.1 q.2.2 j then some j else cur) none) := by
      intro π
      have haux : ∀ (l : List (Option (Fin n)))
          (acc : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) → Option (Option (Fin n))),
          Measurable acc →
          Measurable (fun q =>
            l.foldl (fun cur j => if alg1EntryBit st act q.1 q.2.1 q.2.2 j then some j else cur)
              (acc q)) := by
        intro l
        induction l with
        | nil => intro acc hacc; exact hacc
        | cons j js ihjs =>
          intro acc hacc
          refine ihjs (fun q => if alg1EntryBit st act q.1 q.2.1 q.2.2 j then some j else acc q) ?_
          exact Measurable.ite
            (measurableSet_eq_fun (hbit_meas j) measurable_const) measurable_const hacc
      exact haux π.scanOrder (fun _ => none) measurable_const
    refine measurable_to_discrete fun c => ?_
    have hset : {q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) |
        alg1Winner st act q.1 q.2.1 q.2.2 = c} =
        ⋃ π : PermanentOrder (Option (Fin n)),
          {q | st.order q.1 = π} ∩
          {q | π.scanOrder.foldl
            (fun cur j => if alg1EntryBit st act q.1 q.2.1 q.2.2 j then some j else cur) none = c} := by
      ext q
      simp only [alg1Winner, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h => ⟨st.order q.1, rfl, h⟩, fun ⟨π, hπ, h⟩ => by rw [hπ]; exact h⟩
    change MeasurableSet {q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) |
      alg1Winner st act q.1 q.2.1 q.2.2 = c}
    rw [hset]
    exact MeasurableSet.iUnion fun π =>
      (measurableSet_eq_fun (horder.comp measurable_fst) measurable_const).inter
        (measurableSet_eq_fun (hstep π) measurable_const)
  refine ⟨hkeys.comp measurable_fst, horder.comp measurable_fst, ?_, ?_, ?_⟩
  · intro i
    dsimp [alg1Step]
    exact Measurable.ite (measurableSet_eq_fun hwin_meas measurable_const)
      ((hval i).comp measurable_fst |>.max measurable_const)
      ((hval i).comp measurable_fst)
  · intro i
    dsimp [alg1Step]
    have hχ_meas : Measurable
        (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
          alg1EntryBit st act q.1 q.2.1 q.2.2) :=
      measurable_pi_lambda _ hbit_meas
    have hord_pair : Measurable
        (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
          (st.record q.1 i, st.order q.1, alg1EntryBit st act q.1 q.2.1 q.2.2,
            alg1Winner st act q.1 q.2.1 q.2.2)) :=
      ((hrec i).comp measurable_fst).prodMk
        ((horder.comp measurable_fst).prodMk (hχ_meas.prodMk hwin_meas))
    let ψ : VertexRecord n × PermanentOrder (Option (Fin n)) ×
        (Option (Fin n) → Bool) × Option (Option (Fin n)) → VertexRecord n :=
      fun t => ⟨t.1.order, t.1.steps ++ [⟨alg1EntryBefore t.2.1 t.2.2.1 i,
        alg1EarlierWinner t.2.1 t.2.2.2 i⟩]⟩
    have hψ : Measurable ψ := measurable_of_countable ψ
    exact hψ.comp hord_pair
  · intro q i
    dsimp [alg1Step]
    have hprev : st.value q.1 i ∈ G := hFG (hmem q.1 i)
    split_ifs
    · rcases max_choice (st.value q.1 i) (vertexWeight arr i) with hm | hm
      · rw [hm]; exact hprev
      · rw [hm]; exact harr i
    · exact hprev

private lemma historyWeightsFinset_subset_append {n : ℕ}
    (xs : List (Arrival n × SelectionAction n)) (p : Arrival n × SelectionAction n) :
    historyWeightsFinset xs ⊆ historyWeightsFinset (xs ++ [p]) := by
  classical
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact zero_mem_historyWeightsFinset _
  · rcases Finset.mem_biUnion.mp hx with ⟨arr, harr, hx⟩
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨arr, ?_, hx⟩)
    rw [List.mem_toFinset] at harr ⊢
    rcases List.mem_map.mp harr with ⟨r, hr, rfl⟩
    exact List.mem_map.mpr ⟨r, List.mem_append_left _ hr, rfl⟩

private lemma alg1Run_props {n : ℕ} (history : List (Arrival n × SelectionAction n)) :
    let st := alg1Run n history
    letI := st.instMeasurableSpace
    Measurable st.keys ∧
    Measurable st.order ∧
    (∀ i : Option (Fin n), Measurable (fun ω => st.value ω i)) ∧
    (∀ i : Option (Fin n), Measurable (fun ω => st.record ω i)) ∧
    (∀ ω i, st.value ω i ∈ historyWeightsFinset history) := by
  induction history using List.reverseRecOn with
  | nil =>
    refine ⟨measurable_id, measurable_permanentOrderOfKeys _, fun _ => measurable_const, ?_,
      fun _ _ => zero_mem_historyWeightsFinset []⟩
    intro i
    have hrec : Measurable (fun π : PermanentOrder (Option (Fin n)) => initRecord π) :=
      measurable_from_top
    exact hrec.comp (measurable_permanentOrderOfKeys _)
  | append_singleton xs p ih =>
    have hrun : alg1Run n (xs ++ [p]) = alg1Step (alg1Run n xs) p.1 p.2 := by
      simp [alg1Run, List.foldl_append]
    rw [hrun]
    exact alg1Step_props (alg1Run n xs) p.1 p.2
      (historyWeightsFinset xs) (historyWeightsFinset (xs ++ [p]))
      (historyWeightsFinset_subset_append xs p)
      (fun i => vertexWeight_mem_historyWeightsFinset
        (List.mem_append_right _ (List.mem_singleton_self _)) i)
      ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2

private lemma measurable_mask {F : Finset ℝ} :
    Measurable (fun w : ℝ => fun c : F => decide (w ≤ c.1)) := by
  refine measurable_pi_lambda _ fun c => ?_
  refine measurable_to_discrete fun b => ?_
  cases b
  · change MeasurableSet {w : ℝ | decide (w ≤ c.1) = false}
    have hset : {w : ℝ | decide (w ≤ c.1) = false} = Set.Ioi c.1 := by ext w; simp
    rw [hset]; exact measurableSet_Ioi
  · change MeasurableSet {w : ℝ | decide (w ≤ c.1) = true}
    have hset : {w : ℝ | decide (w ≤ c.1) = true} = Set.Iic c.1 := by ext w; simp
    rw [hset]; exact measurableSet_Iic

private lemma measurable_relevantSelectionProbs_fn {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (i : Option (Fin n))
    (f : List ℝ → ℝ) :
    Measurable (fun w : ℝ => f (relevantSelectionProbs history i w)) := by
  let F : Finset ℝ := historyWeightsFinset history
  have hrel_eq : ∀ w₁ w₂ : ℝ,
      (fun c : F => decide (w₁ ≤ c.1)) = (fun c : F => decide (w₂ ≤ c.1)) →
      relevantSelectionProbs history i w₁ = relevantSelectionProbs history i w₂ := by
    intro w₁ w₂ heq
    dsimp [relevantSelectionProbs]
    refine List.filterMap_congr fun p hp => ?_
    have hmem : vertexWeight p.1 i ∈ F := vertexWeight_mem_historyWeightsFinset hp i
    have hdec := congrFun heq ⟨vertexWeight p.1 i, hmem⟩
    have hiff : (w₁ ≤ vertexWeight p.1 i) ↔ (w₂ ≤ vertexWeight p.1 i) := by
      simpa using hdec
    simp [IsRelevantArrival, hiff]
  classical
  haveI : Nonempty (F → Bool) := ⟨fun _ => false⟩
  let g : (F → Bool) → ℝ := fun m =>
    if hm : ∃ w : ℝ, (fun c : F => decide (w ≤ c.1)) = m then
      f (relevantSelectionProbs history i (Classical.choose hm))
    else 0
  have hfactor : (fun w : ℝ => f (relevantSelectionProbs history i w)) =
      fun w : ℝ => g (fun c : F => decide (w ≤ c.1)) := by
    ext w
    have hw : ∃ w' : ℝ, (fun c : F => decide (w' ≤ c.1)) = (fun c : F => decide (w ≤ c.1)) :=
      ⟨w, rfl⟩
    simp only [g, dif_pos hw]
    exact congrArg f (hrel_eq w (Classical.choose hw) (Classical.choose_spec hw).symm)
  rw [hfactor]
  exact (measurable_of_countable g).comp measurable_mask

private lemma continuous_meshInterp (f : ℕ → ℝ) : Continuous (meshInterp f) := by
  unfold meshInterp
  refine continuous_finset_sum _ fun k _ => ?_
  exact continuous_const.mul (continuous_const.max (continuous_const.sub
    ((continuous_const.mul continuous_id).sub continuous_const).abs))

private lemma continuous_costTable_eval_v (T : CostTable) (τ : Fin 4) (e : Fin 2) (q : ℝ) :
    Continuous (fun v => T.eval τ e q v) := by
  unfold CostTable.eval exposureInterp
  by_cases h0 : q ≤ exposureKnot 0
  · simp only [h0, ↓reduceIte]; exact continuous_meshInterp _
  · by_cases h11 : exposureKnot 11 ≤ q
    · simp only [h0, h11, ↓reduceIte]; exact continuous_meshInterp _
    · simp only [h0, h11, ↓reduceIte]
      refine continuous_finset_sum _ fun j _ => ?_
      split_ifs
      · exact (continuous_const.mul (continuous_meshInterp _)).add
          (continuous_const.mul (continuous_meshInterp _))
      · exact continuous_const

private lemma measurable_eval_state {n : ℕ} (T : CostTable) (st : SelectionState n)
    (history : List (Arrival n × SelectionAction n))
    (i : Option (Fin n)) (B : OfflineWithPhantom n)
    (hkeys : letI := st.instMeasurableSpace; Measurable st.keys)
    (horder : letI := st.instMeasurableSpace; Measurable st.order)
    (hrec : letI := st.instMeasurableSpace; Measurable (fun ω => st.record ω i))
    (hmem : ∀ ω, st.value ω i ∈ historyWeightsFinset history) :
    letI := st.instMeasurableSpace
    Measurable (fun x : ℝ × (st.Ω × ℝ) =>
      T.eval ((st.order x.2.1).keyClass i) (st.rivalIndicator i B x.2)
        (exposure history i x.1) (st.condCoverage i x.1 x.2.1)) := by
  classical
  letI := st.instMeasurableSpace
  haveI : Countable (VertexRecord n) := countable_vertexRecord n
  let F : Finset ℝ := historyWeightsFinset history
  have hcond_meas : Measurable (fun x : ℝ × (st.Ω × ℝ) => st.condCoverage i x.1 x.2.1) := by
    let ψ : (F → Bool) × VertexRecord n → ℝ := fun p =>
      condProb st.μ (fun ω' => st.record ω' i) p.2 {ω' | p.1 ⟨st.value ω' i, hmem ω'⟩ = true}
    have hfactor : (fun x : ℝ × (st.Ω × ℝ) => st.condCoverage i x.1 x.2.1) =
        fun x => ψ (fun c : F => decide (x.1 ≤ c.1), st.record x.2.1 i) := by
      ext x
      simp [ψ, SelectionState.condCoverage, UL.condCoverage, condProb]
    rw [hfactor]
    exact (measurable_of_countable ψ).comp
      ((measurable_mask.comp measurable_fst).prodMk (hrec.comp (measurable_fst.comp measurable_snd)))
  have hmask_eq_exp : ∀ w₁ w₂ : ℝ,
      (fun c : F => decide (w₁ ≤ c.1)) = (fun c : F => decide (w₂ ≤ c.1)) →
      exposure history i w₁ = exposure history i w₂ := by
    intro w₁ w₂ heq
    dsimp [exposure, relevantSelectionProbs]
    congr 1
    refine List.filterMap_congr fun p hp => ?_
    have hdec := congrFun heq ⟨vertexWeight p.1 i, vertexWeight_mem_historyWeightsFinset hp i⟩
    have hiff : (w₁ ≤ vertexWeight p.1 i) ↔ (w₂ ≤ vertexWeight p.1 i) := by simpa using hdec
    simp [IsRelevantArrival, hiff]
  let qOf : (F → Bool) → ℝ := fun m =>
    if hm : ∃ w : ℝ, (fun c : F => decide (w ≤ c.1)) = m then
      exposure history i (Classical.choose hm)
    else 0
  have hq_eq : ∀ w : ℝ, exposure history i w = qOf (fun c : F => decide (w ≤ c.1)) := by
    intro w
    have hw : ∃ w' : ℝ, (fun c : F => decide (w' ≤ c.1)) = (fun c : F => decide (w ≤ c.1)) :=
      ⟨w, rfl⟩
    simp only [qOf, dif_pos hw]
    exact hmask_eq_exp w (Classical.choose hw) (Classical.choose_spec hw).symm
  have hriv_meas : Measurable (fun x : ℝ × (st.Ω × ℝ) => st.rivalIndicator i B x.2) := by
    have hpred : MeasurableSet {p : st.Ω × ℝ | rivalPrecedes (st.order p.1) (st.keys p.1) p.2 B i} := by
      cases B with
      | base j =>
        exact (horder.comp measurable_fst)
          (show MeasurableSet {π : PermanentOrder (Option (Fin n)) | π.precedes j i} from trivial)
      | phantom =>
        exact measurableSet_lt measurable_snd ((measurable_pi_apply i).comp (hkeys.comp measurable_fst))
    have hbase : Measurable (fun p : st.Ω × ℝ =>
        if rivalPrecedes (st.order p.1) (st.keys p.1) p.2 B i then (1 : Fin 2) else 0) :=
      Measurable.ite hpred measurable_const measurable_const
    exact hbase.comp measurable_snd
  have htau_meas : Measurable (fun x : ℝ × (st.Ω × ℝ) => (st.order x.2.1).keyClass i) :=
    (measurable_of_countable (fun π : PermanentOrder (Option (Fin n)) => π.keyClass i)).comp
      (horder.comp (measurable_fst.comp measurable_snd))
  have hrew : (fun x : ℝ × (st.Ω × ℝ) =>
      T.eval ((st.order x.2.1).keyClass i) (st.rivalIndicator i B x.2)
        (exposure history i x.1) (st.condCoverage i x.1 x.2.1)) =
      fun x => ∑ τ : Fin 4, ∑ e : Fin 2, ∑ m : F → Bool,
        if (st.order x.2.1).keyClass i = τ ∧ st.rivalIndicator i B x.2 = e ∧
            (fun c : F => decide (x.1 ≤ c.1)) = m
        then T.eval τ e (qOf m) (st.condCoverage i x.1 x.2.1)
        else 0 := by
    ext x
    rw [Finset.sum_eq_single ((st.order x.2.1).keyClass i)]
    · rw [Finset.sum_eq_single (st.rivalIndicator i B x.2)]
      · rw [Finset.sum_eq_single (fun c : F => decide (x.1 ≤ c.1))]
        · simp [hq_eq x.1]
        · intro m _ hm; simp [Ne.symm hm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro e _ he; refine Finset.sum_eq_zero fun m _ => ?_; simp [Ne.symm he]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro τ _ hτ; refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun m _ => ?_
      simp [Ne.symm hτ]
    · intro h; exact absurd (Finset.mem_univ _) h
  change Measurable (fun x : ℝ × (st.Ω × ℝ) =>
    T.eval ((st.order x.2.1).keyClass i) (st.rivalIndicator i B x.2)
      (exposure history i x.1) (st.condCoverage i x.1 x.2.1))
  rw [hrew]
  refine Finset.measurable_sum _ fun τ _ => Finset.measurable_sum _ fun e _ =>
    Finset.measurable_sum _ fun m _ => ?_
  have hset : MeasurableSet {x : ℝ × (st.Ω × ℝ) |
      (st.order x.2.1).keyClass i = τ ∧ st.rivalIndicator i B x.2 = e ∧
      (fun c : F => decide (x.1 ≤ c.1)) = m} :=
    (measurableSet_eq_fun htau_meas measurable_const).inter
      ((measurableSet_eq_fun hriv_meas measurable_const).inter
        (measurableSet_eq_fun (measurable_mask.comp measurable_fst) measurable_const))
  exact Measurable.ite hset
    ((continuous_costTable_eval_v T τ e (qOf m)).measurable.comp hcond_meas) measurable_const

private lemma measurable_state_summand {n : ℕ} (T : CostTable) (st' : SelectionState n)
    (history' : List (Arrival n × SelectionAction n))
    (j : Fin n) (B : OfflineWithPhantom n) (m : ℕ)
    (mStep : MeasurableSpace (st'.Ω × ℝ))
    (hm : mStep = @Prod.instMeasurableSpace _ _ st'.instMeasurableSpace _)
    (hkeys : letI := st'.instMeasurableSpace; Measurable st'.keys)
    (horder : letI := st'.instMeasurableSpace; Measurable st'.order)
    (hrec : letI := st'.instMeasurableSpace; Measurable (fun ω => st'.record ω (some j)))
    (hmem : ∀ ω, st'.value ω (some j) ∈ historyWeightsFinset history') :
    letI := mStep
    Measurable (fun x : ℝ × (ℕ → (st'.Ω × ℝ)) =>
      T.eval ((st'.order (x.2 m).1).keyClass (some j))
        (st'.rivalIndicator (some j) B (x.2 m))
        (exposure history' (some j) x.1)
        (st'.condCoverage (some j) x.1 (x.2 m).1)) := by
  subst hm
  letI := st'.instMeasurableSpace
  exact (measurable_eval_state T st' history' (some j) B hkeys horder hrec hmem).comp
    (measurable_fst.prodMk ((measurable_pi_apply m).comp measurable_snd))

private lemma measurable_step_summand {n : ℕ} (T : CostTable) (st : SelectionState n)
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n) (j : Fin n) (B : OfflineWithPhantom n) (m : ℕ)
    (hkeys : letI := st.instMeasurableSpace; Measurable st.keys)
    (horder : letI := st.instMeasurableSpace; Measurable st.order)
    (hval : letI := st.instMeasurableSpace; ∀ i : Option (Fin n), Measurable (fun ω => st.value ω i))
    (hrec : letI := st.instMeasurableSpace; ∀ i : Option (Fin n), Measurable (fun ω => st.record ω i))
    (hmem : ∀ ω i, st.value ω i ∈ historyWeightsFinset history) :
    letI := st.instMeasurableSpace
    let st' := alg1Step st a ξ
    Measurable (fun x : ℝ × (ℕ → ((st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ))) × ℝ)) =>
      T.eval ((st'.order (x.2 m).1).keyClass (some j))
        (st'.rivalIndicator (some j) B (x.2 m))
        (exposure (history ++ [(a, ξ)]) (some j) x.1)
        (st'.condCoverage (some j) x.1 (x.2 m).1)) := by
  have hpost := alg1Step_props st a ξ
    (historyWeightsFinset history) (historyWeightsFinset (history ++ [(a, ξ)]))
    (historyWeightsFinset_subset_append history (a, ξ))
    (fun i => vertexWeight_mem_historyWeightsFinset
      (List.mem_append_right _ (List.mem_singleton_self _)) i)
    hkeys horder hval hrec hmem
  exact measurable_state_summand T (alg1Step st a ξ) (history ++ [(a, ξ)]) j B m
    (@Prod.instMeasurableSpace _ _ (@Prod.instMeasurableSpace _ _ st.instMeasurableSpace _) _) rfl
    hpost.1 hpost.2.1 (hpost.2.2.2.1 (some j)) (fun ω => hpost.2.2.2.2 ω (some j))

private lemma measurable_empGradLevelIntegrand {n : ℕ} (T : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n) (r : ℕ) (i : Option (Fin n)) :
    letI := replayStepMeasurableSpace history
    Measurable (fun x : ℝ × (ℕ → ReplayStepOmega history) =>
      empGradLevelIntegrand T γ history a ξ r x.2 i x.1) := by
  let st := alg1Run n history
  letI := st.instMeasurableSpace
  letI : MeasurableSpace (ReplayStepOmega history) := replayStepMeasurableSpace history
  have hpre_props := alg1Run_props history
  have hpre_pot : Measurable (fun x : ℝ × (ℕ → ReplayStepOmega history) =>
      empPrePotentialLevel T history i x.1 r x.2) := by
    cases i with
    | none => exact measurable_const
    | some j =>
      dsimp [empPrePotentialLevel]
      have hcost : ∀ B : OfflineWithPhantom n,
          Measurable (fun x : ℝ × (ℕ → ReplayStepOmega history) =>
            empPreRivalCost T history (some j) x.1 B r x.2) := by
        intro B
        dsimp [empPreRivalCost]
        refine (Finset.measurable_sum _ fun m _ => ?_).div measurable_const
        have hproj : Measurable (fun x : ℝ × (ℕ → ReplayStepOmega history) =>
            (x.1, ((x.2 m).1.1, (x.2 m).2))) := by
          have hm : Measurable (fun x : ℝ × (ℕ → ReplayStepOmega history) => x.2 m) :=
            (measurable_pi_apply m).comp measurable_snd
          have hm1 : Measurable (fun x : ℝ × (ℕ → ReplayStepOmega history) => (x.2 m).1) :=
            measurable_fst.comp hm
          have hm11 : Measurable (fun x : ℝ × (ℕ → ReplayStepOmega history) => (x.2 m).1.1) :=
            measurable_fst.comp hm1
          exact measurable_fst.prodMk (hm11.prodMk (measurable_snd.comp hm))
        have hme := measurable_eval_state T st history (some j) B
          hpre_props.1 hpre_props.2.1 (hpre_props.2.2.2.1 (some j))
          (fun ω => hpre_props.2.2.2.2 ω (some j))
        exact hme.comp hproj
      have hsup : Measurable (fun x : ℝ × (ℕ → ReplayStepOmega history) =>
          (rivalsOf (some j)).sup'
            ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
            (fun B => empPreRivalCost T history (some j) x.1 B r x.2)) := by
        have haux : ∀ (s : Finset (OfflineWithPhantom n)) (hs : s.Nonempty),
            Measurable (fun x : ℝ × (ℕ → ReplayStepOmega history) =>
              s.sup' hs (fun B => empPreRivalCost T history (some j) x.1 B r x.2)) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
          | cons b s hb ih =>
            intro _
            by_cases hs' : s.Nonempty
            · have heq : (fun x : ℝ × (ℕ → ReplayStepOmega history) =>
                  (Finset.cons b s hb).sup' (Finset.cons_nonempty _)
                    (fun B => empPreRivalCost T history (some j) x.1 B r x.2)) =
                  fun x => max (empPreRivalCost T history (some j) x.1 b r x.2)
                    (s.sup' hs' (fun B => empPreRivalCost T history (some j) x.1 B r x.2)) := by
                ext x; exact Finset.sup'_cons hs' _
              rw [heq]
              exact (hcost b).max (ih hs')
            · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
              subst hempty
              simpa using hcost b
        exact haux _ _
      have hbase : Measurable (fun x : ℝ × (ℕ → ReplayStepOmega history) =>
          T.evalBaseline (exposure history (some j) x.1) * indepCoverage history (some j) x.1) :=
        ((measurable_relevantSelectionProbs_fn history (some j)
            (fun ts => T.evalBaseline (exposureOfProbs ts))).comp measurable_fst).mul
          ((measurable_relevantSelectionProbs_fn history (some j) indepCoverageOfProbs).comp
            measurable_fst)
      exact hsup.sub hbase
  have hpost_pot : Measurable (fun x : ℝ × (ℕ → ReplayStepOmega history) =>
      empPostPotentialLevel T history a ξ i x.1 r x.2) := by
    cases i with
    | none => exact measurable_const
    | some j =>
      dsimp [empPostPotentialLevel]
      have hcost : ∀ B : OfflineWithPhantom n,
          Measurable (fun x : ℝ × (ℕ → ReplayStepOmega history) =>
            empPostRivalCost T history a ξ (some j) x.1 B r x.2) := by
        intro B
        dsimp [empPostRivalCost]
        refine (Finset.measurable_sum _ fun m _ => ?_).div measurable_const
        exact measurable_step_summand T st history a ξ j B m
          hpre_props.1 hpre_props.2.1 hpre_props.2.2.1 hpre_props.2.2.2.1 hpre_props.2.2.2.2
      have hsup : Measurable (fun x : ℝ × (ℕ → ReplayStepOmega history) =>
          (rivalsOf (some j)).sup'
            ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
            (fun B => empPostRivalCost T history a ξ (some j) x.1 B r x.2)) := by
        have haux : ∀ (s : Finset (OfflineWithPhantom n)) (hs : s.Nonempty),
            Measurable (fun x : ℝ × (ℕ → ReplayStepOmega history) =>
              s.sup' hs (fun B => empPostRivalCost T history a ξ (some j) x.1 B r x.2)) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
          | cons b s hb ih =>
            intro _
            by_cases hs' : s.Nonempty
            · have heq : (fun x : ℝ × (ℕ → ReplayStepOmega history) =>
                  (Finset.cons b s hb).sup' (Finset.cons_nonempty _)
                    (fun B => empPostRivalCost T history a ξ (some j) x.1 B r x.2)) =
                  fun x => max (empPostRivalCost T history a ξ (some j) x.1 b r x.2)
                    (s.sup' hs' (fun B => empPostRivalCost T history a ξ (some j) x.1 B r x.2)) := by
                ext x; exact Finset.sup'_cons hs' _
              rw [heq]
              exact (hcost b).max (ih hs')
            · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
              subst hempty
              simpa using hcost b
        exact haux _ _
      have hbase : Measurable (fun x : ℝ × (ℕ → ReplayStepOmega history) =>
          T.evalBaseline (exposure (history ++ [(a, ξ)]) (some j) x.1) *
            indepCoverage (history ++ [(a, ξ)]) (some j) x.1) :=
        ((measurable_relevantSelectionProbs_fn (history ++ [(a, ξ)]) (some j)
            (fun ts => T.evalBaseline (exposureOfProbs ts))).comp measurable_fst).mul
          ((measurable_relevantSelectionProbs_fn (history ++ [(a, ξ)]) (some j)
            indepCoverageOfProbs).comp measurable_fst)
      exact hsup.sub hbase
  exact (hpre_pot.max hpost_pot).sub measurable_const

private lemma measurable_gradEstimator {n : ℕ} (T : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n) (B : ℕ) (i : Option (Fin n)) :
    letI := gradEstMeasurableSpace history B
    Measurable (fun sample : GradEstOmega history B =>
      gradEstimator T γ history a ξ B sample i) := by
  letI := gradEstMeasurableSpace history B
  letI := replayStepMeasurableSpace history
  have hrew : (fun sample : GradEstOmega history B =>
      gradEstimator T γ history a ξ B sample i) =
      fun sample => ∑ k : Fin (gradEstL n B + 1),
        if sample.2.1 = k then
          if k.val = 0 then
            empGradLevelIntegrand T γ history a ξ 1 sample.2.2 i sample.1 /
              gradEstKProb (gradEstL n B) k
          else
            (empGradLevelIntegrand T γ history a ξ (2 ^ k.val) sample.2.2 i sample.1 -
              empGradLevelIntegrand T γ history a ξ (2 ^ (k.val - 1)) sample.2.2 i sample.1) /
              gradEstKProb (gradEstL n B) k
        else 0 := by
    ext sample
    rw [Finset.sum_eq_single sample.2.1]
    · simp [gradEstimator]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrew]
  refine Finset.measurable_sum _ fun k _ => ?_
  refine Measurable.ite
    (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const) ?_ measurable_const
  have hproj : Measurable (fun sample : GradEstOmega history B => (sample.1, sample.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  split_ifs
  · exact ((measurable_empGradLevelIntegrand T γ history a ξ 1 i).comp hproj).div measurable_const
  · exact (((measurable_empGradLevelIntegrand T γ history a ξ (2 ^ k.val) i).comp hproj).sub
      ((measurable_empGradLevelIntegrand T γ history a ξ (2 ^ (k.val - 1)) i).comp hproj)).div
      measurable_const

private lemma empPotentialLevel_mem_Icc {n : ℕ} {T : CostTable} (hT : T.Valid)
    (history : List (Arrival n × SelectionAction n))
    (i : Option (Fin n)) (w : ℝ) (r : ℕ) (reps : ℕ → ReplayStepOmega history) :
    empPrePotentialLevel T history i w r reps ∈ Set.Icc (-1 : ℝ) 1 := by
  cases i with
  | none => simp [empPrePotentialLevel]
  | some j =>
    dsimp [empPrePotentialLevel]
    have hq := exposure_mem_Icc history (some j) w
    have hX := indepCoverage_mem_Icc history (some j) w
    have ha := hT.2.1 _ hq
    have hcost : ∀ B, empPreRivalCost T history (some j) w B r reps ∈ Set.Icc (0 : ℝ) 1 := by
      intro B
      dsimp [empPreRivalCost]
      by_cases hr : r = 0
      · subst hr; simp
      · have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
        have hterm : ∀ m ∈ Finset.range r,
            T.eval (((alg1Run n history).order (reps m).1.1).keyClass (some j))
              ((alg1Run n history).rivalIndicator (some j) B ((reps m).1.1, (reps m).2))
              (exposure history (some j) w)
              ((alg1Run n history).condCoverage (some j) w (reps m).1.1) ∈ Set.Icc (0 : ℝ) 1 := by
          intro m _
          haveI := (alg1Run n history).isProbabilityMeasure
          have hv := condCoverage_mem_Icc (alg1Run n history).μ
            (fun ω' => (alg1Run n history).record ω' (some j))
            (fun ω' => (alg1Run n history).value ω' (some j)) w (reps m).1.1
          have hb := (hT.2.2
            (((alg1Run n history).order (reps m).1.1).keyClass (some j))
            ((alg1Run n history).rivalIndicator (some j) B ((reps m).1.1, (reps m).2))
            _ hq).1 _ hv
          exact ⟨le_trans hb.1 hb.2.1, hb.2.2⟩
        constructor
        · exact div_nonneg (Finset.sum_nonneg fun m hm => (hterm m hm).1) hrpos.le
        · rw [div_le_one hrpos]
          calc ∑ m ∈ Finset.range r, _ ≤ ∑ _m ∈ Finset.range r, (1 : ℝ) :=
              Finset.sum_le_sum fun m hm => (hterm m hm).2
            _ = (r : ℝ) := by simp
    have hsup_mem : (rivalsOf (some j)).sup'
        ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
        (fun B => empPreRivalCost T history (some j) w B r reps) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · have hph : (.phantom : OfflineWithPhantom n) ∈ rivalsOf (some j) :=
          Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩
        exact le_trans (hcost .phantom).1
          (Finset.le_sup' (f := fun B => empPreRivalCost T history (some j) w B r reps) hph)
      · exact Finset.sup'_le _ _ fun B _ => (hcost B).2
    have hbase : T.evalBaseline (exposure history (some j) w) * indepCoverage history (some j) w ∈
        Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg ha.1 hX.1, by nlinarith [ha.1, ha.2, hX.1, hX.2]⟩
    exact ⟨by linarith [hsup_mem.1, hbase.2], by linarith [hsup_mem.2, hbase.1]⟩

private lemma empPostPotentialLevel_mem_Icc {n : ℕ} {T : CostTable} (hT : T.Valid)
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n)
    (i : Option (Fin n)) (w : ℝ) (r : ℕ) (reps : ℕ → ReplayStepOmega history) :
    empPostPotentialLevel T history a ξ i w r reps ∈ Set.Icc (-1 : ℝ) 1 := by
  cases i with
  | none => simp [empPostPotentialLevel]
  | some j =>
    dsimp [empPostPotentialLevel]
    have hq := exposure_mem_Icc (history ++ [(a, ξ)]) (some j) w
    have hX := indepCoverage_mem_Icc (history ++ [(a, ξ)]) (some j) w
    have ha := hT.2.1 _ hq
    have hcost : ∀ B, empPostRivalCost T history a ξ (some j) w B r reps ∈ Set.Icc (0 : ℝ) 1 := by
      intro B
      dsimp [empPostRivalCost]
      by_cases hr : r = 0
      · subst hr; simp
      · have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
        have hterm : ∀ m ∈ Finset.range r,
            T.eval (((alg1Step (alg1Run n history) a ξ).order (reps m).1).keyClass (some j))
              ((alg1Step (alg1Run n history) a ξ).rivalIndicator (some j) B (reps m))
              (exposure (history ++ [(a, ξ)]) (some j) w)
              ((alg1Step (alg1Run n history) a ξ).condCoverage (some j) w (reps m).1) ∈
              Set.Icc (0 : ℝ) 1 := by
          intro m _
          haveI := (alg1Step (alg1Run n history) a ξ).isProbabilityMeasure
          have hv := condCoverage_mem_Icc (alg1Step (alg1Run n history) a ξ).μ
            (fun ω' => (alg1Step (alg1Run n history) a ξ).record ω' (some j))
            (fun ω' => (alg1Step (alg1Run n history) a ξ).value ω' (some j)) w (reps m).1
          have hb := (hT.2.2
            (((alg1Step (alg1Run n history) a ξ).order (reps m).1).keyClass (some j))
            ((alg1Step (alg1Run n history) a ξ).rivalIndicator (some j) B (reps m))
            _ hq).1 _ hv
          exact ⟨le_trans hb.1 hb.2.1, hb.2.2⟩
        constructor
        · exact div_nonneg (Finset.sum_nonneg fun m hm => (hterm m hm).1) hrpos.le
        · rw [div_le_one hrpos]
          calc ∑ m ∈ Finset.range r, _ ≤ ∑ _m ∈ Finset.range r, (1 : ℝ) :=
              Finset.sum_le_sum fun m hm => (hterm m hm).2
            _ = (r : ℝ) := by simp
    have hsup_mem : (rivalsOf (some j)).sup'
        ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
        (fun B => empPostRivalCost T history a ξ (some j) w B r reps) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · have hph : (.phantom : OfflineWithPhantom n) ∈ rivalsOf (some j) :=
          Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩
        exact le_trans (hcost .phantom).1
          (Finset.le_sup' (f := fun B => empPostRivalCost T history a ξ (some j) w B r reps) hph)
      · exact Finset.sup'_le _ _ fun B _ => (hcost B).2
    have hbase : T.evalBaseline (exposure (history ++ [(a, ξ)]) (some j) w) *
        indepCoverage (history ++ [(a, ξ)]) (some j) w ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg ha.1 hX.1, by nlinarith [ha.1, ha.2, hX.1, hX.2]⟩
    exact ⟨by linarith [hsup_mem.1, hbase.2], by linarith [hsup_mem.2, hbase.1]⟩

private lemma abs_empGradLevelIntegrand_le {n : ℕ} {T : CostTable} (hT : T.Valid)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n) (hV : 0 < maxOfferedWeight history a)
    (r : ℕ) (reps : ℕ → ReplayStepOmega history) (i : Option (Fin n)) (w : ℝ) :
    |empGradLevelIntegrand T γ history a ξ r reps i w| ≤ 2 := by
  have h1 := empPotentialLevel_mem_Icc hT history i w r reps
  have h2 := empPostPotentialLevel_mem_Icc hT history a ξ i w r reps
  have hmax1 : -1 ≤ max (empPrePotentialLevel T history i w r reps)
      (empPostPotentialLevel T history a ξ i w r reps) := le_trans h1.1 (le_max_left _ _)
  have hmax2 : max (empPrePotentialLevel T history i w r reps)
      (empPostPotentialLevel T history a ξ i w r reps) ≤ 1 := max_le h1.2 h2.2
  have hgw0 : 0 ≤ γ * vertexWeight a i / maxOfferedWeight history a :=
    div_nonneg (mul_nonneg hγ0 (vertexWeight_nonneg a i)) hV.le
  have hgw1 : γ * vertexWeight a i / maxOfferedWeight history a ≤ 1 := by
    rw [div_le_one hV]
    nlinarith [vertexWeight_le_maxOfferedWeight history a i, vertexWeight_nonneg a i]
  dsimp [empGradLevelIntegrand]
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma abs_gradEstimator_le {n : ℕ} {T : CostTable} (hT : T.Valid)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n) (hV : 0 < maxOfferedWeight history a)
    (B : ℕ) (sample : GradEstOmega history B) (i : Option (Fin n)) :
    |gradEstimator T γ history a ξ B sample i| ≤ 4 * (2 : ℝ) ^ gradEstL n B := by
  let L := gradEstL n B
  let k := sample.2.1
  have hq_ge : (1 / 2 : ℝ) ^ L ≤ gradEstKProb L k := by
    dsimp [gradEstKProb, gradEstKProbQ]
    split_ifs with hk
    · push_cast
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    · push_cast; exact le_rfl
  have hq_pos : 0 < gradEstKProb L k := lt_of_lt_of_le (by positivity) hq_ge
  have hinv : (gradEstKProb L k)⁻¹ ≤ (2 : ℝ) ^ L := by
    rw [inv_le_comm₀ hq_pos (by positivity)]
    have : ((2 : ℝ) ^ L)⁻¹ = (1 / 2 : ℝ) ^ L := by rw [one_div, inv_pow]
    linarith
  dsimp [gradEstimator]
  split_ifs with hk
  · rw [abs_div, abs_of_pos hq_pos, div_eq_mul_inv]
    have hb := abs_empGradLevelIntegrand_le hT hγ0 hγ1 history a ξ hV 1 sample.2.2 i sample.1
    calc |empGradLevelIntegrand T γ history a ξ 1 sample.2.2 i sample.1| * (gradEstKProb L k)⁻¹
        ≤ 2 * (2 : ℝ) ^ L := mul_le_mul hb hinv (inv_nonneg.mpr hq_pos.le) (by norm_num)
      _ ≤ 4 * (2 : ℝ) ^ L := by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ L by positivity]
  · rw [abs_div, abs_of_pos hq_pos, div_eq_mul_inv]
    have hb1 := abs_empGradLevelIntegrand_le hT hγ0 hγ1 history a ξ hV (2 ^ k.val) sample.2.2 i sample.1
    have hb2 := abs_empGradLevelIntegrand_le hT hγ0 hγ1 history a ξ hV (2 ^ (k.val - 1)) sample.2.2 i sample.1
    have hdiff : |empGradLevelIntegrand T γ history a ξ (2 ^ k.val) sample.2.2 i sample.1 -
        empGradLevelIntegrand T γ history a ξ (2 ^ (k.val - 1)) sample.2.2 i sample.1| ≤ 4 := by
      have := abs_sub (empGradLevelIntegrand T γ history a ξ (2 ^ k.val) sample.2.2 i sample.1)
        (empGradLevelIntegrand T γ history a ξ (2 ^ (k.val - 1)) sample.2.2 i sample.1)
      linarith
    exact mul_le_mul hdiff hinv (inv_nonneg.mpr hq_pos.le) (by norm_num)

/-! ## 4. MW invariants, rounding grid, and measurability -/

private lemma mwWeightsAt_pos {n : ℕ} (tbl : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (samples : Fin (mwSteps n B) → GradEstOmega history B)
    (k : ℕ) (v : Option (Fin n)) :
    0 < mwWeightsAt tbl γ history a B actionOf samples k v := by
  induction k with
  | zero => simp [mwWeightsAt, mwInitWeights]
  | succ k ih =>
    dsimp [mwWeightsAt]
    split_ifs with hk
    · dsimp [mwUpdateWeights]
      refine mul_pos ih ?_
      nlinarith [sq_nonneg (mwEta n B *
        gradEstimator tbl γ history a
          (actionOf (mwRoundVecQ n B (mwNormalize (mwWeightsAt tbl γ history a B actionOf samples k))))
          B (samples ⟨k, hk⟩) v - 1 / 2)]
    · exact ih

private lemma mwStepProb_mem_simplex {n : ℕ} (tbl : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (samples : Fin (mwSteps n B) → GradEstOmega history B)
    (h : Fin (mwSteps n B)) :
    mwStepProb tbl γ history a B actionOf samples h ∈ stdSimplex ℝ (Option (Fin n)) := by
  have hpos := mwWeightsAt_pos tbl γ history a B actionOf samples h.val
  have hsum : 0 < ∑ v : Option (Fin n), mwWeightsAt tbl γ history a B actionOf samples h.val v :=
    Finset.sum_pos (fun v _ => hpos v) ⟨none, Finset.mem_univ _⟩
  refine ⟨fun v => div_nonneg (hpos v).le hsum.le, ?_⟩
  dsimp [mwStepProb, mwNormalize]
  rw [← Finset.sum_div, div_self hsum.ne']

private def roundedGrid (n B : ℕ) : Finset (Option (Fin n) → ℚ) :=
  (Finset.univ : Finset (Fin n → Fin (n * B + 1))).image fun c v =>
    match v with
    | some i => ((c i).val : ℚ) / ((n : ℚ) * (B : ℚ))
    | none => 1 - ∑ i : Fin n, ((c i).val : ℚ) / ((n : ℚ) * (B : ℚ))

private lemma mwRoundVecQ_mem_grid {n B : ℕ} {p : Option (Fin n) → ℝ}
    (hp : p ∈ stdSimplex ℝ (Option (Fin n))) :
    mwRoundVecQ n B p ∈ roundedGrid n B := by
  refine Finset.mem_image.mpr ⟨fun i => ⟨Nat.floor (((n : ℝ) * (B : ℝ)) * p (some i)), ?_⟩,
    Finset.mem_univ _, ?_⟩
  · have hpi : p (some i) ≤ 1 := by
      have hle : p (some i) ≤ ∑ v : Option (Fin n), p v :=
        Finset.single_le_sum (fun v _ => hp.1 v) (Finset.mem_univ _)
      linarith [hp.2]
    have hle : ((n : ℝ) * (B : ℝ)) * p (some i) ≤ ((n * B : ℕ) : ℝ) := by
      push_cast; nlinarith [show (0 : ℝ) ≤ (n : ℝ) * (B : ℝ) by positivity]
    have hfl : Nat.floor (((n : ℝ) * (B : ℝ)) * p (some i)) ≤ n * B :=
      Nat.floor_le_of_le hle
    omega
  · ext v; cases v <;> rfl

private lemma mwRoundVecQ_simplex {n B : ℕ} (hB : 0 < B) {p : Option (Fin n) → ℝ}
    (hp : p ∈ stdSimplex ℝ (Option (Fin n))) :
    (∀ v : Option (Fin n), 0 ≤ mwRoundVecQ n B p v) ∧
    (∑ v : Option (Fin n), mwRoundVecQ n B p v = 1) := by
  have hsum_eq : ∑ v : Option (Fin n), mwRoundVecQ n B p v = 1 := by
    rw [Fintype.sum_option]; dsimp [mwRoundVecQ]; ring
  refine ⟨fun v => ?_, hsum_eq⟩
  cases v with
  | some i =>
    dsimp [mwRoundVecQ]
    positivity
  | none =>
    have hle_real : ∀ i : Fin n, (mwRoundVecQ n B p (some i) : ℝ) ≤ p (some i) := by
      intro i
      dsimp [mwRoundVecQ]
      push_cast
      by_cases hn : n = 0
      · subst hn; exact Fin.elim0 i
      · have hpos : (0 : ℝ) < (n : ℝ) * (B : ℝ) := by
          have : 0 < n := Nat.pos_of_ne_zero hn
          positivity
        rw [div_le_iff₀ hpos]
        linarith [Nat.floor_le (mul_nonneg hpos.le (hp.1 (some i)))]
    have hsum_le : (∑ i : Fin n, (mwRoundVecQ n B p (some i) : ℝ)) ≤ 1 := by
      calc ∑ i : Fin n, (mwRoundVecQ n B p (some i) : ℝ)
          ≤ ∑ i : Fin n, p (some i) := Finset.sum_le_sum fun i _ => hle_real i
        _ ≤ ∑ v : Option (Fin n), p v := by
            rw [Fintype.sum_option]; linarith [hp.1 none]
        _ = 1 := hp.2
    have hsum_leQ : ∑ i : Fin n, mwRoundVecQ n B p (some i) ≤ 1 := by
      have : ((∑ i : Fin n, mwRoundVecQ n B p (some i) : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := by
        simpa [Rat.cast_sum] using hsum_le
      exact_mod_cast this
    dsimp [mwRoundVecQ]
    exact sub_nonneg.mpr hsum_leQ

private lemma grad_round_diff_le {n B : ℕ} (hB : 0 < B)
    {p y : Option (Fin n) → ℝ} (hp : p ∈ stdSimplex ℝ (Option (Fin n)))
    (hy_eq : y = mwRoundVec n B p)
    {g : Option (Fin n) → ℝ} (hg_bd : ∀ v, |g v| ≤ 1) (hg_none : g none = 0) :
    |∑ v : Option (Fin n), g v * (y v - p v)| ≤ 1 / (B : ℝ) := by
  rw [Fintype.sum_option, hg_none, zero_mul, zero_add]
  by_cases hn : n = 0
  · subst hn; simp
  · have hposN : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hposB : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hposNB : (0 : ℝ) < (n : ℝ) * (B : ℝ) := mul_pos hposN hposB
    calc |∑ i : Fin n, g (some i) * (y (some i) - p (some i))|
        ≤ ∑ i : Fin n, |g (some i) * (y (some i) - p (some i))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |g (some i)| * |y (some i) - p (some i)| := by
          refine Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ _i : Fin n, (1 / ((n : ℝ) * (B : ℝ))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hdiff : |y (some i) - p (some i)| ≤ 1 / ((n : ℝ) * (B : ℝ)) := by
            rw [hy_eq]
            dsimp [mwRoundVec, mwRoundVecQ]
            push_cast
            have hfl_le : (Nat.floor ((n : ℝ) * (B : ℝ) * p (some i)) : ℝ) ≤
                (n : ℝ) * (B : ℝ) * p (some i) :=
              Nat.floor_le (mul_nonneg hposNB.le (hp.1 (some i)))
            have hlt_fl : (n : ℝ) * (B : ℝ) * p (some i) <
                (Nat.floor ((n : ℝ) * (B : ℝ) * p (some i)) : ℝ) + 1 :=
              Nat.lt_floor_add_one _
            rw [abs_le]
            constructor
            · have hsum : (Nat.floor ((n : ℝ) * (B : ℝ) * p (some i)) : ℝ) / ((n : ℝ) * (B : ℝ)) +
                  1 / ((n : ℝ) * (B : ℝ)) =
                  ((Nat.floor ((n : ℝ) * (B : ℝ) * p (some i)) : ℝ) + 1) / ((n : ℝ) * (B : ℝ)) := by
                ring
              have hdiv : p (some i) ≤
                  ((Nat.floor ((n : ℝ) * (B : ℝ) * p (some i)) : ℝ) + 1) / ((n : ℝ) * (B : ℝ)) := by
                rw [le_div_iff₀ hposNB]; linarith
              linarith
            · have hle : (Nat.floor ((n : ℝ) * (B : ℝ) * p (some i)) : ℝ) / ((n : ℝ) * (B : ℝ)) ≤
                  p (some i) := by
                rw [div_le_iff₀ hposNB]; linarith
              linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) * (B : ℝ)) by positivity]
          have hgb := hg_bd (some i)
          nlinarith [abs_nonneg (g (some i)), abs_nonneg (y (some i) - p (some i))]
      _ = 1 / (B : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          field_simp [hposN.ne', hposB.ne']

private lemma mwWeightsAt_congr_lt {n : ℕ} (tbl : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (s₁ s₂ : Fin (mwSteps n B) → GradEstOmega history B)
    (m : ℕ) (h : ∀ k : Fin (mwSteps n B), k.val < m → s₁ k = s₂ k) :
    mwWeightsAt tbl γ history a B actionOf s₁ m =
      mwWeightsAt tbl γ history a B actionOf s₂ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    dsimp [mwWeightsAt]
    split_ifs with hlt
    · rw [hm, h ⟨m, hlt⟩ (Nat.lt_succ_self m)]
    · exact hm

private lemma mwWeightsAt_update_eq {n : ℕ} (tbl : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (samples : Fin (mwSteps n B) → GradEstOmega history B)
    (h : Fin (mwSteps n B)) (s : GradEstOmega history B) :
    mwWeightsAt tbl γ history a B actionOf (Function.update samples h s) h.val =
      mwWeightsAt tbl γ history a B actionOf samples h.val :=
  mwWeightsAt_congr_lt tbl γ history a B actionOf _ _ h.val fun k hk => by
    have hne : k ≠ h := fun heq => by
      have hv : k.val = h.val := congrArg Fin.val heq
      omega
    exact Function.update_of_ne hne s samples

private lemma measurable_mwWeightsAt {n : ℕ} (tbl : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (k : ℕ) (v : Option (Fin n)) :
    letI := gradEstMeasurableSpace history B
    Measurable (fun samples : Fin (mwSteps n B) → GradEstOmega history B =>
      mwWeightsAt tbl γ history a B actionOf samples k v) := by
  letI := gradEstMeasurableSpace history B
  induction k generalizing v with
  | zero => exact measurable_const
  | succ k ih =>
    dsimp [mwWeightsAt]
    split_ifs with hk
    · have hp_meas : ∀ u, Measurable
          (fun samples : Fin (mwSteps n B) → GradEstOmega history B =>
            mwNormalize (mwWeightsAt tbl γ history a B actionOf samples k) u) := fun u =>
        (ih u).div (Finset.measurable_sum Finset.univ fun j _ => ih j)
      have hy_eq : ∀ y : Option (Fin n) → ℚ,
          MeasurableSet {samples : Fin (mwSteps n B) → GradEstOmega history B |
            mwRoundVecQ n B (mwNormalize (mwWeightsAt tbl γ history a B actionOf samples k)) = y} := by
        intro y
        have hset : {samples : Fin (mwSteps n B) → GradEstOmega history B |
            mwRoundVecQ n B (mwNormalize (mwWeightsAt tbl γ history a B actionOf samples k)) = y} =
            ⋂ u : Option (Fin n), {samples |
              mwRoundVecQ n B (mwNormalize (mwWeightsAt tbl γ history a B actionOf samples k)) u = y u} := by
          ext s; simp [funext_iff]
        change MeasurableSet {samples : Fin (mwSteps n B) → GradEstOmega history B |
          mwRoundVecQ n B (mwNormalize (mwWeightsAt tbl γ history a B actionOf samples k)) = y}
        rw [hset]
        refine MeasurableSet.iInter fun u => ?_
        letI : MeasurableSpace ℚ := ⊤
        have hfl : ∀ i : Fin n, Measurable (fun samples : Fin (mwSteps n B) → GradEstOmega history B =>
            (Nat.floor (((n : ℝ) * (B : ℝ)) *
              mwNormalize (mwWeightsAt tbl γ history a B actionOf samples k) (some i)) : ℚ) /
              ((n : ℚ) * (B : ℚ))) := by
          intro i
          have hcast : Measurable (fun m : ℕ => (m : ℚ) / ((n : ℚ) * (B : ℚ))) := fun _ _ => trivial
          exact (hcast.comp Nat.measurable_floor).comp (measurable_const.mul (hp_meas (some i)))
        cases u with
        | some i => exact (hfl i) (measurableSet_singleton (y (some i)))
        | none =>
          have hpi : Measurable (fun samples : Fin (mwSteps n B) → GradEstOmega history B =>
              fun i : Fin n => (Nat.floor (((n : ℝ) * (B : ℝ)) *
                mwNormalize (mwWeightsAt tbl γ history a B actionOf samples k) (some i)) : ℚ) /
                ((n : ℚ) * (B : ℚ))) := measurable_pi_lambda _ hfl
          have hfn : Measurable (fun f : Fin n → ℚ => (1 : ℚ) - ∑ i : Fin n, f i) :=
            measurable_of_countable _
          exact (hfn.comp hpi) (measurableSet_singleton (y none))
      have hg_meas : Measurable (fun samples : Fin (mwSteps n B) → GradEstOmega history B =>
          gradEstimator tbl γ history a
            (actionOf (mwRoundVecQ n B
              (mwNormalize (mwWeightsAt tbl γ history a B actionOf samples k))))
            B (samples ⟨k, hk⟩) v) := by
        have hrew : (fun samples : Fin (mwSteps n B) → GradEstOmega history B =>
            gradEstimator tbl γ history a
              (actionOf (mwRoundVecQ n B
                (mwNormalize (mwWeightsAt tbl γ history a B actionOf samples k))))
              B (samples ⟨k, hk⟩) v) =
            fun samples => ∑ y ∈ roundedGrid n B,
              if mwRoundVecQ n B
                  (mwNormalize (mwWeightsAt tbl γ history a B actionOf samples k)) = y
              then gradEstimator tbl γ history a (actionOf y) B (samples ⟨k, hk⟩) v
              else 0 := by
          ext samples
          have hmem : mwRoundVecQ n B
              (mwNormalize (mwWeightsAt tbl γ history a B actionOf samples k)) ∈ roundedGrid n B :=
            mwRoundVecQ_mem_grid (mwStepProb_mem_simplex tbl γ history a B actionOf samples ⟨k, hk⟩)
          simp [hmem]
        rw [hrew]
        refine Finset.measurable_sum _ fun y _ => ?_
        exact Measurable.ite (hy_eq y)
          ((measurable_gradEstimator tbl γ history a (actionOf y) B v).comp
            (measurable_pi_apply (⟨k, hk⟩ : Fin (mwSteps n B))))
          measurable_const
      dsimp [mwUpdateWeights]
      exact (ih v).mul ((measurable_const.sub (measurable_const.mul hg_meas)).add
        (measurable_const.mul (hg_meas.pow_const 2)))
    · exact ih v

private lemma measurable_mwStepProb {n : ℕ} (tbl : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (h : Fin (mwSteps n B)) (v : Option (Fin n)) :
    letI := gradEstMeasurableSpace history B
    Measurable (fun samples : Fin (mwSteps n B) → GradEstOmega history B =>
      mwStepProb tbl γ history a B actionOf samples h v) := by
  letI := gradEstMeasurableSpace history B
  exact (measurable_mwWeightsAt tbl γ history a B actionOf h.val v).div
    (Finset.measurable_sum Finset.univ fun j _ =>
      measurable_mwWeightsAt tbl γ history a B actionOf h.val j)

private lemma measurableSet_mwStepRoundedQ_eq {n : ℕ} (tbl : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (h : Fin (mwSteps n B)) (y : Option (Fin n) → ℚ) :
    letI := gradEstMeasurableSpace history B
    MeasurableSet {samples : Fin (mwSteps n B) → GradEstOmega history B |
      mwStepRoundedQ tbl γ history a B actionOf samples h = y} := by
  letI := gradEstMeasurableSpace history B
  have hset : {samples : Fin (mwSteps n B) → GradEstOmega history B |
      mwStepRoundedQ tbl γ history a B actionOf samples h = y} =
      ⋂ u : Option (Fin n), {samples |
        mwStepRoundedQ tbl γ history a B actionOf samples h u = y u} := by
    ext s; simp [funext_iff]
  change MeasurableSet {samples : Fin (mwSteps n B) → GradEstOmega history B |
    mwStepRoundedQ tbl γ history a B actionOf samples h = y}
  rw [hset]
  refine MeasurableSet.iInter fun u => ?_
  letI : MeasurableSpace ℚ := ⊤
  have hfl : ∀ i : Fin n, Measurable (fun samples : Fin (mwSteps n B) → GradEstOmega history B =>
      (Nat.floor (((n : ℝ) * (B : ℝ)) *
        mwStepProb tbl γ history a B actionOf samples h (some i)) : ℚ) /
        ((n : ℚ) * (B : ℚ))) := by
    intro i
    have hcast : Measurable (fun m : ℕ => (m : ℚ) / ((n : ℚ) * (B : ℚ))) := fun _ _ => trivial
    exact (hcast.comp Nat.measurable_floor).comp
      (measurable_const.mul (measurable_mwStepProb tbl γ history a B actionOf h (some i)))
  cases u with
  | some i => exact (hfl i) (measurableSet_singleton (y (some i)))
  | none =>
    have hpi := measurable_pi_lambda _ hfl
    have hfn : Measurable (fun f : Fin n → ℚ => (1 : ℚ) - ∑ i : Fin n, f i) :=
      measurable_of_countable _
    exact (hfn.comp hpi) (measurableSet_singleton (y none))

private lemma measurable_comp_mwStepAction {n : ℕ} (tbl : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (h : Fin (mwSteps n B)) (F : SelectionAction n → ℝ) :
    letI := gradEstMeasurableSpace history B
    Measurable (fun samples : Fin (mwSteps n B) → GradEstOmega history B =>
      F (mwStepAction tbl γ history a B actionOf samples h)) := by
  letI := gradEstMeasurableSpace history B
  have hrew : (fun samples : Fin (mwSteps n B) → GradEstOmega history B =>
      F (mwStepAction tbl γ history a B actionOf samples h)) =
      fun samples => ∑ y ∈ roundedGrid n B,
        if mwStepRoundedQ tbl γ history a B actionOf samples h = y then F (actionOf y) else 0 := by
    ext samples
    have hmem : mwStepRoundedQ tbl γ history a B actionOf samples h ∈ roundedGrid n B :=
      mwRoundVecQ_mem_grid (mwStepProb_mem_simplex tbl γ history a B actionOf samples h)
    simp [mwStepAction, hmem]
  rw [hrew]
  refine Finset.measurable_sum _ fun y _ => ?_
  exact Measurable.ite (measurableSet_mwStepRoundedQ_eq tbl γ history a B actionOf h y)
    measurable_const measurable_const

private lemma integrable_comp_mwChosenAction {n : ℕ} (tbl : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ) (hB : 0 < B)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (F : SelectionAction n → ℝ) :
    letI := mwSampleMeasurableSpace history B
    Integrable (fun sample => F (mwChosenAction tbl γ history a B actionOf sample))
      (mwSampleMeasure history a B hB) := by
  letI := mwSampleMeasurableSpace history B
  letI := gradEstMeasurableSpace history B
  haveI := isProb_mwSample history a B hB
  by_cases hV : 0 < maxOfferedWeight history a
  · have hrew : (fun sample : MWSampleOmega history B =>
        F (mwChosenAction tbl γ history a B actionOf sample)) =
        fun sample => ∑ h : Fin (mwSteps n B), ∑ y ∈ roundedGrid n B,
          if sample.2 = h ∧ mwStepRoundedQ tbl γ history a B actionOf sample.1 h = y
          then F (actionOf y) else 0 := by
      ext sample
      have hmem : mwStepRoundedQ tbl γ history a B actionOf sample.1 sample.2 ∈ roundedGrid n B :=
        mwRoundVecQ_mem_grid (mwStepProb_mem_simplex tbl γ history a B actionOf sample.1 sample.2)
      simp only [mwChosenAction, hV, ↓reduceIte, mwStepAction]
      rw [Finset.sum_eq_single sample.2]
      · rw [Finset.sum_eq_single (mwStepRoundedQ tbl γ history a B actionOf sample.1 sample.2)]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · intro hnot; exact absurd hmem hnot
      · intro h _ hh
        refine Finset.sum_eq_zero fun y _ => ?_; simp [Ne.symm hh]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hrew]
    refine integrable_finset_sum _ fun h _ => integrable_finset_sum _ fun y _ => ?_
    have hset : MeasurableSet {sample : MWSampleOmega history B |
        sample.2 = h ∧ mwStepRoundedQ tbl γ history a B actionOf sample.1 h = y} :=
      (measurable_snd (measurableSet_singleton h)).inter
        (measurable_fst (measurableSet_mwStepRoundedQ_eq tbl γ history a B actionOf h y))
    refine Integrable.of_bound
      (Measurable.ite hset measurable_const measurable_const).aestronglyMeasurable
      |F (actionOf y)| (Filter.Eventually.of_forall fun sample => ?_)
    dsimp; split_ifs <;> simp
  · simp only [mwChosenAction, hV, ↓reduceIte]
    exact integrable_const _

private lemma integrable_of_measurable_bounded_pi {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ)
    (f : (Fin (mwSteps n B) → GradEstOmega history B) → ℝ) (M : ℝ)
    (hf : letI := gradEstMeasurableSpace history B; Measurable f)
    (hb : ∀ s, |f s| ≤ M) :
    letI := gradEstMeasurableSpace history B
    Integrable f (Measure.pi (fun _ : Fin (mwSteps n B) => gradEstMeasure history a B)) := by
  letI := gradEstMeasurableSpace history B
  haveI := isProb_gradEst history a B
  exact Integrable.of_bound hf.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun s => by simpa [Real.norm_eq_abs] using hb s)

private lemma integrable_of_measurable_bounded_step {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ)
    (g : GradEstOmega history B → ℝ) (M : ℝ)
    (hg : letI := gradEstMeasurableSpace history B; Measurable g)
    (hb : ∀ s, |g s| ≤ M) :
    letI := gradEstMeasurableSpace history B
    Integrable g (gradEstMeasure history a B) := by
  letI := gradEstMeasurableSpace history B
  haveI := isProb_gradEst history a B
  exact Integrable.of_bound hg.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun s => by simpa [Real.norm_eq_abs] using hb s)

/-! ## 5. Product-measure factorization at coordinate `h` -/

private lemma integral_indep_mul_coord {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ)
    (h : Fin (mwSteps n B))
    (f : (Fin (mwSteps n B) → GradEstOmega history B) → ℝ)
    (g : GradEstOmega history B → ℝ)
    (Mf Mg : ℝ)
    (_hf : letI := gradEstMeasurableSpace history B; Measurable f)
    (hg : letI := gradEstMeasurableSpace history B; Measurable g)
    (_hfb : ∀ s, |f s| ≤ Mf) (hgb : ∀ s, |g s| ≤ Mg)
    (hindep : ∀ samples s, f (Function.update samples h s) = f samples) :
    letI := gradEstMeasurableSpace history B
    let ν := Measure.pi (fun _ : Fin (mwSteps n B) => gradEstMeasure history a B)
    (∫ samples, f samples * g (samples h) ∂ν) =
      (∫ samples, f samples ∂ν) * (∫ s, g s ∂(gradEstMeasure history a B)) := by
  letI := gradEstMeasurableSpace history B
  haveI := isProb_gradEst history a B
  let Ω := GradEstOmega history B
  let μ₀ := gradEstMeasure history a B
  let T := mwSteps n B
  let ν := Measure.pi (fun _ : Fin T => μ₀)
  let p : Fin T → Prop := fun k => k = h
  letI : Fintype (Subtype p) := Subtype.fintype p
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin T => Ω) p
  have hmp : MeasurePreserving e ν
      ((Measure.pi (fun _ : Subtype p => μ₀)).prod
        (Measure.pi (fun _ : {k : Fin T // ¬ p k} => μ₀))) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Fin T => μ₀) p
  let s0 : Ω := (0, (⟨0, Nat.succ_pos _⟩, fun _ =>
    Classical.choice (by
      haveI := isProb_replayStep history
      exact Measure.nonempty_of_neZero (replayStepMeasure history))))
  let fRest : ({k : Fin T // ¬ p k} → Ω) → ℝ := fun r => f (e.symm (fun _ => s0, r))
  have hf_eq : ∀ q : (Subtype p → Ω) × ({k : Fin T // ¬ p k} → Ω),
      f (e.symm q) = fRest q.2 := by
    intro ⟨a1, r⟩
    have hupd : Function.update (e.symm (fun _ => s0, r)) h (a1 ⟨h, rfl⟩) = e.symm (a1, r) := by
      funext k
      by_cases hk : k = h
      · subst hk
        rw [Function.update_self]
        simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, p]
      · simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, p, hk]
    rw [← hupd, hindep]
  have hstep1 : ∀ (g' : Ω → ℝ), Measurable g' → (∀ s, |g' s| ≤ max Mg 1) →
      (∫ samples, f samples * g' (samples h) ∂ν) =
        (∫ r, fRest r ∂Measure.pi (fun _ : {k : Fin T // ¬ p k} => μ₀)) *
          (∫ s, g' s ∂μ₀) := by
    intro g' hg' hgb'
    have heq_int : (∫ samples, f samples * g' (samples h) ∂ν) =
        ∫ q, g' (q.1 ⟨h, rfl⟩) * fRest q.2
          ∂((Measure.pi (fun _ : Subtype p => μ₀)).prod
            (Measure.pi (fun _ : {k : Fin T // ¬ p k} => μ₀))) := by
      rw [← hmp.integral_comp']
      refine integral_congr_ae (Filter.Eventually.of_forall fun samples => ?_)
      have h1 : f (e.symm (e samples)) = fRest (e samples).2 := hf_eq (e samples)
      have h2 : (e samples).1 ⟨h, rfl⟩ = samples h := rfl
      dsimp only
      rw [mul_comm, h2, ← h1]
      simp
    rw [heq_int]
    have hpm := integral_prod_mul
      (μ := Measure.pi (fun _ : Subtype p => μ₀))
      (ν := Measure.pi (fun _ : {k : Fin T // ¬ p k} => μ₀))
      (f := fun a1 : Subtype p → Ω => g' (a1 ⟨h, rfl⟩)) (g := fRest)
    rw [hpm]
    have hcard : (∫ a1, g' (a1 ⟨h, rfl⟩) ∂Measure.pi (fun _ : Subtype p => μ₀)) =
        ∫ s, g' s ∂μ₀ := by
      have hmp_eval := measurePreserving_eval (fun _ : Subtype p => μ₀) (⟨h, rfl⟩ : Subtype p)
      have heval : Measurable (Function.eval (⟨h, rfl⟩ : Subtype p) : (Subtype p → Ω) → Ω) :=
        measurable_pi_apply _
      have hgas : AEStronglyMeasurable g' (Measure.map (Function.eval (⟨h, rfl⟩ : Subtype p))
          (Measure.pi (fun _ : Subtype p => μ₀))) := by
        rw [hmp_eval.map_eq]; exact hg'.aestronglyMeasurable
      have him := (integral_map heval.aemeasurable hgas).symm
      rwa [hmp_eval.map_eq] at him
    rw [hcard, mul_comm]
  have h1 := hstep1 g hg (fun s => le_trans (hgb s) (le_max_left _ _))
  have h2 := hstep1 (fun _ => 1) measurable_const (fun _ => by simp)
  have h2' : (∫ samples, f samples ∂ν) =
      ∫ r, fRest r ∂Measure.pi (fun _ : {k : Fin T // ¬ p k} => μ₀) := by
    simpa [probReal_univ] using h2
  dsimp only
  rw [h1, ← h2']

/-! ## 6. Main theorem -/

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_e_payoff_bound (h_clm_e_q_bounds : S_clm_e_q_bounds) (h_clm_e_grad_est : S_clm_e_grad_est) (h_clm_e_log_ineq : S_clm_e_log_ineq) (h_cit_ahk12 : S_cit_ahk12) (h_clm_v1 : S_clm_v1) : S_clm_e_payoff_bound := by
  intro n history a ε hε actionOf hact p hp s hs
  dsimp only
  let B : ℕ := mwArrivalB history ε
  have hB : 0 < B := mwArrivalB_pos history hε
  have hB1 : 1 ≤ B := hB
  have hBr : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  letI := mwSampleMeasurableSpace history B
  letI := gradEstMeasurableSpace history B
  let μ := mwArrivalSampleMeasure history a ε hε
  let xi := mwArrivalChosenAction paperCostTable appEGamma history a ε actionOf
  haveI := isProb_gradEst history a B
  haveI := isProb_mwSample history a B hB
  -- Case 1: V = 0
  by_cases hV : 0 < maxOfferedWeight history a
  · -- Case 2: V > 0
    have hγ0 : (0 : ℝ) ≤ appEGamma := by norm_num [appEGamma, appEGammaQ]
    have hγ1 : appEGamma ≤ (1 : ℝ) := by norm_num [appEGamma, appEGammaQ]
    have hP_int : Integrable
        (fun sample => rowGamePayoffWith paperCostTable appEGamma history a (xi sample)
          (fun i => p (some i)) s) μ :=
      integrable_comp_mwChosenAction paperCostTable appEGamma history a B hB actionOf
        (fun ξ => rowGamePayoffWith paperCostTable appEGamma history a ξ (fun i => p (some i)) s)
    have hQ_int : Integrable
        (fun sample => appEQGamePayoff paperCostTable history a (xi sample) p) μ :=
      integrable_comp_mwChosenAction paperCostTable appEGamma history a B hB actionOf
        (fun ξ => appEQGamePayoff paperCostTable history a ξ p)
    -- First inequality: E[P] ≥ E[Q]
    have hPQ : (∫ sample, rowGamePayoffWith paperCostTable appEGamma history a (xi sample)
        (fun i => p (some i)) s ∂μ) ≥
        ∫ sample, appEQGamePayoff paperCostTable history a (xi sample) p ∂μ :=
      integral_mono hQ_int hP_int fun sample =>
        (h_clm_e_q_bounds.1 n history a (xi sample) p hp).2 s hs
    refine ⟨hPQ, ?_⟩
    -- Second inequality: E[Q] ≥ -6 * V / B
    let T : ℕ := mwSteps n B
    let H : ℕ := gradEstH n
    let L : ℕ := gradEstL n B
    let C : ℕ := gradEstC n B
    let η : ℝ := mwEta n B
    let ν₀ := gradEstMeasure history a B
    let ν := Measure.pi (fun _ : Fin T => ν₀)
    have hTpos : 0 < T := mwSteps_pos n B hB
    have hTr : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hTpos
    have hηpos : 0 < η := mwEta_pos n B hB
    let ph := mwStepProb paperCostTable appEGamma history a B actionOf
    let yQ := mwStepRoundedQ paperCostTable appEGamma history a B actionOf
    let yR := mwStepRounded paperCostTable appEGamma history a B actionOf
    let ξh := mwStepAction paperCostTable appEGamma history a B actionOf
    let g_hath := mwStepGradEst paperCostTable appEGamma history a B actionOf
    let gh := fun (samples : Fin T → GradEstOmega history B) (h : Fin T) =>
      exactGrad paperCostTable appEGamma history a (ξh samples h)
    let M : ℝ := 4 * (2 : ℝ) ^ L
    have hMnn : 0 ≤ M := by positivity
    -- Measurability and bounds
    have hph_mem : ∀ samples h v, ph samples h v ∈ Set.Icc (0 : ℝ) 1 := by
      intro samples h v
      have hsimp := mwStepProb_mem_simplex paperCostTable appEGamma history a B actionOf samples h
      refine ⟨hsimp.1 v, ?_⟩
      have hle := Finset.single_le_sum (fun u _ => hsimp.1 u) (Finset.mem_univ v)
      linarith [hsimp.2]
    have hg_hat_bd : ∀ samples h v, |g_hath samples h v| ≤ M := fun samples h v =>
      abs_gradEstimator_le h_clm_v1 hγ0 hγ1 history a (ξh samples h) hV B (samples h) v
    have hgh_bd : ∀ samples h v, |gh samples h v| ≤ 1 := fun samples h v =>
      (h_clm_e_grad_est paperCostTable h_clm_v1 appEGamma hγ0 hγ1 n history a
        (ξh samples h) hV).1.1 v
    have hgh_none : ∀ samples h, gh samples h none = 0 := fun samples h =>
      (h_clm_e_grad_est paperCostTable h_clm_v1 appEGamma hγ0 hγ1 n history a
        (ξh samples h) hV).1.2
    have hp_mem : ∀ v, p v ∈ Set.Icc (0 : ℝ) 1 := fun v =>
      ⟨hp.1 v, by linarith [Finset.single_le_sum (fun u _ => hp.1 u) (Finset.mem_univ v), hp.2]⟩
    have hph_meas : ∀ h v, Measurable (fun samples => ph samples h v) := fun h v =>
      measurable_mwStepProb paperCostTable appEGamma history a B actionOf h v
    have hgh_meas : ∀ h v, Measurable (fun samples => gh samples h v) := fun h v =>
      measurable_comp_mwStepAction paperCostTable appEGamma history a B actionOf h
        (fun ξ => exactGrad paperCostTable appEGamma history a ξ v)
    have hg_hat_meas : ∀ h v, Measurable (fun samples => g_hath samples h v) := by
      intro h v
      have hrew : (fun samples => g_hath samples h v) =
          fun samples => ∑ y ∈ roundedGrid n B,
            if yQ samples h = y
            then gradEstimator paperCostTable appEGamma history a (actionOf y) B (samples h) v
            else 0 := by
        ext samples
        have hmem : yQ samples h ∈ roundedGrid n B :=
          mwRoundVecQ_mem_grid (mwStepProb_mem_simplex paperCostTable appEGamma history a B actionOf samples h)
        simp [g_hath, mwStepGradEst, mwStepAction, yQ, hmem]
      rw [hrew]
      refine Finset.measurable_sum _ fun y _ => ?_
      exact Measurable.ite (measurableSet_mwStepRoundedQ_eq paperCostTable appEGamma history a B actionOf h y)
        ((measurable_gradEstimator paperCostTable appEGamma history a (actionOf y) B v).comp
          (measurable_pi_apply h))
        measurable_const
    -- 1. Pointwise AHK12 regret bound
    have hahk : ∀ samples : Fin T → GradEstOmega history B,
        (∑ h : Fin T, ∑ v : Option (Fin n), g_hath samples h v * (ph samples h v - p v)) ≤
          Real.log ((n : ℝ) + 1) / η +
            η * (∑ h : Fin T, ∑ v : Option (Fin n), (ph samples h v + p v) * g_hath samples h v ^ 2) := by
      intro samples
      let e := optEquivFin n
      have hres := h_cit_ahk12 n T η
        (fun h j => g_hath samples h (e.symm j))
        (fun k j => mwWeightsAt paperCostTable appEGamma history a B actionOf samples k.val (e.symm j))
        (fun h j => ph samples h (e.symm j))
        (fun _ => rfl)
        (fun h j => by
          change mwNormalize (mwWeightsAt paperCostTable appEGamma history a B actionOf samples h.val)
            (e.symm j) = _
          dsimp [mwNormalize]
          congr 1
          exact (Equiv.sum_comp e.symm (fun v =>
            mwWeightsAt paperCostTable appEGamma history a B actionOf samples h.val v)).symm)
        (fun h j => by
          change mwWeightsAt paperCostTable appEGamma history a B actionOf samples (h.val + 1) (e.symm j) = _
          dsimp only [mwWeightsAt]
          rw [dif_pos h.isLt]
          rfl)
        hηpos
        (fun h j => by
          nlinarith [sq_nonneg (η * g_hath samples h (e.symm j) - 1 / 2)])
        h_clm_e_log_ineq
        (fun j => p (e.symm j))
        (fun j => hp.1 (e.symm j))
        (by rw [Equiv.sum_comp e.symm p]; exact hp.2)
      have hlhs : (∑ h : Fin T, ∑ j : Fin (n + 1),
          g_hath samples h (e.symm j) * (ph samples h (e.symm j) - p (e.symm j))) =
          ∑ h : Fin T, ∑ v : Option (Fin n), g_hath samples h v * (ph samples h v - p v) :=
        Finset.sum_congr rfl fun h _ =>
          Equiv.sum_comp e.symm (fun v => g_hath samples h v * (ph samples h v - p v))
      have hrhs : (∑ h : Fin T, ∑ j : Fin (n + 1),
          (ph samples h (e.symm j) + p (e.symm j)) * g_hath samples h (e.symm j) ^ 2) =
          ∑ h : Fin T, ∑ v : Option (Fin n), (ph samples h v + p v) * g_hath samples h v ^ 2 :=
        Finset.sum_congr rfl fun h _ =>
          Equiv.sum_comp e.symm (fun v => (ph samples h v + p v) * g_hath samples h v ^ 2)
      rwa [hlhs, hrhs] at hres
    -- 2. Expected bias bound: for each h, E[∑_v (g_h v - g_hat_h v) * (p_h v - p v)] ≤ 2 / B
    have hbias : ∀ h : Fin T,
        (∫ samples, ∑ v : Option (Fin n), (gh samples h v - g_hath samples h v) * (ph samples h v - p v) ∂ν) ≤
          2 / (B : ℝ) := by
      intro h
      rw [integral_finset_sum _ fun v _ =>
        integrable_of_measurable_bounded_pi history a B _ ((1 + M) * 1)
          (((hgh_meas h v).sub (hg_hat_meas h v)).mul ((hph_meas h v).sub measurable_const))
          (fun samples => by
            have h1 := hgh_bd samples h v
            have h2 := hg_hat_bd samples h v
            have h3 := hph_mem samples h v
            have h4 := hp_mem v
            rw [abs_mul]
            have ha : |gh samples h v - g_hath samples h v| ≤ 1 + M := by
              have := abs_sub (gh samples h v) (g_hath samples h v); linarith
            have hb' : |ph samples h v - p v| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
            nlinarith [abs_nonneg (gh samples h v - g_hath samples h v)])]
      have hterm : ∀ v : Option (Fin n),
          (∫ samples, (gh samples h v - g_hath samples h v) * (ph samples h v - p v) ∂ν) ≤
            (1 / (B : ℝ)) * ∫ samples, |ph samples h v - p v| ∂ν := by
        intro v
        have hrew : (fun samples => (gh samples h v - g_hath samples h v) * (ph samples h v - p v)) =
            fun samples => ∑ y ∈ roundedGrid n B,
              (if yQ samples h = y then ph samples h v - p v else 0) *
              (exactGrad paperCostTable appEGamma history a (actionOf y) v -
                gradEstimator paperCostTable appEGamma history a (actionOf y) B (samples h) v) := by
          ext samples
          have hmem : yQ samples h ∈ roundedGrid n B :=
            mwRoundVecQ_mem_grid (mwStepProb_mem_simplex paperCostTable appEGamma history a B actionOf samples h)
          rw [Finset.sum_eq_single (yQ samples h)]
          · simp [gh, g_hath, mwStepGradEst, ξh, mwStepAction, yQ]; ring
          · intro y _ hy; simp [Ne.symm hy]
          · intro hnot; exact absurd hmem hnot
        have hy_int : ∀ y ∈ roundedGrid n B,
            Integrable (fun samples =>
              (if yQ samples h = y then ph samples h v - p v else 0) *
              (exactGrad paperCostTable appEGamma history a (actionOf y) v -
                gradEstimator paperCostTable appEGamma history a (actionOf y) B (samples h) v)) ν :=
          fun y _ => integrable_of_measurable_bounded_pi history a B _ (1 * (1 + M))
            ((Measurable.ite (measurableSet_mwStepRoundedQ_eq paperCostTable appEGamma history a B actionOf h y)
              ((hph_meas h v).sub measurable_const) measurable_const).mul
              (measurable_const.sub
                ((measurable_gradEstimator paperCostTable appEGamma history a (actionOf y) B v).comp
                  (measurable_pi_apply h))))
            (fun samples => by
              rw [abs_mul]
              have h1 : |if yQ samples h = y then ph samples h v - p v else 0| ≤ 1 := by
                split_ifs
                · rw [abs_le]; constructor <;> linarith [(hph_mem samples h v).1, (hph_mem samples h v).2, (hp_mem v).1, (hp_mem v).2]
                · simp
              have h2 : |exactGrad paperCostTable appEGamma history a (actionOf y) v -
                  gradEstimator paperCostTable appEGamma history a (actionOf y) B (samples h) v| ≤ 1 + M := by
                have := abs_sub (exactGrad paperCostTable appEGamma history a (actionOf y) v)
                  (gradEstimator paperCostTable appEGamma history a (actionOf y) B (samples h) v)
                have hgb := (h_clm_e_grad_est paperCostTable h_clm_v1 appEGamma hγ0 hγ1 n history a
                  (actionOf y) hV).1.1 v
                have heb := abs_gradEstimator_le h_clm_v1 hγ0 hγ1 history a (actionOf y) hV B (samples h) v
                linarith
              exact mul_le_mul h1 h2 (abs_nonneg _) zero_le_one)
        rw [hrew, integral_finset_sum _ hy_int]
        have hy_step : ∀ y ∈ roundedGrid n B,
            (∫ samples, (if yQ samples h = y then ph samples h v - p v else 0) *
              (exactGrad paperCostTable appEGamma history a (actionOf y) v -
                gradEstimator paperCostTable appEGamma history a (actionOf y) B (samples h) v) ∂ν) ≤
              (1 / (B : ℝ)) * ∫ samples, (if yQ samples h = y then |ph samples h v - p v| else 0) ∂ν := by
          intro y _
          have hfac := integral_indep_mul_coord history a B h
            (fun samples => if yQ samples h = y then ph samples h v - p v else 0)
            (fun s => exactGrad paperCostTable appEGamma history a (actionOf y) v -
              gradEstimator paperCostTable appEGamma history a (actionOf y) B s v)
            1 (1 + M)
            (Measurable.ite (measurableSet_mwStepRoundedQ_eq paperCostTable appEGamma history a B actionOf h y)
              ((hph_meas h v).sub measurable_const) measurable_const)
            (measurable_const.sub (measurable_gradEstimator paperCostTable appEGamma history a (actionOf y) B v))
            (fun samples => by
              dsimp only
              split_ifs
              · rw [abs_le]; constructor <;> linarith [(hph_mem samples h v).1, (hph_mem samples h v).2, (hp_mem v).1, (hp_mem v).2]
              · simp)
            (fun s => by
              have := abs_sub (exactGrad paperCostTable appEGamma history a (actionOf y) v)
                (gradEstimator paperCostTable appEGamma history a (actionOf y) B s v)
              have hgb := (h_clm_e_grad_est paperCostTable h_clm_v1 appEGamma hγ0 hγ1 n history a
                (actionOf y) hV).1.1 v
              have heb := abs_gradEstimator_le h_clm_v1 hγ0 hγ1 history a (actionOf y) hV B s v
              linarith)
            (fun samples s => by
              have hw_eq := mwWeightsAt_update_eq paperCostTable appEGamma history a B actionOf samples h s
              simp [yQ, mwStepRoundedQ, ph, mwStepProb, hw_eq])
          rw [hfac]
          have hbias_y : |∫ s, (exactGrad paperCostTable appEGamma history a (actionOf y) v -
              gradEstimator paperCostTable appEGamma history a (actionOf y) B s v) ∂ν₀| ≤ 1 / (B : ℝ) := by
            rw [integral_sub (integrable_const _)
              (integrable_of_measurable_bounded_step history a B _ M
                (measurable_gradEstimator paperCostTable appEGamma history a (actionOf y) B v)
                (fun s => abs_gradEstimator_le h_clm_v1 hγ0 hγ1 history a (actionOf y) hV B s v))]
            rw [integral_const, probReal_univ, smul_eq_mul, one_mul, abs_sub_comm]
            exact ((h_clm_e_grad_est paperCostTable h_clm_v1 appEGamma hγ0 hγ1 n history a
              (actionOf y) hV).2.2 B hB1).1 v |>.1
          have hnorm_le : |∫ samples, (if yQ samples h = y then ph samples h v - p v else 0) ∂ν| ≤
              ∫ samples, (if yQ samples h = y then |ph samples h v - p v| else 0) ∂ν := by
            calc |∫ samples, (if yQ samples h = y then ph samples h v - p v else 0) ∂ν|
                ≤ ∫ samples, |if yQ samples h = y then ph samples h v - p v else 0| ∂ν :=
                  abs_integral_le_integral_abs
              _ = ∫ samples, (if yQ samples h = y then |ph samples h v - p v| else 0) ∂ν := by
                  refine integral_congr_ae (Filter.Eventually.of_forall fun samples => ?_)
                  by_cases hy : yQ samples h = y <;> simp [hy]
          calc _ ≤ |∫ samples, (if yQ samples h = y then ph samples h v - p v else 0) ∂ν| *
                |∫ s, (exactGrad paperCostTable appEGamma history a (actionOf y) v -
                  gradEstimator paperCostTable appEGamma history a (actionOf y) B s v) ∂ν₀| := by
                rw [← abs_mul]; exact le_abs_self _
            _ ≤ (∫ samples, (if yQ samples h = y then |ph samples h v - p v| else 0) ∂ν) *
                (1 / (B : ℝ)) :=
                mul_le_mul hnorm_le hbias_y (abs_nonneg _)
                  (integral_nonneg fun samples => by split_ifs <;> positivity)
            _ = _ := mul_comm _ _
        calc ∑ y ∈ roundedGrid n B, _
            ≤ ∑ y ∈ roundedGrid n B, (1 / (B : ℝ)) *
                ∫ samples, (if yQ samples h = y then |ph samples h v - p v| else 0) ∂ν :=
              Finset.sum_le_sum hy_step
          _ = (1 / (B : ℝ)) * ∑ y ∈ roundedGrid n B,
                ∫ samples, (if yQ samples h = y then |ph samples h v - p v| else 0) ∂ν :=
              (Finset.mul_sum ..).symm
          _ = (1 / (B : ℝ)) * ∫ samples, |ph samples h v - p v| ∂ν := by
              congr 1
              have hsum_int : ∀ y ∈ roundedGrid n B,
                  Integrable (fun samples => if yQ samples h = y then |ph samples h v - p v| else 0) ν :=
                fun y _ => integrable_of_measurable_bounded_pi history a B _ 1
                  (Measurable.ite (measurableSet_mwStepRoundedQ_eq paperCostTable appEGamma history a B actionOf h y)
                    ((hph_meas h v).sub measurable_const).abs measurable_const)
                  (fun samples => by
                    by_cases hy : yQ samples h = y
                    · simp only [hy, ↓reduceIte, abs_abs, abs_le]
                      constructor <;> linarith [(hph_mem samples h v).1, (hph_mem samples h v).2, (hp_mem v).1, (hp_mem v).2]
                    · simp [hy])
              rw [← integral_finset_sum _ hsum_int]
              refine integral_congr_ae (Filter.Eventually.of_forall fun samples => ?_)
              have hmem : yQ samples h ∈ roundedGrid n B :=
                mwRoundVecQ_mem_grid (mwStepProb_mem_simplex paperCostTable appEGamma history a B actionOf samples h)
              exact Finset.sum_eq_single (yQ samples h) (fun y _ hy => if_neg (Ne.symm hy))
                (fun hnot => absurd hmem hnot) |>.trans (if_pos rfl)
      calc ∑ v : Option (Fin n), _
          ≤ ∑ v : Option (Fin n), (1 / (B : ℝ)) * ∫ samples, |ph samples h v - p v| ∂ν :=
            Finset.sum_le_sum fun v _ => hterm v
        _ = (1 / (B : ℝ)) * ∫ samples, ∑ v : Option (Fin n), |ph samples h v - p v| ∂ν := by
            rw [← Finset.mul_sum, integral_finset_sum _ fun v _ =>
              integrable_of_measurable_bounded_pi history a B _ 1
                ((hph_meas h v).sub measurable_const).abs
                (fun samples => by
                  rw [abs_abs, abs_le]; constructor <;> linarith [(hph_mem samples h v).1, (hph_mem samples h v).2, (hp_mem v).1, (hp_mem v).2])]
        _ ≤ (1 / (B : ℝ)) * ∫ _samples, (2 : ℝ) ∂ν := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine integral_mono
              (integrable_finset_sum _ fun v _ =>
                integrable_of_measurable_bounded_pi history a B _ 1
                  ((hph_meas h v).sub measurable_const).abs
                  (fun samples => by
                    rw [abs_abs, abs_le]; constructor <;> linarith [(hph_mem samples h v).1, (hph_mem samples h v).2, (hp_mem v).1, (hp_mem v).2]))
              (integrable_const 2) fun samples => ?_
            have hsum_ph := (mwStepProb_mem_simplex paperCostTable appEGamma history a B actionOf samples h).2
            calc ∑ v : Option (Fin n), |ph samples h v - p v|
                ≤ ∑ v : Option (Fin n), (ph samples h v + p v) :=
                  Finset.sum_le_sum fun v _ => by
                    rw [abs_le]; constructor <;> linarith [(hph_mem samples h v).1, (hp_mem v).1]
              _ = 2 := by rw [Finset.sum_add_distrib, hsum_ph, hp.2]; norm_num
        _ = 2 / (B : ℝ) := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
    -- 3. Expected second-moment bound: for each h, E[∑_v (p_h v + p v) * g_hat_h v ^ 2] ≤ 2 * C
    have hvar : ∀ h : Fin T,
        (∫ samples, ∑ v : Option (Fin n), (ph samples h v + p v) * g_hath samples h v ^ 2 ∂ν) ≤
          2 * (C : ℝ) := by
      intro h
      rw [integral_finset_sum _ fun v _ =>
        integrable_of_measurable_bounded_pi history a B _ (2 * M ^ 2)
          (((hph_meas h v).add measurable_const).mul ((hg_hat_meas h v).pow_const 2))
          (fun samples => by
            have h1 := hph_mem samples h v
            have h2 := hp_mem v
            have h3 := hg_hat_bd samples h v
            rw [abs_of_nonneg (mul_nonneg (by linarith [h1.1, h2.1]) (sq_nonneg _))]
            have hsq : g_hath samples h v ^ 2 ≤ M ^ 2 := by
              rw [← sq_abs (g_hath samples h v)]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
            nlinarith [h1.2, h2.2, sq_nonneg (g_hath samples h v)])]
      have hterm : ∀ v : Option (Fin n),
          (∫ samples, (ph samples h v + p v) * g_hath samples h v ^ 2 ∂ν) ≤
            (C : ℝ) * ∫ samples, (ph samples h v + p v) ∂ν := by
        intro v
        have hrew : (fun samples => (ph samples h v + p v) * g_hath samples h v ^ 2) =
            fun samples => ∑ y ∈ roundedGrid n B,
              (if yQ samples h = y then ph samples h v + p v else 0) *
              gradEstimator paperCostTable appEGamma history a (actionOf y) B (samples h) v ^ 2 := by
          ext samples
          have hmem : yQ samples h ∈ roundedGrid n B :=
            mwRoundVecQ_mem_grid (mwStepProb_mem_simplex paperCostTable appEGamma history a B actionOf samples h)
          rw [Finset.sum_eq_single (yQ samples h)]
          · simp [g_hath, mwStepGradEst, mwStepAction, yQ]
          · intro y _ hy; simp [Ne.symm hy]
          · intro hnot; exact absurd hmem hnot
        have hy_int : ∀ y ∈ roundedGrid n B,
            Integrable (fun samples =>
              (if yQ samples h = y then ph samples h v + p v else 0) *
              gradEstimator paperCostTable appEGamma history a (actionOf y) B (samples h) v ^ 2) ν :=
          fun y _ => integrable_of_measurable_bounded_pi history a B _ (2 * M ^ 2)
            ((Measurable.ite (measurableSet_mwStepRoundedQ_eq paperCostTable appEGamma history a B actionOf h y)
              ((hph_meas h v).add measurable_const) measurable_const).mul
              (((measurable_gradEstimator paperCostTable appEGamma history a (actionOf y) B v).comp
                (measurable_pi_apply h)).pow_const 2))
            (fun samples => by
              have h1 : 0 ≤ (if yQ samples h = y then ph samples h v + p v else 0) ∧
                  (if yQ samples h = y then ph samples h v + p v else 0) ≤ 2 := by
                split_ifs
                · exact ⟨by linarith [(hph_mem samples h v).1, (hp_mem v).1],
                    by linarith [(hph_mem samples h v).2, (hp_mem v).2]⟩
                · norm_num
              have h3 := abs_gradEstimator_le h_clm_v1 hγ0 hγ1 history a (actionOf y) hV B (samples h) v
              have hsq : gradEstimator paperCostTable appEGamma history a (actionOf y) B (samples h) v ^ 2 ≤ M ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
              rw [abs_of_nonneg (mul_nonneg h1.1 (sq_nonneg _))]
              exact mul_le_mul h1.2 hsq (sq_nonneg _) (by norm_num))
        rw [hrew, integral_finset_sum _ hy_int]
        have hy_step : ∀ y ∈ roundedGrid n B,
            (∫ samples, (if yQ samples h = y then ph samples h v + p v else 0) *
              gradEstimator paperCostTable appEGamma history a (actionOf y) B (samples h) v ^ 2 ∂ν) ≤
              (C : ℝ) * ∫ samples, (if yQ samples h = y then ph samples h v + p v else 0) ∂ν := by
          intro y _
          have hfac := integral_indep_mul_coord history a B h
            (fun samples => if yQ samples h = y then ph samples h v + p v else 0)
            (fun s => gradEstimator paperCostTable appEGamma history a (actionOf y) B s v ^ 2)
            2 (M ^ 2)
            (Measurable.ite (measurableSet_mwStepRoundedQ_eq paperCostTable appEGamma history a B actionOf h y)
              ((hph_meas h v).add measurable_const) measurable_const)
            ((measurable_gradEstimator paperCostTable appEGamma history a (actionOf y) B v).pow_const 2)
            (fun samples => by
              dsimp only
              split_ifs
              · rw [abs_of_nonneg (by linarith [(hph_mem samples h v).1, (hp_mem v).1])]
                linarith [(hph_mem samples h v).2, (hp_mem v).2]
              · simp)
            (fun s => by
              dsimp only
              have h3 := abs_gradEstimator_le h_clm_v1 hγ0 hγ1 history a (actionOf y) hV B s v
              rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) h3 2)
            (fun samples s => by
              have hw_eq := mwWeightsAt_update_eq paperCostTable appEGamma history a B actionOf samples h s
              simp [yQ, mwStepRoundedQ, ph, mwStepProb, hw_eq])
          rw [hfac]
          have hvar_y : (∫ s, gradEstimator paperCostTable appEGamma history a (actionOf y) B s v ^ 2 ∂ν₀) ≤
              (C : ℝ) := by
            have h3 := ((h_clm_e_grad_est paperCostTable h_clm_v1 appEGamma hγ0 hγ1 n history a
              (actionOf y) hV).2.2 B hB1).1 v |>.2
            have hCeq : 16 * (gradEstH n : ℝ) * ((gradEstL n B : ℝ) + 1) = (C : ℝ) := by
              simp [C, gradEstC]
            linarith
          calc _ ≤ (∫ samples, (if yQ samples h = y then ph samples h v + p v else 0) ∂ν) * (C : ℝ) :=
                mul_le_mul_of_nonneg_left hvar_y
                  (integral_nonneg fun samples => by
                    by_cases hy : yQ samples h = y
                    · simp only [hy, ↓reduceIte]; exact add_nonneg (hph_mem samples h v).1 (hp_mem v).1
                    · simp only [hy, ↓reduceIte]; exact le_rfl)
            _ = _ := mul_comm _ _
        calc ∑ y ∈ roundedGrid n B, _
            ≤ ∑ y ∈ roundedGrid n B, (C : ℝ) *
                ∫ samples, (if yQ samples h = y then ph samples h v + p v else 0) ∂ν :=
              Finset.sum_le_sum hy_step
          _ = (C : ℝ) * ∑ y ∈ roundedGrid n B,
                ∫ samples, (if yQ samples h = y then ph samples h v + p v else 0) ∂ν :=
              (Finset.mul_sum ..).symm
          _ = (C : ℝ) * ∫ samples, (ph samples h v + p v) ∂ν := by
              congr 1
              have hsum_int : ∀ y ∈ roundedGrid n B,
                  Integrable (fun samples => if yQ samples h = y then ph samples h v + p v else 0) ν :=
                fun y _ => integrable_of_measurable_bounded_pi history a B _ 2
                  (Measurable.ite (measurableSet_mwStepRoundedQ_eq paperCostTable appEGamma history a B actionOf h y)
                    ((hph_meas h v).add measurable_const) measurable_const)
                  (fun samples => by
                    by_cases hy : yQ samples h = y
                    · simp only [hy, ↓reduceIte]
                      rw [abs_of_nonneg (by linarith [(hph_mem samples h v).1, (hp_mem v).1])]
                      linarith [(hph_mem samples h v).2, (hp_mem v).2]
                    · simp [hy])
              rw [← integral_finset_sum _ hsum_int]
              refine integral_congr_ae (Filter.Eventually.of_forall fun samples => ?_)
              have hmem : yQ samples h ∈ roundedGrid n B :=
                mwRoundVecQ_mem_grid (mwStepProb_mem_simplex paperCostTable appEGamma history a B actionOf samples h)
              exact Finset.sum_eq_single (yQ samples h) (fun y _ hy => if_neg (Ne.symm hy))
                (fun hnot => absurd hmem hnot) |>.trans (if_pos rfl)
      calc ∑ v : Option (Fin n), _
          ≤ ∑ v : Option (Fin n), (C : ℝ) * ∫ samples, (ph samples h v + p v) ∂ν :=
            Finset.sum_le_sum fun v _ => hterm v
        _ = (C : ℝ) * ∫ samples, ∑ v : Option (Fin n), (ph samples h v + p v) ∂ν := by
            rw [← Finset.mul_sum, integral_finset_sum _ fun v _ =>
              integrable_of_measurable_bounded_pi history a B _ 2
                ((hph_meas h v).add measurable_const)
                (fun samples => by
                  rw [abs_of_nonneg (by linarith [(hph_mem samples h v).1, (hp_mem v).1])]
                  linarith [(hph_mem samples h v).2, (hp_mem v).2])]
        _ = 2 * (C : ℝ) := by
            have hsum2 : ∀ samples, ∑ v : Option (Fin n), (ph samples h v + p v) = 2 := by
              intro samples
              rw [Finset.sum_add_distrib,
                (mwStepProb_mem_simplex paperCostTable appEGamma history a B actionOf samples h).2, hp.2]
              norm_num
            simp_rw [hsum2]
            rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
            ring
    -- 4. Combine pointwise AHK12, bias, variance, rounding error, and Q(ξ_h, y_h) ≥ 0
    have hint_g_hat_diff : ∀ h : Fin T,
        Integrable (fun samples => ∑ v : Option (Fin n), g_hath samples h v * (ph samples h v - p v)) ν :=
      fun h => integrable_finset_sum _ fun v _ =>
        integrable_of_measurable_bounded_pi history a B _ M
          ((hg_hat_meas h v).mul ((hph_meas h v).sub measurable_const))
          (fun samples => by
            rw [abs_mul]
            have h1 := hg_hat_bd samples h v
            have h2 : |ph samples h v - p v| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith [(hph_mem samples h v).1, (hph_mem samples h v).2, (hp_mem v).1, (hp_mem v).2]
            nlinarith [abs_nonneg (g_hath samples h v)])
    have hint_sq : ∀ h : Fin T,
        Integrable (fun samples => ∑ v : Option (Fin n), (ph samples h v + p v) * g_hath samples h v ^ 2) ν :=
      fun h => integrable_finset_sum _ fun v _ =>
        integrable_of_measurable_bounded_pi history a B _ (2 * M ^ 2)
          (((hph_meas h v).add measurable_const).mul ((hg_hat_meas h v).pow_const 2))
          (fun samples => by
            have h1 := hph_mem samples h v
            have h2 := hp_mem v
            have h3 := hg_hat_bd samples h v
            rw [abs_of_nonneg (mul_nonneg (by linarith [h1.1, h2.1]) (sq_nonneg _))]
            have hsq : g_hath samples h v ^ 2 ≤ M ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
            nlinarith [h1.2, h2.2, sq_nonneg (g_hath samples h v)])
    have hint_g_diff : ∀ h : Fin T,
        Integrable (fun samples => ∑ v : Option (Fin n), gh samples h v * (ph samples h v - p v)) ν :=
      fun h => integrable_finset_sum _ fun v _ =>
        integrable_of_measurable_bounded_pi history a B _ 1
          ((hgh_meas h v).mul ((hph_meas h v).sub measurable_const))
          (fun samples => by
            rw [abs_mul]
            have h1 := hgh_bd samples h v
            have h2 : |ph samples h v - p v| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith [(hph_mem samples h v).1, (hph_mem samples h v).2, (hp_mem v).1, (hp_mem v).2]
            nlinarith [abs_nonneg (gh samples h v)])
    have hsum_g_hat_le :
        (∑ h : Fin T, ∫ samples, ∑ v : Option (Fin n), g_hath samples h v * (ph samples h v - p v) ∂ν) ≤
          Real.log ((n : ℝ) + 1) / η + η * (2 * (C : ℝ) * (T : ℝ)) := by
      have h1 : (∫ samples, ∑ h : Fin T, ∑ v : Option (Fin n), g_hath samples h v * (ph samples h v - p v) ∂ν) ≤
          ∫ samples, (Real.log ((n : ℝ) + 1) / η +
            η * ∑ h : Fin T, ∑ v : Option (Fin n), (ph samples h v + p v) * g_hath samples h v ^ 2) ∂ν :=
        integral_mono (integrable_finset_sum _ fun h _ => hint_g_hat_diff h)
          ((integrable_const _).add ((integrable_finset_sum _ fun h _ => hint_sq h).const_mul η))
          hahk
      rw [integral_finset_sum _ fun h _ => hint_g_hat_diff h,
        integral_add (integrable_const _) ((integrable_finset_sum _ fun h _ => hint_sq h).const_mul η),
        integral_const, probReal_univ, smul_eq_mul, one_mul,
        integral_const_mul, integral_finset_sum _ fun h _ => hint_sq h] at h1
      have h2 : ∑ h : Fin T, ∫ samples, ∑ v : Option (Fin n), (ph samples h v + p v) * g_hath samples h v ^ 2 ∂ν ≤
          2 * (C : ℝ) * (T : ℝ) := by
        calc ∑ h : Fin T, _ ≤ ∑ _h : Fin T, (2 * (C : ℝ)) := Finset.sum_le_sum fun h _ => hvar h
          _ = 2 * (C : ℝ) * (T : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      nlinarith
    have hsum_g_le :
        (∑ h : Fin T, ∫ samples, ∑ v : Option (Fin n), gh samples h v * (ph samples h v - p v) ∂ν) ≤
          (H : ℝ) / η + 2 * η * (C : ℝ) * (T : ℝ) + 2 * (T : ℝ) / (B : ℝ) := by
      have hsplit : ∀ h : Fin T,
          (∫ samples, ∑ v : Option (Fin n), gh samples h v * (ph samples h v - p v) ∂ν) =
            (∫ samples, ∑ v : Option (Fin n), g_hath samples h v * (ph samples h v - p v) ∂ν) +
            (∫ samples, ∑ v : Option (Fin n), (gh samples h v - g_hath samples h v) * (ph samples h v - p v) ∂ν) := by
        intro h
        have hdiff_int : Integrable (fun samples => ∑ v : Option (Fin n),
            (gh samples h v - g_hath samples h v) * (ph samples h v - p v)) ν :=
          integrable_finset_sum _ fun v _ =>
            integrable_of_measurable_bounded_pi history a B _ (1 + M)
              (((hgh_meas h v).sub (hg_hat_meas h v)).mul ((hph_meas h v).sub measurable_const))
              (fun samples => by
                rw [abs_mul]
                have h1 := abs_sub (gh samples h v) (g_hath samples h v)
                have h2 : |ph samples h v - p v| ≤ 1 := by
                  rw [abs_le]; constructor <;> linarith [(hph_mem samples h v).1, (hph_mem samples h v).2, (hp_mem v).1, (hp_mem v).2]
                nlinarith [hgh_bd samples h v, hg_hat_bd samples h v, abs_nonneg (gh samples h v - g_hath samples h v)])
        rw [← integral_add (hint_g_hat_diff h) hdiff_int]
        refine integral_congr_ae (Filter.Eventually.of_forall fun samples => ?_)
        dsimp only
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => by ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hsum_bias : ∑ h : Fin T, ∫ samples, ∑ v : Option (Fin n),
          (gh samples h v - g_hath samples h v) * (ph samples h v - p v) ∂ν ≤ 2 * (T : ℝ) / (B : ℝ) := by
        calc ∑ h : Fin T, _ ≤ ∑ _h : Fin T, (2 / (B : ℝ)) := Finset.sum_le_sum fun h _ => hbias h
          _ = 2 * (T : ℝ) / (B : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hlog : Real.log ((n : ℝ) + 1) / η ≤ (H : ℝ) / η :=
        div_le_div_of_nonneg_right (log_succ_le_gradEstH n) hηpos.le
      linarith
    -- Relate Q(ξ_h, p) to -V * (g_h · (p_h - p) + 1/B)
    have hQ_pt : ∀ (samples : Fin T → GradEstOmega history B) (h : Fin T),
        -maxOfferedWeight history a *
          ((∑ v : Option (Fin n), gh samples h v * (ph samples h v - p v)) + 1 / (B : ℝ)) ≤
          appEQGamePayoff paperCostTable history a (ξh samples h) p := by
      intro samples h
      have hsimp := mwStepProb_mem_simplex paperCostTable appEGamma history a B actionOf samples h
      obtain ⟨hynn, hysum⟩ := mwRoundVecQ_simplex hB hsimp
      have hy_simp : yR samples h ∈ stdSimplex ℝ (Option (Fin n)) := by
        refine ⟨fun v => Rat.cast_nonneg.mpr (hynn v), ?_⟩
        have := congrArg (Rat.cast : ℚ → ℝ) hysum
        simpa [yR, mwStepRounded, Rat.cast_sum] using this
      have hQ_nonneg : 0 ≤ appEQGamePayoff paperCostTable history a (ξh samples h) (yR samples h) := by
        refine h_clm_e_q_bounds.2 n history a (yR samples h) (ξh samples h) hy_simp fun i => ?_
        have ho := hact (yQ samples h) hynn hysum i
        exact ⟨fun hd => by
          have h0 : yQ samples h (some i) = 0 := ho.1 (by simpa [ξh, mwStepAction, yQ] using hd)
          show (yQ samples h (some i) : ℝ) = 0
          rw [h0]; norm_num, ho.2⟩
      have hQ_diff : appEQGamePayoff paperCostTable history a (ξh samples h) p -
          appEQGamePayoff paperCostTable history a (ξh samples h) (yR samples h) =
          maxOfferedWeight history a *
            ∑ v : Option (Fin n), (p v - yR samples h v) * gh samples h v := by
        simp only [appEQGamePayoff, qGamePayoff, gh, exactGrad, Finset.mul_sum]
        have hsum :
            (∑ v : Option (Fin n),
              p v * (dominatedPotential paperCostTable history a (ξh samples h) v -
                appEGamma * vertexWeight a v)) -
            (∑ v : Option (Fin n),
              yR samples h v * (dominatedPotential paperCostTable history a (ξh samples h) v -
                appEGamma * vertexWeight a v)) =
            ∑ v : Option (Fin n),
              maxOfferedWeight history a *
                ((p v - yR samples h v) *
                  ((dominatedPotential paperCostTable history a (ξh samples h) v -
                    appEGamma * vertexWeight a v) / maxOfferedWeight history a)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          field_simp [hV.ne']
        linarith
      have hpair_split :
          (∑ v : Option (Fin n), (p v - yR samples h v) * gh samples h v) =
            -(∑ v : Option (Fin n), gh samples h v * (ph samples h v - p v)) +
            (∑ v : Option (Fin n), gh samples h v * (ph samples h v - yR samples h v)) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring
      have hround : |∑ v : Option (Fin n), gh samples h v * (yR samples h v - ph samples h v)| ≤
          1 / (B : ℝ) :=
        grad_round_diff_le hB hsimp rfl (hgh_bd samples h) (hgh_none samples h)
      have hround_ge : -(1 / (B : ℝ)) ≤
          ∑ v : Option (Fin n), gh samples h v * (ph samples h v - yR samples h v) := by
        have hneg : (∑ v : Option (Fin n), gh samples h v * (ph samples h v - yR samples h v)) =
            -(∑ v : Option (Fin n), gh samples h v * (yR samples h v - ph samples h v)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun v _ => by ring
        rw [hneg]
        linarith [(abs_le.mp hround).2]
      have hinner : -((∑ v : Option (Fin n), gh samples h v * (ph samples h v - p v)) + 1 / (B : ℝ)) ≤
          ∑ v : Option (Fin n), (p v - yR samples h v) * gh samples h v := by
        rw [hpair_split]; linarith
      calc -maxOfferedWeight history a *
            ((∑ v : Option (Fin n), gh samples h v * (ph samples h v - p v)) + 1 / (B : ℝ))
          = maxOfferedWeight history a *
            (-((∑ v : Option (Fin n), gh samples h v * (ph samples h v - p v)) + 1 / (B : ℝ))) := by ring
        _ ≤ maxOfferedWeight history a *
            ∑ v : Option (Fin n), (p v - yR samples h v) * gh samples h v :=
            mul_le_mul_of_nonneg_left hinner hV.le
        _ = appEQGamePayoff paperCostTable history a (ξh samples h) p -
            appEQGamePayoff paperCostTable history a (ξh samples h) (yR samples h) := hQ_diff.symm
        _ ≤ appEQGamePayoff paperCostTable history a (ξh samples h) p := by linarith
    -- Average over h : Fin T using Fubini on μ = ν.prod (mwIndexPMF n B hB).toMeasure
    have hsum_Q_ge :
        -6 * maxOfferedWeight history a * (T : ℝ) / (B : ℝ) ≤
          ∑ h : Fin T, ∫ samples, appEQGamePayoff paperCostTable history a (ξh samples h) p ∂ν := by
      have hstep : ∀ h : Fin T,
          -maxOfferedWeight history a *
            ((∫ samples, ∑ v : Option (Fin n), gh samples h v * (ph samples h v - p v) ∂ν) +
              1 / (B : ℝ)) ≤
            ∫ samples, appEQGamePayoff paperCostTable history a (ξh samples h) p ∂ν := by
        intro h
        have hQ_h_int : Integrable
            (fun samples => appEQGamePayoff paperCostTable history a (ξh samples h) p) ν := by
          let Mq := (roundedGrid n B).sup'
            ⟨mwRoundVecQ n B p, mwRoundVecQ_mem_grid hp⟩
            (fun y => |appEQGamePayoff paperCostTable history a (actionOf y) p|)
          refine integrable_of_measurable_bounded_pi history a B _ Mq
            (measurable_comp_mwStepAction paperCostTable appEGamma history a B actionOf h
              (fun ξ => appEQGamePayoff paperCostTable history a ξ p))
            (fun samples => by
              have hmem : yQ samples h ∈ roundedGrid n B :=
                mwRoundVecQ_mem_grid (mwStepProb_mem_simplex paperCostTable appEGamma history a B actionOf samples h)
              exact Finset.le_sup' (f := fun y => |appEQGamePayoff paperCostTable history a (actionOf y) p|) hmem)
        have hlhs_int : Integrable (fun samples =>
            -maxOfferedWeight history a *
              ((∑ v : Option (Fin n), gh samples h v * (ph samples h v - p v)) + 1 / (B : ℝ))) ν :=
          ((hint_g_diff h).add (integrable_const _)).const_mul _
        have hm := integral_mono hlhs_int hQ_h_int fun samples => hQ_pt samples h
        rw [integral_const_mul, integral_add (hint_g_diff h) (integrable_const _),
          integral_const, probReal_univ, smul_eq_mul, one_mul] at hm
        exact hm
      have hsum_le := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) => hstep h
      rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum_le
      have hrate : (H : ℝ) / η + 2 * η * (C : ℝ) * (T : ℝ) = 3 * (T : ℝ) / (B : ℝ) := by
        have hr := congrArg (fun x : ℝ => x * (T : ℝ)) (mw_regret_rate n B hB1)
        have h1 : (H : ℝ) / (η * (T : ℝ)) * (T : ℝ) = (H : ℝ) / η := by
          field_simp [hηpos.ne', hTr.ne']
        have h3 : 3 / (B : ℝ) * (T : ℝ) = 3 * (T : ℝ) / (B : ℝ) := by ring
        calc (H : ℝ) / η + 2 * η * (C : ℝ) * (T : ℝ)
            = ((H : ℝ) / (η * (T : ℝ)) + 2 * η * (C : ℝ)) * (T : ℝ) := by rw [add_mul, h1]
          _ = 3 / (B : ℝ) * (T : ℝ) := hr
          _ = 3 * (T : ℝ) / (B : ℝ) := h3
      have hrate' : (H : ℝ) / η + 2 * η * (C : ℝ) * (T : ℝ) + 2 * (T : ℝ) / (B : ℝ) +
          (T : ℝ) / (B : ℝ) = 6 * (T : ℝ) / (B : ℝ) := by
        rw [hrate]; ring
      have hconst_sum : ∑ _h : Fin T, (1 / (B : ℝ)) = (T : ℝ) / (B : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [hconst_sum] at hsum_le
      have htot_le : (∑ h : Fin T, ∫ samples, ∑ v : Option (Fin n), gh samples h v * (ph samples h v - p v) ∂ν) +
          (T : ℝ) / (B : ℝ) ≤ 6 * (T : ℝ) / (B : ℝ) := by
        calc (∑ h : Fin T, ∫ samples, ∑ v : Option (Fin n), gh samples h v * (ph samples h v - p v) ∂ν) +
              (T : ℝ) / (B : ℝ)
            ≤ ((H : ℝ) / η + 2 * η * (C : ℝ) * (T : ℝ) + 2 * (T : ℝ) / (B : ℝ)) + (T : ℝ) / (B : ℝ) :=
              add_le_add hsum_g_le le_rfl
          _ = 6 * (T : ℝ) / (B : ℝ) := hrate'
      calc -6 * maxOfferedWeight history a * (T : ℝ) / (B : ℝ)
          = -maxOfferedWeight history a * (6 * (T : ℝ) / (B : ℝ)) := by ring
        _ ≤ -maxOfferedWeight history a *
            ((∑ h : Fin T, ∫ samples, ∑ v : Option (Fin n), gh samples h v * (ph samples h v - p v) ∂ν) +
              (T : ℝ) / (B : ℝ)) :=
            mul_le_mul_of_nonpos_left htot_le (neg_nonpos.mpr hV.le)
        _ ≤ _ := hsum_le
    have hexpQ_eq : (∫ sample, appEQGamePayoff paperCostTable history a (xi sample) p ∂μ) =
        (∑ h : Fin T, ∫ samples, appEQGamePayoff paperCostTable history a (ξh samples h) p ∂ν) /
          (T : ℝ) := by
      have hfub : (∫ sample, appEQGamePayoff paperCostTable history a (xi sample) p ∂μ) =
          ∫ h : Fin T, (∫ samples, appEQGamePayoff paperCostTable history a (ξh samples h) p ∂ν)
            ∂(mwIndexPMF n B hB).toMeasure := by
        have hcongr : (fun sample : MWSampleOmega history B =>
            appEQGamePayoff paperCostTable history a (xi sample) p) =
            fun sample => appEQGamePayoff paperCostTable history a (ξh sample.1 sample.2) p := by
          ext sample
          dsimp only [xi, mwArrivalChosenAction, mwChosenAction, ξh]
          rw [if_pos hV]
        rw [hcongr]
        exact integral_prod_symm _ (by rwa [← hcongr])
      rw [hfub, integral_fintype _ (Integrable.of_finite)]
      haveI : Nonempty (Fin T) := ⟨⟨0, hTpos⟩⟩
      have hpmf : ∀ h : Fin T, ((mwIndexPMF n B hB).toMeasure.real {h}) = (T : ℝ)⁻¹ := by
        intro h
        dsimp [Measure.real, mwIndexPMF]
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton h),
          PMF.uniformOfFintype_apply, Fintype.card_fin]
        simp [ENNReal.toReal_inv]
      rw [Finset.sum_congr rfl fun h _ => by rw [hpmf h, smul_eq_mul], ← Finset.mul_sum, div_eq_inv_mul]
    rw [hexpQ_eq, ge_iff_le, le_div_iff₀ hTr]
    calc -6 * maxOfferedWeight history a / (B : ℝ) * (T : ℝ)
        = -6 * maxOfferedWeight history a * (T : ℝ) / (B : ℝ) := by ring
      _ ≤ _ := hsum_Q_ge
  · have hV0 : maxOfferedWeight history a = 0 :=
      le_antisymm (le_of_not_gt hV) (maxOfferedWeight_nonneg history a)
    exact payoff_bound_of_V_eq_zero h_clm_v1 history a hV0 ε hε actionOf p s

end ClmEPayoffBoundRace1

end UL
