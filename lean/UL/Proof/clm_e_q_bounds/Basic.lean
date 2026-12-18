import UL.Stmt.clm_e_q_bounds
import UL.Proof.clm_e_grad_est.H1
import UL.Proof.clm_v1
set_option autoImplicit false

/-! Helper lemmas for Claim E.2 (`P_clm_e_q_bounds`): integrability of the level integrands
`c_i`, `c_i^ξ` of the potentials, the explicit level-wise minimiser `s*`, and integrability of the
expected gain. Validity of `paperCostTable` is (V1), `P_clm_v1` (a hypothesis-free theorem). -/

namespace UL.Proof_clm_e_q_bounds

open MeasureTheory UL.Proof_clm_e_grad_est UL.Proof_lem_5_1

lemma paperValid : paperCostTable.Valid := P_clm_v1

lemma maxOfferedWeight_nonneg' {n : ℕ} (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) : 0 ≤ maxOfferedWeight history a :=
  Finset.le_max' _ 0 (Finset.mem_insert_self 0 _)

/-- A function on `(0, ∞)` that is measurable when `V > 0`, bounded by `1` in absolute value, and
vanishes above `V` is integrable on `(0, ∞)`. -/
lemma integrableOn_Ioi_of_cut {V : ℝ} (hV0 : 0 ≤ V) {f : ℝ → ℝ}
    (hmeas : 0 < V → Measurable f) (hbd : ∀ w, |f w| ≤ 1) (hzero : ∀ w, V < w → f w = 0) :
    IntegrableOn f (Set.Ioi 0) volume := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi hV0, integrableOn_union]
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hV0 with hV | hV
    · rw [← hV, Set.Ioc_self]; exact integrableOn_empty
    · refine Measure.integrableOn_of_bounded (M := 1)
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
        (hmeas hV).aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs]; exact hbd w
  · exact (integrableOn_zero).congr_fun (fun w hw => (hzero w hw).symm) measurableSet_Ioi

variable {n : ℕ} (history : List (Arrival n × SelectionAction n)) (a : Arrival n)
  (ξ : SelectionAction n)

include a ξ in
lemma integrableOn_c (i : Fin n) :
    IntegrableOn (fun w => levelPotentialIntegrand paperCostTable history (some i) w)
      (Set.Ioi 0) volume := by
  refine integrableOn_Ioi_of_cut (maxOfferedWeight_nonneg' history a)
    (fun hV => measurable_levelPotentialIntegrand paperCostTable history a ξ hV (some i))
    (fun w => ?_) (fun w hw => ?_)
  · have h := potentialLevel_bounds_all paperValid history (some i) w
    exact abs_le.mpr h
  · exact potentialLevel_eq_zero_of_gt paperValid history a (some i) hw

lemma integrableOn_c' (i : Fin n) :
    IntegrableOn (fun w => postLevelPotentialIntegrand paperCostTable history a ξ (some i) w)
      (Set.Ioi 0) volume := by
  refine integrableOn_Ioi_of_cut (maxOfferedWeight_nonneg' history a)
    (fun hV => measurable_postLevelPotentialIntegrand paperCostTable history a ξ hV (some i))
    (fun w => ?_) (fun w hw => ?_)
  · have h := potentialLevel_bounds_all paperValid (history ++ [(a, ξ)]) (some i) w
    exact abs_le.mpr h
  · exact potentialLevel_append_eq_zero_of_gt paperValid history a ξ (some i) hw

/-- The level-wise minimiser `s*_i(w) = (1 - p_i) 1[c_i(w) < c_i^ξ(w)]`. -/
noncomputable def sStar (p : Option (Fin n) → ℝ) (i : Fin n) (w : ℝ) : ℝ :=
  if levelPotentialIntegrand paperCostTable history (some i) w <
      postLevelPotentialIntegrand paperCostTable history a ξ (some i) w then
    1 - p (some i) else 0

lemma sStar_mem (p : Option (Fin n) → ℝ) (i : Fin n) (w : ℝ) :
    sStar history a ξ p i w = 0 ∨ sStar history a ξ p i w = 1 - p (some i) := by
  unfold sStar; split_ifs <;> simp

lemma aestronglyMeasurable_sStar (p : Option (Fin n) → ℝ) (i : Fin n) :
    AEStronglyMeasurable (sStar history a ξ p i) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hc := (integrableOn_c history a ξ i).aestronglyMeasurable.aemeasurable
  have hc' := (integrableOn_c' history a ξ i).aestronglyMeasurable.aemeasurable
  have hset : NullMeasurableSet
      {w | levelPotentialIntegrand paperCostTable history (some i) w <
        postLevelPotentialIntegrand paperCostTable history a ξ (some i) w}
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    nullMeasurableSet_lt hc hc'
  have heq : sStar history a ξ p i =
      Set.indicator {w | levelPotentialIntegrand paperCostTable history (some i) w <
        postLevelPotentialIntegrand paperCostTable history a ξ (some i) w}
        (fun _ => 1 - p (some i)) := by
    funext w; unfold sStar; by_cases h : levelPotentialIntegrand paperCostTable history (some i) w <
        postLevelPotentialIntegrand paperCostTable history a ξ (some i) w <;> simp [h]
  rw [heq]
  exact aestronglyMeasurable_const.indicator₀ hset

/-- `∫ s*_i (c_i - c_i^ξ) = (1 - p_i)(Φ_i - D_i^ξ)`. -/
lemma integral_sStar (p : Option (Fin n) → ℝ) (i : Fin n) :
    ∫ w in Set.Ioi (0 : ℝ), sStar history a ξ p i w *
        (levelPotentialIntegrand paperCostTable history (some i) w -
          postLevelPotentialIntegrand paperCostTable history a ξ (some i) w) =
      (1 - p (some i)) * (qGamePotential paperCostTable history (some i) -
        dominatedPotential paperCostTable history a ξ (some i)) := by
  have hc := integrableOn_c history a ξ i
  have hc' := integrableOn_c' history a ξ i
  have hmax : IntegrableOn (fun w => max (levelPotentialIntegrand paperCostTable history (some i) w)
      (postLevelPotentialIntegrand paperCostTable history a ξ (some i) w)) (Set.Ioi 0) volume :=
    hc.sup hc'
  have hpt : ∀ w, sStar history a ξ p i w *
        (levelPotentialIntegrand paperCostTable history (some i) w -
          postLevelPotentialIntegrand paperCostTable history a ξ (some i) w) =
      (1 - p (some i)) * (levelPotentialIntegrand paperCostTable history (some i) w -
        max (levelPotentialIntegrand paperCostTable history (some i) w)
          (postLevelPotentialIntegrand paperCostTable history a ξ (some i) w)) := by
    intro w
    unfold sStar
    split_ifs with h
    · rw [max_eq_right h.le]
    · rw [max_eq_left (not_lt.mp h)]; ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_sub hc hmax]
  rfl

/-- For any admissible `s_i`, `∫ s_i (c_i - c_i^ξ) ≥ (1 - p_i)(Φ_i - D_i^ξ)`. -/
lemma integral_ge_sStar (p : Option (Fin n) → ℝ) (i : Fin n) (hp0 : 0 ≤ p (some i))
    (s : ℝ → ℝ)
    (hs_meas : AEStronglyMeasurable s (volume.restrict (Set.Ioi (0 : ℝ))))
    (hs : ∀ w ∈ Set.Ioi (0 : ℝ), 0 ≤ s w ∧ s w ≤ 1 - p (some i)) :
    (1 - p (some i)) * (qGamePotential paperCostTable history (some i) -
        dominatedPotential paperCostTable history a ξ (some i)) ≤
      ∫ w in Set.Ioi (0 : ℝ), s w *
        (levelPotentialIntegrand paperCostTable history (some i) w -
          postLevelPotentialIntegrand paperCostTable history a ξ (some i) w) := by
  have hc := integrableOn_c history a ξ i
  have hc' := integrableOn_c' history a ξ i
  have hs_int : IntegrableOn (fun w => s w *
        (levelPotentialIntegrand paperCostTable history (some i) w -
          postLevelPotentialIntegrand paperCostTable history a ξ (some i) w))
      (Set.Ioi 0) volume := by
    refine Integrable.bdd_mul (c := 1) (hc.sub hc') hs_meas ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun w hw => ?_)
    obtain ⟨h0, h1⟩ := hs w hw
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    linarith
  have hstar_int : IntegrableOn (fun w => sStar history a ξ p i w *
        (levelPotentialIntegrand paperCostTable history (some i) w -
          postLevelPotentialIntegrand paperCostTable history a ξ (some i) w))
      (Set.Ioi 0) volume := by
    refine Integrable.bdd_mul (c := |1 - p (some i)|) (hc.sub hc')
      (aestronglyMeasurable_sStar history a ξ p i) (Filter.Eventually.of_forall fun w => ?_)
    rcases sStar_mem history a ξ p i w with h | h <;> rw [h] <;> simp
  rw [← integral_sStar history a ξ p i]
  refine setIntegral_mono_on hstar_int hs_int measurableSet_Ioi fun w hw => ?_
  obtain ⟨h0, h1⟩ := hs w hw
  unfold sStar
  split_ifs with h
  · have : levelPotentialIntegrand paperCostTable history (some i) w -
        postLevelPotentialIntegrand paperCostTable history a ξ (some i) w ≤ 0 := by linarith
    nlinarith
  · have : 0 ≤ levelPotentialIntegrand paperCostTable history (some i) w -
        postLevelPotentialIntegrand paperCostTable history a ξ (some i) w := by
      push_neg at h; linarith
    rw [zero_mul]; exact mul_nonneg h0 this

/-- `Q(ξ, p) = G^ξ + ∑_i [p_i (Φ_i - γ w_i) + (1 - p_i)(Φ_i - D_i^ξ)]`. -/
lemma appEQGamePayoff_eq (p : Option (Fin n) → ℝ) :
    appEQGamePayoff paperCostTable history a ξ p =
      expectedGain history a ξ +
        ∑ i : Fin n, (p (some i) *
            (qGamePotential paperCostTable history (some i) - appEGamma * a.weight i) +
          (1 - p (some i)) * (qGamePotential paperCostTable history (some i) -
            dominatedPotential paperCostTable history a ξ (some i))) := by
  have hD0 : dominatedPotential paperCostTable history a ξ none = 0 := by
    simp [dominatedPotential, postLevelPotentialIntegrand, levelPotentialIntegrand]
  simp only [appEQGamePayoff, qGamePayoff, Fintype.sum_option, hD0]
  simp only [qGamePotential, vertexWeight, sub_zero, mul_zero, zero_add]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Integrability of the per-vertex expected-gain integrand. -/
lemma integrable_gain (i : Option (Fin n)) :
    let st := alg1Run n history
    let st' := alg1Step st a ξ
    letI := st'.instMeasurableSpace
    Integrable (fun q : st'.Ω => st'.value q i - st.value q.1 i) st'.μ := by
  intro st st'
  letI : MeasurableSpace st.Ω := st.instMeasurableSpace
  letI : MeasurableSpace st'.Ω := st'.instMeasurableSpace
  letI : IsProbabilityMeasure st'.μ := st'.isProbabilityMeasure
  have hinv := alg1Run_invariants n history
  have hrun : alg1Run n (history ++ [(a, ξ)]) = alg1Step (alg1Run n history) a ξ := by
    simp [alg1Run, List.foldl_append]
  have hinv' := alg1Run_invariants n (history ++ [(a, ξ)])
  rw [hrun] at hinv'
  have hmeas_new : Measurable (fun q : st'.Ω => st'.value q i) := hinv'.meas_value i
  have hmeas_old : Measurable (fun q : st'.Ω => st.value q.1 i) :=
    (hinv.meas_value i).comp measurable_fst
  set S := offeredWeightsFinset history a
  refine Integrable.of_bound (hmeas_new.sub hmeas_old).aestronglyMeasurable
    (2 * ∑ x ∈ S, |x|) (Filter.Eventually.of_forall fun q => ?_)
  have hbd : ∀ x ∈ S, |x| ≤ ∑ y ∈ S, |y| := fun x hx =>
    Finset.single_le_sum (f := fun y => |y|) (fun y _ => abs_nonneg y) hx
  have h1 := hbd _ (alg1Step_value_mem_offered history a ξ q i)
  have h2 := hbd _ (alg1Run_value_mem_offered history a q.1 i)
  rw [Real.norm_eq_abs]
  calc |st'.value q i - st.value q.1 i| ≤ |st'.value q i| + |st.value q.1 i| := abs_sub _ _
    _ ≤ 2 * ∑ x ∈ S, |x| := by linarith

/-- `G^ξ = ∑_i gain_i`. -/
lemma expectedGain_eq_sum :
    let st := alg1Run n history
    let st' := alg1Step st a ξ
    letI := st'.instMeasurableSpace
    expectedGain history a ξ =
      ∑ i : Fin n, ∫ q : st'.Ω, (st'.value q (some i) - st.value q.1 (some i)) ∂st'.μ := by
  intro st st'
  unfold expectedGain
  change (∫ q : st'.Ω,
      ((∑ i : Fin n, st'.value q (some i)) - (∑ i : Fin n, st.value q.1 (some i))) ∂st'.μ) = _
  simp_rw [← Finset.sum_sub_distrib]
  exact integral_finset_sum Finset.univ (fun i _ => integrable_gain history a ξ (some i))

end UL.Proof_clm_e_q_bounds
