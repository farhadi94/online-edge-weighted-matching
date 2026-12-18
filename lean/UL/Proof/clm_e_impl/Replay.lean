import UL.Proof.clm_e_impl.Interface
import UL.Proof.clm_e_impl.Coupling
set_option autoImplicit false

/-! Coupling along planner histories: lemma 4 (`SelectionValue`) and the joint replay law
(lemma 1). -/

namespace UL.Proof_clm_e_impl

open MeasureTheory UL.ClmETrajectory
open UL.Proof_clm_e_poly_time.Telescope
open UL.Proof_clm_e_trajectory_Race2

variable (selFn : SelFn) (ctrlFn : CtrlFn)

lemma actRel_dummy (n : ℕ) : ActRel (dummyRat n) (allDummyAction (n := n)) where
  d i := by by_cases h : i = none <;> simp [dummyRat, allDummyAction, h]
  Z i π hi r h0 h1 := by
    have hi' : i = none := by by_contra h; simp [dummyRat, h] at hi
    subst hi'
    rw [P3.evalRatControl_cast]
    have h := evalRealControl_id (r := (r : ℝ)) ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
    simp only [allDummyAction, dummyRat, if_true]
    exact h.symm

lemma actRel_choice {n : ℕ} (c : Choice n) :
    ActRel (ratAct selFn ctrlFn c) (selAct selFn ctrlFn c) := by
  classical
  cases c with
  | none => exact actRel_dummy n
  | some y =>
    unfold ratAct selAct ratOracle ClmDAppE.oracleAction
    by_cases h : ClmDAppE.AppDSpec (fun v => (y v : ℝ)) (ClmDAppE.oracleD selFn y)
      (ClmDAppE.oracleZ ctrlFn y)
    · simp only [h, dif_pos]
      refine ⟨fun i => rfl, fun i π _ r h0 h1 => ?_⟩
      rw [P3.evalRatControl_cast]
      exact evalRealControl_eq_evalRationalControl _
        ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
    · simp only [h, dif_neg, not_false_iff]
      exact actRel_dummy n

/-- Algorithm 1 driven by the oracle's actions is coupled to the discrete simulation. -/
theorem coupled_run (h_lem_4_2 : S_lem_4_2) {n : ℕ} (h : CHist n) :
    ValuesOnCuts (ratH selFn ctrlFn h) (alg1Run n (selH selFn ctrlFn h)) ∧
    ∃ Φ, CoupledVia (ratH selFn ctrlFn h) (alg1Run n (selH selFn ctrlFn h)) Φ := by
  induction h using List.reverseRecOn with
  | nil =>
    refine ⟨fun ω i => ⟨0, by simp, ?_⟩, coupled_init n⟩
    simp [selH, alg1Run, alg1Init]
  | append_singleton h p ih =>
    obtain ⟨a, c⟩ := p
    obtain ⟨hv, Φ, hΦ⟩ := ih
    obtain ⟨h1, h2, -⟩ := coupled_step h_lem_4_2 hΦ hv a (actRel_choice selFn ctrlFn c)
    rw [ratH_append, selH_append, P4Aux.alg1Run_append_singleton]
    exact ⟨h1, _, h2⟩

/-- Lemma 4. -/
theorem selectionValue (h_lem_4_2 : S_lem_4_2) : SelectionValue := by
  intro selFn ctrlFn n h
  obtain ⟨-, Φ, hΦ⟩ := coupled_run selFn ctrlFn h_lem_4_2 h
  unfold histVal
  rw [alg2SelProj_fst]
  let st := alg1Run n (selH selFn ctrlFn h)
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  haveI := isProb_uniformUnit
  have hfin := finSupp_simRun (ratH selFn ctrlFn h)
  have hmeas : Measurable (simValue : SimState n → ℝ) := Measurable.of_discrete
  have hintS : Integrable (simValue : SimState n → ℝ) (simRun n (ratH selFn ctrlFn h)).toMeasure := by
    obtain ⟨M, hM⟩ := (hfin.image fun s => ‖simValue s‖).bddAbove
    refine Integrable.of_bound hmeas.aestronglyMeasurable M ?_
    filter_upwards [P4Aux.pmf_ae_mem_support (simRun n (ratH selFn ctrlFn h))] with s hs
    exact hM ⟨s, hs, rfl⟩
  have hint : Integrable (simValue ∘ Φ) st.withPhantomMeasure := by
    rw [← integrable_map_measure (by rw [hΦ.map]; exact hmeas.aestronglyMeasurable)
      hΦ.meas.aemeasurable, hΦ.map]
    exact hintS
  have hval : ∀ p, simValue (Φ p) = ∑ i : Fin n, st.value p.1 (some i) := fun p =>
    Finset.sum_congr rfl fun i _ => hΦ.value p (some i)
  calc stateExpectedVal st = ∫ p, (∑ i : Fin n, st.value p.1 (some i)) ∂st.withPhantomMeasure := by
        unfold stateExpectedVal SelectionState.withPhantomMeasure
        exact (integral_comp_mp measurePreserving_fst (Finset.measurable_sum _ fun i _ =>
          (UL.Proof_lem_4_2_Race2.stateInvariant_run n
            (selH selFn ctrlFn h)).meas_value (some i))).symm
    _ = ∫ p, simValue (Φ p) ∂st.withPhantomMeasure := by simp only [hval]
    _ = ∫ s, simValue s ∂(simRun n (ratH selFn ctrlFn h)).toMeasure := by
        rw [← hΦ.map, integral_map hΦ.meas.aemeasurable hmeas.aestronglyMeasurable]
    _ = E (simRun n (ratH selFn ctrlFn h)) simValue := by
        rw [integral_countable' hintS]
        refine tsum_congr fun s => ?_
        rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), smul_eq_mul]

/-- What the estimator reads from a replay, at all levels. -/
structure ReplayObs {n : ℕ} (h : CHist n) (a : RatArrival n) (c : Choice n)
    (q : ReplayStepOmega (selH selFn ctrlFn h)) (ss : SimState n × SimState n) : Prop where
  preClass : ∀ i, ((alg1Run n (selH selFn ctrlFn h)).order q.1.1).keyClass i =
    ss.1.order.keyClass (.base i)
  preRival : ∀ i B, (alg1Run n (selH selFn ctrlFn h)).rivalIndicator i B (q.1.1, q.2) =
    rivalIndicator ss.1.order.precedes B (.base i)
  preCov : ∀ i w, (alg1Run n (selH selFn ctrlFn h)).condCoverage i w q.1.1 =
    (simCoverage ss.1 i w : ℝ)
  postClass : ∀ i, ((alg1Step (alg1Run n (selH selFn ctrlFn h)) a.toArrival
    (selAct selFn ctrlFn c)).order q.1).keyClass i = ss.2.order.keyClass (.base i)
  postRival : ∀ i B, (alg1Step (alg1Run n (selH selFn ctrlFn h)) a.toArrival
    (selAct selFn ctrlFn c)).rivalIndicator i B q = rivalIndicator ss.2.order.precedes B (.base i)
  postCov : ∀ i w, (alg1Step (alg1Run n (selH selFn ctrlFn h)) a.toArrival
    (selAct selFn ctrlFn c)).condCoverage i w q.1 = (simCoverage ss.2 i w : ℝ)

/-- Lemma 1: one continuous replay is coupled to one discrete replay, jointly for the states
before and after the trial action. -/
theorem replay_coupling (h_lem_4_2 : S_lem_4_2) {n : ℕ} (h : CHist n) (a : RatArrival n)
    (c : Choice n) :
    letI := replayStepMeasurableSpace (selH selFn ctrlFn h)
    ∃ Ψ : ReplayStepOmega (selH selFn ctrlFn h) → SimState n × SimState n,
      Measurable Ψ ∧
      Measure.map Ψ (replayStepMeasure (selH selFn ctrlFn h)) =
        (replayPMF selFn ctrlFn h a c).toMeasure ∧
      ∀ᵐ q ∂replayStepMeasure (selH selFn ctrlFn h), ReplayObs selFn ctrlFn h a c q (Ψ q) := by
  obtain ⟨hv, Φ, hΦ⟩ := coupled_run selFn ctrlFn h_lem_4_2 h
  obtain ⟨-, h2, h3⟩ := coupled_step h_lem_4_2 hΦ hv a (actRel_choice selFn ctrlFn c)
  let H := selH selFn ctrlFn h
  let st := alg1Run n H
  let st' := alg1Step st a.toArrival (selAct selFn ctrlFn c)
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  letI := st'.instMeasurableSpace
  letI := st'.isProbabilityMeasure
  haveI := isProb_uniformUnit
  haveI := isProb_keyMeasure n
  have hkeys : ∀ ω : st.Ω, st.order ω = permanentOrderOfKeys (st.keys ω) :=
    (P4Aux.alg1Run_keys_inv n H).2.1
  have hmeas1 : Measurable fun q : st'.Ω × ℝ => Φ (q.1.1, q.2) := by
    change Measurable (fun q : (st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ))) × ℝ =>
      Φ (q.1.1, q.2))
    exact hΦ.meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun q => (Φ (q.1.1, q.2), _), hmeas1.prodMk h2.meas, h3, ?_⟩
  have hinj := P4Aux.ae_prod_swap_right_fst st.μ
    ((keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n)))) uniformUnitMeasure
    (alg1Run_ae_ext_keys_inj n H)
  have hcov := P4Aux.ae_prod_swap_right_fst st.μ
    ((keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n)))) uniformUnitMeasure hΦ.cov
  filter_upwards [hinj, hcov, h2.cov] with q hi hc1 hc2
  have hcls : ∀ i, (Φ (q.1.1, q.2)).order.keyClass (.base i) = (st.order q.1.1).keyClass i := by
    intro i; rw [hΦ.order, hkeys]; rfl
  have hriv : ∀ i B, rivalIndicator (Φ (q.1.1, q.2)).order.precedes B (.base i) =
      st.rivalIndicator i B (q.1.1, q.2) := by
    intro i B
    rw [hΦ.order, POrder.rivalIndicator_extendedPermanentOrder_of_inj hi i B]
    unfold SelectionState.rivalIndicator
    rw [hkeys]
  exact ⟨fun i => (hcls i).symm, fun i B => (hriv i B).symm, fun i w => (hc1 i w).symm,
    fun i => (hcls i).symm, fun i B => (hriv i B).symm, fun i w => (hc2 i w).symm⟩

end UL.Proof_clm_e_impl
