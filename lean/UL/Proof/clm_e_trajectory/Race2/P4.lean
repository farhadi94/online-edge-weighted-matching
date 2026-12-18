import Mathlib
import UL.Stmt.clm_e_trajectory
import UL.Stmt.lem_4_2
import UL.Proof.lem_4_2.Race2.History
import UL.Proof.lem_4_2.Race2.Measure
import UL.Proof.clm_e_trajectory.Race2.P12
import UL.Proof.clm_e_trajectory.Race2.P3
import UL.Proof.clm_e_trajectory.Race2.POrder
import UL.Proof.clm_e_trajectory.Race2.P4Aux

set_option autoImplicit false

namespace UL.Proof_clm_e_trajectory_Race2.P4

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal
open UL.Proof_lem_4_2_Race2
open UL.ClmETrajectory
open UL.Proof_clm_e_trajectory_Race2

/-! ### Value support of `alg1Run` on rational histories -/

private lemma ratVertexWeight_nonneg {n : ℕ} (a : RatArrival n) (i : Option (Fin n)) :
    0 ≤ ratVertexWeight a i := by
  cases i with
  | none => exact le_rfl
  | some j => exact a.weight_nonneg j

private lemma alg1Run_value_mem_cuts (n : ℕ) (hist : List (RatArrival n × RatAction n)) :
    ∀ (ω : (alg1Run n (toRealHistory hist)).Ω) (i : Option (Fin n)),
      ∃ q ∈ (0 : ℚ) :: historyPosCuts hist i,
        (alg1Run n (toRealHistory hist)).value ω i = (q : ℝ) := by
  induction hist using List.reverseRecOn with
  | nil =>
    intro ω i
    exact ⟨0, by simp, by simp [toRealHistory, alg1Run, alg1Init]⟩
  | append_singleton hist p ih =>
    rcases p with ⟨arr, act⟩
    rw [P4Aux.toRealHistory_append_singleton, P4Aux.alg1Run_append_singleton]
    intro q i
    obtain ⟨r, hr, hvr⟩ := ih q.1 i
    have hr' : r ∈ (0 : ℚ) :: historyPosCuts (hist ++ [(arr, act)]) i := by
      rcases List.mem_cons.mp hr with rfl | hrm
      · exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ ?_
        obtain ⟨hrpos, p', hp', hwp'⟩ := (P3.mem_historyPosCuts_iff hist i r).mp hrm
        exact (P3.mem_historyPosCuts_iff _ i r).mpr
          ⟨hrpos, p', List.mem_append_left _ hp', hwp'⟩
    have hw' : ratVertexWeight arr i ∈ (0 : ℚ) :: historyPosCuts (hist ++ [(arr, act)]) i := by
      rcases eq_or_lt_of_le (ratVertexWeight_nonneg arr i) with h0 | hpos
      · rw [← h0]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ ((P3.mem_historyPosCuts_iff _ i _).mpr
          ⟨hpos, (arr, act), by simp, rfl⟩)
    dsimp [alg1Step]
    split_ifs
    · rcases max_choice ((alg1Run n (toRealHistory hist)).value q.1 i)
          (vertexWeight arr.toArrival i) with hm | hm
      · exact ⟨r, hr', hm.trans hvr⟩
      · exact ⟨ratVertexWeight arr i, hw', hm.trans (P3.ratVertexWeight_cast arr i).symm⟩
    · exact ⟨r, hr', hvr⟩

private lemma alg1Run_ae_ext_keys_inj (n : ℕ) (hist : List (Arrival n × SelectionAction n)) :
    let st := alg1Run n hist
    ∀ᵐ p ∂st.withPhantomMeasure, Function.Injective (extendKeysWithPhantom (st.keys p.1) p.2) := by
  intro st
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  haveI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbability
  haveI : IsProbabilityMeasure (keyMeasure (Option (Fin n))) :=
    keyMeasure_isProbability (Option (Fin n))
  obtain ⟨hkm, _, hkmap⟩ := P4Aux.alg1Run_keys_inv n hist
  have hmp1 : MeasurePreserving (Prod.map st.keys (id : ℝ → ℝ))
      st.withPhantomMeasure ((keyMeasure (Option (Fin n))).prod uniformUnitMeasure) :=
    (MeasurePreserving.mk hkm hkmap).prod (MeasurePreserving.id uniformUnitMeasure)
  have hmp2 := POrder.measurePreserving_extendKeysWithPhantom (Option (Fin n))
  exact (hmp2.comp hmp1).quasiMeasurePreserving.ae
    (POrder.keyMeasure_ae_injective (OfflineWithPhantom n))

private lemma alg1PredMass_rat_cast {n : ℕ} (act : RatAction n)
    (π : PermanentOrder (Option (Fin n))) (i : Option (Fin n)) :
    ((∑ j : Option (Fin n), if π.rank j < π.rank i then act.d j else 0 : ℚ) : ℝ) =
      alg1PredMass act.toSelectionAction.d π i := by
  unfold alg1PredMass
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [RatAction.toSelectionAction]

/-! ### Exact coupling between `alg1Run` (with phantom) and `simRun` -/

private def Coupled (n : ℕ) (history : List (RatArrival n × RatAction n))
    (stAlg : SelectionState n) : Prop :=
  letI := stAlg.instMeasurableSpace
  ∃ Φ : stAlg.Ω × ℝ → SimState n,
    Measurable Φ ∧
    Measure.map Φ stAlg.withPhantomMeasure = (simRun n history).toMeasure ∧
    (∀ p, (Φ p).order = extendedPermanentOrder (stAlg.keys p.1) p.2) ∧
    (∀ p i, (((Φ p).vertex i).value : ℝ) = stAlg.value p.1 i) ∧
    (∀ p i, ((Φ p).vertex i).bins.map LevelBin.upper = historyPosCuts history i) ∧
    (∀ᵐ p ∂stAlg.withPhantomMeasure,
      ∀ i : Option (Fin n), ∀ w : ℝ,
        (simCoverage (Φ p) i w : ℝ) = stAlg.condCoverage i w p.1)

private lemma coupled_alg1Run (h_lem_4_2 : S_lem_4_2) (n : ℕ)
    (history : List (RatArrival n × RatAction n)) :
    Coupled n history (alg1Run n (toRealHistory history)) := by
  classical
  haveI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbability
  haveI : IsProbabilityMeasure (keyMeasure (Option (Fin n))) :=
    keyMeasure_isProbability (Option (Fin n))
  induction history using List.reverseRecOn with
  | nil =>
    let st0 := alg1Run n (toRealHistory [])
    letI := st0.instMeasurableSpace
    letI := st0.isProbabilityMeasure
    let Φ : st0.Ω × ℝ → SimState n :=
      fun p => simInitOfOrder (extendedPermanentOrder (st0.keys p.1) p.2)
    have hext_meas : Measurable (fun p : (Option (Fin n) → ℝ) × ℝ =>
        extendedPermanentOrder p.1 p.2) :=
      measurable_permanentOrderOfKeys.comp
        (POrder.measurePreserving_extendKeysWithPhantom (Option (Fin n))).measurable
    have hΦ_meas : Measurable Φ :=
      (Measurable.of_discrete (f := simInitOfOrder)).comp hext_meas
    refine ⟨Φ, hΦ_meas, ?_, fun _ => rfl, fun _ _ => by simp [Φ, simInitOfOrder, st0, toRealHistory, alg1Run, alg1Init],
      fun _ _ => by simp [Φ, simInitOfOrder, historyPosCuts], ?_⟩
    · change Measure.map (simInitOfOrder ∘ fun p : (Option (Fin n) → ℝ) × ℝ =>
          extendedPermanentOrder p.1 p.2)
        ((keyMeasure (Option (Fin n))).prod uniformUnitMeasure) =
        (simInit n).toMeasure
      rw [← Measure.map_map (Measurable.of_discrete (f := simInitOfOrder)) hext_meas,
        POrder.map_extendedPermanentOrder_eq (Option (Fin n))]
      unfold simInit
      refine P4Aux.measure_eq_pmf_toMeasure_of_singleton _ _ fun s => ?_
      rw [Measure.map_apply (Measurable.of_discrete (f := simInitOfOrder))
          (measurableSet_singleton s),
        ← lintegral_indicator_one (s := simInitOfOrder ⁻¹' {s}) trivial,
        P4Aux.pmf_toMeasure_lintegral, PMF.map_apply]
      refine tsum_congr fun π => ?_
      by_cases h : s = simInitOfOrder π
      · simp [Set.indicator, h]
      · simp [Set.indicator, h, Ne.symm h]
    · have hinv0 : StateInvariant st0 := stateInvariant_run n (toRealHistory [])
      have hrec0 : ∀ᵐ ω ∂st0.μ, ∀ i : Option (Fin n),
          0 < st0.μ {ω' | st0.record ω' i = st0.record ω i} :=
        ae_all_iff.mpr fun i => ae_measure_fiber_pos (hinv0.meas_record i)
      have hrec0' : ∀ᵐ p ∂st0.withPhantomMeasure, ∀ i : Option (Fin n),
          0 < st0.μ {ω' | st0.record ω' i = st0.record p.1 i} :=
        (measurePreserving_fst (μ := st0.μ) (ν := uniformUnitMeasure)).quasiMeasurePreserving.ae hrec0
      filter_upwards [hrec0'] with p hp i w
      let ν : Measure st0.Ω :=
        ProbabilityTheory.cond st0.μ {ω' | st0.record ω' i = st0.record p.1 i}
      haveI : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure (hp i).ne'
      change (simCoverage (Φ p) i w : ℝ) = ν.real {ω' | w ≤ st0.value ω' i}
      refine P4Aux.simCoverage_eq_measureReal_all ν (fun ω' => st0.value ω' i) (Φ p) i
        (by simp [Φ, simInitOfOrder]) (by simp [Φ, simInitOfOrder])
        (fun ω' => ⟨0, by simp, by simp [st0, toRealHistory, alg1Run, alg1Init]⟩)
        (by simp [Φ, simInitOfOrder]) w
  | append_singleton hist pair ih =>
    rcases pair with ⟨arr, act⟩
    let st := alg1Run n (toRealHistory hist)
    let act' := act.toSelectionAction
    let arr' := arr.toArrival
    let st' := alg1Step st arr' act'
    letI := st.instMeasurableSpace
    letI := st.isProbabilityMeasure
    letI := st'.instMeasurableSpace
    letI := st'.isProbabilityMeasure
    let μ_coins : Measure ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) :=
      (keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n)))
    have hinv : StateInvariant st := stateInvariant_run n (toRealHistory hist)
    have hinv' : StateInvariant st' := stateInvariant_step hinv arr' act'
    have hkeys_ord : ∀ ω : st.Ω, st.order ω = permanentOrderOfKeys (st.keys ω) :=
      (P4Aux.alg1Run_keys_inv n (toRealHistory hist)).2.1
    have hval_supp : ∀ (ω : st.Ω) (i : Option (Fin n)),
        ∃ q ∈ (0 : ℚ) :: historyPosCuts hist i, st.value ω i = (q : ℝ) :=
      alg1Run_value_mem_cuts n hist
    have hval_supp' : ∀ (ω : st'.Ω) (i : Option (Fin n)),
        ∃ q ∈ (0 : ℚ) :: historyPosCuts (hist ++ [(arr, act)]) i, st'.value ω i = (q : ℝ) := by
      have h := alg1Run_value_mem_cuts n (hist ++ [(arr, act)])
      rw [P4Aux.toRealHistory_append_singleton, P4Aux.alg1Run_append_singleton] at h
      exact h
    rcases ih with ⟨Φ, hΦ_meas, hΦ_map0, hΦ_ord, hΦ_val, hΦ_bins, hΦ_cov⟩
    have hΦ_map : Measure.map Φ st.withPhantomMeasure = (simRun n hist).toMeasure := hΦ_map0
    rw [P4Aux.toRealHistory_append_singleton, P4Aux.alg1Run_append_singleton]
    let Φ' : st'.Ω × ℝ → SimState n := fun q =>
      simUpdateState (Φ (q.1.1, q.2)) arr act (alg1Winner st act' q.1.1 q.1.2.1 q.1.2.2)
    have hΦ'_meas : Measurable Φ' := by
      letI : MeasurableSpace (Option (Option (Fin n))) := ⊤
      have hp_meas : Measurable (fun q : st'.Ω × ℝ => Φ (q.1.1, q.2)) := by
        change Measurable (fun q : (st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ))) × ℝ =>
          Φ (q.1.1, q.2))
        exact hΦ_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      have hw_meas : Measurable (fun q : st'.Ω × ℝ =>
          alg1Winner st act' q.1.1 q.1.2.1 q.1.2.2) :=
        (measurable_alg1Winner st hinv act').comp measurable_fst
      exact measurable_of_countable_discrete
        (f := fun s J => simUpdateState s arr act J)
        (fun s => Measurable.of_discrete) hp_meas hw_meas
    have hΦ'_ord : ∀ q, (Φ' q).order = extendedPermanentOrder (st'.keys q.1) q.2 :=
      fun q => hΦ_ord (q.1.1, q.2)
    have hΦ'_val : ∀ q i, (((Φ' q).vertex i).value : ℝ) = st'.value q.1 i := by
      intro q i
      dsimp [Φ', simUpdateState, updateVertexSimState, st', alg1Step, arr', act']
      split_ifs
      · rw [Rat.cast_max, hΦ_val (q.1.1, q.2) i, P3.ratVertexWeight_cast]
      · exact hΦ_val (q.1.1, q.2) i
    have hΦ'_bins : ∀ q i,
        ((Φ' q).vertex i).bins.map LevelBin.upper = historyPosCuts (hist ++ [(arr, act)]) i := by
      intro q i
      dsimp [Φ']
      rw [P3.simUpdateState_bins_map_upper, hΦ_bins (q.1.1, q.2) i,
        P3.historyPosCuts_append_singleton]
    have hae_inj : ∀ᵐ p ∂st.withPhantomMeasure,
        Function.Injective (extendKeysWithPhantom (st.keys p.1) p.2) :=
      alg1Run_ae_ext_keys_inj n (toRealHistory hist)
    have hΦ'_map : Measure.map Φ' st'.withPhantomMeasure =
        (simRun n (hist ++ [(arr, act)])).toMeasure := by
      refine P4Aux.measure_eq_pmf_toMeasure_of_singleton _ _ fun s' => ?_
      rw [Measure.map_apply hΦ'_meas (measurableSet_singleton s')]
      let S' : Set ((st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ))) × ℝ) := Φ' ⁻¹' {s'}
      have hS'_meas : MeasurableSet S' := hΦ'_meas (measurableSet_singleton s')
      change ((st.μ.prod μ_coins).prod uniformUnitMeasure) S' = _
      rw [P4Aux.prod_swap_right_apply st.μ μ_coins uniformUnitMeasure hS'_meas]
      have hae_supp : ∀ᵐ p ∂st.withPhantomMeasure, Φ p ∈ (simRun n hist).support := by
        have hmp : MeasurePreserving Φ st.withPhantomMeasure (simRun n hist).toMeasure :=
          ⟨hΦ_meas, hΦ_map⟩
        exact hmp.quasiMeasurePreserving.ae (P4Aux.pmf_ae_mem_support (simRun n hist))
      have hae_rec : ∀ᵐ p ∂st.withPhantomMeasure, ∀ i : Option (Fin n),
          0 < st.μ {ω' | st.record ω' i = st.record p.1 i} :=
        (measurePreserving_fst (μ := st.μ) (ν := uniformUnitMeasure)).quasiMeasurePreserving.ae
          (ae_all_iff.mpr fun i => ae_measure_fiber_pos (hinv.meas_record i))
      have hinner : ∀ᵐ p ∂st.withPhantomMeasure,
          μ_coins {c | ((p.1, c), p.2) ∈ S'} = (simStep (Φ p) arr act) s' := by
        filter_upwards [hae_supp, hae_inj, hΦ_cov, hae_rec] with p hsupp hinj hcov hrec
        set s := Φ p
        set ω := p.1
        have hs_ord : s.order = extendedPermanentOrder (st.keys ω) p.2 := hΦ_ord p
        have hord : restrictOrder s.order = st.order ω := by
          rw [hs_ord, POrder.restrictOrder_extendedPermanentOrder_of_inj hinj, hkeys_ord ω]
        have hprob : ∀ i : Option (Fin n),
            (uniformUnitMeasure.prod uniformUnitMeasure)
              {uz | P12.entryBitPair st act' ω i uz = true} =
              bernoulliOfReal (simEntryProb s act i : ℝ) true := by
          intro i
          by_cases hdi : act.d i ≤ 0
          · have hnot : ¬ (0 < act'.d i) := by
              change ¬ (0 < (act.d i : ℝ))
              exact not_lt.mpr (by exact_mod_cast hdi)
            have hempty : {uz : ℝ × ℝ | P12.entryBitPair st act' ω i uz = true} = ∅ := by
              ext uz; simp [P12.entryBitPair, hnot]
            have hep0 : simEntryProb s act i = 0 := by simp [simEntryProb, hdi]
            rw [hempty, measure_empty, hep0, Rat.cast_zero,
              P12.bernoulliOfReal_true_of_mem le_rfl zero_le_one, ENNReal.ofReal_zero]
          · have hdi_pos : 0 < act.d i := lt_of_not_ge hdi
            have hdiR_pos : 0 < act'.d i := by
              change (0 : ℝ) < (act.d i : ℝ); exact_mod_cast hdi_pos
            rcases P3.part3 n hist s hsupp i with
              ⟨_, _, _, hbins_bd, hsort_u, _, _, _, hab0, hab_lt, hab1, hval_mem, hep_bd, _, _, _⟩
            have hpos_u : ∀ b ∈ (s.vertex i).bins, 0 < b.upper := fun b hb => (hbins_bd b hb).1
            have hval_in : (s.vertex i).value ∈ (0 : ℚ) :: (s.vertex i).bins.map LevelBin.upper := by
              rw [← P3.atomsOfBins_map_fst]
              exact List.mem_map_of_mem (f := Prod.fst) hval_mem
            set ab := quantileInterval (s.vertex i).bins (s.vertex i).value
            obtain ⟨hab1_eq, hab_sub_eq⟩ :=
              P3.quantileInterval_eq_simCoverage s i hpos_u hsort_u hval_in
            let ν : Measure st.Ω :=
              ProbabilityTheory.cond st.μ {ω' | st.record ω' i = st.record ω i}
            haveI : IsProbabilityMeasure ν :=
              ProbabilityTheory.cond_isProbabilityMeasure (hrec i).ne'
            have hs_bins : (s.vertex i).bins.map LevelBin.upper = historyPosCuts hist i :=
              hΦ_bins p i
            have hs_val : ((s.vertex i).value : ℝ) = st.value ω i := hΦ_val p i
            have hsupp_i : ∀ ω', ∃ q ∈ (0 : ℚ) :: (s.vertex i).bins.map LevelBin.upper,
                st.value ω' i = (q : ℝ) := by
              rw [hs_bins]; exact fun ω' => hval_supp ω' i
            have hatom_eq : (simAtomProb s i (st.value ω i) : ℝ) =
                condProb st.μ (fun ω' => st.record ω' i) (st.record ω i)
                  {ω' | st.value ω' i = st.value ω i} :=
              P4Aux.simAtomProb_eq_measureReal_all ν (hinv.meas_value i) s i hpos_u hsort_u
                hsupp_i (fun w => hcov i w) (st.value ω i)
            have ha_eq : (ab.1 : ℝ) =
                condProb st.μ (fun ω' => st.record ω' i) (st.record ω i)
                  {ω' | st.value ω' i < st.value ω i} := by
              dsimp only [ab]
              rw [hab1_eq, Rat.cast_sub, Rat.cast_one, hs_val, hcov i (st.value ω i),
                P4Aux.condProb_lt_eq_one_sub_condCoverage st hinv i (st.value ω i) ω (hrec i)]
            have hba_eq : (ab.2 : ℝ) - (ab.1 : ℝ) =
                condProb st.μ (fun ω' => st.record ω' i) (st.record ω i)
                  {ω' | st.value ω' i = st.value ω i} := by
              dsimp only [ab]
              rw [← Rat.cast_sub, hab_sub_eq, hs_val, hatom_eq]
            have hset_eq : {uz : ℝ × ℝ | P12.entryBitPair st act' ω i uz = true} =
                {uz : ℝ × ℝ | uz.2 < deriv (act'.Z i (st.order ω))
                  ((ab.1 : ℝ) + uz.1 * ((ab.2 : ℝ) - (ab.1 : ℝ))) /
                  (alg1PredMass act'.d (st.order ω) i + act'.d i)} := by
              ext uz
              have hq : st.condQuantile i ω uz.1 =
                  (ab.1 : ℝ) + uz.1 * ((ab.2 : ℝ) - (ab.1 : ℝ)) := by
                unfold SelectionState.condQuantile UL.condQuantile
                dsimp only
                rw [hba_eq, ha_eq]
              simp only [Set.mem_setOf_eq, P12.entryBitPair, hdiR_pos, ↓reduceIte, hq,
                ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not]
            have hx0 : 0 ≤ alg1PredMass act'.d (st.order ω) i :=
              P12.alg1PredMass_nonneg act' (st.order ω) i
            have hy_pos : 0 < alg1PredMass act'.d (st.order ω) i + act'.d i := by linarith
            have hZ : IsControl (act'.d i) (alg1PredMass act'.d (st.order ω) i)
                (act'.Z i (st.order ω)) := act'.isControl i (st.order ω) hdiR_pos
            have hab0R : (0 : ℝ) ≤ (ab.1 : ℝ) := by exact_mod_cast hab0
            have hab_ltR : (ab.1 : ℝ) < (ab.2 : ℝ) := by exact_mod_cast hab_lt
            have hab1R : (ab.2 : ℝ) ≤ (1 : ℝ) := by exact_mod_cast hab1
            rw [hset_eq, P12.atom_entry_pair_measure hZ hab0R hab_ltR hab1R hy_pos rfl]
            have hep_eq : (simEntryProb s act i : ℝ) =
                (act'.Z i (st.order ω) (ab.2 : ℝ) - act'.Z i (st.order ω) (ab.1 : ℝ)) /
                  ((alg1PredMass act'.d (st.order ω) i + act'.d i) *
                    ((ab.2 : ℝ) - (ab.1 : ℝ))) := by
              have hsub_not : ¬ ((quantileInterval (s.vertex i).bins (s.vertex i).value).2 -
                  (quantileInterval (s.vertex i).bins (s.vertex i).value).1 ≤ 0) :=
                not_le.mpr (sub_pos.mpr hab_lt)
              unfold simEntryProb
              dsimp only
              rw [if_neg hdi, if_neg hsub_not]
              simp only [hord, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_add,
                P3.evalRatControl_cast, alg1PredMass_rat_cast]
              rfl
            have hep0 : (0 : ℝ) ≤ (simEntryProb s act i : ℝ) := by exact_mod_cast (hep_bd act).1
            have hep1 : (simEntryProb s act i : ℝ) ≤ (1 : ℝ) := by exact_mod_cast (hep_bd act).2
            rw [P12.bernoulliOfReal_true_of_mem hep0 hep1, hep_eq]
        have hwin := P12.alg1Winner_coins_eq_simSampleWinner st s act ω hord hprob
        have hW_meas : ∀ J : Option (Option (Fin n)),
            MeasurableSet {c : (Option (Fin n) → ℝ) × (Option (Fin n) → ℝ) |
              alg1Winner st act' ω c.1 c.2 = J} := by
          intro J
          letI : MeasurableSpace (Option (Option (Fin n))) := ⊤
          have hm : Measurable (fun c : (Option (Fin n) → ℝ) × (Option (Fin n) → ℝ) =>
              alg1Winner st act' ω c.1 c.2) :=
            (measurable_alg1Winner st hinv act').comp measurable_prodMk_left
          exact hm (t := {J}) trivial
        have hpart : {c : (Option (Fin n) → ℝ) × (Option (Fin n) → ℝ) |
            ((p.1, c), p.2) ∈ S'} =
            ⋃ J : Option (Option (Fin n)),
              if s' = simUpdateState s arr act J then
                {c | alg1Winner st act' ω c.1 c.2 = J}
              else ∅ := by
          ext c
          simp only [Set.mem_setOf_eq, S', Set.mem_preimage, Set.mem_singleton_iff, Φ', s, ω,
            Set.mem_iUnion]
          constructor
          · intro h
            exact ⟨alg1Winner st act' p.1 c.1 c.2, by simp [h.symm]⟩
          · rintro ⟨J, hJ⟩
            by_cases hs : s' = simUpdateState (Φ p) arr act J
            · simp only [hs, ↓reduceIte, Set.mem_setOf_eq] at hJ
              rw [hJ, hs]
            · simp [hs] at hJ
        have hdisj : Pairwise (fun J₁ J₂ : Option (Option (Fin n)) =>
            Disjoint
              (if s' = simUpdateState s arr act J₁ then
                {c : (Option (Fin n) → ℝ) × (Option (Fin n) → ℝ) |
                  alg1Winner st act' ω c.1 c.2 = J₁} else ∅)
              (if s' = simUpdateState s arr act J₂ then
                {c : (Option (Fin n) → ℝ) × (Option (Fin n) → ℝ) |
                  alg1Winner st act' ω c.1 c.2 = J₂} else ∅)) := by
          intro J₁ J₂ hne
          rw [Set.disjoint_left]
          intro c h1 h2
          split_ifs at h1 h2
          · simp only [Set.mem_setOf_eq] at h1 h2
            exact hne (h1.symm.trans h2)
          all_goals simp at h1 h2
        rw [hpart, measure_iUnion hdisj (fun J => by
          split_ifs
          · exact hW_meas J
          · exact MeasurableSet.empty)]
        rw [simStep, PMF.map_apply]
        refine tsum_congr fun J => ?_
        by_cases hs : s' = simUpdateState s arr act J
        · simp only [hs, ↓reduceIte]; exact hwin J
        · simp [hs]
      change ∫⁻ p, μ_coins {c | ((p.1, c), p.2) ∈ S'} ∂st.withPhantomMeasure = _
      rw [lintegral_congr_ae hinner]
      have hg_meas : Measurable (fun s : SimState n => (simStep s arr act) s') :=
        Measurable.of_discrete
      rw [← lintegral_map hg_meas hΦ_meas, hΦ_map, P4Aux.pmf_toMeasure_lintegral,
        P4Aux.simRun_append_singleton, PMF.bind_apply]
    have hΦ'_cov : ∀ᵐ q ∂st'.withPhantomMeasure,
        ∀ i : Option (Fin n), ∀ w : ℝ,
          (simCoverage (Φ' q) i w : ℝ) = st'.condCoverage i w q.1 := by
      have hae_inj' : ∀ᵐ q ∂st'.withPhantomMeasure,
          Function.Injective (extendKeysWithPhantom (st.keys q.1.1) q.2) :=
        P4Aux.ae_prod_swap_right_fst st.μ μ_coins uniformUnitMeasure hae_inj
      have hae_cov' : ∀ᵐ q ∂st'.withPhantomMeasure,
          ∀ i : Option (Fin n), ∀ w : ℝ,
            (simCoverage (Φ (q.1.1, q.2)) i w : ℝ) = st.condCoverage i w q.1.1 :=
        P4Aux.ae_prod_swap_right_fst st.μ μ_coins uniformUnitMeasure hΦ_cov
      have hae_rec' : ∀ᵐ q ∂st'.withPhantomMeasure, ∀ i : Option (Fin n),
          0 < st'.μ {ω' | st'.record ω' i = st'.record q.1 i} :=
        (measurePreserving_fst (μ := st'.μ) (ν := uniformUnitMeasure)).quasiMeasurePreserving.ae
          (ae_all_iff.mpr fun i => ae_measure_fiber_pos (hinv'.meas_record i))
      have hlem_base := (h_lem_4_2 n (toRealHistory hist) arr' act').2
      have hae_lem_st' : ∀ᵐ p' ∂st'.μ, ∀ (i : Option (Fin n)) (u : ℚ),
          0 < u →
          let t := act'.d i
          let σ : ℝ := if (u : ℝ) ≤ vertexWeight arr' i then 1 else 0
          let x := alg1PredMass act'.d (st.order p'.1) i
          let y := x + t
          let Z := act'.Z i (st.order p'.1)
          let r := st.condUncovered i (u : ℝ) p'.1
          let K_i := alg1EarlierWinner (st.order p'.1) (alg1Winner st act' p'.1 p'.2.1 p'.2.2) i
          (0 < t →
            (0 < x → K_i ≠ none → st'.condCoverage i (u : ℝ) p' = 1 - (y * r - Z r) / x) ∧
            (K_i = none →
              st'.condCoverage i (u : ℝ) p' = 1 - ((1 - y) * r + (1 - σ) * Z r) / (1 - x))) ∧
          (t = 0 → st'.condCoverage i (u : ℝ) p' = st.condCoverage i (u : ℝ) p'.1) := by
        refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun u => ?_
        by_cases hu : 0 < u
        · have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
          have hl := hlem_base i (u : ℝ) huR
          by_cases ht : 0 < act'.d i
          · filter_upwards [hl.1 ht] with p' hp'
            rcases hp' with ⟨_, _, _, _, _, hbr1, hbr0⟩
            refine fun _ => ⟨fun _ => ⟨hbr1, fun hK => ?_⟩, fun h0 => absurd h0 ht.ne'⟩
            convert hbr0 hK
          · have ht0 : act'.d i = 0 := le_antisymm (not_lt.mp ht) (act'.d_mem_simplex.1 i)
            filter_upwards [hl.2 ht0] with p' hp'
            exact fun _ => ⟨fun hpos => absurd hpos ht, fun _ => hp'⟩
        · exact ae_of_all _ fun _ hpos => absurd hpos hu
      have hae_lem : ∀ᵐ q ∂st'.withPhantomMeasure, ∀ (i : Option (Fin n)) (u : ℚ),
          0 < u →
          let t := act'.d i
          let σ : ℝ := if (u : ℝ) ≤ vertexWeight arr' i then 1 else 0
          let x := alg1PredMass act'.d (st.order q.1.1) i
          let y := x + t
          let Z := act'.Z i (st.order q.1.1)
          let r := st.condUncovered i (u : ℝ) q.1.1
          let K_i := alg1EarlierWinner (st.order q.1.1)
            (alg1Winner st act' q.1.1 q.1.2.1 q.1.2.2) i
          (0 < t →
            (0 < x → K_i ≠ none → st'.condCoverage i (u : ℝ) q.1 = 1 - (y * r - Z r) / x) ∧
            (K_i = none →
              st'.condCoverage i (u : ℝ) q.1 = 1 - ((1 - y) * r + (1 - σ) * Z r) / (1 - x))) ∧
          (t = 0 → st'.condCoverage i (u : ℝ) q.1 = st.condCoverage i (u : ℝ) q.1.1) :=
        (measurePreserving_fst (μ := st'.μ) (ν := uniformUnitMeasure)).quasiMeasurePreserving.ae
          hae_lem_st'
      filter_upwards [hae_inj', hae_cov', hae_rec', hae_lem] with q hinj hcov hrec hlem i w
      let ν' : Measure st'.Ω :=
        ProbabilityTheory.cond st'.μ {ω' | st'.record ω' i = st'.record q.1 i}
      haveI : IsProbabilityMeasure ν' := ProbabilityTheory.cond_isProbabilityMeasure (hrec i).ne'
      have hpos' : ∀ b ∈ ((Φ' q).vertex i).bins, 0 < b.upper := by
        intro b hb
        refine P3.historyPosCuts_pos (hist ++ [(arr, act)]) i b.upper ?_
        rw [← hΦ'_bins q i]
        exact List.mem_map_of_mem hb
      have hsort' : (((Φ' q).vertex i).bins.map LevelBin.upper).Pairwise (· < ·) := by
        rw [hΦ'_bins q i]
        exact P3.historyPosCuts_pairwise_lt (hist ++ [(arr, act)]) i
      have hsupp' : ∀ ω', ∃ r ∈ (0 : ℚ) :: ((Φ' q).vertex i).bins.map LevelBin.upper,
          st'.value ω' i = (r : ℝ) := by
        rw [hΦ'_bins q i]
        exact fun ω' => hval_supp' ω' i
      change (simCoverage (Φ' q) i w : ℝ) = ν'.real {ω' | w ≤ st'.value ω' i}
      refine P4Aux.simCoverage_eq_measureReal_all ν' (fun ω' => st'.value ω' i) (Φ' q) i
        hpos' hsort' hsupp' (fun u hu => ?_) w
      have hu_pos : 0 < u := by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hu
        exact hpos' b hb
      have huR_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_pos
      set s := Φ (q.1.1, q.2)
      set J := alg1Winner st act' q.1.1 q.1.2.1 q.1.2.2
      have hs_bins : (s.vertex i).bins.map LevelBin.upper = historyPosCuts hist i :=
        hΦ_bins (q.1.1, q.2) i
      have hs_ord : s.order = extendedPermanentOrder (st.keys q.1.1) q.2 :=
        hΦ_ord (q.1.1, q.2)
      have hpos_s : ∀ b ∈ (s.vertex i).bins, 0 < b.upper := by
        intro b hb
        refine P3.historyPosCuts_pos hist i b.upper ?_
        rw [← hs_bins]
        exact List.mem_map_of_mem hb
      have hsort_s : ((s.vertex i).bins.map LevelBin.upper).Pairwise (· < ·) := by
        rw [hs_bins]
        exact P3.historyPosCuts_pairwise_lt hist i
      have hord : restrictOrder s.order = st.order q.1.1 := by
        rw [hs_ord, POrder.restrictOrder_extendedPermanentOrder_of_inj hinj,
          hkeys_ord q.1.1]
      have hstep := P3.simUpdateState_coverage_step s arr act J i hpos_s hsort_s (u : ℝ) huR_pos
      have hlu := hlem i u hu_pos
      change (simCoverage (simUpdateState s arr act J) i (u : ℝ) : ℝ) =
        st'.condCoverage i (u : ℝ) q.1
      have hcov_u : (simCoverage s i (u : ℝ) : ℝ) = st.condCoverage i (u : ℝ) q.1.1 :=
        hcov i (u : ℝ)
      have hr_u : 1 - (simCoverage s i (u : ℝ) : ℝ) = st.condUncovered i (u : ℝ) q.1.1 := by
        rw [hcov_u]; rfl
      by_cases hdi : 0 < act.d i
      · have hdiR : 0 < act'.d i := by change (0 : ℝ) < (act.d i : ℝ); exact_mod_cast hdi
        obtain ⟨hs1, hs0⟩ := hstep.2 hdi
        obtain ⟨hl1, hl0⟩ := hlu.1 hdiR
        by_cases hearl : ∃ j, J = some j ∧ (st.order q.1.1).precedes j i
        · obtain ⟨j, hJj, hprec⟩ := hearl
          have hbit : alg1EntryBit st act' q.1.1 q.1.2.1 q.1.2.2 j = true :=
            P12.alg1Winner_eq_some_imp_entryBit st act' q.1.1 q.1.2.1 q.1.2.2 hJj
          have hx_pos : 0 < alg1PredMass act'.d (st.order q.1.1) i :=
            P4Aux.alg1PredMass_pos_of_winner_prec st act' q.1.1 q.1.2.1 q.1.2.2 hbit hprec
          have hK_ne : alg1EarlierWinner (st.order q.1.1) J i ≠ none := by
            have hlt : (st.order q.1.1).rank j < (st.order q.1.1).rank i := hprec
            simp [alg1EarlierWinner, hJj, hlt]
          have hs1' := hs1 ⟨j, hJj, hord.symm ▸ hprec⟩ (by simpa [hord] using hx_pos)
          have hl1' := hl1 hx_pos hK_ne
          rw [hs1', hl1']
          simp only [hord, hr_u]
          rfl
        · have hno : ∀ j, J = some j → ¬ (restrictOrder s.order).precedes j i := by
            intro j hJj hprec
            exact hearl ⟨j, hJj, hord ▸ hprec⟩
          have hK_eq : alg1EarlierWinner (st.order q.1.1) J i = none := by
            cases hJ : J with
            | none => rfl
            | some j =>
              have hnot : ¬ (st.order q.1.1).rank j < (st.order q.1.1).rank i :=
                fun hlt => hearl ⟨j, hJ, hlt⟩
              simp [alg1EarlierWinner, hnot]
          have hs0' := (hs0 hno).2
          have hl0' := hl0 hK_eq
          rw [hs0', hl0']
          have hσ : relevanceBit arr.toArrival i (u : ℝ) =
              if (u : ℝ) ≤ vertexWeight arr' i then 1 else 0 := by
            simp [relevanceBit, IsRelevantArrival, arr']
          simp only [hord, hr_u, hσ]
          rfl
      · have hdi0 : act.d i = 0 := le_antisymm (not_lt.mp hdi) (act.d_nonneg i)
        have hdiR0 : act'.d i = 0 := by change (act.d i : ℝ) = 0; simp [hdi0]
        have hs_z := hstep.1 hdi0
        rw [hs_z, hcov_u, hlu.2 hdiR0]
    exact ⟨Φ', hΦ'_meas, hΦ'_map, hΦ'_ord, hΦ'_val, hΦ'_bins, hΦ'_cov⟩

/-! ### Part 4a: Distributional equivalence with Algorithm 1 (with phantom) -/

theorem part4a (h_lem_4_2 : S_lem_4_2) :
    ∀ (n : ℕ) (history : List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n)),
      let realHist := ClmETrajectory.toRealHistory history
      let stAlg := alg1Run n realHist
      letI := stAlg.instMeasurableSpace
      let obsAlg : stAlg.Ω × ℝ →
          PermanentOrder (Option (Fin n)) ×
            (Option (Fin n) → OfflineWithPhantom n → Fin 2) ×
            (Option (Fin n) → ℝ) ×
            (Option (Fin n) → ℝ → ℝ) ×
            (Option (Fin n) → ℝ → ℝ) :=
        fun p =>
          (stAlg.order p.1,
           fun i B => stAlg.rivalIndicator i B p,
           stAlg.value p.1,
           fun i w => stAlg.condCoverage i w p.1,
           fun i u => condProb stAlg.μ (fun ω1 => stAlg.record ω1 i) (stAlg.record p.1 i)
             {ω1 | stAlg.value ω1 i = u})
      let obsSim : ClmETrajectory.SimState n →
          PermanentOrder (Option (Fin n)) ×
            (Option (Fin n) → OfflineWithPhantom n → Fin 2) ×
            (Option (Fin n) → ℝ) ×
            (Option (Fin n) → ℝ → ℝ) ×
            (Option (Fin n) → ℝ → ℝ) :=
        fun st =>
          (ClmETrajectory.restrictOrder st.order,
           fun i B => rivalIndicator st.order.precedes B (.base i),
           fun i => ((st.vertex i).value : ℝ),
           fun i w => (ClmETrajectory.simCoverage st i w : ℝ),
           fun i u => (ClmETrajectory.simAtomProb st i u : ℝ))
      Measure.map obsAlg stAlg.withPhantomMeasure =
        Measure.map obsSim (ClmETrajectory.simRun n history).toMeasure := by
  intro n history realHist stAlg obsAlg obsSim
  letI := stAlg.instMeasurableSpace
  letI := stAlg.isProbabilityMeasure
  haveI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbability
  have hinv : StateInvariant stAlg := stateInvariant_run n realHist
  have hkeys_ord : ∀ ω : stAlg.Ω, stAlg.order ω = permanentOrderOfKeys (stAlg.keys ω) :=
    (P4Aux.alg1Run_keys_inv n realHist).2.1
  obtain ⟨Φ, hΦ_meas, hΦ_map0, hΦ_ord0, hΦ_val, hΦ_bins, hΦ_cov⟩ :=
    coupled_alg1Run h_lem_4_2 n history
  have hΦ_map : Measure.map Φ stAlg.withPhantomMeasure = (simRun n history).toMeasure := hΦ_map0
  have hΦ_ord : ∀ p : stAlg.Ω × ℝ,
      (Φ p).order = extendedPermanentOrder (stAlg.keys p.1) p.2 := hΦ_ord0
  have hae_inj : ∀ᵐ p ∂stAlg.withPhantomMeasure,
      Function.Injective (extendKeysWithPhantom (stAlg.keys p.1) p.2) :=
    alg1Run_ae_ext_keys_inj n realHist
  have hae_rec : ∀ᵐ p ∂stAlg.withPhantomMeasure, ∀ i : Option (Fin n),
      0 < stAlg.μ {ω' | stAlg.record ω' i = stAlg.record p.1 i} :=
    (measurePreserving_fst (μ := stAlg.μ) (ν := uniformUnitMeasure)).quasiMeasurePreserving.ae
      (ae_all_iff.mpr fun i => ae_measure_fiber_pos (hinv.meas_record i))
  have hae_eq : obsAlg =ᵐ[stAlg.withPhantomMeasure] obsSim ∘ Φ := by
    filter_upwards [hae_inj, hΦ_cov, hae_rec] with p hinj hcov hrec
    dsimp [obsAlg, obsSim, Function.comp_apply]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · rw [hΦ_ord p, POrder.restrictOrder_extendedPermanentOrder_of_inj hinj, hkeys_ord p.1]
    · funext i B
      dsimp only
      rw [hΦ_ord p, POrder.rivalIndicator_extendedPermanentOrder_of_inj hinj i B]
      unfold SelectionState.rivalIndicator
      rw [hkeys_ord p.1]
    · funext i; exact (hΦ_val p i).symm
    · funext i w; exact (hcov i w).symm
    · funext i u
      let ν : Measure stAlg.Ω :=
        ProbabilityTheory.cond stAlg.μ {ω' | stAlg.record ω' i = stAlg.record p.1 i}
      haveI : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure (hrec i).ne'
      have hpos : ∀ b ∈ ((Φ p).vertex i).bins, 0 < b.upper := by
        intro b hb
        refine P3.historyPosCuts_pos history i b.upper ?_
        rw [← hΦ_bins p i]; exact List.mem_map_of_mem hb
      have hsort : (((Φ p).vertex i).bins.map LevelBin.upper).Pairwise (· < ·) := by
        rw [hΦ_bins p i]; exact P3.historyPosCuts_pairwise_lt history i
      have hsupp : ∀ ω', ∃ q ∈ (0 : ℚ) :: ((Φ p).vertex i).bins.map LevelBin.upper,
          stAlg.value ω' i = (q : ℝ) := by
        rw [hΦ_bins p i]; exact fun ω' => alg1Run_value_mem_cuts n history ω' i
      exact (P4Aux.simAtomProb_eq_measureReal_all ν (hinv.meas_value i) (Φ p) i
        hpos hsort hsupp (fun w => hcov i w) u).symm
  rw [Measure.map_congr hae_eq, ← Measure.map_map Measurable.of_discrete hΦ_meas, hΦ_map]

/-! ### Part 4b: Exact evaluation of potential (10) -/

theorem part4b (h_lem_4_2 : S_lem_4_2) :
    ∀ (n : ℕ) (T : CostTable)
        (history : List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n))
        (i : Option (Fin n)),
      (∀ w : ℝ, 0 < w →
        ClmETrajectory.simLevelPotential T history i w =
          potentialLevel T (ClmETrajectory.toRealHistory history) i w) ∧
      (T.Valid →
        ClmETrajectory.simPotential T history i =
          potential T (ClmETrajectory.toRealHistory history) i ∧
        potential T (ClmETrajectory.toRealHistory history) i =
          ClmETrajectory.simPotentialSum T history i) := by
  intro n T history i
  let realHist := toRealHistory history
  let stAlg := alg1Run n realHist
  letI := stAlg.instMeasurableSpace
  letI := stAlg.isProbabilityMeasure
  haveI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbability
  have hkeys_ord : ∀ ω : stAlg.Ω, stAlg.order ω = permanentOrderOfKeys (stAlg.keys ω) :=
    (P4Aux.alg1Run_keys_inv n realHist).2.1
  obtain ⟨Φ, hΦ_meas, hΦ_map0, hΦ_ord0, _, _, hΦ_cov⟩ :=
    coupled_alg1Run h_lem_4_2 n history
  have hΦ_map : Measure.map Φ stAlg.withPhantomMeasure = (simRun n history).toMeasure := hΦ_map0
  have hΦ_ord : ∀ p : stAlg.Ω × ℝ,
      (Φ p).order = extendedPermanentOrder (stAlg.keys p.1) p.2 := hΦ_ord0
  have hae_supp := P4Aux.pmf_ae_mem_support (simRun n history)
  have hae_inj : ∀ᵐ p ∂stAlg.withPhantomMeasure,
      Function.Injective (extendKeysWithPhantom (stAlg.keys p.1) p.2) :=
    alg1Run_ae_ext_keys_inj n realHist
  have hlevel : ∀ w : ℝ, 0 < w →
      simLevelPotential T history i w = potentialLevel T realHist i w := by
    intro w hw
    let q := exposure realHist i w
    let X := indepCoverage realHist i w
    unfold simLevelPotential potentialLevel stateLevelPotential
    congr 1
    · refine Finset.sup'_congr _ rfl fun B _ => ?_
      let g : SimState n → ℝ := fun st =>
        T.eval (st.order.keyClass (.base i))
          (rivalIndicator st.order.precedes B (.base i))
          q (simCoverage st i w : ℝ)
      have h1 : (∫ st : SimState n,
          T.eval (st.order.keyClass (.base i))
            (rivalIndicator st.order.precedes B (.base i))
            (simExposure st i w : ℝ) (simCoverage st i w : ℝ)
          ∂(simRun n history).toMeasure) =
          ∫ st : SimState n, g st ∂(simRun n history).toMeasure := by
        refine integral_congr_ae ?_
        filter_upwards [hae_supp] with st hst
        rcases P3.part3 n history st hst i with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hexp, _⟩
        dsimp [g, q, realHist]
        rw [(hexp w hw).1]
      rw [h1, ← hΦ_map, integral_map hΦ_meas.aemeasurable
        (Measurable.of_discrete (f := g)).aestronglyMeasurable]
      unfold rivalExpectedCost
      refine integral_congr_ae ?_
      filter_upwards [hae_inj, hΦ_cov] with p hinj hcov
      dsimp [g]
      have hcls : (Φ p).order.keyClass (.base i) = (stAlg.order p.1).keyClass i := by
        rw [hΦ_ord p, hkeys_ord p.1]
        rfl
      have hriv : rivalIndicator (Φ p).order.precedes B (.base i) =
          stAlg.rivalIndicator i B p := by
        rw [hΦ_ord p, POrder.rivalIndicator_extendedPermanentOrder_of_inj hinj i B]
        unfold SelectionState.rivalIndicator
        rw [hkeys_ord p.1]
      change T.eval ((Φ p).order.keyClass (.base i))
          (rivalIndicator (Φ p).order.precedes B (.base i))
          q (simCoverage (Φ p) i w : ℝ) =
        T.eval ((stAlg.order p.1).keyClass i) (stAlg.rivalIndicator i B p)
          q (stAlg.condCoverage i w p.1)
      rw [hcls, hriv, hcov i w]
    · have hbase : (∫ st : SimState n,
          T.evalBaseline (simExposure st i w : ℝ) * (simIndepCoverage st i w : ℝ)
          ∂(simRun n history).toMeasure) =
          ∫ _st : SimState n, T.evalBaseline q * X ∂(simRun n history).toMeasure := by
        refine integral_congr_ae ?_
        filter_upwards [hae_supp] with st hst
        rcases P3.part3 n history st hst i with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hexp, _⟩
        dsimp [q, X, realHist]
        rw [(hexp w hw).1, (hexp w hw).2]
      rw [hbase, integral_const, probReal_univ, one_smul]
  refine ⟨hlevel, fun hT => ?_⟩
  have hpot : simPotential T history i = potential T realHist i := by
    unfold simPotential potential
    exact setIntegral_congr_fun measurableSet_Ioi fun w hw => hlevel w hw
  refine ⟨hpot, ?_⟩
  rw [← hpot]
  unfold simPotential simPotentialSum
  have hcuts_pos := P3.historyPosCuts_pos history i
  have hcuts_sort := P3.historyPosCuts_pairwise_lt history i
  have hsort0 : ((0 : ℚ) :: historyPosCuts history i).Pairwise (· < ·) :=
    List.pairwise_cons.mpr ⟨hcuts_pos, hcuts_sort⟩
  have htail : ∀ w : ℝ, ((0 : ℚ) : ℝ) < w →
      (∀ u ∈ historyPosCuts history i, (u : ℝ) < w) →
      simLevelPotential T history i w = 0 := by
    intro w hw hall
    have hw0 : ¬ w ≤ 0 := not_le.mpr (by simpa using hw)
    unfold simLevelPotential
    have hsup : ∀ B ∈ rivalsOf i,
        (∫ st : SimState n,
          T.eval (st.order.keyClass (.base i))
            (rivalIndicator st.order.precedes B (.base i))
            (simExposure st i w : ℝ) (simCoverage st i w : ℝ)
          ∂(simRun n history).toMeasure) = 0 := by
      intro B _
      rw [integral_eq_zero_of_ae]
      filter_upwards [hae_supp] with st hst
      rcases P3.part3 n history st hst i with
        ⟨_, _, hmap_u, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      have hnone : lookupBin w (st.vertex i).bins = none := by
        rw [P4Aux.lookupBin_eq_none_iff]
        intro b hb
        exact hall b.upper (hmap_u ▸ List.mem_map_of_mem hb)
      simp [simExposure, simCoverage, hw0, hnone, P4Aux.costTable_eval_zero_zero hT]
    have hbase : (∫ st : SimState n,
        T.evalBaseline (simExposure st i w : ℝ) * (simIndepCoverage st i w : ℝ)
        ∂(simRun n history).toMeasure) = 0 := by
      rw [integral_eq_zero_of_ae]
      filter_upwards [hae_supp] with st hst
      rcases P3.part3 n history st hst i with
        ⟨_, _, hmap_u, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      have hnone : lookupBin w (st.vertex i).bins = none := by
        rw [P4Aux.lookupBin_eq_none_iff]
        intro b hb
        exact hall b.upper (hmap_u ▸ List.mem_map_of_mem hb)
      simp [simIndepCoverage, hw0, hnone]
    rw [Finset.sup'_congr _ rfl hsup, Finset.sup'_const, hbase, sub_zero]
  have hconst : ∀ a b : ℚ, a ∈ (0 : ℚ) :: historyPosCuts history i →
      b ∈ historyPosCuts history i → a < b →
      (∀ c ∈ historyPosCuts history i, ¬ (a < c ∧ c < b)) →
      ∀ w ∈ Set.Ioc (a : ℝ) (b : ℝ),
        simLevelPotential T history i w = simLevelPotential T history i (b : ℝ) := by
    intro a b ha hb _ hgap w hw
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := by
      rcases List.mem_cons.mp ha with rfl | ham
      · simp
      · exact_mod_cast (hcuts_pos a ham).le
    have hw0 : ¬ w ≤ 0 := not_le.mpr (lt_of_le_of_lt ha0 hw.1)
    have hb0 : ¬ (b : ℝ) ≤ 0 := not_le.mpr (by exact_mod_cast hcuts_pos b hb)
    unfold simLevelPotential
    congr 1
    · refine Finset.sup'_congr _ rfl fun B _ => integral_congr_ae ?_
      filter_upwards [hae_supp] with st hst
      rcases P3.part3 n history st hst i with
        ⟨_, _, hmap_u, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      have hlu : lookupBin w (st.vertex i).bins = lookupBin (b : ℝ) (st.vertex i).bins :=
        P4Aux.lookupBin_eq_of_Ioc _ hw.1 hw.2 fun bn hbn =>
          hgap bn.upper (hmap_u ▸ List.mem_map_of_mem hbn)
      simp [simExposure, simCoverage, hw0, hb0, hlu]
    · refine integral_congr_ae ?_
      filter_upwards [hae_supp] with st hst
      rcases P3.part3 n history st hst i with
        ⟨_, _, hmap_u, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      have hlu : lookupBin w (st.vertex i).bins = lookupBin (b : ℝ) (st.vertex i).bins :=
        P4Aux.lookupBin_eq_of_Ioc _ hw.1 hw.2 fun bn hbn =>
          hgap bn.upper (hmap_u ▸ List.mem_map_of_mem hbn)
      simp [simExposure, simIndepCoverage, hw0, hb0, hlu]
  simpa using (P4Aux.integral_Ioi_eq_intervalSumAux (simLevelPotential T history i)
    0 (historyPosCuts history i) hsort0 htail hconst).2

end UL.Proof_clm_e_trajectory_Race2.P4
