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
set_option linter.unusedSimpArgs false

/-! Coupling of Algorithm 1 with the discrete simulation, for selection actions whose controls
agree with rational controls on `[0, 1]` (as the oracle's actions do), together with the joint law
of the states before and after an arrival. Adapted from the proof of Claim E.1
(`clm_e_trajectory/Race2/P4.lean`, where the marginal version is private). -/

namespace UL.Proof_clm_e_impl

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal
open UL.Proof_lem_4_2_Race2
open UL.ClmETrajectory
open UL.Proof_clm_e_trajectory_Race2

lemma alg1Run_ae_ext_keys_inj (n : ℕ) (hist : List (Arrival n × SelectionAction n)) :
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


/-- `act'` has the rational selection vector of `act`, and its controls agree with the rational
controls of `act` at rational points of `[0, 1]`. -/
structure ActRel {n : ℕ} (act : RatAction n) (act' : SelectionAction n) : Prop where
  d : ∀ i, act'.d i = (act.d i : ℝ)
  Z : ∀ i π, 0 < act.d i → ∀ r : ℚ, 0 ≤ r → r ≤ 1 →
    act'.Z i π (r : ℝ) = (evalRatControl (act.Z i π) r : ℝ)

lemma winner_coins_eq {n : ℕ}
    (st : SelectionState n) (s : ClmETrajectory.SimState n)
    (act : ClmETrajectory.RatAction n) (act' : SelectionAction n) (ω : st.Ω)
    (hord : ClmETrajectory.restrictOrder s.order = st.order ω)
    (hprob : ∀ i : Option (Fin n),
      (uniformUnitMeasure.prod uniformUnitMeasure)
        {uz | P12.entryBitPair st act' ω i uz = true} =
        ClmETrajectory.bernoulliOfReal (ClmETrajectory.simEntryProb s act i : ℝ) true)
    (J : Option (Option (Fin n))) :
    ((keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n))))
      {c | alg1Winner st act' ω c.1 c.2 = J} =
      (ClmETrajectory.simSampleWinner s act) J := by
  haveI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbability
  have hmp := P12.keyMeasure_prod_measurePreserving_pair (Option (Fin n))
  let π := ClmETrajectory.restrictOrder s.order
  have hnodup : π.scanOrder.Nodup :=
    List.nodup_ofFn.mpr π.rank.symm.injective
  let f : Option (Fin n) → ℝ × ℝ → Bool := P12.entryBitPair st act' ω
  have hf : ∀ i, Measurable (f i) := P12.measurable_entryBitPair st act' ω
  let T : Set (Option (Fin n) → ℝ × ℝ) :=
    {u | π.scanOrder.foldl (fun cur i => if f i (u i) then some i else cur) none = J}
  have hT_meas : MeasurableSet T := by
    letI : MeasurableSpace (Option (Option (Fin n))) := ⊤
    have hm : ∀ (l : List (Option (Fin n)))
        (init : (Option (Fin n) → ℝ × ℝ) → Option (Option (Fin n))),
        Measurable init →
        Measurable (fun u => l.foldl (fun cur i => if f i (u i) then some i else cur) (init u)) := by
      intro l
      induction l with
      | nil => intro init hi; exact hi
      | cons i rest ih =>
        intro init hi
        refine ih _ ?_
        refine Measurable.ite ?_ measurable_const hi
        exact ((hf i).comp (measurable_pi_apply i)) (measurableSet_singleton true)
    exact (hm π.scanOrder (fun _ => none) measurable_const) (t := {J}) trivial
  have hpre : {c : (Option (Fin n) → ℝ) × (Option (Fin n) → ℝ) |
      alg1Winner st act' ω c.1 c.2 = J} =
      (fun q => fun j => (q.1 j, q.2 j)) ⁻¹' T := by
    ext c
    simp only [Set.mem_setOf_eq, Set.mem_preimage, T, alg1Winner, ← hord, π, f,
      P12.alg1EntryBit_eq_entryBitPair]
  rw [hpre, ← Measure.map_apply hmp.measurable hT_meas, hmp.map_eq]
  exact P12.scan_foldl_pi_eq_pmf (fun _ => uniformUnitMeasure.prod uniformUnitMeasure)
    f hf (fun i => (ClmETrajectory.simEntryProb s act i : ℝ)) hprob π.scanOrder hnodup J

lemma ActRel.predMass {n : ℕ} {act : RatAction n} {act' : SelectionAction n} (h : ActRel act act')
    (π : PermanentOrder (Option (Fin n))) (i : Option (Fin n)) :
    ((∑ j : Option (Fin n), if π.rank j < π.rank i then act.d j else 0 : ℚ) : ℝ) =
      alg1PredMass act'.d π i := by
  unfold alg1PredMass
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [h.d]

lemma ActRel.toPredMass {n : ℕ} {act : RatAction n} {act' : SelectionAction n}
    (h : ActRel act act') (π : PermanentOrder (Option (Fin n))) (i : Option (Fin n)) :
    alg1PredMass act.toSelectionAction.d π i = alg1PredMass act'.d π i := by
  have : act.toSelectionAction.d = act'.d := funext fun j => (h.d j).symm
  rw [this]

/-- `Φ` couples the Algorithm 1 state `stAlg` (with phantom key) to the simulation of `history`. -/
structure CoupledVia {n : ℕ} (history : List (RatArrival n × RatAction n))
    (stAlg : SelectionState n) (Φ : stAlg.Ω × ℝ → SimState n) : Prop where
  meas : letI := stAlg.instMeasurableSpace; Measurable Φ
  map : letI := stAlg.instMeasurableSpace
    Measure.map Φ stAlg.withPhantomMeasure = (simRun n history).toMeasure
  order : ∀ p, (Φ p).order = extendedPermanentOrder (stAlg.keys p.1) p.2
  value : ∀ p i, (((Φ p).vertex i).value : ℝ) = stAlg.value p.1 i
  bins : ∀ p i, ((Φ p).vertex i).bins.map LevelBin.upper = historyPosCuts history i
  cov : letI := stAlg.instMeasurableSpace
    ∀ᵐ p ∂stAlg.withPhantomMeasure, ∀ i : Option (Fin n), ∀ w : ℝ,
      (simCoverage (Φ p) i w : ℝ) = stAlg.condCoverage i w p.1

/-- Values of `stAlg` lie on the offer cuts of `history`. -/
def ValuesOnCuts {n : ℕ} (history : List (RatArrival n × RatAction n))
    (stAlg : SelectionState n) : Prop :=
  ∀ (ω : stAlg.Ω) (i : Option (Fin n)),
    ∃ q ∈ (0 : ℚ) :: historyPosCuts history i, stAlg.value ω i = (q : ℝ)


lemma coupled_init (n : ℕ) :
    ∃ Φ : (alg1Run n []).Ω × ℝ → SimState n, CoupledVia [] (alg1Run n []) Φ := by
  classical
  haveI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbability
  haveI : IsProbabilityMeasure (keyMeasure (Option (Fin n))) :=
    keyMeasure_isProbability (Option (Fin n))
  let st0 := alg1Run n []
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
  refine ⟨Φ, hΦ_meas, ?_, fun _ => rfl, fun _ _ => by simp [Φ, simInitOfOrder, st0, alg1Run, alg1Init],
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
  · have hinv0 : StateInvariant st0 := stateInvariant_run n []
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
      (fun ω' => ⟨0, by simp, by simp [st0, alg1Run, alg1Init]⟩)
      (by simp [Φ, simInitOfOrder]) w

/-- One arrival: the canonical lift of a coupling is a coupling, and the pair of states before and
after the arrival has the joint law of the simulated trajectory. -/
lemma coupled_step (h_lem_4_2 : S_lem_4_2) {n : ℕ}
    {hist : List (RatArrival n × RatAction n)} {H : List (Arrival n × SelectionAction n)}
    {Φ : (alg1Run n H).Ω × ℝ → SimState n} (hc : CoupledVia hist (alg1Run n H) Φ)
    (hval_supp : ValuesOnCuts hist (alg1Run n H)) (arr : RatArrival n) {act : RatAction n}
    {act' : SelectionAction n} (hrel : ActRel act act') :
    let st' := alg1Step (alg1Run n H) arr.toArrival act'
    letI := st'.instMeasurableSpace
    let Φ' : st'.Ω × ℝ → SimState n := fun q =>
      simUpdateState (Φ (q.1.1, q.2)) arr act (alg1Winner (alg1Run n H) act' q.1.1 q.1.2.1 q.1.2.2)
    ValuesOnCuts (hist ++ [(arr, act)]) st' ∧
    CoupledVia (hist ++ [(arr, act)]) st' Φ' ∧
    Measure.map (fun q : st'.Ω × ℝ => (Φ (q.1.1, q.2), Φ' q)) st'.withPhantomMeasure =
      ((simRun n hist).bind fun s => (simStep s arr act).map fun s' => (s, s')).toMeasure := by
  classical
  haveI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbability
  haveI : IsProbabilityMeasure (keyMeasure (Option (Fin n))) :=
    keyMeasure_isProbability (Option (Fin n))
  let st := alg1Run n H
  let arr' := arr.toArrival
  let st' := alg1Step st arr' act'
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  letI := st'.instMeasurableSpace
  letI := st'.isProbabilityMeasure
  let μ_coins : Measure ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) :=
    (keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n)))
  have hinv : StateInvariant st := stateInvariant_run n H
  have hinv' : StateInvariant st' := stateInvariant_step hinv arr' act'
  have hkeys_ord : ∀ ω : st.Ω, st.order ω = permanentOrderOfKeys (st.keys ω) :=
    (P4Aux.alg1Run_keys_inv n H).2.1
  have hval_supp' : ValuesOnCuts (hist ++ [(arr, act)]) st' := by
    intro q i
    have hold : ∀ r ∈ (0 : ℚ) :: historyPosCuts hist i,
        r ∈ (0 : ℚ) :: historyPosCuts (hist ++ [(arr, act)]) i := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hrm
      · exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ ?_
        obtain ⟨hrpos, p', hp', hwp'⟩ := (P3.mem_historyPosCuts_iff hist i r).mp hrm
        exact (P3.mem_historyPosCuts_iff _ i r).mpr
          ⟨hrpos, p', List.mem_append_left _ hp', hwp'⟩
    have hw' : ratVertexWeight arr i ∈ (0 : ℚ) :: historyPosCuts (hist ++ [(arr, act)]) i := by
      have hnn : 0 ≤ ratVertexWeight arr i := by
        cases i with
        | none => exact le_rfl
        | some j => exact arr.weight_nonneg j
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · rw [← h0]; exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ ((P3.mem_historyPosCuts_iff _ i _).mpr
          ⟨hpos, (arr, act), by simp, rfl⟩)
    obtain ⟨r, hr, hvr⟩ := hval_supp q.1 i
    change ∃ q' ∈ _, (if alg1Winner st act' q.1 q.2.1 q.2.2 = some i then
      max (st.value q.1 i) (vertexWeight arr' i) else st.value q.1 i) = _
    split_ifs
    · rcases max_choice (st.value q.1 i) (vertexWeight arr' i) with h | h <;> rw [h]
      · exact ⟨r, hold r hr, hvr⟩
      · exact ⟨_, hw', (P3.ratVertexWeight_cast arr i).symm⟩
    · exact ⟨r, hold r hr, hvr⟩
  obtain ⟨hΦ_meas, hΦ_map0, hΦ_ord, hΦ_val, hΦ_bins, hΦ_cov⟩ := hc
  have hΦ_map : Measure.map Φ st.withPhantomMeasure = (simRun n hist).toMeasure := hΦ_map0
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
    dsimp [Φ', simUpdateState, updateVertexSimState, st', alg1Step, arr']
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
    alg1Run_ae_ext_keys_inj n H
  have hinnerAll : ∀ s' : SimState n, ∀ᵐ p ∂st.withPhantomMeasure,
      μ_coins {c | Φ' ((p.1, c), p.2) = s'} = (simStep (Φ p) arr act) s' := by
    intro s'
    let S' : Set ((st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ))) × ℝ) := Φ' ⁻¹' {s'}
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
            rw [hrel.d]
            exact not_lt.mpr (by exact_mod_cast hdi)
          have hempty : {uz : ℝ × ℝ | P12.entryBitPair st act' ω i uz = true} = ∅ := by
            ext uz; simp [P12.entryBitPair, hnot]
          have hep0 : simEntryProb s act i = 0 := by simp [simEntryProb, hdi]
          rw [hempty, measure_empty, hep0, Rat.cast_zero,
            P12.bernoulliOfReal_true_of_mem le_rfl zero_le_one, ENNReal.ofReal_zero]
        · have hdi_pos : 0 < act.d i := lt_of_not_ge hdi
          have hdiR_pos : 0 < act'.d i := by
            rw [hrel.d]; exact_mod_cast hdi_pos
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
            rw [hrel.Z i _ hdi_pos ab.2 (hab0.trans hab_lt.le) hab1,
              hrel.Z i _ hdi_pos ab.1 hab0 (hab_lt.le.trans hab1), hrel.d, ← hrel.predMass]
            simp only [hord, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_add]
            rfl
          have hep0 : (0 : ℝ) ≤ (simEntryProb s act i : ℝ) := by exact_mod_cast (hep_bd act).1
          have hep1 : (simEntryProb s act i : ℝ) ≤ (1 : ℝ) := by exact_mod_cast (hep_bd act).2
          rw [P12.bernoulliOfReal_true_of_mem hep0 hep1, hep_eq]
      have hwin := winner_coins_eq st s act act' ω hord hprob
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
    exact hinner
  have hp_meas : Measurable (fun q : st'.Ω × ℝ => Φ (q.1.1, q.2)) := by
    change Measurable (fun q : (st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ))) × ℝ =>
      Φ (q.1.1, q.2))
    exact hΦ_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hpair_meas : Measurable (fun q : st'.Ω × ℝ => (Φ (q.1.1, q.2), Φ' q)) :=
    hp_meas.prodMk hΦ'_meas
  have hjoint : Measure.map (fun q : st'.Ω × ℝ => (Φ (q.1.1, q.2), Φ' q)) st'.withPhantomMeasure =
      ((simRun n hist).bind fun s => (simStep s arr act).map fun s' => (s, s')).toMeasure := by
    refine P4Aux.measure_eq_pmf_toMeasure_of_singleton _ _ fun ss => ?_
    obtain ⟨s0, s'⟩ := ss
    rw [Measure.map_apply hpair_meas (measurableSet_singleton _)]
    let S' : Set ((st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ))) × ℝ) :=
      (fun q : st'.Ω × ℝ => (Φ (q.1.1, q.2), Φ' q)) ⁻¹' {(s0, s')}
    have hS'_meas : MeasurableSet S' := hpair_meas (measurableSet_singleton _)
    change ((st.μ.prod μ_coins).prod uniformUnitMeasure) S' = _
    rw [P4Aux.prod_swap_right_apply st.μ μ_coins uniformUnitMeasure hS'_meas]
    let g : SimState n → ℝ≥0∞ := fun s => if s = s0 then (simStep s arr act) s' else 0
    have hg : ∀ᵐ p ∂st.withPhantomMeasure, μ_coins {c | ((p.1, c), p.2) ∈ S'} = g (Φ p) := by
      filter_upwards [hinnerAll s'] with p hp
      by_cases h0 : Φ p = s0
      · have : {c | ((p.1, c), p.2) ∈ S'} = {c | Φ' ((p.1, c), p.2) = s'} := by
          ext c
          simp only [S', Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
          exact ⟨fun h => h.2, fun h => ⟨h0, h⟩⟩
        rw [this, hp]; simp [g, h0]
      · have : {c | ((p.1, c), p.2) ∈ S'} = ∅ := by
          ext c
          simp only [S', Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
            Set.mem_empty_iff_false, iff_false]
          exact fun h => h0 h.1
        rw [this, measure_empty]; simp [g, h0]
    change ∫⁻ p, μ_coins {c | ((p.1, c), p.2) ∈ S'} ∂st.withPhantomMeasure = _
    rw [lintegral_congr_ae hg, ← lintegral_map (Measurable.of_discrete (f := g)) hΦ_meas, hΦ_map,
      P4Aux.pmf_toMeasure_lintegral, PMF.bind_apply]
    refine tsum_congr fun s => ?_
    congr 1
    rw [PMF.map_apply]
    by_cases h0 : s = s0
    · subst h0
      rw [tsum_eq_single s' (fun b hb => by rw [if_neg]; simpa using hb.symm)]
      simp [g]
    · rw [ENNReal.tsum_eq_zero.2 (fun b => by rw [if_neg]; simp [Ne.symm h0])]
      simp [g, h0]
  have hΦ'_map : Measure.map Φ' st'.withPhantomMeasure =
      (simRun n (hist ++ [(arr, act)])).toMeasure := by
    have h1 : Measure.map Φ' st'.withPhantomMeasure =
        Measure.map Prod.snd (Measure.map (fun q : st'.Ω × ℝ => (Φ (q.1.1, q.2), Φ' q))
          st'.withPhantomMeasure) := by
      rw [Measure.map_map measurable_snd hpair_meas]; rfl
    rw [h1, hjoint, P4Aux.simRun_append_singleton, PMF.toMeasure_map (f := Prod.snd) (hf := measurable_snd)]
    congr 1
    rw [PMF.map_bind]; congr 1; funext s
    rw [PMF.map_comp]; exact PMF.map_id _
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
    have hlem_base := (h_lem_4_2 n H arr' act').2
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
    · have hdiR : 0 < act'.d i := by rw [hrel.d]; exact_mod_cast hdi
      obtain ⟨hs1, hs0⟩ := hstep.2 hdi
      have hcov01 : 0 ≤ st.condCoverage i (u : ℝ) q.1.1 ∧ st.condCoverage i (u : ℝ) q.1.1 ≤ 1 := by
        unfold SelectionState.condCoverage UL.condCoverage condProb
        refine ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one ?_⟩
        rw [ENNReal.ofReal_one]
        by_cases h0 : st.μ {ω' | st.record ω' i = st.record q.1.1 i} = 0
        · rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h0]; simp
        · haveI := ProbabilityTheory.cond_isProbabilityMeasure (μ := st.μ) h0
          exact prob_le_one
      have hZr : act'.Z i (st.order q.1.1) (st.condUncovered i (u : ℝ) q.1.1) =
          evalRealControl (act.Z i (st.order q.1.1)) (st.condUncovered i (u : ℝ) q.1.1) := by
        have e : st.condUncovered i (u : ℝ) q.1.1 = ((1 - simCoverage s i (u : ℝ) : ℚ) : ℝ) := by
          rw [← hr_u]; push_cast; ring
        have b0 : 0 ≤ 1 - simCoverage s i (u : ℝ) := by
          have : (simCoverage s i (u : ℝ) : ℝ) ≤ 1 := hcov_u ▸ hcov01.2
          have : simCoverage s i (u : ℝ) ≤ 1 := by exact_mod_cast this
          linarith
        have b1 : 1 - simCoverage s i (u : ℝ) ≤ 1 := by
          have : 0 ≤ (simCoverage s i (u : ℝ) : ℝ) := hcov_u ▸ hcov01.1
          have : 0 ≤ simCoverage s i (u : ℝ) := by exact_mod_cast this
          linarith
        rw [e, hrel.Z i _ hdi _ b0 b1, P3.evalRatControl_cast]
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
        have hs1' := hs1 ⟨j, hJj, hord.symm ▸ hprec⟩ (by rw [hord, hrel.toPredMass]; exact hx_pos)
        have hl1' := hl1 hx_pos hK_ne
        rw [hs1', hl1']
        simp only [hord, hr_u, hrel.toPredMass, hZr, hrel.d]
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
        simp only [hord, hr_u, hσ, hrel.toPredMass, hZr, hrel.d]
    · have hdi0 : act.d i = 0 := le_antisymm (not_lt.mp hdi) (act.d_nonneg i)
      have hdiR0 : act'.d i = 0 := by rw [hrel.d]; simp [hdi0]
      have hs_z := hstep.1 hdi0
      rw [hs_z, hcov_u, hlu.2 hdiR0]
  exact ⟨hval_supp', ⟨hΦ'_meas, hΦ'_map, hΦ'_ord, hΦ'_val, hΦ'_bins, hΦ'_cov⟩, hjoint⟩

end UL.Proof_clm_e_impl
