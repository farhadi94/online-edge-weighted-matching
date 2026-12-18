import UL.Proof.clm_e_impl.Estimator
import UL.Proof.clm_e_poly_time.Ratio
set_option autoImplicit false

/-! Law of the gradient estimator (end of lemma 2): for every measurable test function, integrating
over the continuous samples of Definition E.2 is summing over the discrete kernel `ghatPMF`. -/

namespace UL.Proof_clm_e_impl

open MeasureTheory UL.ClmETrajectory
open UL.Proof_clm_e_trajectory_Race2
open scoped ENNReal

lemma lintegral_discrete {Ω β : Type*} [MeasurableSpace Ω] [Countable β] {μ : Measure Ω} {X : Ω → β}
    {p : PMF β} (hX : ∀ b, MeasurableSet (X ⁻¹' {b})) (hp : ∀ b, μ (X ⁻¹' {b}) = p b)
    (F : β → ℝ≥0∞) : ∫⁻ ω, F (X ω) ∂μ = ∑' b, p b * F b := by
  letI : MeasurableSpace β := ⊤
  haveI : DiscreteMeasurableSpace β := ⟨fun _ => trivial⟩
  have hm : Measurable X := measurable_to_countable' hX
  rw [← lintegral_map (f := F) (Measurable.of_discrete) hm, lintegral_countable']
  refine tsum_congr fun b => ?_
  rw [Measure.map_apply hm (measurableSet_singleton b), hp, mul_comm]

lemma tsum_bind {α β : Type*} (p : PMF α) (f : α → PMF β) (H : β → ℝ≥0∞) :
    ∑' b, (p.bind f) b * H b = ∑' a, p a * ∑' b, f a b * H b := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp only [mul_assoc]

lemma tsum_map {α β : Type*} (p : PMF α) (f : α → β) (H : β → ℝ≥0∞) :
    ∑' b, (p.map f) b * H b = ∑' a, p a * H (f a) := by
  classical
  rw [← PMF.bind_pure_comp, tsum_bind]
  refine tsum_congr fun a => ?_
  congr 1
  rw [tsum_eq_single (f a)]
  · simp
  · intro b hbne; simp [PMF.pure_apply, hbne]

/-! ### Lists of independent samples -/

/-- Probability of the `i`-th entry of `l`. -/
noncomputable def entryProb {α : Type} (p : PMF α) (l : List α) (i : ℕ) : ℝ≥0∞ :=
  match l[i]? with
  | some b => p b
  | none => 0

lemma iidList_apply {α : Type} (p : PMF α) : ∀ (r : ℕ) (l : List α),
    iidList p r l = if l.length = r then ∏ i ∈ Finset.range r, entryProb p l i else 0
  | 0, l => by
      classical
      rw [iidList, PMF.pure_apply]
      cases l <;> simp
  | r + 1, l => by
      classical
      rw [iidList, PMF.bind_apply]
      rcases List.eq_nil_or_concat l with rfl | ⟨m, y, rfl⟩
      · rw [if_neg (by simp), ENNReal.tsum_eq_zero.2]
        intro l'
        rw [PMF.map_apply, ENNReal.tsum_eq_zero.2, mul_zero]
        intro x; rw [if_neg]; simp
      · rw [List.concat_eq_append, tsum_eq_single m]
        · rw [PMF.map_apply, tsum_eq_single y]
          · rw [if_pos rfl, iidList_apply p r m]
            by_cases hm : m.length = r
            · rw [if_pos hm, if_pos (by simp [hm]), Finset.prod_range_succ]
              congr 1
              · refine Finset.prod_congr rfl fun i hi => ?_
                have hi := Finset.mem_range.1 hi
                unfold entryProb
                rw [List.getElem?_append_left (by omega)]
              · unfold entryProb; rw [List.getElem?_append_right (by omega)]; simp [hm]
            · rw [if_neg hm, if_neg (by simpa using hm), zero_mul]
          · intro x hx; rw [if_neg]; intro he
            exact hx (by simpa using (List.append_inj' he rfl).2.symm)
        · intro l' hl'
          rw [PMF.map_apply, ENNReal.tsum_eq_zero.2, mul_zero]
          intro x; rw [if_neg]; intro he
          exact hl' (List.append_inj' he rfl).1.symm

lemma iid_law {Ω β : Type} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Ψ : Ω → β} (hΨ : Measurable Ψ) {p : PMF β}
    (hp : Measure.map Ψ μ = p.toMeasure) (r : ℕ) (l : List β) :
    MeasurableSet {q : ℕ → Ω | (List.range r).map (fun m => Ψ (q m)) = l} ∧
    Measure.infinitePi (fun _ : ℕ => μ) {q | (List.range r).map (fun m => Ψ (q m)) = l} =
      iidList p r l := by
  rw [iidList_apply]
  by_cases hl : l.length = r
  · let S : ℕ → Set Ω := fun i => {ω | l[i]? = some (Ψ ω)}
    have hS : ∀ i, MeasurableSet (S i) ∧ (i < r → μ (S i) = entryProb p l i) := by
      intro i
      by_cases hi : i < l.length
      · have : S i = Ψ ⁻¹' {l[i]} := by
          ext ω; simp only [S, List.getElem?_eq_getElem hi, Set.mem_setOf_eq, Option.some.injEq,
            Set.mem_preimage, Set.mem_singleton_iff]; exact eq_comm
        rw [this]
        refine ⟨hΨ (measurableSet_singleton _), fun _ => ?_⟩
        rw [← Measure.map_apply hΨ (measurableSet_singleton _), hp,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
        unfold entryProb; rw [List.getElem?_eq_getElem hi]
      · have : S i = ∅ := by
          ext ω; simp [S, List.getElem?_eq_none (not_lt.1 hi)]
        rw [this]; exact ⟨.empty, fun h => absurd (hl ▸ h) hi⟩
    have hset : {q : ℕ → Ω | (List.range r).map (fun m => Ψ (q m)) = l} =
        Set.pi (↑(Finset.range r) : Set ℕ) S := by
      ext q
      simp only [Set.mem_setOf_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio, S]
      constructor
      · rintro rfl i hi; simp [hi]
      · intro h
        refine List.ext_getElem? fun i => ?_
        by_cases hi : i < r
        · rw [h i hi]; simp [hi]
        · rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none (by omega)]
    rw [hset, if_pos hl]
    refine ⟨MeasurableSet.pi (Finset.countable_toSet _) fun i _ => (hS i).1, ?_⟩
    rw [Measure.infinitePi_pi _ fun i _ => (hS i).1]
    exact Finset.prod_congr rfl fun i hi => (hS i).2 (Finset.mem_range.1 hi)
  · have hset : {q : ℕ → Ω | (List.range r).map (fun m => Ψ (q m)) = l} = ∅ := by
      ext q; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro rfl; exact hl (by simp)
    rw [hset, if_neg hl]; exact ⟨.empty, measure_empty⟩

/-! ### Law of the estimator -/

variable (selFn : SelFn) (ctrlFn : CtrlFn) {n : ℕ}

/-- Cast of a rational vector. -/
def castV (g : Option (Fin n) → ℚ) : Option (Fin n) → ℝ := fun i => (g i : ℝ)

instance : Countable (Option (Fin n) → ℚ) := inferInstance

theorem ghat_law (h_lem_4_2 : S_lem_4_2) (h : CHist n) (a : RatArrival n) (hV : 0 < VQ h a)
    (B : ℕ) (c : Choice n) (F : (Option (Fin n) → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    letI := gradEstMeasurableSpace (selH selFn ctrlFn h) B
    ∫⁻ s, F (gradEstimator paperCostTable appEGamma (selH selFn ctrlFn h) a.toArrival
        (selAct selFn ctrlFn c) B s) ∂gradEstMeasure (selH selFn ctrlFn h) a.toArrival B =
      ∑' g, ghatPMF selFn ctrlFn h a B c g * F (castV g) := by
  letI := gradEstMeasurableSpace (selH selFn ctrlFn h) B
  letI := replayStepMeasurableSpace (selH selFn ctrlFn h)
  haveI := Proof_clm_e_poly_time.PayoffInfra.isProb_replayStep (selH selFn ctrlFn h)
  haveI := Proof_clm_e_poly_time.PayoffInfra.isProb_replaySeq (selH selFn ctrlFn h)
  haveI := Proof_clm_e_poly_time.PayoffInfra.isProb_levelMeasure (selH selFn ctrlFn h) a.toArrival
  set L := gradEstL n B
  obtain ⟨hupm, huplaw, hupae⟩ := level_law selFn ctrlFn h a hV
  obtain ⟨Ψ, hΨm, hΨlaw, hΨae⟩ := replay_coupling selFn ctrlFn h_lem_4_2 h a c
  have hgoodae : ∀ᵐ q ∂replayStepMeasure (selH selFn ctrlFn h),
      GoodReplay selFn ctrlFn h a c q (Ψ q) := by
    have hsupp : ∀ᵐ q ∂replayStepMeasure (selH selFn ctrlFn h),
        Ψ q ∈ (replayPMF selFn ctrlFn h a c).support :=
      (MeasurePreserving.mk hΨm hΨlaw).quasiMeasurePreserving.ae
        (P4Aux.pmf_ae_mem_support (replayPMF selFn ctrlFn h a c))
    filter_upwards [hΨae, hsupp] with q h1 h2
    obtain ⟨h3, h4⟩ := good_of_supp selFn ctrlFn h2
    exact ⟨h1, h3, h4⟩
  have hseq : replaySeqMeasure (selH selFn ctrlFn h) =
      Measure.infinitePi fun _ : ℕ => replayStepMeasure (selH selFn ctrlFn h) := rfl
  have hallgood : ∀ᵐ reps ∂replaySeqMeasure (selH selFn ctrlFn h),
      ∀ m, GoodReplay selFn ctrlFn h a c (reps m) (Ψ (reps m)) := by
    rw [hseq]
    refine ae_all_iff.2 fun m => ?_
    exact (measurePreserving_eval_infinitePi
      (fun _ : ℕ => replayStepMeasure (selH selFn ctrlFn h)) m).quasiMeasurePreserving.ae
      (p := fun q => GoodReplay selFn ctrlFn h a c q (Ψ q)) hgoodae
  have hmeas : Measurable fun s : GradEstOmega (selH selFn ctrlFn h) B =>
      F (gradEstimator paperCostTable appEGamma (selH selFn ctrlFn h) a.toArrival
        (selAct selFn ctrlFn c) B s) :=
    hF.comp (measurable_pi_lambda _ fun i =>
      Proof_clm_e_poly_time.PayoffInfra.measurable_gradEstimator _ _ _ _ _ _ i)
  -- value for fixed level and truncation
  let G : ℚ → Fin (L + 1) → ℝ≥0∞ := fun u k =>
    ∑' l, iidList (replayPMF selFn ctrlFn h a c) (2 ^ k.val) l * F (castV (ghatQ h a L k u l))
  have hinner : ∀ w : ℝ, 0 < w → 0 < up h a w →
      (∀ x ∈ offers h a, (w ≤ (x : ℝ) ↔ up h a w ≤ x)) → ∀ k : Fin (L + 1),
      ∫⁻ reps, F (gradEstimator paperCostTable appEGamma (selH selFn ctrlFn h) a.toArrival
        (selAct selFn ctrlFn c) B (w, k, reps)) ∂replaySeqMeasure (selH selFn ctrlFn h) =
      G (up h a w) k := by
    intro w hw hu hsep k
    have hae : ∀ᵐ reps ∂replaySeqMeasure (selH selFn ctrlFn h),
        F (gradEstimator paperCostTable appEGamma (selH selFn ctrlFn h) a.toArrival
          (selAct selFn ctrlFn c) B (w, k, reps)) =
        F (castV (ghatQ h a L k (up h a w)
          ((List.range (2 ^ k.val)).map fun m => Ψ (reps m)))) := by
      filter_upwards [hallgood] with reps hg
      congr 1; funext i
      exact ghat_cast selFn ctrlFn hw hu hsep k reps (fun m => Ψ (reps m)) (fun m _ => hg m) i
    rw [lintegral_congr_ae hae]
    exact lintegral_discrete (X := fun reps : ℕ → ReplayStepOmega (selH selFn ctrlFn h) =>
        (List.range (2 ^ k.val)).map fun m => Ψ (reps m))
      (fun l => (iid_law hΨm hΨlaw _ l).1) (fun l => (iid_law hΨm hΨlaw _ l).2)
      fun l => F (castV (ghatQ h a L k (up h a w) l))
  have hwpos : ∀ᵐ w ∂levelMeasure (selH selFn ctrlFn h) a.toArrival, (0 : ℝ) < w := by
    have hmax := maxOffered_eq selFn ctrlFn h a
    rw [Proof_clm_e_grad_est.levelMeasure_eq_smul_restrict _ _
      (by rw [hmax]; exact_mod_cast hV)]
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw using hw.1
  calc ∫⁻ s, F (gradEstimator paperCostTable appEGamma (selH selFn ctrlFn h) a.toArrival
        (selAct selFn ctrlFn c) B s) ∂gradEstMeasure (selH selFn ctrlFn h) a.toArrival B
      = ∫⁻ w, ∫⁻ k, ∫⁻ reps, F (gradEstimator paperCostTable appEGamma (selH selFn ctrlFn h)
          a.toArrival (selAct selFn ctrlFn c) B (w, k, reps))
          ∂replaySeqMeasure (selH selFn ctrlFn h) ∂(gradEstKPMF L).toMeasure
          ∂levelMeasure (selH selFn ctrlFn h) a.toArrival := by
        unfold gradEstMeasure
        rw [lintegral_prod _ hmeas.aemeasurable]
        refine lintegral_congr fun w => ?_
        exact lintegral_prod _ (hmeas.comp measurable_prodMk_left).aemeasurable
    _ = ∫⁻ w, ∑' k, gradEstKPMF L k * G (up h a w) k
          ∂levelMeasure (selH selFn ctrlFn h) a.toArrival := by
        refine lintegral_congr_ae ?_
        filter_upwards [hwpos, hupae] with w hw hu
        simp only [hinner w hw hu.2.1 hu.2.2]
        exact P4Aux.pmf_toMeasure_lintegral _ _
    _ = ∑' u, levelPMF h a u * ∑' k, gradEstKPMF L k * G u k := by
        refine lintegral_discrete (X := up h a) (fun u => hupm (measurableSet_singleton u))
          (fun u => ?_) fun u => ∑' k, gradEstKPMF L k * G u k
        rw [← Measure.map_apply hupm (measurableSet_singleton u), huplaw,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    _ = ∑' g, ghatPMF selFn ctrlFn h a B c g * F (castV g) := by
        unfold ghatPMF
        rw [tsum_bind]; refine tsum_congr fun u => ?_
        rw [tsum_bind]; congr 1; refine tsum_congr fun k => ?_
        rw [tsum_map]

end UL.Proof_clm_e_impl
