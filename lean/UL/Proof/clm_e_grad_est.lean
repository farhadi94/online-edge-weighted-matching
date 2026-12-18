import UL.Stmt.clm_e_grad_est
import UL.Stmt.cit_hoe63
import UL.Stmt.lem_5_1
import UL.Proof.clm_e_grad_est.H1
import UL.Proof.clm_e_grad_est.H2

set_option autoImplicit false

namespace UL

open MeasureTheory ProbabilityTheory UL.Proof_clm_e_grad_est UL.Proof_lem_5_1

private lemma gradEstKProb_pos (L : ℕ) (k : Fin (L + 1)) : 0 < gradEstKProb L k := by
  dsimp [gradEstKProb, gradEstKProbQ]
  split_ifs <;> positivity

private lemma gradEstKProb_ge_inv_two_pow (L : ℕ) (k : Fin (L + 1)) :
    (1 / 2 : ℝ) ^ L ≤ gradEstKProb L k := by
  dsimp [gradEstKProb, gradEstKProbQ]
  split_ifs with hlt
  · push_cast
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hlt)
  · push_cast; exact le_rfl

private lemma gradEstH_ge_three (n : ℕ) : 3 ≤ gradEstH n := by
  have h1 : 2 ≤ Nat.clog 2 (4 * (n + 1)) := by
    by_contra hlt
    have hle : Nat.clog 2 (4 * (n + 1)) ≤ 1 := by omega
    have hpow := Nat.le_pow_clog (by norm_num : 1 < 2) (4 * (n + 1))
    have : 2 ^ Nat.clog 2 (4 * (n + 1)) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle
    omega
  dsimp [gradEstH]; omega

private lemma gradEstL_ge_two (n : ℕ) {B : ℕ} (hB : 1 ≤ B) : 2 ≤ gradEstL n B := by
  have hH := gradEstH_ge_three n
  have hHB : 3 ≤ gradEstH n * B ^ 2 := by nlinarith
  by_contra hlt
  have hle : gradEstL n B ≤ 1 := by omega
  have hpow : gradEstH n * B ^ 2 ≤ 2 ^ gradEstL n B :=
    Nat.le_pow_clog (by norm_num : 1 < 2) (gradEstH n * B ^ 2)
  have : 2 ^ gradEstL n B ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle
  omega

private lemma gradEstimator_abs_le {n : ℕ} {T : CostTable} (hT : T.Valid)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (ξ : SelectionAction n)
    (hV : 0 < maxOfferedWeight history a) (B : ℕ)
    (sample : GradEstOmega history B) (i : Option (Fin n)) :
    |gradEstimator T γ history a ξ B sample i| ≤ 4 * (2 : ℝ) ^ (gradEstL n B) := by
  set L := gradEstL n B
  have hq_lo := gradEstKProb_ge_inv_two_pow L sample.2.1
  have hq_pos := gradEstKProb_pos L sample.2.1
  have hinv_le : (gradEstKProb L sample.2.1)⁻¹ ≤ (2 : ℝ) ^ L := by
    rw [inv_le_iff_one_le_mul₀ hq_pos]
    have hmul : (1 : ℝ) = (2 : ℝ) ^ L * (1 / 2 : ℝ) ^ L := by
      rw [← mul_pow]; norm_num
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hq_lo (by positivity)
  dsimp only [gradEstimator]
  split_ifs with hk0
  · have hb := empGradLevelIntegrand_abs_le_two hT hγ0 hγ1 history a ξ hV
      (by norm_num : 0 < 1) sample.2.2 i sample.1
    rw [abs_div, abs_of_pos hq_pos, div_eq_mul_inv]
    calc |empGradLevelIntegrand T γ history a ξ 1 sample.2.2 i sample.1| *
            (gradEstKProb L sample.2.1)⁻¹
        ≤ 2 * (2 : ℝ) ^ L := mul_le_mul hb hinv_le (inv_nonneg.mpr hq_pos.le) (by norm_num)
      _ ≤ 4 * (2 : ℝ) ^ L := by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ L by positivity]
  · have hb1 := empGradLevelIntegrand_abs_le_two hT hγ0 hγ1 history a ξ hV
      (by positivity : 0 < 2 ^ sample.2.1.val) sample.2.2 i sample.1
    have hb2 := empGradLevelIntegrand_abs_le_two hT hγ0 hγ1 history a ξ hV
      (by positivity : 0 < 2 ^ (sample.2.1.val - 1)) sample.2.2 i sample.1
    have hb : |empGradLevelIntegrand T γ history a ξ (2 ^ sample.2.1.val) sample.2.2 i sample.1 -
        empGradLevelIntegrand T γ history a ξ (2 ^ (sample.2.1.val - 1)) sample.2.2 i sample.1| ≤ 4 := by
      calc _ ≤ |empGradLevelIntegrand T γ history a ξ (2 ^ sample.2.1.val) sample.2.2 i sample.1| +
              |empGradLevelIntegrand T γ history a ξ (2 ^ (sample.2.1.val - 1)) sample.2.2 i sample.1| :=
            abs_sub _ _
        _ ≤ 2 + 2 := add_le_add hb1 hb2
        _ = 4 := by norm_num
    rw [abs_div, abs_of_pos hq_pos, div_eq_mul_inv]
    exact mul_le_mul hb hinv_le (inv_nonneg.mpr hq_pos.le) (by norm_num)

private lemma measurable_gradEstimator {n : ℕ} (T : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (ξ : SelectionAction n)
    (hV : 0 < maxOfferedWeight history a) (B : ℕ) (i : Option (Fin n)) :
    letI := gradEstMeasurableSpace history B
    Measurable (fun sample : GradEstOmega history B =>
      gradEstimator T γ history a ξ B sample i) := by
  letI := replayStepMeasurableSpace history
  letI := gradEstMeasurableSpace history B
  set L := gradEstL n B
  have heq : (fun sample : GradEstOmega history B => gradEstimator T γ history a ξ B sample i) =
      fun sample => ∑ k : Fin (L + 1),
        if sample.2.1 = k then gradEstimator T γ history a ξ B (sample.1, k, sample.2.2) i else 0 := by
    funext ⟨w, k, reps⟩
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [heq]
  refine Finset.measurable_sum _ fun k _ => ?_
  have hcond : MeasurableSet {sample : GradEstOmega history B | sample.2.1 = k} :=
    (measurable_fst.comp measurable_snd) (MeasurableSet.singleton k)
  have hproj : Measurable (fun sample : GradEstOmega history B => (sample.1, sample.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  refine Measurable.ite hcond ?_ measurable_const
  dsimp [gradEstimator]
  split_ifs
  · exact ((measurable_empGradLevelIntegrand T γ history a ξ hV 1 i).comp hproj).div_const _
  · exact (((measurable_empGradLevelIntegrand T γ history a ξ hV (2 ^ k.val) i).comp hproj).sub
      ((measurable_empGradLevelIntegrand T γ history a ξ hV (2 ^ (k.val - 1)) i).comp hproj)).div_const _

private lemma gradEstimator_telescope {n : ℕ} (T : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (ξ : SelectionAction n)
    (B : ℕ) (w : ℝ) (reps : ℕ → ReplayStepOmega history) (i : Option (Fin n)) :
    (∑ k : Fin (gradEstL n B + 1),
      gradEstKProb (gradEstL n B) k * gradEstimator T γ history a ξ B (w, k, reps) i) =
      empGradLevelIntegrand T γ history a ξ (2 ^ gradEstL n B) reps i w := by
  set L := gradEstL n B
  let g : ℕ → ℝ := fun m => empGradLevelIntegrand T γ history a ξ (2 ^ m) reps i w
  have hterm : ∀ k : Fin (L + 1),
      gradEstKProb L k * gradEstimator T γ history a ξ B (w, k, reps) i =
        if k.val = 0 then g 0 else g k.val - g (k.val - 1) := by
    intro k
    have hqne : (gradEstKProb L k) ≠ 0 := (gradEstKProb_pos L k).ne'
    have hterm_eq : gradEstKProb L k * gradEstimator T γ history a ξ B (w, k, reps) i =
        if k.val = 0 then g 0 else g k.val - g (k.val - 1) := by
      dsimp only [gradEstimator]
      by_cases hk0 : k.val = 0
      · rw [if_pos hk0, if_pos hk0]
        change gradEstKProb L k * (g 0 / gradEstKProb L k) = g 0
        exact mul_div_cancel₀ _ hqne
      · rw [if_neg hk0, if_neg hk0]
        change gradEstKProb L k * ((g k.val - g (k.val - 1)) / gradEstKProb L k) =
          g k.val - g (k.val - 1)
        exact mul_div_cancel₀ _ hqne
    exact hterm_eq
  change (∑ k : Fin (L + 1),
    gradEstKProb L k * gradEstimator T γ history a ξ B (w, k, reps) i) = g L
  simp_rw [hterm]
  rw [Fin.sum_univ_succ]
  have h0 : (if (0 : Fin (L + 1)).val = 0 then g 0 else g (0 : Fin (L + 1)).val - g ((0 : Fin (L + 1)).val - 1)) = g 0 := by
    simp
  have hrest : (∑ k : Fin L,
      if k.succ.val = 0 then g 0 else g k.succ.val - g (k.succ.val - 1)) =
      ∑ m ∈ Finset.range L, (g (m + 1) - g m) := by
    rw [← Fin.sum_univ_eq_sum_range (fun m : ℕ => g (m + 1) - g m)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Fin.succ]
  rw [h0, hrest, Finset.sum_range_sub g L]
  simp [g]

private lemma expected_replays {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ) :
    letI := gradEstMeasurableSpace history B
    (∫ sample : GradEstOmega history B,
      ((2 ^ sample.2.1.val : ℕ) : ℝ) ∂(gradEstMeasure history a B)) =
      1 + (gradEstL n B : ℝ) / 2 := by
  letI := replayStepMeasurableSpace history
  letI := gradEstMeasurableSpace history B
  haveI := isProbabilityMeasure_levelMeasure history a
  haveI := isProbabilityMeasure_replaySeqMeasure history
  haveI := isProbabilityMeasure_gradEstMeasure history a B
  set L := gradEstL n B
  have hint : Integrable (fun sample : GradEstOmega history B => ((2 ^ sample.2.1.val : ℕ) : ℝ))
      (gradEstMeasure history a B) := by
    refine Integrable.of_bound ?_ ((2 : ℝ) ^ L) (ae_of_all _ fun sample => ?_)
    · exact ((measurable_of_countable (fun k : Fin (L + 1) => ((2 ^ k.val : ℕ) : ℝ))).comp
        (measurable_fst.comp measurable_snd)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      push_cast
      exact pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.mp sample.2.1.isLt)
  dsimp [gradEstMeasure] at hint ⊢
  rw [integral_prod _ hint]
  have hinner : ∀ w : ℝ,
      ∫ p : Fin (L + 1) × (ℕ → ReplayStepOmega history), ((2 ^ p.1.val : ℕ) : ℝ)
        ∂((gradEstKPMF L).toMeasure.prod (replaySeqMeasure history)) =
      ∑ k : Fin (L + 1), gradEstKProb L k * ((2 ^ k.val : ℕ) : ℝ) := by
    intro w
    have hint_in : Integrable (fun p : Fin (L + 1) × (ℕ → ReplayStepOmega history) =>
        ((2 ^ p.1.val : ℕ) : ℝ))
        ((gradEstKPMF L).toMeasure.prod (replaySeqMeasure history)) := by
      refine Integrable.of_bound ?_ ((2 : ℝ) ^ L) (ae_of_all _ fun p => ?_)
      · exact ((measurable_of_countable (fun k : Fin (L + 1) => ((2 ^ k.val : ℕ) : ℝ))).comp
          measurable_fst).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        push_cast
        exact pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.mp p.1.isLt)
    rw [integral_prod _ hint_in]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [integral_fintype _ (Integrable.of_finite)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpmf : (gradEstKPMF L).toMeasure.real {k} = gradEstKProb L k := by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
      simp only [gradEstKPMF, PMF.ofFintype_apply]
      exact ENNReal.toReal_ofReal (gradEstKProb_pos L k).le
    rw [hpmf, smul_eq_mul]
  change (∫ w : ℝ, (∫ p : Fin (L + 1) × (ℕ → ReplayStepOmega history),
      ((2 ^ p.1.val : ℕ) : ℝ)
      ∂((gradEstKPMF L).toMeasure.prod (replaySeqMeasure history)))
      ∂(levelMeasure history a)) = 1 + (L : ℝ) / 2
  rw [integral_congr_ae (ae_of_all _ hinner)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [Fin.sum_univ_castSucc]
  have hpre : (∑ k : Fin L, gradEstKProb L k.castSucc * ((2 ^ k.castSucc.val : ℕ) : ℝ)) =
      (L : ℝ) / 2 := by
    have hterm : ∀ k : Fin L,
        gradEstKProb L k.castSucc * ((2 ^ k.castSucc.val : ℕ) : ℝ) = 1 / 2 := by
      intro k
      have hlt : k.val < L := k.isLt
      simp only [gradEstKProb, gradEstKProbQ, Fin.val_castSucc, hlt, ↓reduceIte]
      push_cast
      rw [pow_succ]
      have hcancel : (1 / 2 : ℝ) ^ k.val * (2 : ℝ) ^ k.val = 1 := by
        rw [← mul_pow]; norm_num
      calc (1 / 2 : ℝ) ^ k.val * (1 / 2 : ℝ) * (2 : ℝ) ^ k.val
          = ((1 / 2 : ℝ) ^ k.val * (2 : ℝ) ^ k.val) * (1 / 2) := by ring
        _ = 1 * (1 / 2) := by rw [hcancel]
        _ = 1 / 2 := one_mul _
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have hlast : gradEstKProb L (Fin.last L) * ((2 ^ (Fin.last L).val : ℕ) : ℝ) = 1 := by
    simp only [gradEstKProb, gradEstKProbQ, Fin.val_last, lt_self_iff_false, ↓reduceIte]
    push_cast
    rw [← mul_pow]; norm_num
  rw [hpre, hlast]; ring

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf_int : Integrable (fun ω => |f ω|) P)
    (hf2_int : Integrable (fun ω => (f ω) ^ 2) P) :
    ∫ ω, |f ω| ∂P ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) := by
  set c : ℝ := ∫ ω, |f ω| ∂P
  have hc0 : 0 ≤ c := integral_nonneg fun ω => abs_nonneg (f ω)
  have hnonneg : 0 ≤ ∫ ω, (|f ω| - c) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have hexp : (fun ω => (|f ω| - c) ^ 2) = fun ω => (f ω) ^ 2 - 2 * c * |f ω| + c ^ 2 := by
    funext ω; rw [sub_sq, sq_abs]; ring
  rw [hexp] at hnonneg
  have h1 : Integrable (fun ω => (f ω) ^ 2 - 2 * c * |f ω|) P :=
    hf2_int.sub (hf_int.const_mul (2 * c))
  rw [integral_add h1 (integrable_const _), integral_sub hf2_int (hf_int.const_mul _),
    integral_const_mul, integral_const] at hnonneg
  simp only [probReal_univ, smul_eq_mul, one_mul] at hnonneg
  have hsq : c ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂P := by linarith
  calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc0).symm
    _ ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) := Real.sqrt_le_sqrt hsq

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_e_grad_est (h_cit_hoe63 : S_cit_hoe63) (h_lem_5_1 : S_lem_5_1) : S_clm_e_grad_est := by
  intro T hT γ hγ0 hγ1 n history a ξ hV
  refine ⟨part1_exactGrad_bounds h_lem_5_1 hT hγ0 hγ1 history a ξ hV, ?_, ?_⟩
  · -- Part 2: tail bound and second-moment bound conditional on `w`.
    intro w r hr i
    exact ⟨fun u hu => part2_tail_bound h_cit_hoe63 hT γ history a ξ w hr i hu,
      part2_second_moment h_cit_hoe63 hT hγ0 hγ1 history a ξ hV w hr i⟩
  · -- Part 3: eq. (36) and expected replay count.
    intro B hB
    set H : ℕ := gradEstH n
    set L : ℕ := gradEstL n B
    set C : ℝ := 16 * (H : ℝ) * ((L : ℝ) + 1)
    letI := replayStepMeasurableSpace history
    letI := gradEstMeasurableSpace history B
    haveI := isProbabilityMeasure_levelMeasure history a
    haveI := isProbabilityMeasure_replaySeqMeasure history
    haveI := isProbabilityMeasure_gradEstMeasure history a B
    have hH3 : 3 ≤ H := gradEstH_ge_three n
    have hL2 : 2 ≤ L := gradEstL_ge_two n hB
    have h2L_ge : H * B ^ 2 ≤ 2 ^ L := Nat.le_pow_clog (by norm_num : 1 < 2) (H * B ^ 2)
    refine ⟨fun i => ?_, expected_replays history a B⟩
    let ghat : GradEstOmega history B → ℝ := fun sample =>
      gradEstimator T γ history a ξ B sample i
    have hghat_meas : Measurable ghat := measurable_gradEstimator T γ history a ξ hV B i
    have hghat_bdd : ∀ sample, |ghat sample| ≤ 4 * (2 : ℝ) ^ L :=
      fun sample => gradEstimator_abs_le hT hγ0 hγ1 history a ξ hV B sample i
    have hghat_int : Integrable ghat (gradEstMeasure history a B) :=
      Integrable.of_bound hghat_meas.aestronglyMeasurable (4 * (2 : ℝ) ^ L)
        (ae_of_all _ fun sample => by simpa [Real.norm_eq_abs] using hghat_bdd sample)
    have hghat2_int : Integrable (fun sample => (ghat sample) ^ 2) (gradEstMeasure history a B) :=
      Integrable.of_bound (hghat_meas.pow_const 2).aestronglyMeasurable ((4 * (2 : ℝ) ^ L) ^ 2)
        (ae_of_all _ fun sample => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [sq_abs (ghat sample), abs_nonneg (ghat sample), hghat_bdd sample])
    have hY_meas : Measurable (fun w => gradLevelIntegrand T γ history a ξ i w) :=
      measurable_gradLevelIntegrand T γ history a ξ hV i
    have hY_int : Integrable (fun w => gradLevelIntegrand T γ history a ξ i w)
        (levelMeasure history a) :=
      Integrable.of_bound hY_meas.aestronglyMeasurable 2 (ae_of_all _ fun w => by
        simpa [Real.norm_eq_abs] using gradLevelIntegrand_abs_le_two hT hγ0 hγ1 history a ξ hV i w)
    have hYL_int_w : ∀ w : ℝ, Integrable (fun reps : ℕ → ReplayStepOmega history =>
        empGradLevelIntegrand T γ history a ξ (2 ^ L) reps i w) (replaySeqMeasure history) :=
      fun w => Integrable.of_bound
        (measurable_empGradLevelIntegrand_fixed_w T γ history a ξ (2 ^ L) i w).aestronglyMeasurable 2
        (ae_of_all _ fun reps => by
          simpa [Real.norm_eq_abs] using
            empGradLevelIntegrand_abs_le_two hT hγ0 hγ1 history a ξ hV
              (by positivity : 0 < 2 ^ L) reps i w)
    have hghat_inner_int : ∀ w : ℝ,
        Integrable (fun p : Fin (L + 1) × (ℕ → ReplayStepOmega history) => ghat (w, p))
          ((gradEstKPMF L).toMeasure.prod (replaySeqMeasure history)) := by
      intro w
      have hmw : Measurable (fun p : Fin (L + 1) × (ℕ → ReplayStepOmega history) => ghat (w, p)) :=
        hghat_meas.comp (measurable_const.prodMk measurable_id)
      exact Integrable.of_bound hmw.aestronglyMeasurable (4 * (2 : ℝ) ^ L)
        (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hghat_bdd (w, p))
    have hghat2_inner_int : ∀ w : ℝ,
        Integrable (fun p : Fin (L + 1) × (ℕ → ReplayStepOmega history) => (ghat (w, p)) ^ 2)
          ((gradEstKPMF L).toMeasure.prod (replaySeqMeasure history)) := by
      intro w
      have hmw : Measurable (fun p : Fin (L + 1) × (ℕ → ReplayStepOmega history) => (ghat (w, p)) ^ 2) :=
        (hghat_meas.pow_const 2).comp (measurable_const.prodMk measurable_id)
      exact Integrable.of_bound hmw.aestronglyMeasurable ((4 * (2 : ℝ) ^ L) ^ 2)
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [sq_abs (ghat (w, p)), abs_nonneg (ghat (w, p)), hghat_bdd (w, p)])
    have hpmf_eq : ∀ k : Fin (L + 1), (gradEstKPMF L).toMeasure.real {k} = gradEstKProb L k := by
      intro k
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
      simp only [gradEstKPMF, PMF.ofFintype_apply]
      exact ENNReal.toReal_ofReal (gradEstKProb_pos L k).le
    refine ⟨?_, ?_, ?_⟩
    · -- Part 3a: bias `|𝔼[g_hat_i] - g_i| ≤ 1 / B`.
      have heq_mean : ∫ sample, ghat sample ∂(gradEstMeasure history a B) =
          ∫ w, (∫ reps, empGradLevelIntegrand T γ history a ξ (2 ^ L) reps i w
            ∂(replaySeqMeasure history)) ∂(levelMeasure history a) := by
        dsimp [gradEstMeasure]
        rw [integral_prod _ hghat_int]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        dsimp only
        rw [integral_prod_symm _ (hghat_inner_int w)]
        refine integral_congr_ae (ae_of_all _ fun reps => ?_)
        dsimp only
        rw [integral_fintype _ Integrable.of_finite]
        simp_rw [hpmf_eq, smul_eq_mul]
        exact gradEstimator_telescope T γ history a ξ B w reps i
      have hdiff_int_w : Integrable (fun w =>
          ∫ reps, empGradLevelIntegrand T γ history a ξ (2 ^ L) reps i w
            ∂(replaySeqMeasure history)) (levelMeasure history a) := by
        have h1 : Integrable (fun w => ∫ p : Fin (L + 1) × (ℕ → ReplayStepOmega history),
            ghat (w, p) ∂((gradEstKPMF L).toMeasure.prod (replaySeqMeasure history)))
            (levelMeasure history a) := by
          dsimp [gradEstMeasure] at hghat_int
          exact hghat_int.integral_prod_left
        refine h1.congr (ae_of_all _ fun w => ?_)
        dsimp only
        rw [integral_prod_symm _ (hghat_inner_int w)]
        refine integral_congr_ae (ae_of_all _ fun reps => ?_)
        dsimp only
        rw [integral_fintype _ Integrable.of_finite]
        simp_rw [hpmf_eq, smul_eq_mul]
        exact gradEstimator_telescope T γ history a ξ B w reps i
      rw [heq_mean, ← integral_gradLevelIntegrand_eq_exactGrad h_lem_5_1 hT hγ0 hγ1 history a ξ hV i,
        ← integral_sub hdiff_int_w hY_int]
      have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
      calc |∫ w, ((∫ reps, empGradLevelIntegrand T γ history a ξ (2 ^ L) reps i w
                ∂(replaySeqMeasure history)) -
              gradLevelIntegrand T γ history a ξ i w) ∂(levelMeasure history a)|
          ≤ ∫ w, |(∫ reps, empGradLevelIntegrand T γ history a ξ (2 ^ L) reps i w
                ∂(replaySeqMeasure history)) -
              gradLevelIntegrand T γ history a ξ i w| ∂(levelMeasure history a) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _, (1 / (B : ℝ)) ∂(levelMeasure history a) := by
            refine integral_mono (hdiff_int_w.sub hY_int).abs (integrable_const _) fun w => ?_
            have hD_meas : Measurable (fun reps : ℕ → ReplayStepOmega history =>
                empGradLevelIntegrand T γ history a ξ (2 ^ L) reps i w -
                  gradLevelIntegrand T γ history a ξ i w) :=
              (measurable_empGradLevelIntegrand_fixed_w T γ history a ξ (2 ^ L) i w).sub measurable_const
            have hD_int : Integrable (fun reps : ℕ → ReplayStepOmega history =>
                empGradLevelIntegrand T γ history a ξ (2 ^ L) reps i w -
                  gradLevelIntegrand T γ history a ξ i w) (replaySeqMeasure history) :=
              (hYL_int_w w).sub (integrable_const _)
            have hD2_int : Integrable (fun reps : ℕ → ReplayStepOmega history =>
                (empGradLevelIntegrand T γ history a ξ (2 ^ L) reps i w -
                  gradLevelIntegrand T γ history a ξ i w) ^ 2) (replaySeqMeasure history) :=
              Integrable.of_bound (hD_meas.pow_const 2).aestronglyMeasurable 16
                (ae_of_all _ fun reps => by
                  have h1 := empGradLevelIntegrand_abs_le_two hT hγ0 hγ1 history a ξ hV
                    (by positivity : 0 < 2 ^ L) reps i w
                  have h2 := gradLevelIntegrand_abs_le_two hT hγ0 hγ1 history a ξ hV i w
                  have hab : |empGradLevelIntegrand T γ history a ξ (2 ^ L) reps i w -
                      gradLevelIntegrand T γ history a ξ i w| ≤ 4 :=
                    le_trans (abs_sub _ _) (by linarith)
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                  nlinarith [sq_abs (empGradLevelIntegrand T γ history a ξ (2 ^ L) reps i w -
                    gradLevelIntegrand T γ history a ξ i w),
                    abs_nonneg (empGradLevelIntegrand T γ history a ξ (2 ^ L) reps i w -
                    gradLevelIntegrand T γ history a ξ i w)])
            have hsub_eq : (∫ reps, empGradLevelIntegrand T γ history a ξ (2 ^ L) reps i w
                ∂(replaySeqMeasure history)) - gradLevelIntegrand T γ history a ξ i w =
                ∫ reps, (empGradLevelIntegrand T γ history a ξ (2 ^ L) reps i w -
                  gradLevelIntegrand T γ history a ξ i w) ∂(replaySeqMeasure history) := by
              rw [integral_sub (hYL_int_w w) (integrable_const _)]
              simp
            rw [hsub_eq]
            have h2nd := part2_second_moment h_cit_hoe63 hT hγ0 hγ1 history a ξ hV w
              (by positivity : 0 < 2 ^ L) i
            have hfrac_le : (H : ℝ) / ((2 ^ L : ℕ) : ℝ) ≤ (1 / (B : ℝ)) ^ 2 := by
              have hcast : (H : ℝ) * (B : ℝ) ^ 2 ≤ ((2 ^ L : ℕ) : ℝ) := by
                exact_mod_cast h2L_ge
              rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
              linarith
            calc |∫ reps, (empGradLevelIntegrand T γ history a ξ (2 ^ L) reps i w -
                    gradLevelIntegrand T γ history a ξ i w) ∂(replaySeqMeasure history)|
                ≤ ∫ reps, |empGradLevelIntegrand T γ history a ξ (2 ^ L) reps i w -
                    gradLevelIntegrand T γ history a ξ i w| ∂(replaySeqMeasure history) :=
                  abs_integral_le_integral_abs
              _ ≤ Real.sqrt (∫ reps, (empGradLevelIntegrand T γ history a ξ (2 ^ L) reps i w -
                    gradLevelIntegrand T γ history a ξ i w) ^ 2 ∂(replaySeqMeasure history)) :=
                  integral_abs_le_sqrt_integral_sq hD_int.abs hD2_int
              _ ≤ Real.sqrt ((H : ℝ) / ((2 ^ L : ℕ) : ℝ)) := Real.sqrt_le_sqrt h2nd
              _ ≤ Real.sqrt ((1 / (B : ℝ)) ^ 2) := Real.sqrt_le_sqrt hfrac_le
              _ = 1 / (B : ℝ) := Real.sqrt_sq (by positivity)
        _ = 1 / (B : ℝ) := by simp
    · -- Part 3b: second moment `𝔼[g_hat_i^2] ≤ 8 + 12 * H * L`.
      have hsq_outer_int : Integrable (fun w =>
          ∫ p : Fin (L + 1) × (ℕ → ReplayStepOmega history), (ghat (w, p)) ^ 2
            ∂((gradEstKPMF L).toMeasure.prod (replaySeqMeasure history)))
          (levelMeasure history a) := by
        dsimp [gradEstMeasure] at hghat2_int
        exact hghat2_int.integral_prod_left
      dsimp [gradEstMeasure]
      rw [integral_prod _ hghat2_int]
      calc ∫ w, (∫ p : Fin (L + 1) × (ℕ → ReplayStepOmega history), (ghat (w, p)) ^ 2
              ∂((gradEstKPMF L).toMeasure.prod (replaySeqMeasure history)))
              ∂(levelMeasure history a)
          ≤ ∫ _, (8 + 12 * (H : ℝ) * (L : ℝ)) ∂(levelMeasure history a) := by
            refine integral_mono hsq_outer_int (integrable_const _) fun w => ?_
            rw [integral_prod _ (hghat2_inner_int w)]
            rw [integral_fintype _ Integrable.of_finite]
            simp_rw [hpmf_eq, smul_eq_mul]
            have hdiff_bound : ∀ k : ℕ, 0 < k →
                ∫ reps : ℕ → ReplayStepOmega history,
                  (empGradLevelIntegrand T γ history a ξ (2 ^ k) reps i w -
                    empGradLevelIntegrand T γ history a ξ (2 ^ (k - 1)) reps i w) ^ 2
                  ∂(replaySeqMeasure history) ≤ 6 * (H : ℝ) / (2 : ℝ) ^ k := by
              intro k hk
              have hpw : ∀ reps : ℕ → ReplayStepOmega history,
                  (empGradLevelIntegrand T γ history a ξ (2 ^ k) reps i w -
                    empGradLevelIntegrand T γ history a ξ (2 ^ (k - 1)) reps i w) ^ 2 ≤
                  2 * (empGradLevelIntegrand T γ history a ξ (2 ^ k) reps i w -
                    gradLevelIntegrand T γ history a ξ i w) ^ 2 +
                  2 * (empGradLevelIntegrand T γ history a ξ (2 ^ (k - 1)) reps i w -
                    gradLevelIntegrand T γ history a ξ i w) ^ 2 := by
                intro reps
                set a1 := empGradLevelIntegrand T γ history a ξ (2 ^ k) reps i w -
                  gradLevelIntegrand T γ history a ξ i w
                set a2 := empGradLevelIntegrand T γ history a ξ (2 ^ (k - 1)) reps i w -
                  gradLevelIntegrand T γ history a ξ i w
                have : empGradLevelIntegrand T γ history a ξ (2 ^ k) reps i w -
                    empGradLevelIntegrand T γ history a ξ (2 ^ (k - 1)) reps i w = a1 - a2 := by
                  dsimp [a1, a2]; ring
                rw [this]
                nlinarith [sq_nonneg (a1 + a2)]
              have hint_sq : ∀ r : ℕ, 0 < r →
                  Integrable (fun reps : ℕ → ReplayStepOmega history =>
                    (empGradLevelIntegrand T γ history a ξ r reps i w -
                      gradLevelIntegrand T γ history a ξ i w) ^ 2)
                    (replaySeqMeasure history) := fun r hr =>
                Integrable.of_bound
                  (((measurable_empGradLevelIntegrand_fixed_w T γ history a ξ r i w).sub
                    measurable_const).pow_const 2).aestronglyMeasurable 16
                  (ae_of_all _ fun reps => by
                    have h1 := empGradLevelIntegrand_abs_le_two hT hγ0 hγ1 history a ξ hV hr reps i w
                    have h2 := gradLevelIntegrand_abs_le_two hT hγ0 hγ1 history a ξ hV i w
                    have hab : |empGradLevelIntegrand T γ history a ξ r reps i w -
                        gradLevelIntegrand T γ history a ξ i w| ≤ 4 :=
                      le_trans (abs_sub _ _) (by linarith)
                    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                    nlinarith [sq_abs (empGradLevelIntegrand T γ history a ξ r reps i w -
                      gradLevelIntegrand T γ history a ξ i w),
                      abs_nonneg (empGradLevelIntegrand T γ history a ξ r reps i w -
                      gradLevelIntegrand T γ history a ξ i w)])
              have hint_lhs : Integrable (fun reps : ℕ → ReplayStepOmega history =>
                  (empGradLevelIntegrand T γ history a ξ (2 ^ k) reps i w -
                    empGradLevelIntegrand T γ history a ξ (2 ^ (k - 1)) reps i w) ^ 2)
                  (replaySeqMeasure history) :=
                Integrable.of_bound
                  (((measurable_empGradLevelIntegrand_fixed_w T γ history a ξ (2 ^ k) i w).sub
                    (measurable_empGradLevelIntegrand_fixed_w T γ history a ξ (2 ^ (k - 1)) i w)).pow_const 2).aestronglyMeasurable
                  16 (ae_of_all _ fun reps => by
                    have h1 := empGradLevelIntegrand_abs_le_two hT hγ0 hγ1 history a ξ hV
                      (by positivity : 0 < 2 ^ k) reps i w
                    have h2 := empGradLevelIntegrand_abs_le_two hT hγ0 hγ1 history a ξ hV
                      (by positivity : 0 < 2 ^ (k - 1)) reps i w
                    have hab : |empGradLevelIntegrand T γ history a ξ (2 ^ k) reps i w -
                        empGradLevelIntegrand T γ history a ξ (2 ^ (k - 1)) reps i w| ≤ 4 :=
                      le_trans (abs_sub _ _) (by linarith)
                    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                    nlinarith [sq_abs (empGradLevelIntegrand T γ history a ξ (2 ^ k) reps i w -
                      empGradLevelIntegrand T γ history a ξ (2 ^ (k - 1)) reps i w),
                      abs_nonneg (empGradLevelIntegrand T γ history a ξ (2 ^ k) reps i w -
                      empGradLevelIntegrand T γ history a ξ (2 ^ (k - 1)) reps i w)])
              have hb1 := part2_second_moment h_cit_hoe63 hT hγ0 hγ1 history a ξ hV w
                (by positivity : 0 < 2 ^ k) i
              have hb2 := part2_second_moment h_cit_hoe63 hT hγ0 hγ1 history a ξ hV w
                (by positivity : 0 < 2 ^ (k - 1)) i
              calc ∫ reps, (empGradLevelIntegrand T γ history a ξ (2 ^ k) reps i w -
                      empGradLevelIntegrand T γ history a ξ (2 ^ (k - 1)) reps i w) ^ 2
                      ∂(replaySeqMeasure history)
                  ≤ ∫ reps, (2 * (empGradLevelIntegrand T γ history a ξ (2 ^ k) reps i w -
                        gradLevelIntegrand T γ history a ξ i w) ^ 2 +
                      2 * (empGradLevelIntegrand T γ history a ξ (2 ^ (k - 1)) reps i w -
                        gradLevelIntegrand T γ history a ξ i w) ^ 2)
                      ∂(replaySeqMeasure history) :=
                    integral_mono hint_lhs
                      ((hint_sq _ (by positivity)).const_mul 2 |>.add
                        ((hint_sq _ (by positivity)).const_mul 2)) hpw
                _ = 2 * (∫ reps, (empGradLevelIntegrand T γ history a ξ (2 ^ k) reps i w -
                        gradLevelIntegrand T γ history a ξ i w) ^ 2 ∂(replaySeqMeasure history)) +
                    2 * (∫ reps, (empGradLevelIntegrand T γ history a ξ (2 ^ (k - 1)) reps i w -
                        gradLevelIntegrand T γ history a ξ i w) ^ 2 ∂(replaySeqMeasure history)) := by
                    rw [integral_add ((hint_sq _ (by positivity)).const_mul 2)
                        ((hint_sq _ (by positivity)).const_mul 2),
                      integral_const_mul, integral_const_mul]
                _ ≤ 2 * ((H : ℝ) / ((2 ^ k : ℕ) : ℝ)) +
                    2 * ((H : ℝ) / ((2 ^ (k - 1) : ℕ) : ℝ)) := by linarith
                _ = 6 * (H : ℝ) / (2 : ℝ) ^ k := by
                    have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
                      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
                      ring
                    push_cast; rw [hpow]; field_simp; ring
            have hterm0 : gradEstKProb L 0 *
                (∫ reps : ℕ → ReplayStepOmega history, (ghat (w, 0, reps)) ^ 2
                  ∂(replaySeqMeasure history)) ≤ 8 := by
              have hq0 : gradEstKProb L 0 = 1 / 2 := by
                have h0L : (0 : ℕ) < L := by omega
                simp only [gradEstKProb, gradEstKProbQ, Fin.val_zero, h0L, ↓reduceIte, zero_add,
                  pow_one]
                norm_num
              have hpw0 : ∀ reps : ℕ → ReplayStepOmega history, (ghat (w, 0, reps)) ^ 2 ≤ 16 := by
                intro reps
                have hb := empGradLevelIntegrand_abs_le_two hT hγ0 hγ1 history a ξ hV
                  (by norm_num : 0 < 1) reps i w
                have hval : ghat (w, 0, reps) =
                    2 * empGradLevelIntegrand T γ history a ξ 1 reps i w := by
                  dsimp only [ghat, gradEstimator]
                  rw [if_pos (show (0 : Fin (L + 1)).val = 0 from rfl),
                    show gradEstKProb (gradEstL n B) 0 = 1 / 2 from hq0]
                  ring
                rw [hval]
                nlinarith [sq_abs (empGradLevelIntegrand T γ history a ξ 1 reps i w),
                  abs_nonneg (empGradLevelIntegrand T γ history a ξ 1 reps i w)]
              have hint0 : Integrable (fun reps : ℕ → ReplayStepOmega history =>
                  (ghat (w, 0, reps)) ^ 2) (replaySeqMeasure history) :=
                Integrable.of_bound
                  ((hghat_meas.pow_const 2).comp
                    (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable
                  16 (ae_of_all _ fun reps => by
                    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpw0 reps)
              have hle : ∫ reps : ℕ → ReplayStepOmega history, (ghat (w, 0, reps)) ^ 2
                  ∂(replaySeqMeasure history) ≤ 16 := by
                calc _ ≤ ∫ _, (16 : ℝ) ∂(replaySeqMeasure history) :=
                      integral_mono hint0 (integrable_const _) hpw0
                  _ = 16 := by simp
              rw [hq0]; linarith
            have hterm_pos : ∀ k : Fin (L + 1), 0 < k.val →
                gradEstKProb L k *
                  (∫ reps : ℕ → ReplayStepOmega history, (ghat (w, k, reps)) ^ 2
                    ∂(replaySeqMeasure history)) ≤
                  if k.val < L then 12 * (H : ℝ) else 6 * (H : ℝ) := by
              intro k hk
              have hqpos := gradEstKProb_pos L k
              have hfun : (fun reps : ℕ → ReplayStepOmega history => (ghat (w, k, reps)) ^ 2) =
                  fun reps => (gradEstKProb L k)⁻¹ ^ 2 *
                    (empGradLevelIntegrand T γ history a ξ (2 ^ k.val) reps i w -
                      empGradLevelIntegrand T γ history a ξ (2 ^ (k.val - 1)) reps i w) ^ 2 := by
                funext reps
                dsimp only [ghat, gradEstimator]
                rw [if_neg hk.ne', div_eq_inv_mul, mul_pow]
              rw [hfun, integral_const_mul]
              have hmul : gradEstKProb L k * ((gradEstKProb L k)⁻¹ ^ 2 *
                  ∫ reps, (empGradLevelIntegrand T γ history a ξ (2 ^ k.val) reps i w -
                    empGradLevelIntegrand T γ history a ξ (2 ^ (k.val - 1)) reps i w) ^ 2
                    ∂(replaySeqMeasure history)) ≤
                  (gradEstKProb L k)⁻¹ * (6 * (H : ℝ) / (2 : ℝ) ^ k.val) := by
                have h1 : gradEstKProb L k * (gradEstKProb L k)⁻¹ ^ 2 = (gradEstKProb L k)⁻¹ := by
                  field_simp [hqpos.ne']
                rw [← mul_assoc, h1]
                exact mul_le_mul_of_nonneg_left (hdiff_bound k.val hk) (inv_nonneg.mpr hqpos.le)
              refine le_trans hmul ?_
              split_ifs with hlt
              · have hqk : gradEstKProb L k = (1 / 2 : ℝ) ^ (k.val + 1) := by
                  simp [gradEstKProb, gradEstKProbQ, hlt]
                rw [hqk, pow_succ]
                have hcancel : (1 / 2 : ℝ) ^ k.val * (2 : ℝ) ^ k.val = 1 := by
                  rw [← mul_pow]; norm_num
                field_simp
                rw [show (1 / 2 : ℝ) ^ k.val * (2 : ℝ) ^ k.val = 1 by
                  rw [← mul_pow]; norm_num]
                norm_num
              · have hqk : gradEstKProb L k = (1 / 2 : ℝ) ^ L := by
                  simp [gradEstKProb, gradEstKProbQ, hlt]
                have hkL : k.val = L := by omega
                rw [hqk, hkL]
                have hinv : ((1 / 2 : ℝ) ^ L)⁻¹ = (2 : ℝ) ^ L := by
                  rw [one_div, inv_pow, inv_inv]
                rw [hinv]
                field_simp
                exact le_rfl
            rw [Fin.sum_univ_succ]
            have hmid_last : (∑ k : Fin L, gradEstKProb L k.succ *
                ∫ reps : ℕ → ReplayStepOmega history, (ghat (w, k.succ, reps)) ^ 2
                  ∂(replaySeqMeasure history)) ≤
                12 * (H : ℝ) * ((L : ℝ) - 1) + 6 * (H : ℝ) := by
              have hle_sum : (∑ k : Fin L, gradEstKProb L k.succ *
                  ∫ reps : ℕ → ReplayStepOmega history, (ghat (w, k.succ, reps)) ^ 2
                    ∂(replaySeqMeasure history)) ≤
                  ∑ k : Fin L, (if k.succ.val < L then 12 * (H : ℝ) else 6 * (H : ℝ)) :=
                Finset.sum_le_sum fun k _ => hterm_pos k.succ (by simp [Fin.succ])
              refine le_trans hle_sum ?_
              have hL_eq : L = (L - 1) + 1 := by omega
              conv_lhs =>
                rw [show (∑ k : Fin L, if k.succ.val < L then 12 * (H : ℝ) else 6 * (H : ℝ)) =
                  ∑ m ∈ Finset.range L, if m + 1 < L then 12 * (H : ℝ) else 6 * (H : ℝ) by
                    rw [← Fin.sum_univ_eq_sum_range]
                    refine Finset.sum_congr rfl fun k _ => by simp [Fin.succ]]
              conv_lhs => rw [show L = (L - 1) + 1 from hL_eq, Finset.sum_range_succ]
              have hpre : ∑ m ∈ Finset.range (L - 1),
                  (if m + 1 < (L - 1) + 1 then 12 * (H : ℝ) else 6 * (H : ℝ)) =
                  ((L - 1 : ℕ) : ℝ) * (12 * (H : ℝ)) := by
                have hc : ∀ m ∈ Finset.range (L - 1),
                    (if m + 1 < (L - 1) + 1 then 12 * (H : ℝ) else 6 * (H : ℝ)) = 12 * (H : ℝ) := by
                  intro m hm
                  rw [if_pos (by simp only [Finset.mem_range] at hm; omega)]
                rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              rw [hpre, if_neg (lt_irrefl _), Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
              exact le_of_eq (by ring)
            nlinarith [show (0 : ℝ) ≤ (H : ℝ) by positivity]
        _ = 8 + 12 * (H : ℝ) * (L : ℝ) := by simp
    · -- Part 3c: `8 + 12 * H * L ≤ 16 * H * (L + 1)`.
      have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
      have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      nlinarith

end UL
