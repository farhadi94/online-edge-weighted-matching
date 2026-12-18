import UL.Proof.clm_e_impl.EstimatorLaw
set_option autoImplicit false

/-! Lemma 3: the discrete multiplicative-weights planner has the law of the planner of
Definition E.3 (`PlannerLaw`). -/

namespace UL.Proof_clm_e_impl

open MeasureTheory UL.ClmETrajectory
open UL.Proof_clm_e_poly_time.PayoffInfra
open scoped ENNReal

/-- Resampling one coordinate of a finite product preserves the product measure. -/
lemma lintegral_pi_update {T : ℕ} {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (k : Fin T) (f : (Fin T → Ω) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ s, f s ∂Measure.pi (fun _ : Fin T => ν) =
      ∫⁻ s, ∫⁻ x, f (Function.update s k x) ∂ν ∂Measure.pi (fun _ : Fin T => ν) := by
  have hm : Measurable fun q : (Fin T → Ω) × Ω => Function.update q.1 k q.2 := by
    refine measurable_pi_lambda _ fun i => ?_
    by_cases hi : i = k
    · subst hi; simpa using measurable_snd
    · simpa [Function.update_of_ne hi] using (measurable_pi_apply i).comp measurable_fst
  have hmap : Measure.map (fun q : (Fin T → Ω) × Ω => Function.update q.1 k q.2)
      ((Measure.pi fun _ : Fin T => ν).prod ν) = Measure.pi fun _ : Fin T => ν := by
    refine (Measure.pi_eq fun t ht => ?_).symm
    rw [Measure.map_apply hm (MeasurableSet.univ_pi ht)]
    have hset : (fun q : (Fin T → Ω) × Ω => Function.update q.1 k q.2) ⁻¹' Set.univ.pi t =
        (Set.univ.pi (Function.update t k Set.univ)) ×ˢ t k := by
      ext q
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
      constructor
      · intro h
        refine ⟨fun i => ?_, by simpa using h k⟩
        by_cases hi : i = k
        · subst hi; simp
        · simpa [Function.update_of_ne hi] using h i
      · rintro ⟨h1, h2⟩ i
        by_cases hi : i = k
        · subst hi; simpa using h2
        · simpa [Function.update_of_ne hi] using h1 i
    rw [hset, Measure.prod_prod, Measure.pi_pi,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ (fun i => ν (t i)) (Finset.mem_univ k)]
    simp only [Function.update_self, measure_univ, one_mul]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  conv_lhs => rw [← hmap]
  rw [lintegral_map hf hm]
  exact lintegral_prod _ (hf.comp hm).aemeasurable

variable (selFn : SelFn) (ctrlFn : CtrlFn) {n : ℕ}

/-- Rounded benchmark vector of real weights. -/
noncomputable def yR (B : ℕ) (W : Option (Fin n) → ℝ) : Option (Fin n) → ℚ :=
  mwRoundVecQ n B (mwNormalize W)

lemma measurable_yR (B : ℕ) (y : Option (Fin n) → ℚ) :
    MeasurableSet {W : Option (Fin n) → ℝ | yR B W = y} := by
  have hset : {W : Option (Fin n) → ℝ | yR B W = y} =
      ⋂ u : Option (Fin n), {W | yR B W u = y u} := by
    ext W; simp [funext_iff]
  rw [hset]
  refine MeasurableSet.iInter fun u => ?_
  letI : MeasurableSpace ℚ := ⊤
  haveI : DiscreteMeasurableSpace ℚ := ⟨fun _ => trivial⟩
  have hnorm : ∀ v, Measurable fun W : Option (Fin n) → ℝ => mwNormalize W v := fun v =>
    (measurable_pi_apply v).div (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
  have hfl : ∀ i : Fin n, Measurable (fun W : Option (Fin n) → ℝ =>
      (Nat.floor (((n : ℝ) * (B : ℝ)) * mwNormalize W (some i)) : ℚ) /
        ((n : ℚ) * (B : ℚ))) := by
    intro i
    have hcast : Measurable (fun m : ℕ => (m : ℚ) / ((n : ℚ) * (B : ℚ))) := fun _ _ => trivial
    exact (hcast.comp Nat.measurable_floor).comp (measurable_const.mul (hnorm (some i)))
  cases u with
  | some i => exact (hfl i) (measurableSet_singleton (y (some i)))
  | none =>
    have hpi := measurable_pi_lambda _ hfl
    have hfn : Measurable (fun f : Fin n → ℚ => (1 : ℚ) - ∑ i : Fin n, f i) :=
      measurable_of_countable _
    exact (hfn.comp hpi) (measurableSet_singleton (y none))

lemma upd_cast (B : ℕ) (W g : Option (Fin n) → ℚ) :
    mwUpdateWeights (mwEta n B) (castV W) (castV g) = castV (updQ B W g) := by
  funext i; simp only [mwUpdateWeights, castV, updQ, mwEta]; push_cast; ring

/-- The weights of Definition E.3 have the law of the discrete recursion. -/
theorem weights_law (h_lem_4_2 : S_lem_4_2) (h : CHist n) (a : RatArrival n) (hV : 0 < VQ h a)
    (B : ℕ) : ∀ (t : ℕ), t ≤ mwSteps n B → ∀ F : (Option (Fin n) → ℝ) → ℝ≥0∞, Measurable F →
    letI := gradEstMeasurableSpace (selH selFn ctrlFn h) B
    ∫⁻ s, F (mwWeightsAt paperCostTable appEGamma (selH selFn ctrlFn h) a.toArrival B
        (ClmDAppE.oracleAction selFn ctrlFn) s t)
        ∂Measure.pi (fun _ : Fin (mwSteps n B) =>
          gradEstMeasure (selH selFn ctrlFn h) a.toArrival B) =
      ∑' W, weightsPMF selFn ctrlFn h a B t W * F (castV W) := by
  letI := gradEstMeasurableSpace (selH selFn ctrlFn h) B
  haveI := isProb_gradEst (selH selFn ctrlFn h) a.toArrival B
  set ν := gradEstMeasure (selH selFn ctrlFn h) a.toArrival B with hν
  intro t
  induction t with
  | zero =>
    intro _ F _
    simp only [mwWeightsAt, lintegral_const, measure_univ, mul_one, weightsPMF]
    rw [tsum_eq_single fun _ => 1]
    · simp only [PMF.pure_apply_self, one_mul]
      congr 1; funext i; simp [mwInitWeights, castV]
    · intro W hW; simp [PMF.pure_apply, hW]
  | succ t ih =>
    intro ht F hF
    have hlt : t < mwSteps n B := by omega
    let est : (Option (Fin n) → ℚ) → GradEstOmega (selH selFn ctrlFn h) B → Option (Fin n) → ℝ :=
      fun y x => gradEstimator paperCostTable appEGamma (selH selFn ctrlFn h) a.toArrival
        (selAct selFn ctrlFn (some y)) B x
    have hest : ∀ y, Measurable (est y) := fun y =>
      measurable_pi_lambda _ fun i => measurable_gradEstimator _ _ _ _ _ _ i
    have hupd : Measurable fun q : (Option (Fin n) → ℝ) × (Option (Fin n) → ℝ) =>
        mwUpdateWeights (mwEta n B) q.1 q.2 := by
      refine measurable_pi_lambda _ fun i => ?_
      have h1 : Measurable fun q : (Option (Fin n) → ℝ) × (Option (Fin n) → ℝ) => q.1 i :=
        (measurable_pi_apply i).comp measurable_fst
      have h2 : Measurable fun q : (Option (Fin n) → ℝ) × (Option (Fin n) → ℝ) => q.2 i :=
        (measurable_pi_apply i).comp measurable_snd
      exact h1.mul ((measurable_const.sub (measurable_const.mul h2)).add
        (measurable_const.mul (h2.pow_const 2)))
    let K : (Option (Fin n) → ℚ) → (Option (Fin n) → ℝ) → ℝ≥0∞ := fun y W =>
      ∫⁻ x, F (mwUpdateWeights (mwEta n B) W (est y x)) ∂ν
    have hK : ∀ y, Measurable (K y) := by
      intro y
      have : Measurable fun q : (Option (Fin n) → ℝ) × GradEstOmega (selH selFn ctrlFn h) B =>
          F (mwUpdateWeights (mwEta n B) q.1 (est y q.2)) :=
        hF.comp (hupd.comp (measurable_fst.prodMk ((hest y).comp measurable_snd)))
      exact this.lintegral_prod_right'
    let G : (Option (Fin n) → ℝ) → ℝ≥0∞ := fun W => K (yR B W) W
    have hG : Measurable G := by
      have : G = fun W => ∑' y : Option (Fin n) → ℚ,
          Set.indicator {W | yR B W = y} (K y) W := by
        funext W
        rw [tsum_eq_single (yR B W)]
        · simp [G]
        · intro y hy; exact Set.indicator_of_notMem (fun h => hy h.symm) _
      rw [this]
      exact Measurable.ennreal_tsum fun y => (hK y).indicator (measurable_yR B y)
    have hmW : Measurable fun s : Fin (mwSteps n B) → GradEstOmega (selH selFn ctrlFn h) B =>
        F (mwWeightsAt paperCostTable appEGamma (selH selFn ctrlFn h) a.toArrival B
          (ClmDAppE.oracleAction selFn ctrlFn) s (t + 1)) :=
      hF.comp (measurable_pi_lambda _ fun v => measurable_mwWeightsAt _ _ _ _ _ _ _ v)
    rw [lintegral_pi_update ν ⟨t, hlt⟩ _ hmW]
    have hstep : ∀ (s : Fin (mwSteps n B) → GradEstOmega (selH selFn ctrlFn h) B)
        (x : GradEstOmega (selH selFn ctrlFn h) B),
        mwWeightsAt paperCostTable appEGamma (selH selFn ctrlFn h) a.toArrival B
          (ClmDAppE.oracleAction selFn ctrlFn) (Function.update s ⟨t, hlt⟩ x) (t + 1) =
        mwUpdateWeights (mwEta n B) (mwWeightsAt paperCostTable appEGamma (selH selFn ctrlFn h)
          a.toArrival B (ClmDAppE.oracleAction selFn ctrlFn) s t)
          (est (yR B (mwWeightsAt paperCostTable appEGamma (selH selFn ctrlFn h) a.toArrival B
            (ClmDAppE.oracleAction selFn ctrlFn) s t)) x) := by
      intro s x
      have h1 := mwWeightsAt_update_eq paperCostTable appEGamma (selH selFn ctrlFn h) a.toArrival B
        (ClmDAppE.oracleAction selFn ctrlFn) s ⟨t, hlt⟩ x
      dsimp only at h1
      conv_lhs => unfold mwWeightsAt
      rw [dif_pos hlt, h1, Function.update_self]
      rfl
    simp only [hstep]
    change ∫⁻ s, G (mwWeightsAt paperCostTable appEGamma (selH selFn ctrlFn h) a.toArrival B
      (ClmDAppE.oracleAction selFn ctrlFn) s t) ∂_ = _
    rw [ih (by omega) G hG, weightsPMF, tsum_bind]
    refine tsum_congr fun W => ?_
    congr 1
    have hFW : Measurable fun g : Option (Fin n) → ℝ =>
        F (mwUpdateWeights (mwEta n B) (castV W) g) :=
      hF.comp (hupd.comp (measurable_const.prodMk measurable_id))
    have h2 := ghat_law selFn ctrlFn h_lem_4_2 h a hV B (some (yOf B W)) _ hFW
    rw [tsum_map]
    refine Eq.trans ?_ (h2.trans (tsum_congr fun g => by rw [upd_cast]))
    rfl

lemma Bm_eq (m : ℕ) (hm : 0 < m) (h : CHist n) :
    mwArrivalB (selH selFn ctrlFn h) (1 / (m : ℝ)) = Bm m (h.length + 1) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold mwArrivalB mwParamB Bm
  have hlen : (selH selFn ctrlFn h).length = h.length := by simp [selH]
  rw [hlen]
  have : 12 * ((h.length + 1 : ℕ) : ℝ) * (1 + (Nat.log 2 (h.length + 1) : ℝ)) ^ 2 / (1 / (m : ℝ)) =
      ((12 * (h.length + 1) * (1 + Nat.log 2 (h.length + 1)) ^ 2 * m : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [this, Nat.ceil_natCast]

/-- Law of the selected rounded vector `y_I`. -/
lemma chosen_law (h_lem_4_2 : S_lem_4_2) (h : CHist n) (a : RatArrival n) (hV : 0 < VQ h a)
    (B : ℕ) (hB : 0 < B) (y : Option (Fin n) → ℚ) :
    letI := mwSampleMeasurableSpace (selH selFn ctrlFn h) B
    mwSampleMeasure (selH selFn ctrlFn h) a.toArrival B hB
        {s | mwStepRoundedQ paperCostTable appEGamma (selH selFn ctrlFn h) a.toArrival B
          (ClmDAppE.oracleAction selFn ctrlFn) s.1 s.2 = y} =
      ((CostModel.uniformNat (mwSteps n B)).bind fun t =>
        (weightsPMF selFn ctrlFn h a B t).map (yOf B)) y := by
  classical
  letI := gradEstMeasurableSpace (selH selFn ctrlFn h) B
  letI := mwSampleMeasurableSpace (selH selFn ctrlFn h) B
  haveI := isProb_gradEst (selH selFn ctrlFn h) a.toArrival B
  have hT := mwSteps_pos n B hB
  set T := mwSteps n B with hTdef
  have hmeas := Proof_clm_e_poly_time.Ratio.measurableSet_rounded_eq (selH selFn ctrlFn h)
    a.toArrival B (ClmDAppE.oracleAction selFn ctrlFn) y
  unfold mwSampleMeasure
  rw [Measure.prod_apply_symm hmeas,
    Proof_clm_e_trajectory_Race2.P4Aux.pmf_toMeasure_lintegral]
  have hR : ((CostModel.uniformNat T).bind fun t =>
        (weightsPMF selFn ctrlFn h a B t).map (yOf B)) y =
      ∑' t : Fin T, mwIndexPMF n B hB t * ((weightsPMF selFn ctrlFn h a B t).map (yOf B)) y := by
    unfold CostModel.uniformNat
    rw [dif_pos hT, PMF.bind_map, PMF.bind_apply]
    rfl
  rw [hR]
  refine tsum_congr fun t => ?_
  congr 1
  let F : (Option (Fin n) → ℝ) → ℝ≥0∞ := Set.indicator {W | yR B W = y} 1
  have hF : Measurable F := measurable_one.indicator (measurable_yR B y)
  have h1 := weights_law selFn ctrlFn h_lem_4_2 h a hV B t.val t.isLt.le F hF
  have h2 : ∀ s : Fin T → GradEstOmega (selH selFn ctrlFn h) B,
      F (mwWeightsAt paperCostTable appEGamma (selH selFn ctrlFn h) a.toArrival B
        (ClmDAppE.oracleAction selFn ctrlFn) s t) =
      Set.indicator ((fun s => (s, t)) ⁻¹'
        {s : MWSampleOmega (selH selFn ctrlFn h) B | mwStepRoundedQ paperCostTable appEGamma
          (selH selFn ctrlFn h) a.toArrival B (ClmDAppE.oracleAction selFn ctrlFn) s.1 s.2 = y})
        1 s := fun s => rfl
  rw [lintegral_congr h2, lintegral_indicator_one (measurable_prodMk_right hmeas)] at h1
  rw [h1, PMF.map_apply]
  refine tsum_congr fun W => ?_
  have h3 : F (castV W) = if y = yOf B W then 1 else 0 := by
    change Set.indicator {W | yR B W = y} 1 (castV W) = _
    have : (castV W ∈ {W | yR B W = y}) ↔ y = yOf B W := eq_comm
    by_cases hy : y = yOf B W
    · rw [Set.indicator_of_mem (this.2 hy), if_pos hy]; rfl
    · rw [Set.indicator_of_notMem (fun h => hy (this.1 h)), if_neg hy]
  rw [h3]; split_ifs <;> simp

/-- Lemma 3. -/
theorem plannerLaw (h_lem_4_2 : S_lem_4_2) : PlannerLaw := by
  classical
  intro selFn ctrlFn _ m hm n h a F
  have hε : (0 : ℝ) < 1 / (m : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hm)
  have hmax := maxOffered_eq selFn ctrlFn h a
  by_cases hV : 0 < VQ h a
  · have hVR : 0 < maxOfferedWeight (selH selFn ctrlFn h) a.toArrival := by
      rw [hmax]; exact_mod_cast hV
    set B := mwArrivalB (selH selFn ctrlFn h) (1 / (m : ℝ)) with hBdef
    have hB : 0 < B := mwArrivalB_pos _ hε
    let Q : PMF (Option (Fin n) → ℚ) := (CostModel.uniformNat (mwSteps n B)).bind fun t =>
      (weightsPMF selFn ctrlFn h a B t).map (yOf B)
    have hplan : planPMF selFn ctrlFn m h a = Q.map some := by
      unfold planPMF
      rw [if_pos hV, ← Bm_eq selFn ctrlFn m hm h, PMF.map_bind]
      congr 1; funext t; rw [PMF.map_comp]; rfl
    have hraw : ∀ κ : mwGridIndex n B, mwGridRawWeight (1 / (m : ℝ)) hε
        (ClmDAppE.oracleAction selFn ctrlFn) (selH selFn ctrlFn h) a.toArrival κ =
        (Q (mwGridVec n B κ)).toReal := by
      intro κ
      unfold mwGridRawWeight Measure.real
      congr 1
      exact chosen_law selFn ctrlFn h_lem_4_2 h a hV B hB (mwGridVec n B κ)
    have hsum := Proof_clm_e_poly_time.Ratio.sum_mwGridRawWeight (1 / (m : ℝ)) hε
      (ClmDAppE.oracleAction selFn ctrlFn) (selH selFn ctrlFn h) a.toArrival hVR
    simp only [← hBdef, hraw] at hsum
    have hinj := Proof_clm_e_poly_time.Ratio.mwGridVec_injective (n := n) hB
    let grid : Finset (Option (Fin n) → ℚ) := Finset.univ.image (mwGridVec n B)
    have hsumG : ∑ y ∈ grid, Q y = 1 := by
      rw [Finset.sum_image fun _ _ _ _ h => hinj h]
      have hne : ∀ κ ∈ (Finset.univ : Finset (mwGridIndex n B)), Q (mwGridVec n B κ) ≠ ⊤ :=
        fun κ _ => PMF.apply_ne_top _ _
      rw [← ENNReal.toReal_eq_one_iff, ENNReal.toReal_sum hne]; exact hsum
    have hsupp : ∀ y ∈ Q.support, y ∈ grid := by
      intro y hy
      by_contra hn
      have h1 : ∑ z ∈ insert y grid, Q z ≤ 1 := by
        rw [← Q.tsum_coe]; exact ENNReal.sum_le_tsum _
      rw [Finset.sum_insert hn, hsumG] at h1
      have h2 : Q y = 0 := by
        by_contra h0
        have : (1 : ℝ≥0∞) < Q y + 1 := by
          rw [add_comm]; exact ENNReal.lt_add_right ENNReal.one_ne_top h0
        exact absurd h1 (not_le.2 this)
      exact (PMF.mem_support_iff _ _).1 hy h2
    have hfin : FinSupp Q := grid.finite_toSet.subset fun y hy => hsupp y hy
    refine ⟨by rw [hplan]; exact hfin.map _, ?_⟩
    dsimp only
    have hpick : appEPick (1 / (m : ℝ)) hε (ClmDAppE.oracleAction selFn ctrlFn)
        (selH selFn ctrlFn h) a.toArrival = mwGridMixture (1 / (m : ℝ)) hε
          (ClmDAppE.oracleAction selFn ctrlFn) (selH selFn ctrlFn h) a.toArrival := by
      unfold appEPick; rw [if_pos hVR]
    rw [hpick, Proof_clm_e_poly_time.Ratio.mwGridMixture_sum_eq_integral _ hε _ _ _ hVR,
      Proof_clm_e_poly_time.Ratio.integral_chosenAction_eq_grid_sum _ hε _ _ _ hVR, hplan,
      E_map hfin, E_eq_sum grid hsupp, Finset.sum_image fun _ _ _ _ h => hinj h]
    refine Finset.sum_congr rfl fun κ _ => ?_
    exact congrArg (fun x : ℝ => x * F (selAct selFn ctrlFn (some (mwGridVec n B κ)))) (hraw κ)
  · have hVR : ¬ 0 < maxOfferedWeight (selH selFn ctrlFn h) a.toArrival := by
      rw [hmax]; exact_mod_cast hV
    have hplan : planPMF selFn ctrlFn m h a = PMF.pure none := by
      unfold planPMF; rw [if_neg hV]
    rw [hplan]
    refine ⟨FinSupp.pure _, ?_⟩
    dsimp only
    have hpick : appEPick (1 / (m : ℝ)) hε (ClmDAppE.oracleAction selFn ctrlFn)
        (selH selFn ctrlFn h) a.toArrival = allDummyMixture n := by
      unfold appEPick; rw [if_neg hVR]
    rw [hpick, E_pure]
    simp [allDummyMixture, selAct]

end UL.Proof_clm_e_impl
