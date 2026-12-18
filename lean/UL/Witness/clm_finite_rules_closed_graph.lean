import UL.Stmt.clm_finite_rules_closed_graph
set_option autoImplicit false

namespace UL

private noncomputable def constOneTable : CostTable :=
  { F := fun _ _ _ _ => 1, a := fun _ => 0 }

private lemma uniformUnitMeasure_isProb :
    MeasureTheory.IsProbabilityMeasure uniformUnitMeasure := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · simp [Real.volume_Icc]
  · simp [Real.volume_Icc]

private lemma keyMeasure_isProb {V : Type*} [Fintype V] :
    MeasureTheory.IsProbabilityMeasure (keyMeasure V) := by
  haveI : MeasureTheory.IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProb
  dsimp [keyMeasure]
  infer_instance

private lemma keyMeasureWithPhantom_isProb {V : Type*} [Fintype V] :
    MeasureTheory.IsProbabilityMeasure (keyMeasureWithPhantom V) := by
  haveI : MeasureTheory.IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProb
  haveI : MeasureTheory.IsProbabilityMeasure (keyMeasure V) := keyMeasure_isProb
  dsimp [keyMeasureWithPhantom]
  infer_instance

private lemma meshInterp_const_one {f : ℕ → ℝ} (hf : ∀ k ≤ meshN, f k = 1)
    {v : ℝ} (hv : v ∈ meshPoints) :
    meshInterp f v = 1 := by
  rcases hv with ⟨m, hm, rfl⟩
  dsimp [meshInterp, meshPoint]
  have hm21 : m ∈ Finset.range (meshN + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
  have hmN : (meshN : ℝ) ≠ 0 := by norm_num [meshN]
  rw [Finset.sum_eq_single m]
  · rw [hf m hm, mul_div_cancel₀ _ hmN, sub_self, abs_zero, sub_zero, one_mul]
    norm_num
  · intro k _ hkm
    have habs : (1 : ℝ) ≤ |(meshN : ℝ) * ((m : ℝ) / (meshN : ℝ)) - (k : ℝ)| := by
      rw [mul_div_cancel₀ _ hmN]
      rcases lt_or_gt_of_ne hkm with hlt | hgt
      · have h : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ m)
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have h : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ k)
        rw [abs_of_neg (by linarith)]
        linarith
    have hmax : max (0 : ℝ) (1 - |(meshN : ℝ) * ((m : ℝ) / (meshN : ℝ)) - (k : ℝ)|) = 0 :=
      max_eq_left (sub_nonpos.mpr habs)
    rw [hmax, mul_zero]
  · intro hnot
    exact absurd hm21 hnot

private lemma exposureKnot_strictMono : StrictMono exposureKnot := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [exposureKnot, exposureKnotsQ] <;> norm_num

private lemma exposureInterp_const {c q : ℝ} :
    exposureInterp (fun _ => c) q = c := by
  dsimp [exposureInterp]
  split_ifs with h0 h11
  · rfl
  · rfl
  · have hlt0 : exposureKnot 0 < q := lt_of_not_ge h0
    have hlt11 : q < exposureKnot 11 := lt_of_not_ge h11
    have hex : ∃ j : Fin 11, exposureKnot j.castSucc ≤ q ∧ q < exposureKnot j.succ := by
      by_cases h1 : q < exposureKnot 1
      · exact ⟨0, hlt0.le, h1⟩
      · by_cases h2 : q < exposureKnot 2
        · exact ⟨1, le_of_not_gt h1, h2⟩
        · by_cases h3 : q < exposureKnot 3
          · exact ⟨2, le_of_not_gt h2, h3⟩
          · by_cases h4 : q < exposureKnot 4
            · exact ⟨3, le_of_not_gt h3, h4⟩
            · by_cases h5 : q < exposureKnot 5
              · exact ⟨4, le_of_not_gt h4, h5⟩
              · by_cases h6 : q < exposureKnot 6
                · exact ⟨5, le_of_not_gt h5, h6⟩
                · by_cases h7 : q < exposureKnot 7
                  · exact ⟨6, le_of_not_gt h6, h7⟩
                  · by_cases h8 : q < exposureKnot 8
                    · exact ⟨7, le_of_not_gt h7, h8⟩
                    · by_cases h9 : q < exposureKnot 9
                      · exact ⟨8, le_of_not_gt h8, h9⟩
                      · by_cases h10 : q < exposureKnot 10
                        · exact ⟨9, le_of_not_gt h9, h10⟩
                        · exact ⟨10, le_of_not_gt h10, hlt11⟩
    rcases hex with ⟨j, hj1, hj2⟩
    rw [Finset.sum_eq_single j]
    · simp only [hj1, hj2, and_self, ↓reduceIte]
      ring
    · intro k _ hkj
      have hdisj : ¬ (exposureKnot k.castSucc ≤ q ∧ q < exposureKnot k.succ) := by
        intro ⟨hk1, hk2⟩
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · have hle : k.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
          have hknot : exposureKnot k.succ ≤ exposureKnot j.castSucc :=
            exposureKnot_strictMono.monotone hle
          linarith
        · have hle : j.succ ≤ k.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
          have hknot : exposureKnot j.succ ≤ exposureKnot k.castSucc :=
            exposureKnot_strictMono.monotone hle
          linarith
      simp [hdisj]
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot

private lemma constOneTable_evalBaseline (q : ℝ) : constOneTable.evalBaseline q = 0 := by
  dsimp [CostTable.evalBaseline, constOneTable]
  exact exposureInterp_const

private lemma constOneTable_eval (τ : Fin 4) (e : Fin 2) (q : ℝ) {v : ℝ}
    (hv : v ∈ meshPoints) :
    constOneTable.eval τ e q v = 1 := by
  dsimp [CostTable.eval]
  have hknot : ∀ j : Fin 12, constOneTable.evalAtKnot τ e j v = 1 := fun j => by
    dsimp [CostTable.evalAtKnot]
    refine meshInterp_const_one (fun k hk => ?_) hv
    have hk' : k < 21 := by dsimp [meshN] at hk; omega
    rw [dif_pos hk']
    rfl
  simp_rw [hknot]
  exact exposureInterp_const

theorem W_clm_finite_rules_closed_graph.{u_1, u_2} :
    ∃ (ι : Type u_1) (_ : Fintype ι) (_ : DecidableEq ι) (T : CostTable)
      (R : Type u_2) (_ : Fintype R) (C : R → Set (ι → ℝ)) (uRule : R → (ι → ℝ) → ι → ℝ),
      Nonempty ι ∧
      (∀ r : R, C r ⊆ stdSimplex ℝ ι) ∧
      (∀ r : R, IsClosed (C r)) ∧
      (stdSimplex ℝ ι ⊆ ⋃ r : R, C r) ∧
      (∀ r : R, ∀ i : ι, ContinuousOn (fun d => uRule r d i) (C r)) ∧
      (∀ r : R, ∀ d ∈ C r,
        (∀ i : ι, sec7Delta * d i ≤ uRule r d i ∧ uRule r d i ≤ d i / sec7M) ∧
        1 ≤ ∑ i : ι, uRule r d i) ∧
      (∀ r : R, ∀ d ∈ C r, ∀ i : ι, 0 < d i →
        ∀ b ∈ Set.Icc (sec7Delta * d i) (uRule r d i), b ≤ 1 →
          ∃ Z : PermanentOrder ι → ℝ → ℝ,
            (∀ π : PermanentOrder ι, IsControl (d i) (alg1PredMass d π i) (Z π)) ∧
            ∀ s ∈ ({0, 1 - b} : Set ℝ), ∀ σ ∈ ({0, 1} : Set ℝ),
              meshTestPasses T i d Z b s σ) := by
  refine ⟨ULift.{u_1, 0} (Fin 1), inferInstance, inferInstance,
    constOneTable,
    ULift.{u_2, 0} PUnit, inferInstance,
    fun _ => stdSimplex ℝ (ULift.{u_1, 0} (Fin 1)),
    fun _ _ _ => 1, ?_⟩
  refine ⟨⟨ULift.up 0⟩, fun _ => Set.Subset.rfl,
    fun _ => isClosed_stdSimplex (ULift.{u_1, 0} (Fin 1)), ?_,
    fun _ _ => continuousOn_const, ?_, ?_⟩
  · intro d hd
    exact Set.mem_iUnion.mpr ⟨ULift.up PUnit.unit, hd⟩
  · intro _ d hd
    have hsum : ∑ i : ULift.{u_1, 0} (Fin 1), d i = 1 := hd.2
    have huniq : ∀ i : ULift.{u_1, 0} (Fin 1), d i = 1 := by
      intro i
      have hi : i = ULift.up 0 := by
        rcases i with ⟨j⟩
        fin_cases j
        rfl
      subst hi
      simpa using hsum
    refine ⟨fun i => ?_, ?_⟩
    · rw [huniq i]
      norm_num [sec7Delta, sec7DeltaQ, sec7M, sec7MQ]
    · simp
  · intro _ d hd i _ b hb _
    have hd1 : d i = 1 := by
      have hi : i = ULift.up 0 := by
        rcases i with ⟨j⟩
        fin_cases j
        rfl
      have hsum : ∑ j : ULift.{u_1, 0} (Fin 1), d j = 1 := hd.2
      simpa [hi] using hsum
    have hx0 : ∀ π : PermanentOrder (ULift.{u_1, 0} (Fin 1)), alg1PredMass d π i = 0 := by
      intro π
      dsimp [alg1PredMass]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : j = i := by
        rcases j with ⟨j⟩
        rcases i with ⟨i⟩
        fin_cases j
        fin_cases i
        rfl
      simp [hj]
    refine ⟨fun _ r => r, ?_, ?_⟩
    · intro π
      rw [hd1, hx0 π]
      refine ⟨⟨continuous_id.continuousOn, fun k _ => ⟨1, 0, fun r _ => by ring⟩⟩,
        rfl, rfl, fun k _ r _ => ?_, fun r _ => by linarith⟩
      simp
    · intro s _ σ hσ q _ X _ ν hν B _
      haveI : MeasureTheory.IsProbabilityMeasure
          (keyMeasureWithPhantom (ULift.{u_1, 0} (Fin 1))) := keyMeasureWithPhantom_isProb
      have hσ_cases : σ = 0 ∨ σ = 1 := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hσ
      have hOld : ∀ A : WithPhantom (ULift.{u_1, 0} (Fin 1)),
          lawRivalExpectedCost constOneTable q i ν A = 1 := by
        intro A
        dsimp [lawRivalExpectedCost]
        have hinner : ∀ p : (ULift.{u_1, 0} (Fin 1) → ℝ) × ℝ,
            (∫ v : ℝ,
              constOneTable.eval ((permanentOrderOfKeys p.1).keyClass i)
                (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 A i) q v
              ∂(ν (extendedPermanentOrder p.1 p.2))) = 1 := by
          intro p
          let π := permanentOrderOfKeys p.1
          let πExt := extendedPermanentOrder p.1 p.2
          haveI := (hν πExt).1.1
          calc
            ∫ v : ℝ,
              constOneTable.eval (π.keyClass i)
                (rivalIndicatorWithPhantom π p.1 p.2 A i) q v ∂(ν πExt)
              = ∫ _v : ℝ, (1 : ℝ) ∂(ν πExt) := by
                  refine MeasureTheory.integral_congr_ae ?_
                  filter_upwards [(hν πExt).1.2] with v hv
                  exact constOneTable_eval _ _ q hv
            _ = 1 := by simp
        simp_rw [hinner]
        simp
      have hNew : lawPosteriorExpectedCost constOneTable q i d (fun _ r => r) ν σ B = 1 := by
        dsimp [lawPosteriorExpectedCost]
        have hinner : ∀ p : (ULift.{u_1, 0} (Fin 1) → ℝ) × ℝ,
            (∫ v : ℝ,
              posteriorOp (alg1PredMass d (permanentOrderOfKeys p.1) i) (d i) (fun r => r) σ
                (fun u =>
                  constOneTable.eval ((permanentOrderOfKeys p.1).keyClass i)
                    (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i)
                    (exposureUpdate q (d i) σ) u) v
              ∂(ν (extendedPermanentOrder p.1 p.2))) = 1 := by
          intro p
          let π := permanentOrderOfKeys p.1
          let πExt := extendedPermanentOrder p.1 p.2
          haveI := (hν πExt).1.1
          have hae : ∀ᵐ v ∂(ν πExt),
              posteriorOp (alg1PredMass d π i) (d i) (fun r => r) σ
                (fun u =>
                  constOneTable.eval (π.keyClass i)
                    (rivalIndicatorWithPhantom π p.1 p.2 B i)
                    (exposureUpdate q (d i) σ) u) v = 1 := by
            filter_upwards [(hν πExt).1.2] with v hv
            dsimp [posteriorOp]
            rw [hx0 π, hd1, zero_mul, zero_add, sub_zero, one_mul]
            dsimp [branchCoverage0]
            rcases hσ_cases with rfl | rfl
            · have hb0 : 1 - ((1 - (0 + 1)) * (1 - v) + (1 - 0) * (1 - v)) / (1 - 0) = v := by
                ring
              rw [hb0]
              exact constOneTable_eval _ _ _ hv
            · have hb1 : 1 - ((1 - (0 + 1)) * (1 - v) + (1 - 1) * (1 - v)) / (1 - 0) = 1 := by
                ring
              rw [hb1]
              exact constOneTable_eval _ _ _ ⟨meshN, le_rfl, by norm_num [meshPoint, meshN]⟩
          calc
            ∫ v : ℝ,
              posteriorOp (alg1PredMass d π i) (d i) (fun r => r) σ
                (fun u =>
                  constOneTable.eval (π.keyClass i)
                    (rivalIndicatorWithPhantom π p.1 p.2 B i)
                    (exposureUpdate q (d i) σ) u) v ∂(ν πExt)
              = ∫ _v : ℝ, (1 : ℝ) ∂(ν πExt) := MeasureTheory.integral_congr_ae hae
            _ = 1 := by simp
        simp_rw [hinner]
        simp
      have hsup : (rivalsOf i).sup'
          ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
          (fun A => lawRivalExpectedCost constOneTable q i ν A) = 1 := by
        simp only [hOld, Finset.sup'_const]
      have hgain : 0 ≤ lawExpectedGain (fun _ r => r) ν := by
        dsimp [lawExpectedGain]
        refine MeasureTheory.integral_nonneg fun p => ?_
        refine MeasureTheory.integral_nonneg_of_ae ?_
        filter_upwards [(hν (extendedPermanentOrder p.1 p.2)).1.2] with v hv
        rcases hv with ⟨m, hm, rfl⟩
        change (0 : ℝ) ≤ 1 - meshPoint m
        dsimp [meshPoint, meshN] at hm ⊢
        have hm' : (m : ℝ) ≤ 20 := by exact_mod_cast hm
        linarith
      have hb0 : 0 ≤ b := by
        have hmem := hb.1
        rw [hd1] at hmem
        have : 0 ≤ sec7Delta * 1 := by norm_num [sec7Delta, sec7DeltaQ]
        linarith
      dsimp [lawTestValueWithGamma, testValueFromExpWithGamma]
      rw [constOneTable_evalBaseline q, constOneTable_evalBaseline (exposureUpdate q (d i) σ),
        hsup, hNew]
      simp only [zero_mul, sub_zero, mul_one]
      rcases hσ_cases with rfl | rfl
      · simp only [zero_mul, zero_add]
        linarith
      · have hγ : (targetGamma : ℝ) = 6 / 10 := by norm_num [targetGamma, targetGammaQ]
        rw [hγ]
        simp only [one_mul]
        linarith

end UL
