import UL.Def.def_6_1
import UL.Def.def_alg2
set_option autoImplicit false

/-! Telescoping infrastructure for `alg2WithPicker`, copied from the proof of Theorem 1.1
(`UL/Proof/thm_1_1.lean`, where these lemmas are private) and made public here. -/

namespace UL.Proof_clm_e_poly_time.Telescope

open MeasureTheory

/-! ### 1. Probability-measure instances and `uniformUnitMeasure` -/

lemma isProb_uniformUnit : IsProbabilityMeasure uniformUnitMeasure :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])

lemma isProb_keyMeasure (n : ℕ) :
    IsProbabilityMeasure (keyMeasure (Option (Fin n))) := by
  haveI := isProb_uniformUnit
  dsimp [keyMeasure]
  infer_instance

private abbrev KeySpace (n : ℕ) : Type := Option (Fin n) → ℝ

private abbrev CoinSpace (n : ℕ) : Type :=
  (Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)

noncomputable def coinMeasure (n : ℕ) : Measure (CoinSpace n) :=
  (keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n)))

lemma isProb_coinMeasure (n : ℕ) : IsProbabilityMeasure (coinMeasure n) := by
  haveI := isProb_keyMeasure n
  dsimp [coinMeasure]
  infer_instance

lemma isProb_alg2Planner : IsProbabilityMeasure alg2PlannerMeasure := by
  haveI := isProb_uniformUnit
  dsimp [alg2PlannerMeasure]
  infer_instance

lemma isProb_alg2Selection (n : ℕ) :
    IsProbabilityMeasure (alg2SelectionMeasure n) := by
  haveI := isProb_uniformUnit
  haveI := isProb_keyMeasure n
  haveI : IsProbabilityMeasure (keyMeasureWithPhantom (Option (Fin n))) := by
    dsimp [keyMeasureWithPhantom]; infer_instance
  dsimp [alg2SelectionMeasure]
  infer_instance

lemma uniformUnitMeasure_eq_restrict_Ico :
    uniformUnitMeasure = volume.restrict (Set.Ico (0 : ℝ) 1) := by
  rw [uniformUnitMeasure, ProbabilityTheory.cond, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ico_ae_eq_Icc.symm

/-! ### 2. Generic `MeasurePreserving` helpers for finite prefixes and `Fin.snoc` -/

lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Measurable g) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable]

lemma integrable_of_measurable_bounded {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f)
    {B : ℝ} (h0 : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B) :
    Integrable f μ := by
  refine Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (h0 x)]
  exact hB x

lemma measurePreserving_prefix {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (k : ℕ) :
    MeasurePreserving (fun (f : ℕ → α) (j : Fin k) => f j.val)
      (Measure.infinitePi (fun _ : ℕ => μ)) (Measure.pi (fun _ : Fin k => μ)) := by
  have hmeas : Measurable (fun (f : ℕ → α) (j : Fin k) => f j.val) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply j.val
  refine ⟨hmeas, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let I : Finset ℕ := Finset.range k
  let t : I → Set α := fun x => s ⟨x.1, Finset.mem_range.mp x.2⟩
  have ht : ∀ x : I, MeasurableSet (t x) := fun x => hs _
  have hpre :
      (fun (f : ℕ → α) (j : Fin k) => f j.val) ⁻¹' Set.univ.pi s =
        I.restrict ⁻¹' Set.univ.pi t := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi, Finset.restrict_def, t, I]
    constructor
    · intro hf x
      exact hf ⟨x.1, Finset.mem_range.mp x.2⟩
    · intro hf j
      exact hf ⟨j.val, Finset.mem_range.mpr j.isLt⟩
  rw [hpre]
  have hres : Measurable (I.restrict (π := fun _ : ℕ => α)) :=
    Finset.measurable_restrict I
  rw [← Measure.map_apply hres (MeasurableSet.univ_pi ht),
    Measure.infinitePi_map_restrict, Measure.pi_pi]
  let e : Fin k ≃ I :=
    { toFun := fun j => ⟨j.val, Finset.mem_range.mpr j.isLt⟩
      invFun := fun x => ⟨x.1, Finset.mem_range.mp x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.prod_equiv e (fun j => μ (s j)) (fun x => μ (t x)) (fun _ => rfl)).symm

def snocEquiv (α : Type*) [MeasurableSpace α] (k : ℕ) :
    ((Fin k → α) × α) ≃ᵐ (Fin (k + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun g := (Fin.init g, g (Fin.last k))
  left_inv p := by
    cases p with
    | mk g a =>
      dsimp only
      exact Prod.ext (by simp [Fin.init_snoc]) (by simp [Fin.snoc_last])
  right_inv g := Fin.snoc_init_self g
  measurable_toFun := by
    refine measurable_pi_lambda _ (Fin.lastCases ?_ ?_)
    · simpa [Fin.snoc_last] using (measurable_snd : Measurable (fun p : (Fin k → α) × α => p.2))
    · intro j
      simpa [Fin.snoc_castSucc] using
        (measurable_pi_apply j).comp (measurable_fst : Measurable (fun p : (Fin k → α) × α => p.1))
  measurable_invFun :=
    (measurable_pi_lambda _ fun j => measurable_pi_apply j.castSucc).prodMk
      (measurable_pi_apply (Fin.last k))

lemma measurePreserving_snocEquiv {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (k : ℕ) :
    MeasurePreserving (snocEquiv α k)
      ((Measure.pi (fun _ : Fin k => μ)).prod μ)
      (Measure.pi (fun _ : Fin (k + 1) => μ)) := by
  refine ⟨(snocEquiv α k).measurable, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (snocEquiv α k).measurable (MeasurableSet.univ_pi hs)]
  have hpre :
      (snocEquiv α k) ⁻¹' Set.univ.pi s =
        (Set.univ.pi (fun j : Fin k => s j.castSucc)) ×ˢ s (Fin.last k) := by
    ext ⟨g, a⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, snocEquiv,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · intro h
      refine ⟨fun j => ?_, ?_⟩
      · simpa [Fin.snoc_castSucc] using h j.castSucc
      · simpa [Fin.snoc_last] using h (Fin.last k)
    · rintro ⟨h1, h2⟩
      refine Fin.lastCases ?_ ?_
      · simpa [Fin.snoc_last] using h2
      · intro j; simpa [Fin.snoc_castSucc] using h1 j
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]

lemma measurePreserving_splitLast {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (k : ℕ) :
    MeasurePreserving (snocEquiv α k).symm
      (Measure.pi (fun _ : Fin (k + 1) => μ))
      ((Measure.pi (fun _ : Fin k => μ)).prod μ) :=
  (measurePreserving_snocEquiv μ k).symm (snocEquiv α k)

/-! ### 3. Initial potential of `paperCostTable` vanishes -/

lemma paperCostRows_zero (τ : Fin 4) (e : Fin 2) :
    (paperCostRows.getD (0 * 8 + τ.val * 2 + e.val) []).getD 0 0 = 0 := by
  fin_cases τ <;> fin_cases e <;> rfl

lemma paperCostTable_F_zero (τ : Fin 4) (e : Fin 2) :
    paperCostTable.F τ e 0 0 = 0 := by
  have hq : paperEntry τ e 0 0 = 0 := by
    unfold paperEntry
    change ((paperCostRows.getD (0 * 8 + τ.val * 2 + e.val) []).getD 0 0 : ℚ) /
      (paperCostDenom : ℚ) = 0
    rw [paperCostRows_zero τ e]
    simp
  change (paperEntry τ e 0 0 : ℝ) = 0
  rw [hq]
  simp

lemma paperCostTable_eval_zero_zero (τ : Fin 4) (e : Fin 2) :
    paperCostTable.eval τ e 0 0 = 0 := by
  have hk0 : (0 : ℝ) ≤ exposureKnot 0 := by
    simp [exposureKnot, exposureKnotsQ]
  simp only [CostTable.eval, exposureInterp, if_pos hk0, CostTable.evalAtKnot, meshInterp]
  refine Finset.sum_eq_zero fun k _ => ?_
  cases k with
  | zero =>
    have h0 : (0 : ℕ) < 21 := by omega
    simp only [dif_pos h0]
    change paperCostTable.F τ e 0 0 * _ = 0
    rw [paperCostTable_F_zero τ e, zero_mul]
  | succ m =>
    have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    have habs : |(meshN : ℝ) * 0 - ((m + 1 : ℕ) : ℝ)| = ((m + 1 : ℕ) : ℝ) := by
      rw [mul_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    rw [habs, max_eq_left (by linarith), mul_zero]

lemma alg2Potential_nil {n : ℕ} (i : Fin n) :
    alg2Potential ([] : List (Arrival n × SelectionAction n)) i = 0 := by
  unfold alg2Potential potential
  refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
  have hwpos : 0 < w := hw
  have hq : exposure ([] : List (Arrival n × SelectionAction n)) (some i) w = 0 := by
    simp [exposure, exposureOfProbs, relevantSelectionProbs, exposureCap]
    norm_num
  have hX : indepCoverage ([] : List (Arrival n × SelectionAction n)) (some i) w = 0 := by
    simp [indepCoverage, indepCoverageOfProbs, relevantSelectionProbs]
  have hrun : alg1Run n ([] : List (Arrival n × SelectionAction n)) = alg1Init n := rfl
  simp only [potentialLevel, hrun, hq, hX, stateLevelPotential, mul_zero, sub_zero]
  have hriv : ∀ B : OfflineWithPhantom n,
      rivalExpectedCost paperCostTable (alg1Init n) 0 (some i) w B = 0 := by
    intro B
    unfold rivalExpectedCost
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p => ?_)
    have hcov : (alg1Init n).condCoverage (some i) w p.1 = 0 := by
      simp only [SelectionState.condCoverage, condCoverage, condProb, alg1Init]
      have hemp : {ω' : Option (Fin n) → ℝ | w ≤ (0 : ℝ)} = ∅ := by
        ext ω'; simp [not_le.mpr hwpos]
      rw [hemp, measure_empty, ENNReal.toReal_zero]
    dsimp only [Pi.zero_apply]
    rw [hcov, paperCostTable_eval_zero_zero]
  simp only [hriv]
  exact Finset.sup'_const _ 0

/-! ### 4. `alg2Mixture` achieves minimax optimality from `S_lem_6_3` -/

lemma alg2Payoff_eq_rowGamePayoff {n : ℕ}
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (act : SelectionAction n) (p s : Fin n → ℝ) :
    alg2Payoff history a act p s = rowGamePayoff history a act p s := by
  have hγ : alg2Gamma = rowGameGamma := by norm_num [alg2Gamma, rowGameGamma]
  simp only [alg2Payoff, rowGamePayoff, rowGamePayoffWith, alg2ExpectedGain, rowGameGain,
    alg2Potential, alg2PostPotential, rowGameNewPotential, hγ]

/-! ### 5. Planner history basics and deterministic replay -/

lemma alg2PlannerHistory_length {n : ℕ}
    (pick : List (Arrival n × SelectionAction n) → Arrival n → Alg2ActionMixture n)
    (ω_p : Alg2PlannerSpace) (l : List (Arrival n)) :
    (alg2PlannerHistory pick ω_p l).length = l.length := by
  have hgen : ∀ (xs : List (Arrival n)) (acc : List (Arrival n × SelectionAction n)),
      (xs.foldl (alg2PlannerStep pick ω_p) acc).length = acc.length + xs.length := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons, List.length_nil, ih, alg2PlannerStep,
        List.length_append]
      omega
  simpa [alg2PlannerHistory] using hgen l []

lemma alg2PlannerHistory_append_singleton {n : ℕ}
    (pick : List (Arrival n × SelectionAction n) → Arrival n → Alg2ActionMixture n)
    (ω_p : Alg2PlannerSpace) (l : List (Arrival n)) (a : Arrival n) :
    alg2PlannerHistory pick ω_p (l ++ [a]) =
      alg2PlannerHistory pick ω_p l ++
        [(a, alg2SampleMixture (pick (alg2PlannerHistory pick ω_p l) a) (ω_p l.length))] := by
  have hlen := alg2PlannerHistory_length pick ω_p l
  simp only [alg2PlannerHistory, List.foldl_append, List.foldl_cons, List.foldl_nil,
    alg2PlannerStep] at hlen ⊢
  rw [hlen]

lemma alg2PlannerHistory_congr {n : ℕ}
    (pick : List (Arrival n × SelectionAction n) → Arrival n → Alg2ActionMixture n)
    {ω₁ ω₂ : Alg2PlannerSpace} (l : List (Arrival n))
    (h : ∀ j < l.length, ω₁ j = ω₂ j) :
    alg2PlannerHistory pick ω₁ l = alg2PlannerHistory pick ω₂ l := by
  refine List.reverseRecOn l (fun _ => rfl) (fun pref a ih h => ?_) h
  rw [alg2PlannerHistory_append_singleton, alg2PlannerHistory_append_singleton]
  have hpref : alg2PlannerHistory pick ω₁ pref = alg2PlannerHistory pick ω₂ pref :=
    ih fun j hj => h j (by simp; omega)
  have hlast : ω₁ pref.length = ω₂ pref.length := h pref.length (by simp)
  rw [hpref, hlast]

noncomputable def singletonMixture {n : ℕ} (act : SelectionAction n) :
    Alg2ActionMixture n where
  K := 1
  weights _ := 1
  actions _ := act
  weights_nonneg _ := by norm_num
  weights_sum := by simp

noncomputable def replayPicker {n : ℕ}
    (hist : List (Arrival n × SelectionAction n)) (act : SelectionAction n)
    (acc : List (Arrival n × SelectionAction n)) (_ : Arrival n) : Alg2ActionMixture n :=
  if h : acc.length < hist.length then singletonMixture (hist[acc.length]).2
  else singletonMixture act

lemma alg2PlannerHistory_replay {n : ℕ}
    (hist : List (Arrival n × SelectionAction n)) (act : SelectionAction n)
    (ω_p : Alg2PlannerSpace) :
    alg2PlannerHistory (replayPicker hist act) ω_p (hist.map Prod.fst) = hist := by
  have htake : ∀ t : ℕ, t ≤ hist.length →
      alg2PlannerHistory (replayPicker hist act) ω_p ((hist.map Prod.fst).take t) =
        hist.take t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have hlt : t < hist.length := by omega
      have hlt' : t < (hist.map Prod.fst).length := by simpa using hlt
      rw [List.take_add_one, List.getElem?_eq_getElem hlt', Option.toList_some,
        alg2PlannerHistory_append_singleton, ih (Nat.le_of_lt hlt)]
      have hlen : (hist.take t).length = t := List.length_take_of_le (Nat.le_of_lt hlt)
      have hpick : replayPicker hist act (hist.take t) (hist.map Prod.fst)[t] =
          singletonMixture hist[t].2 := by
        simp only [replayPicker, hlen, dif_pos hlt]
      rw [hpick]
      simp only [alg2SampleMixture, singletonMixture, List.getElem_map, Prod.mk.eta]
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
  have h := htake hist.length le_rfl
  rw [List.take_of_length_le (by simp), List.take_length] at h
  exact h

/-! ### 6. Selection-layer projection, measure preservation, and measurability -/

noncomputable def selFold {n : ℕ}
    (hist : List (Arrival n × SelectionAction n)) :
    ℕ × (Σ st : SelectionState n, Alg2SelectionSpace n → st.Ω) :=
  hist.foldl (alg2SelProjStep n) (0, ⟨alg1Init n, fun ω_sel => ω_sel.1.1⟩)

lemma selFold_append_singleton {n : ℕ}
    (hist : List (Arrival n × SelectionAction n)) (p : Arrival n × SelectionAction n) :
    selFold (hist ++ [p]) = alg2SelProjStep n (selFold hist) p := by
  simp [selFold, List.foldl_append]

lemma selFold_fst {n : ℕ} (hist : List (Arrival n × SelectionAction n)) :
    (selFold hist).1 = hist.length := by
  refine List.reverseRecOn hist rfl fun pref p ih => ?_
  rw [selFold_append_singleton, List.length_append, List.length_singleton]
  exact congrArg (· + 1) ih

lemma alg2SelProj_fst {n : ℕ} (hist : List (Arrival n × SelectionAction n)) :
    (alg2SelProj hist).1 = alg1Run n hist := by
  refine List.reverseRecOn hist rfl fun pref p ih => ?_
  change (selFold (pref ++ [p])).2.1 = alg1Run n (pref ++ [p])
  rw [selFold_append_singleton]
  simp only [alg2SelProjStep, alg1Run, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact congrArg (fun st => alg1Step st p.1 p.2) ih

def selPrefix (n k : ℕ) (ω_sel : Alg2SelectionSpace n) :
    KeySpace n × (Fin k → CoinSpace n) :=
  (ω_sel.1.1, fun j => ω_sel.2 j.val)

def selEmbed (n k : ℕ) (x : KeySpace n × (Fin k → CoinSpace n)) :
    Alg2SelectionSpace n :=
  ((x.1, 0), fun t => if ht : t < k then x.2 ⟨t, ht⟩ else (0, 0))

lemma selPrefix_selEmbed (n k : ℕ) (x : KeySpace n × (Fin k → CoinSpace n)) :
    selPrefix n k (selEmbed n k x) = x := by
  cases x with
  | mk θ g =>
    refine Prod.ext rfl (funext fun j => ?_)
    simp [selPrefix, selEmbed]

lemma measurable_selEmbed (n k : ℕ) : Measurable (selEmbed n k) := by
  refine (measurable_fst.prodMk measurable_const).prodMk ?_
  refine measurable_pi_lambda _ fun t => ?_
  by_cases ht : t < k
  · simp only [dif_pos ht]
    exact (measurable_pi_apply (⟨t, ht⟩ : Fin k)).comp measurable_snd
  · simp only [dif_neg ht]
    exact measurable_const

lemma measurePreserving_selPrefix (n k : ℕ) :
    MeasurePreserving (selPrefix n k) (alg2SelectionMeasure n)
      ((keyMeasure (Option (Fin n))).prod (Measure.pi (fun _ : Fin k => coinMeasure n))) := by
  haveI := isProb_uniformUnit
  haveI := isProb_keyMeasure n
  haveI := isProb_coinMeasure n
  haveI : IsProbabilityMeasure (keyMeasureWithPhantom (Option (Fin n))) := by
    dsimp [keyMeasureWithPhantom]; infer_instance
  have h1 : MeasurePreserving (Prod.fst : (KeySpace n × ℝ) → KeySpace n)
      (keyMeasureWithPhantom (Option (Fin n))) (keyMeasure (Option (Fin n))) := by
    dsimp [keyMeasureWithPhantom]
    exact measurePreserving_fst
  have h2 : MeasurePreserving (fun (f : ℕ → CoinSpace n) (j : Fin k) => f j.val)
      (Measure.infinitePi (fun _ : ℕ => coinMeasure n))
      (Measure.pi (fun _ : Fin k => coinMeasure n)) :=
    measurePreserving_prefix (coinMeasure n) k
  exact h1.prod h2

def SelProjGood {n : ℕ}
    (cur : ℕ × (Σ st : SelectionState n, Alg2SelectionSpace n → st.Ω)) : Prop :=
  letI := cur.2.1.instMeasurableSpace
  ∃ e : (KeySpace n × (Fin cur.1 → CoinSpace n)) ≃ᵐ cur.2.1.Ω,
    MeasurePreserving e
      ((keyMeasure (Option (Fin n))).prod (Measure.pi (fun _ : Fin cur.1 => coinMeasure n)))
      cur.2.1.μ ∧
    ∀ ω_sel : Alg2SelectionSpace n, e (selPrefix n cur.1 ω_sel) = cur.2.2 ω_sel

lemma selProjGood_step {n : ℕ}
    {cur : ℕ × (Σ st : SelectionState n, Alg2SelectionSpace n → st.Ω)}
    (hcur : SelProjGood cur) (p : Arrival n × SelectionAction n) :
    SelProjGood (alg2SelProjStep n cur p) := by
  haveI := isProb_keyMeasure n
  haveI := isProb_coinMeasure n
  letI := cur.2.1.instMeasurableSpace
  letI := cur.2.1.isProbabilityMeasure
  rcases hcur with ⟨e, he_mp, he_eq⟩
  let e1 : (KeySpace n × (Fin (cur.1 + 1) → CoinSpace n)) ≃ᵐ
      (KeySpace n × ((Fin cur.1 → CoinSpace n) × CoinSpace n)) :=
    (MeasurableEquiv.refl _).prodCongr (snocEquiv (CoinSpace n) cur.1).symm
  let e2 : (KeySpace n × ((Fin cur.1 → CoinSpace n) × CoinSpace n)) ≃ᵐ
      ((KeySpace n × (Fin cur.1 → CoinSpace n)) × CoinSpace n) :=
    MeasurableEquiv.prodAssoc.symm
  let e3 : ((KeySpace n × (Fin cur.1 → CoinSpace n)) × CoinSpace n) ≃ᵐ
      (cur.2.1.Ω × CoinSpace n) :=
    e.prodCongr (MeasurableEquiv.refl _)
  have mp1 : MeasurePreserving e1
      ((keyMeasure (Option (Fin n))).prod (Measure.pi (fun _ : Fin (cur.1 + 1) => coinMeasure n)))
      ((keyMeasure (Option (Fin n))).prod
        ((Measure.pi (fun _ : Fin cur.1 => coinMeasure n)).prod (coinMeasure n))) :=
    (MeasurePreserving.id _).prod (measurePreserving_splitLast (coinMeasure n) cur.1)
  have mp2 : MeasurePreserving e2
      ((keyMeasure (Option (Fin n))).prod
        ((Measure.pi (fun _ : Fin cur.1 => coinMeasure n)).prod (coinMeasure n)))
      (((keyMeasure (Option (Fin n))).prod
        (Measure.pi (fun _ : Fin cur.1 => coinMeasure n))).prod (coinMeasure n)) :=
    (measurePreserving_prodAssoc _ _ _).symm MeasurableEquiv.prodAssoc
  have mp3 : MeasurePreserving e3
      (((keyMeasure (Option (Fin n))).prod
        (Measure.pi (fun _ : Fin cur.1 => coinMeasure n))).prod (coinMeasure n))
      (cur.2.1.μ.prod (coinMeasure n)) :=
    he_mp.prod (MeasurePreserving.id _)
  dsimp only [SelProjGood, alg2SelProjStep, alg1Step]
  refine ⟨(e1.trans e2).trans e3, mp3.comp (mp2.comp mp1), fun ω_sel => ?_⟩
  change (e (ω_sel.1.1, Fin.init (fun j : Fin (cur.1 + 1) => ω_sel.2 j.val)),
    ω_sel.2 (Fin.last cur.1).val) = (cur.2.2 ω_sel, ω_sel.2 cur.1)
  have hinit : (ω_sel.1.1, Fin.init (fun j : Fin (cur.1 + 1) => ω_sel.2 j.val)) =
      selPrefix n cur.1 ω_sel := rfl
  rw [hinit, he_eq ω_sel, Fin.val_last]

lemma selFold_good {n : ℕ} (hist : List (Arrival n × SelectionAction n)) :
    SelProjGood (selFold hist) := by
  refine List.reverseRecOn hist ?_ fun pref p ih => ?_
  · haveI := isProb_keyMeasure n
    haveI := isProb_coinMeasure n
    let e : (KeySpace n × (Fin 0 → CoinSpace n)) ≃ᵐ KeySpace n :=
      { toFun := Prod.fst
        invFun := fun θ => (θ, Fin.elim0)
        left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun j => j.elim0)
        right_inv := fun _ => rfl
        measurable_toFun := measurable_fst
        measurable_invFun := measurable_id.prodMk measurable_const }
    dsimp only [SelProjGood, selFold, List.foldl_nil, alg1Init]
    refine ⟨e, measurePreserving_fst, fun _ => rfl⟩
  · rw [selFold_append_singleton]
    exact selProjGood_step ih p

lemma measurePreserving_alg2SelProj {n : ℕ}
    (hist : List (Arrival n × SelectionAction n)) :
    letI := (alg2SelProj hist).1.instMeasurableSpace
    MeasurePreserving (alg2SelProj hist).2 (alg2SelectionMeasure n) (alg2SelProj hist).1.μ := by
  letI := (alg2SelProj hist).1.instMeasurableSpace
  letI := (selFold hist).2.1.instMeasurableSpace
  rcases selFold_good hist with ⟨e, he_mp, he_eq⟩
  have hcomp : (alg2SelProj hist).2 = e ∘ selPrefix n (selFold hist).1 :=
    funext fun ω_sel => (he_eq ω_sel).symm
  rw [hcomp]
  exact he_mp.comp (measurePreserving_selPrefix n (selFold hist).1)

lemma option_join_eq_some_iff {α : Type*} (J : Option (Option α)) (i : α) :
    Option.join J = some i ↔ J = some (some i) := by
  cases J with
  | none => simp
  | some o => cases o <;> simp

lemma measurableSet_alg1Winner_some {n : ℕ}
    (hist : List (Arrival n × SelectionAction n))
    (a : Arrival n) (act : SelectionAction n) (i : Fin n) :
    letI := (alg2SelProj hist).1.instMeasurableSpace
    MeasurableSet {q : (alg2SelProj hist).1.Ω × CoinSpace n |
      alg1Winner (alg2SelProj hist).1 act q.1 q.2.1 q.2.2 = some (some i)} := by
  letI := (alg2SelProj hist).1.instMeasurableSpace
  letI := (alg2SelProjStep n (selFold hist) (a, act)).2.1.instMeasurableSpace
  have hgood := selProjGood_step (selFold_good hist) (a, act)
  rcases hgood with ⟨e', _, he'_eq⟩
  let s : (alg2SelProj hist).1.Ω × CoinSpace n → Alg2SelectionSpace n :=
    fun q => selEmbed n ((selFold hist).1 + 1) (e'.symm q)
  have hs_meas : Measurable s :=
    (measurable_selEmbed n ((selFold hist).1 + 1)).comp e'.symm.measurable
  have hs_eq : ∀ q : (alg2SelProj hist).1.Ω × CoinSpace n,
      ((alg2SelProj hist).2 (s q), (s q).2 hist.length) = q := by
    intro q
    have h1 : e' (selPrefix n ((selFold hist).1 + 1)
          (selEmbed n ((selFold hist).1 + 1) (e'.symm q))) =
        ((alg2SelProj hist).2 (s q), (s q).2 (selFold hist).1) := he'_eq (s q)
    rw [selPrefix_selEmbed, selFold_fst] at h1
    exact h1.symm.trans (e'.apply_symm_apply q)
  let pick := replayPicker hist act
  let emb : (alg2SelProj hist).1.Ω × CoinSpace n → Alg2Space n :=
    fun q => (fun _ => 0, s q)
  have hemb_meas : Measurable emb := measurable_const.prodMk hs_meas
  have hass : MeasurableSet {ω : Alg2Space n |
      alg2AssignWithPicker pick ω (hist.map Prod.fst) a = some i} :=
    (alg2WithPicker pick).measurable_assign (hist.map Prod.fst) a (some i)
  have hset :
      {q : (alg2SelProj hist).1.Ω × CoinSpace n |
        alg1Winner (alg2SelProj hist).1 act q.1 q.2.1 q.2.2 = some (some i)} =
      emb ⁻¹' {ω : Alg2Space n |
        alg2AssignWithPicker pick ω (hist.map Prod.fst) a = some i} := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_preimage, emb, alg2AssignWithPicker, List.length_map]
    have hrep : alg2PlannerHistory pick (fun _ => 0) (hist.map Prod.fst) = hist :=
      alg2PlannerHistory_replay hist act (fun _ => 0)
    have hpick : pick hist a = singletonMixture act := by
      simp [pick, replayPicker]
    rw [hrep, hpick]
    simp only [alg2SampleMixture, singletonMixture]
    have hq1 : (alg2SelProj hist).2 (s q) = q.1 := congrArg Prod.fst (hs_eq q)
    have hq2 : (s q).2 hist.length = q.2 := congrArg Prod.snd (hs_eq q)
    rw [hq1, hq2, option_join_eq_some_iff]
  rw [hset]
  exact hass.preimage hemb_meas

def StateValGood {n : ℕ} (st : SelectionState n) (B : Fin n → ℝ) : Prop :=
  letI := st.instMeasurableSpace
  ∀ i : Fin n,
    Measurable (fun q : st.Ω => st.value q (some i)) ∧
    ∀ q : st.Ω, 0 ≤ st.value q (some i) ∧ st.value q (some i) ≤ B i

lemma alg2SelProj_valGood {n : ℕ} (hist : List (Arrival n × SelectionAction n)) :
    StateValGood (alg2SelProj hist).1 (fun i => (hist.map (fun p => p.1.weight i)).sum) := by
  refine List.reverseRecOn hist ?_ fun pref p ih => ?_
  · intro i
    refine ⟨measurable_const, fun _ => ⟨le_rfl, by simp [alg2SelProj, alg1Init]⟩⟩
  · have hfst : (alg2SelProj (pref ++ [p])).1 = alg1Step (alg2SelProj pref).1 p.1 p.2 := by
      change (selFold (pref ++ [p])).2.1 = _
      rw [selFold_append_singleton]
      rfl
    rw [hfst]
    letI := (alg2SelProj pref).1.instMeasurableSpace
    intro i
    rcases ih i with ⟨hm, hbd⟩
    have hw := measurableSet_alg1Winner_some pref p.1 p.2 i
    have hwnn : 0 ≤ p.1.weight i := p.1.weight_nonneg i
    refine ⟨?_, fun q => ?_⟩
    · exact Measurable.ite hw ((hm.comp measurable_fst).max measurable_const)
        (hm.comp measurable_fst)
    · rcases hbd q.1 with ⟨h0, hle⟩
      have hsum : ((pref ++ [p]).map (fun r => r.1.weight i)).sum =
          (pref.map (fun r => r.1.weight i)).sum + p.1.weight i := by
        simp [List.map_append]
      dsimp only
      rw [hsum]
      dsimp only [alg1Step, vertexWeight]
      split_ifs
      · exact ⟨le_trans h0 (le_max_left _ _), max_le (by linarith) (by linarith)⟩
      · exact ⟨h0, by linarith⟩

lemma stateValGood_sum_measurable {n : ℕ} {st : SelectionState n} {B : Fin n → ℝ}
    (h : StateValGood st B) :
    letI := st.instMeasurableSpace
    Measurable (fun q : st.Ω => ∑ i : Fin n, st.value q (some i)) := by
  letI := st.instMeasurableSpace
  exact Finset.measurable_sum Finset.univ fun i _ => (h i).1

lemma stateValGood_sum_integrable {n : ℕ} {st : SelectionState n} {B : Fin n → ℝ}
    (h : StateValGood st B) :
    letI := st.instMeasurableSpace
    Integrable (fun q : st.Ω => ∑ i : Fin n, st.value q (some i)) st.μ := by
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  refine integrable_of_measurable_bounded (stateValGood_sum_measurable h)
    (B := ∑ i : Fin n, B i)
    (fun q => Finset.sum_nonneg fun i _ => ((h i).2 q).1)
    (fun q => Finset.sum_le_sum fun i _ => ((h i).2 q).2)

noncomputable def stateExpectedVal {n : ℕ} (st : SelectionState n) : ℝ :=
  letI := st.instMeasurableSpace
  ∫ q : st.Ω, (∑ i : Fin n, st.value q (some i)) ∂st.μ

noncomputable def stateExpectedGain {n : ℕ} (st : SelectionState n)
    (a : Arrival n) (act : SelectionAction n) : ℝ :=
  let st' := alg1Step st a act
  letI := st'.instMeasurableSpace
  ∫ p : st'.Ω, (∑ i : Fin n, st'.value p (some i) - ∑ i : Fin n, st.value p.1 (some i)) ∂st'.μ

noncomputable def histVal {n : ℕ}
    (hist : List (Arrival n × SelectionAction n)) : ℝ :=
  stateExpectedVal (alg2SelProj hist).1

lemma histVal_nil (n : ℕ) :
    histVal ([] : List (Arrival n × SelectionAction n)) = 0 := by
  simp [histVal, stateExpectedVal, alg2SelProj, alg1Init]

lemma alg2ExpectedGain_eq_sub {n : ℕ}
    (hist : List (Arrival n × SelectionAction n))
    (a : Arrival n) (act : SelectionAction n) :
    alg2ExpectedGain hist a act = histVal (hist ++ [(a, act)]) - histVal hist := by
  haveI := isProb_coinMeasure n
  change stateExpectedGain (alg1Run n hist) a act = _
  rw [← alg2SelProj_fst hist]
  have hfst : (alg2SelProj (hist ++ [(a, act)])).1 = alg1Step (alg2SelProj hist).1 a act := by
    change (selFold (hist ++ [(a, act)])).2.1 = _
    rw [selFold_append_singleton]
    rfl
  have hg := alg2SelProj_valGood hist
  have hg' : StateValGood (alg1Step (alg2SelProj hist).1 a act)
      (fun i => ((hist ++ [(a, act)]).map (fun p => p.1.weight i)).sum) := by
    rw [← hfst]
    exact alg2SelProj_valGood (hist ++ [(a, act)])
  let st := (alg2SelProj hist).1
  let st' := alg1Step st a act
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  letI := st'.instMeasurableSpace
  letI := st'.isProbabilityMeasure
  have hint1 : Integrable (fun p : st'.Ω => ∑ i : Fin n, st'.value p (some i)) st'.μ :=
    stateValGood_sum_integrable hg'
  have hmp_fst : MeasurePreserving (Prod.fst : st.Ω × CoinSpace n → st.Ω)
      (st.μ.prod (coinMeasure n)) st.μ := measurePreserving_fst
  have hint2 : Integrable (fun p : st'.Ω => ∑ i : Fin n, st.value p.1 (some i)) st'.μ := by
    refine integrable_of_measurable_bounded
      ((stateValGood_sum_measurable hg).comp measurable_fst)
      (B := ∑ i : Fin n, (hist.map (fun r => r.1.weight i)).sum)
      (fun p => Finset.sum_nonneg fun i _ => ((hg i).2 p.1).1)
      (fun p => Finset.sum_le_sum fun i _ => ((hg i).2 p.1).2)
  dsimp only [stateExpectedGain, histVal]
  rw [hfst]
  change (∫ p : st'.Ω, (∑ i : Fin n, st'.value p (some i) - ∑ i : Fin n, st.value p.1 (some i)) ∂st'.μ) =
    (∫ p : st'.Ω, ∑ i : Fin n, st'.value p (some i) ∂st'.μ) -
      (∫ q : st.Ω, ∑ i : Fin n, st.value q (some i) ∂st.μ)
  rw [integral_sub hint1 hint2]
  congr 1
  exact integral_comp_mp hmp_fst (stateValGood_sum_measurable hg)

/-! ### 7. Relating `expectedAlgValue (alg2 n)` to `histVal` -/

lemma currentValues_alg2WithPicker {n : ℕ}
    (pick : List (Arrival n × SelectionAction n) → Arrival n → Alg2ActionMixture n)
    (ω : Alg2Space n) (input : List (Arrival n)) :
    ∀ t : ℕ, t ≤ input.length → ∀ i : Fin n,
      currentValues (alg2WithPicker pick) ω input t i =
        (alg2SelProj (alg2PlannerHistory pick ω.1 (input.take t))).1.value
          ((alg2SelProj (alg2PlannerHistory pick ω.1 (input.take t))).2 ω.2) (some i) := by
  intro t
  induction t with
  | zero =>
    intro _ i
    simp [currentValues, alg2PlannerHistory, alg2SelProj, alg1Init]
  | succ t ih =>
    intro ht i
    have hlt : t < input.length := by omega
    have htake : input.take (t + 1) = input.take t ++ [input[t]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
    have hlen_take : (input.take t).length = t := List.length_take_of_le (Nat.le_of_lt hlt)
    let h := alg2PlannerHistory pick ω.1 (input.take t)
    have hh_len : (selFold h).1 = t := by
      rw [selFold_fst, alg2PlannerHistory_length, hlen_take]
    let act := alg2SampleMixture (pick h input[t]) (ω.1 t)
    have hhist : alg2PlannerHistory pick ω.1 (input.take (t + 1)) = h ++ [(input[t], act)] := by
      rw [htake, alg2PlannerHistory_append_singleton, hlen_take]
    have hsel : ∀ (s : Σ st : SelectionState n, Alg2SelectionSpace n → st.Ω),
        s = alg2SelProj (h ++ [(input[t], act)]) →
        s.1.value (s.2 ω.2) (some i) =
          (alg1Step (alg2SelProj h).1 input[t] act).value
            ((alg2SelProj h).2 ω.2, ω.2.2 t) (some i) := by
      rintro s rfl
      change (selFold (h ++ [(input[t], act)])).2.1.value
        ((selFold (h ++ [(input[t], act)])).2.2 ω.2) (some i) = _
      rw [selFold_append_singleton]
      dsimp only [alg2SelProjStep]
      rw [hh_len]
      rfl
    rw [hhist, hsel _ rfl]
    simp only [currentValues, dif_pos hlt, updateValues]
    rw [ih (Nat.le_of_lt hlt) i]
    simp only [alg2WithPicker, alg2AssignWithPicker, hlen_take, alg1Step, vertexWeight,
      option_join_eq_some_iff]
    rfl

lemma integrable_algValue {n : ℕ} (alg : RandomizedOnlineAlgorithm n)
    (input : List (Arrival n)) :
    letI := alg.instMeasurableSpace
    Integrable (fun ω => algValue alg ω input) alg.μ := by
  letI := alg.instMeasurableSpace
  letI := alg.isProbabilityMeasure
  let B : Fin n → ℝ := fun i => (input.map (fun a => a.weight i)).sum
  have hcur : ∀ t : ℕ, ∀ i : Fin n,
      Measurable (fun ω => currentValues alg ω input t i) ∧
      ∀ ω, 0 ≤ currentValues alg ω input t i ∧ currentValues alg ω input t i ≤ B i := by
    intro t
    induction t with
    | zero =>
      intro i
      refine ⟨measurable_const, fun _ => ⟨le_rfl, ?_⟩⟩
      exact List.sum_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
        exact a.weight_nonneg i
    | succ t ih =>
      intro i
      rcases ih i with ⟨hm, hbd⟩
      by_cases ht : t < input.length
      · have hw_le : input[t].weight i ≤ B i := by
          refine List.single_le_sum (fun x hx => ?_) _ ?_
          · rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; exact a.weight_nonneg i
          · exact List.mem_map_of_mem (List.getElem_mem ht)
        refine ⟨?_, fun ω => ?_⟩
        · simp only [currentValues, dif_pos ht, updateValues]
          exact Measurable.ite (alg.measurable_assign (input.take t) input[t] (some i))
            (hm.max measurable_const) hm
        · simp only [currentValues, dif_pos ht, updateValues]
          rcases hbd ω with ⟨h0, hle⟩
          split_ifs
          · exact ⟨le_trans h0 (le_max_left _ _), max_le hle hw_le⟩
          · exact ⟨h0, hle⟩
      · simpa only [currentValues, dif_neg ht] using ⟨hm, hbd⟩
  refine integrable_of_measurable_bounded
    (Finset.measurable_sum Finset.univ fun i _ => (hcur input.length i).1)
    (B := ∑ i : Fin n, B i)
    (fun ω => Finset.sum_nonneg fun i _ => ((hcur input.length i).2 ω).1)
    (fun ω => Finset.sum_le_sum fun i _ => ((hcur input.length i).2 ω).2)

lemma expectedAlgValue_alg2WithPicker {n : ℕ}
    (pick : List (Arrival n × SelectionAction n) → Arrival n → Alg2ActionMixture n)
    (input : List (Arrival n)) :
    expectedAlgValue (alg2WithPicker pick) input =
      ∫ ω_p, histVal (alg2PlannerHistory pick ω_p input) ∂alg2PlannerMeasure := by
  haveI := isProb_alg2Planner
  haveI := isProb_alg2Selection n
  have hint : Integrable (fun ω : Alg2Space n => algValue (alg2WithPicker pick) ω input)
      (alg2PlannerMeasure.prod (alg2SelectionMeasure n)) :=
    integrable_algValue (alg2WithPicker pick) input
  change ∫ ω : Alg2Space n, algValue (alg2WithPicker pick) ω input
    ∂(alg2PlannerMeasure.prod (alg2SelectionMeasure n)) = _
  rw [integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω_p => ?_)
  dsimp only
  let h := alg2PlannerHistory pick ω_p input
  letI := (alg2SelProj h).1.instMeasurableSpace
  have hfun : (fun ω_s : Alg2SelectionSpace n => algValue (alg2WithPicker pick) (ω_p, ω_s) input) =
      fun ω_s => ∑ i : Fin n, (alg2SelProj h).1.value ((alg2SelProj h).2 ω_s) (some i) := by
    ext ω_s
    simp only [algValue]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc := currentValues_alg2WithPicker pick (ω_p, ω_s) input input.length le_rfl i
    rw [List.take_length] at hc
    exact hc
  rw [hfun]
  exact integral_comp_mp (measurePreserving_alg2SelProj h)
    (stateValGood_sum_measurable (alg2SelProj_valGood h))

/-! ### 8. Sampling from `Alg2ActionMixture` and one-step planner tower law -/

lemma alg2CumWeight_zero {n : ℕ} (m : Alg2ActionMixture n) :
    alg2CumWeight m 0 = 0 := by
  simp [alg2CumWeight]

lemma alg2CumWeight_K {n : ℕ} (m : Alg2ActionMixture n) :
    alg2CumWeight m m.K = 1 := by
  simp only [alg2CumWeight, Fin.is_lt, ↓reduceIte]
  exact m.weights_sum

lemma alg2CumWeight_mono {n : ℕ} (m : Alg2ActionMixture n) {a b : ℕ} (hab : a ≤ b) :
    alg2CumWeight m a ≤ alg2CumWeight m b := by
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact False.elim (h2 (lt_of_lt_of_le h1 hab))
  · exact m.weights_nonneg j
  · exact le_rfl

lemma alg2CumWeight_succ {n : ℕ} (m : Alg2ActionMixture n) (k : Fin m.K) :
    alg2CumWeight m (k.val + 1) = alg2CumWeight m k.val + m.weights k := by
  unfold alg2CumWeight
  have h : ∀ j : Fin m.K,
      (if j.val < k.val + 1 then m.weights j else 0) =
        (if j.val < k.val then m.weights j else 0) + (if j = k then m.weights j else 0) := by
    intro j
    by_cases hlt : j.val < k.val
    · have hne : j ≠ k := fun he => by subst he; exact lt_irrefl _ hlt
      simp [hlt, Nat.lt_succ_of_lt hlt, hne]
    · by_cases heq : j = k
      · subst heq; simp
      · have hgt : ¬ j.val < k.val + 1 := by
          have := Fin.val_ne_of_ne heq; omega
        simp [hlt, heq, hgt]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma alg2CumWeight_unique {n : ℕ} (m : Alg2ActionMixture n) {u : ℝ}
    {k₁ k₂ : Fin m.K}
    (h1l : alg2CumWeight m k₁.val ≤ u) (h1u : u < alg2CumWeight m (k₁.val + 1))
    (h2l : alg2CumWeight m k₂.val ≤ u) (h2u : u < alg2CumWeight m (k₂.val + 1)) :
    k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · linarith [alg2CumWeight_mono m (show k₁.val + 1 ≤ k₂.val from hlt)]
  · linarith [alg2CumWeight_mono m (show k₂.val + 1 ≤ k₁.val from hlt)]

lemma alg2CumWeight_exists {n : ℕ} (m : Alg2ActionMixture n) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    ∃ k : Fin m.K, alg2CumWeight m k.val ≤ u ∧ u < alg2CumWeight m (k.val + 1) := by
  have hgen : ∀ r : ℕ, r ≤ m.K → u < alg2CumWeight m r →
      ∃ k : Fin m.K, alg2CumWeight m k.val ≤ u ∧ u < alg2CumWeight m (k.val + 1) := by
    intro r
    induction r with
    | zero =>
      intro _ hr
      rw [alg2CumWeight_zero] at hr
      linarith
    | succ r ih =>
      intro hr hlt
      by_cases h : u < alg2CumWeight m r
      · exact ih (Nat.le_of_succ_le hr) h
      · exact ⟨⟨r, hr⟩, not_lt.mp h, hlt⟩
  exact hgen m.K le_rfl (by rwa [alg2CumWeight_K])

lemma alg2SampleIndex_inter_Ico {n : ℕ} (m : Alg2ActionMixture n) (k : Fin m.K) :
    {u : ℝ | alg2SampleIndex m u = k} ∩ Set.Ico 0 1 =
      Set.Ico (alg2CumWeight m k.val) (alg2CumWeight m (k.val + 1)) := by
  ext u
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ico]
  constructor
  · rintro ⟨hidx, hu0, hu1⟩
    have hex := alg2CumWeight_exists m hu0 hu1
    dsimp only [alg2SampleIndex] at hidx
    rw [dif_pos hex] at hidx
    have hspec := Classical.choose_spec hex
    rwa [hidx] at hspec
  · rintro ⟨hl, hu⟩
    have hu0 : 0 ≤ u := le_trans (by rw [← alg2CumWeight_zero m]; exact alg2CumWeight_mono m (Nat.zero_le _)) hl
    have hu1 : u < 1 := lt_of_lt_of_le hu (by rw [← alg2CumWeight_K m]; exact alg2CumWeight_mono m k.isLt)
    have hex : ∃ j : Fin m.K, alg2CumWeight m j.val ≤ u ∧ u < alg2CumWeight m (j.val + 1) :=
      ⟨k, hl, hu⟩
    refine ⟨?_, hu0, hu1⟩
    dsimp only [alg2SampleIndex]
    rw [dif_pos hex]
    exact alg2CumWeight_unique m (Classical.choose_spec hex).1 (Classical.choose_spec hex).2 hl hu

lemma measurableSet_alg2SampleIndex {n : ℕ} (m : Alg2ActionMixture n) (k : Fin m.K) :
    MeasurableSet {u : ℝ | alg2SampleIndex m u = k} := by
  have hpos : 0 < m.K := Nat.pos_of_ne_zero fun h0 => by
    haveI : IsEmpty (Fin m.K) := ⟨fun j => by have := j.isLt; omega⟩
    have hs := m.weights_sum
    rw [Fintype.sum_empty] at hs
    norm_num at hs
  let k0 : Fin m.K := ⟨0, hpos⟩
  by_cases hk : k = k0
  · subst hk
    have heq : {u : ℝ | alg2SampleIndex m u = k0} =
        Set.Ico (alg2CumWeight m 0) (alg2CumWeight m 1) ∪ (Set.Ico (0 : ℝ) 1)ᶜ := by
      ext u
      by_cases hu : u ∈ Set.Ico (0 : ℝ) 1
      · have h1 := Set.ext_iff.mp (alg2SampleIndex_inter_Ico m k0) u
        simp only [Set.mem_inter_iff, hu, and_true, Set.mem_union, Set.mem_compl_iff,
          not_true_eq_false, or_false] at h1 ⊢
        exact h1
      · simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff, hu, not_false_eq_true,
          or_true, iff_true]
        have hno : ¬ ∃ j : Fin m.K, alg2CumWeight m j.val ≤ u ∧ u < alg2CumWeight m (j.val + 1) := by
          rintro ⟨j, hjl, hju⟩
          apply hu
          exact ⟨le_trans (by rw [← alg2CumWeight_zero m]; exact alg2CumWeight_mono m (Nat.zero_le _)) hjl,
            lt_of_lt_of_le hju (by rw [← alg2CumWeight_K m]; exact alg2CumWeight_mono m j.isLt)⟩
        dsimp only [alg2SampleIndex]
        rw [dif_neg hno]
    rw [heq]
    exact measurableSet_Ico.union measurableSet_Ico.compl
  · have heq : {u : ℝ | alg2SampleIndex m u = k} =
        Set.Ico (alg2CumWeight m k.val) (alg2CumWeight m (k.val + 1)) := by
      rw [← alg2SampleIndex_inter_Ico m k]
      ext u
      simp only [Set.mem_inter_iff, iff_self_and, Set.mem_setOf_eq]
      intro hidx
      by_contra hu
      have hno : ¬ ∃ j : Fin m.K, alg2CumWeight m j.val ≤ u ∧ u < alg2CumWeight m (j.val + 1) := by
        rintro ⟨j, hjl, hju⟩
        apply hu
        exact ⟨le_trans (by rw [← alg2CumWeight_zero m]; exact alg2CumWeight_mono m (Nat.zero_le _)) hjl,
          lt_of_lt_of_le hju (by rw [← alg2CumWeight_K m]; exact alg2CumWeight_mono m j.isLt)⟩
      dsimp only [alg2SampleIndex] at hidx
      rw [dif_neg hno] at hidx
      exact hk hidx.symm
    rw [heq]
    exact measurableSet_Ico

lemma uniformUnitMeasure_alg2SampleIndex {n : ℕ}
    (m : Alg2ActionMixture n) (k : Fin m.K) :
    uniformUnitMeasure {u : ℝ | alg2SampleIndex m u = k} = ENNReal.ofReal (m.weights k) := by
  rw [uniformUnitMeasure_eq_restrict_Ico,
    Measure.restrict_apply (measurableSet_alg2SampleIndex m k),
    alg2SampleIndex_inter_Ico, Real.volume_Ico, alg2CumWeight_succ, add_sub_cancel_left]

lemma integral_alg2SampleMixture {n : ℕ}
    (m : Alg2ActionMixture n) (g : SelectionAction n → ℝ) :
    ∫ u, g (alg2SampleMixture m u) ∂uniformUnitMeasure =
      ∑ k : Fin m.K, m.weights k * g (m.actions k) := by
  haveI := isProb_uniformUnit
  have hfun : (fun u => g (alg2SampleMixture m u)) =
      fun u => ∑ k : Fin m.K,
        Set.indicator {u' : ℝ | alg2SampleIndex m u' = k} (fun _ => g (m.actions k)) u := by
    ext u
    simp only [Set.indicator_apply, Set.mem_setOf_eq, alg2SampleMixture]
    rw [Finset.sum_eq_single (alg2SampleIndex m u)]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hfun, integral_finset_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_indicator_const _ (measurableSet_alg2SampleIndex m k), smul_eq_mul,
      Measure.real, uniformUnitMeasure_alg2SampleIndex, ENNReal.toReal_ofReal (m.weights_nonneg k)]
  · intro k _
    exact (integrable_const _).indicator (measurableSet_alg2SampleIndex m k)

lemma alg2PlannerHistory_finite_meas {n : ℕ}
    (pick : List (Arrival n × SelectionAction n) → Arrival n → Alg2ActionMixture n)
    (l : List (Arrival n)) :
    ∃ S : Finset (List (Arrival n × SelectionAction n)),
      (∀ ω_p, alg2PlannerHistory pick ω_p l ∈ S) ∧
      (∀ h ∈ S, MeasurableSet {ω_p : Alg2PlannerSpace | alg2PlannerHistory pick ω_p l = h}) := by
  classical
  refine List.reverseRecOn l ?_ fun pref a ih => ?_
  · refine ⟨{[]}, fun _ => by simp [alg2PlannerHistory], fun h hh => ?_⟩
    rw [Finset.mem_singleton.mp hh]
    simp [alg2PlannerHistory]
  · rcases ih with ⟨S, hSmem, hSmeas⟩
    let S' : Finset (List (Arrival n × SelectionAction n)) :=
      S.biUnion fun h => Finset.univ.image fun k : Fin (pick h a).K =>
        h ++ [(a, (pick h a).actions k)]
    refine ⟨S', fun ω_p => ?_, fun h' _ => ?_⟩
    · rw [alg2PlannerHistory_append_singleton]
      exact Finset.mem_biUnion.mpr ⟨alg2PlannerHistory pick ω_p pref, hSmem ω_p,
        Finset.mem_image.mpr ⟨alg2SampleIndex (pick (alg2PlannerHistory pick ω_p pref) a)
          (ω_p pref.length), Finset.mem_univ _, rfl⟩⟩
    · have heq : {ω_p : Alg2PlannerSpace | alg2PlannerHistory pick ω_p (pref ++ [a]) = h'} =
          ⋃ h ∈ S, ⋃ k : Fin (pick h a).K,
            if h ++ [(a, (pick h a).actions k)] = h' then
              {ω_p | alg2PlannerHistory pick ω_p pref = h} ∩
                {ω_p | alg2SampleIndex (pick h a) (ω_p pref.length) = k}
            else ∅ := by
        ext ω_p
        simp only [Set.mem_setOf_eq, Set.mem_iUnion]
        constructor
        · intro hω
          rw [alg2PlannerHistory_append_singleton] at hω
          refine ⟨alg2PlannerHistory pick ω_p pref, hSmem ω_p,
            alg2SampleIndex (pick (alg2PlannerHistory pick ω_p pref) a) (ω_p pref.length), ?_⟩
          dsimp only [alg2SampleMixture] at hω
          rw [if_pos hω]
          exact ⟨rfl, rfl⟩
        · rintro ⟨h, _, k, hk⟩
          split_ifs at hk with heq'
          · rcases hk with ⟨h1, h2⟩
            rw [alg2PlannerHistory_append_singleton, h1]
            dsimp only [alg2SampleMixture]
            rw [h2, heq']
          · exact False.elim hk
      rw [heq]
      refine MeasurableSet.biUnion S.countable_toSet fun h hh =>
        MeasurableSet.iUnion fun k => ?_
      split_ifs
      · exact (hSmeas h hh).inter
          ((measurableSet_alg2SampleIndex (pick h a) k).preimage (measurable_pi_apply pref.length))
      · exact MeasurableSet.empty

lemma measurable_and_integrable_of_finite_fibers {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {φ : α → β} (S : Finset β)
    (hmem : ∀ x, φ x ∈ S) (hmeas : ∀ b ∈ S, MeasurableSet {x | φ x = b})
    (F : β → ℝ) :
    Measurable (fun x => F (φ x)) ∧ Integrable (fun x => F (φ x)) μ := by
  classical
  have hfun : (fun x => F (φ x)) =
      fun x => ∑ b ∈ S, Set.indicator {x' | φ x' = b} (fun _ => F b) x := by
    ext x
    rw [Finset.sum_eq_single (φ x)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact False.elim (h (hmem x))
  rw [hfun]
  exact ⟨Finset.measurable_sum S fun b hb => measurable_const.indicator (hmeas b hb),
    integrable_finset_sum S fun b hb => (integrable_const _).indicator (hmeas b hb)⟩

def extendFin {t : ℕ} (g : Fin t → ℝ) : Alg2PlannerSpace :=
  fun m => if hm : m < t then g ⟨m, hm⟩ else 0

lemma measurable_extendFin (t : ℕ) : Measurable (extendFin (t := t)) := by
  refine measurable_pi_lambda _ fun m => ?_
  by_cases hm : m < t
  · simp only [extendFin, dif_pos hm]; exact measurable_pi_apply (⟨m, hm⟩ : Fin t)
  · simp only [extendFin, dif_neg hm]; exact measurable_const

lemma integrable_comp_plannerHistory {n : ℕ}
    (pick : List (Arrival n × SelectionAction n) → Arrival n → Alg2ActionMixture n)
    (l : List (Arrival n)) (F : List (Arrival n × SelectionAction n) → ℝ) :
    Integrable (fun ω_p => F (alg2PlannerHistory pick ω_p l)) alg2PlannerMeasure := by
  haveI := isProb_alg2Planner
  rcases alg2PlannerHistory_finite_meas pick l with ⟨S, hmem, hmeas⟩
  exact (measurable_and_integrable_of_finite_fibers S hmem hmeas F).2

lemma integral_plannerHistory_step {n : ℕ}
    (pick : List (Arrival n × SelectionAction n) → Arrival n → Alg2ActionMixture n)
    (l : List (Arrival n)) (a : Arrival n)
    (F : List (Arrival n × SelectionAction n) → ℝ) :
    ∫ ω_p, F (alg2PlannerHistory pick ω_p (l ++ [a])) ∂alg2PlannerMeasure =
      ∫ ω_p, (∑ k : Fin (pick (alg2PlannerHistory pick ω_p l) a).K,
        (pick (alg2PlannerHistory pick ω_p l) a).weights k *
          F (alg2PlannerHistory pick ω_p l ++
            [(a, (pick (alg2PlannerHistory pick ω_p l) a).actions k)]))
        ∂alg2PlannerMeasure := by
  classical
  haveI := isProb_uniformUnit
  haveI := isProb_alg2Planner
  let t := l.length
  let μt : Measure (Fin t → ℝ) := Measure.pi (fun _ : Fin t => uniformUnitMeasure)
  let pref : Alg2PlannerSpace → (Fin t → ℝ) := fun ω_p j => ω_p j.val
  have hmp_pref : MeasurePreserving pref alg2PlannerMeasure μt :=
    measurePreserving_prefix uniformUnitMeasure t
  let ψ : Alg2PlannerSpace → (Fin t → ℝ) × ℝ := fun ω_p => (pref ω_p, ω_p t)
  have hmp_ψ : MeasurePreserving ψ alg2PlannerMeasure (μt.prod uniformUnitMeasure) := by
    have hcomp : ψ = (snocEquiv ℝ t).symm ∘ (fun (ω_p : Alg2PlannerSpace) (j : Fin (t + 1)) => ω_p j.val) := by
      funext ω_p
      exact Prod.ext (funext fun j => rfl) (by simp [ψ, snocEquiv])
    rw [hcomp]
    exact (measurePreserving_splitLast uniformUnitMeasure t).comp
      (measurePreserving_prefix uniformUnitMeasure (t + 1))
  let hOf : (Fin t → ℝ) → List (Arrival n × SelectionAction n) :=
    fun g => alg2PlannerHistory pick (extendFin g) l
  have hhOf_pref : ∀ ω_p, hOf (pref ω_p) = alg2PlannerHistory pick ω_p l := by
    intro ω_p
    refine alg2PlannerHistory_congr pick l fun j hj => ?_
    simp [extendFin, pref, t, hj]
  let H : (Fin t → ℝ) × ℝ → ℝ := fun p =>
    F (hOf p.1 ++ [(a, alg2SampleMixture (pick (hOf p.1) a) p.2)])
  rcases alg2PlannerHistory_finite_meas pick l with ⟨S, hSmem, hSmeas⟩
  have hH_mi : Measurable H ∧ Integrable H (μt.prod uniformUnitMeasure) := by
    let S' : Finset (List (Arrival n × SelectionAction n)) :=
      S.biUnion fun h => Finset.univ.image fun k : Fin (pick h a).K =>
        h ++ [(a, (pick h a).actions k)]
    let φ : (Fin t → ℝ) × ℝ → List (Arrival n × SelectionAction n) :=
      fun p => hOf p.1 ++ [(a, alg2SampleMixture (pick (hOf p.1) a) p.2)]
    refine measurable_and_integrable_of_finite_fibers (φ := φ) S' ?_ ?_ F
    · intro p
      exact Finset.mem_biUnion.mpr ⟨hOf p.1, hSmem _,
        Finset.mem_image.mpr ⟨alg2SampleIndex (pick (hOf p.1) a) p.2, Finset.mem_univ _, rfl⟩⟩
    · intro h' _
      have heq : {p : (Fin t → ℝ) × ℝ | φ p = h'} =
          ⋃ h ∈ S, ⋃ k : Fin (pick h a).K,
            if h ++ [(a, (pick h a).actions k)] = h' then
              {p | hOf p.1 = h} ∩ {p | alg2SampleIndex (pick h a) p.2 = k}
            else ∅ := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, φ]
        constructor
        · intro hp
          refine ⟨hOf p.1, hSmem _, alg2SampleIndex (pick (hOf p.1) a) p.2, ?_⟩
          dsimp only [alg2SampleMixture] at hp
          rw [if_pos hp]; exact ⟨rfl, rfl⟩
        · rintro ⟨h, _, k, hk⟩
          split_ifs at hk with heq'
          · rcases hk with ⟨h1, h2⟩
            dsimp only [alg2SampleMixture]
            rw [h1, h2, heq']
          · exact False.elim hk
      rw [heq]
      refine MeasurableSet.biUnion S.countable_toSet fun h hh =>
        MeasurableSet.iUnion fun k => ?_
      split_ifs
      · exact ((hSmeas h hh).preimage ((measurable_extendFin t).comp measurable_fst)).inter
          ((measurableSet_alg2SampleIndex (pick h a) k).preimage measurable_snd)
      · exact MeasurableSet.empty
  let G : List (Arrival n × SelectionAction n) → ℝ := fun h =>
    ∑ k : Fin (pick h a).K, (pick h a).weights k * F (h ++ [(a, (pick h a).actions k)])
  have hG_meas : Measurable (fun g : Fin t → ℝ => G (hOf g)) :=
    (measurable_and_integrable_of_finite_fibers (μ := μt) S (fun g => hSmem _)
      (fun h hh => (hSmeas h hh).preimage (measurable_extendFin t)) G).1
  calc ∫ ω_p, F (alg2PlannerHistory pick ω_p (l ++ [a])) ∂alg2PlannerMeasure
      = ∫ ω_p, H (ψ ω_p) ∂alg2PlannerMeasure := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω_p => ?_)
        simp only [H, ψ, hhOf_pref, alg2PlannerHistory_append_singleton, t]
    _ = ∫ p, H p ∂(μt.prod uniformUnitMeasure) :=
        integral_comp_mp hmp_ψ hH_mi.1
    _ = ∫ g, (∫ u, H (g, u) ∂uniformUnitMeasure) ∂μt :=
        integral_prod H hH_mi.2
    _ = ∫ g, G (hOf g) ∂μt := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
        exact integral_alg2SampleMixture (pick (hOf g) a) (fun act => F (hOf g ++ [(a, act)]))
    _ = ∫ ω_p, G (hOf (pref ω_p)) ∂alg2PlannerMeasure :=
        (integral_comp_mp hmp_pref hG_meas).symm
    _ = ∫ ω_p, G (alg2PlannerHistory pick ω_p l) ∂alg2PlannerMeasure := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω_p => ?_)
        dsimp only
        rw [hhOf_pref]

/-! ### 9. Telescoping with a general ratio `γ` and per-arrival losses -/

lemma rowGamePayoffWith_eq_alg2Payoff {n : ℕ} (γ : ℝ)
    (hist : List (Arrival n × SelectionAction n)) (a : Arrival n) (act : SelectionAction n)
    (p s : Fin n → ℝ) :
    rowGamePayoffWith paperCostTable γ hist a act p s =
      alg2Payoff hist a act p s + (alg2Gamma - γ) * ∑ i : Fin n, p i * a.weight i := by
  have hG : rowGameGain hist a act = alg2ExpectedGain hist a act := rfl
  simp only [rowGamePayoffWith, alg2Payoff, hG, alg2Potential, alg2PostPotential,
    rowGameNewPotential, Finset.mul_sum]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma alg2PlannerHistory_map_fst {n : ℕ}
    (pick : List (Arrival n × SelectionAction n) → Arrival n → Alg2ActionMixture n)
    (ω_p : Alg2PlannerSpace) (l : List (Arrival n)) :
    (alg2PlannerHistory pick ω_p l).map Prod.fst = l := by
  refine List.reverseRecOn l rfl fun pref a ih => ?_
  rw [alg2PlannerHistory_append_singleton, List.map_append, ih]
  rfl

/-- Telescoping of Section 6 for an arbitrary planner mixture rule: if at arrival `t` every
mixture chosen after a history with arrivals `input.take t` has expected row-game payoff (with
ratio `γ`) at least `-loss t` against every benchmark in the domain, then
`𝔼[ALG] ≥ γ · w(M) - ∑_t loss t` for every matching `M`. -/
lemma ge_matching_of_loss {n : ℕ}
    (pick : List (Arrival n × SelectionAction n) → Arrival n → Alg2ActionMixture n)
    (γ : ℝ) (loss : ℕ → ℝ)
    (input : List (Arrival n)) (M : Finset (Fin input.length × Fin n))
    (hM : IsMatching input.length n M)
    (hpick : ∀ (t : ℕ) (ht : t < input.length) (hist : List (Arrival n × SelectionAction n)),
      hist.map Prod.fst = input.take t →
      ∀ p s : Fin n → ℝ, (p, s) ∈ rowGameDomain n →
        -loss t ≤ ∑ k : Fin (pick hist input[t]).K,
          (pick hist input[t]).weights k *
            rowGamePayoffWith paperCostTable γ hist input[t] ((pick hist input[t]).actions k) p s) :
    γ * matchingWeight input M - ∑ t ∈ Finset.range input.length, loss t ≤
      expectedAlgValue (alg2WithPicker pick) input := by
  classical
  haveI := isProb_alg2Planner
  let rem : ℕ → Fin n → ℝ := fun t i =>
    if ∃ k : Fin input.length, t ≤ k.val ∧ (k, i) ∈ M then 1 else 0
  let Ψ : ℕ → List (Arrival n × SelectionAction n) → ℝ := fun t hist =>
    histVal hist - ∑ i : Fin n, rem t i * alg2Potential hist i
  let matchedBefore : ℕ → ℝ := fun t =>
    ∑ e ∈ M.filter (fun e => e.1.val < t), (input.get e.1).weight e.2
  have hinv : ∀ t : ℕ, t ≤ input.length →
      γ * matchedBefore t - ∑ t' ∈ Finset.range t, loss t' ≤
        ∫ ω_p, Ψ t (alg2PlannerHistory pick ω_p (input.take t)) ∂alg2PlannerMeasure := by
    intro t
    induction t with
    | zero =>
      intro _
      have hmb0 : matchedBefore 0 = 0 := by simp [matchedBefore]
      have hΨ0 : Ψ 0 [] = 0 := by simp [Ψ, histVal_nil, alg2Potential_nil]
      simp [hmb0, alg2PlannerHistory, hΨ0]
    | succ t ih =>
      intro ht
      have hlt : t < input.length := by omega
      let a : Arrival n := input[t]
      let p : Fin n → ℝ := fun i => if (⟨t, hlt⟩, i) ∈ M then 1 else 0
      let s : Fin n → ℝ := rem (t + 1)
      have hps_eq : ∀ i : Fin n, p i + s i = rem t i := by
        intro i
        dsimp only [p, s, rem]
        by_cases hp : (⟨t, hlt⟩, i) ∈ M
        · have hs : ¬ ∃ k : Fin input.length, t + 1 ≤ k.val ∧ (k, i) ∈ M := by
            rintro ⟨k, hk, hkM⟩
            have heq : (⟨t, hlt⟩ : Fin input.length) = k := hM.2 hp hkM
            have := congrArg Fin.val heq
            dsimp at this
            omega
          have hr : ∃ k : Fin input.length, t ≤ k.val ∧ (k, i) ∈ M :=
            ⟨⟨t, hlt⟩, le_rfl, hp⟩
          rw [if_pos hp, if_neg hs, if_pos hr]
          norm_num
        · have hiff : (∃ k : Fin input.length, t + 1 ≤ k.val ∧ (k, i) ∈ M) ↔
              (∃ k : Fin input.length, t ≤ k.val ∧ (k, i) ∈ M) := by
            constructor
            · rintro ⟨k, hk, hkM⟩; exact ⟨k, by omega, hkM⟩
            · rintro ⟨k, hk, hkM⟩
              refine ⟨k, ?_, hkM⟩
              by_contra hnot
              have hkeq : k = ⟨t, hlt⟩ := Fin.ext (by dsimp; omega)
              exact hp (hkeq ▸ hkM)
          rw [if_neg hp, zero_add]
          by_cases h1 : ∃ k : Fin input.length, t + 1 ≤ k.val ∧ (k, i) ∈ M
          · rw [if_pos h1, if_pos (hiff.mp h1)]
          · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2))]
      have hdom : (p, s) ∈ rowGameDomain n := by
        refine ⟨fun i => by dsimp [p]; split_ifs <;> norm_num,
          fun i => by dsimp [s, rem]; split_ifs <;> norm_num, ?_, ?_⟩
        · by_cases hex : ∃ i₀ : Fin n, (⟨t, hlt⟩, i₀) ∈ M
          · rcases hex with ⟨i₀, hi₀⟩
            rw [Finset.sum_eq_single i₀]
            · simp [p, hi₀]
            · intro i _ hne
              have : (⟨t, hlt⟩, i) ∉ M := fun hi => hne (hM.1 hi hi₀)
              simp [p, this]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · push_neg at hex
            have : ∑ i : Fin n, p i = 0 := Finset.sum_eq_zero fun i _ => by simp [p, hex i]
            linarith
        · intro i
          rw [hps_eq i]
          dsimp [rem]; split_ifs <;> norm_num
      have hpay_id : ∀ (hist : List (Arrival n × SelectionAction n)) (act : SelectionAction n),
          rowGamePayoffWith paperCostTable γ hist a act p s =
            Ψ (t + 1) (hist ++ [(a, act)]) - Ψ t hist -
              γ * ∑ i : Fin n, p i * a.weight i := by
        intro hist act
        rw [rowGamePayoffWith_eq_alg2Payoff]
        simp only [alg2Payoff, alg2ExpectedGain_eq_sub, alg2PostPotential, Ψ, Finset.mul_sum]
        have hsum_eq :
            (∑ i : Fin n,
              (p i * (alg2Potential hist i - alg2Gamma * a.weight i) +
                s i * (alg2Potential hist i -
                  potential paperCostTable (hist ++ [(a, act)]) (some i)))) =
            (∑ i : Fin n, rem t i * alg2Potential hist i) -
              (∑ i : Fin n, rem (t + 1) i * alg2Potential (hist ++ [(a, act)]) i) -
              (∑ i : Fin n, alg2Gamma * (p i * a.weight i)) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hps := hps_eq i
          change p i * (alg2Potential hist i - alg2Gamma * a.weight i) +
              rem (t + 1) i * (alg2Potential hist i - alg2Potential (hist ++ [(a, act)]) i) = _
          rw [← hps]
          dsimp only [s]
          ring
        rw [hsum_eq]
        simp only [mul_assoc, ← Finset.mul_sum]
        ring
      have hstep_pt : ∀ hist : List (Arrival n × SelectionAction n),
          hist.map Prod.fst = input.take t →
          Ψ t hist + γ * (∑ i : Fin n, p i * a.weight i) - loss t ≤
            ∑ k : Fin (pick hist a).K,
              (pick hist a).weights k * Ψ (t + 1) (hist ++ [(a, (pick hist a).actions k)]) := by
        intro hist hhist
        have hmm := hpick t hlt hist hhist p s hdom
        have hrew :
            (∑ k : Fin (pick hist a).K,
              (pick hist a).weights k *
                rowGamePayoffWith paperCostTable γ hist a ((pick hist a).actions k) p s) =
            (∑ k : Fin (pick hist a).K,
              (pick hist a).weights k * Ψ (t + 1) (hist ++ [(a, (pick hist a).actions k)])) -
              (Ψ t hist + γ * ∑ i : Fin n, p i * a.weight i) := by
          have h1 : ∀ k : Fin (pick hist a).K,
              (pick hist a).weights k *
                rowGamePayoffWith paperCostTable γ hist a ((pick hist a).actions k) p s =
                (pick hist a).weights k * Ψ (t + 1) (hist ++ [(a, (pick hist a).actions k)]) -
                  (pick hist a).weights k * (Ψ t hist + γ * ∑ i : Fin n, p i * a.weight i) := by
            intro k; rw [hpay_id]; ring
          simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, (pick hist a).weights_sum,
            one_mul]
        change -loss t ≤ ∑ k : Fin (pick hist a).K,
          (pick hist a).weights k *
            rowGamePayoffWith paperCostTable γ hist a ((pick hist a).actions k) p s at hmm
        linarith
      have hmb_step : matchedBefore (t + 1) =
          matchedBefore t + ∑ i : Fin n, p i * a.weight i := by
        dsimp only [matchedBefore]
        have hfilt : M.filter (fun e => e.1.val < t + 1) =
            M.filter (fun e => e.1.val < t) ∪ M.filter (fun e => e.1.val = t) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_union]
          by_cases hm : e ∈ M <;> simp [hm] <;> omega
        have hdisj : Disjoint (M.filter (fun e => e.1.val < t))
            (M.filter (fun e => e.1.val = t)) := by
          refine Finset.disjoint_filter.mpr fun e _ h1 h2 => by omega
        rw [hfilt, Finset.sum_union hdisj]
        congr 1
        have himg : M.filter (fun e => e.1.val = t) =
            (Finset.univ.filter (fun i : Fin n => (⟨t, hlt⟩, i) ∈ M)).image
              (fun i => (⟨t, hlt⟩, i)) := by
          ext ⟨k, i⟩
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
          constructor
          · rintro ⟨hmem, hkt⟩
            have hk : k = ⟨t, hlt⟩ := Fin.ext hkt
            subst hk
            exact ⟨i, hmem, rfl, rfl⟩
          · rintro ⟨j, hmem, hk, rfl⟩
            subst hk
            exact ⟨hmem, rfl⟩
        rw [himg, Finset.sum_image (fun i₁ _ i₂ _ h => (Prod.mk.inj h).2), Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [p, a]
        split_ifs <;> simp [List.get_eq_getElem]
      have htake : input.take (t + 1) = input.take t ++ [a] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
      let c : ℝ := γ * ∑ i : Fin n, p i * a.weight i - loss t
      let G : List (Arrival n × SelectionAction n) → ℝ := fun hist =>
        ∑ k : Fin (pick hist a).K,
          (pick hist a).weights k * Ψ (t + 1) (hist ++ [(a, (pick hist a).actions k)])
      have hint_lhs : Integrable
          (fun ω_p => Ψ t (alg2PlannerHistory pick ω_p (input.take t))) alg2PlannerMeasure :=
        integrable_comp_plannerHistory pick (input.take t) (Ψ t)
      have hint_rhs : Integrable
          (fun ω_p => G (alg2PlannerHistory pick ω_p (input.take t))) alg2PlannerMeasure :=
        integrable_comp_plannerHistory pick (input.take t) G
      have hmono :
          ∫ ω_p, (Ψ t (alg2PlannerHistory pick ω_p (input.take t)) + c) ∂alg2PlannerMeasure ≤
            ∫ ω_p, G (alg2PlannerHistory pick ω_p (input.take t)) ∂alg2PlannerMeasure := by
        refine integral_mono (hint_lhs.add (integrable_const c)) hint_rhs fun ω_p => ?_
        have h := hstep_pt (alg2PlannerHistory pick ω_p (input.take t))
          (alg2PlannerHistory_map_fst pick ω_p _)
        dsimp only [c, G]
        linarith
      rw [integral_add hint_lhs (integrable_const c), integral_const, probReal_univ,
        one_smul] at hmono
      rw [htake, integral_plannerHistory_step pick (input.take t) a (Ψ (t + 1))]
      have hih := ih (Nat.le_of_lt hlt)
      rw [hmb_step, Finset.sum_range_succ]
      dsimp only [c] at hmono
      change _ ≤ ∫ ω_p, G (alg2PlannerHistory pick ω_p (input.take t)) ∂alg2PlannerMeasure
      nlinarith
  have hfin := hinv input.length le_rfl
  have hmb_fin : matchedBefore input.length = matchingWeight input M := by
    dsimp only [matchedBefore, matchingWeight]
    congr 1
    ext e
    simp
  have hΨ_fin : ∀ hist, Ψ input.length hist = histVal hist := by
    intro hist
    dsimp only [Ψ, rem]
    have h0 : ∀ i : Fin n, ¬ ∃ k : Fin input.length, input.length ≤ k.val ∧ (k, i) ∈ M := by
      rintro i ⟨k, hk, _⟩
      exact not_lt_of_ge hk k.isLt
    simp [h0]
  simp only [hmb_fin, List.take_length, hΨ_fin] at hfin
  rw [expectedAlgValue_alg2WithPicker]
  exact hfin

end UL.Proof_clm_e_poly_time.Telescope
