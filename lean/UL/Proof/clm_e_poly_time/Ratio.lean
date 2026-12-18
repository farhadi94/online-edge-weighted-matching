import UL.Proof.clm_e_poly_time.Telescope
import UL.Proof.clm_e_poly_time.PayoffInfra
import UL.Def.def_e_poly_alg
import UL.Stmt.clm_e_payoff_bound
set_option autoImplicit false

/-! The ratio half of Appendix E: the Appendix E algorithm `appEMeasAlg` is
`(0.60001 - ε)`-competitive whenever its best-response oracle passes the endpoint state tests
(Claim E.5 + the telescoping of Section 6 + the summation of the per-arrival losses). -/

namespace UL.Proof_clm_e_poly_time.Ratio

open MeasureTheory
open UL.Proof_clm_e_poly_time.PayoffInfra
open UL.Proof_clm_e_poly_time.Telescope

/-! ### 1. The grid mixture realizes the law of the chosen action -/

lemma mwGridVec_injective {n B : ℕ} (hB : 0 < B) : Function.Injective (mwGridVec n B) := by
  intro κ κ' h
  funext i
  have h1 := congrFun h (some i)
  simp only [mwGridVec] at h1
  have hn : 0 < n := Fin.pos i
  have hnB : ((n : ℚ) * (B : ℚ)) ≠ 0 := by positivity
  rw [div_left_inj' hnB] at h1
  exact Fin.ext (by exact_mod_cast h1)

lemma exists_mwGridVec_eq {n B : ℕ} {p : Option (Fin n) → ℝ}
    (hp : p ∈ stdSimplex ℝ (Option (Fin n))) :
    ∃ κ : mwGridIndex n B, mwRoundVecQ n B p = mwGridVec n B κ := by
  have h := mwRoundVecQ_mem_grid (B := B) hp
  obtain ⟨c, _, hc⟩ := Finset.mem_image.mp h
  exact ⟨c, by rw [← hc]; funext v; cases v <;> rfl⟩

lemma measurableSet_rounded_eq {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n) (y : Option (Fin n) → ℚ) :
    letI := mwSampleMeasurableSpace history B
    MeasurableSet {sample : MWSampleOmega history B |
      mwStepRoundedQ paperCostTable appEGamma history a B actionOf sample.1 sample.2 = y} := by
  letI := mwSampleMeasurableSpace history B
  letI := gradEstMeasurableSpace history B
  have hset : {sample : MWSampleOmega history B |
      mwStepRoundedQ paperCostTable appEGamma history a B actionOf sample.1 sample.2 = y} =
      ⋃ h : Fin (mwSteps n B), {sample : MWSampleOmega history B | sample.2 = h} ∩
        {sample : MWSampleOmega history B |
          mwStepRoundedQ paperCostTable appEGamma history a B actionOf sample.1 h = y} := by
    ext sample
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hs; exact ⟨sample.2, rfl, hs⟩
    · rintro ⟨h, rfl, hs⟩; exact hs
  rw [hset]
  exact MeasurableSet.iUnion fun h =>
    (measurable_snd (measurableSet_singleton h)).inter
      (measurable_fst
        (measurableSet_mwStepRoundedQ_eq paperCostTable appEGamma history a B actionOf h y))

/-- Integrating a function of the chosen action over the sample measure of Definition E.3 is the
grid-weighted sum. -/
lemma integral_chosenAction_eq_grid_sum {n : ℕ} (ε : ℝ) (hε : 0 < ε)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n)
    (hV : 0 < maxOfferedWeight history a) (F : SelectionAction n → ℝ) :
    letI := mwSampleMeasurableSpace history (mwArrivalB history ε)
    (∫ sample, F (mwArrivalChosenAction paperCostTable appEGamma history a ε actionOf sample)
        ∂(mwArrivalSampleMeasure history a ε hε)) =
      ∑ κ : mwGridIndex n (mwArrivalB history ε),
        mwGridRawWeight ε hε actionOf history a κ *
          F (actionOf (mwGridVec n (mwArrivalB history ε) κ)) := by
  classical
  set B := mwArrivalB history ε with hBdef
  have hB : 0 < B := mwArrivalB_pos history hε
  letI := mwSampleMeasurableSpace history B
  haveI : IsProbabilityMeasure (mwArrivalSampleMeasure history a ε hε) :=
    isProb_mwSample history a B hB
  let R : MWSampleOmega history B → Option (Fin n) → ℚ := fun s =>
    mwStepRoundedQ paperCostTable appEGamma history a B actionOf s.1 s.2
  let A : mwGridIndex n B → Set (MWSampleOmega history B) := fun κ =>
    {s | R s = mwGridVec n B κ}
  have hA : ∀ κ, MeasurableSet (A κ) := fun κ =>
    measurableSet_rounded_eq history a B actionOf (mwGridVec n B κ)
  have hpt : ∀ s : MWSampleOmega history B,
      F (mwArrivalChosenAction paperCostTable appEGamma history a ε actionOf s) =
        ∑ κ : mwGridIndex n B, (A κ).indicator
          (fun _ => F (actionOf (mwGridVec n B κ))) s := by
    intro s
    obtain ⟨κ0, hκ0⟩ := exists_mwGridVec_eq (B := B)
      (mwStepProb_mem_simplex paperCostTable appEGamma history a B actionOf s.1 s.2)
    have hRs : R s = mwGridVec n B κ0 := hκ0
    rw [Finset.sum_eq_single κ0]
    · have hmem : s ∈ A κ0 := hRs
      rw [Set.indicator_of_mem hmem]
      simp only [mwArrivalChosenAction, mwChosenAction, hV, ↓reduceIte, mwStepAction]
      exact congrArg (fun y => F (actionOf y)) hRs
    · intro κ _ hne
      have hnot : s ∉ A κ := by
        intro hs
        have hs' : R s = mwGridVec n B κ := hs
        exact hne (mwGridVec_injective hB (hs'.symm.trans hRs))
      exact Set.indicator_of_notMem hnot _
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  rw [integral_finset_sum _ fun κ _ => (integrable_const _).indicator (hA κ)]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [integral_indicator_const _ (hA κ), smul_eq_mul]
  rfl

/-- The sum of the raw grid weights is one. -/
lemma sum_mwGridRawWeight {n : ℕ} (ε : ℝ) (hε : 0 < ε)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n)
    (hV : 0 < maxOfferedWeight history a) :
    ∑ κ : mwGridIndex n (mwArrivalB history ε), mwGridRawWeight ε hε actionOf history a κ = 1 := by
  have hB : 0 < mwArrivalB history ε := mwArrivalB_pos history hε
  letI := mwSampleMeasurableSpace history (mwArrivalB history ε)
  haveI : IsProbabilityMeasure (mwArrivalSampleMeasure history a ε hε) :=
    isProb_mwSample history a _ hB
  have h := integral_chosenAction_eq_grid_sum ε hε actionOf history a hV (fun _ => 1)
  simp only [mul_one, integral_const, probReal_univ, one_smul] at h
  exact h.symm

/-- The planner mixture of `appEPick` at `V > 0` realizes the law of the chosen action. -/
lemma mwGridMixture_sum_eq_integral {n : ℕ} (ε : ℝ) (hε : 0 < ε)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n)
    (hV : 0 < maxOfferedWeight history a) (F : SelectionAction n → ℝ) :
    letI := mwSampleMeasurableSpace history (mwArrivalB history ε)
    (∑ k : Fin (mwGridMixture ε hε actionOf history a).K,
        (mwGridMixture ε hε actionOf history a).weights k *
          F ((mwGridMixture ε hε actionOf history a).actions k)) =
      ∫ sample, F (mwArrivalChosenAction paperCostTable appEGamma history a ε actionOf sample)
        ∂(mwArrivalSampleMeasure history a ε hε) := by
  rw [integral_chosenAction_eq_grid_sum ε hε actionOf history a hV F]
  have hS := sum_mwGridRawWeight ε hε actionOf history a hV
  set B := mwArrivalB history ε
  let e := Fintype.equivFin (mwGridIndex n B)
  have hS' : ∑ k : Fin (Fintype.card (mwGridIndex n B)),
      mwGridRawWeight ε hε actionOf history a (e.symm k) = 1 := by
    rw [← hS]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  unfold mwGridMixture
  dsimp only
  rw [hS']
  simp only [zero_lt_one, ↓reduceIte, div_one]
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

/-! ### 2. Summation of the per-arrival losses -/

lemma sum_inv_sq_le_two_sub (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((K : ℝ) + 1) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have key : 1 / (((K + 1 : ℕ) : ℝ) + 1) ^ 2 + 1 / (((K + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by
      push_cast
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast at key ⊢
    linarith

lemma sum_inv_log_sq_le (m : ℕ) :
    ∑ t ∈ Finset.range m, (1 : ℝ) / (((t + 1 : ℕ) : ℝ) * (1 + (Nat.log 2 (t + 1) : ℝ)) ^ 2) ≤ 2 := by
  classical
  let L : ℕ → ℕ := fun t => Nat.log 2 (t + 1)
  let b : ℕ → ℝ := fun k => 1 / ((2 : ℝ) ^ k * (1 + (k : ℝ)) ^ 2)
  have hterm : ∀ t, (1 : ℝ) / (((t + 1 : ℕ) : ℝ) * (1 + (Nat.log 2 (t + 1) : ℝ)) ^ 2) ≤ b (L t) := by
    intro t
    have hpow : 2 ^ (L t) ≤ t + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero t)
    have hpow' : (2 : ℝ) ^ (L t) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast hpow
    dsimp only [b, L]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_right hpow' (by positivity)
  have h1 : ∑ t ∈ Finset.range m, (1 : ℝ) / (((t + 1 : ℕ) : ℝ) * (1 + (Nat.log 2 (t + 1) : ℝ)) ^ 2)
      ≤ ∑ t ∈ Finset.range m, b (L t) := Finset.sum_le_sum fun t _ => hterm t
  have h2 : ∑ t ∈ Finset.range m, b (L t) =
      ∑ k ∈ (Finset.range m).image L, ((Finset.range m).filter (fun t => L t = k)).card • b k :=
    Finset.sum_comp b L
  have hcard : ∀ k, ((Finset.range m).filter (fun t => L t = k)).card ≤ 2 ^ k := by
    intro k
    have hsub : (Finset.range m).filter (fun t => L t = k) ⊆ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1) := by
      intro t ht
      simp only [Finset.mem_filter] at ht
      have hlo : 2 ^ (L t) ≤ t + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero t)
      have hhi : t + 1 < 2 ^ (L t + 1) := Nat.lt_pow_succ_log_self (by norm_num) (t + 1)
      rw [ht.2] at hlo hhi
      simp only [Finset.mem_Ico]
      omega
    calc ((Finset.range m).filter (fun t => L t = k)).card ≤ (Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1)).card :=
          Finset.card_le_card hsub
      _ = 2 ^ k := by
          rw [Nat.card_Ico, pow_succ]
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          omega
  have himg : (Finset.range m).image L ⊆ Finset.range (m + 1) := by
    intro k hk
    simp only [Finset.mem_image, Finset.mem_range] at hk ⊢
    obtain ⟨t, ht, rfl⟩ := hk
    have : Nat.log 2 (t + 1) ≤ t + 1 := (Nat.log_le_self 2 (t + 1))
    dsimp only [L]; omega
  have h3 : ∑ k ∈ (Finset.range m).image L, ((Finset.range m).filter (fun t => L t = k)).card • b k ≤
      ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k * b k := by
    calc ∑ k ∈ (Finset.range m).image L, ((Finset.range m).filter (fun t => L t = k)).card • b k
        ≤ ∑ k ∈ (Finset.range m).image L, (2 : ℝ) ^ k * b k := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [nsmul_eq_mul]
          have hb : 0 ≤ b k := by dsimp only [b]; positivity
          have hc : (((Finset.range m).filter (fun t => L t = k)).card : ℝ) ≤ (2 : ℝ) ^ k := by
            exact_mod_cast hcard k
          exact mul_le_mul_of_nonneg_right hc hb
      _ ≤ ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k * b k :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun k _ _ => by dsimp only [b]; positivity
  have h4 : ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k * b k =
      ∑ k ∈ Finset.range (m + 1), (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [b]
    field_simp
    ring
  have h5 := sum_inv_sq_le_two_sub m
  have h6 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
  linarith [h1, h2 ▸ h3]

/-! ### 3. Offered weights are bounded by `OPT` -/

lemma optValue_bddAbove {n : ℕ} (input : List (Arrival n)) :
    BddAbove {w : ℝ | ∃ M : Finset (Fin input.length × Fin n),
      IsMatching input.length n M ∧ w = matchingWeight input M} := by
  refine Set.Finite.bddAbove (Set.Finite.subset
    (Set.finite_range (fun M : Finset (Fin input.length × Fin n) => matchingWeight input M)) ?_)
  rintro w ⟨M, _, rfl⟩
  exact ⟨M, rfl⟩

lemma optValue_nonneg {n : ℕ} (input : List (Arrival n)) : 0 ≤ optValue input := by
  refine le_csSup (optValue_bddAbove input) ⟨∅, ⟨fun _ _ _ h => by simp at h,
    fun _ _ _ h => by simp at h⟩, ?_⟩
  simp [matchingWeight]

lemma weight_le_optValue {n : ℕ} (input : List (Arrival n)) (arr : Arrival n)
    (harr : arr ∈ input) (i : Fin n) : arr.weight i ≤ optValue input := by
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp harr
  refine le_csSup (optValue_bddAbove input) ⟨{(k, i)}, ⟨?_, ?_⟩, ?_⟩
  · intro k' i₁ i₂ h1 h2
    simp only [Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    rw [h1.2, h2.2]
  · intro k₁ k₂ i' h1 h2
    simp only [Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    rw [h1.1, h2.1]
  · simp [matchingWeight]

lemma maxOfferedWeight_le_optValue {n : ℕ} (input : List (Arrival n))
    (hist : List (Arrival n × SelectionAction n)) (a : Arrival n)
    (hsub : ∀ arr ∈ hist.map Prod.fst ++ [a], arr ∈ input) :
    maxOfferedWeight hist a ≤ optValue input := by
  classical
  refine Finset.max'_le _ _ _ fun y hy => ?_
  unfold offeredWeightsFinset at hy
  rcases Finset.mem_insert.mp hy with rfl | hy'
  · exact optValue_nonneg input
  · obtain ⟨arr, harr, hy''⟩ := Finset.mem_biUnion.mp hy'
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy''
    have hmem : arr ∈ input := hsub arr (List.mem_toFinset.mp harr)
    cases v with
    | none => exact optValue_nonneg input
    | some i => exact weight_le_optValue input arr hmem i

lemma maxOfferedWeight_congr {n : ℕ} {h₁ h₂ : List (Arrival n × SelectionAction n)}
    (h : h₁.map Prod.fst = h₂.map Prod.fst) (a : Arrival n) :
    maxOfferedWeight h₁ a = maxOfferedWeight h₂ a := by
  have hS : offeredWeightsFinset h₁ a = offeredWeightsFinset h₂ a := by
    unfold offeredWeightsFinset; rw [h]
  unfold maxOfferedWeight
  congr 1

/-! ### 4. Per-arrival payoff bound for the planner mixture -/

lemma appEPick_payoff_bound (h_payoff : S_clm_e_payoff_bound) {n : ℕ} (ε : ℝ) (hε : 0 < ε)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (hist : List (Arrival n × SelectionAction n)) (a : Arrival n)
    (hact : ∀ y : Option (Fin n) → ℚ,
      (∀ v : Option (Fin n), 0 ≤ y v) → (∑ v : Option (Fin n), y v = 1) →
      ∀ i : Fin n,
        ((actionOf y).d (some i) = 0 → y (some i) = 0) ∧
        (0 < (actionOf y).d (some i) →
          ∀ w : ℝ, 0 < w → ∀ sb : ℝ, (sb = 0 ∨ sb = 1 - (y (some i) : ℝ)) →
            stateTestPassesWithGamma appEGamma paperCostTable (alg1Run n hist)
              (exposure hist (some i) w) (indepCoverage hist (some i) w)
              (some i) w (actionOf y).d ((actionOf y).Z (some i))
              (y (some i) : ℝ) sb (relevanceBit a (some i) w)))
    (p s : Fin n → ℝ) (hps : (p, s) ∈ rowGameDomain n) :
    -(6 * maxOfferedWeight hist a / (mwArrivalB hist ε : ℝ)) ≤
      ∑ k : Fin (appEPick ε hε actionOf hist a).K,
        (appEPick ε hε actionOf hist a).weights k *
          rowGamePayoffWith paperCostTable appEGamma hist a
            ((appEPick ε hε actionOf hist a).actions k) p s := by
  classical
  let pt : Option (Fin n) → ℝ := fun v => match v with
    | some i => p i
    | none => 1 - ∑ i, p i
  have hpt : pt ∈ stdSimplex ℝ (Option (Fin n)) := by
    obtain ⟨hp0, _, hp1, _⟩ := hps
    refine ⟨fun v => ?_, ?_⟩
    · cases v with
      | none => dsimp only [pt]; linarith
      | some i => exact hp0 i
    · rw [Fintype.sum_option]; dsimp only [pt]; ring
  have h := h_payoff n hist a ε hε actionOf hact pt hpt s hps
  dsimp only at h
  obtain ⟨hPQ, hQ⟩ := h
  have hP := le_trans hQ hPQ
  have hrew : -6 * maxOfferedWeight hist a / (mwArrivalB hist ε : ℝ) =
      -(6 * maxOfferedWeight hist a / (mwArrivalB hist ε : ℝ)) := by ring
  rw [hrew] at hP
  refine le_trans hP (le_of_eq ?_)
  by_cases hV : 0 < maxOfferedWeight hist a
  · have hpick : appEPick ε hε actionOf hist a = mwGridMixture ε hε actionOf hist a := by
      unfold appEPick; rw [if_pos hV]
    rw [hpick]
    exact (mwGridMixture_sum_eq_integral ε hε actionOf hist a hV
      (fun ξ => rowGamePayoffWith paperCostTable appEGamma hist a ξ (fun i => pt (some i)) s)).symm
  · have hpick : appEPick ε hε actionOf hist a = allDummyMixture n := by
      unfold appEPick; rw [if_neg hV]
    rw [hpick]
    letI := mwSampleMeasurableSpace hist (mwArrivalB hist ε)
    haveI : IsProbabilityMeasure (mwArrivalSampleMeasure hist a ε hε) :=
      isProb_mwSample hist a _ (mwArrivalB_pos hist hε)
    have hconst : ∀ sample, mwArrivalChosenAction paperCostTable appEGamma hist a ε actionOf
        sample = allDummyAction := by
      intro sample
      simp only [mwArrivalChosenAction, mwChosenAction, if_neg hV]
    simp only [hconst, integral_const, probReal_univ, one_smul]
    simp only [allDummyMixture, Finset.univ_unique, Finset.sum_const, Finset.card_singleton,
      one_smul, one_mul]
    rfl

/-! ### 5. The Appendix E algorithm is `(γ - ε)`-competitive -/

theorem appEMeasAlg_ratio (h_payoff : S_clm_e_payoff_bound) {n : ℕ} (ε : ℝ) (hε : 0 < ε)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (hact : ∀ (hist : List (Arrival n × SelectionAction n)) (a : Arrival n)
      (y : Option (Fin n) → ℚ),
      (∀ v : Option (Fin n), 0 ≤ y v) → (∑ v : Option (Fin n), y v = 1) →
      ∀ i : Fin n,
        ((actionOf y).d (some i) = 0 → y (some i) = 0) ∧
        (0 < (actionOf y).d (some i) →
          ∀ w : ℝ, 0 < w → ∀ sb : ℝ, (sb = 0 ∨ sb = 1 - (y (some i) : ℝ)) →
            stateTestPassesWithGamma appEGamma paperCostTable (alg1Run n hist)
              (exposure hist (some i) w) (indepCoverage hist (some i) w)
              (some i) w (actionOf y).d ((actionOf y).Z (some i))
              (y (some i) : ℝ) sb (relevanceBit a (some i) w)))
    (input : List (Arrival n)) :
    (appEGamma - ε) * optValue input ≤ expectedAlgValue (appEMeasAlg ε hε n actionOf) input := by
  classical
  have hγ : 0 < appEGamma := by
    simp only [appEGamma, appEGammaQ]; norm_num
  set OPT := optValue input with hOPT
  have hOPT0 : 0 ≤ OPT := optValue_nonneg input
  let hist0 : ℕ → List (Arrival n × SelectionAction n) := fun t =>
    (input.take t).map fun x => (x, allDummyAction)
  let loss : ℕ → ℝ := fun t =>
    if h : t < input.length then
      6 * maxOfferedWeight (hist0 t) input[t] / (mwParamB (t + 1) ε : ℝ)
    else 0
  -- Per-matching bound from telescoping.
  have hM_bound : ∀ M : Finset (Fin input.length × Fin n), IsMatching input.length n M →
      appEGamma * matchingWeight input M - ∑ t ∈ Finset.range input.length, loss t ≤
        expectedAlgValue (appEMeasAlg ε hε n actionOf) input := by
    intro M hM
    refine ge_matching_of_loss (appEPick ε hε actionOf) appEGamma loss input M hM ?_
    intro t ht hist hhist p s hps
    have hstep := appEPick_payoff_bound h_payoff ε hε actionOf hist input[t]
      (hact hist input[t]) p s hps
    have hlen : hist.length = t := by
      have h1 : (hist.map Prod.fst).length = (input.take t).length := by rw [hhist]
      simpa [List.length_take_of_le ht.le] using h1
    have hV : maxOfferedWeight hist input[t] = maxOfferedWeight (hist0 t) input[t] := by
      refine maxOfferedWeight_congr ?_ _
      rw [hhist]
      simp [hist0, Function.comp_def]
    have hB : mwArrivalB hist ε = mwParamB (t + 1) ε := by
      unfold mwArrivalB; rw [hlen]
    rw [hV, hB] at hstep
    simpa only [loss, dif_pos ht] using hstep
  -- Total loss at most `ε · OPT`.
  have hloss : ∑ t ∈ Finset.range input.length, loss t ≤ ε * OPT := by
    have hterm : ∀ t ∈ Finset.range input.length, loss t ≤
        (ε * OPT / 2) * (1 / (((t + 1 : ℕ) : ℝ) * (1 + (Nat.log 2 (t + 1) : ℝ)) ^ 2)) := by
      intro t ht
      have hlt : t < input.length := Finset.mem_range.mp ht
      simp only [loss, dif_pos hlt]
      have hVle : maxOfferedWeight (hist0 t) input[t] ≤ OPT := by
        refine maxOfferedWeight_le_optValue input _ _ ?_
        intro arr harr
        rcases List.mem_append.mp harr with h1 | h1
        · simp only [hist0, List.map_map, Function.comp_def, List.map_id'] at h1
          exact List.mem_of_mem_take h1
        · rw [List.mem_singleton.mp h1]; exact List.getElem_mem hlt
      have hV0 : 0 ≤ maxOfferedWeight (hist0 t) input[t] := maxOfferedWeight_nonneg _ _
      set D : ℝ := 12 * ((t + 1 : ℕ) : ℝ) * (1 + (Nat.log 2 (t + 1) : ℝ)) ^ 2 / ε with hD
      have hDpos : 0 < D := by positivity
      have hBge : D ≤ (mwParamB (t + 1) ε : ℝ) := Nat.le_ceil _
      have hBpos : (0 : ℝ) < (mwParamB (t + 1) ε : ℝ) := lt_of_lt_of_le hDpos hBge
      calc 6 * maxOfferedWeight (hist0 t) input[t] / (mwParamB (t + 1) ε : ℝ)
          ≤ 6 * OPT / D := by
            apply div_le_div₀ (by positivity) (by linarith) hDpos hBge
        _ = (ε * OPT / 2) * (1 / (((t + 1 : ℕ) : ℝ) * (1 + (Nat.log 2 (t + 1) : ℝ)) ^ 2)) := by
            rw [hD]; field_simp; ring
    calc ∑ t ∈ Finset.range input.length, loss t
        ≤ ∑ t ∈ Finset.range input.length,
          (ε * OPT / 2) * (1 / (((t + 1 : ℕ) : ℝ) * (1 + (Nat.log 2 (t + 1) : ℝ)) ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = (ε * OPT / 2) * ∑ t ∈ Finset.range input.length,
          (1 : ℝ) / (((t + 1 : ℕ) : ℝ) * (1 + (Nat.log 2 (t + 1) : ℝ)) ^ 2) := by
          rw [Finset.mul_sum]
      _ ≤ (ε * OPT / 2) * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_log_sq_le input.length) (by positivity)
      _ = ε * OPT := by ring
  -- Take the supremum over matchings.
  set E := expectedAlgValue (appEMeasAlg ε hε n actionOf) input
  have hsup : OPT ≤ (E + ε * OPT) / appEGamma := by
    refine csSup_le ⟨matchingWeight input ∅, ∅, ⟨fun _ _ _ h => by simp at h,
      fun _ _ _ h => by simp at h⟩, rfl⟩ ?_
    rintro w ⟨M, hM, rfl⟩
    rw [le_div_iff₀ hγ, mul_comm]
    have := hM_bound M hM
    linarith
  rw [le_div_iff₀ hγ] at hsup
  linarith

end UL.Proof_clm_e_poly_time.Ratio
