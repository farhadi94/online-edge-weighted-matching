import UL.Proof.clm_c_pos_mass.H1

set_option autoImplicit false

namespace UL.Proof_clm_c_pos_mass

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Distinct coordinates of independent `Uniform[0, 1]` random variables are a.s. unequal. -/
lemma ae_ne_of_uniform {n' : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (θ : Fin (n' + 1) → Ω → ℝ)
    (hmeas : ∀ k, Measurable (θ k)) (hind : iIndepFun θ P)
    (hunif : ∀ k, pdf.IsUniform (θ k) (Set.Icc (0 : ℝ) 1) P)
    {k l : Fin (n' + 1)} (hkl : k ≠ l) :
    P {ω | θ k ω = θ l ω} = 0 := by
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hmap : Measure.map (fun ω => (θ k ω, θ l ω)) P =
      (Measure.map (θ k) P).prod (Measure.map (θ l) P) :=
    (indepFun_iff_map_prod_eq_prod_map_map (hmeas k).aemeasurable
      (hmeas l).aemeasurable).mp (hind.indepFun hkl)
  have hmap_l : ∀ x : ℝ, (Measure.map (θ l) P) {x} = 0 := by
    intro x
    rw [Measure.map_apply (hmeas l) (measurableSet_singleton x)]
    have hvol : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
    rw [(hunif l).measure_preimage (by simp [hvol]) (by simp [hvol]) (measurableSet_singleton x)]
    have h0 : volume (Set.Icc (0 : ℝ) 1 ∩ {x}) = 0 :=
      measure_mono_null Set.inter_subset_right Real.volume_singleton
    simp [h0]
  have hpre : {ω | θ k ω = θ l ω} =
      (fun ω => (θ k ω, θ l ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
  rw [hpre, ← Measure.map_apply ((hmeas k).prodMk (hmeas l)) hdiag, hmap,
    Measure.prod_apply hdiag]
  simp [hmap_l]

/-- The tie event `{ω | ¬ Injective (fun k => θ k ω)}` is measurable and has measure zero. -/
lemma tieEvent_null {n' : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (θ : Fin (n' + 1) → Ω → ℝ)
    (hmeas : ∀ k, Measurable (θ k)) (hind : iIndepFun θ P)
    (hunif : ∀ k, pdf.IsUniform (θ k) (Set.Icc (0 : ℝ) 1) P) :
    MeasurableSet {ω | ¬ Function.Injective (fun k => θ k ω)} ∧
      P {ω | ¬ Function.Injective (fun k => θ k ω)} = 0 := by
  have heq : {ω | ¬ Function.Injective (fun k => θ k ω)} =
      ⋃ k : Fin (n' + 1), ⋃ l : Fin (n' + 1), ⋃ (_ : k ≠ l), {ω | θ k ω = θ l ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Function.Injective, not_forall, Set.mem_iUnion, exists_prop]
    tauto
  have hpair_meas : ∀ k l : Fin (n' + 1), MeasurableSet {ω | θ k ω = θ l ω} := fun k l =>
    measurableSet_eq_fun (hmeas k) (hmeas l)
  rw [heq]
  refine ⟨?_, ?_⟩
  · exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun l =>
      MeasurableSet.iUnion fun _ => hpair_meas k l
  · exact measure_iUnion_null fun k => measure_iUnion_null fun l =>
      measure_iUnion_null fun hkl => ae_ne_of_uniform P θ hmeas hind hunif hkl

/-- When `f` is injective, coordinate `k` has strictly fewer predecessors equal to `jIdx.val` iff
`k = Tuple.sort f jIdx`. -/
lemma rank_eq_iff_eq_sort {n' : ℕ} {f : Fin (n' + 1) → ℝ} (hf : Function.Injective f)
    (jIdx k : Fin (n' + 1)) :
    (Finset.univ.filter fun l : Fin (n' + 1) => f l < f k).card = jIdx.val ↔
      k = Tuple.sort f jIdx := by
  have hinj : Function.Injective (f ∘ Tuple.sort f) := hf.comp (Tuple.sort f).injective
  have hstrict : StrictMono (f ∘ Tuple.sort f) :=
    (Tuple.monotone_sort f).strictMono_of_injective hinj
  let r : Fin (n' + 1) := (Tuple.sort f).symm k
  have hk : k = Tuple.sort f r := ((Tuple.sort f).apply_symm_apply k).symm
  have hcard :
      (Finset.univ.filter fun l : Fin (n' + 1) => f l < f k).card = (Finset.Iio r).card := by
    refine Finset.card_nbij' (fun l => (Tuple.sort f).symm l) (fun r' => Tuple.sort f r')
      ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_coe, Finset.mem_filter] at hl
      rw [Finset.mem_coe, Finset.mem_Iio, ← hstrict.lt_iff_lt]
      change f (Tuple.sort f ((Tuple.sort f).symm l)) < f (Tuple.sort f r)
      rw [(Tuple.sort f).apply_symm_apply l, ← hk]
      exact hl.2
    · intro r' hr'
      rw [Finset.mem_coe, Finset.mem_Iio] at hr'
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hlt : f (Tuple.sort f r') < f (Tuple.sort f r) := hstrict hr'
      rwa [← hk] at hlt
    · intro l _; simp
    · intro r' _; simp
  rw [hcard, Fin.card_Iio]
  constructor
  · intro hval
    have hrj : r = jIdx := Fin.ext hval
    rw [hk, hrj]
  · intro hsort
    have hrj : r = jIdx := (Tuple.sort f).symm_apply_eq.mpr hsort
    rw [hrj]

/-- The number of elements in `Fin (n' + 1)` strictly smaller than `f 0` equals the number of
rivals `i : Fin n'` with `f (Fin.succ i) < f 0`. -/
lemma rank_zero_eq_pred_count {n' : ℕ} (f : Fin (n' + 1) → ℝ) :
    (Finset.univ.filter fun l : Fin (n' + 1) => f l < f 0).card =
      (Finset.univ.filter fun i : Fin n' => f (Fin.succ i) < f 0).card := by
  symm
  refine Finset.card_bij (fun i _ => Fin.succ i) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, hi.2⟩
  · intro i₁ _ i₂ _ h
    exact Fin.succ_injective _ h
  · intro l hl
    rw [Finset.mem_filter] at hl
    have hne : l ≠ 0 := by
      intro h0
      rw [h0] at hl
      exact lt_irrefl _ hl.2
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hne
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩
    simpa [hi] using hl.2

private lemma piCongrLeft_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (k : Fin n) :
    MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm v k = v (σ k) := by
  rw [MeasurableEquiv.coe_piCongrLeft]
  conv_lhs => rw [← σ.symm_apply_apply k]
  simpa using Equiv.piCongrLeft_apply_apply (fun _ : Fin n => ℝ) σ.symm v (σ k)

/-- Exchangeability of independent `Uniform[0, 1]` random variables under coordinate
permutations. -/
lemma exchangeable {n' : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (θ : Fin (n' + 1) → Ω → ℝ)
    (hmeas : ∀ k, Measurable (θ k)) (hind : iIndepFun θ P)
    (hunif : ∀ k, pdf.IsUniform (θ k) (Set.Icc (0 : ℝ) 1) P)
    (σ : Equiv.Perm (Fin (n' + 1))) :
    Measure.map (fun ω k => θ (σ k) ω) P = Measure.map (fun ω k => θ k ω) P := by
  let μ0 : Measure ℝ := ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 1)
  have hmap_k : ∀ k, Measure.map (θ k) P = μ0 := fun k => hunif k
  haveI : IsProbabilityMeasure μ0 := by
    rw [← hmap_k 0]
    exact Measure.isProbabilityMeasure_map (hmeas 0).aemeasurable
  have hpi : Measure.map (fun ω k => θ k ω) P = Measure.pi (fun _ => μ0) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun k => (hmeas k).aemeasurable)).mp hind]
    have hfun : (fun k => Measure.map (θ k) P) = fun _ => μ0 := funext hmap_k
    rw [hfun]
  have hcomp : (fun ω k => θ (σ k) ω) =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (n' + 1) => ℝ) σ.symm) ∘
        (fun ω k => θ k ω) := by
    ext ω k
    exact (piCongrLeft_symm_apply σ (fun i => θ i ω) k).symm
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.piCongrLeft _ σ.symm).measurable
    (measurable_pi_lambda _ hmeas), hpi]
  exact Measure.pi_map_piCongrLeft σ.symm (fun _ => μ0)

private lemma measurableSet_rankEvent {n' : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (θ : Fin (n' + 1) → Ω → ℝ) (hmeas : ∀ k, Measurable (θ k))
    (j : ℕ) (k : Fin (n' + 1)) :
    MeasurableSet {ω | (Finset.univ.filter fun l : Fin (n' + 1) => θ l ω < θ k ω).card = j} := by
  have heq :
      {ω | (Finset.univ.filter fun l : Fin (n' + 1) => θ l ω < θ k ω).card = j} =
        {ω | j ≤ (Finset.univ.filter fun l : Fin (n' + 1) => θ l ω < θ k ω).card} \
        {ω | j + 1 ≤ (Finset.univ.filter fun l : Fin (n' + 1) => θ l ω < θ k ω).card} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_diff]
    omega
  rw [heq]
  exact (measurableSet_le_card_filter (fun l ω => θ l ω < θ k ω)
    (fun l => measurableSet_lt (hmeas l) (hmeas k)) j).diff
    (measurableSet_le_card_filter (fun l ω => θ l ω < θ k ω)
      (fun l => measurableSet_lt (hmeas l) (hmeas k)) (j + 1))

/-- By exchangeability, the joint probability that coordinate `k` has rank `j` and `θ k ∈ S` is
independent of `k`. -/
lemma prob_rank_inter_eq_zero {n' : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (θ : Fin (n' + 1) → Ω → ℝ)
    (hmeas : ∀ k, Measurable (θ k)) (hind : iIndepFun θ P)
    (hunif : ∀ k, pdf.IsUniform (θ k) (Set.Icc (0 : ℝ) 1) P)
    (j : ℕ) (k : Fin (n' + 1)) {S : Set ℝ} (hS : MeasurableSet S) :
    P ({ω | (Finset.univ.filter fun l : Fin (n' + 1) => θ l ω < θ k ω).card = j} ∩
        θ k ⁻¹' S) =
      P ({ω | (Finset.univ.filter fun l : Fin (n' + 1) => θ l ω < θ 0 ω).card = j} ∩
        θ 0 ⁻¹' S) := by
  let T : Set (Fin (n' + 1) → ℝ) :=
    {v | (Finset.univ.filter fun l : Fin (n' + 1) => v l < v 0).card = j} ∩
      (Function.eval 0) ⁻¹' S
  have hT_meas : MeasurableSet T :=
    (measurableSet_rankEvent (fun l v => v l) (fun l => measurable_pi_apply l) j 0).inter
      ((measurable_pi_apply 0) hS)
  let σ : Equiv.Perm (Fin (n' + 1)) := Equiv.swap 0 k
  have hpre0 : (fun ω i => θ i ω) ⁻¹' T =
      {ω | (Finset.univ.filter fun l : Fin (n' + 1) => θ l ω < θ 0 ω).card = j} ∩
        θ 0 ⁻¹' S := rfl
  have hprek : (fun ω i => θ (σ i) ω) ⁻¹' T =
      {ω | (Finset.univ.filter fun l : Fin (n' + 1) => θ l ω < θ k ω).card = j} ∩
        θ k ⁻¹' S := by
    have hcard_eq : ∀ ω : Ω,
        (Finset.univ.filter fun l : Fin (n' + 1) => θ (Equiv.swap 0 k l) ω < θ k ω).card =
          (Finset.univ.filter fun l : Fin (n' + 1) => θ l ω < θ k ω).card := by
      intro ω
      refine Finset.card_nbij' (Equiv.swap 0 k) (Equiv.swap 0 k) ?_ ?_ ?_ ?_
      · intro l hl
        rw [Finset.mem_coe, Finset.mem_filter] at hl ⊢
        exact ⟨Finset.mem_univ _, hl.2⟩
      · intro l hl
        rw [Finset.mem_coe, Finset.mem_filter] at hl ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa using hl.2
      · intro l _; simp
      · intro l _; simp
    ext ω
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq, T, Function.eval,
      σ, Equiv.swap_apply_left, hcard_eq]
  rw [← hprek, ← hpre0]
  rw [← Measure.map_apply (measurable_pi_lambda _ fun i => hmeas (σ i)) hT_meas,
    ← Measure.map_apply (measurable_pi_lambda _ hmeas) hT_meas,
    exchangeable P θ hmeas hind hunif σ]

/-- Master partition identity: `P(orderStat ∈ S) = (n' + 1) * P(predEvent ∩ {θ 0 ∈ S})`. -/
lemma prob_orderStat_preimage_eq {nRivals j : ℕ} (hj : j ≤ nRivals)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Fin (nRivals + 1) → Ω → ℝ)
    (hmeas : ∀ k : Fin (nRivals + 1), Measurable (θ k))
    (hind : iIndepFun θ P)
    (hunif : ∀ k : Fin (nRivals + 1), pdf.IsUniform (θ k) (Set.Icc (0 : ℝ) 1) P)
    {S : Set ℝ} (hS : MeasurableSet S) :
    let predEvent : Set Ω :=
      {ω | (Finset.univ.filter fun i : Fin nRivals => θ (Fin.succ i) ω < θ 0 ω).card = j}
    let jIdx : Fin (nRivals + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    let orderStat : Ω → ℝ := fun ω => (fun k => θ k ω) (Tuple.sort (fun k => θ k ω) jIdx)
    P (orderStat ⁻¹' S) = ((nRivals + 1 : ℕ) : ℝ≥0∞) * P (predEvent ∩ θ 0 ⁻¹' S) := by
  intro predEvent jIdx orderStat
  let tie : Set Ω := {ω | ¬ Function.Injective (fun k => θ k ω)}
  obtain ⟨htie_meas, htie_null⟩ := tieEvent_null P θ hmeas hind hunif
  let rankEv : Fin (nRivals + 1) → Set Ω := fun k =>
    {ω | (Finset.univ.filter fun l : Fin (nRivals + 1) => θ l ω < θ k ω).card = j}
  have hord_meas : Measurable orderStat := measurable_orderStat θ hmeas jIdx
  let piece : Fin (nRivals + 1) → Set Ω := fun k => (rankEv k ∩ θ k ⁻¹' S) \ tie
  have hpiece_meas : ∀ k, MeasurableSet (piece k) := fun k =>
    ((measurableSet_rankEvent θ hmeas j k).inter (hmeas k hS)).diff htie_meas
  have hpart : (orderStat ⁻¹' S) \ tie = ⋃ k : Fin (nRivals + 1), piece k := by
    ext ω
    simp only [Set.mem_diff, Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, piece, rankEv]
    constructor
    · rintro ⟨hordS, hnot_tie⟩
      have hinj : Function.Injective (fun l => θ l ω) := by
        simpa [tie] using hnot_tie
      let k := Tuple.sort (fun l => θ l ω) jIdx
      refine ⟨k, ⟨?_, ?_⟩, hnot_tie⟩
      · exact (rank_eq_iff_eq_sort hinj jIdx k).mpr rfl
      · simpa [orderStat, k] using hordS
    · rintro ⟨k, ⟨hk_rank, hkS⟩, hnot_tie⟩
      have hinj : Function.Injective (fun l => θ l ω) := by
        simpa [tie] using hnot_tie
      have hsort : k = Tuple.sort (fun l => θ l ω) jIdx :=
        (rank_eq_iff_eq_sort hinj jIdx k).mp hk_rank
      refine ⟨?_, hnot_tie⟩
      simpa [orderStat, ← hsort] using hkS
  have hdisj : Pairwise (fun k₁ k₂ => Disjoint (piece k₁) (piece k₂)) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    apply hne
    have hinj : Function.Injective (fun l => θ l ω) := by
      simpa [tie] using h₁.2
    have hk₁ := (rank_eq_iff_eq_sort hinj jIdx k₁).mp h₁.1.1
    have hk₂ := (rank_eq_iff_eq_sort hinj jIdx k₂).mp h₂.1.1
    exact hk₁.trans hk₂.symm
  have hdiff_ord : P (orderStat ⁻¹' S) = P ((orderStat ⁻¹' S) \ tie) :=
    (measure_diff_null htie_null).symm
  have hdiff_piece : ∀ k, P (piece k) = P (rankEv k ∩ θ k ⁻¹' S) := fun k =>
    measure_diff_null htie_null
  have hpred_eq :
      predEvent = {ω | (Finset.univ.filter fun l : Fin (nRivals + 1) => θ l ω < θ 0 ω).card = j} := by
    ext ω
    simp only [predEvent, Set.mem_setOf_eq]
    rw [rank_zero_eq_pred_count]
  rw [hdiff_ord, hpart, measure_iUnion hdisj hpiece_meas, tsum_fintype]
  simp_rw [hdiff_piece]
  dsimp only [rankEv]
  simp_rw [prob_rank_inter_eq_zero P θ hmeas hind hunif j _ hS]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hpred_eq]

/-- `predEvent` is measurable. -/
lemma measurableSet_predEvent {nRivals j : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (θ : Fin (nRivals + 1) → Ω → ℝ) (hmeas : ∀ k : Fin (nRivals + 1), Measurable (θ k)) :
    MeasurableSet
      {ω | (Finset.univ.filter fun i : Fin nRivals => θ (Fin.succ i) ω < θ 0 ω).card = j} := by
  have heq :
      {ω | (Finset.univ.filter fun i : Fin nRivals => θ (Fin.succ i) ω < θ 0 ω).card = j} =
        {ω | (Finset.univ.filter fun l : Fin (nRivals + 1) => θ l ω < θ 0 ω).card = j} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    rw [rank_zero_eq_pred_count]
  rw [heq]
  exact measurableSet_rankEvent θ hmeas j 0

/-- Every rank `j ∈ {0, ..., n'}` has probability `1 / (n' + 1)` (Conjunct 4 of Claim C.3). -/
theorem prob_predEvent {nRivals j : ℕ} (hj : j ≤ nRivals)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Fin (nRivals + 1) → Ω → ℝ)
    (hmeas : ∀ k : Fin (nRivals + 1), Measurable (θ k))
    (hind : iIndepFun θ P)
    (hunif : ∀ k : Fin (nRivals + 1), pdf.IsUniform (θ k) (Set.Icc (0 : ℝ) 1) P) :
    let predEvent : Set Ω :=
      {ω | (Finset.univ.filter fun i : Fin nRivals => θ (Fin.succ i) ω < θ 0 ω).card = j}
    P.real predEvent = 1 / ((nRivals : ℝ) + 1) := by
  intro predEvent
  have h := prob_orderStat_preimage_eq hj P θ hmeas hind hunif MeasurableSet.univ
  simp only [Set.preimage_univ, measure_univ, Set.inter_univ] at h
  have hn_pos : (0 : ℝ) < (nRivals : ℝ) + 1 := by positivity
  have hreal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
  rw [measureReal_def]
  push_cast at hreal
  rw [mul_comm] at hreal
  exact eq_div_of_mul_eq hn_pos.ne' hreal.symm

/-- Conditional on having `j` predecessors, the law of `θ 0` equals the law of the `(j + 1)`-st
order statistic (Conjunct 1 of Claim C.3). -/
theorem map_cond_predEvent_eq_map_orderStat {nRivals j : ℕ} (hj : j ≤ nRivals)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Fin (nRivals + 1) → Ω → ℝ)
    (hmeas : ∀ k : Fin (nRivals + 1), Measurable (θ k))
    (hind : iIndepFun θ P)
    (hunif : ∀ k : Fin (nRivals + 1), pdf.IsUniform (θ k) (Set.Icc (0 : ℝ) 1) P) :
    let predEvent : Set Ω :=
      {ω | (Finset.univ.filter fun i : Fin nRivals => θ (Fin.succ i) ω < θ 0 ω).card = j}
    let jIdx : Fin (nRivals + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    let orderStat : Ω → ℝ := fun ω => (fun k => θ k ω) (Tuple.sort (fun k => θ k ω) jIdx)
    Measure.map (θ 0) (P[|predEvent]) = Measure.map orderStat P := by
  intro predEvent jIdx orderStat
  have hpred_meas : MeasurableSet predEvent := measurableSet_predEvent θ hmeas
  have hord_meas : Measurable orderStat := measurable_orderStat θ hmeas jIdx
  have h1 := prob_orderStat_preimage_eq hj P θ hmeas hind hunif MeasurableSet.univ
  simp only [Set.preimage_univ, measure_univ, Set.inter_univ] at h1
  have hn_ne0 : ((nRivals + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hn_netop : ((nRivals + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hpred_val : P predEvent = (((nRivals + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
    have hmul : ((nRivals + 1 : ℕ) : ℝ≥0∞) * P predEvent = 1 := h1.symm
    calc
      P predEvent = (((nRivals + 1 : ℕ) : ℝ≥0∞))⁻¹ * (((nRivals + 1 : ℕ) : ℝ≥0∞) * P predEvent) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hn_ne0 hn_netop, one_mul]
      _ = (((nRivals + 1 : ℕ) : ℝ≥0∞))⁻¹ := by rw [hmul, mul_one]
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply (hmeas 0) hS, Measure.map_apply hord_meas hS,
    ProbabilityTheory.cond_apply hpred_meas, hpred_val, inv_inv]
  exact (prob_orderStat_preimage_eq hj P θ hmeas hind hunif hS).symm

end UL.Proof_clm_c_pos_mass
