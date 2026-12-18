import UL.Stmt.clm_c_pos_mass

set_option autoImplicit false

namespace UL.Proof_clm_c_pos_mass

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Upper-tail characterization of the `(j + 1)`-st order statistic: `X_{(j+1)} ≤ b` iff at least
`j + 1` coordinates are `≤ b`. -/
lemma orderStat_le_iff {n' : ℕ} (f : Fin (n' + 1) → ℝ) (jIdx : Fin (n' + 1)) (b : ℝ) :
    f (Tuple.sort f jIdx) ≤ b ↔
      jIdx.val + 1 ≤ (Finset.univ.filter fun k : Fin (n' + 1) => f k ≤ b).card := by
  have h1 := Tuple.lt_card_le_iff_apply_le_of_monotone (f ∘ Tuple.sort f) b
    (Tuple.monotone_sort f) jIdx
  have hcard : Fintype.card {i // (f ∘ Tuple.sort f) i ≤ b} =
      (Finset.univ.filter fun k : Fin (n' + 1) => f k ≤ b).card := by
    rw [← Fintype.card_coe (Finset.univ.filter fun k : Fin (n' + 1) => f k ≤ b)]
    refine Fintype.card_congr
      { toFun := fun i => ⟨Tuple.sort f i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
        invFun := fun k => ⟨(Tuple.sort f).symm k.1, by
          simpa [Function.comp_def] using (Finset.mem_filter.mp k.2).2⟩
        left_inv := fun i => Subtype.ext ((Tuple.sort f).symm_apply_apply i.1)
        right_inv := fun k => Subtype.ext ((Tuple.sort f).apply_symm_apply k.1) }
  rw [hcard] at h1
  simpa [Nat.succ_le_iff] using h1.symm

/-- Lower-tail characterization of the `(j + 1)`-st order statistic: `a ≤ X_{(j+1)}` iff at least
`n' + 1 - j` coordinates are `≥ a`. -/
lemma le_orderStat_iff {n' : ℕ} (f : Fin (n' + 1) → ℝ) (jIdx : Fin (n' + 1)) (a : ℝ) :
    a ≤ f (Tuple.sort f jIdx) ↔
      n' + 1 - jIdx.val ≤ (Finset.univ.filter fun k : Fin (n' + 1) => a ≤ f k).card := by
  have hcard_eq : (Finset.univ.filter fun k : Fin (n' + 1) => a ≤ f k).card =
      (Finset.univ.filter fun r : Fin (n' + 1) => a ≤ f (Tuple.sort f r)).card := by
    refine Finset.card_nbij' (fun k => (Tuple.sort f).symm k) (fun r => Tuple.sort f r)
      ?_ ?_ ?_ ?_
    · intro k hk; simp_all
    · intro r hr; simp_all
    · intro k _; simp
    · intro r _; simp
  rw [hcard_eq]
  have hmono : Monotone (f ∘ Tuple.sort f) := Tuple.monotone_sort f
  constructor
  · intro ha
    have hsub : Finset.Ici jIdx ⊆
        Finset.univ.filter fun r : Fin (n' + 1) => a ≤ f (Tuple.sort f r) := by
      intro r hr
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ha.trans (hmono (Finset.mem_Ici.mp hr))⟩
    have hle := Finset.card_le_card hsub
    have hic : (Finset.Ici jIdx).card = n' + 1 - jIdx.val := by
      rw [Fin.card_Ici]
    omega
  · intro hcard
    by_contra! hlt
    have hsub :
        (Finset.univ.filter fun r : Fin (n' + 1) => a ≤ f (Tuple.sort f r)) ⊆ Finset.Ioi jIdx := by
      intro r hr
      rw [Finset.mem_filter] at hr
      rw [Finset.mem_Ioi]
      by_contra! hle
      exact absurd (hr.2.trans (hmono hle)) (not_le.mpr hlt)
    have hle := Finset.card_le_card hsub
    have hioi : (Finset.Ioi jIdx).card = n' - jIdx.val := by
      rw [Fin.card_Ioi]
      omega
    omega

/-- Measurability of `{ω | m ≤ #{k | p k ω}}` when each `{ω | p k ω}` is measurable. -/
lemma measurableSet_le_card_filter {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (p : Fin N → Ω → Prop) [∀ k ω, Decidable (p k ω)]
    (hp : ∀ k, MeasurableSet {ω | p k ω}) (m : ℕ) :
    MeasurableSet {ω | m ≤ (Finset.univ.filter fun k : Fin N => p k ω).card} := by
  have heq : {ω | m ≤ (Finset.univ.filter fun k : Fin N => p k ω).card} =
      ⋃ s : Finset (Fin N), ⋃ (_ : m ≤ s.card), ⋂ k ∈ s, {ω | p k ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop]
    constructor
    · intro hm
      refine ⟨Finset.univ.filter fun k => p k ω, hm, fun k hk => (Finset.mem_filter.mp hk).2⟩
    · rintro ⟨s, hm, hs⟩
      refine hm.trans (Finset.card_le_card fun k hk => ?_)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs k hk⟩
  rw [heq]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => hp k

/-- The `(j + 1)`-st order statistic of measurable coordinates is measurable. -/
lemma measurable_orderStat {n' : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (θ : Fin (n' + 1) → Ω → ℝ) (hmeas : ∀ k, Measurable (θ k)) (jIdx : Fin (n' + 1)) :
    Measurable (fun ω => θ (Tuple.sort (fun k => θ k ω) jIdx) ω) := by
  refine measurable_of_Iic fun b => ?_
  have hpre :
      (fun ω => θ (Tuple.sort (fun k => θ k ω) jIdx) ω) ⁻¹' Set.Iic b =
        {ω | jIdx.val + 1 ≤ (Finset.univ.filter fun k : Fin (n' + 1) => θ k ω ≤ b).card} := by
    ext ω
    simpa [Set.mem_preimage, Set.mem_Iic] using
      orderStat_le_iff (fun k => θ k ω) jIdx b
  rw [hpre]
  exact measurableSet_le_card_filter (fun k ω => θ k ω ≤ b)
    (fun k => hmeas k measurableSet_Iic) (jIdx.val + 1)

/-- For a `Uniform[0, 1]` random variable and `0 ≤ b ≤ 1`, `ℙ(X ≤ b) = b`. -/
lemma uniform_Iic_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (hunif : pdf.IsUniform X (Set.Icc (0 : ℝ) 1) P)
    (bNN : ℝ≥0) (hb1 : bNN ≤ 1) :
    P (X ⁻¹' Set.Iic (bNN : ℝ)) = (bNN : ℝ≥0∞) := by
  have hvol : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  rw [hunif.measure_preimage (by simp [hvol]) (by simp [hvol]) measurableSet_Iic, hvol, div_one]
  have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Iic (bNN : ℝ) = Set.Icc 0 (bNN : ℝ) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hb1⟩, h.2⟩⟩
  rw [hinter, Real.volume_Icc, sub_zero]
  exact ENNReal.ofReal_coe_nnreal

/-- For a `Uniform[0, 1]` random variable and `0 ≤ a ≤ 1`, `ℙ(a ≤ X) = 1 - a`. -/
lemma uniform_Ici_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (hunif : pdf.IsUniform X (Set.Icc (0 : ℝ) 1) P)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (p : ℝ≥0) (hp : (p : ℝ) = 1 - a) :
    P (X ⁻¹' Set.Ici a) = (p : ℝ≥0∞) := by
  have hvol : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  rw [hunif.measure_preimage (by simp [hvol]) (by simp [hvol]) measurableSet_Ici, hvol, div_one]
  have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Ici a = Set.Icc a 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ha0.trans h.1, h.2⟩, h.1⟩⟩
  rw [hinter, Real.volume_Icc, ← hp]
  exact ENNReal.ofReal_coe_nnreal

/-- The number of independent coordinates landing in `A` has law `PMF.binomial p hp N`. -/
lemma map_count_eq_binomial {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Fin N → Ω → ℝ) (hmeas : ∀ k, Measurable (θ k)) (hind : iIndepFun θ P)
    {A : Set ℝ} (hA : MeasurableSet A) (p : ℝ≥0) (hp : p ≤ 1)
    (hprob : ∀ k : Fin N, P (θ k ⁻¹' A) = (p : ℝ≥0∞))
    [∀ k ω, Decidable (θ k ω ∈ A)] :
    Measure.map
        (fun ω =>
          (⟨(Finset.univ.filter fun k : Fin N => θ k ω ∈ A).card,
            Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩ : Fin (N + 1)))
        P =
      (PMF.binomial p hp N).toMeasure := by
  let countFin : Ω → Fin (N + 1) := fun ω =>
    ⟨(Finset.univ.filter fun k : Fin N => θ k ω ∈ A).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩
  let exactEvent : Finset (Fin N) → Set Ω := fun s =>
    ⋂ k : Fin N, θ k ⁻¹' (if k ∈ s then A else Aᶜ)
  have hexact_meas : ∀ s : Finset (Fin N), MeasurableSet (exactEvent s) := fun s =>
    MeasurableSet.iInter fun k => hmeas k (by split_ifs; exact hA; exact hA.compl)
  have hexact_iff : ∀ (s : Finset (Fin N)) (ω : Ω),
      ω ∈ exactEvent s ↔ Finset.univ.filter (fun k : Fin N => θ k ω ∈ A) = s := by
    intro s ω
    simp only [exactEvent, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro h
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hk := h k
      by_cases hks : k ∈ s
      · simp only [hks, ↓reduceIte] at hk
        exact ⟨fun _ => hks, fun _ => hk⟩
      · simp only [hks, ↓reduceIte, Set.mem_compl_iff] at hk
        exact ⟨fun hmem => absurd hmem hk, fun hmem => absurd hmem hks⟩
    · intro h k
      rw [← h]
      by_cases hk : θ k ω ∈ A
      · have hmem : k ∈ Finset.univ.filter (fun k : Fin N => θ k ω ∈ A) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
        simp [hmem, hk]
      · have hnmem : k ∉ Finset.univ.filter (fun k : Fin N => θ k ω ∈ A) := by
          simp [hk]
        simp [hnmem, hk]
  have hpre_eq : ∀ r : Fin (N + 1),
      countFin ⁻¹' {r} = ⋃ s ∈ Finset.powersetCard (r : ℕ) (Finset.univ : Finset (Fin N)),
        exactEvent s := by
    intro r
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, countFin, Fin.ext_iff]
    constructor
    · intro h
      refine ⟨Finset.univ.filter (fun k : Fin N => θ k ω ∈ A), h, ?_⟩
      exact (hexact_iff _ ω).mpr rfl
    · rintro ⟨s, hcard, hs⟩
      rw [(hexact_iff s ω).mp hs, hcard]
  have hcount_meas : Measurable countFin := by
    intro S _
    have hpre : countFin ⁻¹' S = ⋃ r : Fin (N + 1), ⋃ (_ : r ∈ S), countFin ⁻¹' {r} := by
      ext ω; simp
    rw [hpre]
    refine MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => ?_
    rw [hpre_eq r]
    exact Finset.measurableSet_biUnion _ fun s _ => hexact_meas s
  refine Measure.ext_of_singleton fun r => ?_
  rw [Measure.map_apply hcount_meas (measurableSet_singleton r), hpre_eq r,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton r)]
  have hdisj :
      (Finset.powersetCard (r : ℕ) (Finset.univ : Finset (Fin N)) : Set (Finset (Fin N))).PairwiseDisjoint
        exactEvent := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    apply hne
    rw [← (hexact_iff s₁ ω).mp h₁, (hexact_iff s₂ ω).mp h₂]
  rw [measure_biUnion_finset hdisj fun s _ => hexact_meas s]
  have hexact_prob : ∀ s ∈ Finset.powersetCard (r : ℕ) (Finset.univ : Finset (Fin N)),
      P (exactEvent s) =
        (p : ℝ≥0∞) ^ (r : ℕ) * ((1 - p : ℝ≥0) : ℝ≥0∞) ^ (N - (r : ℕ)) := by
    intro s hs
    have hcard : s.card = (r : ℕ) := (Finset.mem_powersetCard.mp hs).2
    have hind_s : P (exactEvent s) =
        ∏ k : Fin N, P (θ k ⁻¹' (if k ∈ s then A else Aᶜ)) := by
      refine hind.meas_iInter fun k => ⟨if k ∈ s then A else Aᶜ, ?_, rfl⟩
      split_ifs; exact hA; exact hA.compl
    rw [hind_s]
    have hterm : ∀ k : Fin N,
        P (θ k ⁻¹' (if k ∈ s then A else Aᶜ)) =
          if k ∈ s then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞) := by
      intro k
      by_cases hks : k ∈ s
      · simp [hks, hprob k]
      · simp only [hks, ↓reduceIte, Set.preimage_compl]
        rw [measure_compl (hmeas k hA) (measure_ne_top P _), measure_univ, hprob k]
        rw [ENNReal.coe_sub, ENNReal.coe_one]
    simp_rw [hterm]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hfilt1 : Finset.univ.filter (fun k : Fin N => k ∈ s) = s := by
      ext k; simp
    have hfilt2 : Finset.univ.filter (fun k : Fin N => k ∉ s) = sᶜ := by
      ext k; simp
    rw [hfilt1, hfilt2, hcard, Finset.card_compl, Fintype.card_fin, hcard]
  rw [Finset.sum_congr rfl hexact_prob, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, PMF.binomial_apply]
  simp only [Fin.val_last, ENNReal.coe_sub, ENNReal.coe_one, ENNReal.coe_natCast]
  ring

/-- Tail probability of the count of independent events equals the `PMF.binomial` tail probability. -/
lemma prob_le_card_eq_binomial_tail {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Fin N → Ω → ℝ) (hmeas : ∀ k, Measurable (θ k)) (hind : iIndepFun θ P)
    {A : Set ℝ} (hA : MeasurableSet A) (p : ℝ≥0) (hp : p ≤ 1)
    (hprob : ∀ k : Fin N, P (θ k ⁻¹' A) = (p : ℝ≥0∞)) (m : ℕ)
    [∀ k ω, Decidable (θ k ω ∈ A)] :
    P.real {ω | m ≤ (Finset.univ.filter fun k : Fin N => θ k ω ∈ A).card} =
      (PMF.binomial p hp N).toMeasure.real {r : Fin (N + 1) | m ≤ (r : ℕ)} := by
  let countFin : Ω → Fin (N + 1) := fun ω =>
    ⟨(Finset.univ.filter fun k : Fin N => θ k ω ∈ A).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩
  have hmap := map_count_eq_binomial P θ hmeas hind hA p hp hprob
  have hcount_meas : Measurable countFin := by
    intro S _
    have hpre : countFin ⁻¹' S = ⋃ r : Fin (N + 1), ⋃ (_ : r ∈ S),
        {ω | (Finset.univ.filter fun k : Fin N => θ k ω ∈ A).card = (r : ℕ)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
      exact ⟨fun h => ⟨countFin ω, h, rfl⟩, fun ⟨r, hr, hcard⟩ => by
        have hfin : countFin ω = r := Fin.ext hcard
        rwa [hfin]⟩
    rw [hpre]
    refine MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => ?_
    have heq : {ω | (Finset.univ.filter fun k : Fin N => θ k ω ∈ A).card = (r : ℕ)} =
        {ω | (r : ℕ) ≤ (Finset.univ.filter fun k : Fin N => θ k ω ∈ A).card} \
        {ω | (r : ℕ) + 1 ≤ (Finset.univ.filter fun k : Fin N => θ k ω ∈ A).card} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_diff]
      omega
    rw [heq]
    exact (measurableSet_le_card_filter (fun k ω => θ k ω ∈ A)
      (fun k => hmeas k hA) (r : ℕ)).diff
      (measurableSet_le_card_filter (fun k ω => θ k ω ∈ A)
      (fun k => hmeas k hA) ((r : ℕ) + 1))
  have hpre_tail :
      countFin ⁻¹' {r : Fin (N + 1) | m ≤ (r : ℕ)} =
        {ω | m ≤ (Finset.univ.filter fun k : Fin N => θ k ω ∈ A).card} := by
    ext ω
    simp [countFin]
  rw [measureReal_def, measureReal_def, ← hpre_tail,
    ← Measure.map_apply hcount_meas (MeasurableSet.of_discrete), hmap]

/-- Exact probability that the `(j + 1)`-st order statistic lies in `[a, b]` (Conjunct 3 of
Claim C.3). -/
theorem prob_orderStat_Icc
    (nRivals j : ℕ) (hj : j ≤ nRivals)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Fin (nRivals + 1) → Ω → ℝ)
    (hmeas : ∀ k : Fin (nRivals + 1), Measurable (θ k))
    (hind : iIndepFun θ P)
    (hunif : ∀ k : Fin (nRivals + 1), pdf.IsUniform (θ k) (Set.Icc (0 : ℝ) 1) P) :
    let jIdx : Fin (nRivals + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    let orderStat : Ω → ℝ := fun ω => (fun k => θ k ω) (Tuple.sort (fun k => θ k ω) jIdx)
    let bNN : ℝ≥0 := ⟨b, le_trans ha hab⟩
    let hbNN : bNN ≤ 1 := hb
    let oneSubANN : ℝ≥0 := ⟨1 - a, sub_nonneg.mpr (le_trans hab hb)⟩
    let honeSubANN : oneSubANN ≤ 1 := sub_le_self 1 ha
    let tailProbB : ℝ :=
      (PMF.binomial bNN hbNN (nRivals + 1)).toMeasure.real {r : Fin (nRivals + 2) | j + 1 ≤ (r : ℕ)}
    let tailProbA : ℝ :=
      (PMF.binomial oneSubANN honeSubANN (nRivals + 1)).toMeasure.real
        {r : Fin (nRivals + 2) | nRivals + 1 - j ≤ (r : ℕ)}
    P.real {ω | orderStat ω ∈ Set.Icc a b} = tailProbB + tailProbA - 1 := by
  intro jIdx orderStat bNN hbNN oneSubANN honeSubANN tailProbB tailProbA
  let Eb : Set Ω := {ω | orderStat ω ≤ b}
  let Ea : Set Ω := {ω | a ≤ orderStat ω}
  have hord_meas : Measurable orderStat := measurable_orderStat θ hmeas jIdx
  have hEb_meas : MeasurableSet Eb := hord_meas measurableSet_Iic
  have hEa_meas : MeasurableSet Ea := hord_meas measurableSet_Ici
  have hunion : Eb ∪ Ea = Set.univ := by
    ext ω
    simp only [Set.mem_union, Set.mem_univ, iff_true, Eb, Ea, Set.mem_setOf_eq]
    exact le_total _ _ |>.imp id (fun h => hab.trans h)
  have hinter : Eb ∩ Ea = {ω | orderStat ω ∈ Set.Icc a b} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Icc, Eb, Ea]
    tauto
  have hie := measureReal_union_add_inter (μ := P) (s := Eb) (t := Ea) hEa_meas
  rw [hunion, hinter, measureReal_def, measure_univ, ENNReal.toReal_one] at hie
  have hEb_prob : P.real Eb = tailProbB := by
    have hEb_eq : Eb =
        {ω | j + 1 ≤ (Finset.univ.filter fun k : Fin (nRivals + 1) => θ k ω ∈ Set.Iic b).card} := by
      ext ω
      simpa [Eb, Set.mem_Iic, jIdx] using orderStat_le_iff (fun k => θ k ω) jIdx b
    rw [hEb_eq]
    exact prob_le_card_eq_binomial_tail P θ hmeas hind measurableSet_Iic bNN hbNN
      (fun k => uniform_Iic_prob P (θ k) (hunif k) bNN hbNN) (j + 1)
  have hEa_prob : P.real Ea = tailProbA := by
    have hEa_eq : Ea =
        {ω | nRivals + 1 - j ≤
          (Finset.univ.filter fun k : Fin (nRivals + 1) => θ k ω ∈ Set.Ici a).card} := by
      ext ω
      simpa [Ea, Set.mem_Ici, jIdx] using le_orderStat_iff (fun k => θ k ω) jIdx a
    rw [hEa_eq]
    exact prob_le_card_eq_binomial_tail P θ hmeas hind measurableSet_Ici oneSubANN honeSubANN
      (fun k => uniform_Ici_prob P (θ k) (hunif k) ha (le_trans hab hb) oneSubANN rfl)
      (nRivals + 1 - j)
  linarith

end UL.Proof_clm_c_pos_mass
