import Mathlib
import UL.Stmt.clm_b1_cuts
set_option autoImplicit false

namespace UL

namespace Proof_clm_b1_cuts

open MeasureTheory

instance instIsProbabilityMeasure_u01 : IsProbabilityMeasure ClmB1Cuts.u01 := by
  constructor
  rw [ClmB1Cuts.u01, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

lemma u01_Iio (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (ClmB1Cuts.u01 (Set.Iio θ)).toReal = θ := by
  rw [ClmB1Cuts.u01, Measure.restrict_apply measurableSet_Iio]
  have hcap : Set.Iio θ ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 θ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨hxθ, hx0, _⟩; exact ⟨hx0, hxθ⟩
    · rintro ⟨hx0, hxθ⟩; exact ⟨hxθ, hx0, hxθ.le.trans h1⟩
  rw [hcap, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr h0), sub_zero]

lemma u01_Ici (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (ClmB1Cuts.u01 (Set.Ici θ)).toReal = 1 - θ := by
  rw [ClmB1Cuts.u01, Measure.restrict_apply measurableSet_Ici]
  have hcap : Set.Ici θ ∩ Set.Icc (0 : ℝ) 1 = Set.Icc θ 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    constructor
    · rintro ⟨hxθ, _, hx1⟩; exact ⟨hxθ, hx1⟩
    · rintro ⟨hxθ, hx1⟩; exact ⟨hxθ, h0.trans hxθ, hx1⟩
  rw [hcap, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr h1)]

lemma u01_singleton (x : ℝ) : ClmB1Cuts.u01 {x} = 0 := by
  rw [ClmB1Cuts.u01, Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null Set.inter_subset_left (by simp)

lemma u01_compl_Icc : ClmB1Cuts.u01 (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [ClmB1Cuts.u01, Measure.restrict_apply measurableSet_Icc.compl]
  simp

lemma inner_subset_prob {n : ℕ} (S : Finset (Fin n)) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (Measure.pi (fun _ : Fin n => ClmB1Cuts.u01)).real
      {φ : Fin n → ℝ | ∀ r : Fin n, φ r < θ ↔ r ∈ S} =
      θ ^ S.card * (1 - θ) ^ (n - S.card) := by
  rw [Measure.real_def]
  have hset : {φ : Fin n → ℝ | ∀ r : Fin n, φ r < θ ↔ r ∈ S} =
      Set.pi Set.univ (fun r : Fin n => if r ∈ S then Set.Iio θ else Set.Ici θ) := by
    ext φ
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine forall_congr' fun r => ?_
    split_ifs with hr
    · simp [hr]
    · simp [hr, not_lt]
  rw [hset, Measure.pi_pi]
  rw [ENNReal.toReal_prod]
  have hprod : ∏ r : Fin n, (ClmB1Cuts.u01 (if r ∈ S then Set.Iio θ else Set.Ici θ)).toReal =
      (∏ r ∈ S, (ClmB1Cuts.u01 (Set.Iio θ)).toReal) *
      (∏ r ∈ Finset.univ \ S, (ClmB1Cuts.u01 (Set.Ici θ)).toReal) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun r hr => by rw [if_pos hr]
    · refine Finset.prod_congr rfl fun r hr => by rw [if_neg (Finset.mem_sdiff.mp hr).2]
  rw [hprod]
  simp only [Finset.prod_const, u01_Iio θ h0 h1, u01_Ici θ h0 h1, Finset.card_sdiff,
    Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

lemma inner_subset_extra_prob {n : ℕ} (S : Finset (Fin n)) (e : Bool)
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (Measure.pi (fun _ : Fin (n + 1) => ClmB1Cuts.u01)).real
      {φ : Fin (n + 1) → ℝ |
        (∀ r : Fin n, φ r.castSucc < θ ↔ r ∈ S) ∧ (φ (Fin.last n) < θ ↔ e = true)} =
      θ ^ (S.card + if e then 1 else 0) * (1 - θ) ^ (n - S.card + if e then 0 else 1) := by
  let S' : Finset (Fin (n + 1)) :=
    if e then insert (Fin.last n) (S.map Fin.castSuccEmb) else S.map Fin.castSuccEmb
  have hnot : Fin.last n ∉ S.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.ext_iff, Fin.val_last]
    rintro ⟨x, _, hx⟩
    exact x.isLt.ne hx
  have hS'_card : S'.card = S.card + if e then 1 else 0 := by
    cases e <;> simp [S', hnot, Finset.card_map]
  have hne : ∀ x : Fin n, x.castSucc ≠ Fin.last n := fun x => (Fin.castSucc_lt_last x).ne
  have hset : {φ : Fin (n + 1) → ℝ |
      (∀ r : Fin n, φ r.castSucc < θ ↔ r ∈ S) ∧ (φ (Fin.last n) < θ ↔ e = true)} =
      {φ : Fin (n + 1) → ℝ | ∀ k : Fin (n + 1), φ k < θ ↔ k ∈ S'} := by
    ext φ
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1', h2'⟩ k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · cases e <;> simp [S', h2', hnot]
      · cases e
        · simp [S', h1']
        · simp [S', hne j, h1']
    · intro h
      refine ⟨fun j => ?_, ?_⟩
      · have := h j.castSucc
        cases e
        · simpa [S'] using this
        · simpa [S', hne j] using this
      · have := h (Fin.last n)
        cases e <;> simpa [S', hnot] using this
  rw [hset, inner_subset_prob S' h0 h1, hS'_card]
  have hexp : n + 1 - (S.card + if e then 1 else 0) = n - S.card + if e then 0 else 1 := by
    have hle : S.card ≤ n := by simpa using S.card_le_univ
    cases e <;> simp <;> omega
  rw [hexp]

lemma integral_pow_mul_one_sub_pow (a b : ℝ) (k m : ℕ) :
    ∫ θ in a..b, θ ^ k * (1 - θ) ^ m = ClmB1Cuts.classPolyIntegral a b k m := by
  have hexp : (fun θ : ℝ => θ ^ k * (1 - θ) ^ m) =
      fun θ : ℝ => ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ j * (m.choose j : ℝ)) * θ ^ (k + j) := by
    ext θ
    have h1 : (1 - θ) ^ m = ∑ j ∈ Finset.range (m + 1), (-θ) ^ j * 1 ^ (m - j) * (m.choose j : ℝ) := by
      rw [show (1 - θ : ℝ) = -θ + 1 by ring, add_pow]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, neg_pow, pow_add]
    ring
  rw [hexp, intervalIntegral.integral_finset_sum]
  · unfold ClmB1Cuts.classPolyIntegral
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    ring
  · intro j _
    exact (continuous_const.mul (continuous_pow (k + j))).intervalIntegrable a b

lemma keyCutPoint_bounds (c : Fin 4) :
    0 ≤ keyCutPoint c.castSucc ∧ keyCutPoint c.castSucc < keyCutPoint c.succ ∧ keyCutPoint c.succ ≤ 1 := by
  fin_cases c <;> norm_num [keyCutPoint]

lemma keyClassOfKey_measurableSet (c : Fin 4) :
    MeasurableSet {θ : ℝ | keyClassOfKey θ = c} := by
  letI : MeasurableSpace KeyClass := ⊤
  have hm : Measurable keyClassOfKey := by
    unfold keyClassOfKey
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iio measurable_const
        (Measurable.ite measurableSet_Iio measurable_const measurable_const))
  have hc : MeasurableSet ({c} : Set KeyClass) := trivial
  exact hm hc

lemma keyClassOfKey_eq_iff_Icc (c : Fin 4) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hne : θ ≠ keyCutPoint c.succ) :
    keyClassOfKey θ = c ↔ θ ∈ Set.Icc (keyCutPoint c.castSucc) (keyCutPoint c.succ) := by
  fin_cases c <;> dsimp [keyClassOfKey, keyCutPoint] at hne ⊢ <;>
    constructor <;> intro h
  · split_ifs at h with hlt
    · exact ⟨h0, hlt.le⟩
    · simp_all
    · simp_all
    · simp_all
  · split_ifs with hlt
    · rfl
    all_goals exact absurd (le_antisymm h.2 (not_lt.mp hlt)) hne
  · split_ifs at h with hlt1 hlt2
    · simp_all
    · exact ⟨not_lt.mp hlt1, hlt2.le⟩
    · simp_all
    · simp_all
  · split_ifs with hlt1 hlt2
    · linarith [h.1]
    · rfl
    · exact absurd (le_antisymm h.2 (not_lt.mp hlt2)) hne
    · linarith [h.2]
  · split_ifs at h with hlt1 hlt2 hlt3
    · simp_all
    · simp_all
    · exact ⟨not_lt.mp hlt2, hlt3.le⟩
    · simp_all
  · split_ifs with hlt1 hlt2 hlt3
    · linarith [h.1]
    · linarith [h.1]
    · rfl
    · exact absurd (le_antisymm h.2 (not_lt.mp hlt3)) hne
  · split_ifs at h with hlt1 hlt2 hlt3
    · simp_all
    · simp_all
    · simp_all
    · exact ⟨not_lt.mp hlt3, h1⟩
  · split_ifs with hlt1 hlt2 hlt3
    · linarith [h.1]
    · linarith [h.1]
    · linarith [h.1]
    · rfl

lemma measurableSet_subset_cond (n : ℕ) (S : Finset (Fin n)) :
    MeasurableSet {p : ℝ × (Fin n → ℝ) | ∀ r : Fin n, p.2 r < p.1 ↔ r ∈ S} := by
  have hEq : {p : ℝ × (Fin n → ℝ) | ∀ r : Fin n, p.2 r < p.1 ↔ r ∈ S} =
      ⋂ r : Fin n, {p : ℝ × (Fin n → ℝ) | p.2 r < p.1 ↔ r ∈ S} := by
    ext p; simp
  rw [hEq]
  refine MeasurableSet.iInter fun r => ?_
  by_cases hr : r ∈ S
  · simp only [hr, iff_true]
    exact measurableSet_lt ((measurable_pi_apply r).comp measurable_snd) measurable_fst
  · simp only [hr, iff_false, not_lt]
    exact measurableSet_le measurable_fst ((measurable_pi_apply r).comp measurable_snd)

lemma joint_Icc_subset_prob {n : ℕ} (S : Finset (Fin n)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (ClmB1Cuts.u01.prod (Measure.pi (fun _ : Fin n => ClmB1Cuts.u01))).real
      {p : ℝ × (Fin n → ℝ) | p.1 ∈ Set.Icc a b ∧ (∀ r : Fin n, p.2 r < p.1 ↔ r ∈ S)} =
      ∫ θ in a..b, θ ^ S.card * (1 - θ) ^ (n - S.card) := by
  let μn := Measure.pi (fun _ : Fin n => ClmB1Cuts.u01)
  let P_n := ClmB1Cuts.u01.prod μn
  let E : Set (ℝ × (Fin n → ℝ)) :=
    {p | p.1 ∈ Set.Icc a b ∧ (∀ r : Fin n, p.2 r < p.1 ↔ r ∈ S)}
  have hE_meas : MeasurableSet E :=
    (measurableSet_Icc.preimage measurable_fst).inter (measurableSet_subset_cond n S)
  have hreal : P_n.real E = ∫ p, E.indicator (fun _ => (1 : ℝ)) p ∂P_n := by
    rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
  change P_n.real E = _
  rw [hreal, integral_prod]
  · simp only [E]
    have hinner : ∀ θ : ℝ, θ ∈ Set.Icc (0 : ℝ) 1 →
        (∫ φ : Fin n → ℝ, ({p : ℝ × (Fin n → ℝ) | p.1 ∈ Set.Icc a b ∧
          (∀ r : Fin n, p.2 r < p.1 ↔ r ∈ S)}).indicator (fun _ => (1 : ℝ)) (θ, φ) ∂μn) =
        if θ ∈ Set.Icc a b then θ ^ S.card * (1 - θ) ^ (n - S.card) else 0 := by
      intro θ hθ
      by_cases hθab : θ ∈ Set.Icc a b
      · rw [if_pos hθab]
        have hslice : (fun φ : Fin n → ℝ => ({p : ℝ × (Fin n → ℝ) | p.1 ∈ Set.Icc a b ∧
            (∀ r : Fin n, p.2 r < p.1 ↔ r ∈ S)}).indicator (fun _ => (1 : ℝ)) (θ, φ)) =
            ({φ : Fin n → ℝ | ∀ r : Fin n, φ r < θ ↔ r ∈ S}).indicator (fun _ => (1 : ℝ)) := by
          ext φ; simp only [Set.indicator_apply, Set.mem_setOf_eq, hθab, true_and]
        have hmeas_inner : MeasurableSet {φ : Fin n → ℝ | ∀ r : Fin n, φ r < θ ↔ r ∈ S} := by
          have hEqφ : {φ : Fin n → ℝ | ∀ r : Fin n, φ r < θ ↔ r ∈ S} =
              ⋂ r : Fin n, {φ : Fin n → ℝ | φ r < θ ↔ r ∈ S} := by ext φ; simp
          rw [hEqφ]
          refine MeasurableSet.iInter fun r => ?_
          by_cases hr : r ∈ S
          · simp only [hr, iff_true]; exact measurableSet_lt (measurable_pi_apply r) measurable_const
          · simp only [hr, iff_false, not_lt]; exact measurableSet_le measurable_const (measurable_pi_apply r)
        rw [hslice, integral_indicator hmeas_inner, setIntegral_const, smul_eq_mul, mul_one,
          inner_subset_prob S hθ.1 hθ.2]
      · rw [if_neg hθab]
        have hzero : ∀ φ : Fin n → ℝ, ({p : ℝ × (Fin n → ℝ) | p.1 ∈ Set.Icc a b ∧
            (∀ r : Fin n, p.2 r < p.1 ↔ r ∈ S)}).indicator (fun _ => (1 : ℝ)) (θ, φ) = 0 :=
          fun φ => by simp only [Set.indicator_apply, Set.mem_setOf_eq, hθab, false_and, ↓reduceIte]
        simp_rw [hzero]; simp
    have hae : (fun θ : ℝ => ∫ φ : Fin n → ℝ,
        ({p : ℝ × (Fin n → ℝ) | p.1 ∈ Set.Icc a b ∧
          (∀ r : Fin n, p.2 r < p.1 ↔ r ∈ S)}).indicator (fun _ => (1 : ℝ)) (θ, φ) ∂μn) =ᵐ[ClmB1Cuts.u01]
        fun θ => if θ ∈ Set.Icc a b then θ ^ S.card * (1 - θ) ^ (n - S.card) else 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
      exact hinner θ hθ
    rw [integral_congr_ae hae]
    have hIcc : (fun θ : ℝ => if θ ∈ Set.Icc a b then θ ^ S.card * (1 - θ) ^ (n - S.card) else 0) =
        (Set.Icc a b).indicator (fun θ => θ ^ S.card * (1 - θ) ^ (n - S.card)) := by
      ext θ; simp [Set.indicator]
    rw [hIcc, integral_indicator measurableSet_Icc]
    rw [ClmB1Cuts.u01, Measure.restrict_restrict measurableSet_Icc]
    have hsub : Set.Icc a b ∩ Set.Icc (0 : ℝ) 1 = Set.Icc a b :=
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc ha hb)
    rw [hsub, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]
  · exact Integrable.indicator (integrable_const 1) hE_meas

lemma joint_class_subset_prob_eq {n : ℕ} (c : Fin 4) (S : Finset (Fin n)) :
    (ClmB1Cuts.u01.prod (Measure.pi (fun _ : Fin n => ClmB1Cuts.u01))).real
      {p : ℝ × (Fin n → ℝ) | keyClassOfKey p.1 = c ∧ (∀ r : Fin n, p.2 r < p.1 ↔ r ∈ S)} =
      ∫ θ in keyCutPoint c.castSucc..keyCutPoint c.succ, θ ^ S.card * (1 - θ) ^ (n - S.card) := by
  let μn := Measure.pi (fun _ : Fin n => ClmB1Cuts.u01)
  let P_n := ClmB1Cuts.u01.prod μn
  let Sa : Set (ℝ × (Fin n → ℝ)) :=
    {p | keyClassOfKey p.1 = c ∧ (∀ r : Fin n, p.2 r < p.1 ↔ r ∈ S)}
  let Sb : Set (ℝ × (Fin n → ℝ)) :=
    {p | p.1 ∈ Set.Icc (keyCutPoint c.castSucc) (keyCutPoint c.succ) ∧ (∀ r : Fin n, p.2 r < p.1 ↔ r ∈ S)}
  let N : Set (ℝ × (Fin n → ℝ)) :=
    ({keyCutPoint c.succ} ×ˢ Set.univ) ∪ ((Set.Icc (0 : ℝ) 1)ᶜ ×ˢ Set.univ)
  have hN0 : P_n N = 0 := by
    have h1 : P_n ({keyCutPoint c.succ} ×ˢ (Set.univ : Set (Fin n → ℝ))) = 0 := by
      rw [Measure.prod_prod, u01_singleton, zero_mul]
    have h2 : P_n ((Set.Icc (0 : ℝ) 1)ᶜ ×ˢ (Set.univ : Set (Fin n → ℝ))) = 0 := by
      rw [Measure.prod_prod, u01_compl_Icc, zero_mul]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [h1, h2, add_zero])) (zero_le _)
  have hSub1 : Sa ⊆ Sb ∪ N := by
    intro p hp
    by_cases hmem : p.1 ∈ Set.Icc (0 : ℝ) 1
    · by_cases hne : p.1 = keyCutPoint c.succ
      · right; left; exact ⟨hne, trivial⟩
      · left; exact ⟨(keyClassOfKey_eq_iff_Icc c hmem.1 hmem.2 hne).mp hp.1, hp.2⟩
    · right; right; exact ⟨hmem, trivial⟩
  have hSub2 : Sb ⊆ Sa ∪ N := by
    intro p hp
    by_cases hmem : p.1 ∈ Set.Icc (0 : ℝ) 1
    · by_cases hne : p.1 = keyCutPoint c.succ
      · right; left; exact ⟨hne, trivial⟩
      · left; exact ⟨(keyClassOfKey_eq_iff_Icc c hmem.1 hmem.2 hne).mpr hp.1, hp.2⟩
    · right; right; exact ⟨hmem, trivial⟩
  have hEqMeas : P_n Sa = P_n Sb := by
    apply le_antisymm
    · exact (measure_mono hSub1).trans ((measure_union_le _ _).trans (by rw [hN0, add_zero]))
    · exact (measure_mono hSub2).trans ((measure_union_le _ _).trans (by rw [hN0, add_zero]))
  have hRealEq : P_n.real Sa = P_n.real Sb := by simp only [Measure.real_def, hEqMeas]
  have hbounds := keyCutPoint_bounds c
  change P_n.real Sa = _
  rw [hRealEq]
  exact joint_Icc_subset_prob S hbounds.1 hbounds.2.1.le hbounds.2.2

lemma joint_class_subset_extra_prob_eq {n : ℕ} (c : Fin 4) (S : Finset (Fin n)) (e : Bool) :
    (ClmB1Cuts.u01.prod (Measure.pi (fun _ : Fin (n + 1) => ClmB1Cuts.u01))).real
      {p : ℝ × (Fin (n + 1) → ℝ) |
        keyClassOfKey p.1 = c ∧
        (∀ r : Fin n, p.2 r.castSucc < p.1 ↔ r ∈ S) ∧
        (p.2 (Fin.last n) < p.1 ↔ e = true)} =
      ∫ θ in keyCutPoint c.castSucc..keyCutPoint c.succ,
        θ ^ (S.card + if e then 1 else 0) * (1 - θ) ^ (n - S.card + if e then 0 else 1) := by
  let S' : Finset (Fin (n + 1)) :=
    if e then insert (Fin.last n) (S.map Fin.castSuccEmb) else S.map Fin.castSuccEmb
  have hnot : Fin.last n ∉ S.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.ext_iff, Fin.val_last]
    rintro ⟨x, _, hx⟩
    exact x.isLt.ne hx
  have hS'_card : S'.card = S.card + if e then 1 else 0 := by
    cases e <;> simp [S', hnot, Finset.card_map]
  have hne : ∀ x : Fin n, x.castSucc ≠ Fin.last n := fun x => (Fin.castSucc_lt_last x).ne
  have hset : {p : ℝ × (Fin (n + 1) → ℝ) |
      keyClassOfKey p.1 = c ∧
      (∀ r : Fin n, p.2 r.castSucc < p.1 ↔ r ∈ S) ∧
      (p.2 (Fin.last n) < p.1 ↔ e = true)} =
      {p : ℝ × (Fin (n + 1) → ℝ) |
        keyClassOfKey p.1 = c ∧ (∀ k : Fin (n + 1), p.2 k < p.1 ↔ k ∈ S')} := by
    ext p
    simp only [Set.mem_setOf_eq, and_congr_right_iff]
    intro _
    constructor
    · rintro ⟨h1', h2'⟩ k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · cases e <;> simp [S', h2', hnot]
      · cases e
        · simp [S', h1']
        · simp [S', hne j, h1']
    · intro h
      refine ⟨fun j => ?_, ?_⟩
      · have := h j.castSucc
        cases e
        · simpa [S'] using this
        · simpa [S', hne j] using this
      · have := h (Fin.last n)
        cases e <;> simpa [S', hnot] using this
  rw [hset, joint_class_subset_prob_eq c S', hS'_card]
  have hexp : n + 1 - (S.card + if e then 1 else 0) = n - S.card + if e then 0 else 1 := by
    have hle : S.card ≤ n := by simpa using S.card_le_univ
    cases e <;> simp <;> omega
  rw [hexp]

lemma expectation_subset_enum {n : ℕ} (w : Fin n → ℝ) (r₀ : Fin n)
    (g : Fin 4 → ℝ → Fin 2 → ℝ) :
    let P_n : Measure (ℝ × (Fin n → ℝ)) :=
      ClmB1Cuts.u01.prod (Measure.pi (fun _ : Fin n => ClmB1Cuts.u01))
    ∫ p : ℝ × (Fin n → ℝ),
      g (keyClassOfKey p.1)
        (∑ r : Fin n, if p.2 r < p.1 then w r else 0)
        (if p.2 r₀ < p.1 then (1 : Fin 2) else 0) ∂P_n =
    ∑ c : Fin 4, ∑ S : Finset (Fin n),
      ClmB1Cuts.classPolyIntegral (keyCutPoint c.castSucc)
        (keyCutPoint c.succ) S.card (n - S.card) *
        g c (∑ r ∈ S, w r) (if r₀ ∈ S then 1 else 0) := by
  intro P_n
  let cell : Fin 4 → Finset (Fin n) → Set (ℝ × (Fin n → ℝ)) := fun c S =>
    {p | keyClassOfKey p.1 = c ∧ (∀ r : Fin n, p.2 r < p.1 ↔ r ∈ S)}
  have hcell_meas : ∀ c S, MeasurableSet (cell c S) := fun c S =>
    ((keyClassOfKey_measurableSet c).preimage measurable_fst).inter (measurableSet_subset_cond n S)
  have hdecomp : (fun p : ℝ × (Fin n → ℝ) =>
      g (keyClassOfKey p.1)
        (∑ r : Fin n, if p.2 r < p.1 then w r else 0)
        (if p.2 r₀ < p.1 then (1 : Fin 2) else 0)) =
      fun p => ∑ c : Fin 4, ∑ S : Finset (Fin n),
        (cell c S).indicator (fun _ => g c (∑ r ∈ S, w r) (if r₀ ∈ S then 1 else 0)) p := by
    ext p
    let c₀ : Fin 4 := keyClassOfKey p.1
    let S₀ : Finset (Fin n) := Finset.univ.filter (fun r : Fin n => p.2 r < p.1)
    have hp_mem : p ∈ cell c₀ S₀ := ⟨rfl, fun r => by simp [S₀]⟩
    have hsum_c : ∀ c : Fin 4,
        (∑ S : Finset (Fin n),
          (cell c S).indicator (fun _ => g c (∑ r ∈ S, w r) (if r₀ ∈ S then 1 else 0)) p) =
        if c = c₀ then g c₀ (∑ r ∈ S₀, w r) (if r₀ ∈ S₀ then 1 else 0) else 0 := by
      intro c
      by_cases hc : c = c₀
      · subst hc
        rw [if_pos rfl, Finset.sum_eq_single S₀]
        · simp [Set.indicator_of_mem hp_mem]
        · intro S _ hS
          have hp_not : p ∉ cell c₀ S := by
            intro h
            apply hS
            ext r
            exact (h.2 r).symm.trans (hp_mem.2 r)
          simp [Set.indicator_of_notMem hp_not]
        · intro h; exact absurd (Finset.mem_univ S₀) h
      · rw [if_neg hc, Finset.sum_eq_zero]
        intro S _
        have hp_not : p ∉ cell c S := fun h => hc h.1.symm
        simp [Set.indicator_of_notMem hp_not]
    simp_rw [hsum_c]
    rw [Finset.sum_ite_eq' Finset.univ c₀]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hsum_w : (∑ r : Fin n, if p.2 r < p.1 then w r else 0) = ∑ r ∈ S₀, w r := by
      exact (Finset.sum_filter _ _).symm
    have hr0 : (if p.2 r₀ < p.1 then (1 : Fin 2) else 0) = if r₀ ∈ S₀ then 1 else 0 := by
      simp [S₀]
    rw [hsum_w, hr0]
  rw [hdecomp, integral_finset_sum]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_finset_sum]
    · refine Finset.sum_congr rfl fun S _ => ?_
      rw [integral_indicator (hcell_meas c S), setIntegral_const, smul_eq_mul]
      congr 1
      rw [← integral_pow_mul_one_sub_pow]
      exact joint_class_subset_prob_eq c S
    · intro S _
      exact Integrable.indicator (integrable_const _) (hcell_meas c S)
  · intro c _
    refine integrable_finset_sum _ fun S _ => ?_
    exact Integrable.indicator (integrable_const _) (hcell_meas c S)

lemma expectation_subset_extra_enum {n : ℕ} (w : Fin n → ℝ)
    (g : Fin 4 → ℝ → Fin 2 → ℝ) :
    let P_ext : Measure (ℝ × (Fin (n + 1) → ℝ)) :=
      ClmB1Cuts.u01.prod (Measure.pi (fun _ : Fin (n + 1) => ClmB1Cuts.u01))
    ∫ p : ℝ × (Fin (n + 1) → ℝ),
      g (keyClassOfKey p.1)
        (∑ r : Fin n, if p.2 r.castSucc < p.1 then w r else 0)
        (if p.2 (Fin.last n) < p.1 then (1 : Fin 2) else 0) ∂P_ext =
    ∑ c : Fin 4, ∑ S : Finset (Fin n), ∑ e : Bool,
      ClmB1Cuts.classPolyIntegral (keyCutPoint c.castSucc)
        (keyCutPoint c.succ)
        (S.card + if e then 1 else 0) (n - S.card + if e then 0 else 1) *
        g c (∑ r ∈ S, w r) (if e then 1 else 0) := by
  intro P_ext
  let cell : Fin 4 → Finset (Fin n) → Bool → Set (ℝ × (Fin (n + 1) → ℝ)) := fun c S e =>
    {p | keyClassOfKey p.1 = c ∧
      (∀ r : Fin n, p.2 r.castSucc < p.1 ↔ r ∈ S) ∧
      (p.2 (Fin.last n) < p.1 ↔ e = true)}
  have hcell_meas : ∀ c S e, MeasurableSet (cell c S e) := by
    intro c S e
    refine ((keyClassOfKey_measurableSet c).preimage measurable_fst).inter ?_
    refine MeasurableSet.inter ?_ ?_
    · have hEq : {p : ℝ × (Fin (n + 1) → ℝ) | ∀ r : Fin n, p.2 r.castSucc < p.1 ↔ r ∈ S} =
          ⋂ r : Fin n, {p : ℝ × (Fin (n + 1) → ℝ) | p.2 r.castSucc < p.1 ↔ r ∈ S} := by ext p; simp
      change MeasurableSet {p : ℝ × (Fin (n + 1) → ℝ) | ∀ r : Fin n, p.2 r.castSucc < p.1 ↔ r ∈ S}
      rw [hEq]
      refine MeasurableSet.iInter fun r => ?_
      by_cases hr : r ∈ S
      · simp only [hr, iff_true]
        exact measurableSet_lt ((measurable_pi_apply r.castSucc).comp measurable_snd) measurable_fst
      · simp only [hr, iff_false, not_lt]
        exact measurableSet_le measurable_fst ((measurable_pi_apply r.castSucc).comp measurable_snd)
    · cases e
      · simp only [Bool.false_eq_true, iff_false, not_lt]
        exact measurableSet_le measurable_fst ((measurable_pi_apply (Fin.last n)).comp measurable_snd)
      · simp only [iff_true]
        exact measurableSet_lt ((measurable_pi_apply (Fin.last n)).comp measurable_snd) measurable_fst
  have hdecomp : (fun p : ℝ × (Fin (n + 1) → ℝ) =>
      g (keyClassOfKey p.1)
        (∑ r : Fin n, if p.2 r.castSucc < p.1 then w r else 0)
        (if p.2 (Fin.last n) < p.1 then (1 : Fin 2) else 0)) =
      fun p => ∑ c : Fin 4, ∑ S : Finset (Fin n), ∑ e : Bool,
        (cell c S e).indicator (fun _ => g c (∑ r ∈ S, w r) (if e then 1 else 0)) p := by
    ext p
    let c₀ : Fin 4 := keyClassOfKey p.1
    let S₀ : Finset (Fin n) := Finset.univ.filter (fun r : Fin n => p.2 r.castSucc < p.1)
    let e₀ : Bool := decide (p.2 (Fin.last n) < p.1)
    have hp_mem : p ∈ cell c₀ S₀ e₀ := ⟨rfl, fun r => by simp [S₀], by simp [e₀]⟩
    have hsum_ce : ∀ c : Fin 4,
        (∑ S : Finset (Fin n), ∑ e : Bool,
          (cell c S e).indicator (fun _ => g c (∑ r ∈ S, w r) (if e then 1 else 0)) p) =
        if c = c₀ then g c₀ (∑ r ∈ S₀, w r) (if e₀ then 1 else 0) else 0 := by
      intro c
      by_cases hc : c = c₀
      · subst hc
        rw [if_pos rfl, Finset.sum_eq_single S₀]
        · rw [Finset.sum_eq_single e₀]
          · simp [Set.indicator_of_mem hp_mem]
          · intro e _ he
            have hp_not : p ∉ cell c₀ S₀ e := by
              intro h
              apply he
              exact Bool.eq_iff_iff.mpr ((h.2.2).symm.trans hp_mem.2.2)
            simp [Set.indicator_of_notMem hp_not]
          · intro h; exact absurd (Finset.mem_univ e₀) h
        · intro S _ hS
          rw [Finset.sum_eq_zero]
          intro e _
          have hp_not : p ∉ cell c₀ S e := by
            intro h
            apply hS
            ext r
            exact (h.2.1 r).symm.trans (hp_mem.2.1 r)
          simp [Set.indicator_of_notMem hp_not]
        · intro h; exact absurd (Finset.mem_univ S₀) h
      · rw [if_neg hc, Finset.sum_eq_zero]
        intro S _
        rw [Finset.sum_eq_zero]
        intro e _
        have hp_not : p ∉ cell c S e := fun h => hc h.1.symm
        simp [Set.indicator_of_notMem hp_not]
    simp_rw [hsum_ce]
    rw [Finset.sum_ite_eq' Finset.univ c₀]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hsum_w : (∑ r : Fin n, if p.2 r.castSucc < p.1 then w r else 0) = ∑ r ∈ S₀, w r := by
      exact (Finset.sum_filter _ _).symm
    have he0 : (if p.2 (Fin.last n) < p.1 then (1 : Fin 2) else 0) = if e₀ then 1 else 0 := by
      simp [e₀]
    rw [hsum_w, he0]
  rw [hdecomp, integral_finset_sum]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_finset_sum]
    · refine Finset.sum_congr rfl fun S _ => ?_
      rw [integral_finset_sum]
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [integral_indicator (hcell_meas c S e), setIntegral_const, smul_eq_mul]
        congr 1
        rw [← integral_pow_mul_one_sub_pow]
        exact joint_class_subset_extra_prob_eq c S e
      · intro e _
        exact Integrable.indicator (integrable_const _) (hcell_meas c S e)
    · intro S _
      refine integrable_finset_sum _ fun e _ => ?_
      exact Integrable.indicator (integrable_const _) (hcell_meas c S e)
  · intro c _
    refine integrable_finset_sum _ fun S _ => ?_
    refine integrable_finset_sum _ fun e _ => ?_
    exact Integrable.indicator (integrable_const _) (hcell_meas c S e)

lemma part1_joint_law (n : ℕ) (w : Fin n → ℝ) :
    let P_n : Measure (ℝ × (Fin n → ℝ)) :=
      ClmB1Cuts.u01.prod (Measure.pi (fun _ : Fin n => ClmB1Cuts.u01))
    let P_ext : Measure (ℝ × (Fin (n + 1) → ℝ)) :=
      ClmB1Cuts.u01.prod (Measure.pi (fun _ : Fin (n + 1) => ClmB1Cuts.u01))
    (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ S : Finset (Fin n),
      (Measure.pi (fun _ : Fin n => ClmB1Cuts.u01)).real
        { φ : Fin n → ℝ | ∀ r : Fin n, φ r < θ ↔ r ∈ S } =
        θ ^ S.card * (1 - θ) ^ (n - S.card)) ∧
    (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ S : Finset (Fin n), ∀ e : Bool,
      (Measure.pi (fun _ : Fin (n + 1) => ClmB1Cuts.u01)).real
        { φ : Fin (n + 1) → ℝ |
          (∀ r : Fin n, φ r.castSucc < θ ↔ r ∈ S) ∧ (φ (Fin.last n) < θ ↔ e = true) } =
        θ ^ (S.card + if e then 1 else 0) * (1 - θ) ^ (n - S.card + if e then 0 else 1)) ∧
    (∀ c : Fin 4, ∀ S : Finset (Fin n),
      let a := keyCutPoint c.castSucc
      let b := keyCutPoint c.succ
      P_n.real { p : ℝ × (Fin n → ℝ) |
        keyClassOfKey p.1 = c ∧ (∀ r : Fin n, p.2 r < p.1 ↔ r ∈ S) } =
        ∫ θ in a..b, θ ^ S.card * (1 - θ) ^ (n - S.card) ∧
      (∫ θ in a..b, θ ^ S.card * (1 - θ) ^ (n - S.card)) =
        ClmB1Cuts.classPolyIntegral a b S.card (n - S.card)) ∧
    (∀ c : Fin 4, ∀ S : Finset (Fin n), ∀ e : Bool,
      let a := keyCutPoint c.castSucc
      let b := keyCutPoint c.succ
      P_ext.real { p : ℝ × (Fin (n + 1) → ℝ) |
        keyClassOfKey p.1 = c ∧
        (∀ r : Fin n, p.2 r.castSucc < p.1 ↔ r ∈ S) ∧
        (p.2 (Fin.last n) < p.1 ↔ e = true) } =
        ∫ θ in a..b,
          θ ^ (S.card + if e then 1 else 0) * (1 - θ) ^ (n - S.card + if e then 0 else 1) ∧
      (∫ θ in a..b,
        θ ^ (S.card + if e then 1 else 0) * (1 - θ) ^ (n - S.card + if e then 0 else 1)) =
        ClmB1Cuts.classPolyIntegral a b
          (S.card + if e then 1 else 0) (n - S.card + if e then 0 else 1)) ∧
    (∀ (r₀ : Fin n) (g : Fin 4 → ℝ → Fin 2 → ℝ),
      ∫ p : ℝ × (Fin n → ℝ),
        g (keyClassOfKey p.1)
          (∑ r : Fin n, if p.2 r < p.1 then w r else 0)
          (if p.2 r₀ < p.1 then (1 : Fin 2) else 0) ∂P_n =
      ∑ c : Fin 4, ∑ S : Finset (Fin n),
        ClmB1Cuts.classPolyIntegral (keyCutPoint c.castSucc)
          (keyCutPoint c.succ) S.card (n - S.card) *
          g c (∑ r ∈ S, w r) (if r₀ ∈ S then 1 else 0)) ∧
    (∀ (g : Fin 4 → ℝ → Fin 2 → ℝ),
      ∫ p : ℝ × (Fin (n + 1) → ℝ),
        g (keyClassOfKey p.1)
          (∑ r : Fin n, if p.2 r.castSucc < p.1 then w r else 0)
          (if p.2 (Fin.last n) < p.1 then (1 : Fin 2) else 0) ∂P_ext =
      ∑ c : Fin 4, ∑ S : Finset (Fin n), ∑ e : Bool,
        ClmB1Cuts.classPolyIntegral (keyCutPoint c.castSucc)
          (keyCutPoint c.succ)
          (S.card + if e then 1 else 0) (n - S.card + if e then 0 else 1) *
          g c (∑ r ∈ S, w r) (if e then 1 else 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ hθ S; exact inner_subset_prob S hθ.1 hθ.2
  · intro θ hθ S e; exact inner_subset_extra_prob S e hθ.1 hθ.2
  · intro c S; exact ⟨joint_class_subset_prob_eq c S, integral_pow_mul_one_sub_pow _ _ _ _⟩
  · intro c S e; exact ⟨joint_class_subset_extra_prob_eq c S e, integral_pow_mul_one_sub_pow _ _ _ _⟩
  · intro r₀ g; exact expectation_subset_enum w r₀ g
  · intro g; exact expectation_subset_extra_enum w g

lemma part1_subset_masses (t : ℝ) :
    { x : ℝ | ∃ S : Finset (Fin 1), x = ∑ r ∈ S, ClmB1Cuts.oneRivalWeights t r } = {0, 1 - t} ∧
    (∑ r ∈ (∅ : Finset (Fin 2)), ClmB1Cuts.twoRivalWeights t r = 0) ∧
    (∑ r ∈ (Finset.univ : Finset (Fin 2)), ClmB1Cuts.twoRivalWeights t r = 1 - t) ∧
    (∑ r ∈ ({0} : Finset (Fin 2)), ClmB1Cuts.twoRivalWeights t r = min sec7M (1 - t)) ∧
    (∑ r ∈ ({1} : Finset (Fin 2)), ClmB1Cuts.twoRivalWeights t r =
      max (1 - t - sec7M) 0) ∧
    (t ≤ 1 - sec7M →
      { x : ℝ | ∃ S : Finset (Fin 2), x = ∑ r ∈ S, ClmB1Cuts.twoRivalWeights t r } =
        {0, 1 - t, sec7M, 1 - t - sec7M}) ∧
    (1 - sec7M ≤ t →
      { x : ℝ | ∃ S : Finset (Fin 2), x = ∑ r ∈ S, ClmB1Cuts.twoRivalWeights t r } =
        {0, 1 - t}) := by
  have h1 : { x : ℝ | ∃ S : Finset (Fin 1), x = ∑ r ∈ S, ClmB1Cuts.oneRivalWeights t r } = {0, 1 - t} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨S, rfl⟩
      by_cases h0 : (0 : Fin 1) ∈ S
      · right
        have hS : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun r => by fin_cases r; exact h0
        simp [hS, ClmB1Cuts.oneRivalWeights]
      · left
        have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun r => by fin_cases r; exact h0
        simp [hS]
    · rintro (rfl | rfl)
      · exact ⟨∅, by simp⟩
      · exact ⟨Finset.univ, by simp [ClmB1Cuts.oneRivalWeights]⟩
  have h0 : ∑ r ∈ (∅ : Finset (Fin 2)), ClmB1Cuts.twoRivalWeights t r = 0 := by simp
  have h0_singleton : ∑ r ∈ ({0} : Finset (Fin 2)), ClmB1Cuts.twoRivalWeights t r = min sec7M (1 - t) := by
    simp [ClmB1Cuts.twoRivalWeights]
  have h1_singleton : ∑ r ∈ ({1} : Finset (Fin 2)), ClmB1Cuts.twoRivalWeights t r = max (1 - t - sec7M) 0 := by
    simp [ClmB1Cuts.twoRivalWeights]
  have huniv : ∑ r ∈ (Finset.univ : Finset (Fin 2)), ClmB1Cuts.twoRivalWeights t r = 1 - t := by
    simp only [Fin.sum_univ_two, ClmB1Cuts.twoRivalWeights, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rcases le_total sec7M (1 - t) with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]; ring
  have hsub2 : ∀ S : Finset (Fin 2),
      S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by
    intro S
    by_cases h0m : (0 : Fin 2) ∈ S <;> by_cases h1m : (1 : Fin 2) ∈ S
    · right; right; right; exact Finset.eq_univ_iff_forall.mpr fun r => by fin_cases r <;> assumption
    · right; left; ext r; fin_cases r <;> simp [h0m, h1m]
    · right; right; left; ext r; fin_cases r <;> simp [h0m, h1m]
    · left; exact Finset.eq_empty_iff_forall_notMem.mpr fun r => by fin_cases r <;> assumption
  refine ⟨h1, h0, huniv, h0_singleton, h1_singleton, ?_, ?_⟩
  · intro ht
    have hm : sec7M ≤ 1 - t := by linarith
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨S, rfl⟩
      rcases hsub2 S with rfl | rfl | rfl | rfl
      · left; exact h0
      · right; right; left; rw [h0_singleton, min_eq_left hm]
      · right; right; right; rw [h1_singleton, max_eq_left (sub_nonneg.mpr hm)]
      · right; left; exact huniv
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨∅, h0.symm⟩
      · exact ⟨Finset.univ, huniv.symm⟩
      · exact ⟨{0}, by rw [h0_singleton, min_eq_left hm]⟩
      · exact ⟨{1}, by rw [h1_singleton, max_eq_left (sub_nonneg.mpr hm)]⟩
  · intro ht
    have hm : 1 - t ≤ sec7M := by linarith
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨S, rfl⟩
      rcases hsub2 S with rfl | rfl | rfl | rfl
      · left; exact h0
      · right; rw [h0_singleton, min_eq_right hm]
      · left; rw [h1_singleton, max_eq_right (sub_nonpos.mpr hm)]
      · right; exact huniv
    · rintro (rfl | rfl)
      · exact ⟨∅, h0.symm⟩
      · exact ⟨Finset.univ, huniv.symm⟩

end Proof_clm_b1_cuts

end UL
