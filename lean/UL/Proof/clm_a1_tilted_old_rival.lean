import UL.Stmt.clm_a1_tilted_old_rival
set_option autoImplicit false

namespace UL

open MeasureTheory
open scoped ENNReal BigOperators

namespace Proof_clm_a1_tilted_old_rival_Race2

open ClmA1TiltedOldRival

/-! ### Part 1: Basic PMF, simplex, and tilting helpers -/

lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (A : PMF α) :
    ∑ a : α, (A a).toReal = 1 := by
  have h1 : ∑ a : α, A a = 1 := by
    simpa [tsum_fintype] using A.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ => A.apply_ne_top a), h1, ENNReal.toReal_one]

lemma tilt_prob_mem_Icc {t c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc4 : c ≤ 4) :
    c * t * (1 - t) ∈ Set.Icc (0 : ℝ) 1 := by
  have hprod_nn : 0 ≤ t * (1 - t) := mul_nonneg ht0 (sub_nonneg.mpr ht1)
  have hprod_le : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * t - 1)]
  refine ⟨mul_nonneg (mul_nonneg hc0 ht0) (sub_nonneg.mpr ht1), ?_⟩
  nlinarith

lemma tiltedWeight_nonneg {Rival : Type*} [DecidableEq Rival]
    (rivals : Finset Rival) (d : Rival → ℝ) (t c : ℝ) (B a : Rival)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc4 : c ≤ 4)
    (hd_nonneg : ∀ r ∈ rivals, 0 ≤ d r) :
    0 ≤ tiltedWeight rivals d t c B a := by
  have hprob := tilt_prob_mem_Icc ht0 ht1 hc0 hc4
  unfold tiltedWeight
  refine add_nonneg ?_ ?_
  · split_ifs with ha
    · exact mul_nonneg (mul_nonneg hc0 ht0) (hd_nonneg a ha)
    · exact le_rfl
  · split_ifs <;> linarith [hprob.2]

lemma tiltedWeight_sum_eq_one {Rival : Type*} [Fintype Rival] [DecidableEq Rival]
    (rivals : Finset Rival) (d : Rival → ℝ) (t c : ℝ) (B : Rival)
    (hd_sum : ∑ r ∈ rivals, d r = 1 - t) :
    ∑ a : Rival, tiltedWeight rivals d t c B a = 1 := by
  unfold tiltedWeight
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun a => a ∈ rivals) = rivals := by ext a; simp
  rw [hfilt, ← Finset.mul_sum, hd_sum]
  simp

lemma tiltedWeight_mem_stdSimplex {Rival : Type*} [Fintype Rival] [DecidableEq Rival]
    (rivals : Finset Rival) (d : Rival → ℝ) (t c : ℝ) (B : Rival)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc4 : c ≤ 4)
    (hd_nonneg : ∀ r ∈ rivals, 0 ≤ d r)
    (hd_sum : ∑ r ∈ rivals, d r = 1 - t) :
    tiltedWeight rivals d t c B ∈ stdSimplex ℝ Rival :=
  ⟨fun a => tiltedWeight_nonneg rivals d t c B a ht0 ht1 hc0 hc4 hd_nonneg,
    tiltedWeight_sum_eq_one rivals d t c B hd_sum⟩

lemma tiltedOldRivalPMF_toReal {Rival : Type*} [Fintype Rival] [DecidableEq Rival]
    (rivals : Finset Rival) (d : Rival → ℝ) (t c : ℝ) (B a : Rival)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc4 : c ≤ 4)
    (hd_nonneg : ∀ r ∈ rivals, 0 ≤ d r)
    (hd_sum : ∑ r ∈ rivals, d r = 1 - t) :
    (tiltedOldRivalPMF rivals d t c B ht0 ht1 hc0 hc4 hd_nonneg hd_sum a).toReal =
      tiltedWeight rivals d t c B a := by
  rw [tiltedOldRivalPMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (tiltedWeight_nonneg rivals d t c B a ht0 ht1 hc0 hc4 hd_nonneg)]

lemma tiltedOldRivalPMF_eq_zero_of_not_mem {Rival : Type*} [Fintype Rival] [DecidableEq Rival]
    (rivals : Finset Rival) (d : Rival → ℝ) (t c : ℝ) (B a : Rival)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc4 : c ≤ 4)
    (hd_nonneg : ∀ r ∈ rivals, 0 ≤ d r)
    (hd_sum : ∑ r ∈ rivals, d r = 1 - t)
    (ha : a ∉ insert B rivals) :
    tiltedOldRivalPMF rivals d t c B ht0 ht1 hc0 hc4 hd_nonneg hd_sum a = 0 := by
  rw [Finset.mem_insert, not_or] at ha
  rw [tiltedOldRivalPMF, PMF.ofFintype_apply, tiltedWeight]
  simp [ha.1, ha.2]

lemma tiltedOldRivalPMF_eq_interp_of_lt_one {Rival : Type*} [Fintype Rival] [DecidableEq Rival]
    (rivals : Finset Rival) (d : Rival → ℝ) (t c : ℝ) (B : Rival)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hc0 : 0 ≤ c) (hc4 : c ≤ 4)
    (hd_nonneg : ∀ r ∈ rivals, 0 ≤ d r)
    (hd_sum : ∑ r ∈ rivals, d r = 1 - t) :
    ∃ (hp0 : 0 ≤ c * t * (1 - t)) (hp1 : c * t * (1 - t) ≤ 1),
      tiltedOldRivalPMF rivals d t c B ht0 ht1.le hc0 hc4 hd_nonneg hd_sum =
        interpPMF (PMF.pure B) (propRivalPMF rivals d t ht1 hd_nonneg hd_sum)
          (c * t * (1 - t)) hp0 hp1 := by
  have hprob := tilt_prob_mem_Icc ht0 ht1.le hc0 hc4
  refine ⟨hprob.1, hprob.2, ?_⟩
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1
  ext a
  change ENNReal.ofReal (tiltedWeight rivals d t c B a) =
    ENNReal.ofReal (1 - c * t * (1 - t)) * (PMF.pure B) a +
      ENNReal.ofReal (c * t * (1 - t)) * (propRivalPMF rivals d t ht1 hd_nonneg hd_sum) a
  rw [PMF.pure_apply, propRivalPMF, PMF.ofFintype_apply]
  by_cases hB : a = B
  · subst hB
    simp only [↓reduceIte, mul_one]
    by_cases ha : a ∈ rivals
    · simp only [ha, ↓reduceIte]
      rw [← ENNReal.ofReal_mul hprob.1, ← ENNReal.ofReal_add (sub_nonneg.mpr hprob.2)
        (mul_nonneg hprob.1 (div_nonneg (hd_nonneg a ha) h1mt.le))]
      unfold tiltedWeight
      simp only [ha, ↓reduceIte]
      congr 1
      field_simp [h1mt.ne']
      ring
    · simp only [ha, ↓reduceIte, ENNReal.ofReal_zero, mul_zero, add_zero]
      unfold tiltedWeight
      simp [ha]
  · simp only [hB, ↓reduceIte, mul_zero, zero_add]
    by_cases ha : a ∈ rivals
    · simp only [ha, ↓reduceIte]
      rw [← ENNReal.ofReal_mul hprob.1]
      unfold tiltedWeight
      simp only [ha, hB, ↓reduceIte, add_zero]
      congr 1
      field_simp [h1mt.ne']
    · simp only [ha, ↓reduceIte, ENNReal.ofReal_zero, mul_zero]
      unfold tiltedWeight
      simp [ha, hB]

lemma tiltedOldRivalPMF_eq_pure_of_eq_one {Rival : Type*} [Fintype Rival] [DecidableEq Rival]
    (rivals : Finset Rival) (d : Rival → ℝ) (t c : ℝ) (B : Rival)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc4 : c ≤ 4)
    (hd_nonneg : ∀ r ∈ rivals, 0 ≤ d r)
    (hd_sum : ∑ r ∈ rivals, d r = 1 - t)
    (ht : t = 1) :
    tiltedOldRivalPMF rivals d t c B ht0 ht1 hc0 hc4 hd_nonneg hd_sum = PMF.pure B := by
  subst ht
  have hd_zero : ∀ r ∈ rivals, d r = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun r hr => hd_nonneg r hr)).mp (by linarith)
  ext a
  rw [tiltedOldRivalPMF, PMF.ofFintype_apply, PMF.pure_apply]
  have hval : tiltedWeight rivals d 1 c B a = if a = B then 1 else 0 := by
    unfold tiltedWeight
    by_cases hB : a = B
    · subst hB
      by_cases ha : a ∈ rivals
      · rw [if_pos ha, if_pos rfl, if_pos rfl, hd_zero a ha]; ring
      · rw [if_neg ha, if_pos rfl, if_pos rfl]; ring
    · by_cases ha : a ∈ rivals
      · rw [if_pos ha, if_neg hB, if_neg hB, hd_zero a ha]; ring
      · rw [if_neg ha, if_neg hB, if_neg hB]; ring
  rw [hval]
  split_ifs <;> simp

lemma tiltedOldRivalPMF_eq_pure_of_eq_zero {Rival : Type*} [Fintype Rival] [DecidableEq Rival]
    (rivals : Finset Rival) (d : Rival → ℝ) (t c : ℝ) (B : Rival)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc4 : c ≤ 4)
    (hd_nonneg : ∀ r ∈ rivals, 0 ≤ d r)
    (hd_sum : ∑ r ∈ rivals, d r = 1 - t)
    (ht : t = 0) :
    tiltedOldRivalPMF rivals d t c B ht0 ht1 hc0 hc4 hd_nonneg hd_sum = PMF.pure B := by
  subst ht
  ext a
  rw [tiltedOldRivalPMF, PMF.ofFintype_apply, PMF.pure_apply, tiltedWeight]
  split_ifs <;> simp

/-! ### Part 2: Eq. (29) old cost change and affinity -/

lemma tilted_old_cost_diff_eq {Rival : Type*} [Fintype Rival] [DecidableEq Rival]
    [MeasurableSpace Rival] [MeasurableSingletonClass Rival]
    (rivals : Finset Rival) (d : Rival → ℝ) (t c : ℝ) (B : Rival)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc4 : c ≤ 4)
    (hd_nonneg : ∀ r ∈ rivals, 0 ≤ d r)
    (hd_sum : ∑ r ∈ rivals, d r = 1 - t)
    (F : Fin 2 → ℝ) (eBit : Rival → Fin 2) :
    let A := tiltedOldRivalPMF rivals d t c B ht0 ht1 hc0 hc4 hd_nonneg hd_sum
    let ind : Rival → ℝ := fun r => if eBit r = 1 then 1 else 0
    let x : ℝ := ∑ r ∈ rivals, ind r * d r
    (∫ a, F (eBit a) ∂A.toMeasure) - F (eBit B) =
      c * t * (x - (1 - t) * ind B) * (F 1 - F 0) := by
  intro A ind x
  rw [PMF.integral_eq_sum]
  have hA : ∀ a, (A a).toReal = tiltedWeight rivals d t c B a := fun a =>
    tiltedOldRivalPMF_toReal rivals d t c B a ht0 ht1 hc0 hc4 hd_nonneg hd_sum
  have hF : ∀ a, F (eBit a) = F 0 + ind a * (F 1 - F 0) := fun a => by
    dsimp [ind]
    have h01 : eBit a = 0 ∨ eBit a = 1 := by omega
    rcases h01 with h | h <;> simp [h]
  simp_rw [smul_eq_mul, hA, tiltedWeight, add_mul, Finset.sum_add_distrib]
  have hsum1 :
      ∑ a : Rival, (if a ∈ rivals then c * t * d a else 0) * F (eBit a) =
        c * t * ((1 - t) * F 0 + x * (F 1 - F 0)) := by
    have hsplit : ∀ a : Rival,
        (if a ∈ rivals then c * t * d a else 0) * F (eBit a) =
          if a ∈ rivals then c * t * (d a * F 0 + (ind a * d a) * (F 1 - F 0)) else 0 := by
      intro a
      split_ifs
      · rw [hF a]; ring
      · ring
    simp_rw [hsplit, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun r => r ∈ rivals) = rivals := by ext r; simp
    rw [hfilt, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hd_sum]
  have hsum2 :
      ∑ a : Rival, (if a = B then 1 - c * t * (1 - t) else 0) * F (eBit a) =
        (1 - c * t * (1 - t)) * F (eBit B) := by
    have hite : ∀ a : Rival,
        (if a = B then 1 - c * t * (1 - t) else 0) * F (eBit a) =
          if a = B then (1 - c * t * (1 - t)) * F (eBit B) else 0 := by
      intro a; split_ifs with h <;> simp [h]
    simp_rw [hite]
    simp
  rw [hsum1, hsum2, hF B]
  ring

noncomputable def tiltedDiffAffineMap (c t indB F0 F1 : ℝ) : ℝ →ᵃ[ℝ] ℝ where
  toFun x := c * t * (x - (1 - t) * indB) * (F1 - F0)
  linear := (c * t * (F1 - F0)) • LinearMap.id
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    ring

/-! ### Part 3: `WithPhantom` helpers and measurability / integrability -/

lemma sum_withPhantom {V : Type*} [Fintype V] (f : WithPhantom V → ℝ) :
    ∑ r : WithPhantom V, f r = (∑ v : V, f (.base v)) + f .phantom := by
  rw [Fintype.sum_equiv (WithPhantom.equivOption V) f (fun o => match o with
        | some v => f (.base v)
        | none => f .phantom) (fun r => by cases r <;> rfl),
      Fintype.sum_option, add_comm]

lemma extendSelectionWithPhantom_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {i : V} {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) :
    ∀ r ∈ rivalsOf i, 0 ≤ extendSelectionWithPhantom d r := by
  intro r _
  cases r with
  | base v => exact hd.1 v
  | phantom => exact le_rfl

lemma extendSelectionWithPhantom_sum {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) :
    ∑ r ∈ rivalsOf i, extendSelectionWithPhantom d r = 1 - d i := by
  unfold rivalsOf
  have hadd := Finset.add_sum_erase Finset.univ (extendSelectionWithPhantom d)
    (Finset.mem_univ (WithPhantom.base i))
  rw [sum_withPhantom] at hadd
  change d i + ∑ r ∈ Finset.univ.erase (WithPhantom.base i), extendSelectionWithPhantom d r =
    (∑ v : V, d v) + 0 at hadd
  rw [hd.2, add_zero] at hadd
  linarith

lemma predMass_eq_sum_rivalsOf {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (d : V → ℝ) (π : PermanentOrder V) (θ : V → ℝ) (θPh : ℝ) :
    ∑ r ∈ rivalsOf i,
        (if rivalIndicatorWithPhantom π θ θPh r i = 1 then (1 : ℝ) else 0) *
          extendSelectionWithPhantom d r =
      alg1PredMass d π i := by
  unfold rivalsOf alg1PredMass
  let g : WithPhantom V → ℝ := fun r =>
    (if rivalIndicatorWithPhantom π θ θPh r i = 1 then (1 : ℝ) else 0) *
      extendSelectionWithPhantom d r
  have hadd := Finset.add_sum_erase Finset.univ g (Finset.mem_univ (WithPhantom.base i))
  have hself : rivalIndicatorWithPhantom π θ θPh (.base i) i = 0 := by
    simp [rivalIndicatorWithPhantom, rivalPrecedes, PermanentOrder.precedes]
  have hgi : g (.base i) = 0 := by simp [g, hself]
  rw [hgi, zero_add, sum_withPhantom] at hadd
  have hgph : g .phantom = 0 := by simp [g, extendSelectionWithPhantom]
  rw [hgph, add_zero] at hadd
  change ∑ r ∈ Finset.univ.erase (WithPhantom.base i), g r = _
  rw [hadd]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : π.rank j < π.rank i
  · have h1 : rivalIndicatorWithPhantom π θ θPh (.base j) i = 1 := by
      simp [rivalIndicatorWithPhantom, rivalPrecedes, PermanentOrder.precedes, hlt]
    simp [g, extendSelectionWithPhantom, h1, hlt]
  · have h0 : rivalIndicatorWithPhantom π θ θPh (.base j) i = 0 := by
      simp [rivalIndicatorWithPhantom, rivalPrecedes, PermanentOrder.precedes, hlt]
    simp [g, extendSelectionWithPhantom, h0, hlt]

lemma isProbabilityMeasure_uniformUnitMeasure : IsProbabilityMeasure uniformUnitMeasure := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · simp [Real.volume_Icc]
  · simp [Real.volume_Icc]

lemma isProbabilityMeasure_keyMeasureWithPhantom (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasureWithPhantom V) := by
  haveI : IsProbabilityMeasure uniformUnitMeasure := isProbabilityMeasure_uniformUnitMeasure
  haveI : IsProbabilityMeasure (keyMeasure V) := by dsimp [keyMeasure]; infer_instance
  dsimp [keyMeasureWithPhantom]
  infer_instance

lemma equiv_fin_eq_of_lt_iff {V : Type*} [Fintype V] {m : ℕ} (e₁ e₂ : V ≃ Fin m)
    (h : ∀ j i : V, e₁ j < e₁ i ↔ e₂ j < e₂ i) : e₁ = e₂ := by
  apply Equiv.ext; intro i; apply Fin.ext
  have hcard : ∀ e : V ≃ Fin m, (Finset.univ.filter (fun j => e j < e i)).card = (e i).val := by
    intro e
    have hbij : (Finset.univ.filter (fun j => e j < e i)).card = (Finset.Iio (e i)).card := by
      refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
      · intro j hj; simpa using hj
      · intro j₁ _ j₂ _ heq; exact e.injective heq
      · intro k hk
        refine ⟨e.symm k, ?_, e.apply_symm_apply k⟩
        simpa using hk
    rw [hbij, Fin.card_Iio]
  rw [← hcard e₁, ← hcard e₂]
  congr 1
  ext j
  simp [h j i]

lemma measurable_keyClassOfKey : Measurable keyClassOfKey := by
  unfold keyClassOfKey
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        measurable_const))

lemma permanentOrderOfKeys_eq_iff {V : Type*} [Fintype V] (θ : V → ℝ) (π : PermanentOrder V) :
    permanentOrderOfKeys θ = π ↔
      (∀ j i : V,
        (θ j < θ i ∨ (θ j = θ i ∧ Fintype.equivFin V j < Fintype.equivFin V i)) ↔
          π.rank j < π.rank i) ∧
      (∀ i : V, keyClassOfKey (θ i) = π.keyClass i) := by
  let e₀ := Fintype.equivFin V
  have hlt_iff : ∀ j i : V,
      (permanentOrderOfKeys θ).rank j < (permanentOrderOfKeys θ).rank i ↔
        (θ j < θ i ∨ (θ j = θ i ∧ e₀ j < e₀ i)) := by
    intro j i
    let f : V → Lex (ℝ × Fin (Fintype.card V)) := fun v => toLex (θ v, e₀ v)
    have h_inj : Function.Injective f := fun a b hab =>
      e₀.injective (Prod.ext_iff.mp (ofLex.injective hab)).2
    letI : LinearOrder V := LinearOrder.lift' f h_inj
    let iso : Fin (Fintype.card V) ≃o V := monoEquivOfFin V rfl
    change iso.symm j < iso.symm i ↔ _
    rw [iso.symm.lt_iff_lt]
    change f j < f i ↔ _
    exact Prod.Lex.lt_iff
  constructor
  · rintro rfl
    exact ⟨fun j i => (hlt_iff j i).symm, fun _ => rfl⟩
  · rintro ⟨hrank, hcls⟩
    have hrk : (permanentOrderOfKeys θ).rank = π.rank :=
      equiv_fin_eq_of_lt_iff _ _ fun j i => (hlt_iff j i).trans (hrank j i)
    have hkc : (permanentOrderOfKeys θ).keyClass = π.keyClass := funext hcls
    cases hπ₀ : permanentOrderOfKeys θ
    cases π
    simp_all

lemma measurable_permanentOrderOfKeys (V : Type*) [Fintype V] :
    Measurable (permanentOrderOfKeys (V := V)) := by
  refine measurable_to_countable' fun π => ?_
  have hset :
      permanentOrderOfKeys (V := V) ⁻¹' {π} =
        (⋂ j : V, ⋂ i : V,
          if π.rank j < π.rank i then
            {θ : V → ℝ | θ j < θ i ∨ (θ j = θ i ∧ Fintype.equivFin V j < Fintype.equivFin V i)}
          else
            {θ : V → ℝ | θ j < θ i ∨ (θ j = θ i ∧ Fintype.equivFin V j < Fintype.equivFin V i)}ᶜ) ∩
        (⋂ i : V, (fun θ : V → ℝ => keyClassOfKey (θ i)) ⁻¹' {π.keyClass i}) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      permanentOrderOfKeys_eq_iff]
    refine and_congr_left' (forall₂_congr fun j i => ?_)
    split_ifs with h <;> simp [h]
  rw [hset]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun i => ?_
    have hbase : MeasurableSet
        {θ : V → ℝ | θ j < θ i ∨ (θ j = θ i ∧ Fintype.equivFin V j < Fintype.equivFin V i)} := by
      have h1 : MeasurableSet {θ : V → ℝ | θ j < θ i} :=
        measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
      have h2 : MeasurableSet {θ : V → ℝ | θ j = θ i ∧ Fintype.equivFin V j < Fintype.equivFin V i} := by
        by_cases he : Fintype.equivFin V j < Fintype.equivFin V i
        · simpa [he] using measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)
        · simp [he]
      exact h1.union h2
    split_ifs
    · exact hbase
    · exact hbase.compl
  · refine MeasurableSet.iInter fun i => ?_
    exact (measurable_keyClassOfKey.comp (measurable_pi_apply i)) (measurableSet_singleton _)

lemma measurable_extendedPermanentOrder (V : Type*) [Fintype V] :
    Measurable (fun p : (V → ℝ) × ℝ => extendedPermanentOrder p.1 p.2) := by
  have hext : Measurable (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) := by
    refine measurable_pi_lambda _ fun r => ?_
    cases r with
    | base v => exact (measurable_pi_apply v).comp measurable_fst
    | phantom => exact measurable_snd
  exact (measurable_permanentOrderOfKeys (WithPhantom V)).comp hext

lemma measurable_rivalIndicatorWithPhantom {V : Type*} [Fintype V]
    (a : WithPhantom V) (i : V) :
    Measurable (fun p : (V → ℝ) × ℝ =>
      rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 a i) := by
  cases a with
  | base j =>
    have hf : Measurable (fun π : PermanentOrder V =>
        open Classical in if π.precedes j i then (1 : Fin 2) else 0) :=
      measurable_of_countable _
    have heq : (fun p : (V → ℝ) × ℝ =>
        rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 (.base j) i) =
        (fun π : PermanentOrder V =>
          open Classical in if π.precedes j i then (1 : Fin 2) else 0) ∘
          permanentOrderOfKeys ∘ Prod.fst := by
      funext p
      simp only [Function.comp_apply, rivalIndicatorWithPhantom, rivalPrecedes]
    rw [heq]
    exact hf.comp ((measurable_permanentOrderOfKeys V).comp measurable_fst)
  | phantom =>
    have hset : MeasurableSet {p : (V → ℝ) × ℝ | p.2 < p.1 i} :=
      measurableSet_lt measurable_snd ((measurable_pi_apply i).comp measurable_fst)
    exact Measurable.ite hset measurable_const measurable_const

lemma integrable_comp_of_finite {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Finite β] {μ : Measure α} [IsFiniteMeasure μ]
    {g : α → β} (hg : Measurable g) (f : β → ℝ) :
    Integrable (fun a => f (g a)) μ := by
  have hmeas : AEStronglyMeasurable (fun a => f (g a)) μ :=
    ((measurable_of_countable f).comp hg).aestronglyMeasurable
  cases isEmpty_or_nonempty β with
  | inl hempty =>
    exact Integrable.of_bound hmeas 0 (Filter.Eventually.of_forall fun a => isEmptyElim (g a))
  | inr hne =>
    haveI := Fintype.ofFinite β
    obtain ⟨b₀, _, hb₀⟩ :=
      Finset.exists_max_image Finset.univ (fun b => ‖f b‖) Finset.univ_nonempty
    exact Integrable.of_bound hmeas ‖f b₀‖
      (Filter.Eventually.of_forall fun a => hb₀ (g a) (Finset.mem_univ _))

lemma integrable_meshInterp {μ : Measure ℝ} [IsFiniteMeasure μ] (f : ℕ → ℝ) :
    Integrable (meshInterp f) μ := by
  have hcont : Continuous (meshInterp f) := by
    unfold meshInterp
    refine continuous_finset_sum _ fun k _ => continuous_const.mul ?_
    exact continuous_const.max
      (continuous_const.sub ((continuous_const.mul continuous_id).sub continuous_const).abs)
  refine Integrable.of_bound hcont.aestronglyMeasurable
    (∑ k ∈ Finset.range (meshN + 1), ‖f k‖) (Filter.Eventually.of_forall fun r => ?_)
  unfold meshInterp
  calc ‖∑ k ∈ Finset.range (meshN + 1), f k * max 0 (1 - |↑meshN * r - ↑k|)‖
      ≤ ∑ k ∈ Finset.range (meshN + 1), ‖f k * max 0 (1 - |↑meshN * r - ↑k|)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (meshN + 1), ‖f k‖ := Finset.sum_le_sum fun k _ => by
        rw [norm_mul, Real.norm_eq_abs (max _ _), abs_of_nonneg (le_max_left _ _)]
        have hle : max 0 (1 - |↑meshN * r - ↑k|) ≤ 1 :=
          max_le zero_le_one (by linarith [abs_nonneg ((meshN : ℝ) * r - (k : ℝ))])
        exact mul_le_of_le_one_right (norm_nonneg _) hle

lemma integrable_costTable_eval {μ : Measure ℝ} [IsFiniteMeasure μ]
    (T : CostTable) (τ : Fin 4) (e : Fin 2) (q : ℝ) :
    Integrable (fun v => T.eval τ e q v) μ := by
  have hknot : ∀ j : Fin 12, Integrable (fun v => T.evalAtKnot τ e j v) μ := fun j =>
    integrable_meshInterp _
  unfold CostTable.eval exposureInterp
  split_ifs
  · exact hknot 0
  · exact hknot 11
  · refine integrable_finset_sum _ fun j _ => ?_
    split_ifs
    · exact ((hknot j.castSucc).const_mul _).add ((hknot j.succ).const_mul _)
    · exact integrable_zero _ _ _

lemma integrable_lawRival_outer {V : Type*} [Fintype V]
    (T : CostTable) (q : ℝ) (i : V)
    (ν : PermanentOrder (WithPhantom V) → Measure ℝ) (a : WithPhantom V) :
    Integrable (fun p : (V → ℝ) × ℝ =>
      ∫ v : ℝ,
        T.eval ((permanentOrderOfKeys p.1).keyClass i)
          (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 a i) q v
        ∂(ν (extendedPermanentOrder p.1 p.2)))
      (keyMeasureWithPhantom V) := by
  haveI := isProbabilityMeasure_keyMeasureWithPhantom V
  let g : (V → ℝ) × ℝ → PermanentOrder V × Fin 2 × PermanentOrder (WithPhantom V) :=
    fun p => (permanentOrderOfKeys p.1,
      rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 a i,
      extendedPermanentOrder p.1 p.2)
  have hg : Measurable g :=
    ((measurable_permanentOrderOfKeys V).comp measurable_fst).prodMk
      ((measurable_rivalIndicatorWithPhantom a i).prodMk (measurable_extendedPermanentOrder V))
  exact integrable_comp_of_finite hg
    (fun s => ∫ v : ℝ, T.eval (s.1.keyClass i) s.2.1 q v ∂(ν s.2.2))

lemma integrable_of_isMeshLaw {μ : Measure ℝ} (hμ : IsMeshLaw μ) (f : ℝ → ℝ) :
    Integrable f μ := by
  haveI : IsProbabilityMeasure μ := hμ.1
  let S : Finset ℝ := (Finset.range (meshN + 1)).image meshPoint
  let g : ℝ → ℝ := fun v => ∑ y ∈ S, Set.indicator {y} (fun _ => f y) v
  have hg_meas : Measurable g :=
    Finset.measurable_sum S fun y _ => measurable_const.indicator (measurableSet_singleton y)
  have hg_bdd : ∀ v : ℝ, ‖g v‖ ≤ ∑ y ∈ S, ‖f y‖ := fun v =>
    calc ‖g v‖ ≤ ∑ y ∈ S, ‖Set.indicator {y} (fun _ => f y) v‖ := norm_sum_le _ _
      _ ≤ ∑ y ∈ S, ‖f y‖ := Finset.sum_le_sum fun y _ => by
          by_cases hv : v = y <;> simp [hv]
  have h_int_g : Integrable g μ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable _ (Filter.Eventually.of_forall hg_bdd)
  refine h_int_g.congr (hμ.2.mono fun v hv => ?_)
  rcases hv with ⟨k, hk, rfl⟩
  have hmem : meshPoint k ∈ S :=
    Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
  dsimp [g]
  rw [Finset.sum_eq_single (meshPoint k)]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · intro hnot; exact absurd hmem hnot

/-! ### Part 4: Interpolation and subdivision helpers -/

lemma interpPMF_toReal {Rival : Type*} (A₀ A₁ : PMF Rival) (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (a : Rival) :
    (interpPMF A₀ A₁ lam h0 h1 a).toReal =
      (1 - lam) * (A₀ a).toReal + lam * (A₁ a).toReal := by
  change (ENNReal.ofReal (1 - lam) * A₀ a + ENNReal.ofReal lam * A₁ a).toReal = _
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (A₀.apply_ne_top a))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (A₁.apply_ne_top a)),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr h1), ENNReal.toReal_ofReal h0]

lemma interpPMF_integral_eq {Rival : Type*} [Fintype Rival]
    [MeasurableSpace Rival] [MeasurableSingletonClass Rival]
    (A₀ A₁ : PMF Rival) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (f : Rival → ℝ) :
    ∫ a, f a ∂(interpPMF A₀ A₁ lam h0 h1).toMeasure =
      (1 - lam) * (∫ a, f a ∂A₀.toMeasure) + lam * (∫ a, f a ∂A₁.toMeasure) := by
  rw [PMF.integral_eq_sum, PMF.integral_eq_sum, PMF.integral_eq_sum]
  simp_rw [smul_eq_mul, interpPMF_toReal, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum]

lemma interpPMF_interp {Rival : Type*} (A₀ A₁ : PMF Rival)
    (lamA lamB mu : ℝ)
    (ha0 : 0 ≤ lamA) (ha1 : lamA ≤ 1)
    (hb0 : 0 ≤ lamB) (hb1 : lamB ≤ 1)
    (hm0 : 0 ≤ mu) (hm1 : mu ≤ 1) :
    ∃ (hlam0 : 0 ≤ (1 - mu) * lamA + mu * lamB) (hlam1 : (1 - mu) * lamA + mu * lamB ≤ 1),
      interpPMF (interpPMF A₀ A₁ lamA ha0 ha1) (interpPMF A₀ A₁ lamB hb0 hb1) mu hm0 hm1 =
        interpPMF A₀ A₁ ((1 - mu) * lamA + mu * lamB) hlam0 hlam1 := by
  have hl0 : 0 ≤ (1 - mu) * lamA + mu * lamB := by nlinarith
  have hl1 : (1 - mu) * lamA + mu * lamB ≤ 1 := by nlinarith
  refine ⟨hl0, hl1, ?_⟩
  ext a
  change ENNReal.ofReal (1 - mu) *
      (ENNReal.ofReal (1 - lamA) * A₀ a + ENNReal.ofReal lamA * A₁ a) +
      ENNReal.ofReal mu *
      (ENNReal.ofReal (1 - lamB) * A₀ a + ENNReal.ofReal lamB * A₁ a) =
    ENNReal.ofReal (1 - ((1 - mu) * lamA + mu * lamB)) * A₀ a +
      ENNReal.ofReal ((1 - mu) * lamA + mu * lamB) * A₁ a
  have hc0 : 1 - ((1 - mu) * lamA + mu * lamB) = (1 - mu) * (1 - lamA) + mu * (1 - lamB) := by
    ring
  have hm0' : 0 ≤ 1 - mu := sub_nonneg.mpr hm1
  have ha0' : 0 ≤ 1 - lamA := sub_nonneg.mpr ha1
  have hb0' : 0 ≤ 1 - lamB := sub_nonneg.mpr hb1
  rw [hc0, ENNReal.ofReal_add (mul_nonneg hm0' ha0') (mul_nonneg hm0 hb0'),
    ENNReal.ofReal_add (mul_nonneg hm0' ha0) (mul_nonneg hm0 hb0)]
  simp only [ENNReal.ofReal_mul hm0', ENNReal.ofReal_mul hm0]
  ring

lemma interpWeight_mem_stdSimplex {V : Type*} [Fintype V] {d₀ d₁ : V → ℝ}
    (hd₀ : d₀ ∈ stdSimplex ℝ V) (hd₁ : d₁ ∈ stdSimplex ℝ V)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    interpWeight d₀ d₁ lam ∈ stdSimplex ℝ V := by
  refine ⟨fun v => by dsimp [interpWeight]; nlinarith [hd₀.1 v, hd₁.1 v], ?_⟩
  dsimp [interpWeight]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hd₀.2, hd₁.2]
  ring

lemma integral_le_sup'_of_supp {Rival : Type*} [Fintype Rival]
    [MeasurableSpace Rival] [MeasurableSingletonClass Rival]
    (rivals : Finset Rival) (hr : rivals.Nonempty)
    (expOldCost : Rival → ℝ) (ADist : PMF Rival)
    (hA_supp : ∀ r : Rival, r ∉ rivals → ADist r = 0) :
    ∫ a, expOldCost a ∂ADist.toMeasure ≤ rivals.sup' hr expOldCost := by
  rw [PMF.integral_eq_sum]
  simp_rw [smul_eq_mul]
  calc ∑ a : Rival, (ADist a).toReal * expOldCost a
      ≤ ∑ a : Rival, (ADist a).toReal * rivals.sup' hr expOldCost := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases ha : a ∈ rivals
        · exact mul_le_mul_of_nonneg_left (Finset.le_sup' expOldCost ha) ENNReal.toReal_nonneg
        · simp [hA_supp a ha]
    _ = (∑ a : Rival, (ADist a).toReal) * rivals.sup' hr expOldCost := (Finset.sum_mul _ _ _).symm
    _ = rivals.sup' hr expOldCost := by rw [pmf_sum_toReal_eq_one ADist, one_mul]

lemma lawExpectedLocalScoreWithGamma_eq {V : Type*} [Fintype V]
    (γ : ℝ) (T : CostTable) (i : V) (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ)
    (q X : ℝ) (ν : PermanentOrder (WithPhantom V) → Measure ℝ)
    (b s σ : ℝ) (a B : WithPhantom V)
    (hν : ∀ πExt : PermanentOrder (WithPhantom V), IsMeshLaw (ν πExt)) :
    lawExpectedLocalScoreWithGamma γ T i d Z q X ν b s σ a B =
      σ * (lawExpectedGain Z ν - γ * b) +
        (b + s) * (lawRivalExpectedCost T q i ν a - T.evalBaseline q * X) -
        s * (lawPosteriorExpectedCost T q i d Z ν σ B -
          T.evalBaseline (exposureUpdate q (d i) σ) *
            indepCoverageUpdate X (d i) σ) := by
  haveI := isProbabilityMeasure_keyMeasureWithPhantom V
  have hinner : ∀ p : (V → ℝ) × ℝ,
      let π := permanentOrderOfKeys p.1
      let πExt := extendedPermanentOrder p.1 p.2
      (∫ v : ℝ,
        localScoreWithGamma γ T (π.keyClass i)
          (rivalIndicatorWithPhantom π p.1 p.2 a i)
          (rivalIndicatorWithPhantom π p.1 p.2 B i)
          (alg1PredMass d π i) (d i) (Z π) q X b s σ v
        ∂(ν πExt)) =
      σ * ((∫ v : ℝ, Z π (1 - v) ∂(ν πExt)) - γ * b) +
        (b + s) * ((∫ v : ℝ,
            T.eval (π.keyClass i) (rivalIndicatorWithPhantom π p.1 p.2 a i) q v ∂(ν πExt)) -
          T.evalBaseline q * X) -
        s * ((∫ v : ℝ,
            posteriorOp (alg1PredMass d π i) (d i) (Z π) σ
              (fun u => T.eval (π.keyClass i) (rivalIndicatorWithPhantom π p.1 p.2 B i)
                (exposureUpdate q (d i) σ) u) v ∂(ν πExt)) -
          T.evalBaseline (exposureUpdate q (d i) σ) * indepCoverageUpdate X (d i) σ) := by
    intro p π πExt
    haveI : IsProbabilityMeasure (ν πExt) := (hν πExt).1
    have hi : ∀ f : ℝ → ℝ, Integrable f (ν πExt) := integrable_of_isMeshLaw (hν πExt)
    have hpt : ∀ v : ℝ,
        localScoreWithGamma γ T (π.keyClass i)
          (rivalIndicatorWithPhantom π p.1 p.2 a i)
          (rivalIndicatorWithPhantom π p.1 p.2 B i)
          (alg1PredMass d π i) (d i) (Z π) q X b s σ v =
        ((σ * Z π (1 - v) +
          (b + s) * T.eval (π.keyClass i) (rivalIndicatorWithPhantom π p.1 p.2 a i) q v) -
          s * posteriorOp (alg1PredMass d π i) (d i) (Z π) σ
            (fun u => T.eval (π.keyClass i) (rivalIndicatorWithPhantom π p.1 p.2 B i)
              (exposureUpdate q (d i) σ) u) v) +
        (s * (T.evalBaseline (exposureUpdate q (d i) σ) * indepCoverageUpdate X (d i) σ) -
          (b + s) * (T.evalBaseline q * X) - σ * (γ * b)) := fun v => by
      unfold localScoreWithGamma; ring
    simp_rw [hpt]
    rw [integral_add (hi _) (integrable_const _),
      integral_sub (hi _) (hi _),
      integral_add (hi _) (hi _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    ring
  unfold lawExpectedLocalScoreWithGamma
  dsimp only
  simp_rw [hinner]
  let fg : (V → ℝ) × ℝ → ℝ := fun p =>
    ∫ v : ℝ, Z (permanentOrderOfKeys p.1) (1 - v) ∂(ν (extendedPermanentOrder p.1 p.2))
  let fo : (V → ℝ) × ℝ → ℝ := fun p =>
    ∫ v : ℝ, T.eval ((permanentOrderOfKeys p.1).keyClass i)
      (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 a i) q v
      ∂(ν (extendedPermanentOrder p.1 p.2))
  let fp : (V → ℝ) × ℝ → ℝ := fun p =>
    ∫ v : ℝ, posteriorOp (alg1PredMass d (permanentOrderOfKeys p.1) i) (d i)
      (Z (permanentOrderOfKeys p.1)) σ
      (fun u => T.eval ((permanentOrderOfKeys p.1).keyClass i)
        (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i)
        (exposureUpdate q (d i) σ) u) v
      ∂(ν (extendedPermanentOrder p.1 p.2))
  have hgain_int : Integrable fg (keyMeasureWithPhantom V) :=
    integrable_comp_of_finite
      (((measurable_permanentOrderOfKeys V).comp measurable_fst).prodMk
        (measurable_extendedPermanentOrder V))
      (fun s => ∫ v : ℝ, Z s.1 (1 - v) ∂(ν s.2))
  have hold_int : Integrable fo (keyMeasureWithPhantom V) := integrable_lawRival_outer T q i ν a
  have hpost_int : Integrable fp (keyMeasureWithPhantom V) :=
    integrable_comp_of_finite
      (((measurable_permanentOrderOfKeys V).comp measurable_fst).prodMk
        ((measurable_rivalIndicatorWithPhantom B i).prodMk (measurable_extendedPermanentOrder V)))
      (fun r => ∫ v : ℝ,
        posteriorOp (alg1PredMass d r.1 i) (d i) (Z r.1) σ
          (fun u => T.eval (r.1.keyClass i) r.2.1 (exposureUpdate q (d i) σ) u) v ∂(ν r.2.2))
  let cg : ℝ := γ * b
  let co : ℝ := T.evalBaseline q * X
  let cp : ℝ := T.evalBaseline (exposureUpdate q (d i) σ) * indepCoverageUpdate X (d i) σ
  have h1 : Integrable (fun p => σ * (fg p - cg)) (keyMeasureWithPhantom V) :=
    (hgain_int.sub (integrable_const cg)).const_mul σ
  have h2 : Integrable (fun p => (b + s) * (fo p - co)) (keyMeasureWithPhantom V) :=
    (hold_int.sub (integrable_const co)).const_mul (b + s)
  have h3 : Integrable (fun p => s * (fp p - cp)) (keyMeasureWithPhantom V) :=
    (hpost_int.sub (integrable_const cp)).const_mul s
  have h12 : Integrable (fun p => σ * (fg p - cg) + (b + s) * (fo p - co))
      (keyMeasureWithPhantom V) := h1.add h2
  change ∫ p, (σ * (fg p - cg) + (b + s) * (fo p - co) - s * (fp p - cp))
    ∂(keyMeasureWithPhantom V) = _
  rw [integral_sub h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub hgain_int (integrable_const cg),
    integral_sub hold_int (integrable_const co),
    integral_sub hpost_int (integrable_const cp),
    integral_const, integral_const, integral_const, probReal_univ, one_smul, one_smul, one_smul]
  rfl

lemma testValue_ge_of_pmf {γ : ℝ} {T : CostTable} {Rival : Type*} [Fintype Rival]
    [MeasurableSpace Rival] [MeasurableSingletonClass Rival]
    (rivals : Finset Rival) (hr : rivals.Nonempty)
    (q X t b s σ : ℝ) (hbs : 0 ≤ b + s)
    (expGain : ℝ) (expOldCost expNewCost : Rival → ℝ) (B : Rival)
    (ADist : PMF Rival) (hA_supp : ∀ r : Rival, r ∉ rivals → ADist r = 0) :
    σ * (expGain - γ * b) +
      (b + s) * ((∫ a, expOldCost a ∂ADist.toMeasure) - T.evalBaseline q * X) -
      s * (expNewCost B - T.evalBaseline (exposureUpdate q t σ) * indepCoverageUpdate X t σ) ≤
      testValueFromExpWithGamma γ T rivals hr q X t b s σ expGain expOldCost expNewCost B := by
  have hle := integral_le_sup'_of_supp rivals hr expOldCost ADist hA_supp
  have hmul : (b + s) * ((∫ a, expOldCost a ∂ADist.toMeasure) - T.evalBaseline q * X) ≤
      (b + s) * (rivals.sup' hr expOldCost - T.evalBaseline q * X) :=
    mul_le_mul_of_nonneg_left (by linarith) hbs
  unfold testValueFromExpWithGamma
  linarith

lemma meshTestPasses_of_pmf_family {V : Type*} [Fintype V] [DecidableEq V]
    (γ : ℝ) (T : CostTable) (i : V) (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ)
    (b s σ : ℝ) (hbs : 0 ≤ b + s)
    (hcert : ∀ q ∈ Set.Icc (0 : ℝ) exposureCap,
      ∀ X ∈ Set.Icc (exposureLower q) (exposureUpper q),
        ∀ B ∈ rivalsOf i,
          ∃ ADist : PMF (WithPhantom V),
            (∀ r : WithPhantom V, r ∉ rivalsOf i → ADist r = 0) ∧
            (∀ ν : PermanentOrder (WithPhantom V) → Measure ℝ,
              (∀ πExt : PermanentOrder (WithPhantom V), IsMeshLawFor q X (ν πExt)) →
              0 ≤ σ * (lawExpectedGain Z ν - γ * b) +
                (b + s) * ((∫ a, lawRivalExpectedCost T q i ν a ∂ADist.toMeasure) -
                  T.evalBaseline q * X) -
                s * (lawPosteriorExpectedCost T q i d Z ν σ B -
                  T.evalBaseline (exposureUpdate q (d i) σ) *
                    indepCoverageUpdate X (d i) σ))) :
    meshTestPassesWithGamma γ T i d Z b s σ := by
  intro q hq X hX ν hν B hB
  obtain ⟨ADist, hA_supp, hge⟩ := hcert q hq X hX B hB
  unfold lawTestValueWithGamma
  exact le_trans (hge ν hν) (testValue_ge_of_pmf _ _ q X (d i) b s σ hbs _ _ _ B ADist hA_supp)

lemma main_proof : S_clm_a1_tilted_old_rival := by
  unfold S_clm_a1_tilted_old_rival
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) fixedBoxTilt ∈ [0, 4]
    norm_num [fixedBoxTilt]
  · -- (1b) c * t * (1 - t) ∈ [0, 1]
    intro c t hc0 hc4 ht0 ht1
    exact tilt_prob_mem_Icc ht0 ht1 hc0 hc4
  · -- (2) Endpoint tilted distribution properties
    intro Rival _ _ rivals d t c B ht0 ht1 hc0 hc4 hd_nonneg hd_sum
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a
      exact tiltedOldRivalPMF_toReal rivals d t c B a ht0 ht1 hc0 hc4 hd_nonneg hd_sum
    · exact tiltedWeight_mem_stdSimplex rivals d t c B ht0 ht1 hc0 hc4 hd_nonneg hd_sum
    · intro a ha
      exact tiltedOldRivalPMF_eq_zero_of_not_mem rivals d t c B a ht0 ht1 hc0 hc4 hd_nonneg hd_sum ha
    · intro ht1Lt
      exact tiltedOldRivalPMF_eq_interp_of_lt_one rivals d t c B ht0 ht1Lt hc0 hc4 hd_nonneg hd_sum
    · exact tiltedOldRivalPMF_eq_pure_of_eq_one rivals d t c B ht0 ht1 hc0 hc4 hd_nonneg hd_sum
    · exact tiltedOldRivalPMF_eq_pure_of_eq_zero rivals d t c B ht0 ht1 hc0 hc4 hd_nonneg hd_sum
  · -- (3a) Eq. (29) old cost change
    intro Rival _ _ _ _ rivals d t c B ht0 ht1 hc0 hc4 hd_nonneg hd_sum T τ q v eBit
    exact tilted_old_cost_diff_eq rivals d t c B ht0 ht1 hc0 hc4 hd_nonneg hd_sum
      (fun e => T.eval τ e q v) eBit
  · -- (3b) Affinity in x
    intro T τ q v c t indB
    exact ⟨tiltedDiffAffineMap c t indB (T.eval τ 0 q v) (T.eval τ 1 q v), fun _ => rfl⟩
  · -- (3c) Specialization to WithPhantom V / def_5_4
    intro V _ _ i d hd_simplex B hB c hc0 hc4
    have ht0 : 0 ≤ d i := hd_simplex.1 i
    have ht1 : d i ≤ 1 := (mem_Icc_of_mem_stdSimplex hd_simplex i).2
    have hd_ext_nn := extendSelectionWithPhantom_nonneg (i := i) hd_simplex
    have hd_ext_sum := extendSelectionWithPhantom_sum i hd_simplex
    refine ⟨ht0, ht1, hd_ext_nn, hd_ext_sum, ?_, ?_, ?_⟩
    · intro r hr
      exact tiltedOldRivalPMF_eq_zero_of_not_mem _ _ _ _ _ r ht0 ht1 hc0 hc4 hd_ext_nn hd_ext_sum
        (by simp [Finset.insert_eq_of_mem hB, hr])
    · intro T q v π θ θPh
      have h := tilted_old_cost_diff_eq (rivalsOf i) (extendSelectionWithPhantom d) (d i) c B
        ht0 ht1 hc0 hc4 hd_ext_nn hd_ext_sum (fun e => T.eval (π.keyClass i) e q v)
        (fun r => rivalIndicatorWithPhantom π θ θPh r i)
      dsimp only at h
      rwa [predMass_eq_sum_rivalsOf] at h
    · intro T q ν hν_prob
      let A := tiltedOldRivalPMF (rivalsOf i) (extendSelectionWithPhantom d) (d i) c B
        ht0 ht1 hc0 hc4 hd_ext_nn hd_ext_sum
      have hpt : ∀ p : (V → ℝ) × ℝ,
          let π := permanentOrderOfKeys p.1
          let πExt := extendedPermanentOrder p.1 p.2
          (∑ a : WithPhantom V, (A a).toReal *
            (∫ v : ℝ, T.eval (π.keyClass i) (rivalIndicatorWithPhantom π p.1 p.2 a i) q v
              ∂(ν πExt))) -
            (∫ v : ℝ, T.eval (π.keyClass i) (rivalIndicatorWithPhantom π p.1 p.2 B i) q v
              ∂(ν πExt)) =
          ∫ v : ℝ,
            c * d i * (alg1PredMass d π i -
              (1 - d i) * (if rivalIndicatorWithPhantom π p.1 p.2 B i = 1 then (1 : ℝ) else 0)) *
              (T.eval (π.keyClass i) 1 q v - T.eval (π.keyClass i) 0 q v)
            ∂(ν πExt) := by
        intro p π πExt
        haveI := hν_prob πExt
        have hint : ∀ a : WithPhantom V, Integrable (fun v : ℝ =>
            (A a).toReal * T.eval (π.keyClass i) (rivalIndicatorWithPhantom π p.1 p.2 a i) q v)
            (ν πExt) := fun a => (integrable_costTable_eval T _ _ q).const_mul _
        simp_rw [← integral_const_mul]
        rw [← integral_finset_sum _ (fun a _ => hint a),
          ← integral_sub (integrable_finset_sum _ (fun a _ => hint a))
            (integrable_costTable_eval T _ _ q)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        have h := tilted_old_cost_diff_eq (rivalsOf i) (extendSelectionWithPhantom d) (d i) c B
          ht0 ht1 hc0 hc4 hd_ext_nn hd_ext_sum (fun e => T.eval (π.keyClass i) e q v)
          (fun r => rivalIndicatorWithPhantom π p.1 p.2 r i)
        dsimp only at h
        rw [PMF.integral_eq_sum] at h
        simp_rw [smul_eq_mul] at h
        rwa [predMass_eq_sum_rivalsOf] at h
      let F : WithPhantom V → (V → ℝ) × ℝ → ℝ := fun a p =>
        ∫ v : ℝ, T.eval ((permanentOrderOfKeys p.1).keyClass i)
          (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 a i) q v
          ∂(ν (extendedPermanentOrder p.1 p.2))
      have hF_int : ∀ a, Integrable (F a) (keyMeasureWithPhantom V) :=
        integrable_lawRival_outer T q i ν
      have hF_mul : ∀ a, (A a).toReal * ∫ p, F a p ∂(keyMeasureWithPhantom V) =
          ∫ p, (A a).toReal * F a p ∂(keyMeasureWithPhantom V) :=
        fun a => (integral_const_mul (A a).toReal (F a)).symm
      rw [PMF.integral_eq_sum]
      simp_rw [smul_eq_mul]
      change (∑ a : WithPhantom V, (A a).toReal * ∫ p, F a p ∂(keyMeasureWithPhantom V)) -
        (∫ p, F B p ∂(keyMeasureWithPhantom V)) = _
      rw [Finset.sum_congr rfl (fun a _ => hF_mul a)]
      have hF_sum : Integrable (fun p => ∑ a : WithPhantom V, (A a).toReal * F a p)
          (keyMeasureWithPhantom V) :=
        integrable_finset_sum _ fun a _ => (hF_int a).const_mul (A a).toReal
      rw [← integral_finset_sum _ (fun a _ => (hF_int a).const_mul (A a).toReal),
        ← integral_sub hF_sum (hF_int B)]
      exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  · -- (4a) Interior interpolation, re-interpolation, and subsegment tilting
    intro Rival _ _ _ _ rivals d₀ d₁ t₀ t₁ c B ht₀0 ht₀1 ht₁0 ht₁1 hc0 hc4
      hd₀_nn hd₁_nn hd₀_sum hd₁_sum
    refine ⟨?_, ?_, ?_⟩
    · intro lam h0 h1
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro a
        rw [interpPMF_toReal, tiltedOldRivalPMF_toReal, tiltedOldRivalPMF_toReal]
        rfl
      · intro r hr
        change ENNReal.ofReal (1 - lam) * _ + ENNReal.ofReal lam * _ = 0
        rw [tiltedOldRivalPMF_eq_zero_of_not_mem _ _ _ _ _ r _ _ _ _ _ _ hr,
          tiltedOldRivalPMF_eq_zero_of_not_mem _ _ _ _ _ r _ _ _ _ _ _ hr]
        simp
      · intro hlam; subst hlam; ext a
        change ENNReal.ofReal (1 - 0) * _ + ENNReal.ofReal 0 * _ = _
        simp
      · intro hlam; subst hlam; ext a
        change ENNReal.ofReal (1 - 1) * _ + ENNReal.ofReal 1 * _ = _
        simp
      · intro f
        exact interpPMF_integral_eq _ _ lam h0 h1 f
    · intro lamA lamB mu ha0 ha1 hb0 hb1 hm0 hm1
      exact interpPMF_interp _ _ lamA lamB mu ha0 ha1 hb0 hb1 hm0 hm1
    · intro lamA lamB mu ha0 ha1 hb0 hb1 hm0 hm1
      have hseg : ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
          0 ≤ (1 - lam) * t₀ + lam * t₁ ∧ (1 - lam) * t₀ + lam * t₁ ≤ 1 ∧
          (∀ r ∈ rivals, 0 ≤ interpWeight d₀ d₁ lam r) ∧
          ∑ r ∈ rivals, interpWeight d₀ d₁ lam r = 1 - ((1 - lam) * t₀ + lam * t₁) := by
        intro lam hl0 hl1
        refine ⟨by nlinarith, by nlinarith,
          fun r hr => by dsimp [interpWeight]; nlinarith [hd₀_nn r hr, hd₁_nn r hr], ?_⟩
        dsimp [interpWeight]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hd₀_sum, hd₁_sum]
        ring
      obtain ⟨htA0, htA1, hdA_nn, hdA_sum⟩ := hseg lamA ha0 ha1
      obtain ⟨htB0, htB1, hdB_nn, hdB_sum⟩ := hseg lamB hb0 hb1
      refine ⟨htA0, htA1, htB0, htB1, hdA_nn, hdB_nn, hdA_sum, hdB_sum, hm0, hm1, ?_, ?_⟩
      · intro r hr
        change ENNReal.ofReal (1 - mu) * _ + ENNReal.ofReal mu * _ = 0
        rw [tiltedOldRivalPMF_eq_zero_of_not_mem _ _ _ _ _ r _ _ _ _ _ _ hr,
          tiltedOldRivalPMF_eq_zero_of_not_mem _ _ _ _ _ r _ _ _ _ _ _ hr]
        simp
      · intro f
        exact interpPMF_integral_eq _ _ mu hm0 hm1 f
  · -- (4b) PMF dominates lower bound for testValueFromExpWithGamma
    intro γ T Rival _ _ _ rivals hr q X t b s σ hbs expGain expOldCost expNewCost B ADist hA_supp
    exact testValue_ge_of_pmf rivals hr q X t b s σ hbs expGain expOldCost expNewCost B ADist hA_supp
  · -- (4c) Linearity of lawExpectedLocalScoreWithGamma under ADist
    intro V _ _ γ T i d Z q X ν b s σ B hν ADist
    rw [PMF.integral_eq_sum, PMF.integral_eq_sum]
    simp_rw [smul_eq_mul, lawExpectedLocalScoreWithGamma_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hν]
    have h1 := pmf_sum_toReal_eq_one ADist
    have hsplit : ∀ a : WithPhantom V,
        (ADist a).toReal *
          (σ * (lawExpectedGain Z ν - γ * b) +
            (b + s) * (lawRivalExpectedCost T q i ν a - T.evalBaseline q * X) -
            s * (lawPosteriorExpectedCost T q i d Z ν σ B -
              T.evalBaseline (exposureUpdate q (d i) σ) * indepCoverageUpdate X (d i) σ)) =
        (b + s) * ((ADist a).toReal * lawRivalExpectedCost T q i ν a) +
        (ADist a).toReal *
          (σ * (lawExpectedGain Z ν - γ * b) - (b + s) * (T.evalBaseline q * X) -
            s * (lawPosteriorExpectedCost T q i d Z ν σ B -
              T.evalBaseline (exposureUpdate q (d i) σ) * indepCoverageUpdate X (d i) σ)) := by
      intro a; ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, h1, one_mul]
    ring
  · -- (4d) General (q, X, B)-dependent PMF certification of meshTestPassesWithGamma
    intro V _ _ γ T i d Z b s σ hbs hcert
    exact meshTestPasses_of_pmf_family γ T i d Z b s σ hbs hcert
  · -- (4e) Exposure-dependent subsegment tilting certification of meshTestPassesWithGamma
    intro V _ _ γ T i d₀ d₁ hd₀ hd₁ c hc0 hc4 lam hlam0 hlam1 Z b s σ hbs dLam hcert
    refine meshTestPasses_of_pmf_family γ T i dLam Z b s σ hbs ?_
    intro q hq X hX B hB
    obtain ⟨lamA, lamB, mu, ha0, hab, hb1, hm0, hm1, _, hge⟩ := hcert q hq X hX B hB
    have ha1 : lamA ≤ 1 := hab.trans hb1
    have hb0 : 0 ≤ lamB := ha0.trans hab
    have hdA := interpWeight_mem_stdSimplex hd₀ hd₁ ha0 ha1
    have hdB := interpWeight_mem_stdSimplex hd₀ hd₁ hb0 hb1
    let dA := interpWeight d₀ d₁ lamA
    let dB := interpWeight d₀ d₁ lamB
    let AA := tiltedOldRivalPMF (rivalsOf i) (extendSelectionWithPhantom dA) (dA i) c B
      (hdA.1 i) (mem_Icc_of_mem_stdSimplex hdA i).2 hc0 hc4
      (extendSelectionWithPhantom_nonneg hdA) (extendSelectionWithPhantom_sum i hdA)
    let AB := tiltedOldRivalPMF (rivalsOf i) (extendSelectionWithPhantom dB) (dB i) c B
      (hdB.1 i) (mem_Icc_of_mem_stdSimplex hdB i).2 hc0 hc4
      (extendSelectionWithPhantom_nonneg hdB) (extendSelectionWithPhantom_sum i hdB)
    refine ⟨interpPMF AA AB mu hm0 hm1, ?_, ?_⟩
    · intro r hr
      have hr' : r ∉ insert B (rivalsOf i) := by simp [Finset.insert_eq_of_mem hB, hr]
      change ENNReal.ofReal (1 - mu) * AA r + ENNReal.ofReal mu * AB r = 0
      dsimp only [AA, AB]
      rw [tiltedOldRivalPMF_eq_zero_of_not_mem _ _ _ _ _ r _ _ _ _ _ _ hr',
        tiltedOldRivalPMF_eq_zero_of_not_mem _ _ _ _ _ r _ _ _ _ _ _ hr']
      simp
    · intro ν hν
      have hint : ∫ a, lawRivalExpectedCost T q i ν a ∂(interpPMF AA AB mu hm0 hm1).toMeasure =
          ∑ a : WithPhantom V,
            interpWeight
              (tiltedWeight (rivalsOf i) (extendSelectionWithPhantom dA) (dA i) c B)
              (tiltedWeight (rivalsOf i) (extendSelectionWithPhantom dB) (dB i) c B) mu a *
              lawRivalExpectedCost T q i ν a := by
        rw [PMF.integral_eq_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_eq_mul, interpPMF_toReal]
        dsimp only [AA, AB]
        rw [tiltedOldRivalPMF_toReal, tiltedOldRivalPMF_toReal]
        rfl
      rw [hint]
      exact hge ν hν

end Proof_clm_a1_tilted_old_rival_Race2

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_a1_tilted_old_rival : S_clm_a1_tilted_old_rival := by
  exact Proof_clm_a1_tilted_old_rival_Race2.main_proof

end UL
