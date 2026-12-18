import UL.Stmt.clm_predecessor_mass_coupling
set_option autoImplicit false

namespace UL

section Helpers

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal ProbabilityTheory

/-- Uniform probability measure on `[0, 1]` in `ℝ`. -/
private noncomputable def uniformUnit : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Product measure of i.i.d. `Uniform([0, 1])` keys on a finite vertex set `V`. -/
private noncomputable def keyMeas (V : Type*) [Fintype V] : Measure (V → ℝ) :=
  Measure.pi (fun _ => uniformUnit)

private lemma uniformUnit_singleton (x : ℝ) : uniformUnit {x} = 0 := by
  rw [uniformUnit, Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null Set.inter_subset_left (measure_singleton x)

private local instance : IsProbabilityMeasure uniformUnit :=
  ⟨by
    rw [uniformUnit, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

private local instance {V : Type*} [Fintype V] : IsProbabilityMeasure (keyMeas V) :=
  Measure.pi.instIsProbabilityMeasure _

private lemma keyMeas_eq_zero_of_ne {V : Type*} [Fintype V] [DecidableEq V] {u v : V}
    (huv : u ≠ v) :
    keyMeas V {θ : V → ℝ | θ u = θ v} = 0 := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => ℝ) (fun w => w = u)
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : V => uniformUnit) (fun w => w = u)
  let S : Set (({w // w = u} → ℝ) × ({w // ¬w = u} → ℝ)) :=
    {p | p.1 (⟨u, rfl⟩ : {w // w = u}) = p.2 (⟨v, huv.symm⟩ : {w // ¬w = u})}
  have hS_meas : MeasurableSet S := by
    have hm1 : Measurable (fun p : ({w // w = u} → ℝ) × ({w // ¬w = u} → ℝ) =>
        p.1 (⟨u, rfl⟩ : {w // w = u})) :=
      (measurable_pi_apply (⟨u, rfl⟩ : {w // w = u})).comp measurable_fst
    have hm2 : Measurable (fun p : ({w // w = u} → ℝ) × ({w // ¬w = u} → ℝ) =>
        p.2 (⟨v, huv.symm⟩ : {w // ¬w = u})) :=
      (measurable_pi_apply (⟨v, huv.symm⟩ : {w // ¬w = u})).comp measurable_snd
    exact measurableSet_eq_fun hm1 hm2
  have hpre : e ⁻¹' S = {θ : V → ℝ | θ u = θ v} := by
    ext θ
    simp [S, e, MeasurableEquiv.piEquivPiSubtypeProd]
  dsimp only [keyMeas]
  rw [← hpre, hmp.measure_preimage hS_meas.nullMeasurableSet]
  rw [Measure.prod_apply hS_meas]
  have hsec : ∀ f : ({w // w = u} → ℝ),
      (Measure.pi fun _ : {w // ¬w = u} => uniformUnit) (Prod.mk f ⁻¹' S) = 0 := by
    intro f
    let target : Set ℝ := {f (⟨u, rfl⟩ : {w // w = u})}
    have hpre_f : Prod.mk f ⁻¹' S =
        (Function.eval (⟨v, huv.symm⟩ : {w // ¬w = u})) ⁻¹' target := by
      ext g
      simp only [Set.mem_preimage, S, Set.mem_setOf_eq, target, Set.mem_singleton_iff,
        Function.eval]
      exact eq_comm
    rw [hpre_f]
    have hmp_eval :=
      measurePreserving_eval (fun _ : {w // ¬w = u} => uniformUnit)
        (⟨v, huv.symm⟩ : {w // ¬w = u})
    rw [hmp_eval.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
    exact uniformUnit_singleton _
  simp only [hsec, lintegral_zero]

private lemma keyMeas_lt_real {V : Type*} [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v) :
    (keyMeas V).real {θ : V → ℝ | θ u < θ v} = 1 / 2 := by
  let A : Set (V → ℝ) := {θ | θ u < θ v}
  let B : Set (V → ℝ) := {θ | θ v < θ u}
  let E : Set (V → ℝ) := {θ | θ u = θ v}
  have hA_meas : MeasurableSet A :=
    measurableSet_lt (measurable_pi_apply u) (measurable_pi_apply v)
  have hB_meas : MeasurableSet B :=
    measurableSet_lt (measurable_pi_apply v) (measurable_pi_apply u)
  have hE_meas : MeasurableSet E :=
    measurableSet_eq_fun (measurable_pi_apply u) (measurable_pi_apply v)
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : V => ℝ) (Equiv.swap u v))
      (keyMeas V) (keyMeas V) :=
    measurePreserving_piCongrLeft (fun _ : V => uniformUnit) (Equiv.swap u v)
  have hpi : ∀ (θ : V → ℝ) (w : V),
      (MeasurableEquiv.piCongrLeft (fun _ : V => ℝ) (Equiv.swap u v) θ) w =
        θ ((Equiv.swap u v).symm w) := by
    intro θ w
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']
  have hpre : (MeasurableEquiv.piCongrLeft (fun _ : V => ℝ) (Equiv.swap u v)) ⁻¹' A = B := by
    ext θ
    have hsym : (Equiv.swap u v).symm = Equiv.swap u v := rfl
    simp only [Set.mem_preimage, A, B, Set.mem_setOf_eq, hpi, hsym, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
  have hAB : (keyMeas V).real A = (keyMeas V).real B := by
    symm
    rw [← hpre, hmp.measureReal_preimage hA_meas.nullMeasurableSet]
  have h_disj1 : Disjoint A B := by
    rw [Set.disjoint_left]
    intro θ h1 h2
    simp only [A, B, Set.mem_setOf_eq] at h1 h2
    exact lt_asymm h1 h2
  have h_disj2 : Disjoint (A ∪ B) E := by
    rw [Set.disjoint_left]
    intro θ h1 h2
    simp only [Set.mem_union, A, B, E, Set.mem_setOf_eq] at h1 h2
    rcases h1 with h1 | h1 <;> linarith
  have h_univ : (A ∪ B) ∪ E = Set.univ := by
    ext θ
    simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, E, Set.mem_setOf_eq]
    rcases lt_trichotomy (θ u) (θ v) with h | h | h <;> tauto
  have h_sum_m : keyMeas V A + keyMeas V B + keyMeas V E = 1 := by
    rw [← measure_union h_disj1 hB_meas, ← measure_union h_disj2 hE_meas, h_univ, measure_univ]
  have hE0 : keyMeas V E = 0 := keyMeas_eq_zero_of_ne huv
  rw [hE0, add_zero] at h_sum_m
  have h_sum_real : (keyMeas V).real A + (keyMeas V).real B = 1 := by
    have h1 := ENNReal.toReal_add (measure_ne_top (keyMeas V) A) (measure_ne_top (keyMeas V) B)
    rw [h_sum_m, ENNReal.toReal_one] at h1
    exact h1.symm
  linarith

private lemma keyMeas_between_real {V : Type*} [Fintype V] [DecidableEq V] {a o b : V}
    (hao : a ≠ o) (hob : o ≠ b) (hab : a ≠ b) :
    (keyMeas V).real {θ : V → ℝ | (θ a < θ o ∧ θ o < θ b) ∨ (θ b < θ o ∧ θ o < θ a)} = 1 / 3 := by
  let between (x y z : V) : Set (V → ℝ) :=
    {θ | (θ x < θ y ∧ θ y < θ z) ∨ (θ z < θ y ∧ θ y < θ x)}
  have h_meas : ∀ x y z : V, MeasurableSet (between x y z) := by
    intro x y z
    exact ((measurableSet_lt (measurable_pi_apply x) (measurable_pi_apply y)).inter
      (measurableSet_lt (measurable_pi_apply y) (measurable_pi_apply z))).union
      ((measurableSet_lt (measurable_pi_apply z) (measurable_pi_apply y)).inter
      (measurableSet_lt (measurable_pi_apply y) (measurable_pi_apply x)))
  let cyc : Equiv.Perm V := Equiv.swap a o * Equiv.swap o b
  have hcyc_a : cyc a = o := by
    dsimp [cyc]
    rw [Equiv.swap_apply_of_ne_of_ne hao hab, Equiv.swap_apply_left]
  have hcyc_o : cyc o = b := by
    dsimp [cyc]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab.symm hob.symm]
  have hcyc_b : cyc b = a := by
    dsimp [cyc]
    rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
  have hcyc_symm_o : cyc.symm o = a := cyc.symm_apply_eq.mpr hcyc_a.symm
  have hcyc_symm_b : cyc.symm b = o := cyc.symm_apply_eq.mpr hcyc_o.symm
  have hcyc_symm_a : cyc.symm a = b := cyc.symm_apply_eq.mpr hcyc_b.symm
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : V => ℝ) cyc)
      (keyMeas V) (keyMeas V) :=
    measurePreserving_piCongrLeft (fun _ : V => uniformUnit) cyc
  have hpi : ∀ (θ : V → ℝ) (v : V),
      (MeasurableEquiv.piCongrLeft (fun _ : V => ℝ) cyc θ) v = θ (cyc.symm v) := by
    intro θ v
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']
  have hpre1 : (MeasurableEquiv.piCongrLeft (fun _ : V => ℝ) cyc) ⁻¹' (between a o b) =
      between b a o := by
    ext θ
    simp only [Set.mem_preimage, between, Set.mem_setOf_eq, hpi, hcyc_symm_a, hcyc_symm_o,
      hcyc_symm_b]
  have hpre2 : (MeasurableEquiv.piCongrLeft (fun _ : V => ℝ) cyc) ⁻¹' (between b a o) =
      between o b a := by
    ext θ
    simp only [Set.mem_preimage, between, Set.mem_setOf_eq, hpi, hcyc_symm_a, hcyc_symm_o,
      hcyc_symm_b]
  have hm1 : (keyMeas V).real (between a o b) = (keyMeas V).real (between b a o) := by
    symm
    rw [← hpre1, hmp.measureReal_preimage (h_meas a o b).nullMeasurableSet]
  have hm2 : (keyMeas V).real (between b a o) = (keyMeas V).real (between o b a) := by
    symm
    rw [← hpre2, hmp.measureReal_preimage (h_meas b a o).nullMeasurableSet]
  have hd1 : Disjoint (between a o b) (between b a o) := by
    rw [Set.disjoint_left]
    intro θ h1 h2
    simp only [between, Set.mem_setOf_eq] at h1 h2
    rcases h1 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
  have hd2 : Disjoint (between a o b ∪ between b a o) (between o b a) := by
    rw [Set.disjoint_left]
    intro θ h1 h2
    simp only [Set.mem_union, between, Set.mem_setOf_eq] at h1 h2
    rcases h1 with (⟨h1, h2'⟩ | ⟨h1, h2'⟩) | (⟨h1, h2'⟩ | ⟨h1, h2'⟩) <;>
      rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
  let E : Set (V → ℝ) := {θ | θ a = θ o ∨ θ o = θ b ∨ θ a = θ b}
  have hE0 : keyMeas V E = 0 := by
    have hE_eq : E = {θ | θ a = θ o} ∪ ({θ | θ o = θ b} ∪ {θ | θ a = θ b}) := rfl
    rw [hE_eq]
    refine measure_union_null (keyMeas_eq_zero_of_ne hao)
      (measure_union_null (keyMeas_eq_zero_of_ne hob) (keyMeas_eq_zero_of_ne hab))
  have h_compl : ((between a o b ∪ between b a o) ∪ between o b a)ᶜ ⊆ E := by
    intro θ hθ
    by_contra hE
    simp only [E, Set.mem_setOf_eq, not_or] at hE
    rcases hE with ⟨h1, h2, h3⟩
    apply hθ
    simp only [Set.mem_union, between, Set.mem_setOf_eq]
    rcases lt_or_gt_of_ne h1 with hao1 | hao2 <;>
      rcases lt_or_gt_of_ne h2 with hob1 | hob2 <;>
      rcases lt_or_gt_of_ne h3 with hab1 | hab2
    · exact Or.inl (Or.inl (Or.inl ⟨hao1, hob1⟩))
    · exfalso; linarith
    · exact Or.inr (Or.inr ⟨hab1, hob2⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨hab2, hao1⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨hao2, hab1⟩))
    · exact Or.inr (Or.inl ⟨hob1, hab2⟩)
    · exfalso; linarith
    · exact Or.inl (Or.inl (Or.inr ⟨hob2, hao2⟩))
  have h_union_m : keyMeas V ((between a o b ∪ between b a o) ∪ between o b a) = 1 := by
    have hcompl0 : keyMeas V ((between a o b ∪ between b a o) ∪ between o b a)ᶜ = 0 :=
      measure_mono_null h_compl hE0
    have h_meas_u : MeasurableSet ((between a o b ∪ between b a o) ∪ between o b a) :=
      ((h_meas a o b).union (h_meas b a o)).union (h_meas o b a)
    have hprob := measure_add_measure_compl h_meas_u (μ := keyMeas V)
    rw [measure_univ, hcompl0, add_zero] at hprob
    exact hprob
  have h_sum_m :
      keyMeas V (between a o b) + keyMeas V (between b a o) + keyMeas V (between o b a) = 1 := by
    rw [← measure_union hd1 (h_meas b a o), ← measure_union hd2 (h_meas o b a), h_union_m]
  have h_sum_real :
      (keyMeas V).real (between a o b) + (keyMeas V).real (between b a o) +
        (keyMeas V).real (between o b a) = 1 := by
    have h0 : (1 : ℝ) = (1 : ℝ≥0∞).toReal := rfl
    rw [h0, ← h_sum_m,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
        (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rfl
  linarith

private theorem clm_predecessor_mass_coupling_proto
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (v₀ : V) (rival : ι → V)
    (h_inj : Function.Injective rival) (h_ne : ∀ l, rival l ≠ v₀)
    (ri rk : ι → ℝ) (W : ℝ)
    (hsum_i : ∑ l, ri l = W) (hsum_k : ∑ l, rk l = W) :
    let μ := keyMeas V
    let ind : ι → (V → ℝ) → ℝ := fun l θ => if θ (rival l) < θ v₀ then 1 else 0
    let x_i : (V → ℝ) → ℝ := fun θ => ∑ l, ri l * ind l θ
    let x_k : (V → ℝ) → ℝ := fun θ => ∑ l, rk l * ind l θ
    let d_ik : ℝ := (∑ l, |ri l - rk l|) / 12
    (∫ θ, |x_i θ - x_k θ| ∂μ ≤ 2 * d_ik) ∧
    (∫ θ, max (x_i θ - x_k θ) 0 ∂μ ≤ d_ik) := by
  intro μ ind x_i x_k d_ik
  have hI_meas : ∀ l, Measurable (ind l) := fun l =>
    Measurable.ite (measurableSet_lt (measurable_pi_apply (rival l)) (measurable_pi_apply v₀))
      measurable_const measurable_const
  have hI_int : ∀ l, Integrable (ind l) μ := fun l => by
    refine Integrable.of_bound (hI_meas l).aestronglyMeasurable 1 (ae_of_all _ fun θ => ?_)
    dsimp [ind]; split_ifs <;> norm_num
  have hI_diff_int : ∀ a b, Integrable (fun θ => |ind a θ - ind b θ|) μ := fun a b =>
    ((hI_int a).sub (hI_int b)).abs
  have hx_int : Integrable (fun θ => x_i θ - x_k θ) μ := by
    refine Integrable.sub ?_ ?_ <;>
      exact integrable_finset_sum _ fun l _ => (hI_int l).const_mul _
  have h_EI : ∀ l, ∫ θ, ind l θ ∂μ = 1 / 2 := by
    intro l
    have hset : ind l = Set.indicator {θ : V → ℝ | θ (rival l) < θ v₀} (fun _ => (1 : ℝ)) := by
      ext θ; simp [ind, Set.indicator_apply]
    rw [hset, integral_indicator (measurableSet_lt (measurable_pi_apply (rival l)) (measurable_pi_apply v₀)),
      setIntegral_const, smul_eq_mul, mul_one]
    exact keyMeas_lt_real (h_ne l)
  have h_Ediff_le : ∀ a b, ∫ θ, |ind a θ - ind b θ| ∂μ ≤ 1 / 3 := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · let B : Set (V → ℝ) :=
        {θ | (θ (rival a) < θ v₀ ∧ θ v₀ < θ (rival b)) ∨
          (θ (rival b) < θ v₀ ∧ θ v₀ < θ (rival a))}
      have hB_meas : MeasurableSet B :=
        ((measurableSet_lt (measurable_pi_apply (rival a)) (measurable_pi_apply v₀)).inter
          (measurableSet_lt (measurable_pi_apply v₀) (measurable_pi_apply (rival b)))).union
          ((measurableSet_lt (measurable_pi_apply (rival b)) (measurable_pi_apply v₀)).inter
          (measurableSet_lt (measurable_pi_apply v₀) (measurable_pi_apply (rival a))))
      have hN0 : μ ({θ : V → ℝ | θ (rival a) = θ v₀} ∪ {θ : V → ℝ | θ (rival b) = θ v₀}) = 0 :=
        measure_union_null (keyMeas_eq_zero_of_ne (h_ne a)) (keyMeas_eq_zero_of_ne (h_ne b))
      have hae : (fun θ => |ind a θ - ind b θ|) ≤ᵐ[μ] B.indicator (fun _ => (1 : ℝ)) := by
        have h_set_eq :
            {θ : V → ℝ | ¬(θ (rival a) ≠ θ v₀ ∧ θ (rival b) ≠ θ v₀)} =
              {θ : V → ℝ | θ (rival a) = θ v₀} ∪ {θ : V → ℝ | θ (rival b) = θ v₀} := by
          ext θ; simp only [Set.mem_setOf_eq, Set.mem_union, ne_eq]; tauto
        have h_ne_ae : ∀ᵐ θ ∂μ, θ (rival a) ≠ θ v₀ ∧ θ (rival b) ≠ θ v₀ := by
          rw [ae_iff, h_set_eq]
          exact hN0
        filter_upwards [h_ne_ae] with θ ⟨ha0, hb0⟩
        dsimp [ind, B]
        split_ifs with h1 h2 h2
        · simp only [sub_self, abs_zero, Set.indicator_apply]
          split_ifs <;> norm_num
        · have hlt : θ v₀ < θ (rival b) := lt_of_le_of_ne (not_lt.mp h2) hb0.symm
          simp [h1, hlt]
        · have hlt : θ v₀ < θ (rival a) := lt_of_le_of_ne (not_lt.mp h1) ha0.symm
          simp [h2, hlt]
        · simp only [sub_self, abs_zero, Set.indicator_apply]
          split_ifs <;> norm_num
      have h_int_ind : Integrable (B.indicator (fun _ => (1 : ℝ))) μ :=
        (integrable_const (1 : ℝ)).indicator hB_meas
      have h1 := integral_mono_ae (hI_diff_int a b) h_int_ind hae
      rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_one] at h1
      have hB_val : μ.real B = 1 / 3 :=
        keyMeas_between_real (h_ne a) (h_ne b).symm (fun h => hab (h_inj h))
      linarith
  let δ : ι → ℝ := fun l => ri l - rk l
  let p : ι → ℝ := fun l => max (δ l) 0
  let q : ι → ℝ := fun l => max (-δ l) 0
  have hp_nonneg : ∀ l, 0 ≤ p l := fun l => le_max_right _ _
  have hq_nonneg : ∀ l, 0 ≤ q l := fun l => le_max_right _ _
  have hδ_split : ∀ l, δ l = p l - q l := fun l => by
    dsimp [p, q]
    rcases le_total (δ l) 0 with h | h
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  have hδ_abs : ∀ l, |δ l| = p l + q l := fun l => by
    dsimp [p, q]
    rcases le_total (δ l) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  have hsum_δ : ∑ l, δ l = 0 := by
    simp only [δ, Finset.sum_sub_distrib, hsum_i, hsum_k, sub_self]
  let S : ℝ := ∑ l, p l
  have hS_eq : ∑ l, q l = S := by
    have h0 : ∑ l, (p l - q l) = 0 := by
      simpa only [← hδ_split] using hsum_δ
    rw [Finset.sum_sub_distrib] at h0
    linarith
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun l _ => hp_nonneg l
  have hS_d : S = 6 * d_ik := by
    have h1 : ∑ l, |δ l| = 12 * d_ik := by
      dsimp [d_ik, δ]; ring
    have h2 : ∑ l, |δ l| = S + ∑ l, q l := by
      simp only [hδ_abs, Finset.sum_add_distrib, S]
    linarith
  have h_abs_bound : ∫ θ, |x_i θ - x_k θ| ∂μ ≤ 2 * d_ik := by
    by_cases hS0 : S = 0
    · have hp0 : ∀ l ∈ (Finset.univ : Finset ι), p l = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hp_nonneg l).mp hS0
      have hq0 : ∀ l ∈ (Finset.univ : Finset ι), q l = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hq_nonneg l).mp (hS_eq.trans hS0)
      have hdiff0 : ∀ θ, x_i θ - x_k θ = 0 := by
        intro θ
        have hx : x_i θ - x_k θ = ∑ l, δ l * ind l θ := by
          simp only [x_i, x_k, δ, ← Finset.sum_sub_distrib, sub_mul]
        rw [hx]
        exact Finset.sum_eq_zero fun l hl => by
          rw [hδ_split, hp0 l hl, hq0 l hl]; ring
      simp only [hdiff0, abs_zero, integral_zero]
      linarith [hS_d, hS0]
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
      have h_decomp : ∀ θ,
          x_i θ - x_k θ = S⁻¹ * ∑ a, ∑ b, p a * q b * (ind a θ - ind b θ) := by
        intro θ
        have hx : x_i θ - x_k θ = ∑ a, p a * ind a θ - ∑ b, q b * ind b θ := by
          have hsub : ∀ l, ri l * ind l θ - rk l * ind l θ = p l * ind l θ - q l * ind l θ := by
            intro l
            have h := hδ_split l
            dsimp [δ] at h
            calc
              ri l * ind l θ - rk l * ind l θ = (ri l - rk l) * ind l θ := by ring
              _ = (p l - q l) * ind l θ := by rw [h]
              _ = p l * ind l θ - q l * ind l θ := by ring
          dsimp [x_i, x_k]
          rw [← Finset.sum_sub_distrib]
          simp_rw [hsub]
          rw [Finset.sum_sub_distrib]
        have h_alg : ∑ a, ∑ b, p a * q b * (ind a θ - ind b θ) =
            S * (∑ a, p a * ind a θ) - S * (∑ b, q b * ind b θ) := by
          have h1 : ∀ a b, p a * q b * (ind a θ - ind b θ) =
              (p a * ind a θ) * q b - p a * (q b * ind b θ) := fun a b => by ring
          simp_rw [h1, Finset.sum_sub_distrib]
          congr 1
          · simp_rw [← Finset.mul_sum, hS_eq]
            rw [← Finset.sum_mul]
            ring
          · simp_rw [← Finset.mul_sum]
            rw [← Finset.sum_mul]
        rw [hx, h_alg, ← mul_sub, ← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul]
      have h_pt : ∀ θ,
          |x_i θ - x_k θ| ≤ S⁻¹ * ∑ a, ∑ b, p a * q b * |ind a θ - ind b θ| := by
        intro θ
        rw [h_decomp θ, abs_mul, abs_of_nonneg (inv_nonneg.mpr hS_nonneg)]
        gcongr
        calc
          |∑ a, ∑ b, p a * q b * (ind a θ - ind b θ)|
            ≤ ∑ a, |∑ b, p a * q b * (ind a θ - ind b θ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a, ∑ b, |p a * q b * (ind a θ - ind b θ)| :=
              Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
          _ = ∑ a, ∑ b, p a * q b * |ind a θ - ind b θ| := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [abs_mul, abs_of_nonneg (mul_nonneg (hp_nonneg a) (hq_nonneg b))]
      have h_rhs_int : Integrable (fun θ => S⁻¹ * ∑ a, ∑ b, p a * q b * |ind a θ - ind b θ|) μ := by
        refine Integrable.const_mul ?_ _
        refine integrable_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ => ?_
        exact (hI_diff_int a b).const_mul _
      have h_int_mono := integral_mono hx_int.abs h_rhs_int h_pt
      have h_rhs_eval :
          ∫ θ, S⁻¹ * ∑ a, ∑ b, p a * q b * |ind a θ - ind b θ| ∂μ =
            S⁻¹ * ∑ a, ∑ b, p a * q b * ∫ θ, |ind a θ - ind b θ| ∂μ := by
        rw [integral_const_mul, integral_finset_sum _ fun a _ =>
          integrable_finset_sum _ fun b _ => (hI_diff_int a b).const_mul _]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_finset_sum _ fun b _ => (hI_diff_int a b).const_mul _]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [integral_const_mul]
      have h_sum_le :
          ∑ a, ∑ b, p a * q b * ∫ θ, |ind a θ - ind b θ| ∂μ ≤
            ∑ a, ∑ b, p a * q b * (1 / 3 : ℝ) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        exact mul_le_mul_of_nonneg_left (h_Ediff_le a b)
          (mul_nonneg (hp_nonneg a) (hq_nonneg b))
      have h_sum_eval : ∑ a, ∑ b, p a * q b * (1 / 3 : ℝ) = S * S * (1 / 3) := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hS_eq]
        rw [← Finset.sum_mul]
      rw [h_rhs_eval] at h_int_mono
      calc
        ∫ θ, |x_i θ - x_k θ| ∂μ
          ≤ S⁻¹ * ∑ a, ∑ b, p a * q b * ∫ θ, |ind a θ - ind b θ| ∂μ := h_int_mono
        _ ≤ S⁻¹ * ∑ a, ∑ b, p a * q b * (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left h_sum_le (inv_nonneg.mpr hS_nonneg)
        _ = S⁻¹ * (S * S * (1 / 3)) := by rw [h_sum_eval]
        _ = S / 3 := by
            rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul]; ring
        _ = 2 * d_ik := by linarith [hS_d]
  have h_mean_zero : ∫ θ, (x_i θ - x_k θ) ∂μ = 0 := by
    have h1 : (fun θ => x_i θ - x_k θ) = fun θ => ∑ l, δ l * ind l θ := by
      ext θ; simp only [x_i, x_k, δ, ← Finset.sum_sub_distrib, sub_mul]
    rw [h1, integral_finset_sum _ fun l _ => (hI_int l).const_mul _]
    simp_rw [integral_const_mul, h_EI, ← Finset.sum_mul, hsum_δ, zero_mul]
  have h_pos_eq : (fun θ => max (x_i θ - x_k θ) 0) =
      fun θ => (1 / 2 : ℝ) * (|x_i θ - x_k θ| + (x_i θ - x_k θ)) := by
    ext θ
    rcases le_total (x_i θ - x_k θ) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  have h_pos_bound : ∫ θ, max (x_i θ - x_k θ) 0 ∂μ ≤ d_ik := by
    rw [h_pos_eq, integral_const_mul, integral_add hx_int.abs hx_int, h_mean_zero, add_zero]
    linarith [h_abs_bound]
  exact ⟨h_abs_bound, h_pos_bound⟩

end Helpers

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_predecessor_mass_coupling : S_clm_predecessor_mass_coupling := by
  intro K V _ _ v₀ m assign h_inj h_ne t _ _ r _ hr_sum i k P x d_ik
  have hx_eq : ∀ (idx : K) (θ : V → ℝ),
      x idx θ = ∑ l : Fin m, r idx l * (if θ (assign l) < θ v₀ then 1 else 0) := by
    intro idx θ
    dsimp [x]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [mul_ite, mul_one, mul_zero]
  simp_rw [hx_eq]
  exact clm_predecessor_mass_coupling_proto v₀ assign h_inj h_ne
    (r i) (r k) (1 - t) (hr_sum i) (hr_sum k)

end UL
