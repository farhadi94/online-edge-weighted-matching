import UL.Stmt.lem_8_2
import UL.Stmt.lem_8_1
import UL.Stmt.clm_predecessor_mass_coupling
import UL.Stmt.clm_gain_potential_lipschitz
import UL.Stmt.lem_7_1
import UL.Stmt.lem_5_1
set_option autoImplicit false

namespace UL

namespace Proof_lem_8_2_Race1

open MeasureTheory Set

/-! ### Key-measure and permanent-order measurability helpers -/

private lemma isProbabilityMeasure_uniformUnit : IsProbabilityMeasure uniformUnitMeasure := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_ <;> simp [Real.volume_Icc]

private lemma isProbabilityMeasure_key (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasure V) := by
  haveI := isProbabilityMeasure_uniformUnit
  dsimp [keyMeasure]
  infer_instance

private lemma uniformUnitMeasure_eq_restrict :
    uniformUnitMeasure = volume.restrict (Icc (0 : ℝ) 1) := by
  have hIcc : volume (Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  rw [uniformUnitMeasure, ProbabilityTheory.cond, hIcc, inv_one, one_smul]

private lemma uniformUnitMeasure_singleton (c : ℝ) : uniformUnitMeasure {c} = 0 := by
  rw [uniformUnitMeasure_eq_restrict, Measure.restrict_apply (measurableSet_singleton c)]
  exact measure_mono_null inter_subset_left (by simp)

private def splitCoordEquiv {V : Type*} [DecidableEq V] (i : V) :
    (V → ℝ) ≃ᵐ ℝ × ({j : V // j ≠ i} → ℝ) where
  toFun θ := (θ i, fun j => θ j.1)
  invFun p j := if h : j = i then p.1 else p.2 ⟨j, h⟩
  left_inv θ := by ext j; by_cases h : j = i <;> simp [h]
  right_inv p := Prod.ext (by simp) (by funext j; simp [dif_neg j.2])
  measurable_toFun := Measurable.prodMk (measurable_pi_apply i)
    (measurable_pi_lambda _ fun j => measurable_pi_apply j.1)
  measurable_invFun := measurable_pi_lambda _ fun j => by
    by_cases h : j = i
    · have : (fun p : ℝ × ({k : V // k ≠ i} → ℝ) =>
          (if h' : j = i then p.1 else p.2 ⟨j, h'⟩)) = Prod.fst := by
        funext p; simp [dif_pos h]
      change Measurable (fun p : ℝ × ({k : V // k ≠ i} → ℝ) =>
        if h' : j = i then p.1 else p.2 ⟨j, h'⟩)
      rw [this]; exact measurable_fst
    · have : (fun p : ℝ × ({k : V // k ≠ i} → ℝ) =>
          (if h' : j = i then p.1 else p.2 ⟨j, h'⟩)) = fun p => p.2 ⟨j, h⟩ := by
        funext p; simp [dif_neg h]
      change Measurable (fun p : ℝ × ({k : V // k ≠ i} → ℝ) =>
        if h' : j = i then p.1 else p.2 ⟨j, h'⟩)
      rw [this]; exact (measurable_pi_apply (⟨j, h⟩ : {k : V // k ≠ i})).comp measurable_snd

private lemma measurePreserving_splitCoord_symm {V : Type*} [Fintype V] [DecidableEq V] (i : V) :
    MeasurePreserving (splitCoordEquiv i).symm
      (uniformUnitMeasure.prod (keyMeasure {j : V // j ≠ i}))
      (keyMeasure V) := by
  haveI := isProbabilityMeasure_uniformUnit
  haveI := isProbabilityMeasure_key V
  haveI := isProbabilityMeasure_key {j : V // j ≠ i}
  refine ⟨(splitCoordEquiv i).symm.measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (splitCoordEquiv i).symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (splitCoordEquiv i).symm ⁻¹' Set.univ.pi s =
      s i ×ˢ Set.univ.pi (fun j : {j : V // j ≠ i} => s j.1) := by
    ext ⟨x, f⟩
    simp only [mem_preimage, mem_univ_pi, mem_prod, splitCoordEquiv,
      MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j => ?_⟩
      simpa [dif_neg j.2] using h j.1
    · rintro ⟨hi, hf⟩ j
      by_cases hji : j = i
      · subst hji; simpa using hi
      · simpa [dif_neg hji] using hf ⟨j, hji⟩
  rw [hpre, Measure.prod_prod,
    show keyMeasure {j : V // j ≠ i} = Measure.pi (fun _ => uniformUnitMeasure) from rfl,
    Measure.pi_pi]
  symm
  let e : Option {j : V // j ≠ i} ≃ V :=
    { toFun := fun o => o.elim i Subtype.val
      invFun := fun j => if h : j = i then none else some ⟨j, h⟩
      left_inv := fun o => by cases o with | none => simp | some x => simp [x.2]
      right_inv := fun j => by by_cases h : j = i <;> simp [h] }
  rw [← Fintype.prod_equiv e (fun o => uniformUnitMeasure (s (e o)))
    (fun j => uniformUnitMeasure (s j)) (fun _ => rfl), Fintype.prod_option]
  rfl

private lemma measurePreserving_splitCoord {V : Type*} [Fintype V] [DecidableEq V] (i : V) :
    MeasurePreserving (splitCoordEquiv i) (keyMeasure V)
      (uniformUnitMeasure.prod (keyMeasure {j : V // j ≠ i})) :=
  (measurePreserving_splitCoord_symm i).symm (splitCoordEquiv i).symm

private lemma permanentOrder_ext {V : Type*} [Fintype V] {π₁ π₂ : PermanentOrder V}
    (hr : π₁.rank = π₂.rank) (hk : π₁.keyClass = π₂.keyClass) : π₁ = π₂ := by
  cases π₁; cases π₂; simp only [PermanentOrder.mk.injEq]; exact ⟨hr, hk⟩

private lemma order_equiv_fin_unique {V : Type*} [Fintype V] (r₁ r₂ : V ≃ Fin (Fintype.card V))
    (h : ∀ u v : V, r₁ u < r₁ v ↔ r₂ u < r₂ v) : r₁ = r₂ := by
  let e : Fin (Fintype.card V) ≃o Fin (Fintype.card V) :=
    { toEquiv := r₁.symm.trans r₂
      map_rel_iff' := by
        intro a b
        change r₂ (r₁.symm a) ≤ r₂ (r₁.symm b) ↔ a ≤ b
        rw [le_iff_eq_or_lt, le_iff_eq_or_lt]
        have hlt : r₂ (r₁.symm a) < r₂ (r₁.symm b) ↔ a < b := by
          have := (h (r₁.symm a) (r₁.symm b)).symm
          simpa using this
        have heq : r₂ (r₁.symm a) = r₂ (r₁.symm b) ↔ a = b := by
          simp [r₂.injective.eq_iff, r₁.symm.injective.eq_iff]
        rw [hlt, heq] }
  have hid : e = OrderIso.refl _ := Subsingleton.elim _ _
  refine Equiv.ext fun x => ?_
  have hx := congrArg (fun f : Fin (Fintype.card V) ≃o Fin (Fintype.card V) => f (r₁ x)) hid
  simpa [e] using hx.symm

private lemma permanentOrderOfKeys_lt_iff {V : Type*} [Fintype V] (θ : V → ℝ) (u v : V) :
    (permanentOrderOfKeys θ).rank u < (permanentOrderOfKeys θ).rank v ↔
      θ u < θ v ∨ (θ u = θ v ∧ Fintype.equivFin V u < Fintype.equivFin V v) := by
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let f : V → Lex (ℝ × Fin (Fintype.card V)) := fun w => toLex (θ w, e₀ w)
  have h_inj : Function.Injective f := fun a b hab =>
    e₀.injective (Prod.ext_iff.mp (ofLex.injective hab)).2
  letI : LinearOrder V := LinearOrder.lift' f h_inj
  have hiff : (permanentOrderOfKeys θ).rank u < (permanentOrderOfKeys θ).rank v ↔ f u < f v :=
    (monoEquivOfFin V rfl).symm.lt_iff_lt
  rw [hiff, Prod.Lex.lt_iff]
  rfl

private lemma permanentOrderOfKeys_lt_iff_of_injective {V : Type*} [Fintype V] {θ : V → ℝ}
    (hθ : Function.Injective θ) (u v : V) :
    (permanentOrderOfKeys θ).rank u < (permanentOrderOfKeys θ).rank v ↔ θ u < θ v := by
  rw [permanentOrderOfKeys_lt_iff]
  constructor
  · rintro (hlt | ⟨heq, hlt'⟩)
    · exact hlt
    · have : u = v := hθ heq; subst this; exact (lt_irrefl _ hlt').elim
  · intro hlt; exact Or.inl hlt

private lemma measurable_permanentOrderOfKeys (V : Type*) [Fintype V] :
    Measurable (permanentOrderOfKeys (V := V)) := by
  classical
  have hcls_meas : ∀ c : KeyClass, MeasurableSet {x : ℝ | keyClassOfKey x = c} := by
    intro c
    fin_cases c
    · convert measurableSet_Iio (a := (9 / 100 : ℝ)) using 1
      ext x; simp only [mem_setOf_eq, mem_Iio, keyClassOfKey]
      split_ifs with h1 h2 h3
      · simp [h1]
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
    · convert measurableSet_Ico (a := (9 / 100 : ℝ)) (b := (24 / 100 : ℝ)) using 1
      ext x; simp only [mem_setOf_eq, mem_Ico, keyClassOfKey]
      split_ifs with h1 h2 h3
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h1 (not_lt_of_ge h.1)⟩
      · exact iff_of_true rfl ⟨not_lt.mp h1, h2⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h.2 h2⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h.2 h2⟩
    · convert measurableSet_Ico (a := (24 / 100 : ℝ)) (b := (1 / 2 : ℝ)) using 1
      ext x; simp only [mem_setOf_eq, mem_Ico, keyClassOfKey]
      split_ifs with h1 h2 h3
      · exact ⟨fun h => absurd h (by decide), fun h => by linarith [h.1]⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h2 (not_lt_of_ge h.1)⟩
      · exact iff_of_true rfl ⟨not_lt.mp h2, h3⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h.2 h3⟩
    · convert measurableSet_Ici (a := (1 / 2 : ℝ)) using 1
      ext x; simp only [mem_setOf_eq, mem_Ici, keyClassOfKey]
      split_ifs with h1 h2 h3
      · exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩
      · exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h3 (not_lt_of_ge h)⟩
      · exact iff_of_true rfl (not_lt.mp h3)
  intro s _
  have hsub : permanentOrderOfKeys (V := V) ⁻¹' s =
      ⋃ π ∈ s, permanentOrderOfKeys (V := V) ⁻¹' {π} := by ext θ; simp
  rw [hsub]
  refine MeasurableSet.biUnion s.to_countable fun π _ => ?_
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have heq : permanentOrderOfKeys ⁻¹' {π} =
      (⋂ v : V, {θ : V → ℝ | keyClassOfKey (θ v) = π.keyClass v}) ∩
      (⋂ u : V, ⋂ v : V, {θ : V → ℝ |
        π.rank u < π.rank v ↔
          θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)}) := by
    ext θ
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_setOf_eq]
    constructor
    · intro h; subst h
      exact ⟨fun _ => rfl, fun u v => permanentOrderOfKeys_lt_iff θ u v⟩
    · rintro ⟨hcls, hord⟩
      exact permanentOrder_ext
        (order_equiv_fin_unique _ π.rank fun u v =>
          (permanentOrderOfKeys_lt_iff θ u v).trans (hord u v).symm)
        (funext hcls)
  rw [heq]
  refine MeasurableSet.inter
    (MeasurableSet.iInter fun v =>
      (hcls_meas (π.keyClass v)).preimage (measurable_pi_apply v))
    (MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_)
  have heq_lt : ∀ u v : V, MeasurableSet {θ : V → ℝ | θ u < θ v} := fun u v =>
    measurableSet_lt (measurable_pi_apply u) (measurable_pi_apply v)
  have heq_eq : ∀ u v : V, MeasurableSet {θ : V → ℝ | θ u = θ v} := fun u v =>
    measurableSet_eq_fun (f := fun θ : V → ℝ => θ u) (g := fun θ : V → ℝ => θ v)
      (measurable_pi_apply u) (measurable_pi_apply v)
  by_cases huv : π.rank u < π.rank v
  · by_cases he : e₀ u < e₀ v
    · have hs : {θ : V → ℝ | π.rank u < π.rank v ↔ θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)} =
          {θ : V → ℝ | θ u < θ v} ∪ {θ : V → ℝ | θ u = θ v} := by
        ext θ; simp [huv, he]
      rw [hs]; exact (heq_lt u v).union (heq_eq u v)
    · have hs : {θ : V → ℝ | π.rank u < π.rank v ↔ θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)} =
          {θ : V → ℝ | θ u < θ v} := by
        ext θ; simp [huv, he]
      rw [hs]; exact heq_lt u v
  · by_cases he : e₀ u < e₀ v
    · have hs : {θ : V → ℝ | π.rank u < π.rank v ↔ θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)} =
          ({θ : V → ℝ | θ u < θ v} ∪ {θ : V → ℝ | θ u = θ v})ᶜ := by
        ext θ; simp [huv, he]
      rw [hs]; exact ((heq_lt u v).union (heq_eq u v)).compl
    · have hs : {θ : V → ℝ | π.rank u < π.rank v ↔ θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)} =
          ({θ : V → ℝ | θ u < θ v})ᶜ := by
        ext θ; simp [huv, he]
      rw [hs]; exact (heq_lt u v).compl

private lemma keyMeasure_eq_zero_of_ne {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v) :
    keyMeasure V {θ : V → ℝ | θ u = θ v} = 0 := by
  classical
  haveI := isProbabilityMeasure_uniformUnit
  haveI := isProbabilityMeasure_key {j : V // j ≠ u}
  have hmp := measurePreserving_splitCoord u
  have hpre : {θ : V → ℝ | θ u = θ v} =
      (splitCoordEquiv u) ⁻¹' {p : ℝ × ({j : V // j ≠ u} → ℝ) | p.1 = p.2 ⟨v, huv.symm⟩} := rfl
  rw [hpre]
  have hmset : MeasurableSet {p : ℝ × ({j : V // j ≠ u} → ℝ) | p.1 = p.2 ⟨v, huv.symm⟩} :=
    measurableSet_eq_fun measurable_fst
      ((measurable_pi_apply (⟨v, huv.symm⟩ : {j : V // j ≠ u})).comp measurable_snd)
  rw [hmp.measure_preimage hmset.nullMeasurableSet, Measure.prod_apply_symm hmset]
  refine lintegral_eq_zero_iff ?_ |>.mpr ?_
  · exact measurable_measure_prodMk_right hmset
  · filter_upwards with f
    show uniformUnitMeasure {x : ℝ | x = f ⟨v, huv.symm⟩} = 0
    exact uniformUnitMeasure_singleton (f ⟨v, huv.symm⟩)

private lemma keyMeasure_ae_injective (V : Type*) [Fintype V] :
    ∀ᵐ θ ∂keyMeasure V, Function.Injective θ := by
  classical
  have h_all : ∀ᵐ θ ∂keyMeasure V, ∀ u v : V, u ≠ v → θ u ≠ θ v := by
    rw [ae_all_iff]; intro u; rw [ae_all_iff]; intro v
    by_cases huv : u = v
    · exact ae_of_all _ fun _ h => absurd huv h
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (keyMeasure_eq_zero_of_ne huv)] with θ hθ _
      exact hθ
  filter_upwards [h_all] with θ hθ u v heq
  by_contra hne; exact hθ u v hne heq

/-! ### Mesh points and concavity of `x ↦ Z(x) - s * P(x)` -/

private lemma meshN_pos : (0 : ℝ) < (meshN : ℝ) := by
  norm_num [meshN]

private lemma meshPoint_mem_Icc {v : ℝ} (hv : v ∈ meshPoints) :
    v ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hv with ⟨k, hk, rfl⟩
  unfold meshPoint
  exact ⟨div_nonneg (Nat.cast_nonneg k) meshN_pos.le,
    div_le_one_of_le₀ (Nat.cast_le.mpr hk) meshN_pos.le⟩

private lemma meshPoint_injective : Function.Injective meshPoint := by
  intro i j hij
  unfold meshPoint at hij
  have h : (i : ℝ) = (j : ℝ) := by
    have hm := congrArg (· * (meshN : ℝ)) hij
    dsimp only at hm
    rwa [div_mul_cancel₀ _ meshN_pos.ne', div_mul_cancel₀ _ meshN_pos.ne'] at hm
  exact Nat.cast_injective h

private lemma meshInterp_meshPoint (f : ℕ → ℝ) {k : ℕ} (hk : k ≤ meshN) :
    meshInterp f (meshPoint k) = f k := by
  unfold meshInterp
  have hkmem : k ∈ Finset.range (meshN + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  rw [Finset.sum_eq_single k]
  · unfold meshPoint
    have hne : (meshN : ℝ) ≠ 0 := meshN_pos.ne'
    have hzero : (meshN : ℝ) * ((k : ℝ) / (meshN : ℝ)) - (k : ℝ) = 0 := by
      field_simp [hne]; ring
    simp [hzero]
  · intro j _ hjk
    have hne : (meshN : ℝ) ≠ 0 := meshN_pos.ne'
    have harg : (meshN : ℝ) * meshPoint k - (j : ℝ) = (k : ℝ) - (j : ℝ) := by
      unfold meshPoint; field_simp [hne]
    rw [harg]
    have habs : 1 ≤ |(k : ℝ) - (j : ℝ)| := by
      rcases Nat.lt_or_gt_of_ne hjk with hlt | hgt
      · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        exact (by linarith : (1 : ℝ) ≤ (k : ℝ) - (j : ℝ)).trans (le_abs_self _)
      · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
        exact (by linarith : (1 : ℝ) ≤ -((k : ℝ) - (j : ℝ))).trans (neg_le_abs _)
    rw [max_eq_left (sub_nonpos.mpr habs), mul_zero]
  · intro hknot; exact absurd hkmem hknot

private lemma smoothedControl_one_sub_meshPoint {t x η v : ℝ} (hv : v ∈ meshPoints) :
    smoothedControl t x η (1 - v) = smoothedControlBreakpoint t x η v := by
  rcases hv with ⟨k, hk, rfl⟩
  let k' : ℕ := meshN - k
  have hk' : k' ≤ meshN := Nat.sub_le meshN k
  have hne : (meshN : ℝ) ≠ 0 := meshN_pos.ne'
  have hmk' : meshPoint k' = 1 - meshPoint k := by
    unfold meshPoint; dsimp [k']; rw [Nat.cast_sub hk]; field_simp [hne]
  have h1mk' : 1 - meshPoint k' = meshPoint k := by linarith
  unfold smoothedControl
  rw [← hmk', meshInterp_meshPoint _ hk', h1mk']

private noncomputable def cSlope (η v : ℝ) : ℝ :=
  if η = 0 then 1 - v else min (1 - v) (v / η)

private lemma cSlope_nonneg {η v : ℝ} (hη : 0 ≤ η) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ cSlope η v := by
  unfold cSlope
  split_ifs with h0
  · linarith
  · exact le_min (by linarith) (div_nonneg hv0 hη)

private lemma cSlope_le_one_sub {η v : ℝ} : cSlope η v ≤ 1 - v := by
  unfold cSlope
  split_ifs <;> simp

private lemma smoothedControlBreakpoint_eq {t x η v : ℝ} (hx : 0 ≤ x) :
    smoothedControlBreakpoint t x η v = t * (1 - v) + min (t * v) (x * cSlope η v) := by
  unfold smoothedControlBreakpoint cSlope
  split_ifs with h0
  · rfl
  · congr 2; rw [mul_div_assoc, mul_min_of_nonneg _ _ hx]

private lemma perspective_le_convex {G : ℝ → ℝ}
    (hG : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) G)
    {v α β x₁ x₂ a₁ a₂ : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx : 0 < α * x₁ + β * x₂)
    (ha₁0 : 0 ≤ a₁) (ha₁1 : a₁ ≤ x₁ * (1 - v))
    (ha₂0 : 0 ≤ a₂) (ha₂1 : a₂ ≤ x₂ * (1 - v)) :
    (α * x₁ + β * x₂) * G (v + (α * a₁ + β * a₂) / (α * x₁ + β * x₂)) ≤
      α * (x₁ * G (v + a₁ / x₁)) + β * (x₂ * G (v + a₂ / x₂)) := by
  by_cases h1 : α * x₁ = 0
  · rcases mul_eq_zero.mp h1 with rfl | rfl
    · have hβ1 : β = 1 := by linarith
      subst hβ1; simp
    · have ha1 : a₁ = 0 := le_antisymm (by simpa using ha₁1) ha₁0
      subst ha1
      have hβne : β ≠ 0 := by
        intro hβ0; subst hβ0; simp at hx
      simp only [mul_zero, zero_mul, zero_add, zero_div, add_zero]
      have hdiv : β * a₂ / (β * x₂) = a₂ / x₂ := mul_div_mul_left a₂ x₂ hβne
      exact le_of_eq (by rw [hdiv, mul_assoc])
  · by_cases h2 : β * x₂ = 0
    · rcases mul_eq_zero.mp h2 with rfl | rfl
      · have hα1 : α = 1 := by linarith
        subst hα1; simp
      · have ha2 : a₂ = 0 := le_antisymm (by simpa using ha₂1) ha₂0
        subst ha2
        have hαne : α ≠ 0 := by
          intro hα0; subst hα0; simp at hx
        simp only [mul_zero, zero_mul, add_zero, zero_div]
        have hdiv : α * a₁ / (α * x₁) = a₁ / x₁ := mul_div_mul_left a₁ x₁ hαne
        exact le_of_eq (by rw [hdiv, mul_assoc])
    · have hx1_pos : 0 < x₁ := lt_of_le_of_ne hx₁ fun h => h1 (by simp [← h])
      have hx2_pos : 0 < x₂ := lt_of_le_of_ne hx₂ fun h => h2 (by simp [← h])
      set x := α * x₁ + β * x₂
      let p₁ := α * x₁ / x
      let p₂ := β * x₂ / x
      let u₁ := v + a₁ / x₁
      let u₂ := v + a₂ / x₂
      have hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨add_nonneg hv.1 (div_nonneg ha₁0 hx1_pos.le), ?_⟩
        have : a₁ / x₁ ≤ 1 - v := (div_le_iff₀ hx1_pos).mpr (by linarith)
        dsimp [u₁]; linarith
      have hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨add_nonneg hv.1 (div_nonneg ha₂0 hx2_pos.le), ?_⟩
        have : a₂ / x₂ ≤ 1 - v := (div_le_iff₀ hx2_pos).mpr (by linarith)
        dsimp [u₂]; linarith
      have hp₁ : 0 ≤ p₁ := div_nonneg (mul_nonneg hα hx₁) hx.le
      have hp₂ : 0 ≤ p₂ := div_nonneg (mul_nonneg hβ hx₂) hx.le
      have hp12 : p₁ + p₂ = 1 := by
        dsimp [p₁, p₂]; field_simp [hx.ne']; rfl
      have hu_eq : p₁ * u₁ + p₂ * u₂ = v + (α * a₁ + β * a₂) / x := by
        dsimp [p₁, p₂, u₁, u₂]
        field_simp [hx.ne', hx1_pos.ne', hx2_pos.ne']
        ring
      have hcv := hG.2 hu₁ hu₂ hp₁ hp₂ hp12
      simp only [smul_eq_mul] at hcv
      rw [hu_eq] at hcv
      have hmul := mul_le_mul_of_nonneg_left hcv hx.le
      have hrhs : x * (p₁ * G u₁ + p₂ * G u₂) = α * (x₁ * G u₁) + β * (x₂ * G u₂) := by
        dsimp [p₁, p₂]; field_simp [hx.ne']
      linarith

private lemma concaveOn_score_x {t η v s : ℝ} {G : ℝ → ℝ}
    (ht0 : 0 < t) (hη : 0 ≤ η) (hv : v ∈ meshPoints)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hG_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) G)
    (hG_slope : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → G b - G a ≤ b - a) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) (1 - t))
      (fun x => smoothedControl t x η (1 - v) -
        s * posteriorOp x t (smoothedControl t x η) 1 G v) := by
  have hv_icc : v ∈ Set.Icc (0 : ℝ) 1 := meshPoint_mem_Icc hv
  have hc0 : 0 ≤ cSlope η v := cSlope_nonneg hη hv_icc.1 hv_icc.2
  have hc1 : cSlope η v ≤ 1 - v := cSlope_le_one_sub
  let A : ℝ → ℝ := fun y => min (t * v) (y * cSlope η v)
  have hval : ∀ y ∈ Set.Icc (0 : ℝ) (1 - t),
      smoothedControl t y η (1 - v) -
        s * posteriorOp y t (smoothedControl t y η) 1 G v =
      t * (1 - v) + (A y - s * (y * G (v + A y / y))) -
        s * ((1 - y) * G (v + t * (1 - v) / (1 - y))) := by
    intro y hy
    have hZ : smoothedControl t y η (1 - v) = t * (1 - v) + A y := by
      rw [smoothedControl_one_sub_meshPoint hv, smoothedControlBreakpoint_eq hy.1]
    have h1y : 1 - y ≠ 0 := by linarith [hy.2]
    have hP : posteriorOp y t (smoothedControl t y η) 1 G v =
        y * G (v + A y / y) + (1 - y) * G (v + t * (1 - v) / (1 - y)) := by
      unfold posteriorOp branchCoverage1 branchCoverage0
      dsimp only
      rw [hZ]
      have hb0 : 1 - ((1 - (y + t)) * (1 - v) + (1 - 1) * (t * (1 - v) + A y)) / (1 - y) =
          v + t * (1 - v) / (1 - y) := by
        field_simp [h1y]; ring
      rw [hb0]
      congr 1
      by_cases hy0 : y = 0
      · simp [hy0]
      · congr 2; field_simp [hy0]; ring
    rw [hZ, hP]; ring
  refine ⟨convex_Icc 0 (1 - t), fun x₁ hx₁ x₂ hx₂ α β hα hβ hαβ => ?_⟩
  simp only [smul_eq_mul]
  set x := α * x₁ + β * x₂
  have hx : x ∈ Set.Icc (0 : ℝ) (1 - t) :=
    ⟨by nlinarith [hx₁.1, hx₂.1], by nlinarith [hx₁.2, hx₂.2]⟩
  rw [hval x₁ hx₁, hval x₂ hx₂, hval x hx]
  -- Non-earlier-winner perspective convexity:
  have hB : (1 - x) * G (v + t * (1 - v) / (1 - x)) ≤
      α * ((1 - x₁) * G (v + t * (1 - v) / (1 - x₁))) +
        β * ((1 - x₂) * G (v + t * (1 - v) / (1 - x₂))) := by
    have h1x_eq : α * (1 - x₁) + β * (1 - x₂) = 1 - x := by
      dsimp [x]; nlinarith
    have ha_eq : α * (t * (1 - v)) + β * (t * (1 - v)) = t * (1 - v) := by
      rw [← add_mul, hαβ, one_mul]
    have hper := perspective_le_convex hG_conv hv_icc hα hβ hαβ
      (x₁ := 1 - x₁) (x₂ := 1 - x₂) (a₁ := t * (1 - v)) (a₂ := t * (1 - v))
      (by linarith [hx₁.2, ht0]) (by linarith [hx₂.2, ht0])
      (by linarith [hx.2, h1x_eq, ht0])
      (mul_nonneg ht0.le (by linarith [hv_icc.2]))
      (mul_le_mul_of_nonneg_right (by linarith [hx₁.2]) (by linarith [hv_icc.2]))
      (mul_nonneg ht0.le (by linarith [hv_icc.2]))
      (mul_le_mul_of_nonneg_right (by linarith [hx₂.2]) (by linarith [hv_icc.2]))
    rwa [h1x_eq, ha_eq] at hper
  -- Earlier-winner + gain concavity:
  have hA : α * (A x₁ - s * (x₁ * G (v + A x₁ / x₁))) +
        β * (A x₂ - s * (x₂ * G (v + A x₂ / x₂))) ≤
      A x - s * (x * G (v + A x / x)) := by
    have hA_bounds : ∀ y : ℝ, 0 ≤ y → 0 ≤ A y ∧ A y ≤ y * (1 - v) := fun y hy =>
      ⟨le_min (mul_nonneg ht0.le hv_icc.1) (mul_nonneg hy hc0),
        (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hc1 hy)⟩
    have ha₁ := hA_bounds x₁ hx₁.1
    have ha₂ := hA_bounds x₂ hx₂.1
    have haₓ := hA_bounds x hx.1
    set a := α * A x₁ + β * A x₂
    have ha0 : 0 ≤ a := by nlinarith [ha₁.1, ha₂.1]
    have ha_le : a ≤ A x := by
      refine le_min ?_ ?_
      · nlinarith [min_le_left (t * v) (x₁ * cSlope η v), min_le_left (t * v) (x₂ * cSlope η v)]
      · dsimp [a, x]
        nlinarith [min_le_right (t * v) (x₁ * cSlope η v), min_le_right (t * v) (x₂ * cSlope η v)]
    by_cases hx0 : x = 0
    · have hAx0 : A x = 0 := le_antisymm (by simpa [hx0] using haₓ.2) haₓ.1
      have hαx1 : α * x₁ = 0 := le_antisymm (by nlinarith [hx₂.1]) (mul_nonneg hα hx₁.1)
      have hβx2 : β * x₂ = 0 := le_antisymm (by nlinarith [hx₁.1]) (mul_nonneg hβ hx₂.1)
      have ht1 : α * (x₁ * G (v + A x₁ / x₁)) = 0 := by rw [← mul_assoc, hαx1, zero_mul]
      have ht2 : β * (x₂ * G (v + A x₂ / x₂)) = 0 := by rw [← mul_assoc, hβx2, zero_mul]
      have htx : x * G (v + A x / x) = 0 := by rw [hx0, zero_mul]
      have hrew : α * (A x₁ - s * (x₁ * G (v + A x₁ / x₁))) +
            β * (A x₂ - s * (x₂ * G (v + A x₂ / x₂))) =
          a - s * (α * (x₁ * G (v + A x₁ / x₁))) - s * (β * (x₂ * G (v + A x₂ / x₂))) := by
        dsimp [a]; ring
      rw [hrew, ht1, ht2, htx]
      linarith
    · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have hper := perspective_le_convex hG_conv hv_icc hα hβ hαβ
        hx₁.1 hx₂.1 hx_pos ha₁.1 ha₁.2 ha₂.1 ha₂.2
      have hu_a0 : 0 ≤ v + a / x := add_nonneg hv_icc.1 (div_nonneg ha0 hx_pos.le)
      have hu_le : v + a / x ≤ v + A x / x :=
        add_le_add_right (div_le_div_of_nonneg_right ha_le hx_pos.le) v
      have hu_A1 : v + A x / x ≤ 1 := by
        have : A x / x ≤ 1 - v := (div_le_iff₀ hx_pos).mpr (by linarith [haₓ.2])
        linarith
      have hsl := hG_slope (v + a / x) (v + A x / x) hu_a0 hu_le hu_A1
      have hsl_mul : x * (G (v + A x / x) - G (v + a / x)) ≤ A x - a := by
        have hdiff : v + A x / x - (v + a / x) = (A x - a) / x := by
          field_simp [hx_pos.ne']; ring
        rw [hdiff] at hsl
        have := mul_le_mul_of_nonneg_left hsl hx_pos.le
        rwa [mul_div_cancel₀ _ hx_pos.ne'] at this
      have hdiff_mul := mul_le_mul_of_nonneg_left hsl_mul hs0
      have hdiff_le : s * (A x - a) ≤ A x - a := by nlinarith
      have hper_mul : s * (x * G (v + a / x)) ≤
          s * (α * (x₁ * G (v + A x₁ / x₁)) + β * (x₂ * G (v + A x₂ / x₂))) :=
        mul_le_mul_of_nonneg_left hper hs0
      linarith
  have hBs : s * ((1 - x) * G (v + t * (1 - v) / (1 - x))) ≤
      s * (α * ((1 - x₁) * G (v + t * (1 - v) / (1 - x₁))) +
        β * ((1 - x₂) * G (v + t * (1 - v) / (1 - x₂)))) :=
    mul_le_mul_of_nonneg_left hB hs0
  have hconst : α * (t * (1 - v)) + β * (t * (1 - v)) = t * (1 - v) := by
    rw [← add_mul, hαβ, one_mul]
  linarith

/-! ### Unordered Lipschitz consequences of `clm_gain_potential_lipschitz` -/

private lemma gain_and_post_diff_le
    (h_lip : S_clm_gain_potential_lipschitz)
    {t η v : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hη : ValidSmoothingParam t η)
    (hv : v ∈ meshPoints)
    {T : CostTable} (hT : T.Valid) (τ : Fin 4) (e : Fin 2)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) maxExposure)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 - t)) (hy : y ∈ Set.Icc (0 : ℝ) (1 - t)) :
    smoothedControl t x η (1 - v) - smoothedControl t y η (1 - v) ≤
        (1 - v) * max (x - y) 0 ∧
      posteriorOp x t (smoothedControl t x η) 1 (fun u => T.eval τ e q u) v -
        posteriorOp y t (smoothedControl t y η) 1 (fun u => T.eval τ e q u) v ≤
        (1 - v) * |x - y| := by
  have hhv : 0 ≤ 1 - v := sub_nonneg.mpr (meshPoint_mem_Icc hv).2
  have hP_eq : ∀ z : ℝ,
      posteriorOp z t (smoothedControl t z η) 1 (fun u => T.eval τ e q u) v =
        z * T.eval τ e q (1 - ((z + t) * (1 - v) - smoothedControl t z η (1 - v)) / z) +
          (1 - z) * T.eval τ e q (1 - ((1 - (z + t)) * (1 - v)) / (1 - z)) := by
    intro z
    unfold posteriorOp branchCoverage1 branchCoverage0
    simp
  rw [hP_eq x, hP_eq y]
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · have h := h_lip t η ht0 ht1 hη v hv T hT τ e q hq y x hy.1 hyx hx.2
    dsimp only at h
    rw [max_eq_left (by linarith : 0 ≤ x - y), abs_of_pos (by linarith : 0 < x - y)]
    exact ⟨h.2.1, (le_abs_self _).trans h.2.2⟩
  · simp
  · have h := h_lip t η ht0 ht1 hη v hv T hT τ e q hq x y hx.1 hxy hy.2
    dsimp only at h
    rw [max_eq_right (by linarith : x - y ≤ 0), mul_zero,
      abs_of_neg (by linarith : x - y < 0)]
    refine ⟨by linarith [h.1], ?_⟩
    have hneg := neg_le_abs
      (y * T.eval τ e q (1 - ((y + t) * (1 - v) - smoothedControl t y η (1 - v)) / y) +
        (1 - y) * T.eval τ e q (1 - (1 - (y + t)) * (1 - v) / (1 - y)) -
      (x * T.eval τ e q (1 - ((x + t) * (1 - v) - smoothedControl t x η (1 - v)) / x) +
        (1 - x) * T.eval τ e q (1 - (1 - (x + t)) * (1 - v) / (1 - x))))
    linarith [hneg, h.2.2]

/-! ### Measure-theory and integrability helpers -/

private lemma isProbabilityMeasure_keyWithPhantom (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasureWithPhantom V) := by
  haveI := isProbabilityMeasure_key V
  haveI := isProbabilityMeasure_uniformUnit
  dsimp [keyMeasureWithPhantom]
  infer_instance

private lemma keyMeasure_eq_pi_restrict (V : Type*) [Fintype V] :
    keyMeasure V = Measure.pi (fun _ : V => volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  simp only [keyMeasure, uniformUnitMeasure_eq_restrict]

private lemma integrable_of_isMeshLaw {μ : Measure ℝ} (hμ : IsMeshLaw μ) (g : ℝ → ℝ) :
    Integrable g μ := by
  haveI := hμ.1
  let g' : ℝ → ℝ := fun v =>
    ∑ k ∈ Finset.range (meshN + 1), ({meshPoint k} : Set ℝ).indicator (fun _ => g (meshPoint k)) v
  have hg'_int : Integrable g' μ := by
    refine integrable_finset_sum _ fun k _ => ?_
    exact (integrable_const _).indicator (measurableSet_singleton _)
  refine hg'_int.congr ?_
  filter_upwards [hμ.2] with v hv
  rcases hv with ⟨k, hk, rfl⟩
  dsimp [g']
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [Set.indicator_of_notMem, meshPoint_injective.ne hjk.symm]
  · intro hkn
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hkn

private lemma integral_one_sub_le_of_isMeshLawFor {q X : ℝ} {μ : Measure ℝ}
    (hμ : IsMeshLawFor q X μ) :
    ∫ v : ℝ, (1 - v) ∂μ ≤ 1 - X := by
  haveI := hμ.1.1
  rw [integral_sub (integrable_const 1) (integrable_of_isMeshLaw hμ.1 (fun v => v))]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith [hμ.2.1]

private lemma integrable_comp_finite {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace β] [Finite β] {μ : Measure α} [IsFiniteMeasure μ]
    (φ : α → β) (hφ : Measurable φ) (F : β → ℝ) :
    Integrable (fun x => F (φ x)) μ := by
  classical
  haveI := Fintype.ofFinite β
  have h_eq : (fun x => F (φ x)) =
      fun x => ∑ b : β, (φ ⁻¹' {b}).indicator (fun _ => F b) x := by
    ext x
    rw [Finset.sum_eq_single (φ x)]
    · simp
    · intro b _ hbx
      simp [Set.indicator_of_notMem, Ne.symm hbx]
    · intro hx; exact absurd (Finset.mem_univ _) hx
  rw [h_eq]
  exact integrable_finset_sum _ fun b _ =>
    (integrable_const _).indicator (hφ (measurableSet_singleton b))

private lemma measurable_extendedPermanentOrder (V : Type*) [Fintype V] :
    Measurable (fun p : (V → ℝ) × ℝ => extendedPermanentOrder p.1 p.2) := by
  have hmeas : Measurable (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) :=
    measurable_pi_lambda _ fun w => match w with
      | .base v => (measurable_pi_apply v).comp measurable_fst
      | .phantom => measurable_snd
  exact (measurable_permanentOrderOfKeys (WithPhantom V)).comp hmeas

private lemma measurable_rivalIndicatorWithPhantom {V : Type*} [Fintype V]
    (i : V) (B : WithPhantom V) :
    Measurable (fun p : (V → ℝ) × ℝ =>
      rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i) := by
  classical
  cases B with
  | base j =>
    let f : PermanentOrder V → Fin 2 := fun π => if π.precedes j i then 1 else 0
    have h_eq : (fun p : (V → ℝ) × ℝ =>
        rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 (.base j) i) =
        fun p => f (permanentOrderOfKeys p.1) := by
      ext p; simp [rivalIndicatorWithPhantom, rivalPrecedes, f]
    rw [h_eq]
    exact (measurable_of_finite f).comp
      ((measurable_permanentOrderOfKeys V).comp measurable_fst)
  | phantom =>
    have h_eq : (fun p : (V → ℝ) × ℝ =>
        rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 .phantom i) =
        fun p => if p.2 < p.1 i then (1 : Fin 2) else 0 := by
      ext p; simp [rivalIndicatorWithPhantom, rivalPrecedes]
    rw [h_eq]
    exact Measurable.ite
      (measurableSet_lt measurable_snd ((measurable_pi_apply i).comp measurable_fst))
      measurable_const measurable_const

private lemma integral_fst_keyWithPhantom {V : Type*} [Fintype V]
    {g : (V → ℝ) → ℝ}
    (hprod : Integrable (fun p : (V → ℝ) × ℝ => g p.1) (keyMeasureWithPhantom V)) :
    ∫ p : (V → ℝ) × ℝ, g p.1 ∂(keyMeasureWithPhantom V) = ∫ θ, g θ ∂(keyMeasure V) := by
  haveI := isProbabilityMeasure_key V
  haveI := isProbabilityMeasure_uniformUnit
  rw [keyMeasureWithPhantom, MeasureTheory.integral_prod _ hprod]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma coupling_at_type0.{uK, uV}
    (h_cpl : S_clm_predecessor_mass_coupling.{uK, uV})
    {V : Type} [Fintype V] [DecidableEq V]
    (v₀ : V) (m : ℕ) (assign : Fin m → V)
    (h_inj : Function.Injective assign) (h_ne : ∀ l : Fin m, assign l ≠ v₀)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (r₁ r₂ : Fin m → ℝ)
    (hr₁_nn : ∀ l, 0 ≤ r₁ l) (hr₂_nn : ∀ l, 0 ≤ r₂ l)
    (hr₁_sum : ∑ l, r₁ l = 1 - t) (hr₂_sum : ∑ l, r₂ l = 1 - t) :
    (∫ θ : V → ℝ, |(∑ l : Fin m, if θ (assign l) < θ v₀ then r₁ l else 0) -
        (∑ l : Fin m, if θ (assign l) < θ v₀ then r₂ l else 0)|
        ∂keyMeasure V ≤ 2 * ((∑ l : Fin m, |r₁ l - r₂ l|) / 12)) ∧
    (∫ θ : V → ℝ, max ((∑ l : Fin m, if θ (assign l) < θ v₀ then r₁ l else 0) -
        (∑ l : Fin m, if θ (assign l) < θ v₀ then r₂ l else 0)) 0
        ∂keyMeasure V ≤ (∑ l : Fin m, |r₁ l - r₂ l|) / 12) := by
  let rU : ULift.{uK, 0} Bool → Fin m → ℝ := fun b => if b.down then r₁ else r₂
  have hrU_nn : ∀ b : ULift.{uK, 0} Bool, ∀ l : Fin m, 0 ≤ rU b l := by
    intro b l; rcases b with ⟨b⟩
    cases b with
    | false => simpa [rU] using hr₂_nn l
    | true => simpa [rU] using hr₁_nn l
  have hrU_sum : ∀ b : ULift.{uK, 0} Bool, ∑ l : Fin m, rU b l = 1 - t := by
    intro b; rcases b with ⟨b⟩
    cases b with
    | false => simpa [rU] using hr₂_sum
    | true => simpa [rU] using hr₁_sum
  unfold S_clm_predecessor_mass_coupling at h_cpl
  have hc := @h_cpl (ULift.{uK, 0} Bool) (ULift.{uV, 0} V) inferInstance inferInstance
    (ULift.up v₀) m (fun l => ULift.up (assign l))
    (fun a b hab => h_inj (congrArg ULift.down hab))
    (fun l h => h_ne l (congrArg ULift.down h))
    t ht0 ht1 rU hrU_nn hrU_sum (ULift.up true) (ULift.up false)
  let e : (V → ℝ) ≃ᵐ (ULift.{uV, 0} V → ℝ) :=
    { toFun := fun θ v => θ v.down
      invFun := fun θ' u => θ' (ULift.up u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := measurable_pi_lambda _ fun v => measurable_pi_apply v.down
      measurable_invFun := measurable_pi_lambda _ fun u => measurable_pi_apply (ULift.up u) }
  have hmp : MeasurePreserving e (keyMeasure V) (keyMeasure (ULift.{uV, 0} V)) := by
    haveI := isProbabilityMeasure_uniformUnit
    haveI := isProbabilityMeasure_key V
    haveI := isProbabilityMeasure_key (ULift.{uV, 0} V)
    refine ⟨e.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e ⁻¹' Set.univ.pi s = Set.univ.pi (fun u : V => s (ULift.up u)) := by
      ext θ
      simp only [mem_preimage, mem_univ_pi, e, MeasurableEquiv.coe_mk]
      exact ⟨fun h u => h (ULift.up u), fun h v => h v.down⟩
    rw [hpre, show keyMeasure V = Measure.pi (fun _ : V => uniformUnitMeasure) from rfl,
      Measure.pi_pi]
    exact Fintype.prod_equiv Equiv.ulift.symm
      (fun u : V => uniformUnitMeasure (s (ULift.up u)))
      (fun v : ULift.{uV, 0} V => uniformUnitMeasure (s v))
      (fun _ => rfl)
  have hpm : keyMeasure (ULift.{uV, 0} V) =
      Measure.pi (fun _ : ULift.{uV, 0} V => volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    keyMeasure_eq_pi_restrict (ULift.{uV, 0} V)
  let diffU : (ULift.{uV, 0} V → ℝ) → ℝ := fun θ =>
    (∑ l : Fin m, if θ (ULift.up (assign l)) < θ (ULift.up v₀) then r₁ l else 0) -
      (∑ l : Fin m, if θ (ULift.up (assign l)) < θ (ULift.up v₀) then r₂ l else 0)
  have h1 : (∫ θ : V → ℝ, |(∑ l : Fin m, if θ (assign l) < θ v₀ then r₁ l else 0) -
        (∑ l : Fin m, if θ (assign l) < θ v₀ then r₂ l else 0)| ∂keyMeasure V) =
      ∫ θ : ULift.{uV, 0} V → ℝ, |diffU θ| ∂keyMeasure (ULift.{uV, 0} V) :=
    hmp.integral_comp e.measurableEmbedding (fun θ => |diffU θ|)
  have h2 : (∫ θ : V → ℝ, max ((∑ l : Fin m, if θ (assign l) < θ v₀ then r₁ l else 0) -
        (∑ l : Fin m, if θ (assign l) < θ v₀ then r₂ l else 0)) 0 ∂keyMeasure V) =
      ∫ θ : ULift.{uV, 0} V → ℝ, max (diffU θ) 0 ∂keyMeasure (ULift.{uV, 0} V) :=
    hmp.integral_comp e.measurableEmbedding (fun θ => max (diffU θ) 0)
  rw [h1, h2, hpm]
  exact hc

/-! ### List and profile helpers -/

private lemma sum_range_getD_eq_sum (l : List ℝ) :
    ∑ idx ∈ Finset.range l.length, l.getD idx 0 = l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm]
    simp only [List.getD_eq_getElem?_getD] at ih
    simp [ih]

private lemma sum_getD_eq_sum {l : List ℝ} {m : ℕ} (hl : l.length ≤ m) :
    ∑ j : Fin m, l.getD j.1 0 = l.sum := by
  rw [Fin.sum_univ_eq_sum_range (fun idx => l.getD idx 0) m]
  have hsplit : ∑ idx ∈ Finset.range m, l.getD idx 0 =
      ∑ idx ∈ Finset.range l.length, l.getD idx 0 := by
    symm
    refine Finset.sum_subset (Finset.range_mono hl) fun idx _ hnot => ?_
    simp only [Finset.mem_range, not_lt] at hnot
    exact List.getD_eq_default l 0 hnot
  rw [hsplit, sum_range_getD_eq_sum]

/-! ### Algebraic helpers -/

private lemma listL1Dist_eq_sum_fin {r₁ r₂ : List ℝ} {m : ℕ}
    (h₁ : r₁.length ≤ m) (h₂ : r₂.length ≤ m) :
    listL1Dist r₁ r₂ = ∑ j : Fin m, |r₁.getD j.1 0 - r₂.getD j.1 0| := by
  unfold listL1Dist
  rw [Fin.sum_univ_eq_sum_range (fun idx => |r₁.getD idx 0 - r₂.getD idx 0|) m]
  refine Finset.sum_subset (Finset.range_mono (max_le h₁ h₂)) fun idx _ hnot => ?_
  simp only [Finset.mem_range, not_lt, max_le_iff] at hnot
  rw [List.getD_eq_default r₁ 0 hnot.1, List.getD_eq_default r₂ 0 hnot.2, sub_self, abs_zero]

private lemma rivalListDist_comm (r₁ r₂ : List ℝ) :
    rivalListDist r₁ r₂ = rivalListDist r₂ r₁ := by
  unfold rivalListDist listL1Dist
  rw [max_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

private lemma rivalListDist_nonneg (r₁ r₂ : List ℝ) :
    0 ≤ rivalListDist r₁ r₂ :=
  div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

private lemma alg1PredMass_rivalProfile_none (t : ℝ) (r : List ℝ) (m : ℕ)
    (π : PermanentOrder (Option (Fin m))) :
    alg1PredMass (rivalProfile t r m) π none =
      ∑ j : Fin m, if π.rank (some j) < π.rank none then r.getD j.1 0 else 0 := by
  unfold alg1PredMass
  rw [Fintype.sum_option]
  simp [rivalProfile]

private lemma getD_nonneg_of_mem {l : List ℝ} (hl : ∀ w ∈ l, 0 ≤ w) (idx : ℕ) :
    0 ≤ l.getD idx 0 := by
  by_cases h : idx < l.length
  · rw [List.getD_eq_getElem l 0 h]; exact hl _ (List.getElem_mem h)
  · rw [List.getD_eq_default l 0 (Nat.le_of_not_lt h)]

private lemma double_sum_antisym_offDiag {K : Type*} [DecidableEq K]
    (s : Finset K) (w a b : K → ℝ) (hw1 : ∑ k ∈ s, w k = 1) :
    ∑ k ∈ s, w k * (a k - ∑ i ∈ s, w i * a i) * b k =
      (1 / 2 : ℝ) * ∑ x ∈ s.offDiag, w x.1 * w x.2 * (a x.1 - a x.2) * (b x.1 - b x.2) := by
  have h1 : ∑ k ∈ s, w k * (a k - ∑ i ∈ s, w i * a i) * b k =
      ∑ x ∈ s ×ˢ s, w x.1 * w x.2 * (a x.1 - a x.2) * b x.1 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdiff : a k - ∑ i ∈ s, w i * a i = ∑ i ∈ s, w i * (a k - a i) := by
      calc a k - ∑ i ∈ s, w i * a i
          = (∑ i ∈ s, w i) * a k - ∑ i ∈ s, w i * a i := by rw [hw1, one_mul]
        _ = ∑ i ∈ s, w i * a k - ∑ i ∈ s, w i * a i := by rw [Finset.sum_mul]
        _ = ∑ i ∈ s, w i * (a k - a i) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
    rw [hdiff, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ x ∈ s ×ˢ s, w x.1 * w x.2 * (a x.1 - a x.2) * b x.1 =
      ∑ x ∈ s ×ˢ s, w x.1 * w x.2 * (a x.2 - a x.1) * b x.2 := by
    rw [Finset.sum_product, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have h3 : ∑ x ∈ s ×ˢ s, w x.1 * w x.2 * (a x.1 - a x.2) * (b x.1 - b x.2) =
      ∑ x ∈ s.offDiag, w x.1 * w x.2 * (a x.1 - a x.2) * (b x.1 - b x.2) := by
    rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _),
      Finset.sum_diag]
    simp
  have h4 : (∑ x ∈ s ×ˢ s, w x.1 * w x.2 * (a x.1 - a x.2) * b x.1) +
      (∑ x ∈ s ×ˢ s, w x.1 * w x.2 * (a x.2 - a x.1) * b x.2) =
      ∑ x ∈ s ×ˢ s, w x.1 * w x.2 * (a x.1 - a x.2) * (b x.1 - b x.2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  linarith

private lemma mul_diff_le_of_one_sided {a₁ a₂ b₁ b₂ B : ℝ}
    (h12 : b₁ - b₂ ≤ B) (h21 : b₂ - b₁ ≤ B) :
    (a₁ - a₂) * (b₁ - b₂) ≤ |a₁ - a₂| * B := by
  rcases le_total a₂ a₁ with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact mul_le_mul_of_nonneg_left h12 (sub_nonneg.mpr h)
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have : (a₁ - a₂) * (b₁ - b₂) = -(a₁ - a₂) * (b₂ - b₁) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h21 (by linarith)

private lemma three_min_sorted {w₁ w₂ w₃ f₁ f₂ f₃ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1)
    (hf₁ : 0 ≤ f₁) (h12 : f₁ ≤ f₂) (h23 : f₂ ≤ f₃) :
    3 * (w₁ * w₂ * f₁ + w₁ * w₃ * f₁ + w₂ * w₃ * f₂) ≤
      w₁ * f₁ + w₂ * f₂ + w₃ * f₃ := by
  have hc1 : 0 ≤ 1 - 3 * (w₁ * w₂ + w₁ * w₃ + w₂ * w₃) := by
    nlinarith [sq_nonneg (w₁ - w₂), sq_nonneg (w₂ - w₃), sq_nonneg (w₃ - w₁)]
  have hc2 : 0 ≤ w₂ + w₃ - 3 * (w₂ * w₃) := by
    have : (w₂ + w₃) ^ 2 ≤ w₂ + w₃ := by nlinarith
    nlinarith [sq_nonneg (w₂ - w₃)]
  nlinarith [mul_nonneg hf₁ hc1, mul_nonneg (sub_nonneg.mpr h12) hc2,
    mul_nonneg (sub_nonneg.mpr h23) hw₃]

private lemma three_min_unsorted {w₁ w₂ w₃ f₁ f₂ f₃ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1)
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf₃ : 0 ≤ f₃) :
    3 * (w₁ * w₂ * min f₁ f₂ + w₁ * w₃ * min f₁ f₃ + w₂ * w₃ * min f₂ f₃) ≤
      w₁ * f₁ + w₂ * f₂ + w₃ * f₃ := by
  rcases le_total f₁ f₂ with h12 | h21
  · rcases le_total f₂ f₃ with h23 | h32
    · have h13 := h12.trans h23
      rw [min_eq_left h12, min_eq_left h13, min_eq_left h23]
      exact three_min_sorted hw₁ hw₂ hw₃ hsum hf₁ h12 h23
    · rcases le_total f₁ f₃ with h13 | h31
      · rw [min_eq_left h12, min_eq_left h13, min_eq_right h32]
        linarith [three_min_sorted hw₁ hw₃ hw₂ (by linarith) hf₁ h13 h32]
      · rw [min_eq_left h12, min_eq_right h31, min_eq_right h32]
        linarith [three_min_sorted hw₃ hw₁ hw₂ (by linarith) hf₃ h31 h12]
  · rcases le_total f₁ f₃ with h13 | h31
    · have h23 := h21.trans h13
      rw [min_eq_right h21, min_eq_left h13, min_eq_left h23]
      linarith [three_min_sorted hw₂ hw₁ hw₃ (by linarith) hf₂ h21 h13]
    · rcases le_total f₂ f₃ with h23 | h32
      · rw [min_eq_right h21, min_eq_right h31, min_eq_left h23]
        linarith [three_min_sorted hw₂ hw₃ hw₁ (by linarith) hf₂ h23 h31]
      · rw [min_eq_right h21, min_eq_right h31, min_eq_right h32]
        linarith [three_min_sorted hw₃ hw₂ hw₁ (by linarith) hf₃ h32 h21]

private lemma three_weight_offDiag_min_le {K : Type*} [DecidableEq K]
    (s : Finset K) (hs : s.card ≤ 3) {ω f : K → ℝ}
    (hω0 : ∀ k ∈ s, 0 ≤ ω k) (hω1 : ∑ k ∈ s, ω k = 1)
    (hf0 : ∀ k ∈ s, 0 ≤ f k) :
    (3 / 2 : ℝ) * ∑ x ∈ s.offDiag, ω x.1 * ω x.2 * min (f x.1) (f x.2) ≤
      ∑ k ∈ s, ω k * f k := by
  have hcases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [Finset.card_eq_zero.mp h0]; simp
  · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
    have hoff : ({a} : Finset K).offDiag = ∅ := by ext ⟨x, y⟩; simp
    rw [hoff]
    simp only [Finset.sum_empty, mul_zero, Finset.sum_singleton]
    exact mul_nonneg (hω0 a (by simp)) (hf0 a (by simp))
  · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, rfl⟩
    have hoff : ({a, b} : Finset K).offDiag = {(a, b), (b, a)} := by
      ext ⟨x, y⟩; simp only [Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨rfl | rfl, rfl | rfl, hne⟩ <;> tauto
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨by tauto, by tauto, by tauto⟩
    rw [hoff, Finset.sum_pair (by simp [hab]), Finset.sum_pair hab]
    rw [Finset.sum_pair hab] at hω1
    have hmain := three_min_unsorted (w₃ := 0) (f₃ := 0)
      (hω0 a (by simp)) (hω0 b (by simp)) le_rfl (by linarith)
      (hf0 a (by simp)) (hf0 b (by simp)) le_rfl
    rw [min_comm (f b) (f a)]
    linarith
  · rcases Finset.card_eq_succ.mp h3 with ⟨a, t, hat, rfl, ht2⟩
    rcases Finset.card_eq_two.mp ht2 with ⟨b, c, hbc, rfl⟩
    have hat' := hat
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hat
    have hab : a ≠ b := hat.1
    have hac : a ≠ c := hat.2
    have hba : b ≠ a := Ne.symm hab
    have hca : c ≠ a := Ne.symm hac
    have hcb : c ≠ b := Ne.symm hbc
    have hoff : ({a, b, c} : Finset K).offDiag =
        {(a, b), (a, c), (b, a), (b, c), (c, a), (c, b)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl | rfl | rfl, rfl | rfl | rfl, hne⟩
        · exact absurd rfl hne
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact absurd rfl hne
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
        · exact absurd rfl hne
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl), hab⟩
        · exact ⟨Or.inl rfl, Or.inr (Or.inr rfl), hac⟩
        · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl, hba⟩
        · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hbc⟩
        · exact ⟨Or.inr (Or.inr rfl), Or.inl rfl, hca⟩
        · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), hcb⟩
    rw [hoff,
      Finset.sum_insert (by simp [hab, hac, hbc, hba, hca, hcb]),
      Finset.sum_insert (by simp [hab, hac, hbc, hba, hca, hcb]),
      Finset.sum_insert (by simp [hab, hac, hbc, hba, hca, hcb]),
      Finset.sum_insert (by simp [hab, hac, hbc, hba, hca, hcb]),
      Finset.sum_pair (by simp [hab, hac, hbc, hba, hca, hcb]),
      Finset.sum_insert hat', Finset.sum_pair hbc]
    rw [Finset.sum_insert hat', Finset.sum_pair hbc] at hω1
    have hmain := three_min_unsorted
      (hω0 a (by simp)) (hω0 b (by simp)) (hω0 c (by simp)) (by linarith)
      (hf0 a (by simp)) (hf0 b (by simp)) (hf0 c (by simp))
    rw [min_comm (f b) (f a), min_comm (f c) (f a), min_comm (f c) (f b)]
    linarith

private lemma am_hm_weights
    {K : Type*} (s : Finset K) {lam p : K → ℝ} {u : ℝ}
    (hlam0 : ∀ k ∈ s, 0 ≤ lam k) (hlam1 : ∑ k ∈ s, lam k = 1)
    (hp0 : ∀ k ∈ s, 0 ≤ p k) (hpu : ∀ k ∈ s, p k ≤ u) (hu : u < 1) :
    ∃ (mu : K → ℝ) (pStar : ℝ),
      (∀ k ∈ s, 0 ≤ mu k) ∧
      ∑ k ∈ s, mu k = 1 ∧
      pStar = ∑ k ∈ s, mu k * p k ∧
      (∀ k ∈ s, mu k * (1 - p k) = lam k * (1 - pStar)) ∧
      ∑ k ∈ s, lam k * p k ≤ pStar ∧
      pStar ≤ u := by
  let denom := ∑ j ∈ s, lam j / (1 - p j)
  let mu : K → ℝ := fun k => (lam k / (1 - p k)) / denom
  let pStar := ∑ k ∈ s, mu k * p k
  have h1mp_pos : ∀ k ∈ s, 0 < 1 - p k := fun k hk => sub_pos.mpr ((hpu k hk).trans_lt hu)
  have h_denom_pos : 0 < denom := by
    have h_le : (1 : ℝ) ≤ denom := by
      calc (1 : ℝ) = ∑ j ∈ s, lam j := hlam1.symm
        _ ≤ ∑ j ∈ s, lam j / (1 - p j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [le_div_iff₀ (h1mp_pos j hj)]
          nlinarith [hlam0 j hj, hp0 j hj]
    linarith
  have hmu0 : ∀ k ∈ s, 0 ≤ mu k := fun k hk =>
    div_nonneg (div_nonneg (hlam0 k hk) (h1mp_pos k hk).le) h_denom_pos.le
  have hmu1 : ∑ k ∈ s, mu k = 1 := by
    dsimp [mu]; rw [← Finset.sum_div, div_self h_denom_pos.ne']
  have h1mps_eq : 1 - pStar = 1 / denom := by
    have hsum1 : ∑ k ∈ s, mu k * (1 - p k) = 1 - pStar := by
      calc ∑ k ∈ s, mu k * (1 - p k)
          = ∑ k ∈ s, (mu k - mu k * p k) := Finset.sum_congr rfl fun _ _ => by ring
        _ = 1 - pStar := by rw [Finset.sum_sub_distrib, hmu1]
    have hsum2 : ∑ k ∈ s, mu k * (1 - p k) = 1 / denom := by
      calc ∑ k ∈ s, mu k * (1 - p k)
          = ∑ k ∈ s, (lam k / denom) := Finset.sum_congr rfl fun k hk => by
              dsimp [mu]; field_simp [(h1mp_pos k hk).ne']
        _ = 1 / denom := by rw [← Finset.sum_div, hlam1]
    linarith
  have hrel : ∀ k ∈ s, mu k * (1 - p k) = lam k * (1 - pStar) := by
    intro k hk; rw [h1mps_eq]; dsimp [mu]; field_simp [(h1mp_pos k hk).ne']
  have hp_le : ∑ k ∈ s, lam k * p k ≤ pStar := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun k => Real.sqrt (lam k * (1 - p k)))
      (fun k => Real.sqrt (lam k / (1 - p k)))
    have h_lhs : ∑ k ∈ s, Real.sqrt (lam k * (1 - p k)) * Real.sqrt (lam k / (1 - p k)) = 1 := by
      calc ∑ k ∈ s, Real.sqrt (lam k * (1 - p k)) * Real.sqrt (lam k / (1 - p k))
          = ∑ k ∈ s, lam k := Finset.sum_congr rfl fun k hk => by
              rw [← Real.sqrt_mul (mul_nonneg (hlam0 k hk) (h1mp_pos k hk).le)]
              have : lam k * (1 - p k) * (lam k / (1 - p k)) = lam k ^ 2 := by
                field_simp [(h1mp_pos k hk).ne']
              rw [this, Real.sqrt_sq (hlam0 k hk)]
        _ = 1 := hlam1
    have h_sq1 : ∑ k ∈ s, (Real.sqrt (lam k * (1 - p k))) ^ 2 = 1 - ∑ k ∈ s, lam k * p k := by
      calc ∑ k ∈ s, (Real.sqrt (lam k * (1 - p k))) ^ 2
          = ∑ k ∈ s, (lam k - lam k * p k) := Finset.sum_congr rfl fun k hk => by
              rw [Real.sq_sqrt (mul_nonneg (hlam0 k hk) (h1mp_pos k hk).le)]; ring
        _ = 1 - ∑ k ∈ s, lam k * p k := by rw [Finset.sum_sub_distrib, hlam1]
    have h_sq2 : ∑ k ∈ s, (Real.sqrt (lam k / (1 - p k))) ^ 2 = denom :=
      Finset.sum_congr rfl fun k hk =>
        Real.sq_sqrt (div_nonneg (hlam0 k hk) (h1mp_pos k hk).le)
    rw [h_lhs, h_sq1, h_sq2, one_pow] at hcs
    have h_inv : 1 / denom ≤ 1 - ∑ k ∈ s, lam k * p k := (div_le_iff₀ h_denom_pos).mpr hcs
    linarith
  have hp_u : pStar ≤ u := by
    calc pStar ≤ ∑ k ∈ s, mu k * u :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hpu k hk) (hmu0 k hk)
      _ = u := by rw [← Finset.sum_mul, hmu1, one_mul]
  exact ⟨mu, pStar, hmu0, hmu1, rfl, hrel, hp_le, hp_u⟩

private lemma exists_interp_weights
    {K : Type*} [DecidableEq K] (s : Finset K) (hs_card : s.card ≤ 3)
    {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ sec7M)
    (r : K → List ℝ) (lam p f : K → ℝ)
    (hlam0 : ∀ k ∈ s, 0 ≤ lam k) (hlam1 : ∑ k ∈ s, lam k = 1)
    (hp : ∀ k ∈ s, ValidAuxPrice t (p k))
    (hf : ∀ k ∈ s, ValidAuxAllowance (f k))
    (hfee : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → FeeIneq t (r i) (r k) (p i) (p k) (f i) (f k)) :
    ∃ (pStar : ℝ) (ω : K → ℝ),
      avgPrice s lam p ≤ pStar ∧
      ValidAuxPrice t pStar ∧
      (∀ k ∈ s, 0 ≤ ω k) ∧
      ∑ k ∈ s, ω k = 1 ∧
      pStar = ∑ k ∈ s, ω k * p k ∧
      ∀ (c : ℝ) (hc : 0 ≤ c) (G P : K → ℝ),
        (∀ i ∈ s, ∀ k ∈ s, i ≠ k → G i - G k ≤ c * rivalListDist (r i) (r k)) →
        (∀ i ∈ s, ∀ k ∈ s, i ≠ k → P i - P k ≤ 2 * c * rivalListDist (r i) (r k)) →
        ∑ k ∈ s, ω k * (G k - (1 - p k) * P k) -
            ∑ k ∈ s, lam k * (G k - (1 - pStar) * P k) ≤
          t * c * ∑ k ∈ s, ω k * f k := by
  have hM_pos : 0 < sec7M := by norm_num [sec7M, sec7MQ]
  have habs_div : ∀ a b : ℝ, t * |a / t - b / t| = |a - b| := by
    intro a b
    rw [← sub_div, abs_div, abs_of_pos ht_pos, mul_div_cancel₀ _ ht_pos.ne']
  by_cases ht_half : sec7M / 2 ≤ t
  · refine ⟨avgPrice s lam p, lam, le_rfl, ?_, hlam0, hlam1, rfl, ?_⟩
    · refine ⟨Finset.sum_nonneg fun k hk => mul_nonneg (hlam0 k hk) (hp k hk).1, ?_⟩
      calc ∑ k ∈ s, lam k * p k ≤ ∑ k ∈ s, lam k * (t / sec7M) :=
            Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hp k hk).2 (hlam0 k hk)
        _ = t / sec7M := by rw [← Finset.sum_mul, hlam1, one_mul]
    · intro c hc G P _ hP_diff
      have hmax : max (1 / 2 : ℝ) (1 - t / sec7M) = 1 / 2 := by
        apply max_eq_left
        have : 1 / 2 ≤ t / sec7M := by rw [le_div_iff₀ hM_pos]; linarith
        linarith
      have hlhs : ∑ k ∈ s, lam k * (G k - (1 - p k) * P k) -
            ∑ k ∈ s, lam k * (G k - (1 - avgPrice s lam p) * P k) =
          (1 / 2 : ℝ) * ∑ x ∈ s.offDiag,
            lam x.1 * lam x.2 * (p x.1 - p x.2) * (P x.1 - P x.2) := by
        rw [← Finset.sum_sub_distrib, ← double_sum_antisym_offDiag s lam p P hlam1]
        exact Finset.sum_congr rfl fun k _ => by unfold avgPrice; ring
      rw [hlhs]
      have hterm : ∀ x ∈ s.offDiag,
          lam x.1 * lam x.2 * (p x.1 - p x.2) * (P x.1 - P x.2) ≤
            t * c * (3 * (lam x.1 * lam x.2 * min (f x.1) (f x.2))) := by
        intro x hx
        rcases Finset.mem_offDiag.mp hx with ⟨h1, h2, hne⟩
        have hf_ineq := hfee x.1 h1 x.2 h2 hne
        unfold FeeIneq at hf_ineq
        rw [hmax] at hf_ineq
        have hfee_mul : rivalListDist (r x.1) (r x.2) * |p x.1 - p x.2| ≤
            (3 / 2 : ℝ) * t * min (f x.1) (f x.2) := by
          have := mul_le_mul_of_nonneg_left hf_ineq ht_pos.le
          have hrew : t * (rivalListDist (r x.1) (r x.2) * |p x.1 / t - p x.2 / t|) =
              rivalListDist (r x.1) (r x.2) * |p x.1 - p x.2| := by
            rw [mul_left_comm, habs_div]
          linarith
        have hP21 : P x.2 - P x.1 ≤ 2 * c * rivalListDist (r x.1) (r x.2) := by
          rw [rivalListDist_comm]; exact hP_diff x.2 h2 x.1 h1 hne.symm
        have hprod := mul_diff_le_of_one_sided (a₁ := p x.1) (a₂ := p x.2)
          (hP_diff x.1 h1 x.2 h2 hne) hP21
        have hw_nn : 0 ≤ lam x.1 * lam x.2 := mul_nonneg (hlam0 x.1 h1) (hlam0 x.2 h2)
        calc lam x.1 * lam x.2 * (p x.1 - p x.2) * (P x.1 - P x.2)
            = (lam x.1 * lam x.2) * ((p x.1 - p x.2) * (P x.1 - P x.2)) := by ring
          _ ≤ (lam x.1 * lam x.2) * (|p x.1 - p x.2| * (2 * c * rivalListDist (r x.1) (r x.2))) :=
              mul_le_mul_of_nonneg_left hprod hw_nn
          _ = 2 * c * (lam x.1 * lam x.2) * (rivalListDist (r x.1) (r x.2) * |p x.1 - p x.2|) := by ring
          _ ≤ 2 * c * (lam x.1 * lam x.2) * ((3 / 2 : ℝ) * t * min (f x.1) (f x.2)) :=
              mul_le_mul_of_nonneg_left hfee_mul (by nlinarith)
          _ = t * c * (3 * (lam x.1 * lam x.2 * min (f x.1) (f x.2))) := by ring
      calc (1 / 2 : ℝ) * ∑ x ∈ s.offDiag, lam x.1 * lam x.2 * (p x.1 - p x.2) * (P x.1 - P x.2)
          ≤ (1 / 2 : ℝ) * ∑ x ∈ s.offDiag,
              t * c * (3 * (lam x.1 * lam x.2 * min (f x.1) (f x.2))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)
        _ = t * c * ((3 / 2 : ℝ) * ∑ x ∈ s.offDiag,
              lam x.1 * lam x.2 * min (f x.1) (f x.2)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
        _ ≤ t * c * ∑ k ∈ s, lam k * f k :=
            mul_le_mul_of_nonneg_left
              (three_weight_offDiag_min_le s hs_card hlam0 hlam1 hf)
              (mul_nonneg ht_pos.le hc)
  · push_neg at ht_half
    have hu_lt_half : t / sec7M < 1 / 2 := (div_lt_iff₀ hM_pos).mpr (by linarith)
    obtain ⟨mu, pStar, hmu0, hmu1, hpStar_eq, hrel, hpbar_le, hpStar_le⟩ :=
      am_hm_weights s hlam0 hlam1 (fun k hk => (hp k hk).1) (fun k hk => (hp k hk).2)
        (by linarith)
    have hpStar_nn : 0 ≤ pStar := by
      rw [hpStar_eq]
      exact Finset.sum_nonneg fun k hk => mul_nonneg (hmu0 k hk) (hp k hk).1
    have h1mps_ge : 1 - t / sec7M ≤ 1 - pStar := by linarith
    have h1mps_pos : 0 < 1 - pStar := by linarith
    refine ⟨pStar, mu, hpbar_le, ⟨hpStar_nn, hpStar_le⟩, hmu0, hmu1, hpStar_eq, ?_⟩
    intro c hc G P hG_diff _
    have hmax : max (1 / 2 : ℝ) (1 - t / sec7M) = 1 - t / sec7M :=
      max_eq_right (by linarith)
    have hmu_sub_lam : ∀ k ∈ s, mu k - lam k = mu k * (p k - pStar) / (1 - pStar) := by
      intro k hk
      rw [eq_div_iff h1mps_pos.ne']
      linarith [hrel k hk]
    have hlhs : ∑ k ∈ s, mu k * (G k - (1 - p k) * P k) -
          ∑ k ∈ s, lam k * (G k - (1 - pStar) * P k) =
        (1 / (2 * (1 - pStar))) * ∑ x ∈ s.offDiag,
          mu x.1 * mu x.2 * (p x.1 - p x.2) * (G x.1 - G x.2) := by
      have hsub : ∑ k ∈ s, mu k * (G k - (1 - p k) * P k) -
            ∑ k ∈ s, lam k * (G k - (1 - pStar) * P k) =
          (1 / (1 - pStar)) * ∑ k ∈ s, mu k * (p k - pStar) * G k := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hr := hrel k hk
        have hd := hmu_sub_lam k hk
        calc mu k * (G k - (1 - p k) * P k) - lam k * (G k - (1 - pStar) * P k)
            = (mu k - lam k) * G k - (mu k * (1 - p k) - lam k * (1 - pStar)) * P k := by ring
          _ = (mu k * (p k - pStar) / (1 - pStar)) * G k := by rw [hd, hr, sub_self, zero_mul, sub_zero]
          _ = 1 / (1 - pStar) * (mu k * (p k - pStar) * G k) := by ring
      rw [hsub, hpStar_eq, double_sum_antisym_offDiag s mu p G hmu1, ← hpStar_eq]
      field_simp [h1mps_pos.ne'] <;> ring
    rw [hlhs]
    have hterm : ∀ x ∈ s.offDiag,
        mu x.1 * mu x.2 * (p x.1 - p x.2) * (G x.1 - G x.2) ≤
          t * c * (1 - pStar) * (3 * (mu x.1 * mu x.2 * min (f x.1) (f x.2))) := by
      intro x hx
      rcases Finset.mem_offDiag.mp hx with ⟨h1, h2, hne⟩
      have hf_ineq := hfee x.1 h1 x.2 h2 hne
      unfold FeeIneq at hf_ineq
      rw [hmax] at hf_ineq
      have hmin_nn : 0 ≤ min (f x.1) (f x.2) := le_min (hf x.1 h1) (hf x.2 h2)
      have hfee_mul : rivalListDist (r x.1) (r x.2) * |p x.1 - p x.2| ≤
          3 * t * (1 - pStar) * min (f x.1) (f x.2) := by
        have hmul := mul_le_mul_of_nonneg_left hf_ineq ht_pos.le
        have hrew : t * (rivalListDist (r x.1) (r x.2) * |p x.1 / t - p x.2 / t|) =
            rivalListDist (r x.1) (r x.2) * |p x.1 - p x.2| := by
          rw [mul_left_comm, habs_div]
        have hstep : 3 * min (f x.1) (f x.2) * (1 - t / sec7M) ≤
            3 * min (f x.1) (f x.2) * (1 - pStar) :=
          mul_le_mul_of_nonneg_left h1mps_ge (by linarith)
        have hstep2 := mul_le_mul_of_nonneg_left hstep ht_pos.le
        linarith
      have hG21 : G x.2 - G x.1 ≤ c * rivalListDist (r x.1) (r x.2) := by
        rw [rivalListDist_comm]; exact hG_diff x.2 h2 x.1 h1 hne.symm
      have hprod := mul_diff_le_of_one_sided (a₁ := p x.1) (a₂ := p x.2)
        (hG_diff x.1 h1 x.2 h2 hne) hG21
      have hw_nn : 0 ≤ mu x.1 * mu x.2 := mul_nonneg (hmu0 x.1 h1) (hmu0 x.2 h2)
      calc mu x.1 * mu x.2 * (p x.1 - p x.2) * (G x.1 - G x.2)
          = (mu x.1 * mu x.2) * ((p x.1 - p x.2) * (G x.1 - G x.2)) := by ring
        _ ≤ (mu x.1 * mu x.2) * (|p x.1 - p x.2| * (c * rivalListDist (r x.1) (r x.2))) :=
            mul_le_mul_of_nonneg_left hprod hw_nn
        _ = c * (mu x.1 * mu x.2) * (rivalListDist (r x.1) (r x.2) * |p x.1 - p x.2|) := by ring
        _ ≤ c * (mu x.1 * mu x.2) * (3 * t * (1 - pStar) * min (f x.1) (f x.2)) :=
            mul_le_mul_of_nonneg_left hfee_mul (mul_nonneg hc hw_nn)
        _ = t * c * (1 - pStar) * (3 * (mu x.1 * mu x.2 * min (f x.1) (f x.2))) := by ring
    calc (1 / (2 * (1 - pStar))) * ∑ x ∈ s.offDiag,
            mu x.1 * mu x.2 * (p x.1 - p x.2) * (G x.1 - G x.2)
        ≤ (1 / (2 * (1 - pStar))) * ∑ x ∈ s.offDiag,
            t * c * (1 - pStar) * (3 * (mu x.1 * mu x.2 * min (f x.1) (f x.2))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = t * c * ((3 / 2 : ℝ) * ∑ x ∈ s.offDiag,
            mu x.1 * mu x.2 * min (f x.1) (f x.2)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          field_simp [h1mps_pos.ne']
      _ ≤ t * c * ∑ k ∈ s, mu k * f k :=
          mul_le_mul_of_nonneg_left
            (three_weight_offDiag_min_le s hs_card hmu0 hmu1 hf)
            (mul_nonneg ht_pos.le hc)

end Proof_lem_8_2_Race1

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_lem_8_2 (h_lem_8_1 : S_lem_8_1) (h_clm_predecessor_mass_coupling : S_clm_predecessor_mass_coupling) (h_clm_gain_potential_lipschitz : S_clm_gain_potential_lipschitz) (h_lem_7_1 : S_lem_7_1) (h_lem_5_1 : S_lem_5_1) : S_lem_8_2 := by
  classical
  intro T hT t ht_pos ht_le η hη K s hs_card r rStar lam p f
    hr_nonneg hr_sum hlam_nonneg hlam_sum hrStar hp hf htest hfee
  have hM_lt1 : sec7M < 1 := by norm_num [sec7M, sec7MQ]
  have hM_pos : 0 < sec7M := by norm_num [sec7M, sec7MQ]
  have ht_lt1 : t < 1 := ht_le.trans_lt hM_lt1
  have htM_le1 : t / sec7M ≤ 1 := (div_le_one hM_pos).mpr ht_le
  obtain ⟨pStar, ω, hpbar_le, hpStar_valid, hω0, hω1, hpStar_eq, hmix⟩ :=
    Proof_lem_8_2_Race1.exists_interp_weights s hs_card ht_pos ht_le r lam p f
      hlam_nonneg hlam_sum hp hf hfee
  refine ⟨pStar, hpbar_le, hpStar_valid, ?_⟩
  intro m hrStar_len hr_len dStar q hq X hX ν hν B hB
  let V := Option (Fin m)
  let dk : K → V → ℝ := fun k => rivalProfile t (r k) m
  let Zk : K → PermanentOrder V → ℝ → ℝ :=
    fun k π => smoothedControl t (alg1PredMass (dk k) π none) η
  let Zstar : PermanentOrder V → ℝ → ℝ :=
    fun π => smoothedControl t (alg1PredMass dStar π none) η
  let xk : K → PermanentOrder V → ℝ := fun k π => alg1PredMass (dk k) π none
  let xstar : PermanentOrder V → ℝ := fun π => alg1PredMass dStar π none
  let qNew : ℝ := exposureUpdate q t 1
  have hqNew_mem : qNew ∈ Set.Icc (0 : ℝ) maxExposure := by
    dsimp only [qNew, exposureUpdate]
    have hcap : exposureCap = maxExposure := by
      norm_num [exposureCap, maxExposure, maxExposureQ, exposureKnotsQ]
    refine ⟨le_min (by linarith [hq.1, hq.2]) (by linarith [hq.1]), ?_⟩
    rw [← hcap]; exact min_le_left _ _
  have h1X_nn : 0 ≤ 1 - X := by
    have : X ≤ 1 := hX.2.trans (min_le_left _ _)
    linarith
  have hxk_mem : ∀ k ∈ s, ∀ π : PermanentOrder V, xk k π ∈ Set.Icc (0 : ℝ) (1 - t) := by
    intro k hk π
    dsimp [xk, dk]
    rw [Proof_lem_8_2_Race1.alg1PredMass_rivalProfile_none]
    refine ⟨Finset.sum_nonneg fun j _ => ?_, ?_⟩
    · split_ifs
      · exact Proof_lem_8_2_Race1.getD_nonneg_of_mem (hr_nonneg k hk) j.1
      · exact le_rfl
    · calc ∑ j : Fin m, (if π.rank (some j) < π.rank none then (r k).getD j.1 0 else 0)
          ≤ ∑ j : Fin m, (r k).getD j.1 0 := Finset.sum_le_sum fun j _ => by
              split_ifs
              · exact le_rfl
              · exact Proof_lem_8_2_Race1.getD_nonneg_of_mem (hr_nonneg k hk) j.1
        _ = (r k).sum := Proof_lem_8_2_Race1.sum_getD_eq_sum (hr_len k hk)
        _ = 1 - t := hr_sum k hk
  have hxstar_eq : ∀ π : PermanentOrder V, xstar π = ∑ k ∈ s, lam k * xk k π := by
    intro π
    dsimp [xstar, dStar, xk, dk]
    rw [Proof_lem_8_2_Race1.alg1PredMass_rivalProfile_none]
    calc ∑ j : Fin m, (if π.rank (some j) < π.rank none then rStar.getD j.1 0 else 0)
        = ∑ j : Fin m, ∑ k ∈ s,
            lam k * (if π.rank (some j) < π.rank none then (r k).getD j.1 0 else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs
          · exact (hrStar j.1).symm
          · simp
      _ = ∑ k ∈ s, lam k *
            ∑ j : Fin m, (if π.rank (some j) < π.rank none then (r k).getD j.1 0 else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ k ∈ s, lam k * alg1PredMass (rivalProfile t (r k) m) π none := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Proof_lem_8_2_Race1.alg1PredMass_rivalProfile_none]
  -- Integrability over `keyMeasureWithPhantom V` via finite state factorization:
  haveI := Proof_lem_8_2_Race1.isProbabilityMeasure_keyWithPhantom V
  haveI := Proof_lem_8_2_Race1.isProbabilityMeasure_key V
  let φ : (V → ℝ) × ℝ → PermanentOrder V × PermanentOrder (WithPhantom V) × Fin 2 :=
    fun p => (permanentOrderOfKeys p.1, extendedPermanentOrder p.1 p.2,
      rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B none)
  have hφ_meas : Measurable φ :=
    ((Proof_lem_8_2_Race1.measurable_permanentOrderOfKeys V).comp measurable_fst).prodMk
      ((Proof_lem_8_2_Race1.measurable_extendedPermanentOrder V).prodMk
        (Proof_lem_8_2_Race1.measurable_rivalIndicatorWithPhantom none B))
  let gFun : (PermanentOrder V → ℝ) → (V → ℝ) × ℝ → ℝ := fun xf q_p =>
    ∫ v : ℝ, smoothedControl t (xf (permanentOrderOfKeys q_p.1)) η (1 - v)
      ∂(ν (extendedPermanentOrder q_p.1 q_p.2))
  let pFun : (PermanentOrder V → ℝ) → (V → ℝ) × ℝ → ℝ := fun xf q_p =>
    ∫ v : ℝ, posteriorOp (xf (permanentOrderOfKeys q_p.1)) t
      (smoothedControl t (xf (permanentOrderOfKeys q_p.1)) η) 1
      (fun u => T.eval ((permanentOrderOfKeys q_p.1).keyClass none)
        (rivalIndicatorWithPhantom (permanentOrderOfKeys q_p.1) q_p.1 q_p.2 B none) qNew u) v
      ∂(ν (extendedPermanentOrder q_p.1 q_p.2))
  have hgFun_int : ∀ xf, MeasureTheory.Integrable (gFun xf) (keyMeasureWithPhantom V) := fun xf =>
    Proof_lem_8_2_Race1.integrable_comp_finite φ hφ_meas
      (fun z => ∫ v : ℝ, smoothedControl t (xf z.1) η (1 - v) ∂(ν z.2.1))
  have hpFun_int : ∀ xf, MeasureTheory.Integrable (pFun xf) (keyMeasureWithPhantom V) := fun xf =>
    Proof_lem_8_2_Race1.integrable_comp_finite φ hφ_meas
      (fun z => ∫ v : ℝ, posteriorOp (xf z.1) t (smoothedControl t (xf z.1) η) 1
        (fun u => T.eval (z.1.keyClass none) z.2.2 qNew u) v ∂(ν z.2.1))
  let G : K → ℝ := fun k => lawExpectedGain (Zk k) ν
  let Gstar : ℝ := lawExpectedGain Zstar ν
  let P : K → ℝ := fun k => lawPosteriorExpectedCost T q none (dk k) (Zk k) ν 1 B
  let Pstar : ℝ := lawPosteriorExpectedCost T q none dStar Zstar ν 1 B
  have hG_eq : ∀ k, G k = ∫ q_p, gFun (xk k) q_p ∂(keyMeasureWithPhantom V) := fun _ => rfl
  have hGs_eq : Gstar = ∫ q_p, gFun xstar q_p ∂(keyMeasureWithPhantom V) := rfl
  have hP_eq : ∀ k, P k = ∫ q_p, pFun (xk k) q_p ∂(keyMeasureWithPhantom V) := fun _ => rfl
  have hPs_eq : Pstar = ∫ q_p, pFun xstar q_p ∂(keyMeasureWithPhantom V) := rfl
  -- Step 1: Concavity at fixed price `pStar ≤ 1`:
  have hpStar_le1 : pStar ≤ 1 := hpStar_valid.2.trans htM_le1
  have hconc : ∑ k ∈ s, lam k * (G k - (1 - pStar) * P k) ≤ Gstar - (1 - pStar) * Pstar := by
    have hpt : ∀ q_p : (V → ℝ) × ℝ,
        ∑ k ∈ s, lam k * (gFun (xk k) q_p - (1 - pStar) * pFun (xk k) q_p) ≤
          gFun xstar q_p - (1 - pStar) * pFun xstar q_p := by
      intro q_p
      set π := permanentOrderOfKeys q_p.1
      set πExt := extendedPermanentOrder q_p.1 q_p.2
      set eB := rivalIndicatorWithPhantom π q_p.1 q_p.2 B none
      set μv := ν πExt
      have hμv : IsMeshLaw μv := (hν πExt).1
      let sc : ℝ → ℝ → ℝ := fun x v =>
        smoothedControl t x η (1 - v) -
          (1 - pStar) * posteriorOp x t (smoothedControl t x η) 1
            (fun u => T.eval (π.keyClass none) eB qNew u) v
      have hsc_int : ∀ xf, gFun xf q_p - (1 - pStar) * pFun xf q_p =
          ∫ v, sc (xf π) v ∂μv := by
        intro xf
        dsimp [gFun, pFun, sc]
        rw [MeasureTheory.integral_sub
            (Proof_lem_8_2_Race1.integrable_of_isMeshLaw hμv _)
            ((Proof_lem_8_2_Race1.integrable_of_isMeshLaw hμv _).const_mul _),
          MeasureTheory.integral_const_mul]
      rw [hsc_int xstar]
      have hsum_v : ∑ k ∈ s, lam k * (gFun (xk k) q_p - (1 - pStar) * pFun (xk k) q_p) =
          ∫ v, (∑ k ∈ s, lam k * sc (xk k π) v) ∂μv := by
        rw [MeasureTheory.integral_finset_sum]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [hsc_int (xk k), MeasureTheory.integral_const_mul]
        · intro k _; exact (Proof_lem_8_2_Race1.integrable_of_isMeshLaw hμv _).const_mul _
      rw [hsum_v]
      refine MeasureTheory.integral_mono_ae
        (Proof_lem_8_2_Race1.integrable_of_isMeshLaw hμv _)
        (Proof_lem_8_2_Race1.integrable_of_isMeshLaw hμv _) ?_
      filter_upwards [hμv.2] with v hv
      have hTv := hT.2.2 (π.keyClass none) eB qNew hqNew_mem
      have hcv := Proof_lem_8_2_Race1.concaveOn_score_x ht_pos hη.1 hv
        (sub_nonneg.mpr hpStar_le1) (by linarith [hpStar_valid.1])
        hTv.2.1 (fun a b ha hab hb => (hTv.2.2 a b ha hab hb).2)
      have hj := hcv.le_map_sum hlam_nonneg hlam_sum (fun k hk => hxk_mem k hk π)
      simp only [smul_eq_mul] at hj
      rwa [← hxstar_eq π] at hj
    have hL : ∑ k ∈ s, lam k * (G k - (1 - pStar) * P k) =
        ∫ q_p, (∑ k ∈ s, lam k * (gFun (xk k) q_p - (1 - pStar) * pFun (xk k) q_p))
          ∂(keyMeasureWithPhantom V) := by
      rw [MeasureTheory.integral_finset_sum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [hG_eq k, hP_eq k, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_sub (hgFun_int _) ((hpFun_int _).const_mul _),
          MeasureTheory.integral_const_mul]
      · intro k _
        exact ((hgFun_int _).sub ((hpFun_int _).const_mul _)).const_mul _
    have hR : Gstar - (1 - pStar) * Pstar =
        ∫ q_p, (gFun xstar q_p - (1 - pStar) * pFun xstar q_p)
          ∂(keyMeasureWithPhantom V) := by
      rw [hGs_eq, hPs_eq, MeasureTheory.integral_sub (hgFun_int _) ((hpFun_int _).const_mul _),
        MeasureTheory.integral_const_mul]
    rw [hL, hR]
    exact MeasureTheory.integral_mono
      (MeasureTheory.integrable_finset_sum _ fun k _ =>
        ((hgFun_int _).sub ((hpFun_int _).const_mul _)).const_mul _)
      ((hgFun_int _).sub ((hpFun_int _).const_mul _)) hpt
  -- Step 2: Coupled gain and posterior-cost difference bounds:
  have hcouple : ∀ i ∈ s, ∀ k ∈ s,
      (∫ θ : V → ℝ, |xk i (permanentOrderOfKeys θ) - xk k (permanentOrderOfKeys θ)|
          ∂(keyMeasure V) ≤ 2 * rivalListDist (r i) (r k)) ∧
      (∫ θ : V → ℝ, max (xk i (permanentOrderOfKeys θ) - xk k (permanentOrderOfKeys θ)) 0
          ∂(keyMeasure V) ≤ rivalListDist (r i) (r k)) := by
    intro i hi k hk
    have hc := Proof_lem_8_2_Race1.coupling_at_type0 h_clm_predecessor_mass_coupling
      (none : V) m some (Option.some_injective _) (fun _ => Option.some_ne_none _)
      t ht_pos.le ht_lt1.le
      (fun j => (r i).getD j.1 0) (fun j => (r k).getD j.1 0)
      (fun j => Proof_lem_8_2_Race1.getD_nonneg_of_mem (hr_nonneg i hi) j.1)
      (fun j => Proof_lem_8_2_Race1.getD_nonneg_of_mem (hr_nonneg k hk) j.1)
      ((Proof_lem_8_2_Race1.sum_getD_eq_sum (hr_len i hi)).trans (hr_sum i hi))
      ((Proof_lem_8_2_Race1.sum_getD_eq_sum (hr_len k hk)).trans (hr_sum k hk))
    rw [← Proof_lem_8_2_Race1.listL1Dist_eq_sum_fin (hr_len i hi) (hr_len k hk)] at hc
    have hae : ∀ᵐ θ ∂(keyMeasure V),
        xk i (permanentOrderOfKeys θ) - xk k (permanentOrderOfKeys θ) =
          (∑ j : Fin m, if θ (some j) < θ none then (r i).getD j.1 0 else 0) -
            (∑ j : Fin m, if θ (some j) < θ none then (r k).getD j.1 0 else 0) := by
      filter_upwards [Proof_lem_8_2_Race1.keyMeasure_ae_injective V] with θ hθ
      dsimp only [xk, dk]
      rw [Proof_lem_8_2_Race1.alg1PredMass_rivalProfile_none,
        Proof_lem_8_2_Race1.alg1PredMass_rivalProfile_none]
      have hite : ∀ {P Q : Prop} [Decidable P] [Decidable Q] {a b : ℝ},
          (P ↔ Q) → (if P then a else b) = (if Q then a else b) := by
        intro P Q _ _ a b h
        by_cases hP : P
        · simp [hP, h.mp hP]
        · simp [hP, mt h.mpr hP]
      exact congrArg₂ (· - ·)
        (Finset.sum_congr rfl fun j _ =>
          hite (Proof_lem_8_2_Race1.permanentOrderOfKeys_lt_iff_of_injective hθ (some j) none))
        (Finset.sum_congr rfl fun j _ =>
          hite (Proof_lem_8_2_Race1.permanentOrderOfKeys_lt_iff_of_injective hθ (some j) none))
    constructor
    · rw [MeasureTheory.integral_congr_ae (hae.mono fun θ hθ => congrArg abs hθ)]
      exact hc.1
    · rw [MeasureTheory.integral_congr_ae (hae.mono fun θ hθ => congrArg (fun z => max z 0) hθ)]
      exact hc.2
  have hG_diff : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → G i - G k ≤ (1 - X) * rivalListDist (r i) (r k) := by
    intro i hi k hk _
    have hpt : ∀ q_p : (V → ℝ) × ℝ,
        gFun (xk i) q_p - gFun (xk k) q_p ≤
          (1 - X) * max (xk i (permanentOrderOfKeys q_p.1) - xk k (permanentOrderOfKeys q_p.1)) 0 := by
      intro q_p
      set π := permanentOrderOfKeys q_p.1
      set μv := ν (extendedPermanentOrder q_p.1 q_p.2)
      set δ := max (xk i π - xk k π) 0
      dsimp [gFun]
      rw [← MeasureTheory.integral_sub
        (Proof_lem_8_2_Race1.integrable_of_isMeshLaw (hν _).1 _)
        (Proof_lem_8_2_Race1.integrable_of_isMeshLaw (hν _).1 _)]
      have hmono : ∫ v, (smoothedControl t (xk i π) η (1 - v) -
            smoothedControl t (xk k π) η (1 - v)) ∂μv ≤
          ∫ v, (1 - v) * δ ∂μv := by
        refine MeasureTheory.integral_mono_ae
          (Proof_lem_8_2_Race1.integrable_of_isMeshLaw (hν _).1 _)
          (Proof_lem_8_2_Race1.integrable_of_isMeshLaw (hν _).1 _) ?_
        filter_upwards [(hν _).1.2] with v hv
        exact (Proof_lem_8_2_Race1.gain_and_post_diff_le h_clm_gain_potential_lipschitz
          ht_pos ht_lt1 hη hv hT 0 0 hqNew_mem (hxk_mem i hi π) (hxk_mem k hk π)).1
      rw [MeasureTheory.integral_mul_const] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_right
        (Proof_lem_8_2_Race1.integral_one_sub_le_of_isMeshLawFor (hν _)) (le_max_right _ _))
    have hδ_prod_int : MeasureTheory.Integrable
        (fun q_p : (V → ℝ) × ℝ => (1 - X) * max (xk i (permanentOrderOfKeys q_p.1) -
          xk k (permanentOrderOfKeys q_p.1)) 0) (keyMeasureWithPhantom V) :=
      Proof_lem_8_2_Race1.integrable_comp_finite
        (fun q_p : (V → ℝ) × ℝ => permanentOrderOfKeys q_p.1)
        ((Proof_lem_8_2_Race1.measurable_permanentOrderOfKeys V).comp measurable_fst)
        (fun π => (1 - X) * max (xk i π - xk k π) 0)
    rw [hG_eq i, hG_eq k, ← MeasureTheory.integral_sub (hgFun_int _) (hgFun_int _)]
    calc ∫ q_p, (gFun (xk i) q_p - gFun (xk k) q_p) ∂(keyMeasureWithPhantom V)
        ≤ ∫ q_p, (1 - X) * max (xk i (permanentOrderOfKeys q_p.1) -
            xk k (permanentOrderOfKeys q_p.1)) 0 ∂(keyMeasureWithPhantom V) :=
          MeasureTheory.integral_mono ((hgFun_int _).sub (hgFun_int _)) hδ_prod_int hpt
      _ = ∫ θ, (1 - X) * max (xk i (permanentOrderOfKeys θ) -
            xk k (permanentOrderOfKeys θ)) 0 ∂(keyMeasure V) :=
          Proof_lem_8_2_Race1.integral_fst_keyWithPhantom
            (g := fun θ : V → ℝ => (1 - X) * max (xk i (permanentOrderOfKeys θ) -
              xk k (permanentOrderOfKeys θ)) 0) hδ_prod_int
      _ = (1 - X) * ∫ θ, max (xk i (permanentOrderOfKeys θ) -
            xk k (permanentOrderOfKeys θ)) 0 ∂(keyMeasure V) :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ (1 - X) * rivalListDist (r i) (r k) :=
          mul_le_mul_of_nonneg_left (hcouple i hi k hk).2 h1X_nn
  have hP_diff : ∀ i ∈ s, ∀ k ∈ s, i ≠ k →
      P i - P k ≤ 2 * (1 - X) * rivalListDist (r i) (r k) := by
    intro i hi k hk _
    have hpt : ∀ q_p : (V → ℝ) × ℝ,
        pFun (xk i) q_p - pFun (xk k) q_p ≤
          (1 - X) * |xk i (permanentOrderOfKeys q_p.1) - xk k (permanentOrderOfKeys q_p.1)| := by
      intro q_p
      set π := permanentOrderOfKeys q_p.1
      set μv := ν (extendedPermanentOrder q_p.1 q_p.2)
      set eB := rivalIndicatorWithPhantom π q_p.1 q_p.2 B none
      set δ := |xk i π - xk k π|
      dsimp [pFun]
      rw [← MeasureTheory.integral_sub
        (Proof_lem_8_2_Race1.integrable_of_isMeshLaw (hν _).1 _)
        (Proof_lem_8_2_Race1.integrable_of_isMeshLaw (hν _).1 _)]
      have hmono : ∫ v, (posteriorOp (xk i π) t (smoothedControl t (xk i π) η) 1
              (fun u => T.eval (π.keyClass none) eB qNew u) v -
            posteriorOp (xk k π) t (smoothedControl t (xk k π) η) 1
              (fun u => T.eval (π.keyClass none) eB qNew u) v) ∂μv ≤
          ∫ v, (1 - v) * δ ∂μv := by
        refine MeasureTheory.integral_mono_ae
          (Proof_lem_8_2_Race1.integrable_of_isMeshLaw (hν _).1 _)
          (Proof_lem_8_2_Race1.integrable_of_isMeshLaw (hν _).1 _) ?_
        filter_upwards [(hν _).1.2] with v hv
        exact (Proof_lem_8_2_Race1.gain_and_post_diff_le h_clm_gain_potential_lipschitz
          ht_pos ht_lt1 hη hv hT (π.keyClass none) eB hqNew_mem
          (hxk_mem i hi π) (hxk_mem k hk π)).2
      rw [MeasureTheory.integral_mul_const] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_right
        (Proof_lem_8_2_Race1.integral_one_sub_le_of_isMeshLawFor (hν _)) (abs_nonneg _))
    have hδ_prod_int : MeasureTheory.Integrable
        (fun q_p : (V → ℝ) × ℝ => (1 - X) * |xk i (permanentOrderOfKeys q_p.1) -
          xk k (permanentOrderOfKeys q_p.1)|) (keyMeasureWithPhantom V) :=
      Proof_lem_8_2_Race1.integrable_comp_finite
        (fun q_p : (V → ℝ) × ℝ => permanentOrderOfKeys q_p.1)
        ((Proof_lem_8_2_Race1.measurable_permanentOrderOfKeys V).comp measurable_fst)
        (fun π => (1 - X) * |xk i π - xk k π|)
    rw [hP_eq i, hP_eq k, ← MeasureTheory.integral_sub (hpFun_int _) (hpFun_int _)]
    calc ∫ q_p, (pFun (xk i) q_p - pFun (xk k) q_p) ∂(keyMeasureWithPhantom V)
        ≤ ∫ q_p, (1 - X) * |xk i (permanentOrderOfKeys q_p.1) -
            xk k (permanentOrderOfKeys q_p.1)| ∂(keyMeasureWithPhantom V) :=
          MeasureTheory.integral_mono ((hpFun_int _).sub (hpFun_int _)) hδ_prod_int hpt
      _ = ∫ θ, (1 - X) * |xk i (permanentOrderOfKeys θ) -
            xk k (permanentOrderOfKeys θ)| ∂(keyMeasure V) :=
          Proof_lem_8_2_Race1.integral_fst_keyWithPhantom
            (g := fun θ : V → ℝ => (1 - X) * |xk i (permanentOrderOfKeys θ) -
              xk k (permanentOrderOfKeys θ)|) hδ_prod_int
      _ = (1 - X) * ∫ θ, |xk i (permanentOrderOfKeys θ) -
            xk k (permanentOrderOfKeys θ)| ∂(keyMeasure V) :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ (1 - X) * (2 * rivalListDist (r i) (r k)) :=
          mul_le_mul_of_nonneg_left (hcouple i hi k hk).1 h1X_nn
      _ = 2 * (1 - X) * rivalListDist (r i) (r k) := by ring
  -- Step 3: Combine concavity, mixing loss bound, and individual auxiliary list tests (23):
  have hloss := hmix (1 - X) h1X_nn G P hG_diff hP_diff
  let hr_ne : (rivalsOf (none : V)).Nonempty :=
    ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
  let Cold : ℝ := (rivalsOf (none : V)).sup' hr_ne
    (fun A => lawRivalExpectedCost T q none ν A) - T.evalBaseline q * X
  let cNew : ℝ := T.evalBaseline qNew * indepCoverageUpdate X t 1
  have htest_sum : t * (1 - X) * ∑ k ∈ s, ω k * f k ≤
      ∑ k ∈ s, ω k * (G k - targetGamma * p k + Cold - (1 - p k) * (P k - cNew)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_test := htest k hk m (hr_len k hk) q hq X hX ν hν B hB
    unfold lawTestValueWithGamma testValueFromExpWithGamma at hk_test
    change f k * t * (1 - X) ≤
      1 * (G k - targetGamma * p k) + (p k + (1 - p k)) * Cold - (1 - p k) * (P k - cNew)
      at hk_test
    have hmul := mul_le_mul_of_nonneg_left hk_test (hω0 k hk)
    linarith
  have hω_expand : ∑ k ∈ s, ω k * (G k - targetGamma * p k + Cold - (1 - p k) * (P k - cNew)) =
      ∑ k ∈ s, ω k * (G k - (1 - p k) * P k) - targetGamma * pStar + Cold +
        (1 - pStar) * cNew := by
    have h1 : ∑ k ∈ s, ω k * (G k - targetGamma * p k + Cold - (1 - p k) * (P k - cNew)) =
        ∑ k ∈ s, (ω k * (G k - (1 - p k) * P k) - targetGamma * (ω k * p k) +
          ω k * Cold + (ω k - ω k * p k) * cNew) :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
      hω1, ← hpStar_eq]
    ring
  unfold lawTestValueWithGamma testValueFromExpWithGamma
  change 0 ≤ 1 * (Gstar - targetGamma * pStar) + (pStar + (1 - pStar)) * Cold -
    (1 - pStar) * (Pstar - cNew)
  linarith

end UL
