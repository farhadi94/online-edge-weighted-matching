import UL.Stmt.lem_5_6
import UL.Stmt.lem_4_2
import UL.Stmt.clm_5_3_potential
set_option autoImplicit false

namespace UL

open MeasureTheory

section Helpers

private local instance instFintypeStepRecord (n : ℕ) : Fintype (StepRecord n) :=
  Fintype.ofEquiv _ (StepRecord.equivProd n).symm

private local instance instCountableStepRecord (n : ℕ) : Countable (StepRecord n) :=
  Countable.of_equiv _ (StepRecord.equivProd n).symm

private local instance instCountableVertexRecord (n : ℕ) : Countable (VertexRecord n) :=
  Countable.of_equiv _ (VertexRecord.equivProd n).symm

private lemma uniformUnitMeasure_isProbabilityMeasure :
    IsProbabilityMeasure uniformUnitMeasure := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · simp [Real.volume_Icc]
  · simp [Real.volume_Icc]

private lemma keyMeasure_isProbabilityMeasure (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasure V) := by
  haveI := uniformUnitMeasure_isProbabilityMeasure
  dsimp [keyMeasure]
  infer_instance

private lemma vertexWeight_nonneg {n : ℕ} (a : Arrival n) (i : Option (Fin n)) :
    0 ≤ vertexWeight a i := by
  cases i with
  | none => simp [vertexWeight]
  | some j => exact a.weight_nonneg j

private lemma relevanceBit_eq {n : ℕ} (a : Arrival n) (i : Option (Fin n)) (w : ℝ) :
    relevanceBit a i w = if w ≤ vertexWeight a i then 1 else 0 := by
  unfold relevanceBit IsRelevantArrival
  by_cases h : w ≤ vertexWeight a i <;> simp [h]

private lemma alg1Run_append_singleton {n : ℕ}
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (act : SelectionAction n) :
    alg1Run n (history ++ [(a, act)]) = alg1Step (alg1Run n history) a act := by
  simp [alg1Run, List.foldl_append]

private lemma exposure_append_singleton {n : ℕ}
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (act : SelectionAction n) (i : Option (Fin n)) (w : ℝ) :
    exposure (history ++ [(a, act)]) i w =
      exposureUpdate (exposure history i w) (act.d i) (relevanceBit a i w) := by
  have ht_nn : 0 ≤ act.d i := act.d_mem_simplex.1 i
  unfold exposure exposureOfProbs exposureUpdate relevantSelectionProbs relevanceBit
  rw [List.filterMap_append]
  by_cases hrel : IsRelevantArrival a i w
  · by_cases ht : 0 < act.d i
    · simp only [List.filterMap_cons, List.filterMap_nil, hrel, ht, and_self, ite_true,
        List.sum_append, List.sum_singleton, one_mul]
      have hmin : ∀ s : ℝ,
          min exposureCap (s + act.d i) = min exposureCap (min exposureCap s + act.d i) := by
        intro s
        rcases le_total s exposureCap with hle | hge
        · rw [min_eq_right hle]
        · rw [min_eq_left hge, min_eq_left (by linarith), min_eq_left (by linarith)]
      exact hmin _
    · have ht0 : act.d i = 0 := le_antisymm (le_of_not_gt ht) ht_nn
      simp [hrel, ht, ht0]
  · simp [hrel]

private lemma indepCoverage_append_singleton {n : ℕ}
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (act : SelectionAction n) (i : Option (Fin n)) (w : ℝ) :
    indepCoverage (history ++ [(a, act)]) i w =
      indepCoverageUpdate (indepCoverage history i w) (act.d i) (relevanceBit a i w) := by
  have ht_nn : 0 ≤ act.d i := act.d_mem_simplex.1 i
  unfold indepCoverage indepCoverageOfProbs indepCoverageUpdate relevantSelectionProbs relevanceBit
  rw [List.filterMap_append]
  by_cases hrel : IsRelevantArrival a i w
  · by_cases ht : 0 < act.d i
    · simp only [List.filterMap_cons, List.filterMap_nil, hrel, ht, and_self, ite_true,
        List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
      ring
    · have ht0 : act.d i = 0 := le_antisymm (le_of_not_gt ht) ht_nn
      simp [hrel, ht, ht0]
  · simp [hrel]

private lemma alg1PredMass_nonneg {n : ℕ} (act : SelectionAction n)
    (π : PermanentOrder (Option (Fin n))) (i : Option (Fin n)) :
    0 ≤ alg1PredMass act.d π i := by
  unfold alg1PredMass
  refine Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact act.d_mem_simplex.1 j
  · exact le_rfl

private def recordsOfLen (n k : ℕ) : Finset (VertexRecord n) :=
  Finset.univ.image (fun p : PermanentOrder (Option (Fin n)) × (Fin k → StepRecord n) =>
    ⟨p.1, List.ofFn p.2⟩)

private lemma mem_recordsOfLen {n k : ℕ} (h : VertexRecord n) (hk : h.steps.length = k) :
    h ∈ recordsOfLen n k := by
  refine Finset.mem_image.mpr
    ⟨(h.order, fun j => h.steps[j.val]'(hk ▸ j.isLt)), Finset.mem_univ _, ?_⟩
  cases h with
  | mk ord steps =>
    dsimp only at hk ⊢
    congr 1
    apply List.ext_getElem
    · simp [hk]
    · intro j _ _
      simp

private lemma integrable_of_mem_finset {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq α]
    {H : Ω → α} (hH : Measurable H) (F : Finset α) (hF : ∀ ω, H ω ∈ F)
    (g : α → ℝ) :
    Integrable (fun ω => g (H ω)) μ := by
  have heq : (fun ω => g (H ω)) =
      fun ω => ∑ a ∈ F, ({ω' | H ω' = a}).indicator (fun _ => g a) ω := by
    ext ω
    rw [Finset.sum_eq_single (H ω)]
    · simp
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (hF ω) h
  rw [heq]
  exact integrable_finset_sum F fun a _ =>
    (integrable_const (g a)).indicator (hH (measurableSet_singleton a))

private lemma integrable_of_mem_finset_fin2 {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq α]
    {H : Ω → α} (hH : Measurable H) (F : Finset α) (hF : ∀ ω, H ω ∈ F)
    {E : Ω → Fin 2} (hE : Measurable E) (g : α → Fin 2 → ℝ) :
    Integrable (fun ω => g (H ω) (E ω)) μ := by
  have heq : (fun ω => g (H ω) (E ω)) =
      fun ω => ∑ e : Fin 2, ({ω' | E ω' = e}).indicator (fun ω' => g (H ω') e) ω := by
    ext ω
    rw [Finset.sum_eq_single (E ω)]
    · simp
    · intro e _ he; simp [Ne.symm he]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq]
  exact integrable_finset_sum _ fun e _ =>
    (integrable_of_mem_finset hH F hF (fun a => g a e)).indicator
      (hE (measurableSet_singleton e))

private lemma integral_eq_sum_fiber {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq α]
    {H : Ω → α} (hH : Measurable H) (F : Finset α) (hF : ∀ ω, H ω ∈ F)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    ∫ ω, f ω ∂μ = ∑ a ∈ F, ∫ ω in {ω | H ω = a}, f ω ∂μ := by
  have heq : f = fun ω => ∑ a ∈ F, ({ω' | H ω' = a}).indicator f ω := by
    ext ω
    rw [Finset.sum_eq_single (H ω)]
    · simp
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (hF ω) h
  have hm : ∀ a : α, MeasurableSet {ω' : Ω | H ω' = a} := fun a =>
    hH (measurableSet_singleton a)
  calc ∫ ω, f ω ∂μ
      = ∫ ω, ∑ a ∈ F, ({ω' | H ω' = a}).indicator f ω ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω => congrFun heq ω)
    _ = ∑ a ∈ F, ∫ ω, ({ω' | H ω' = a}).indicator f ω ∂μ :=
        integral_finset_sum F fun a _ => hf.indicator (hm a)
    _ = ∑ a ∈ F, ∫ ω in {ω | H ω = a}, f ω ∂μ :=
        Finset.sum_congr rfl fun a _ => integral_indicator (hm a)

private lemma integral_fst_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [IsProbabilityMeasure ν] (f : α → ℝ) :
    ∫ p : α × β, f p.1 ∂(μ.prod ν) = ∫ x, f x ∂μ := by
  have h := integral_prod_mul (μ := μ) (ν := ν) f (fun _ : β => (1 : ℝ))
  simpa using h

private lemma exists_mem_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Set Ω} (hs : μ s ≠ 0) {P : Ω → Prop} (hP : ∀ᵐ ω ∂μ, P ω) :
    ∃ ω ∈ s, P ω := by
  by_contra hall
  push_neg at hall
  have hsub : s ⊆ {ω | ¬ P ω} := hall
  exact hs (measure_mono_null hsub (ae_iff.mp hP))

private lemma measurable_keyClassOfKey : Measurable keyClassOfKey := by
  unfold keyClassOfKey
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const

private lemma measurable_permanentOrderOfKeys {V : Type*} [Fintype V] :
    Measurable (permanentOrderOfKeys (V := V)) := by
  classical
  refine measurable_to_countable' fun π => ?_
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hchar : {θ : V → ℝ | permanentOrderOfKeys θ = π} =
      (⋂ i : V, {θ : V → ℝ | keyClassOfKey (θ i) = π.keyClass i}) ∩
      (⋂ j : V, ⋂ i : V,
        if π.rank j < π.rank i then
          {θ : V → ℝ | θ j < θ i ∨ (θ j = θ i ∧ e₀ j < e₀ i)}
        else Set.univ) := by
    ext θ
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    let f : V → Lex (ℝ × Fin (Fintype.card V)) := fun v => toLex (θ v, e₀ v)
    have h_inj : Function.Injective f := fun a b hab => by
      have h1 : (θ a, e₀ a) = (θ b, e₀ b) := ofLex.injective hab
      exact e₀.injective (Prod.ext_iff.mp h1).2
    letI : LinearOrder V := LinearOrder.lift' f h_inj
    let iso : Fin (Fintype.card V) ≃o V := monoEquivOfFin V rfl
    constructor
    · intro h
      have hkc : keyClassOfKeys θ = π.keyClass := congrArg PermanentOrder.keyClass h
      have hrk : iso.toEquiv.symm = π.rank := congrArg PermanentOrder.rank h
      refine ⟨fun i => congrFun hkc i, fun j i => ?_⟩
      split_ifs with hij
      · have hlt : j < i := by
          have := iso.strictMono
            (by simpa [hrk] using hij : iso.toEquiv.symm j < iso.toEquiv.symm i)
          simpa using this
        change f j < f i at hlt
        exact Prod.Lex.lt_iff.mp hlt
      · trivial
    · rintro ⟨hkc, hord⟩
      have hmono : StrictMono (π.rank.symm : Fin (Fintype.card V) → V) := by
        intro a b hab
        have hlt_rk : π.rank (π.rank.symm a) < π.rank (π.rank.symm b) := by simpa using hab
        have hlex := hord (π.rank.symm a) (π.rank.symm b)
        rw [if_pos hlt_rk] at hlex
        change f (π.rank.symm a) < f (π.rank.symm b)
        exact Prod.Lex.lt_iff.mpr hlex
      let πiso : Fin (Fintype.card V) ≃o V :=
        { toEquiv := π.rank.symm
          map_rel_iff' := fun {a b} => hmono.le_iff_le }
      have hiso_eq : πiso = iso := by
        have hlt_eq : ∀ k : ℕ, (hk : k < Fintype.card V) → πiso ⟨k, hk⟩ = iso ⟨k, hk⟩ := by
          intro k
          induction k using Nat.strong_induction_on with
          | h k ih =>
            intro hk
            rcases lt_trichotomy (πiso ⟨k, hk⟩) (iso ⟨k, hk⟩) with hlt | heq | hgt
            · set j := iso.symm (πiso ⟨k, hk⟩)
              have hj_lt : j.val < k := by
                have : j < ⟨k, hk⟩ := by
                  have := iso.symm.strictMono hlt
                  simpa [j] using this
                exact this
              have hsame : πiso j = iso j := ih j.val hj_lt j.isLt
              have hcontra : j = ⟨k, hk⟩ := πiso.injective (hsame.trans (by simp [j]))
              exact absurd (congrArg Fin.val hcontra) (ne_of_lt hj_lt)
            · exact heq
            · set j := πiso.symm (iso ⟨k, hk⟩)
              have hj_lt : j.val < k := by
                have : j < ⟨k, hk⟩ := by
                  have := πiso.symm.strictMono hgt
                  simpa [j] using this
                exact this
              have hsame : πiso j = iso j := ih j.val hj_lt j.isLt
              have hcontra : j = ⟨k, hk⟩ := iso.injective (hsame.symm.trans (by simp [j]))
              exact absurd (congrArg Fin.val hcontra) (ne_of_lt hj_lt)
        ext x
        exact hlt_eq x.val x.isLt
      have hrk_eq : iso.toEquiv.symm = π.rank := by
        refine Equiv.ext fun v => ?_
        have h1 : iso.symm v = πiso.symm v := by rw [hiso_eq]
        change iso.symm v = π.rank v
        rw [h1]
        exact πiso.symm_apply_eq.mpr (by simp [πiso])
      have hkc_eq : keyClassOfKeys θ = π.keyClass := funext hkc
      cases π
      change ({ rank := iso.toEquiv.symm, keyClass := keyClassOfKeys θ, mono := _ } :
        PermanentOrder V) = _
      congr 1
  change MeasurableSet {θ : V → ℝ | permanentOrderOfKeys θ = π}
  rw [hchar]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun i => ?_
    exact (measurable_keyClassOfKey.comp (measurable_pi_apply i)) (MeasurableSet.singleton _)
  · refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun i => ?_
    split_ifs
    · refine MeasurableSet.union ?_ ?_
      · exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
      · exact (measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)).inter
          (MeasurableSet.const _)
    · exact MeasurableSet.univ

private lemma measurable_condProb_discrete {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    (μ : Measure Ω) (H : Ω → α) (hH : Measurable H) (E : Set Ω) :
    Measurable (fun ω => condProb μ H (H ω) E) :=
  (measurable_of_countable (fun h => condProb μ H h E)).comp hH

private lemma measurable_condQuantile_step {n : ℕ} (st : SelectionState n)
    (i : Option (Fin n)) (S : Finset ℝ)
    (hS : ∀ ω, st.value ω i ∈ S)
    (hval : letI := st.instMeasurableSpace; Measurable (fun ω => st.value ω i))
    (hrec : letI := st.instMeasurableSpace; Measurable (fun ω => st.record ω i)) :
    letI := st.instMeasurableSpace
    Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
      st.condQuantile i q.1 (q.2.1 i)) := by
  letI := st.instMeasurableSpace
  let f : VertexRecord n × ℝ → ℝ := fun q =>
    condProb st.μ (fun ω' => st.record ω' i) q.1 {ω' | st.value ω' i < q.2}
  let g : VertexRecord n × ℝ → ℝ := fun q =>
    condProb st.μ (fun ω' => st.record ω' i) q.1 {ω' | st.value ω' i = q.2}
  have hf : Measurable (fun ω => f (st.record ω i, st.value ω i)) := by
    have : (fun ω => f (st.record ω i, st.value ω i)) =
        fun ω => ∑ r ∈ S, if st.value ω i = r then
          condProb st.μ (fun ω' => st.record ω' i) (st.record ω i) {ω' | st.value ω' i < r}
        else 0 := by
      ext ω
      rw [Finset.sum_eq_single (st.value ω i)]
      · simp [f]
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (hS ω) h
    rw [this]
    refine Finset.measurable_sum S fun r _ => ?_
    exact Measurable.ite (measurableSet_eq_fun hval measurable_const)
      (measurable_condProb_discrete st.μ (fun ω' => st.record ω' i) hrec _) measurable_const
  have hg : Measurable (fun ω => g (st.record ω i, st.value ω i)) := by
    have : (fun ω => g (st.record ω i, st.value ω i)) =
        fun ω => ∑ r ∈ S, if st.value ω i = r then
          condProb st.μ (fun ω' => st.record ω' i) (st.record ω i) {ω' | st.value ω' i = r}
        else 0 := by
      ext ω
      rw [Finset.sum_eq_single (st.value ω i)]
      · simp [g]
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (hS ω) h
    rw [this]
    refine Finset.measurable_sum S fun r _ => ?_
    exact Measurable.ite (measurableSet_eq_fun hval measurable_const)
      (measurable_condProb_discrete st.μ (fun ω' => st.record ω' i) hrec _) measurable_const
  have h1 : Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) => q.1) :=
    measurable_fst
  have h2 : Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) => q.2.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  change Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
    f (st.record q.1 i, st.value q.1 i) + q.2.1 i * g (st.record q.1 i, st.value q.1 i))
  exact (hf.comp h1).add (h2.mul (hg.comp h1))

private lemma alg1EntryBit_congr {n : ℕ} (st : SelectionState n) (act : SelectionAction n)
    {ω₁ ω₂ : st.Ω} (hord : st.order ω₁ = st.order ω₂)
    (hval : st.value ω₁ = st.value ω₂) (hrec : st.record ω₁ = st.record ω₂)
    (ξ ζ : Option (Fin n) → ℝ) :
    alg1EntryBit st act ω₁ ξ ζ = alg1EntryBit st act ω₂ ξ ζ := by
  ext j
  simp only [alg1EntryBit, SelectionState.condQuantile, condQuantile, hord, hval, hrec]

private lemma alg1Winner_congr {n : ℕ} (st : SelectionState n) (act : SelectionAction n)
    {ω₁ ω₂ : st.Ω} (hord : st.order ω₁ = st.order ω₂)
    (hval : st.value ω₁ = st.value ω₂) (hrec : st.record ω₁ = st.record ω₂)
    (ξ ζ : Option (Fin n) → ℝ) :
    alg1Winner st act ω₁ ξ ζ = alg1Winner st act ω₂ ξ ζ := by
  simp only [alg1Winner, hord, alg1EntryBit_congr st act hord hval hrec ξ ζ]

private structure StateInv {n : ℕ} (st : SelectionState n)
    (history : List (Arrival n × SelectionAction n)) : Prop where
  measurable_keys :
    letI := st.instMeasurableSpace
    Measurable st.keys
  measurable_order :
    letI := st.instMeasurableSpace
    Measurable st.order
  measurable_value :
    letI := st.instMeasurableSpace
    ∀ i, Measurable (fun ω => st.value ω i)
  measurable_record :
    letI := st.instMeasurableSpace
    ∀ i, Measurable (fun ω => st.record ω i)
  order_eq : ∀ ω, st.order ω = permanentOrderOfKeys (st.keys ω)
  record_order : ∀ i ω, (st.record ω i).order = st.order ω
  record_length : ∀ i ω, (st.record ω i).steps.length = history.length
  value_mem :
    ∀ i ω, st.value ω i = 0 ∨
      ∃ p ∈ history, st.value ω i = vertexWeight p.1 i
  factor :
    ∃ (C : Type) (mC : MeasurableSpace C) (ν : @Measure C mC),
      @IsProbabilityMeasure C mC ν ∧
      ∃ (φ : @MeasurableEquiv ((Option (Fin n) → ℝ) × C) st.Ω
          (@Prod.instMeasurableSpace _ _ _ mC) st.instMeasurableSpace),
        (letI := st.instMeasurableSpace
         letI := mC
         MeasurePreserving φ ((keyMeasure (Option (Fin n))).prod ν) st.μ) ∧
        (∀ θ c, st.keys (φ (θ, c)) = θ) ∧
        (∀ θ₁ θ₂ c, permanentOrderOfKeys θ₁ = permanentOrderOfKeys θ₂ →
          st.value (φ (θ₁, c)) = st.value (φ (θ₂, c)) ∧
          st.record (φ (θ₁, c)) = st.record (φ (θ₂, c)))

private lemma alg1Step_inv {n : ℕ} (st : SelectionState n)
    (history : List (Arrival n × SelectionAction n))
    (p : Arrival n × SelectionAction n) (ih : StateInv st history) :
    StateInv (alg1Step st p.1 p.2) (history ++ [p]) := by
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  let a := p.1
  let act := p.2
  have hS : ∀ i, ∃ S : Finset ℝ, ∀ ω, st.value ω i ∈ S := fun i => by
    classical
    refine ⟨insert 0 (history.toFinset.image (fun q => vertexWeight q.1 i)), fun ω => ?_⟩
    rcases ih.value_mem i ω with h0 | ⟨q, hq, hval⟩
    · exact Finset.mem_insert.mpr (Or.inl h0)
    · exact Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨q, List.mem_toFinset.mpr hq, hval.symm⟩)
  have hχ_meas : ∀ j : Option (Fin n),
      Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
        alg1EntryBit st act q.1 q.2.1 q.2.2 j) := fun j => by
    by_cases hd : 0 < act.d j
    · simp only [alg1EntryBit, hd, ite_true]
      have ⟨S, hSj⟩ := hS j
      have hU : Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
          st.condQuantile j q.1 (q.2.1 j)) :=
        measurable_condQuantile_step st j S hSj
          (ih.measurable_value j) (ih.measurable_record j)
      have hderiv : Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
          deriv (act.Z j (st.order q.1)) (st.condQuantile j q.1 (q.2.1 j)) /
            (alg1PredMass act.d (st.order q.1) j + act.d j)) := by
        have hsum : (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
            deriv (act.Z j (st.order q.1)) (st.condQuantile j q.1 (q.2.1 j)) /
              (alg1PredMass act.d (st.order q.1) j + act.d j)) =
            fun q => ∑ π : PermanentOrder (Option (Fin n)),
              if st.order q.1 = π then
                deriv (act.Z j π) (st.condQuantile j q.1 (q.2.1 j)) /
                  (alg1PredMass act.d π j + act.d j)
              else 0 := by
          ext q
          rw [Finset.sum_eq_single (st.order q.1)]
          · simp
          · intro π _ hπ; simp [Ne.symm hπ]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum]
        refine Finset.measurable_sum _ fun π _ => ?_
        exact Measurable.ite
          (measurableSet_eq_fun (ih.measurable_order.comp measurable_fst) measurable_const)
          (((measurable_deriv _).comp hU).div_const _)
          measurable_const
      have hζ : Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
          q.2.2 j) := (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
      exact Measurable.ite (measurableSet_lt hζ hderiv) measurable_const measurable_const
    · simp only [alg1EntryBit, hd, ite_false]
      exact measurable_const
  letI : MeasurableSpace (Option (Option (Fin n))) := ⊤
  letI : DiscreteMeasurableSpace (Option (Option (Fin n))) := ⟨fun _ => trivial⟩
  letI : MeasurableSpace (StepRecord n) := ⊤
  letI : DiscreteMeasurableSpace (StepRecord n) := ⟨fun _ => trivial⟩
  have hfold_meas : ∀ (L : List (Option (Fin n))),
      Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
        L.foldl (fun cur j => if alg1EntryBit st act q.1 q.2.1 q.2.2 j then some j else cur)
          none) := by
    have hgen : ∀ (L : List (Option (Fin n))) (acc : Option (Option (Fin n))),
        Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
          L.foldl (fun cur j => if alg1EntryBit st act q.1 q.2.1 q.2.2 j then some j else cur)
            acc) := by
      intro L
      induction L with
      | nil => intro acc; exact measurable_const
      | cons j L' ihL =>
        intro acc
        have hset : MeasurableSet
            {q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) |
              alg1EntryBit st act q.1 q.2.1 q.2.2 j = true} :=
          (hχ_meas j) (MeasurableSet.singleton true)
        have heq : (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
            (j :: L').foldl
              (fun cur k => if alg1EntryBit st act q.1 q.2.1 q.2.2 k then some k else cur) acc) =
            fun q => if alg1EntryBit st act q.1 q.2.1 q.2.2 j = true then
              L'.foldl
                (fun cur k => if alg1EntryBit st act q.1 q.2.1 q.2.2 k then some k else cur)
                (some j)
            else
              L'.foldl
                (fun cur k => if alg1EntryBit st act q.1 q.2.1 q.2.2 k then some k else cur)
                acc := by
          ext q; dsimp only [List.foldl_cons]
          by_cases h : alg1EntryBit st act q.1 q.2.1 q.2.2 j = true <;> simp [h]
        rw [heq]
        exact Measurable.ite hset (ihL (some j)) (ihL acc)
    intro L; exact hgen L none
  have hJ_meas : Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
      alg1Winner st act q.1 q.2.1 q.2.2) := by
    refine measurable_to_countable' fun c => ?_
    change MeasurableSet {q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) |
      alg1Winner st act q.1 q.2.1 q.2.2 = c}
    have heq : {q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) |
        alg1Winner st act q.1 q.2.1 q.2.2 = c} =
        ⋃ π : PermanentOrder (Option (Fin n)),
          {q | st.order q.1 = π} ∩
          {q | π.scanOrder.foldl
            (fun cur j => if alg1EntryBit st act q.1 q.2.1 q.2.2 j then some j else cur)
            none = c} := by
      ext q
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, alg1Winner]
      constructor
      · intro h; exact ⟨st.order q.1, rfl, h⟩
      · rintro ⟨π, hπ, h⟩; rw [hπ]; exact h
    rw [heq]
    refine MeasurableSet.iUnion fun π => ?_
    exact ((ih.measurable_order.comp measurable_fst) (MeasurableSet.singleton π)).inter
      ((hfold_meas π.scanOrder) (MeasurableSet.singleton c))
  have hχvec_meas : Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
      alg1EntryBit st act q.1 q.2.1 q.2.2) :=
    measurable_pi_lambda _ hχ_meas
  refine
    { measurable_keys := ih.measurable_keys.comp measurable_fst
      measurable_order := ih.measurable_order.comp measurable_fst
      measurable_value := fun i => by
        change Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
          if alg1Winner st act q.1 q.2.1 q.2.2 = some i then
            max (st.value q.1 i) (vertexWeight a i)
          else st.value q.1 i)
        exact Measurable.ite
          (hJ_meas (MeasurableSet.singleton (some i)))
          (((ih.measurable_value i).comp measurable_fst).max measurable_const)
          ((ih.measurable_value i).comp measurable_fst)
      measurable_record := fun i => by
        change Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
          (⟨(st.record q.1 i).order,
            (st.record q.1 i).steps ++
              [⟨alg1EntryBefore (st.order q.1) (alg1EntryBit st act q.1 q.2.1 q.2.2) i,
                alg1EarlierWinner (st.order q.1) (alg1Winner st act q.1 q.2.1 q.2.2) i⟩]⟩ :
            VertexRecord n))
        have hstep : Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
            (⟨alg1EntryBefore (st.order q.1) (alg1EntryBit st act q.1 q.2.1 q.2.2) i,
              alg1EarlierWinner (st.order q.1) (alg1Winner st act q.1 q.2.1 q.2.2) i⟩ :
              StepRecord n)) := by
          have htrip : Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
              (st.order q.1, (alg1EntryBit st act q.1 q.2.1 q.2.2,
                alg1Winner st act q.1 q.2.1 q.2.2))) :=
            (ih.measurable_order.comp measurable_fst).prodMk (hχvec_meas.prodMk hJ_meas)
          exact (measurable_of_countable (fun t : PermanentOrder (Option (Fin n)) ×
            (Option (Fin n) → Bool) × Option (Option (Fin n)) =>
            (⟨alg1EntryBefore t.1 t.2.1 i, alg1EarlierWinner t.1 t.2.2 i⟩ :
              StepRecord n))).comp htrip
        exact (measurable_of_countable (fun pair : VertexRecord n × StepRecord n =>
          (⟨pair.1.order, pair.1.steps ++ [pair.2]⟩ : VertexRecord n))).comp
          (((ih.measurable_record i).comp measurable_fst).prodMk hstep)
      order_eq := fun q => ih.order_eq q.1
      record_order := fun i q => ih.record_order i q.1
      record_length := fun i q => by
        simp [alg1Step, ih.record_length i q.1]
      value_mem := fun i q => by
        dsimp only [alg1Step]
        split_ifs
        · rcases max_choice (st.value q.1 i) (vertexWeight a i) with hm | hm
          · rw [hm]
            rcases ih.value_mem i q.1 with h0 | ⟨r, hr, hval⟩
            · exact Or.inl h0
            · exact Or.inr ⟨r, List.mem_append_left _ hr, hval⟩
          · rw [hm]
            exact Or.inr ⟨p, List.mem_append_right _ (List.mem_singleton_self p), rfl⟩
        · rcases ih.value_mem i q.1 with h0 | ⟨r, hr, hval⟩
          · exact Or.inl h0
          · exact Or.inr ⟨r, List.mem_append_left _ hr, hval⟩
      factor := by
        rcases ih.factor with ⟨C, mC, ν, hν, φ, hφ_mp, hφ_keys, hφ_inv⟩
        letI := mC
        haveI := hν
        haveI : IsProbabilityMeasure (keyMeasure (Option (Fin n))) :=
          keyMeasure_isProbabilityMeasure _
        let K := (Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)
        let μK : Measure K := (keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n)))
        let φ' : (Option (Fin n) → ℝ) × (C × K) ≃ᵐ st.Ω × K :=
          (MeasurableEquiv.prodAssoc (α := Option (Fin n) → ℝ) (β := C) (γ := K)).symm.trans
            (φ.prodCongr (MeasurableEquiv.refl K))
        refine ⟨C × K, inferInstance, ν.prod μK, inferInstance, φ', ?_, ?_, ?_⟩
        · have h1 : MeasurePreserving
              (MeasurableEquiv.prodAssoc (α := Option (Fin n) → ℝ) (β := C) (γ := K)).symm
              ((keyMeasure (Option (Fin n))).prod (ν.prod μK))
              (((keyMeasure (Option (Fin n))).prod ν).prod μK) :=
            (measurePreserving_prodAssoc (keyMeasure (Option (Fin n))) ν μK).symm
              MeasurableEquiv.prodAssoc
          have h2 : MeasurePreserving (φ.prodCongr (MeasurableEquiv.refl K))
              (((keyMeasure (Option (Fin n))).prod ν).prod μK) (st.μ.prod μK) :=
            hφ_mp.prod (MeasurePreserving.id μK)
          exact h2.comp h1
        · intro θ c
          exact hφ_keys θ c.1
        · intro θ₁ θ₂ c hθ
          rcases c with ⟨c₀, ξ, ζ⟩
          have ⟨hval, hrec⟩ := hφ_inv θ₁ θ₂ c₀ hθ
          have hord : st.order (φ (θ₁, c₀)) = st.order (φ (θ₂, c₀)) := by
            rw [ih.order_eq, ih.order_eq, hφ_keys, hφ_keys, hθ]
          have hχ := alg1EntryBit_congr st act hord hval hrec ξ ζ
          have hJ := alg1Winner_congr st act hord hval hrec ξ ζ
          constructor
          · ext j
            change (if alg1Winner st act (φ (θ₁, c₀)) ξ ζ = some j then
                max (st.value (φ (θ₁, c₀)) j) (vertexWeight a j)
              else st.value (φ (θ₁, c₀)) j) =
              (if alg1Winner st act (φ (θ₂, c₀)) ξ ζ = some j then
                max (st.value (φ (θ₂, c₀)) j) (vertexWeight a j)
              else st.value (φ (θ₂, c₀)) j)
            rw [hJ, hval]
          · ext j
            change (⟨(st.record (φ (θ₁, c₀)) j).order,
                (st.record (φ (θ₁, c₀)) j).steps ++
                  [⟨alg1EntryBefore (st.order (φ (θ₁, c₀)))
                      (alg1EntryBit st act (φ (θ₁, c₀)) ξ ζ) j,
                    alg1EarlierWinner (st.order (φ (θ₁, c₀)))
                      (alg1Winner st act (φ (θ₁, c₀)) ξ ζ) j⟩]⟩ : VertexRecord n) =
              ⟨(st.record (φ (θ₂, c₀)) j).order,
                (st.record (φ (θ₂, c₀)) j).steps ++
                  [⟨alg1EntryBefore (st.order (φ (θ₂, c₀)))
                      (alg1EntryBit st act (φ (θ₂, c₀)) ξ ζ) j,
                    alg1EarlierWinner (st.order (φ (θ₂, c₀)))
                      (alg1Winner st act (φ (θ₂, c₀)) ξ ζ) j⟩]⟩
            rw [hrec, hord, hχ, hJ] }

private lemma alg1Inv_of_history {n : ℕ} (history : List (Arrival n × SelectionAction n)) :
    StateInv (alg1Run n history) history := by
  induction history using List.reverseRecOn with
  | nil =>
    refine
      { measurable_keys := measurable_id
        measurable_order := measurable_permanentOrderOfKeys
        measurable_value := fun _ => measurable_const
        measurable_record := fun _ =>
          (measurable_of_countable initRecord).comp measurable_permanentOrderOfKeys
        order_eq := fun _ => rfl
        record_order := fun _ _ => rfl
        record_length := fun _ _ => rfl
        value_mem := fun _ _ => Or.inl rfl
        factor := by
          let φ₀ : (Option (Fin n) → ℝ) × Unit ≃ᵐ (Option (Fin n) → ℝ) :=
            { toFun := Prod.fst
              invFun := fun θ => (θ, ())
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun _ => rfl
              measurable_toFun := measurable_fst
              measurable_invFun := measurable_id.prodMk measurable_const }
          refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, φ₀, ?_, ?_, ?_⟩
          · exact measurePreserving_fst (μ := keyMeasure (Option (Fin n))) (ν := Measure.dirac ())
          · intro θ _; rfl
          · intro θ₁ θ₂ _ hθ
            refine ⟨rfl, ?_⟩
            ext j
            change initRecord (permanentOrderOfKeys θ₁) = initRecord (permanentOrderOfKeys θ₂)
            rw [hθ] }
  | append_singleton history p ih =>
    rw [alg1Run_append_singleton]
    exact alg1Step_inv (alg1Run n history) history p ih

private lemma measurable_rivalIndicator {n : ℕ} {st : SelectionState n}
    {history : List (Arrival n × SelectionAction n)}
    (hinv : StateInv st history) (i : Option (Fin n)) (B : OfflineWithPhantom n) :
    letI := st.instMeasurableSpace
    Measurable (st.rivalIndicator i B) := by
  classical
  letI := st.instMeasurableSpace
  unfold SelectionState.rivalIndicator
  cases B with
  | base j =>
    refine Measurable.ite ?_ measurable_const measurable_const
    have hpred : Measurable (fun π : PermanentOrder (Option (Fin n)) =>
        decide (π.rank j < π.rank i)) := measurable_of_countable _
    have hset : MeasurableSet (((fun π : PermanentOrder (Option (Fin n)) =>
        decide (π.rank j < π.rank i)) ∘
        (st.order ∘ (Prod.fst : st.Ω × ℝ → st.Ω))) ⁻¹' {true}) :=
      (hpred.comp (hinv.measurable_order.comp measurable_fst)) (MeasurableSet.singleton true)
    convert hset using 1
    ext p; simp [rivalPrecedes, PermanentOrder.precedes]
  | phantom =>
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt measurable_snd
      ((measurable_pi_apply i).comp (hinv.measurable_keys.comp measurable_fst))

private lemma measurable_rivalIndicatorWithPhantom_keys {n : ℕ}
    (π : PermanentOrder (Option (Fin n))) (θ_ph : ℝ)
    (B : OfflineWithPhantom n) (i : Option (Fin n)) :
    Measurable (fun θ : Option (Fin n) → ℝ => rivalIndicatorWithPhantom π θ θ_ph B i) := by
  classical
  unfold rivalIndicatorWithPhantom
  cases B with
  | base j =>
    by_cases h : π.precedes j i <;> simp [rivalPrecedes, h, measurable_const]
  | phantom =>
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
      measurable_const measurable_const

private lemma integrable_costIntegrand {n : ℕ} (T : CostTable) {st : SelectionState n}
    {history : List (Arrival n × SelectionAction n)} (hinv : StateInv st history)
    (q : ℝ) (i : Option (Fin n)) (w : ℝ) (B : OfflineWithPhantom n) :
    letI := st.instMeasurableSpace
    Integrable (fun p : st.Ω × ℝ =>
      T.eval ((st.order p.1).keyClass i) (st.rivalIndicator i B p) q (st.condCoverage i w p.1))
      st.withPhantomMeasure := by
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  haveI := uniformUnitMeasure_isProbabilityMeasure
  haveI : IsProbabilityMeasure st.withPhantomMeasure := by
    dsimp [SelectionState.withPhantomMeasure]; infer_instance
  let g : VertexRecord n → Fin 2 → ℝ := fun h e =>
    T.eval (h.order.keyClass i) e q
      (condProb st.μ (fun ω' => st.record ω' i) h {ω' | w ≤ st.value ω' i})
  have heq : (fun p : st.Ω × ℝ =>
      T.eval ((st.order p.1).keyClass i) (st.rivalIndicator i B p) q (st.condCoverage i w p.1)) =
      fun p => g (st.record p.1 i) (st.rivalIndicator i B p) := by
    ext p
    simp [g, hinv.record_order i p.1, SelectionState.condCoverage, condCoverage]
  rw [heq]
  exact integrable_of_mem_finset_fin2
    ((hinv.measurable_record i).comp measurable_fst)
    (recordsOfLen n history.length)
    (fun p => mem_recordsOfLen _ (hinv.record_length i p.1))
    (measurable_rivalIndicator hinv i B) g

private lemma integrable_costIntegrand_slice {n : ℕ} (T : CostTable) {st : SelectionState n}
    {history : List (Arrival n × SelectionAction n)} (hinv : StateInv st history)
    (q : ℝ) (i : Option (Fin n)) (w : ℝ) (B : OfflineWithPhantom n) (θ_ph : ℝ) :
    letI := st.instMeasurableSpace
    Integrable (fun ω : st.Ω =>
      T.eval ((st.order ω).keyClass i) (st.rivalIndicator i B (ω, θ_ph)) q
        (st.condCoverage i w ω)) st.μ := by
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  let g : VertexRecord n → Fin 2 → ℝ := fun h e =>
    T.eval (h.order.keyClass i) e q
      (condProb st.μ (fun ω' => st.record ω' i) h {ω' | w ≤ st.value ω' i})
  have heq : (fun ω : st.Ω =>
      T.eval ((st.order ω).keyClass i) (st.rivalIndicator i B (ω, θ_ph)) q
        (st.condCoverage i w ω)) =
      fun ω => g (st.record ω i) (st.rivalIndicator i B (ω, θ_ph)) := by
    ext ω
    simp [g, hinv.record_order i ω, SelectionState.condCoverage, condCoverage]
  rw [heq]
  exact integrable_of_mem_finset_fin2
    (hinv.measurable_record i)
    (recordsOfLen n history.length)
    (fun ω => mem_recordsOfLen _ (hinv.record_length i ω))
    ((measurable_rivalIndicator hinv i B).comp measurable_prodMk_right) g

private lemma integrable_posteriorIntegrand {n : ℕ} (T : CostTable) {st : SelectionState n}
    {history : List (Arrival n × SelectionAction n)} (hinv : StateInv st history)
    (q : ℝ) (i : Option (Fin n)) (w : ℝ)
    (d : Option (Fin n) → ℝ) (Z : PermanentOrder (Option (Fin n)) → ℝ → ℝ)
    (σ : ℝ) (B : OfflineWithPhantom n) :
    letI := st.instMeasurableSpace
    Integrable (fun p : st.Ω × ℝ =>
      posteriorOp (alg1PredMass d (st.order p.1) i) (d i) (Z (st.order p.1)) σ
        (fun u => T.eval ((st.order p.1).keyClass i) (st.rivalIndicator i B p)
          (exposureUpdate q (d i) σ) u)
        (st.condCoverage i w p.1)) st.withPhantomMeasure := by
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  haveI := uniformUnitMeasure_isProbabilityMeasure
  haveI : IsProbabilityMeasure st.withPhantomMeasure := by
    dsimp [SelectionState.withPhantomMeasure]; infer_instance
  let g : VertexRecord n → Fin 2 → ℝ := fun h e =>
    posteriorOp (alg1PredMass d h.order i) (d i) (Z h.order) σ
      (fun u => T.eval (h.order.keyClass i) e (exposureUpdate q (d i) σ) u)
      (condProb st.μ (fun ω' => st.record ω' i) h {ω' | w ≤ st.value ω' i})
  have heq : (fun p : st.Ω × ℝ =>
      posteriorOp (alg1PredMass d (st.order p.1) i) (d i) (Z (st.order p.1)) σ
        (fun u => T.eval ((st.order p.1).keyClass i) (st.rivalIndicator i B p)
          (exposureUpdate q (d i) σ) u)
        (st.condCoverage i w p.1)) =
      fun p => g (st.record p.1 i) (st.rivalIndicator i B p) := by
    ext p
    simp [g, hinv.record_order i p.1, SelectionState.condCoverage, condCoverage]
  rw [heq]
  exact integrable_of_mem_finset_fin2
    ((hinv.measurable_record i).comp measurable_fst)
    (recordsOfLen n history.length)
    (fun p => mem_recordsOfLen _ (hinv.record_length i p.1))
    (measurable_rivalIndicator hinv i B) g

private lemma integrable_posteriorIntegrand_slice {n : ℕ} (T : CostTable) {st : SelectionState n}
    {history : List (Arrival n × SelectionAction n)} (hinv : StateInv st history)
    (q : ℝ) (i : Option (Fin n)) (w : ℝ)
    (d : Option (Fin n) → ℝ) (Z : PermanentOrder (Option (Fin n)) → ℝ → ℝ)
    (σ : ℝ) (B : OfflineWithPhantom n) (θ_ph : ℝ) :
    letI := st.instMeasurableSpace
    Integrable (fun ω : st.Ω =>
      posteriorOp (alg1PredMass d (st.order ω) i) (d i) (Z (st.order ω)) σ
        (fun u => T.eval ((st.order ω).keyClass i) (st.rivalIndicator i B (ω, θ_ph))
          (exposureUpdate q (d i) σ) u)
        (st.condCoverage i w ω)) st.μ := by
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  let g : VertexRecord n → Fin 2 → ℝ := fun h e =>
    posteriorOp (alg1PredMass d h.order i) (d i) (Z h.order) σ
      (fun u => T.eval (h.order.keyClass i) e (exposureUpdate q (d i) σ) u)
      (condProb st.μ (fun ω' => st.record ω' i) h {ω' | w ≤ st.value ω' i})
  have heq : (fun ω : st.Ω =>
      posteriorOp (alg1PredMass d (st.order ω) i) (d i) (Z (st.order ω)) σ
        (fun u => T.eval ((st.order ω).keyClass i) (st.rivalIndicator i B (ω, θ_ph))
          (exposureUpdate q (d i) σ) u)
        (st.condCoverage i w ω)) =
      fun ω => g (st.record ω i) (st.rivalIndicator i B (ω, θ_ph)) := by
    ext ω
    simp [g, hinv.record_order i ω, SelectionState.condCoverage, condCoverage]
  rw [heq]
  exact integrable_of_mem_finset_fin2
    (hinv.measurable_record i)
    (recordsOfLen n history.length)
    (fun ω => mem_recordsOfLen _ (hinv.record_length i ω))
    ((measurable_rivalIndicator hinv i B).comp measurable_prodMk_right) g

/-- Conditional independence of the raw keys `st.keys` and any record event `Q` given a record
event `P` that fixes the permanent order `π`. -/
private lemma setIntegral_keys_factor {n : ℕ} {st : SelectionState n}
    {hist : List (Arrival n × SelectionAction n)} (hinv : StateInv st hist)
    (i : Option (Fin n)) (π : PermanentOrder (Option (Fin n)))
    (P Q : VertexRecord n → Prop)
    (hP_ord : ∀ r, P r → r.order = π)
    (α : (Option (Fin n) → ℝ) → ℝ) :
    letI := st.instMeasurableSpace
    ∫ ω in {ω | P (st.record ω i)} ∩ {ω | Q (st.record ω i)}, α (st.keys ω) ∂st.μ =
      (ProbabilityTheory.cond st.μ {ω | P (st.record ω i)} {ω | Q (st.record ω i)}).toReal *
        ∫ ω in {ω | P (st.record ω i)}, α (st.keys ω) ∂st.μ := by
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  set A : Set st.Ω := {ω | P (st.record ω i)}
  set B : Set st.Ω := {ω | Q (st.record ω i)}
  have hA_meas : MeasurableSet A := hinv.measurable_record i trivial
  have hB_meas : MeasurableSet B := hinv.measurable_record i trivial
  by_cases hA0 : st.μ A = 0
  · have hAB0 : st.μ (A ∩ B) = 0 := measure_mono_null Set.inter_subset_left hA0
    rw [setIntegral_measure_zero _ hAB0, setIntegral_measure_zero _ hA0, mul_zero]
  · rcases hinv.factor with ⟨C, mC, ν, hν, φ, hφ_mp, hφ_keys, hφ_inv⟩
    letI := mC
    haveI := hν
    let μK : Measure (Option (Fin n) → ℝ) := keyMeasure (Option (Fin n))
    haveI : IsProbabilityMeasure μK := keyMeasure_isProbabilityMeasure _
    have hpreA_ne : (μK.prod ν) (φ ⁻¹' A) ≠ 0 := by
      rwa [hφ_mp.measure_preimage hA_meas.nullMeasurableSet]
    obtain ⟨⟨θ₀, c₀⟩, hθ₀_mem⟩ : (φ ⁻¹' A).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty] at hpreA_ne
      exact hpreA_ne rfl
    have hθ₀_ord : permanentOrderOfKeys θ₀ = π := by
      have h1 : P (st.record (φ (θ₀, c₀)) i) := hθ₀_mem
      have h2 := hP_ord _ h1
      rw [hinv.record_order, hinv.order_eq, hφ_keys] at h2
      exact h2
    set S : Set (Option (Fin n) → ℝ) := {θ | permanentOrderOfKeys θ = π}
    set E₁ : Set C := {c | P (st.record (φ (θ₀, c)) i)}
    set E₂ : Set C := {c | P (st.record (φ (θ₀, c)) i) ∧ Q (st.record (φ (θ₀, c)) i)}
    have hS_meas : MeasurableSet S := measurable_permanentOrderOfKeys (measurableSet_singleton π)
    have hE₁_meas : MeasurableSet E₁ :=
      (hA_meas.preimage φ.measurable).preimage measurable_prodMk_left
    have hE₂_meas : MeasurableSet E₂ :=
      ((hA_meas.inter hB_meas).preimage φ.measurable).preimage measurable_prodMk_left
    have hpreA : φ ⁻¹' A = S ×ˢ E₁ := by
      ext ⟨θ, c⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_setOf_eq, A, S, E₁]
      constructor
      · intro hP
        have hord : permanentOrderOfKeys θ = π := by
          have h2 := hP_ord _ hP
          rw [hinv.record_order, hinv.order_eq, hφ_keys] at h2
          exact h2
        have hrec := (hφ_inv θ θ₀ c (hord.trans hθ₀_ord.symm)).2
        exact ⟨hord, by rwa [← hrec]⟩
      · rintro ⟨hord, hP⟩
        have hrec := (hφ_inv θ θ₀ c (hord.trans hθ₀_ord.symm)).2
        rwa [hrec]
    have hpreAB : φ ⁻¹' (A ∩ B) = S ×ˢ E₂ := by
      ext ⟨θ, c⟩
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_setOf_eq, A, B, S, E₂]
      constructor
      · rintro ⟨hP, hQ⟩
        have hord : permanentOrderOfKeys θ = π := by
          have h2 := hP_ord _ hP
          rw [hinv.record_order, hinv.order_eq, hφ_keys] at h2
          exact h2
        have hrec := (hφ_inv θ θ₀ c (hord.trans hθ₀_ord.symm)).2
        exact ⟨hord, by rwa [← hrec], by rwa [← hrec]⟩
      · rintro ⟨hord, hP, hQ⟩
        have hrec := (hφ_inv θ θ₀ c (hord.trans hθ₀_ord.symm)).2
        exact ⟨by rwa [hrec], by rwa [hrec]⟩
    have hrect_int : ∀ (E : Set C), MeasurableSet E →
        ∫ z in S ×ˢ E, α z.1 ∂(μK.prod ν) = (∫ θ in S, α θ ∂μK) * ν.real E := by
      intro E hE
      rw [← integral_indicator (hS_meas.prod hE)]
      have hind : (S ×ˢ E).indicator (fun z : (Option (Fin n) → ℝ) × C => α z.1) =
          fun z => S.indicator α z.1 * E.indicator (fun _ => (1 : ℝ)) z.2 := by
        ext ⟨θ, c⟩
        by_cases h1 : θ ∈ S <;> by_cases h2 : c ∈ E <;> simp [h1, h2]
      rw [hind, integral_prod_mul, integral_indicator hS_meas, integral_indicator hE,
        setIntegral_one_eq_measureReal]
    have hpull : ∀ (U : Set st.Ω),
        ∫ ω in U, α (st.keys ω) ∂st.μ = ∫ z in φ ⁻¹' U, α z.1 ∂(μK.prod ν) := by
      intro U
      rw [← hφ_mp.setIntegral_preimage_emb φ.measurableEmbedding (fun ω => α (st.keys ω)) U]
      congr 1; ext ⟨θ, c⟩
      exact congrArg α (hφ_keys θ c)
    have hintA : ∫ ω in A, α (st.keys ω) ∂st.μ = (∫ θ in S, α θ ∂μK) * ν.real E₁ := by
      rw [hpull A, hpreA, hrect_int E₁ hE₁_meas]
    have hintAB : ∫ ω in A ∩ B, α (st.keys ω) ∂st.μ = (∫ θ in S, α θ ∂μK) * ν.real E₂ := by
      rw [hpull (A ∩ B), hpreAB, hrect_int E₂ hE₂_meas]
    have hmA : st.μ.real A = μK.real S * ν.real E₁ := by
      rw [measureReal_def, ← hφ_mp.measure_preimage hA_meas.nullMeasurableSet, hpreA,
        Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hmAB : st.μ.real (A ∩ B) = μK.real S * ν.real E₂ := by
      rw [measureReal_def, ← hφ_mp.measure_preimage (hA_meas.inter hB_meas).nullMeasurableSet,
        hpreAB, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hmA_ne : st.μ.real A ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hA0, measure_ne_top _ _⟩
    have hmS_ne : μK.real S ≠ 0 := left_ne_zero_of_mul (hmA ▸ hmA_ne)
    have hmE₁_ne : ν.real E₁ ≠ 0 := right_ne_zero_of_mul (hmA ▸ hmA_ne)
    have hcond : (ProbabilityTheory.cond st.μ A B).toReal =
        (st.μ.real A)⁻¹ * st.μ.real (A ∩ B) := by
      rw [ProbabilityTheory.cond_apply hA_meas, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ← measureReal_def, ← measureReal_def]
    rw [hintAB, hintA, hcond, hmA, hmAB]
    field_simp

private lemma rivalIndicator_eq_withPhantom {n : ℕ} (st : SelectionState n)
    (i : Option (Fin n)) (B : OfflineWithPhantom n) (ω : st.Ω) (θ_ph : ℝ)
    {π : PermanentOrder (Option (Fin n))} (hord : st.order ω = π) :
    st.rivalIndicator i B (ω, θ_ph) = rivalIndicatorWithPhantom π (st.keys ω) θ_ph B i := by
  subst hord
  unfold SelectionState.rivalIndicator rivalIndicatorWithPhantom
  dsimp only

private lemma alg1Step_record_dropLast {n : ℕ} (st : SelectionState n)
    (a : Arrival n) (act : SelectionAction n) (i : Option (Fin n))
    (p : (alg1Step st a act).Ω) :
    (⟨((alg1Step st a act).record p i).order,
      ((alg1Step st a act).record p i).steps.dropLast⟩ : VertexRecord n) = st.record p.1 i := by
  simp only [alg1Step, List.dropLast_concat]

private lemma alg1Step_record_getLast_winner {n : ℕ} (st : SelectionState n)
    (a : Arrival n) (act : SelectionAction n) (i : Option (Fin n))
    (p : (alg1Step st a act).Ω) :
    ((alg1Step st a act).record p i).steps.getLast?.bind StepRecord.earlierWinner =
      alg1EarlierWinner (st.order p.1) (alg1Winner st act p.1 p.2.1 p.2.2) i := by
  simp [alg1Step]

private lemma alg1Step_earlierWinner_meas_and_factor {n : ℕ}
    {st : SelectionState n} {hist : List (Arrival n × SelectionAction n)}
    (a : Arrival n) (act : SelectionAction n)
    (hinv' : StateInv (alg1Step st a act) (hist ++ [(a, act)]))
    (i : Option (Fin n)) (h : VertexRecord n)
    (R : Option (Option (Fin n)) → Prop) (α : (Option (Fin n) → ℝ) → ℝ) :
    let st' := alg1Step st a act
    letI := st'.instMeasurableSpace
    let H_i : st'.Ω → VertexRecord n := fun p => st.record p.1 i
    let K_i : st'.Ω → Option (Option (Fin n)) := fun p =>
      alg1EarlierWinner (st.order p.1) (alg1Winner st act p.1 p.2.1 p.2.2) i
    MeasurableSet {p : st'.Ω | R (K_i p)} ∧
      ∫ p in {p : st'.Ω | H_i p = h} ∩ {p : st'.Ω | R (K_i p)}, α (st'.keys p) ∂st'.μ =
        condProb st'.μ H_i h {p : st'.Ω | R (K_i p)} *
          ∫ p in {p : st'.Ω | H_i p = h}, α (st'.keys p) ∂st'.μ := by
  intro st'
  letI := st'.instMeasurableSpace
  intro H_i K_i
  let P : VertexRecord n → Prop := fun r => (⟨r.order, r.steps.dropLast⟩ : VertexRecord n) = h
  let Q : VertexRecord n → Prop := fun r =>
    R (r.steps.getLast?.bind StepRecord.earlierWinner)
  have hP_set : {p : st'.Ω | P (st'.record p i)} = {p : st'.Ω | H_i p = h} := by
    ext p
    simp only [Set.mem_setOf_eq, P, H_i, st', alg1Step_record_dropLast]
  have hQ_set : {p : st'.Ω | Q (st'.record p i)} = {p : st'.Ω | R (K_i p)} := by
    ext p
    simp only [Set.mem_setOf_eq, Q, K_i, st', alg1Step_record_getLast_winner]
  have hP_ord : ∀ r, P r → r.order = h.order := fun r hr => by
    have hr' : (⟨r.order, r.steps.dropLast⟩ : VertexRecord n) = h := hr
    rw [← hr']
  refine ⟨?_, ?_⟩
  · rw [← hQ_set]
    exact hinv'.measurable_record i (show MeasurableSet {r : VertexRecord n | Q r} from trivial)
  · have hf := setIntegral_keys_factor hinv' i h.order P Q hP_ord α
    rw [hP_set, hQ_set] at hf
    exact hf

private lemma rivalExpectedCost_step_eq_posterior {n : ℕ}
    (h_lem_4_2 : S_lem_4_2) (T : CostTable)
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (act : SelectionAction n)
    (i : Option (Fin n)) (w : ℝ) (hw : 0 < w) (ht : 0 < act.d i)
    (B : OfflineWithPhantom n) :
    let st := alg1Run n history
    let st' := alg1Step st a act
    let q := exposure history i w
    let σ := relevanceBit a i w
    rivalExpectedCost T st' (exposureUpdate q (act.d i) σ) i w B =
      statePosteriorExpectedCost T st q i w act.d (act.Z i) σ B := by
  intro st st' q σ
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  letI := st'.instMeasurableSpace
  letI := st'.isProbabilityMeasure
  haveI := uniformUnitMeasure_isProbabilityMeasure
  haveI : IsProbabilityMeasure (keyMeasure (Option (Fin n))) :=
    keyMeasure_isProbabilityMeasure _
  have hinv : StateInv st history := alg1Inv_of_history history
  have hinv' : StateInv st' (history ++ [(a, act)]) := alg1Step_inv st history (a, act) hinv
  set t := act.d i
  set q' := exposureUpdate q t σ
  have hσ_eq : σ = if w ≤ vertexWeight a i then 1 else 0 := relevanceBit_eq a i w
  have hae := ((h_lem_4_2 n history a act).2 i w hw).1 ht
  unfold rivalExpectedCost statePosteriorExpectedCost
  dsimp only [SelectionState.withPhantomMeasure]
  rw [integral_prod_symm _ (integrable_costIntegrand T hinv' q' i w B),
    integral_prod_symm _ (integrable_posteriorIntegrand T hinv q i w act.d (act.Z i) σ B)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ_ph => ?_)
  dsimp only
  let fL : st'.Ω → ℝ := fun p =>
    T.eval ((st'.order p).keyClass i) (st'.rivalIndicator i B (p, θ_ph)) q'
      (st'.condCoverage i w p)
  let fR0 : st.Ω → ℝ := fun ω =>
    posteriorOp (alg1PredMass act.d (st.order ω) i) t (act.Z i (st.order ω)) σ
      (fun u => T.eval ((st.order ω).keyClass i) (st.rivalIndicator i B (ω, θ_ph)) q' u)
      (st.condCoverage i w ω)
  have hfL_int : Integrable fL st'.μ :=
    integrable_costIntegrand_slice T hinv' q' i w B θ_ph
  have hfR0_int : Integrable fR0 st.μ :=
    integrable_posteriorIntegrand_slice T hinv q i w act.d (act.Z i) σ B θ_ph
  let μC : Measure ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) :=
    (keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n)))
  have hlift : ∫ ω : st.Ω, fR0 ω ∂st.μ = ∫ p : st'.Ω, fR0 p.1 ∂st'.μ :=
    (integral_fst_eq st.μ μC fR0).symm
  have hfR_int : Integrable (fun p : st'.Ω => fR0 p.1) st'.μ :=
    hfR0_int.comp_fst (ν := μC)
  change ∫ p, fL p ∂st'.μ = ∫ ω, fR0 ω ∂st.μ
  rw [hlift]
  let H_i : st'.Ω → VertexRecord n := fun p => st.record p.1 i
  have hH_meas : Measurable H_i := (hinv.measurable_record i).comp measurable_fst
  let F := recordsOfLen n history.length
  have hH_mem : ∀ p : st'.Ω, H_i p ∈ F := fun p =>
    mem_recordsOfLen _ (hinv.record_length i p.1)
  rw [integral_eq_sum_fiber hH_meas F hH_mem hfL_int,
    integral_eq_sum_fiber hH_meas F hH_mem hfR_int]
  refine Finset.sum_congr rfl fun h _ => ?_
  set Eh : Set st'.Ω := {p | H_i p = h}
  have hEh_meas : MeasurableSet Eh := hH_meas (measurableSet_singleton h)
  by_cases hEh0 : st'.μ Eh = 0
  · rw [setIntegral_measure_zero _ hEh0, setIntegral_measure_zero _ hEh0]
  · obtain ⟨p₀, hp₀_mem, hp₀⟩ := exists_mem_of_ae hEh0 hae
    have hp₀_H : H_i p₀ = h := hp₀_mem
    set π := h.order
    set xh := alg1PredMass act.d π i
    set vh := condProb st.μ (fun ω' => st.record ω' i) h {ω' | w ≤ st.value ω' i}
    set v₁ := branchCoverage1 xh t (act.Z i π) vh
    set v₀ := branchCoverage0 xh t (act.Z i π) σ vh
    have hp_ord : ∀ p ∈ Eh, st.order p.1 = π := fun p hp => by
      rw [← hinv.record_order i p.1]; exact congrArg VertexRecord.order hp
    have hp_cov : ∀ p ∈ Eh, st.condCoverage i w p.1 = vh := fun p hp => by
      change condProb st.μ (fun ω' => st.record ω' i) (H_i p) _ = _
      rw [show H_i p = h from hp]
    have hp₀_ord : st.order p₀.1 = π := hp_ord p₀ hp₀_mem
    let K_i : st'.Ω → Option (Option (Fin n)) := fun p =>
      alg1EarlierWinner (st.order p.1) (alg1Winner st act p.1 p.2.1 p.2.2) i
    have hK_ne_prob : condProb st'.μ H_i h {p' | K_i p' ≠ none} = xh := by
      have hk := hp₀.2.2.2.1
      dsimp only at hk
      rwa [show st.record p₀.1 i = h from hp₀_H, hp₀_ord] at hk
    have hK_eq_prob : condProb st'.μ H_i h {p' | K_i p' = none} = 1 - xh := by
      have hk := hp₀.2.2.2.2.1
      dsimp only at hk
      rwa [show st.record p₀.1 i = h from hp₀_H, hp₀_ord] at hk
    let α : ℝ → (Option (Fin n) → ℝ) → ℝ := fun u θ =>
      T.eval (π.keyClass i) (rivalIndicatorWithPhantom π θ θ_ph B i) q' u
    have hα_int : ∀ u : ℝ, Integrable (fun p : st'.Ω => α u (st'.keys p)) st'.μ := fun u =>
      integrable_of_mem_finset
        ((measurable_rivalIndicatorWithPhantom_keys π θ_ph B i).comp hinv'.measurable_keys)
        Finset.univ (fun _ => Finset.mem_univ _)
        (fun e => T.eval (π.keyClass i) e q' u)
    have hKeq_meas : MeasurableSet {p : st'.Ω | K_i p = none} :=
      (alg1Step_earlierWinner_meas_and_factor a act hinv' i h (· = none) (α v₀)).1
    have hKne_meas : MeasurableSet {p : st'.Ω | K_i p ≠ none} :=
      (alg1Step_earlierWinner_meas_and_factor a act hinv' i h (· ≠ none) (α v₁)).1
    have hfactor_ne :
        ∫ p in Eh ∩ {p | K_i p ≠ none}, α v₁ (st'.keys p) ∂st'.μ =
          xh * ∫ p in Eh, α v₁ (st'.keys p) ∂st'.μ := by
      have hf := (alg1Step_earlierWinner_meas_and_factor a act hinv' i h (· ≠ none) (α v₁)).2
      exact hf.trans (congrArg (· * _) hK_ne_prob)
    have hfactor_eq :
        ∫ p in Eh ∩ {p | K_i p = none}, α v₀ (st'.keys p) ∂st'.μ =
          (1 - xh) * ∫ p in Eh, α v₀ (st'.keys p) ∂st'.μ := by
      have hf := (alg1Step_earlierWinner_meas_and_factor a act hinv' i h (· = none) (α v₀)).2
      exact hf.trans (congrArg (· * _) hK_eq_prob)
    have hsplit : Eh = (Eh ∩ {p | K_i p ≠ none}) ∪ (Eh ∩ {p | K_i p = none}) := by
      ext p
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
      exact ⟨fun hp => (ne_or_eq (K_i p) none).imp (fun hk => ⟨hp, hk⟩) (fun hk => ⟨hp, hk⟩),
        fun hp => hp.elim And.left And.left⟩
    have hdisj : Disjoint (Eh ∩ {p | K_i p ≠ none}) (Eh ∩ {p | K_i p = none}) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.2
    have hL_split : ∫ p in Eh, fL p ∂st'.μ =
        (∫ p in Eh ∩ {p | K_i p ≠ none}, fL p ∂st'.μ) +
        (∫ p in Eh ∩ {p | K_i p = none}, fL p ∂st'.μ) := by
      have hu := setIntegral_union hdisj (hEh_meas.inter hKeq_meas)
        (hfL_int.integrableOn (s := Eh ∩ {p | K_i p ≠ none}))
        (hfL_int.integrableOn (s := Eh ∩ {p | K_i p = none}))
      rwa [← hsplit] at hu
    have hL_eq : ∫ p in Eh ∩ {p | K_i p = none}, fL p ∂st'.μ =
        (1 - xh) * ∫ p in Eh, α v₀ (st'.keys p) ∂st'.μ := by
      rw [← hfactor_eq]
      refine setIntegral_congr_ae (hEh_meas.inter hKeq_meas) ?_
      filter_upwards [hae] with p hp ⟨hpEh, hpK⟩
      have hord : st.order p.1 = π := hp_ord p hpEh
      have hcov : st.condCoverage i w p.1 = vh := hp_cov p hpEh
      have hv' : st'.condCoverage i w p =
          1 - ((1 - (alg1PredMass act.d (st.order p.1) i + t)) * (1 - st.condCoverage i w p.1) +
            (1 - (if w ≤ vertexWeight a i then (1 : ℝ) else 0)) *
              act.Z i (st.order p.1) (1 - st.condCoverage i w p.1)) /
            (1 - alg1PredMass act.d (st.order p.1) i) := hp.2.2.2.2.2.2 hpK
      rw [hord, hcov, ← hσ_eq] at hv'
      have hri : st'.rivalIndicator i B (p, θ_ph) =
          rivalIndicatorWithPhantom π (st'.keys p) θ_ph B i :=
        rivalIndicator_eq_withPhantom st' i B p θ_ph hord
      change T.eval ((st.order p.1).keyClass i) (st'.rivalIndicator i B (p, θ_ph)) q'
          (st'.condCoverage i w p) =
        T.eval (π.keyClass i) (rivalIndicatorWithPhantom π (st'.keys p) θ_ph B i) q' v₀
      rw [hord, hri, hv']
      rfl
    have hL_ne : ∫ p in Eh ∩ {p | K_i p ≠ none}, fL p ∂st'.μ =
        xh * ∫ p in Eh, α v₁ (st'.keys p) ∂st'.μ := by
      have hxh_nn : 0 ≤ xh := alg1PredMass_nonneg act π i
      rcases lt_or_eq_of_le hxh_nn with hxh_pos | hxh_zero
      · rw [← hfactor_ne]
        refine setIntegral_congr_ae (hEh_meas.inter hKne_meas) ?_
        filter_upwards [hae] with p hp ⟨hpEh, hpK⟩
        have hord : st.order p.1 = π := hp_ord p hpEh
        have hcov : st.condCoverage i w p.1 = vh := hp_cov p hpEh
        have hxpos : 0 < alg1PredMass act.d (st.order p.1) i := by rwa [hord]
        have hv' : st'.condCoverage i w p =
            1 - ((alg1PredMass act.d (st.order p.1) i + t) * (1 - st.condCoverage i w p.1) -
              act.Z i (st.order p.1) (1 - st.condCoverage i w p.1)) /
              alg1PredMass act.d (st.order p.1) i := hp.2.2.2.2.2.1 hxpos hpK
        rw [hord, hcov] at hv'
        have hri : st'.rivalIndicator i B (p, θ_ph) =
            rivalIndicatorWithPhantom π (st'.keys p) θ_ph B i :=
          rivalIndicator_eq_withPhantom st' i B p θ_ph hord
        change T.eval ((st.order p.1).keyClass i) (st'.rivalIndicator i B (p, θ_ph)) q'
            (st'.condCoverage i w p) =
          T.eval (π.keyClass i) (rivalIndicatorWithPhantom π (st'.keys p) θ_ph B i) q' v₁
        rw [hord, hri, hv']
        rfl
      · have hzero_meas : st'.μ (Eh ∩ {p | K_i p ≠ none}) = 0 := by
          have hc : (st'.μ.real Eh)⁻¹ * st'.μ.real (Eh ∩ {p | K_i p ≠ none}) = 0 := by
            have h1 : (ProbabilityTheory.cond st'.μ Eh {p' | K_i p' ≠ none}).toReal = 0 := by
              have h2 := hK_ne_prob
              rw [← hxh_zero] at h2
              exact h2
            rw [ProbabilityTheory.cond_apply hEh_meas, ENNReal.toReal_mul, ENNReal.toReal_inv,
              ← measureReal_def, ← measureReal_def] at h1
            exact h1
          have hEh_ne : st'.μ.real Eh ≠ 0 :=
            ENNReal.toReal_ne_zero.mpr ⟨hEh0, measure_ne_top _ _⟩
          have hr0 : st'.μ.real (Eh ∩ {p | K_i p ≠ none}) = 0 :=
            (mul_eq_zero.mp hc).resolve_left (inv_ne_zero hEh_ne)
          exact (ENNReal.toReal_eq_zero_iff _).mp hr0 |>.resolve_right (measure_ne_top _ _)
        rw [setIntegral_measure_zero _ hzero_meas, ← hxh_zero, zero_mul]
    have hi_v1 : IntegrableOn (fun p : st'.Ω => xh * α v₁ (st'.keys p)) Eh st'.μ :=
      (hα_int v₁).integrableOn.const_mul xh
    have hi_v0 : IntegrableOn (fun p : st'.Ω => (1 - xh) * α v₀ (st'.keys p)) Eh st'.μ :=
      (hα_int v₀).integrableOn.const_mul (1 - xh)
    rw [hL_split, hL_ne, hL_eq, ← integral_const_mul, ← integral_const_mul,
      ← integral_add hi_v1 hi_v0]
    refine setIntegral_congr_fun hEh_meas fun p hpEh => ?_
    have hord : st.order p.1 = π := hp_ord p hpEh
    have hcov : st.condCoverage i w p.1 = vh := hp_cov p hpEh
    have hri : st.rivalIndicator i B (p.1, θ_ph) =
        rivalIndicatorWithPhantom π (st'.keys p) θ_ph B i :=
      rivalIndicator_eq_withPhantom st i B p.1 θ_ph hord
    simp only [fR0, posteriorOp, hord, hcov, hri, α, xh, v₁, v₀]

private lemma level_gain_eq {n : ℕ}
    (h_lem_4_2 : S_lem_4_2)
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (act : SelectionAction n)
    (i : Option (Fin n)) (w : ℝ) (hw : 0 < w) (ht : 0 < act.d i) :
    let st := alg1Run n history
    let st' := alg1Step st a act
    letI := st'.instMeasurableSpace
    relevanceBit a i w * stateExpectedGain st i w (act.Z i) =
      st'.μ.real {p : st'.Ω | w ≤ st'.value p i} -
        st'.μ.real {p : st'.Ω | w ≤ st.value p.1 i} := by
  intro st st'
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  letI := st'.instMeasurableSpace
  letI := st'.isProbabilityMeasure
  haveI : IsProbabilityMeasure (keyMeasure (Option (Fin n))) :=
    keyMeasure_isProbabilityMeasure _
  have hinv : StateInv st history := alg1Inv_of_history history
  have hinv' : StateInv st' (history ++ [(a, act)]) := alg1Step_inv st history (a, act) hinv
  set σ := relevanceBit a i w
  have hσ_eq : σ = if w ≤ vertexWeight a i then 1 else 0 := relevanceBit_eq a i w
  have hae := ((h_lem_4_2 n history a act).2 i w hw).1 ht
  let g0 : st.Ω → ℝ := fun ω => σ * act.Z i (st.order ω) (1 - st.condCoverage i w ω)
  have hg0_int : Integrable g0 st.μ := by
    let g : VertexRecord n → ℝ := fun h =>
      σ * act.Z i h.order
        (1 - condProb st.μ (fun ω' => st.record ω' i) h {ω' | w ≤ st.value ω' i})
    have heq : g0 = fun ω => g (st.record ω i) := by
      ext ω; simp [g0, g, hinv.record_order i ω, SelectionState.condCoverage, condCoverage]
    rw [heq]
    exact integrable_of_mem_finset (hinv.measurable_record i)
      (recordsOfLen n history.length)
      (fun ω => mem_recordsOfLen _ (hinv.record_length i ω)) g
  let μC : Measure ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) :=
    (keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n)))
  have hLHS : σ * stateExpectedGain st i w (act.Z i) = ∫ p : st'.Ω, g0 p.1 ∂st'.μ := by
    unfold stateExpectedGain
    rw [← integral_const_mul]
    exact (integral_fst_eq st.μ μC g0).symm
  let Δ : st'.Ω → ℝ := fun p =>
    (if w ≤ st'.value p i then (1 : ℝ) else 0) - (if w ≤ st.value p.1 i then (1 : ℝ) else 0)
  have hm1 : MeasurableSet {p : st'.Ω | w ≤ st'.value p i} :=
    measurableSet_le measurable_const (hinv'.measurable_value i)
  have hm2 : MeasurableSet {p : st'.Ω | w ≤ st.value p.1 i} :=
    measurableSet_le measurable_const ((hinv.measurable_value i).comp measurable_fst)
  have hi1 : Integrable (fun p : st'.Ω => if w ≤ st'.value p i then (1 : ℝ) else 0) st'.μ := by
    have : (fun p : st'.Ω => if w ≤ st'.value p i then (1 : ℝ) else 0) =
        ({p : st'.Ω | w ≤ st'.value p i}).indicator (fun _ => (1 : ℝ)) := by
      ext p; by_cases h : w ≤ st'.value p i <;> simp [h]
    rw [this]; exact (integrable_const (1 : ℝ)).indicator hm1
  have hi2 : Integrable (fun p : st'.Ω => if w ≤ st.value p.1 i then (1 : ℝ) else 0) st'.μ := by
    have : (fun p : st'.Ω => if w ≤ st.value p.1 i then (1 : ℝ) else 0) =
        ({p : st'.Ω | w ≤ st.value p.1 i}).indicator (fun _ => (1 : ℝ)) := by
      ext p; by_cases h : w ≤ st.value p.1 i <;> simp [h]
    rw [this]; exact (integrable_const (1 : ℝ)).indicator hm2
  have hΔ_int : Integrable Δ st'.μ := hi1.sub hi2
  have hRHS : ∫ p : st'.Ω, Δ p ∂st'.μ =
      st'.μ.real {p : st'.Ω | w ≤ st'.value p i} -
        st'.μ.real {p : st'.Ω | w ≤ st.value p.1 i} := by
    rw [integral_sub hi1 hi2]
    have he1 : (fun p : st'.Ω => if w ≤ st'.value p i then (1 : ℝ) else 0) =
        ({p : st'.Ω | w ≤ st'.value p i}).indicator (fun _ => (1 : ℝ)) := by
      ext p; by_cases h : w ≤ st'.value p i <;> simp [h]
    have he2 : (fun p : st'.Ω => if w ≤ st.value p.1 i then (1 : ℝ) else 0) =
        ({p : st'.Ω | w ≤ st.value p.1 i}).indicator (fun _ => (1 : ℝ)) := by
      ext p; by_cases h : w ≤ st.value p.1 i <;> simp [h]
    rw [he1, he2, integral_indicator hm1, integral_indicator hm2,
      setIntegral_one_eq_measureReal, setIntegral_one_eq_measureReal]
  rw [hLHS, ← hRHS]
  let H_i : st'.Ω → VertexRecord n := fun p => st.record p.1 i
  have hH_meas : Measurable H_i := (hinv.measurable_record i).comp measurable_fst
  let F := recordsOfLen n history.length
  have hH_mem : ∀ p : st'.Ω, H_i p ∈ F := fun p =>
    mem_recordsOfLen _ (hinv.record_length i p.1)
  have hg_int : Integrable (fun p : st'.Ω => g0 p.1) st'.μ := hg0_int.comp_fst (ν := μC)
  rw [integral_eq_sum_fiber hH_meas F hH_mem hg_int,
    integral_eq_sum_fiber hH_meas F hH_mem hΔ_int]
  refine Finset.sum_congr rfl fun h _ => ?_
  set Eh : Set st'.Ω := {p | H_i p = h}
  have hEh_meas : MeasurableSet Eh := hH_meas (measurableSet_singleton h)
  by_cases hEh0 : st'.μ Eh = 0
  · rw [setIntegral_measure_zero _ hEh0, setIntegral_measure_zero _ hEh0]
  · obtain ⟨p₀, hp₀_mem, hp₀⟩ := exists_mem_of_ae hEh0 hae
    set vh := condProb st.μ (fun ω' => st.record ω' i) h {ω' | w ≤ st.value ω' i}
    set c := σ * act.Z i h.order (1 - vh)
    have hL : ∫ p in Eh, g0 p.1 ∂st'.μ = st'.μ.real Eh * c := by
      have hcongr : ∫ p in Eh, g0 p.1 ∂st'.μ = ∫ _ in Eh, c ∂st'.μ := by
        refine setIntegral_congr_fun hEh_meas fun p hp => ?_
        have hord : st.order p.1 = h.order := by
          rw [← hinv.record_order i p.1]; exact congrArg VertexRecord.order hp
        have hcov : st.condCoverage i w p.1 = vh := by
          change condProb st.μ (fun ω' => st.record ω' i) (H_i p) _ = _
          rw [show H_i p = h from hp]
        simp [g0, c, hord, hcov]
      rw [hcongr, setIntegral_const, smul_eq_mul]
    have hcond := hp₀.2.2.1
    dsimp only [SelectionState.condUncovered] at hcond
    have hp₀_H : st.record p₀.1 i = h := hp₀_mem
    have hp₀_ord : st.order p₀.1 = h.order := by
      rw [← hinv.record_order i p₀.1, hp₀_H]
    have hp₀_cov : st.condCoverage i w p₀.1 = vh := by
      change condProb st.μ (fun ω' => st.record ω' i) (st.record p₀.1 i) _ = _
      rw [hp₀_H]
    rw [hp₀_H, hp₀_ord, hp₀_cov, ← hσ_eq] at hcond
    have hcond_eq : (st'.μ.real Eh)⁻¹ * ∫ p in Eh, Δ p ∂st'.μ = c := by
      change ∫ p', Δ p' ∂(ProbabilityTheory.cond st'.μ Eh) = c at hcond
      rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
        ← measureReal_def, smul_eq_mul] at hcond
      exact hcond
    have hEh_ne : st'.μ.real Eh ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hEh0, measure_ne_top _ _⟩
    rw [hL, ← hcond_eq, ← mul_assoc, mul_inv_cancel₀ hEh_ne, one_mul]

private lemma integrableOn_Ioi_of_piecewise_const (f : ℝ → ℝ) :
    ∀ (k : ℕ) (S : Finset ℝ), S.card = k → ∀ (a : ℝ),
      (∀ x ∈ S, a < x) →
      (∀ w₁ w₂, a < w₁ → w₁ ≤ w₂ → (∀ x ∈ S, x < w₁ ∨ w₂ ≤ x) → f w₁ = f w₂) →
      (∀ w, a < w → (∀ x ∈ S, x < w) → f w = 0) →
      IntegrableOn f (Set.Ioi a) volume := by
  intro k
  induction k with
  | zero =>
    intro S hcard a _ _ hzero
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    refine integrableOn_zero.congr_fun (fun w hw => ?_) measurableSet_Ioi
    exact (hzero w hw (by simp [hS])).symm
  | succ k ih =>
    intro S hcard a hpos hconst hzero
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set m := S.min' hne
    have hm_mem : m ∈ S := Finset.min'_mem S hne
    have ham : a < m := hpos m hm_mem
    rw [← Set.Ioc_union_Ioi_eq_Ioi ham.le, integrableOn_union]
    refine ⟨?_, ?_⟩
    · have hc : IntegrableOn (fun _ : ℝ => f m) (Set.Ioc a m) volume :=
        integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      refine hc.congr_fun (fun w hw => ?_) measurableSet_Ioc
      exact (hconst w m hw.1 hw.2 fun x hx => Or.inr (Finset.min'_le S x hx)).symm
    · refine ih (S.erase m) (by rw [Finset.card_erase_of_mem hm_mem, hcard]; omega) m ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hxm, hxS⟩
        exact lt_of_le_of_ne (Finset.min'_le S x hxS) (Ne.symm hxm)
      · intro w₁ w₂ hw₁ hw₁₂ hsep
        refine hconst w₁ w₂ (ham.trans hw₁) hw₁₂ fun x hx => ?_
        by_cases hxm : x = m
        · exact Or.inl (hxm ▸ hw₁)
        · exact hsep x (Finset.mem_erase.mpr ⟨hxm, hx⟩)
      · intro w hw hlt
        refine hzero w (ham.trans hw) fun x hx => ?_
        by_cases hxm : x = m
        · exact hxm ▸ hw
        · exact hlt x (Finset.mem_erase.mpr ⟨hxm, hx⟩)

private lemma integrableOn_potentialLevel {n : ℕ}
    (h_clm : S_clm_5_3_potential) {T : CostTable} (hT : T.Valid)
    (history : List (Arrival n × SelectionAction n)) (i : Option (Fin n)) :
    IntegrableOn (potentialLevel T history i) (Set.Ioi 0) volume := by
  classical
  have hpot := (h_clm T hT n i).1 history
  set S : Finset ℝ :=
    (history.toFinset.image (fun p => vertexWeight p.1 i)).filter (fun x => 0 < x)
  refine integrableOn_Ioi_of_piecewise_const (potentialLevel T history i) S.card S rfl 0 ?_ ?_ ?_
  · intro x hx; exact (Finset.mem_filter.mp hx).2
  · intro w₁ w₂ hw₁ hw₁₂ hsep
    refine hpot.2.2.1 w₁ w₂ hw₁ hw₁₂ fun p hp => ?_
    by_cases hpos : 0 < vertexWeight p.1 i
    · exact hsep _ (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, rfl⟩, hpos⟩)
    · exact Or.inl (lt_of_le_of_lt (le_of_not_gt hpos) hw₁)
  · intro w hw hlt
    refine (hpot.2.2.2 w hw fun p hp => ?_).2.2.2
    by_cases hpos : 0 < vertexWeight p.1 i
    · exact hlt _ (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, rfl⟩, hpos⟩)
    · exact lt_of_le_of_lt (le_of_not_gt hpos) hw

private lemma integrableOn_meas_le_of_integrable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R : Ω → ℝ} (h_int : Integrable R P) (h_nn : 0 ≤ᵐ[P] R) :
    IntegrableOn (fun w : ℝ => P.real {ω | w ≤ R ω}) (Set.Ioi 0) volume := by
  have h_anti : Antitone (fun w : ℝ => P {ω | w ≤ R ω}) := fun _ _ hw =>
    measure_mono (fun _ h => hw.trans h)
  have h_meas : Measurable (fun w : ℝ => P.real {ω | w ≤ R ω}) :=
    h_anti.measurable.ennreal_toReal
  refine ⟨h_meas.aestronglyMeasurable, ?_⟩
  have h_lint : ∫⁻ w in Set.Ioi (0 : ℝ), P {ω | w ≤ R ω} < ⊤ := by
    rw [← lintegral_eq_lintegral_meas_le P h_nn h_int.aemeasurable]
    exact h_int.lintegral_lt_top
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun w _ => ?_) h_lint
  rw [Real.enorm_of_nonneg measureReal_nonneg]
  exact ENNReal.ofReal_toReal_le

private lemma integral_relevance_const {w_i c : ℝ} (hw : 0 ≤ w_i) :
    IntegrableOn (fun w : ℝ => (if w ≤ w_i then (1 : ℝ) else 0) * c) (Set.Ioi 0) volume ∧
    ∫ w in Set.Ioi (0 : ℝ), (if w ≤ w_i then (1 : ℝ) else 0) * c = c * w_i := by
  have h_eq : (fun w : ℝ => (if w ≤ w_i then (1 : ℝ) else 0) * c) =
      (Set.Iic w_i).indicator (fun _ => c) := by
    ext w; by_cases h : w ≤ w_i <;> simp [h]
  rw [h_eq]
  have h_int : IntegrableOn ((Set.Iic w_i).indicator (fun _ => c)) (Set.Ioi 0) volume := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic]
    dsimp only [IntegrableOn]
    rw [Measure.restrict_restrict measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
    exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  refine ⟨h_int, ?_⟩
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc_of_le hw, sub_zero, smul_eq_mul, mul_comm]

private lemma foldl_winner_ne_some {V : Type*} (χ : V → Bool) (i : V) (hχ : χ i = false) :
    ∀ (L : List V) (acc : Option V), acc ≠ some i →
      L.foldl (fun cur j => if χ j then some j else cur) acc ≠ some i := by
  intro L
  induction L with
  | nil => intro acc hacc; exact hacc
  | cons j L' ih =>
    intro acc hacc
    dsimp only [List.foldl_cons]
    apply ih
    by_cases hj : χ j = true
    · simp only [hj, ite_true, ne_eq, Option.some.injEq]
      intro heq
      rw [heq, hχ] at hj
      exact Bool.false_ne_true hj
    · simp [hj, hacc]

end Helpers

/-- Level-wise, arbitrary-`γ` form of Lemma 5.6 (second conjunct of `S_lem_5_6`): the paper's
proof integrates the passing test at each level, so it allows `s_i` to depend on the level. -/
private theorem lem_5_6_levelwise (h_lem_4_2 : S_lem_4_2)
    (h_clm_5_3_potential : S_clm_5_3_potential) :
    ∀ (T : CostTable), T.Valid →
    ∀ (γ : ℝ) (n : ℕ) (history : List (Arrival n × SelectionAction n))
      (a : Arrival n) (act : SelectionAction n)
      (i : Option (Fin n)) (p_i : ℝ) (s_i : ℝ → ℝ),
      AEStronglyMeasurable s_i (volume.restrict (Set.Ioi (0 : ℝ))) →
      (∀ w : ℝ, 0 < w → ValidBenchmarkCoeffs p_i (s_i w)) →
      ((0 < act.d i ∧
        ∀ w : ℝ, 0 < w →
          stateTestPassesWithGamma γ T (alg1Run n history) (exposure history i w)
            (indepCoverage history i w) i w act.d (act.Z i) p_i (s_i w)
            (relevanceBit a i w)) ∨
       (act.d i = 0 ∧ p_i = 0)) →
      let st := alg1Run n history
      let st' := alg1Step st a act
      letI := st'.instMeasurableSpace
      let gain_i : ℝ := ∫ p : st'.Ω, (st'.value p i - st.value p.1 i) ∂st'.μ
      let Phi_i : ℝ := potential T history i
      0 ≤ gain_i + p_i * (Phi_i - γ * vertexWeight a i) +
        ∫ w in Set.Ioi (0 : ℝ),
          s_i w * (potentialLevel T history i w -
            potentialLevel T (history ++ [(a, act)]) i w) := by
  intro T hT γ n history a act i p_i s_i hs_meas hcoeffs hcases
  dsimp only
  set st := alg1Run n history
  set st' := alg1Step st a act
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  letI := st'.instMeasurableSpace
  letI := st'.isProbabilityMeasure
  haveI := uniformUnitMeasure_isProbabilityMeasure
  haveI : IsProbabilityMeasure (keyMeasure (Option (Fin n))) :=
    keyMeasure_isProbabilityMeasure _
  have hinv : StateInv st history := alg1Inv_of_history history
  have hinv' : StateInv st' (history ++ [(a, act)]) := alg1Step_inv st history (a, act) hinv
  have hrun : alg1Run n (history ++ [(a, act)]) = st' := alg1Run_append_singleton history a act
  have hc_int : IntegrableOn (potentialLevel T history i) (Set.Ioi 0) volume :=
    integrableOn_potentialLevel h_clm_5_3_potential hT history i
  have hc'_int : IntegrableOn (potentialLevel T (history ++ [(a, act)]) i) (Set.Ioi 0) volume :=
    integrableOn_potentialLevel h_clm_5_3_potential hT (history ++ [(a, act)]) i
  have hs_int : IntegrableOn
      (fun w => s_i w * (potentialLevel T history i w -
        potentialLevel T (history ++ [(a, act)]) i w)) (Set.Ioi 0) volume := by
    refine Integrable.bdd_mul (c := 1) (hc_int.sub hc'_int) hs_meas ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun w hw => ?_)
    obtain ⟨hp0, _, hs0, hs1⟩ := hcoeffs w hw
    rw [Real.norm_eq_abs, abs_of_nonneg hs0]
    linarith
  rcases hcases with ⟨ht, htests⟩ | ⟨ht0, hp0⟩
  · -- Case 1: 0 < act.d i and all level tests pass
    have hR_val_fin : ∃ S : Finset ℝ, ∀ p : st'.Ω, st.value p.1 i ∈ S := by
      classical
      refine ⟨insert 0 (history.toFinset.image (fun q => vertexWeight q.1 i)), fun p => ?_⟩
      rcases hinv.value_mem i p.1 with h0 | ⟨q, hq, hv⟩
      · exact Finset.mem_insert.mpr (Or.inl h0)
      · exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨q, List.mem_toFinset.mpr hq, hv.symm⟩)
    have hR'_val_fin : ∃ S : Finset ℝ, ∀ p : st'.Ω, st'.value p i ∈ S := by
      classical
      refine ⟨insert 0 ((history ++ [(a, act)]).toFinset.image (fun q => vertexWeight q.1 i)),
        fun p => ?_⟩
      rcases hinv'.value_mem i p with h0 | ⟨q, hq, hv⟩
      · exact Finset.mem_insert.mpr (Or.inl h0)
      · exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨q, List.mem_toFinset.mpr hq, hv.symm⟩)
    obtain ⟨SR, hSR⟩ := hR_val_fin
    obtain ⟨SR', hSR'⟩ := hR'_val_fin
    have hR_int : Integrable (fun p : st'.Ω => st.value p.1 i) st'.μ := by
      classical
      exact integrable_of_mem_finset ((hinv.measurable_value i).comp measurable_fst) SR hSR id
    have hR'_int : Integrable (fun p : st'.Ω => st'.value p i) st'.μ := by
      classical
      exact integrable_of_mem_finset (hinv'.measurable_value i) SR' hSR' id
    have hR_nn : (0 : st'.Ω → ℝ) ≤ᵐ[st'.μ] fun p => st.value p.1 i :=
      Filter.Eventually.of_forall fun p => by
        rcases hinv.value_mem i p.1 with h0 | ⟨q, _, hv⟩
        · simp [h0]
        · simp only [Pi.zero_apply, hv]; exact vertexWeight_nonneg q.1 i
    have hR'_nn : (0 : st'.Ω → ℝ) ≤ᵐ[st'.μ] fun p => st'.value p i :=
      Filter.Eventually.of_forall fun p => by
        rcases hinv'.value_mem i p with h0 | ⟨q, _, hv⟩
        · simp [h0]
        · simp only [Pi.zero_apply, hv]; exact vertexWeight_nonneg q.1 i
    obtain ⟨B_star, hB_star⟩ := ((h_clm_5_3_potential T hT n i).1 (history ++ [(a, act)])).1
    have hpt : ∀ w ∈ Set.Ioi (0 : ℝ),
        0 ≤ (st'.μ.real {p : st'.Ω | w ≤ st'.value p i} -
              st'.μ.real {p : st'.Ω | w ≤ st.value p.1 i}) -
            (if w ≤ vertexWeight a i then (1 : ℝ) else 0) * (γ * p_i) +
            p_i * potentialLevel T history i w +
            s_i w * (potentialLevel T history i w -
              potentialLevel T (history ++ [(a, act)]) i w) := by
      intro w hw
      have hw' : 0 < w := hw
      obtain ⟨hB_mem, _, hB_eq⟩ := hB_star w hw'
      set B := B_star w
      set q := exposure history i w
      set X := indepCoverage history i w
      set σ := relevanceBit a i w
      have hq' : exposure (history ++ [(a, act)]) i w = exposureUpdate q (act.d i) σ :=
        exposure_append_singleton history a act i w
      have hX' : indepCoverage (history ++ [(a, act)]) i w =
          indepCoverageUpdate X (act.d i) σ :=
        indepCoverage_append_singleton history a act i w
      have hpost : rivalExpectedCost T st' (exposureUpdate q (act.d i) σ) i w B =
          statePosteriorExpectedCost T st q i w act.d (act.Z i) σ B :=
        rivalExpectedCost_step_eq_posterior h_lem_4_2 T history a act i w hw' ht B
      have hnew : potentialLevel T (history ++ [(a, act)]) i w =
          statePosteriorExpectedCost T st q i w act.d (act.Z i) σ B -
            T.evalBaseline (exposureUpdate q (act.d i) σ) *
              indepCoverageUpdate X (act.d i) σ := by
        rw [hB_eq, hrun, hq', hX', hpost]
      have hgain_w : σ * stateExpectedGain st i w (act.Z i) =
          st'.μ.real {p : st'.Ω | w ≤ st'.value p i} -
            st'.μ.real {p : st'.Ω | w ≤ st.value p.1 i} :=
        level_gain_eq h_lem_4_2 history a act i w hw' ht
      have htest : 0 ≤ σ * (stateExpectedGain st i w (act.Z i) - γ * p_i) +
          (p_i + s_i w) * potentialLevel T history i w -
          s_i w * (statePosteriorExpectedCost T st q i w act.d (act.Z i) σ B -
            T.evalBaseline (exposureUpdate q (act.d i) σ) *
              indepCoverageUpdate X (act.d i) σ) :=
        htests w hw' B hB_mem
      have hσ_eq : σ = if w ≤ vertexWeight a i then 1 else 0 := relevanceBit_eq a i w
      rw [← hnew, mul_sub, hgain_w, hσ_eq] at htest
      have hring : (p_i + s_i w) * potentialLevel T history i w -
          s_i w * potentialLevel T (history ++ [(a, act)]) i w =
          p_i * potentialLevel T history i w +
            s_i w * (potentialLevel T history i w -
              potentialLevel T (history ++ [(a, act)]) i w) := by ring
      linarith
    have h_int_R' : IntegrableOn (fun w : ℝ => st'.μ.real {p : st'.Ω | w ≤ st'.value p i})
        (Set.Ioi 0) volume := integrableOn_meas_le_of_integrable hR'_int hR'_nn
    have h_int_R : IntegrableOn (fun w : ℝ => st'.μ.real {p : st'.Ω | w ≤ st.value p.1 i})
        (Set.Ioi 0) volume := integrableOn_meas_le_of_integrable hR_int hR_nn
    have hrel := integral_relevance_const (vertexWeight_nonneg a i) (c := γ * p_i)
    have h_int_phi : IntegrableOn (fun w => p_i * potentialLevel T history i w)
        (Set.Ioi 0) volume := hc_int.const_mul p_i
    have h12 : IntegrableOn
        (fun w : ℝ => st'.μ.real {p : st'.Ω | w ≤ st'.value p i} -
          st'.μ.real {p : st'.Ω | w ≤ st.value p.1 i}) (Set.Ioi 0) volume :=
      h_int_R'.sub h_int_R
    have h123 : IntegrableOn
        (fun w : ℝ => (st'.μ.real {p : st'.Ω | w ≤ st'.value p i} -
            st'.μ.real {p : st'.Ω | w ≤ st.value p.1 i}) -
          (if w ≤ vertexWeight a i then (1 : ℝ) else 0) * (γ * p_i))
        (Set.Ioi 0) volume :=
      h12.sub hrel.1
    have h1234 : IntegrableOn
        (fun w : ℝ => (st'.μ.real {p : st'.Ω | w ≤ st'.value p i} -
            st'.μ.real {p : st'.Ω | w ≤ st.value p.1 i}) -
          (if w ≤ vertexWeight a i then (1 : ℝ) else 0) * (γ * p_i) +
          p_i * potentialLevel T history i w)
        (Set.Ioi 0) volume :=
      h123.add h_int_phi
    have hall : 0 ≤ ∫ w in Set.Ioi (0 : ℝ),
        ((st'.μ.real {p : st'.Ω | w ≤ st'.value p i} -
            st'.μ.real {p : st'.Ω | w ≤ st.value p.1 i}) -
          (if w ≤ vertexWeight a i then (1 : ℝ) else 0) * (γ * p_i) +
          p_i * potentialLevel T history i w +
          s_i w * (potentialLevel T history i w -
            potentialLevel T (history ++ [(a, act)]) i w)) :=
      setIntegral_nonneg measurableSet_Ioi hpt
    rw [integral_add h1234 hs_int, integral_add h123 h_int_phi, integral_sub h12 hrel.1,
      integral_sub h_int_R' h_int_R, integral_const_mul, hrel.2,
      ← hR'_int.integral_eq_integral_meas_le hR'_nn,
      ← hR_int.integral_eq_integral_meas_le hR_nn,
      ← integral_sub hR'_int hR_int] at hall
    change 0 ≤ (∫ p : st'.Ω, (st'.value p i - st.value p.1 i) ∂st'.μ) -
      γ * p_i * vertexWeight a i +
      p_i * potential T history i +
      ∫ w in Set.Ioi (0 : ℝ), s_i w * (potentialLevel T history i w -
            potentialLevel T (history ++ [(a, act)]) i w) at hall
    linarith
  · -- Case 2: act.d i = 0 and p_i = 0
    have hval_eq : ∀ p : st'.Ω, st'.value p i = st.value p.1 i := by
      intro p
      have hχ : alg1EntryBit st act p.1 p.2.1 p.2.2 i = false := by
        simp [alg1EntryBit, ht0]
      have hJ : alg1Winner st act p.1 p.2.1 p.2.2 ≠ some i :=
        foldl_winner_ne_some _ i hχ _ none (by simp)
      change (if alg1Winner st act p.1 p.2.1 p.2.2 = some i then
          max (st.value p.1 i) (vertexWeight a i)
        else st.value p.1 i) = st.value p.1 i
      rw [if_neg hJ]
    have hgain0 : ∫ p : st'.Ω, (st'.value p i - st.value p.1 i) ∂st'.μ = 0 := by
      simp [hval_eq]
    have hlevel_eq : ∀ w ∈ Set.Ioi (0 : ℝ),
        potentialLevel T (history ++ [(a, act)]) i w = potentialLevel T history i w := by
      intro w hw
      have hw' : 0 < w := hw
      have hq' : exposure (history ++ [(a, act)]) i w = exposure history i w := by
        rw [exposure_append_singleton, ht0]
        simp [exposureUpdate, exposure, exposureOfProbs]
      have hX' : indepCoverage (history ++ [(a, act)]) i w = indepCoverage history i w := by
        rw [indepCoverage_append_singleton, ht0]
        simp [indepCoverageUpdate]
      unfold potentialLevel stateLevelPotential
      rw [hrun, hq', hX']
      congr 1
      refine Finset.sup'_congr _ rfl fun B _ => ?_
      set q := exposure history i w
      have hae := ((h_lem_4_2 n history a act).2 i w hw').2 ht0
      unfold rivalExpectedCost
      dsimp only [SelectionState.withPhantomMeasure]
      rw [integral_prod_symm _ (integrable_costIntegrand T hinv' q i w B),
        integral_prod_symm _ (integrable_costIntegrand T hinv q i w B)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ_ph => ?_)
      let μC : Measure ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) :=
        (keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n)))
      let f0 : st.Ω → ℝ := fun ω =>
        T.eval ((st.order ω).keyClass i) (st.rivalIndicator i B (ω, θ_ph)) q
          (st.condCoverage i w ω)
      change ∫ p : st'.Ω,
          T.eval ((st'.order p).keyClass i) (st'.rivalIndicator i B (p, θ_ph)) q
            (st'.condCoverage i w p) ∂st'.μ = ∫ ω : st.Ω, f0 ω ∂st.μ
      rw [← integral_fst_eq st.μ μC f0]
      refine integral_congr_ae ?_
      filter_upwards [hae] with p hp
      have hri : st'.rivalIndicator i B (p, θ_ph) = st.rivalIndicator i B (p.1, θ_ph) := rfl
      change T.eval ((st.order p.1).keyClass i) (st'.rivalIndicator i B (p, θ_ph)) q
          (st'.condCoverage i w p) =
        T.eval ((st.order p.1).keyClass i) (st.rivalIndicator i B (p.1, θ_ph)) q
          (st.condCoverage i w p.1)
      rw [hri, hp]
    have hs0 : ∫ w in Set.Ioi (0 : ℝ), s_i w * (potentialLevel T history i w -
        potentialLevel T (history ++ [(a, act)]) i w) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ)) fun w hw => by
        simp only [hlevel_eq w hw, sub_self, mul_zero]]
      simp
    rw [hgain0, hp0, hs0]
    simp

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_lem_5_6 (h_lem_4_2 : S_lem_4_2) (h_clm_5_3_potential : S_clm_5_3_potential) : S_lem_5_6 := by
  refine ⟨?_, lem_5_6_levelwise h_lem_4_2 h_clm_5_3_potential⟩
  intro T hT n history a act i p_i s_i hcoeffs hcases
  have hlw := lem_5_6_levelwise h_lem_4_2 h_clm_5_3_potential T hT targetGamma n history a act i
    p_i (fun _ => s_i) aestronglyMeasurable_const (fun _ _ => hcoeffs) hcases
  dsimp only at hlw ⊢
  have hc_int := integrableOn_potentialLevel h_clm_5_3_potential hT history i
  have hc'_int := integrableOn_potentialLevel h_clm_5_3_potential hT (history ++ [(a, act)]) i
  rw [integral_const_mul, integral_sub hc_int hc'_int] at hlw
  exact hlw

end UL
