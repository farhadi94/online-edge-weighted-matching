import UL.Stmt.lem_5_1

set_option autoImplicit false

namespace UL.Proof_lem_5_1

open MeasureTheory ProbabilityTheory

scoped instance (priority := low) instMeasurableSpaceOption {α : Type*} :
    MeasurableSpace (Option α) := ⊤

scoped instance (priority := low) instDiscreteMeasurableSpaceOption {α : Type*} :
    DiscreteMeasurableSpace (Option α) := ⟨fun _ => trivial⟩

scoped instance (n : ℕ) : Countable (StepRecord n) :=
  (StepRecord.equivProd n).injective.countable

scoped instance (n : ℕ) : Countable (VertexRecord n) :=
  (VertexRecord.equivProd n).injective.countable

/-- `uniformUnitMeasure` is a probability measure. -/
lemma isProbabilityMeasure_uniformUnitMeasure : IsProbabilityMeasure uniformUnitMeasure := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_ <;> simp [Real.volume_Icc]

/-- `keyMeasure V` is a probability measure for any finite type `V`. -/
lemma isProbabilityMeasure_keyMeasure (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasure V) := by
  haveI := isProbabilityMeasure_uniformUnitMeasure
  dsimp [keyMeasure]
  infer_instance

/-- `uniformUnitMeasure` equals `volume` restricted to `Set.Ioc 0 1`. -/
lemma uniformUnitMeasure_eq_restrict_Ioc :
    uniformUnitMeasure = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  rw [uniformUnitMeasure, ProbabilityTheory.cond]
  have hvol : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  rw [hvol, inv_one, one_smul]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

/-- Finite set of possible values taken by `st.value · i` after running `entries`. -/
noncomputable def valueSupport {n : ℕ} (entries : List (Arrival n × SelectionAction n))
    (i : Option (Fin n)) : Finset ℝ :=
  insert 0 (entries.map (fun e => vertexWeight e.1 i)).toFinset

/-- Structural, finite-range, and measurability invariants for `alg1Run`. -/
structure RunInv (n : ℕ) (entries : List (Arrival n × SelectionAction n))
    (st : SelectionState n) : Prop where
  order_eq : ∀ (p : st.Ω) (i : Option (Fin n)), (st.record p i).order = st.order p
  steps_len : ∀ (p : st.Ω) (i : Option (Fin n)), (st.record p i).steps.length = entries.length
  val_mem : ∀ (p : st.Ω) (i : Option (Fin n)), st.value p i ∈ valueSupport entries i
  meas_order : @Measurable st.Ω (PermanentOrder (Option (Fin n))) st.instMeasurableSpace _ st.order
  meas_record : ∀ i : Option (Fin n),
    @Measurable st.Ω (VertexRecord n) st.instMeasurableSpace _ (fun p => st.record p i)
  meas_value : ∀ i : Option (Fin n),
    @Measurable st.Ω ℝ st.instMeasurableSpace _ (fun p => st.value p i)

/-- Any map into a countable discrete measurable space (`⊤`) is measurable iff singleton fibers are
measurable. -/
lemma measurable_of_discrete_countable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace β] [Countable β] {f : α → β}
    (hf : ∀ b : β, MeasurableSet {a | f a = b}) : Measurable f := by
  intro s _
  have hs : f ⁻¹' s = ⋃ b : {b : β // b ∈ s}, {a | f a = b.1} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq, Subtype.exists]
    exact ⟨fun ha => ⟨f a, ha, rfl⟩, fun ⟨b, hb, hfa⟩ => hfa ▸ hb⟩
  rw [hs]
  exact MeasurableSet.iUnion (fun b => hf b.1)

/-- Measurability of `permanentOrderOfKeys` on `V → ℝ`. -/
lemma measurable_permanentOrderOfKeys (V : Type*) [Fintype V] :
    Measurable (permanentOrderOfKeys : (V → ℝ) → PermanentOrder V) := by
  classical
  refine measurable_of_discrete_countable fun π => ?_
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hchar : ∀ θ : V → ℝ, permanentOrderOfKeys θ = π ↔
      (∀ u v : V, (θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)) ↔ π.rank u < π.rank v) ∧
      (∀ v : V, keyClassOfKey (θ v) = π.keyClass v) := by
    intro θ
    constructor
    · intro h
      subst h
      refine ⟨fun u v => ?_, fun _ => rfl⟩
      dsimp only [permanentOrderOfKeys]
      set f : V → Lex (ℝ × Fin (Fintype.card V)) := fun v => toLex (θ v, e₀ v)
      have h_inj : Function.Injective f := fun a b hab =>
        e₀.injective (Prod.ext_iff.mp (ofLex.injective hab)).2
      letI : LinearOrder V := LinearOrder.lift' f h_inj
      set iso : Fin (Fintype.card V) ≃o V := monoEquivOfFin V rfl
      have hiff : iso.toEquiv.symm u < iso.toEquiv.symm v ↔ f u < f v :=
        iso.symm.lt_iff_lt
      rw [hiff, Prod.Lex.lt_iff]
      rfl
    · rintro ⟨hlt, hcls⟩
      apply (PermanentOrder.equivSubtype V).injective
      apply Subtype.ext
      apply Prod.ext
      · dsimp only [PermanentOrder.equivSubtype, Equiv.coe_fn_mk, permanentOrderOfKeys]
        set f : V → Lex (ℝ × Fin (Fintype.card V)) := fun v => toLex (θ v, e₀ v)
        have h_inj : Function.Injective f := fun a b hab =>
          e₀.injective (Prod.ext_iff.mp (ofLex.injective hab)).2
        letI : LinearOrder V := LinearOrder.lift' f h_inj
        set iso : Fin (Fintype.card V) ≃o V := monoEquivOfFin V rfl
        have hord : ∀ u v : V, iso.toEquiv.symm u < iso.toEquiv.symm v ↔ π.rank u < π.rank v := by
          intro u v
          have h1 : iso.toEquiv.symm u < iso.toEquiv.symm v ↔ f u < f v :=
            iso.symm.lt_iff_lt
          rw [h1, Prod.Lex.lt_iff]
          exact hlt u v
        ext u
        have h_filter_Iio : ∀ (rk : V ≃ Fin (Fintype.card V)) (x : V),
            (rk x).val = (Finset.univ.filter (fun v : V => rk v < rk x)).card := by
          intro rk x
          have hbij : (Finset.Iio (rk x)).card = (rk x).val := Fin.card_Iio (rk x)
          rw [← hbij]
          refine (Finset.card_bij (fun v _ => rk v) ?_ ?_ ?_).symm
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            exact Finset.mem_Iio.mpr hv
          · intro v₁ _ v₂ _ heq
            exact rk.injective heq
          · intro k hk
            exact ⟨rk.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simpa using Finset.mem_Iio.mp hk⟩, by simp⟩
        rw [h_filter_Iio iso.toEquiv.symm u, h_filter_Iio π.rank u]
        have hfin_eq : Finset.univ.filter (fun v : V => iso.toEquiv.symm v < iso.toEquiv.symm u) =
            Finset.univ.filter (fun v : V => π.rank v < π.rank u) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hord v u
        rw [hfin_eq]
      · funext v
        exact hcls v
  have hset : {θ : V → ℝ | permanentOrderOfKeys θ = π} =
      (⋂ u : V, ⋂ v : V, {θ : V → ℝ |
        (θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)) ↔ π.rank u < π.rank v}) ∩
      (⋂ v : V, {θ : V → ℝ | keyClassOfKey (θ v) = π.keyClass v}) := by
    ext θ
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact hchar θ
  rw [hset]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_
    have hm_lt : MeasurableSet {θ : V → ℝ | θ u < θ v} :=
      measurableSet_lt (measurable_pi_apply u) (measurable_pi_apply v)
    have hm_eq : MeasurableSet {θ : V → ℝ | θ u = θ v} :=
      measurableSet_eq_fun (measurable_pi_apply u) (measurable_pi_apply v)
    have hm_cond : MeasurableSet {θ : V → ℝ | θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)} := by
      by_cases he : e₀ u < e₀ v
      · have heq : {θ : V → ℝ | θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)} =
            {θ : V → ℝ | θ u < θ v} ∪ {θ : V → ℝ | θ u = θ v} := by
          ext θ; simp [he]
        rw [heq]; exact hm_lt.union hm_eq
      · have heq : {θ : V → ℝ | θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)} =
            {θ : V → ℝ | θ u < θ v} := by
          ext θ; simp [he]
        rw [heq]; exact hm_lt
    by_cases hp : π.rank u < π.rank v
    · have heq : {θ : V → ℝ | (θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)) ↔ π.rank u < π.rank v} =
          {θ : V → ℝ | θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)} := by
        ext θ; simp [hp]
      rw [heq]; exact hm_cond
    · have heq : {θ : V → ℝ | (θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)) ↔ π.rank u < π.rank v} =
          {θ : V → ℝ | θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)}ᶜ := by
        ext θ; simp [hp]
      rw [heq]; exact hm_cond.compl
  · refine MeasurableSet.iInter fun v => ?_
    have hk : Measurable (fun x : ℝ => keyClassOfKey x) :=
      Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
          (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
            measurable_const))
    exact (hk.comp (measurable_pi_apply v)) (MeasurableSet.singleton (π.keyClass v))

/-- Measurability of `condQuantile`, `alg1EntryBit`, and `alg1Winner` given `RunInv`. -/
lemma alg1Step_meas {n : ℕ} {entries : List (Arrival n × SelectionAction n)}
    {st : SelectionState n} (hinv : RunInv n entries st)
    (act : SelectionAction n) :
    let st' := alg1Step st (⟨fun _ => 0, fun _ => le_rfl⟩ : Arrival n) act
    letI := st'.instMeasurableSpace
    (∀ i, Measurable (fun p : st'.Ω => st.condQuantile i p.1 (p.2.1 i))) ∧
    (∀ i, Measurable (fun p : st'.Ω => alg1EntryBit st act p.1 p.2.1 p.2.2 i)) ∧
    Measurable (fun p : st'.Ω => alg1Winner st act p.1 p.2.1 p.2.2) := by
  classical
  letI := st.instMeasurableSpace
  have hQ : ∀ i : Option (Fin n),
      Measurable (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
        st.condQuantile i p.1 (p.2.1 i)) := by
    intro i
    let S := valueSupport entries i
    have hlt_eq : (fun ω : st.Ω =>
        condProb st.μ (fun ω' => st.record ω' i) (st.record ω i)
          {ω' | st.value ω' i < st.value ω i}) =
        (fun ω : st.Ω => ∑ x ∈ S, if st.value ω i = x then
          condProb st.μ (fun ω' => st.record ω' i) (st.record ω i) {ω' | st.value ω' i < x}
        else 0) := by
      funext ω
      rw [Finset.sum_eq_single (st.value ω i)]
      · simp
      · intro x _ hx; simp [hx.symm]
      · intro hnot; exact absurd (hinv.val_mem ω i) hnot
    have heq_eq : (fun ω : st.Ω =>
        condProb st.μ (fun ω' => st.record ω' i) (st.record ω i)
          {ω' | st.value ω' i = st.value ω i}) =
        (fun ω : st.Ω => ∑ x ∈ S, if st.value ω i = x then
          condProb st.μ (fun ω' => st.record ω' i) (st.record ω i) {ω' | st.value ω' i = x}
        else 0) := by
      funext ω
      rw [Finset.sum_eq_single (st.value ω i)]
      · simp
      · intro x _ hx; simp [hx.symm]
      · intro hnot; exact absurd (hinv.val_mem ω i) hnot
    have h_m1 : Measurable (fun ω : st.Ω =>
        condProb st.μ (fun ω' => st.record ω' i) (st.record ω i)
          {ω' | st.value ω' i < st.value ω i}) := by
      rw [hlt_eq]
      refine Finset.measurable_sum S fun x _ => ?_
      have hc : Measurable (fun ω : st.Ω =>
          condProb st.μ (fun ω' => st.record ω' i) (st.record ω i) {ω' | st.value ω' i < x}) :=
        (measurable_from_top (f := fun h : VertexRecord n =>
          condProb st.μ (fun ω' => st.record ω' i) h {ω' | st.value ω' i < x})).comp
          (hinv.meas_record i)
      exact Measurable.ite (measurableSet_eq_fun (hinv.meas_value i) measurable_const) hc
        measurable_const
    have h_m2 : Measurable (fun ω : st.Ω =>
        condProb st.μ (fun ω' => st.record ω' i) (st.record ω i)
          {ω' | st.value ω' i = st.value ω i}) := by
      rw [heq_eq]
      refine Finset.measurable_sum S fun x _ => ?_
      have hc : Measurable (fun ω : st.Ω =>
          condProb st.μ (fun ω' => st.record ω' i) (st.record ω i) {ω' | st.value ω' i = x}) :=
        (measurable_from_top (f := fun h : VertexRecord n =>
          condProb st.μ (fun ω' => st.record ω' i) h {ω' | st.value ω' i = x})).comp
          (hinv.meas_record i)
      exact Measurable.ite (measurableSet_eq_fun (hinv.meas_value i) measurable_const) hc
        measurable_const
    have hξ : Measurable (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
        p.2.1 i) :=
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
    unfold SelectionState.condQuantile UL.condQuantile
    exact (h_m1.comp measurable_fst).add (hξ.mul (h_m2.comp measurable_fst))
  have hχ : ∀ i : Option (Fin n),
      Measurable (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
        alg1EntryBit st act p.1 p.2.1 p.2.2 i) := by
    intro i
    by_cases hdi : 0 < act.d i
    · have hU : Measurable (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
          st.condQuantile i p.1 (p.2.1 i)) := hQ i
      have hderiv_eq : (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
          deriv (act.Z i (st.order p.1)) (st.condQuantile i p.1 (p.2.1 i))) =
          fun p => ∑ π : PermanentOrder (Option (Fin n)),
            if st.order p.1 = π then
              deriv (act.Z i π) (st.condQuantile i p.1 (p.2.1 i))
            else 0 := by
        funext p
        rw [Finset.sum_eq_single (st.order p.1)]
        · simp
        · intro π _ hne; simp [hne.symm]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hderiv_meas : Measurable
          (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
            deriv (act.Z i (st.order p.1)) (st.condQuantile i p.1 (p.2.1 i))) := by
        rw [hderiv_eq]
        refine Finset.measurable_sum Finset.univ fun π _ => ?_
        have hm_eq : MeasurableSet
            {p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) | st.order p.1 = π} :=
          (hinv.meas_order.comp measurable_fst) (MeasurableSet.singleton π)
        exact Measurable.ite hm_eq ((measurable_deriv (act.Z i π)).comp hU) measurable_const
      have hy_meas : Measurable
          (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
            alg1PredMass act.d (st.order p.1) i + act.d i) :=
        (measurable_from_top (f := fun π : PermanentOrder (Option (Fin n)) =>
          alg1PredMass act.d π i + act.d i)).comp (hinv.meas_order.comp measurable_fst)
      have hrhs_meas : Measurable
          (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
            deriv (act.Z i (st.order p.1)) (st.condQuantile i p.1 (p.2.1 i)) /
              (alg1PredMass act.d (st.order p.1) i + act.d i)) :=
        hderiv_meas.div hy_meas
      have hζ_meas : Measurable
          (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) => p.2.2 i) :=
        (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
      refine measurable_of_discrete_countable fun b => ?_
      have hlt_set : MeasurableSet
          {p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) |
            p.2.2 i < deriv (act.Z i (st.order p.1)) (st.condQuantile i p.1 (p.2.1 i)) /
              (alg1PredMass act.d (st.order p.1) i + act.d i)} :=
        measurableSet_lt hζ_meas hrhs_meas
      cases b
      · have hset : {p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) |
            alg1EntryBit st act p.1 p.2.1 p.2.2 i = false} =
            {p | p.2.2 i < deriv (act.Z i (st.order p.1)) (st.condQuantile i p.1 (p.2.1 i)) /
              (alg1PredMass act.d (st.order p.1) i + act.d i)}ᶜ := by
          ext p; simp [alg1EntryBit, hdi]
        rw [hset]; exact hlt_set.compl
      · have hset : {p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) |
            alg1EntryBit st act p.1 p.2.1 p.2.2 i = true} =
            {p | p.2.2 i < deriv (act.Z i (st.order p.1)) (st.condQuantile i p.1 (p.2.1 i)) /
              (alg1PredMass act.d (st.order p.1) i + act.d i)} := by
          ext p; simp [alg1EntryBit, hdi]
        rw [hset]; exact hlt_set
    · have hconst : (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
          alg1EntryBit st act p.1 p.2.1 p.2.2 i) = fun _ => false := by
        funext p; simp [alg1EntryBit, hdi]
      rw [hconst]; exact measurable_const
  have hJ : Measurable (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
      alg1Winner st act p.1 p.2.1 p.2.2) := by
    refine measurable_of_discrete_countable fun w => ?_
    have hfold : ∀ (l : List (Option (Fin n))) (init : Option (Option (Fin n))),
        Measurable (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
          l.foldl (fun cur i => if alg1EntryBit st act p.1 p.2.1 p.2.2 i then some i else cur) init) := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons hd tl ih =>
        intro init
        simp only [List.foldl_cons]
        have h1 : Measurable (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
            tl.foldl (fun cur i => if alg1EntryBit st act p.1 p.2.1 p.2.2 i then some i else cur)
              (some hd)) := ih (some hd)
        have h0 : Measurable (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
            tl.foldl (fun cur i => if alg1EntryBit st act p.1 p.2.1 p.2.2 i then some i else cur)
              init) := ih init
        have hcond : MeasurableSet
            {p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) |
              alg1EntryBit st act p.1 p.2.1 p.2.2 hd = true} :=
          (hχ hd) (MeasurableSet.singleton true)
        have heq : (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
            tl.foldl (fun cur i => if alg1EntryBit st act p.1 p.2.1 p.2.2 i then some i else cur)
              (if alg1EntryBit st act p.1 p.2.1 p.2.2 hd then some hd else init)) =
            fun p => if alg1EntryBit st act p.1 p.2.1 p.2.2 hd = true then
              tl.foldl (fun cur i => if alg1EntryBit st act p.1 p.2.1 p.2.2 i then some i else cur)
                (some hd)
            else
              tl.foldl (fun cur i => if alg1EntryBit st act p.1 p.2.1 p.2.2 i then some i else cur)
                init := by
          funext p; split_ifs <;> rfl
        rw [heq]
        exact Measurable.ite hcond h1 h0
    have hset : {p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) |
        alg1Winner st act p.1 p.2.1 p.2.2 = w} =
        ⋃ π : PermanentOrder (Option (Fin n)),
          {p | st.order p.1 = π} ∩
          {p | π.scanOrder.foldl
            (fun cur i => if alg1EntryBit st act p.1 p.2.1 p.2.2 i then some i else cur) none = w} := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, alg1Winner]
      constructor
      · intro hp; exact ⟨st.order p.1, rfl, hp⟩
      · rintro ⟨π, hπ, hp⟩; rw [hπ]; exact hp
    rw [hset]
    refine MeasurableSet.iUnion fun π => MeasurableSet.inter ?_ ?_
    · exact (hinv.meas_order.comp measurable_fst) (MeasurableSet.singleton π)
    · exact (hfold π.scanOrder none) (MeasurableSet.singleton w)
  exact ⟨hQ, hχ, hJ⟩

/-- Full invariants proved by induction on `entries`. -/
lemma alg1Run_invariants (n : ℕ) (entries : List (Arrival n × SelectionAction n)) :
    RunInv n entries (alg1Run n entries) := by
  classical
  induction entries using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro p i; simp [alg1Run, alg1Init, valueSupport]
    · exact measurable_permanentOrderOfKeys (Option (Fin n))
    · intro i
      change Measurable (fun θ : Option (Fin n) → ℝ => initRecord (permanentOrderOfKeys θ))
      exact (measurable_from_top (f := initRecord)).comp
        (measurable_permanentOrderOfKeys (Option (Fin n)))
    · intro i
      exact measurable_const
  | append_singleton es e ih =>
    rcases e with ⟨a, act⟩
    have hrun : alg1Run n (es ++ [(a, act)]) = alg1Step (alg1Run n es) a act := by
      simp [alg1Run, List.foldl_append]
    rw [hrun]
    have hstep_meas := alg1Step_meas ih act
    obtain ⟨hord, hlen, hmem, hm_ord, hm_rec, hm_val⟩ := ih
    let st := alg1Run n es
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p i; exact hord p.1 i
    · intro p i; simp [alg1Step, hlen p.1 i]
    · intro p i
      have hsub : valueSupport es i ⊆ valueSupport (es ++ [(a, act)]) i := by
        intro x hx
        simp only [valueSupport, Finset.mem_insert, List.mem_toFinset, List.mem_map,
          List.mem_append, List.mem_singleton] at hx ⊢
        rcases hx with rfl | ⟨e, he, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨e, Or.inl he, rfl⟩
      have hnew : vertexWeight a i ∈ valueSupport (es ++ [(a, act)]) i := by
        simp only [valueSupport, Finset.mem_insert, List.mem_toFinset, List.mem_map,
          List.mem_append, List.mem_singleton]
        exact Or.inr ⟨(a, act), Or.inr rfl, rfl⟩
      dsimp only [alg1Step]
      split_ifs
      · rcases le_total (st.value p.1 i) (vertexWeight a i) with hle | hle
        · rw [max_eq_right hle]; exact hnew
        · rw [max_eq_left hle]; exact hsub (hmem p.1 i)
      · exact hsub (hmem p.1 i)
    · exact hm_ord.comp measurable_fst
    · intro i
      letI := (alg1Step st a act).instMeasurableSpace
      refine measurable_of_discrete_countable fun r => ?_
      change MeasurableSet {p : (alg1Step st a act).Ω |
        (⟨(st.record p.1 i).order, (st.record p.1 i).steps ++
          [⟨alg1EntryBefore (st.order p.1) (alg1EntryBit st act p.1 p.2.1 p.2.2) i,
            alg1EarlierWinner (st.order p.1) (alg1Winner st act p.1 p.2.1 p.2.2) i⟩]⟩ :
          VertexRecord n) = r}
      have hset : {p : (alg1Step st a act).Ω |
          (⟨(st.record p.1 i).order, (st.record p.1 i).steps ++
            [⟨alg1EntryBefore (st.order p.1) (alg1EntryBit st act p.1 p.2.1 p.2.2) i,
              alg1EarlierWinner (st.order p.1) (alg1Winner st act p.1 p.2.1 p.2.2) i⟩]⟩ :
            VertexRecord n) = r} =
          ⋃ π : PermanentOrder (Option (Fin n)),
          ⋃ χ : Option (Fin n) → Bool,
          ⋃ J : Option (Option (Fin n)),
            if (⟨π, (r.steps.dropLast) ++
                [⟨alg1EntryBefore π χ i, alg1EarlierWinner π J i⟩]⟩ : VertexRecord n) = r ∧
                r.steps.length = es.length + 1 then
              {p | st.order p.1 = π} ∩
              {p | st.record p.1 i = ⟨π, r.steps.dropLast⟩} ∩
              (⋂ j : Option (Fin n), {p | alg1EntryBit st act p.1 p.2.1 p.2.2 j = χ j}) ∩
              {p | alg1Winner st act p.1 p.2.1 p.2.2 = J}
            else ∅ := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_iUnion]
        constructor
        · intro hp
          refine ⟨st.order p.1, alg1EntryBit st act p.1 p.2.1 p.2.2,
            alg1Winner st act p.1 p.2.1 p.2.2, ?_⟩
          have hlen_p : (st.record p.1 i).steps.length = es.length := hlen p.1 i
          have hlen_r : r.steps.length = es.length + 1 := by
            rw [← hp]
            simp [hlen_p]
          have hdrop : ∀ (l : List (StepRecord n)) (x : StepRecord n), (l ++ [x]).dropLast = l := by
            intro l x
            induction l with
            | nil => rfl
            | cons hd tl ih =>
              simp only [List.cons_append, List.dropLast_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))]
              rw [ih]
          have hdl : r.steps.dropLast = (st.record p.1 i).steps := by
            have := congrArg VertexRecord.steps hp
            dsimp only at this
            rw [← this, hdrop]
          have hord_r : (st.record p.1 i).order = st.order p.1 := hord p.1 i
          have hrec_r : st.record p.1 i = ⟨st.order p.1, r.steps.dropLast⟩ := by
            cases hr_eq : st.record p.1 i
            simp only [hr_eq] at hord_r hdl
            rw [hord_r, hdl]
          have hfirst : (⟨st.order p.1, r.steps.dropLast ++
              [⟨alg1EntryBefore (st.order p.1) (alg1EntryBit st act p.1 p.2.1 p.2.2) i,
                alg1EarlierWinner (st.order p.1) (alg1Winner st act p.1 p.2.1 p.2.2) i⟩]⟩ :
                VertexRecord n) = r :=
            (congrArg₂ VertexRecord.mk hord_r.symm (congrArg (· ++ _) hdl)).trans hp
          rw [if_pos ⟨hfirst, hlen_r⟩]
          exact ⟨⟨⟨rfl, hrec_r⟩, Set.mem_iInter.mpr fun _ => rfl⟩, rfl⟩
        · rintro ⟨π, χ, J, hp⟩
          split_ifs at hp with hcond
          · rcases hp with ⟨⟨⟨hπ, hrec_r⟩, hχ⟩, hJ⟩
            simp only [Set.mem_iInter, Set.mem_setOf_eq] at hπ hrec_r hχ hJ
            have hχ_eq : alg1EntryBit st act p.1 p.2.1 p.2.2 = χ := funext hχ
            have hsteps_eq : (st.record p.1 i).steps = r.steps.dropLast := by
              rw [hrec_r]
            have hord_eq : (st.record p.1 i).order = π := by
              rw [hrec_r]
            rw [hord_eq, hsteps_eq, hπ, hχ_eq, hJ]
            exact hcond.1
          · exact absurd hp (Set.notMem_empty _)
      rw [hset]
      refine MeasurableSet.iUnion fun π => MeasurableSet.iUnion fun χ =>
        MeasurableSet.iUnion fun J => ?_
      split_ifs
      · refine (((((hm_ord.comp measurable_fst) (MeasurableSet.singleton π)).inter
          ((hm_rec i).comp measurable_fst (MeasurableSet.singleton _))).inter
          (MeasurableSet.iInter fun j =>
            (hstep_meas.2.1 j) (MeasurableSet.singleton (χ j)))).inter
          (hstep_meas.2.2 (MeasurableSet.singleton J)))
      · exact MeasurableSet.empty
    · intro i
      letI := (alg1Step st a act).instMeasurableSpace
      change Measurable (fun p : (alg1Step st a act).Ω =>
        if alg1Winner st act p.1 p.2.1 p.2.2 = some i
        then max (st.value p.1 i) (vertexWeight a i)
        else st.value p.1 i)
      refine Measurable.ite (hstep_meas.2.2 (MeasurableSet.singleton (some i))) ?_ ?_
      · exact (hm_val i).comp measurable_fst |>.max measurable_const
      · exact (hm_val i).comp measurable_fst

end UL.Proof_lem_5_1
