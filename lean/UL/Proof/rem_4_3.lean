import UL.Stmt.rem_4_3
import UL.Stmt.lem_4_2
set_option autoImplicit false

namespace UL

namespace Proof_rem_4_3

open MeasureTheory

private lemma isProbabilityMeasure_keyMeasure (n : ℕ) :
    IsProbabilityMeasure (keyMeasure (Option (Fin n))) := by
  haveI : IsProbabilityMeasure uniformUnitMeasure := by
    refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
    · simp [Real.volume_Icc]
    · simp [Real.volume_Icc]
  dsimp [keyMeasure]
  infer_instance

private lemma measurable_of_discrete_countable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β] [Countable β] {f : α → β}
    (hf : ∀ b : β, MeasurableSet {a | f a = b}) : Measurable f := by
  intro s _
  have hs : f ⁻¹' s = ⋃ b : {b : β // b ∈ s}, {a | f a = b.1} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq, Subtype.exists]
    exact ⟨fun ha => ⟨f a, ha, rfl⟩, fun ⟨b, hb, hfa⟩ => hfa ▸ hb⟩
  rw [hs]
  exact MeasurableSet.iUnion (fun b => hf b.1)

private lemma measurable_keyClassOfKey : Measurable keyClassOfKey := by
  refine measurable_of_discrete_countable fun c => ?_
  fin_cases c <;> dsimp
  · convert measurableSet_Iio (a := (9 / 100 : ℝ))
    ext x; dsimp [keyClassOfKey]; split_ifs with h1 h2 h3
    · simp [h1]
    · exact iff_of_false (by decide) h1
    · exact iff_of_false (by decide) h1
    · exact iff_of_false (by decide) h1
  · convert measurableSet_Ico (a := (9 / 100 : ℝ)) (b := (24 / 100 : ℝ))
    ext x; dsimp [keyClassOfKey]; split_ifs with h1 h2 h3
    · exact iff_of_false (by decide) (fun h => by linarith [h.1])
    · exact iff_of_true rfl ⟨le_of_not_gt h1, h2⟩
    · exact iff_of_false (by decide) (fun h => h2 h.2)
    · exact iff_of_false (by decide) (fun h => h2 h.2)
  · convert measurableSet_Ico (a := (24 / 100 : ℝ)) (b := (1 / 2 : ℝ))
    ext x; dsimp [keyClassOfKey]; split_ifs with h1 h2 h3
    · exact iff_of_false (by decide) (fun h => by linarith [h.1])
    · exact iff_of_false (by decide) (fun h => by linarith [h.1])
    · exact iff_of_true rfl ⟨le_of_not_gt h2, h3⟩
    · exact iff_of_false (by decide) (fun h => h3 h.2)
  · convert measurableSet_Ici (a := (1 / 2 : ℝ))
    ext x; dsimp [keyClassOfKey]; split_ifs with h1 h2 h3
    · exact iff_of_false (by decide) (fun h => by linarith [Set.mem_Ici.mp h])
    · exact iff_of_false (by decide) (fun h => by linarith [Set.mem_Ici.mp h])
    · exact iff_of_false (by decide) (fun h => by linarith [Set.mem_Ici.mp h])
    · exact iff_of_true rfl (le_of_not_gt h3)

private lemma measurable_permanentOrderOfKeys (V : Type*) [Fintype V] :
    Measurable (permanentOrderOfKeys : (V → ℝ) → PermanentOrder V) := by
  classical
  refine measurable_of_discrete_countable fun π => ?_
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have card_filter_lt_eq : ∀ (e : V ≃ Fin (Fintype.card V)) (u : V),
      (Finset.univ.filter (fun v : V => e v < e u)).card = (e u).val := by
    intro e u
    rw [← Fin.card_Iio (e u)]
    refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hv ⊢
      exact hv
    · intro v₁ _ v₂ _ heq
      exact e.injective heq
    · intro k hk
      simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨e.symm k, by simpa using hk, by simp⟩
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
        apply Equiv.ext
        intro u
        apply Fin.ext
        rw [← card_filter_lt_eq iso.toEquiv.symm u, ← card_filter_lt_eq π.rank u]
        congr 1
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hord v u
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
      · have hs : {θ : V → ℝ | θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)} =
            {θ : V → ℝ | θ u < θ v} ∪ {θ : V → ℝ | θ u = θ v} := by
          ext θ; simp [he]
        rw [hs]; exact hm_lt.union hm_eq
      · have hs : {θ : V → ℝ | θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)} =
            {θ : V → ℝ | θ u < θ v} := by
          ext θ; simp [he]
        rw [hs]; exact hm_lt
    by_cases hp : π.rank u < π.rank v
    · have hs : {θ : V → ℝ | (θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)) ↔ π.rank u < π.rank v} =
          {θ : V → ℝ | θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)} := by
        ext θ; simp [hp]
      rw [hs]; exact hm_cond
    · have hs : {θ : V → ℝ | (θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)) ↔ π.rank u < π.rank v} =
          {θ : V → ℝ | θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)}ᶜ := by
        ext θ; simp [hp]
      rw [hs]; exact hm_cond.compl
  · refine MeasurableSet.iInter fun v => ?_
    exact (measurable_keyClassOfKey.comp (measurable_pi_apply v)) (MeasurableSet.singleton (π.keyClass v))

private noncomputable def valueSupport {n : ℕ} (entries : List (Arrival n × SelectionAction n))
    (i : Option (Fin n)) : Finset ℝ :=
  by
    classical
    exact insert 0 (entries.map (fun e => vertexWeight e.1 i)).toFinset

private structure RunInv (n : ℕ) (entries : List (Arrival n × SelectionAction n))
    (st : SelectionState n) : Prop where
  order_eq : ∀ (p : st.Ω) (i : Option (Fin n)), (st.record p i).order = st.order p
  val_mem : ∀ (p : st.Ω) (i : Option (Fin n)), st.value p i ∈ valueSupport entries i
  meas_order : @Measurable st.Ω (PermanentOrder (Option (Fin n))) st.instMeasurableSpace _ st.order
  meas_record : ∀ i : Option (Fin n),
    @Measurable st.Ω (VertexRecord n) st.instMeasurableSpace _ (fun p => st.record p i)
  meas_value : ∀ i : Option (Fin n),
    @Measurable st.Ω ℝ st.instMeasurableSpace _ (fun p => st.value p i)

private lemma alg1Step_meas {n : ℕ} {entries : List (Arrival n × SelectionAction n)}
    {st : SelectionState n} (hinv : RunInv n entries st)
    (a : Arrival n) (act : SelectionAction n) :
    let st' := alg1Step st a act
    letI := st'.instMeasurableSpace
    letI : MeasurableSpace (Option (Option (Fin n))) := ⊤
    (∀ i, Measurable (fun p : st'.Ω => st.condQuantile i p.1 (p.2.1 i))) ∧
    (∀ i, Measurable (fun p : st'.Ω => alg1EntryBit st act p.1 p.2.1 p.2.2 i)) ∧
    Measurable (fun p : st'.Ω => alg1Winner st act p.1 p.2.1 p.2.2) := by
  classical
  letI := st.instMeasurableSpace
  letI : MeasurableSpace (Option (Option (Fin n))) := ⊤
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
        (Measurable.of_discrete (f := fun r : VertexRecord n =>
          condProb st.μ (fun ω' => st.record ω' i) r {ω' | st.value ω' i < x})).comp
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
        (Measurable.of_discrete (f := fun r : VertexRecord n =>
          condProb st.μ (fun ω' => st.record ω' i) r {ω' | st.value ω' i = x})).comp
          (hinv.meas_record i)
      exact Measurable.ite (measurableSet_eq_fun (hinv.meas_value i) measurable_const) hc
        measurable_const
    have hξ : Measurable (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
        p.2.1 i) :=
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
    dsimp only [SelectionState.condQuantile, UL.condQuantile]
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
        (Measurable.of_discrete (f := fun π : PermanentOrder (Option (Fin n)) =>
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
        have h1 := ih (some hd)
        have h0 := ih init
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
          funext p
          cases alg1EntryBit st act p.1 p.2.1 p.2.2 hd <;> simp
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

private instance instCountableStepRecord (n : ℕ) : Countable (StepRecord n) :=
  Countable.of_equiv _ (StepRecord.equivProd n).symm

private instance instCountableVertexRecord (n : ℕ) : Countable (VertexRecord n) :=
  Countable.of_equiv _ (VertexRecord.equivProd n).symm

private lemma alg1Run_invariants (n : ℕ) (entries : List (Arrival n × SelectionAction n)) :
    RunInv n entries (alg1Run n entries) := by
  classical
  induction entries using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro p i; simp [alg1Run, alg1Init, valueSupport]
    · exact measurable_permanentOrderOfKeys (Option (Fin n))
    · intro i
      dsimp only [alg1Run, List.foldl_nil, alg1Init]
      exact (Measurable.of_discrete (f := fun π => initRecord π)).comp
        (measurable_permanentOrderOfKeys (Option (Fin n)))
    · intro i
      exact measurable_const
  | append_singleton es e ih =>
    rcases e with ⟨a, act⟩
    have hrun : alg1Run n (es ++ [(a, act)]) = alg1Step (alg1Run n es) a act := by
      simp [alg1Run, List.foldl_append]
    rw [hrun]
    have hstep_meas := alg1Step_meas ih a act
    obtain ⟨hord, hmem, hm_ord, hm_rec, hm_val⟩ := ih
    let st := alg1Run n es
    letI : MeasurableSpace (Option (Option (Fin n))) := ⊤
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p i; exact hord p.1 i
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
      have hset : {p : (alg1Step st a act).Ω | (alg1Step st a act).record p i = r} =
          ⋃ π : PermanentOrder (Option (Fin n)),
          ⋃ χ : Option (Fin n) → Bool,
          ⋃ J : Option (Option (Fin n)),
            if (⟨π, r.steps.dropLast ++
                [⟨alg1EntryBefore π χ i, alg1EarlierWinner π J i⟩]⟩ : VertexRecord n) = r then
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
          have hdl : r.steps.dropLast = (st.record p.1 i).steps := by
            have := congrArg VertexRecord.steps hp
            dsimp only [alg1Step] at this
            rw [← this]
            induction (st.record p.1 i).steps with
            | nil => rfl
            | cons hd tl ih =>
              cases tl with
              | nil => rfl
              | cons b u => exact congrArg (hd :: ·) ih
          have hord_r : (st.record p.1 i).order = st.order p.1 := hord p.1 i
          have hrec_r : st.record p.1 i = ⟨st.order p.1, r.steps.dropLast⟩ := by
            have hord_r' := hord_r
            have hdl' := hdl
            cases hr_eq : st.record p.1 i
            simp only [hr_eq] at hord_r' hdl'
            rw [hord_r', hdl']
          have hcond : (⟨st.order p.1, r.steps.dropLast ++
              [⟨alg1EntryBefore (st.order p.1) (alg1EntryBit st act p.1 p.2.1 p.2.2) i,
                alg1EarlierWinner (st.order p.1) (alg1Winner st act p.1 p.2.1 p.2.2) i⟩]⟩ :
              VertexRecord n) = r := by
            dsimp only [alg1Step] at hp
            rw [hord_r, ← hdl] at hp
            exact hp
          rw [if_pos hcond]
          exact ⟨⟨⟨rfl, hrec_r⟩, Set.mem_iInter.mpr fun _ => rfl⟩, rfl⟩
        · rintro ⟨π, χ, J, hp⟩
          split_ifs at hp with hcond
          · rcases hp with ⟨⟨⟨hπ, hrec_r⟩, hχ⟩, hJ⟩
            simp only [Set.mem_iInter, Set.mem_setOf_eq] at hπ hrec_r hχ hJ
            have hχ_eq : alg1EntryBit st act p.1 p.2.1 p.2.2 = χ := funext hχ
            dsimp only [alg1Step]
            rw [hrec_r, hπ, hχ_eq, hJ]
            exact hcond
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

private lemma single_action_branch
    (h_lem_4_2 : S_lem_4_2)
    (n : ℕ) (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (i : Option (Fin n)) (w : ℝ) (hw : 0 < w)
    (h : VertexRecord n)
    (hpos : 0 < (alg1Run n history).μ {ω | (alg1Run n history).record ω i = h})
    (act : SelectionAction n) (ht : 0 < act.d i) :
    let st := alg1Run n history
    let π := h.order
    let v := condProb st.μ (fun ω => st.record ω i) h {ω | w ≤ st.value ω i}
    let r := 1 - v
    let σ : ℝ := if w ≤ vertexWeight a i then 1 else 0
    let t := act.d i
    let x := alg1PredMass act.d π i
    let y := x + t
    let Z := act.Z i π
    let v₁ := 1 - (y * r - Z r) / x
    let v₀ := 1 - ((1 - y) * r + (1 - σ) * Z r) / (1 - x)
    let st' := alg1Step st a act
    letI := st'.instMeasurableSpace
    let P_h := ProbabilityTheory.cond st'.μ {p | st.record p.1 i = h}
    let K_i : st'.Ω → Option (Option (Fin n)) := fun p =>
      alg1EarlierWinner (st.order p.1) (alg1Winner st act p.1 p.2.1 p.2.2) i
    (P_h {p | K_i p ≠ none}).toReal = x ∧
    (P_h {p | K_i p = none}).toReal = 1 - x ∧
    (0 < x → ∀ᵐ p ∂P_h, K_i p ≠ none → st'.condCoverage i w p = v₁) ∧
    (∀ᵐ p ∂P_h, K_i p = none → st'.condCoverage i w p = v₀) ∧
    MeasureTheory.Measure.map (st'.condCoverage i w) P_h =
      ENNReal.ofReal x • MeasureTheory.Measure.dirac v₁ +
        ENNReal.ofReal (1 - x) • MeasureTheory.Measure.dirac v₀ := by
  intro st π v r σ t x y Z v₁ v₀ st' P_h K_i
  letI := st.instMeasurableSpace
  letI := st'.instMeasurableSpace
  letI : IsProbabilityMeasure st.μ := st.isProbabilityMeasure
  letI : IsProbabilityMeasure st'.μ := st'.isProbabilityMeasure
  have hinv := alg1Run_invariants n history
  have hstep_meas := alg1Step_meas hinv a act
  let S_base : Set st.Ω := {ω | st.record ω i = h}
  let S : Set st'.Ω := {p | st.record p.1 i = h}
  have hmS_base : @MeasurableSet st.Ω st.instMeasurableSpace S_base :=
    (hinv.meas_record i) (MeasurableSet.singleton h)
  have hmS : @MeasurableSet st'.Ω st'.instMeasurableSpace S :=
    measurable_fst hmS_base
  haveI : IsProbabilityMeasure (keyMeasure (Option (Fin n))) :=
    isProbabilityMeasure_keyMeasure n
  have hS_prod : S = S_base ×ˢ (Set.univ : Set ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ))) := by
    ext p
    exact ⟨fun hp => ⟨hp, trivial⟩, fun hp => hp.1⟩
  have hS_meas_eq : st'.μ S = st.μ S_base := by
    change (st.μ.prod ((keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n))))) S =
      st.μ S_base
    rw [hS_prod, Measure.prod_prod, measure_univ, mul_one]
  have hS_ne_zero : st'.μ S ≠ 0 := by
    rw [hS_meas_eq]
    exact hpos.ne'
  haveI : IsProbabilityMeasure P_h := ProbabilityTheory.cond_isProbabilityMeasure hS_ne_zero
  have h_lem := ((h_lem_4_2 n history a act).2 i w hw).1 ht
  have h_ae_Ph := h_lem.filter_mono
    (ProbabilityTheory.cond_absolutelyContinuous (μ := st'.μ) (s := S)).ae_le
  have h_mem_Ph : ∀ᵐ p ∂P_h, p ∈ S := ProbabilityTheory.ae_cond_mem hmS
  have h_comb := h_mem_Ph.and h_ae_Ph
  obtain ⟨p₀, hp₀S, hp₀Q⟩ := h_comb.exists
  have hp₀_rec : st.record p₀.1 i = h := hp₀S
  have hp₀_ord : st.order p₀.1 = π := by
    rw [← hinv.order_eq p₀.1 i, hp₀_rec]
  have hc1 : (P_h {p | K_i p ≠ none}).toReal = x := by
    have hq := hp₀Q.2.2.2.1
    dsimp only [condProb] at hq
    rw [hp₀_rec, hp₀_ord] at hq
    exact hq
  have hc2 : (P_h {p | K_i p = none}).toReal = 1 - x := by
    have hq := hp₀Q.2.2.2.2.1
    dsimp only [condProb] at hq
    rw [hp₀_rec, hp₀_ord] at hq
    exact hq
  have hc3 : 0 < x → ∀ᵐ p ∂P_h, K_i p ≠ none → st'.condCoverage i w p = v₁ := by
    intro hx
    filter_upwards [h_comb] with p ⟨hpS, hpQ⟩ hKp
    have hp_rec : st.record p.1 i = h := hpS
    have hp_ord : st.order p.1 = π := by
      rw [← hinv.order_eq p.1 i, hp_rec]
    have hp_r : st.condUncovered i w p.1 = r := by
      dsimp only [SelectionState.condUncovered, SelectionState.condCoverage, UL.condCoverage, r, v]
      rw [hp_rec]
    have hq := hpQ.2.2.2.2.2.1
    rw [hp_ord, hp_r] at hq
    dsimp only [K_i] at hKp
    rw [hp_ord] at hKp
    exact hq hx hKp
  have hc4 : ∀ᵐ p ∂P_h, K_i p = none → st'.condCoverage i w p = v₀ := by
    filter_upwards [h_comb] with p ⟨hpS, hpQ⟩ hKp
    have hp_rec : st.record p.1 i = h := hpS
    have hp_ord : st.order p.1 = π := by
      rw [← hinv.order_eq p.1 i, hp_rec]
    have hp_r : st.condUncovered i w p.1 = r := by
      dsimp only [SelectionState.condUncovered, SelectionState.condCoverage, UL.condCoverage, r, v]
      rw [hp_rec]
    have hq := hpQ.2.2.2.2.2.2
    rw [hp_ord, hp_r] at hq
    dsimp only [K_i] at hKp
    rw [hp_ord] at hKp
    exact hq hKp
  refine ⟨hc1, hc2, hc3, hc4, ?_⟩
  letI : MeasurableSpace (Option (Option (Fin n))) := ⊤
  have hm_K : Measurable K_i := by
    refine measurable_of_discrete_countable fun k => ?_
    have hset : {p : st'.Ω | K_i p = k} =
        ⋃ π' : PermanentOrder (Option (Fin n)),
        ⋃ J : Option (Option (Fin n)),
          if alg1EarlierWinner π' J i = k then
            {p | st.order p.1 = π'} ∩
            {p | alg1Winner st act p.1 p.2.1 p.2.2 = J}
          else ∅ := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, K_i]
      constructor
      · intro hp
        refine ⟨st.order p.1, alg1Winner st act p.1 p.2.1 p.2.2, ?_⟩
        rw [if_pos hp]
        exact ⟨rfl, rfl⟩
      · rintro ⟨π', J, hp⟩
        split_ifs at hp with hcond
        · rcases hp with ⟨hπ', hJ⟩
          simp only [Set.mem_setOf_eq] at hπ' hJ
          rw [hπ', hJ]
          exact hcond
        · exact absurd hp (Set.notMem_empty _)
    rw [hset]
    refine MeasurableSet.iUnion fun π' => MeasurableSet.iUnion fun J => ?_
    split_ifs
    · exact ((hinv.meas_order.comp measurable_fst) (MeasurableSet.singleton π')).inter
        (hstep_meas.2.2 (MeasurableSet.singleton J))
    · exact MeasurableSet.empty
  have hmA1 : MeasurableSet {p : st'.Ω | K_i p ≠ none} :=
    hm_K (MeasurableSet.singleton none).compl
  have hPh_A1 : P_h {p | K_i p ≠ none} = ENNReal.ofReal x := by
    rw [← hc1, ENNReal.ofReal_toReal (measure_ne_top P_h _)]
  have hPh_A0 : P_h {p | K_i p = none} = ENNReal.ofReal (1 - x) := by
    rw [← hc2, ENNReal.ofReal_toReal (measure_ne_top P_h _)]
  by_cases hx0 : x = 0
  · have hA1_zero : P_h {p | K_i p ≠ none} = 0 := by
      rw [hPh_A1, hx0, ENNReal.ofReal_zero]
    have hK_none_ae : ∀ᵐ p ∂P_h, K_i p = none := by
      rw [ae_iff]
      exact hA1_zero
    have h_ae_eq : st'.condCoverage i w =ᵐ[P_h] fun _ => v₀ := by
      filter_upwards [hK_none_ae, hc4] with p hpK hpv₀
      exact hpv₀ hpK
    rw [Measure.map_congr h_ae_eq]
    ext s hs
    rw [Measure.map_apply measurable_const hs, Measure.add_apply, Measure.smul_apply,
      Measure.smul_apply, smul_eq_mul, smul_eq_mul, hx0, ENNReal.ofReal_zero, zero_mul,
      zero_add, sub_zero, ENNReal.ofReal_one, one_mul, Measure.dirac_apply' _ hs]
    by_cases hv0 : v₀ ∈ s
    · have hpre : (fun _ : st'.Ω => v₀) ⁻¹' s = Set.univ := by ext p; simp [hv0]
      rw [hpre, measure_univ, Set.indicator_of_mem hv0, Pi.one_apply]
    · have hpre : (fun _ : st'.Ω => v₀) ⁻¹' s = ∅ := by ext p; simp [hv0]
      rw [hpre, measure_empty, Set.indicator_of_notMem hv0]
  · have hx_nonneg : 0 ≤ x := hc1 ▸ ENNReal.toReal_nonneg
    have hx_pos : 0 < x := lt_of_le_of_ne hx_nonneg (Ne.symm hx0)
    let g : st'.Ω → ℝ := fun p => if K_i p ≠ none then v₁ else v₀
    have hm_g : Measurable g := Measurable.ite hmA1 measurable_const measurable_const
    have h_ae_eq : st'.condCoverage i w =ᵐ[P_h] g := by
      filter_upwards [hc3 hx_pos, hc4] with p h1 h0
      dsimp only [g]
      split_ifs with hK
      · exact h1 hK
      · exact h0 (of_not_not hK)
    rw [Measure.map_congr h_ae_eq]
    ext s hs
    rw [Measure.map_apply hm_g hs, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
    by_cases hv1 : v₁ ∈ s <;> by_cases hv0 : v₀ ∈ s
    · have hpre : g ⁻¹' s = Set.univ := by
        ext p; simp only [Set.mem_preimage, Set.mem_univ, iff_true, g]; split_ifs <;> assumption
      have hmA0 : MeasurableSet {p : st'.Ω | K_i p = none} :=
        hm_K (MeasurableSet.singleton none)
      have hdisj : Disjoint {p : st'.Ω | K_i p ≠ none} {p : st'.Ω | K_i p = none} :=
        Set.disjoint_left.mpr fun _ h1 h2 => h1 h2
      have hunion : {p : st'.Ω | K_i p ≠ none} ∪ {p : st'.Ω | K_i p = none} = Set.univ := by
        ext p
        by_cases hK : K_i p = none <;> simp [hK]
      have hsum : P_h {p | K_i p ≠ none} + P_h {p | K_i p = none} = 1 := by
        rw [← measure_union hdisj hmA0, hunion, measure_univ]
      rw [hpre, measure_univ, Set.indicator_of_mem hv1, Set.indicator_of_mem hv0]
      simp only [Pi.one_apply, mul_one]
      rw [← hPh_A1, ← hPh_A0, hsum]
    · have hpre : g ⁻¹' s = {p | K_i p ≠ none} := by
        ext p; simp only [Set.mem_preimage, Set.mem_setOf_eq, g]
        split_ifs with hK <;> simp [hK, hv1, hv0]
      rw [hpre, hPh_A1, Set.indicator_of_mem hv1, Set.indicator_of_notMem hv0,
        Pi.one_apply, mul_one, mul_zero, add_zero]
    · have hpre : g ⁻¹' s = {p | K_i p = none} := by
        ext p; simp only [Set.mem_preimage, Set.mem_setOf_eq, g]
        split_ifs with hK
        · simp [hK, hv1, hv0]
        · simp [of_not_not hK, hv1, hv0]
      rw [hpre, hPh_A0, Set.indicator_of_notMem hv1, Set.indicator_of_mem hv0,
        Pi.one_apply, mul_zero, mul_one, zero_add]
    · have hpre : g ⁻¹' s = ∅ := by
        ext p; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, g]
        split_ifs <;> assumption
      rw [hpre, measure_empty, Set.indicator_of_notMem hv1, Set.indicator_of_notMem hv0,
        mul_zero, mul_zero, add_zero]

end Proof_rem_4_3

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_rem_4_3 (h_lem_4_2 : S_lem_4_2) : S_rem_4_3 := by
  refine ⟨?_, ?_⟩
  · intro n history a i w hw h
    dsimp only
    intro hpos
    refine ⟨fun act ht => Proof_rem_4_3.single_action_branch h_lem_4_2 n history a i w hw h hpos act ht,
      ?_⟩
    intro act₁ act₂ ht₁ hd hx hZ
    have ht₂ : 0 < act₂.d i := hd ▸ ht₁
    have h1 := Proof_rem_4_3.single_action_branch h_lem_4_2 n history a i w hw h hpos act₁ ht₁
    have h2 := Proof_rem_4_3.single_action_branch h_lem_4_2 n history a i w hw h hpos act₂ ht₂
    refine ⟨?_, ?_, ?_⟩
    · rw [h1.1, h2.1, hx]
    · rw [h1.2.1, h2.2.1, hx]
    · rw [h1.2.2.2.2, h2.2.2.2.2, hd, hx, hZ]
  · intro n d hd P h_indep
    classical
    let Z : Option (Fin n) → PermanentOrder (Option (Fin n)) → ℝ → ℝ := fun i =>
      if hi : 0 < d i then Classical.choose (h_indep i hi) else fun _ _ => 0
    refine ⟨{
      d := d
      d_mem_simplex := hd
      Z := Z
      isControl := fun i π hi => by
        simp only [Z, dif_pos hi]
        exact (Classical.choose_spec (h_indep i hi)).1 π
    }, rfl, fun i hi => by
      simp only [Z, dif_pos hi]
      exact (Classical.choose_spec (h_indep i hi)).2⟩

end UL
