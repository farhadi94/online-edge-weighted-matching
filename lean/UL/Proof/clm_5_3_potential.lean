import UL.Stmt.clm_5_3_potential
import UL.Stmt.lem_5_1
set_option autoImplicit false

namespace UL

open MeasureTheory

section Helpers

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

private lemma condProb_mem_Icc {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H : Ω → α) (h : α) (E : Set Ω) :
    condProb μ H h E ∈ Set.Icc (0 : ℝ) 1 := by
  unfold condProb
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  by_cases h0 : μ {ω | H ω = h} = 0
  · simp [ProbabilityTheory.cond, h0]
  · haveI : IsProbabilityMeasure (ProbabilityTheory.cond μ {ω | H ω = h}) :=
      ProbabilityTheory.cond_isProbabilityMeasure h0
    have hle : ProbabilityTheory.cond μ {ω | H ω = h} E ≤ 1 := by
      simpa using measure_mono (μ := ProbabilityTheory.cond μ {ω | H ω = h}) (Set.subset_univ E)
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one

private lemma condCoverage_mem_Icc {n : ℕ} (st : SelectionState n)
    (i : Option (Fin n)) (w : ℝ) (ω : st.Ω) :
    st.condCoverage i w ω ∈ Set.Icc (0 : ℝ) 1 := by
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  exact condProb_mem_Icc st.μ (fun ω' => st.record ω' i) (st.record ω i)
    {ω' | w ≤ st.value ω' i}

private lemma exposure_mem_Icc {n : ℕ} (history : List (Arrival n × SelectionAction n))
    (i : Option (Fin n)) (w : ℝ) :
    exposure history i w ∈ Set.Icc (0 : ℝ) maxExposure := by
  have hcap : exposureCap = maxExposure := by
    norm_num [exposureCap, maxExposure, maxExposureQ, exposureKnotsQ]
  unfold exposure exposureOfProbs
  rw [hcap]
  refine ⟨le_min (by norm_num [maxExposure, maxExposureQ, exposureKnotsQ]) ?_, min_le_left _ _⟩
  refine List.sum_nonneg ?_
  intro x hx
  simp only [relevantSelectionProbs, List.mem_filterMap] at hx
  rcases hx with ⟨p, _, hp⟩
  split_ifs at hp with h
  · simp only [Option.some.injEq] at hp
    exact hp ▸ h.2.le

private lemma eval_zero_zero {T : CostTable} (hT : T.Valid) (τ : Fin 4) (e : Fin 2) :
    T.eval τ e 0 0 = 0 := by
  have h0 : exposureKnot 0 = 0 := by
    norm_num [exposureKnot, exposureKnotsQ]
  unfold CostTable.eval exposureInterp
  rw [if_pos (by linarith : (0 : ℝ) ≤ exposureKnot 0)]
  unfold CostTable.evalAtKnot meshInterp
  refine Finset.sum_eq_zero ?_
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [hT.1 τ e]
  · have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
    have hmax : max (0 : ℝ) (1 - |(meshN : ℝ) * 0 - (k : ℝ)|) = 0 := by
      rw [max_eq_left_iff]
      simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ))]
      linarith
    rw [hmax, mul_zero]

private lemma continuous_meshInterp (f : ℕ → ℝ) : Continuous (meshInterp f) := by
  unfold meshInterp
  fun_prop

private lemma continuous_eval (T : CostTable) (τ : Fin 4) (e : Fin 2) (q : ℝ) :
    Continuous (fun v => T.eval τ e q v) := by
  unfold CostTable.eval exposureInterp
  split_ifs
  · exact continuous_meshInterp _
  · exact continuous_meshInterp _
  · refine continuous_finset_sum _ fun j _ => ?_
    split_ifs
    · have h1 := continuous_meshInterp (fun k => if hk : k < 21 then T.F τ e j.castSucc ⟨k, hk⟩ else 0)
      have h2 := continuous_meshInterp (fun k => if hk : k < 21 then T.F τ e j.succ ⟨k, hk⟩ else 0)
      exact (continuous_const.mul h1).add (continuous_const.mul h2)
    · exact continuous_const

private lemma measurable_keyClassOfKey : Measurable keyClassOfKey := by
  unfold keyClassOfKey
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const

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
          have := iso.strictMono (by simpa [hrk] using hij : iso.toEquiv.symm j < iso.toEquiv.symm i)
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
      change ({ rank := iso.toEquiv.symm, keyClass := keyClassOfKeys θ, mono := _ } : PermanentOrder V) = _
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
  value_mem :
    ∀ i ω, st.value ω i = 0 ∨
      ∃ p ∈ history, st.value ω i = vertexWeight p.1 i

private lemma alg1Step_inv {n : ℕ} (st : SelectionState n)
    (history : List (Arrival n × SelectionAction n))
    (p : Arrival n × SelectionAction n) (ih : StateInv st history) :
    StateInv (alg1Step st p.1 p.2) (history ++ [p]) := by
    letI := st.instMeasurableSpace
    let a := p.1
    let act := p.2
    have hS : ∀ i, ∃ S : Finset ℝ, ∀ ω, st.value ω i ∈ S := fun i => by
      classical
      refine ⟨insert 0 (history.toFinset.image (fun q => vertexWeight q.1 i)), fun ω => ?_⟩
      rcases ih.value_mem i ω with h0 | ⟨q, hq, hval⟩
      · exact Finset.mem_insert.mpr (Or.inl h0)
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, List.mem_toFinset.mpr hq, hval.symm⟩)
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
          L.foldl (fun cur j => if alg1EntryBit st act q.1 q.2.1 q.2.2 j then some j else cur) none) := by
      have hgen : ∀ (L : List (Option (Fin n))) (acc : Option (Option (Fin n))),
          Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
            L.foldl (fun cur j => if alg1EntryBit st act q.1 q.2.1 q.2.2 j then some j else cur) acc) := by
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
              (j :: L').foldl (fun cur k => if alg1EntryBit st act q.1 q.2.1 q.2.2 k then some k else cur) acc) =
              fun q => if alg1EntryBit st act q.1 q.2.1 q.2.2 j = true then
                L'.foldl (fun cur k => if alg1EntryBit st act q.1 q.2.1 q.2.2 k then some k else cur) (some j)
              else
                L'.foldl (fun cur k => if alg1EntryBit st act q.1 q.2.1 q.2.2 k then some k else cur) acc := by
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
              (fun cur j => if alg1EntryBit st act q.1 q.2.1 q.2.2 j then some j else cur) none = c} := by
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
              (⟨alg1EntryBefore t.1 t.2.1 i, alg1EarlierWinner t.1 t.2.2 i⟩ : StepRecord n))).comp htrip
          exact (measurable_of_countable (fun pair : VertexRecord n × StepRecord n =>
            (⟨pair.1.order, pair.1.steps ++ [pair.2]⟩ : VertexRecord n))).comp
            (((ih.measurable_record i).comp measurable_fst).prodMk hstep)
        value_mem := fun i q => by
          dsimp only [alg1Step]
          split_ifs with hJ
          · rcases max_choice (st.value q.1 i) (vertexWeight a i) with hm | hm
            · rw [hm]
              rcases ih.value_mem i q.1 with h0 | ⟨r, hr, hval⟩
              · exact Or.inl h0
              · exact Or.inr ⟨r, List.mem_append_left _ hr, hval⟩
            · rw [hm]
              exact Or.inr ⟨p, List.mem_append_right _ (List.mem_singleton_self p), rfl⟩
          · rcases ih.value_mem i q.1 with h0 | ⟨r, hr, hval⟩
            · exact Or.inl h0
            · exact Or.inr ⟨r, List.mem_append_left _ hr, hval⟩ }

private lemma alg1Inv_of_history {n : ℕ} (history : List (Arrival n × SelectionAction n)) :
    StateInv (alg1Run n history) history := by
  induction history using List.reverseRecOn with
  | nil =>
    refine ⟨measurable_id, measurable_permanentOrderOfKeys, fun _ => measurable_const, fun i => ?_,
      fun _ _ => Or.inl rfl⟩
    change Measurable (fun θ => initRecord (permanentOrderOfKeys θ))
    exact (measurable_of_countable initRecord).comp measurable_permanentOrderOfKeys
  | append_singleton history p ih =>
    have hrun : alg1Run n (history ++ [p]) = alg1Step (alg1Run n history) p.1 p.2 := by
      simp [alg1Run, List.foldl_append]
    rw [hrun]
    exact alg1Step_inv (alg1Run n history) history p ih

private lemma measurable_rivalIndicator {n : ℕ} (history : List (Arrival n × SelectionAction n))
    (hinv : StateInv (alg1Run n history) history) (i : Option (Fin n)) (B : OfflineWithPhantom n) :
    let st := alg1Run n history
    letI := st.instMeasurableSpace
    Measurable (st.rivalIndicator i B) := by
  classical
  let st := alg1Run n history
  letI := st.instMeasurableSpace
  unfold SelectionState.rivalIndicator
  cases B with
  | base j =>
    refine Measurable.ite ?_ measurable_const measurable_const
    have : {p : st.Ω × ℝ | rivalPrecedes (st.order p.1) (st.keys p.1) p.2 (.base j) i} =
        {p | (st.order p.1).rank j < (st.order p.1).rank i} := rfl
    rw [this]
    have hpred : Measurable (fun π : PermanentOrder (Option (Fin n)) => decide (π.rank j < π.rank i)) :=
      measurable_of_countable _
    have hset : MeasurableSet (((fun π : PermanentOrder (Option (Fin n)) => decide (π.rank j < π.rank i)) ∘
        (st.order ∘ (Prod.fst : st.Ω × ℝ → st.Ω))) ⁻¹' {true}) :=
      (hpred.comp (hinv.measurable_order.comp measurable_fst)) (MeasurableSet.singleton true)
    convert hset using 1
    ext p; simp
  | phantom =>
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt measurable_snd ((measurable_pi_apply i).comp (hinv.measurable_keys.comp measurable_fst))

private lemma measurable_condCoverage {n : ℕ} (history : List (Arrival n × SelectionAction n))
    (hinv : StateInv (alg1Run n history) history) (i : Option (Fin n)) (w : ℝ) :
    let st := alg1Run n history
    letI := st.instMeasurableSpace
    Measurable (st.condCoverage i w) := by
  let st := alg1Run n history
  letI := st.instMeasurableSpace
  exact measurable_condProb_discrete st.μ (fun ω' => st.record ω' i) (hinv.measurable_record i) _

private lemma measurable_costIntegrand {n : ℕ} (T : CostTable)
    (history : List (Arrival n × SelectionAction n)) (hinv : StateInv (alg1Run n history) history)
    (q : ℝ) (i : Option (Fin n)) (w : ℝ) (B : OfflineWithPhantom n) :
    let st := alg1Run n history
    letI := st.instMeasurableSpace
    Measurable (fun p : st.Ω × ℝ =>
      T.eval ((st.order p.1).keyClass i) (st.rivalIndicator i B p) q (st.condCoverage i w p.1)) := by
  let st := alg1Run n history
  letI := st.instMeasurableSpace
  have hkey : Measurable (fun p : st.Ω × ℝ => (st.order p.1).keyClass i) :=
    (measurable_of_countable (fun π : PermanentOrder (Option (Fin n)) => π.keyClass i)).comp
      (hinv.measurable_order.comp measurable_fst)
  have hInd : Measurable (st.rivalIndicator i B) := measurable_rivalIndicator history hinv i B
  have hcov : Measurable (fun p : st.Ω × ℝ => st.condCoverage i w p.1) :=
    (measurable_condCoverage history hinv i w).comp measurable_fst
  have heq : (fun p : st.Ω × ℝ =>
      T.eval ((st.order p.1).keyClass i) (st.rivalIndicator i B p) q (st.condCoverage i w p.1)) =
      fun p => ∑ τ : Fin 4, ∑ e : Fin 2,
        if (st.order p.1).keyClass i = τ ∧ st.rivalIndicator i B p = e then
          T.eval τ e q (st.condCoverage i w p.1)
        else 0 := by
    ext p
    rw [Finset.sum_eq_single ((st.order p.1).keyClass i)]
    · rw [Finset.sum_eq_single (st.rivalIndicator i B p)]
      · simp
      · intro e _ he; simp [Ne.symm he]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro τ _ hτ
      refine Finset.sum_eq_zero fun e _ => by simp [Ne.symm hτ]
    · intro h; exact absurd (Finset.mem_univ _) h
  change Measurable (fun p : st.Ω × ℝ =>
    T.eval ((st.order p.1).keyClass i) (st.rivalIndicator i B p) q (st.condCoverage i w p.1))
  rw [heq]
  refine Finset.measurable_sum _ fun τ _ => Finset.measurable_sum _ fun e _ => ?_
  exact Measurable.ite
    ((measurableSet_eq_fun hkey measurable_const).inter
      (measurableSet_eq_fun hInd measurable_const))
    ((continuous_eval T τ e q).measurable.comp hcov)
    measurable_const

private lemma relevantSelectionProbs_congr {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (i : Option (Fin n))
    (w₁ w₂ : ℝ) (h : ∀ p ∈ history, IsRelevantArrival p.1 i w₁ ↔ IsRelevantArrival p.1 i w₂) :
    relevantSelectionProbs history i w₁ = relevantSelectionProbs history i w₂ := by
  unfold relevantSelectionProbs
  refine List.filterMap_congr fun p hp => ?_
  by_cases h1 : IsRelevantArrival p.1 i w₁
  · have h2 : IsRelevantArrival p.1 i w₂ := (h p hp).mp h1
    simp [h1, h2]
  · have h2 : ¬ IsRelevantArrival p.1 i w₂ := fun hx => h1 ((h p hp).mpr hx)
    simp [h1, h2]

private lemma condCoverage_congr {n : ℕ} (st : SelectionState n)
    (i : Option (Fin n)) (w₁ w₂ : ℝ)
    (h : ∀ ω : st.Ω, w₁ ≤ st.value ω i ↔ w₂ ≤ st.value ω i) (ω : st.Ω) :
    st.condCoverage i w₁ ω = st.condCoverage i w₂ ω := by
  unfold SelectionState.condCoverage UL.condCoverage
  have hset : {ω' : st.Ω | w₁ ≤ st.value ω' i} = {ω' : st.Ω | w₂ ≤ st.value ω' i} := by
    ext ω'; exact h ω'
  rw [hset]

end Helpers

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_5_3_potential (h_lem_5_1 : S_lem_5_1) : S_clm_5_3_potential := by
  unfold S_clm_5_3_potential
  unfold S_lem_5_1 at h_lem_5_1
  intro T hT n i
  have hne : (rivalsOf i).Nonempty :=
    ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
  have hpart4 : ∀ (history : List (Arrival n × SelectionAction n)) (w : ℝ),
      0 < w → (∀ p ∈ history, vertexWeight p.1 i < w) →
      exposure history i w = 0 ∧
      indepCoverage history i w = 0 ∧
      (∀ ω : (alg1Run n history).Ω, (alg1Run n history).condCoverage i w ω = 0) ∧
      potentialLevel T history i w = 0 := by
    intro history w hw hall
    have hinv := alg1Inv_of_history history
    have hrel : relevantSelectionProbs history i w = [] := by
      unfold relevantSelectionProbs
      rw [List.filterMap_eq_nil_iff]
      intro p hp
      simp [IsRelevantArrival, not_le_of_gt (hall p hp)]
    have hq0 : exposure history i w = 0 := by
      simp [exposure, exposureOfProbs, hrel, exposureCap]
      norm_num
    have hX0 : indepCoverage history i w = 0 := by
      simp [indepCoverage, indepCoverageOfProbs, hrel]
    have hv0 : ∀ ω : (alg1Run n history).Ω, (alg1Run n history).condCoverage i w ω = 0 := by
      intro ω
      have hlt : ∀ ω' : (alg1Run n history).Ω, (alg1Run n history).value ω' i < w := fun ω' => by
        rcases hinv.value_mem i ω' with h0 | ⟨p, hp, hv⟩
        · linarith
        · rw [hv]; exact hall p hp
      have hempty : {ω' : (alg1Run n history).Ω | w ≤ (alg1Run n history).value ω' i} = ∅ := by
        ext ω'; simp [not_le_of_gt (hlt ω')]
      simp [SelectionState.condCoverage, UL.condCoverage, condProb, hempty]
    have hpot0 : potentialLevel T history i w = 0 := by
      unfold potentialLevel stateLevelPotential
      rw [hq0, hX0]
      have hcost0 : ∀ B : OfflineWithPhantom n,
          rivalExpectedCost T (alg1Run n history) 0 i w B = 0 := fun B => by
        unfold rivalExpectedCost
        simp [hv0, eval_zero_zero hT]
      have hsup0 : (rivalsOf i).sup' hne (fun B => rivalExpectedCost T (alg1Run n history) 0 i w B) = 0 :=
        le_antisymm
          (Finset.sup'_le hne _ fun B _ => (hcost0 B).le)
          ((hcost0 hne.choose).symm.le.trans (Finset.le_sup' _ hne.choose_spec))
      rw [hsup0]; ring
    exact ⟨hq0, hX0, hv0, hpot0⟩
  refine ⟨?_, ?_⟩
  · intro history
    let st := alg1Run n history
    letI := st.instMeasurableSpace
    letI := st.isProbabilityMeasure
    haveI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbabilityMeasure
    haveI : IsProbabilityMeasure st.withPhantomMeasure := by
      dsimp [SelectionState.withPhantomMeasure]
      infer_instance
    have hinv := alg1Inv_of_history history
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Part 1: deterministic maximizing rival B_star w
      have hex : ∀ w : ℝ, ∃ B ∈ rivalsOf i, ∀ B' ∈ rivalsOf i,
          rivalExpectedCost T st (exposure history i w) i w B' ≤
            rivalExpectedCost T st (exposure history i w) i w B := fun w =>
        Finset.exists_max_image (rivalsOf i)
          (fun B => rivalExpectedCost T st (exposure history i w) i w B) hne
      classical
      refine ⟨fun w => (hex w).choose, fun w _ => ?_⟩
      have hmem : (hex w).choose ∈ rivalsOf i := (hex w).choose_spec.1
      have hmax : ∀ B ∈ rivalsOf i,
          rivalExpectedCost T st (exposure history i w) i w B ≤
            rivalExpectedCost T st (exposure history i w) i w (hex w).choose :=
        (hex w).choose_spec.2
      refine ⟨hmem, hmax, ?_⟩
      unfold potentialLevel stateLevelPotential
      have hsup : (rivalsOf i).sup' hne
            (fun B => rivalExpectedCost T st (exposure history i w) i w B) =
          rivalExpectedCost T st (exposure history i w) i w (hex w).choose :=
        le_antisymm (Finset.sup'_le hne _ hmax) (Finset.le_sup' _ hmem)
      rw [hsup]
    · -- Part 2: lower bound via Lemma 5.1 and nonnegativity
      intro w hw
      set q : ℝ := exposure history i w
      set X : ℝ := indepCoverage history i w
      set v : st.Ω → ℝ := st.condCoverage i w
      have hq : q ∈ Set.Icc (0 : ℝ) maxExposure := exposure_mem_Icc history i w
      have hv_mem : ∀ ω : st.Ω, v ω ∈ Set.Icc (0 : ℝ) 1 := condCoverage_mem_Icc st i w
      have hv_meas : Measurable v := measurable_condCoverage history hinv i w
      have hv_int : Integrable v st.μ :=
        Integrable.of_bound hv_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (hv_mem ω).1]; exact (hv_mem ω).2)
      have hbase_nn : 0 ≤ T.evalBaseline q := (hT.2.1 q hq).1
      have hB_le : ∀ B ∈ rivalsOf i,
          T.evalBaseline q * (∫ ω, v ω ∂st.μ) ≤ rivalExpectedCost T st q i w B := by
        intro B _
        have hf_int : Integrable (fun p : st.Ω × ℝ =>
            T.eval ((st.order p.1).keyClass i) (st.rivalIndicator i B p) q (v p.1))
            st.withPhantomMeasure :=
          Integrable.of_bound (measurable_costIntegrand T history hinv q i w B).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun p => by
              have hval := (hT.2.2 ((st.order p.1).keyClass i) (st.rivalIndicator i B p) q hq).1
                (v p.1) (hv_mem p.1)
              rw [Real.norm_of_nonneg (hval.1.trans hval.2.1)]
              exact hval.2.2)
        have hg_int : Integrable (fun p : st.Ω × ℝ => T.evalBaseline q * v p.1)
            st.withPhantomMeasure :=
          (hv_int.comp_fst uniformUnitMeasure).const_mul (T.evalBaseline q)
        have hmono : ∫ p : st.Ω × ℝ, T.evalBaseline q * v p.1 ∂st.withPhantomMeasure ≤
            rivalExpectedCost T st q i w B :=
          integral_mono hg_int hf_int fun p =>
            ((hT.2.2 ((st.order p.1).keyClass i) (st.rivalIndicator i B p) q hq).1
              (v p.1) (hv_mem p.1)).2.1
        have hlhs : ∫ p : st.Ω × ℝ, T.evalBaseline q * v p.1 ∂st.withPhantomMeasure =
            T.evalBaseline q * ∫ ω, v ω ∂st.μ := by
          dsimp [SelectionState.withPhantomMeasure]
          rw [integral_prod _ hg_int]
          simp [integral_const, integral_const_mul]
        exact hlhs ▸ hmono
      have hX_le_int : X ≤ ∫ ω, v ω ∂st.μ := by
        have hlem := (h_lem_5_1 n history i w hw).2
        have huniv : (Set.univ : Set st.Ω) =
            ⋃ π ∈ (Finset.univ : Finset (PermanentOrder (Option (Fin n)))),
              {ω : st.Ω | st.order ω = π} := by
          ext ω; simp
        have hpart : ∫ ω, v ω ∂st.μ =
            ∑ π : PermanentOrder (Option (Fin n)),
              ∫ ω in {ω : st.Ω | st.order ω = π}, v ω ∂st.μ := by
          rw [← setIntegral_univ, huniv, integral_biUnion_finset]
          · intro π _
            exact hinv.measurable_order (MeasurableSet.singleton π)
          · intro π₁ _ π₂ _ hne_π
            exact Set.disjoint_left.mpr fun ω h1 h2 => hne_π (h1.symm.trans h2)
          · intro π _
            exact hv_int.integrableOn
        have hterm : ∀ π : PermanentOrder (Option (Fin n)),
            (st.μ {ω : st.Ω | st.order ω = π}).toReal * X ≤
              ∫ ω in {ω : st.Ω | st.order ω = π}, v ω ∂st.μ := by
          intro π
          set A : Set st.Ω := {ω : st.Ω | st.order ω = π}
          by_cases h0 : st.μ A = 0
          · simp [h0, setIntegral_measure_zero _ h0]
          · have htop : st.μ A ≠ ⊤ := measure_ne_top st.μ A
            have hpos : 0 < (st.μ A).toReal := ENNReal.toReal_pos h0 htop
            have hcond_eq : ∫ ω, v ω ∂(ProbabilityTheory.cond st.μ A) =
                (st.μ A).toReal⁻¹ * ∫ ω in A, v ω ∂st.μ := by
              rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv]
              rfl
            have hXπ : X ≤ ∫ ω, v ω ∂(ProbabilityTheory.cond st.μ A) := (hlem π).1
            rw [hcond_eq] at hXπ
            have hmul := mul_le_mul_of_nonneg_left hXπ hpos.le
            rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
        have hsum_prob : (∑ π : PermanentOrder (Option (Fin n)),
            (st.μ {ω : st.Ω | st.order ω = π}).toReal) = 1 := by
          rw [← ENNReal.toReal_sum (fun π _ => measure_ne_top st.μ _)]
          have hmeas_sum : (∑ π : PermanentOrder (Option (Fin n)),
              st.μ {ω : st.Ω | st.order ω = π}) = st.μ Set.univ := by
            rw [huniv, measure_biUnion_finset]
            · intro π₁ _ π₂ _ hne_π
              exact Set.disjoint_left.mpr fun ω h1 h2 => hne_π (h1.symm.trans h2)
            · intro π _
              exact hinv.measurable_order (MeasurableSet.singleton π)
          rw [hmeas_sum, measure_univ, ENNReal.toReal_one]
        calc X = 1 * X := (one_mul X).symm
          _ = (∑ π : PermanentOrder (Option (Fin n)),
                (st.μ {ω : st.Ω | st.order ω = π}).toReal) * X := by rw [hsum_prob]
          _ = ∑ π : PermanentOrder (Option (Fin n)),
                (st.μ {ω : st.Ω | st.order ω = π}).toReal * X := Finset.sum_mul _ _ _
          _ ≤ ∑ π : PermanentOrder (Option (Fin n)),
                ∫ ω in {ω : st.Ω | st.order ω = π}, v ω ∂st.μ :=
              Finset.sum_le_sum fun π _ => hterm π
          _ = ∫ ω, v ω ∂st.μ := hpart.symm
      have hX_le : T.evalBaseline q * X ≤ T.evalBaseline q * (∫ ω, v ω ∂st.μ) :=
        mul_le_mul_of_nonneg_left hX_le_int hbase_nn
      have hpot_nn : 0 ≤ potentialLevel T history i w := by
        unfold potentialLevel stateLevelPotential
        have hph : .phantom ∈ rivalsOf i :=
          Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩
        have h1 : T.evalBaseline q * X ≤ rivalExpectedCost T st q i w .phantom :=
          hX_le.trans (hB_le .phantom hph)
        have h2 : rivalExpectedCost T st q i w .phantom ≤
            (rivalsOf i).sup' hne (fun B => rivalExpectedCost T st q i w B) :=
          Finset.le_sup' _ hph
        linarith
      exact ⟨hB_le, hX_le, hpot_nn⟩
    · -- Part 3: constant between consecutive offered weights
      intro w₁ w₂ hw₁ hw₁₂ hsep
      have hrel : relevantSelectionProbs history i w₁ = relevantSelectionProbs history i w₂ :=
        relevantSelectionProbs_congr history i w₁ w₂ fun p hp => by
          unfold IsRelevantArrival
          rcases hsep p hp with hlt | hge
          · exact ⟨fun h => absurd (lt_of_le_of_lt h hlt) (lt_irrefl _),
                   fun h => absurd (lt_of_le_of_lt (hw₁₂.trans h) hlt) (lt_irrefl _)⟩
          · exact ⟨fun _ => hge, fun _ => hw₁₂.trans hge⟩
      have hcov : ∀ ω : st.Ω, st.condCoverage i w₁ ω = st.condCoverage i w₂ ω :=
        condCoverage_congr st i w₁ w₂ fun ω => by
          rcases hinv.value_mem i ω with h0 | ⟨p, hp, hv⟩
          · rw [h0]
            exact ⟨fun h => by linarith, fun h => by linarith⟩
          · rw [hv]
            rcases hsep p hp with hlt | hge
            · exact ⟨fun h => absurd (lt_of_le_of_lt h hlt) (lt_irrefl _),
                     fun h => absurd (lt_of_le_of_lt (hw₁₂.trans h) hlt) (lt_irrefl _)⟩
            · exact ⟨fun _ => hge, fun _ => hw₁₂.trans hge⟩
      unfold potentialLevel stateLevelPotential exposure indepCoverage
      rw [hrel]
      congr 1
      refine Finset.sup'_congr hne rfl fun B _ => ?_
      unfold rivalExpectedCost
      congr 1; ext p
      rw [hcov p.1]
    · -- Part 4: vanishes above the largest offered weight
      exact hpart4 history
  · -- Part 5: initially all potentials are zero
    have hzero : ∀ w : ℝ, 0 < w →
        potentialLevel T ([] : List (Arrival n × SelectionAction n)) i w = 0 :=
      fun w hw => (hpart4 [] w hw (by simp)).2.2.2
    refine ⟨hzero, ?_⟩
    unfold potential
    exact setIntegral_eq_zero_of_forall_eq_zero fun w hw => hzero w hw

end UL
