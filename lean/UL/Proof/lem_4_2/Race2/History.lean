import Mathlib
import UL.Def.alg_1
import UL.Stmt.lem_4_2

set_option autoImplicit false

namespace UL
namespace Proof_lem_4_2_Race2

open MeasureTheory ProbabilityTheory Set Finset

instance (n : ℕ) : Finite (StepRecord n) :=
  Finite.of_equiv _ (StepRecord.equivProd n).symm

instance (n : ℕ) : Countable (VertexRecord n) :=
  (VertexRecord.equivProd n).injective.countable

/-! ### Measurability helpers for discrete/countable indexing -/

lemma measurable_of_countable_discrete {Ω α β γ : Type*}
    [MeasurableSpace Ω] [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSpace γ]
    {f : α → β → γ} (hf : ∀ a, Measurable (f a))
    {h : Ω → α} (hh : Measurable h) {r : Ω → β} (hr : Measurable r) :
    Measurable (fun ω => f (h ω) (r ω)) := by
  intro s hs
  have heq : (fun ω => f (h ω) (r ω)) ⁻¹' s = ⋃ a : α, (h ⁻¹' {a} ∩ r ⁻¹' (f a ⁻¹' s)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro hω
      exact ⟨h ω, rfl, hω⟩
    · rintro ⟨a, ha, hfa⟩
      rw [ha]
      exact hfa
  rw [heq]
  exact MeasurableSet.iUnion (fun a => (hh (measurableSet_singleton a)).inter (hr (hf a hs)))

lemma measurable_from_discrete {Ω α γ : Type*}
    [MeasurableSpace Ω] [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace γ]
    (f : α → γ) {h : Ω → α} (hh : Measurable h) :
    Measurable (fun ω => f (h ω)) :=
  measurable_of_countable_discrete (fun a => measurable_const) hh measurable_id

/-! ### Measurability of `permanentOrderOfKeys` -/

lemma keyClassOfKey_measurable : Measurable keyClassOfKey := by
  unfold keyClassOfKey
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const

lemma permanentOrder_eq_of_lt_iff {V : Type*} [Fintype V]
    {π₁ π₂ : PermanentOrder V}
    (hrank : ∀ j i : V, π₁.rank j < π₁.rank i ↔ π₂.rank j < π₂.rank i)
    (hcls : ∀ i : V, π₁.keyClass i = π₂.keyClass i) :
    π₁ = π₂ := by
  classical
  have hrank_eq : π₁.rank = π₂.rank := by
    ext i
    have hcard : ∀ (rk : V ≃ Fin (Fintype.card V)),
        (Finset.univ.filter (fun j : V => rk j < rk i)).card = (rk i).val := by
      intro rk
      have himg : (Finset.univ.filter (fun j : V => rk j < rk i)).image rk =
          Finset.univ.filter (fun k : Fin (Fintype.card V) => k < rk i) := by
        ext k
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hk; exact ⟨rk.symm k, by simpa using hk, by simp⟩
      rw [← Finset.card_image_of_injective _ rk.injective, himg]
      have hsub : (Finset.univ.filter (fun k : Fin (Fintype.card V) => k < rk i)) =
          Finset.Iio (rk i) := by
        ext k; simp
      rw [hsub, Fin.card_Iio]
    have hfilt : Finset.univ.filter (fun j : V => π₁.rank j < π₁.rank i) =
        Finset.univ.filter (fun j : V => π₂.rank j < π₂.rank i) := by
      ext j; simp [hrank j i]
    have hval : (π₁.rank i).val = (π₂.rank i).val := by
      rw [← hcard π₁.rank, ← hcard π₂.rank, hfilt]
    exact hval
  have hcls_eq : π₁.keyClass = π₂.keyClass := funext hcls
  cases π₁; cases π₂
  simp only at hrank_eq hcls_eq
  subst hrank_eq hcls_eq
  rfl

lemma permanentOrderOfKeys_rank_lt_iff {V : Type*} [Fintype V] (θ : V → ℝ) (j i : V) :
    (permanentOrderOfKeys θ).rank j < (permanentOrderOfKeys θ).rank i ↔
      θ j < θ i ∨ (θ j = θ i ∧ Fintype.equivFin V j < Fintype.equivFin V i) := by
  unfold permanentOrderOfKeys
  dsimp only
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let f : V → Lex (ℝ × Fin (Fintype.card V)) := fun v => toLex (θ v, e₀ v)
  have h_inj : Function.Injective f := fun a b hab => by
    have h1 : (θ a, e₀ a) = (θ b, e₀ b) := ofLex.injective hab
    exact e₀.injective (Prod.ext_iff.mp h1).2
  letI : LinearOrder V := LinearOrder.lift' f h_inj
  let iso : Fin (Fintype.card V) ≃o V := monoEquivOfFin V rfl
  let rk : V ≃ Fin (Fintype.card V) := iso.toEquiv.symm
  change rk j < rk i ↔ θ j < θ i ∨ (θ j = θ i ∧ e₀ j < e₀ i)
  have h1 : rk j < rk i ↔ j < i := by
    constructor
    · intro h
      have := iso.strictMono h
      simpa [rk] using this
    · intro h
      have : iso (rk j) < iso (rk i) := by simpa [rk] using h
      exact iso.strictMono.lt_iff_lt.mp this
  rw [h1]
  change f j < f i ↔ θ j < θ i ∨ (θ j = θ i ∧ e₀ j < e₀ i)
  exact Prod.Lex.lt_iff

lemma measurable_permanentOrderOfKeys {V : Type*} [Fintype V] :
    Measurable (permanentOrderOfKeys (V := V)) := by
  classical
  intro S _
  have hS : S = ⋃ π ∈ S, {π} := by ext x; simp
  rw [hS, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable S) (fun π _ => ?_)
  have heq : (permanentOrderOfKeys (V := V) ⁻¹' {π}) =
      (⋂ (j : V) (i : V), {θ : V → ℝ |
        (θ j < θ i ∨ (θ j = θ i ∧ Fintype.equivFin V j < Fintype.equivFin V i)) ↔
          π.rank j < π.rank i}) ∩
      (⋂ i : V, {θ : V → ℝ | keyClassOfKey (θ i) = π.keyClass i}) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_setOf_eq]
    constructor
    · intro hθ
      subst hθ
      refine ⟨fun j i => (permanentOrderOfKeys_rank_lt_iff θ j i).symm, fun _ => rfl⟩
    · rintro ⟨hr, hc⟩
      refine permanentOrder_eq_of_lt_iff ?_ ?_
      · intro j i
        rw [permanentOrderOfKeys_rank_lt_iff θ j i]
        exact hr j i
      · intro i
        exact hc i
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun i => ?_
    have hm1 : MeasurableSet {θ : V → ℝ | θ j < θ i} :=
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
    have hm2 : MeasurableSet {θ : V → ℝ | θ j = θ i} :=
      measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)
    by_cases hlt : π.rank j < π.rank i
    · simp only [hlt, iff_true]
      by_cases he0 : Fintype.equivFin V j < Fintype.equivFin V i
      · simp only [he0, and_true]; exact hm1.union hm2
      · simp only [he0, and_false, or_false]; exact hm1
    · simp only [hlt, iff_false]
      by_cases he0 : Fintype.equivFin V j < Fintype.equivFin V i
      · simp only [he0, and_true]; exact (hm1.union hm2).compl
      · simp only [he0, and_false, or_false]; exact hm1.compl
  · refine MeasurableSet.iInter fun i => ?_
    exact (keyClassOfKey_measurable.comp (measurable_pi_apply i)) (measurableSet_singleton _)

/-! ### Invariant for `alg1Run` and `alg1Step` -/

structure StateInvariant {n : ℕ} (st : SelectionState n) : Prop where
  order_eq : ∀ ω i, (st.record ω i).order = st.order ω
  meas_order : @Measurable st.Ω (PermanentOrder (Option (Fin n))) st.instMeasurableSpace inferInstance st.order
  meas_record : ∀ i, @Measurable st.Ω (VertexRecord n) st.instMeasurableSpace inferInstance (fun ω => st.record ω i)
  meas_value : ∀ i, @Measurable st.Ω ℝ st.instMeasurableSpace inferInstance (fun ω => st.value ω i)
  nested : ∀ i j : Option (Fin n),
    (∃ f : VertexRecord n → VertexRecord n,
      ∀ ω : st.Ω, (st.order ω).precedes j i → st.record ω j = f (st.record ω i)) ∧
    (∃ g : VertexRecord n → ℝ,
      ∀ ω : st.Ω, (st.order ω).precedes j i → st.value ω j = g (st.record ω i))

lemma stateInvariant_init (n : ℕ) : StateInvariant (alg1Init n) where
  order_eq _ _ := rfl
  meas_order := measurable_permanentOrderOfKeys
  meas_record _ := by
    change Measurable (fun θ => initRecord (permanentOrderOfKeys θ))
    exact measurable_from_discrete initRecord measurable_permanentOrderOfKeys
  meas_value _ := measurable_const
  nested _ _ := ⟨⟨id, fun _ _ => rfl⟩, ⟨fun _ => 0, fun _ _ => rfl⟩⟩

lemma measurable_condQuantile {n : ℕ} (st : SelectionState n) (hinv : StateInvariant st)
    (i : Option (Fin n)) :
    @Measurable (st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ))) ℝ
      (@Prod.instMeasurableSpace _ _ st.instMeasurableSpace inferInstance) inferInstance
      (fun p => st.condQuantile i p.1 (p.2.1 i)) := by
  letI := st.instMeasurableSpace
  let H : st.Ω → VertexRecord n := fun ω => st.record ω i
  let R : st.Ω → ℝ := fun ω => st.value ω i
  let f_lt : VertexRecord n → ℝ → ℝ := fun h r => condProb st.μ H h {ω' | R ω' < r}
  let f_eq : VertexRecord n → ℝ → ℝ := fun h r => condProb st.μ H h {ω' | R ω' = r}
  have hf_lt_meas : ∀ h, Measurable (f_lt h) := by
    intro h
    refine Monotone.measurable (fun x y hxy => ?_)
    unfold f_lt condProb
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    exact measure_mono (fun ω' (hω' : R ω' < x) => lt_of_lt_of_le hω' hxy)
  have hf_le_meas : ∀ h, Measurable (fun r => condProb st.μ H h {ω' | R ω' ≤ r}) := by
    intro h
    refine Monotone.measurable (fun x y hxy => ?_)
    unfold condProb
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    exact measure_mono (fun ω' (hω' : R ω' ≤ x) => le_trans hω' hxy)
  have hf_eq_eq : ∀ h r, f_eq h r =
      condProb st.μ H h {ω' | R ω' ≤ r} - condProb st.μ H h {ω' | R ω' < r} := by
    intro h r
    unfold f_eq condProb
    have hm1 : MeasurableSet {ω' | R ω' < r} := (hinv.meas_value i) measurableSet_Iio
    have hm2 : MeasurableSet {ω' | R ω' = r} := (hinv.meas_value i) (measurableSet_singleton r)
    have hsub : {ω' | R ω' ≤ r} = {ω' | R ω' < r} ∪ {ω' | R ω' = r} := by
      ext ω'; simp [le_iff_lt_or_eq]
    have hdisj : Disjoint {ω' | R ω' < r} {ω' | R ω' = r} := by
      rw [Set.disjoint_left]; intro ω' h1 h2; exact ne_of_lt h1 h2
    have h_add : (ProbabilityTheory.cond st.μ {ω' | H ω' = h}) {ω' | R ω' ≤ r} =
        (ProbabilityTheory.cond st.μ {ω' | H ω' = h}) {ω' | R ω' < r} +
        (ProbabilityTheory.cond st.μ {ω' | H ω' = h}) {ω' | R ω' = r} := by
      rw [hsub, measure_union hdisj hm2]
    haveI : IsZeroOrProbabilityMeasure (ProbabilityTheory.cond st.μ {ω' | H ω' = h}) :=
      inferInstance
    rw [h_add, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  have hf_eq_meas : ∀ h, Measurable (f_eq h) := by
    intro h
    have heq : f_eq h = fun r => condProb st.μ H h {ω' | R ω' ≤ r} - f_lt h r :=
      funext (hf_eq_eq h)
    rw [heq]
    exact (hf_le_meas h).sub (hf_lt_meas h)
  have h1 : Measurable (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
      f_lt (H p.1) (R p.1)) :=
    measurable_of_countable_discrete hf_lt_meas ((hinv.meas_record i).comp measurable_fst)
      ((hinv.meas_value i).comp measurable_fst)
  have h2 : Measurable (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
      f_eq (H p.1) (R p.1)) :=
    measurable_of_countable_discrete hf_eq_meas ((hinv.meas_record i).comp measurable_fst)
      ((hinv.meas_value i).comp measurable_fst)
  have hξ : Measurable (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) => p.2.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  exact h1.add (hξ.mul h2)

lemma measurable_alg1EntryBit {n : ℕ} (st : SelectionState n) (hinv : StateInvariant st)
    (act : SelectionAction n) (i : Option (Fin n)) :
    @Measurable (st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ))) Bool
      (@Prod.instMeasurableSpace _ _ st.instMeasurableSpace inferInstance) inferInstance
      (fun p => alg1EntryBit st act p.1 p.2.1 p.2.2 i) := by
  classical
  letI := st.instMeasurableSpace
  unfold alg1EntryBit
  by_cases hd : 0 < act.d i
  · simp only [hd, ↓reduceIte]
    have hU : Measurable (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
        st.condQuantile i p.1 (p.2.1 i)) := measurable_condQuantile st hinv i
    have hord : Measurable (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
        st.order p.1) := hinv.meas_order.comp measurable_fst
    have hderiv : Measurable (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
        deriv (act.Z i (st.order p.1)) (st.condQuantile i p.1 (p.2.1 i))) :=
      measurable_of_countable_discrete (fun π => measurable_deriv (act.Z i π)) hord hU
    have hy : Measurable (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
        alg1PredMass act.d (st.order p.1) i + act.d i) :=
      measurable_from_discrete (fun π => alg1PredMass act.d π i + act.d i) hord
    have hζ : Measurable (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
        p.2.2 i) := (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
    have hcond : MeasurableSet {p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) |
        p.2.2 i < deriv (act.Z i (st.order p.1)) (st.condQuantile i p.1 (p.2.1 i)) /
          (alg1PredMass act.d (st.order p.1) i + act.d i)} :=
      measurableSet_lt hζ (hderiv.div hy)
    exact Measurable.ite hcond measurable_const measurable_const
  · simp only [hd, ↓reduceIte]
    exact measurable_const

lemma measurable_alg1Winner {n : ℕ} (st : SelectionState n) (hinv : StateInvariant st)
    (act : SelectionAction n) :
    @Measurable (st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ))) (Option (Option (Fin n)))
      (@Prod.instMeasurableSpace _ _ st.instMeasurableSpace inferInstance) ⊤
      (fun p => alg1Winner st act p.1 p.2.1 p.2.2) := by
  letI := st.instMeasurableSpace
  letI : MeasurableSpace (Option (Option (Fin n))) := ⊤
  have hbit : ∀ i, Measurable (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
      alg1EntryBit st act p.1 p.2.1 p.2.2 i) :=
    fun i => measurable_alg1EntryBit st hinv act i
  have hord : Measurable (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
      st.order p.1) := hinv.meas_order.comp measurable_fst
  let evalList : List (Option (Fin n)) →
      (Option (Fin n) → Bool) → Option (Option (Fin n)) :=
    fun L χ => L.foldl (fun cur i => if χ i then some i else cur) none
  have heval_meas : ∀ L : List (Option (Fin n)),
      Measurable (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
        evalList L (fun i => alg1EntryBit st act p.1 p.2.1 p.2.2 i)) := by
    intro L
    suffices h : ∀ (init : Option (Option (Fin n))),
        Measurable (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
          L.foldl (fun cur i => if alg1EntryBit st act p.1 p.2.1 p.2.2 i then some i else cur) init) from
      h none
    induction L with
    | nil => intro init; exact measurable_const
    | cons a as ih =>
      intro init
      dsimp only [List.foldl_cons]
      have hite : (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
          List.foldl (fun cur i => if alg1EntryBit st act p.1 p.2.1 p.2.2 i then some i else cur)
            (if alg1EntryBit st act p.1 p.2.1 p.2.2 a then some a else init) as) =
          (fun p => if alg1EntryBit st act p.1 p.2.1 p.2.2 a then
            List.foldl (fun cur i => if alg1EntryBit st act p.1 p.2.1 p.2.2 i then some i else cur) (some a) as
            else List.foldl (fun cur i => if alg1EntryBit st act p.1 p.2.1 p.2.2 i then some i else cur) init as) := by
        ext p; by_cases ha : alg1EntryBit st act p.1 p.2.1 p.2.2 a = true <;> simp [ha]
      rw [hite]
      exact Measurable.ite ((hbit a) (measurableSet_singleton true)) (ih (some a)) (ih init)
  have heq : (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
      alg1Winner st act p.1 p.2.1 p.2.2) =
      fun p => evalList (st.order p.1).scanOrder (fun i => alg1EntryBit st act p.1 p.2.1 p.2.2 i) := by
    ext p; rfl
  rw [heq]
  -- Split by finite values of `st.order p.1`
  intro S _
  have huniv : (fun p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
      evalList (st.order p.1).scanOrder (fun i => alg1EntryBit st act p.1 p.2.1 p.2.2 i)) ⁻¹' S =
      ⋃ π : PermanentOrder (Option (Fin n)),
        ({p | st.order p.1 = π} ∩
          (fun p => evalList π.scanOrder (fun i => alg1EntryBit st act p.1 p.2.1 p.2.2 i)) ⁻¹' S) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro hp; exact ⟨st.order p.1, rfl, hp⟩
    · rintro ⟨π, rfl, hp⟩; exact hp
  rw [huniv]
  refine MeasurableSet.iUnion (fun π => ?_)
  exact (hord (measurableSet_singleton π)).inter ((heval_meas π.scanOrder) (MeasurableSpace.measurableSet_top))

lemma alg1EarlierWinner_nested {n : ℕ} (π : PermanentOrder (Option (Fin n)))
    (J : Option (Option (Fin n))) {i j : Option (Fin n)} (hji : π.precedes j i) :
    alg1EarlierWinner π J j = alg1EarlierWinner π (alg1EarlierWinner π J i) j := by
  unfold alg1EarlierWinner PermanentOrder.precedes at *
  rcases J with _ | u
  · rfl
  · by_cases hui : π.rank u < π.rank i
    · simp [hui]
    · have hnot : ¬ (π.rank u < π.rank j) := by omega
      simp [hui, hnot]

lemma alg1EarlierWinner_eq_some_iff {n : ℕ} (π : PermanentOrder (Option (Fin n)))
    (J : Option (Option (Fin n))) {i j : Option (Fin n)} (hji : π.precedes j i) :
    alg1EarlierWinner π J i = some j ↔ J = some j := by
  unfold alg1EarlierWinner PermanentOrder.precedes at *
  rcases J with _ | u
  · simp
  · by_cases hui : π.rank u < π.rank i
    · simp [hui]
    · simp only [hui, ↓reduceIte, Option.some.injEq, false_iff, reduceCtorEq]
      intro h; subst h; exact hui hji

lemma stateInvariant_step {n : ℕ} {st : SelectionState n} (hinv : StateInvariant st)
    (a : Arrival n) (act : SelectionAction n) :
    StateInvariant (alg1Step st a act) := by
  let st' := alg1Step st a act
  letI := st.instMeasurableSpace
  letI := st'.instMeasurableSpace
  letI : MeasurableSpace (Option (Option (Fin n))) := ⊤
  letI : MeasurableSpace (Option (Fin n) → Option Bool) := ⊤
  have hord_meas : Measurable st'.order := hinv.meas_order.comp measurable_fst
  have hwin_meas : Measurable (fun p : st'.Ω => alg1Winner st act p.1 p.2.1 p.2.2) :=
    measurable_alg1Winner st hinv act
  have hbit_meas : ∀ j, Measurable (fun p : st'.Ω => alg1EntryBit st act p.1 p.2.1 p.2.2 j) :=
    fun j => measurable_alg1EntryBit st hinv act j
  refine ⟨?_, hord_meas, ?_, ?_, ?_⟩
  · intro p i
    exact hinv.order_eq p.1 i
  · intro i
    -- `st'.record p i` is measurable since `(st.record p.1 i)` and the appended step are measurable
    have hprev : Measurable (fun p : st'.Ω => st.record p.1 i) :=
      (hinv.meas_record i).comp measurable_fst
    have heb : Measurable (fun p : st'.Ω =>
        alg1EntryBefore (st.order p.1) (alg1EntryBit st act p.1 p.2.1 p.2.2) i) := by
      intro S _
      have huniv : (fun p : st'.Ω =>
          alg1EntryBefore (st.order p.1) (alg1EntryBit st act p.1 p.2.1 p.2.2) i) ⁻¹' S =
          ⋃ (π : PermanentOrder (Option (Fin n))) (χ : Option (Fin n) → Bool)
            (_ : alg1EntryBefore π χ i ∈ S),
            {p : st'.Ω | st.order p.1 = π} ∩
              ⋂ k : Option (Fin n), {p : st'.Ω | alg1EntryBit st act p.1 p.2.1 p.2.2 k = χ k} := by
        ext p
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
          Set.mem_setOf_eq]
        constructor
        · intro hp
          exact ⟨st.order p.1, fun k => alg1EntryBit st act p.1 p.2.1 p.2.2 k, hp, rfl, fun _ => rfl⟩
        · rintro ⟨π, χ, hmem, hπ, hχ⟩
          have hχeq : alg1EntryBit st act p.1 p.2.1 p.2.2 = χ := funext hχ
          rw [hπ, hχeq]
          exact hmem
      rw [huniv]
      refine MeasurableSet.iUnion fun π => MeasurableSet.iUnion fun χ =>
        MeasurableSet.iUnion fun _ => ?_
      exact (hord_meas (measurableSet_singleton π)).inter
        (MeasurableSet.iInter fun k => (hbit_meas k) (measurableSet_singleton (χ k)))
    have hew : Measurable (fun p : st'.Ω =>
        alg1EarlierWinner (st.order p.1) (alg1Winner st act p.1 p.2.1 p.2.2) i) := by
      refine measurable_of_countable_discrete
        (fun π => measurable_from_discrete (fun J => alg1EarlierWinner π J i) measurable_id)
        hord_meas hwin_meas
    -- Combine into `st'.record · i`
    have hrec_comb : (fun p : st'.Ω => st'.record p i) =
        fun p => ⟨(st.record p.1 i).order,
          (st.record p.1 i).steps ++
            [⟨alg1EntryBefore (st.order p.1) (alg1EntryBit st act p.1 p.2.1 p.2.2) i,
              alg1EarlierWinner (st.order p.1) (alg1Winner st act p.1 p.2.1 p.2.2) i⟩]⟩ := rfl
    rw [hrec_comb]
    intro S _
    have huniv : (fun p : st'.Ω => (⟨(st.record p.1 i).order,
          (st.record p.1 i).steps ++
            [⟨alg1EntryBefore (st.order p.1) (alg1EntryBit st act p.1 p.2.1 p.2.2) i,
              alg1EarlierWinner (st.order p.1) (alg1Winner st act p.1 p.2.1 p.2.2) i⟩]⟩ : VertexRecord n)) ⁻¹' S =
        ⋃ (r : VertexRecord n) (eb : Option (Fin n) → Option Bool) (ew : Option (Option (Fin n)))
          (_ : (⟨r.order, r.steps ++ [⟨eb, ew⟩]⟩ : VertexRecord n) ∈ S),
          {p | st.record p.1 i = r} ∩
          {p | alg1EntryBefore (st.order p.1) (alg1EntryBit st act p.1 p.2.1 p.2.2) i = eb} ∩
          {p | alg1EarlierWinner (st.order p.1) (alg1Winner st act p.1 p.2.1 p.2.2) i = ew} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · intro hp
        exact ⟨st.record p.1 i, _, _, hp, ⟨rfl, rfl⟩, rfl⟩
      · rintro ⟨r, eb, ew, hmem, ⟨h1, h2⟩, h3⟩
        rw [h1, h2, h3]
        exact hmem
    rw [huniv]
    refine MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun eb =>
      MeasurableSet.iUnion fun ew => MeasurableSet.iUnion fun _ => ?_
    exact ((hprev (measurableSet_singleton r)).inter (heb (measurableSet_singleton eb))).inter
      (hew (measurableSet_singleton ew))
  · intro i
    have hval_prev : Measurable (fun p : st'.Ω => st.value p.1 i) :=
      (hinv.meas_value i).comp measurable_fst
    exact Measurable.ite (hwin_meas (measurableSet_singleton (some i)))
      (hval_prev.max measurable_const) hval_prev
  · intro i j
    rcases hinv.nested i j with ⟨⟨f_prev, hf_prev⟩, ⟨g_prev, hg_prev⟩⟩
    constructor
    · refine ⟨fun r' =>
          let π := r'.order
          let r : VertexRecord n := ⟨π, r'.steps.dropLast⟩
          let prev := f_prev r
          match r'.steps.getLast? with
          | none => prev
          | some s =>
            ⟨prev.order, prev.steps ++
              [⟨fun k => if π.rank k < π.rank j then s.entryBefore k else none,
                alg1EarlierWinner π s.earlierWinner j⟩]⟩, ?_⟩
      intro p hp
      have hp' : (st.order p.1).precedes j i := hp
      have hrec_j : st.record p.1 j = f_prev (st.record p.1 i) := hf_prev p.1 hp'
      have hord_i : (st.record p.1 i).order = st.order p.1 := hinv.order_eq p.1 i
      change (⟨(st.record p.1 j).order,
          (st.record p.1 j).steps ++
            [⟨alg1EntryBefore (st.order p.1) (alg1EntryBit st act p.1 p.2.1 p.2.2) j,
              alg1EarlierWinner (st.order p.1) (alg1Winner st act p.1 p.2.1 p.2.2) j⟩]⟩ : VertexRecord n) = _
      dsimp only [st', alg1Step]
      have h_dl : ∀ (xs : List (StepRecord n)) (x : StepRecord n), (xs ++ [x]).dropLast = xs := by
        intro xs x
        induction xs with
        | nil => rfl
        | cons hd tl ih =>
          cases tl with
          | nil => rfl
          | cons hd2 tl2 =>
            change hd :: ((hd2 :: tl2) ++ [x]).dropLast = hd :: hd2 :: tl2
            exact congrArg (hd :: ·) ih
      have h_gl : ∀ (xs : List (StepRecord n)) (x : StepRecord n), (xs ++ [x]).getLast? = some x :=
        fun xs x => by rw [List.getLast?_eq_some_getLast (by simp), List.getLast_append_singleton]
      rw [h_dl, h_gl, hinv.order_eq p.1 i]
      have hr_eq : (⟨st.order p.1, (st.record p.1 i).steps⟩ : VertexRecord n) = st.record p.1 i := by
        have hord := hinv.order_eq p.1 i
        cases hri : st.record p.1 i
        rw [hri] at hord
        exact congrArg (VertexRecord.mk · _) hord.symm
      rw [hr_eq, ← hrec_j]
      congr 1
      congr 1
      congr 1
      congr 1
      · funext k
        unfold alg1EntryBefore
        by_cases hkj : (st.order p.1).rank k < (st.order p.1).rank j
        · have hki : (st.order p.1).rank k < (st.order p.1).rank i := lt_trans hkj hp'
          simp [hkj, hki]
        · simp [hkj]
      · exact alg1EarlierWinner_nested (st.order p.1) (alg1Winner st act p.1 p.2.1 p.2.2) hp'
    · refine ⟨fun r' =>
          let r : VertexRecord n := ⟨r'.order, r'.steps.dropLast⟩
          let ew := match r'.steps.getLast? with | none => none | some s => s.earlierWinner
          if ew = some j then max (g_prev r) (vertexWeight a j) else g_prev r, ?_⟩
      intro p hp
      have hp' : (st.order p.1).precedes j i := hp
      have hval_j : st.value p.1 j = g_prev (st.record p.1 i) := hg_prev p.1 hp'
      have hr_eq : (⟨(st.record p.1 i).order, (st.record p.1 i).steps⟩ : VertexRecord n) = st.record p.1 i := by
        cases st.record p.1 i; rfl
      change (if alg1Winner st act p.1 p.2.1 p.2.2 = some j
        then max (st.value p.1 j) (vertexWeight a j) else st.value p.1 j) = _
      dsimp only [st', alg1Step]
      have h_dl : ∀ (xs : List (StepRecord n)) (x : StepRecord n), (xs ++ [x]).dropLast = xs := by
        intro xs x
        induction xs with
        | nil => rfl
        | cons hd tl ih =>
          cases tl with
          | nil => rfl
          | cons hd2 tl2 =>
            change hd :: ((hd2 :: tl2) ++ [x]).dropLast = hd :: hd2 :: tl2
            exact congrArg (hd :: ·) ih
      have h_gl : ∀ (xs : List (StepRecord n)) (x : StepRecord n), (xs ++ [x]).getLast? = some x :=
        fun xs x => by rw [List.getLast?_eq_some_getLast (by simp), List.getLast_append_singleton]
      rw [h_dl, h_gl, hr_eq, ← hval_j]
      dsimp only
      simp only [alg1EarlierWinner_eq_some_iff (st.order p.1) (alg1Winner st act p.1 p.2.1 p.2.2) hp']

lemma stateInvariant_run (n : ℕ) (history : List (Arrival n × SelectionAction n)) :
    StateInvariant (alg1Run n history) := by
  unfold alg1Run
  induction history using List.reverseRecOn with
  | nil => exact stateInvariant_init n
  | append_singleton hs a_act ih =>
    rw [List.foldl_concat]
    exact stateInvariant_step ih a_act.1 a_act.2

end Proof_lem_4_2_Race2
end UL
