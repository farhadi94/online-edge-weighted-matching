import UL.Stmt.clm_dominant_vertex
import UL.Stmt.rem_4_3
import UL.Stmt.lem_5_1
import UL.Stmt.rem_5_5
import UL.Stmt.lem_7_1
import UL.Stmt.clm_special_lists_majorize
import UL.Stmt.clm_e1
import UL.Stmt.clm_terminal_comparison
import UL.Proof.clm_v1.H1
import UL.Proof.clm_v1.H2
set_option autoImplicit false

/-!
Proof of `clm_dominant_vertex` (Claude helper 1).

Plan.
* Uniqueness, `δ t ≤ 1` and `∑ u ≥ 1` are elementary.
* Validity of every averaged control and the marked terminal tests come from
  `clm_terminal_comparison` (part 3) with Bool-indexed chord weights `(1 - x/W, x/W)`.
* The four tests at `b = δ d_k` for the chord control on an arbitrary instance are obtained
  from `(E1)` applied, on the *same* vertex set, to the profiles that put the whole rival mass
  `W` on a single vertex `j`; averaging these tests with weights `d_j / W` and using the
  convexity of the costs in the posterior term ("perspective" inequality) gives the chord test.
* The unmarked terminal test scales in `b`; Remark 5.5 fills the triangle.
-/

namespace UL

namespace Proof_clm_dominant_vertex_Claude1

open MeasureTheory

/-! ### 1. Validity of the concrete cost table (as in the proof of `clm_v1`) -/

private lemma evalAtKnot_valid (τ : Fin 4) (e : Fin 2) (j : Fin 12) :
    (0 ≤ paperCostTable.a j ∧ paperCostTable.a j ≤ 1) ∧
    (∀ v ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ paperCostTable.a j * v ∧
      paperCostTable.a j * v ≤ paperCostTable.evalAtKnot τ e j v ∧
      paperCostTable.evalAtKnot τ e j v ≤ 1) ∧
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun v => paperCostTable.evalAtKnot τ e j v) ∧
    (∀ ⦃v v' : ℝ⦄, 0 ≤ v → v ≤ v' → v' ≤ 1 →
      0 ≤ paperCostTable.evalAtKnot τ e j v' - paperCostTable.evalAtKnot τ e j v ∧
        paperCostTable.evalAtKnot τ e j v' - paperCostTable.evalAtKnot τ e j v ≤ v' - v) := by
  have ha := Proof_clm_v1.paperCostTable_a_bounds j
  refine ⟨ha, fun v hv => ?_, ?_, fun v v' hv0 hvv' hv'1 => ?_⟩
  · exact Proof_clm_v1.meshInterp_bounds_of_discrete (Proof_clm_v1.knotFn τ e j)
      (paperCostTable.a j) ha.1 (Proof_clm_v1.knotFn_low τ e j)
      (Proof_clm_v1.knotFn_up τ e j) hv.1 hv.2
  · exact Proof_clm_v1.meshInterp_convexOn_of_convex (Proof_clm_v1.knotFn τ e j)
      (Proof_clm_v1.knotFn_convex τ e j)
  · exact Proof_clm_v1.meshInterp_slopes_of_convex (Proof_clm_v1.knotFn τ e j)
      (Proof_clm_v1.knotFn_slope_nonneg τ e j) (Proof_clm_v1.knotFn_slope_le_one τ e j)
      (Proof_clm_v1.knotFn_convex τ e j) hv0 hvv' hv'1

private lemma eval_valid_at_q (τ : Fin 4) (e : Fin 2) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) maxExposure) :
    (0 ≤ paperCostTable.evalBaseline q ∧ paperCostTable.evalBaseline q ≤ 1) ∧
    (∀ v ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ paperCostTable.evalBaseline q * v ∧
      paperCostTable.evalBaseline q * v ≤ paperCostTable.eval τ e q v ∧
      paperCostTable.eval τ e q v ≤ 1) ∧
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun v => paperCostTable.eval τ e q v) ∧
    (∀ v v' : ℝ, 0 ≤ v → v ≤ v' → v' ≤ 1 →
      0 ≤ paperCostTable.eval τ e q v' - paperCostTable.eval τ e q v ∧
        paperCostTable.eval τ e q v' - paperCostTable.eval τ e q v ≤ v' - v) := by
  rcases Proof_clm_v1.exposureInterp_cases Proof_clm_v1.exposureKnot_strictMono
      Proof_clm_v1.exposureKnot_zero Proof_clm_v1.exposureKnot_last hq with
    ⟨_, hfun⟩ | ⟨_, hfun⟩ | ⟨j, t, ht0, ht1, hfun⟩
  · have hbase : paperCostTable.evalBaseline q = paperCostTable.a 0 := hfun paperCostTable.a
    have heval : ∀ v, paperCostTable.eval τ e q v = paperCostTable.evalAtKnot τ e 0 v :=
      fun v => hfun _
    simp only [hbase, heval]
    obtain ⟨ha, hb, hc, hs⟩ := evalAtKnot_valid τ e 0
    exact ⟨ha, hb, hc, fun v v' => @hs v v'⟩
  · have hbase : paperCostTable.evalBaseline q = paperCostTable.a 11 := hfun paperCostTable.a
    have heval : ∀ v, paperCostTable.eval τ e q v = paperCostTable.evalAtKnot τ e 11 v :=
      fun v => hfun _
    simp only [hbase, heval]
    obtain ⟨ha, hb, hc, hs⟩ := evalAtKnot_valid τ e 11
    exact ⟨ha, hb, hc, fun v v' => @hs v v'⟩
  · have hbase : paperCostTable.evalBaseline q =
        (1 - t) * paperCostTable.a j.castSucc + t * paperCostTable.a j.succ := hfun paperCostTable.a
    have heval : ∀ v, paperCostTable.eval τ e q v =
        (1 - t) * paperCostTable.evalAtKnot τ e j.castSucc v +
          t * paperCostTable.evalAtKnot τ e j.succ v := fun v => hfun _
    simp only [hbase, heval]
    obtain ⟨ha0, hb0, hc0, hs0⟩ := evalAtKnot_valid τ e j.castSucc
    obtain ⟨ha1, hb1, hc1, hs1⟩ := evalAtKnot_valid τ e j.succ
    obtain ⟨ha, hb, hc, hs⟩ :=
      Proof_clm_v1.qInterp_preserves_def52 ht0 ht1 ha0 ha1 hb0 hb1 hc0 hc1 hs0 hs1
    dsimp only at hb
    exact ⟨ha, hb, hc, fun v v' => @hs v v'⟩

private lemma paperCostTable_valid : paperCostTable.Valid := by
  unfold CostTable.Valid
  refine ⟨fun τ e => Proof_clm_v1.paperCostTable_F_zero τ e, fun q hq => ?_, fun τ e q hq => ?_⟩
  · exact (eval_valid_at_q 0 0 hq).1
  · exact (eval_valid_at_q τ e hq).2

private lemma exposureCap_eq_maxExposure : exposureCap = maxExposure := by
  norm_num [exposureCap, maxExposure, maxExposureQ, exposureKnotsQ]

private lemma sec7M_eq : sec7M = 66 / 100 := by norm_num [sec7M, sec7MQ]

private lemma sec7Delta_eq : sec7Delta = 49 / 100 := by norm_num [sec7Delta, sec7DeltaQ]

/-! ### 2. Mesh points and basic controls -/

private lemma meshN_pos : (0 : ℝ) < (meshN : ℝ) := by norm_num [meshN]

private lemma meshPoint_strictMono : StrictMono meshPoint := fun _ _ h =>
  div_lt_div_of_pos_right (Nat.cast_lt.mpr h) meshN_pos

private lemma meshPoint_mem_Icc {k : ℕ} (hk : k ≤ meshN) :
    meshPoint k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold meshPoint
  refine ⟨by positivity, ?_⟩
  rw [div_le_one meshN_pos]
  exact_mod_cast hk

private lemma mem_meshPoints_mem_Icc {v : ℝ} (hv : v ∈ meshPoints) :
    v ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hv with ⟨k, hk, rfl⟩
  exact meshPoint_mem_Icc hk

private lemma one_sub_mem_meshPoints {v : ℝ} (hv : v ∈ meshPoints) :
    1 - v ∈ meshPoints := by
  rcases hv with ⟨k, hk, rfl⟩
  refine ⟨meshN - k, Nat.sub_le _ _, ?_⟩
  unfold meshPoint
  rw [Nat.cast_sub hk]
  field_simp [meshN_pos.ne']

private lemma meshInterp_meshPoint (f : ℕ → ℝ) {k : ℕ} (hk : k ≤ meshN) :
    meshInterp f (meshPoint k) = f k := by
  unfold meshInterp
  have hkmem : k ∈ Finset.range (meshN + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hval : (meshN : ℝ) * meshPoint k = (k : ℝ) := by
    unfold meshPoint
    field_simp [meshN_pos.ne']
  rw [Finset.sum_eq_single k]
  · simp [hval]
  · intro j _ hjk
    have habs : 1 ≤ |((k : ℝ) - (j : ℝ))| := by
      rcases Nat.lt_or_gt_of_ne hjk with hlt | hgt
      · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        exact (show 1 ≤ (k : ℝ) - (j : ℝ) by linarith).trans (le_abs_self _)
      · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
        exact (show 1 ≤ -((k : ℝ) - (j : ℝ)) by linarith).trans (neg_le_abs _)
    rw [hval, max_eq_left (sub_nonpos.mpr habs), mul_zero]
  · intro hnot
    exact absurd hkmem hnot

private lemma basicControl_mesh {t x r : ℝ} (hr : r ∈ meshPoints) :
    basicControl t x r = t * r + min (t * (1 - r)) (x * r) := by
  obtain ⟨m, hm, rfl⟩ := hr
  unfold basicControl smoothedControl
  rw [meshInterp_meshPoint _ hm]
  unfold smoothedControlBreakpoint
  rw [if_pos rfl, sub_sub_cancel]

/-! ### 3. Measure-theoretic infrastructure (finite-valued integrands, mesh laws) -/

private lemma isProb_uniformUnitMeasure : IsProbabilityMeasure uniformUnitMeasure := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_ <;>
    simp [Real.volume_Icc]

private lemma isProb_keyMeasure (V : Type*) [Fintype V] : IsProbabilityMeasure (keyMeasure V) := by
  haveI := isProb_uniformUnitMeasure
  unfold keyMeasure
  infer_instance

private lemma isProb_keyMeasureWithPhantom (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasureWithPhantom V) := by
  haveI := isProb_uniformUnitMeasure
  haveI := isProb_keyMeasure V
  unfold keyMeasureWithPhantom
  infer_instance

private lemma strictMono_fin_id_le {m : ℕ} {g : Fin m → Fin m} (hg : StrictMono g) :
    ∀ k : Fin m, k ≤ g k := by
  rintro ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk)) (hg (Nat.lt_succ_self k)))

private lemma equiv_fin_eq_of_lt_iff {V : Type*} {m : ℕ} (r₁ r₂ : V ≃ Fin m)
    (h : ∀ j i : V, r₁ j < r₁ i → r₂ j < r₂ i) : r₁ = r₂ := by
  let g : Fin m ≃ Fin m := r₁.symm.trans r₂
  have hg : StrictMono g := fun a b hab =>
    h (r₁.symm a) (r₁.symm b) (by simpa using hab)
  have hgs : StrictMono g.symm := fun a b hab => by
    by_contra hle
    exact not_lt_of_ge (by simpa using hg.monotone (le_of_not_gt hle)) hab
  ext v
  have h1 := strictMono_fin_id_le hg (r₁ v)
  have h2 := strictMono_fin_id_le hgs (g (r₁ v))
  simp only [Equiv.symm_apply_apply] at h2
  simpa [g] using congrArg Fin.val (le_antisymm h1 h2)

private lemma permanentOrderOfKeys_rank_lt_iff {V : Type*} [Fintype V]
    (θ : V → ℝ) (j i : V) :
    (permanentOrderOfKeys θ).rank j < (permanentOrderOfKeys θ).rank i ↔
      θ j < θ i ∨ (θ j = θ i ∧ Fintype.equivFin V j < Fintype.equivFin V i) := by
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let f : V → Lex (ℝ × Fin (Fintype.card V)) := fun v => toLex (θ v, e₀ v)
  let h_inj : Function.Injective f := fun a b hab =>
    e₀.injective (Prod.ext_iff.mp (ofLex.injective hab)).2
  letI : LinearOrder V := LinearOrder.lift' f h_inj
  let iso : Fin (Fintype.card V) ≃o V := monoEquivOfFin V rfl
  change iso.symm j < iso.symm i ↔ _
  rw [iso.symm.lt_iff_lt]
  exact Prod.Lex.lt_iff

private lemma measurable_keyClassOfKey : Measurable keyClassOfKey := by
  unfold keyClassOfKey
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const

private lemma measurable_permanentOrderOfKeys {V : Type*} [Fintype V] :
    Measurable (permanentOrderOfKeys (V := V)) := by
  refine measurable_to_countable' fun π => ?_
  have hset : permanentOrderOfKeys ⁻¹' {π} =
      (⋂ i : V, {θ : V → ℝ | keyClassOfKey (θ i) = π.keyClass i}) ∩
      (⋂ j : V, ⋂ i : V,
        if π.rank j < π.rank i then
          {θ : V → ℝ | θ j < θ i ∨
            (θ j = θ i ∧ Fintype.equivFin V j < Fintype.equivFin V i)}
        else Set.univ) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_setOf_eq]
    constructor
    · intro h
      refine ⟨fun i => by rw [← h]; rfl, fun j i => ?_⟩
      split_ifs with hji
      · exact (permanentOrderOfKeys_rank_lt_iff θ j i).mp (by rwa [h])
      · trivial
    · rintro ⟨hkc, hord⟩
      have hrk : (permanentOrderOfKeys θ).rank = π.rank := by
        symm
        refine equiv_fin_eq_of_lt_iff π.rank (permanentOrderOfKeys θ).rank fun j i hji => ?_
        have := hord j i
        rw [if_pos hji] at this
        exact (permanentOrderOfKeys_rank_lt_iff θ j i).mpr this
      exact (PermanentOrder.equivSubtype V).injective (Subtype.ext (Prod.ext hrk (funext hkc)))
  rw [hset]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i =>
      (measurable_keyClassOfKey.comp (measurable_pi_apply i)) (MeasurableSet.singleton _))
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun i => ?_)
  split_ifs
  · refine MeasurableSet.union (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)) ?_
    change MeasurableSet {θ : V → ℝ | θ j = θ i ∧ Fintype.equivFin V j < Fintype.equivFin V i}
    by_cases hlt : Fintype.equivFin V j < Fintype.equivFin V i
    · have heq : {θ : V → ℝ | θ j = θ i ∧ Fintype.equivFin V j < Fintype.equivFin V i} =
          {θ : V → ℝ | θ j = θ i} := by ext θ; simp [hlt]
      rw [heq]
      exact measurableSet_eq_fun (f := fun θ : V → ℝ => θ j) (g := fun θ : V → ℝ => θ i)
        (measurable_pi_apply j) (measurable_pi_apply i)
    · have heq : {θ : V → ℝ | θ j = θ i ∧ Fintype.equivFin V j < Fintype.equivFin V i} = ∅ := by
        ext θ; simp [hlt]
      rw [heq]
      exact MeasurableSet.empty
  · exact MeasurableSet.univ

private lemma measurable_extendKeysWithPhantom {V : Type*} :
    Measurable (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) := by
  refine measurable_pi_lambda _ fun x => ?_
  cases x with
  | base v => exact (measurable_pi_apply v).comp measurable_fst
  | phantom => exact measurable_snd

private lemma measurable_extendedPermanentOrder {V : Type*} [Fintype V] :
    Measurable (fun p : (V → ℝ) × ℝ => extendedPermanentOrder p.1 p.2) :=
  measurable_permanentOrderOfKeys.comp measurable_extendKeysWithPhantom

private lemma measurable_rivalIndicator {V : Type*} [Fintype V] [DecidableEq V]
    (B : WithPhantom V) (k : V) :
    Measurable (fun p : (V → ℝ) × ℝ =>
      rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B k) := by
  cases B with
  | base j =>
    have hfun : (fun p : (V → ℝ) × ℝ =>
        rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 (.base j) k) =
        (fun π : PermanentOrder V => rivalIndicatorWithPhantom π (fun _ => 0) 0 (.base j) k) ∘
          (fun p : (V → ℝ) × ℝ => permanentOrderOfKeys p.1) := rfl
    rw [hfun]
    exact (measurable_of_countable _).comp (measurable_permanentOrderOfKeys.comp measurable_fst)
  | phantom =>
    unfold rivalIndicatorWithPhantom rivalPrecedes
    exact Measurable.ite
      (measurableSet_lt measurable_snd ((measurable_pi_apply k).comp measurable_fst))
      measurable_const measurable_const

private lemma eq_finset_indicator_sum {Ω α : Type*} [Fintype α] [DecidableEq α]
    (f : Ω → α) (h : α → ℝ) :
    (fun x => h (f x)) = fun x => ∑ a : α, Set.indicator (f ⁻¹' {a}) (fun _ => h a) x := by
  ext x
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro a _ hax
    simp [Set.indicator_of_notMem, hax.symm]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private lemma integrable_comp_finite {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype α] [DecidableEq α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → α} (hf : Measurable f) (h : α → ℝ) :
    Integrable (fun x => h (f x)) μ := by
  rw [eq_finset_indicator_sum f h]
  exact integrable_finset_sum _ fun a _ =>
    (integrable_const _).indicator (hf (measurableSet_singleton a))

/-- Every integrand of the law test values is a function of the base order, the extended order
and one rival bit, hence integrable. -/
private lemma integrable_phi {V : Type*} [Fintype V] [DecidableEq V] (B : WithPhantom V) (k : V)
    (h : PermanentOrder V → PermanentOrder (WithPhantom V) → Fin 2 → ℝ) :
    Integrable (fun p : (V → ℝ) × ℝ =>
      h (permanentOrderOfKeys p.1) (extendedPermanentOrder p.1 p.2)
        (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B k))
      (keyMeasureWithPhantom V) := by
  haveI := isProb_keyMeasureWithPhantom V
  have hm : Measurable (fun p : (V → ℝ) × ℝ =>
      (permanentOrderOfKeys p.1, extendedPermanentOrder p.1 p.2,
        rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B k)) :=
    (measurable_permanentOrderOfKeys.comp measurable_fst).prodMk
      (measurable_extendedPermanentOrder.prodMk (measurable_rivalIndicator B k))
  exact integrable_comp_finite hm (fun x => h x.1 x.2.1 x.2.2)

private lemma ae_eq_mesh_indicator_sum {μ : Measure ℝ} (hμ : IsMeshLaw μ) (f : ℝ → ℝ) :
    f =ᵐ[μ] fun v =>
      ∑ k ∈ Finset.range (meshN + 1), Set.indicator {meshPoint k} (fun _ => f (meshPoint k)) v := by
  filter_upwards [hμ.2] with v hv
  rcases hv with ⟨k, hk, rfl⟩
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have hne : meshPoint k ≠ meshPoint j := fun h => hjk (meshPoint_strictMono.injective h).symm
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot

private lemma integrable_of_isMeshLaw {μ : Measure ℝ} (hμ : IsMeshLaw μ) (f : ℝ → ℝ) :
    Integrable f μ := by
  haveI : IsProbabilityMeasure μ := hμ.1
  refine (integrable_finset_sum _ fun k _ =>
    (integrable_const _).indicator (measurableSet_singleton _)).congr
    (ae_eq_mesh_indicator_sum hμ f).symm

private lemma integral_wsum {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    (c : ι → ℝ) (f : ι → α → ℝ) (hf : ∀ j ∈ s, Integrable (f j) μ) :
    ∫ a, ∑ j ∈ s, c j * f j a ∂μ = ∑ j ∈ s, c j * ∫ a, f j a ∂μ := by
  rw [integral_finset_sum s (fun j hj => (hf j hj).const_mul (c j))]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul (c j) (f j)

/-! ### 4. Elementary facts about profiles -/

private lemma le_one_of_simplex {V : Type*} [Fintype V] {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V)
    (k : V) : d k ≤ 1 := by
  have := Finset.single_le_sum (fun j _ => hd.1 j) (Finset.mem_univ k)
  linarith [hd.2]

private lemma sum_erase_eq {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℝ}
    (hd : d ∈ stdSimplex ℝ V) (k : V) : ∑ j ∈ Finset.univ.erase k, d j = 1 - d k := by
  have := Finset.add_sum_erase Finset.univ d (Finset.mem_univ k)
  linarith [hd.2]

private lemma predecessorMass_bounds {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℝ}
    (hd : d ∈ stdSimplex ℝ V) (k : V) (π : PermanentOrder V) :
    0 ≤ predecessorMass d π.precedes k ∧ predecessorMass d π.precedes k ≤ 1 - d k := by
  unfold predecessorMass
  constructor
  · exact Finset.sum_nonneg fun j _ => by split_ifs <;> first | exact hd.1 j | exact le_rfl
  · rw [← sum_erase_eq hd k]
    exact Finset.sum_le_sum fun j _ => by split_ifs <;> first | exact le_rfl | exact hd.1 j

private lemma alg1PredMass_eq {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℝ)
    (π : PermanentOrder V) (k : V) : alg1PredMass d π k = predecessorMass d π.precedes k := by
  unfold alg1PredMass predecessorMass
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), if_neg (lt_irrefl _), zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : π.rank j < π.rank k
  · rw [if_pos h, if_pos (show π.precedes j k from h)]
  · rw [if_neg h, if_neg (show ¬ π.precedes j k from h)]

private lemma predecessorMass_eq_zero {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℝ}
    {k : V} (hz : ∀ j, j ≠ k → d j = 0) (π : PermanentOrder V) :
    predecessorMass d π.precedes k = 0 := by
  unfold predecessorMass
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [hz j (Finset.mem_erase.1 hj).1]
  split_ifs <;> rfl

/-- All the rival mass of `k` put on the single vertex `j`. -/
private noncomputable def concProfile {V : Type*} [DecidableEq V] (d : V → ℝ) (k j : V) :
    V → ℝ :=
  fun l => if l = k then d k else if l = j then 1 - d k else 0

/-- The basic control of `k` on the profile `concProfile d k j`. -/
private noncomputable def concCtl {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℝ)
    (k j : V) : PermanentOrder V → ℝ → ℝ :=
  fun π => basicControl (d k) (predecessorMass (concProfile d k j) π.precedes k)

private lemma concProfile_self {V : Type*} [DecidableEq V] (d : V → ℝ) (k j : V) :
    concProfile d k j k = d k := by
  simp [concProfile]

private lemma concProfile_simplex {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℝ} {k j : V}
    (hk0 : 0 ≤ d k) (hk1 : d k ≤ 1) (hjk : j ≠ k) : concProfile d k j ∈ stdSimplex ℝ V := by
  refine ⟨fun l => ?_, ?_⟩
  · unfold concProfile
    split_ifs <;> linarith
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      Finset.sum_eq_single_of_mem j (Finset.mem_erase.2 ⟨hjk, Finset.mem_univ j⟩)]
    · simp [concProfile, hjk]
    · intro l hl hlj
      simp [concProfile, (Finset.mem_erase.1 hl).1, hlj]

open Classical in
private lemma predMass_conc {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℝ) {k j : V}
    (hjk : j ≠ k) (π : PermanentOrder V) :
    predecessorMass (concProfile d k j) π.precedes k = if π.precedes j k then 1 - d k else 0 := by
  unfold predecessorMass
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_erase.2 ⟨hjk, Finset.mem_univ j⟩)]
  · by_cases h : π.precedes j k
    · rw [if_pos h, if_pos h]
      simp [concProfile, hjk]
    · rw [if_neg h, if_neg h]
  · intro l hl hlj
    have hlk := (Finset.mem_erase.1 hl).1
    by_cases h : π.precedes l k
    · rw [if_pos h]
      simp [concProfile, hlk, hlj]
    · rw [if_neg h]

open Classical in
private lemma concProfile_rival {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℝ} {k j : V}
    (hW : 1 - d k ≠ 0) (hjk : j ≠ k) :
    (rivalList (concProfile d k j) k).filter (· ≠ 0) =
      (singleRivalMultiset (1 - d k)).filter (· ≠ 0) := by
  have hrhs : (singleRivalMultiset (1 - d k)).filter (· ≠ 0) = {1 - d k} := by
    simp [singleRivalMultiset, singleRivalList, hW]
  rw [hrhs]
  unfold rivalList
  rw [Multiset.filter_map, ← Finset.filter_val]
  have hfin : ((Finset.univ : Finset V).erase k).filter ((· ≠ 0) ∘ concProfile d k j) = {j} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, Function.comp,
      Finset.mem_singleton, and_true]
    constructor
    · rintro ⟨hlk, hne⟩
      by_contra hlj
      exact hne (by simp [concProfile, hlk, hlj])
    · rintro rfl
      exact ⟨hjk, by simpa [concProfile, hjk] using hW⟩
  rw [hfin]
  simp [concProfile, hjk]

open Classical in
private lemma direct_rival {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℝ} {k : V}
    (hW : 1 - d k = 0) (hz : ∀ j, j ≠ k → d j = 0) :
    (rivalList d k).filter (· ≠ 0) = (singleRivalMultiset (1 - d k)).filter (· ≠ 0) := by
  rw [Multiset.filter_eq_nil.2, Multiset.filter_eq_nil.2]
  · intro a ha
    simp only [singleRivalMultiset, singleRivalList, hW, Multiset.coe_singleton,
      Multiset.mem_singleton] at ha
    simp [ha]
  · intro a ha
    unfold rivalList at ha
    obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.1 ha
    have hl' : l ∈ (Finset.univ : Finset V).erase k := hl
    have hlk : l ≠ k := (Finset.mem_erase.1 hl').1
    simp [hz l hlk]

/-! ### 5. Relabelling the vertex set (needed to meet the universes of the hypotheses) -/

private def mapOrder {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (π : PermanentOrder A) :
    PermanentOrder B where
  rank := e.symm.trans (π.rank.trans (finCongr (Fintype.card_congr e)))
  keyClass := fun b => π.keyClass (e.symm b)
  mono := fun {_ _} h => π.mono h

private lemma mapOrder_rank_lt {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    (π : PermanentOrder A) (b₁ b₂ : B) :
    (mapOrder e π).rank b₁ < (mapOrder e π).rank b₂ ↔
      π.rank (e.symm b₁) < π.rank (e.symm b₂) := Iff.rfl

private lemma mapOrder_precedes {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    (π : PermanentOrder A) (b₁ b₂ : B) :
    (mapOrder e π).precedes b₁ b₂ ↔ π.precedes (e.symm b₁) (e.symm b₂) :=
  mapOrder_rank_lt e π b₁ b₂

private lemma mapOrder_keyClass {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    (π : PermanentOrder A) (b : B) : (mapOrder e π).keyClass b = π.keyClass (e.symm b) := rfl

private lemma mapOrder_symm_mapOrder {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    (π : PermanentOrder A) : mapOrder e.symm (mapOrder e π) = π := by
  apply (PermanentOrder.equivSubtype A).injective
  apply Subtype.ext
  apply Prod.ext
  · apply Equiv.ext
    intro a
    apply Fin.ext
    simp [PermanentOrder.equivSubtype, mapOrder]
  · funext a
    simp [PermanentOrder.equivSubtype, mapOrder]

private def eExt {A B : Type*} (e : A ≃ B) : WithPhantom A ≃ WithPhantom B where
  toFun x := match x with
    | .base a => .base (e a)
    | .phantom => .phantom
  invFun y := match y with
    | .base b => .base (e.symm b)
    | .phantom => .phantom
  left_inv x := by cases x <;> simp
  right_inv y := by cases y <;> simp

@[simp] private lemma eExt_base {A B : Type*} (e : A ≃ B) (a : A) :
    eExt e (.base a) = .base (e a) := rfl

@[simp] private lemma eExt_phantom {A B : Type*} (e : A ≃ B) :
    eExt e .phantom = .phantom := rfl

@[simp] private lemma eExt_symm_base {A B : Type*} (e : A ≃ B) (b : B) :
    (eExt e).symm (.base b) = .base (e.symm b) := rfl

@[simp] private lemma eExt_symm_phantom {A B : Type*} (e : A ≃ B) :
    (eExt e).symm .phantom = .phantom := rfl

private lemma extendKeys_comp {A B : Type*} (e : A ≃ B) (θ : A → ℝ) (θph : ℝ) :
    extendKeysWithPhantom (fun b => θ (e.symm b)) θph =
      fun x => extendKeysWithPhantom θ θph ((eExt e).symm x) := by
  funext x
  cases x <;> rfl

private lemma permanentOrderOfKeys_comp {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    {θ : A → ℝ} (hθ : Function.Injective θ) :
    permanentOrderOfKeys (fun b => θ (e.symm b)) = mapOrder e (permanentOrderOfKeys θ) := by
  apply (PermanentOrder.equivSubtype B).injective
  apply Subtype.ext
  apply Prod.ext
  · show (permanentOrderOfKeys (fun b => θ (e.symm b))).rank =
      (mapOrder e (permanentOrderOfKeys θ)).rank
    refine equiv_fin_eq_of_lt_iff _ _ fun b₁ b₂ h => ?_
    have h1 := (permanentOrderOfKeys_rank_lt_iff _ b₁ b₂).1 h
    have hlt : θ (e.symm b₁) < θ (e.symm b₂) := by
      rcases h1 with h1 | ⟨h1, h2⟩
      · exact h1
      · have hb : b₁ = b₂ := e.symm.injective (hθ h1)
        subst hb
        exact absurd h2 (lt_irrefl _)
    rw [mapOrder_rank_lt]
    exact (permanentOrderOfKeys_rank_lt_iff θ _ _).2 (Or.inl hlt)
  · rfl

private lemma extendedPermanentOrder_comp {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    {θ : A → ℝ} {θph : ℝ} (hinj : Function.Injective (extendKeysWithPhantom θ θph)) :
    extendedPermanentOrder (fun b => θ (e.symm b)) θph =
      mapOrder (eExt e) (extendedPermanentOrder θ θph) := by
  unfold extendedPermanentOrder
  rw [extendKeys_comp]
  exact permanentOrderOfKeys_comp (eExt e) hinj

private def keysEquiv {A B : Type*} (e : A ≃ B) : ((A → ℝ) × ℝ) ≃ᵐ ((B → ℝ) × ℝ) where
  toFun p := (fun b => p.1 (e.symm b), p.2)
  invFun p := (fun a => p.1 (e a), p.2)
  left_inv p := Prod.ext (funext fun a => by simp) rfl
  right_inv p := Prod.ext (funext fun b => by simp) rfl
  measurable_toFun :=
    (measurable_pi_lambda _ fun b => (measurable_pi_apply (e.symm b)).comp measurable_fst).prodMk
      measurable_snd
  measurable_invFun :=
    (measurable_pi_lambda _ fun a => (measurable_pi_apply (e a)).comp measurable_fst).prodMk
      measurable_snd

private lemma keysEquiv_apply {A B : Type*} (e : A ≃ B) (p : (A → ℝ) × ℝ) :
    keysEquiv e p = (fun b => p.1 (e.symm b), p.2) := rfl

private lemma noAtoms_uniformUnitMeasure : NoAtoms uniformUnitMeasure := by
  refine ⟨fun a => ?_⟩
  unfold uniformUnitMeasure ProbabilityTheory.cond
  rw [Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton a)]
  have h0 : volume ({a} ∩ Set.Icc (0 : ℝ) 1) = 0 :=
    measure_mono_null Set.inter_subset_left (measure_singleton a)
  simp [h0]

private lemma measurePreserving_extendKeysWithPhantom (V : Type*) [Fintype V] :
    MeasurePreserving (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2)
      (keyMeasureWithPhantom V) (keyMeasure (WithPhantom V)) := by
  haveI := isProb_uniformUnitMeasure
  haveI := isProb_keyMeasure V
  refine ⟨measurable_extendKeysWithPhantom, ?_⟩
  unfold keyMeasure
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply measurable_extendKeysWithPhantom (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun v : V => s (.base v)) ×ˢ s .phantom := by
    ext ⟨θ, θ_ph⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      exact ⟨fun v => h (.base v), h .phantom⟩
    · rintro ⟨h1, h2⟩ x
      cases x with
      | base v => exact h1 v
      | phantom => exact h2
  rw [hpre]
  unfold keyMeasureWithPhantom keyMeasure
  rw [Measure.prod_prod, Measure.pi_pi]
  let e : WithPhantom V ≃ Option V := WithPhantom.equivOption V
  rw [← Fintype.prod_equiv e.symm
      (fun o => uniformUnitMeasure (s (e.symm o)))
      (fun x => uniformUnitMeasure (s x)) (fun _ => rfl),
    Fintype.prod_option, mul_comm]
  rfl

private lemma measurePreserving_pi_precomp_inj {A B : Type*} [Fintype A] [Fintype B]
    {f : A → B} (hf : Function.Injective f) :
    MeasurePreserving (fun θ : B → ℝ => θ ∘ f) (keyMeasure B) (keyMeasure A) := by
  classical
  haveI := isProb_uniformUnitMeasure
  have hm : Measurable (fun θ : B → ℝ => θ ∘ f) :=
    measurable_pi_lambda _ fun a => measurable_pi_apply (f a)
  refine ⟨hm, ?_⟩
  unfold keyMeasure
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let t : B → Set ℝ := fun b => if h : ∃ a : A, f a = b then s h.choose else Set.univ
  have ht_apply : ∀ a : A, t (f a) = s a := by
    intro a
    dsimp [t]
    have hex : ∃ a' : A, f a' = f a := ⟨a, rfl⟩
    rw [dif_pos hex]
    exact congrArg s (hf hex.choose_spec)
  have hpre : (fun θ : B → ℝ => θ ∘ f) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
    constructor
    · intro h b
      dsimp [t]
      split_ifs with hb
      · have h1 := h hb.choose
        have h2 : θ (f hb.choose) = θ b := congrArg θ hb.choose_spec
        exact h2 ▸ h1
      · trivial
    · intro h a
      simpa [ht_apply a] using h (f a)
  rw [hpre, Measure.pi_pi]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.prod_image (fun a₁ _ a₂ _ h => hf h)]
    exact Finset.prod_congr rfl fun a _ => by rw [ht_apply a]
  · intro b _ hb
    dsimp [t]
    have hnot : ¬ ∃ a : A, f a = b :=
      fun ⟨a, ha⟩ => hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
    rw [dif_neg hnot, measure_univ]

private lemma measurePreserving_bool_to_prod :
    MeasurePreserving (fun z : Bool → ℝ => (z false, z true))
      (keyMeasure Bool) (uniformUnitMeasure.prod uniformUnitMeasure) := by
  haveI := isProb_uniformUnitMeasure
  have hm : Measurable (fun z : Bool → ℝ => (z false, z true)) :=
    (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  refine ⟨hm, ?_⟩
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply hm (hs.prod ht)]
  let u : Bool → Set ℝ := fun b => if b then t else s
  have hpre : (fun z : Bool → ℝ => (z false, z true)) ⁻¹' (s ×ˢ t) = Set.univ.pi u := by
    ext z
    simp [u]
  rw [hpre]
  unfold keyMeasure
  rw [Measure.pi_pi]
  simp [u, mul_comm]

private lemma ae_injective_extendKeysWithPhantom (V : Type*) [Fintype V] :
    ∀ᵐ p ∂(keyMeasureWithPhantom V), Function.Injective (extendKeysWithPhantom p.1 p.2) := by
  haveI := isProb_uniformUnitMeasure
  haveI := noAtoms_uniformUnitMeasure
  have hpair_zero :
      (uniformUnitMeasure.prod uniformUnitMeasure) {q : ℝ × ℝ | q.1 = q.2} = 0 := by
    have hm : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [Measure.prod_apply hm]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hm)).mpr ?_
    refine Filter.Eventually.of_forall fun x => ?_
    have hsec : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {x} := by
      ext y; simp [eq_comm]
    dsimp only
    rw [hsec, measure_singleton]
    rfl
  have hne : ∀ a b : WithPhantom V, a ≠ b →
      ∀ᵐ p ∂(keyMeasureWithPhantom V),
        extendKeysWithPhantom p.1 p.2 a ≠ extendKeysWithPhantom p.1 p.2 b := by
    intro a b hab
    let idx : Bool → WithPhantom V := fun c => if c then b else a
    have hidx : Function.Injective idx := by
      intro c₁ c₂ hc
      cases c₁ <;> cases c₂ <;> simp [idx, hab, hab.symm] at hc ⊢
    have hmp := measurePreserving_bool_to_prod.comp
      ((measurePreserving_pi_precomp_inj hidx).comp (measurePreserving_extendKeysWithPhantom V))
    rw [ae_iff]
    have hset : {p : (V → ℝ) × ℝ |
          ¬ extendKeysWithPhantom p.1 p.2 a ≠ extendKeysWithPhantom p.1 p.2 b} =
        ((fun z : Bool → ℝ => (z false, z true)) ∘ (fun θ => θ ∘ idx) ∘
          (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2)) ⁻¹'
          {q : ℝ × ℝ | q.1 = q.2} := by
      ext p; simp [idx]
    rw [hset]
    have hm : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [hmp.measure_preimage hm.nullMeasurableSet, hpair_zero]
  have h1 : ∀ᵐ p ∂(keyMeasureWithPhantom V),
      ∀ a : WithPhantom V, ∀ b : WithPhantom V,
        a ≠ b → extendKeysWithPhantom p.1 p.2 a ≠ extendKeysWithPhantom p.1 p.2 b :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => by
      by_cases hab : a = b
      · exact Filter.Eventually.of_forall fun _ h => absurd hab h
      · filter_upwards [hne a b hab] with p hp _ using hp
  filter_upwards [h1] with p hp a b hab
  by_contra hne_ab
  exact hp a b hne_ab hab

private lemma measurePreserving_keysEquiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) :
    MeasurePreserving (keysEquiv e) (keyMeasureWithPhantom A) (keyMeasureWithPhantom B) := by
  haveI := isProb_uniformUnitMeasure
  haveI := isProb_keyMeasure A
  haveI := isProb_keyMeasure B
  unfold keyMeasureWithPhantom
  exact (measurePreserving_pi_precomp_inj e.symm.injective).prod (MeasurePreserving.id _)

private lemma rivalIndicator_relabel {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    (π : PermanentOrder A) (θ : A → ℝ) (θph : ℝ) (R : WithPhantom A) (k : A) :
    rivalIndicatorWithPhantom (mapOrder e π) (fun b => θ (e.symm b)) θph (eExt e R) (e k) =
      rivalIndicatorWithPhantom π θ θph R k := by
  have hiff : rivalPrecedes (mapOrder e π) (fun b => θ (e.symm b)) θph (eExt e R) (e k) ↔
      rivalPrecedes π θ θph R k := by
    cases R with
    | base j => simp [rivalPrecedes, mapOrder_precedes]
    | phantom => simp [rivalPrecedes]
  unfold rivalIndicatorWithPhantom
  by_cases h : rivalPrecedes π θ θph R k
  · rw [if_pos h, if_pos (hiff.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.1 h'))]

private lemma alg1PredMass_relabel {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    (d : A → ℝ) (π : PermanentOrder A) (k : A) :
    alg1PredMass (fun b => d (e.symm b)) (mapOrder e π) (e k) = alg1PredMass d π k := by
  unfold alg1PredMass
  refine Fintype.sum_equiv e.symm _ _ fun b => ?_
  have hiff := mapOrder_rank_lt e π b (e k)
  rw [Equiv.symm_apply_apply] at hiff
  by_cases h : π.rank (e.symm b) < π.rank k
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

private lemma predecessorMass_relabel {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (e : A ≃ B) (d : A → ℝ) (π : PermanentOrder A) (k : A) :
    predecessorMass (fun b => d (e.symm b)) (mapOrder e π).precedes (e k) =
      predecessorMass d π.precedes k := by
  rw [← alg1PredMass_eq, ← alg1PredMass_eq, alg1PredMass_relabel]

private lemma rivalList_relabel {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (e : A ≃ B) (d : A → ℝ) (k : A) :
    rivalList (fun b => d (e.symm b)) (e k) = rivalList d k := by
  unfold rivalList
  have h : (Finset.univ : Finset B).erase (e k) =
      ((Finset.univ : Finset A).erase k).map e.toEmbedding := by
    rw [Finset.map_erase, Finset.map_univ_equiv]
    rfl
  rw [h, Finset.map_val, Multiset.map_map]
  congr 1
  funext a
  simp

private lemma simplex_relabel {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) {d : A → ℝ}
    (hd : d ∈ stdSimplex ℝ A) : (fun b => d (e.symm b)) ∈ stdSimplex ℝ B := by
  refine ⟨fun b => hd.1 _, ?_⟩
  rw [← hd.2]
  exact Fintype.sum_equiv e.symm _ _ fun b => rfl

private lemma sup'_relabel {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (e : A ≃ B) (k : A) (f : WithPhantom A → ℝ) (f' : WithPhantom B → ℝ)
    (hf : ∀ R, f' (eExt e R) = f R) (h' : (rivalsOf (e k)).Nonempty)
    (h : (rivalsOf k).Nonempty) :
    (rivalsOf (e k)).sup' h' f' = (rivalsOf k).sup' h f := by
  have hmem : ∀ R, R ∈ rivalsOf k ↔ eExt e R ∈ rivalsOf (e k) := by
    intro R
    simp only [rivalsOf, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hR heq
      apply hR
      have := congrArg (eExt e).symm heq
      simpa using this
    · intro hR heq
      apply hR
      rw [heq]
      rfl
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun R' hR' => ?_
    have hR := (hmem ((eExt e).symm R')).2 (by simpa using hR')
    calc f' R' = f ((eExt e).symm R') := by rw [← hf]; simp
      _ ≤ _ := Finset.le_sup' f hR
  · refine Finset.sup'_le _ _ fun R hR => ?_
    rw [← hf R]
    exact Finset.le_sup' f' ((hmem R).1 hR)

/-- Mesh tests are invariant under relabelling the vertex set. -/
private lemma meshTestPasses_relabel {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (e : A ≃ B) {T : CostTable} {d : A → ℝ} {k : A}
    {Z : PermanentOrder A → ℝ → ℝ} {Z' : PermanentOrder B → ℝ → ℝ}
    (hZ : ∀ π, Z' (mapOrder e π) = Z π) {b s σ : ℝ}
    (h : meshTestPasses T (e k) (fun x => d (e.symm x)) Z' b s σ) :
    meshTestPasses T k d Z b s σ := by
  unfold meshTestPasses meshTestPassesWithGamma lawTestPassesWithGamma at h ⊢
  intro q hq X hX ν hν R hR
  set ν' : PermanentOrder (WithPhantom B) → Measure ℝ :=
    fun πE => ν (mapOrder (eExt e).symm πE) with hν'def
  have hR' : eExt e R ∈ rivalsOf (e k) := by
    simp only [rivalsOf, Finset.mem_erase, Finset.mem_univ, and_true] at hR ⊢
    intro heq
    apply hR
    have := congrArg (eExt e).symm heq
    simpa using this
  have h1 := h q hq X hX ν' (fun πE => hν _) (eExt e R) hR'
  have key : ∀ (R0 : WithPhantom A) (H : PermanentOrder A → Fin 2 → ℝ → ℝ)
      (H' : PermanentOrder B → Fin 2 → ℝ → ℝ), (∀ π c v, H' (mapOrder e π) c v = H π c v) →
      ∫ p : (B → ℝ) × ℝ, ∫ v, H' (permanentOrderOfKeys p.1)
          (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 (eExt e R0) (e k)) v
          ∂(ν' (extendedPermanentOrder p.1 p.2)) ∂(keyMeasureWithPhantom B) =
      ∫ p : (A → ℝ) × ℝ, ∫ v, H (permanentOrderOfKeys p.1)
          (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 R0 k) v
          ∂(ν (extendedPermanentOrder p.1 p.2)) ∂(keyMeasureWithPhantom A) := by
    intro R0 H H' hH
    refine ((measurePreserving_keysEquiv e).integral_comp' _).symm.trans ?_
    refine integral_congr_ae ?_
    filter_upwards [ae_injective_extendKeysWithPhantom A] with p hp
    have hp1 : Function.Injective p.1 := fun a b hab => WithPhantom.base.inj (hp hab)
    simp only [keysEquiv_apply]
    rw [permanentOrderOfKeys_comp e hp1, extendedPermanentOrder_comp e hp,
      rivalIndicator_relabel]
    simp only [hν'def, mapOrder_symm_mapOrder, hH]
  have hgain : lawExpectedGain Z' ν' = lawExpectedGain Z ν :=
    key R (fun π _ v => Z π (1 - v)) (fun π _ v => Z' π (1 - v)) (fun π _ v => by simp only [hZ])
  have hold : ∀ R0, lawRivalExpectedCost T q (e k) ν' (eExt e R0) =
      lawRivalExpectedCost T q k ν R0 :=
    fun R0 => key R0 (fun π c v => T.eval (π.keyClass k) c q v)
      (fun π c v => T.eval (π.keyClass (e k)) c q v)
      (fun π c v => by simp [mapOrder_keyClass])
  have hpost : lawPosteriorExpectedCost T q (e k) (fun x => d (e.symm x)) Z' ν' σ (eExt e R) =
      lawPosteriorExpectedCost T q k d Z ν σ R := by
    have := key R (fun π c v => posteriorOp (alg1PredMass d π k) (d k) (Z π) σ
        (fun u => T.eval (π.keyClass k) c (exposureUpdate q (d k) σ) u) v)
      (fun π c v => posteriorOp (alg1PredMass (fun x => d (e.symm x)) π (e k)) (d k) (Z' π) σ
        (fun u => T.eval (π.keyClass (e k)) c (exposureUpdate q (d k) σ) u) v)
      (fun π c v => by
        simp only [alg1PredMass_relabel, hZ, mapOrder_keyClass, Equiv.symm_apply_apply])
    unfold lawPosteriorExpectedCost
    simp only [Equiv.symm_apply_apply]
    exact this
  have hsup := sup'_relabel e k (fun A => lawRivalExpectedCost T q k ν A)
    (fun A => lawRivalExpectedCost T q (e k) ν' A) hold
    ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
    ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
  simp only [lawTestValueWithGamma, testValueFromExpWithGamma, Equiv.symm_apply_apply] at h1 ⊢
  rw [hgain, hpost, hsup] at h1
  exact h1

/-! ### 6. The perspective inequality for the posterior term -/

private lemma core_comb {G : ℝ → ℝ} (hG : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) G)
    {x α t a1 a0 b00 b0W b1W c : ℝ} (hx : x = α * (1 - t)) (h1x : 0 < 1 - x)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ht0 : 0 < t)
    (e1 : a1 = b1W) (e0 : a0 = (1 - α) / (1 - x) * b00 + α * t / (1 - x) * b0W)
    (hb00 : b00 ∈ Set.Icc (0 : ℝ) 1) (hb0W : b0W ∈ Set.Icc (0 : ℝ) 1) :
    x * G a1 + (1 - x) * G a0 ≤
      (1 - α) * (0 * G c + (1 - 0) * G b00) +
        α * ((1 - t) * G b1W + (1 - (1 - t)) * G b0W) := by
  have ha : 0 ≤ (1 - α) / (1 - x) := div_nonneg (by linarith) h1x.le
  have hb : 0 ≤ α * t / (1 - x) := div_nonneg (mul_nonneg hα0 ht0.le) h1x.le
  have hab : (1 - α) / (1 - x) + α * t / (1 - x) = 1 := by
    rw [div_add_div_same, div_eq_one_iff_eq h1x.ne', hx]
    ring
  have hconv := hG.2 hb00 hb0W ha hb hab
  simp only [smul_eq_mul] at hconv
  rw [e1, e0]
  have key : (1 - x) * ((1 - α) / (1 - x) * G b00 + α * t / (1 - x) * G b0W) =
      (1 - α) * G b00 + α * t * G b0W := by
    field_simp
  have h2 := mul_le_mul_of_nonneg_left hconv h1x.le
  rw [key] at h2
  have h3 : (1 - α) * (0 * G c + (1 - 0) * G b00) +
      α * ((1 - t) * G b1W + (1 - (1 - t)) * G b0W) =
      x * G b1W + ((1 - α) * G b00 + α * t * G b0W) := by
    rw [hx]; ring
  rw [h3]
  linarith

private lemma core_alg {G : ℝ → ℝ} (hG : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) G)
    {t α σ r A : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hσ : IsRelevanceBit σ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hA0 : t * r ≤ A) (hA1 : A ≤ t) :
    α * (1 - t) * G (1 - ((α * (1 - t) + t) * r - ((1 - α) * (t * r) + α * A)) / (α * (1 - t))) +
      (1 - α * (1 - t)) *
        G (1 - ((1 - (α * (1 - t) + t)) * r + (1 - σ) * ((1 - α) * (t * r) + α * A)) /
          (1 - α * (1 - t))) ≤
    (1 - α) * (0 * G (1 - ((0 + t) * r - t * r) / 0) +
        (1 - 0) * G (1 - ((1 - (0 + t)) * r + (1 - σ) * (t * r)) / (1 - 0))) +
      α * ((1 - t) * G (1 - ((1 - t + t) * r - A) / (1 - t)) +
        (1 - (1 - t)) * G (1 - ((1 - (1 - t + t)) * r + (1 - σ) * A) / (1 - (1 - t)))) := by
  have hW : 0 < 1 - t := by linarith
  have hA0' : 0 ≤ A := le_trans (mul_nonneg ht0.le hr0) hA0
  have hb00 : 1 - ((1 - (0 + t)) * r + (1 - σ) * (t * r)) / (1 - 0) ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [zero_add, sub_zero, div_one]
    rcases hσ with rfl | rfl
    · constructor <;> nlinarith [mul_nonneg ht0.le hr0, mul_nonneg hW.le hr0]
    · constructor <;> nlinarith [mul_nonneg ht0.le hr0, mul_nonneg hW.le hr0]
  have hb0W : 1 - ((1 - (1 - t + t)) * r + (1 - σ) * A) / (1 - (1 - t)) ∈
      Set.Icc (0 : ℝ) 1 := by
    have ht' : 1 - (1 - t) = t := by ring
    have h0 : 1 - (1 - t + t) = 0 := by ring
    rw [ht', h0, zero_mul, zero_add]
    rcases hσ with rfl | rfl
    · rw [sub_zero, one_mul]
      constructor
      · rw [sub_nonneg, div_le_one ht0]
        exact hA1
      · have : 0 ≤ A / t := div_nonneg hA0' ht0.le
        linarith
    · simp
  rcases eq_or_lt_of_le hα0 with hα | hα
  · subst hα
    simp
  · have hx0 : 0 < α * (1 - t) := mul_pos hα hW
    have h1x : 0 < 1 - α * (1 - t) := by nlinarith
    have ht0' : t ≠ 0 := ht0.ne'
    have h1x' : 1 - α * (1 - t) ≠ 0 := h1x.ne'
    have hx0' : α * (1 - t) ≠ 0 := hx0.ne'
    have hW' : 1 - t ≠ 0 := hW.ne'
    have hα' : α ≠ 0 := hα.ne'
    refine core_comb hG rfl h1x hα0 hα1 ht0 ?_ ?_ hb00 hb0W
    · field_simp
      ring
    · have ht' : (1 : ℝ) - (1 - t) = t := by ring
      have h0' : (1 : ℝ) - (1 - t + t) = 0 := by ring
      rw [ht', h0']
      field_simp
      ring

private lemma posterior_chord_le {t α σ v x : ℝ} {G : ℝ → ℝ}
    (hG : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) G) (ht0 : 0 < t) (ht1 : t < 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hx : x = α * (1 - t))
    (hσ : IsRelevanceBit σ) (hv : v ∈ meshPoints) :
    posteriorOp x t (fun r => (1 - α) * basicControl t 0 r + α * basicControl t (1 - t) r) σ G v ≤
      (1 - α) * posteriorOp 0 t (basicControl t 0) σ G v +
        α * posteriorOp (1 - t) t (basicControl t (1 - t)) σ G v := by
  subst hx
  have hr : 1 - v ∈ meshPoints := one_sub_mem_meshPoints hv
  have hrI := mem_meshPoints_mem_Icc hr
  have hZ0 : basicControl t 0 (1 - v) = t * (1 - v) := by
    rw [basicControl_mesh hr, zero_mul,
      min_eq_right (mul_nonneg ht0.le (by linarith [hrI.2])), add_zero]
  have hA := basicControl_mesh (t := t) (x := 1 - t) hr
  have hA0 : t * (1 - v) ≤ basicControl t (1 - t) (1 - v) := by
    rw [hA]
    have := le_min (mul_nonneg ht0.le (by linarith [hrI.2] : (0 : ℝ) ≤ 1 - (1 - v)))
      (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) hrI.1)
    linarith
  have hA1 : basicControl t (1 - t) (1 - v) ≤ t := by
    rw [hA]
    have := min_le_left (t * (1 - (1 - v))) ((1 - t) * (1 - v))
    nlinarith
  unfold posteriorOp branchCoverage1 branchCoverage0
  simp only [hZ0]
  exact core_alg hG ht0 ht1 hα0 hα1 hσ hrI.1 hrI.2 hA0 hA1

/-! ### 7. Transfer from the concentrated profiles to the chord control -/

/-- The chord control averaged from the single rival `[W]` (weights `1 - x/W`, `x/W`). -/
private noncomputable def chordFun {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℝ) (k : V)
    (π : PermanentOrder V) (r : ℝ) : ℝ :=
  (1 - predecessorMass d π.precedes k / (1 - d k)) * basicControl (d k) 0 r +
    (predecessorMass d π.precedes k / (1 - d k)) * basicControl (d k) (1 - d k) r

/-- The control of the statement. -/
private noncomputable def chordCtl {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℝ) (k : V)
    (π : PermanentOrder V) : ℝ → ℝ :=
  if 1 - d k = 0 then basicControl (d k) 0
  else fun r => (1 - predecessorMass d π.precedes k / (1 - d k)) * basicControl (d k) 0 r +
    (predecessorMass d π.precedes k / (1 - d k)) * basicControl (d k) (1 - d k) r

private lemma wavg_ite {ι : Type*} (s : Finset ι) (w : ι → ℝ) (P : ι → Prop) [DecidablePred P]
    (A B : ℝ) :
    ∑ j ∈ s, w j * (if P j then A else B) =
      (∑ j ∈ s, w j) * B + (∑ j ∈ s, if P j then w j else 0) * (A - B) := by
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

private lemma weights_sum {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℝ}
    (hd : d ∈ stdSimplex ℝ V) {k : V} (hW0 : 0 < 1 - d k) :
    ∑ j ∈ Finset.univ.erase k, d j / (1 - d k) = 1 := by
  rw [← Finset.sum_div, sum_erase_eq hd k, div_self hW0.ne']

open Classical in
private lemma weights_pred {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℝ) (k : V)
    (π : PermanentOrder V) :
    (∑ j ∈ Finset.univ.erase k, if π.precedes j k then d j / (1 - d k) else 0) =
      predecessorMass d π.precedes k / (1 - d k) := by
  unfold predecessorMass
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

open Classical in
private lemma gain_identity {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℝ}
    (hd : d ∈ stdSimplex ℝ V) {k : V} (hW0 : 0 < 1 - d k) (π : PermanentOrder V) (r : ℝ) :
    chordFun d k π r = ∑ j ∈ Finset.univ.erase k, d j / (1 - d k) *
      basicControl (d k) (predecessorMass (concProfile d k j) π.precedes k) r := by
  have h1 : ∀ j ∈ Finset.univ.erase k, d j / (1 - d k) *
      basicControl (d k) (predecessorMass (concProfile d k j) π.precedes k) r =
      d j / (1 - d k) * (if π.precedes j k then basicControl (d k) (1 - d k) r
        else basicControl (d k) 0 r) := by
    intro j hj
    rw [predMass_conc d (Finset.mem_erase.1 hj).1 π]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl h1, wavg_ite, weights_sum hd hW0, weights_pred]
  unfold chordFun
  ring

open Classical in
private lemma posterior_pointwise {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℝ}
    (hd : d ∈ stdSimplex ℝ V) {k : V} (ht0 : 0 < d k) (hW0 : 0 < 1 - d k)
    {σ v : ℝ} (hσ : IsRelevanceBit σ) (hv : v ∈ meshPoints) {G : ℝ → ℝ}
    (hG : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) G) (π : PermanentOrder V) :
    posteriorOp (alg1PredMass d π k) (d k) (chordFun d k π) σ G v ≤
      ∑ j ∈ Finset.univ.erase k, d j / (1 - d k) *
        posteriorOp (alg1PredMass (concProfile d k j) π k) (d k) (concCtl d k j π) σ G v := by
  have h1 : ∀ j ∈ Finset.univ.erase k, d j / (1 - d k) *
      posteriorOp (alg1PredMass (concProfile d k j) π k) (d k) (concCtl d k j π) σ G v =
      d j / (1 - d k) * (if π.precedes j k then
          posteriorOp (1 - d k) (d k) (basicControl (d k) (1 - d k)) σ G v
        else posteriorOp 0 (d k) (basicControl (d k) 0) σ G v) := by
    intro j hj
    unfold concCtl
    rw [alg1PredMass_eq, predMass_conc d (Finset.mem_erase.1 hj).1 π]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl h1, wavg_ite, weights_sum hd hW0, weights_pred, alg1PredMass_eq]
  have hb := predecessorMass_bounds hd k π
  have hα0 : 0 ≤ predecessorMass d π.precedes k / (1 - d k) := div_nonneg hb.1 hW0.le
  have hα1 : predecessorMass d π.precedes k / (1 - d k) ≤ 1 := (div_le_one hW0).2 hb.2
  have key := posterior_chord_le (x := predecessorMass d π.precedes k) hG ht0 (by linarith)
    hα0 hα1 (div_mul_cancel₀ _ hW0.ne').symm hσ hv
  calc posteriorOp (predecessorMass d π.precedes k) (d k) (chordFun d k π) σ G v
      ≤ _ := key
    _ = _ := by ring

private lemma combine {ι : Type*} (s' : Finset ι) (c g p : ι → ℝ) (hc0 : ∀ j ∈ s', 0 ≤ c j)
    (hc1 : ∑ j ∈ s', c j = 1) {σ γb K s L gC pC : ℝ} (hs : 0 ≤ s)
    (hg : gC = ∑ j ∈ s', c j * g j) (hp : pC ≤ ∑ j ∈ s', c j * p j)
    (hH : ∀ j ∈ s', 0 ≤ σ * (g j - γb) + K - s * (p j - L)) :
    0 ≤ σ * (gC - γb) + K - s * (pC - L) := by
  have hsum : 0 ≤ ∑ j ∈ s', c j * (σ * (g j - γb) + K - s * (p j - L)) :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hc0 j hj) (hH j hj)
  have hexp : ∑ j ∈ s', c j * (σ * (g j - γb) + K - s * (p j - L)) =
      σ * (∑ j ∈ s', c j * g j) - s * (∑ j ∈ s', c j * p j) +
        (K - σ * γb + s * L) * ∑ j ∈ s', c j := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hexp, hc1] at hsum
  have hfin : σ * (gC - γb) + K - s * (pC - L) =
      (σ * (∑ j ∈ s', c j * g j) - s * (∑ j ∈ s', c j * p j) + (K - σ * γb + s * L) * 1) +
        s * ((∑ j ∈ s', c j * p j) - pC) := by
    rw [hg]; ring
  rw [hfin]
  exact add_nonneg hsum (mul_nonneg hs (sub_nonneg.2 hp))

private lemma transfer {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) {k : V} (ht0 : 0 < d k) (hW0 : 0 < 1 - d k)
    {b s σ : ℝ} (hs : 0 ≤ s) (hσ : IsRelevanceBit σ)
    (H : ∀ j, j ≠ k → meshTestPasses paperCostTable k (concProfile d k j) (concCtl d k j) b s σ) :
    meshTestPasses paperCostTable k d (chordFun d k) b s σ := by
  unfold meshTestPasses meshTestPassesWithGamma lawTestPassesWithGamma
  intro q hq X hX ν hν B hB
  have hqN : exposureUpdate q (d k) σ ∈ Set.Icc (0 : ℝ) maxExposure := by
    rw [← exposureCap_eq_maxExposure]
    unfold exposureUpdate
    have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
    exact ⟨le_min (hq.1.trans hq.2) (by nlinarith [hq.1]), min_le_left _ _⟩
  have hval : ∀ (d' : V → ℝ) (Z' : PermanentOrder V → ℝ → ℝ), d' k = d k →
      lawTestValueWithGamma targetGamma paperCostTable k d' Z' q X ν b s σ B =
        σ * (lawExpectedGain Z' ν - targetGamma * b) +
          (b + s) * ((rivalsOf k).sup'
              ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
              (fun A => lawRivalExpectedCost paperCostTable q k ν A) -
            paperCostTable.evalBaseline q * X) -
          s * (lawPosteriorExpectedCost paperCostTable q k d' Z' ν σ B -
            paperCostTable.evalBaseline (exposureUpdate q (d k) σ) *
              indepCoverageUpdate X (d k) σ) := by
    intro d' Z' hd'
    simp only [lawTestValueWithGamma, testValueFromExpWithGamma, hd']
  have hF1 : lawExpectedGain (chordFun d k) ν =
      ∑ j ∈ Finset.univ.erase k, d j / (1 - d k) * lawExpectedGain (concCtl d k j) ν := by
    have hint : ∀ j ∈ Finset.univ.erase k, Integrable (fun p : (V → ℝ) × ℝ =>
        ∫ v, concCtl d k j (permanentOrderOfKeys p.1) (1 - v)
          ∂(ν (extendedPermanentOrder p.1 p.2))) (keyMeasureWithPhantom V) :=
      fun j _ => integrable_phi B k (fun π πE _ => ∫ v, concCtl d k j π (1 - v) ∂(ν πE))
    refine Eq.trans ?_ (integral_wsum (Finset.univ.erase k) (fun j => d j / (1 - d k)) _ hint)
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    have hmesh := (hν (extendedPermanentOrder p.1 p.2)).1
    refine Eq.trans ?_ (integral_wsum (Finset.univ.erase k) (fun j => d j / (1 - d k))
      (fun j v => concCtl d k j (permanentOrderOfKeys p.1) (1 - v))
      (fun j _ => integrable_of_isMeshLaw hmesh _))
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    exact gain_identity hd hW0 _ _
  have hF2 : lawPosteriorExpectedCost paperCostTable q k d (chordFun d k) ν σ B ≤
      ∑ j ∈ Finset.univ.erase k, d j / (1 - d k) *
        lawPosteriorExpectedCost paperCostTable q k (concProfile d k j) (concCtl d k j) ν σ B := by
    have hG : ∀ τ e, ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
        (fun u => paperCostTable.eval τ e (exposureUpdate q (d k) σ) u) :=
      fun τ e => (paperCostTable_valid.2.2 τ e _ hqN).2.1
    have hint : ∀ j ∈ Finset.univ.erase k, Integrable (fun p : (V → ℝ) × ℝ =>
        ∫ v, posteriorOp (alg1PredMass (concProfile d k j) (permanentOrderOfKeys p.1) k) (d k)
          (concCtl d k j (permanentOrderOfKeys p.1)) σ
          (fun u => paperCostTable.eval ((permanentOrderOfKeys p.1).keyClass k)
            (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B k)
            (exposureUpdate q (d k) σ) u) v ∂(ν (extendedPermanentOrder p.1 p.2)))
        (keyMeasureWithPhantom V) :=
      fun j _ => integrable_phi B k (fun π πE e => ∫ v,
        posteriorOp (alg1PredMass (concProfile d k j) π k) (d k) (concCtl d k j π) σ
          (fun u => paperCostTable.eval (π.keyClass k) e (exposureUpdate q (d k) σ) u) v ∂(ν πE))
    have hRHS : ∑ j ∈ Finset.univ.erase k, d j / (1 - d k) *
        lawPosteriorExpectedCost paperCostTable q k (concProfile d k j) (concCtl d k j) ν σ B =
        ∑ j ∈ Finset.univ.erase k, d j / (1 - d k) * ∫ p : (V → ℝ) × ℝ,
          ∫ v, posteriorOp (alg1PredMass (concProfile d k j) (permanentOrderOfKeys p.1) k) (d k)
            (concCtl d k j (permanentOrderOfKeys p.1)) σ
            (fun u => paperCostTable.eval ((permanentOrderOfKeys p.1).keyClass k)
              (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B k)
              (exposureUpdate q (d k) σ) u) v ∂(ν (extendedPermanentOrder p.1 p.2))
          ∂(keyMeasureWithPhantom V) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [lawPosteriorExpectedCost, concProfile_self]
    rw [hRHS]
    refine le_of_le_of_eq ?_
      (integral_wsum (Finset.univ.erase k) (fun j => d j / (1 - d k)) _ hint)
    refine integral_mono (integrable_phi B k (fun π πE e => ∫ v,
        posteriorOp (alg1PredMass d π k) (d k) (chordFun d k π) σ
          (fun u => paperCostTable.eval (π.keyClass k) e (exposureUpdate q (d k) σ) u) v ∂(ν πE)))
      (integrable_finset_sum _ fun j hj => (hint j hj).const_mul _) (fun p => ?_)
    have hmesh := (hν (extendedPermanentOrder p.1 p.2)).1
    refine le_of_le_of_eq ?_ (integral_wsum (Finset.univ.erase k) (fun j => d j / (1 - d k))
      (fun j v => posteriorOp (alg1PredMass (concProfile d k j) (permanentOrderOfKeys p.1) k) (d k)
          (concCtl d k j (permanentOrderOfKeys p.1)) σ
          (fun u => paperCostTable.eval ((permanentOrderOfKeys p.1).keyClass k)
            (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B k)
            (exposureUpdate q (d k) σ) u) v)
      (fun j _ => integrable_of_isMeshLaw hmesh _))
    refine integral_mono_ae (integrable_of_isMeshLaw hmesh _) (integrable_of_isMeshLaw hmesh _) ?_
    filter_upwards [hmesh.2] with v hv
    exact posterior_pointwise hd ht0 hW0 hσ hv (hG _ _) _
  rw [hval d (chordFun d k) rfl]
  refine combine (Finset.univ.erase k) (fun j => d j / (1 - d k))
    (fun j => lawExpectedGain (concCtl d k j) ν)
    (fun j => lawPosteriorExpectedCost paperCostTable q k (concProfile d k j) (concCtl d k j) ν σ B)
    (fun j _ => div_nonneg (hd.1 j) hW0.le) (weights_sum hd hW0) hs hF1 hF2 ?_
  intro j hj
  have h1 := H j (Finset.mem_erase.1 hj).1 q hq X hX ν hν B hB
  rw [hval _ _ (concProfile_self d k j)] at h1
  exact h1

/-! ### 8. Applying the dependencies (through relabelled copies in their universes) -/

universe uV uE uE' uT uT'

private lemma e1_transport (hE1 : S_clm_e1.{uE, uE'}) {V : Type uV} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) {k : V} {t : ℝ} (hdk : d k = t) (ht0 : 0 < t)
    (hriv : (open Classical in
      (rivalList d k).filter (· ≠ 0) = (singleRivalMultiset (1 - t)).filter (· ≠ 0)))
    (s σ : ℝ) (hs : s ∈ ({0, 1 - sec7Delta * t} : Set ℝ)) (hσ : σ ∈ ({0, 1} : Set ℝ)) :
    meshTestPasses paperCostTable k d
      (fun π => basicControl t (predecessorMass d π.precedes k)) (sec7Delta * t) s σ := by
  have ht1 : t ≤ 1 := hdk ▸ le_one_of_simplex hd k
  let e : V ≃ ULift.{uE} (Fin (Fintype.card V)) := (Fintype.equivFin V).trans Equiv.ulift.symm
  have h := hE1.1 t ht0 ht1 (fun x => d (e.symm x)) (e k) (simplex_relabel e hd)
    (by simpa using hdk) (by rw [rivalList_relabel]; exact hriv) s hs σ hσ
  exact meshTestPasses_relabel e (fun π => by simp only [predecessorMass_relabel]) h

private lemma zm_transport (hE1 : S_clm_e1.{uE, uE'}) (dM : Option Unit → ℝ)
    (h0 : dM none = sec7M) (h1 : dM (some ()) = 1 - sec7M) :
    meshTestPasses paperCostTable none dM
      (fun pi => basicControl sec7M (predecessorMass dM pi.precedes none)) 1 0 1 := by
  have hsimp : dM ∈ stdSimplex ℝ (Option Unit) := by
    refine ⟨fun o => ?_, ?_⟩
    · rcases o with _ | ⟨⟩
      · rw [h0, sec7M_eq]; norm_num
      · rw [h1, sec7M_eq]; norm_num
    · rw [Fintype.sum_option, h0]
      simp [h1]
  have hriv : rivalList dM none = singleRivalMultiset (1 - sec7M) := by
    have he : (Finset.univ : Finset (Option Unit)).erase none = {some ()} := by
      ext o
      rcases o with _ | ⟨⟩ <;> simp
    unfold rivalList singleRivalMultiset singleRivalList
    rw [he]
    simp [h1]
  let e : Option Unit ≃ ULift.{uE'} (Option Unit) := Equiv.ulift.symm
  have h := hE1.2 (fun x => dM (e.symm x)) (e none) (simplex_relabel e hsimp)
    (by simpa using h0) (by rw [rivalList_relabel, hriv])
  exact meshTestPasses_relabel e (fun π => by simp only [predecessorMass_relabel]) h

private lemma sum_ulift_bool {M : Type*} [AddCommMonoid M] (f : ULift Bool → M) :
    ∑ c, f c = f (ULift.up true) + f (ULift.up false) := by
  rw [← Fintype.sum_equiv Equiv.ulift.symm (fun b => f (ULift.up b)) f (fun b => rfl),
    Fintype.sum_bool]

private lemma tc_transport (hTC : S_clm_terminal_comparison.{uT, uT'})
    (hE1 : S_clm_e1.{uE, uE'}) {V : Type uV} [Fintype V] [DecidableEq V] {d : V → ℝ}
    (hd : d ∈ stdSimplex ℝ V) {k : V} (hk : 0 < d k) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : b ≤ min 1 (d k / sec7M)) :
    (∀ π : PermanentOrder V, IsControl (d k) (predecessorMass d π.precedes k) (chordCtl d k π)) ∧
      meshTestPasses paperCostTable k d (chordCtl d k) b 0 1 := by
  have hk1 := le_one_of_simplex hd k
  let e : V ≃ ULift.{uT} (Fin (Fintype.card V)) := (Fintype.equivFin V).trans Equiv.ulift.symm
  have hd' : (fun x => d (e.symm x)) ∈ stdSimplex ℝ _ := simplex_relabel e hd
  have hdk' : (fun x => d (e.symm x)) (e k) = d k := by simp
  obtain ⟨-, -, h3⟩ := hTC paperCostTable paperCostTable_valid
    (by intro dM ZM; exact zm_transport hE1 dM rfl rfl) (d k) b hk hk1 hb0 hb
    (fun x => d (e.symm x)) (e k) hd' hdk'
  let α : PermanentOrder (ULift.{uT} (Fin (Fintype.card V))) → ℝ := fun π' =>
    predecessorMass (fun x => d (e.symm x)) π'.precedes (e k) / (1 - d k)
  have hα : ∀ π', 0 ≤ α π' ∧ α π' ≤ 1 ∧
      α π' * (1 - d k) = predecessorMass (fun x => d (e.symm x)) π'.precedes (e k) := by
    intro π'
    have hb' := predecessorMass_bounds hd' (e k) π'
    simp only [Equiv.symm_apply_apply] at hb'
    rcases eq_or_lt_of_le (sub_nonneg.2 hk1) with hW | hW
    · have hx0 : predecessorMass (fun x => d (e.symm x)) π'.precedes (e k) = 0 :=
        le_antisymm (by linarith [hb'.2]) hb'.1
      simp only [α, hx0, ← hW, div_zero, zero_mul, le_refl, zero_le_one, and_self]
    · exact ⟨div_nonneg hb'.1 hW.le, (div_le_one hW).2 hb'.2, div_mul_cancel₀ _ hW.ne'⟩
  have h := h3 (ι := ULift.{uT'} Bool) Finset.univ
    (fun π' c => if c.down then α π' else 1 - α π')
    (fun _ c => if c.down then 1 - d k else 0)
    (fun π' c _ => by
      rcases c with ⟨_ | _⟩ <;> simp <;> linarith [(hα π').1, (hα π').2.1])
    (fun π' => by rw [sum_ulift_bool]; simp)
    (fun π' c _ => by rcases c with ⟨_ | _⟩ <;> simp <;> linarith)
    (fun π' => by rw [sum_ulift_bool]; simp [(hα π').2.2])
  obtain ⟨hc, -, hm⟩ := h
  have hZ : ∀ π : PermanentOrder V,
      (fun r => ∑ c : ULift.{uT'} Bool,
        (if c.down then α (mapOrder e π) else 1 - α (mapOrder e π)) *
          basicControl (d k) (if c.down then 1 - d k else 0) r) = chordCtl d k π := by
    intro π
    have hαπ : α (mapOrder e π) = predecessorMass d π.precedes k / (1 - d k) := by
      simp only [α, predecessorMass_relabel]
    funext r
    rw [sum_ulift_bool, hαπ]
    by_cases hW : 1 - d k = 0
    · simp [chordCtl, hW]
    · simp only [chordCtl, if_neg hW]
      simp
      ring
  refine ⟨fun π => ?_, meshTestPasses_relabel e (fun π => hZ π) hm⟩
  have h' := hc (mapOrder e π)
  rw [predecessorMass_relabel] at h'
  rw [← hZ π]
  exact h'

/-- The four tests at `b = δ d_k` for the control of the statement. -/
private lemma testsAtDelta (hE1 : S_clm_e1.{uE, uE'}) {V : Type uV} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) {k : V} (hk : 0 < d k)
    (s : ℝ) (hs : s = 0 ∨ s = 1 - sec7Delta * d k) (σ : ℝ) (hσ : IsRelevanceBit σ) :
    meshTestPasses paperCostTable k d (chordCtl d k) (sec7Delta * d k) s σ := by
  have hk1 := le_one_of_simplex hd k
  have hs' : s ∈ ({0, 1 - sec7Delta * d k} : Set ℝ) := by
    rcases hs with rfl | rfl <;> simp
  have hσ' : σ ∈ ({0, 1} : Set ℝ) := by
    rcases hσ with rfl | rfl <;> simp
  by_cases hW : 1 - d k = 0
  · have hz : ∀ j, j ≠ k → d j = 0 := by
      intro j hjk
      have hsum := sum_erase_eq hd k
      rw [hW] at hsum
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hd.1 l)).1 hsum j
        (Finset.mem_erase.2 ⟨hjk, Finset.mem_univ j⟩)
    have h := e1_transport hE1 hd rfl hk (direct_rival hW hz) s σ hs' hσ'
    have hZ : chordCtl d k = fun π => basicControl (d k) (predecessorMass d π.precedes k) := by
      funext π
      rw [predecessorMass_eq_zero hz π]
      simp [chordCtl, hW]
    rw [hZ]
    exact h
  · have hW0 : 0 < 1 - d k := lt_of_le_of_ne (by linarith) (Ne.symm hW)
    have hZ : chordCtl d k = chordFun d k := by
      funext π r
      simp [chordCtl, chordFun, hW]
    rw [hZ]
    refine transfer hd hk hW0 ?_ hσ fun j hjk => ?_
    · rcases hs with rfl | rfl
      · exact le_rfl
      · rw [sec7Delta_eq]; nlinarith
    · exact e1_transport hE1 (concProfile_simplex hk.le hk1 hjk) (concProfile_self d k j) hk
        (concProfile_rival hW hjk) s σ hs' hσ'

/-! ### 9. Affinity in `(b, s)` and the unmarked terminal test -/

private lemma meshTest_affine {V : Type*} [Fintype V] [DecidableEq V] {T : CostTable} {i : V}
    {d : V → ℝ} {Z : PermanentOrder V → ℝ → ℝ} {σ b₁ s₁ b₂ s₂ l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (h₁ : meshTestPasses T i d Z b₁ s₁ σ) (h₂ : meshTestPasses T i d Z b₂ s₂ σ) :
    meshTestPasses T i d Z (l * b₁ + (1 - l) * b₂) (l * s₁ + (1 - l) * s₂) σ := by
  unfold meshTestPasses meshTestPassesWithGamma lawTestPassesWithGamma at h₁ h₂ ⊢
  intro q hq X hX ν hν B hB
  have e1 := h₁ q hq X hX ν hν B hB
  have e2 := h₂ q hq X hX ν hν B hB
  simp only [lawTestValueWithGamma, testValueFromExpWithGamma] at e1 e2 ⊢
  have := add_nonneg (mul_nonneg hl0 e1) (mul_nonneg (sub_nonneg.2 hl1) e2)
  convert this using 1
  ring

private lemma unmarked_scale {V : Type*} [Fintype V] [DecidableEq V] {T : CostTable} {i : V}
    {d : V → ℝ} {Z : PermanentOrder V → ℝ → ℝ} {b₀ b : ℝ} (hb₀ : 0 < b₀) (hb : 0 ≤ b)
    (h : meshTestPasses T i d Z b₀ 0 0) : meshTestPasses T i d Z b 0 0 := by
  unfold meshTestPasses meshTestPassesWithGamma lawTestPassesWithGamma at h ⊢
  intro q hq X hX ν hν B hB
  have e1 := h q hq X hX ν hν B hB
  simp only [lawTestValueWithGamma, testValueFromExpWithGamma] at e1 ⊢
  have := mul_nonneg (div_nonneg hb hb₀.le) e1
  convert this using 1
  field_simp
  ring

end Proof_clm_dominant_vertex_Claude1

open Proof_clm_dominant_vertex_Claude1 in
-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_dominant_vertex (h_rem_4_3 : S_rem_4_3) (h_lem_5_1 : S_lem_5_1) (h_rem_5_5 : S_rem_5_5) (h_lem_7_1 : S_lem_7_1) (h_clm_special_lists_majorize : S_clm_special_lists_majorize) (h_clm_e1 : S_clm_e1) (h_clm_terminal_comparison : S_clm_terminal_comparison) : S_clm_dominant_vertex := by
  unfold S_clm_dominant_vertex
  intro V _ _ d hd i hMi
  have hd1 : ∀ j, d j ≤ 1 := le_one_of_simplex hd
  have hM0 : (0 : ℝ) < sec7M := by rw [sec7M_eq]; norm_num
  have hδ0 : (0 : ℝ) < sec7Delta := by rw [sec7Delta_eq]; norm_num
  have ht0 : 0 < d i := lt_of_lt_of_le hM0 hMi
  refine ⟨fun j hj => ?_, ?_⟩
  · by_contra hne
    have hpair : d i + d j ≤ 1 := by
      have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, j} : Finset V))
        (fun l _ _ => hd.1 l)
      rw [Finset.sum_pair (Ne.symm hne), hd.2] at this
      exact this
    rw [sec7M_eq] at hMi hj
    linarith
  show sec7Delta * d i ≤ 1 ∧
    (∀ k : V, 0 < d k → ∀ π : PermanentOrder V,
      IsControl (d k) (predecessorMass d π.precedes k) (chordCtl d k π)) ∧
    (∀ b ∈ Set.Icc (sec7Delta * d i) 1, ∀ s ∈ Set.Icc (0 : ℝ) (1 - b),
      ∀ σ : ℝ, IsRelevanceBit σ → meshTestPasses paperCostTable i d (chordCtl d i) b s σ) ∧
    (∀ j : V, j ≠ i → 0 < d j → ∀ s : ℝ, (s = 0 ∨ s = 1 - sec7Delta * d j) →
      ∀ σ : ℝ, IsRelevanceBit σ →
        meshTestPasses paperCostTable j d (chordCtl d j) (sec7Delta * d j) s σ) ∧
    1 ≤ ∑ k : V, (if k = i then (1 : ℝ) else sec7Delta * d k)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sec7Delta_eq]; nlinarith [hd1 i]
  · intro k hk π
    exact (tc_transport h_clm_terminal_comparison h_clm_e1 hd hk le_rfl
      (le_min zero_le_one (div_nonneg hk.le hM0.le))).1 π
  · have hδt0 : 0 < sec7Delta * d i := mul_pos hδ0 ht0
    have hδt1 : sec7Delta * d i < 1 := by rw [sec7Delta_eq]; nlinarith [hd1 i]
    have htM : 1 ≤ d i / sec7M := by
      rw [le_div_iff₀ hM0]; linarith
    have hA : ∀ s, (s = 0 ∨ s = 1 - sec7Delta * d i) → ∀ σ, IsRelevanceBit σ →
        meshTestPasses paperCostTable i d (chordCtl d i) (sec7Delta * d i) s σ :=
      fun s hs σ hσ => testsAtDelta h_clm_e1 hd ht0 s hs σ hσ
    have hR : ∀ σ, IsRelevanceBit σ → meshTestPasses paperCostTable i d (chordCtl d i) 1 0 σ := by
      intro σ hσ
      rcases hσ with rfl | rfl
      · exact unmarked_scale hδt0 zero_le_one (hA 0 (Or.inl rfl) 0 (Or.inl rfl))
      · exact (tc_transport h_clm_terminal_comparison h_clm_e1 hd ht0 zero_le_one
          (le_min le_rfl htM)).2
    intro b hb s hs σ hσ
    have hP := hA 0 (Or.inl rfl) σ hσ
    have hQ := hA _ (Or.inr rfl) σ hσ
    have hR1 := hR σ hσ
    have hden : 0 < 1 - sec7Delta * d i := by linarith
    have hl0 : 0 ≤ (1 - b) / (1 - sec7Delta * d i) := div_nonneg (by linarith [hb.2]) hden.le
    have hl1 : (1 - b) / (1 - sec7Delta * d i) ≤ 1 := (div_le_one hden).2 (by linarith [hb.1])
    have hb' : (1 - b) / (1 - sec7Delta * d i) * (sec7Delta * d i) +
        (1 - (1 - b) / (1 - sec7Delta * d i)) * 1 = b := by
      field_simp
      ring
    have hPb : meshTestPasses paperCostTable i d (chordCtl d i) b 0 σ := by
      have h := meshTest_affine hl0 hl1 hP hR1
      rw [hb', show (1 - b) / (1 - sec7Delta * d i) * 0 +
        (1 - (1 - b) / (1 - sec7Delta * d i)) * 0 = (0 : ℝ) by ring] at h
      exact h
    have hQb : meshTestPasses paperCostTable i d (chordCtl d i) b (1 - b) σ := by
      have h := meshTest_affine hl0 hl1 hQ hR1
      rw [hb', show (1 - b) / (1 - sec7Delta * d i) * (1 - sec7Delta * d i) +
        (1 - (1 - b) / (1 - sec7Delta * d i)) * 0 = 1 - b by
          rw [div_mul_cancel₀ _ hden.ne']; ring] at h
      exact h
    rcases eq_or_lt_of_le hb.2 with hb1 | hb1
    · have hs0 : s = 0 := by
        have := hs.2
        rw [hb1] at this
        linarith [hs.1]
      rw [hs0]
      exact hPb
    · have hm0 : 0 ≤ s / (1 - b) := div_nonneg hs.1 (by linarith)
      have hm1 : s / (1 - b) ≤ 1 := (div_le_one (by linarith)).2 hs.2
      have h := meshTest_affine hm0 hm1 hQb hPb
      rw [show s / (1 - b) * b + (1 - s / (1 - b)) * b = b by ring,
        show s / (1 - b) * (1 - b) + (1 - s / (1 - b)) * 0 = s by
          rw [div_mul_cancel₀ _ (show (1 - b) ≠ 0 by linarith)]; ring] at h
      exact h
  · intro j _ hj s hs σ hσ
    exact testsAtDelta h_clm_e1 hd hj s hs σ hσ
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl]
    have : 0 ≤ ∑ k ∈ Finset.univ.erase i, (if k = i then (1 : ℝ) else sec7Delta * d k) :=
      Finset.sum_nonneg fun k hk => by
        rw [if_neg (Finset.mem_erase.1 hk).1]
        exact mul_nonneg hδ0.le (hd.1 k)
    linarith

end UL
