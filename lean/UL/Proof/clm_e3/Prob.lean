import UL.Stmt.clm_e3
import UL.Proof.clm_e3.TableData
set_option autoImplicit false

namespace UL.Proof_clm_e3

noncomputable def muObjTerm (a_hat μ : ℝ) (c0 c1 α β : Fin 4 → Fin 2 → ℝ)
    (τ : Fin 4) (e : Fin 2) : ℝ :=
  let k := 2 * τ.val + e.val
  let I0 : ℝ := (momI0 k : ℝ) / (MOM_DEN : ℝ)
  let I1 : ℝ := (momI1 k : ℝ) / (MOM_DEN : ℝ)
  let I2 : ℝ := (momI2 k : ℝ) / (MOM_DEN : ℝ)
  let eb : ℝ := if e = 1 then 1 else 0
  let r : ℝ := min a_hat μ
  c0 τ e * I0 + c1 τ e * ((1 - μ) * I1 + μ * eb * I0) -
    α τ e * ((a_hat - r) * (I0 - 2 * I1 + I2) + r * (1 - eb) * (I0 - I1)) -
    β τ e * ((a_hat - r) * I2 + r * eb * I1)

section Helpers

open MeasureTheory

/-! ### 1. Predecessor mass and basic `Finset` helpers -/

private lemma predecessorMass_eq_alg1PredMass {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (π : PermanentOrder V) (i : V) :
    predecessorMass d π.precedes i = alg1PredMass d π i := by
  unfold predecessorMass alg1PredMass
  rw [← Finset.add_sum_erase Finset.univ (fun j => if π.rank j < π.rank i then d j else 0)
    (Finset.mem_univ i)]
  simp only [lt_irrefl, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : π.rank j < π.rank i
  · have h' : π.precedes j i := h
    simp [h, h']
  · have h' : ¬ π.precedes j i := h
    simp [h, h']

private lemma alg1PredMass_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) (π : PermanentOrder V) (i : V) :
    0 ≤ alg1PredMass d π i ∧ alg1PredMass d π i ≤ 1 - d i := by
  constructor
  · exact Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact hd.1 j
      · exact le_rfl
  · have hsum : d i + ∑ j ∈ Finset.univ.erase i, d j = 1 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact hd.2
    have hle : alg1PredMass d π i ≤ ∑ j ∈ Finset.univ.erase i, d j := by
      unfold alg1PredMass
      rw [← Finset.add_sum_erase Finset.univ (fun j => if π.rank j < π.rank i then d j else 0)
        (Finset.mem_univ i)]
      simp only [lt_irrefl, ↓reduceIte, zero_add]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · exact le_rfl
      · exact hd.1 j
    linarith

private lemma sum_withPhantom {V : Type*} [Fintype V] (f : WithPhantom V → ℝ) :
    ∑ u : WithPhantom V, f u = f .phantom + ∑ v : V, f (.base v) := by
  rw [← (WithPhantom.equivOption V).symm.sum_comp, Fintype.sum_option]
  rfl

private lemma prod_withPhantom {V : Type*} [Fintype V] (f : WithPhantom V → ENNReal) :
    ∏ u : WithPhantom V, f u = f .phantom * ∏ v : V, f (.base v) := by
  rw [← (WithPhantom.equivOption V).symm.prod_comp, Fintype.prod_option]
  rfl

private lemma sum_splitAt {W : Type*} [Fintype W] [DecidableEq W] (a : W) (f : W → ℝ) :
    ∑ u : W, f u = f a + ∑ u : {u : W // u ≠ a}, f u.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)]
  congr 1
  exact Finset.sum_subtype (Finset.univ.erase a) (p := fun u => u ≠ a)
    (fun x => by simp) f

private lemma prod_splitAt {W : Type*} [Fintype W] [DecidableEq W] (a : W) (f : W → ENNReal) :
    ∏ u : W, f u = f a * ∏ u : {u : W // u ≠ a}, f u.1 := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a)]
  congr 1
  exact Finset.prod_subtype (Finset.univ.erase a) (p := fun u => u ≠ a)
    (fun x => by simp) f

/-! ### 2. Mesh interpolation, `smoothedControl` at `x = 0`, and `posteriorOp` shift -/

private lemma meshPoint_fin_injective :
    Function.Injective (fun k : Fin 21 => meshPoint k.val) := by
  intro a b hab
  simp only [meshPoint, meshN, Nat.cast_ofNat] at hab
  have h : (a.val : ℝ) = (b.val : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective h)

private lemma meshInterp_at_meshPoint (f : ℕ → ℝ) {m : ℕ} (hm : m ≤ meshN) :
    meshInterp f (meshPoint m) = f m := by
  unfold meshInterp meshPoint
  have hN : (meshN : ℝ) ≠ 0 := by norm_num [meshN]
  rw [Finset.sum_eq_single m]
  · rw [mul_div_cancel₀ _ hN, sub_self, abs_zero, sub_zero, max_eq_right zero_le_one, mul_one]
  · intro k _ hkm
    rw [mul_div_cancel₀ _ hN]
    have habs : (1 : ℝ) ≤ |(m : ℝ) - (k : ℝ)| := by
      rcases lt_or_gt_of_ne hkm with hlt | hgt
      · have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_nonpos (by linarith)]
        linarith
    rw [max_eq_left (by linarith), mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).elim

private lemma smoothedControl_zero_at_mesh {t η : ℝ} (ht : 0 < t) (j : Fin 21) :
    smoothedControl t 0 η (1 - meshPoint j.val) = t * (1 - meshPoint j.val) := by
  have hj : j.val ≤ 20 := Nat.lt_succ_iff.mp j.isLt
  have hsub : 1 - meshPoint j.val = meshPoint (20 - j.val) := by
    simp only [meshPoint, meshN, Nat.cast_ofNat, Nat.cast_sub hj]
    ring
  have hm : 20 - j.val ≤ meshN := by simp [meshN]
  unfold smoothedControl
  rw [hsub, meshInterp_at_meshPoint _ hm, ← hsub, sub_sub_cancel]
  unfold smoothedControlBreakpoint
  have hv : 0 ≤ meshPoint j.val := by
    simp only [meshPoint, meshN]
    positivity
  have htv : 0 ≤ t * meshPoint j.val := mul_nonneg ht.le hv
  split_ifs <;> simp [min_eq_right htv]

private lemma posteriorOp_sub_linear {x t η a : ℝ} (ht : 0 < t) (hx1 : x ≤ 1 - t)
    (F : ℝ → ℝ) (j : Fin 21) :
    posteriorOp x t (smoothedControl t x η) 0 F (meshPoint j.val) - F (meshPoint j.val) =
      posteriorOp x t (smoothedControl t x η) 0 (fun u => F u - a * u) (meshPoint j.val) -
        (F (meshPoint j.val) - a * meshPoint j.val) := by
  set v := meshPoint j.val
  set Z := smoothedControl t x η
  have hmean : x * branchCoverage1 x t Z v + (1 - x) * branchCoverage0 x t Z 0 v = v := by
    by_cases hx0 : x = 0
    · subst hx0
      simp only [zero_mul, zero_add, sub_zero, one_mul, branchCoverage0, div_one, Z, v,
        smoothedControl_zero_at_mesh ht j]
      ring
    · have h1x : 1 - x ≠ 0 := by linarith
      unfold branchCoverage1 branchCoverage0
      dsimp only
      field_simp [hx0, h1x]
      ring
  unfold posteriorOp
  dsimp only
  linear_combination a * hmean

/-! ### 3. Mesh-law integrals -/

private lemma meshPoints_eq_biUnion :
    meshPoints = ⋃ k ∈ (Finset.univ : Finset (Fin 21)), ({meshPoint k.val} : Set ℝ) := by
  ext v
  simp only [meshPoints, meshN, Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_univ,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, trivial, rfl⟩
  · rintro ⟨k, _, rfl⟩
    exact ⟨k.val, Nat.lt_succ_iff.mp k.isLt, rfl⟩

private lemma integral_of_isMeshLaw {ρ : Measure ℝ} (hρ : IsMeshLaw ρ) (g : ℝ → ℝ) :
    ∫ v, g v ∂ρ = ∑ k : Fin 21, ρ.real {meshPoint k.val} * g (meshPoint k.val) := by
  haveI : IsProbabilityMeasure ρ := hρ.1
  have hset : ∫ v in meshPoints, g v ∂ρ = ∫ v, g v ∂ρ :=
    setIntegral_eq_integral_of_ae_compl_eq_zero (hρ.2.mono fun _ hv hnv => (hnv hv).elim)
  rw [← hset, meshPoints_eq_biUnion, integral_biUnion_finset]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_singleton, smul_eq_mul]
  · intro k _
    exact measurableSet_singleton _
  · intro k₁ _ k₂ _ hne
    exact Set.disjoint_singleton.mpr fun h => hne (meshPoint_fin_injective h)
  · intro k _
    exact integrableOn_singleton (by simp) (measure_lt_top ρ _)

/-! ### 4. Key measures, measurability, and integrability -/

private lemma uniformUnitMeasure_eq :
    uniformUnitMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  unfold uniformUnitMeasure ProbabilityTheory.cond
  simp [Real.volume_Icc]

private lemma isProb_uniformUnitMeasure : IsProbabilityMeasure uniformUnitMeasure := by
  refine ⟨?_⟩
  rw [uniformUnitMeasure_eq, Measure.restrict_apply_univ, Real.volume_Icc]
  simp

private lemma noAtoms_uniformUnitMeasure : NoAtoms uniformUnitMeasure := by
  rw [uniformUnitMeasure_eq]
  infer_instance

private lemma isProb_keyMeasure (W : Type*) [Fintype W] :
    IsProbabilityMeasure (keyMeasure W) := by
  haveI := isProb_uniformUnitMeasure
  unfold keyMeasure
  infer_instance

private lemma isProb_keyMeasureWithPhantom (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasureWithPhantom V) := by
  haveI := isProb_uniformUnitMeasure
  haveI := isProb_keyMeasure V
  unfold keyMeasureWithPhantom
  infer_instance

private lemma integrable_of_finite_comp
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Finite β] [MeasurableSingletonClass β]
    (P : Measure α) [IsFiniteMeasure P]
    {φ : α → β} (hφ : Measurable φ) (F : β → ℝ) :
    Integrable (fun x => F (φ x)) P := by
  letI : Fintype β := Fintype.ofFinite β
  have hF : Measurable F := fun s _ => (Set.toFinite (F ⁻¹' s)).measurableSet
  refine Integrable.of_bound (hF.comp hφ).aestronglyMeasurable (∑ b : β, ‖F b‖)
    (Filter.Eventually.of_forall fun x => ?_)
  exact Finset.single_le_sum (f := fun b => ‖F b‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ (φ x))

private lemma measurable_keyClassOfKey : Measurable keyClassOfKey := by
  unfold keyClassOfKey
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    measurable_const

private lemma permanentOrderOfKeys_rank_lt_iff {W : Type*} [Fintype W]
    (θ : W → ℝ) (a b : W) :
    (permanentOrderOfKeys θ).rank a < (permanentOrderOfKeys θ).rank b ↔
      θ a < θ b ∨ (θ a = θ b ∧ Fintype.equivFin W a < Fintype.equivFin W b) := by
  let e₀ : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let f : W → Lex (ℝ × Fin (Fintype.card W)) := fun v => toLex (θ v, e₀ v)
  let h_inj : Function.Injective f := fun x y hxy =>
    e₀.injective (Prod.ext_iff.mp (ofLex.injective hxy)).2
  letI : LinearOrder W := LinearOrder.lift' f h_inj
  let iso : Fin (Fintype.card W) ≃o W := monoEquivOfFin W rfl
  change iso.toEquiv.symm a < iso.toEquiv.symm b ↔ _
  rw [← iso.lt_iff_lt]
  have ha : iso (iso.toEquiv.symm a) = a := iso.toEquiv.apply_symm_apply a
  have hb : iso (iso.toEquiv.symm b) = b := iso.toEquiv.apply_symm_apply b
  rw [ha, hb]
  change f a < f b ↔ _
  exact Prod.Lex.lt_iff

private lemma fin_strictMono_le {n : ℕ} {g : Fin n → Fin n} (hg : StrictMono g) :
    ∀ k : Fin n, k ≤ g k := by
  intro ⟨m, hm⟩
  induction m with
  | zero => exact show (0 : ℕ) ≤ (g ⟨0, hm⟩).val from Nat.zero_le _
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_lt hm
    have h1 : (⟨m, hm'⟩ : Fin n) ≤ g ⟨m, hm'⟩ := ih hm'
    have h2 : g ⟨m, hm'⟩ < g ⟨m + 1, hm⟩ := hg (by exact Nat.lt_succ_self m)
    exact Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2))

private lemma fin_equiv_eq_id_of_strictMono {n : ℕ} (g : Fin n ≃ Fin n) (hg : StrictMono g) :
    ∀ k : Fin n, g k = k := by
  have hgs : StrictMono g.symm := by
    intro x y hxy
    by_contra h
    have hle : g.symm y ≤ g.symm x := le_of_not_gt h
    have : y ≤ x := by simpa using hg.monotone hle
    exact not_lt_of_ge this hxy
  intro k
  apply le_antisymm
  · have h := fin_strictMono_le hgs (g k)
    simpa using h
  · exact fin_strictMono_le hg k

private lemma measurable_permanentOrderOfKeys (W : Type*) [Fintype W] :
    Measurable (permanentOrderOfKeys (V := W)) := by
  intro s _
  have hs : permanentOrderOfKeys ⁻¹' s = ⋃ π ∈ s, permanentOrderOfKeys ⁻¹' ({π} : Set _) := by
    ext θ; simp
  rw [hs]
  refine (Set.toFinite s).measurableSet_biUnion fun π _ => ?_
  have hpre : permanentOrderOfKeys ⁻¹' ({π} : Set (PermanentOrder W)) =
      (⋂ a : W, {θ : W → ℝ | keyClassOfKey (θ a) = π.keyClass a}) ∩
      (⋂ a : W, ⋂ b : W, ⋂ (_ : π.rank a < π.rank b),
        {θ : W → ℝ | θ a < θ b ∨
          (θ a = θ b ∧ Fintype.equivFin W a < Fintype.equivFin W b)}) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_setOf_eq, ← permanentOrderOfKeys_rank_lt_iff]
    constructor
    · rintro rfl
      exact ⟨fun _ => rfl, fun _ _ h => h⟩
    · rintro ⟨hk, hr⟩
      apply (PermanentOrder.equivSubtype W).injective
      apply Subtype.ext
      apply Prod.ext
      · let g : Fin (Fintype.card W) ≃ Fin (Fintype.card W) :=
          π.rank.symm.trans (permanentOrderOfKeys θ).rank
        have hg : StrictMono g := by
          intro x y hxy
          exact hr (π.rank.symm x) (π.rank.symm y) (by simpa using hxy)
        ext a
        have := fin_equiv_eq_id_of_strictMono g hg (π.rank a)
        simpa [g, PermanentOrder.equivSubtype] using congrArg Fin.val this
      · funext a
        exact hk a
  rw [hpre]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun a => ?_
    exact (measurable_keyClassOfKey.comp (measurable_pi_apply a)) (measurableSet_singleton _)
  · refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
      MeasurableSet.iInter fun _ => ?_
    refine (measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)).union ?_
    exact (measurableSet_eq_fun (measurable_pi_apply a) (measurable_pi_apply b)).inter
      (MeasurableSet.const _)

private def extendKeysEquiv (V : Type*) : ((V → ℝ) × ℝ) ≃ᵐ (WithPhantom V → ℝ) where
  toFun p := extendKeysWithPhantom p.1 p.2
  invFun ψ := (fun v => ψ (.base v), ψ .phantom)
  left_inv p := by rcases p with ⟨_, _⟩; rfl
  right_inv ψ := by ext u; cases u <;> rfl
  measurable_toFun := measurable_pi_lambda _ fun u => by
    cases u with
    | base v => exact (measurable_pi_apply v).comp measurable_fst
    | phantom => exact measurable_snd
  measurable_invFun :=
    (measurable_pi_lambda _ fun v => measurable_pi_apply (WithPhantom.base v)).prodMk
      (measurable_pi_apply (WithPhantom.phantom : WithPhantom V))

private lemma extendKeysEquiv_apply (V : Type*) (p : (V → ℝ) × ℝ) :
    extendKeysEquiv V p = extendKeysWithPhantom p.1 p.2 := rfl

private lemma measurePreserving_extendKeys (V : Type*) [Fintype V] :
    MeasurePreserving (extendKeysEquiv V)
      (keyMeasureWithPhantom V) (keyMeasure (WithPhantom V)) := by
  haveI := isProb_uniformUnitMeasure
  haveI := isProb_keyMeasure V
  refine ⟨(extendKeysEquiv V).measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
  have hpre : extendKeysEquiv V ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun v : V => s (.base v)) ×ˢ s .phantom := by
    ext ⟨θ, θp⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, extendKeysEquiv_apply]
    constructor
    · intro h; exact ⟨fun v => h (.base v), h .phantom⟩
    · rintro ⟨h1, h2⟩ u
      cases u with
      | base v => exact h1 v
      | phantom => exact h2
  rw [(extendKeysEquiv V).map_apply, hpre, keyMeasureWithPhantom, Measure.prod_prod,
    keyMeasure, Measure.pi_pi, prod_withPhantom, mul_comm]

private def splitAtEquiv {W : Type*} [DecidableEq W] (a : W) :
    (W → ℝ) ≃ᵐ ℝ × ({u : W // u ≠ a} → ℝ) where
  toFun f := (f a, fun u => f u.1)
  invFun p u := if h : u = a then p.1 else p.2 ⟨u, h⟩
  left_inv f := by ext u; by_cases h : u = a <;> simp [h]
  right_inv p := by
    rcases p with ⟨x, g⟩
    apply Prod.ext
    · simp
    · ext u; simp [u.2]
  measurable_toFun := (measurable_pi_apply a).prodMk
    (measurable_pi_lambda _ fun u => measurable_pi_apply u.1)
  measurable_invFun := measurable_pi_lambda _ fun u => by
    by_cases h : u = a
    · simpa [h] using (measurable_fst : Measurable fun p : ℝ × ({u : W // u ≠ a} → ℝ) => p.1)
    · simpa [h] using
        (measurable_pi_apply (⟨u, h⟩ : {u : W // u ≠ a})).comp
          (measurable_snd : Measurable fun p : ℝ × ({u : W // u ≠ a} → ℝ) => p.2)

private lemma measurePreserving_splitAt {W : Type*} [Fintype W] [DecidableEq W] (a : W) :
    MeasurePreserving (splitAtEquiv a) (keyMeasure W)
      (uniformUnitMeasure.prod (keyMeasure {u : W // u ≠ a})) := by
  haveI := isProb_uniformUnitMeasure
  haveI := isProb_keyMeasure {u : W // u ≠ a}
  refine MeasurePreserving.symm (splitAtEquiv a).symm ?_
  refine ⟨(splitAtEquiv a).symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
  have hpre : (splitAtEquiv a).symm ⁻¹' Set.univ.pi s =
      s a ×ˢ Set.univ.pi (fun u : {u : W // u ≠ a} => s u.1) := by
    ext ⟨x, g⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, splitAtEquiv,
      MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk]
    constructor
    · intro h
      exact ⟨by simpa using h a, fun u => by simpa [u.2] using h u.1⟩
    · rintro ⟨ha, hg⟩ u
      by_cases hu : u = a
      · subst hu; simpa using ha
      · simpa [hu] using hg ⟨u, hu⟩
  rw [(splitAtEquiv a).symm.map_apply, hpre, Measure.prod_prod, keyMeasure, Measure.pi_pi,
    prod_splitAt a (fun u => uniformUnitMeasure (s u))]

private lemma measurable_rivalIndicatorWithPhantom {V : Type*} [Fintype V]
    (B : WithPhantom V) (i : V) :
    Measurable (fun p : (V → ℝ) × ℝ =>
      rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i) := by
  cases B with
  | base j =>
    have h1 : Measurable (fun π : PermanentOrder V =>
        if π.rank j < π.rank i then (1 : Fin 2) else 0) :=
      fun _ _ => trivial
    have heq : (fun p : (V → ℝ) × ℝ =>
        rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 (.base j) i) =
        (fun π : PermanentOrder V => if π.rank j < π.rank i then (1 : Fin 2) else 0) ∘
          (permanentOrderOfKeys ∘ Prod.fst) := by
      funext p
      dsimp [rivalIndicatorWithPhantom, rivalPrecedes, PermanentOrder.precedes]
      by_cases h : (permanentOrderOfKeys p.1).rank j < (permanentOrderOfKeys p.1).rank i <;>
        simp [h]
    rw [heq]
    exact h1.comp ((measurable_permanentOrderOfKeys V).comp measurable_fst)
  | phantom =>
    have heq : (fun p : (V → ℝ) × ℝ =>
        rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 .phantom i) =
        fun p => if p.2 < p.1 i then (1 : Fin 2) else 0 := by
      funext p
      dsimp [rivalIndicatorWithPhantom, rivalPrecedes]
    rw [heq]
    exact Measurable.ite
      (measurableSet_lt measurable_snd ((measurable_pi_apply i).comp measurable_fst))
      measurable_const measurable_const

private lemma ae_keyMeasure_ne {W : Type*} [Fintype W] [DecidableEq W] {a b : W} (hba : b ≠ a) :
    ∀ᵐ ψ ∂(keyMeasure W), ψ b ≠ ψ a := by
  haveI := isProb_uniformUnitMeasure
  haveI := noAtoms_uniformUnitMeasure
  haveI := isProb_keyMeasure {u : W // u ≠ a}
  rw [ae_iff]
  simp only [not_not]
  let S : Set (ℝ × ({u : W // u ≠ a} → ℝ)) := {p | p.2 ⟨b, hba⟩ = p.1}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun
      ((measurable_pi_apply (⟨b, hba⟩ : {u : W // u ≠ a})).comp measurable_snd)
      measurable_fst
  have hpre : {ψ : W → ℝ | ψ b = ψ a} = splitAtEquiv a ⁻¹' S := rfl
  rw [hpre, (measurePreserving_splitAt a).measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply_symm hS]
  have hzero : ∀ g : {u : W // u ≠ a} → ℝ,
      uniformUnitMeasure ((fun x => (x, g)) ⁻¹' S) = 0 := by
    intro g
    have : (fun x => (x, g)) ⁻¹' S = {g ⟨b, hba⟩} := by
      ext x; simp [S, eq_comm]
    rw [this, measure_singleton]
  simp [hzero]

private lemma ae_keyMeasureWithPhantom_ne {V : Type*} [Fintype V] [DecidableEq V] (i : V) :
    ∀ᵐ p ∂(keyMeasureWithPhantom V), ∀ j : V, j ≠ i → p.1 j ≠ p.1 i := by
  haveI := isProb_uniformUnitMeasure
  haveI := isProb_keyMeasure V
  rw [ae_all_iff]
  intro j
  by_cases hji : j = i
  · exact Filter.Eventually.of_forall fun _ h => (h hji).elim
  · have hmp : MeasurePreserving Prod.fst (keyMeasureWithPhantom V) (keyMeasure V) :=
      measurePreserving_fst
    exact (hmp.quasiMeasurePreserving.ae (ae_keyMeasure_ne hji)).mono fun _ hp _ => hp

/-! ### 5. Uniform indicator moments and product-measure expectations -/

private lemma integral_uniform_lt {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x : ℝ, (if x < θ then (1 : ℝ) else 0) ∂uniformUnitMeasure = θ := by
  have hfun : (fun x : ℝ => if x < θ then (1 : ℝ) else 0) =
      (Set.Iio θ).indicator (fun _ => (1 : ℝ)) := by
    ext x; simp [Set.indicator]
  rw [hfun, integral_indicator_const _ measurableSet_Iio, smul_eq_mul, mul_one,
    measureReal_def, uniformUnitMeasure_eq, Measure.restrict_apply measurableSet_Iio]
  have hinter : Set.Iio θ ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 θ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.le.trans hθ.2⟩⟩
  rw [hinter, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hθ.1]

private lemma integrable_uniform_lt (θ : ℝ) :
    Integrable (fun x : ℝ => if x < θ then (1 : ℝ) else 0) uniformUnitMeasure := by
  haveI := isProb_uniformUnitMeasure
  refine Integrable.of_bound
    (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => ?_)
  split_ifs <;> norm_num

private lemma integral_uniform_one_sub_lt {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x : ℝ, (1 - if x < θ then (1 : ℝ) else 0) ∂uniformUnitMeasure = 1 - θ := by
  haveI := isProb_uniformUnitMeasure
  rw [integral_sub (integrable_const 1) (integrable_uniform_lt θ), integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_uniform_lt hθ]

private lemma integral_keyMeasure_eval {R : Type*} [Fintype R] [DecidableEq R]
    (g : ℝ → ℝ) (j₀ : R) :
    ∫ ω : R → ℝ, g (ω j₀) ∂(keyMeasure R) = ∫ x, g x ∂uniformUnitMeasure := by
  haveI := isProb_uniformUnitMeasure
  let f : R → ℝ → ℝ := fun j x => if j = j₀ then g x else 1
  have h1 : ∀ ω : R → ℝ, g (ω j₀) = ∏ j : R, f j (ω j) := by
    intro ω
    rw [Finset.prod_eq_single j₀ (fun j _ hj => by simp [f, hj])
      (fun h => (h (Finset.mem_univ _)).elim)]
    simp [f]
  simp_rw [h1]
  rw [keyMeasure, integral_fintype_prod_eq_prod f,
    Finset.prod_eq_single j₀ (fun j _ hj => by simp [f, hj])
      (fun h => (h (Finset.mem_univ _)).elim)]
  simp [f]

private lemma integral_keyMeasure_eval_mul {R : Type*} [Fintype R] [DecidableEq R]
    (g : ℝ → ℝ) {j₁ j₂ : R} (hne : j₁ ≠ j₂) :
    ∫ ω : R → ℝ, g (ω j₁) * g (ω j₂) ∂(keyMeasure R) =
      (∫ x, g x ∂uniformUnitMeasure) ^ 2 := by
  haveI := isProb_uniformUnitMeasure
  let f : R → ℝ → ℝ := fun j x => if j = j₁ ∨ j = j₂ then g x else 1
  have hprod : ∀ h : R → ℝ, (∀ j, j ≠ j₁ → j ≠ j₂ → h j = 1) →
      ∏ j : R, h j = h j₁ * h j₂ := by
    intro h hh
    rw [← Finset.mul_prod_erase Finset.univ h (Finset.mem_univ j₁),
      ← Finset.mul_prod_erase (Finset.univ.erase j₁) h
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.prod_eq_one (fun j hj => by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
        exact hh j hj.2 hj.1),
      mul_one]
  have h1 : ∀ ω : R → ℝ, g (ω j₁) * g (ω j₂) = ∏ j : R, f j (ω j) := by
    intro ω
    rw [hprod (fun j => f j (ω j)) (fun j h1 h2 => by simp [f, h1, h2])]
    simp [f]
  simp_rw [h1]
  rw [keyMeasure, integral_fintype_prod_eq_prod f,
    hprod (fun j => ∫ x, f j x ∂uniformUnitMeasure) (fun j h1 h2 => by simp [f, h1, h2])]
  simp [f, sq]

/-! ### 6. Self-contained tail bound (extreme-point induction, no majorization) -/

private def shiftWeight {R : Type*} [DecidableEq R] (w : R → ℝ) (j₁ j₂ : R) (δ : ℝ) (j : R) : ℝ :=
  w j - (if j = j₁ then δ else 0) + (if j = j₂ then δ else 0)

private lemma shiftWeight_props {R : Type*} [Fintype R] [DecidableEq R]
    {w : R → ℝ} {C : ℝ} (hw0 : ∀ j, 0 ≤ w j) (hwC : ∀ j, w j ≤ C)
    {j₁ j₂ : R} (hne : j₁ ≠ j₂)
    (h1 : 0 < w j₁ ∧ w j₁ < C) (h2 : 0 < w j₂ ∧ w j₂ < C) :
    let δ := min (w j₁) (C - w j₂)
    let w' := shiftWeight w j₁ j₂ δ
    0 < δ ∧ (∀ j, 0 ≤ w' j) ∧ (∀ j, w' j ≤ C) ∧ (∑ j, w' j = ∑ j, w j) ∧
      (Finset.univ.filter (fun j => 0 < w' j ∧ w' j < C)).card <
        (Finset.univ.filter (fun j => 0 < w j ∧ w j < C)).card := by
  intro δ w'
  have hδpos : 0 < δ := lt_min h1.1 (sub_pos.mpr h2.2)
  have hδ1 : δ ≤ w j₁ := min_le_left _ _
  have hδ2 : δ ≤ C - w j₂ := min_le_right _ _
  refine ⟨hδpos, ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp [w', shiftWeight]
    by_cases hj1 : j = j₁
    · subst hj1; simp [hne]; linarith
    · by_cases hj2 : j = j₂
      · subst hj2; simp [hj1]; linarith
      · simp [hj1, hj2, hw0 j]
  · intro j
    dsimp [w', shiftWeight]
    by_cases hj1 : j = j₁
    · subst hj1; simp [hne]; linarith
    · by_cases hj2 : j = j₂
      · subst hj2; simp [hj1]; linarith
      · simp [hj1, hj2, hwC j]
  · dsimp [w', shiftWeight]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · rcases le_total (w j₁) (C - w j₂) with hle | hle
      · refine ⟨j₁, by simp [h1], ?_⟩
        have hδeq : δ = w j₁ := min_eq_left hle
        simp [w', shiftWeight, hne, hδeq]
      · refine ⟨j₂, by simp [h2], ?_⟩
        have hδeq : δ = C - w j₂ := min_eq_right hle
        simp [w', shiftWeight, hne.symm, hδeq]
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_cases hj1 : j = j₁
      · exact hj1 ▸ h1
      · by_cases hj2 : j = j₂
        · exact hj2 ▸ h2
        · simpa [w', shiftWeight, hj1, hj2] using hj

private lemma tail_bound_extreme_two {R : Type*} [Fintype R] [DecidableEq R]
    {a_hat μ : ℝ} (ha_half : a_hat ≤ 1 / 2) (hμ0 : 0 ≤ μ) (hμa : μ < a_hat)
    {v : R → ℝ} (hv0 : ∀ j, 0 ≤ v j) (hvC : ∀ j, v j ≤ 1 - a_hat)
    (hv_sum : ∑ j, v j = 1 - μ)
    (hKle : (Finset.univ.filter (fun j => 0 < v j ∧ v j < 1 - a_hat)).card ≤ 1) :
    ∃ j₁ j₂ : R, j₁ ≠ j₂ ∧ v j₁ = 1 - a_hat ∧ v j₂ = a_hat - μ ∧
      ∀ j, j ≠ j₁ → j ≠ j₂ → v j = 0 := by
  set C := 1 - a_hat
  have hCpos : 0 < C := by dsimp [C]; linarith
  have hClt : C < 1 - μ := by dsimp [C]; linarith
  have hle2C : 1 - μ ≤ 2 * C := by dsimp [C]; linarith
  set K := Finset.univ.filter (fun j => 0 < v j ∧ v j < C)
  set A := Finset.univ.filter (fun j => v j = C)
  have hdisj : Disjoint A K := Finset.disjoint_filter.mpr fun j _ hA hK => by linarith
  have hzero_out : ∀ j, j ∉ A → j ∉ K → v j = 0 := by
    intro j hjA hjK
    simp only [A, K, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hjA hjK
    have h0 := hv0 j
    have hC := hvC j
    by_contra hne0
    have hpos : 0 < v j := lt_of_le_of_ne h0 (Ne.symm hne0)
    exact hjA (le_antisymm hC (hjK hpos))
  have hsum_AK : (A.card : ℝ) * C + ∑ j ∈ K, v j = 1 - μ := by
    have h1 : ∑ j ∈ A ∪ K, v j = ∑ j : R, v j := by
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      rw [Finset.mem_union, not_or] at hj
      exact hzero_out j hj.1 hj.2
    have hA_sum : ∑ j ∈ A, v j = (A.card : ℝ) * C := by
      calc ∑ j ∈ A, v j = ∑ _j ∈ A, C :=
            Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
        _ = (A.card : ℝ) * C := by simp
    rw [← hv_sum, ← h1, Finset.sum_union hdisj, hA_sum]
  have hK_nn : 0 ≤ ∑ j ∈ K, v j := Finset.sum_nonneg fun j _ => hv0 j
  have hK_lt : ∑ j ∈ K, v j < C := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hKle with hk0 | hk1
    · rw [Finset.card_eq_zero.mp hk0, Finset.sum_empty]; exact hCpos
    · rcases Finset.card_eq_one.mp hk1 with ⟨j₂, hj₂⟩
      have hmem : j₂ ∈ K := hj₂ ▸ Finset.mem_singleton_self j₂
      rw [hj₂, Finset.sum_singleton]
      exact (Finset.mem_filter.mp hmem).2.2
  have hA_pos : 0 < A.card := by
    by_contra h0
    have : A.card = 0 := Nat.eq_zero_of_not_pos h0
    rw [this, Nat.cast_zero, zero_mul, zero_add] at hsum_AK
    linarith
  have hA_le2 : A.card ≤ 2 := by
    by_contra hgt
    have h3 : (3 : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    have h3C : 3 * C ≤ (A.card : ℝ) * C := mul_le_mul_of_nonneg_right h3 hCpos.le
    linarith
  rcases (by omega : A.card = 1 ∨ A.card = 2) with hA1 | hA2
  · rcases Finset.card_eq_one.mp hA1 with ⟨j₁, hj₁⟩
    have hKs : ∑ j ∈ K, v j = a_hat - μ := by
      rw [hA1, Nat.cast_one, one_mul] at hsum_AK
      dsimp [C] at hsum_AK; linarith
    have hKne : K.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hKs
      linarith
    have hK1 : K.card = 1 := le_antisymm hKle (Finset.card_pos.mpr hKne)
    rcases Finset.card_eq_one.mp hK1 with ⟨j₂, hj₂⟩
    have hj₁A : j₁ ∈ A := by rw [hj₁]; exact Finset.mem_singleton_self j₁
    have hj₂K : j₂ ∈ K := by rw [hj₂]; exact Finset.mem_singleton_self j₂
    have hne : j₁ ≠ j₂ := fun h => Finset.disjoint_left.mp hdisj hj₁A (h ▸ hj₂K)
    refine ⟨j₁, j₂, hne, (Finset.mem_filter.mp hj₁A).2, ?_, ?_⟩
    · rwa [hj₂, Finset.sum_singleton] at hKs
    · intro j h1 h2
      exact hzero_out j (by simp [hj₁, h1]) (by simp [hj₂, h2])
  · rcases Finset.card_eq_two.mp hA2 with ⟨j₁, j₂, hne, hAeq⟩
    have hA2' : 2 * C + ∑ j ∈ K, v j = 1 - μ := by
      simpa [hA2] using hsum_AK
    have hKs0 : ∑ j ∈ K, v j = 0 := by linarith
    have hCeq : C = a_hat - μ := by dsimp [C] at hA2' ⊢; linarith
    have hKemp : K = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hpos : 0 < v j := (Finset.mem_filter.mp hj).2.1
      have hle : v j ≤ ∑ k ∈ K, v k := Finset.single_le_sum (fun k _ => hv0 k) hj
      linarith
    have hj₁A : j₁ ∈ A := by rw [hAeq]; simp
    have hj₂A : j₂ ∈ A := by rw [hAeq]; simp
    refine ⟨j₁, j₂, hne, (Finset.mem_filter.mp hj₁A).2,
      (Finset.mem_filter.mp hj₂A).2.trans hCeq, ?_⟩
    intro j h1 h2
    exact hzero_out j (by simp [hAeq, h1, h2]) (by simp [hKemp])

private lemma tail_bound_two_pointwise {a_hat μ eb y₁ y₂ : ℝ}
    (ha_half : a_hat ≤ 1 / 2) (hμ0 : 0 ≤ μ) (hμa : μ < a_hat)
    (heb : eb = 0 ∨ eb = 1) (hy1 : y₁ = 0 ∨ y₁ = 1) (hy2 : y₂ = 0 ∨ y₂ = 1) :
    max (a_hat - μ * eb - ((1 - a_hat) * (1 - y₁) + (a_hat - μ) * (1 - y₂))) 0 =
      (a_hat - μ) * (y₁ * y₂) + μ * (1 - eb) * y₁ := by
  rcases hy1 with rfl | rfl <;> rcases hy2 with rfl | rfl <;> rcases heb with rfl | rfl <;>
    simp only [mul_zero, mul_one, sub_zero, sub_self, add_zero, zero_add]
  · exact max_eq_right (by linarith)
  · exact max_eq_right (by linarith)
  · exact max_eq_right (by linarith)
  · exact max_eq_right (by linarith)
  · rw [max_eq_left (by linarith)]; ring
  · exact max_eq_right (by linarith)
  · rw [max_eq_left (by linarith)]; ring
  · exact max_eq_left (by linarith)

private lemma tail_bound
    {R Ω : Type*} [Fintype R] [DecidableEq R] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : R → Ω → ℝ) (p : ℝ)
    (hY_meas : ∀ j, Measurable (Y j))
    (hY_01 : ∀ j ω, Y j ω = 0 ∨ Y j ω = 1)
    (hY_mean : ∀ j, ∫ ω, Y j ω ∂P = p)
    (hY_pair : ∀ j₁ j₂, j₁ ≠ j₂ → ∫ ω, Y j₁ ω * Y j₂ ω ∂P = p ^ 2)
    {a_hat μ eb : ℝ}
    (ha_pos : 0 < a_hat) (ha_half : a_hat ≤ 1 / 2)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 - a_hat)
    (heb : eb = 0 ∨ eb = 1)
    (w : R → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hwC : ∀ j, w j ≤ 1 - a_hat)
    (hw_sum : ∑ j, w j = 1 - μ) :
    ∫ ω, max (a_hat - μ * eb - ∑ j, w j * (1 - Y j ω)) 0 ∂P ≤
      (a_hat - min a_hat μ) * p ^ 2 + min a_hat μ * (1 - eb) * p := by
  have hY_int : ∀ j, Integrable (Y j) P := fun j =>
    Integrable.of_bound (hY_meas j).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        rcases hY_01 j ω with h | h <;> simp [h])
  have hY_pair_int : ∀ j₁ j₂, Integrable (fun ω => Y j₁ ω * Y j₂ ω) P := fun j₁ j₂ =>
    Integrable.of_bound ((hY_meas j₁).mul (hY_meas j₂)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        rcases hY_01 j₁ ω with h1 | h1 <;> rcases hY_01 j₂ ω with h2 | h2 <;> simp [h1, h2])
  have hmax_int : ∀ v : R → ℝ,
      Integrable (fun ω => max (a_hat - μ * eb - ∑ j, v j * (1 - Y j ω)) 0) P := fun v => by
    have hsum : Integrable (fun ω => ∑ j, v j * (1 - Y j ω)) P :=
      integrable_finset_sum _ fun j _ => ((integrable_const 1).sub (hY_int j)).const_mul (v j)
    exact ((integrable_const (a_hat - μ * eb)).sub hsum).sup (integrable_const 0)
  have hY_nn : ∀ j ω, 0 ≤ Y j ω := fun j ω => by
    rcases hY_01 j ω with h | h <;> linarith
  have h1Y_nn : ∀ j ω, 0 ≤ 1 - Y j ω := fun j ω => by
    rcases hY_01 j ω with h | h <;> linarith
  by_cases haμ : a_hat ≤ μ
  · rw [min_eq_left haμ, sub_self, zero_mul, zero_add]
    rcases heb with rfl | rfl
    · simp only [mul_zero, sub_zero, mul_one]
      set S := 1 - μ
      have haS : a_hat ≤ S := by linarith
      have hSpos : 0 < S := lt_of_lt_of_le ha_pos haS
      have hratio_le : a_hat / S ≤ 1 := (div_le_one hSpos).mpr haS
      have hratio_nn : 0 ≤ a_hat / S := div_nonneg ha_pos.le hSpos.le
      have hrhs_int : Integrable (fun ω => (a_hat / S) * ∑ j, w j * Y j ω) P :=
        (integrable_finset_sum _ fun j _ => (hY_int j).const_mul (w j)).const_mul _
      calc ∫ ω, max (a_hat - ∑ j, w j * (1 - Y j ω)) 0 ∂P
          ≤ ∫ ω, (a_hat / S) * ∑ j, w j * Y j ω ∂P := by
            refine integral_mono (by simpa using hmax_int w) hrhs_int fun ω => ?_
            have hsum_nn : 0 ≤ ∑ j, w j * (1 - Y j ω) :=
              Finset.sum_nonneg fun j _ => mul_nonneg (hw0 j) (h1Y_nn j ω)
            have hsumY_nn : 0 ≤ ∑ j, w j * Y j ω :=
              Finset.sum_nonneg fun j _ => mul_nonneg (hw0 j) (hY_nn j ω)
            have hsplit : ∑ j, w j * (1 - Y j ω) = S - ∑ j, w j * Y j ω := by
              simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hw_sum]
            have hmul : (a_hat / S) * ∑ j, w j * (1 - Y j ω) ≤ ∑ j, w j * (1 - Y j ω) := by
              simpa only [one_mul] using mul_le_mul_of_nonneg_right hratio_le hsum_nn
            have hid : (a_hat / S) * S = a_hat := div_mul_cancel₀ a_hat hSpos.ne'
            refine max_le ?_ (mul_nonneg hratio_nn hsumY_nn)
            rw [hsplit, mul_sub, hid] at hmul
            linarith
        _ = (a_hat / S) * ∑ j, w j * p := by
            rw [integral_const_mul, integral_finset_sum _ fun j _ => (hY_int j).const_mul (w j)]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [integral_const_mul, hY_mean j]
        _ = a_hat * p := by
            rw [← Finset.sum_mul, hw_sum]
            change (a_hat / S) * (S * p) = a_hat * p
            rw [← mul_assoc, div_mul_cancel₀ a_hat hSpos.ne']
    · simp only [mul_one, sub_self, mul_zero, zero_mul]
      have hzero : ∀ ω, max (a_hat - μ - ∑ j, w j * (1 - Y j ω)) 0 = 0 := fun ω => by
        have hsum_nn : 0 ≤ ∑ j, w j * (1 - Y j ω) :=
          Finset.sum_nonneg fun j _ => mul_nonneg (hw0 j) (h1Y_nn j ω)
        exact max_eq_right (by linarith)
      simp [hzero]
  · have hμa : μ < a_hat := lt_of_not_ge haμ
    rw [min_eq_right hμa.le]
    set C := 1 - a_hat
    suffices hmain : ∀ n : ℕ, ∀ v : R → ℝ,
        (Finset.univ.filter (fun j => 0 < v j ∧ v j < C)).card = n →
        (∀ j, 0 ≤ v j) → (∀ j, v j ≤ C) → ∑ j, v j = 1 - μ →
        ∫ ω, max (a_hat - μ * eb - ∑ j, v j * (1 - Y j ω)) 0 ∂P ≤
          (a_hat - μ) * p ^ 2 + μ * (1 - eb) * p from
      hmain _ w rfl hw0 hwC hw_sum
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hcard hv0 hvC hv_sum
      set K := Finset.univ.filter (fun j => 0 < v j ∧ v j < C)
      by_cases hK2 : 1 < K.card
      · rcases Finset.one_lt_card.mp hK2 with ⟨j₁, hj₁, j₂, hj₂, hne⟩
        have h1 : 0 < v j₁ ∧ v j₁ < C := (Finset.mem_filter.mp hj₁).2
        have h2 : 0 < v j₂ ∧ v j₂ < C := (Finset.mem_filter.mp hj₂).2
        set δ₁ := min (v j₁) (C - v j₂)
        set δ₂ := min (v j₂) (C - v j₁)
        set v₁ := shiftWeight v j₁ j₂ δ₁
        set v₂ := shiftWeight v j₂ j₁ δ₂
        obtain ⟨hδ₁, hv₁0, hv₁C, hv₁s, hv₁k⟩ := shiftWeight_props hv0 hvC hne h1 h2
        obtain ⟨hδ₂, hv₂0, hv₂C, hv₂s, hv₂k⟩ := shiftWeight_props hv0 hvC hne.symm h2 h1
        set l₁ := δ₂ / (δ₁ + δ₂)
        set l₂ := δ₁ / (δ₁ + δ₂)
        have hδsum : 0 < δ₁ + δ₂ := add_pos hδ₁ hδ₂
        have hl₁ : 0 ≤ l₁ := div_nonneg hδ₂.le hδsum.le
        have hl₂ : 0 ≤ l₂ := div_nonneg hδ₁.le hδsum.le
        have hlsum : l₁ + l₂ = 1 := by
          dsimp [l₁, l₂]; field_simp [hδsum.ne']; ring
        have hcomb : ∀ j, l₁ * v₁ j + l₂ * v₂ j = v j := by
          intro j
          dsimp [l₁, l₂, v₁, v₂, shiftWeight]
          by_cases hj1 : j = j₁
          · subst hj1; simp [hne]; field_simp [hδsum.ne']; ring
          · by_cases hj2 : j = j₂
            · subst hj2; simp [hj1]; field_simp [hδsum.ne']; ring
            · simp [hj1, hj2]; field_simp [hδsum.ne']; ring
        have hih1 := ih _ (hcard ▸ hv₁k) v₁ rfl hv₁0 hv₁C (hv₁s.trans hv_sum)
        have hih2 := ih _ (hcard ▸ hv₂k) v₂ rfl hv₂0 hv₂C (hv₂s.trans hv_sum)
        set B := (a_hat - μ) * p ^ 2 + μ * (1 - eb) * p
        calc ∫ ω, max (a_hat - μ * eb - ∑ j, v j * (1 - Y j ω)) 0 ∂P
            ≤ ∫ ω, (l₁ * max (a_hat - μ * eb - ∑ j, v₁ j * (1 - Y j ω)) 0 +
                l₂ * max (a_hat - μ * eb - ∑ j, v₂ j * (1 - Y j ω)) 0) ∂P := by
              refine integral_mono (hmax_int v)
                (((hmax_int v₁).const_mul l₁).add ((hmax_int v₂).const_mul l₂)) fun ω => ?_
              have hu : a_hat - μ * eb - ∑ j, v j * (1 - Y j ω) =
                  l₁ * (a_hat - μ * eb - ∑ j, v₁ j * (1 - Y j ω)) +
                  l₂ * (a_hat - μ * eb - ∑ j, v₂ j * (1 - Y j ω)) := by
                have hs : ∑ j, v j * (1 - Y j ω) =
                    l₁ * ∑ j, v₁ j * (1 - Y j ω) + l₂ * ∑ j, v₂ j * (1 - Y j ω) := by
                  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [← hcomb j]; ring
                rw [hs]
                linear_combination -(a_hat - μ * eb) * hlsum
              have hm1 : a_hat - μ * eb - ∑ j, v₁ j * (1 - Y j ω) ≤
                  max (a_hat - μ * eb - ∑ j, v₁ j * (1 - Y j ω)) 0 := le_max_left _ _
              have hm2 : a_hat - μ * eb - ∑ j, v₂ j * (1 - Y j ω) ≤
                  max (a_hat - μ * eb - ∑ j, v₂ j * (1 - Y j ω)) 0 := le_max_left _ _
              have hn1 : 0 ≤ max (a_hat - μ * eb - ∑ j, v₁ j * (1 - Y j ω)) 0 := le_max_right _ _
              have hn2 : 0 ≤ max (a_hat - μ * eb - ∑ j, v₂ j * (1 - Y j ω)) 0 := le_max_right _ _
              have hle1 := mul_le_mul_of_nonneg_left hm1 hl₁
              have hle2 := mul_le_mul_of_nonneg_left hm2 hl₂
              exact max_le (by linarith)
                (add_nonneg (mul_nonneg hl₁ hn1) (mul_nonneg hl₂ hn2))
          _ = l₁ * ∫ ω, max (a_hat - μ * eb - ∑ j, v₁ j * (1 - Y j ω)) 0 ∂P +
              l₂ * ∫ ω, max (a_hat - μ * eb - ∑ j, v₂ j * (1 - Y j ω)) 0 ∂P := by
              rw [integral_add ((hmax_int v₁).const_mul l₁) ((hmax_int v₂).const_mul l₂),
                integral_const_mul, integral_const_mul]
          _ ≤ l₁ * B + l₂ * B :=
              add_le_add (mul_le_mul_of_nonneg_left hih1 hl₁)
                (mul_le_mul_of_nonneg_left hih2 hl₂)
          _ = B := by linear_combination B * hlsum
      · have hKle : K.card ≤ 1 := Nat.le_of_not_lt hK2
        rcases tail_bound_extreme_two ha_half hμ0 hμa hv0 hvC hv_sum hKle with
          ⟨j₁, j₂, hne, hvj₁, hvj₂, hvrest⟩
        have hpw : ∀ ω, max (a_hat - μ * eb - ∑ j, v j * (1 - Y j ω)) 0 =
            (a_hat - μ) * (Y j₁ ω * Y j₂ ω) + μ * (1 - eb) * Y j₁ ω := by
          intro ω
          have hsum2 : ∑ j, v j * (1 - Y j ω) =
              (1 - a_hat) * (1 - Y j₁ ω) + (a_hat - μ) * (1 - Y j₂ ω) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁),
              ← Finset.add_sum_erase (Finset.univ.erase j₁) _
                (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
              Finset.sum_eq_zero (fun j hj => by
                simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
                rw [hvrest j hj.2 hj.1, zero_mul]),
              add_zero, hvj₁, hvj₂]
          rw [hsum2]
          exact tail_bound_two_pointwise ha_half hμ0 hμa heb (hY_01 j₁ ω) (hY_01 j₂ ω)
        simp_rw [hpw]
        rw [integral_add ((hY_pair_int j₁ j₂).const_mul (a_hat - μ))
              ((hY_int j₁).const_mul (μ * (1 - eb))),
          integral_const_mul, integral_const_mul, hY_pair j₁ j₂ hne, hY_mean j₁]

/-! ### 7. Exact bin moments matching `momI0`, `momI1`, `momI2` -/

private noncomputable def rivalWt (e : Fin 2) (θ : ℝ) : ℝ :=
  if e = 1 then θ else 1 - θ

private lemma measurableSet_keyBin (τ : Fin 4) : MeasurableSet (keyBin τ) := by
  fin_cases τ <;> simp [keyBin, measurableSet_Ico, measurableSet_Icc]

private lemma keyBin_subset_Icc (τ : Fin 4) : keyBin τ ⊆ Set.Icc (0 : ℝ) 1 := by
  fin_cases τ <;> intro θ hθ <;> simp only [keyBin, Set.mem_Ico, Set.mem_Icc] at hθ ⊢ <;>
    constructor <;> linarith

private lemma keyClassOfKey_eq_of_mem_keyBin {τ : Fin 4} {θ : ℝ} (hθ : θ ∈ keyBin τ) :
    keyClassOfKey θ = τ := by
  fin_cases τ <;> simp only [keyBin, Set.mem_Ico, Set.mem_Icc, keyClassOfKey] at hθ ⊢ <;>
    split_ifs <;> first | rfl | linarith

private lemma Icc_eq_biUnion_keyBin :
    Set.Icc (0 : ℝ) 1 = ⋃ τ ∈ (Finset.univ : Finset (Fin 4)), keyBin τ := by
  ext θ
  simp only [Set.mem_Icc, Set.mem_iUnion, Finset.mem_univ]
  constructor
  · rintro ⟨h0, h1⟩
    by_cases ha : θ < 9 / 100
    · exact ⟨0, trivial, h0, ha⟩
    · by_cases hb : θ < 24 / 100
      · exact ⟨1, trivial, le_of_not_gt ha, hb⟩
      · by_cases hc : θ < 1 / 2
        · exact ⟨2, trivial, le_of_not_gt hb, hc⟩
        · exact ⟨3, trivial, le_of_not_gt hc, h1⟩
  · rintro ⟨τ, _, hτ⟩
    exact keyBin_subset_Icc τ hτ

private lemma pairwiseDisjoint_keyBin :
    ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint keyBin := by
  intro τ₁ _ τ₂ _ hne
  refine Set.disjoint_left.mpr fun θ h1 h2 => hne ?_
  rw [← keyClassOfKey_eq_of_mem_keyBin h1, ← keyClassOfKey_eq_of_mem_keyBin h2]

private lemma integrableOn_keyBin_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (τ : Fin 4) :
    IntegrableOn f (keyBin τ) volume :=
  (hf.integrableOn_Icc (a := 0) (b := 1)).mono_set (keyBin_subset_Icc τ)

private lemma continuous_rivalWt (e : Fin 2) : Continuous (rivalWt e) := by
  fin_cases e
  · simpa [rivalWt] using continuous_const.sub continuous_id
  · simpa [rivalWt] using continuous_id

private lemma integral_keyBin_pow (τ : Fin 4) (m : ℕ) :
    ∫ θ in keyBin τ, θ ^ m =
      (keyCutPoint τ.succ ^ (m + 1) - keyCutPoint τ.castSucc ^ (m + 1)) / (m + 1 : ℝ) := by
  have hIco : ∀ a b : ℝ, a ≤ b →
      ∫ θ in Set.Ico a b, θ ^ m = (b ^ (m + 1) - a ^ (m + 1)) / (m + 1 : ℝ) := by
    intro a b hab
    rw [← integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab, integral_pow]
  fin_cases τ
  · exact hIco 0 (9 / 100) (by norm_num)
  · exact hIco (9 / 100) (24 / 100) (by norm_num)
  · exact hIco (24 / 100) (1 / 2) (by norm_num)
  · change ∫ θ in Set.Icc (1 / 2 : ℝ) 1, θ ^ m =
      (1 ^ (m + 1) - (1 / 2 : ℝ) ^ (m + 1)) / (m + 1 : ℝ)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num), integral_pow]

private lemma integral_keyBin_pow_wt (τ : Fin 4) (e : Fin 2) (m : ℕ) :
    ∫ θ in keyBin τ, θ ^ m * rivalWt e θ =
      if e = 1 then
        (keyCutPoint τ.succ ^ (m + 2) - keyCutPoint τ.castSucc ^ (m + 2)) / (m + 2 : ℝ)
      else
        (keyCutPoint τ.succ ^ (m + 1) - keyCutPoint τ.castSucc ^ (m + 1)) / (m + 1 : ℝ) -
        (keyCutPoint τ.succ ^ (m + 2) - keyCutPoint τ.castSucc ^ (m + 2)) / (m + 2 : ℝ) := by
  fin_cases e
  · simp only [rivalWt, Fin.zero_eta, Fin.isValue, zero_ne_one, ↓reduceIte]
    have hfun : (fun θ : ℝ => θ ^ m * (1 - θ)) = fun θ => θ ^ m - θ ^ (m + 1) := by
      ext θ; ring
    rw [hfun, integral_sub (integrableOn_keyBin_of_continuous (continuous_pow m) τ)
      (integrableOn_keyBin_of_continuous (continuous_pow (m + 1)) τ),
      integral_keyBin_pow, integral_keyBin_pow]
    push_cast
    ring
  · simp only [rivalWt, Fin.mk_one, ↓reduceIte]
    have hfun : (fun θ : ℝ => θ ^ m * θ) = fun θ => θ ^ (m + 1) := by
      ext θ; ring
    rw [hfun, integral_keyBin_pow]
    push_cast
    ring

private lemma mom_den_val : MOM_DEN = 1200000000 := rfl

private lemma integral_keyBin_mom0 (τ : Fin 4) (e : Fin 2) :
    ∫ θ in keyBin τ, θ ^ 0 * rivalWt e θ =
      (momI0 (2 * τ.val + e.val) : ℝ) / (MOM_DEN : ℝ) := by
  rw [integral_keyBin_pow_wt, mom_den_val]
  fin_cases τ <;> fin_cases e
  · rw [show momI0 (2 * 0 + 0) = 103140000 from rfl]; norm_num [keyCutPoint]
  · rw [show momI0 (2 * 0 + 1) = 4860000 from rfl]; norm_num [keyCutPoint]
  · rw [show momI0 (2 * 1 + 0) = 150300000 from rfl]; norm_num [keyCutPoint]
  · rw [show momI0 (2 * 1 + 1) = 29700000 from rfl]; norm_num [keyCutPoint]
  · rw [show momI0 (2 * 2 + 0) = 196560000 from rfl]; norm_num [keyCutPoint]
  · rw [show momI0 (2 * 2 + 1) = 115440000 from rfl]; norm_num [keyCutPoint]
  · rw [show momI0 (2 * 3 + 0) = 150000000 from rfl]; norm_num [keyCutPoint]
  · rw [show momI0 (2 * 3 + 1) = 450000000 from rfl]; norm_num [keyCutPoint]

private lemma integral_keyBin_mom1 (τ : Fin 4) (e : Fin 2) :
    ∫ θ in keyBin τ, θ ^ 1 * rivalWt e θ =
      (momI1 (2 * τ.val + e.val) : ℝ) / (MOM_DEN : ℝ) := by
  rw [integral_keyBin_pow_wt, mom_den_val]
  fin_cases τ <;> fin_cases e
  · rw [show momI1 (2 * 0 + 0) = 4568400 from rfl]; norm_num [keyCutPoint]
  · rw [show momI1 (2 * 0 + 1) = 291600 from rfl]; norm_num [keyCutPoint]
  · rw [show momI1 (2 * 1 + 0) = 24462000 from rfl]; norm_num [keyCutPoint]
  · rw [show momI1 (2 * 1 + 1) = 5238000 from rfl]; norm_num [keyCutPoint]
  · rw [show momI1 (2 * 2 + 0) = 70969600 from rfl]; norm_num [keyCutPoint]
  · rw [show momI1 (2 * 2 + 1) = 44470400 from rfl]; norm_num [keyCutPoint]
  · rw [show momI1 (2 * 3 + 0) = 100000000 from rfl]; norm_num [keyCutPoint]
  · rw [show momI1 (2 * 3 + 1) = 350000000 from rfl]; norm_num [keyCutPoint]

private lemma integral_keyBin_mom2 (τ : Fin 4) (e : Fin 2) :
    ∫ θ in keyBin τ, θ ^ 2 * rivalWt e θ =
      (momI2 (2 * τ.val + e.val) : ℝ) / (MOM_DEN : ℝ) := by
  rw [integral_keyBin_pow_wt, mom_den_val]
  fin_cases τ <;> fin_cases e
  · rw [show momI2 (2 * 0 + 0) = 271917 from rfl]; norm_num [keyCutPoint]
  · rw [show momI2 (2 * 0 + 1) = 19683 from rfl]; norm_num [keyCutPoint]
  · rw [show momI2 (2 * 1 + 0) = 4262355 from rfl]; norm_num [keyCutPoint]
  · rw [show momI2 (2 * 1 + 1) = 975645 from rfl]; norm_num [keyCutPoint]
  · rw [show momI2 (2 * 2 + 0) = 26715728 from rfl]; norm_num [keyCutPoint]
  · rw [show momI2 (2 * 2 + 1) = 17754672 from rfl]; norm_num [keyCutPoint]
  · rw [show momI2 (2 * 3 + 0) = 68750000 from rfl]; norm_num [keyCutPoint]
  · rw [show momI2 (2 * 3 + 1) = 281250000 from rfl]; norm_num [keyCutPoint]

private lemma integral_keyBin_quad (τ : Fin 4) (e : Fin 2) (A0 A1 A2 : ℝ) :
    ∫ θ in keyBin τ, (A0 + A1 * θ + A2 * θ ^ 2) * rivalWt e θ =
      A0 * ((momI0 (2 * τ.val + e.val) : ℝ) / (MOM_DEN : ℝ)) +
      A1 * ((momI1 (2 * τ.val + e.val) : ℝ) / (MOM_DEN : ℝ)) +
      A2 * ((momI2 (2 * τ.val + e.val) : ℝ) / (MOM_DEN : ℝ)) := by
  have hfun : (fun θ : ℝ => (A0 + A1 * θ + A2 * θ ^ 2) * rivalWt e θ) =
      fun θ => (A0 * (θ ^ 0 * rivalWt e θ) + A1 * (θ ^ 1 * rivalWt e θ)) +
        A2 * (θ ^ 2 * rivalWt e θ) := by
    ext θ; ring
  have hi : ∀ m : ℕ, IntegrableOn (fun θ => θ ^ m * rivalWt e θ) (keyBin τ) volume := fun m =>
    integrableOn_keyBin_of_continuous ((continuous_pow m).mul (continuous_rivalWt e)) τ
  have hi0 : IntegrableOn (fun θ => A0 * (θ ^ 0 * rivalWt e θ)) (keyBin τ) volume :=
    (hi 0).const_mul A0
  have hi1 : IntegrableOn (fun θ => A1 * (θ ^ 1 * rivalWt e θ)) (keyBin τ) volume :=
    (hi 1).const_mul A1
  have hi2 : IntegrableOn (fun θ => A2 * (θ ^ 2 * rivalWt e θ)) (keyBin τ) volume :=
    (hi 2).const_mul A2
  have hi01 : IntegrableOn
      (fun θ => A0 * (θ ^ 0 * rivalWt e θ) + A1 * (θ ^ 1 * rivalWt e θ)) (keyBin τ) volume :=
    hi0.add hi1
  rw [hfun, integral_add hi01 hi2, integral_add hi0 hi1,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_keyBin_mom0, integral_keyBin_mom1, integral_keyBin_mom2]

/-! ### 8. Expected minorant lower bound -/

private noncomputable def minorantFn (a_hat : ℝ) (c0 c1 α β : Fin 4 → Fin 2 → ℝ)
    (τ : Fin 4) (e : Fin 2) (z : ℝ) : ℝ :=
  c0 τ e + c1 τ e * z - α τ e * max (a_hat - z) 0 - β τ e * max (z - 1 + a_hat) 0

private noncomputable def thetaLower (a_hat μ : ℝ) (c0 c1 α β : Fin 4 → Fin 2 → ℝ)
    (τ : Fin 4) (e : Fin 2) (θ : ℝ) : ℝ :=
  let eb : ℝ := if e = 1 then 1 else 0
  let r : ℝ := min a_hat μ
  c0 τ e + c1 τ e * ((1 - μ) * θ + μ * eb) -
    α τ e * ((a_hat - r) * (1 - θ) ^ 2 + r * (1 - eb) * (1 - θ)) -
    β τ e * ((a_hat - r) * θ ^ 2 + r * eb * θ)

private lemma continuous_thetaLower (a_hat μ : ℝ) (c0 c1 α β : Fin 4 → Fin 2 → ℝ)
    (τ : Fin 4) (e : Fin 2) :
    Continuous (thetaLower a_hat μ c0 c1 α β τ e) := by
  let eb : ℝ := if e = 1 then 1 else 0
  let r : ℝ := min a_hat μ
  change Continuous fun θ : ℝ =>
    c0 τ e + c1 τ e * ((1 - μ) * θ + μ * eb) -
      α τ e * ((a_hat - r) * (1 - θ) ^ 2 + r * (1 - eb) * (1 - θ)) -
      β τ e * ((a_hat - r) * θ ^ 2 + r * eb * θ)
  exact
    ((continuous_const.add
        (continuous_const.mul ((continuous_const.mul continuous_id).add continuous_const))).sub
      (continuous_const.mul
        ((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).add
          (continuous_const.mul (continuous_const.sub continuous_id))))).sub
      (continuous_const.mul
        ((continuous_const.mul (continuous_pow 2)).add
          (continuous_const.mul continuous_id)))

private lemma integral_keyBin_thetaLower (a_hat μ : ℝ) (c0 c1 α β : Fin 4 → Fin 2 → ℝ)
    (τ : Fin 4) (e : Fin 2) :
    ∫ θ in keyBin τ, rivalWt e θ * thetaLower a_hat μ c0 c1 α β τ e θ =
      muObjTerm a_hat μ c0 c1 α β τ e := by
  set eb : ℝ := if e = 1 then 1 else 0
  set r : ℝ := min a_hat μ
  let A0 := c0 τ e + c1 τ e * (μ * eb) - α τ e * ((a_hat - r) + r * (1 - eb))
  let A1 := c1 τ e * (1 - μ) + α τ e * (2 * (a_hat - r) + r * (1 - eb)) - β τ e * (r * eb)
  let A2 := -α τ e * (a_hat - r) - β τ e * (a_hat - r)
  have hfun : (fun θ => rivalWt e θ * thetaLower a_hat μ c0 c1 α β τ e θ) =
      fun θ => (A0 + A1 * θ + A2 * θ ^ 2) * rivalWt e θ := by
    ext θ
    dsimp [thetaLower, A0, A1, A2, eb, r]
    ring
  rw [hfun, integral_keyBin_quad]
  dsimp [muObjTerm, A0, A1, A2, eb, r]
  ring

private lemma integral_minorant_given_theta_e
    {R : Type*} [Fintype R] [DecidableEq R]
    {a_hat μ : ℝ} {c0 c1 α β : Fin 4 → Fin 2 → ℝ}
    (ha0 : 0 ≤ a_hat)
    (ha_pos : 0 < a_hat → a_hat ≤ 1 / 2 ∧ μ ≤ 1 - a_hat)
    (hαβ : ∀ τ e, 0 ≤ α τ e ∧ 0 ≤ β τ e)
    (hμ0 : 0 ≤ μ)
    (w : R → ℝ) (hw0 : ∀ j, 0 ≤ w j)
    (hwC : 0 < a_hat → ∀ j, w j ≤ 1 - a_hat)
    (hw_sum : ∑ j, w j = 1 - μ)
    (τ : Fin 4) (e : Fin 2) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    thetaLower a_hat μ c0 c1 α β τ e θ ≤
      ∫ ω : R → ℝ,
        minorantFn a_hat c0 c1 α β τ e
          (μ * (if e = 1 then (1 : ℝ) else 0) +
            ∑ j : R, w j * (if ω j < θ then (1 : ℝ) else 0))
        ∂(keyMeasure R) := by
  haveI := isProb_uniformUnitMeasure
  haveI := isProb_keyMeasure R
  set eb : ℝ := if e = 1 then 1 else 0
  have heb : eb = 0 ∨ eb = 1 := by dsimp [eb]; split_ifs <;> simp
  let X : R → (R → ℝ) → ℝ := fun j ω => if ω j < θ then 1 else 0
  let Y : R → (R → ℝ) → ℝ := fun j ω => 1 - X j ω
  let z : (R → ℝ) → ℝ := fun ω => μ * eb + ∑ j : R, w j * X j ω
  have hX_meas : ∀ j, Measurable (X j) := fun j =>
    Measurable.ite (measurableSet_lt (measurable_pi_apply j) measurable_const)
      measurable_const measurable_const
  have hY_meas : ∀ j, Measurable (Y j) := fun j => measurable_const.sub (hX_meas j)
  have hX_01 : ∀ j ω, X j ω = 0 ∨ X j ω = 1 := fun j ω => by
    dsimp [X]; split_ifs <;> simp
  have hY_01 : ∀ j ω, Y j ω = 0 ∨ Y j ω = 1 := fun j ω => by
    dsimp [Y]; rcases hX_01 j ω with h | h <;> simp [h]
  have hX_mean : ∀ j, ∫ ω, X j ω ∂(keyMeasure R) = θ := fun j => by
    simpa [X] using (integral_keyMeasure_eval (fun x => if x < θ then (1 : ℝ) else 0) j).trans
      (integral_uniform_lt hθ)
  have hX_pair : ∀ j₁ j₂, j₁ ≠ j₂ → ∫ ω, X j₁ ω * X j₂ ω ∂(keyMeasure R) = θ ^ 2 :=
    fun j₁ j₂ hne => by
      simpa [X, integral_uniform_lt hθ] using
        integral_keyMeasure_eval_mul (fun x => if x < θ then (1 : ℝ) else 0) hne
  have hY_mean : ∀ j, ∫ ω, Y j ω ∂(keyMeasure R) = 1 - θ := fun j => by
    simpa [Y, X] using
      (integral_keyMeasure_eval (fun x => 1 - if x < θ then (1 : ℝ) else 0) j).trans
        (integral_uniform_one_sub_lt hθ)
  have hY_pair : ∀ j₁ j₂, j₁ ≠ j₂ → ∫ ω, Y j₁ ω * Y j₂ ω ∂(keyMeasure R) = (1 - θ) ^ 2 :=
    fun j₁ j₂ hne => by
      simpa [Y, X, integral_uniform_one_sub_lt hθ] using
        integral_keyMeasure_eval_mul (fun x => 1 - if x < θ then (1 : ℝ) else 0) hne
  have hX_int : ∀ j, Integrable (X j) (keyMeasure R) := fun j =>
    Integrable.of_bound (hX_meas j).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by rcases hX_01 j ω with h | h <;> simp [h])
  have hz_int : Integrable z (keyMeasure R) :=
    (integrable_const _).add (integrable_finset_sum _ fun j _ => (hX_int j).const_mul (w j))
  have hL_int : Integrable (fun ω => max (a_hat - z ω) 0) (keyMeasure R) :=
    ((integrable_const a_hat).sub hz_int).sup (integrable_const 0)
  have hD_int : Integrable (fun ω => max (z ω - 1 + a_hat) 0) (keyMeasure R) :=
    ((hz_int.sub (integrable_const 1)).add (integrable_const a_hat)).sup (integrable_const 0)
  have hz_mean : ∫ ω, z ω ∂(keyMeasure R) = (1 - μ) * θ + μ * eb := by
    dsimp [z]
    rw [integral_add (integrable_const _)
        (integrable_finset_sum _ fun j _ => (hX_int j).const_mul (w j)),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_finset_sum _ fun j _ => (hX_int j).const_mul (w j)]
    have : ∑ j : R, ∫ ω, w j * X j ω ∂(keyMeasure R) = (1 - μ) * θ := by
      calc ∑ j : R, ∫ ω, w j * X j ω ∂(keyMeasure R)
          = ∑ j : R, w j * θ := Finset.sum_congr rfl fun j _ => by
              rw [integral_const_mul, hX_mean j]
        _ = (∑ j : R, w j) * θ := (Finset.sum_mul _ _ _).symm
        _ = (1 - μ) * θ := by rw [hw_sum]
    linarith
  set r := min a_hat μ
  have hL_le : ∫ ω, max (a_hat - z ω) 0 ∂(keyMeasure R) ≤
      (a_hat - r) * (1 - θ) ^ 2 + r * (1 - eb) * (1 - θ) := by
    rcases eq_or_lt_of_le ha0 with ha_eq | hap
    · have hr0 : r = 0 := by simp [r, ← ha_eq, min_eq_left hμ0]
      have hz0 : ∀ ω, 0 ≤ z ω := fun ω => by
        refine add_nonneg (mul_nonneg hμ0 (by rcases heb with h | h <;> linarith)) ?_
        exact Finset.sum_nonneg fun j _ =>
          mul_nonneg (hw0 j) (by rcases hX_01 j ω with h | h <;> linarith)
      have : ∀ ω, max (a_hat - z ω) 0 = 0 := fun ω => max_eq_right (by linarith [hz0 ω])
      simp_rw [this]
      simp [← ha_eq, hr0]
    · obtain ⟨hah, hμa⟩ := ha_pos hap
      have heq : ∀ ω, a_hat - z ω = a_hat - μ * eb - ∑ j, w j * (1 - Y j ω) := fun ω => by
        dsimp [z, Y]; simp only [sub_sub_cancel]; ring
      simp_rw [heq]
      exact tail_bound (keyMeasure R) Y (1 - θ) hY_meas hY_01 hY_mean hY_pair
        hap hah hμ0 hμa heb w hw0 (hwC hap) hw_sum
  have hD_le : ∫ ω, max (z ω - 1 + a_hat) 0 ∂(keyMeasure R) ≤
      (a_hat - r) * θ ^ 2 + r * eb * θ := by
    rcases eq_or_lt_of_le ha0 with ha_eq | hap
    · have hr0 : r = 0 := by simp [r, ← ha_eq, min_eq_left hμ0]
      have hz1 : ∀ ω, z ω ≤ 1 := fun ω => by
        have h1 : μ * eb ≤ μ := by
          rcases heb with h | h
          · simp [h, hμ0]
          · simp [h]
        have h2 : ∑ j, w j * X j ω ≤ ∑ j, w j := Finset.sum_le_sum fun j _ => by
          rcases hX_01 j ω with h | h <;> simp [h, hw0 j]
        dsimp [z]; linarith
      have : ∀ ω, max (z ω - 1 + a_hat) 0 = 0 := fun ω => max_eq_right (by linarith [hz1 ω])
      simp_rw [this]
      simp [← ha_eq, hr0]
    · obtain ⟨hah, hμa⟩ := ha_pos hap
      have heb' : 1 - eb = 0 ∨ 1 - eb = 1 := by rcases heb with h | h <;> simp [h]
      have heq : ∀ ω, z ω - 1 + a_hat = a_hat - μ * (1 - eb) - ∑ j, w j * (1 - X j ω) := by
        intro ω
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hw_sum]
        dsimp [z]; ring
      simp_rw [heq]
      simpa [sub_sub_cancel] using
        tail_bound (keyMeasure R) X θ hX_meas hX_01 hX_mean hX_pair
          hap hah hμ0 hμa heb' w hw0 (hwC hap) hw_sum
  have hexp : ∫ ω, minorantFn a_hat c0 c1 α β τ e (z ω) ∂(keyMeasure R) =
      c0 τ e + c1 τ e * ((1 - μ) * θ + μ * eb) -
        α τ e * (∫ ω, max (a_hat - z ω) 0 ∂(keyMeasure R)) -
        β τ e * (∫ ω, max (z ω - 1 + a_hat) 0 ∂(keyMeasure R)) := by
    have h0 : Integrable (fun _ : R → ℝ => c0 τ e) (keyMeasure R) := integrable_const _
    have h1 : Integrable (fun ω => c1 τ e * z ω) (keyMeasure R) := hz_int.const_mul _
    have h2 : Integrable (fun ω => α τ e * max (a_hat - z ω) 0) (keyMeasure R) :=
      hL_int.const_mul _
    have h3 : Integrable (fun ω => β τ e * max (z ω - 1 + a_hat) 0) (keyMeasure R) :=
      hD_int.const_mul _
    have h01 : Integrable (fun ω => c0 τ e + c1 τ e * z ω) (keyMeasure R) := h0.add h1
    have h012 : Integrable (fun ω => c0 τ e + c1 τ e * z ω - α τ e * max (a_hat - z ω) 0)
        (keyMeasure R) := h01.sub h2
    change ∫ ω, ((c0 τ e + c1 τ e * z ω) - α τ e * max (a_hat - z ω) 0) -
        β τ e * max (z ω - 1 + a_hat) 0 ∂(keyMeasure R) = _
    rw [integral_sub h012 h3, integral_sub h01 h2, integral_add h0 h1,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, hz_mean]
  change thetaLower a_hat μ c0 c1 α β τ e θ ≤
    ∫ ω, minorantFn a_hat c0 c1 α β τ e (z ω) ∂(keyMeasure R)
  rw [hexp]
  have ⟨hα, hβ⟩ := hαβ τ e
  have hαL := mul_le_mul_of_nonneg_left hL_le hα
  have hβD := mul_le_mul_of_nonneg_left hD_le hβ
  dsimp [thetaLower]
  change c0 τ e + c1 τ e * ((1 - μ) * θ + μ * eb) -
      α τ e * ((a_hat - r) * (1 - θ) ^ 2 + r * (1 - eb) * (1 - θ)) -
      β τ e * ((a_hat - r) * θ ^ 2 + r * eb * θ) ≤ _
  linarith

private lemma integral_minorant_keyMeasure
    {W : Type*} [Fintype W] [DecidableEq W]
    (d' : W → ℝ) (hd'0 : ∀ u, 0 ≤ d' u) (hd'M : ∀ u, d' u ≤ (66 : ℝ) / 100)
    (hd'sum : ∑ u, d' u = 1)
    {i₀ B : W} (hBi : B ≠ i₀)
    {a_hat : ℝ} {c0 c1 α β : Fin 4 → Fin 2 → ℝ}
    (ha0 : 0 ≤ a_hat)
    (ha_pos : 0 < a_hat → a_hat ≤ 1 - ((66 : ℝ) / 100) / (1 - d' i₀) ∧ a_hat ≤ 1 / 2)
    (hαβ : ∀ τ e, 0 ≤ α τ e ∧ 0 ≤ β τ e) :
    ∑ τ : Fin 4, ∑ e : Fin 2, muObjTerm a_hat (d' B / (1 - d' i₀)) c0 c1 α β τ e ≤
      ∫ ψ : W → ℝ,
        minorantFn a_hat c0 c1 α β
          (keyClassOfKey (ψ i₀))
          (if ψ B < ψ i₀ then 1 else 0)
          ((∑ u : W, if ψ u < ψ i₀ then d' u else 0) / (1 - d' i₀))
        ∂(keyMeasure W) := by
  haveI := isProb_uniformUnitMeasure
  let W₁ := {u : W // u ≠ i₀}
  let B₁ : W₁ := ⟨B, hBi⟩
  let R := {u : W₁ // u ≠ B₁}
  haveI := isProb_keyMeasure W₁
  haveI := isProb_keyMeasure R
  set S := 1 - d' i₀
  have hSpos : 0 < S := by have := hd'M i₀; dsimp [S]; linarith
  set μ := d' B / S
  let w : R → ℝ := fun r => d' r.1.1 / S
  have hμ0 : 0 ≤ μ := div_nonneg (hd'0 B) hSpos.le
  have hw0 : ∀ r, 0 ≤ w r := fun r => div_nonneg (hd'0 r.1.1) hSpos.le
  have hμM : μ ≤ ((66 : ℝ) / 100) / S := div_le_div_of_nonneg_right (hd'M B) hSpos.le
  have hwM : ∀ r, w r ≤ ((66 : ℝ) / 100) / S :=
    fun r => div_le_div_of_nonneg_right (hd'M r.1.1) hSpos.le
  have hw_sum : ∑ r : R, w r = 1 - μ := by
    have hs1 := sum_splitAt i₀ d'
    have hs2 := sum_splitAt B₁ (fun u : W₁ => d' u.1)
    have hrem : ∑ r : R, d' r.1.1 = S - d' B := by
      dsimp [S, B₁, R, W₁] at hs1 hs2 ⊢
      linarith
    dsimp [w, μ]
    rw [← Finset.sum_div, hrem, sub_div, div_self hSpos.ne']
  let eqv : (W → ℝ) ≃ᵐ ℝ × (ℝ × (R → ℝ)) :=
    (splitAtEquiv i₀).trans ((MeasurableEquiv.refl ℝ).prodCongr (splitAtEquiv B₁))
  have hmp : MeasurePreserving eqv (keyMeasure W)
      (uniformUnitMeasure.prod (uniformUnitMeasure.prod (keyMeasure R))) := by
    have h0 := ((MeasurePreserving.id uniformUnitMeasure).prod
      (measurePreserving_splitAt B₁)).comp (measurePreserving_splitAt i₀)
    have hfeq : (eqv : (W → ℝ) → ℝ × (ℝ × (R → ℝ))) =
        Prod.map id (splitAtEquiv B₁) ∘ splitAtEquiv i₀ := by
      funext ψ; rfl
    rwa [hfeq]
  let G : ℝ × (ℝ × (R → ℝ)) → ℝ := fun q =>
    minorantFn a_hat c0 c1 α β
      (keyClassOfKey q.1)
      (if q.2.1 < q.1 then 1 else 0)
      (μ * (if q.2.1 < q.1 then (1 : ℝ) else 0) +
        ∑ r : R, w r * (if q.2.2 r < q.1 then (1 : ℝ) else 0))
  have hcomp : ∀ ψ : W → ℝ,
      minorantFn a_hat c0 c1 α β
        (keyClassOfKey (ψ i₀))
        (if ψ B < ψ i₀ then 1 else 0)
        ((∑ u : W, if ψ u < ψ i₀ then d' u else 0) / S) = G (eqv ψ) := by
    intro ψ
    have hsum : (∑ u : W, if ψ u < ψ i₀ then d' u else 0) / S =
        μ * (if ψ B < ψ i₀ then (1 : ℝ) else 0) +
          ∑ r : R, w r * (if ψ r.1.1 < ψ i₀ then (1 : ℝ) else 0) := by
      rw [sum_splitAt i₀, sum_splitAt B₁]
      simp only [lt_irrefl, ↓reduceIte, zero_add, add_div, Finset.sum_div]
      congr 1
      · dsimp [μ, B₁]; split_ifs <;> ring
      · refine Finset.sum_congr rfl fun r _ => ?_
        dsimp [w]; split_ifs <;> ring
    rw [hsum]
    rfl
  let φ : ℝ × (ℝ × (R → ℝ)) → Fin 4 × Fin 2 × (R → Bool) := fun q =>
    (keyClassOfKey q.1, if q.2.1 < q.1 then 1 else 0, fun r => if q.2.2 r < q.1 then true else false)
  let Fdisc : Fin 4 × Fin 2 × (R → Bool) → ℝ := fun s =>
    minorantFn a_hat c0 c1 α β s.1 s.2.1
      (μ * (if s.2.1 = 1 then (1 : ℝ) else 0) +
        ∑ r : R, w r * (if s.2.2 r then (1 : ℝ) else 0))
  have hG_eq : G = fun q => Fdisc (φ q) := by
    funext q
    dsimp [G, Fdisc, φ]
    congr 1
    congr 1
    · by_cases h : q.2.1 < q.1 <;> simp [h]
    · refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h : q.2.2 r < q.1 <;> simp [h]
  have hφ_meas : Measurable φ := by
    refine (measurable_keyClassOfKey.comp measurable_fst).prodMk ?_
    refine (Measurable.ite
      (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst)
      measurable_const measurable_const).prodMk ?_
    exact measurable_pi_lambda _ fun r =>
      Measurable.ite
        (measurableSet_lt ((measurable_pi_apply r).comp (measurable_snd.comp measurable_snd))
          measurable_fst)
        measurable_const measurable_const
  have hG_int : Integrable G (uniformUnitMeasure.prod (uniformUnitMeasure.prod (keyMeasure R))) := by
    rw [hG_eq]
    exact integrable_of_finite_comp _ hφ_meas Fdisc
  have hG_slice_int : ∀ θ : ℝ,
      Integrable (fun p : ℝ × (R → ℝ) => G (θ, p)) (uniformUnitMeasure.prod (keyMeasure R)) := by
    intro θ
    have hφθ : Measurable (fun p : ℝ × (R → ℝ) => φ (θ, p)) :=
      hφ_meas.comp (measurable_const.prodMk measurable_id)
    have : (fun p : ℝ × (R → ℝ) => G (θ, p)) = fun p => Fdisc (φ (θ, p)) := by
      funext p; exact congrFun hG_eq (θ, p)
    rw [this]
    exact integrable_of_finite_comp _ hφθ Fdisc
  simp_rw [hcomp]
  rw [hmp.integral_comp' G, integral_prod G hG_int]
  let L : ℝ → ℝ := fun θ => ∑ e : Fin 2, rivalWt e θ * thetaLower a_hat μ c0 c1 α β (keyClassOfKey θ) e θ
  have hL_bin_int : ∀ τ : Fin 4, IntegrableOn L (keyBin τ) volume := by
    intro τ
    have hcont : Continuous (fun θ => ∑ e : Fin 2, rivalWt e θ * thetaLower a_hat μ c0 c1 α β τ e θ) :=
      continuous_finset_sum _ fun e _ =>
        (continuous_rivalWt e).mul (continuous_thetaLower a_hat μ c0 c1 α β τ e)
    refine (integrableOn_keyBin_of_continuous hcont τ).congr_fun (fun θ hθ => ?_)
      (measurableSet_keyBin τ)
    simp [L, keyClassOfKey_eq_of_mem_keyBin hθ]
  have hL_int : Integrable L uniformUnitMeasure := by
    rw [uniformUnitMeasure_eq]
    change IntegrableOn L (Set.Icc 0 1) volume
    rw [Icc_eq_biUnion_keyBin]
    exact integrableOn_finset_iUnion.mpr fun τ _ => hL_bin_int τ
  have hL_val : ∫ θ, L θ ∂uniformUnitMeasure =
      ∑ τ : Fin 4, ∑ e : Fin 2, muObjTerm a_hat μ c0 c1 α β τ e := by
    rw [uniformUnitMeasure_eq]
    change ∫ θ in Set.Icc (0 : ℝ) 1, L θ = _
    rw [Icc_eq_biUnion_keyBin, integral_biUnion_finset _ (fun τ _ => measurableSet_keyBin τ)
      pairwiseDisjoint_keyBin (fun τ _ => hL_bin_int τ)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hcongr : ∫ θ in keyBin τ, L θ =
        ∫ θ in keyBin τ, ∑ e : Fin 2, rivalWt e θ * thetaLower a_hat μ c0 c1 α β τ e θ :=
      setIntegral_congr_fun (measurableSet_keyBin τ) fun θ hθ => by
        simp [L, keyClassOfKey_eq_of_mem_keyBin hθ]
    have hterm_int : ∀ e ∈ (Finset.univ : Finset (Fin 2)),
        Integrable (fun θ => rivalWt e θ * thetaLower a_hat μ c0 c1 α β τ e θ)
          (volume.restrict (keyBin τ)) := fun e _ =>
      integrableOn_keyBin_of_continuous
        ((continuous_rivalWt e).mul (continuous_thetaLower a_hat μ c0 c1 α β τ e)) τ
    rw [hcongr, integral_finset_sum Finset.univ hterm_int]
    exact Finset.sum_congr rfl fun e _ => integral_keyBin_thetaLower a_hat μ c0 c1 α β τ e
  rw [← hL_val]
  refine integral_mono_ae hL_int hG_int.integral_prod_left ?_
  have hae_Icc : ∀ᵐ θ ∂uniformUnitMeasure, θ ∈ Set.Icc (0 : ℝ) 1 := by
    rw [uniformUnitMeasure_eq]
    exact ae_restrict_mem measurableSet_Icc
  refine hae_Icc.mono fun θ hθ => ?_
  dsimp only
  rw [integral_prod (fun p : ℝ × (R → ℝ) => G (θ, p)) (hG_slice_int θ)]
  let H : Fin 2 → ℝ := fun e =>
    ∫ ω : R → ℝ,
      minorantFn a_hat c0 c1 α β (keyClassOfKey θ) e
        (μ * (if e = 1 then (1 : ℝ) else 0) +
          ∑ r : R, w r * (if ω r < θ then (1 : ℝ) else 0))
      ∂(keyMeasure R)
  have hinner : ∀ θB : ℝ, ∫ ω : R → ℝ, G (θ, (θB, ω)) ∂(keyMeasure R) =
      H 1 * (if θB < θ then (1 : ℝ) else 0) + H 0 * (1 - if θB < θ then (1 : ℝ) else 0) := by
    intro θB
    by_cases h : θB < θ <;> simp [G, H, h]
  simp_rw [hinner]
  have hi1 : Integrable (fun θB : ℝ => H 1 * (if θB < θ then (1 : ℝ) else 0)) uniformUnitMeasure :=
    (integrable_uniform_lt θ).const_mul (H 1)
  have hi0 : Integrable (fun θB : ℝ => H 0 * (1 - if θB < θ then (1 : ℝ) else 0))
      uniformUnitMeasure :=
    ((integrable_const (1 : ℝ)).sub (integrable_uniform_lt θ)).const_mul (H 0)
  rw [integral_add hi1 hi0, integral_const_mul, integral_const_mul,
    integral_uniform_lt hθ, integral_uniform_one_sub_lt hθ]
  have hH : ∀ e : Fin 2, thetaLower a_hat μ c0 c1 α β (keyClassOfKey θ) e θ ≤ H e := fun e =>
    integral_minorant_given_theta_e ha0
      (fun hap => ⟨(ha_pos hap).2, by linarith only [(ha_pos hap).1, hμM]⟩)
      hαβ hμ0 w hw0
      (fun hap r => by linarith only [(ha_pos hap).1, hwM r])
      hw_sum (keyClassOfKey θ) e hθ
  have h0' : (1 - θ) * thetaLower a_hat μ c0 c1 α β (keyClassOfKey θ) 0 θ ≤ (1 - θ) * H 0 :=
    mul_le_mul_of_nonneg_left (hH 0) (sub_nonneg.mpr hθ.2)
  have h1' : θ * thetaLower a_hat μ c0 c1 α β (keyClassOfKey θ) 1 θ ≤ θ * H 1 :=
    mul_le_mul_of_nonneg_left (hH 1) hθ.1
  dsimp only [L]
  rw [Fin.sum_univ_two,
    show rivalWt 0 θ = 1 - θ by simp [rivalWt],
    show rivalWt 1 θ = θ by simp [rivalWt],
    mul_comm (H 1) θ, mul_comm (H 0) (1 - θ),
    add_comm (θ * H 1) ((1 - θ) * H 0)]
  exact add_le_add h0' h1'

end Helpers

theorem meshTestPasses_of_minorant
    {V : Type*} [Fintype V] [DecidableEq V]
    (hValid : paperCostTable.Valid)
    (d : V → ℝ) (hd : d ∈ stdSimplex ℝ V) (hdM : ∀ j : V, d j ≤ (66 : ℝ) / 100)
    (i : V) (hi : 0 < d i)
    (κ η : ℝ) (hκ : 0 ≤ κ) (hη : 0 ≤ η)
    (hmin : ∀ q ∈ Set.Icc (0 : ℝ) (7 / 2),
      ∀ μ : ℝ, 0 ≤ μ → μ ≤ min 1 (((66 : ℝ) / 100) / (1 - d i)) →
      ∃ (a_hat : ℝ) (c0 c1 α β : Fin 4 → Fin 2 → ℝ),
        0 ≤ a_hat ∧
        (0 < a_hat → a_hat ≤ 1 - ((66 : ℝ) / 100) / (1 - d i) ∧ a_hat ≤ 1 / 2) ∧
        (∀ τ e, 0 ≤ α τ e ∧ 0 ≤ β τ e) ∧
        (∀ (τ : Fin 4) (e : Fin 2) (x : ℝ), 0 ≤ x → x ≤ 1 - d i →
          ∀ (w : Fin 21 → ℝ), (∀ j, 0 ≤ w j) → (∑ j, w j = 1) →
            1 - Real.exp (-q) ≤ ∑ j : Fin 21, w j * meshPoint j.val →
            ∑ j : Fin 21, w j * meshPoint j.val ≤ min 1 q →
            let J : ℝ → ℝ := fun u => paperCostTable.eval τ e q u - paperCostTable.evalBaseline q * u
            let z : ℝ := x / (1 - d i)
            c0 τ e + c1 τ e * z - α τ e * max (a_hat - z) 0 - β τ e * max (z - 1 + a_hat) 0 ≤
              ∑ j : Fin 21, w j * (κ * J (meshPoint j.val) -
                (1 - κ * d i) * ((posteriorOp x (d i) (smoothedControl (d i) x η) 0 J (meshPoint j.val) -
                  J (meshPoint j.val)) / d i))) ∧
        0 ≤ ∑ τ : Fin 4, ∑ e : Fin 2, muObjTerm a_hat μ c0 c1 α β τ e) :
    meshTestPasses paperCostTable i d
      (fun π => smoothedControl (d i) (predecessorMass d π.precedes i) η)
      (κ * d i) (1 - κ * d i) 0 := by
  let _ := hη
  haveI := isProb_keyMeasureWithPhantom V
  intro q hq X hX ν hν B hB
  have hq72 : q ∈ Set.Icc (0 : ℝ) (7 / 2) := by simpa [exposureCap] using hq
  have hqmax : q ∈ Set.Icc (0 : ℝ) maxExposure := by
    have : maxExposure = 7 / 2 := by norm_num [maxExposure, maxExposureQ, exposureKnotsQ]
    rwa [this]
  set a := paperCostTable.evalBaseline q
  have ha_nn : 0 ≤ a := (hValid.2.1 q hqmax).1
  set t := d i
  have h1t : 0 < 1 - t := by have := hdM i; dsimp [t]; linarith
  set b := κ * t
  have hb_nn : 0 ≤ b := mul_nonneg hκ hi.le
  have hBi : B ≠ WithPhantom.base i := (Finset.mem_erase.mp hB).1
  let d' : WithPhantom V → ℝ := extendSelectionWithPhantom d
  have hd'0 : ∀ u, 0 ≤ d' u := fun u => by
    cases u with
    | base v => exact hd.1 v
    | phantom => exact le_rfl
  have hd'M : ∀ u, d' u ≤ (66 : ℝ) / 100 := fun u => by
    cases u with
    | base v => exact hdM v
    | phantom => norm_num [d', extendSelectionWithPhantom]
  have hd'sum : ∑ u, d' u = 1 := by
    rw [sum_withPhantom]
    simpa [d', extendSelectionWithPhantom] using hd.2
  set μ := d' B / (1 - t)
  have hμ0 : 0 ≤ μ := div_nonneg (hd'0 B) h1t.le
  have hμ1 : μ ≤ min 1 (((66 : ℝ) / 100) / (1 - t)) := by
    refine le_min ?_ (div_le_div_of_nonneg_right (hd'M B) h1t.le)
    rw [div_le_one h1t]
    have hpair : d' B + d' (.base i) ≤ ∑ u, d' u := by
      rw [← Finset.add_sum_erase Finset.univ d' (Finset.mem_univ B),
        ← Finset.add_sum_erase (Finset.univ.erase B) d'
          (Finset.mem_erase.mpr ⟨hBi.symm, Finset.mem_univ _⟩)]
      have hrest : 0 ≤ ∑ u ∈ (Finset.univ.erase B).erase (.base i), d' u :=
        Finset.sum_nonneg fun u _ => hd'0 u
      linarith
    change d' B ≤ 1 - d' (.base i)
    linarith
  obtain ⟨a_hat, c0, c1, α, β, ha0, ha_pos, hαβ, hpw, hobj⟩ := hmin q hq72 μ hμ0 hμ1
  have hqUpd : exposureUpdate q t 0 = q := by
    simp [exposureUpdate, min_eq_right hq.2]
  have hXUpd : indepCoverageUpdate X t 0 = X := by
    simp [indepCoverageUpdate]
  let Z : PermanentOrder V → ℝ → ℝ :=
    fun π => smoothedControl t (predecessorMass d π.precedes i) η
  let fOld : (V → ℝ) × ℝ → ℝ := fun p =>
    ∫ v : ℝ, paperCostTable.eval ((permanentOrderOfKeys p.1).keyClass i)
      (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i) q v
      ∂(ν (extendedPermanentOrder p.1 p.2))
  let fNew : (V → ℝ) × ℝ → ℝ := fun p =>
    ∫ v : ℝ, posteriorOp (alg1PredMass d (permanentOrderOfKeys p.1) i) t
      (Z (permanentOrderOfKeys p.1)) 0
      (fun u => paperCostTable.eval ((permanentOrderOfKeys p.1).keyClass i)
        (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i) q u) v
      ∂(ν (extendedPermanentOrder p.1 p.2))
  let fMin : (V → ℝ) × ℝ → ℝ := fun p =>
    minorantFn a_hat c0 c1 α β
      ((permanentOrderOfKeys p.1).keyClass i)
      (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i)
      (alg1PredMass d (permanentOrderOfKeys p.1) i / (1 - t))
  let φ : (V → ℝ) × ℝ → PermanentOrder V × PermanentOrder (WithPhantom V) × Fin 2 := fun p =>
    (permanentOrderOfKeys p.1, extendedPermanentOrder p.1 p.2,
      rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i)
  have hφ : Measurable φ :=
    ((measurable_permanentOrderOfKeys V).comp measurable_fst).prodMk
      (((measurable_permanentOrderOfKeys (WithPhantom V)).comp (extendKeysEquiv V).measurable).prodMk
        (measurable_rivalIndicatorWithPhantom B i))
  have hfOld_int : MeasureTheory.Integrable fOld (keyMeasureWithPhantom V) :=
    integrable_of_finite_comp _ hφ fun s =>
      ∫ v : ℝ, paperCostTable.eval (s.1.keyClass i) s.2.2 q v ∂(ν s.2.1)
  have hfNew_int : MeasureTheory.Integrable fNew (keyMeasureWithPhantom V) :=
    integrable_of_finite_comp _ hφ fun s =>
      ∫ v : ℝ, posteriorOp (alg1PredMass d s.1 i) t (Z s.1) 0
        (fun u => paperCostTable.eval (s.1.keyClass i) s.2.2 q u) v ∂(ν s.2.1)
  have hfMin_int : MeasureTheory.Integrable fMin (keyMeasureWithPhantom V) :=
    integrable_of_finite_comp _ hφ fun s =>
      minorantFn a_hat c0 c1 α β (s.1.keyClass i) s.2.2 (alg1PredMass d s.1 i / (1 - t))
  have hsup : lawRivalExpectedCost paperCostTable q i ν B ≤
      (rivalsOf i).sup'
        ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
        (fun A => lawRivalExpectedCost paperCostTable q i ν A) :=
    Finset.le_sup' (f := fun A => lawRivalExpectedCost paperCostTable q i ν A) hB
  have hOld_eq : lawRivalExpectedCost paperCostTable q i ν B =
      ∫ p, fOld p ∂(keyMeasureWithPhantom V) := rfl
  have hNew_eq : lawPosteriorExpectedCost paperCostTable q i d Z ν 0 B =
      ∫ p, fNew p ∂(keyMeasureWithPhantom V) := by
    dsimp [lawPosteriorExpectedCost, fNew]
    simp only [hqUpd, t]
  have hcomb_int :
      b * ((∫ p, fOld p ∂(keyMeasureWithPhantom V)) - a * X) -
        (1 - b) * ((∫ p, fNew p ∂(keyMeasureWithPhantom V)) -
          ∫ p, fOld p ∂(keyMeasureWithPhantom V)) =
      ∫ p, (b * (fOld p - a * X) - (1 - b) * (fNew p - fOld p)) ∂(keyMeasureWithPhantom V) := by
    have h1 : MeasureTheory.Integrable (fun p => b * (fOld p - a * X))
        (keyMeasureWithPhantom V) :=
      (hfOld_int.sub (MeasureTheory.integrable_const (a * X))).const_mul b
    have h2 : MeasureTheory.Integrable (fun p => (1 - b) * (fNew p - fOld p))
        (keyMeasureWithPhantom V) :=
      (hfNew_int.sub hfOld_int).const_mul (1 - b)
    rw [MeasureTheory.integral_sub h1 h2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub hfOld_int (MeasureTheory.integrable_const (a * X)),
      MeasureTheory.integral_sub hfNew_int hfOld_int,
      MeasureTheory.integral_const, MeasureTheory.probReal_univ, smul_eq_mul, one_mul]
  have hpoint : ∀ p : (V → ℝ) × ℝ,
      t * fMin p ≤ b * (fOld p - a * X) - (1 - b) * (fNew p - fOld p) := by
    intro p
    set π := permanentOrderOfKeys p.1
    set πExt := extendedPermanentOrder p.1 p.2
    set τ := π.keyClass i
    set e := rivalIndicatorWithPhantom π p.1 p.2 B i
    set x := alg1PredMass d π i
    have hx_eq : predecessorMass d π.precedes i = x := predecessorMass_eq_alg1PredMass d π i
    have ⟨hx0, hx1⟩ := alg1PredMass_bounds hd π i
    have hνp := hν πExt
    haveI : MeasureTheory.IsProbabilityMeasure (ν πExt) := hνp.1.1
    let w : Fin 21 → ℝ := fun j => (ν πExt).real {meshPoint j.val}
    have hw0 : ∀ j, 0 ≤ w j := fun _ => MeasureTheory.measureReal_nonneg
    have hw1 : ∑ j, w j = 1 := by
      have := integral_of_isMeshLaw hνp.1 (fun _ => (1 : ℝ))
      simpa [w] using this.symm
    have hwmean : ∑ j : Fin 21, w j * meshPoint j.val = ∫ v : ℝ, v ∂(ν πExt) :=
      (integral_of_isMeshLaw hνp.1 id).symm
    have hXle : X ≤ ∑ j : Fin 21, w j * meshPoint j.val := hwmean.symm ▸ hνp.2.1
    have hwlo : 1 - Real.exp (-q) ≤ ∑ j : Fin 21, w j * meshPoint j.val :=
      le_trans (by simpa [exposureLower] using hX.1) hXle
    have hwhi : ∑ j : Fin 21, w j * meshPoint j.val ≤ min 1 q := by
      simpa [exposureUpper, hwmean] using hνp.2.2
    let F : ℝ → ℝ := fun u => paperCostTable.eval τ e q u
    let J : ℝ → ℝ := fun u => F u - a * u
    have hfO : fOld p = ∑ j : Fin 21, w j * F (meshPoint j.val) :=
      integral_of_isMeshLaw hνp.1 F
    have hfN : fNew p =
        ∑ j : Fin 21, w j * posteriorOp x t (smoothedControl t x η) 0 F (meshPoint j.val) := by
      have : fNew p = ∫ v, posteriorOp x t (smoothedControl t x η) 0 F v ∂(ν πExt) := by
        dsimp [fNew, Z, F, π, πExt, τ, e, x]
        rw [hx_eq]
      rw [this, integral_of_isMeshLaw hνp.1]
    have hJsum : ∑ j : Fin 21, w j * J (meshPoint j.val) =
        fOld p - a * ∑ j : Fin 21, w j * meshPoint j.val := by
      rw [hfO, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [J]; ring
    have hdiff : fNew p - fOld p =
        ∑ j : Fin 21, w j *
          (posteriorOp x t (smoothedControl t x η) 0 J (meshPoint j.val) - J (meshPoint j.val)) := by
      rw [hfN, hfO, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_sub, posteriorOp_sub_linear hi hx1 F j]
    have hscale : t * ∑ j : Fin 21, w j * (κ * J (meshPoint j.val) -
          (1 - κ * t) * ((posteriorOp x t (smoothedControl t x η) 0 J (meshPoint j.val) -
            J (meshPoint j.val)) / t)) =
        b * (∑ j : Fin 21, w j * J (meshPoint j.val)) - (1 - b) * (fNew p - fOld p) := by
      rw [hdiff, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [b]
      field_simp [hi.ne']
    have hmin_p : fMin p ≤ ∑ j : Fin 21, w j * (κ * J (meshPoint j.val) -
        (1 - κ * t) * ((posteriorOp x t (smoothedControl t x η) 0 J (meshPoint j.val) -
          J (meshPoint j.val)) / t)) :=
      hpw τ e x hx0 hx1 w hw0 hw1 hwlo hwhi
    have h1 : t * fMin p ≤
        b * (∑ j : Fin 21, w j * J (meshPoint j.val)) - (1 - b) * (fNew p - fOld p) := by
      rw [← hscale]
      exact mul_le_mul_of_nonneg_left hmin_p hi.le
    have h2 : a * X ≤ a * ∑ j : Fin 21, w j * meshPoint j.val :=
      mul_le_mul_of_nonneg_left hXle ha_nn
    have h3 : b * (∑ j : Fin 21, w j * J (meshPoint j.val)) ≤ b * (fOld p - a * X) := by
      rw [hJsum]
      exact mul_le_mul_of_nonneg_left (by linarith) hb_nn
    linarith
  have hfMin_ae : ∫ p, fMin p ∂(keyMeasureWithPhantom V) =
      ∫ ψ : WithPhantom V → ℝ,
        minorantFn a_hat c0 c1 α β
          (keyClassOfKey (ψ (.base i)))
          (if ψ B < ψ (.base i) then 1 else 0)
          ((∑ u : WithPhantom V, if ψ u < ψ (.base i) then d' u else 0) / (1 - d' (.base i)))
        ∂(keyMeasure (WithPhantom V)) := by
    rw [← (measurePreserving_extendKeys V).integral_comp']
    refine MeasureTheory.integral_congr_ae ?_
    refine (ae_keyMeasureWithPhantom_ne i).mono fun p hp => ?_
    have hprec : ∀ j : V,
        (permanentOrderOfKeys p.1).rank j < (permanentOrderOfKeys p.1).rank i ↔ p.1 j < p.1 i := by
      intro j
      by_cases hji : j = i
      · subst hji; simp
      · rw [permanentOrderOfKeys_rank_lt_iff]
        simp [hp j hji]
    have hmass : alg1PredMass d (permanentOrderOfKeys p.1) i =
        ∑ u : WithPhantom V,
          if extendKeysEquiv V p u < extendKeysEquiv V p (.base i) then d' u else 0 := by
      rw [sum_withPhantom]
      simp only [d', extendSelectionWithPhantom, ite_self, zero_add, alg1PredMass]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [extendKeysEquiv_apply]
      dsimp only [extendKeysWithPhantom]
      simp [hprec j]
    have hriv : rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i =
        if extendKeysEquiv V p B < extendKeysEquiv V p (.base i) then 1 else 0 := by
      rw [extendKeysEquiv_apply]
      cases B with
      | base j =>
        by_cases h : p.1 j < p.1 i
        · have h' : (permanentOrderOfKeys p.1).rank j < (permanentOrderOfKeys p.1).rank i :=
            (hprec j).mpr h
          simp [rivalIndicatorWithPhantom, rivalPrecedes, PermanentOrder.precedes,
            extendKeysWithPhantom, h, h']
        · have h' : ¬ (permanentOrderOfKeys p.1).rank j < (permanentOrderOfKeys p.1).rank i :=
            mt (hprec j).mp h
          simp [rivalIndicatorWithPhantom, rivalPrecedes, PermanentOrder.precedes,
            extendKeysWithPhantom, h, h']
      | phantom =>
        by_cases h : p.2 < p.1 i <;>
          simp [rivalIndicatorWithPhantom, rivalPrecedes, extendKeysWithPhantom, h]
    dsimp [fMin]
    rw [hmass, hriv, extendKeysEquiv_apply]
    rfl
  have hfMin_nn : 0 ≤ ∫ p, fMin p ∂(keyMeasureWithPhantom V) := by
    rw [hfMin_ae]
    exact le_trans hobj
      (integral_minorant_keyMeasure d' hd'0 hd'M hd'sum hBi ha0 ha_pos hαβ)
  have hscore_nn : 0 ≤ ∫ p, (b * (fOld p - a * X) - (1 - b) * (fNew p - fOld p))
      ∂(keyMeasureWithPhantom V) := by
    calc (0 : ℝ) ≤ t * ∫ p, fMin p ∂(keyMeasureWithPhantom V) := mul_nonneg hi.le hfMin_nn
      _ = ∫ p, t * fMin p ∂(keyMeasureWithPhantom V) :=
          (MeasureTheory.integral_const_mul t fMin).symm
      _ ≤ ∫ p, (b * (fOld p - a * X) - (1 - b) * (fNew p - fOld p))
            ∂(keyMeasureWithPhantom V) :=
          MeasureTheory.integral_mono (hfMin_int.const_mul t)
            (((hfOld_int.sub (MeasureTheory.integrable_const _)).const_mul b).sub
              ((hfNew_int.sub hfOld_int).const_mul (1 - b)))
            hpoint
  dsimp only [lawTestValueWithGamma, testValueFromExpWithGamma]
  change 0 ≤ 0 * _ + (b + (1 - b)) * ((rivalsOf i).sup' _ _ - a * X) -
    (1 - b) * (lawPosteriorExpectedCost paperCostTable q i d Z ν 0 B -
      paperCostTable.evalBaseline (exposureUpdate q t 0) * indepCoverageUpdate X t 0)
  rw [hqUpd, hXUpd, hNew_eq, zero_mul, zero_add, add_sub_cancel, one_mul]
  rw [hOld_eq] at hsup
  rw [← hcomb_int] at hscore_nn
  change 0 ≤ ((rivalsOf i).sup' _ _ - a * X) -
    (1 - b) * ((∫ p, fNew p ∂(keyMeasureWithPhantom V)) - a * X)
  linarith

end UL.Proof_clm_e3
