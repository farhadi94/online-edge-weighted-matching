import Mathlib
import UL.Stmt.clm_terminal_comparison
set_option autoImplicit false

namespace UL

private lemma meshPoint_mem_Icc (k : ℕ) (hk : k ≤ meshN) :
    meshPoint k ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · unfold meshPoint meshN
    positivity
  · unfold meshPoint meshN
    rw [div_le_one (by norm_num)]
    exact_mod_cast hk

private lemma meshInterp_id (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    meshInterp (fun k => if hk : k < 21 then meshPoint k else 0) v = v := by
  have hN : (meshN : ℝ) = 20 := by norm_num [meshN]
  have hv0 : 0 ≤ (meshN : ℝ) * v := by rw [hN]; linarith [hv.1]
  have hsum : ∀ m : ℕ, m < 20 → (m : ℝ) ≤ (meshN : ℝ) * v → (meshN : ℝ) * v ≤ (m + 1 : ℝ) →
      meshInterp (fun k => if hk : k < 21 then meshPoint k else 0) v = v := by
    intro m hm hlo hhi
    unfold meshInterp
    have hmem1 : m ∈ Finset.range (meshN + 1) := by
      simp [meshN]; omega
    have hmem2 : m + 1 ∈ Finset.range (meshN + 1) := by
      simp [meshN]; omega
    have hzero : ∀ k ∈ Finset.range (meshN + 1), k ≠ m ∧ k ≠ m + 1 →
        (if hk : k < 21 then meshPoint k else 0) * max 0 (1 - |((meshN : ℝ) * v - (k : ℝ))|) = 0 := by
      intro k _ ⟨hk1, hk2⟩
      have hge1 : 1 ≤ |(meshN : ℝ) * v - (k : ℝ)| := by
        by_cases hkm : k < m
        · have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm
          rw [abs_of_nonneg (by linarith)]
          linarith
        · have : (m : ℝ) + 2 ≤ (k : ℝ) := by
            have : m + 2 ≤ k := by omega
            exact_mod_cast this
          rw [abs_of_nonpos (by linarith)]
          linarith
      rw [max_eq_left (by linarith), mul_zero]
    rw [Finset.sum_eq_add m (m + 1) (by omega) hzero (fun h => (h hmem1).elim)
      (fun h => (h hmem2).elim)]
    have hm1 : m < 21 := by omega
    have hm2 : m + 1 < 21 := by omega
    have ht1 : (if hk : m < 21 then meshPoint m else 0) * max 0 (1 - |((meshN : ℝ) * v - (m : ℝ))|) =
        ((m : ℝ) / 20) * (1 + (m : ℝ) - 20 * v) := by
      rw [dif_pos hm1, hN, abs_of_nonneg (by rw [hN] at hlo; linarith),
        max_eq_right (by rw [hN] at hhi; linarith)]
      unfold meshPoint; rw [hN]; ring
    have ht2 : (if hk : m + 1 < 21 then meshPoint (m + 1) else 0) *
          max 0 (1 - |((meshN : ℝ) * v - ((m + 1 : ℕ) : ℝ))|) =
        (((m : ℝ) + 1) / 20) * (20 * v - (m : ℝ)) := by
      rw [dif_pos hm2, hN]
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast, abs_of_nonpos (by rw [hN] at hhi; linarith),
        max_eq_right (by rw [hN] at hlo; linarith)]
      unfold meshPoint; rw [hN, hcast]; ring
    rw [ht1, ht2]
    ring
  by_cases htop : v = 1
  · subst htop
    exact hsum 19 (by omega) (by rw [hN]; norm_num) (by rw [hN]; norm_num)
  · have hlt : (meshN : ℝ) * v < 20 := by
      rw [hN]
      have : v < 1 := lt_of_le_of_ne hv.2 htop
      linarith
    set m : ℕ := Nat.floor ((meshN : ℝ) * v)
    have hm_lt : m < 20 := (Nat.floor_lt hv0).mpr hlt
    exact hsum m hm_lt (Nat.floor_le hv0) (Nat.lt_floor_add_one _).le

private lemma exposureKnot_strictMono : StrictMono exposureKnot := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  fin_cases i <;> norm_num [exposureKnot, exposureKnotsQ]

private lemma exposureInterp_const (c q : ℝ) :
    exposureInterp (fun _ => c) q = c := by
  unfold exposureInterp
  by_cases h0 : q ≤ exposureKnot 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases h11 : exposureKnot 11 ≤ q
    · simp [h11]
    · simp only [h11, ↓reduceIte]
      have h0' : exposureKnot 0 < q := lt_of_not_ge h0
      have h11' : q < exposureKnot 11 := lt_of_not_ge h11
      have hex : ∃ j : Fin 11, exposureKnot j.castSucc ≤ q ∧ q < exposureKnot j.succ := by
        by_contra hno
        push_neg at hno
        have hind : ∀ k : ℕ, (hk : k ≤ 11) → exposureKnot ⟨k, by omega⟩ ≤ q := by
          intro k
          induction k with
          | zero => intro _; exact h0'.le
          | succ k ih =>
            intro hk
            have hk11 : k < 11 := by omega
            exact hno ⟨k, hk11⟩ (ih hk11.le)
        exact not_lt_of_ge (hind 11 le_rfl) h11'
      obtain ⟨j, hj⟩ := hex
      have huniq : ∀ j' : Fin 11, exposureKnot j'.castSucc ≤ q ∧ q < exposureKnot j'.succ → j' = j := by
        intro j' hj'
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : j'.succ ≤ j.castSucc := by
            change j'.val + 1 ≤ j.val
            exact hlt
          have hknot : exposureKnot j'.succ ≤ exposureKnot j.castSucc :=
            exposureKnot_strictMono.monotone hle
          linarith [hj'.2, hj.1]
        · have hle : j.succ ≤ j'.castSucc := by
            change j.val + 1 ≤ j'.val
            exact hgt
          have hknot : exposureKnot j.succ ≤ exposureKnot j'.castSucc :=
            exposureKnot_strictMono.monotone hle
          linarith [hj.2, hj'.1]
      rw [Finset.sum_eq_single j]
      · simp only [hj, and_self, ↓reduceIte]
        ring
      · intro j' _ hne
        simp only [ite_eq_right_iff]
        intro hj'
        exact (hne (huniq j' hj')).elim
      · intro h; exact (h (Finset.mem_univ j)).elim

private lemma meshInterp_at_meshPoint (f : ℕ → ℝ) (k : ℕ) (hk : k ≤ meshN) :
    meshInterp f (meshPoint k) = f k := by
  unfold meshInterp
  rw [Finset.sum_eq_single k]
  · unfold meshPoint
    have hN : (meshN : ℝ) ≠ 0 := by norm_num [meshN]
    field_simp [hN]
    simp
  · intro j _ hne
    have hge1 : 1 ≤ |(k : ℝ) - (j : ℝ)| := by
      have : (1 : ℝ) ≤ |((k : ℤ) - (j : ℤ) : ℤ)| := by
        have hneZ : (k : ℤ) - (j : ℤ) ≠ 0 := by omega
        exact_mod_cast Int.one_le_abs hneZ
      simpa using this
    have hcalc : (meshN : ℝ) * meshPoint k - (j : ℝ) = (k : ℝ) - (j : ℝ) := by
      unfold meshPoint
      have hN : (meshN : ℝ) ≠ 0 := by norm_num [meshN]
      field_simp [hN]
    rw [hcalc, max_eq_left (by linarith), mul_zero]
  · intro h
    simp [Finset.mem_range] at h
    omega

private lemma strictMono_equiv_fin_eq {n : ℕ} (f : Fin n ≃ Fin n) (hf : StrictMono f) :
    ∀ k : Fin n, f k = k := by
  have hle : ∀ (g : Fin n → Fin n), StrictMono g → ∀ k : ℕ, (hk : k < n) → k ≤ (g ⟨k, hk⟩).val := by
    intro g hg k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      have h1 : k ≤ (g ⟨k, hk'⟩).val := ih hk'
      have h2 : (g ⟨k, hk'⟩).val < (g ⟨k + 1, hk⟩).val := hg (by change k < k + 1; omega)
      omega
  have hsymm : StrictMono f.symm := by
    intro a b hab
    by_contra h
    have hge : f.symm b ≤ f.symm a := le_of_not_gt h
    have := hf.monotone hge
    simp only [Equiv.apply_symm_apply] at this
    exact not_lt_of_ge this hab
  intro k
  apply Fin.ext
  have h1 : k.val ≤ (f k).val := hle f hf k.val k.isLt
  have h2 : (f k).val ≤ (f.symm (f k)).val := hle f.symm hsymm (f k).val (f k).isLt
  simp only [Equiv.symm_apply_apply] at h2
  omega

private lemma permanentOrderOfKeys_rank_le_iff {V : Type*} [Fintype V] (θ : V → ℝ) (a b : V) :
    let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    (permanentOrderOfKeys θ).rank a ≤ (permanentOrderOfKeys θ).rank b ↔
      (θ a < θ b ∨ (θ a = θ b ∧ e₀ a ≤ e₀ b)) := by
  intro e₀
  unfold permanentOrderOfKeys
  dsimp only
  let f : V → Lex (ℝ × Fin (Fintype.card V)) := fun v => toLex (θ v, e₀ v)
  let h_inj : Function.Injective f := fun x y hxy =>
    e₀.injective (Prod.ext_iff.mp (ofLex.injective hxy)).2
  letI : LinearOrder V := LinearOrder.lift' f h_inj
  have h1 : (monoEquivOfFin V rfl).symm a ≤ (monoEquivOfFin V rfl).symm b ↔ a ≤ b := by
    exact (monoEquivOfFin V rfl).symm.le_iff_le
  have h2 : a ≤ b ↔ f a ≤ f b := Iff.rfl
  exact h1.trans (h2.trans Prod.Lex.le_iff)

private lemma measurable_permanentOrderOfKeys {V : Type*} [Fintype V] [DecidableEq V] :
    Measurable (permanentOrderOfKeys (V := V)) := by
  refine measurable_to_countable' fun π => ?_
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hcls : ∀ (v : V) (c : KeyClass), MeasurableSet {θ : V → ℝ | keyClassOfKey (θ v) = c} := by
    intro v c
    have hm : Measurable (fun θ : V → ℝ => θ v) := measurable_pi_apply v
    have h1 : MeasurableSet {θ : V → ℝ | θ v < 9 / 100} := measurableSet_lt hm measurable_const
    have h2 : MeasurableSet {θ : V → ℝ | θ v < 24 / 100} := measurableSet_lt hm measurable_const
    have h3 : MeasurableSet {θ : V → ℝ | θ v < 1 / 2} := measurableSet_lt hm measurable_const
    fin_cases c
    · convert h1 using 1
      ext θ; simp only [Set.mem_setOf_eq, keyClassOfKey]
      split_ifs <;> first | exact iff_of_true rfl (by assumption) | (simp; try linarith)
    · convert h1.compl.inter h2 using 1
      ext θ; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff, keyClassOfKey]
      split_ifs <;> (simp_all; try linarith)
    · convert h1.compl.inter (h2.compl.inter h3) using 1
      ext θ; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff, keyClassOfKey]
      split_ifs <;> (simp_all; try linarith)
    · convert h1.compl.inter (h2.compl.inter h3.compl) using 1
      ext θ; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff, keyClassOfKey]
      split_ifs <;> (simp_all; try linarith)
  have hpre : permanentOrderOfKeys ⁻¹' {π} =
      (⋂ v : V, {θ : V → ℝ | keyClassOfKey (θ v) = π.keyClass v}) ∩
      (⋂ a : V, ⋂ b : V, {θ : V → ℝ |
        (θ a < θ b ∨ (θ a = θ b ∧ e₀ a ≤ e₀ b)) ↔ π.rank a ≤ π.rank b}) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_setOf_eq]
    constructor
    · intro h
      subst h
      refine ⟨fun _ => rfl, fun a b => (permanentOrderOfKeys_rank_le_iff θ a b).symm⟩
    · rintro ⟨hk, hr⟩
      have hrank : (permanentOrderOfKeys θ).rank = π.rank := by
        have hle_iff : ∀ a b : V, (permanentOrderOfKeys θ).rank a ≤ (permanentOrderOfKeys θ).rank b ↔
            π.rank a ≤ π.rank b := fun a b =>
          (permanentOrderOfKeys_rank_le_iff θ a b).trans (hr a b)
        let e : Fin (Fintype.card V) ≃ Fin (Fintype.card V) :=
          (permanentOrderOfKeys θ).rank.symm.trans π.rank
        have hstrict : StrictMono e := by
          intro i j hij
          rw [lt_iff_not_ge]
          intro hge
          have : (permanentOrderOfKeys θ).rank ((permanentOrderOfKeys θ).rank.symm j) ≤
              (permanentOrderOfKeys θ).rank ((permanentOrderOfKeys θ).rank.symm i) :=
            (hle_iff _ _).mpr hge
          simp only [Equiv.apply_symm_apply] at this
          exact not_lt_of_ge this hij
        ext v
        have hv := strictMono_equiv_fin_eq e hstrict ((permanentOrderOfKeys θ).rank v)
        dsimp [e] at hv
        simp only [Equiv.symm_apply_apply] at hv
        exact congr_arg Fin.val hv.symm
      have hkey : (permanentOrderOfKeys θ).keyClass = π.keyClass := by
        ext v
        exact congr_arg Fin.val (hk v)
      cases hp : permanentOrderOfKeys θ
      cases π
      simp_all
  rw [hpre]
  refine (MeasurableSet.iInter fun v => hcls v (π.keyClass v)).inter ?_
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
  have hma : Measurable (fun θ : V → ℝ => θ a) := measurable_pi_apply a
  have hmb : Measurable (fun θ : V → ℝ => θ b) := measurable_pi_apply b
  have hL : MeasurableSet {θ : V → ℝ | θ a < θ b ∨ (θ a = θ b ∧ e₀ a ≤ e₀ b)} :=
    (measurableSet_lt hma hmb).union
      ((measurableSet_eq_fun hma hmb).inter (MeasurableSet.const _))
  by_cases hR : π.rank a ≤ π.rank b
  · convert hL using 1; ext θ; simp [hR]
  · convert hL.compl using 1; ext θ; simp [hR]

private lemma integrable_of_comp_finite {Ω α : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ]
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (g : Ω → α) (hg : Measurable g) (f : α → ℝ) :
    MeasureTheory.Integrable (fun ω => f (g ω)) μ := by
  classical
  have hfun : (fun ω => f (g ω)) = fun ω => ∑ a : α, Set.indicator {ω | g ω = a} (fun _ => f a) ω := by
    ext ω
    rw [Finset.sum_eq_single (g ω)]
    · simp
    · intro a _ hne
      simp [hne.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hfun]
  refine MeasureTheory.integrable_finset_sum _ fun a _ => ?_
  exact (MeasureTheory.integrable_const (f a)).indicator (hg (MeasurableSet.singleton a))

/-- Non-vacuity witness for `S_clm_terminal_comparison`. -/
theorem W_clm_terminal_comparison.{u_1} :
    ∃ T : CostTable, ∃ t : ℝ, ∃ b : ℝ, ∃ V : Type u_1,
    ∃ _ : Fintype V, ∃ _ : DecidableEq V, ∃ d : V → ℝ, ∃ i : V,
      T.Valid ∧
      (let dM : Option Unit → ℝ := fun
         | none => sec7M
         | some () => 1 - sec7M
       let ZM : PermanentOrder (Option Unit) → ℝ → ℝ := fun pi =>
         basicControl sec7M (predecessorMass dM pi.precedes none)
       meshTestPasses T none dM ZM 1 0 1) ∧
      0 < t ∧
      t ≤ 1 ∧
      0 ≤ b ∧
      b ≤ min 1 (t / sec7M) ∧
      d ∈ stdSimplex ℝ V ∧
      d i = t := by
  let T : CostTable := ⟨fun _ _ _ k => meshPoint k.val, fun _ => 0⟩
  have hbase : ∀ q : ℝ, T.evalBaseline q = 0 := fun q => exposureInterp_const 0 q
  have heval : ∀ (τ : Fin 4) (e : Fin 2) (q v : ℝ), v ∈ Set.Icc (0 : ℝ) 1 →
      T.eval τ e q v = v := by
    intro τ e q v hv
    unfold CostTable.eval CostTable.evalAtKnot
    simp only [T]
    have hkn : (fun j : Fin 12 =>
        meshInterp (fun k => if hk : k < 21 then meshPoint k else 0) v) = fun _ => v := by
      ext j
      exact meshInterp_id v hv
    rw [hkn]
    exact exposureInterp_const v q
  have hValid : T.Valid := by
    refine ⟨fun _ _ => by simp [T, meshPoint], fun q _ => ?_, fun τ e q _ => ?_⟩
    · rw [hbase q]; norm_num
    · refine ⟨fun v hv => ?_, ?_, fun v v' hv hvv' hv' => ?_⟩
      · rw [hbase q, heval τ e q v hv]
        exact ⟨by norm_num, by linarith [hv.1], hv.2⟩
      · exact (convexOn_id (convex_Icc (0 : ℝ) 1)).congr fun v hv => (heval τ e q v hv).symm
      · rw [heval τ e q v' ⟨by linarith, hv'⟩, heval τ e q v ⟨hv, by linarith⟩]
        exact ⟨by linarith, le_rfl⟩
  have hTest :
      (let dM : Option Unit → ℝ := fun
         | none => sec7M
         | some () => 1 - sec7M
       let ZM : PermanentOrder (Option Unit) → ℝ → ℝ := fun pi =>
         basicControl sec7M (predecessorMass dM pi.precedes none)
       meshTestPasses T none dM ZM 1 0 1) := by
    dsimp only
    intro q _ X _ ν hν B _
    haveI : MeasureTheory.IsProbabilityMeasure uniformUnitMeasure := by
      refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_ <;>
        simp [Real.volume_Icc]
    haveI : MeasureTheory.IsProbabilityMeasure (keyMeasure (Option Unit)) := by
      dsimp [keyMeasure]; infer_instance
    haveI : MeasureTheory.IsProbabilityMeasure (keyMeasureWithPhantom (Option Unit)) := by
      dsimp [keyMeasureWithPhantom]; infer_instance
    let dM : Option Unit → ℝ := fun
      | none => sec7M
      | some () => 1 - sec7M
    let ZM : PermanentOrder (Option Unit) → ℝ → ℝ := fun pi =>
      basicControl sec7M (predecessorMass dM pi.precedes none)
    have hsup :
        lawRivalExpectedCost T q none ν WithPhantom.phantom ≤
        (rivalsOf (none : Option Unit)).sup'
          ⟨.phantom, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩⟩
          (fun A => lawRivalExpectedCost T q none ν A) :=
      Finset.le_sup' (fun A => lawRivalExpectedCost T q none ν A)
        (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩)
    unfold lawTestValueWithGamma testValueFromExpWithGamma
    dsimp only
    rw [hbase q, zero_mul, sub_zero, mul_one, one_mul]
    have hstep : 0 ≤ (lawExpectedGain ZM ν - targetGamma) +
        lawRivalExpectedCost T q none ν WithPhantom.phantom := by
      have hcomp : Measurable (fun p : (Option Unit → ℝ) × ℝ =>
          (permanentOrderOfKeys p.1, extendedPermanentOrder p.1 p.2)) := by
        refine (measurable_permanentOrderOfKeys.comp measurable_fst).prodMk ?_
        have hmext : Measurable (fun p : (Option Unit → ℝ) × ℝ =>
            extendKeysWithPhantom p.1 p.2) := by
          refine measurable_pi_lambda _ fun x => ?_
          cases x with
          | base v => exact (measurable_pi_apply v).comp measurable_fst
          | phantom => exact measurable_snd
        exact measurable_permanentOrderOfKeys.comp hmext
      have hgain_int : MeasureTheory.Integrable
          (fun p : (Option Unit → ℝ) × ℝ =>
            ∫ v : ℝ, ZM (permanentOrderOfKeys p.1) (1 - v) ∂(ν (extendedPermanentOrder p.1 p.2)))
          (keyMeasureWithPhantom (Option Unit)) :=
        integrable_of_comp_finite _ hcomp
          (fun pr => ∫ v : ℝ, ZM pr.1 (1 - v) ∂(ν pr.2))
      have hcost_int : MeasureTheory.Integrable
          (fun p : (Option Unit → ℝ) × ℝ =>
            ∫ v : ℝ,
              T.eval ((permanentOrderOfKeys p.1).keyClass none)
                (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2
                  WithPhantom.phantom none) q v
              ∂(ν (extendedPermanentOrder p.1 p.2)))
          (keyMeasureWithPhantom (Option Unit)) := by
        have hmbit : Measurable (fun p : (Option Unit → ℝ) × ℝ =>
            rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2
              WithPhantom.phantom none) := by
          refine measurable_to_countable' fun e => ?_
          have hlt : MeasurableSet {p : (Option Unit → ℝ) × ℝ | p.2 < p.1 none} :=
            measurableSet_lt measurable_snd ((measurable_pi_apply none).comp measurable_fst)
          fin_cases e
          · convert hlt.compl using 1
            ext p; simp [rivalIndicatorWithPhantom, rivalPrecedes]
          · convert hlt using 1
            ext p; simp [rivalIndicatorWithPhantom, rivalPrecedes]
        exact integrable_of_comp_finite _ (hcomp.prodMk hmbit)
          (fun pr => ∫ v : ℝ, T.eval (pr.1.1.keyClass none) pr.2 q v ∂(ν pr.1.2))
      have hpt : ∀ p : (Option Unit → ℝ) × ℝ,
          targetGamma ≤
            (∫ v : ℝ, ZM (permanentOrderOfKeys p.1) (1 - v) ∂(ν (extendedPermanentOrder p.1 p.2))) +
            (∫ v : ℝ,
              T.eval ((permanentOrderOfKeys p.1).keyClass none)
                (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2
                  WithPhantom.phantom none) q v
              ∂(ν (extendedPermanentOrder p.1 p.2))) := by
        intro p
        set π := permanentOrderOfKeys p.1
        set πExt := extendedPermanentOrder p.1 p.2
        haveI : MeasureTheory.IsProbabilityMeasure (ν πExt) := (hν πExt).1.1
        have hsupp : ∀ᵐ v ∂(ν πExt), v ∈ meshPoints := (hν πExt).1.2
        have hint_of_mesh : ∀ f : ℝ → ℝ, MeasureTheory.Integrable f (ν πExt) := by
          intro f
          let g : ℝ → ℝ := fun v =>
            ∑ k ∈ Finset.range (meshN + 1), if v = meshPoint k then f (meshPoint k) else 0
          have hg_int : MeasureTheory.Integrable g (ν πExt) := by
            refine MeasureTheory.integrable_finset_sum _ fun k _ => ?_
            have : (fun v : ℝ => if v = meshPoint k then f (meshPoint k) else 0) =
                Set.indicator {meshPoint k} (fun _ => f (meshPoint k)) := by
              ext v; simp [Set.indicator]
            rw [this]
            exact (MeasureTheory.integrable_const _).indicator (measurableSet_singleton _)
          refine hg_int.congr ?_
          filter_upwards [hsupp] with v hv
          obtain ⟨k, hk, rfl⟩ := hv
          dsimp [g]
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hne
            have hneq : meshPoint k ≠ meshPoint j := by
              intro hEq
              unfold meshPoint at hEq
              have hN : (meshN : ℝ) ≠ 0 := by norm_num [meshN]
              have : (k : ℝ) = (j : ℝ) := by
                have := congr_arg (· * (meshN : ℝ)) hEq
                simpa [hN] using this
              exact hne (by exact_mod_cast this.symm)
            simp [hneq]
          · intro h; simp [Finset.mem_range] at h; omega
        rw [← MeasureTheory.integral_add (hint_of_mesh _) (hint_of_mesh _)]
        calc
          targetGamma = ∫ _ : ℝ, targetGamma ∂(ν πExt) := by simp
          _ ≤ ∫ v : ℝ, (ZM π (1 - v) +
                T.eval (π.keyClass none) (rivalIndicatorWithPhantom π p.1 p.2 .phantom none) q v)
                ∂(ν πExt) := by
            refine MeasureTheory.integral_mono_ae (MeasureTheory.integrable_const _)
              ((hint_of_mesh _).add (hint_of_mesh _)) ?_
            filter_upwards [hsupp] with v hv
            obtain ⟨k, hk, rfl⟩ := hv
            have hvIcc : meshPoint k ∈ Set.Icc (0 : ℝ) 1 := meshPoint_mem_Icc k hk
            have hr_eq : 1 - meshPoint k = meshPoint (meshN - k) := by
              unfold meshPoint
              have hcast : ((meshN - k : ℕ) : ℝ) = (meshN : ℝ) - (k : ℝ) := Nat.cast_sub hk
              rw [hcast]
              have hN : (meshN : ℝ) ≠ 0 := by norm_num [meshN]
              field_simp [hN]
            have hZM : sec7M * (1 - meshPoint k) ≤ ZM π (1 - meshPoint k) := by
              dsimp [ZM, basicControl, smoothedControl]
              rw [hr_eq, meshInterp_at_meshPoint _ (meshN - k) (Nat.sub_le _ _)]
              rw [← hr_eq]
              unfold smoothedControlBreakpoint
              have hx0 : 0 ≤ predecessorMass dM π.precedes none := by
                unfold predecessorMass
                refine Finset.sum_nonneg fun j _ => ?_
                split_ifs
                · cases j <;> norm_num [dM, sec7M, sec7MQ]
                · norm_num
              have hM0 : 0 ≤ sec7M := by norm_num [sec7M, sec7MQ]
              have hsub : 1 - (1 - meshPoint k) = meshPoint k := by ring
              rw [hsub]
              simp only [↓reduceIte]
              have hmin : 0 ≤ min (sec7M * meshPoint k)
                  (predecessorMass dM π.precedes none * (1 - meshPoint k)) :=
                le_min (mul_nonneg hM0 hvIcc.1) (mul_nonneg hx0 (by linarith [hvIcc.2]))
              linarith
            rw [heval _ _ q _ hvIcc]
            unfold targetGamma targetGammaQ sec7M sec7MQ at *
            norm_num at *
            linarith
      have hcomb := MeasureTheory.integral_mono
        (MeasureTheory.integrable_const targetGamma) (hgain_int.add hcost_int) hpt
      simp only [MeasureTheory.integral_const, MeasureTheory.measureReal_univ_eq_one,
        one_smul] at hcomb
      dsimp only [Pi.add_apply] at hcomb
      rw [MeasureTheory.integral_add hgain_int hcost_int] at hcomb
      change targetGamma ≤ lawExpectedGain ZM ν +
        lawRivalExpectedCost T q none ν WithPhantom.phantom at hcomb
      linarith
    linarith
  refine ⟨T, 1, 1, PUnit.{u_1 + 1}, inferInstance, inferInstance, fun _ => 1, PUnit.unit,
    hValid, hTest, by norm_num, le_rfl, by norm_num, ?_, ?_, rfl⟩
  · norm_num [sec7M, sec7MQ]
  · refine ⟨fun _ => by norm_num, by simp⟩

end UL
