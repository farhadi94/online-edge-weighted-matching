import Mathlib
import UL.Stmt.clm_all_vertices_small
import UL.Stmt.rem_4_3
import UL.Stmt.lem_5_1
import UL.Stmt.rem_5_5
import UL.Stmt.lem_7_1
import UL.Stmt.clm_special_lists_majorize
import UL.Stmt.clm_e1
import UL.Stmt.clm_e2
import UL.Stmt.clm_e3
import UL.Stmt.clm_z_eta_coincides_z0
import UL.Stmt.clm_terminal_comparison
import UL.Proof.clm_v1.H1
import UL.Proof.clm_v1.H2

set_option autoImplicit false

namespace UL.Proof_clm_all_vertices_small_Claude1

open UL MeasureTheory

/-! ### 1. Validity of `paperCostTable` (from `UL.Proof.clm_v1` helpers) -/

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
  refine ⟨fun τ e => Proof_clm_v1.paperCostTable_F_zero τ e, fun q hq => ?_, fun τ e q hq => ?_⟩
  · exact (eval_valid_at_q 0 0 hq).1
  · exact (eval_valid_at_q τ e hq).2

/-! ### 2. Section 7.1 parameter bounds -/

private lemma sec7M_eq : sec7M = 66 / 100 := by
  norm_num [sec7M, sec7MQ]

private lemma sec7Delta_eq : sec7Delta = 49 / 100 := by
  norm_num [sec7Delta, sec7DeltaQ]

private lemma sec7BandClosed_bandOf {t : ℝ} (ht0 : 0 < t) (htM : t ≤ sec7M) :
    sec7BandClosed (sec7BandOf t) t := by
  rw [sec7M_eq] at htM
  unfold sec7BandClosed sec7BandOf
  split_ifs <;> simp only [sec7Table] at * <;> push_cast at * <;> constructor <;> linarith

private lemma sec7Kappa_bounds (t : ℝ) :
    sec7Delta ≤ sec7Kappa t ∧ sec7Kappa t ≤ 4 / 5 := by
  rw [sec7Delta_eq]
  unfold sec7Kappa sec7BandOf
  split_ifs <;> simp only [sec7Table] <;> norm_num

private lemma validSmoothingParam_sec7Eta {t : ℝ} (ht0 : 0 < t) (htM : t ≤ sec7M) :
    ValidSmoothingParam t (sec7Eta t) := by
  rw [sec7M_eq] at htM
  unfold ValidSmoothingParam sec7Eta sec7BandOf
  split_ifs <;> simp only [sec7Table] at * <;> push_cast at * <;>
    exact ⟨by norm_num, fun _hpos => by linarith⟩

private lemma validSmoothingParam_zero (t : ℝ) : ValidSmoothingParam t 0 :=
  ⟨le_rfl, fun h => (lt_irrefl 0 h).elim⟩

/-! ### 3. Rival lists, `dOfList`, and `predecessorMass` -/

private lemma isRivalList_rivalList {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) (i : V) :
    IsRivalList (1 - d i) (rivalList d i) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    unfold rivalList at hx
    rcases Multiset.mem_map.mp hx with ⟨j, _, rfl⟩
    exact hd.1 j
  · unfold rivalList
    change ∑ j ∈ (Finset.univ : Finset V).erase i, d j = 1 - d i
    have h := Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)
    linarith [hd.2]

private lemma isRivalList_singleRivalList {W : ℝ} (hW : 0 ≤ W) :
    IsRivalList W (singleRivalList W : Multiset ℝ) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [singleRivalList, Multiset.mem_coe, List.mem_singleton] at hx
    rwa [hx]
  · simp [singleRivalList]

private lemma isRivalList_rZeroList {W : ℝ} (hW : 0 ≤ W) :
    IsRivalList W (rZeroList W : Multiset ℝ) := by
  have hM : 0 ≤ sec7M := by rw [sec7M_eq]; norm_num
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [rZeroList, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact le_min hM hW
    · exact le_max_right _ _
  · simp only [rZeroList, Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero]
    rcases le_total sec7M W with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring

private noncomputable def posFilter (l : List ℝ) : List ℝ :=
  open Classical in l.filter (fun x => decide (0 < x))

private lemma posFilter_pos {l : List ℝ} {x : ℝ} (hx : x ∈ posFilter l) : 0 < x := by
  unfold posFilter at hx
  exact of_decide_eq_true (List.mem_filter.mp hx).2

private lemma list_filter_pos_sum (l : List ℝ) (p : ℝ → Bool)
    (hp : ∀ x, p x = true ↔ 0 < x) (hnn : ∀ x ∈ l, 0 ≤ x) :
    (l.filter p).sum = l.sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha : 0 ≤ a := hnn a (by simp)
    have has : ∀ x ∈ as, 0 ≤ x := fun x hx => hnn x (by simp [hx])
    simp only [List.filter_cons, List.sum_cons]
    cases hpa : p a with
    | true => simp [ih has]
    | false =>
      have hnot : ¬ 0 < a := fun h => by have := (hp a).mpr h; simp [hpa] at this
      have ha0 : a = 0 := le_antisymm (not_lt.mp hnot) ha
      simp [ha0, ih has]

private lemma posFilter_sum {l : List ℝ} (hnn : ∀ x ∈ l, 0 ≤ x) :
    (posFilter l).sum = l.sum := by
  unfold posFilter
  exact list_filter_pos_sum l _ (fun _ => by simp) hnn

private lemma list_filter_pos_ne_zero (l : List ℝ) (p : ℝ → Bool)
    (hp : ∀ x, p x = true ↔ 0 < x) (hnn : ∀ x ∈ l, 0 ≤ x)
    {inst1 inst2 : DecidablePred (fun x : ℝ => x ≠ 0)} :
    @Multiset.filter ℝ (· ≠ 0) inst1 ((l.filter p : List ℝ) : Multiset ℝ) =
      @Multiset.filter ℝ (· ≠ 0) inst2 (l : Multiset ℝ) := by
  have hinst : inst1 = inst2 := Subsingleton.elim _ _
  subst hinst
  letI := inst1
  simp only [Multiset.filter_coe]
  congr 1
  rw [List.filter_filter]
  apply List.filter_congr
  intro x hx
  have hx0 : 0 ≤ x := hnn x hx
  by_cases h : x = 0
  · subst h
    simp
  · have hpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h)
    simp [h, (hp x).mpr hpos]

private lemma posFilter_filter_ne_zero {l : List ℝ} (hnn : ∀ x ∈ l, 0 ≤ x)
    {inst1 inst2 : DecidablePred (fun x : ℝ => x ≠ 0)} :
    @Multiset.filter ℝ (· ≠ 0) inst1 ((posFilter l : List ℝ) : Multiset ℝ) =
      @Multiset.filter ℝ (· ≠ 0) inst2 (l : Multiset ℝ) := by
  unfold posFilter
  exact list_filter_pos_ne_zero l _ (fun _ => by simp) hnn

private def dOfList (t : ℝ) (l : List ℝ) : Option (Fin l.length) → ℝ
  | none => t
  | some k => l[k]

private lemma dOfList_mem_stdSimplex {t : ℝ} {l : List ℝ}
    (ht : 0 ≤ t) (hl : ∀ x ∈ l, 0 ≤ x) (hsum : t + l.sum = 1) :
    dOfList t l ∈ stdSimplex ℝ (Option (Fin l.length)) := by
  refine ⟨fun x => ?_, ?_⟩
  · cases x with
    | none => exact ht
    | some k => exact hl l[k] (List.getElem_mem k.isLt)
  · rw [Fintype.sum_option]
    simp only [dOfList]
    have hls : (∑ k : Fin l.length, l[k]) = l.sum := by
      rw [← List.sum_ofFn]
      congr 1
      exact List.ext_getElem (by simp) (fun k _ _ => by simp)
    linarith

private lemma rivalList_dOfList (t : ℝ) (l : List ℝ) :
    rivalList (dOfList t l) none = (l : Multiset ℝ) := by
  unfold rivalList
  have herase : (Finset.univ : Finset (Option (Fin l.length))).erase none =
      (Finset.univ : Finset (Fin l.length)).map
        ⟨Option.some, Option.some_injective _⟩ := by
    ext x; cases x <;> simp
  rw [herase, Finset.map_val, Multiset.map_map]
  have huniv : (Finset.univ : Finset (Fin l.length)).val =
      (List.finRange l.length : Multiset (Fin l.length)) :=
    (Finset.univ.nodup.ext (Multiset.coe_nodup.mpr (List.nodup_finRange l.length))).mpr (by simp)
  rw [huniv, Multiset.map_coe]
  congr 1
  exact List.ext_getElem (by simp) (fun k _ _ => by simp [dOfList])

/-! ### 4. Measure helpers, equivalence transport, and automatic/affine mesh tests -/

private lemma uniformUnitMeasure_isProb : IsProbabilityMeasure uniformUnitMeasure := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_ <;> simp [Real.volume_Icc]

private lemma uniformUnitMeasure_noAtoms : NoAtoms uniformUnitMeasure := by
  refine ⟨fun x => ?_⟩
  unfold uniformUnitMeasure ProbabilityTheory.cond
  simp only [Measure.smul_apply, smul_eq_mul]
  have h0 : (volume.restrict (Set.Icc (0 : ℝ) 1)) {x} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton x)
  rw [h0, mul_zero]

private lemma keyMeasureWithPhantom_isProb (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasureWithPhantom V) := by
  haveI := uniformUnitMeasure_isProb
  haveI : IsProbabilityMeasure (keyMeasure V) := by dsimp [keyMeasure]; infer_instance
  dsimp [keyMeasureWithPhantom]
  infer_instance

private lemma permanentOrder_ext {V : Type*} [Fintype V] {π₁ π₂ : PermanentOrder V}
    (hr : π₁.rank = π₂.rank) (hk : π₁.keyClass = π₂.keyClass) : π₁ = π₂ := by
  cases π₁; cases π₂
  simp only at hr hk
  subst hr; subst hk; rfl

private lemma strictMono_fin_eq_id {n : ℕ} {f : Fin n → Fin n}
    (hf : StrictMono f) (hbij : Function.Bijective f) : ∀ k : Fin n, f k = k := by
  have hle : ∀ k : Fin n, (k : ℕ) ≤ (f k : ℕ) := fun k => hf.id_le k
  have hsum : ∑ k : Fin n, (k : ℕ) = ∑ k : Fin n, (f k : ℕ) :=
    (Equiv.sum_comp (Equiv.ofBijective f hbij) (fun k : Fin n => (k : ℕ))).symm
  have heq := (Finset.sum_eq_sum_iff_of_le (fun k _ => hle k)).mp hsum
  intro k
  exact Fin.ext (heq k (Finset.mem_univ k)).symm

private lemma permanentOrderOfKeys_precedes_iff {W : Type*} [Fintype W]
    {θ : W → ℝ} (hinj : Function.Injective θ) (a b : W) :
    (permanentOrderOfKeys θ).precedes a b ↔ θ a < θ b := by
  let e₀ := Fintype.equivFin W
  let f : W → Lex (ℝ × Fin (Fintype.card W)) := fun v => toLex (θ v, e₀ v)
  have hf : Function.Injective f := fun x y h =>
    e₀.injective (Prod.ext_iff.mp (ofLex.injective h)).2
  letI : LinearOrder W := LinearOrder.lift' f hf
  have h1 : (permanentOrderOfKeys θ).precedes a b ↔ a < b := by
    change (monoEquivOfFin W rfl).symm a < (monoEquivOfFin W rfl).symm b ↔ a < b
    exact (monoEquivOfFin W rfl).symm.lt_iff_lt
  rw [h1]
  change f a < f b ↔ θ a < θ b
  rw [Prod.Lex.lt_iff]
  constructor
  · rintro (h | ⟨heq, hlt⟩)
    · exact h
    · have hab := hinj heq
      subst hab
      exact (lt_irrefl _ hlt).elim
  · exact Or.inl

private def pullbackOrder {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (π : PermanentOrder W) : PermanentOrder V where
  rank := e.trans (π.rank.trans (finCongr (Fintype.card_congr e.symm)))
  keyClass := π.keyClass ∘ e
  mono := fun h => π.mono h

private lemma pullbackOrder_symm_pullbackOrder {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (π : PermanentOrder W) :
    pullbackOrder e.symm (pullbackOrder e π) = π := by
  refine permanentOrder_ext ?_ ?_
  · ext w; simp [pullbackOrder]
  · ext w; simp [pullbackOrder]

private lemma pullbackOrder_precedes {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (π : PermanentOrder W) (j i : V) :
    (pullbackOrder e π).precedes j i ↔ π.precedes (e j) (e i) :=
  Iff.rfl

private lemma predecessorMass_pullbackOrder {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (d : V → ℝ) (π : PermanentOrder W) (i : V) :
    predecessorMass d (pullbackOrder e π).precedes i =
      predecessorMass (d ∘ e.symm) π.precedes (e i) := by
  classical
  unfold predecessorMass
  refine Finset.sum_nbij e (fun j hj => ?_) (fun _ _ _ _ h => e.injective h)
    (fun w hw => ?_) (fun j _ => ?_)
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    exact fun h => hj (e.injective h)
  · simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    exact fun h => hw (by rw [← e.apply_symm_apply w, h])
  · by_cases h : π.precedes (e j) (e i) <;> simp [pullbackOrder_precedes, h]

private lemma predecessorMass_push {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (d : V → ℝ) (π : PermanentOrder V) (i : V) :
    predecessorMass (d ∘ e.symm) (pullbackOrder e.symm π).precedes (e i) =
      predecessorMass d π.precedes i := by
  rw [← predecessorMass_pullbackOrder e d (pullbackOrder e.symm π) i]
  have h : pullbackOrder e (pullbackOrder e.symm π) = π :=
    pullbackOrder_symm_pullbackOrder e.symm π
  rw [h]

private lemma stdSimplex_comp_equiv {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) :
    d ∘ e.symm ∈ stdSimplex ℝ W :=
  ⟨fun w => hd.1 (e.symm w), by simpa [Function.comp_def] using (Equiv.sum_comp e.symm d).trans hd.2⟩

private lemma rivalList_comp_equiv {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (d : V → ℝ) (i : V) :
    rivalList (d ∘ e.symm) (e i) = rivalList d i := by
  unfold rivalList
  have herase : (Finset.univ : Finset W).erase (e i) =
      ((Finset.univ : Finset V).erase i).map e.toEmbedding := by
    ext w
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
      Equiv.toEmbedding_apply]
    exact ⟨fun hw => ⟨e.symm w, fun h => hw (by rw [← e.apply_symm_apply w, h]),
      e.apply_symm_apply w⟩,
      fun ⟨v, hv, hvw⟩ h => hv (e.injective (hvw.trans h))⟩
  rw [herase, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun v _ => ?_
  simp

private lemma permanentOrderOfKeys_comp_equiv {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) {θ : W → ℝ} (hinj : Function.Injective θ) :
    permanentOrderOfKeys (θ ∘ e) = pullbackOrder e (permanentOrderOfKeys θ) := by
  refine permanentOrder_ext ?_ rfl
  let rk₁ := (permanentOrderOfKeys (θ ∘ e)).rank
  let rk₂ := (pullbackOrder e (permanentOrderOfKeys θ)).rank
  have hsm : StrictMono (rk₁ ∘ rk₂.symm) := by
    intro x y hxy
    set a := rk₂.symm x
    set b := rk₂.symm y
    have h1 : rk₂ a < rk₂ b := by simpa [a, b] using hxy
    have h2 : (permanentOrderOfKeys θ).precedes (e a) (e b) := h1
    have h3 : θ (e a) < θ (e b) := (permanentOrderOfKeys_precedes_iff hinj _ _).mp h2
    exact (permanentOrderOfKeys_precedes_iff (hinj.comp e.injective) a b).mpr h3
  refine Equiv.ext fun v => ?_
  have h := strictMono_fin_eq_id hsm (rk₁.bijective.comp rk₂.symm.bijective) (rk₂ v)
  simpa [rk₁, rk₂] using h

private def withPhantomCongr {V W : Type*} (e : V ≃ W) : WithPhantom V ≃ WithPhantom W where
  toFun
    | .base v => .base (e v)
    | .phantom => .phantom
  invFun
    | .base w => .base (e.symm w)
    | .phantom => .phantom
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

private def keyWithPhantomCongr {V W : Type*} (e : V ≃ W) :
    ((W → ℝ) × ℝ) ≃ᵐ ((V → ℝ) × ℝ) where
  toFun p := (p.1 ∘ e, p.2)
  invFun p := (p.1 ∘ e.symm, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun :=
    (measurable_pi_lambda _ fun v => (measurable_pi_apply (e v)).comp measurable_fst).prodMk
      measurable_snd
  measurable_invFun :=
    (measurable_pi_lambda _ fun w => (measurable_pi_apply (e.symm w)).comp measurable_fst).prodMk
      measurable_snd

private lemma measurePreserving_keyWithPhantomCongr {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) :
    MeasurePreserving (keyWithPhantomCongr e)
      (keyMeasureWithPhantom W) (keyMeasureWithPhantom V) := by
  haveI := uniformUnitMeasure_isProb
  haveI : IsProbabilityMeasure (keyMeasure W) := by dsimp [keyMeasure]; infer_instance
  haveI : IsProbabilityMeasure (keyMeasure V) := by dsimp [keyMeasure]; infer_instance
  have hmp : MeasurePreserving (fun θ : W → ℝ => θ ∘ e) (keyMeasure W) (keyMeasure V) := by
    have hm : Measurable (fun θ : W → ℝ => θ ∘ e) :=
      measurable_pi_lambda _ fun v => measurable_pi_apply (e v)
    refine ⟨hm, ?_⟩
    dsimp only [keyMeasure]
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have hpre : (fun θ : W → ℝ => θ ∘ e) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun w : W => s (e.symm w)) := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
      exact ⟨fun h w => by simpa using h (e.symm w), fun h v => by simpa using h (e v)⟩
    rw [hpre, Measure.pi_pi]
    exact Fintype.prod_equiv e.symm _ _ fun _ => rfl
  exact hmp.prod (MeasurePreserving.id _)

private lemma measurable_extendKeysWithPhantom {W : Type*} :
    Measurable (fun p : (W → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) := by
  refine measurable_pi_lambda _ fun w => ?_
  cases w with
  | base v => exact (measurable_pi_apply v).comp measurable_fst
  | phantom => exact measurable_snd

private lemma measurePreserving_extendKeys {W : Type*} [Fintype W] :
    MeasurePreserving (fun p : (W → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2)
      (keyMeasureWithPhantom W) (keyMeasure (WithPhantom W)) := by
  haveI := uniformUnitMeasure_isProb
  haveI : IsProbabilityMeasure (keyMeasure W) := by dsimp [keyMeasure]; infer_instance
  refine ⟨measurable_extendKeysWithPhantom, ?_⟩
  dsimp only [keyMeasure]
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_extendKeysWithPhantom (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (W → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun x : W => s (.base x)) ×ˢ s .phantom := by
    ext ⟨θ, θ_ph⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h; exact ⟨fun x => h (.base x), h .phantom⟩
    · rintro ⟨hb, hp⟩ w
      cases w with
      | base v => exact hb v
      | phantom => exact hp
  rw [hpre, keyMeasureWithPhantom, Measure.prod_prod, keyMeasure, Measure.pi_pi]
  rw [← Fintype.prod_equiv (WithPhantom.equivOption W).symm
    (fun o : Option W => uniformUnitMeasure (s ((WithPhantom.equivOption W).symm o)))
    (fun w => uniformUnitMeasure (s w)) (fun _ => rfl), Fintype.prod_option]
  exact mul_comm _ _

private lemma ae_injective_extendKeys {W : Type*} [Fintype W] [DecidableEq W] :
    ∀ᵐ p : (W → ℝ) × ℝ ∂keyMeasureWithPhantom W,
      Function.Injective (extendKeysWithPhantom p.1 p.2) := by
  haveI := uniformUnitMeasure_isProb
  haveI := uniformUnitMeasure_noAtoms
  haveI := keyMeasureWithPhantom_isProb W
  rw [ae_iff]
  have hsub : {p : (W → ℝ) × ℝ | ¬ Function.Injective (extendKeysWithPhantom p.1 p.2)} ⊆
      ⋃ a : WithPhantom W, ⋃ b : WithPhantom W, ⋃ _ : a ≠ b,
        {p | extendKeysWithPhantom p.1 p.2 a = extendKeysWithPhantom p.1 p.2 b} := by
    intro p hp
    simp only [Set.mem_setOf_eq, Function.Injective, not_forall] at hp
    rcases hp with ⟨a, b, hab, hne⟩
    exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hne, hab⟩⟩⟩
  refine measure_mono_null hsub
    (measure_iUnion_null fun a => measure_iUnion_null fun b => measure_iUnion_null fun hab => ?_)
  have hmp2 : MeasurePreserving (fun θ : WithPhantom W → ℝ => (θ a, θ b))
      (keyMeasure (WithPhantom W)) (uniformUnitMeasure.prod uniformUnitMeasure) := by
    have hm : Measurable (fun θ : WithPhantom W → ℝ => (θ a, θ b)) :=
      (measurable_pi_apply a).prodMk (measurable_pi_apply b)
    refine ⟨hm, (Measure.prod_eq fun s t hs ht => ?_).symm⟩
    rw [Measure.map_apply hm (hs.prod ht)]
    let F : WithPhantom W → Set ℝ := fun w => if w = a then s else if w = b then t else Set.univ
    have hpre : (fun θ : WithPhantom W → ℝ => (θ a, θ b)) ⁻¹' (s ×ˢ t) = Set.univ.pi F := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, F]
      constructor
      · rintro ⟨ha, hb⟩ w; split_ifs with h1 h2 <;> simp_all
      · intro h
        exact ⟨by simpa using h a, by simpa [hab.symm] using h b⟩
    rw [hpre, keyMeasure, Measure.pi_pi,
      ← Finset.prod_subset (Finset.subset_univ ({a, b} : Finset (WithPhantom W)))]
    · rw [Finset.prod_pair hab]; simp [F, hab.symm]
    · intro w _ hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [F, hw.1, hw.2]
  have hmp := hmp2.comp measurePreserving_extendKeys
  have hdiag : (uniformUnitMeasure.prod uniformUnitMeasure) {q : ℝ × ℝ | q.1 = q.2} = 0 := by
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    simp
  have hmeas : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  simpa [Function.comp_def, Set.preimage, hdiag] using hmp.measure_preimage hmeas.nullMeasurableSet

private lemma rivalIndicatorWithPhantom_congr {V W : Type*} [Fintype V] [Fintype W]
    {π : PermanentOrder V} {θ : V → ℝ} {θ_ph : ℝ} {A : WithPhantom V} {i : V}
    {π' : PermanentOrder W} {θ' : W → ℝ} {θ_ph' : ℝ} {A' : WithPhantom W} {i' : W}
    (h : rivalPrecedes π θ θ_ph A i ↔ rivalPrecedes π' θ' θ_ph' A' i') :
    rivalIndicatorWithPhantom π θ θ_ph A i = rivalIndicatorWithPhantom π' θ' θ_ph' A' i' := by
  unfold rivalIndicatorWithPhantom
  by_cases hc : rivalPrecedes π θ θ_ph A i
  · rw [if_pos hc, if_pos (h.mp hc)]
  · rw [if_neg hc, if_neg (fun h' => hc (h.mpr h'))]

private lemma meshTestPasses_of_equiv {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W)
    {γ : ℝ} {T : CostTable} {i : V} {d : V → ℝ}
    {ZV : PermanentOrder V → ℝ → ℝ} {ZW : PermanentOrder W → ℝ → ℝ}
    (hZ : ∀ π : PermanentOrder W, ZV (pullbackOrder e π) = ZW π)
    {b s σ : ℝ}
    (hW : meshTestPassesWithGamma γ T (e i) (d ∘ e.symm) ZW b s σ) :
    meshTestPassesWithGamma γ T i d ZV b s σ := by
  intro q hq X hX ν hν B hB
  let ePh := withPhantomCongr e
  let ν' : PermanentOrder (WithPhantom W) → Measure ℝ :=
    fun πExt' => ν (pullbackOrder ePh πExt')
  have hν' : ∀ πExt', IsMeshLawFor q X (ν' πExt') := fun πExt' => hν _
  have hriv : rivalsOf (e i) = (rivalsOf i).map ePh.toEmbedding := by
    ext x
    simp only [rivalsOf, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · intro hx
      exact ⟨ePh.symm x, fun h => hx (by rw [← ePh.apply_symm_apply x, h]; rfl),
        ePh.apply_symm_apply x⟩
    · rintro ⟨a, ha, rfl⟩ h
      exact ha (ePh.injective (by simpa [ePh, withPhantomCongr] using h))
  have hB' : ePh B ∈ rivalsOf (e i) := by rw [hriv]; exact Finset.mem_map_of_mem _ hB
  have hmp := measurePreserving_keyWithPhantomCongr e
  have hemb := (keyWithPhantomCongr e).measurableEmbedding
  have hae := ae_injective_extendKeys (W := W)
  have hext_eq : ∀ (p : (W → ℝ) × ℝ),
      Function.Injective (extendKeysWithPhantom p.1 p.2) →
      extendedPermanentOrder (p.1 ∘ e) p.2 =
        pullbackOrder ePh (extendedPermanentOrder p.1 p.2) := by
    intro p hinj
    unfold extendedPermanentOrder
    have hcomp : extendKeysWithPhantom (p.1 ∘ e) p.2 =
        extendKeysWithPhantom p.1 p.2 ∘ ePh := by
      funext x; cases x <;> rfl
    rw [hcomp]
    exact permanentOrderOfKeys_comp_equiv ePh hinj
  have hbase_inj : ∀ (p : (W → ℝ) × ℝ),
      Function.Injective (extendKeysWithPhantom p.1 p.2) → Function.Injective p.1 := by
    intro p hinj x y hxy
    have := hinj (a₁ := .base x) (a₂ := .base y) hxy
    cases this; rfl
  have hZ_eq : ∀ (p : (W → ℝ) × ℝ),
      Function.Injective (extendKeysWithPhantom p.1 p.2) →
      ZV (permanentOrderOfKeys (p.1 ∘ e)) = ZW (permanentOrderOfKeys p.1) := by
    intro p hinj
    rw [permanentOrderOfKeys_comp_equiv e (hbase_inj p hinj), hZ]
  have hpred_eq : ∀ (p : (W → ℝ) × ℝ),
      Function.Injective (extendKeysWithPhantom p.1 p.2) →
      alg1PredMass d (permanentOrderOfKeys (p.1 ∘ e)) i =
        alg1PredMass (d ∘ e.symm) (permanentOrderOfKeys p.1) (e i) := by
    intro p hinj
    have hbi := hbase_inj p hinj
    unfold alg1PredMass
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hiff : (permanentOrderOfKeys (p.1 ∘ e)).rank v <
        (permanentOrderOfKeys (p.1 ∘ e)).rank i ↔
        (permanentOrderOfKeys p.1).rank (e v) < (permanentOrderOfKeys p.1).rank (e i) := by
      change (permanentOrderOfKeys (p.1 ∘ e)).precedes v i ↔
        (permanentOrderOfKeys p.1).precedes (e v) (e i)
      rw [permanentOrderOfKeys_precedes_iff (hbi.comp e.injective),
        permanentOrderOfKeys_precedes_iff hbi]
      rfl
    simp [hiff]
  have hri_eq : ∀ (p : (W → ℝ) × ℝ) (A : WithPhantom V),
      Function.Injective (extendKeysWithPhantom p.1 p.2) →
      rivalIndicatorWithPhantom (permanentOrderOfKeys (p.1 ∘ e)) (p.1 ∘ e) p.2 A i =
        rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 (ePh A) (e i) := by
    intro p A hinj
    have hbi := hbase_inj p hinj
    apply rivalIndicatorWithPhantom_congr
    cases A with
    | base j =>
      show (permanentOrderOfKeys (p.1 ∘ e)).precedes j i ↔
        (permanentOrderOfKeys p.1).precedes (e j) (e i)
      rw [permanentOrderOfKeys_precedes_iff (hbi.comp e.injective),
        permanentOrderOfKeys_precedes_iff hbi]
      rfl
    | phantom =>
      show p.2 < (p.1 ∘ e) i ↔ p.2 < p.1 (e i)
      rfl
  have hGain : lawExpectedGain ZV ν = lawExpectedGain ZW ν' := by
    unfold lawExpectedGain
    rw [← hmp.integral_comp hemb]
    refine integral_congr_ae (hae.mono fun p hinj => ?_)
    simp only [keyWithPhantomCongr, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      hZ_eq p hinj, hext_eq p hinj, ν']
  have hOld : ∀ A : WithPhantom V,
      lawRivalExpectedCost T q i ν A = lawRivalExpectedCost T q (e i) ν' (ePh A) := by
    intro A
    unfold lawRivalExpectedCost
    rw [← hmp.integral_comp hemb]
    refine integral_congr_ae (hae.mono fun p hinj => ?_)
    have hkc : (permanentOrderOfKeys (p.1 ∘ e)).keyClass i =
        (permanentOrderOfKeys p.1).keyClass (e i) := rfl
    simp only [keyWithPhantomCongr, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      hkc, hri_eq p A hinj, hext_eq p hinj, ν']
  have hsup : (rivalsOf i).sup'
        ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
        (lawRivalExpectedCost T q i ν) =
      (rivalsOf (e i)).sup'
        ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
        (lawRivalExpectedCost T q (e i) ν') := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun A hA => ?_
      rw [hOld A]
      exact Finset.le_sup' (lawRivalExpectedCost T q (e i) ν')
        (by rw [hriv]; exact Finset.mem_map_of_mem _ hA)
    · refine Finset.sup'_le _ _ fun A' hA' => ?_
      rw [hriv, Finset.mem_map] at hA'
      rcases hA' with ⟨A, hA, rfl⟩
      rw [Equiv.toEmbedding_apply, ← hOld A]
      exact Finset.le_sup' (lawRivalExpectedCost T q i ν) hA
  have hPost : lawPosteriorExpectedCost T q i d ZV ν σ B =
      lawPosteriorExpectedCost T q (e i) (d ∘ e.symm) ZW ν' σ (ePh B) := by
    unfold lawPosteriorExpectedCost
    dsimp only
    rw [← hmp.integral_comp hemb]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    refine integral_congr_ae (hae.mono fun p hinj => ?_)
    have hkc : (permanentOrderOfKeys (p.1 ∘ e)).keyClass i =
        (permanentOrderOfKeys p.1).keyClass (e i) := rfl
    simp only [keyWithPhantomCongr, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      hkc, hpred_eq p hinj, hZ_eq p hinj, hri_eq p B hinj, hext_eq p hinj, ν']
  have hres := hW q hq X hX ν' hν' (ePh B) hB'
  unfold lawTestValueWithGamma testValueFromExpWithGamma at hres ⊢
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at hres ⊢
  rw [hGain, hsup, hPost]
  exact hres

private lemma meshTestPasses_of_equiv_pred {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W)
    {T : CostTable} {i : V} {d : V → ℝ} {fZ : ℝ → ℝ → ℝ} {b s σ : ℝ}
    (hW : meshTestPasses T (e i) (d ∘ e.symm)
      (fun π => fZ (predecessorMass (d ∘ e.symm) π.precedes (e i))) b s σ) :
    meshTestPasses T i d (fun π => fZ (predecessorMass d π.precedes i)) b s σ :=
  meshTestPasses_of_equiv e (fun π => by rw [predecessorMass_pullbackOrder]) hW

private lemma continuous_meshInterp (f : ℕ → ℝ) : Continuous (meshInterp f) := by
  unfold meshInterp
  refine continuous_finset_sum _ fun k _ => ?_
  fun_prop

private lemma continuous_eval (T : CostTable) (τ : Fin 4) (e : Fin 2) (q : ℝ) :
    Continuous (fun v => T.eval τ e q v) := by
  unfold CostTable.eval exposureInterp
  have hk : ∀ j : Fin 12, Continuous (fun v => T.evalAtKnot τ e j v) :=
    fun j => continuous_meshInterp _
  split_ifs
  · exact hk 0
  · exact hk 11
  · refine continuous_finset_sum _ fun j _ => ?_
    split_ifs
    · exact (continuous_const.mul (hk j.castSucc)).add (continuous_const.mul (hk j.succ))
    · exact continuous_const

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
    have h_inj : Function.Injective f := fun a b hab =>
      e₀.injective (Prod.ext_iff.mp (ofLex.injective hab)).2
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
        { toEquiv := π.rank.symm, map_rel_iff' := fun {a b} => hmono.le_iff_le }
      have hiso_eq : πiso = iso := Subsingleton.elim _ _
      have hrk_eq : iso.toEquiv.symm = π.rank := by
        refine Equiv.ext fun v => ?_
        have h1 : iso.symm v = πiso.symm v := by rw [hiso_eq]
        change iso.symm v = π.rank v
        rw [h1]
        exact πiso.symm_apply_eq.mpr (by simp [πiso])
      exact permanentOrder_ext hrk_eq (funext hkc)
  change MeasurableSet {θ : V → ℝ | permanentOrderOfKeys θ = π}
  rw [hchar]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun i =>
      (measurable_keyClassOfKey.comp (measurable_pi_apply i)) (MeasurableSet.singleton _)
  · refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun i => ?_
    split_ifs
    · exact (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)).union
        ((measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)).inter
          (MeasurableSet.const _))
    · exact MeasurableSet.univ

private lemma meshPoints_subset_Icc : meshPoints ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro v ⟨k, hk, rfl⟩
  unfold meshPoint meshN at *
  exact ⟨by positivity, (div_le_one (by norm_num)).mpr (by exact_mod_cast hk)⟩

private lemma meshTestPasses_unmarked_terminal {V : Type*} [Fintype V] [DecidableEq V]
    {T : CostTable} (hT : T.Valid) (i : V) (d : V → ℝ)
    (Z : PermanentOrder V → ℝ → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    meshTestPasses T i d Z b 0 0 := by
  intro q hq X _ ν hν B _
  haveI : IsProbabilityMeasure (keyMeasureWithPhantom V) := keyMeasureWithPhantom_isProb V
  have hq_max : q ∈ Set.Icc (0 : ℝ) maxExposure := by
    have hcap : exposureCap = maxExposure := by
      norm_num [exposureCap, maxExposure, maxExposureQ, exposureKnotsQ]
    rwa [← hcap]
  have ha : 0 ≤ T.evalBaseline q := (hT.2.1 q hq_max).1
  unfold lawTestValueWithGamma testValueFromExpWithGamma
  dsimp only
  simp only [zero_mul, zero_add, add_zero, sub_zero]
  refine mul_nonneg hb (sub_nonneg.mpr ?_)
  have hph_mem : (WithPhantom.phantom : WithPhantom V) ∈ rivalsOf i :=
    Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩
  refine le_trans ?_ (Finset.le_sup' (fun A => lawRivalExpectedCost T q i ν A) hph_mem)
  let g : (V → ℝ) × ℝ → KeyClass × PermanentOrder (WithPhantom V) × Fin 2 :=
    fun p => ((permanentOrderOfKeys p.1).keyClass i, extendedPermanentOrder p.1 p.2,
      rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 .phantom i)
  have hg : Measurable g := by
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
    · exact (Measurable.of_discrete (f := fun π : PermanentOrder V => π.keyClass i)).comp
        (measurable_permanentOrderOfKeys.comp measurable_fst)
    · exact measurable_permanentOrderOfKeys.comp measurable_extendKeysWithPhantom
    · unfold rivalIndicatorWithPhantom
      simp only [rivalPrecedes]
      exact Measurable.ite
        (measurableSet_lt measurable_snd ((measurable_pi_apply i).comp measurable_fst))
        measurable_const measurable_const
  let φ : KeyClass × PermanentOrder (WithPhantom V) × Fin 2 → ℝ :=
    fun c => ∫ v : ℝ, T.eval c.1 c.2.2 q v ∂(ν c.2.1)
  haveI : DiscreteMeasurableSpace (KeyClass × PermanentOrder (WithPhantom V) × Fin 2) :=
    ⟨fun s => (Set.toFinite s).measurableSet⟩
  have hout_int : Integrable (fun p => φ (g p)) (keyMeasureWithPhantom V) := by
    refine Integrable.of_bound ((Measurable.of_discrete (f := φ)).comp hg).aestronglyMeasurable
      (∑ c, ‖φ c‖) (Filter.Eventually.of_forall fun p =>
        Finset.single_le_sum (fun c _ => norm_nonneg (φ c)) (Finset.mem_univ (g p)))
  calc T.evalBaseline q * X
      = ∫ _p : (V → ℝ) × ℝ, T.evalBaseline q * X ∂(keyMeasureWithPhantom V) := by
        rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ p : (V → ℝ) × ℝ, φ (g p) ∂(keyMeasureWithPhantom V) := by
        refine integral_mono (integrable_const _) hout_int fun p => ?_
        set πExt := extendedPermanentOrder p.1 p.2
        haveI : IsProbabilityMeasure (ν πExt) := (hν πExt).1.1
        have hsupp : ∀ᵐ v ∂(ν πExt), v ∈ Set.Icc (0 : ℝ) 1 :=
          (hν πExt).1.2.mono fun _ hv => meshPoints_subset_Icc hv
        have hmean : X ≤ ∫ v : ℝ, v ∂(ν πExt) := (hν πExt).2.1
        have hid_int : Integrable (fun v : ℝ => v) (ν πExt) := by
          have h : IntegrableOn (fun v : ℝ => v) (Set.Icc (0 : ℝ) 1) (ν πExt) :=
            continuousOn_id.integrableOn_compact isCompact_Icc
          rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hsupp] at h
        have hF_int : Integrable (fun v : ℝ =>
            T.eval ((permanentOrderOfKeys p.1).keyClass i)
              (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 .phantom i) q v)
            (ν πExt) := by
          have h : IntegrableOn (fun v : ℝ =>
              T.eval ((permanentOrderOfKeys p.1).keyClass i)
                (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 .phantom i) q v)
              (Set.Icc (0 : ℝ) 1) (ν πExt) :=
            (continuous_eval T _ _ q).continuousOn.integrableOn_compact isCompact_Icc
          rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hsupp] at h
        calc T.evalBaseline q * X
            ≤ T.evalBaseline q * ∫ v : ℝ, v ∂(ν πExt) := mul_le_mul_of_nonneg_left hmean ha
          _ = ∫ v : ℝ, T.evalBaseline q * v ∂(ν πExt) := (integral_const_mul _ _).symm
          _ ≤ _ := by
              refine integral_mono_ae (hid_int.const_mul _) hF_int ?_
              filter_upwards [hsupp] with v hv
              exact ((hT.2.2 _ _ q hq_max).1 v hv).2.1
    _ = lawRivalExpectedCost T q i ν .phantom := rfl

/-- Affine interpolation along the continuation line `b ↦ (b, 1 - b)` (Remark 5.5). -/
private lemma meshTestPasses_cont_interp {V : Type*} [Fintype V] [DecidableEq V]
    {T : CostTable} {i : V} {d : V → ℝ} {Z : PermanentOrder V → ℝ → ℝ}
    {b₀ b b₁ σ : ℝ} (h0b : b₀ ≤ b) (hb1 : b ≤ b₁)
    (h0 : meshTestPasses T i d Z b₀ (1 - b₀) σ)
    (h1 : meshTestPasses T i d Z b₁ (1 - b₁) σ) :
    meshTestPasses T i d Z b (1 - b) σ := by
  by_cases heq : b₀ = b₁
  · have : b = b₀ := by linarith
    rwa [this]
  · have hpos : 0 < b₁ - b₀ := by linarith [lt_of_le_of_ne (h0b.trans hb1) heq]
    intro q hq X hX ν hν B hB
    have hp0 := h0 q hq X hX ν hν B hB
    have hp1 := h1 q hq X hX ν hν B hB
    simp only [lawTestValueWithGamma, testValueFromExpWithGamma] at hp0 hp1 ⊢
    have hne : (rivalsOf i).Nonempty :=
      ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
    let G := lawExpectedGain Z ν
    let C1 := (rivalsOf i).sup' hne (fun A => lawRivalExpectedCost T q i ν A) -
      T.evalBaseline q * X
    let C2 := lawPosteriorExpectedCost T q i d Z ν σ B -
      T.evalBaseline (exposureUpdate q (d i) σ) * indepCoverageUpdate X (d i) σ
    have hcomb : (b₁ - b₀) * (σ * (G - targetGamma * b) + (b + (1 - b)) * C1 - (1 - b) * C2) =
        (b₁ - b) * (σ * (G - targetGamma * b₀) + (b₀ + (1 - b₀)) * C1 - (1 - b₀) * C2) +
        (b - b₀) * (σ * (G - targetGamma * b₁) + (b₁ + (1 - b₁)) * C1 - (1 - b₁) * C2) := by
      ring
    have hnn : 0 ≤ (b₁ - b₀) *
        (σ * (G - targetGamma * b) + (b + (1 - b)) * C1 - (1 - b) * C2) := by
      rw [hcomb]
      exact add_nonneg (mul_nonneg (by linarith) hp0) (mul_nonneg (by linarith) hp1)
    exact nonneg_of_mul_nonneg_right hnn hpos

/-- Unmarked continuation monotonicity on `[b₀, 1]`, combining `meshTestPasses_cont_interp`
with the automatic unmarked terminal test at `b = 1` (`s = 1 - 1 = 0`). -/
private lemma meshTestPasses_unmarked_cont_mono {V : Type*} [Fintype V] [DecidableEq V]
    {T : CostTable} (hT : T.Valid) {i : V} {d : V → ℝ} {Z : PermanentOrder V → ℝ → ℝ}
    {b₀ b : ℝ} (h0b : b₀ ≤ b) (hb1 : b ≤ 1)
    (h0 : meshTestPasses T i d Z b₀ (1 - b₀) 0) :
    meshTestPasses T i d Z b (1 - b) 0 := by
  have h1 : meshTestPasses T i d Z 1 (1 - 1) 0 := by
    simpa using meshTestPasses_unmarked_terminal hT i d Z (b := 1) zero_le_one
  exact meshTestPasses_cont_interp h0b hb1 h0 h1

/-! ### 5. Universe-polymorphic wrappers for the upstream hypotheses -/

/-- Repackage the two parts of Lemma 7.1 for the filtered profile `D` (built with the statement's
own `match`) in terms of `dOfList t L`, hiding the concrete filtered list `L` existentially. -/
private lemma l71_pack {T : CostTable} {W : Type*} [Fintype W] [DecidableEq W]
    {dW : W → ℝ} {iW : W} {t : ℝ} {rStar : List ℝ} (hnn : ∀ x ∈ rStar, 0 ≤ x)
    (pf : ℝ → Bool) (hp : ∀ x, pf x = true ↔ 0 < x)
    {D : Option (Fin (rStar.filter pf).length) → ℝ}
    (hA : ∀ (η : ℝ), ValidSmoothingParam t η →
      ∀ (b s : ℝ), ValidBenchmarkCoeffs b s →
        meshTestPasses T (none : Option (Fin (rStar.filter pf).length)) D
          (fun πStar => smoothedControl t (predecessorMass D πStar.precedes none) η) b s 1 →
        meshTestPasses T iW dW
          (fun π => smoothedControl t (predecessorMass dW π.precedes iW) η) b s 1)
    (hB : ∀ (tests : Set (ℝ × ℝ × ℝ)),
      (∀ p ∈ tests, ValidBenchmarkCoeffs p.1 p.2.1 ∧ IsRelevanceBit p.2.2) →
      ∀ (ZStar : PermanentOrder (Option (Fin (rStar.filter pf).length)) → ℝ → ℝ),
        (∀ πStar : PermanentOrder (Option (Fin (rStar.filter pf).length)),
          IsControl t (predecessorMass D πStar.precedes none) (ZStar πStar)) →
        (∀ p ∈ tests, meshTestPasses T (none : Option (Fin (rStar.filter pf).length)) D ZStar
          p.1 p.2.1 p.2.2) →
        ∃ (w : PermanentOrder W → PermanentOrder (Option (Fin (rStar.filter pf).length)) → ℝ),
          (∀ π πStar, 0 ≤ w π πStar) ∧
          (∀ π, ∑ πStar : PermanentOrder (Option (Fin (rStar.filter pf).length)), w π πStar = 1) ∧
          let Z : PermanentOrder W → ℝ → ℝ := fun π r =>
            ∑ πStar : PermanentOrder (Option (Fin (rStar.filter pf).length)),
              w π πStar * ZStar πStar r
          (∀ π : PermanentOrder W, IsControl t (predecessorMass dW π.precedes iW) (Z π)) ∧
          (∀ p ∈ tests, meshTestPasses T iW dW Z p.1 p.2.1 p.2.2))
    (hD : ∀ x, D x = dOfList t (rStar.filter pf) x) :
    ∃ L : List ℝ, (∀ x ∈ L, 0 < x) ∧ L.sum = rStar.sum ∧
      (∀ {inst1 inst2 : DecidablePred (fun x : ℝ => x ≠ 0)},
        @Multiset.filter ℝ (· ≠ 0) inst1 (L : Multiset ℝ) =
          @Multiset.filter ℝ (· ≠ 0) inst2 (rStar : Multiset ℝ)) ∧
      (∀ (η : ℝ), ValidSmoothingParam t η →
        ∀ (b s : ℝ), ValidBenchmarkCoeffs b s →
          meshTestPasses T (none : Option (Fin L.length)) (dOfList t L)
            (fun πStar => smoothedControl t (predecessorMass (dOfList t L) πStar.precedes none) η)
            b s 1 →
          meshTestPasses T iW dW
            (fun π => smoothedControl t (predecessorMass dW π.precedes iW) η) b s 1) ∧
      (∀ (tests : Set (ℝ × ℝ × ℝ)),
        (∀ p ∈ tests, ValidBenchmarkCoeffs p.1 p.2.1 ∧ IsRelevanceBit p.2.2) →
        ∀ (ZStar : PermanentOrder (Option (Fin L.length)) → ℝ → ℝ),
          (∀ πStar : PermanentOrder (Option (Fin L.length)),
            IsControl t (predecessorMass (dOfList t L) πStar.precedes none) (ZStar πStar)) →
          (∀ p ∈ tests, meshTestPasses T (none : Option (Fin L.length)) (dOfList t L) ZStar
            p.1 p.2.1 p.2.2) →
          ∃ Z : PermanentOrder W → ℝ → ℝ,
            (∀ π : PermanentOrder W, IsControl t (predecessorMass dW π.precedes iW) (Z π)) ∧
            (∀ p ∈ tests, meshTestPasses T iW dW Z p.1 p.2.1 p.2.2)) := by
  obtain rfl : D = dOfList t (rStar.filter pf) := funext hD
  refine ⟨rStar.filter pf, fun x hx => (hp x).mp (List.mem_filter.mp hx).2,
    list_filter_pos_sum rStar pf hp hnn, list_filter_pos_ne_zero rStar pf hp hnn, hA, ?_⟩
  intro tests htests ZStar hZ hpass
  obtain ⟨w, _, _, hctrl, hpp⟩ := hB tests htests ZStar hZ hpass
  exact ⟨fun π r => ∑ πStar : PermanentOrder (Option (Fin (rStar.filter pf).length)),
    w π πStar * ZStar πStar r, hctrl, hpp⟩

private lemma lem71_lift.{u_l71, u} (h_lem_7_1 : S_lem_7_1.{u_l71})
    {T : CostTable} (hT : T.Valid)
    {V : Type u} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V)
    {i : V} {t : ℝ} (hdi : d i = t) (hi : 0 < t)
    {rStar : List ℝ} (hr : IsRivalList (1 - t) (rStar : Multiset ℝ))
    (hmaj : ∀ {m : ℕ} (a : Fin m → ℝ), (List.ofFn a : Multiset ℝ) = rivalList d i →
      Majorizes (fun k : Fin rStar.length => rStar[k]) a) :
    ∃ L : List ℝ, (∀ x ∈ L, 0 < x) ∧ L.sum = rStar.sum ∧
      (∀ {inst1 inst2 : DecidablePred (fun x : ℝ => x ≠ 0)},
        @Multiset.filter ℝ (· ≠ 0) inst1 (L : Multiset ℝ) =
          @Multiset.filter ℝ (· ≠ 0) inst2 (rStar : Multiset ℝ)) ∧
      (∀ (η : ℝ), ValidSmoothingParam t η →
        ∀ (b s : ℝ), ValidBenchmarkCoeffs b s →
          meshTestPasses T (none : Option (Fin L.length)) (dOfList t L)
            (fun πStar => smoothedControl t (predecessorMass (dOfList t L) πStar.precedes none) η)
            b s 1 →
          meshTestPasses T i d
            (fun π => smoothedControl t (predecessorMass d π.precedes i) η) b s 1) ∧
      (∀ (tests : Set (ℝ × ℝ × ℝ)),
        (∀ p ∈ tests, ValidBenchmarkCoeffs p.1 p.2.1 ∧ IsRelevanceBit p.2.2) →
        ∀ (ZStar : PermanentOrder (Option (Fin L.length)) → ℝ → ℝ),
          (∀ πStar : PermanentOrder (Option (Fin L.length)),
            IsControl t (predecessorMass (dOfList t L) πStar.precedes none) (ZStar πStar)) →
          (∀ p ∈ tests, meshTestPasses T (none : Option (Fin L.length)) (dOfList t L) ZStar
            p.1 p.2.1 p.2.2) →
          ∃ Z : PermanentOrder V → ℝ → ℝ,
            (∀ π : PermanentOrder V, IsControl t (predecessorMass d π.precedes i) (Z π)) ∧
            (∀ p ∈ tests, meshTestPasses T i d Z p.1 p.2.1 p.2.2)) := by
  subst hdi
  let W : Type u_l71 := ULift.{u_l71} (Fin (Fintype.card V))
  let e : V ≃ W := (Fintype.equivFin V).trans Equiv.ulift.symm
  have hdi' : (d ∘ e.symm) (e i) = d i := by simp
  have hd' : d ∘ e.symm ∈ stdSimplex ℝ W := stdSimplex_comp_equiv e hd
  have hi' : 0 < (d ∘ e.symm) (e i) := by rwa [hdi']
  have hr' : IsRivalList (1 - (d ∘ e.symm) (e i)) (rStar : Multiset ℝ) := by rwa [hdi']
  have hmaj' : ∀ {m : ℕ} (a : Fin m → ℝ),
      (List.ofFn a : Multiset ℝ) = rivalList (d ∘ e.symm) (e i) →
      Majorizes (fun k : Fin rStar.length => rStar[k]) a := by
    intro m a ha
    exact hmaj a (ha.trans (rivalList_comp_equiv e d i))
  have hnn : ∀ x ∈ rStar, 0 ≤ x := fun x hx => hr.1 x (Multiset.mem_coe.mpr hx)
  obtain ⟨hA, hB⟩ := h_lem_7_1 T hT (d ∘ e.symm) hd' (e i) hi' rStar hr' hmaj'
  obtain ⟨L, hLpos, hLsum, hLfilt, hA', hB'⟩ :=
    l71_pack hnn _ (fun x => by simp) hA hB (fun x => by cases x <;> rfl)
  rw [hdi'] at hA' hB'
  refine ⟨L, hLpos, hLsum, hLfilt, ?_, ?_⟩
  · intro η hη b s hbs hpass
    exact meshTestPasses_of_equiv_pred e (fZ := fun x => smoothedControl (d i) x η)
      (hA' η hη b s hbs hpass)
  · intro tests htests ZStar hZStar hpass
    obtain ⟨ZW, hZW_ctrl, hZW_pass⟩ := hB' tests htests ZStar hZStar hpass
    refine ⟨fun π => ZW (pullbackOrder e.symm π), fun π => ?_, fun p hp => ?_⟩
    · have hc := hZW_ctrl (pullbackOrder e.symm π)
      rw [predecessorMass_push e d π i] at hc
      exact hc
    · refine meshTestPasses_of_equiv e (ZW := ZW) (fun π' => ?_) (hZW_pass p hp)
      rw [pullbackOrder_symm_pullbackOrder]

private lemma term_lift.{u_tc1, u_tc2, u}
    (h_tc : S_clm_terminal_comparison.{u_tc1, u_tc2})
    {T : CostTable} (hT : T.Valid)
    (hdM :
      let dM : Option Unit → ℝ := fun | none => sec7M | some () => 1 - sec7M
      meshTestPasses T none dM
        (fun π => basicControl sec7M (predecessorMass dM π.precedes none)) 1 0 1)
    {t b : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ min 1 (t / sec7M))
    {V : Type u} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) {i : V} (hdi : d i = t)
    {η : ℝ} (hη : ValidSmoothingParam t η) :
    (∀ π : PermanentOrder V,
      IsControl t (predecessorMass d π.precedes i)
        (smoothedControl t (predecessorMass d π.precedes i) η)) ∧
    meshTestPasses T i d
      (fun π => smoothedControl t (predecessorMass d π.precedes i) η) b 0 1 := by
  let e := (Fintype.equivFin V).trans Equiv.ulift.symm
  have h := (h_tc T hT hdM t b ht0 ht1 hb0 hb1 (d ∘ e.symm) (e i)
    (stdSimplex_comp_equiv e hd) (by simp [hdi])).2.1 η hη
  refine ⟨fun π => ?_, ?_⟩
  · have hc := h.1 (pullbackOrder e.symm π)
    beta_reduce at hc
    rw [predecessorMass_push e d π i] at hc
    exact hc
  · exact meshTestPasses_of_equiv_pred e (fZ := fun x => smoothedControl t x η) h.2.2

/-! ### 6. Main proof with fully independent universe parameters -/

private theorem main_proof.{u_l71, u_e1a, u_e1b, u_e2, u_e3, u_z1, u_z2, u_tc1, u_tc2, u}
    (h_lem_7_1 : S_lem_7_1.{u_l71})
    (h_maj : S_clm_special_lists_majorize)
    (h_e1 : S_clm_e1.{u_e1a, u_e1b})
    (h_e2 : S_clm_e2.{u_e2})
    (h_e3 : S_clm_e3.{u_e3})
    (h_zeta : S_clm_z_eta_coincides_z0.{u_z1, u_z2})
    (h_tc : S_clm_terminal_comparison.{u_tc1, u_tc2}) :
    S_clm_all_vertices_small.{u} := by
  have hT : paperCostTable.Valid := paperCostTable_valid
  have hM_pos : 0 < sec7M := by rw [sec7M_eq]; norm_num
  have hM_le_one : sec7M ≤ 1 := by rw [sec7M_eq]; norm_num
  have hδ_pos : 0 < sec7Delta := by rw [sec7Delta_eq]; norm_num
  -- Anchor terminal test at `t = M`, `b = 1` on `Option Unit` from `(E1)`.
  have hdM_pass :
      let dM : Option Unit → ℝ := fun | none => sec7M | some () => 1 - sec7M
      meshTestPasses paperCostTable none dM
        (fun π => basicControl sec7M (predecessorMass dM π.precedes none)) 1 0 1 := by
    intro dM
    let eM := (Equiv.ulift (α := Option Unit)).symm
    have hdM_simp : dM ∈ stdSimplex ℝ (Option Unit) := by
      refine ⟨fun x => ?_, ?_⟩
      · cases x with
        | none => exact hM_pos.le
        | some u => cases u; dsimp [dM]; linarith
      · rw [Fintype.sum_option, Fintype.sum_unique]
        change sec7M + (1 - sec7M) = 1
        ring
    have hdM_riv : rivalList dM none = singleRivalMultiset (1 - sec7M) := by
      unfold rivalList singleRivalMultiset singleRivalList
      have her : (Finset.univ : Finset (Option Unit)).erase none = {some ()} := by
        ext x; cases x with
        | none => simp
        | some u => cases u; simp
      rw [her]; simp [dM]
    have hW := h_e1.2 (dM ∘ eM.symm) (eM none)
      (stdSimplex_comp_equiv eM hdM_simp) (by simp [dM])
      (by rw [rivalList_comp_equiv, hdM_riv])
    exact meshTestPasses_of_equiv_pred eM (fZ := fun x => basicControl sec7M x) hW
  intro V _ _ d hd hdM
  have hsingle : ∀ (i : V), 0 < d i →
      let t : ℝ := d i
      ∀ (B_i : ℝ),
        sec7Delta * t ≤ B_i →
        B_i ≤ t / sec7M →
        (sec7Kappa t * t < B_i →
          ∃ bUpper ∈ Set.Icc B_i 1,
            meshTestPasses paperCostTable i d
              (fun π => sec7Control t (predecessorMass d π.precedes i))
              bUpper (1 - bUpper) 1) →
        ∀ b ∈ Set.Icc (sec7Delta * t) B_i,
          ∃ Z_i : PermanentOrder V → ℝ → ℝ,
            (∀ π : PermanentOrder V,
              IsControl t (predecessorMass d π.precedes i) (Z_i π)) ∧
            (∀ s ∈ ({0, 1 - b} : Set ℝ), ∀ σ ∈ ({0, 1} : Set ℝ),
              meshTestPasses paperCostTable i d Z_i b s σ) := by
    intro i hi
    dsimp only
    set t : ℝ := d i with ht_def
    set W : ℝ := 1 - t with hW_def
    intro B_i hB_lo hB_hi hB_upper b hb
    have htM : t ≤ sec7M := hdM i
    have ht1 : t ≤ 1 := htM.trans hM_le_one
    have hW_nn : 0 ≤ W := by linarith
    have ht_div_le_one : t / sec7M ≤ 1 := (div_le_one hM_pos).mpr htM
    have ⟨hκ_lo, hκ_hi⟩ := sec7Kappa_bounds t
    have hδt_nn : 0 ≤ sec7Delta * t := mul_nonneg hδ_pos.le hi.le
    have hδt_le_κt : sec7Delta * t ≤ sec7Kappa t * t :=
      mul_le_mul_of_nonneg_right hκ_lo hi.le
    have hκt_le_div : sec7Kappa t * t ≤ t / sec7M := by
      rw [le_div_iff₀ hM_pos, sec7M_eq]
      nlinarith
    have hκt_le_one : sec7Kappa t * t ≤ 1 := hκt_le_div.trans ht_div_le_one
    have hδt_le_one : sec7Delta * t ≤ 1 := hδt_le_κt.trans hκt_le_one
    have hb_nn : 0 ≤ b := hδt_nn.trans hb.1
    have hb_le_div : b ≤ t / sec7M := hb.2.trans hB_hi
    have hb_le_one : b ≤ 1 := hb_le_div.trans ht_div_le_one
    have hb_le_min : b ≤ min 1 (t / sec7M) := le_min hb_le_one hb_le_div
    -- Set up the two-rival profile `r⁰` (with zeros filtered out, matching Lemma 7.1).
    let r0 : List ℝ := rZeroList W
    have hr0 : IsRivalList W (r0 : Multiset ℝ) := isRivalList_rZeroList hW_nn
    have hr0_sum : r0.sum = W := by simpa using hr0.2
    -- `r⁰` majorizes `rivalList d i`.
    have hr0_maj_d : ∀ {m : ℕ} (a : Fin m → ℝ), (List.ofFn a : Multiset ℝ) = rivalList d i →
        Majorizes (fun idx : Fin r0.length => r0[idx]) a := by
      refine (h_maj W hW_nn).2 (rivalList d i) (isRivalList_rivalList hd i) ?_
      intro x hx
      unfold rivalList at hx
      rcases Multiset.mem_map.mp hx with ⟨j, _, rfl⟩
      exact hdM j
    obtain ⟨L0, hL0pos, hL0sum, hL0filt, hA0, hB0⟩ :=
      lem71_lift h_lem_7_1 hT hd (i := i) (t := t) ht_def.symm hi hr0 hr0_maj_d
    let V0 := Option (Fin L0.length)
    let d0 : V0 → ℝ := dOfList t L0
    let i0 : V0 := none
    have hd0 : d0 ∈ stdSimplex ℝ V0 :=
      dOfList_mem_stdSimplex hi.le (fun x hx => (hL0pos x hx).le)
        (by rw [hL0sum, hr0_sum]; linarith)
    have hd0_i0 : d0 i0 = t := rfl
    have hr0_riv : rivalList d0 i0 = (L0 : Multiset ℝ) := rivalList_dOfList t L0
    have hr0_filt : ∀ {inst1 inst2 : DecidablePred (fun x : ℝ => x ≠ 0)},
        @Multiset.filter ℝ (· ≠ 0) inst1 (rivalList d0 i0) =
          @Multiset.filter ℝ (· ≠ 0) inst2 (rZeroMultiset W) := by
      intro inst1 inst2
      rw [hr0_riv]
      exact hL0filt
    let Z0 : PermanentOrder V0 → ℝ → ℝ :=
      fun π => basicControl t (predecessorMass d0 π.precedes i0)
    -- `(E2)` on `(d0, i0)`.
    have ⟨he2_unm, he2_mk⟩ :
        meshTestPasses paperCostTable i0 d0 Z0 (sec7Delta * t) (1 - sec7Delta * t) 0 ∧
        meshTestPasses paperCostTable i0 d0 Z0 (sec7Kappa t * t) (1 - sec7Kappa t * t) 1 := by
      let e0 : V0 ≃ ULift.{u_e2} V0 := Equiv.ulift.symm
      have he2 := h_e2 t hi htM (d0 ∘ e0.symm) (e0 i0)
        (stdSimplex_comp_equiv e0 hd0) (by simp [hd0_i0])
        (by
          rw [rivalList_comp_equiv]
          exact hr0_filt)
      refine ⟨?_, ?_⟩
      · exact meshTestPasses_of_equiv_pred e0 (fZ := fun x => basicControl t x) he2.1
      · have hmk := he2.2 (sec7BandOf t) (sec7BandClosed_bandOf hi htM)
        exact meshTestPasses_of_equiv_pred e0 (fZ := fun x => basicControl t x) hmk
    -- Split on whether `b ≤ κ(t) * t` or `κ(t) * t < b`.
    rcases le_or_gt b (sec7Kappa t * t) with hb_le_κ | hκ_lt_b
    · -- Case 1: `b ∈ [δ t, κ t]`, transfer `Z₀` from `r⁰` via Lemma 7.1(b).
      have ⟨hZ0_ctrl, h0_mk_term⟩ :=
        term_lift h_tc hT hdM_pass hi ht1 hb_nn hb_le_min hd0 hd0_i0 (validSmoothingParam_zero t)
      have h0_unm_term : meshTestPasses paperCostTable i0 d0 Z0 b 0 0 :=
        meshTestPasses_unmarked_terminal hT i0 d0 Z0 hb_nn
      have h0_unm_cont : meshTestPasses paperCostTable i0 d0 Z0 b (1 - b) 0 :=
        meshTestPasses_unmarked_cont_mono hT hb.1 hb_le_one he2_unm
      -- Marked continuation at `δ t` on `r⁰` from `(E1)` on `[W]` and Lemma 7.1(a).
      have h0_mk_cont_δ :
          meshTestPasses paperCostTable i0 d0 Z0 (sec7Delta * t) (1 - sec7Delta * t) 1 := by
        let r1 : List ℝ := singleRivalList W
        have hr1 : IsRivalList (1 - t) (r1 : Multiset ℝ) := isRivalList_singleRivalList hW_nn
        have hr1_sum : r1.sum = W := by simp [r1, singleRivalList]
        have hr1_maj_d0 : ∀ {m : ℕ} (a : Fin m → ℝ),
            (List.ofFn a : Multiset ℝ) = rivalList d0 i0 →
            Majorizes (fun idx : Fin r1.length => r1[idx]) a :=
          (h_maj W hW_nn).1 (rivalList d0 i0) (isRivalList_rivalList hd0 i0)
        obtain ⟨L1, hL1pos, hL1sum, hL1filt, hA1, -⟩ :=
          lem71_lift h_lem_7_1 hT hd0 (i := i0) (t := t) hd0_i0 hi hr1 hr1_maj_d0
        have hd1 : dOfList t L1 ∈ stdSimplex ℝ (Option (Fin L1.length)) :=
          dOfList_mem_stdSimplex hi.le (fun x hx => (hL1pos x hx).le)
            (by rw [hL1sum, hr1_sum]; linarith)
        have he1_pass : meshTestPasses paperCostTable (none : Option (Fin L1.length))
            (dOfList t L1)
            (fun π => smoothedControl t (predecessorMass (dOfList t L1) π.precedes none) 0)
            (sec7Delta * t) (1 - sec7Delta * t) 1 := by
          let e1 := (Equiv.ulift (α := Option (Fin L1.length))).symm
          have hW1 := h_e1.1 t hi ht1 ((dOfList t L1) ∘ e1.symm) (e1 none)
            (stdSimplex_comp_equiv e1 hd1) (by simp [dOfList])
            (by
              rw [rivalList_comp_equiv, rivalList_dOfList]
              exact hL1filt)
            (1 - sec7Delta * t) (by simp) 1 (by simp)
          exact meshTestPasses_of_equiv_pred e1 (fZ := fun x => basicControl t x) hW1
        exact hA1 0 (validSmoothingParam_zero t) (sec7Delta * t) (1 - sec7Delta * t)
          ⟨hδt_nn, hδt_le_one, by linarith, le_rfl⟩ he1_pass
      have h0_mk_cont : meshTestPasses paperCostTable i0 d0 Z0 b (1 - b) 1 :=
        meshTestPasses_cont_interp hb.1 hb_le_κ h0_mk_cont_δ he2_mk
      let tests : Set (ℝ × ℝ × ℝ) :=
        {p | p.1 = b ∧ p.2.1 ∈ ({0, 1 - b} : Set ℝ) ∧ p.2.2 ∈ ({0, 1} : Set ℝ)}
      have htests_valid : ∀ p ∈ tests, ValidBenchmarkCoeffs p.1 p.2.1 ∧ IsRelevanceBit p.2.2 := by
        rintro ⟨b', s', σ'⟩ ⟨rfl, hs', hσ'⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs' hσ'
        refine ⟨?_, hσ'⟩
        rcases hs' with rfl | rfl
        · exact ⟨hb_nn, hb_le_one, le_rfl, by linarith⟩
        · exact ⟨hb_nn, hb_le_one, by linarith, le_rfl⟩
      have htests_pass : ∀ p ∈ tests, meshTestPasses paperCostTable i0 d0 Z0 p.1 p.2.1 p.2.2 := by
        rintro ⟨b', s', σ'⟩ ⟨rfl, hs', hσ'⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs' hσ'
        rcases hs' with rfl | rfl <;> rcases hσ' with rfl | rfl
        · exact h0_unm_term
        · exact h0_mk_term
        · exact h0_unm_cont
        · exact h0_mk_cont
      obtain ⟨Z_i, hZi_ctrl, hZi_pass⟩ :=
        hB0 tests htests_valid Z0 hZ0_ctrl htests_pass
      exact ⟨Z_i, hZi_ctrl, fun s hs σ hσ => hZi_pass (b, s, σ) ⟨rfl, hs, hσ⟩⟩
    · -- Case 2: `κ t < b ≤ B_i`, use `Z_η` directly on the actual profile `d`.
      have hη_valid : ValidSmoothingParam t (sec7Eta t) := validSmoothingParam_sec7Eta hi htM
      let Zη : PermanentOrder V → ℝ → ℝ :=
        fun π => sec7Control t (predecessorMass d π.precedes i)
      have ⟨hZη_ctrl, h_mk_term⟩ :=
        term_lift h_tc hT hdM_pass hi ht1 hb_nn hb_le_min hd rfl hη_valid
      have h_unm_term : meshTestPasses paperCostTable i d Zη b 0 0 :=
        meshTestPasses_unmarked_terminal hT i d Zη hb_nn
      -- Unmarked continuation at `κ t` from `(E3)`, then monotonicity to `b`.
      have he3_pass :
          meshTestPasses paperCostTable i d Zη (sec7Kappa t * t) (1 - sec7Kappa t * t) 0 := by
        let e3 : V ≃ ULift.{u_e3} (Fin (Fintype.card V)) :=
          (Fintype.equivFin V).trans Equiv.ulift.symm
        have hW3 := h_e3 (d ∘ e3.symm) (stdSimplex_comp_equiv e3 hd)
          (fun w => hdM (e3.symm w)) (e3 i) (by simpa [ht_def] using hi)
        dsimp only at hW3
        have hdi3 : (d ∘ e3.symm) (e3 i) = t := by simp [ht_def]
        rw [hdi3] at hW3
        exact meshTestPasses_of_equiv_pred e3 (fZ := fun x => sec7Control t x) hW3
      have h_unm_cont : meshTestPasses paperCostTable i d Zη b (1 - b) 0 :=
        meshTestPasses_unmarked_cont_mono hT hκ_lt_b.le hb_le_one he3_pass
      -- Marked continuation at `κ t` from `(E2)`, `Z_η = Z₀` on `r⁰`, and Lemma 7.1(a).
      have hZη_eq_Z0 :
          (fun π : PermanentOrder V0 =>
            smoothedControl t (predecessorMass d0 π.precedes i0) (sec7Eta t)) = Z0 := by
        funext π
        let ez := (Equiv.ulift (α := V0)).symm
        have hz := (h_zeta t hi htM).2.2 (d0 ∘ ez.symm) (ez i0)
          (pullbackOrder ez.symm π).precedes
          (by rw [rivalList_comp_equiv]; exact hr0_filt)
        have heq := hz.1
        rw [predecessorMass_push ez d0 π i0] at heq
        exact heq
      have h_mk_cont_κ :
          meshTestPasses paperCostTable i d Zη (sec7Kappa t * t) (1 - sec7Kappa t * t) 1 := by
        refine hA0 (sec7Eta t) hη_valid (sec7Kappa t * t) (1 - sec7Kappa t * t)
          ⟨hδt_nn.trans hδt_le_κt, hκt_le_one, by linarith, le_rfl⟩ ?_
        change meshTestPasses paperCostTable i0 d0
          (fun π => smoothedControl t (predecessorMass d0 π.precedes i0) (sec7Eta t)) _ _ 1
        rw [hZη_eq_Z0]
        exact he2_mk
      -- Marked continuation at `bUpper ∈ [B_i, 1]` by hypothesis, then interpolate to `b`.
      obtain ⟨bUpper, hbUpper_mem, h_upper⟩ := hB_upper (hκ_lt_b.trans_le hb.2)
      have h_mk_cont : meshTestPasses paperCostTable i d Zη b (1 - b) 1 :=
        meshTestPasses_cont_interp hκ_lt_b.le (hb.2.trans hbUpper_mem.1) h_mk_cont_κ h_upper
      refine ⟨Zη, hZη_ctrl, fun s hs σ hσ => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs hσ
      rcases hs with rfl | rfl <;> rcases hσ with rfl | rfl
      · exact h_unm_term
      · exact h_mk_term
      · exact h_unm_cont
      · exact h_mk_cont
  refine ⟨hsingle, fun B b hBb => ?_⟩
  classical
  refine ⟨fun i => if hi : 0 < d i then
      Classical.choose (hsingle i hi (B i) (hBb i hi).1 (hBb i hi).2.1 (hBb i hi).2.2.1
        (b i) (hBb i hi).2.2.2)
    else fun _ _ => 0, fun i hi => ?_⟩
  simp only [dif_pos hi]
  exact Classical.choose_spec (hsingle i hi (B i) (hBb i hi).1 (hBb i hi).2.1 (hBb i hi).2.2.1
    (b i) (hBb i hi).2.2.2)

end UL.Proof_clm_all_vertices_small_Claude1

namespace UL

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_all_vertices_small (h_rem_4_3 : S_rem_4_3) (h_lem_5_1 : S_lem_5_1) (h_rem_5_5 : S_rem_5_5) (h_lem_7_1 : S_lem_7_1) (h_clm_special_lists_majorize : S_clm_special_lists_majorize) (h_clm_e1 : S_clm_e1) (h_clm_e2 : S_clm_e2) (h_clm_e3 : S_clm_e3) (h_clm_z_eta_coincides_z0 : S_clm_z_eta_coincides_z0) (h_clm_terminal_comparison : S_clm_terminal_comparison) : S_clm_all_vertices_small := by
  exact Proof_clm_all_vertices_small_Claude1.main_proof h_lem_7_1 h_clm_special_lists_majorize
    h_clm_e1 h_clm_e2 h_clm_e3 h_clm_z_eta_coincides_z0 h_clm_terminal_comparison

end UL
