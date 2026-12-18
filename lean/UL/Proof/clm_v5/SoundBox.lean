import UL.Proof.clm_v5.SoundCore
import UL.Proof.clm_a1_fixed_cuts
import UL.Proof.clm_4_1
import UL.Proof.clm_v1
set_option autoImplicit false

namespace UL.Proof_clm_v5

open UL

/-! ## Generic list lemmas -/

namespace SB

/-- A permutation of lists gives an index bijection. -/
theorem perm_index {α : Type*} {l l' : List α} (h : l.Perm l') :
    ∃ f : Fin l.length → Fin l'.length, Function.Injective f ∧ ∀ j, l'.get (f j) = l.get j := by
  induction h with
  | nil => exact ⟨fun j => j, fun _ _ h => h, fun _ => rfl⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨f, hf, hfe⟩ := ih
    let f' : Fin (l₁.length + 1) → Fin (l₂.length + 1) := Fin.cases 0 (fun j => (f j).succ)
    refine ⟨f', ?_, ?_⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact absurd hij.symm (by simp [f'])
      | succ i =>
        cases j using Fin.cases with
        | zero => exact absurd hij (by simp [f'])
        | succ j =>
          have : (f i).succ = (f j).succ := hij
          rw [hf (Fin.succ_injective _ this)]
    · intro j
      cases j using Fin.cases with
      | zero => rfl
      | succ j => simpa [f'] using hfe j
  | swap x y l =>
    refine ⟨Equiv.swap (0 : Fin (l.length + 2)) 1, (Equiv.swap _ _).injective, ?_⟩
    intro j
    rcases j with ⟨j, hj⟩
    rcases j with _ | _ | j
    · rfl
    · rfl
    · have h1 : (⟨j + 2, hj⟩ : Fin (l.length + 2)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      have h2 : (⟨j + 2, hj⟩ : Fin (l.length + 2)) ≠ 1 := by
        intro h; have := congrArg Fin.val h; simp at this
      show (x :: y :: l).get (Equiv.swap (0 : Fin (l.length + 2)) 1 ⟨j + 2, hj⟩) = _
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      rfl
  | trans _ _ ih1 ih2 =>
    obtain ⟨f, hf, hfe⟩ := ih1
    obtain ⟨g, hg, hge⟩ := ih2
    exact ⟨g ∘ f, hg.comp hf, fun j => (hge (f j)).trans (hfe j)⟩

/-- Two disjoint filters concatenated are a permutation of the joint filter. -/
theorem filter_append_perm {α : Type*} (p q : α → Bool) (l : List α)
    (hpq : ∀ x, ¬ (p x = true ∧ q x = true)) :
    (l.filter p ++ l.filter q).Perm (l.filter (fun x => p x || q x)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hp : p x = true
    · have hq : q x = false := by
        cases h : q x
        · rfl
        · exact absurd ⟨hp, h⟩ (hpq x)
      simp only [List.filter_cons, hp, hq, if_true, Bool.true_or, List.cons_append]
      exact ih.cons x
    · have hp' : p x = false := by simpa using hp
      by_cases hq : q x = true
      · simp only [List.filter_cons, hp', hq, Bool.false_or, if_true]
        simp only [Bool.false_eq_true, if_false]
        exact List.perm_middle.trans (ih.cons x)
      · have hq' : q x = false := by simpa using hq
        simp only [List.filter_cons, hp', hq', Bool.false_or, Bool.false_eq_true, if_false]
        exact ih

/-- Filtering positive values of `f` over `range N` only sees indices below `n` if `f` vanishes
from `n` on. -/
theorem filter_pos_range {f : ℕ → ℝ} {n N : ℕ} (hnN : n ≤ N) (hf : ∀ k, n ≤ k → f k = 0) :
    ((List.range N).map f).filter (fun x => decide (0 < x)) =
      ((List.range n).map f).filter (fun x => decide (0 < x)) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hnN
  rw [List.range_add, List.map_append, List.filter_append]
  have : ((List.map (fun x => n + x) (List.range c)).map f).filter (fun x => decide (0 < x)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp only [List.map_map, List.mem_map, List.mem_range, Function.comp] at hx
    obtain ⟨k, -, rfl⟩ := hx
    simp [hf (n + k) (Nat.le_add_right _ _)]
  rw [this, List.append_nil]

theorem sum_filter_of_zero {α : Type*} (p : α → Bool) (f : α → ℚ) (l : List α)
    (h : ∀ x ∈ l, p x = false → f x = 0) :
    ((l.filter p).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases hp : p x = true
    · simp [hp, ih']
    · have hp' : p x = false := by simpa using hp
      simp [hp', ih', h x List.mem_cons_self hp']

theorem list_sum_range (g : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map g).sum = ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem sum_getD_range (l : List ℝ) (m : ℕ) (hm : l.length ≤ m) :
    ∑ j ∈ Finset.range m, l.getD j 0 = l.sum := by
  induction l generalizing m with
  | nil => simp
  | cons x l ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.sum_cons]
    rw [ih m' (by simpa using hm)]
    ring

/-! ### Strictly sorted lists and consecutive pairs -/

theorem chain_exists (l : List ℚ) (hl : l.Pairwise (· < ·)) (x0 xN : ℚ) (h0 : x0 ∈ l)
    (hN : xN ∈ l) (t : ℝ) (ht0 : (x0 : ℝ) < t) (htN : t ≤ xN) :
    ∃ p ∈ l.zip l.tail, (p.1 : ℝ) < t ∧ t ≤ p.2 := by
  induction l generalizing x0 with
  | nil => simp at h0
  | cons c rest ih =>
    rw [List.pairwise_cons] at hl
    have hc : ∀ y ∈ c :: rest, c ≤ y := by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact le_rfl
      · exact (hl.1 y hy).le
    cases rest with
    | nil =>
      have e0 : x0 = c := by simpa using h0
      have eN : xN = c := by simpa using hN
      subst e0; subst eN
      exact absurd (lt_of_lt_of_le ht0 htN) (lt_irrefl _)
    | cons d rest' =>
      by_cases htd : t ≤ (d : ℝ)
      · refine ⟨(c, d), by simp, ?_, htd⟩
        have := hc x0 h0
        have : (c : ℝ) ≤ x0 := by exact_mod_cast this
        show (c : ℝ) < t
        linarith
      · push_neg at htd
        have hNmem : xN ∈ d :: rest' := by
          rcases List.mem_cons.1 hN with hxN | h
          · exfalso
            have : (c : ℝ) < d := by exact_mod_cast hl.1 d (by simp)
            rw [hxN] at htN
            linarith
          · exact h
        obtain ⟨p, hp, h1, h2⟩ := ih hl.2 d (by simp) hNmem htd
        refine ⟨p, ?_, h1, h2⟩
        simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]
        right; simpa using hp

theorem zip_mem_fst {l : List ℚ} {p : ℚ × ℚ} (hp : p ∈ l.zip l.tail) : p.1 ∈ l :=
  (List.of_mem_zip hp).1

theorem zip_mem_snd {l : List ℚ} {p : ℚ × ℚ} (hp : p ∈ l.zip l.tail) : p.2 ∈ l :=
  List.mem_of_mem_tail (List.of_mem_zip hp).2

theorem zip_between (l : List ℚ) (hl : l.Pairwise (· < ·)) (p : ℚ × ℚ)
    (hp : p ∈ l.zip l.tail) : ∀ c ∈ l, c ≤ p.1 ∨ p.2 ≤ c := by
  induction l with
  | nil => simp at hp
  | cons x rest ih =>
    rw [List.pairwise_cons] at hl
    cases rest with
    | nil => simp at hp
    | cons y rest' =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
      intro c hc
      rcases hp with rfl | hp
      · rcases List.mem_cons.1 hc with rfl | hc
        · left; exact le_rfl
        · rcases List.mem_cons.1 hc with rfl | hc
          · right; exact le_rfl
          · right; exact (List.pairwise_cons.1 hl.2).1 c hc |>.le
      · have hp' : p ∈ (y :: rest').zip (y :: rest').tail := by simpa using hp
        rcases List.mem_cons.1 hc with rfl | hc
        · left; exact (hl.1 p.1 (zip_mem_fst hp')).le
        · exact ih hl.2 hp' c hc

theorem zip_next (l : List ℚ) (hl : l.Pairwise (· < ·)) (b c : ℚ) (hb : b ∈ l) (hc : c ∈ l)
    (hbc : b < c) : ∃ b', (b, b') ∈ l.zip l.tail := by
  induction l with
  | nil => simp at hb
  | cons x rest ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.1 hb with rfl | hb'
    · cases rest with
      | nil =>
        have : c = b := by simpa using hc
        exact absurd (this ▸ hbc) (lt_irrefl _)
      | cons y rest' => exact ⟨y, by simp⟩
    · have hc' : c ∈ rest := by
        rcases List.mem_cons.1 hc with rfl | h
        · exact absurd (lt_trans (hl.1 b hb') hbc) (lt_irrefl _)
        · exact h
      obtain ⟨b', hb''⟩ := ih hl.2 hb' hc'
      refine ⟨b', ?_⟩
      cases rest with
      | nil => simp at hb''
      | cons y rest' =>
        simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]
        right; simpa using hb''

end SB
/-! ## Shifting the price and the target -/

namespace SB

open MeasureTheory

/-- The test value at `(γ, B)` from the test value at `(γ₀, b̃)` (`σ = 1`, `s = 1 - b`):
the difference is `(b̃ - B)(γ - Φ) + (γ₀ - γ) b̃` with `Φ = 𝔼[P G_B] - a' X' ≤ 1`. -/
theorem shift_alg {V : Type*} [Fintype V] [DecidableEq V] (γ₀ γ : ℝ) (T : CostTable) (i : V)
    (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ) (q X : ℝ)
    (ν : PermanentOrder (WithPhantom V) → Measure ℝ) (bt B : ℝ) (B' : WithPhantom V)
    (h : 0 ≤ lawTestValueWithGamma γ₀ T i d Z q X ν bt (1 - bt) 1 B')
    (hΦ : lawPosteriorExpectedCost T q i d Z ν 1 B' -
      T.evalBaseline (exposureUpdate q (d i) 1) * indepCoverageUpdate X (d i) 1 ≤ 1)
    (hBb : B ≤ bt) (hm : (1 - γ) * (bt - B) ≤ (γ₀ - γ) * bt) :
    0 ≤ lawTestValueWithGamma γ T i d Z q X ν B (1 - B) 1 B' := by
  unfold lawTestValueWithGamma testValueFromExpWithGamma at h ⊢
  simp only at h ⊢
  set Φ := lawPosteriorExpectedCost T q i d Z ν 1 B' -
    T.evalBaseline (exposureUpdate q (d i) 1) * indepCoverageUpdate X (d i) 1 with hΦdef
  have e1 : ∀ b : ℝ, (1 - b) * (lawPosteriorExpectedCost T q i d Z ν 1 B' -
      T.evalBaseline (exposureUpdate q (d i) 1) * indepCoverageUpdate X (d i) 1) = (1 - b) * Φ :=
    fun b => rfl
  rw [e1] at h ⊢
  have hp : (bt - B) * Φ ≤ (bt - B) * 1 := mul_le_mul_of_nonneg_left hΦ (by linarith)
  nlinarith

theorem integral_le_one_of_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : ∀ᵐ x ∂μ, f x ≤ 1) : ∫ x, f x ∂μ ≤ 1 := by
  by_cases hi : Integrable f μ
  · calc ∫ x, f x ∂μ ≤ ∫ _x, (1 : ℝ) ∂μ := integral_mono_ae hi (integrable_const 1) hf
      _ = 1 := by simp
  · rw [integral_undef hi]; norm_num

theorem isProb_uniformUnitMeasure : IsProbabilityMeasure uniformUnitMeasure := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_ <;>
    simp [Real.volume_Icc]

theorem isProb_keyMeasureWithPhantom (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasureWithPhantom V) := by
  haveI := isProb_uniformUnitMeasure
  haveI : IsProbabilityMeasure (keyMeasure V) := by unfold keyMeasure; infer_instance
  unfold keyMeasureWithPhantom
  infer_instance

theorem meshPoints_Icc {v : ℝ} (hv : v ∈ meshPoints) : v ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨k, hk, rfl⟩ := hv
  unfold meshPoint
  have hN : (0 : ℝ) < meshN := by norm_num [meshN]
  have hk' : (k : ℝ) ≤ meshN := by exact_mod_cast hk
  exact ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_le_one hN).2 hk'⟩

theorem posteriorOp_le_one {t x : ℝ} {Z G : ℝ → ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hx : 0 ≤ x) (hxt : x + t ≤ 1) (hZ : IsControl t x Z)
    (hG : ∀ u ∈ Set.Icc (0 : ℝ) 1, G u ≤ 1)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    posteriorOp x t Z 1 G v ≤ 1 := by
  have hr : 1 - v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hZb := (P_clm_4_1.{0} t x 0 ht ht1 hx hxt ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩).1 Z hZ
    (1 - v) hr
  have h1 : x * G (branchCoverage1 x t Z v) ≤ x := by
    rcases hx.eq_or_lt with rfl | hxp
    · simp
    · have hlo := hZb.1
      have hhi : Z (1 - v) ≤ (x + t) * (1 - v) := le_trans hZb.2 (min_le_right _ _)
      have hu : branchCoverage1 x t Z v ∈ Set.Icc (0 : ℝ) 1 := by
        unfold branchCoverage1
        constructor
        · have : ((x + t) * (1 - v) - Z (1 - v)) / x ≤ 1 :=
            (div_le_one hxp).mpr (by nlinarith [hr.1, hr.2])
          linarith
        · have : 0 ≤ ((x + t) * (1 - v) - Z (1 - v)) / x :=
            div_nonneg (by linarith) hxp.le
          linarith
      nlinarith [hG _ hu]
  have h0 : (1 - x) * G (branchCoverage0 x t Z 1 v) ≤ 1 - x := by
    rcases (show x ≤ 1 by linarith).eq_or_lt with rfl | hxl
    · simp
    · have hden : 0 < 1 - x := by linarith
      have hu : branchCoverage0 x t Z 1 v ∈ Set.Icc (0 : ℝ) 1 := by
        change 0 ≤ 1 - ((1 - (x + t)) * (1 - v) + (1 - 1) * Z (1 - v)) / (1 - x) ∧
          1 - ((1 - (x + t)) * (1 - v) + (1 - 1) * Z (1 - v)) / (1 - x) ≤ 1
        rw [sub_self, zero_mul, add_zero]
        constructor
        · have : (1 - (x + t)) * (1 - v) / (1 - x) ≤ 1 :=
            (div_le_one hden).mpr (by nlinarith [hr.1, hr.2, ht, hxt])
          linarith
        · have : 0 ≤ (1 - (x + t)) * (1 - v) / (1 - x) :=
            div_nonneg (mul_nonneg (by linarith) hr.1) hden.le
          linarith
      nlinarith [hG _ hu]
  unfold posteriorOp
  linarith

theorem maxExposure_eq : maxExposure = 7 / 2 := by
  unfold maxExposure maxExposureQ exposureKnotsQ; norm_num

/-- `Φ = 𝔼[P G_B] - a' X' ≤ 1` for the smoothed control. -/
theorem phi_le_one {V : Type*} [Fintype V] [DecidableEq V] (T : CostTable) (hT : T.Valid)
    (i : V) (d : V → ℝ) (η : ℝ) (ht : 0 < d i) (ht1 : d i ≤ 1)
    (hη : ValidSmoothingParam (d i) η)
    (hx : ∀ π : PermanentOrder V, 0 ≤ alg1PredMass d π i ∧ alg1PredMass d π i + d i ≤ 1)
    (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) exposureCap) (X : ℝ)
    (hX : X ∈ Set.Icc (exposureLower q) (exposureUpper q))
    (ν : PermanentOrder (WithPhantom V) → Measure ℝ)
    (hν : ∀ πExt : PermanentOrder (WithPhantom V), IsMeshLawFor q X (ν πExt))
    (B' : WithPhantom V) :
    lawPosteriorExpectedCost T q i d
        (fun π => smoothedControl (d i) (alg1PredMass d π i) η) ν 1 B' -
      T.evalBaseline (exposureUpdate q (d i) 1) * indepCoverageUpdate X (d i) 1 ≤ 1 := by
  have hcap : exposureCap = 7 / 2 := rfl
  have hqn : exposureUpdate q (d i) 1 ∈ Set.Icc (0 : ℝ) maxExposure := by
    rw [maxExposure_eq]
    unfold exposureUpdate
    rw [hcap] at hq ⊢
    constructor
    · exact le_min (by norm_num) (by linarith [hq.1])
    · exact min_le_left _ _
  have ha : 0 ≤ T.evalBaseline (exposureUpdate q (d i) 1) := (hT.2.1 _ hqn).1
  have hX0 : 0 ≤ X := by
    have := hX.1
    unfold exposureLower at this
    have : Real.exp (-q) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hq.1])
    linarith
  have hX1 : X ≤ 1 := le_trans hX.2 (min_le_left _ _)
  have hXn : 0 ≤ indepCoverageUpdate X (d i) 1 := by
    unfold indepCoverageUpdate; nlinarith
  have hP : lawPosteriorExpectedCost T q i d
      (fun π => smoothedControl (d i) (alg1PredMass d π i) η) ν 1 B' ≤ 1 := by
    unfold lawPosteriorExpectedCost
    haveI := isProb_keyMeasureWithPhantom V
    apply integral_le_one_of_ae
    refine Filter.Eventually.of_forall fun p => ?_
    simp only
    haveI : IsProbabilityMeasure (ν (extendedPermanentOrder p.1 p.2)) :=
      (hν (extendedPermanentOrder p.1 p.2)).1.1
    apply integral_le_one_of_ae
    filter_upwards [(hν (extendedPermanentOrder p.1 p.2)).1.2] with v hv
    have hxp := hx (permanentOrderOfKeys p.1)
    have hZ : IsControl (d i) (alg1PredMass d (permanentOrderOfKeys p.1) i)
        (smoothedControl (d i) (alg1PredMass d (permanentOrderOfKeys p.1) i) η) :=
      (P_clm_4_1.{0} (d i) _ η ht ht1 hxp.1 hxp.2 hη).2.2.2.2.1
    exact posteriorOp_le_one ht ht1 hxp.1 hxp.2 hZ
      (fun u hu => ((hT.2.2 _ _ _ hqn).1 u hu).2.2) (meshPoints_Icc hv)
  nlinarith

end SB

/-! ## The price chord of a fixed-box law -/

namespace SB

/-- The real fixed box. -/
noncomputable abbrev fbx (box : ClmV3.FixedBox) : FixedBox := ClmV5.toFixedBox box

/-- The second branch of the price curve (16). -/
noncomputable def secR (box : ClmV3.FixedBox) (s : ℝ) : ℝ :=
  s + (box.alpha : ℝ) * (max (s - box.h) 0 - box.l * s) +
    (box.beta : ℝ) * (max (s - box.H_minus) 0 - box.m * s)

theorem priceCurve_eq (box : ClmV3.FixedBox) (s : ℝ) :
    (fbx box).priceCurve s = max ((49 / 100 : ℝ) * s) (secR box s) := by
  unfold FixedBox.priceCurve secR sec7Delta sec7DeltaQ
  simp [ClmV5.toFixedBox]

theorem boxPriceQ_cast (box : ClmV3.FixedBox) (q : ℚ) :
    ((boxPriceQ box q : ℚ) : ℝ) = (fbx box).priceCurve q := by
  rw [priceCurve_eq]
  unfold boxPriceQ secR
  push_cast
  rfl

theorem roundUp12Q_bounds (x : ℚ) : x ≤ roundUp12Q x ∧ roundUp12Q x < x + 1 / 1000000000000 := by
  unfold roundUp12Q PQ
  have h1 := Int.le_ceil (x * 1000000000000)
  have h2 := Int.ceil_lt_add_one (x * 1000000000000)
  constructor
  · rw [le_div_iff₀ (by norm_num)]; exact h1
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem roundUp12Q_zero : roundUp12Q 0 = 0 := by
  unfold roundUp12Q; simp

theorem gamma_gap : gammaChk - targetGamma = 1 / 100000 := by
  unfold gammaChk gammaChkQ targetGamma targetGammaQ; norm_num

theorem targetGamma_eq : targetGamma = 6 / 10 := by
  unfold targetGamma targetGammaQ; norm_num

theorem max_affine (c a b t lam : ℝ) (hab : a < b) (hlam : lam * (b - a) = t - a)
    (hta : a ≤ t) (htb : t ≤ b) (hc : c ≤ a ∨ b ≤ c) :
    max (t - c) 0 = max (a - c) 0 + lam * (max (b - c) 0 - max (a - c) 0) := by
  rcases hc with hc | hc
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    linear_combination (-1 : ℝ) * hlam
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

/-- On a law `[a, b]` with no kink inside, `B` is affine, `B ≤ b̃ = p(t)`, and the rounding
margin `0.4 (b̃ - B) ≤ (γ₀ - 0.6) b̃` holds. -/
theorem price_margin (box : ClmV3.FixedBox) (hv : box.Valid) (a b : ℚ) (hab : a < b)
    (hseg : BoxSegOK box (boxLawQ box a b))
    (hh : box.h ≤ a ∨ b ≤ box.h) (hH : box.H_minus ≤ a ∨ b ≤ box.H_minus)
    (t : ℝ) (hta : (a : ℝ) ≤ t) (htb : t ≤ b) (ht0 : 0 < t) :
    (fbx box).priceCurve t ≤ (boxLawQ box a b).price t ∧
      (1 - targetGamma) * ((boxLawQ box a b).price t - (fbx box).priceCurve t) ≤
        (gammaChk - targetGamma) * (boxLawQ box a b).price t := by
  obtain ⟨hvh, hvhH, hvHH, hvl, hvlU, hvU1, hvm, hvmV, hvV1, hva, hvb⟩ := hv
  obtain ⟨-, hkink, hlo, hhi⟩ := hseg
  simp only [boxLawQ] at hkink hlo hhi
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  have hba : (0 : ℝ) < (b : ℝ) - a := by linarith
  set lam : ℝ := (t - a) / ((b : ℝ) - a) with hlamdef
  have hlam : lam * ((b : ℝ) - a) = t - a := by rw [hlamdef]; field_simp
  have hl0 : 0 ≤ lam := div_nonneg (by linarith) hba.le
  have hl1 : lam ≤ 1 := by rw [hlamdef, div_le_one hba]; linarith
  -- affinity of the second branch
  have hhR : ((box.h : ℚ) : ℝ) ≤ a ∨ (b : ℝ) ≤ box.h := by
    rcases hh with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  have hHR : ((box.H_minus : ℚ) : ℝ) ≤ a ∨ (b : ℝ) ≤ box.H_minus := by
    rcases hH with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  have m1 := max_affine (box.h : ℝ) a b t lam habR hlam hta htb hhR
  have m2 := max_affine (box.H_minus : ℝ) a b t lam habR hlam hta htb hHR
  have hsec : secR box t = secR box a + lam * (secR box b - secR box a) := by
    unfold secR
    linear_combination
      (-(1 - (box.alpha : ℝ) * box.l - (box.beta : ℝ) * box.m)) * hlam +
        (box.alpha : ℝ) * m1 + (box.beta : ℝ) * m2
  have hdel : (49 / 100 : ℝ) * t = 49 / 100 * (a : ℝ) + lam * (49 / 100 * (b : ℝ) - 49 / 100 * a) := by
    linear_combination (-(49 / 100 : ℝ)) * hlam
  -- affinity of `B`
  have hB : ∀ s : ℝ, (fbx box).priceCurve s = max ((49 / 100 : ℝ) * s) (secR box s) :=
    priceCurve_eq box
  have hBaff : (fbx box).priceCurve t = (fbx box).priceCurve a +
      lam * ((fbx box).priceCurve b - (fbx box).priceCurve a) := by
    rw [hB, hB, hB]
    rcases hkink with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · have k1' : (49 / 100 : ℝ) * a ≤ secR box a := by
        have h := (Rat.cast_le (K := ℝ)).2 k1; unfold secR; push_cast at h; linarith
      have k2' : (49 / 100 : ℝ) * b ≤ secR box b := by
        have h := (Rat.cast_le (K := ℝ)).2 k2; unfold secR; push_cast at h; linarith
      have kt : (49 / 100 : ℝ) * t ≤ secR box t := by
        rw [hsec, hdel]; nlinarith
      rw [max_eq_right k1', max_eq_right k2', max_eq_right kt, hsec]
    · have k1' : secR box a ≤ (49 / 100 : ℝ) * a := by
        have h := (Rat.cast_le (K := ℝ)).2 k1; unfold secR; push_cast at h; linarith
      have k2' : secR box b ≤ (49 / 100 : ℝ) * b := by
        have h := (Rat.cast_le (K := ℝ)).2 k2; unfold secR; push_cast at h; linarith
      have kt : secR box t ≤ (49 / 100 : ℝ) * t := by
        rw [hsec, hdel]; nlinarith
      rw [max_eq_left k1', max_eq_left k2', max_eq_left kt, hdel]
  have hBt : (49 / 100 : ℝ) * t ≤ (fbx box).priceCurve t := by rw [hB]; exact le_max_left _ _
  -- the chord
  have hprice : (boxLawQ box a b).price t =
      ((roundUp12Q (boxPriceQ box a) : ℚ) : ℝ) +
        lam * (((roundUp12Q (boxPriceQ box b) : ℚ) : ℝ) - ((roundUp12Q (boxPriceQ box a) : ℚ) : ℝ)) := by
    unfold LawQ.price LawQ.interp; simp only [boxLawQ]; rw [hlamdef]
  obtain ⟨r0a, r0b⟩ := roundUp12Q_bounds (boxPriceQ box a)
  obtain ⟨r1a, r1b⟩ := roundUp12Q_bounds (boxPriceQ box b)
  have e0a : (fbx box).priceCurve a ≤ ((roundUp12Q (boxPriceQ box a) : ℚ) : ℝ) := by
    rw [← boxPriceQ_cast]; exact_mod_cast r0a
  have e0b : ((roundUp12Q (boxPriceQ box a) : ℚ) : ℝ) < (fbx box).priceCurve a + 1 / 1000000000000 := by
    rw [← boxPriceQ_cast]; have h := (Rat.cast_lt (K := ℝ)).2 r0b; push_cast at h; linarith
  have e1a : (fbx box).priceCurve b ≤ ((roundUp12Q (boxPriceQ box b) : ℚ) : ℝ) := by
    rw [← boxPriceQ_cast]; exact_mod_cast r1a
  have e1b : ((roundUp12Q (boxPriceQ box b) : ℚ) : ℝ) < (fbx box).priceCurve b + 1 / 1000000000000 := by
    rw [← boxPriceQ_cast]; have h := (Rat.cast_lt (K := ℝ)).2 r1b; push_cast at h; linarith
  rw [hprice, gamma_gap, targetGamma_eq]
  set p0 := ((roundUp12Q (boxPriceQ box a) : ℚ) : ℝ)
  set p1 := ((roundUp12Q (boxPriceQ box b) : ℚ) : ℝ)
  set Ba := (fbx box).priceCurve a
  set Bb := (fbx box).priceCurve b
  rw [hBaff] at hBt ⊢
  have hdiff : p0 + lam * (p1 - p0) - (Ba + lam * (Bb - Ba)) =
      (1 - lam) * (p0 - Ba) + lam * (p1 - Bb) := by ring
  have hd0 : 0 ≤ (1 - lam) * (p0 - Ba) + lam * (p1 - Bb) := by
    have := mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 e0a)
    have := mul_nonneg hl0 (sub_nonneg.2 e1a)
    linarith
  have hD : p0 + lam * (p1 - p0) - (Ba + lam * (Bb - Ba)) ≤ 1 / 1000000 * t := by
    rcases hlo with hlo | hlo
    · -- `a = 0`: `p0 = B(0) = 0`
      have haR : (a : ℝ) = 0 := by exact_mod_cast hlo
      have h0 : (0 : ℚ) ≤ box.h := hvh.le
      have h1 : (0 : ℚ) ≤ box.H_minus := hvh.le.trans hvhH
      have hq0 : boxPriceQ box 0 = 0 := by
        unfold boxPriceQ
        rw [max_eq_right (show (0 : ℚ) - box.h ≤ 0 by linarith),
          max_eq_right (show (0 : ℚ) - box.H_minus ≤ 0 by linarith)]
        simp
      have hB0 : Ba = 0 := by
        show (fbx box).priceCurve a = 0
        rw [← boxPriceQ_cast, hlo, hq0, Rat.cast_zero]
      have hp0 : p0 = 0 := by
        show ((roundUp12Q (boxPriceQ box a) : ℚ) : ℝ) = 0
        rw [hlo, hq0, roundUp12Q_zero, Rat.cast_zero]
      have hbR : (1 / 1000000 : ℝ) ≤ b := by
        have h := (Rat.cast_le (K := ℝ)).2 hhi; push_cast at h; exact h
      have hlt : lam * b = t := by rw [haR] at hlam; linarith
      have h6 := mul_le_mul_of_nonneg_left hbR hl0
      have h7 : lam * (p1 - Bb) ≤ lam * (1 / 1000000000000) :=
        mul_le_mul_of_nonneg_left (by linarith) hl0
      rw [hdiff, hp0, hB0]
      linarith
    · have haR : (1 / 1000000 : ℝ) ≤ a := by
        have h := (Rat.cast_le (K := ℝ)).2 hlo; push_cast at h; exact h
      have h7 := mul_le_mul_of_nonneg_left (show p0 - Ba ≤ 1 / 1000000000000 by linarith)
        (sub_nonneg.2 hl1)
      have h8 := mul_le_mul_of_nonneg_left (show p1 - Bb ≤ 1 / 1000000000000 by linarith) hl0
      rw [hdiff]
      linarith
  refine ⟨by linarith, ?_⟩
  linarith

end SB

/-! ## The cuts of a fixed box -/

namespace SB

theorem boxTop_pos (box : ClmV3.FixedBox) (hv : box.Valid) : 0 < boxTop box := by
  obtain ⟨hvh, hvhH, hvHH, hvl, hvlU, hvU1, hvm, hvmV, hvV1, hva, hvb⟩ := hv
  unfold boxTop
  refine lt_min (by norm_num) (lt_min (by linarith) (by linarith))

theorem boxTop_le (box : ClmV3.FixedBox) : boxTop box ≤ 66 / 100 := min_le_left _ _

theorem boxCuts_pairwise (box : ClmV3.FixedBox) : (boxCuts box).Pairwise (· < ·) := by
  unfold boxCuts
  simp only
  set l := (0 :: boxTop box :: _ : List ℚ)
  have h1 : (l.mergeSort (fun x y => decide (x ≤ y))).Pairwise (· ≤ ·) := by
    have := List.pairwise_mergeSort (le := fun x y : ℚ => decide (x ≤ y))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact le_trans hab hbc)
      (fun a b => by simpa using le_total a b) l
    exact this.imp (fun h => by simpa using h)
  have h2 := h1.sublist (List.dedup_sublist _)
  have h3 := List.nodup_dedup (l.mergeSort (fun x y => decide (x ≤ y)))
  exact (h2.and h3).imp (fun h => lt_of_le_of_ne h.1 h.2)

theorem mem_boxCuts (box : ClmV3.FixedBox) (x : ℚ) :
    x ∈ boxCuts box ↔ x = 0 ∨ x = boxTop box ∨
      (x ∈ ([box.h, box.H, box.H_minus, 2 / 100, 5 / 100, 8 / 100] ++
        ((List.range (Nat.ceil (1 / box.h) + 1)).filter
          (fun j => 1 ≤ j ∧ (j : ℚ) * box.h < 1)).flatMap fun j =>
            [1 - j * box.h - box.U, 1 - j * box.H - box.V,
              (j + 1) * box.h + box.U - j * box.H - box.V]) ∧ 0 < x ∧ x < boxTop box) := by
  unfold boxCuts
  simp only
  rw [List.mem_dedup, List.mem_mergeSort]
  simp [List.mem_filter]

theorem boxCuts_bounds (box : ClmV3.FixedBox) (hv : box.Valid) (x : ℚ) (hx : x ∈ boxCuts box) :
    0 ≤ x ∧ x ≤ boxTop box := by
  have ht := boxTop_pos box hv
  rcases (mem_boxCuts box x).1 hx with rfl | rfl | ⟨-, h1, h2⟩
  · exact ⟨le_rfl, ht.le⟩
  · exact ⟨ht.le, le_rfl⟩
  · exact ⟨h1.le, h2.le⟩

end SB

namespace SB

/-- Every cut point of Claim A.1.1 strictly inside `(0, top)` is an element of `boxCuts`. -/
theorem cut_mem (box : ClmV3.FixedBox) (hv : box.Valid) (x : ℝ) (hx0 : 0 < x)
    (hxtop : x < (boxTop box : ℝ))
    (hform : x = (box.h : ℝ) ∨ x = (box.H_minus : ℝ) ∨ x = (box.H : ℝ) ∨
      x = 2 / 100 ∨ x = 5 / 100 ∨ x = 8 / 100 ∨
      ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) * (box.h : ℝ) < 1 ∧
        (x = 1 - (k : ℝ) * (box.h : ℝ) - (box.U : ℝ) ∨
         x = 1 - (k : ℝ) * (box.H : ℝ) - (box.V : ℝ) ∨
         x = ((k : ℝ) + 1) * (box.h : ℝ) + (box.U : ℝ) - (k : ℝ) * (box.H : ℝ) - (box.V : ℝ))) :
    ∃ c ∈ boxCuts box, (c : ℝ) = x := by
  have hvh : 0 < box.h := hv.1
  suffices H : ∃ c : ℚ, (c : ℝ) = x ∧ c ∈ ([box.h, box.H, box.H_minus, 2 / 100, 5 / 100, 8 / 100] ++
        ((List.range (Nat.ceil (1 / box.h) + 1)).filter
          (fun j => 1 ≤ j ∧ (j : ℚ) * box.h < 1)).flatMap fun j =>
            [1 - j * box.h - box.U, 1 - j * box.H - box.V,
              (j + 1) * box.h + box.U - j * box.H - box.V]) by
    obtain ⟨c, hc, hmem⟩ := H
    refine ⟨c, (mem_boxCuts box c).2 (Or.inr (Or.inr ⟨hmem, ?_, ?_⟩)), hc⟩
    · have : (0 : ℝ) < c := hc ▸ hx0
      exact_mod_cast this
    · have : (c : ℝ) < boxTop box := hc ▸ hxtop
      exact_mod_cast this
  rcases hform with h | h | h | h | h | h | ⟨k, hk1, hkh, hk⟩
  · exact ⟨box.h, h.symm, by simp⟩
  · exact ⟨box.H_minus, h.symm, by simp⟩
  · exact ⟨box.H, h.symm, by simp⟩
  · exact ⟨2 / 100, by rw [h]; norm_num, by simp⟩
  · exact ⟨5 / 100, by rw [h]; norm_num, by simp⟩
  · exact ⟨8 / 100, by rw [h]; norm_num, by simp⟩
  · have hkhQ : (k : ℚ) * box.h < 1 := by exact_mod_cast hkh
    have hkr : (k : ℚ) ∈ (List.filter (fun j : ℚ => decide (1 ≤ j ∧ j * box.h < 1)) do
          let a ← List.range (Nat.ceil (1 / box.h) + 1)
          pure (a : ℚ)) := by
      have h1 : (k : ℚ) < 1 / box.h := by rw [lt_div_iff₀ hvh]; exact hkhQ
      have h2 := Nat.le_ceil (1 / box.h)
      have : (k : ℚ) < (Nat.ceil (1 / box.h) : ℚ) + 1 := by linarith
      have hk' : k < Nat.ceil (1 / box.h) + 1 := by exact_mod_cast this
      have hk1' : (1 : ℚ) ≤ k := by exact_mod_cast hk1
      simp only [List.mem_filter, decide_eq_true_eq]
      refine ⟨?_, hk1', hkhQ⟩
      simp only [List.bind_eq_flatMap, List.pure_def, List.mem_flatMap, List.mem_singleton, List.mem_range]
      exact ⟨k, hk', rfl⟩
    rcases hk with h | h | h
    · refine ⟨1 - k * box.h - box.U, by rw [h]; push_cast; ring, ?_⟩
      rw [List.mem_append]; right; rw [List.mem_flatMap]; exact ⟨k, hkr, by simp⟩
    · refine ⟨1 - k * box.H - box.V, by rw [h]; push_cast; ring, ?_⟩
      rw [List.mem_append]; right; rw [List.mem_flatMap]; exact ⟨k, hkr, by simp⟩
    · refine ⟨(k + 1) * box.h + box.U - k * box.H - box.V, by rw [h]; push_cast; ring, ?_⟩
      rw [List.mem_append]; right; rw [List.mem_flatMap]; exact ⟨k, hkr, by simp⟩

/-- `D_k(t)` of the real fixed box. -/
noncomputable def Dk (box : ClmV3.FixedBox) (k : ℕ) (s : ℝ) : ℝ := (fbx box).worstRivalPrefix s k

/-- The increment `r_k(t) = D_k(t) - D_{k-1}(t)`. -/
noncomputable def rk (box : ClmV3.FixedBox) (k : ℕ) (s : ℝ) : ℝ := Dk box k s - Dk box (k - 1) s

/-- The band condition of Claim A.1.1. -/
def Band (a b : ℝ) : Prop :=
  b ≤ 2 / 100 ∨ (2 / 100 ≤ a ∧ b ≤ 5 / 100) ∨ (5 / 100 ≤ a ∧ b ≤ 8 / 100) ∨ 8 / 100 ≤ a

/-- Claim A.1.1 on a pair of consecutive cuts. -/
theorem consecutive_structure (box : ClmV3.FixedBox) (hv : box.Valid) (a b : ℚ)
    (hcons : (a, b) ∈ (boxCuts box).zip (boxCuts box).tail) (hab : a < b) :
    Band a b ∧ ∀ k : ℕ, 1 ≤ k →
      (∃ c : ℝ, ∀ s ∈ Set.Icc (a : ℝ) b, rk box k s = c) ∨
      (∃ c : ℝ, ∀ s ∈ Set.Icc (a : ℝ) b, rk box k s = c - s) := by
  obtain ⟨hvh, hvhH, hvHH, hvl, hvlU, hvU1, hvm, hvmV, hvV1, hva, hvb⟩ := hv
  have hv' : box.Valid := ⟨hvh, hvhH, hvHH, hvl, hvlU, hvU1, hvm, hvmV, hvV1, hva, hvb⟩
  have hA := UL.Proof_clm_a1_fixed_cuts_Race2.main (box.h : ℝ) (box.H_minus : ℝ) (box.H : ℝ)
    (box.l : ℝ) (box.m : ℝ) (box.U : ℝ) (box.V : ℝ) (box.alpha : ℝ) (box.beta : ℝ)
    (by exact_mod_cast hvh.le) (by exact_mod_cast hvhH) (by exact_mod_cast hvHH)
    (by exact_mod_cast hvl) (by exact_mod_cast hvm) (by exact_mod_cast (hvl.trans hvlU))
    (by exact_mod_cast (hvm.trans hvmV)) (by exact_mod_cast hva) (by exact_mod_cast hvb)
  obtain ⟨-, -, hA3⟩ := hA
  have ha0 : 0 ≤ a := (boxCuts_bounds box hv' a (SB.zip_mem_fst hcons)).1
  have hbtop : b ≤ boxTop box := (boxCuts_bounds box hv' b (SB.zip_mem_snd hcons)).2
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  have hbM : (b : ℝ) ≤ 66 / 100 := by
    have h := (Rat.cast_le (K := ℝ)).2 (hbtop.trans (boxTop_le box))
    push_cast at h; exact h
  have hdisj := hA3 a b (by exact_mod_cast ha0) habR hbM (by
    rw [Set.disjoint_left]
    intro x hx hxc
    obtain ⟨⟨hx0, -⟩, hform⟩ := hxc
    have hxtop : x < (boxTop box : ℝ) := by
      have : (b : ℝ) ≤ boxTop box := by exact_mod_cast hbtop
      linarith [hx.2]
    obtain ⟨c, hc, hcx⟩ := cut_mem box hv' x hx0 hxtop hform
    rcases SB.zip_between _ (boxCuts_pairwise box) _ hcons c hc with h | h
    · have : (c : ℝ) ≤ a := by exact_mod_cast h
      linarith [hx.1]
    · have : (b : ℝ) ≤ c := by exact_mod_cast h
      linarith [hx.2])
  obtain ⟨hband, -, -, -, ⟨k₁, -, ⟨c₀, hc₀⟩, -, hconst⟩⟩ := hdisj
  refine ⟨hband, fun k hk => ?_⟩
  by_cases hkk : k = k₁
  · subst hkk; right; exact ⟨c₀, hc₀⟩
  · left; exact hconst k hk hkk

end SB

/-! ## The rival widths of a fixed-box law -/

namespace SB

theorem interp_affine (L : LawQ) (hlh : (L.lo : ℝ) < L.hi) (w : ℚ × ℚ) (F : ℝ → ℝ) (a b : ℝ)
    (hF : ∀ x, F x = a + b * x) (h1 : (w.1 : ℝ) = F L.lo) (h2 : (w.2 : ℝ) = F L.hi) (t : ℝ) :
    L.interp w t = F t := by
  have hne : (L.hi : ℝ) - L.lo ≠ 0 := sub_ne_zero.2 (ne_of_gt hlh)
  unfold LawQ.interp
  rw [h1, h2, hF, hF, hF]
  field_simp
  ring

theorem interp_sum (L : LawQ) (l : List (ℚ × ℚ)) (t : ℝ) :
    L.interp ((l.map Prod.fst).sum, (l.map Prod.snd).sum) t = (l.map (fun w => L.interp w t)).sum := by
  induction l with
  | nil => unfold LawQ.interp; simp
  | cons w l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    unfold LawQ.interp; push_cast; ring

theorem interp_one_sub (L : LawQ) (hlh : (L.lo : ℝ) < L.hi) (t : ℝ) :
    L.interp (1 - L.lo, 1 - L.hi) t = 1 - t := by
  have hne : (L.hi : ℝ) - L.lo ≠ 0 := sub_ne_zero.2 (ne_of_gt hlh)
  unfold LawQ.interp
  push_cast
  field_simp
  ring

theorem interp_zero (L : LawQ) (t : ℝ) : L.interp (0, 0) t = 0 := by
  unfold LawQ.interp; simp

theorem interp_lo (L : LawQ) (w : ℚ × ℚ) : L.interp w L.lo = w.1 := by
  unfold LawQ.interp; simp

theorem interp_hi (L : LawQ) (hlh : (L.lo : ℝ) < L.hi) (w : ℚ × ℚ) : L.interp w L.hi = w.2 := by
  have hne : (L.hi : ℝ) - L.lo ≠ 0 := sub_ne_zero.2 (ne_of_gt hlh)
  unfold LawQ.interp; rw [div_self hne]; ring

theorem interp_pos_interior (L : LawQ) (w : ℚ × ℚ) (t : ℝ) (h0 : (L.lo : ℝ) < t)
    (h1 : t < L.hi) (hw1 : 0 ≤ w.1) (hw2 : 0 ≤ w.2) (hw : ¬ (w.1 = 0 ∧ w.2 = 0)) :
    0 < L.interp w t := by
  unfold LawQ.interp
  have hd : 0 < (L.hi : ℝ) - L.lo := by linarith
  set lam : ℝ := (t - L.lo) / ((L.hi : ℝ) - L.lo)
  have hl0 : 0 < lam := div_pos (by linarith) hd
  have hl1 : lam < 1 := by rw [div_lt_one hd]; linarith
  have a1 : (0 : ℝ) ≤ w.1 := by exact_mod_cast hw1
  have a2 : (0 : ℝ) ≤ w.2 := by exact_mod_cast hw2
  rcases hw1.lt_or_eq with h | h
  · have : (0 : ℝ) < w.1 := by exact_mod_cast h
    nlinarith
  · have h2 : w.2 ≠ 0 := fun h' => hw ⟨h.symm, h'⟩
    have : (0 : ℝ) < w.2 := by exact_mod_cast (lt_of_le_of_ne hw2 (Ne.symm h2))
    nlinarith

/-- The increment pair of `checkBox` for index `k + 1`. -/
def incPair (box : ClmV3.FixedBox) (a b : ℚ) (k : ℕ) : ℚ × ℚ :=
  (boxPartial box a (k + 1) - boxPartial box a k, boxPartial box b (k + 1) - boxPartial box b k)

def incs (box : ClmV3.FixedBox) (a b : ℚ) : List (ℚ × ℚ) := (List.range 370).map (incPair box a b)

def keep (w : ℚ × ℚ) : Bool := decide (w.1 ≠ w.2) || decide (w.1 = w.2 ∧ w.1 ≠ 0)

theorem keep_iff (w : ℚ × ℚ) : keep w = true ↔ ¬ (w.1 = 0 ∧ w.2 = 0) := by
  unfold keep
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨h1, h2⟩) ⟨e1, e2⟩
    · exact h (e1.trans e2.symm)
    · exact h2 e1
  · intro h
    by_cases e : w.1 = w.2
    · right; exact ⟨e, fun e1 => h ⟨e1, e ▸ e1⟩⟩
    · left; exact e

theorem boxWidths_eq (box : ClmV3.FixedBox) (a b : ℚ) :
    boxWidths box a b = (incs box a b).filter (fun w => decide (w.1 ≠ w.2)) ++
      (incs box a b).filter (fun w => decide (w.1 = w.2 ∧ w.1 ≠ 0)) := rfl

theorem boxWidths_perm (box : ClmV3.FixedBox) (a b : ℚ) :
    (boxWidths box a b).Perm ((incs box a b).filter keep) := by
  rw [boxWidths_eq]
  exact filter_append_perm _ _ _ (fun w ⟨h1, h2⟩ => by
    simp only [decide_eq_true_eq] at h1 h2; exact h1 h2.1)

theorem mem_boxWidths (box : ClmV3.FixedBox) (a b : ℚ) (w : ℚ × ℚ)
    (hw : w ∈ boxWidths box a b) :
    (∃ k, w = incPair box a b k) ∧ ¬ (w.1 = 0 ∧ w.2 = 0) := by
  have := (boxWidths_perm box a b).subset hw
  rw [List.mem_filter, keep_iff] at this
  obtain ⟨hm, hk⟩ := this
  unfold incs at hm
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hm
  exact ⟨⟨k, rfl⟩, hk⟩

theorem mem_boxWidths_of_keep (box : ClmV3.FixedBox) (a b : ℚ) (w : ℚ × ℚ)
    (hw : w ∈ incs box a b) (hk : keep w = true) : w ∈ boxWidths box a b :=
  (boxWidths_perm box a b).symm.subset (List.mem_filter.2 ⟨hw, hk⟩)

theorem boxPartial_cast (box : ClmV3.FixedBox) (q : ℚ) (k : ℕ) :
    ((boxPartial box q k : ℚ) : ℝ) = Dk box k q := by
  unfold boxPartial Dk FixedBox.worstRivalPrefix
  split_ifs
  · simp
  · push_cast; rfl

theorem incPair_cast (box : ClmV3.FixedBox) (a b : ℚ) (k : ℕ) :
    (((incPair box a b k).1 : ℚ) : ℝ) = rk box (k + 1) a ∧
      (((incPair box a b k).2 : ℚ) : ℝ) = rk box (k + 1) b := by
  unfold incPair rk
  simp only [Nat.add_sub_cancel]
  push_cast
  rw [boxPartial_cast, boxPartial_cast, boxPartial_cast, boxPartial_cast]
  exact ⟨rfl, rfl⟩

/-- Between consecutive cuts the law interpolates each increment exactly. -/
theorem interp_incPair (box : ClmV3.FixedBox) (hv : box.Valid) (a b : ℚ)
    (hcons : (a, b) ∈ (boxCuts box).zip (boxCuts box).tail) (hab : a < b) (k : ℕ)
    (t : ℝ) (hta : (a : ℝ) ≤ t) (htb : t ≤ b) :
    (boxLawQ box a b).interp (incPair box a b k) t = rk box (k + 1) t := by
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  obtain ⟨h1, h2⟩ := incPair_cast box a b k
  rcases (consecutive_structure box hv a b hcons hab).2 (k + 1) (Nat.le_add_left _ _) with
    ⟨c, hc⟩ | ⟨c, hc⟩
  · rw [hc t ⟨hta, htb⟩]
    exact interp_affine (boxLawQ box a b) habR _ (fun _ => c) c 0 (fun x => by ring)
      (by rw [h1]; exact hc a ⟨le_rfl, habR.le⟩) (by rw [h2]; exact hc b ⟨habR.le, le_rfl⟩) t
  · rw [hc t ⟨hta, htb⟩]
    exact interp_affine (boxLawQ box a b) habR _ (fun x => c - x) c (-1) (fun x => by ring)
      (by rw [h1]; exact hc a ⟨le_rfl, habR.le⟩) (by rw [h2]; exact hc b ⟨habR.le, le_rfl⟩) t

/-- Positivity at the left endpoint: a varying increment decreases, a constant one is nonzero. -/
theorem widths_pos_lo (box : ClmV3.FixedBox) (hv : box.Valid) (a b : ℚ)
    (hcons : (a, b) ∈ (boxCuts box).zip (boxCuts box).tail) (hab : a < b)
    (hWF : (boxLawQ box a b).WellFormed) :
    ∀ w ∈ (boxLawQ box a b).widths, 0 < w.1 := by
  intro w hw
  have hnn := hWF.2.2.2.1 w hw
  obtain ⟨⟨k, rfl⟩, hk⟩ := mem_boxWidths box a b _ hw
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  obtain ⟨h1, h2⟩ := incPair_cast box a b k
  rcases (consecutive_structure box hv a b hcons hab).2 (k + 1) (Nat.le_add_left _ _) with
    ⟨c, hc⟩ | ⟨c, hc⟩
  · have e : (incPair box a b k).1 = (incPair box a b k).2 := by
      have : (((incPair box a b k).1 : ℚ) : ℝ) = (((incPair box a b k).2 : ℚ) : ℝ) := by
        rw [h1, h2, hc a ⟨le_rfl, habR.le⟩, hc b ⟨habR.le, le_rfl⟩]
      exact_mod_cast this
    rcases hnn.1.lt_or_eq with h | h
    · exact h
    · exact absurd ⟨h.symm, e ▸ h.symm⟩ hk
  · have : (((incPair box a b k).2 : ℚ) : ℝ) < (((incPair box a b k).1 : ℚ) : ℝ) := by
      rw [h1, h2, hc a ⟨le_rfl, habR.le⟩, hc b ⟨habR.le, le_rfl⟩]; linarith
    have : (incPair box a b k).2 < (incPair box a b k).1 := by exact_mod_cast this
    exact lt_of_le_of_lt hnn.2 this

end SB

/-! ## The positive part of the worst-case rival list -/

namespace SB

theorem Dk_zero (box : ClmV3.FixedBox) (s : ℝ) : Dk box 0 s = 0 := by
  unfold Dk FixedBox.worstRivalPrefix; simp

theorem Dk_succ_eq (box : ClmV3.FixedBox) (k : ℕ) (s : ℝ) :
    Dk box (k + 1) s = min (1 - s) (min (((k + 1 : ℕ) : ℝ) * box.h + box.U - max (s - box.h) 0)
      (((k + 1 : ℕ) : ℝ) * box.H + box.V - max (s - box.H) 0)) := by
  unfold Dk FixedBox.worstRivalPrefix; simp [ClmV5.toFixedBox]

theorem Dk_mono (box : ClmV3.FixedBox) (hv : box.Valid) (k : ℕ) (s : ℝ) :
    Dk box (k + 1) s ≤ Dk box (k + 2) s := by
  have hh : (0 : ℝ) ≤ box.h := by exact_mod_cast hv.1.le
  have hH : (0 : ℝ) ≤ box.H := by exact_mod_cast (hv.1.le.trans (hv.2.1.trans hv.2.2.1))
  rw [Dk_succ_eq, show k + 2 = (k + 1) + 1 from rfl, Dk_succ_eq]
  push_cast
  refine min_le_min le_rfl (min_le_min ?_ ?_) <;> nlinarith

theorem Dk_le (box : ClmV3.FixedBox) (k : ℕ) (s : ℝ) : Dk box (k + 1) s ≤ 1 - s := by
  rw [Dk_succ_eq]; exact min_le_left _ _

theorem Dk_large (box : ClmV3.FixedBox) (hv : box.Valid) (k : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hk : (fbx box).worstRivalLength ≤ k) : Dk box k s = 1 - s := by
  obtain ⟨hvh, hvhH, hvHH, hvl, hvlU, hvU1, hvm, hvmV, hvV1, hva, hvb⟩ := hv
  have hhR : (0 : ℝ) < box.h := by exact_mod_cast hvh
  have hHR : (box.h : ℝ) ≤ box.H := by exact_mod_cast hvhH.trans hvHH
  have hUR : (0 : ℝ) ≤ box.U := by exact_mod_cast hvl.trans hvlU
  have hVR : (0 : ℝ) ≤ box.V := by exact_mod_cast hvm.trans hvmV
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hkc : Nat.ceil ((1 - min 0 (min (box.U : ℝ) box.V)) / box.h) ≤ k :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  rw [show min (0 : ℝ) (min (box.U : ℝ) box.V) = 0 from min_eq_left (le_min hUR hVR), sub_zero]
    at hkc
  have hkh : 1 ≤ (k : ℝ) * box.h := by
    have := (Nat.ceil_le.1 hkc)
    rw [div_le_iff₀ hhR] at this; linarith
  have hkH : 1 ≤ (k : ℝ) * box.H := by
    have : (k : ℝ) * box.h ≤ k * box.H := mul_le_mul_of_nonneg_left hHR (Nat.cast_nonneg _)
    linarith
  unfold Dk FixedBox.worstRivalPrefix
  rw [if_neg (by omega)]
  apply min_eq_left
  simp only [ClmV5.toFixedBox]
  have e1 : max (s - box.h) 0 ≤ s := max_le (by linarith) hs
  have e2 : max (s - box.H) 0 ≤ s := max_le (by linarith) hs
  exact le_min (by linarith) (by linarith)

theorem sum_rk (box : ClmV3.FixedBox) (n : ℕ) (s : ℝ) :
    ((List.range n).map (fun k => rk box (k + 1) s)).sum = Dk box n s := by
  rw [list_sum_range]
  have := Finset.sum_range_sub (fun k => Dk box k s) n
  simp only [rk, Nat.add_sub_cancel]
  rw [this, Dk_zero, sub_zero]

theorem worstRivalEntry_eq (box : ClmV3.FixedBox) (k : ℕ) (s : ℝ) :
    (fbx box).worstRivalEntry s (k + 1) = rk box (k + 1) s := by
  unfold FixedBox.worstRivalEntry rk Dk
  simp

theorem not_keep {w : ℚ × ℚ} (hk : keep w = false) : w.1 = 0 ∧ w.2 = 0 := by
  by_contra h
  have := (keep_iff w).2 h
  rw [hk] at this
  exact absurd this (by simp)

/-- On a law between consecutive cuts, with all listed widths positive at `t`, the law's list
at `t` is a permutation of the positive part of the worst-case rival list. -/
theorem listAt_perm (box : ClmV3.FixedBox) (hv : box.Valid) (a b : ℚ)
    (hcons : (a, b) ∈ (boxCuts box).zip (boxCuts box).tail)
    (hWF : (boxLawQ box a b).WellFormed) (t : ℝ) (hta : (a : ℝ) ≤ t) (htb : t ≤ b)
    (ht0 : 0 < t)
    (hpos : ∀ w ∈ (boxLawQ box a b).widths, 0 < (boxLawQ box a b).interp w t) :
    ((boxLawQ box a b).listAt t).Perm
      ((fbx box).worstRivalList t |>.filter (fun x => decide (0 < x))) := by
  set L := boxLawQ box a b with hL
  have hab : a < b := hWF.2.1
  have habR : (L.lo : ℝ) < L.hi := by show (a : ℝ) < b; exact_mod_cast hab
  set F : ℚ × ℚ → ℝ := fun w => L.interp w t with hF
  -- interpolation of the increments
  have hinc : (incs box a b).map F = (List.range 370).map (fun k => rk box (k + 1) t) := by
    unfold incs; rw [List.map_map]
    exact List.map_congr_left (fun k _ => interp_incPair box hv a b hcons hab k t hta htb)
  -- the sum of all 370 increments is `1 - t`
  have hsumfst : ((incs box a b).map Prod.fst).sum = 1 - a := by
    have h1 := hWF.2.2.2.2.1
    change ((boxWidths box a b).map Prod.fst).sum = 1 - a at h1
    rw [← h1, ((boxWidths_perm box a b).map Prod.fst).sum_eq]
    exact (sum_filter_of_zero _ _ _ (fun w _ hk => (not_keep hk).1)).symm
  have hsumsnd : ((incs box a b).map Prod.snd).sum = 1 - b := by
    have h1 := hWF.2.2.2.2.2.1
    change ((boxWidths box a b).map Prod.snd).sum = 1 - b at h1
    rw [← h1, ((boxWidths_perm box a b).map Prod.snd).sum_eq]
    exact (sum_filter_of_zero _ _ _ (fun w _ hk => (not_keep hk).2)).symm
  have hD370 : Dk box 370 t = 1 - t := by
    rw [← sum_rk, ← hinc]
    have := interp_sum L (incs box a b) t
    rw [hsumfst, hsumsnd] at this
    rw [← this]
    exact interp_one_sub L habR t
  -- increments beyond `370` and beyond the list length vanish
  have hbig : ∀ k, 370 ≤ k → Dk box k t = 1 - t := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hD370
    | succ k hk ih =>
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have h1 := Dk_mono box hv k' t
      have h2 := Dk_le box (k' + 1) t
      linarith
  set K := (fbx box).worstRivalLength
  have hvanish : ∀ k, min K 370 ≤ k → rk box (k + 1) t = 0 := by
    intro k hk
    unfold rk; simp only [Nat.add_sub_cancel]
    rcases le_total K 370 with h | h
    · rw [min_eq_left h] at hk
      rw [Dk_large box hv _ t ht0.le (by omega), Dk_large box hv _ t ht0.le hk]; ring
    · rw [min_eq_right h] at hk
      rw [hbig _ (by omega), hbig _ hk]; ring
  -- the filtered lists
  have hrpos : ((fbx box).worstRivalList t).filter (fun x => decide (0 < x)) =
      ((List.range 370).map (fun k => rk box (k + 1) t)).filter (fun x => decide (0 < x)) := by
    unfold FixedBox.worstRivalList
    have : (List.range K).map (fun idx => (fbx box).worstRivalEntry t (idx + 1)) =
        (List.range K).map (fun k => rk box (k + 1) t) :=
      List.map_congr_left (fun k _ => worstRivalEntry_eq box k t)
    rw [this, filter_pos_range (min_le_left _ _) hvanish,
      filter_pos_range (min_le_right _ _) hvanish]
  have hkeep : ∀ w ∈ incs box a b, keep w = decide (0 < F w) := by
    intro w hw
    by_cases hk : keep w = true
    · rw [hk]; symm
      exact decide_eq_true (hpos w (mem_boxWidths_of_keep box a b w hw hk))
    · have hk' : keep w = false := by simpa using hk
      rw [hk']; symm
      apply decide_eq_false
      have : w.1 = 0 ∧ w.2 = 0 := by
        by_contra h; exact hk ((keep_iff w).2 h)
      have hw : w = (0, 0) := Prod.ext this.1 this.2
      simp only [hF]; rw [hw, interp_zero]; exact lt_irrefl 0
  rw [hrpos, ← hinc, List.filter_map]
  have : (incs box a b).filter (fun w => decide (0 < F w)) = (incs box a b).filter keep :=
    (List.filter_congr (fun w hw => (hkeep w hw).symm))
  rw [Function.comp_def, this]
  exact (boxWidths_perm box a b).map F

end SB

/-! ## One law -/

namespace SB

theorem etaOfHi_cast' (q : ℚ) : ((etaOfHi q : ℚ) : ℝ) = sec7Eta (q : ℝ) := by
  unfold etaOfHi sec7Eta sec7BandOf
  simp only [sec7Table]
  have c1 : ((q : ℝ) ≤ ((2 / 100 : ℚ) : ℝ)) ↔ q ≤ 2 / 100 := Rat.cast_le
  have c2 : ((q : ℝ) ≤ ((5 / 100 : ℚ) : ℝ)) ↔ q ≤ 5 / 100 := Rat.cast_le
  have c3 : ((q : ℝ) ≤ ((8 / 100 : ℚ) : ℝ)) ↔ q ≤ 8 / 100 := Rat.cast_le
  by_cases h1 : q ≤ 2 / 100
  · rw [if_pos h1, if_pos (c1.2 h1)]; norm_num
  · rw [if_neg h1, if_neg (mt c1.1 h1)]
    by_cases h2 : q ≤ 5 / 100
    · rw [if_pos h2, if_pos (c2.2 h2)]; norm_num
    · rw [if_neg h2, if_neg (mt c2.1 h2)]
      by_cases h3 : q ≤ 8 / 100
      · rw [if_pos h3, if_pos (c3.2 h3)]; norm_num
      · rw [if_neg h3, if_neg (mt c3.1 h3)]
        split_ifs <;> norm_num

theorem sec7Eta_eq (s : ℝ) : sec7Eta s =
    if s ≤ 2 / 100 then 3 / 5 else if s ≤ 5 / 100 then 9 / 20 else if s ≤ 8 / 100 then 3 / 10
    else 0 := by
  unfold sec7Eta sec7BandOf
  simp only [sec7Table]
  push_cast
  split_ifs <;> norm_num

theorem eta_band (a b t : ℝ) (hband : Band a b) (hat : a ≤ t) (htb : t ≤ b)
    (hstrict : a < t ∨ (a ≠ 2 / 100 ∧ a ≠ 5 / 100 ∧ a ≠ 8 / 100)) :
    sec7Eta t = sec7Eta b := by
  rw [sec7Eta_eq, sec7Eta_eq]
  rcases hband with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · rw [if_pos (by linarith), if_pos h]
  · have ht : 2 / 100 < t := by
      rcases hstrict with hs | ⟨hs, -, -⟩
      · linarith
      · exact lt_of_lt_of_le (lt_of_le_of_ne h1 (Ne.symm hs)) hat
    rw [if_neg (by linarith), if_pos (by linarith), if_neg (by linarith), if_pos h2]
  · have ht : 5 / 100 < t := by
      rcases hstrict with hs | ⟨-, hs, -⟩
      · linarith
      · exact lt_of_lt_of_le (lt_of_le_of_ne h1 (Ne.symm hs)) hat
    rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith), if_neg (by linarith),
      if_neg (by linarith), if_pos h2]
  · have ht : 8 / 100 < t := by
      rcases hstrict with hs | ⟨-, -, hs⟩
      · linarith
      · exact lt_of_lt_of_le (lt_of_le_of_ne h (Ne.symm hs)) hat
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
      if_neg (by linarith), if_neg (by linarith)]

/-- The positive part of the worst-case rival list, as in `fixedBoxPasses`. -/
noncomputable def rPosOf (box : ClmV3.FixedBox) (t : ℝ) : List ℝ :=
  open Classical in ((fbx box).worstRivalList t).filter (fun x => decide (0 < x))

theorem lawProfile_eq (L : LawQ) (r : List ℝ) (t : ℝ) (hperm : (L.listAt t).Perm r) (m : ℕ)
    (hm : r.length ≤ m) :
    ∃ ι : Fin L.n → Fin m, Function.Injective ι ∧ lawProfile L m ι t = rivalProfile t r m := by
  obtain ⟨f, hf, hfe⟩ := perm_index hperm
  have hlen : L.n = (L.listAt t).length := by simp [LawQ.listAt, LawQ.n]
  let c : Fin L.n → Fin (L.listAt t).length := Fin.cast hlen
  let ι : Fin L.n → Fin m := fun j => Fin.castLE hm (f (c j))
  have hinj : Function.Injective ι := by
    intro i j hij
    have h1 := Fin.castLE_injective hm hij
    exact Fin.cast_injective hlen (hf h1)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp [hperm.length_eq]⟩
  refine ⟨ι, hinj, ?_⟩
  funext v
  cases v with
  | none => rfl
  | some v =>
    simp only [lawProfile, rivalProfile]
    by_cases hv : ∃ j, ι j = v
    · obtain ⟨j0, rfl⟩ := hv
      rw [Finset.sum_eq_single j0 (fun j _ hj => if_neg (fun h => hj (hinj h)))
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      have hlt : (f (c j0)).1 < r.length := (f (c j0)).2
      simp only [ι, Fin.val_castLE]
      rw [List.getD_eq_getElem _ _ hlt]
      have := hfe (c j0)
      simp only [List.get_eq_getElem] at this
      rw [this]
      simp [LawQ.widthAt, LawQ.listAt, c]
    · push_neg at hv
      rw [Finset.sum_eq_zero (fun j _ => if_neg (hv j))]
      by_cases hvl : v.1 < r.length
      · exfalso
        obtain ⟨j, hj⟩ := hbij.2 ⟨v.1, hvl⟩
        apply hv (Fin.cast hlen.symm j)
        apply Fin.ext
        simp only [ι, c, Fin.val_castLE, Fin.cast_cast, Fin.cast_eq_self]
        rw [hj]
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hvl)]

theorem listAt_sum (L : LawQ) (hWF : L.WellFormed) (t : ℝ) : (L.listAt t).sum = 1 - t := by
  have hlh : (L.lo : ℝ) < L.hi := by exact_mod_cast hWF.2.1
  unfold LawQ.listAt
  rw [← interp_sum, hWF.2.2.2.2.1, hWF.2.2.2.2.2.1]
  exact interp_one_sub L hlh t

theorem predMass_bounds {m : ℕ} (r : List ℝ) (hr : ∀ x ∈ r, 0 < x) (hrm : r.length ≤ m)
    (t : ℝ) (ht : 0 < t) (hsum : r.sum = 1 - t) (π : PermanentOrder (Option (Fin m))) :
    0 ≤ alg1PredMass (rivalProfile t r m) π none ∧
      alg1PredMass (rivalProfile t r m) π none + rivalProfile t r m none ≤ 1 := by
  have hd : ∀ v, 0 ≤ rivalProfile t r m v := by
    intro v
    cases v with
    | none => exact ht.le
    | some v =>
      simp only [rivalProfile]
      by_cases hvl : v.1 < r.length
      · rw [List.getD_eq_getElem _ _ hvl]; exact (hr _ (List.getElem_mem _)).le
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hvl)]
  unfold alg1PredMass
  refine ⟨Finset.sum_nonneg (fun j _ => by split_ifs; exact hd j; exact le_rfl), ?_⟩
  rw [Fintype.sum_option, if_neg (lt_irrefl _), zero_add]
  have h1 : ∑ v : Fin m, (if π.rank (some v) < π.rank none then rivalProfile t r m (some v) else 0)
      ≤ ∑ v : Fin m, rivalProfile t r m (some v) :=
    Finset.sum_le_sum (fun v _ => by split_ifs; exact le_rfl; exact hd _)
  have h2 : ∑ v : Fin m, rivalProfile t r m (some v) = r.sum := by
    simp only [rivalProfile]
    rw [Fin.sum_univ_eq_sum_range (fun j => r.getD j 0) m]
    exact sum_getD_range r m hrm
  show _ + t ≤ 1
  linarith

/-- The fixed-box test at one `t` from one law whose widths are all positive at `t`. -/
theorem law_passes (box : ClmV3.FixedBox) (hv : box.Valid) (a b : ℚ)
    (hcons : (a, b) ∈ (boxCuts box).zip (boxCuts box).tail)
    (hWF : (boxLawQ box a b).WellFormed) (hseg : BoxSegOK box (boxLawQ box a b))
    (hcore : CoreConclusion gammaChk (boxLawQ box a b))
    (t : ℝ) (hta : (a : ℝ) ≤ t) (htb : t ≤ b) (ht0 : 0 < t)
    (hpos : ∀ w ∈ (boxLawQ box a b).widths, 0 < (boxLawQ box a b).interp w t)
    (heta : sec7Eta t = sec7Eta b) :
    ∀ m : ℕ, (rPosOf box t).length ≤ m →
      meshTestPasses paperCostTable none (rivalProfile t (rPosOf box t) m)
        (fun π => smoothedControl t (alg1PredMass (rivalProfile t (rPosOf box t) m) π none)
          (sec7Eta t))
        ((fbx box).priceCurve t) (1 - (fbx box).priceCurve t) 1 := by
  intro m hm
  set L := boxLawQ box a b with hL
  have hab : a < b := hWF.2.1
  have hperm : (L.listAt t).Perm (rPosOf box t) :=
    listAt_perm box hv a b hcons hWF t hta htb ht0 hpos
  obtain ⟨ι, hι, hprof⟩ := lawProfile_eq L (rPosOf box t) t hperm m hm
  have hc := hcore t hta htb ht0 m ι hι
  have hetaL : ((L.eta : ℚ) : ℝ) = sec7Eta t := by
    rw [heta]; exact etaOfHi_cast' b
  rw [hprof, hetaL] at hc
  -- the price
  have hg := boxCuts_pairwise box
  have hbtop : b ≤ boxTop box := (boxCuts_bounds box hv b (zip_mem_snd hcons)).2
  have hkink : ∀ c : ℚ, 0 < c → (c < boxTop box → c ∈ boxCuts box) → c ≤ a ∨ b ≤ c := by
    intro c hc0 hcm
    by_cases hct : c < boxTop box
    · exact zip_between _ hg _ hcons c (hcm hct)
    · right; push_neg at hct; exact hbtop.trans hct
  have hvh : 0 < box.h := hv.1
  have hh := hkink box.h hvh (fun h => (mem_boxCuts box _).2 (Or.inr (Or.inr ⟨by simp, hvh, h⟩)))
  have hH := hkink box.H_minus (lt_of_lt_of_le hvh hv.2.1)
    (fun h => (mem_boxCuts box _).2 (Or.inr (Or.inr ⟨by simp, lt_of_lt_of_le hvh hv.2.1, h⟩)))
  obtain ⟨hBb, hmarg⟩ := price_margin box hv a b hab hseg hh hH t hta htb ht0
  -- the smoothing parameter and the predecessor masses
  have hrpos : ∀ x ∈ rPosOf box t, 0 < x := by
    intro x hx
    unfold rPosOf at hx
    simpa using (List.mem_filter.1 hx).2
  have hsum : (rPosOf box t).sum = 1 - t := by
    rw [← hperm.sum_eq]; exact listAt_sum L hWF t
  have hbR : (b : ℝ) ≤ 66 / 100 := by
    have h := (Rat.cast_le (K := ℝ)).2 hWF.2.2.1; push_cast at h; exact h
  have ht1 : t ≤ 1 := by linarith
  have hη : ValidSmoothingParam t (sec7Eta t) := by
    rw [← hetaL]
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, he, heh⟩ := hWF
    have he0 : (0 : ℚ) ≤ L.eta := by rcases he with h | h | h | h <;> rw [h] <;> norm_num
    have he0R : (0 : ℝ) ≤ L.eta := by exact_mod_cast he0
    have hehR : ((L.eta : ℚ) : ℝ) * b ≤ 1 - b := by
      have h := (Rat.cast_le (K := ℝ)).2 heh; push_cast at h; exact h
    refine ⟨he0R, fun _ => ?_⟩
    have : ((L.eta : ℚ) : ℝ) * t ≤ L.eta * b := mul_le_mul_of_nonneg_left htb he0R
    linarith
  -- conclude
  intro q hq X hX ν hν B' hB'
  have h0 := hc q hq X hX ν hν B' hB'
  have hfee : ((L.fee : ℚ) : ℝ) = 0 := by simp [hL, boxLawQ]
  simp only [hfee, zero_mul] at h0
  have hΦ := phi_le_one paperCostTable P_clm_v1 (none : Option (Fin m))
    (rivalProfile t (rPosOf box t) m) (sec7Eta t) ht0 ht1 hη
    (predMass_bounds _ hrpos hm t ht0 hsum) q hq X hX ν hν B'
  exact shift_alg gammaChk targetGamma paperCostTable none _ _ q X ν (L.price t)
    ((fbx box).priceCurve t) B' h0 hΦ hBb hmarg

end SB

/-! ## The main theorem -/

theorem fixedBoxPasses_of_core (box : ClmV3.FixedBox) (hvalid : box.Valid)
    (hlaws : ∀ L ∈ boxLawsQ box, L.WellFormed ∧ BoxSegOK box L ∧ CoreConclusion gammaChk L) :
    ClmV5.fixedBoxPasses box := by
  unfold ClmV5.fixedBoxPasses
  intro fb t ht0 httop
  have htop : t ≤ (boxTop box : ℝ) := by
    unfold boxTop; push_cast
    simpa [fb, sec7M, sec7MQ, ClmV5.toFixedBox] using httop
  show ∀ m : ℕ, (SB.rPosOf box t).length ≤ m → _
  set g := boxCuts box with hgdef
  have hg := SB.boxCuts_pairwise box
  have h0 : (0 : ℚ) ∈ g := (SB.mem_boxCuts box 0).2 (Or.inl rfl)
  have htopm : boxTop box ∈ g := (SB.mem_boxCuts box _).2 (Or.inr (Or.inl rfl))
  have hlawmem : ∀ a b : ℚ, (a, b) ∈ g.zip g.tail → boxLawQ box a b ∈ boxLawsQ box :=
    fun a b h => List.mem_map_of_mem (f := fun p : ℚ × ℚ => boxLawQ box p.1 p.2) h
  obtain ⟨⟨a, b⟩, hcons, hat, htb⟩ :=
    SB.chain_exists g hg 0 (boxTop box) h0 htopm t (by simpa using ht0) htop
  simp only at hat htb
  obtain ⟨hWF, hseg, hcore⟩ := hlaws _ (hlawmem a b hcons)
  have hab : a < b := hWF.2.1
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  have hband := (SB.consecutive_structure box hvalid a b hcons hab).1
  have heta := SB.eta_band a b t hband hat.le htb (Or.inl hat)
  by_cases hlt : t < b
  · -- `t` inside `(a, b)`: every listed width is positive
    refine SB.law_passes box hvalid a b hcons hWF hseg hcore t hat.le htb ht0 ?_ heta
    intro w hw
    have hnn := hWF.2.2.2.1 w hw
    exact SB.interp_pos_interior _ w t hat hlt hnn.1 hnn.2 (SB.mem_boxWidths box a b w hw).2
  have htb' : t = b := le_antisymm htb (not_lt.1 hlt)
  by_cases hall : ∀ w ∈ (boxLawQ box a b).widths, 0 < w.2
  · -- `t = b` and every width is positive at `b`
    refine SB.law_passes box hvalid a b hcons hWF hseg hcore t hat.le htb ht0 ?_ heta
    intro w hw
    rw [htb']
    have := SB.interp_hi (boxLawQ box a b) habR w
    simp only [boxLawQ] at this ⊢
    rw [this]
    exact_mod_cast hall w hw
  · -- some width vanishes at `b`: `b` is neither `top` nor a smoothing breakpoint,
    -- and we use the next law `[b, b']`
    have hnb : ¬ (b = boxTop box ∨ b = 2 / 100 ∨ b = 5 / 100 ∨ b = 8 / 100) :=
      fun h => hall (hseg.1 h)
    have hbtop : b < boxTop box :=
      lt_of_le_of_ne (SB.boxCuts_bounds box hvalid b (SB.zip_mem_snd hcons)).2
        (fun h => hnb (Or.inl h))
    obtain ⟨b', hcons'⟩ :=
      SB.zip_next g hg b (boxTop box) (SB.zip_mem_snd hcons) htopm hbtop
    obtain ⟨hWF', hseg', hcore'⟩ := hlaws _ (hlawmem b b' hcons')
    have hbb : b < b' := hWF'.2.1
    have hbbR : (b : ℝ) < b' := by exact_mod_cast hbb
    have hband' := (SB.consecutive_structure box hvalid b b' hcons' hbb).1
    have hcast : ∀ c : ℚ, (b : ℝ) = (c : ℝ) → b = c := fun c h => by exact_mod_cast h
    have hnbR : (b : ℝ) ≠ 2 / 100 ∧ (b : ℝ) ≠ 5 / 100 ∧ (b : ℝ) ≠ 8 / 100 := by
      refine ⟨fun h => hnb (Or.inr (Or.inl (hcast _ (by rw [h]; norm_num)))),
        fun h => hnb (Or.inr (Or.inr (Or.inl (hcast _ (by rw [h]; norm_num))))),
        fun h => hnb (Or.inr (Or.inr (Or.inr (hcast _ (by rw [h]; norm_num)))))⟩
    have heta' := SB.eta_band b b' t hband' htb'.ge (htb'.le.trans hbbR.le) (Or.inr hnbR)
    refine SB.law_passes box hvalid b b' hcons' hWF' hseg' hcore' t htb'.ge
      (htb'.le.trans hbbR.le) ht0 ?_ heta'
    intro w hw
    rw [htb']
    have := SB.interp_lo (boxLawQ box b b') w
    simp only [boxLawQ] at this ⊢
    rw [this]
    exact_mod_cast SB.widths_pos_lo box hvalid b b' hcons' hbb hWF' w hw


end UL.Proof_clm_v5
