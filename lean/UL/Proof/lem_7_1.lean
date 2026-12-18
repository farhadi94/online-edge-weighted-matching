import UL.Stmt.lem_7_1
import UL.Stmt.clm_t1
import UL.Stmt.cit_t2
import UL.Stmt.lem_4_2
set_option autoImplicit false

namespace UL

section Lem71Helpers

open MeasureTheory Set
open scoped ENNReal

/-! ### 1. Mesh geometry, controls, and smoothed controls -/

private lemma meshN_pos : (0 : ℝ) < (meshN : ℝ) := by
  norm_num [meshN]

private lemma meshPoint_zero : meshPoint 0 = 0 := by
  simp [meshPoint]

private lemma meshPoint_meshN : meshPoint meshN = 1 := by
  simp [meshPoint, meshN]

private lemma meshPoint_mono {j k : ℕ} (h : j ≤ k) : meshPoint j ≤ meshPoint k :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) meshN_pos.le

private lemma meshPoint_lt {j k : ℕ} (h : j < k) : meshPoint j < meshPoint k :=
  div_lt_div_of_pos_right (Nat.cast_lt.mpr h) meshN_pos

private lemma meshPoint_mem_Icc {k : ℕ} (hk : k ≤ meshN) :
    meshPoint k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by simpa [meshPoint_zero] using meshPoint_mono (Nat.zero_le k),
   by simpa [meshPoint_meshN] using meshPoint_mono hk⟩

private lemma one_sub_meshPoint {k : ℕ} (hk : k ≤ meshN) :
    1 - meshPoint k = meshPoint (meshN - k) := by
  unfold meshPoint
  rw [Nat.cast_sub hk]
  have hne : (meshN : ℝ) ≠ 0 := meshN_pos.ne'
  field_simp [hne]

private lemma meshPoints_subset_Icc : meshPoints ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro v ⟨k, hk, rfl⟩
  exact meshPoint_mem_Icc hk

private lemma meshInterp_meshPoint (f : ℕ → ℝ) {j : ℕ} (hj : j ≤ meshN) :
    meshInterp f (meshPoint j) = f j := by
  unfold meshInterp
  have hne : (meshN : ℝ) ≠ 0 := meshN_pos.ne'
  have hmul : (meshN : ℝ) * meshPoint j = (j : ℝ) := by
    unfold meshPoint
    field_simp [hne]
  rw [Finset.sum_eq_single j]
  · rw [hmul, sub_self, abs_zero, sub_zero, max_eq_right zero_le_one, mul_one]
  · intro k _ hkj
    rw [hmul]
    have habs : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · have h1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_nonneg (by linarith)]; linarith
      · have h1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_nonpos (by linarith)]; linarith
    rw [max_eq_left (by linarith), mul_zero]
  · intro hj'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hj'

private lemma smoothedControl_one_sub_of_mem_meshPoints {t x η v : ℝ}
    (hv : v ∈ meshPoints) :
    smoothedControl t x η (1 - v) = smoothedControlBreakpoint t x η v := by
  rcases hv with ⟨k, hk, rfl⟩
  unfold smoothedControl
  rw [one_sub_meshPoint hk, meshInterp_meshPoint _ (Nat.sub_le meshN k),
    ← one_sub_meshPoint hk, sub_sub_cancel]

private lemma smoothedControlBreakpoint_bounds {t x η v : ℝ}
    (ht : 0 ≤ t) (hx : 0 ≤ x) (hη : 0 ≤ η) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    t * (1 - v) ≤ smoothedControlBreakpoint t x η v ∧
      smoothedControlBreakpoint t x η v ≤ t ∧
      smoothedControlBreakpoint t x η v ≤ (x + t) * (1 - v) := by
  have hv0 : 0 ≤ v := hv.1
  have hv1 : 0 ≤ 1 - v := sub_nonneg.mpr hv.2
  have htv : 0 ≤ t * v := mul_nonneg ht hv0
  have hxr : 0 ≤ x * (1 - v) := mul_nonneg hx hv1
  unfold smoothedControlBreakpoint
  split_ifs with h0
  · refine ⟨?_, ?_, ?_⟩
    · linarith [le_min htv hxr]
    · linarith [min_le_left (t * v) (x * (1 - v))]
    · linarith [min_le_right (t * v) (x * (1 - v))]
  · have hηpos : 0 < η := lt_of_le_of_ne hη (Ne.symm h0)
    have hdiv : 0 ≤ x * v / η := div_nonneg (mul_nonneg hx hv0) hηpos.le
    refine ⟨?_, ?_, ?_⟩
    · linarith [le_min htv (le_min hxr hdiv)]
    · linarith [min_le_left (t * v) (min (x * (1 - v)) (x * v / η))]
    · have h1 : min (t * v) (min (x * (1 - v)) (x * v / η)) ≤ x * (1 - v) :=
        (min_le_right _ _).trans (min_le_left _ _)
      linarith

private lemma smoothedControlBreakpoint_concave_sum {ι : Type*} [Fintype ι]
    (lam x : ι → ℝ) (hlam : ∀ c, 0 ≤ lam c) (hsum : ∑ c, lam c = 1) (t η v : ℝ) :
    ∑ c, lam c * smoothedControlBreakpoint t (x c) η v ≤
      smoothedControlBreakpoint t (∑ c, lam c * x c) η v := by
  unfold smoothedControlBreakpoint
  have hconst : ∀ a : ℝ, ∑ c, lam c * a = a := fun a => by
    rw [← Finset.sum_mul, hsum, one_mul]
  have hsplit : ∀ m : ι → ℝ,
      ∑ c, lam c * (t * (1 - v) + m c) = t * (1 - v) + ∑ c, lam c * m c := fun m => by
    simp_rw [mul_add, Finset.sum_add_distrib, hconst]
  split_ifs with h0
  · rw [hsplit]
    refine add_le_add le_rfl (le_min ?_ ?_)
    · calc ∑ c, lam c * min (t * v) (x c * (1 - v))
          ≤ ∑ c, lam c * (t * v) :=
            Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hlam c)
        _ = t * v := hconst _
    · calc ∑ c, lam c * min (t * v) (x c * (1 - v))
          ≤ ∑ c, lam c * (x c * (1 - v)) :=
            Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hlam c)
        _ = (∑ c, lam c * x c) * (1 - v) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => by ring
  · rw [hsplit]
    refine add_le_add le_rfl (le_min ?_ (le_min ?_ ?_))
    · calc ∑ c, lam c * min (t * v) (min (x c * (1 - v)) (x c * v / η))
          ≤ ∑ c, lam c * (t * v) :=
            Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hlam c)
        _ = t * v := hconst _
    · calc ∑ c, lam c * min (t * v) (min (x c * (1 - v)) (x c * v / η))
          ≤ ∑ c, lam c * (x c * (1 - v)) :=
            Finset.sum_le_sum fun c _ =>
              mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (hlam c)
        _ = (∑ c, lam c * x c) * (1 - v) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => by ring
    · calc ∑ c, lam c * min (t * v) (min (x c * (1 - v)) (x c * v / η))
          ≤ ∑ c, lam c * (x c * v / η) :=
            Finset.sum_le_sum fun c _ =>
              mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (hlam c)
        _ = (∑ c, lam c * x c) * v / η := by
            rw [Finset.sum_mul, Finset.sum_div]
            refine Finset.sum_congr rfl fun c _ => by ring

private lemma deriv_eq_of_eq_affine_on_Icc {Z : ℝ → ℝ} {k : ℕ} {a b : ℝ}
    (haff : ∀ r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)), Z r = a * r + b)
    {r : ℝ} (hr : r ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1))) :
    deriv Z r = a := by
  have hEv : Z =ᶠ[nhds r] fun s => a * s + b :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs => haff s ⟨hs.1.le, hs.2.le⟩
  have hd : HasDerivAt (fun s => a * s + b) a r := by
    simpa using ((hasDerivAt_id r).const_mul a).add_const b
  exact (hd.congr_of_eventuallyEq hEv).deriv

private lemma affine_slope_bounds_of_isControl {t x : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z)
    {k : ℕ} (hk : k < meshN) {a b : ℝ}
    (haff : ∀ r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)), Z r = a * r + b) :
    0 ≤ a ∧ a ≤ x + t := by
  have hlt : meshPoint k < meshPoint (k + 1) := meshPoint_lt (Nat.lt_succ_self k)
  let mid : ℝ := (meshPoint k + meshPoint (k + 1)) / 2
  have hmid : mid ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1)) :=
    ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hdm : deriv Z mid = a := deriv_eq_of_eq_affine_on_Icc haff hmid
  simpa [hdm] using hZ.2.2.2.1 k hk mid hmid

private lemma isControl_bounds_meshPoint {t x : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z)
    {k : ℕ} (hk : k ≤ meshN) :
    t * meshPoint k ≤ Z (meshPoint k) ∧
      Z (meshPoint k) ≤ t ∧
      Z (meshPoint k) ≤ (x + t) * meshPoint k := by
  have hstep : ∀ j < meshN,
      Z (meshPoint j) ≤ Z (meshPoint (j + 1)) ∧
        Z (meshPoint (j + 1)) - Z (meshPoint j) ≤
          (x + t) * (meshPoint (j + 1) - meshPoint j) := by
    intro j hj
    rcases hZ.1.2 j hj with ⟨a, b, haff⟩
    have ⟨ha0, ha1⟩ := affine_slope_bounds_of_isControl hZ hj haff
    have hlt := meshPoint_lt (Nat.lt_succ_self j)
    rw [haff (meshPoint j) ⟨le_rfl, hlt.le⟩, haff (meshPoint (j + 1)) ⟨hlt.le, le_rfl⟩]
    exact ⟨by nlinarith, by nlinarith⟩
  have hmono : ∀ j l : ℕ, j ≤ l → l ≤ meshN → Z (meshPoint j) ≤ Z (meshPoint l) := by
    intro j l
    induction l with
    | zero =>
      intro hjl _
      rewrite [Nat.le_zero.mp hjl]; exact le_rfl
    | succ l ih =>
      intro hjl hl
      rcases Nat.eq_or_lt_of_le hjl with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hl)).trans (hstep l hl).1
  have hupper : ∀ l : ℕ, l ≤ meshN → Z (meshPoint l) ≤ (x + t) * meshPoint l := by
    intro l
    induction l with
    | zero =>
      intro _
      rewrite [meshPoint_zero, hZ.2.1, mul_zero]; exact le_rfl
    | succ l ih =>
      intro hl
      have h1 := ih (Nat.le_of_succ_le hl)
      have h2 := (hstep l hl).2
      linarith
  refine ⟨hZ.2.2.2.2 _ (meshPoint_mem_Icc hk), ?_, hupper k hk⟩
  calc Z (meshPoint k) ≤ Z (meshPoint meshN) := hmono k meshN hk le_rfl
    _ = t := by rw [meshPoint_meshN, hZ.2.2.1]

private lemma isControl_bounds_one_sub {t x : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z)
    {v : ℝ} (hv : v ∈ meshPoints) :
    t * (1 - v) ≤ Z (1 - v) ∧ Z (1 - v) ≤ t ∧ Z (1 - v) ≤ (x + t) * (1 - v) := by
  rcases hv with ⟨k, hk, rfl⟩
  rw [one_sub_meshPoint hk]
  exact isControl_bounds_meshPoint hZ (Nat.sub_le meshN k)

private lemma isControl_convex_comb {ι : Type*} [Fintype ι]
    (lam x : ι → ℝ) (Z : ι → ℝ → ℝ) (t : ℝ)
    (hlam : ∀ c, 0 ≤ lam c) (hsum : ∑ c, lam c = 1)
    (hZ : ∀ c, IsControl t (x c) (Z c)) :
    IsControl t (∑ c, lam c * x c) (fun r => ∑ c, lam c * Z c r) := by
  have haff_all : ∀ k < meshN, ∃ a b : ℝ,
      (∀ r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)),
        (∑ c, lam c * Z c r) = a * r + b) ∧
      0 ≤ a ∧ a ≤ (∑ c, lam c * x c) + t := by
    intro k hk
    choose ac bc haff using fun c => (hZ c).1.2 k hk
    refine ⟨∑ c, lam c * ac c, ∑ c, lam c * bc c, ?_, ?_, ?_⟩
    · intro r hr
      calc ∑ c, lam c * Z c r
          = ∑ c, lam c * (ac c * r + bc c) :=
            Finset.sum_congr rfl fun c _ => by rw [haff c r hr]
        _ = (∑ c, lam c * ac c) * r + ∑ c, lam c * bc c := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun c _ => by ring
    · exact Finset.sum_nonneg fun c _ =>
        mul_nonneg (hlam c) (affine_slope_bounds_of_isControl (hZ c) hk (haff c)).1
    · calc ∑ c, lam c * ac c
          ≤ ∑ c, lam c * (x c + t) :=
            Finset.sum_le_sum fun c _ =>
              mul_le_mul_of_nonneg_left
                (affine_slope_bounds_of_isControl (hZ c) hk (haff c)).2 (hlam c)
        _ = (∑ c, lam c * x c) + t := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_finset_sum Finset.univ fun c _ =>
      continuousOn_const.mul (hZ c).1.1
  · intro k hk
    rcases haff_all k hk with ⟨a, b, hab, _, _⟩
    exact ⟨a, b, hab⟩
  · have h0 : ∀ c, Z c 0 = 0 := fun c => (hZ c).2.1
    simp [h0]
  · have h1 : ∀ c, Z c 1 = t := fun c => (hZ c).2.2.1
    simp [h1, ← Finset.sum_mul, hsum]
  · intro k hk r hr
    rcases haff_all k hk with ⟨a, b, hab, ha0, ha1⟩
    rw [deriv_eq_of_eq_affine_on_Icc hab hr]
    exact ⟨ha0, ha1⟩
  · intro r hr
    calc t * r = ∑ c, lam c * (t * r) := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ c, lam c * Z c r :=
          Finset.sum_le_sum fun c _ =>
            mul_le_mul_of_nonneg_left ((hZ c).2.2.2.2 r hr) (hlam c)

/-! ### 2. Mesh laws and exact finite-sum integration -/

private noncomputable def meshFinset : Finset ℝ :=
  open Classical in (Finset.range (meshN + 1)).image meshPoint

private lemma mem_meshFinset_iff {v : ℝ} : v ∈ meshFinset ↔ v ∈ meshPoints := by
  classical
  simp only [meshFinset, Finset.mem_image, Finset.mem_range, meshPoints, Set.mem_setOf_eq,
    Nat.lt_succ_iff]
  constructor <;> rintro ⟨k, hk, h⟩ <;> exact ⟨k, hk, h.symm⟩

private lemma integral_eq_sum_of_isMeshLaw {μ : Measure ℝ} (hμ : IsMeshLaw μ) (f : ℝ → ℝ) :
    ∫ v, f v ∂μ = ∑ v ∈ meshFinset, μ.real {v} * f v := by
  haveI : IsProbabilityMeasure μ := hμ.1
  have hae : (fun v => f v) =ᵐ[μ]
      fun v => ∑ u ∈ meshFinset, ({u} : Set ℝ).indicator (fun _ => f u) v := by
    filter_upwards [hμ.2] with v hv
    have hvm : v ∈ meshFinset := mem_meshFinset_iff.mpr hv
    rw [Finset.sum_eq_single v]
    · simp
    · intro u _ huv; simp [Set.indicator, Ne.symm huv]
    · intro h; exact absurd hvm h
  rw [integral_congr_ae hae, integral_finset_sum]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_indicator_const _ (measurableSet_singleton u), smul_eq_mul]
  · intro u _
    exact (integrable_const _).indicator (measurableSet_singleton u)

private lemma isMeshLaw_convex_comb {α : Type*} (s : Finset α) (c : α → ℝ)
    (ν : α → Measure ℝ) (hc : ∀ a ∈ s, 0 ≤ c a) (hsum : ∑ a ∈ s, c a = 1)
    (hν : ∀ a ∈ s, IsMeshLaw (ν a)) :
    IsMeshLaw (∑ a ∈ s, ENNReal.ofReal (c a) • ν a) := by
  refine ⟨⟨?_⟩, ?_⟩
  · rw [Measure.finset_sum_apply]
    calc ∑ a ∈ s, (ENNReal.ofReal (c a) • ν a) Set.univ
        = ∑ a ∈ s, ENNReal.ofReal (c a) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          haveI := (hν a ha).1
          simp
      _ = ENNReal.ofReal (∑ a ∈ s, c a) := (ENNReal.ofReal_sum_of_nonneg hc).symm
      _ = 1 := by rw [hsum, ENNReal.ofReal_one]
  · rw [ae_iff, Measure.finset_sum_apply]
    refine Finset.sum_eq_zero fun a ha => ?_
    have h0 : ν a {v | v ∉ meshPoints} = 0 := ae_iff.mp (hν a ha).2
    simp [h0]

private lemma integral_convex_comb_isMeshLaw {α : Type*} (s : Finset α) (c : α → ℝ)
    (ν : α → Measure ℝ) (hc : ∀ a ∈ s, 0 ≤ c a) (hsum : ∑ a ∈ s, c a = 1)
    (hν : ∀ a ∈ s, IsMeshLaw (ν a)) (f : ℝ → ℝ) :
    ∫ v, f v ∂(∑ a ∈ s, ENNReal.ofReal (c a) • ν a) =
      ∑ a ∈ s, c a * ∫ v, f v ∂(ν a) := by
  have hμ := isMeshLaw_convex_comb s c ν hc hsum hν
  rw [integral_eq_sum_of_isMeshLaw hμ f]
  have hreal : ∀ v : ℝ,
      (∑ a ∈ s, ENNReal.ofReal (c a) • ν a).real {v} =
        ∑ a ∈ s, c a * (ν a).real {v} := by
    intro v
    rw [measureReal_def, Measure.finset_sum_apply, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun a ha => ?_
      simp [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (hc a ha), measureReal_def]
    · intro a ha
      haveI := (hν a ha).1
      simp only [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  calc ∑ v ∈ meshFinset, (∑ a ∈ s, ENNReal.ofReal (c a) • ν a).real {v} * f v
      = ∑ v ∈ meshFinset, ∑ a ∈ s, c a * ((ν a).real {v} * f v) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hreal v, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a ∈ s, c a * ∑ v ∈ meshFinset, (ν a).real {v} * f v := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ a ∈ s, c a * ∫ v, f v ∂(ν a) :=
        Finset.sum_congr rfl fun a ha => by rw [integral_eq_sum_of_isMeshLaw (hν a ha) f]

private lemma isMeshLawFor_convex_comb {α : Type*} {q X : ℝ} (s : Finset α) (c : α → ℝ)
    (ν : α → Measure ℝ) (hc : ∀ a ∈ s, 0 ≤ c a) (hsum : ∑ a ∈ s, c a = 1)
    (hν : ∀ a ∈ s, IsMeshLawFor q X (ν a)) :
    IsMeshLawFor q X (∑ a ∈ s, ENNReal.ofReal (c a) • ν a) := by
  refine ⟨isMeshLaw_convex_comb s c ν hc hsum (fun a ha => (hν a ha).1), ?_, ?_⟩
  · rw [integral_convex_comb_isMeshLaw s c ν hc hsum (fun a ha => (hν a ha).1)]
    calc X = ∑ a ∈ s, c a * X := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ a ∈ s, c a * ∫ v, v ∂(ν a) :=
          Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hν a ha).2.1 (hc a ha)
  · rw [integral_convex_comb_isMeshLaw s c ν hc hsum (fun a ha => (hν a ha).1)]
    calc ∑ a ∈ s, c a * ∫ v, v ∂(ν a)
        ≤ ∑ a ∈ s, c a * exposureUpper q :=
          Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hν a ha).2.2 (hc a ha)
      _ = exposureUpper q := by rw [← Finset.sum_mul, hsum, one_mul]

/-! ### 3. Perspective convexity and marked-score monotonicity -/

private lemma exposureUpdate_mem_Icc {q t σ : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) exposureCap) (ht : 0 ≤ t) (hσ : 0 ≤ σ) :
    exposureUpdate q t σ ∈ Set.Icc (0 : ℝ) maxExposure := by
  have hcap : exposureCap = maxExposure := by
    norm_num [exposureCap, maxExposure, maxExposureQ, exposureKnotsQ]
  unfold exposureUpdate
  refine ⟨le_min (by norm_num [exposureCap]) (by nlinarith [hq.1]), ?_⟩
  rw [← hcap]
  exact min_le_left _ _

private lemma perspective_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f) :
    ConvexOn ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1}
      (fun p => p.1 * f (p.2 / p.1)) := by
  have hconv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1} := by
    rintro ⟨z₁, q₁⟩ ⟨hz₁, hq₁, hqz₁⟩ ⟨z₂, q₂⟩ ⟨hz₂, hq₂, hqz₂⟩ a b ha hb _
    dsimp only [Set.mem_setOf_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hz₁ hq₁ hqz₁ hz₂ hq₂ hqz₂ ⊢
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  refine ⟨hconv, ?_⟩
  rintro ⟨z₁, q₁⟩ ⟨hz₁, hq₁, hqz₁⟩ ⟨z₂, q₂⟩ ⟨hz₂, hq₂, hqz₂⟩ a b ha hb _
  dsimp only [Set.mem_setOf_eq] at hz₁ hq₁ hqz₁ hz₂ hq₂ hqz₂
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  rcases eq_or_lt_of_le (mul_nonneg ha hz₁) with ha1 | ha1
  · have haz₁ : a * z₁ = 0 := ha1.symm
    have haq₁ : a * q₁ = 0 := by nlinarith
    have h1 : a * (z₁ * f (q₁ / z₁)) = 0 := by rw [← mul_assoc, haz₁, zero_mul]
    rcases eq_or_lt_of_le (mul_nonneg hb hz₂) with hb1 | hb1
    · have hbz₂ : b * z₂ = 0 := hb1.symm
      have h2 : b * (z₂ * f (q₂ / z₂)) = 0 := by rw [← mul_assoc, hbz₂, zero_mul]
      rewrite [haz₁, hbz₂, add_zero, zero_mul, h1, h2, add_zero]; exact le_rfl
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (fun h => by simp [← h] at hb1)
      rewrite [haz₁, haq₁, zero_add, zero_add, h1, zero_add,
        mul_div_mul_left q₂ z₂ hb_pos.ne', mul_assoc]; exact le_rfl
  · rcases eq_or_lt_of_le (mul_nonneg hb hz₂) with hb1 | hb1
    · have hbz₂ : b * z₂ = 0 := hb1.symm
      have hbq₂ : b * q₂ = 0 := by nlinarith
      have h2 : b * (z₂ * f (q₂ / z₂)) = 0 := by rw [← mul_assoc, hbz₂, zero_mul]
      have ha_pos : 0 < a := lt_of_le_of_ne ha (fun h => by simp [← h] at ha1)
      rewrite [hbz₂, hbq₂, add_zero, add_zero, h2, add_zero,
        mul_div_mul_left q₁ z₁ ha_pos.ne', mul_assoc]; exact le_rfl
    · have hz_pos : 0 < a * z₁ + b * z₂ := add_pos ha1 hb1
      have hz₁_pos : 0 < z₁ := lt_of_le_of_ne hz₁ (fun h => by simp [← h] at ha1)
      have hz₂_pos : 0 < z₂ := lt_of_le_of_ne hz₂ (fun h => by simp [← h] at hb1)
      set z := a * z₁ + b * z₂
      set α := a * z₁ / z
      set β := b * z₂ / z
      have hα : 0 ≤ α := div_nonneg ha1.le hz_pos.le
      have hβ : 0 ≤ β := div_nonneg hb1.le hz_pos.le
      have hαβ : α + β = 1 := by simp [α, β, ← add_div, z, hz_pos.ne']
      have hu₁ : q₁ / z₁ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hq₁ hz₁_pos.le, (div_le_one hz₁_pos).2 hqz₁⟩
      have hu₂ : q₂ / z₂ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hq₂ hz₂_pos.le, (div_le_one hz₂_pos).2 hqz₂⟩
      have harg : (a * q₁ + b * q₂) / z = α * (q₁ / z₁) + β * (q₂ / z₂) := by
        simp only [α, β]; field_simp [hz_pos.ne', hz₁_pos.ne', hz₂_pos.ne']
      rw [harg]
      have hineq := hf.2 hu₁ hu₂ hα hβ hαβ
      simp only [smul_eq_mul] at hineq
      calc z * f (α * (q₁ / z₁) + β * (q₂ / z₂))
          ≤ z * (α * f (q₁ / z₁) + β * f (q₂ / z₂)) :=
            mul_le_mul_of_nonneg_left hineq hz_pos.le
        _ = a * (z₁ * f (q₁ / z₁)) + b * (z₂ * f (q₂ / z₂)) := by
            simp only [α, β]; field_simp [hz_pos.ne']

private lemma perspective_sum_le {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f)
    (lam z q : ι → ℝ) (hlam : ∀ c, 0 ≤ lam c) (hsum : ∑ c, lam c = 1)
    (hdom : ∀ c, 0 ≤ z c ∧ 0 ≤ q c ∧ q c ≤ z c) :
    (∑ c, lam c * z c) * f ((∑ c, lam c * q c) / (∑ c, lam c * z c)) ≤
      ∑ c, lam c * (z c * f (q c / z c)) := by
  have h := (perspective_convexOn hf).map_sum_le (t := Finset.univ) (w := lam)
    (p := fun c => (z c, q c)) (fun c _ => hlam c) hsum (fun c _ => hdom c)
  simpa only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using h

private lemma posteriorOp_eq_persp (x t : ℝ) (Z : ℝ → ℝ) (σ : ℝ) (G : ℝ → ℝ) (v : ℝ) :
    posteriorOp x t Z σ G v =
      x * G ((x * v + Z (1 - v) - t * (1 - v)) / x) +
        (1 - x) * G (((1 - x) - (1 - x - t) * (1 - v) - (1 - σ) * Z (1 - v)) / (1 - x)) := by
  unfold posteriorOp branchCoverage1 branchCoverage0
  dsimp only
  congr 1
  · by_cases hx : x = 0
    · simp [hx]
    · congr 2; field_simp [hx]; ring
  · by_cases hx : 1 - x = 0
    · simp [hx]
    · congr 2; field_simp [hx]; ring

private lemma posteriorOp_convex_comb {ι : Type*} [Fintype ι]
    {G : ℝ → ℝ} (hG : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) G)
    {t σ v : ℝ} (ht : 0 ≤ t) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (lam x : ι → ℝ) (Z : ι → ℝ → ℝ)
    (hlam : ∀ c, 0 ≤ lam c) (hsum : ∑ c, lam c = 1)
    (hx : ∀ c, 0 ≤ x c ∧ x c ≤ 1 - t)
    (hZ : ∀ c, t * (1 - v) ≤ Z c (1 - v) ∧ Z c (1 - v) ≤ t ∧
      Z c (1 - v) ≤ (x c + t) * (1 - v)) :
    posteriorOp (∑ c, lam c * x c) t (fun r => ∑ c, lam c * Z c r) σ G v ≤
      ∑ c, lam c * posteriorOp (x c) t (Z c) σ G v := by
  have h1 := perspective_sum_le hG lam x (fun c => x c * v + Z c (1 - v) - t * (1 - v))
    hlam hsum fun c => by
      have ⟨hx0, _⟩ := hx c
      have ⟨hz1, _, hz3⟩ := hZ c
      exact ⟨hx0, by nlinarith [hv.1], by nlinarith⟩
  have h2 := perspective_sum_le hG lam (fun c => 1 - x c)
    (fun c => (1 - x c) - (1 - x c - t) * (1 - v) - (1 - σ) * Z c (1 - v))
    hlam hsum fun c => by
      dsimp only
      have ⟨_, hx1⟩ := hx c
      have ⟨hz1, hz2, _⟩ := hZ c
      have hz0 : 0 ≤ Z c (1 - v) := le_trans (mul_nonneg ht (sub_nonneg.mpr hv.2)) hz1
      refine ⟨by linarith, ?_, ?_⟩
      · have hrew : (1 - x c) - (1 - x c - t) * (1 - v) - (1 - σ) * Z c (1 - v) =
            (1 - x c - t) * v + (t - (1 - σ) * Z c (1 - v)) := by ring
        rw [hrew]
        have ha : 0 ≤ (1 - x c - t) * v := mul_nonneg (by linarith) hv.1
        have hb : (1 - σ) * Z c (1 - v) ≤ t := by nlinarith [hσ.1, hσ.2]
        linarith
      · have ha : 0 ≤ (1 - x c - t) * (1 - v) := mul_nonneg (by linarith) (sub_nonneg.mpr hv.2)
        have hb : 0 ≤ (1 - σ) * Z c (1 - v) := mul_nonneg (sub_nonneg.mpr hσ.2) hz0
        linarith
  have hq1 : ∑ c, lam c * (x c * v + Z c (1 - v) - t * (1 - v)) =
      (∑ c, lam c * x c) * v + (∑ c, lam c * Z c (1 - v)) - t * (1 - v) := by
    calc ∑ c, lam c * (x c * v + Z c (1 - v) - t * (1 - v))
        = ∑ c, ((lam c * x c) * v + lam c * Z c (1 - v) - lam c * (t * (1 - v))) :=
          Finset.sum_congr rfl fun c _ => by ring
      _ = (∑ c, lam c * x c) * v + (∑ c, lam c * Z c (1 - v)) - t * (1 - v) := by
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
  have hp0 : ∑ c, lam c * (1 - x c) = 1 - ∑ c, lam c * x c := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum]
  have hq0 : ∑ c, lam c * ((1 - x c) - (1 - x c - t) * (1 - v) - (1 - σ) * Z c (1 - v)) =
      (1 - ∑ c, lam c * x c) - (1 - (∑ c, lam c * x c) - t) * (1 - v) -
        (1 - σ) * (∑ c, lam c * Z c (1 - v)) := by
    calc ∑ c, lam c * ((1 - x c) - (1 - x c - t) * (1 - v) - (1 - σ) * Z c (1 - v))
        = ∑ c, (lam c * (1 - (1 - t) * (1 - v)) - (lam c * x c) * v -
            (1 - σ) * (lam c * Z c (1 - v))) :=
          Finset.sum_congr rfl fun c _ => by ring
      _ = (1 - (1 - t) * (1 - v)) - (∑ c, lam c * x c) * v -
            (1 - σ) * (∑ c, lam c * Z c (1 - v)) := by
          simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum, one_mul]
      _ = _ := by ring
  rw [hq1] at h1
  rw [hp0, hq0] at h2
  rw [posteriorOp_eq_persp]
  have hrhs : ∑ c, lam c * posteriorOp (x c) t (Z c) σ G v =
      (∑ c, lam c * (x c * G ((x c * v + Z c (1 - v) - t * (1 - v)) / x c))) +
        ∑ c, lam c * ((1 - x c) *
          G (((1 - x c) - (1 - x c - t) * (1 - v) - (1 - σ) * Z c (1 - v)) / (1 - x c))) := by
    simp_rw [posteriorOp_eq_persp, mul_add, Finset.sum_add_distrib]
  rw [hrhs]
  exact add_le_add h1 h2

private lemma marked_gain_sub_posteriorOp_mono {G : ℝ → ℝ}
    (hG : ∀ u u' : ℝ, 0 ≤ u → u ≤ u' → u' ≤ 1 → G u' - G u ≤ u' - u)
    {x t s v : ℝ} (hx : 0 ≤ x) (hv : v ∈ Set.Icc (0 : ℝ) 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {Z₁ Z₂ : ℝ → ℝ}
    (hz1 : t * (1 - v) ≤ Z₁ (1 - v)) (hz12 : Z₁ (1 - v) ≤ Z₂ (1 - v))
    (hz2 : Z₂ (1 - v) ≤ (x + t) * (1 - v)) :
    Z₁ (1 - v) - s * posteriorOp x t Z₁ 1 G v ≤
      Z₂ (1 - v) - s * posteriorOp x t Z₂ 1 G v := by
  have hb0 : branchCoverage0 x t Z₁ 1 v = branchCoverage0 x t Z₂ 1 v := by
    simp [branchCoverage0]
  unfold posteriorOp
  rw [hb0]
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp; linarith
  · set u₁ := branchCoverage1 x t Z₁ v
    set u₂ := branchCoverage1 x t Z₂ v
    have hu₁_eq : u₁ = (x * v + Z₁ (1 - v) - t * (1 - v)) / x := by
      dsimp [u₁, branchCoverage1]; field_simp [hxpos.ne']; ring
    have hu₂_eq : u₂ = (x * v + Z₂ (1 - v) - t * (1 - v)) / x := by
      dsimp [u₂, branchCoverage1]; field_simp [hxpos.ne']; ring
    have hu₁0 : 0 ≤ u₁ := by
      rw [hu₁_eq]; exact div_nonneg (by nlinarith [hv.1]) hxpos.le
    have hu₁₂ : u₁ ≤ u₂ := by
      rw [hu₁_eq, hu₂_eq]; exact div_le_div_of_nonneg_right (by linarith) hxpos.le
    have hu₂1 : u₂ ≤ 1 := by
      rw [hu₂_eq]; exact (div_le_one hxpos).mpr (by nlinarith)
    have hdiff : x * (G u₂ - G u₁) ≤ Z₂ (1 - v) - Z₁ (1 - v) := by
      calc x * (G u₂ - G u₁) ≤ x * (u₂ - u₁) :=
            mul_le_mul_of_nonneg_left (hG u₁ u₂ hu₁0 hu₁₂ hu₂1) hxpos.le
        _ = Z₂ (1 - v) - Z₁ (1 - v) := by
            rw [hu₁_eq, hu₂_eq]; field_simp [hxpos.ne']; ring
    have hsd : s * (x * (G u₂ - G u₁)) ≤ Z₂ (1 - v) - Z₁ (1 - v) :=
      (mul_le_mul_of_nonneg_left hdiff hs0).trans (mul_le_of_le_one_left (sub_nonneg.mpr hz12) hs1)
    have hring :
        (Z₂ (1 - v) - s * (x * G u₂ + (1 - x) * G (branchCoverage0 x t Z₂ 1 v))) -
          (Z₁ (1 - v) - s * (x * G u₁ + (1 - x) * G (branchCoverage0 x t Z₂ 1 v))) =
        (Z₂ (1 - v) - Z₁ (1 - v)) - s * (x * (G u₂ - G u₁)) := by ring
    linarith

private lemma isProbabilityMeasure_uniformUnit : IsProbabilityMeasure uniformUnitMeasure :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])

private lemma isProbabilityMeasure_key (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasure V) := by
  haveI := isProbabilityMeasure_uniformUnit
  dsimp [keyMeasure]
  infer_instance

private lemma uniformUnitMeasure_singleton (c : ℝ) : uniformUnitMeasure {c} = 0 := by
  have hIcc : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  rw [uniformUnitMeasure, ProbabilityTheory.cond, hIcc, inv_one, one_smul,
    Measure.restrict_apply (measurableSet_singleton c)]
  exact measure_mono_null Set.inter_subset_left (by simp)

private def splitCoordEquiv {V : Type*} [DecidableEq V] (i : V) :
    (V → ℝ) ≃ᵐ ℝ × ({j : V // j ≠ i} → ℝ) where
  toFun θ := (θ i, fun j => θ j.1)
  invFun p j := if h : j = i then p.1 else p.2 ⟨j, h⟩
  left_inv θ := by ext j; by_cases h : j = i <;> simp [h]
  right_inv p := Prod.ext (by simp) (by funext j; simp [dif_neg j.2])
  measurable_toFun := Measurable.prodMk (measurable_pi_apply i)
    (measurable_pi_lambda _ fun j => measurable_pi_apply j.1)
  measurable_invFun := measurable_pi_lambda _ fun j => by
    by_cases h : j = i
    · have heq : (fun p : ℝ × ({k : V // k ≠ i} → ℝ) =>
          if h' : j = i then p.1 else p.2 ⟨j, h'⟩) = Prod.fst := by
        funext p; simp [dif_pos h]
      change Measurable (fun p : ℝ × ({k : V // k ≠ i} → ℝ) =>
        if h' : j = i then p.1 else p.2 ⟨j, h'⟩)
      rw [heq]; exact measurable_fst
    · have heq : (fun p : ℝ × ({k : V // k ≠ i} → ℝ) =>
          if h' : j = i then p.1 else p.2 ⟨j, h'⟩) = fun p => p.2 ⟨j, h⟩ := by
        funext p; simp [dif_neg h]
      change Measurable (fun p : ℝ × ({k : V // k ≠ i} → ℝ) =>
        if h' : j = i then p.1 else p.2 ⟨j, h'⟩)
      rw [heq]; exact (measurable_pi_apply (⟨j, h⟩ : {k : V // k ≠ i})).comp measurable_snd

private lemma measurePreserving_splitCoord {V : Type*} [Fintype V] [DecidableEq V] (i : V) :
    MeasurePreserving (splitCoordEquiv i) (keyMeasure V)
      (uniformUnitMeasure.prod (keyMeasure {j : V // j ≠ i})) := by
  haveI := isProbabilityMeasure_uniformUnit
  haveI := isProbabilityMeasure_key V
  haveI := isProbabilityMeasure_key {j : V // j ≠ i}
  have hsymm : MeasurePreserving (splitCoordEquiv i).symm
      (uniformUnitMeasure.prod (keyMeasure {j : V // j ≠ i})) (keyMeasure V) := by
    refine ⟨(splitCoordEquiv i).symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (splitCoordEquiv i).symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : (splitCoordEquiv i).symm ⁻¹' Set.univ.pi s =
        s i ×ˢ Set.univ.pi (fun j : {j : V // j ≠ i} => s j.1) := by
      ext ⟨x, f⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, splitCoordEquiv,
        MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk]
      constructor
      · intro h; exact ⟨by simpa using h i, fun j => by simpa [dif_neg j.2] using h j.1⟩
      · rintro ⟨hi, hf⟩ j
        by_cases hji : j = i
        · subst hji; simpa using hi
        · simpa [dif_neg hji] using hf ⟨j, hji⟩
    rw [hpre, Measure.prod_prod,
      show keyMeasure {j : V // j ≠ i} = Measure.pi (fun _ => uniformUnitMeasure) from rfl,
      Measure.pi_pi]
    symm
    let e : Option {j : V // j ≠ i} ≃ V :=
      { toFun := fun o => o.elim i Subtype.val
        invFun := fun j => if h : j = i then none else some ⟨j, h⟩
        left_inv := fun o => by cases o with | none => simp | some x => simp [x.2]
        right_inv := fun j => by by_cases h : j = i <;> simp [h] }
    rw [← Fintype.prod_equiv e (fun o => uniformUnitMeasure (s (e o)))
      (fun j => uniformUnitMeasure (s j)) (fun _ => rfl), Fintype.prod_option]
    rfl
  exact hsymm.symm (splitCoordEquiv i).symm

private lemma keyMeasure_ae_injective (V : Type*) [Fintype V] :
    ∀ᵐ θ ∂keyMeasure V, Function.Injective θ := by
  classical
  haveI := isProbabilityMeasure_uniformUnit
  have h_all : ∀ᵐ θ ∂keyMeasure V, ∀ u v : V, u ≠ v → θ u ≠ θ v := by
    rw [ae_all_iff]; intro u; rw [ae_all_iff]; intro v
    by_cases huv : u = v
    · exact ae_of_all _ fun _ h => absurd huv h
    · haveI := isProbabilityMeasure_key {j : V // j ≠ u}
      have hvu : v ≠ u := Ne.symm huv
      have hzero : keyMeasure V {θ : V → ℝ | θ u = θ v} = 0 := by
        have hmp := measurePreserving_splitCoord u
        have hpre : {θ : V → ℝ | θ u = θ v} =
            (splitCoordEquiv u) ⁻¹'
              {p : ℝ × ({j : V // j ≠ u} → ℝ) | p.1 = p.2 ⟨v, hvu⟩} := rfl
        have hmset : MeasurableSet
            {p : ℝ × ({j : V // j ≠ u} → ℝ) | p.1 = p.2 ⟨v, hvu⟩} :=
          measurableSet_eq_fun measurable_fst
            ((measurable_pi_apply (⟨v, hvu⟩ : {j : V // j ≠ u})).comp measurable_snd)
        rw [hpre, hmp.measure_preimage hmset.nullMeasurableSet, Measure.prod_apply_symm hmset]
        refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hmset)).mpr ?_
        filter_upwards with f
        show uniformUnitMeasure {x : ℝ | x = f ⟨v, hvu⟩} = 0
        exact uniformUnitMeasure_singleton (f ⟨v, hvu⟩)
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with θ hθ _
      exact hθ
  filter_upwards [h_all] with θ hθ u v heq
  by_contra hne
  exact hθ u v hne heq

private lemma measurePreserving_extendKeysWithPhantom (V : Type*) [Fintype V] :
    MeasurePreserving (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2)
      (keyMeasureWithPhantom V) (keyMeasure (WithPhantom V)) := by
  classical
  haveI := isProbabilityMeasure_uniformUnit
  haveI := isProbabilityMeasure_key V
  haveI := isProbabilityMeasure_key (WithPhantom V)
  have hmeas : Measurable (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) :=
    measurable_pi_lambda _ fun w => match w with
      | .base v => (measurable_pi_apply v).comp measurable_fst
      | .phantom => measurable_snd
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (fun v : V => s (.base v))) ×ˢ s .phantom := by
    ext ⟨θ, θp⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    exact ⟨fun h => ⟨fun v => h (.base v), h .phantom⟩,
      fun ⟨hb, hp⟩ w => by cases w with | base v => exact hb v | phantom => exact hp⟩
  rw [keyMeasureWithPhantom, hpre, Measure.prod_prod,
    show keyMeasure V = Measure.pi (fun _ => uniformUnitMeasure) from rfl, Measure.pi_pi]
  symm
  rw [Fintype.prod_equiv (WithPhantom.equivOption V)
    (fun w => uniformUnitMeasure (s w))
    (fun o => uniformUnitMeasure (s ((WithPhantom.equivOption V).symm o)))
    (fun w => by simp), Fintype.prod_option, mul_comm]
  rfl

private lemma measurePreserving_keyMeasure_emb {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) :
    MeasurePreserving (fun θ : β → ℝ => θ ∘ e) (keyMeasure β) (keyMeasure α) := by
  classical
  haveI := isProbabilityMeasure_uniformUnit
  haveI := isProbabilityMeasure_key α
  haveI := isProbabilityMeasure_key β
  have hmeas : Measurable (fun θ : β → ℝ => θ ∘ e) :=
    measurable_pi_lambda _ fun a => measurable_pi_apply (e a)
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let t : β → Set ℝ := fun b => if h : ∃ a : α, e a = b then s h.choose else Set.univ
  have ht_apply : ∀ a : α, t (e a) = s a := by
    intro a
    have h : ∃ a' : α, e a' = e a := ⟨a, rfl⟩
    have hc : h.choose = a := e.injective h.choose_spec
    simp only [t, dif_pos h, hc]
  have hpre : (fun θ : β → ℝ => θ ∘ e) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
    constructor
    · intro hθ b
      by_cases hb : ∃ a : α, e a = b
      · simp only [t, dif_pos hb]
        have h1 := hθ hb.choose
        rwa [hb.choose_spec] at h1
      · simp [t, dif_neg hb]
    · intro hθ a
      have := hθ (e a)
      rwa [ht_apply a] at this
  rw [hpre, show keyMeasure β = Measure.pi (fun _ => uniformUnitMeasure) from rfl, Measure.pi_pi]
  have hsub : ∏ b ∈ (Finset.univ : Finset α).image e, uniformUnitMeasure (t b) =
      ∏ b : β, uniformUnitMeasure (t b) := by
    refine Finset.prod_subset (Finset.subset_univ _) fun b _ hb => ?_
    have hnot : ¬ ∃ a : α, e a = b := by
      simpa [Finset.mem_image] using hb
    simp [t, dif_neg hnot]
  rw [← hsub, Finset.prod_image (fun a₁ _ a₂ _ h => e.injective h)]
  exact Finset.prod_congr rfl fun a _ => by rw [ht_apply a]

private lemma order_equiv_fin_unique {V : Type*} [Fintype V]
    (r₁ r₂ : V ≃ Fin (Fintype.card V))
    (h : ∀ u v : V, r₁ u < r₁ v ↔ r₂ u < r₂ v) : r₁ = r₂ := by
  let e : Fin (Fintype.card V) ≃o Fin (Fintype.card V) :=
    { toEquiv := r₁.symm.trans r₂
      map_rel_iff' := by
        intro a b
        change r₂ (r₁.symm a) ≤ r₂ (r₁.symm b) ↔ a ≤ b
        rw [le_iff_eq_or_lt, le_iff_eq_or_lt]
        have hlt : r₂ (r₁.symm a) < r₂ (r₁.symm b) ↔ a < b := by
          simpa using (h (r₁.symm a) (r₁.symm b)).symm
        have heq : r₂ (r₁.symm a) = r₂ (r₁.symm b) ↔ a = b := by
          simp [r₂.injective.eq_iff, r₁.symm.injective.eq_iff]
        rw [hlt, heq] }
  have hid : e = OrderIso.refl _ := Subsingleton.elim _ _
  refine Equiv.ext fun x => ?_
  have hx := congrArg (fun f : Fin (Fintype.card V) ≃o Fin (Fintype.card V) => f (r₁ x)) hid
  simpa [e] using hx.symm

private lemma permanentOrder_ext_iff {V : Type*} [Fintype V] {π₁ π₂ : PermanentOrder V}
    (hr : ∀ u v : V, π₁.rank u < π₁.rank v ↔ π₂.rank u < π₂.rank v)
    (hk : ∀ u : V, π₁.keyClass u = π₂.keyClass u) : π₁ = π₂ := by
  cases π₁; cases π₂
  simp only [PermanentOrder.mk.injEq]
  exact ⟨order_equiv_fin_unique _ _ hr, funext hk⟩

private lemma permanentOrderOfKeys_lt_iff {V : Type*} [Fintype V] (θ : V → ℝ) (u v : V) :
    (permanentOrderOfKeys θ).rank u < (permanentOrderOfKeys θ).rank v ↔
      θ u < θ v ∨ (θ u = θ v ∧ Fintype.equivFin V u < Fintype.equivFin V v) := by
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let f : V → Lex (ℝ × Fin (Fintype.card V)) := fun w => toLex (θ w, e₀ w)
  have h_inj : Function.Injective f := fun a b hab =>
    e₀.injective (Prod.ext_iff.mp (ofLex.injective hab)).2
  letI : LinearOrder V := LinearOrder.lift' f h_inj
  have hiff : (permanentOrderOfKeys θ).rank u < (permanentOrderOfKeys θ).rank v ↔ f u < f v :=
    (monoEquivOfFin V rfl).symm.lt_iff_lt
  rw [hiff, Prod.Lex.lt_iff]
  rfl

private lemma permanentOrderOfKeys_lt_iff_of_injective {V : Type*} [Fintype V] {θ : V → ℝ}
    (hθ : Function.Injective θ) (u v : V) :
    (permanentOrderOfKeys θ).rank u < (permanentOrderOfKeys θ).rank v ↔ θ u < θ v := by
  rw [permanentOrderOfKeys_lt_iff]
  exact ⟨fun h => h.elim id fun ⟨heq, hlt⟩ => (lt_irrefl _ (hθ heq ▸ hlt)).elim, Or.inl⟩

private lemma measurable_permanentOrderOfKeys (V : Type*) [Fintype V] :
    Measurable (permanentOrderOfKeys (V := V)) := by
  classical
  have hcls : Measurable keyClassOfKey := by
    unfold keyClassOfKey
    refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
    refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  intro s _
  have hsub : permanentOrderOfKeys (V := V) ⁻¹' s =
      ⋃ π ∈ s, permanentOrderOfKeys (V := V) ⁻¹' {π} := by ext θ; simp
  rw [hsub]
  refine MeasurableSet.biUnion s.to_countable fun π _ => ?_
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have heq : permanentOrderOfKeys ⁻¹' {π} =
      (⋂ v : V, {θ : V → ℝ | keyClassOfKey (θ v) = π.keyClass v}) ∩
      (⋂ u : V, ⋂ v : V, {θ : V → ℝ |
        π.rank u < π.rank v ↔ θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)}) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_setOf_eq]
    constructor
    · rintro rfl; exact ⟨fun _ => rfl, fun u v => permanentOrderOfKeys_lt_iff θ u v⟩
    · rintro ⟨hc, ho⟩
      exact permanentOrder_ext_iff
        (fun u v => (permanentOrderOfKeys_lt_iff θ u v).trans (ho u v).symm) hc
  rw [heq]
  refine MeasurableSet.inter
    (MeasurableSet.iInter fun v =>
      (hcls.comp (measurable_pi_apply v)) (measurableSet_singleton _))
    (MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_)
  have hlt : MeasurableSet {θ : V → ℝ | θ u < θ v} :=
    measurableSet_lt (measurable_pi_apply u) (measurable_pi_apply v)
  have heq' : MeasurableSet {θ : V → ℝ | θ u = θ v} :=
    measurableSet_eq_fun (measurable_pi_apply u) (measurable_pi_apply v)
  have hrhs : MeasurableSet {θ : V → ℝ | θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)} := by
    by_cases he : e₀ u < e₀ v
    · convert hlt.union heq' using 1; ext θ; simp [he]
    · convert hlt using 1; ext θ; simp [he]
  by_cases huv : π.rank u < π.rank v
  · convert hrhs using 1; ext θ; simp [huv]
  · convert hrhs.compl using 1; ext θ; simp [huv]

private noncomputable def restrictOrder {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (π : PermanentOrder β) : PermanentOrder α :=
  letI : LinearOrder α :=
    LinearOrder.lift' (fun a => π.rank (e a)) (π.rank.injective.comp e.injective)
  let iso : Fin (Fintype.card α) ≃o α := monoEquivOfFin α rfl
  { rank := iso.toEquiv.symm
    keyClass := fun a => π.keyClass (e a)
    mono := by
      intro j i hji
      have hlt : j < i := iso.symm.lt_iff_lt.mp hji
      exact π.mono hlt }

private lemma restrictOrder_keyClass {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (π : PermanentOrder β) (a : α) :
    (restrictOrder e π).keyClass a = π.keyClass (e a) := rfl

private lemma restrictOrder_rank_lt {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (π : PermanentOrder β) (a₁ a₂ : α) :
    (restrictOrder e π).rank a₁ < (restrictOrder e π).rank a₂ ↔
      π.rank (e a₁) < π.rank (e a₂) := by
  letI : LinearOrder α :=
    LinearOrder.lift' (fun a => π.rank (e a)) (π.rank.injective.comp e.injective)
  exact (monoEquivOfFin α rfl).symm.lt_iff_lt

private lemma restrictOrder_comp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e₁ : α ↪ β) (e₂ : β ↪ γ) (π : PermanentOrder γ) :
    restrictOrder e₁ (restrictOrder e₂ π) = restrictOrder (e₁.trans e₂) π :=
  permanentOrder_ext_iff
    (fun u v => by simp [restrictOrder_rank_lt])
    (fun _ => rfl)

private lemma restrictOrder_permanentOrderOfKeys {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) {θ : β → ℝ} (hθ : Function.Injective θ) :
    restrictOrder e (permanentOrderOfKeys θ) = permanentOrderOfKeys (θ ∘ e) :=
  permanentOrder_ext_iff
    (fun u v => by
      rw [restrictOrder_rank_lt, permanentOrderOfKeys_lt_iff_of_injective hθ,
        permanentOrderOfKeys_lt_iff_of_injective (hθ.comp e.injective)]
      rfl)
    (fun _ => rfl)

private def baseEmb (V : Type*) : V ↪ WithPhantom V :=
  ⟨WithPhantom.base, fun _ _ h => by cases h; rfl⟩

private noncomputable def orderProb {W : Type*} [Fintype W] (π : PermanentOrder W) : ℝ :=
  (keyMeasure W).real (permanentOrderOfKeys ⁻¹' {π})

private lemma orderProb_nonneg {W : Type*} [Fintype W] (π : PermanentOrder W) :
    0 ≤ orderProb π :=
  measureReal_nonneg

private lemma integral_keyMeasure_comp_order {W : Type*} [Fintype W] [DecidableEq W]
    (g : PermanentOrder W → ℝ) :
    ∫ θ, g (permanentOrderOfKeys θ) ∂(keyMeasure W) =
      ∑ π : PermanentOrder W, orderProb π * g π := by
  haveI := isProbabilityMeasure_key W
  have hfun : (fun θ : W → ℝ => g (permanentOrderOfKeys θ)) =
      fun θ => ∑ π : PermanentOrder W,
        (permanentOrderOfKeys ⁻¹' {π}).indicator (fun _ => g π) θ := by
    funext θ
    rw [Finset.sum_eq_single (permanentOrderOfKeys θ)]
    · simp
    · intro π _ hne; simp [Set.indicator, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hfun, integral_finset_sum]
  · refine Finset.sum_congr rfl fun π _ => ?_
    have hm : MeasurableSet (permanentOrderOfKeys ⁻¹' ({π} : Set (PermanentOrder W))) :=
      measurable_permanentOrderOfKeys W (measurableSet_singleton π)
    rw [integral_indicator_const _ hm, smul_eq_mul, orderProb]
  · intro π _
    have hm : MeasurableSet (permanentOrderOfKeys ⁻¹' ({π} : Set (PermanentOrder W))) :=
      measurable_permanentOrderOfKeys W (measurableSet_singleton π)
    exact (integrable_const _).indicator hm

private lemma integral_keyMeasureWithPhantom_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (F : (V → ℝ) × ℝ → ℝ) (g : PermanentOrder (WithPhantom V) → ℝ)
    (hFg : ∀ p : (V → ℝ) × ℝ, Function.Injective (extendKeysWithPhantom p.1 p.2) →
      F p = g (extendedPermanentOrder p.1 p.2)) :
    ∫ p, F p ∂(keyMeasureWithPhantom V) =
      ∑ πExt : PermanentOrder (WithPhantom V), orderProb πExt * g πExt := by
  have hmp := measurePreserving_extendKeysWithPhantom V
  have hae : ∀ᵐ p ∂(keyMeasureWithPhantom V),
      Function.Injective (extendKeysWithPhantom p.1 p.2) :=
    hmp.quasiMeasurePreserving.ae (keyMeasure_ae_injective (WithPhantom V))
  have hcongr : ∫ p, F p ∂(keyMeasureWithPhantom V) =
      ∫ p, g (permanentOrderOfKeys (extendKeysWithPhantom p.1 p.2))
        ∂(keyMeasureWithPhantom V) :=
    integral_congr_ae (hae.mono fun p hp => hFg p hp)
  rw [hcongr]
  have hgm : Measurable (fun θ : WithPhantom V → ℝ => g (permanentOrderOfKeys θ)) :=
    Measurable.of_discrete.comp (measurable_permanentOrderOfKeys (WithPhantom V))
  have him : ∫ θ, g (permanentOrderOfKeys θ)
        ∂(Measure.map (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2)
          (keyMeasureWithPhantom V)) =
      ∫ p, g (permanentOrderOfKeys (extendKeysWithPhantom p.1 p.2))
        ∂(keyMeasureWithPhantom V) :=
    integral_map hmp.measurable.aemeasurable hgm.aestronglyMeasurable
  rw [← him, hmp.map_eq]
  exact integral_keyMeasure_comp_order g

private lemma orderProb_restrict_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ↪ β) (π₀ : PermanentOrder α) :
    orderProb π₀ =
      ∑ π ∈ Finset.univ.filter (fun π : PermanentOrder β => restrictOrder e π = π₀),
        orderProb π := by
  let g : PermanentOrder α → ℝ := fun π => if π = π₀ then 1 else 0
  have hmp := measurePreserving_keyMeasure_emb e
  have hg : Measurable g := Measurable.of_discrete
  have hgm : Measurable (fun θ : α → ℝ => g (permanentOrderOfKeys θ)) :=
    hg.comp (measurable_permanentOrderOfKeys α)
  calc orderProb π₀
      = ∑ π : PermanentOrder α, orderProb π * g π := by simp [g]
    _ = ∫ θ₀, g (permanentOrderOfKeys θ₀) ∂(keyMeasure α) :=
        (integral_keyMeasure_comp_order g).symm
    _ = ∫ θ, g (permanentOrderOfKeys (θ ∘ e)) ∂(keyMeasure β) := by
        rw [← hmp.map_eq]
        exact integral_map hmp.measurable.aemeasurable hgm.aestronglyMeasurable
    _ = ∫ θ, g (restrictOrder e (permanentOrderOfKeys θ)) ∂(keyMeasure β) := by
        refine integral_congr_ae ?_
        filter_upwards [keyMeasure_ae_injective β] with θ hθ
        rw [restrictOrder_permanentOrderOfKeys e hθ]
    _ = ∑ π : PermanentOrder β, orderProb π * g (restrictOrder e π) :=
        integral_keyMeasure_comp_order (fun π => g (restrictOrder e π))
    _ = ∑ π ∈ Finset.univ.filter (fun π : PermanentOrder β => restrictOrder e π = π₀),
          orderProb π := by
        simp [g, Finset.sum_filter]

private def extRivalBit {V : Type*} [Fintype V]
    (πExt : PermanentOrder (WithPhantom V)) (A : WithPhantom V) (i : V) : Fin 2 :=
  if πExt.rank A < πExt.rank (.base i) then 1 else 0

private lemma base_order_of_injective {V : Type*} [Fintype V] {p : (V → ℝ) × ℝ}
    (hp : Function.Injective (extendKeysWithPhantom p.1 p.2)) :
    permanentOrderOfKeys p.1 = restrictOrder (baseEmb V) (extendedPermanentOrder p.1 p.2) := by
  rewrite [extendedPermanentOrder, restrictOrder_permanentOrderOfKeys (baseEmb V) hp]
  rfl

private lemma rivalIndicatorWithPhantom_of_injective {V : Type*} [Fintype V]
    {p : (V → ℝ) × ℝ} (hp : Function.Injective (extendKeysWithPhantom p.1 p.2))
    (A : WithPhantom V) (i : V) :
    rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 A i =
      extRivalBit (extendedPermanentOrder p.1 p.2) A i := by
  unfold rivalIndicatorWithPhantom extRivalBit
  have hiff : rivalPrecedes (permanentOrderOfKeys p.1) p.1 p.2 A i ↔
      (extendedPermanentOrder p.1 p.2).rank A < (extendedPermanentOrder p.1 p.2).rank (.base i) := by
    rw [extendedPermanentOrder, permanentOrderOfKeys_lt_iff_of_injective hp]
    cases A with
    | base j =>
      have hp1 : Function.Injective p.1 := fun u v huv => by
        have := hp (show extendKeysWithPhantom p.1 p.2 (.base u) =
          extendKeysWithPhantom p.1 p.2 (.base v) from huv)
        cases this; rfl
      exact permanentOrderOfKeys_lt_iff_of_injective hp1 j i
    | phantom => rfl
  by_cases h : rivalPrecedes (permanentOrderOfKeys p.1) p.1 p.2 A i
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

private lemma lawExpectedGain_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (Z : PermanentOrder V → ℝ → ℝ) (ν : PermanentOrder (WithPhantom V) → Measure ℝ) :
    lawExpectedGain Z ν =
      ∑ πExt : PermanentOrder (WithPhantom V),
        orderProb πExt * ∫ v, Z (restrictOrder (baseEmb V) πExt) (1 - v) ∂(ν πExt) := by
  refine integral_keyMeasureWithPhantom_eq_sum _ _ fun p hp => ?_
  dsimp only
  rw [base_order_of_injective hp]

private lemma lawRivalExpectedCost_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (T : CostTable) (q : ℝ) (i : V)
    (ν : PermanentOrder (WithPhantom V) → Measure ℝ) (A : WithPhantom V) :
    lawRivalExpectedCost T q i ν A =
      ∑ πExt : PermanentOrder (WithPhantom V),
        orderProb πExt *
          ∫ v, T.eval (πExt.keyClass (.base i)) (extRivalBit πExt A i) q v ∂(ν πExt) := by
  refine integral_keyMeasureWithPhantom_eq_sum _ _ fun p hp => ?_
  dsimp only
  rewrite [rivalIndicatorWithPhantom_of_injective hp A i, base_order_of_injective hp]
  rfl

private lemma lawPosteriorExpectedCost_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (T : CostTable) (q : ℝ) (i : V) (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ)
    (ν : PermanentOrder (WithPhantom V) → Measure ℝ) (σ : ℝ) (B : WithPhantom V) :
    lawPosteriorExpectedCost T q i d Z ν σ B =
      ∑ πExt : PermanentOrder (WithPhantom V),
        orderProb πExt *
          ∫ v, posteriorOp (alg1PredMass d (restrictOrder (baseEmb V) πExt) i) (d i)
            (Z (restrictOrder (baseEmb V) πExt)) σ
            (fun u => T.eval (πExt.keyClass (.base i)) (extRivalBit πExt B i)
              (exposureUpdate q (d i) σ) u) v ∂(ν πExt) := by
  refine integral_keyMeasureWithPhantom_eq_sum _ _ fun p hp => ?_
  dsimp only
  rewrite [rivalIndicatorWithPhantom_of_injective hp B i, base_order_of_injective hp]
  rfl

/-! ### 5. Predecessor mass, embedding lift, convex combination, and marked monotonicity -/

private lemma alg1PredMass_eq_predecessorMass {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (π : PermanentOrder V) (i : V) :
    alg1PredMass d π i = predecessorMass d π.precedes i := by
  unfold alg1PredMass predecessorMass PermanentOrder.precedes
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_neg (lt_irrefl _), zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : π.rank j < π.rank i <;> simp [h]

private lemma alg1PredMass_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) (π : PermanentOrder V) (i : V) :
    0 ≤ alg1PredMass d π i ∧ alg1PredMass d π i ≤ 1 - d i := by
  refine ⟨Finset.sum_nonneg fun j _ => by split_ifs; exact hd.1 j; exact le_rfl, ?_⟩
  unfold alg1PredMass
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_neg (lt_irrefl _), zero_add]
  have hle : ∑ j ∈ Finset.univ.erase i, (if π.rank j < π.rank i then d j else 0) ≤
      ∑ j ∈ Finset.univ.erase i, d j :=
    Finset.sum_le_sum fun j _ => by split_ifs; exact le_rfl; exact hd.1 j
  have htot : d i + ∑ j ∈ Finset.univ.erase i, d j = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), hd.2]
  linarith

private lemma alg1PredMass_restrictOrder {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₂] (φ : V₁ ↪ V₂) (d₁ : V₁ → ℝ) (d₂ : V₂ → ℝ)
    (hd_on : ∀ u, d₂ (φ u) = d₁ u) (hd_off : ∀ j, (¬ ∃ u, φ u = j) → d₂ j = 0)
    (π : PermanentOrder V₂) (i₁ : V₁) :
    alg1PredMass d₂ π (φ i₁) = alg1PredMass d₁ (restrictOrder φ π) i₁ := by
  unfold alg1PredMass
  have hsub : ∑ j ∈ (Finset.univ : Finset V₁).image φ,
        (if π.rank j < π.rank (φ i₁) then d₂ j else 0) =
      ∑ j : V₂, (if π.rank j < π.rank (φ i₁) then d₂ j else 0) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    have hnot : ¬ ∃ u, φ u = j := by simpa [Finset.mem_image] using hj
    simp [hd_off j hnot]
  rw [← hsub, Finset.sum_image (fun a _ b _ h => φ.injective h)]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [hd_on u, restrictOrder_rank_lt]

private lemma meshTestPasses_of_embedding {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (T : CostTable) (φ : V₁ ↪ V₂) (i₁ : V₁) (i₂ : V₂) (hφi : φ i₁ = i₂)
    (d₁ : V₁ → ℝ) (d₂ : V₂ → ℝ)
    (hd_on : ∀ u, d₂ (φ u) = d₁ u) (hd_off : ∀ j, (¬ ∃ u, φ u = j) → d₂ j = 0)
    (Z₁ : PermanentOrder V₁ → ℝ → ℝ) (b s σ : ℝ) (hbs : 0 ≤ b + s)
    (hpass : meshTestPasses T i₁ d₁ Z₁ b s σ) :
    meshTestPasses T i₂ d₂ (fun π => Z₁ (restrictOrder φ π)) b s σ := by
  intro q hq X hX ν hν B hB
  have hBne : B ≠ .base i₂ := (Finset.mem_erase.mp hB).1
  have hex_ψ : ∃ (ψ : WithPhantom V₁ ↪ WithPhantom V₂) (B₁ : WithPhantom V₁),
      (∀ u : V₁, ψ (.base u) = .base (φ u)) ∧ B₁ ∈ rivalsOf i₁ ∧ ψ B₁ = B := by
    by_cases hmem : ∃ u : V₁, B = .base (φ u)
    · rcases hmem with ⟨u₀, rfl⟩
      let f : WithPhantom V₁ → WithPhantom V₂
        | .base u => .base (φ u)
        | .phantom => .phantom
      have hf : Function.Injective f := by
        intro x y hxy
        cases x with
        | base u =>
          cases y with
          | base v =>
            simp only [f, WithPhantom.base.injEq] at hxy
            exact congrArg WithPhantom.base (φ.injective hxy)
          | phantom => cases hxy
        | phantom =>
          cases y with
          | base v => cases hxy
          | phantom => rfl
      have hu₀ : WithPhantom.base u₀ ∈ rivalsOf i₁ := by
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro heq
        cases heq
        exact hBne (by rw [hφi])
      exact ⟨⟨f, hf⟩, .base u₀, fun _ => rfl, hu₀, rfl⟩
    · let f : WithPhantom V₁ → WithPhantom V₂
        | .base u => .base (φ u)
        | .phantom => B
      have hf : Function.Injective f := by
        intro x y hxy
        cases x with
        | base u =>
          cases y with
          | base v =>
            simp only [f, WithPhantom.base.injEq] at hxy
            exact congrArg WithPhantom.base (φ.injective hxy)
          | phantom => exact absurd hxy.symm (fun h => hmem ⟨u, h⟩)
        | phantom =>
          cases y with
          | base v => exact absurd hxy (fun h => hmem ⟨v, h⟩)
          | phantom => rfl
      have hph : (WithPhantom.phantom : WithPhantom V₁) ∈ rivalsOf i₁ :=
        Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩
      exact ⟨⟨f, hf⟩, .phantom, fun _ => rfl, hph, rfl⟩
  rcases hex_ψ with ⟨ψ, B₁, hψbase, hB₁, hψB₁⟩
  let fiber (π₁ : PermanentOrder (WithPhantom V₁)) : Finset (PermanentOrder (WithPhantom V₂)) :=
    Finset.univ.filter fun π₂ => restrictOrder ψ π₂ = π₁
  let π₀ : PermanentOrder (WithPhantom V₂) := Classical.arbitrary _
  let ν₁ : PermanentOrder (WithPhantom V₁) → Measure ℝ := fun π₁ =>
    if orderProb π₁ = 0 then ν π₀
    else ∑ π₂ ∈ fiber π₁, ENNReal.ofReal (orderProb π₂ / orderProb π₁) • ν π₂
  have hν₁ : ∀ π₁, IsMeshLawFor q X (ν₁ π₁) := by
    intro π₁
    dsimp only [ν₁]
    split_ifs with h0
    · exact hν π₀
    · have hpos : 0 < orderProb π₁ := lt_of_le_of_ne (orderProb_nonneg π₁) (Ne.symm h0)
      refine isMeshLawFor_convex_comb (fiber π₁) (fun π₂ => orderProb π₂ / orderProb π₁) ν
        (fun π₂ _ => div_nonneg (orderProb_nonneg π₂) hpos.le) ?_ (fun π₂ _ => hν π₂)
      dsimp only [fiber]
      rw [← Finset.sum_div, ← orderProb_restrict_eq_sum ψ π₁, div_self h0]
  have havg : ∀ g : PermanentOrder (WithPhantom V₁) → ℝ → ℝ,
      ∑ π₁ : PermanentOrder (WithPhantom V₁), orderProb π₁ * ∫ v, g π₁ v ∂(ν₁ π₁) =
        ∑ π₂ : PermanentOrder (WithPhantom V₂),
          orderProb π₂ * ∫ v, g (restrictOrder ψ π₂) v ∂(ν π₂) := by
    intro g
    have hterm : ∀ π₁ : PermanentOrder (WithPhantom V₁),
        orderProb π₁ * ∫ v, g π₁ v ∂(ν₁ π₁) =
          ∑ π₂ ∈ fiber π₁, orderProb π₂ * ∫ v, g (restrictOrder ψ π₂) v ∂(ν π₂) := by
      intro π₁
      by_cases h0 : orderProb π₁ = 0
      · rw [h0, zero_mul]
        have hsum0 : ∑ π₂ ∈ fiber π₁, orderProb π₂ = 0 := by
          dsimp only [fiber]
          rw [← orderProb_restrict_eq_sum ψ π₁, h0]
        symm
        refine Finset.sum_eq_zero fun π₂ hπ₂ => ?_
        have hp0 : orderProb π₂ = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun π _ => orderProb_nonneg π)).mp hsum0 π₂ hπ₂
        rw [hp0, zero_mul]
      · have hpos : 0 < orderProb π₁ := lt_of_le_of_ne (orderProb_nonneg π₁) (Ne.symm h0)
        have hsum1 : ∑ π₂ ∈ fiber π₁, orderProb π₂ / orderProb π₁ = 1 := by
          dsimp only [fiber]
          rw [← Finset.sum_div, ← orderProb_restrict_eq_sum ψ π₁, div_self h0]
        simp only [ν₁, if_neg h0]
        rw [integral_convex_comb_isMeshLaw (fiber π₁) _ ν
          (fun π₂ _ => div_nonneg (orderProb_nonneg π₂) hpos.le) hsum1 (fun π₂ _ => (hν π₂).1),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun π₂ hπ₂ => ?_
        have hres : restrictOrder ψ π₂ = π₁ := (Finset.mem_filter.mp hπ₂).2
        rw [hres, ← mul_assoc, mul_div_cancel₀ _ h0]
    simp_rw [hterm]
    have hmap : ∀ π₂ ∈ (Finset.univ : Finset (PermanentOrder (WithPhantom V₂))),
        restrictOrder ψ π₂ ∈ (Finset.univ : Finset (PermanentOrder (WithPhantom V₁))) :=
      fun _ _ => Finset.mem_univ _
    exact Finset.sum_fiberwise_of_maps_to hmap
      (fun π₂ => orderProb π₂ * ∫ v, g (restrictOrder ψ π₂) v ∂(ν π₂))
  have hbase_comm : ∀ π₂ : PermanentOrder (WithPhantom V₂),
      restrictOrder (baseEmb V₁) (restrictOrder ψ π₂) =
        restrictOrder φ (restrictOrder (baseEmb V₂) π₂) := by
    intro π₂
    rw [restrictOrder_comp, restrictOrder_comp]
    congr 1
    ext u
    exact hψbase u
  have hbit : ∀ (π₂ : PermanentOrder (WithPhantom V₂)) (A₁ : WithPhantom V₁),
      extRivalBit (restrictOrder ψ π₂) A₁ i₁ = extRivalBit π₂ (ψ A₁) i₂ := by
    intro π₂ A₁
    unfold extRivalBit
    simp [restrictOrder_rank_lt, hψbase i₁, hφi]
  have hcls : ∀ π₂ : PermanentOrder (WithPhantom V₂),
      (restrictOrder ψ π₂).keyClass (.base i₁) = π₂.keyClass (.base i₂) := by
    intro π₂
    rw [restrictOrder_keyClass, hψbase i₁, hφi]
  have hdi : d₁ i₁ = d₂ i₂ := by rw [← hφi, hd_on i₁]
  have hgain : lawExpectedGain Z₁ ν₁ =
      lawExpectedGain (fun π => Z₁ (restrictOrder φ π)) ν := by
    rw [lawExpectedGain_eq_sum, lawExpectedGain_eq_sum,
      havg (fun π₁ v => Z₁ (restrictOrder (baseEmb V₁) π₁) (1 - v))]
    refine Finset.sum_congr rfl fun π₂ _ => ?_
    rw [hbase_comm π₂]
  have hold : ∀ A₁ : WithPhantom V₁,
      lawRivalExpectedCost T q i₁ ν₁ A₁ = lawRivalExpectedCost T q i₂ ν (ψ A₁) := by
    intro A₁
    rw [lawRivalExpectedCost_eq_sum, lawRivalExpectedCost_eq_sum,
      havg (fun π₁ v => T.eval (π₁.keyClass (.base i₁)) (extRivalBit π₁ A₁ i₁) q v)]
    refine Finset.sum_congr rfl fun π₂ _ => ?_
    simp_rw [hcls π₂, hbit π₂ A₁]
  have hpost : lawPosteriorExpectedCost T q i₁ d₁ Z₁ ν₁ σ B₁ =
      lawPosteriorExpectedCost T q i₂ d₂ (fun π => Z₁ (restrictOrder φ π)) ν σ B := by
    rw [lawPosteriorExpectedCost_eq_sum, lawPosteriorExpectedCost_eq_sum,
      havg (fun π₁ v => posteriorOp (alg1PredMass d₁ (restrictOrder (baseEmb V₁) π₁) i₁) (d₁ i₁)
        (Z₁ (restrictOrder (baseEmb V₁) π₁)) σ
        (fun u => T.eval (π₁.keyClass (.base i₁)) (extRivalBit π₁ B₁ i₁)
          (exposureUpdate q (d₁ i₁) σ) u) v)]
    refine Finset.sum_congr rfl fun π₂ _ => ?_
    have hpm : alg1PredMass d₁ (restrictOrder (baseEmb V₁) (restrictOrder ψ π₂)) i₁ =
        alg1PredMass d₂ (restrictOrder (baseEmb V₂) π₂) i₂ := by
      rw [hbase_comm π₂, ← hφi, alg1PredMass_restrictOrder φ d₁ d₂ hd_on hd_off]
    simp_rw [hpm, hbase_comm π₂, hdi, hcls π₂, hbit π₂ B₁, hψB₁]
  have hsup :
      (rivalsOf i₁).sup'
        ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
        (fun A₁ => lawRivalExpectedCost T q i₁ ν₁ A₁) ≤
      (rivalsOf i₂).sup'
        ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
        (fun A₂ => lawRivalExpectedCost T q i₂ ν A₂) := by
    refine Finset.sup'_le _ _ fun A₁ hA₁ => ?_
    rw [hold A₁]
    refine Finset.le_sup' (f := fun A₂ => lawRivalExpectedCost T q i₂ ν A₂) ?_
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    have h1 : ψ A₁ = ψ (.base i₁) := by rw [heq, hψbase i₁, hφi]
    exact (Finset.mem_erase.mp hA₁).1 (ψ.injective h1)
  have h0 := hpass q hq X hX ν₁ hν₁ B₁ hB₁
  unfold lawTestValueWithGamma testValueFromExpWithGamma at h0 ⊢
  dsimp only at h0 ⊢
  rw [hdi, hgain, hpost] at h0
  have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hsup (T.evalBaseline q * X)) hbs
  linarith

private lemma meshTestPasses_convex_comb {V ι : Type*}
    [Fintype V] [DecidableEq V] [Fintype ι]
    {T : CostTable} (hT : T.Valid)
    (lam : ι → ℝ) (hlam : ∀ c, 0 ≤ lam c) (hsum : ∑ c, lam c = 1)
    (d : V → ℝ) (dc : ι → V → ℝ) (i : V) (hdi0 : 0 ≤ d i)
    (hdc : ∀ c, dc c ∈ stdSimplex ℝ V)
    (hdci : ∀ c, dc c i = d i)
    (hdsum : ∀ j, ∑ c, lam c * dc c j = d j)
    (Zc : ι → PermanentOrder V → ℝ → ℝ)
    (hZ : ∀ c π v, v ∈ meshPoints →
      d i * (1 - v) ≤ Zc c π (1 - v) ∧ Zc c π (1 - v) ≤ d i ∧
        Zc c π (1 - v) ≤ (alg1PredMass (dc c) π i + d i) * (1 - v))
    (b s σ : ℝ) (hs : 0 ≤ s) (hσ : σ ∈ Set.Icc (0 : ℝ) 1)
    (hpass : ∀ c, meshTestPasses T i (dc c) (Zc c) b s σ) :
    meshTestPasses T i d (fun π r => ∑ c, lam c * Zc c π r) b s σ := by
  intro q hq X hX ν hν B hB
  have hpm_sum : ∀ π : PermanentOrder V,
      ∑ c, lam c * alg1PredMass (dc c) π i = alg1PredMass d π i := by
    intro π
    unfold alg1PredMass
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : π.rank j < π.rank i
    · simp [h, hdsum j]
    · simp [h]
  have hgain : lawExpectedGain (fun π r => ∑ c, lam c * Zc c π r) ν =
      ∑ c, lam c * lawExpectedGain (Zc c) ν := by
    simp only [lawExpectedGain_eq_sum]
    calc ∑ πExt : PermanentOrder (WithPhantom V), orderProb πExt *
            ∫ v, (∑ c, lam c * Zc c (restrictOrder (baseEmb V) πExt) (1 - v)) ∂(ν πExt)
        = ∑ πExt : PermanentOrder (WithPhantom V), ∑ c, lam c * (orderProb πExt *
            ∫ v, Zc c (restrictOrder (baseEmb V) πExt) (1 - v) ∂(ν πExt)) := by
          refine Finset.sum_congr rfl fun πExt _ => ?_
          simp only [integral_eq_sum_of_isMeshLaw (hν πExt).1, Finset.mul_sum]
          conv_lhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ c, ∑ πExt : PermanentOrder (WithPhantom V), lam c * (orderProb πExt *
            ∫ v, Zc c (restrictOrder (baseEmb V) πExt) (1 - v) ∂(ν πExt)) := Finset.sum_comm
      _ = ∑ c, lam c * ∑ πExt : PermanentOrder (WithPhantom V), orderProb πExt *
            ∫ v, Zc c (restrictOrder (baseEmb V) πExt) (1 - v) ∂(ν πExt) :=
          Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
  have hqNew : exposureUpdate q (d i) σ ∈ Set.Icc (0 : ℝ) maxExposure :=
    exposureUpdate_mem_Icc hq hdi0 hσ.1
  have hpost : lawPosteriorExpectedCost T q i d (fun π r => ∑ c, lam c * Zc c π r) ν σ B ≤
      ∑ c, lam c * lawPosteriorExpectedCost T q i (dc c) (Zc c) ν σ B := by
    simp only [lawPosteriorExpectedCost_eq_sum, hdci]
    calc ∑ πExt : PermanentOrder (WithPhantom V), orderProb πExt *
            ∫ v, posteriorOp (alg1PredMass d (restrictOrder (baseEmb V) πExt) i) (d i)
              (fun r => ∑ c, lam c * Zc c (restrictOrder (baseEmb V) πExt) r) σ
              (fun u => T.eval (πExt.keyClass (.base i)) (extRivalBit πExt B i)
                (exposureUpdate q (d i) σ) u) v ∂(ν πExt)
        ≤ ∑ πExt : PermanentOrder (WithPhantom V), ∑ c, lam c * (orderProb πExt *
            ∫ v, posteriorOp (alg1PredMass (dc c) (restrictOrder (baseEmb V) πExt) i) (d i)
              (Zc c (restrictOrder (baseEmb V) πExt)) σ
              (fun u => T.eval (πExt.keyClass (.base i)) (extRivalBit πExt B i)
                (exposureUpdate q (d i) σ) u) v ∂(ν πExt)) := by
          refine Finset.sum_le_sum fun πExt _ => ?_
          simp only [integral_eq_sum_of_isMeshLaw (hν πExt).1, Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun v hv => ?_
          have hvm : v ∈ meshPoints := mem_meshFinset_iff.mp hv
          have hvI : v ∈ Set.Icc (0 : ℝ) 1 := meshPoints_subset_Icc hvm
          let π := restrictOrder (baseEmb V) πExt
          let G := fun u => T.eval (πExt.keyClass (.base i)) (extRivalBit πExt B i)
            (exposureUpdate q (d i) σ) u
          have hGconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) G :=
            (hT.2.2 (πExt.keyClass (.base i)) (extRivalBit πExt B i) _ hqNew).2.1
          have hle : posteriorOp (alg1PredMass d π i) (d i) (fun r => ∑ c, lam c * Zc c π r) σ G v ≤
              ∑ c, lam c * posteriorOp (alg1PredMass (dc c) π i) (d i) (Zc c π) σ G v := by
            rw [← hpm_sum π]
            exact posteriorOp_convex_comb hGconv hdi0 hσ hvI lam
              (fun c => alg1PredMass (dc c) π i) (fun c => Zc c π) hlam hsum
              (fun c => by simpa [hdci c] using alg1PredMass_bounds (hdc c) π i)
              (fun c => hZ c π v hvm)
          calc orderProb πExt * ((ν πExt).real {v} *
                  posteriorOp (alg1PredMass d π i) (d i) (fun r => ∑ c, lam c * Zc c π r) σ G v)
              ≤ orderProb πExt * ((ν πExt).real {v} *
                  ∑ c, lam c * posteriorOp (alg1PredMass (dc c) π i) (d i) (Zc c π) σ G v) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hle measureReal_nonneg) (orderProb_nonneg πExt)
            _ = ∑ c, lam c * (orderProb πExt * ((ν πExt).real {v} *
                  posteriorOp (alg1PredMass (dc c) π i) (d i) (Zc c π) σ G v)) := by
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ c, ∑ πExt : PermanentOrder (WithPhantom V), lam c * (orderProb πExt *
            ∫ v, posteriorOp (alg1PredMass (dc c) (restrictOrder (baseEmb V) πExt) i) (d i)
              (Zc c (restrictOrder (baseEmb V) πExt)) σ
              (fun u => T.eval (πExt.keyClass (.base i)) (extRivalBit πExt B i)
                (exposureUpdate q (d i) σ) u) v ∂(ν πExt)) := Finset.sum_comm
      _ = ∑ c, lam c * ∑ πExt : PermanentOrder (WithPhantom V), orderProb πExt *
            ∫ v, posteriorOp (alg1PredMass (dc c) (restrictOrder (baseEmb V) πExt) i) (d i)
              (Zc c (restrictOrder (baseEmb V) πExt)) σ
              (fun u => T.eval (πExt.keyClass (.base i)) (extRivalBit πExt B i)
                (exposureUpdate q (d i) σ) u) v ∂(ν πExt) :=
          Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
  have hcomb : 0 ≤ ∑ c, lam c *
      lawTestValueWithGamma targetGamma T i (dc c) (Zc c) q X ν b s σ B :=
    Finset.sum_nonneg fun c _ => mul_nonneg (hlam c) (hpass c q hq X hX ν hν B hB)
  unfold lawTestValueWithGamma testValueFromExpWithGamma at hcomb ⊢
  dsimp only at hcomb ⊢
  simp_rw [hdci] at hcomb
  set oldTerm := (b + s) * ((rivalsOf i).sup'
    ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
    (fun A => lawRivalExpectedCost T q i ν A) - T.evalBaseline q * X)
  set baseNew := T.evalBaseline (exposureUpdate q (d i) σ) * indepCoverageUpdate X (d i) σ
  have hexp : ∑ c, lam c * (σ * (lawExpectedGain (Zc c) ν - targetGamma * b) + oldTerm -
        s * (lawPosteriorExpectedCost T q i (dc c) (Zc c) ν σ B - baseNew)) =
      σ * ((∑ c, lam c * lawExpectedGain (Zc c) ν) - targetGamma * b) + oldTerm -
        s * ((∑ c, lam c * lawPosteriorExpectedCost T q i (dc c) (Zc c) ν σ B) - baseNew) := by
    calc _ = ∑ c, (σ * (lam c * lawExpectedGain (Zc c) ν) -
            s * (lam c * lawPosteriorExpectedCost T q i (dc c) (Zc c) ν σ B) +
            lam c * (oldTerm - σ * (targetGamma * b) + s * baseNew)) :=
          Finset.sum_congr rfl fun c _ => by ring
      _ = σ * (∑ c, lam c * lawExpectedGain (Zc c) ν) -
            s * (∑ c, lam c * lawPosteriorExpectedCost T q i (dc c) (Zc c) ν σ B) +
            (oldTerm - σ * (targetGamma * b) + s * baseNew) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, hsum, one_mul]
      _ = _ := by ring
  have hcomb' : 0 ≤ σ * ((∑ c, lam c * lawExpectedGain (Zc c) ν) - targetGamma * b) + oldTerm -
      s * ((∑ c, lam c * lawPosteriorExpectedCost T q i (dc c) (Zc c) ν σ B) - baseNew) :=
    le_trans hcomb (le_of_eq hexp)
  have hmul := mul_le_mul_of_nonneg_left hpost hs
  rw [hgain]
  linarith

private lemma meshTestPasses_marked_mono {V : Type*} [Fintype V] [DecidableEq V]
    {T : CostTable} (hT : T.Valid)
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) (i : V)
    (Z₁ Z₂ : PermanentOrder V → ℝ → ℝ)
    (hZ : ∀ π v, v ∈ meshPoints →
      d i * (1 - v) ≤ Z₁ π (1 - v) ∧ Z₁ π (1 - v) ≤ Z₂ π (1 - v) ∧
        Z₂ π (1 - v) ≤ (alg1PredMass d π i + d i) * (1 - v))
    (b s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hpass : meshTestPasses T i d Z₁ b s 1) :
    meshTestPasses T i d Z₂ b s 1 := by
  intro q hq X hX ν hν B hB
  have hqNew : exposureUpdate q (d i) 1 ∈ Set.Icc (0 : ℝ) maxExposure :=
    exposureUpdate_mem_Icc hq (hd.1 i) zero_le_one
  have hdiff : lawExpectedGain Z₁ ν - s * lawPosteriorExpectedCost T q i d Z₁ ν 1 B ≤
      lawExpectedGain Z₂ ν - s * lawPosteriorExpectedCost T q i d Z₂ ν 1 B := by
    simp only [lawExpectedGain_eq_sum, lawPosteriorExpectedCost_eq_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun πExt _ => ?_
    simp only [integral_eq_sum_of_isMeshLaw (hν πExt).1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    have hvm := mem_meshFinset_iff.mp hv
    have hvI := meshPoints_subset_Icc hvm
    let π := restrictOrder (baseEmb V) πExt
    have hGslope := fun u u' hu huu' hu' =>
      ((hT.2.2 (πExt.keyClass (.base i)) (extRivalBit πExt B i) _ hqNew).2.2 u u' hu huu' hu').2
    have ⟨hz1, hz12, hz2⟩ := hZ π v hvm
    have hpt := marked_gain_sub_posteriorOp_mono hGslope
      (alg1PredMass_bounds hd π i).1 hvI hs0 hs1 hz1 hz12 hz2
    have hrew1 : ∀ g p : ℝ,
        orderProb πExt * ((ν πExt).real {v} * g) - s * (orderProb πExt * ((ν πExt).real {v} * p)) =
          (orderProb πExt * (ν πExt).real {v}) * (g - s * p) := fun _ _ => by ring
    rw [hrew1, hrew1]
    exact mul_le_mul_of_nonneg_left hpt (mul_nonneg (orderProb_nonneg πExt) measureReal_nonneg)
  have h0 := hpass q hq X hX ν hν B hB
  unfold lawTestValueWithGamma testValueFromExpWithGamma at h0 ⊢
  dsimp only at h0 ⊢
  linarith

/-! ### 6. Majorization, zero-filtering, and convex hull of permutations -/

private lemma sortDesc_antitone {k : ℕ} (v : Fin k → ℝ) : Antitone (sortDesc v) := by
  intro a b hab
  exact OrderDual.toDual_le_toDual.mp (Tuple.monotone_sort (OrderDual.toDual ∘ v) hab)

private lemma multiset_ofFn_eq_map_univ {k : ℕ} (v : Fin k → ℝ) :
    (List.ofFn v : Multiset ℝ) = (Finset.univ : Finset (Fin k)).val.map v := by
  rewrite [List.ofFn_eq_map]
  rfl

private lemma multiset_ofFn_comp_perm {k : ℕ} (v : Fin k → ℝ) (σ : Equiv.Perm (Fin k)) :
    (List.ofFn (v ∘ σ) : Multiset ℝ) = (List.ofFn v : Multiset ℝ) := by
  rw [multiset_ofFn_eq_map_univ, multiset_ofFn_eq_map_univ, ← Multiset.map_map]
  congr 1
  have h : (Finset.univ : Finset (Fin k)).map σ.toEmbedding = Finset.univ := by
    ext x; simp
  exact congrArg Finset.val h

private lemma multiset_ofFn_sortDesc {k : ℕ} (v : Fin k → ℝ) :
    (List.ofFn (sortDesc v) : Multiset ℝ) = (List.ofFn v : Multiset ℝ) :=
  multiset_ofFn_comp_perm v _

private lemma eq_of_antitone_of_multiset_eq {k : ℕ} {u v : Fin k → ℝ}
    (hu : Antitone u) (hv : Antitone v)
    (hm : (List.ofFn u : Multiset ℝ) = (List.ofFn v : Multiset ℝ)) : u = v := by
  have hperm : (List.ofFn u).Perm (List.ofFn v) := Multiset.coe_eq_coe.mp hm
  have hpu : (List.ofFn u).Pairwise (fun x y : ℝ => y ≤ x) :=
    List.pairwise_ofFn.mpr fun _ _ hij => hu hij.le
  have hpv : (List.ofFn v).Pairwise (fun x y : ℝ => y ≤ x) :=
    List.pairwise_ofFn.mpr fun _ _ hij => hv hij.le
  have heq : List.ofFn u = List.ofFn v :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hpu hpv hperm
  exact List.ofFn_injective heq

private lemma ofFn_padZeros {m k : ℕ} (hmk : m ≤ k) (v : Fin m → ℝ) :
    List.ofFn (padZeros k v) = List.ofFn v ++ List.replicate (k - m) 0 := by
  apply List.ext_getElem
  · simp [Nat.add_sub_of_le hmk]
  · intro j hj1 hj2
    simp only [List.getElem_ofFn, padZeros]
    by_cases hjm : j < m
    · rw [dif_pos hjm, List.getElem_append_left (by simpa using hjm), List.getElem_ofFn]
    · rw [dif_neg hjm, List.getElem_append_right (by simpa using Nat.le_of_not_lt hjm),
        List.getElem_replicate]

private lemma padZeros_self {m : ℕ} (v : Fin m → ℝ) : padZeros m v = v := by
  funext j; simp [padZeros, j.isLt]

private lemma padZeros_padZeros {l m k : ℕ} (hlm : l ≤ m) (v : Fin l → ℝ) :
    padZeros k (padZeros m v) = padZeros k v := by
  funext j
  simp only [padZeros]
  by_cases hjl : (j : ℕ) < l
  · simp [hjl, lt_of_lt_of_le hjl hlm]
  · by_cases hjm : (j : ℕ) < m <;> simp [hjl, hjm]

private lemma padZeros_antitone {m k : ℕ} {v : Fin m → ℝ}
    (hv : Antitone v) (hv0 : ∀ j, 0 ≤ v j) : Antitone (padZeros k v) := by
  intro a b hab
  have hab' : (a : ℕ) ≤ (b : ℕ) := Fin.le_def.mp hab
  simp only [padZeros]
  split_ifs with hb ha ha
  · exact hv (Fin.mk_le_mk.mpr hab')
  · exact absurd (lt_of_le_of_lt hab' hb) ha
  · exact hv0 _
  · exact le_rfl

private lemma sortDesc_padZeros {m k : ℕ} (hmk : m ≤ k) {v : Fin m → ℝ}
    (hv0 : ∀ j, 0 ≤ v j) :
    sortDesc (padZeros k v) = padZeros k (sortDesc v) := by
  refine eq_of_antitone_of_multiset_eq (sortDesc_antitone _)
    (padZeros_antitone (sortDesc_antitone v) (fun j => hv0 _)) ?_
  calc (List.ofFn (sortDesc (padZeros k v)) : Multiset ℝ)
      = (List.ofFn (padZeros k v) : Multiset ℝ) := multiset_ofFn_sortDesc _
    _ = (List.ofFn v : Multiset ℝ) + (List.replicate (k - m) (0 : ℝ) : Multiset ℝ) := by
        rw [ofFn_padZeros hmk, ← Multiset.coe_add]
    _ = (List.ofFn (sortDesc v) : Multiset ℝ) +
          (List.replicate (k - m) (0 : ℝ) : Multiset ℝ) := by
        rw [multiset_ofFn_sortDesc]
    _ = (List.ofFn (padZeros k (sortDesc v)) : Multiset ℝ) := by
        rw [ofFn_padZeros hmk, ← Multiset.coe_add]

private lemma sum_padZeros {m k : ℕ} (hmk : m ≤ k) (v : Fin m → ℝ) :
    ∑ j : Fin k, padZeros k v j = ∑ j : Fin m, v j := by
  symm
  calc ∑ j : Fin m, v j
      = ∑ j : Fin m, padZeros k v (Fin.castLEEmb hmk j) :=
        Finset.sum_congr rfl fun j _ => by simp [padZeros]
    _ = ∑ j ∈ Finset.univ.map (Fin.castLEEmb hmk), padZeros k v j := (Finset.sum_map _ _ _).symm
    _ = ∑ j : Fin k, padZeros k v j := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        have hnot : ¬ ((j : ℕ) < m) := fun hlt =>
          hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [padZeros, hnot]

private lemma prefixSum_padZeros {m k : ℕ} (hmk : m ≤ k) (v : Fin m → ℝ)
    {p : ℕ} (hp : p ≤ m) :
    prefixSum (padZeros k v) p = prefixSum v p := by
  unfold prefixSum
  rw [← sum_padZeros hmk (fun j : Fin m => if (j : ℕ) < p then v j else 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [padZeros]
  by_cases hjm : (j : ℕ) < m
  · simp [dif_pos hjm]
  · have hjp : ¬ ((j : ℕ) < p) := fun h => hjm (lt_of_lt_of_le h hp)
    simp [dif_neg hjm, if_neg hjp]

private lemma filter_pos_props (l : List ℝ) (p : ℝ → Bool)
    (hp : ∀ x, p x = true ↔ 0 < x) (hl : ∀ x ∈ l, 0 ≤ x) :
    (l.filter p).length ≤ l.length ∧
      (l.filter p).sum = l.sum ∧
      (l : Multiset ℝ) = (l.filter p : Multiset ℝ) +
        Multiset.replicate (l.length - (l.filter p).length) 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx0 : 0 ≤ x := hl x (by simp)
    have hxs : ∀ y ∈ xs, 0 ≤ y := fun y hy => hl y (by simp [hy])
    rcases ih hxs with ⟨hlen, hsum, hms⟩
    cases hpx : p x with
    | true =>
      rw [List.filter_cons_of_pos hpx]
      refine ⟨by simp only [List.length_cons]; omega, by simp only [List.sum_cons, hsum], ?_⟩
      simp only [List.length_cons, Nat.add_sub_add_right, ← Multiset.cons_coe, Multiset.cons_add]
      rw [hms]
    | false =>
      have hnot : ¬ 0 < x := fun h => by simp [(hp x).mpr h] at hpx
      have hx_eq : x = 0 := le_antisymm (not_lt.mp hnot) hx0
      rw [List.filter_cons_of_neg (by simp [hpx])]
      refine ⟨by simp only [List.length_cons]; omega,
        by simp only [List.sum_cons, hx_eq, zero_add, hsum], ?_⟩
      have hsub : (x :: xs).length - (xs.filter p).length =
          (xs.length - (xs.filter p).length) + 1 := by
        simp only [List.length_cons]; omega
      rw [hsub, Multiset.replicate_succ, hx_eq, ← Multiset.cons_coe, hms, Multiset.add_cons]

private lemma filter_pos_majorizes {m : ℕ} (a : Fin m → ℝ) (rStar rPos : List ℝ)
    (p : ℝ → Bool) (hrPos : rPos = rStar.filter p)
    (hp : ∀ x, p x = true ↔ 0 < x)
    (hr0 : ∀ x ∈ rStar, 0 ≤ x)
    (hmaj : Majorizes (fun j : Fin rStar.length => rStar[j]) a) :
    rPos.length ≤ m ∧
      Majorizes (fun j : Fin rPos.length => rPos[j]) a := by
  subst hrPos
  set rPos := rStar.filter p
  set l := rPos.length
  let bFull : Fin rStar.length → ℝ := fun j => rStar[j.val]'j.isLt
  let bPos : Fin l → ℝ := fun j => rPos[j.val]'j.isLt
  have hbPos_pos : ∀ j : Fin l, 0 < bPos j := fun j => by
    have hm : rPos[j.val]'j.isLt ∈ rStar.filter p := List.getElem_mem j.isLt
    exact (hp _).mp (List.mem_filter.mp hm).2
  have hbPos_nonneg : ∀ j : Fin l, 0 ≤ bPos j := fun j => (hbPos_pos j).le
  rcases filter_pos_props rStar p hp hr0 with ⟨hl_le_r, hsum_r, hms_r⟩
  change l ≤ rStar.length at hl_le_r
  change rPos.sum = rStar.sum at hsum_r
  change (rStar : Multiset ℝ) = (rPos : Multiset ℝ) + Multiset.replicate (rStar.length - l) 0
    at hms_r
  have hofFn_full : List.ofFn bFull = rStar :=
    List.ext_getElem (by simp) (fun j _ _ => by simp [bFull])
  have hofFn_pos : List.ofFn bPos = rPos :=
    List.ext_getElem (by simp [l]) (fun j _ _ => by simp [bPos])
  have hsum_bPos : ∑ j : Fin l, bPos j = ∑ j : Fin rStar.length, bFull j := by
    have hs1 : (List.ofFn bPos).sum = ∑ j : Fin l, bPos j := List.sum_ofFn
    have hs2 : (List.ofFn bFull).sum = ∑ j : Fin rStar.length, bFull j := List.sum_ofFn
    rw [← hs1, ← hs2, hofFn_pos, hofFn_full, hsum_r]
  have hsum_ab : ∑ j : Fin m, a j = ∑ j : Fin l, bPos j := hmaj.2.2.1.trans hsum_bPos.symm
  set k := max m rStar.length
  have hmk : m ≤ k := le_max_left _ _
  have hrk : rStar.length ≤ k := le_max_right _ _
  have hlk : l ≤ k := hl_le_r.trans hrk
  have hsort_b : sortDesc (padZeros k bFull) = padZeros k (sortDesc bPos) := by
    rw [← sortDesc_padZeros hlk hbPos_nonneg]
    refine eq_of_antitone_of_multiset_eq (sortDesc_antitone _) (sortDesc_antitone _) ?_
    rw [multiset_ofFn_sortDesc, multiset_ofFn_sortDesc,
      ofFn_padZeros hrk, ofFn_padZeros hlk, hofFn_full, hofFn_pos,
      ← Multiset.coe_add, ← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate,
      hms_r, add_assoc, ← Multiset.replicate_add,
      show rStar.length - l + (k - rStar.length) = k - l by omega]
  have hsort_a : sortDesc (padZeros k a) = padZeros k (sortDesc a) :=
    sortDesc_padZeros hmk hmaj.1
  have hlm : l ≤ m := by
    by_contra hlt
    have hml : m < l := Nat.lt_of_not_ge hlt
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have h0 : ∑ j : Fin l, bPos j = 0 := by simpa using hsum_ab.symm
      have hpos0 : bPos ⟨0, hml⟩ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hbPos_nonneg j).mp h0 _ (Finset.mem_univ _)
      linarith [hbPos_pos ⟨0, hml⟩]
    · have hpref := hmaj.2.2.2 m hmpos hmk
      change prefixSum (sortDesc (padZeros k a)) m ≤ prefixSum (sortDesc (padZeros k bFull)) m
        at hpref
      rw [hsort_a, hsort_b, prefixSum_padZeros hmk _ le_rfl,
        prefixSum_padZeros hlk _ hml.le] at hpref
      have hpa : prefixSum (sortDesc a) m = ∑ j : Fin m, a j := by
        unfold prefixSum
        have : ∑ j : Fin m, (if (j : ℕ) < m then sortDesc a j else 0) = ∑ j : Fin m, sortDesc a j :=
          Finset.sum_congr rfl fun j _ => if_pos j.isLt
        rw [this]
        exact Equiv.sum_comp (Tuple.sort (OrderDual.toDual ∘ a)) a
      have hsb : ∑ j : Fin l, sortDesc bPos j = ∑ j : Fin l, bPos j :=
        Equiv.sum_comp (Tuple.sort (OrderDual.toDual ∘ bPos)) bPos
      have hsplit : ∑ j : Fin l, sortDesc bPos j =
          prefixSum (sortDesc bPos) m +
            ∑ j : Fin l, (if (j : ℕ) < m then 0 else sortDesc bPos j) := by
        unfold prefixSum
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      have htail_le : ∑ j : Fin l, (if (j : ℕ) < m then 0 else sortDesc bPos j) ≤ 0 := by
        linarith
      have htail_nn : ∀ j ∈ (Finset.univ : Finset (Fin l)),
          0 ≤ (if (j : ℕ) < m then (0 : ℝ) else sortDesc bPos j) := fun j _ => by
        split_ifs; exact le_rfl; exact hbPos_nonneg _
      have htail0 : ∑ j : Fin l, (if (j : ℕ) < m then 0 else sortDesc bPos j) = 0 :=
        le_antisymm htail_le (Finset.sum_nonneg htail_nn)
      have hsingle := (Finset.sum_eq_zero_iff_of_nonneg htail_nn).mp htail0
        ⟨m, hml⟩ (Finset.mem_univ _)
      simp [lt_irrefl] at hsingle
      exact absurd hsingle (hbPos_pos _).ne'
  refine ⟨hlm, hmaj.1, hbPos_nonneg, hsum_ab, ?_⟩
  have hgoal : ∀ k', k' = m → ∀ q : ℕ, 1 ≤ q → q ≤ k' →
      prefixSum (sortDesc (padZeros k' a)) q ≤ prefixSum (sortDesc (padZeros k' bPos)) q := by
    intro k' hk' q hq1 hqm
    subst k'
    have hpref := hmaj.2.2.2 q hq1 (hqm.trans hmk)
    change prefixSum (sortDesc (padZeros k a)) q ≤ prefixSum (sortDesc (padZeros k bFull)) q at hpref
    rw [hsort_a, hsort_b, prefixSum_padZeros hmk _ hqm] at hpref
    rw [padZeros_self, sortDesc_padZeros hlm hbPos_nonneg]
    have hpad_eq : prefixSum (padZeros k (sortDesc bPos)) q =
        prefixSum (padZeros m (sortDesc bPos)) q := by
      rw [← padZeros_padZeros hlm (sortDesc bPos), prefixSum_padZeros hmk _ hqm]
    rwa [← hpad_eq]
  exact hgoal _ (Nat.max_eq_left hlm)

private lemma exists_weights_of_mem_convexHull_range {ι E : Type*}
    [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E]
    (f : ι → E) {x : E} (hx : x ∈ convexHull ℝ (Set.range f)) :
    ∃ lam : ι → ℝ, (∀ c, 0 ≤ lam c) ∧ (∑ c, lam c = 1) ∧ x = ∑ c, lam c • f c := by
  let C : Set E :=
    {y | ∃ lam : ι → ℝ, (∀ c, 0 ≤ lam c) ∧ (∑ c, lam c = 1) ∧ y = ∑ c, lam c • f c}
  have hsub : Set.range f ⊆ C := by
    rintro _ ⟨c₀, rfl⟩
    refine ⟨fun c => if c = c₀ then 1 else 0,
      fun c => by dsimp only; split_ifs <;> norm_num, by simp, by simp [ite_smul]⟩
  have hconv : Convex ℝ C := by
    rintro y₁ ⟨l₁, hl₁, hs₁, rfl⟩ y₂ ⟨l₂, hl₂, hs₂, rfl⟩ α β hα hβ hαβ
    refine ⟨fun c => α * l₁ c + β * l₂ c,
      fun c => by nlinarith [hl₁ c, hl₂ c], ?_, ?_⟩
    · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs₁, hs₂, mul_one, hαβ]
    · simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  exact convexHull_min hsub hconv hx

end Lem71Helpers

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_lem_7_1 (h_clm_t1 : S_clm_t1) (h_cit_t2 : S_cit_t2) (h_lem_4_2 : S_lem_4_2) : S_lem_7_1 := by
  have _ := h_clm_t1
  have _ := h_lem_4_2
  unfold S_lem_7_1
  unfold S_cit_t2 at h_cit_t2
  intro T hT V _ _ d hd i hi rStar hrStar hMaj rStarPos dStar iStar
  let R := {j : V // j ≠ i}
  let m := Fintype.card R
  let eR : Fin m ≃ R := (Fintype.equivFin R).symm
  let embR : Fin m ↪ V := ⟨fun u => (eR u).1, fun u v h => eR.injective (Subtype.ext h)⟩
  have hmap : (Finset.univ : Finset (Fin m)).map embR = Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, embR, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_erase, and_true]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ (eR u).2, fun hj => ⟨eR.symm ⟨j, hj⟩, by simp⟩⟩
  let a : Fin m → ℝ := fun u => d (eR u).1
  have ha_ms : (List.ofFn a : Multiset ℝ) = rivalList d i := by
    rw [multiset_ofFn_eq_map_univ, rivalList, ← hmap]
    change (Finset.univ : Finset (Fin m)).val.map a =
      ((Finset.univ : Finset (Fin m)).val.map embR).map d
    rewrite [Multiset.map_map]
    rfl
  have hr0 : ∀ x ∈ rStar, 0 ≤ x := fun x hx => hrStar.1 x hx
  have ⟨hlm, hmajPos⟩ :=
    filter_pos_majorizes a rStar rStarPos _ rfl (fun x => by simp) hr0 (hMaj a ha_ms)
  let bPos : Fin rStarPos.length → ℝ := fun k => rStarPos[k]
  have hsum_ab : ∑ u : Fin m, a u = ∑ k : Fin rStarPos.length, bPos k := hmajPos.2.2.1
  have hconv_raw := (h_cit_t2 a bPos hmajPos.1 hmajPos.2.1 hsum_ab).mp hmajPos
  have hconv_cast : ∀ k', k' = m →
      padZeros k' a ∈
        convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin k') => padZeros k' bPos ∘ σ) →
      a ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin m) => padZeros m bPos ∘ σ) := by
    rintro _ rfl h; rwa [padZeros_self] at h
  have hconv_mem := hconv_cast _ (Nat.max_eq_left hlm) hconv_raw
  obtain ⟨lam, hlam, hlam_sum, ha_eq⟩ :=
    exists_weights_of_mem_convexHull_range
      (fun ρ : Equiv.Perm (Fin m) => padZeros m bPos ∘ ρ) hconv_mem
  have ha_apply : ∀ u : Fin m, ∑ ρ : Equiv.Perm (Fin m), lam ρ * padZeros m bPos (ρ u) = a u := by
    intro u
    have := congrFun ha_eq u
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this.symm
  let φ : Equiv.Perm (Fin m) → (Option (Fin rStarPos.length) ↪ V) := fun ρ =>
    { toFun := fun
        | none => i
        | some k => (eR (ρ.symm (k.castLE hlm))).1
      inj' := by
        intro x y hxy
        cases x with
        | none =>
          cases y with
          | none => rfl
          | some k => exact absurd hxy.symm (eR _).2
        | some k₁ =>
          cases y with
          | none => exact absurd hxy (eR _).2
          | some k₂ =>
            have h1 := ρ.symm.injective (eR.injective (Subtype.ext hxy))
            exact congrArg some (Fin.ext (by simpa using congrArg Fin.val h1)) }
  let dc : Equiv.Perm (Fin m) → V → ℝ := fun ρ j =>
    if h : j = i then d i else padZeros m bPos (ρ (eR.symm ⟨j, h⟩))
  have hdc_on : ∀ ρ u, dc ρ (φ ρ u) = dStar u := by
    intro ρ u
    cases u with
    | none => simp [dc, φ, dStar]
    | some k =>
      have hne : (eR (ρ.symm (k.castLE hlm))).1 ≠ i := (eR _).2
      simp [dc, φ, hne, padZeros, k.isLt, bPos, dStar]
  have hdc_off : ∀ ρ j, (¬ ∃ u, φ ρ u = j) → dc ρ j = 0 := by
    intro ρ j hnot
    have hji : j ≠ i := fun h => hnot ⟨none, h.symm⟩
    simp only [dc, dif_neg hji, padZeros]
    refine dif_neg fun hlt => hnot ⟨some ⟨(ρ (eR.symm ⟨j, hji⟩)).val, hlt⟩, ?_⟩
    simp only [φ, Function.Embedding.coeFn_mk]
    have hcast : (⟨(ρ (eR.symm ⟨j, hji⟩)).val, hlt⟩ : Fin rStarPos.length).castLE hlm =
        ρ (eR.symm ⟨j, hji⟩) := Fin.ext rfl
    rw [hcast, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have hdci : ∀ ρ, dc ρ i = d i := fun ρ => by simp [dc]
  have hdc_simplex : ∀ ρ, dc ρ ∈ stdSimplex ℝ V := by
    intro ρ
    refine ⟨fun j => ?_, ?_⟩
    · simp only [dc]
      split_ifs with h
      · exact hi.le
      · simp only [padZeros]
        split_ifs
        · exact hmajPos.2.1 _
        · exact le_rfl
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdci ρ]
      have herase : ∑ j ∈ Finset.univ.erase i, dc ρ j =
          ∑ u : Fin m, padZeros m bPos (ρ u) := by
        rw [← hmap, Finset.sum_map]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp [embR, dc, dif_neg (eR u).2]
      have ha_sum : ∑ u : Fin m, a u = 1 - d i := by
        have h1 : ∑ j ∈ Finset.univ.erase i, d j = ∑ u : Fin m, a u := by
          rewrite [← hmap, Finset.sum_map]; rfl
        have htot := hd.2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at htot
        linarith
      rw [herase, Equiv.sum_comp ρ (padZeros m bPos), sum_padZeros hlm bPos,
        ← hsum_ab, ha_sum]
      ring
  have hd_sum : ∀ j : V, ∑ ρ : Equiv.Perm (Fin m), lam ρ * dc ρ j = d j := by
    intro j
    by_cases hji : j = i
    · subst hji; simp [hdci, ← Finset.sum_mul, hlam_sum]
    · simp only [dc, dif_neg hji]
      rw [ha_apply (eR.symm ⟨j, hji⟩)]
      simp [a]
  have hpm_eq : ∀ ρ (π : PermanentOrder V),
      predecessorMass dStar (restrictOrder (φ ρ) π).precedes iStar =
        alg1PredMass (dc ρ) π i := by
    intro ρ π
    rewrite [← alg1PredMass_eq_predecessorMass,
      ← alg1PredMass_restrictOrder (φ ρ) dStar (dc ρ) (hdc_on ρ) (hdc_off ρ) π iStar]
    rfl
  have hpm_sum : ∀ π : PermanentOrder V,
      ∑ ρ : Equiv.Perm (Fin m), lam ρ * alg1PredMass (dc ρ) π i =
        alg1PredMass d π i := by
    intro π
    unfold alg1PredMass
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : π.rank j < π.rank i
    · simp [h, hd_sum j]
    · simp [h]
  constructor
  · -- Part (a): marked test with smoothed control Z_η
    intro η hη b s hbs hpassStar
    let ZStar : PermanentOrder (Option (Fin rStarPos.length)) → ℝ → ℝ :=
      fun πStar => smoothedControl (d i) (predecessorMass dStar πStar.precedes iStar) η
    let Zc : Equiv.Perm (Fin m) → PermanentOrder V → ℝ → ℝ :=
      fun ρ π => ZStar (restrictOrder (φ ρ) π)
    have hZc_eq : ∀ ρ π, Zc ρ π = smoothedControl (d i) (alg1PredMass (dc ρ) π i) η :=
      fun ρ π => by dsimp [Zc, ZStar]; rw [hpm_eq ρ π]
    have hpass_c : ∀ ρ, meshTestPasses T i (dc ρ) (Zc ρ) b s 1 := fun ρ =>
      meshTestPasses_of_embedding T (φ ρ) iStar i rfl dStar (dc ρ)
        (hdc_on ρ) (hdc_off ρ) ZStar b s 1 (by linarith [hbs.1, hbs.2.2.1]) hpassStar
    have hZc_bd : ∀ ρ π v, v ∈ meshPoints →
        d i * (1 - v) ≤ Zc ρ π (1 - v) ∧ Zc ρ π (1 - v) ≤ d i ∧
          Zc ρ π (1 - v) ≤ (alg1PredMass (dc ρ) π i + d i) * (1 - v) := by
      intro ρ π v hv
      rw [hZc_eq ρ π, smoothedControl_one_sub_of_mem_meshPoints hv]
      exact smoothedControlBreakpoint_bounds hi.le (alg1PredMass_bounds (hdc_simplex ρ) π i).1
        hη.1 (meshPoints_subset_Icc hv)
    have hpass_bar : meshTestPasses T i d (fun π r => ∑ ρ, lam ρ * Zc ρ π r) b s 1 :=
      meshTestPasses_convex_comb hT lam hlam hlam_sum d dc i hi.le hdc_simplex hdci hd_sum
        Zc hZc_bd b s 1 hbs.2.2.1 ⟨zero_le_one, le_rfl⟩ hpass_c
    refine meshTestPasses_marked_mono hT hd i
      (fun π r => ∑ ρ, lam ρ * Zc ρ π r)
      (fun π => smoothedControl (d i) (predecessorMass d π.precedes i) η)
      ?_ b s hbs.2.2.1 (by linarith [hbs.1, hbs.2.2.2]) hpass_bar
    intro π v hv
    refine ⟨?_, ?_, ?_⟩
    · calc d i * (1 - v) = ∑ ρ, lam ρ * (d i * (1 - v)) := by
            rw [← Finset.sum_mul, hlam_sum, one_mul]
        _ ≤ ∑ ρ, lam ρ * Zc ρ π (1 - v) :=
            Finset.sum_le_sum fun ρ _ =>
              mul_le_mul_of_nonneg_left (hZc_bd ρ π v hv).1 (hlam ρ)
    · dsimp only
      simp_rw [hZc_eq, smoothedControl_one_sub_of_mem_meshPoints hv,
        ← alg1PredMass_eq_predecessorMass, ← hpm_sum π]
      exact smoothedControlBreakpoint_concave_sum lam (fun ρ => alg1PredMass (dc ρ) π i)
        hlam hlam_sum (d i) η v
    · dsimp only
      rw [smoothedControl_one_sub_of_mem_meshPoints hv,
        ← alg1PredMass_eq_predecessorMass]
      exact (smoothedControlBreakpoint_bounds hi.le (alg1PredMass_bounds hd π i).1
        hη.1 (meshPoints_subset_Icc hv)).2.2
  · -- Part (b): arbitrary collection of tests with averaged controls
    intro tests htests ZStar hZStar hpassStar
    let w : PermanentOrder V → PermanentOrder (Option (Fin rStarPos.length)) → ℝ :=
      fun π πStar => ∑ ρ : Equiv.Perm (Fin m), if restrictOrder (φ ρ) π = πStar then lam ρ else 0
    have hw_nn : ∀ π πStar, 0 ≤ w π πStar := fun π πStar =>
      Finset.sum_nonneg fun ρ _ => by split_ifs; exact hlam ρ; exact le_rfl
    have hw_sum : ∀ π, ∑ πStar : PermanentOrder (Option (Fin rStarPos.length)), w π πStar = 1 := by
      intro π
      dsimp only [w]
      rw [Finset.sum_comm]
      simpa using hlam_sum
    have hZ_eq : (fun (π : PermanentOrder V) (r : ℝ) =>
          ∑ πStar : PermanentOrder (Option (Fin rStarPos.length)), w π πStar * ZStar πStar r) =
        (fun π r => ∑ ρ : Equiv.Perm (Fin m), lam ρ * ZStar (restrictOrder (φ ρ) π) r) := by
      funext π r
      dsimp only [w]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      simp [ite_mul]
    refine ⟨w, hw_nn, hw_sum, ?_⟩
    dsimp only
    refine ⟨?_, ?_⟩
    · intro π
      have hZπ : (fun r => ∑ πStar : PermanentOrder (Option (Fin rStarPos.length)),
            w π πStar * ZStar πStar r) =
          fun r => ∑ ρ : Equiv.Perm (Fin m), lam ρ * ZStar (restrictOrder (φ ρ) π) r :=
        congrFun hZ_eq π
      rw [hZπ, ← alg1PredMass_eq_predecessorMass, ← hpm_sum π]
      refine isControl_convex_comb lam (fun ρ => alg1PredMass (dc ρ) π i)
        (fun ρ => ZStar (restrictOrder (φ ρ) π)) (d i) hlam hlam_sum fun ρ => ?_
      dsimp only
      rw [← hpm_eq ρ π]
      exact hZStar (restrictOrder (φ ρ) π)
    · intro p hp
      have ⟨hbs, hσ⟩ := htests p hp
      have hσI : p.2.2 ∈ Set.Icc (0 : ℝ) 1 := by
        rcases hσ with h0 | h1 <;> simp [*]
      rw [hZ_eq]
      refine meshTestPasses_convex_comb hT lam hlam hlam_sum d dc i hi.le hdc_simplex hdci hd_sum
        (fun ρ π => ZStar (restrictOrder (φ ρ) π)) ?_ p.1 p.2.1 p.2.2 hbs.2.2.1 hσI ?_
      · intro ρ π v hv
        have hctrl : IsControl (d i) (alg1PredMass (dc ρ) π i) (ZStar (restrictOrder (φ ρ) π)) := by
          rw [← hpm_eq ρ π]
          exact hZStar (restrictOrder (φ ρ) π)
        exact isControl_bounds_one_sub hctrl hv
      · intro ρ
        exact meshTestPasses_of_embedding T (φ ρ) iStar i rfl dStar (dc ρ)
          (hdc_on ρ) (hdc_off ρ) ZStar p.1 p.2.1 p.2.2
          (by linarith [hbs.1, hbs.2.2.1]) (hpassStar p hp)

end UL
