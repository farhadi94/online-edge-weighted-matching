import Mathlib
import UL.Stmt.clm_d_finite_lp
import UL.Proof.clm_d_finite_lp.Race4.TrialCount

set_option autoImplicit false

namespace UL.Proof_clm_d_finite_lp.Race4

open UL UL.ClmDFiniteLP

lemma dominant_unique_large {n : ℕ} (d : Fin (n + 1) → ℝ)
    (hd : d ∈ stdSimplex ℝ (Fin (n + 1))) (hanti : Antitone d)
    (hdom : ∃ j, capM ≤ d j) :
    capM ≤ d 0 ∧ ∀ i : Fin (n + 1), i ≠ 0 → d i < capM := by
  obtain ⟨j, hj⟩ := hdom
  have hd0 : capM ≤ d 0 := hj.trans (hanti (Fin.zero_le j))
  refine ⟨hd0, fun i hi => ?_⟩
  have hsum := hd.2
  have h0i : d 0 + d i ≤ ∑ k : Fin (n + 1), d k := by
    have hsub : ({0, i} : Finset (Fin (n + 1))) ⊆ Finset.univ := Finset.subset_univ _
    calc d 0 + d i = ∑ k ∈ ({0, i} : Finset (Fin (n + 1))), d k := by
          rw [Finset.sum_pair hi.symm]
      _ ≤ ∑ k : Fin (n + 1), d k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hd.1 k
  rw [hsum] at h0i
  have hcap : (1 : ℝ) / 2 < capM := by norm_num [capM, capMQ]
  linarith

lemma offeredUpperEnds_finite {n : ℕ} (rules : List RegionRule)
    (d : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (offeredUpperEnds rules d i).Finite := by
  have hsub : offeredUpperEnds rules d i ⊆
      insert (dominantUpperEnd d i) (rules.map (fun r => r.curve (d i))).toFinset := by
    intro y hy
    rcases hy with ⟨_, rfl⟩ | ⟨r, hr, _, rfl⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map_of_mem hr)))
  exact (Set.Finite.insert _ (Finset.finite_toSet _)).subset hsub

lemma offeredUpperEnds_bddAbove {n : ℕ} (rules : List RegionRule)
    (d : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    BddAbove (offeredUpperEnds rules d i) :=
  (offeredUpperEnds_finite rules d i).bddAbove

lemma le_upperEnd_of_mem {n : ℕ} (rules : List RegionRule)
    (d : Fin (n + 1) → ℝ) (i : Fin (n + 1)) {y : ℝ} (hy : y ∈ offeredUpperEnds rules d i) :
    y ≤ upperEnd rules d i :=
  le_csSup (offeredUpperEnds_bddAbove rules d i) hy

lemma deltaQ_pos : (0 : ℚ) < deltaQ := by
  norm_num [deltaQ, frozenDelta]

lemma delta_pos : (0 : ℝ) < delta := by
  norm_num [delta, deltaQ, frozenDelta]

lemma capM_pos : (0 : ℝ) < capM := by
  norm_num [capM, capMQ]

lemma capMQ_pos : (0 : ℚ) < capMQ := by
  norm_num [capMQ]

lemma max_affine_branch_eq {l1 l2 h1 h2 a0 t : ℝ} (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) :
    t + (l1 * (max (t - h1) 0 - t * 0) + l2 * (max (t - h2) 0 - t * 0)) + (a0 - 1) * t =
      max (a0 * t) (max ((a0 + l1) * t - l1 * h1)
        (max ((a0 + l2) * t - l2 * h2) ((a0 + l1 + l2) * t - (l1 * h1 + l2 * h2)))) := by
  rcases le_total h1 t with ht1 | ht1 <;> rcases le_total h2 t with ht2 | ht2
  · have hm1 : max (t - h1) 0 = t - h1 := max_eq_left (sub_nonneg.mpr ht1)
    have hm2 : max (t - h2) 0 = t - h2 := max_eq_left (sub_nonneg.mpr ht2)
    rw [hm1, hm2]
    have h_a : a0 * t ≤ (a0 + l1 + l2) * t - (l1 * h1 + l2 * h2) := by nlinarith
    have h_b : (a0 + l1) * t - l1 * h1 ≤ (a0 + l1 + l2) * t - (l1 * h1 + l2 * h2) := by nlinarith
    have h_c : (a0 + l2) * t - l2 * h2 ≤ (a0 + l1 + l2) * t - (l1 * h1 + l2 * h2) := by nlinarith
    rw [max_eq_right h_c, max_eq_right h_b, max_eq_right h_a]
    ring
  · have hm1 : max (t - h1) 0 = t - h1 := max_eq_left (sub_nonneg.mpr ht1)
    have hm2 : max (t - h2) 0 = 0 := max_eq_right (sub_nonpos.mpr ht2)
    rw [hm1, hm2]
    have h_a : a0 * t ≤ (a0 + l1) * t - l1 * h1 := by nlinarith
    have h_b : (a0 + l2) * t - l2 * h2 ≤ (a0 + l1 + l2) * t - (l1 * h1 + l2 * h2) := by nlinarith
    have h_c : (a0 + l1 + l2) * t - (l1 * h1 + l2 * h2) ≤ (a0 + l1) * t - l1 * h1 := by nlinarith
    rw [max_eq_right h_b, max_eq_left h_c, max_eq_right h_a]
    ring
  · have hm1 : max (t - h1) 0 = 0 := max_eq_right (sub_nonpos.mpr ht1)
    have hm2 : max (t - h2) 0 = t - h2 := max_eq_left (sub_nonneg.mpr ht2)
    rw [hm1, hm2]
    have h_a : a0 * t ≤ (a0 + l2) * t - l2 * h2 := by nlinarith
    have h_b : (a0 + l1 + l2) * t - (l1 * h1 + l2 * h2) ≤ (a0 + l2) * t - l2 * h2 := by nlinarith
    have h_c : (a0 + l1) * t - l1 * h1 ≤ (a0 + l2) * t - l2 * h2 := by nlinarith
    rw [max_eq_left h_b, max_eq_right h_c, max_eq_right h_a]
    ring
  · have hm1 : max (t - h1) 0 = 0 := max_eq_right (sub_nonpos.mpr ht1)
    have hm2 : max (t - h2) 0 = 0 := max_eq_right (sub_nonpos.mpr ht2)
    rw [hm1, hm2]
    have h_a : (a0 + l1) * t - l1 * h1 ≤ a0 * t := by nlinarith
    have h_b : (a0 + l2) * t - l2 * h2 ≤ a0 * t := by nlinarith
    have h_c : (a0 + l1 + l2) * t - (l1 * h1 + l2 * h2) ≤ a0 * t := by nlinarith
    rw [max_eq_left (max_le h_a (max_le h_b h_c))]
    ring

lemma curve_eq_foldl (r : RegionRule) (hr : r.Valid) (t : ℝ) :
    r.curve t = (curveBranches r).foldl (fun acc ab => max acc ((ab.1 : ℝ) * t + (ab.2 : ℝ)))
      (delta * t) := by
  cases r with
  | fixed fb =>
    rcases hr with ⟨_, _, _, _, _, _, _, _, _, hα, hβ⟩
    have hl1 : (0 : ℝ) ≤ (fb.α : ℝ) := Rat.cast_nonneg.mpr hα
    have hl2 : (0 : ℝ) ≤ (fb.β : ℝ) := Rat.cast_nonneg.mpr hβ
    have hm := max_affine_branch_eq (h1 := (fb.h : ℝ)) (h2 := (fb.H_minus : ℝ))
      (a0 := ((1 - fb.α * fb.l - fb.β * fb.m : ℚ) : ℝ)) (t := t) hl1 hl2
    have h_lhs : t + ((fb.α : ℝ) * (max (t - (fb.h : ℝ)) 0 - t * (fb.l : ℝ)) +
        (fb.β : ℝ) * (max (t - (fb.H_minus : ℝ)) 0 - t * (fb.m : ℝ))) =
        t + ((fb.α : ℝ) * (max (t - (fb.h : ℝ)) 0 - t * 0) +
          (fb.β : ℝ) * (max (t - (fb.H_minus : ℝ)) 0 - t * 0)) +
          (((1 - fb.α * fb.l - fb.β * fb.m : ℚ) : ℝ) - 1) * t := by
      push_cast; ring
    simp only [RegionRule.curve, FixedBoxRegion.curve, movingPriceEval, movingPriceD,
      curveBranches, List.foldl_cons, List.foldl_nil]
    have hd : (frozenDelta : ℝ) * t = delta * t := rfl
    have hdq : (deltaQ : ℝ) = delta := rfl
    rw [hd, hdq, Rat.cast_zero, add_zero, max_self, h_lhs, hm]
    push_cast
    simp only [sub_eq_add_neg, add_assoc, max_assoc]
    exact congrArg₂ max rfl (congrArg₂ max (by ring) (congrArg₂ max (by ring)
      (congrArg₂ max (by ring) (by ring))))
  | moving mb =>
    let tr := mb.fam.triple
    let lv := mb.L.eval (mb.box.H0, mb.box.U0)
    let l1 := max lv.1 0
    let l2 := max lv.2 0
    have hl1 : (0 : ℝ) ≤ (l1 : ℝ) := Rat.cast_nonneg.mpr (le_max_right _ _)
    have hl2 : (0 : ℝ) ≤ (l2 : ℝ) := Rat.cast_nonneg.mpr (le_max_right _ _)
    have hm := max_affine_branch_eq (h1 := ((tr.g * mb.box.H0 : ℚ) : ℝ))
      (h2 := (mb.box.H0 : ℝ))
      (a0 := ((1 - l1 * mb.box.U0 - l2 * (tr.wbar - tr.ν * mb.box.U1) : ℚ) : ℝ))
      (t := t) hl1 hl2
    have h_l1 : (max (mb.L.toReal.eval ((mb.box.H0 : ℝ), (mb.box.U0 : ℝ))).1 0) = (l1 : ℝ) := by
      simp only [l1, lv, FrozenAffineL.toReal, FrozenAffineL.eval]
      push_cast; rfl
    have h_l2 : (max (mb.L.toReal.eval ((mb.box.H0 : ℝ), (mb.box.U0 : ℝ))).2 0) = (l2 : ℝ) := by
      simp only [l2, lv, FrozenAffineL.toReal, FrozenAffineL.eval]
      push_cast; rfl
    simp only [RegionRule.curve, MovingBoxRegion.curve, frozenPriceCurve, movingPriceEval,
      frozenLPlus, frozenD, movingPriceD, curveBranches, List.foldl_cons, List.foldl_nil]
    rw [h_l1, h_l2]
    have hd : (frozenDelta : ℝ) * t = delta * t := rfl
    have hdq : (deltaQ : ℝ) = delta := rfl
    have h_lhs : t + ((l1 : ℝ) * (max (t - (tr.g : ℝ) * (mb.box.H0 : ℝ)) 0 - t * (mb.box.U0 : ℝ)) +
        (l2 : ℝ) * (max (t - (mb.box.H0 : ℝ)) 0 - t * ((tr.wbar : ℝ) - (tr.ν : ℝ) * (mb.box.U1 : ℝ)))) =
        t + ((l1 : ℝ) * (max (t - ((tr.g * mb.box.H0 : ℚ) : ℝ)) 0 - t * 0) +
          (l2 : ℝ) * (max (t - (mb.box.H0 : ℝ)) 0 - t * 0)) +
          (((1 - l1 * mb.box.U0 - l2 * (tr.wbar - tr.ν * mb.box.U1) : ℚ) : ℝ) - 1) * t := by
      push_cast; ring
    rw [hd, hdq, Rat.cast_zero, add_zero, max_self, h_lhs, hm]
    dsimp only [l1, l2, lv, tr]
    push_cast
    simp only [sub_eq_add_neg, add_assoc, max_assoc]
    exact congrArg₂ max rfl (congrArg₂ max (by ring) (congrArg₂ max (by ring)
      (congrArg₂ max (by ring) (by ring))))

lemma curveBranches_intercept_nonpos (r : RegionRule) (hr : r.Valid) :
    ∀ ab ∈ curveBranches r, ab.2 ≤ 0 := by
  intro ab hab
  cases r with
  | fixed fb =>
    rcases hr with ⟨hh, hhHm, _, _, _, _, _, _, _, hα, hβ⟩
    have hHm : 0 < fb.H_minus := lt_of_lt_of_le hh hhHm
    simp only [curveBranches, List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl | rfl | rfl | rfl
    · exact le_rfl
    · exact le_rfl
    · simp only [Left.neg_nonpos_iff]; exact mul_nonneg hα hh.le
    · simp only [Left.neg_nonpos_iff]; exact mul_nonneg hβ hHm.le
    · simp only [Left.neg_nonpos_iff]; exact add_nonneg (mul_nonneg hα hh.le) (mul_nonneg hβ hHm.le)
  | moving mb =>
    have hg : 0 ≤ mb.fam.triple.g := by
      cases mb.fam <;> norm_num [FrozenFamily.triple]
    have hH0 : 0 ≤ mb.box.H0 := by
      simp only [FrozenGridBox.H0, frozenMinH, frozenGridSpacing]
      positivity
    have hl1 : 0 ≤ max (mb.L.eval (mb.box.H0, mb.box.U0)).1 0 := le_max_right _ _
    have hl2 : 0 ≤ max (mb.L.eval (mb.box.H0, mb.box.U0)).2 0 := le_max_right _ _
    simp only [curveBranches, List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl | rfl | rfl | rfl
    · exact le_rfl
    · exact le_rfl
    · simp only [Left.neg_nonpos_iff]; exact mul_nonneg hl1 (mul_nonneg hg hH0)
    · simp only [Left.neg_nonpos_iff]; exact mul_nonneg hl2 hH0
    · simp only [Left.neg_nonpos_iff]
      exact add_nonneg (mul_nonneg hl1 (mul_nonneg hg hH0)) (mul_nonneg hl2 hH0)

lemma delta_mul_le_curve (r : RegionRule) (t : ℝ) : delta * t ≤ r.curve t := by
  cases r with
  | fixed fb => exact le_max_left _ _
  | moving mb => exact le_max_left _ _

lemma invCurveMax_nonneg (S : List RegionRule) (hval : ∀ r ∈ S, r.Valid) (y : ℚ) (hy : 0 ≤ y) :
    0 ≤ invCurveMax S y := by
  unfold invCurveMax
  split_ifs with hyle
  · exact le_rfl
  · have hfold : ∀ (l : List (ℚ × ℚ)) (init : ℚ), 0 ≤ init →
        (∀ ab ∈ l, 0 < ab.1 ∧ ab.2 ≤ 0) →
        0 ≤ (l.map (fun ab => (y - ab.2) / ab.1)).foldl min init := by
      intro l
      induction l with
      | nil => intro init hinit _; exact hinit
      | cons x xs ih =>
        intro init hinit hl
        simp only [List.map_cons, List.foldl_cons]
        apply ih
        · refine le_min hinit ?_
          have hx := hl x (by simp)
          exact div_nonneg (sub_nonneg.mpr (le_trans hx.2 hy)) hx.1.le
        · intro ab hab
          exact hl ab (by simp [hab])
    apply hfold
    · exact div_nonneg hy deltaQ_pos.le
    · intro ab hab
      have hfilt := List.mem_filter.mp hab
      have hpos : 0 < ab.1 := of_decide_eq_true hfilt.2
      rcases List.mem_flatMap.mp hfilt.1 with ⟨r, hr, habr⟩
      exact ⟨hpos, curveBranches_intercept_nonpos r (hval r hr) ab habr⟩

lemma invCurveMax_le_iff (S : List RegionRule) (hne : S ≠ []) (hval : ∀ r ∈ S, r.Valid)
    {t : ℝ} (ht : 0 ≤ t) {y : ℚ} (hy : 0 ≤ y) :
    (invCurveMax S y : ℝ) ≤ t ↔ ∃ r ∈ S, (y : ℝ) ≤ r.curve t := by
  by_cases hyle : y ≤ 0
  · have hy0 : y = 0 := le_antisymm hyle hy
    subst hy0
    simp only [invCurveMax, le_refl, ↓reduceIte, Rat.cast_zero]
    constructor
    · intro _
      obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil S hne
      exact ⟨r, hr, le_trans (mul_nonneg delta_pos.le ht) (delta_mul_le_curve r t)⟩
    · intro _; exact ht
  · have hypos : 0 < y := lt_of_not_ge hyle
    have hfold_max : ∀ (l : List (ℚ × ℚ)) (init : ℝ),
        (y : ℝ) ≤ l.foldl (fun acc ab => max acc ((ab.1 : ℝ) * t + (ab.2 : ℝ))) init ↔
          ((y : ℝ) ≤ init ∨ ∃ ab ∈ l, (y : ℝ) ≤ (ab.1 : ℝ) * t + (ab.2 : ℝ)) := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons x xs ih =>
        intro init
        rw [List.foldl_cons, ih]
        simp only [le_max_iff, List.mem_cons, exists_eq_or_imp]
        tauto
    have hfold_min : ∀ (l : List (ℚ × ℚ)) (init : ℚ),
        (((l.map (fun ab => (y - ab.2) / ab.1)).foldl min init : ℚ) : ℝ) ≤ t ↔
          ((init : ℝ) ≤ t ∨ ∃ ab ∈ l, (((y - ab.2) / ab.1 : ℚ) : ℝ) ≤ t) := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons x xs ih =>
        intro init
        rw [List.map_cons, List.foldl_cons, ih]
        simp only [Rat.cast_min, min_le_iff, List.mem_cons, exists_eq_or_imp]
        tauto
    simp only [invCurveMax, hyle, ↓reduceIte]
    rw [hfold_min]
    have hbase : ((y / deltaQ : ℚ) : ℝ) ≤ t ↔ (y : ℝ) ≤ delta * t := by
      push_cast
      have hdp : (0 : ℝ) < delta := delta_pos
      have hdq : (deltaQ : ℝ) = delta := rfl
      rw [hdq, div_le_iff₀ hdp, mul_comm]
    rw [hbase]
    constructor
    · rintro (h | ⟨ab, hab, hle⟩)
      · obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil S hne
        exact ⟨r, hr, h.trans (delta_mul_le_curve r t)⟩
      · have hfilt := List.mem_filter.mp hab
        have ha : (0 : ℝ) < (ab.1 : ℝ) := Rat.cast_pos.mpr (of_decide_eq_true hfilt.2)
        rcases List.mem_flatMap.mp hfilt.1 with ⟨r, hr, habr⟩
        refine ⟨r, hr, ?_⟩
        rw [curve_eq_foldl r (hval r hr) t, hfold_max]
        right
        refine ⟨ab, habr, ?_⟩
        push_cast at hle
        rw [div_le_iff₀ ha] at hle
        linarith
    · rintro ⟨r, hr, hrc⟩
      rw [curve_eq_foldl r (hval r hr) t, hfold_max] at hrc
      rcases hrc with hdelta | ⟨ab, habr, hle⟩
      · exact Or.inl hdelta
      · have hb : ab.2 ≤ 0 := curveBranches_intercept_nonpos r (hval r hr) ab habr
        have hbr : (ab.2 : ℝ) ≤ 0 := Rat.cast_nonpos.mpr hb
        have hyr : (0 : ℝ) < (y : ℝ) := Rat.cast_pos.mpr hypos
        have ha : 0 < ab.1 := by
          by_contra hle0
          push_neg at hle0
          have har : (ab.1 : ℝ) ≤ 0 := Rat.cast_nonpos.mpr hle0
          have hmul : (ab.1 : ℝ) * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg har ht
          linarith
        right
        refine ⟨ab, List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨r, hr, habr⟩, decide_eq_true ha⟩, ?_⟩
        push_cast
        rw [div_le_iff₀ (Rat.cast_pos.mpr ha)]
        linarith

lemma invCurveMax_mono (S : List RegionRule) (hne : S ≠ []) (hval : ∀ r ∈ S, r.Valid)
    {y₁ y₂ : ℚ} (hy₁ : 0 ≤ y₁) (h : y₁ ≤ y₂) :
    invCurveMax S y₁ ≤ invCurveMax S y₂ := by
  have hy₂ : 0 ≤ y₂ := le_trans hy₁ h
  have ht : (0 : ℝ) ≤ (invCurveMax S y₂ : ℝ) :=
    Rat.cast_nonneg.mpr (invCurveMax_nonneg S hval y₂ hy₂)
  have h2 : ∃ r ∈ S, (y₂ : ℝ) ≤ r.curve (invCurveMax S y₂ : ℝ) :=
    (invCurveMax_le_iff S hne hval ht hy₂).mp le_rfl
  rcases h2 with ⟨r, hr, hrc⟩
  have h1 : (y₁ : ℝ) ≤ r.curve (invCurveMax S y₂ : ℝ) :=
    le_trans (Rat.cast_le.mpr h) hrc
  exact Rat.cast_le.mp ((invCurveMax_le_iff S hne hval ht hy₁).mpr ⟨r, hr, h1⟩)

lemma foldl_add_snd (l : List (ℕ × ℚ)) (init : ℚ) :
    l.foldl (fun acc t => acc + t.2) init = init + (l.map Prod.snd).sum := by
  induction l generalizing init with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

lemma evalLHS_linLe {K : Type*} [CommRing K] (f : ℚ →+* K) (numVars : ℕ)
    (terms : List (ℕ × ℚ)) (rhs : ℚ) (x : Fin numVars → K) :
    RatLP.evalLHS f (linLe numVars terms rhs) numVars x =
      (terms.map (fun t => if h : t.1 < numVars then f t.2 * x ⟨t.1, h⟩ else 0)).sum := by
  have hget : ∀ j : Fin numVars,
      ((linLe numVars terms rhs).coeffs.getD j.1 0) =
        ((terms.filter (fun t => decide (t.1 = j.1))).map Prod.snd).sum := by
    intro j
    simp only [linLe, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2]
    simp [foldl_add_snd]
  simp only [RatLP.evalLHS]
  rw [Finset.sum_congr rfl fun j _ => by rw [hget j]]
  clear hget
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases ht : t.1 < numVars
    · simp only [ht, ↓reduceDIte, ← ih]
      have hterm : ∀ j : Fin numVars,
          f (((if decide (t.1 = j.1) = true then t :: ts.filter (fun u => decide (u.1 = j.1))
              else ts.filter (fun u => decide (u.1 = j.1))).map Prod.snd).sum) * x j =
          (if j = ⟨t.1, ht⟩ then f t.2 * x ⟨t.1, ht⟩ else 0) +
            f ((ts.filter (fun u => decide (u.1 = j.1))).map Prod.snd).sum * x j := by
        intro j
        by_cases hjt : j = ⟨t.1, ht⟩
        · subst hjt; simp [map_add, add_mul]
        · have hne : t.1 ≠ j.1 := fun h => hjt (Fin.ext h.symm)
          simp [hne, hjt]
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    · simp only [ht, ↓reduceDIte, zero_add, ← ih]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hne : t.1 ≠ j.1 := fun h => ht (h ▸ j.2)
      simp [hne]

@[simp] private lemma linLe_rhs (numVars : ℕ) (terms : List (ℕ × ℚ)) (rhs : ℚ) :
    (linLe numVars terms rhs).rhs = rhs := rfl

private lemma castHom_eq (q : ℚ) : (Rat.castHom ℝ) q = (q : ℝ) := rfl

lemma evalLHS_linEq {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : ℚ →+* K) (numVars : ℕ) (terms : List (ℕ × ℚ)) (rhs : ℚ) (x : Fin numVars → K) :
    (∀ c ∈ linEq numVars terms rhs, RatLP.evalLHS f c numVars x ≤ f c.rhs) ↔
      (terms.map (fun t => if h : t.1 < numVars then f t.2 * x ⟨t.1, h⟩ else 0)).sum = f rhs := by
  simp only [linEq, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  rw [evalLHS_linLe, evalLHS_linLe, linLe_rhs, linLe_rhs]
  have hneg : (List.map (fun t => if h : t.1 < numVars then f t.2 * x ⟨t.1, h⟩ else 0)
      (terms.map (fun t => (t.1, -t.2)))).sum =
      -(terms.map (fun t => if h : t.1 < numVars then f t.2 * x ⟨t.1, h⟩ else 0)).sum := by
    induction terms with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      split_ifs <;> simp [map_neg, neg_mul]; ring
  rw [hneg, map_neg]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro heq; constructor <;> linarith

lemma prefixTerms_sum {K : Type*} [CommRing K] (f : ℚ →+* K) (n numVars k : ℕ)
    (hlen : n + 1 ≤ numVars) (x : Fin numVars → K) :
    ((prefixTerms n k).map (fun t => if h : t.1 < numVars then f t.2 * x ⟨t.1, h⟩ else 0)).sum =
      ∑ j : Fin (n + 1), if j.1 < k then x ⟨j.1, lt_of_lt_of_le j.2 hlen⟩ else 0 := by
  have hsum_filter : ∀ (l : List (Fin (n + 1))),
      (((l.filter (fun j => j.1 < k)).map (fun j => (j.1, (1 : ℚ)))).map
        (fun t => if h : t.1 < numVars then f t.2 * x ⟨t.1, h⟩ else 0)).sum =
      (l.map (fun j => if j.1 < k then x ⟨j.1, lt_of_lt_of_le j.2 hlen⟩ else 0)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons j js ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases hj : j.1 < k
      · simp only [hj, decide_true, ↓reduceIte, List.map_cons, List.sum_cons,
          lt_of_lt_of_le j.2 hlen, ↓reduceDIte, map_one, one_mul, ih]
      · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add, ih]
  unfold prefixTerms
  rw [hsum_filter, ← Fin.sum_univ_def]

lemma card_fin_lt_eq (n k : ℕ) :
    (Finset.univ.filter (fun j : Fin (n + 1) => j.1 < k)).card = min k (n + 1) := by
  have himg : (Finset.univ.filter (fun j : Fin (n + 1) => j.1 < k)).image Fin.val =
      Finset.range (min k (n + 1)) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, lt_min_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨hj, j.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨a, h2⟩, h1, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

lemma constCutConstraints_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : ℚ →+* K) (n numVars : ℕ) (hlen : n + 1 ≤ numVars) (c : ℚ) (k : Fin (n + 2))
    (x : Fin numVars → K) :
    (∀ ineq ∈ constCutConstraints n numVars c k,
        RatLP.evalLHS f ineq numVars x ≤ f ineq.rhs) ↔
      ∀ j : Fin (n + 1),
        (j.1 < k.1 → f c ≤ x ⟨j.1, lt_of_lt_of_le j.2 hlen⟩) ∧
        (k.1 ≤ j.1 → x ⟨j.1, lt_of_lt_of_le j.2 hlen⟩ ≤ f c) := by
  simp only [constCutConstraints, List.mem_map, List.mem_finRange, true_and]
  constructor
  · intro h j
    have hj := h (if j.1 < k.1 then linLe numVars [(j.1, -1)] (-c) else linLe numVars [(j.1, 1)] c)
      ⟨j, rfl⟩
    by_cases hjk : j.1 < k.1
    · rw [if_pos hjk, evalLHS_linLe] at hj
      simp only [linLe_rhs, linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        lt_of_lt_of_le j.2 hlen, ↓reduceDIte, map_neg, map_one, neg_mul, one_mul] at hj
      exact ⟨fun _ => by linarith, fun hk => by omega⟩
    · rw [if_neg hjk, evalLHS_linLe] at hj
      simp only [linLe_rhs, linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        lt_of_lt_of_le j.2 hlen, ↓reduceDIte, map_one, one_mul] at hj
      exact ⟨fun hk => absurd hk hjk, fun _ => hj⟩
  · rintro h ineq ⟨j, rfl⟩
    by_cases hjk : j.1 < k.1
    · rw [if_pos hjk, evalLHS_linLe]
      simp only [linLe_rhs, linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        lt_of_lt_of_le j.2 hlen, ↓reduceDIte, map_neg, map_one, neg_mul, one_mul]
      linarith [(h j).1 hjk]
    · rw [if_neg hjk, evalLHS_linLe]
      simp only [linLe_rhs, linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        lt_of_lt_of_le j.2 hlen, ↓reduceDIte, map_one, one_mul]
      exact (h j).2 (Nat.le_of_not_lt hjk)

lemma excess_eq_cutSum {n : ℕ} (d : Fin (n + 1) → ℝ) (c : ℝ) (k : Fin (n + 2))
    (hlo : ∀ j : Fin (n + 1), j.1 < k.1 → c ≤ d j)
    (hhi : ∀ j : Fin (n + 1), k.1 ≤ j.1 → d j ≤ c) :
    excess d c = (∑ j : Fin (n + 1), if j.1 < k.1 then d j else 0) - (k.1 : ℝ) * c := by
  have hsplit : ∀ j : Fin (n + 1), max (d j - c) 0 = if j.1 < k.1 then d j - c else 0 := by
    intro j
    by_cases hj : j.1 < k.1
    · rw [if_pos hj, max_eq_left (sub_nonneg.mpr (hlo j hj))]
    · rw [if_neg hj, max_eq_right (sub_nonpos.mpr (hhi j (Nat.le_of_not_lt hj)))]
  have hsum_sub : (∑ j : Fin (n + 1), if j.1 < k.1 then d j - c else 0) =
      (∑ j : Fin (n + 1), if j.1 < k.1 then d j else 0) -
        ∑ j : Fin (n + 1), if j.1 < k.1 then c else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hcard : (∑ j : Fin (n + 1), if j.1 < k.1 then c else 0) = (k.1 : ℝ) * c := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_fin_lt_eq,
      min_eq_left (Nat.lt_succ_iff.mp k.2)]
  simp only [excess, hsplit, hsum_sub, hcard]

lemma exists_cut_for_antitone {n : ℕ} (d : Fin (n + 1) → ℝ) (hanti : Antitone d) (c : ℝ) :
    ∃ k : Fin (n + 2),
      (∀ j : Fin (n + 1), j.1 < k.1 → c ≤ d j) ∧
      (∀ j : Fin (n + 1), k.1 ≤ j.1 → d j ≤ c) := by
  classical
  let s := Finset.univ.filter (fun j : Fin (n + 1) => c < d j)
  have hcard_le : s.card ≤ n + 1 := by
    simpa [Fintype.card_fin] using s.card_le_univ
  refine ⟨⟨s.card, Nat.lt_succ_of_le hcard_le⟩, fun j hj => ?_, fun j hj => ?_⟩
  · by_contra hlt
    push_neg at hlt
    have hsub : s ⊆ Finset.univ.filter (fun i : Fin (n + 1) => i.1 < j.1) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s] at hi ⊢
      by_contra hji
      have hle : d i ≤ d j := hanti (Fin.le_def.mpr (Nat.le_of_not_lt hji))
      linarith
    have hcard_j : (Finset.univ.filter (fun i : Fin (n + 1) => i.1 < j.1)).card = j.1 := by
      rw [card_fin_lt_eq, min_eq_left j.2.le]
    have hle_c := Finset.card_le_card hsub
    rw [hcard_j] at hle_c
    have hj' : j.1 < s.card := hj
    omega
  · by_contra hgt
    push_neg at hgt
    have hsub : Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≤ j.1) ⊆ s := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s] at hi ⊢
      exact lt_of_lt_of_le hgt (hanti (Fin.le_def.mpr hi))
    have hcard_j : (Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≤ j.1)).card = j.1 + 1 := by
      have heq : Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≤ j.1) =
          Finset.univ.filter (fun i : Fin (n + 1) => i.1 < j.1 + 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [heq, card_fin_lt_eq, min_eq_left j.2]
    have hle_c := Finset.card_le_card hsub
    rw [hcard_j] at hle_c
    have hj' : s.card ≤ j.1 := hj
    omega

lemma dominantTrial_feasibleReal_iff (n : ℕ) (p : Fin (n + 1) → ℚ) (x : Fin (n + 1) → ℝ) :
    (dominantTrial n p).FeasibleReal x ↔
      x ∈ stdSimplex ℝ (Fin (n + 1)) ∧ Antitone x ∧ capM ≤ x 0 ∧
      delta * x 0 ≤ (p 0 : ℝ) ∧ (p 0 : ℝ) ≤ 1 ∧
      ∀ i : Fin n, delta * x i.succ = (p i.succ : ℝ) := by
  let f := Rat.castHom ℝ
  have hf : ∀ q : ℚ, f q = (q : ℝ) := fun _ => rfl
  have hfeas_eq : (dominantTrial n p).FeasibleReal x ↔
      ∀ c ∈ (dominantTrial n p).constraints, RatLP.evalLHS f c (n + 1) x ≤ f c.rhs := Iff.rfl
  rw [hfeas_eq]
  have h_nonneg : (∀ c ∈ (List.finRange (n + 1)).map (fun i => linLe (n + 1) [(i.1, -1)] 0),
      RatLP.evalLHS f c (n + 1) x ≤ f c.rhs) ↔ ∀ i, 0 ≤ x i := by
    simp only [List.mem_map, List.mem_finRange, true_and]
    constructor
    · intro h i
      have hi := h (linLe (n + 1) [(i.1, -1)] 0) ⟨i, rfl⟩
      rw [evalLHS_linLe] at hi
      simp only [linLe_rhs, linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        i.2, ↓reduceDIte, map_neg, map_one, neg_mul, one_mul, map_zero] at hi
      linarith
    · rintro h c ⟨i, rfl⟩
      rw [evalLHS_linLe]
      simp only [linLe_rhs, linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        i.2, ↓reduceDIte, map_neg, map_one, neg_mul, one_mul, map_zero]
      linarith [h i]
  have h_sum : (∀ c ∈ linEq (n + 1) ((List.finRange (n + 1)).map fun i => (i.1, 1)) 1,
      RatLP.evalLHS f c (n + 1) x ≤ f c.rhs) ↔ ∑ i : Fin (n + 1), x i = 1 := by
    rw [evalLHS_linEq f]
    have hmap : (((List.finRange (n + 1)).map fun i => (i.1, (1 : ℚ))).map
        (fun t => if h : t.1 < n + 1 then f t.2 * x ⟨t.1, h⟩ else 0)).sum =
        ∑ i : Fin (n + 1), x i := by
      have hl : ∀ (l : List (Fin (n + 1))),
          ((l.map (fun i => (i.1, (1 : ℚ)))).map
            (fun t => if h : t.1 < n + 1 then f t.2 * x ⟨t.1, h⟩ else 0)).sum =
          (l.map x).sum := by
        intro l; induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, a.2, ↓reduceDIte, map_one, one_mul, Fin.eta, ih]
      rw [hl, ← Fin.sum_univ_def]
    rw [hmap, map_one]
  have h_sorted : (∀ c ∈ (List.finRange n).map (fun k => linLe (n + 1) [(k.1 + 1, 1), (k.1, -1)] 0),
      RatLP.evalLHS f c (n + 1) x ≤ f c.rhs) ↔ Antitone x := by
    simp only [List.mem_map, List.mem_finRange, true_and]
    constructor
    · intro h
      refine Fin.antitone_iff_succ_le.mpr ?_
      intro k
      have hk := h _ ⟨k, rfl⟩
      rw [evalLHS_linLe] at hk
      simp only [linLe_rhs, linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Nat.add_lt_add_right k.2 1, Nat.lt_succ_of_lt k.2, ↓reduceDIte,
        map_one, map_neg, one_mul, neg_mul, map_zero] at hk
      have hsucc : x k.succ = x ⟨k.1 + 1, Nat.add_lt_add_right k.2 1⟩ := rfl
      have hcast : x k.castSucc = x ⟨k.1, Nat.lt_succ_of_lt k.2⟩ := rfl
      linarith
    · rintro h c ⟨k, rfl⟩
      rw [evalLHS_linLe]
      simp only [linLe_rhs, linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Nat.add_lt_add_right k.2 1, Nat.lt_succ_of_lt k.2, ↓reduceDIte,
        map_one, map_neg, one_mul, neg_mul, map_zero]
      have hle : x ⟨k.1 + 1, Nat.add_lt_add_right k.2 1⟩ ≤ x ⟨k.1, Nat.lt_succ_of_lt k.2⟩ :=
        h (Fin.mk_le_mk.mpr (Nat.le_succ k.1))
      linarith
  have h_dom : (RatLP.evalLHS f (linLe (n + 1) [(0, -1)] (-capMQ)) (n + 1) x ≤
      f (linLe (n + 1) [(0, -1)] (-capMQ)).rhs) ↔ capM ≤ x 0 := by
    rw [evalLHS_linLe]
    simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Nat.zero_lt_succ, ↓reduceDIte, hf, Rat.cast_neg, Rat.cast_one, neg_mul, one_mul]
    have hcm : (capMQ : ℝ) = capM := rfl
    have hx0 : x ⟨0, Nat.zero_lt_succ n⟩ = x 0 := rfl
    rw [hcm, hx0]
    constructor <;> intro h <;> linarith
  have h_top : ((RatLP.evalLHS f (linLe (n + 1) [(0, deltaQ)] (p 0)) (n + 1) x ≤
        f (linLe (n + 1) [(0, deltaQ)] (p 0)).rhs) ∧
      (RatLP.evalLHS f (linLe (n + 1) [] (1 - p 0)) (n + 1) x ≤
        f (linLe (n + 1) [] (1 - p 0)).rhs)) ↔
      delta * x 0 ≤ (p 0 : ℝ) ∧ (p 0 : ℝ) ≤ 1 := by
    rw [evalLHS_linLe, evalLHS_linLe]
    simp only [linLe_rhs, linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Nat.zero_lt_succ, ↓reduceDIte, hf]
    have hd : (deltaQ : ℝ) = delta := rfl
    have hx0 : x ⟨0, Nat.zero_lt_succ n⟩ = x 0 := rfl
    rw [hd, hx0]
    push_cast
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  have h_rest : (∀ c ∈ (List.finRange n).flatMap (fun i => linEq (n + 1) [(i.1 + 1, deltaQ)] (p i.succ)),
      RatLP.evalLHS f c (n + 1) x ≤ f c.rhs) ↔
      ∀ i : Fin n, delta * x i.succ = (p i.succ : ℝ) := by
    simp only [List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · intro h i
      have hi := (evalLHS_linEq f (n + 1) [(i.1 + 1, deltaQ)] (p i.succ) x).mp
        (fun c hc => h c ⟨i, hc⟩)
      simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Nat.add_lt_add_right i.2 1, ↓reduceDIte, hf] at hi
      exact hi
    · rintro h c ⟨i, hc⟩
      refine (evalLHS_linEq f (n + 1) [(i.1 + 1, deltaQ)] (p i.succ) x).mpr ?_ c hc
      simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Nat.add_lt_add_right i.2 1, ↓reduceDIte, hf]
      exact h i
  simp only [dominantTrial, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_imp, forall_and, forall_eq]
  rw [h_nonneg, h_sum, h_sorted, h_dom, h_top, h_rest]
  simp only [stdSimplex, Set.mem_setOf_eq, and_assoc]

lemma simplexAndCurveConstraints_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : ℚ →+* K) (n numVars : ℕ) (hlen : n + 1 ≤ numVars) (S : List RegionRule)
    (exceptionalTop : Bool) (p : Fin (n + 1) → ℚ) (x : Fin numVars → K) :
    (∀ c ∈ simplexAndCurveConstraints n numVars S exceptionalTop p,
        RatLP.evalLHS f c numVars x ≤ f c.rhs) ↔
      let d : Fin (n + 1) → K := fun i => x ⟨i.1, lt_of_lt_of_le i.2 hlen⟩
      (∀ i, 0 ≤ d i) ∧
      (∑ i : Fin (n + 1), d i = 1) ∧
      Antitone d ∧
      (∀ i, d i ≤ f capMQ) ∧
      ∀ i : Fin (n + 1),
        if exceptionalTop && i.1 == 0 then
          d 0 = f capMQ ∧ f deltaQ * d 0 ≤ f (p 0) ∧ f (p 0) ≤ 1
        else
          f deltaQ * d i ≤ f (p i) ∧ f (invCurveMax S (p i)) ≤ d i := by
  dsimp only
  let d : Fin (n + 1) → K := fun i => x ⟨i.1, lt_of_lt_of_le i.2 hlen⟩
  have h_nonneg : (∀ c ∈ (List.finRange (n + 1)).map (fun i => linLe numVars [(i.1, -1)] 0),
      RatLP.evalLHS f c numVars x ≤ f c.rhs) ↔ ∀ i, 0 ≤ d i := by
    simp only [List.mem_map, List.mem_finRange, true_and]
    constructor
    · intro h i
      have hi := h _ ⟨i, rfl⟩
      rw [evalLHS_linLe] at hi
      simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        lt_of_lt_of_le i.2 hlen, ↓reduceDIte, map_neg, map_one, neg_mul, one_mul, map_zero] at hi
      have hdi : d i = x ⟨i.1, lt_of_lt_of_le i.2 hlen⟩ := rfl
      linarith
    · rintro h c ⟨i, rfl⟩
      rw [evalLHS_linLe]
      simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        lt_of_lt_of_le i.2 hlen, ↓reduceDIte, map_neg, map_one, neg_mul, one_mul, map_zero]
      have hdi : d i = x ⟨i.1, lt_of_lt_of_le i.2 hlen⟩ := rfl
      linarith [h i]
  have h_sum : (∀ c ∈ linEq numVars ((List.finRange (n + 1)).map fun i => (i.1, 1)) 1,
      RatLP.evalLHS f c numVars x ≤ f c.rhs) ↔ ∑ i : Fin (n + 1), d i = 1 := by
    rw [evalLHS_linEq f]
    have hmap : (((List.finRange (n + 1)).map fun i => (i.1, (1 : ℚ))).map
        (fun t => if h : t.1 < numVars then f t.2 * x ⟨t.1, h⟩ else 0)).sum =
        ∑ i : Fin (n + 1), d i := by
      have hl : ∀ (l : List (Fin (n + 1))),
          ((l.map (fun i => (i.1, (1 : ℚ)))).map
            (fun t => if h : t.1 < numVars then f t.2 * x ⟨t.1, h⟩ else 0)).sum =
          (l.map d).sum := by
        intro l; induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, lt_of_lt_of_le a.2 hlen, ↓reduceDIte,
            map_one, one_mul, ih, d]
      rw [hl, ← Fin.sum_univ_def]
    rw [hmap, map_one]
  have h_sorted : (∀ c ∈ (List.finRange n).map (fun k => linLe numVars [(k.1 + 1, 1), (k.1, -1)] 0),
      RatLP.evalLHS f c numVars x ≤ f c.rhs) ↔ Antitone d := by
    simp only [List.mem_map, List.mem_finRange, true_and]
    constructor
    · intro h
      refine Fin.antitone_iff_succ_le.mpr ?_
      intro k
      have hk := h _ ⟨k, rfl⟩
      rw [evalLHS_linLe] at hk
      simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        lt_of_lt_of_le (Nat.add_lt_add_right k.2 1) hlen,
        lt_of_lt_of_le (Nat.lt_succ_of_lt k.2) hlen,
        ↓reduceDIte, map_one, map_neg, one_mul, neg_mul, map_zero] at hk
      have hs : d k.succ = x ⟨k.1 + 1, lt_of_lt_of_le (Nat.add_lt_add_right k.2 1) hlen⟩ := rfl
      have hc : d k.castSucc = x ⟨k.1, lt_of_lt_of_le (Nat.lt_succ_of_lt k.2) hlen⟩ := rfl
      linarith
    · rintro h c ⟨k, rfl⟩
      rw [evalLHS_linLe]
      simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        lt_of_lt_of_le (Nat.add_lt_add_right k.2 1) hlen,
        lt_of_lt_of_le (Nat.lt_succ_of_lt k.2) hlen,
        ↓reduceDIte, map_one, map_neg, one_mul, neg_mul, map_zero]
      have hle : d k.succ ≤ d k.castSucc := h (Fin.mk_le_mk.mpr (Nat.le_succ k.1))
      have hs : d k.succ = x ⟨k.1 + 1, lt_of_lt_of_le (Nat.add_lt_add_right k.2 1) hlen⟩ := rfl
      have hc : d k.castSucc = x ⟨k.1, lt_of_lt_of_le (Nat.lt_succ_of_lt k.2) hlen⟩ := rfl
      linarith
  have h_cap : (∀ c ∈ (List.finRange (n + 1)).map (fun i => linLe numVars [(i.1, 1)] capMQ),
      RatLP.evalLHS f c numVars x ≤ f c.rhs) ↔ ∀ i, d i ≤ f capMQ := by
    simp only [List.mem_map, List.mem_finRange, true_and]
    constructor
    · intro h i
      have hi := h _ ⟨i, rfl⟩
      rw [evalLHS_linLe] at hi
      simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        lt_of_lt_of_le i.2 hlen, ↓reduceDIte, map_one, one_mul] at hi
      exact hi
    · rintro h c ⟨i, rfl⟩
      rw [evalLHS_linLe]
      simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        lt_of_lt_of_le i.2 hlen, ↓reduceDIte, map_one, one_mul]
      exact h i
  have h_curve : (∀ c ∈ (List.finRange (n + 1)).flatMap (fun i =>
        if exceptionalTop && i.1 == 0 then
          linEq numVars [(0, 1)] capMQ ++
            [linLe numVars [(0, deltaQ)] (p 0), linLe numVars [] (1 - p 0)]
        else
          [linLe numVars [(i.1, deltaQ)] (p i),
           linLe numVars [(i.1, -1)] (-(invCurveMax S (p i)))]),
        RatLP.evalLHS f c numVars x ≤ f c.rhs) ↔
      ∀ i : Fin (n + 1),
        if exceptionalTop && i.1 == 0 then
          d 0 = f capMQ ∧ f deltaQ * d 0 ≤ f (p 0) ∧ f (p 0) ≤ 1
        else
          f deltaQ * d i ≤ f (p i) ∧ f (invCurveMax S (p i)) ≤ d i := by
    simp only [List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · intro h i
      split_ifs with htop
      · have h0 : ∀ c ∈ linEq numVars [(0, 1)] capMQ, RatLP.evalLHS f c numVars x ≤ f c.rhs :=
          fun c hc => h c ⟨i, by simp [htop, hc]⟩
        rw [evalLHS_linEq f] at h0
        simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          lt_of_lt_of_le (Nat.zero_lt_succ n) hlen, ↓reduceDIte, map_one, one_mul] at h0
        have h1 := h (linLe numVars [(0, deltaQ)] (p 0)) ⟨i, by simp [htop]⟩
        have h2 := h (linLe numVars [] (1 - p 0)) ⟨i, by simp [htop]⟩
        rw [evalLHS_linLe] at h1 h2
        simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          lt_of_lt_of_le (Nat.zero_lt_succ n) hlen, ↓reduceDIte, map_sub, map_one] at h1 h2
        refine ⟨h0, h1, by linarith⟩
      · have h1 := h (linLe numVars [(i.1, deltaQ)] (p i)) ⟨i, by simp [htop]⟩
        have h2 := h (linLe numVars [(i.1, -1)] (-(invCurveMax S (p i)))) ⟨i, by simp [htop]⟩
        rw [evalLHS_linLe] at h1 h2
        simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          lt_of_lt_of_le i.2 hlen, ↓reduceDIte, map_neg, map_one, neg_mul, one_mul] at h1 h2
        have hdi : d i = x ⟨i.1, lt_of_lt_of_le i.2 hlen⟩ := rfl
        exact ⟨h1, by linarith⟩
    · rintro h c ⟨i, hc⟩
      have hi := h i
      split_ifs at hi hc with htop
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with h_eq | rfl | rfl
        · refine (evalLHS_linEq f numVars [(0, 1)] capMQ x).mpr ?_ c h_eq
          simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            lt_of_lt_of_le (Nat.zero_lt_succ n) hlen, ↓reduceDIte, map_one, one_mul]
          exact hi.1
        · rw [evalLHS_linLe]
          simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            lt_of_lt_of_le (Nat.zero_lt_succ n) hlen, ↓reduceDIte]
          exact hi.2.1
        · rw [evalLHS_linLe]
          simp only [linLe_rhs, List.map_nil, List.sum_nil, map_sub, map_one]
          linarith [hi.2.2]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · rw [evalLHS_linLe]
          simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            lt_of_lt_of_le i.2 hlen, ↓reduceDIte]
          exact hi.1
        · rw [evalLHS_linLe]
          simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            lt_of_lt_of_le i.2 hlen, ↓reduceDIte, map_neg, map_one, neg_mul, one_mul]
          have hdi : d i = x ⟨i.1, lt_of_lt_of_le i.2 hlen⟩ := rfl
          linarith [hi.2]
  simp only [simplexAndCurveConstraints, List.mem_append, or_imp, forall_and]
  rw [h_nonneg, h_sum, h_sorted, h_cap, h_curve]
  simp only [d, and_assoc]

lemma fixedBoxConstraints_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : ℚ →+* K) (n numVars : ℕ) (hlen : n + 1 ≤ numVars) (fb : FixedBoxRegion)
    (kh khm kH : Fin (n + 2)) (x : Fin numVars → K) :
    (∀ c ∈ fixedBoxConstraints n numVars fb kh khm kH,
        RatLP.evalLHS f c numVars x ≤ f c.rhs) ↔
      (∀ j : Fin (n + 1),
        (j.1 < kh.1 → f fb.h ≤ x ⟨j.1, lt_of_lt_of_le j.2 hlen⟩) ∧
        (kh.1 ≤ j.1 → x ⟨j.1, lt_of_lt_of_le j.2 hlen⟩ ≤ f fb.h)) ∧
      (∀ j : Fin (n + 1),
        (j.1 < khm.1 → f fb.H_minus ≤ x ⟨j.1, lt_of_lt_of_le j.2 hlen⟩) ∧
        (khm.1 ≤ j.1 → x ⟨j.1, lt_of_lt_of_le j.2 hlen⟩ ≤ f fb.H_minus)) ∧
      (∀ j : Fin (n + 1),
        (j.1 < kH.1 → f fb.H ≤ x ⟨j.1, lt_of_lt_of_le j.2 hlen⟩) ∧
        (kH.1 ≤ j.1 → x ⟨j.1, lt_of_lt_of_le j.2 hlen⟩ ≤ f fb.H)) ∧
      f fb.l ≤ (∑ j : Fin (n + 1), if j.1 < kh.1 then x ⟨j.1, lt_of_lt_of_le j.2 hlen⟩ else 0) -
          (kh.1 : K) * f fb.h ∧
      (∑ j : Fin (n + 1), if j.1 < kh.1 then x ⟨j.1, lt_of_lt_of_le j.2 hlen⟩ else 0) -
          (kh.1 : K) * f fb.h ≤ f fb.U ∧
      (∑ j : Fin (n + 1), if j.1 < kH.1 then x ⟨j.1, lt_of_lt_of_le j.2 hlen⟩ else 0) -
          (kH.1 : K) * f fb.H ≤ f fb.V ∧
      (0 < fb.β →
        f fb.m ≤ (∑ j : Fin (n + 1), if j.1 < khm.1 then x ⟨j.1, lt_of_lt_of_le j.2 hlen⟩ else 0) -
          (khm.1 : K) * f fb.H_minus) := by
  have hneg_sum : ∀ k : ℕ,
      (((prefixTerms n k).map (fun t => (t.1, -t.2))).map
        (fun t => if h : t.1 < numVars then f t.2 * x ⟨t.1, h⟩ else 0)).sum =
      -(∑ j : Fin (n + 1), if j.1 < k then x ⟨j.1, lt_of_lt_of_le j.2 hlen⟩ else 0) := by
    intro k
    have hmap : (((prefixTerms n k).map (fun t => (t.1, -t.2))).map
        (fun t => if h : t.1 < numVars then f t.2 * x ⟨t.1, h⟩ else 0)).sum =
        -((prefixTerms n k).map (fun t => if h : t.1 < numVars then f t.2 * x ⟨t.1, h⟩ else 0)).sum := by
      induction (prefixTerms n k) with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        split_ifs <;> simp [map_neg, neg_mul]; ring
    rw [hmap, prefixTerms_sum f n numVars k hlen x]
  have h1 := constCutConstraints_iff f n numVars hlen fb.h kh x
  have h2 := constCutConstraints_iff f n numVars hlen fb.H_minus khm x
  have h3 := constCutConstraints_iff f n numVars hlen fb.H kH x
  have hb1 : RatLP.evalLHS f (linLe numVars ((prefixTerms n kh.1).map fun t => (t.1, -t.2))
        (-(fb.l + (kh.1 : ℚ) * fb.h))) numVars x ≤
      f (linLe numVars ((prefixTerms n kh.1).map fun t => (t.1, -t.2))
        (-(fb.l + (kh.1 : ℚ) * fb.h))).rhs ↔
      f fb.l ≤ (∑ j : Fin (n + 1), if j.1 < kh.1 then x ⟨j.1, lt_of_lt_of_le j.2 hlen⟩ else 0) -
        (kh.1 : K) * f fb.h := by
    rw [evalLHS_linLe, hneg_sum kh.1]
    simp only [linLe_rhs, map_neg, map_add, map_mul, map_natCast]
    constructor <;> intro h <;> linarith
  have hb2 : RatLP.evalLHS f (linLe numVars (prefixTerms n kh.1)
        (fb.U + (kh.1 : ℚ) * fb.h)) numVars x ≤
      f (linLe numVars (prefixTerms n kh.1)
        (fb.U + (kh.1 : ℚ) * fb.h)).rhs ↔
      (∑ j : Fin (n + 1), if j.1 < kh.1 then x ⟨j.1, lt_of_lt_of_le j.2 hlen⟩ else 0) -
        (kh.1 : K) * f fb.h ≤ f fb.U := by
    rw [evalLHS_linLe, prefixTerms_sum f n numVars kh.1 hlen x]
    simp only [linLe_rhs, map_add, map_mul, map_natCast]
    constructor <;> intro h <;> linarith
  have hb3 : RatLP.evalLHS f (linLe numVars (prefixTerms n kH.1)
        (fb.V + (kH.1 : ℚ) * fb.H)) numVars x ≤
      f (linLe numVars (prefixTerms n kH.1)
        (fb.V + (kH.1 : ℚ) * fb.H)).rhs ↔
      (∑ j : Fin (n + 1), if j.1 < kH.1 then x ⟨j.1, lt_of_lt_of_le j.2 hlen⟩ else 0) -
        (kH.1 : K) * f fb.H ≤ f fb.V := by
    rw [evalLHS_linLe, prefixTerms_sum f n numVars kH.1 hlen x]
    simp only [linLe_rhs, map_add, map_mul, map_natCast]
    constructor <;> intro h <;> linarith
  have hb4 : (∀ c ∈ (if 0 < fb.β then
        [linLe numVars ((prefixTerms n khm.1).map fun t => (t.1, -t.2))
          (-(fb.m + (khm.1 : ℚ) * fb.H_minus))] else []),
        RatLP.evalLHS f c numVars x ≤ f c.rhs) ↔
      (0 < fb.β →
        f fb.m ≤ (∑ j : Fin (n + 1), if j.1 < khm.1 then x ⟨j.1, lt_of_lt_of_le j.2 hlen⟩ else 0) -
          (khm.1 : K) * f fb.H_minus) := by
    by_cases hβ : 0 < fb.β
    · simp only [hβ, ↓reduceIte, List.mem_singleton, forall_eq, true_implies]
      rw [evalLHS_linLe, hneg_sum khm.1]
      simp only [linLe_rhs, map_neg, map_add, map_mul, map_natCast]
      constructor <;> intro h <;> linarith
    · simp [hβ]
  conv_lhs =>
    simp only [fixedBoxConstraints, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      or_imp, forall_and, forall_eq]
  rw [h1, h2, h3, hb1, hb2, hb3, hb4]
  simp only [and_assoc]

lemma movingBoxConstraints_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : ℚ →+* K) (n numVars mIdx : ℕ) (hlen : n + 1 + 3 * (mIdx + 1) ≤ numVars)
    (mb : MovingBoxRegion) (kgH kH : Fin (n + 2)) (x : Fin numVars → K) :
    (∀ c ∈ movingBoxConstraints n numVars mIdx mb kgH kH,
        RatLP.evalLHS f c numVars x ≤ f c.rhs) ↔
      let hIdx := (n + 1) + 3 * mIdx
      let uIdx := hIdx + 1
      let vIdx := hIdx + 2
      let H := x ⟨hIdx, by omega⟩
      let U := x ⟨uIdx, by omega⟩
      let V := x ⟨vIdx, by omega⟩
      let g := f mb.fam.triple.g
      let ν := f mb.fam.triple.ν
      let wbar := f mb.fam.triple.wbar
      (∀ j : Fin (n + 1),
        (j.1 < kgH.1 → g * H ≤ x ⟨j.1, by omega⟩) ∧
        (kgH.1 ≤ j.1 → x ⟨j.1, by omega⟩ ≤ g * H)) ∧
      (∀ j : Fin (n + 1),
        (j.1 < kH.1 → H ≤ x ⟨j.1, by omega⟩) ∧
        (kH.1 ≤ j.1 → x ⟨j.1, by omega⟩ ≤ H)) ∧
      U = (∑ j : Fin (n + 1), if j.1 < kgH.1 then x ⟨j.1, by omega⟩ else 0) - (kgH.1 : K) * (g * H) ∧
      V = (∑ j : Fin (n + 1), if j.1 < kH.1 then x ⟨j.1, by omega⟩ else 0) - (kH.1 : K) * H ∧
      V + ν * U = wbar ∧
      f mb.box.H0 ≤ H ∧ H ≤ f mb.box.H1 ∧ f mb.box.U0 ≤ U ∧ U ≤ f mb.box.U1 ∧
      f mb.a0 * (g * H) ≤ 1 - U ∧ 1 - U ≤ f mb.a1 * (g * H) ∧
      f mb.b0 * ((1 - g) * H) ≤ U - V ∧ U - V ≤ f mb.b1 * ((1 - g) * H) ∧
      (mb.b0 < 2 ∧ 1 ≤ n → x ⟨1, by omega⟩ ≤ H) := by
  dsimp only
  let hIdx := (n + 1) + 3 * mIdx
  let uIdx := hIdx + 1
  let vIdx := hIdx + 2
  let H := x ⟨hIdx, by omega⟩
  let U := x ⟨uIdx, by omega⟩
  let V := x ⟨vIdx, by omega⟩
  let g := f mb.fam.triple.g
  let ν := f mb.fam.triple.ν
  let wbar := f mb.fam.triple.wbar
  have hhIdx : hIdx < numVars := by omega
  have huIdx : uIdx < numVars := by omega
  have hvIdx : vIdx < numVars := by omega
  have h1n : ∀ hn : 1 ≤ n, 1 < numVars := fun hn => by omega
  have hlen0 : n + 1 ≤ numVars := by omega
  have hpref_sum : ∀ k : ℕ, (l : List (ℕ × ℚ)) →
      ((prefixTerms n k ++ l).map (fun t => if h : t.1 < numVars then f t.2 * x ⟨t.1, h⟩ else 0)).sum =
      (∑ j : Fin (n + 1), if j.1 < k then x ⟨j.1, lt_of_lt_of_le j.2 hlen0⟩ else 0) +
        (l.map (fun t => if h : t.1 < numVars then f t.2 * x ⟨t.1, h⟩ else 0)).sum := by
    intro k l
    rw [List.map_append, List.sum_append, prefixTerms_sum f n numVars k hlen0 x]
  have h_cutGH : (∀ c ∈ (List.finRange (n + 1)).map (fun j =>
        if j.1 < kgH.1 then linLe numVars [(hIdx, mb.fam.triple.g), (j.1, -1)] 0
        else linLe numVars [(j.1, 1), (hIdx, -mb.fam.triple.g)] 0),
        RatLP.evalLHS f c numVars x ≤ f c.rhs) ↔
      ∀ j : Fin (n + 1),
        (j.1 < kgH.1 → g * H ≤ x ⟨j.1, by omega⟩) ∧
        (kgH.1 ≤ j.1 → x ⟨j.1, by omega⟩ ≤ g * H) := by
    simp only [List.mem_map, List.mem_finRange, true_and]
    dsimp only [g, H]
    constructor
    · intro h j
      have hj := h _ ⟨j, rfl⟩
      by_cases hjk : j.1 < kgH.1
      · rw [if_pos hjk, evalLHS_linLe] at hj
        simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hhIdx, lt_of_lt_of_le j.2 hlen0, ↓reduceDIte, map_neg, map_one, neg_mul, one_mul,
          map_zero] at hj
        exact ⟨fun _ => by linarith, fun hk => by omega⟩
      · rw [if_neg hjk, evalLHS_linLe] at hj
        simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hhIdx, lt_of_lt_of_le j.2 hlen0, ↓reduceDIte, map_one, map_neg, one_mul, neg_mul,
          map_zero] at hj
        exact ⟨fun hk => absurd hk hjk, fun _ => by linarith⟩
    · rintro h c ⟨j, rfl⟩
      by_cases hjk : j.1 < kgH.1
      · rw [if_pos hjk, evalLHS_linLe]
        simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hhIdx, lt_of_lt_of_le j.2 hlen0, ↓reduceDIte, map_neg, map_one, neg_mul, one_mul,
          map_zero]
        linarith [(h j).1 hjk]
      · rw [if_neg hjk, evalLHS_linLe]
        simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hhIdx, lt_of_lt_of_le j.2 hlen0, ↓reduceDIte, map_one, map_neg, one_mul, neg_mul,
          map_zero]
        linarith [(h j).2 (Nat.le_of_not_lt hjk)]
  have h_cutH : (∀ c ∈ (List.finRange (n + 1)).map (fun j =>
        if j.1 < kH.1 then linLe numVars [(hIdx, 1), (j.1, -1)] 0
        else linLe numVars [(j.1, 1), (hIdx, -1)] 0),
        RatLP.evalLHS f c numVars x ≤ f c.rhs) ↔
      ∀ j : Fin (n + 1),
        (j.1 < kH.1 → H ≤ x ⟨j.1, by omega⟩) ∧
        (kH.1 ≤ j.1 → x ⟨j.1, by omega⟩ ≤ H) := by
    simp only [List.mem_map, List.mem_finRange, true_and]
    dsimp only [H]
    constructor
    · intro h j
      have hj := h _ ⟨j, rfl⟩
      by_cases hjk : j.1 < kH.1
      · rw [if_pos hjk, evalLHS_linLe] at hj
        simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hhIdx, lt_of_lt_of_le j.2 hlen0, ↓reduceDIte, map_one, map_neg, one_mul, neg_mul,
          map_zero] at hj
        exact ⟨fun _ => by linarith, fun hk => by omega⟩
      · rw [if_neg hjk, evalLHS_linLe] at hj
        simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hhIdx, lt_of_lt_of_le j.2 hlen0, ↓reduceDIte, map_one, map_neg, one_mul, neg_mul,
          map_zero] at hj
        exact ⟨fun hk => absurd hk hjk, fun _ => by linarith⟩
    · rintro h c ⟨j, rfl⟩
      by_cases hjk : j.1 < kH.1
      · rw [if_pos hjk, evalLHS_linLe]
        simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hhIdx, lt_of_lt_of_le j.2 hlen0, ↓reduceDIte, map_one, map_neg, one_mul, neg_mul,
          map_zero]
        linarith [(h j).1 hjk]
      · rw [if_neg hjk, evalLHS_linLe]
        simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hhIdx, lt_of_lt_of_le j.2 hlen0, ↓reduceDIte, map_one, map_neg, one_mul, neg_mul,
          map_zero]
        linarith [(h j).2 (Nat.le_of_not_lt hjk)]
  have h_eqU : (∀ c ∈ linEq numVars (prefixTerms n kgH.1 ++
        [(hIdx, -((kgH.1 : ℚ) * mb.fam.triple.g)), (uIdx, -1)]) 0,
        RatLP.evalLHS f c numVars x ≤ f c.rhs) ↔
      U = (∑ j : Fin (n + 1), if j.1 < kgH.1 then x ⟨j.1, by omega⟩ else 0) -
        (kgH.1 : K) * (g * H) := by
    rw [evalLHS_linEq f, hpref_sum]
    simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hhIdx, huIdx, ↓reduceDIte, map_neg, map_mul, map_natCast, map_one, map_zero,
      neg_mul, one_mul, mul_assoc]
    dsimp only [U, g, H]
    constructor <;> intro h <;> linarith
  have h_eqV : (∀ c ∈ linEq numVars (prefixTerms n kH.1 ++
        [(hIdx, -(kH.1 : ℚ)), (vIdx, -1)]) 0,
        RatLP.evalLHS f c numVars x ≤ f c.rhs) ↔
      V = (∑ j : Fin (n + 1), if j.1 < kH.1 then x ⟨j.1, by omega⟩ else 0) -
        (kH.1 : K) * H := by
    rw [evalLHS_linEq f, hpref_sum]
    simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hhIdx, hvIdx, ↓reduceDIte, map_neg, map_natCast, map_one, map_zero, neg_mul, one_mul]
    dsimp only [V, H]
    constructor <;> intro h <;> linarith
  have h_eqW : (∀ c ∈ linEq numVars [(vIdx, 1), (uIdx, mb.fam.triple.ν)] mb.fam.triple.wbar,
        RatLP.evalLHS f c numVars x ≤ f c.rhs) ↔
      V + ν * U = wbar := by
    rw [evalLHS_linEq f]
    simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hvIdx, huIdx, ↓reduceDIte, map_one, one_mul]
    rfl
  have h_box : (∀ c ∈ [linLe numVars [(hIdx, -1)] (-mb.box.H0),
        linLe numVars [(hIdx, 1)] mb.box.H1,
        linLe numVars [(uIdx, -1)] (-mb.box.U0),
        linLe numVars [(uIdx, 1)] mb.box.U1],
        RatLP.evalLHS f c numVars x ≤ f c.rhs) ↔
      f mb.box.H0 ≤ H ∧ H ≤ f mb.box.H1 ∧ f mb.box.U0 ≤ U ∧ U ≤ f mb.box.U1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [evalLHS_linLe, evalLHS_linLe, evalLHS_linLe, evalLHS_linLe]
    simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hhIdx, huIdx, ↓reduceDIte, map_neg, map_one, neg_mul, one_mul]
    dsimp only [H, U]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, h2, by linarith, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, h2, by linarith, h4⟩
  have h_cnt : (∀ c ∈ [linLe numVars [(hIdx, mb.a0 * mb.fam.triple.g), (uIdx, 1)] 1,
        linLe numVars [(hIdx, -(mb.a1 * mb.fam.triple.g)), (uIdx, -1)] (-1),
        linLe numVars [(hIdx, mb.b0 * (1 - mb.fam.triple.g)), (uIdx, -1), (vIdx, 1)] 0,
        linLe numVars [(hIdx, -(mb.b1 * (1 - mb.fam.triple.g))), (uIdx, 1), (vIdx, -1)] 0],
        RatLP.evalLHS f c numVars x ≤ f c.rhs) ↔
      f mb.a0 * (g * H) ≤ 1 - U ∧ 1 - U ≤ f mb.a1 * (g * H) ∧
      f mb.b0 * ((1 - g) * H) ≤ U - V ∧ U - V ≤ f mb.b1 * ((1 - g) * H) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [evalLHS_linLe, evalLHS_linLe, evalLHS_linLe, evalLHS_linLe]
    simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hhIdx, huIdx, hvIdx, ↓reduceDIte, map_neg, map_sub, map_mul, map_one, neg_mul, one_mul,
      map_zero, mul_assoc]
    dsimp only [H, U, V, g]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have h_sec : (∀ c ∈ (if mb.b0 < 2 ∧ 1 ≤ n then [linLe numVars [(1, 1), (hIdx, -1)] 0] else []),
        RatLP.evalLHS f c numVars x ≤ f c.rhs) ↔
      (mb.b0 < 2 ∧ 1 ≤ n → x ⟨1, by omega⟩ ≤ H) := by
    dsimp only [H]
    constructor
    · intro h hb
      have hc := h (linLe numVars [(1, 1), (hIdx, -1)] 0) (by simp [hb])
      rw [evalLHS_linLe] at hc
      simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        h1n hb.2, hhIdx, ↓reduceDIte, map_one, map_neg, one_mul, neg_mul, map_zero] at hc
      linarith
    · intro h c hc
      by_cases hb : mb.b0 < 2 ∧ 1 ≤ n
      · rw [if_pos hb, List.mem_singleton] at hc
        subst hc
        rw [evalLHS_linLe]
        simp only [linLe_rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          h1n hb.2, hhIdx, ↓reduceDIte, map_one, map_neg, one_mul, neg_mul, map_zero]
        linarith [h hb]
      · simp [hb] at hc
  conv_lhs =>
    simp only [movingBoxConstraints, List.mem_append, or_imp, forall_and]
  dsimp only [hIdx, uIdx, vIdx, H, U, V, g, ν, wbar] at h_cutGH h_cutH h_eqU h_eqV h_eqW h_box h_cnt h_sec
  rw [h_cutGH, h_cutH, h_eqU, h_eqV, h_eqW, h_box, h_cnt, h_sec]
  simp only [and_assoc]

lemma fixedBox_applies_of_constraints {n numVars : ℕ} (hlen : n + 1 ≤ numVars)
    (fb : FixedBoxRegion) (kh khm kH : Fin (n + 2)) (x : Fin numVars → ℝ)
    (hsmall : ∀ i : Fin (n + 1), x ⟨i.1, lt_of_lt_of_le i.2 hlen⟩ ≤ capM)
    (hc : ∀ c ∈ fixedBoxConstraints n numVars fb kh khm kH,
        RatLP.evalLHS (Rat.castHom ℝ) c numVars x ≤ (c.rhs : ℝ)) :
    fb.applies (fun i => x ⟨i.1, lt_of_lt_of_le i.2 hlen⟩) := by
  have h := (fixedBoxConstraints_iff (Rat.castHom ℝ) n numVars hlen fb kh khm kH x).mp hc
  rcases h with ⟨hkh, hkhm, hkH, hl, hU, hV, hm⟩
  let d : Fin (n + 1) → ℝ := fun i => x ⟨i.1, lt_of_lt_of_le i.2 hlen⟩
  refine ⟨hsmall, ?_, ?_, ?_, fun hβ => ?_⟩
  · rw [excess_eq_cutSum d (fb.h : ℝ) kh (fun j hj => (hkh j).1 hj) (fun j hj => (hkh j).2 hj)]
    exact hl
  · rw [excess_eq_cutSum d (fb.h : ℝ) kh (fun j hj => (hkh j).1 hj) (fun j hj => (hkh j).2 hj)]
    exact hU
  · rw [excess_eq_cutSum d (fb.H : ℝ) kH (fun j hj => (hkH j).1 hj) (fun j hj => (hkH j).2 hj)]
    exact hV
  · rw [excess_eq_cutSum d (fb.H_minus : ℝ) khm (fun j hj => (hkhm j).1 hj) (fun j hj => (hkhm j).2 hj)]
    exact hm hβ

lemma movingBox_applies_of_constraints {n numVars mIdx : ℕ}
    (hlen : n + 1 + 3 * (mIdx + 1) ≤ numVars)
    (mb : MovingBoxRegion) (kgH kH : Fin (n + 2)) (x : Fin numVars → ℝ)
    (hanti : Antitone (fun i : Fin (n + 1) => x ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩))
    (hsmall : ∀ i : Fin (n + 1), x ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩ ≤ capM)
    (hc : ∀ c ∈ movingBoxConstraints n numVars mIdx mb kgH kH,
        RatLP.evalLHS (Rat.castHom ℝ) c numVars x ≤ (c.rhs : ℝ)) :
    mb.applies (fun i : Fin (n + 1) => x ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩) := by
  have h := (movingBoxConstraints_iff (Rat.castHom ℝ) n numVars mIdx hlen mb kgH kH x).mp hc
  dsimp only [castHom_eq] at h
  rcases h with ⟨hkgH, hkH, hU, hV, hW, hH0, hH1, hU0, hU1, ha0, ha1, hb0, hb1, hsec⟩
  let d : Fin (n + 1) → ℝ := fun i => x ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩
  let H := x ⟨n + 1 + 3 * mIdx, by omega⟩
  let U := x ⟨n + 1 + 3 * mIdx + 1, by omega⟩
  let V := x ⟨n + 1 + 3 * mIdx + 2, by omega⟩
  have hH0_pos : (0 : ℝ) < mb.box.H0 := by
    simp only [FrozenGridBox.H0, frozenMinH, frozenGridSpacing]
    positivity
  refine ⟨hsmall, H, U, V, lt_of_lt_of_le hH0_pos hH0, ?_, ?_, hW, ⟨hH0, hH1, hU0, hU1⟩,
    ha0, ha1, hb0, hb1, fun hmb j₁ j₂ hne hlt => ?_⟩
  · rw [excess_eq_cutSum d ((mb.fam.triple.g : ℝ) * H) kgH
      (fun j hj => (hkgH j).1 hj) (fun j hj => (hkgH j).2 hj)]
    exact hU
  · rw [excess_eq_cutSum d H kH (fun j hj => (hkH j).1 hj) (fun j hj => (hkH j).2 hj)]
    exact hV
  · rcases n with _ | n'
    · exfalso; exact hne (Fin.ext (by omega))
    · have h1le : 1 ≤ n' + 1 := by omega
      have hd1 : d 1 ≤ H := hsec ⟨hmb, h1le⟩
      have hj₁_zero : j₁ = 0 := by
        by_contra hj₁_nz
        have h1j₁ : (1 : Fin (n' + 2)) ≤ j₁ :=
          Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h => hj₁_nz (Fin.ext h)))
        have := (hanti h1j₁).trans hd1
        linarith
      subst hj₁_zero
      have h1j₂ : (1 : Fin (n' + 2)) ≤ j₂ :=
        Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h => hne.symm (Fin.ext h)))
      exact (hanti h1j₂).trans hd1

lemma enumRegionConstraints_sound (n numVars : ℕ) :
    ∀ (mIdx : ℕ) (S : List RegionRule) (cstrs : List RatLinIneq)
      (hlen : n + 1 + 3 * (mIdx + movingCount S) ≤ numVars),
      cstrs ∈ enumRegionConstraints n numVars mIdx S →
      ∀ (x : Fin numVars → ℝ),
        Antitone (fun i : Fin (n + 1) => x ⟨i.1, lt_of_lt_of_le i.2 ((Nat.le_add_right _ _).trans hlen)⟩) →
        (∀ i : Fin (n + 1), x ⟨i.1, lt_of_lt_of_le i.2 ((Nat.le_add_right _ _).trans hlen)⟩ ≤ capM) →
        (∀ c ∈ cstrs, RatLP.evalLHS (Rat.castHom ℝ) c numVars x ≤ (c.rhs : ℝ)) →
        ∀ r ∈ S, r.applies (fun i => x ⟨i.1, lt_of_lt_of_le i.2 ((Nat.le_add_right _ _).trans hlen)⟩) := by
  intro mIdx S
  induction S generalizing mIdx with
  | nil =>
    intro _ _ _ _ _ _ _ r hr; cases hr
  | cons hd tl ih =>
    intro cstrs hlen hcstrs x hanti hsmall hsat r hr
    cases hd with
    | fixed fb =>
      simp only [enumRegionConstraints, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_map] at hcstrs
      rcases hcstrs with ⟨kh, khm, kH, tail, htail, rfl⟩
      rcases List.mem_cons.mp hr with rfl | hrtl
      · exact fixedBox_applies_of_constraints ((Nat.le_add_right _ _).trans hlen) fb kh khm kH x hsmall
          fun c hc => hsat c (List.mem_append_left _ hc)
      · have hlen' : n + 1 + 3 * (mIdx + movingCount tl) ≤ numVars := by
          simpa [movingCount] using hlen
        exact ih mIdx tail hlen' htail x hanti hsmall
          (fun c hc => hsat c (List.mem_append_right _ hc)) r hrtl
    | moving mb =>
      simp only [enumRegionConstraints, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_map] at hcstrs
      rcases hcstrs with ⟨kgH, kH, tail, htail, rfl⟩
      rcases List.mem_cons.mp hr with rfl | hrtl
      · have hlen1 : n + 1 + 3 * (mIdx + 1) ≤ numVars := by
          simp only [movingCount] at hlen; omega
        exact movingBox_applies_of_constraints hlen1 mb kgH kH x hanti hsmall
          fun c hc => hsat c (List.mem_append_left _ hc)
      · have hlen' : n + 1 + 3 * (mIdx + 1 + movingCount tl) ≤ numVars := by
          simp only [movingCount] at hlen; omega
        exact ih (mIdx + 1) tail hlen' htail x hanti hsmall
          (fun c hc => hsat c (List.mem_append_right _ hc)) r hrtl

lemma trial_feasibleReal_sound (rules : List RegionRule) (hvalid : ValidRegionCollection rules)
    (inp : SortedSimplexInput) (lp : RatLP) (hlp : lp ∈ enumerateTrials rules inp.n inp.p)
    (x : Fin lp.numVars → ℝ) (hfeas : lp.FeasibleReal x) :
    ∃ hlen : inp.n + 1 ≤ lp.numVars,
      let d : Fin (inp.n + 1) → ℝ := fun i => x ⟨i.1, lt_of_lt_of_le i.2 hlen⟩
      d ∈ stdSimplex ℝ (Fin (inp.n + 1)) ∧
      Antitone d ∧
      ∀ i : Fin (inp.n + 1),
        delta * d i ≤ (inp.p i : ℝ) ∧ (inp.p i : ℝ) ≤ upperEnd rules d i := by
  simp only [enumerateTrials, List.mem_append, List.mem_flatMap,
    List.mem_filter, List.mem_sublists, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hlp
  rcases hlp with rfl | ⟨S, ⟨⟨hSsub, hSne_b⟩, exceptionalTop, _, cstrs, hcstrs, rfl⟩⟩
  · refine ⟨le_rfl, ?_⟩
    change Fin (inp.n + 1) → ℝ at x
    obtain ⟨hmem, hanti, hdm, ht1, ht2, hr⟩ :=
      (dominantTrial_feasibleReal_iff inp.n inp.p x).mp hfeas
    refine ⟨hmem, hanti, fun i => ?_⟩
    have hdom_ex : ∃ j, capM ≤ x j := ⟨0, hdm⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · refine ⟨ht1, ht2.trans (le_upperEnd_of_mem rules x 0 ?_)⟩
      left
      refine ⟨hdom_ex, ?_⟩
      simp [dominantUpperEnd, hdm]
    · have hk := hr k
      have hk_nn : 0 ≤ delta * x k.succ := mul_nonneg delta_pos.le (hmem.1 k.succ)
      have hlt : x k.succ < capM := (dominant_unique_large x hmem hanti hdom_ex).2 k.succ (Fin.succ_ne_zero k)
      refine ⟨hk.le, le_upperEnd_of_mem rules x k.succ ?_⟩
      left
      refine ⟨hdom_ex, ?_⟩
      simp only [dominantUpperEnd, if_neg (not_le.mpr hlt)]
      exact hk.symm
  · have hlen : inp.n + 1 ≤ inp.n + 1 + 3 * movingCount S := Nat.le_add_right _ _
    refine ⟨hlen, ?_⟩
    dsimp only
    let d : Fin (inp.n + 1) → ℝ := fun i => x ⟨i.1, lt_of_lt_of_le i.2 hlen⟩
    have hbase : ∀ c ∈ simplexAndCurveConstraints inp.n (inp.n + 1 + 3 * movingCount S) S
        exceptionalTop inp.p, RatLP.evalLHS (Rat.castHom ℝ) c _ x ≤ (c.rhs : ℝ) :=
      fun c hc => hfeas c (List.mem_append_left _ hc)
    have hcstrs_sat : ∀ c ∈ cstrs, RatLP.evalLHS (Rat.castHom ℝ) c _ x ≤ (c.rhs : ℝ) :=
      fun c hc => hfeas c (List.mem_append_right _ hc)
    obtain ⟨hnn, hsum, hanti, hsmall, hcurve⟩ :=
      (simplexAndCurveConstraints_iff (Rat.castHom ℝ) inp.n (inp.n + 1 + 3 * movingCount S)
        hlen S exceptionalTop inp.p x).mp hbase
    dsimp only [castHom_eq] at hnn hsum hanti hsmall hcurve
    have hS_applies : ∀ r ∈ S, r.applies d :=
      enumRegionConstraints_sound inp.n (inp.n + 1 + 3 * movingCount S) 0 S cstrs
        (by simp) hcstrs x hanti hsmall hcstrs_sat
    have hS_ne : S ≠ [] := by
      intro h; subst h; simp at hSne_b
    have hS_val : ∀ r ∈ S, r.Valid := fun r hr => hvalid.1 r (hSsub.subset hr)
    refine ⟨⟨hnn, hsum⟩, hanti, fun i => ?_⟩
    have hi := hcurve i
    split_ifs at hi with htop
    · have hi0 : i = 0 := Fin.ext (Bool.and_eq_true_iff.mp htop |>.2 |> eq_of_beq)
      subst hi0
      have hd0 : d 0 = capM := hi.1
      refine ⟨hi.2.1, hi.2.2.trans (le_upperEnd_of_mem rules d 0 ?_)⟩
      left
      refine ⟨⟨0, hd0.ge⟩, ?_⟩
      simp only [dominantUpperEnd, if_pos hd0.ge]
    · refine ⟨hi.1, ?_⟩
      have hinv : ∃ r ∈ S, (inp.p i : ℝ) ≤ r.curve (d i) :=
        (invCurveMax_le_iff S hS_ne hS_val (hnn i) (inp.p_nonneg i)).mp hi.2
      obtain ⟨r, hr, hrc⟩ := hinv
      exact hrc.trans (le_upperEnd_of_mem rules d i (Or.inr ⟨r, hSsub.subset hr, hS_applies r hr, rfl⟩))

lemma trial_feasibleRat_sound (rules : List RegionRule) (hvalid : ValidRegionCollection rules)
    (inp : SortedSimplexInput) (lp : RatLP) (hlp : lp ∈ enumerateTrials rules inp.n inp.p)
    (x : Fin lp.numVars → ℚ) (hfeas : lp.FeasibleRat x) :
    ∃ hlen : inp.n + 1 ≤ lp.numVars,
      let d : Fin (inp.n + 1) → ℚ := fun i => x ⟨i.1, lt_of_lt_of_le i.2 hlen⟩
      d ∈ stdSimplex ℚ (Fin (inp.n + 1)) ∧
      Antitone d ∧
      ∀ i : Fin (inp.n + 1),
        delta * (d i : ℝ) ≤ (inp.p i : ℝ) ∧
        (inp.p i : ℝ) ≤ upperEnd rules (fun j => (d j : ℝ)) i := by
  have hfeasR : lp.FeasibleReal (fun j => (x j : ℝ)) := by
    intro c hc
    have hq := hfeas c hc
    have hlhs : RatLP.evalLHS (fun q => (q : ℝ)) c lp.numVars (fun j => (x j : ℝ)) =
        ((RatLP.evalLHS id c lp.numVars x : ℚ) : ℝ) := by
      simp only [RatLP.evalLHS, id_eq]
      push_cast; rfl
    rw [hlhs]
    exact Rat.cast_le.mpr hq
  obtain ⟨hlen, hmemR, hantiR, hbnd⟩ := trial_feasibleReal_sound rules hvalid inp lp hlp _ hfeasR
  refine ⟨hlen, ⟨fun i => Rat.cast_nonneg.mp (hmemR.1 i), ?_⟩,
    fun i j hij => Rat.cast_le.mp (hantiR hij), hbnd⟩
  have hsum : ((∑ i : Fin (inp.n + 1), x ⟨i.1, lt_of_lt_of_le i.2 hlen⟩ : ℚ) : ℝ) = 1 := by
    push_cast; exact hmemR.2
  exact Rat.cast_injective (hsum.trans Rat.cast_one.symm)

private noncomputable def buildMovingAux (n : ℕ) (d : Fin (n + 1) → ℝ) :
    (S : List RegionRule) → (∀ r ∈ S, r.applies d) → List ℝ
  | [], _ => []
  | .fixed _ :: rest, h => buildMovingAux n d rest (fun r hr => h r (by simp [hr]))
  | .moving mb :: rest, h =>
    let hap : mb.applies d := h (.moving mb) (by simp)
    let H := Classical.choose hap.2
    let U := Classical.choose (Classical.choose_spec hap.2)
    let V := Classical.choose (Classical.choose_spec (Classical.choose_spec hap.2))
    [H, U, V] ++ buildMovingAux n d rest (fun r hr => h r (by simp [hr]))

private lemma buildMovingAux_length (n : ℕ) (d : Fin (n + 1) → ℝ) :
    ∀ (S : List RegionRule) (h : ∀ r ∈ S, r.applies d),
      (buildMovingAux n d S h).length = 3 * movingCount S
  | [], _ => by simp [buildMovingAux, movingCount]
  | .fixed fb :: rest, h => by
    simpa [buildMovingAux, movingCount] using buildMovingAux_length n d rest _
  | .moving mb :: rest, h => by
    have ih := buildMovingAux_length n d rest (fun r hr => h r (by simp [hr]))
    simp only [buildMovingAux, movingCount, List.length_append, List.length_cons, List.length_nil]
    omega

private lemma enumRegionConstraints_complete_aux (n numVars : ℕ)
    (d : Fin (n + 1) → ℝ) (hanti : Antitone d) :
    ∀ (S : List RegionRule) (mIdx : ℕ) (h : ∀ r ∈ S, r.applies d)
      (x : Fin numVars → ℝ)
      (hlen : n + 1 + 3 * (mIdx + movingCount S) ≤ numVars)
      (_ : ∀ i : Fin (n + 1), x ⟨i.1, by omega⟩ = d i)
      (_ : ∀ j : Fin (3 * movingCount S),
        x ⟨n + 1 + 3 * mIdx + j.1, by omega⟩ = (buildMovingAux n d S h)[j.1]'(by rw [buildMovingAux_length]; exact j.2)),
      ∃ cstrs ∈ enumRegionConstraints n numVars mIdx S,
        ∀ c ∈ cstrs, RatLP.evalLHS (Rat.castHom ℝ) c numVars x ≤ (c.rhs : ℝ) := by
  intro S
  induction S with
  | nil =>
    intro mIdx _ _ _ _ _
    exact ⟨[], by simp [enumRegionConstraints], fun _ hc => by cases hc⟩
  | cons r rest ih =>
    intro mIdx h x hlen hd haux
    cases r with
    | fixed fb =>
      have hap : fb.applies d := h (.fixed fb) (by simp)
      rcases hap with ⟨_, hl, hU, hV, hm⟩
      obtain ⟨kh, hkh1, hkh2⟩ := exists_cut_for_antitone d hanti (fb.h : ℝ)
      obtain ⟨khm, hkhm1, hkhm2⟩ := exists_cut_for_antitone d hanti (fb.H_minus : ℝ)
      obtain ⟨kH, hkH1, hkH2⟩ := exists_cut_for_antitone d hanti (fb.H : ℝ)
      have hlen' : n + 1 + 3 * (mIdx + movingCount rest) ≤ numVars := by
        simpa [movingCount] using hlen
      have haux' : ∀ j : Fin (3 * movingCount rest),
          x ⟨n + 1 + 3 * mIdx + j.1, by omega⟩ =
            (buildMovingAux n d rest (fun r hr => h r (by simp [hr])))[j.1]'(by
              rw [buildMovingAux_length]; exact j.2) := fun j => haux j
      obtain ⟨tail, htail_mem, htail_sat⟩ :=
        ih mIdx (fun r hr => h r (by simp [hr])) x hlen' hd haux'
      refine ⟨fixedBoxConstraints n numVars fb kh khm kH ++ tail, ?_, ?_⟩
      · simp only [enumRegionConstraints, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
        exact ⟨kh, khm, kH, tail, htail_mem, rfl⟩
      · intro c hc
        rcases List.mem_append.mp hc with hfb | htl
        · refine (fixedBoxConstraints_iff (Rat.castHom ℝ) n numVars ((Nat.le_add_right _ _).trans hlen) fb kh khm kH x).mpr
            ⟨?_, ?_, ?_, ?_, ?_, ?_, fun hβ => ?_⟩ c hfb
          · intro j; rw [hd j]; exact ⟨hkh1 j, hkh2 j⟩
          · intro j; rw [hd j]; exact ⟨hkhm1 j, hkhm2 j⟩
          · intro j; rw [hd j]; exact ⟨hkH1 j, hkH2 j⟩
          · simp only [castHom_eq]
            have hsum : (∑ j : Fin (n + 1), if j.1 < kh.1 then x ⟨j.1, by omega⟩ else 0) =
                ∑ j : Fin (n + 1), if j.1 < kh.1 then d j else 0 :=
              Finset.sum_congr rfl fun j _ => by split_ifs <;> [exact hd j; rfl]
            rw [hsum, ← excess_eq_cutSum d (fb.h : ℝ) kh hkh1 hkh2]
            exact hl
          · simp only [castHom_eq]
            have hsum : (∑ j : Fin (n + 1), if j.1 < kh.1 then x ⟨j.1, by omega⟩ else 0) =
                ∑ j : Fin (n + 1), if j.1 < kh.1 then d j else 0 :=
              Finset.sum_congr rfl fun j _ => by split_ifs <;> [exact hd j; rfl]
            rw [hsum, ← excess_eq_cutSum d (fb.h : ℝ) kh hkh1 hkh2]
            exact hU
          · simp only [castHom_eq]
            have hsum : (∑ j : Fin (n + 1), if j.1 < kH.1 then x ⟨j.1, by omega⟩ else 0) =
                ∑ j : Fin (n + 1), if j.1 < kH.1 then d j else 0 :=
              Finset.sum_congr rfl fun j _ => by split_ifs <;> [exact hd j; rfl]
            rw [hsum, ← excess_eq_cutSum d (fb.H : ℝ) kH hkH1 hkH2]
            exact hV
          · simp only [castHom_eq]
            have hsum : (∑ j : Fin (n + 1), if j.1 < khm.1 then x ⟨j.1, by omega⟩ else 0) =
                ∑ j : Fin (n + 1), if j.1 < khm.1 then d j else 0 :=
              Finset.sum_congr rfl fun j _ => by split_ifs <;> [exact hd j; rfl]
            rw [hsum, ← excess_eq_cutSum d (fb.H_minus : ℝ) khm hkhm1 hkhm2]
            exact hm hβ
        · exact htail_sat c htl
    | moving mb =>
      have hap : mb.applies d := h (.moving mb) (by simp)
      let H := Classical.choose hap.2
      let U := Classical.choose (Classical.choose_spec hap.2)
      let V := Classical.choose (Classical.choose_spec (Classical.choose_spec hap.2))
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hap.2))
      rcases hspec with ⟨_, hU_eq, hV_eq, hW_eq, hbox, ha0, ha1, hb0, hb1, hsec⟩
      obtain ⟨kgH, hkgH1, hkgH2⟩ := exists_cut_for_antitone d hanti ((mb.fam.triple.g : ℝ) * H)
      obtain ⟨kH, hkH1, hkH2⟩ := exists_cut_for_antitone d hanti H
      have hlen' : n + 1 + 3 * (mIdx + 1 + movingCount rest) ≤ numVars := by
        simp only [movingCount] at hlen; omega
      have hmc : 3 + 3 * movingCount rest = 3 * movingCount (RegionRule.moving mb :: rest) := by
        simp only [movingCount]; omega
      have hxH : x ⟨n + 1 + 3 * mIdx, by omega⟩ = H := by
        have h0 := haux ⟨0, by omega⟩
        simp only [buildMovingAux, List.cons_append, List.getElem_cons_zero] at h0
        exact h0
      have hxU : x ⟨n + 1 + 3 * mIdx + 1, by omega⟩ = U := by
        have h1 := haux ⟨1, by omega⟩
        simp only [buildMovingAux, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at h1
        exact h1
      have hxV : x ⟨n + 1 + 3 * mIdx + 2, by omega⟩ = V := by
        have h2 := haux ⟨2, by omega⟩
        simp only [buildMovingAux, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at h2
        exact h2
      have haux' : ∀ j : Fin (3 * movingCount rest),
          x ⟨n + 1 + 3 * (mIdx + 1) + j.1, by omega⟩ =
            (buildMovingAux n d rest (fun r hr => h r (by simp [hr])))[j.1]'(by
              rw [buildMovingAux_length]; exact j.2) := by
        intro j
        have hj := haux ⟨3 + j.1, by omega⟩
        have hidx : n + 1 + 3 * (mIdx + 1) + j.1 = n + 1 + 3 * mIdx + (3 + j.1) := by omega
        simp only [hidx, hj]
        simp only [buildMovingAux]
        rw [List.getElem_append_right (by simp)]
        simp
      obtain ⟨tail, htail_mem, htail_sat⟩ :=
        ih (mIdx + 1) (fun r hr => h r (by simp [hr])) x hlen' hd haux'
      refine ⟨movingBoxConstraints n numVars mIdx mb kgH kH ++ tail, ?_, ?_⟩
      · simp only [enumRegionConstraints, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
        exact ⟨kgH, kH, tail, htail_mem, rfl⟩
      · intro c hc
        rcases List.mem_append.mp hc with hmb | htl
        · have hlen1 : n + 1 + 3 * (mIdx + 1) ≤ numVars := by omega
          refine (movingBoxConstraints_iff (Rat.castHom ℝ) n numVars mIdx hlen1 mb kgH kH x).mpr
            ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ c hmb
          · intro j; rw [hd j, hxH]; exact ⟨hkgH1 j, hkgH2 j⟩
          · intro j; rw [hd j, hxH]; exact ⟨hkH1 j, hkH2 j⟩
          · simp only [castHom_eq]; rw [hxU, hxH]
            have hsum : (∑ j : Fin (n + 1), if j.1 < kgH.1 then x ⟨j.1, by omega⟩ else 0) =
                ∑ j : Fin (n + 1), if j.1 < kgH.1 then d j else 0 :=
              Finset.sum_congr rfl fun j _ => by split_ifs <;> [exact hd j; rfl]
            rw [hsum, ← excess_eq_cutSum d ((mb.fam.triple.g : ℝ) * H) kgH hkgH1 hkgH2]
            exact hU_eq
          · rw [hxV, hxH]
            have hsum : (∑ j : Fin (n + 1), if j.1 < kH.1 then x ⟨j.1, by omega⟩ else 0) =
                ∑ j : Fin (n + 1), if j.1 < kH.1 then d j else 0 :=
              Finset.sum_congr rfl fun j _ => by split_ifs <;> [exact hd j; rfl]
            rw [hsum, ← excess_eq_cutSum d H kH hkH1 hkH2]
            exact hV_eq
          · simp only [castHom_eq]; rw [hxV, hxU]; exact hW_eq
          · simp only [castHom_eq]; rw [hxH]; exact hbox.1
          · simp only [castHom_eq]; rw [hxH]; exact hbox.2.1
          · simp only [castHom_eq]; rw [hxU]; exact hbox.2.2.1
          · simp only [castHom_eq]; rw [hxU]; exact hbox.2.2.2
          · simp only [castHom_eq]; rw [hxH, hxU]; exact ha0
          · simp only [castHom_eq]; rw [hxH, hxU]; exact ha1
          · simp only [castHom_eq]; rw [hxH, hxU, hxV]; exact hb0
          · simp only [castHom_eq]; rw [hxH, hxU, hxV]; exact hb1
          · rintro ⟨hb_lt, hn1⟩
            rcases n with _ | n'
            · omega
            · rw [hxH, hd ⟨1, by omega⟩]
              by_contra hlt
              push_neg at hlt
              have h1eq : (⟨1, by omega⟩ : Fin (n' + 2)) = 1 := Fin.ext (by simp)
              rw [h1eq] at hlt
              have h01 : (0 : Fin (n' + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)
              have hd0 : H < d 0 := lt_of_lt_of_le hlt (hanti (Fin.zero_le 1))
              exact not_le_of_gt hlt (hsec hb_lt 0 1 h01 hd0)
        · exact htail_sat c htl

lemma part1_completeness (rules : List RegionRule) (hvalid : ValidRegionCollection rules)
    (inp : SortedSimplexInput) (dStar : Fin (inp.n + 1) → ℝ)
    (hd : dStar ∈ stdSimplex ℝ (Fin (inp.n + 1))) (hanti : Antitone dStar)
    (hbnd : ∀ i : Fin (inp.n + 1),
      delta * dStar i ≤ (inp.p i : ℝ) ∧ (inp.p i : ℝ) ≤ upperEnd rules dStar i) :
    ∃ lp ∈ enumerateTrials rules inp.n inp.p,
      ∃ x : Fin lp.numVars → ℝ,
        lp.FeasibleReal x ∧
        ∃ hlen : inp.n + 1 ≤ lp.numVars,
          ∀ i : Fin (inp.n + 1), x ⟨i.1, lt_of_lt_of_le i.2 hlen⟩ = dStar i := by
  by_cases hdom_case : (∃ j, capM ≤ dStar j) ∧
      (∀ i : Fin inp.n, (inp.p i.succ : ℝ) = delta * dStar i.succ)
  · refine ⟨dominantTrial inp.n inp.p, by simp [enumerateTrials], dStar, ?_, le_rfl, fun _ => rfl⟩
    refine (dominantTrial_feasibleReal_iff inp.n inp.p dStar).mpr ?_
    have hd0 := (dominant_unique_large dStar hd hanti hdom_case.1).1
    have hp0 : (inp.p 0 : ℝ) ≤ 1 := by
      calc (inp.p 0 : ℝ) ≤ ∑ i : Fin (inp.n + 1), (inp.p i : ℝ) :=
            Finset.single_le_sum (fun i _ => Rat.cast_nonneg.mpr (inp.p_nonneg i)) (Finset.mem_univ 0)
        _ = 1 := by exact_mod_cast inp.p_sum
    refine ⟨hd, hanti, hd0, (hbnd 0).1, hp0, fun i => (hdom_case.2 i).symm⟩
  · have hsmall : ∀ i : Fin (inp.n + 1), dStar i ≤ capM := by
      by_contra hnot
      push_neg at hnot
      obtain ⟨j0, hj0⟩ := hnot
      have hdom_ex : ∃ j, capM ≤ dStar j := ⟨j0, hj0.le⟩
      have hd0 : capM < dStar 0 := hj0.trans_le (hanti (Fin.zero_le j0))
      have hno_rule : ∀ r ∈ rules, ¬ r.applies dStar := by
        intro r _ hap
        have hsm : ∀ i, dStar i ≤ capM := by
          cases r with
          | fixed fb => exact hap.1
          | moving mb => exact hap.1
        linarith [hsm 0]
      have hrest : ∀ i : Fin inp.n, (inp.p i.succ : ℝ) = delta * dStar i.succ := by
        intro i
        have hlt : dStar i.succ < capM :=
          (dominant_unique_large dStar hd hanti hdom_ex).2 i.succ (Fin.succ_ne_zero i)
        have hset : offeredUpperEnds rules dStar i.succ = { delta * dStar i.succ } := by
          ext y
          simp only [offeredUpperEnds, Set.mem_setOf_eq, Set.mem_singleton_iff]
          constructor
          · rintro (⟨_, rfl⟩ | ⟨r, hr, hap, _⟩)
            · simp [dominantUpperEnd, not_le.mpr hlt]
            · exact absurd hap (hno_rule r hr)
          · rintro rfl
            left; refine ⟨hdom_ex, ?_⟩; simp [dominantUpperEnd, not_le.mpr hlt]
        have hsup : upperEnd rules dStar i.succ = delta * dStar i.succ := by
          simp [upperEnd, hset]
        linarith [(hbnd i.succ).1, (hbnd i.succ).2, hsup]
      exact hdom_case ⟨hdom_ex, hrest⟩
    classical
    let S := rules.filter (fun r => decide (r.applies dStar))
    have hSsub : S ⊆ rules := List.filter_sublist.subset
    have hS_sublist : S ∈ rules.sublists := List.mem_sublists.mpr (List.filter_sublist)
    obtain ⟨r0, hr0, hr0_ap⟩ := hvalid.2.1 inp.n dStar hd hsmall
    have hSne : S ≠ [] := by
      intro h
      have hmem : r0 ∈ S := List.mem_filter.mpr ⟨hr0, decide_eq_true hr0_ap⟩
      rw [h] at hmem
      cases hmem
    have hSne_b : (!S.isEmpty) = true := by
      cases hSeq : S with
      | nil => exact absurd hSeq hSne
      | cons _ _ => rfl
    have hS_ap : ∀ r ∈ S, r.applies dStar := fun r hr =>
      of_decide_eq_true (List.mem_filter.mp hr).2
    have hS_val : ∀ r ∈ S, r.Valid := fun r hr => hvalid.1 r (hSsub hr)
    let exceptionalTop : Bool := decide (dStar 0 = capM)
    let numVars := inp.n + 1 + 3 * movingCount S
    let aux := buildMovingAux inp.n dStar S hS_ap
    have haux_len : aux.length = 3 * movingCount S := buildMovingAux_length inp.n dStar S hS_ap
    let x : Fin numVars → ℝ := fun k =>
      if hk : k.1 < inp.n + 1 then dStar ⟨k.1, hk⟩ else aux.getD (k.1 - (inp.n + 1)) 0
    have hxd : ∀ i : Fin (inp.n + 1), x ⟨i.1, by omega⟩ = dStar i := fun i => by
      dsimp only [x]
      exact dif_pos i.2
    have hxaux : ∀ j : Fin (3 * movingCount S),
        x ⟨inp.n + 1 + 3 * 0 + j.1, by omega⟩ = aux[j.1]'(by rw [haux_len]; exact j.2) := by
      intro j
      have hge : ¬ (inp.n + 1 + 3 * 0 + j.1 < inp.n + 1) := by omega
      simp only [x, dif_neg hge]
      have hsub : inp.n + 1 + 3 * 0 + j.1 - (inp.n + 1) = j.1 := by omega
      rw [hsub, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [haux_len]; exact j.2)]
      rfl
    obtain ⟨cstrs, hcstrs_mem, hcstrs_sat⟩ :=
      enumRegionConstraints_complete_aux inp.n numVars dStar hanti S 0 hS_ap x
        (by simp [numVars]) hxd hxaux
    refine ⟨⟨numVars, simplexAndCurveConstraints inp.n numVars S exceptionalTop inp.p ++ cstrs⟩,
      ?_, x, ?_, Nat.le_add_right _ _, fun i => hxd i⟩
    · simp only [enumerateTrials, List.mem_append, List.mem_flatMap,
        List.mem_filter, List.mem_sublists, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map]
      right
      refine ⟨S, ⟨⟨List.filter_sublist, hSne_b⟩, exceptionalTop, ?_, cstrs, hcstrs_mem, rfl⟩⟩
      cases exceptionalTop <;> simp
    · intro c hc
      rcases List.mem_append.mp hc with hbase | hcs
      · refine (simplexAndCurveConstraints_iff (Rat.castHom ℝ) inp.n numVars
          (Nat.le_add_right _ _) S exceptionalTop inp.p x).mpr
          ⟨?_, ?_, ?_, ?_, ?_⟩ c hbase
        · intro i; dsimp only; rw [hxd i]; exact hd.1 i
        · have hsum : ∑ i : Fin (inp.n + 1), x ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩ =
              ∑ i : Fin (inp.n + 1), dStar i :=
            Finset.sum_congr rfl fun i _ => hxd i
          exact hsum.trans hd.2
        · intro i j hij; dsimp only; rw [hxd i, hxd j]; exact hanti hij
        · intro i; dsimp only; rw [hxd i]; exact hsmall i
        · intro i
          have hxi : x ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩ = dStar i := hxd i
          dsimp only [castHom_eq]
          have hinv_of_small : ¬ (∃ j, capM ≤ dStar j) ∨ i ≠ 0 →
              (invCurveMax S (inp.p i) : ℝ) ≤ dStar i := by
            intro hcase
            have hle_sup : (inp.p i : ℝ) ≤ upperEnd rules dStar i := (hbnd i).2
            have hne_set : (offeredUpperEnds rules dStar i).Nonempty :=
              ⟨r0.curve (dStar i), Or.inr ⟨r0, hr0, hr0_ap, rfl⟩⟩
            have hmem : upperEnd rules dStar i ∈ offeredUpperEnds rules dStar i := by
              have hfin := offeredUpperEnds_finite rules dStar i
              obtain ⟨y0, hy0⟩ := hne_set
              have hne_f : hfin.toFinset.Nonempty := ⟨y0, hfin.mem_toFinset.mpr hy0⟩
              let m := hfin.toFinset.max' hne_f
              have hm_mem : m ∈ offeredUpperEnds rules dStar i :=
                hfin.mem_toFinset.mp (Finset.max'_mem _ hne_f)
              have hm_eq : upperEnd rules dStar i = m :=
                le_antisymm
                  (csSup_le ⟨y0, hy0⟩ fun y hy => Finset.le_max' _ y (hfin.mem_toFinset.mpr hy))
                  (le_csSup hfin.bddAbove hm_mem)
              rw [hm_eq]
              exact hm_mem
            have hex : ∃ r ∈ S, (inp.p i : ℝ) ≤ r.curve (dStar i) := by
              rcases hmem with ⟨hdom_ex, heq⟩ | ⟨r, hr, hap, heq⟩
              · rcases hcase with hno | hi_nz
                · exact absurd hdom_ex hno
                · have hlt : dStar i < capM :=
                    (dominant_unique_large dStar hd hanti hdom_ex).2 i hi_nz
                  have hdom_eq : dominantUpperEnd dStar i = delta * dStar i := by
                    simp [dominantUpperEnd, not_le.mpr hlt]
                  refine ⟨r0, List.mem_filter.mpr ⟨hr0, decide_eq_true hr0_ap⟩, ?_⟩
                  calc (inp.p i : ℝ) ≤ upperEnd rules dStar i := hle_sup
                    _ = delta * dStar i := by rw [heq, hdom_eq]
                    _ ≤ r0.curve (dStar i) := delta_mul_le_curve r0 (dStar i)
              · refine ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true hap⟩, ?_⟩
                linarith
            exact (invCurveMax_le_iff S hSne hS_val (hd.1 i) (inp.p_nonneg i)).mpr hex
          by_cases htop : exceptionalTop && i.1 == 0
          · rw [if_pos htop, hxd 0]
            have htop_eq : exceptionalTop = true := (Bool.and_eq_true_iff.mp htop).1
            have hd0 : dStar 0 = capM := of_decide_eq_true htop_eq
            have hp0 : (inp.p 0 : ℝ) ≤ 1 := by
              calc (inp.p 0 : ℝ) ≤ ∑ j : Fin (inp.n + 1), (inp.p j : ℝ) :=
                    Finset.single_le_sum (fun j _ => Rat.cast_nonneg.mpr (inp.p_nonneg j)) (Finset.mem_univ 0)
                _ = 1 := by exact_mod_cast inp.p_sum
            exact ⟨hd0, (hbnd 0).1, hp0⟩
          · rw [if_neg htop, hxi]
            refine ⟨(hbnd i).1, hinv_of_small ?_⟩
            by_cases hi0 : i = 0
            · subst hi0
              left
              rintro ⟨j, hj⟩
              have hd0_ge : capM ≤ dStar 0 := hj.trans (hanti (Fin.zero_le j))
              have hd0_eq : dStar 0 = capM := le_antisymm (hsmall 0) hd0_ge
              have htop_t : exceptionalTop = true := decide_eq_true hd0_eq
              simp [htop_t] at htop
            · exact Or.inr hi0
      · exact hcstrs_sat c hcs

end UL.Proof_clm_d_finite_lp.Race4
