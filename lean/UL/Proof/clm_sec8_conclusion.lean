import Mathlib
import UL.Stmt.clm_4_1
import UL.Stmt.clm_terminal_comparison
import UL.Stmt.clm_special_lists_majorize
import UL.Stmt.clm_fixed_box_worst_rival
import UL.Stmt.clm_bank_small_ranges
import UL.Stmt.clm_adaptive_layer_props
import UL.Stmt.clm_rstar_majorizes
import UL.Stmt.lem_8_1
import UL.Stmt.clm_sec8_conclusion
import UL.Stmt.lem_8_2
import UL.Stmt.clm_price_averaging
import UL.Stmt.clm_v1
import UL.Stmt.clm_v2
import UL.Stmt.clm_v3
import UL.Stmt.clm_v4
import UL.Stmt.clm_v5
import UL.Stmt.lem_7_1
import UL.Stmt.lem_7_2
import UL.Stmt.rem_4_3
import UL.Stmt.rem_5_5
import UL.Stmt.prop_6_1
import UL.Def.def_5_2
import UL.Def.def_5_4
import UL.Def.def_5_7
import UL.Def.def_prices_allowances
import UL.Proof.clm_a4_locating_rounded_lists.RaceT.OrderMeasure
import UL.Proof.prop_6_1.RaceP.Basics
import UL.Proof.prop_6_1.RaceP.CountRegion
import UL.Proof.prop_6_1.RaceP.FixedBox
import UL.Proof.prop_6_1.RaceP.Universe
set_option autoImplicit false

namespace UL.Proof_clm_sec8_conclusion_RaceP2

open MeasureTheory
open UL.Proof_clm_a4_locating_rounded_lists.RaceT
open UL.Proof_prop_6_1_RaceP

/-! ### 1. Constants and control helpers -/

private lemma capM_eq : ClmSec8Conclusion.capM = sec7M := by
  rw [ClmSec8Conclusion.capM, sec7M_eq]

private lemma capM_pos : 0 < ClmSec8Conclusion.capM := by
  norm_num [ClmSec8Conclusion.capM]

private lemma deltaConst_eq : ClmSec8Conclusion.deltaConst = sec7Delta := by
  rw [ClmSec8Conclusion.deltaConst, sec7Delta_eq]

private lemma exposureQ_eq_maxExposure : ClmSec8Conclusion.exposureQ = maxExposure := by
  norm_num [ClmSec8Conclusion.exposureQ, maxExposure, maxExposureQ, exposureKnotsQ]

private lemma maxExposure_eq_exposureCap : maxExposure = exposureCap := by
  norm_num [maxExposure, maxExposureQ, exposureKnotsQ, exposureCap]

private lemma gammaConst_eq_targetGamma : ClmSec8Conclusion.gammaConst = targetGamma := by
  norm_num [ClmSec8Conclusion.gammaConst, targetGamma, targetGammaQ]

private lemma bridgeRatio_eq (t : ℝ) : ClmSec8Conclusion.bridgeRatio t = sec7Kappa t := by
  unfold ClmSec8Conclusion.bridgeRatio sec7Kappa sec7BandOf
  simp only [sec7Table]
  norm_num
  split_ifs <;> norm_num [sec7Table]

private lemma smoothingEta_eq (t : ℝ) : ClmSec8Conclusion.smoothingEta t = sec7Eta t := by
  rw [sec7Eta_formula]
  rfl

private lemma bridgeRatio_bounds (t : ℝ) :
    (63 / 100 : ℝ) ≤ ClmSec8Conclusion.bridgeRatio t ∧
      ClmSec8Conclusion.bridgeRatio t ≤ (80 / 100 : ℝ) := by
  unfold ClmSec8Conclusion.bridgeRatio
  split_ifs <;> constructor <;> norm_num

private lemma deltaConst_lt_bridgeRatio (t : ℝ) :
    ClmSec8Conclusion.deltaConst < ClmSec8Conclusion.bridgeRatio t := by
  have h := (bridgeRatio_bounds t).1
  unfold ClmSec8Conclusion.deltaConst
  linarith

private lemma sec7BandClosed_bandOf {t : ℝ} (ht0 : 0 < t) (htM : t ≤ ClmSec8Conclusion.capM) :
    sec7BandClosed (sec7BandOf t) t := by
  unfold ClmSec8Conclusion.capM at htM
  unfold sec7BandClosed sec7BandOf
  split_ifs <;> norm_num [sec7Table] at * <;>
    first | done | (constructor <;> linarith) | linarith

private lemma validSmoothingParam_zero (t : ℝ) : ValidSmoothingParam t 0 :=
  ⟨le_rfl, fun h => (lt_irrefl 0 h).elim⟩

private lemma validSmoothingParam_smoothingEta {t : ℝ} (ht : 0 ≤ t) :
    ValidSmoothingParam t (ClmSec8Conclusion.smoothingEta t) := by
  rw [smoothingEta_eq]
  exact validSmoothingParam_sec7Eta ht

private lemma isControl_bounds.{u} (h41 : S_clm_4_1.{u})
    {t x : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hx0 : 0 ≤ x) (hxt : x + t ≤ 1)
    {Z : ℝ → ℝ} (hZ : IsControl t x Z) :
    ∀ r ∈ Set.Icc (0 : ℝ) 1, t * r ≤ Z r ∧ Z r ≤ min t ((x + t) * r) :=
  (h41 t x 0 ht0 ht1 hx0 hxt (validSmoothingParam_zero t)).1 Z hZ

private lemma smoothedControl_isControl.{u} (h41 : S_clm_4_1.{u})
    {t x η : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hx0 : 0 ≤ x) (hxt : x + t ≤ 1)
    (hη : ValidSmoothingParam t η) :
    IsControl t x (smoothedControl t x η) :=
  (h41 t x η ht0 ht1 hx0 hxt hη).2.2.2.2.1

private lemma smoothedControl_eq_basic_of_ge.{u} (h41 : S_clm_4_1.{u})
    {t x η : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hx0 : 0 ≤ x) (hxt : x + t ≤ 1)
    (hη : ValidSmoothingParam t η) (hge : η * t ≤ x) :
    smoothedControl t x η = basicControl t x :=
  ((h41 t x η ht0 ht1 hx0 hxt hη).2.2.1 hge).2

private lemma smoothedControl_zero_eq_basic (t η : ℝ) :
    smoothedControl t 0 η = basicControl t 0 := by
  unfold basicControl smoothedControl
  congr 1
  funext k
  unfold smoothedControlBreakpoint
  split_ifs <;> simp

private lemma meshPoint_mem_Icc_fin (k : Fin (meshN + 1)) :
    meshPoint k.val ∈ Set.Icc (0 : ℝ) 1 := by
  have hk : k.val ≤ meshN := Nat.lt_succ_iff.mp k.isLt
  have hkr : (k.val : ℝ) ≤ (meshN : ℝ) := by exact_mod_cast hk
  have hN : (0 : ℝ) < (meshN : ℝ) := by norm_num [meshN]
  exact ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_le_one hN).mpr hkr⟩

private lemma fin2_zero_cast : ((0 : Fin 2) : ℝ) = (0 : ℝ) := by norm_num
private lemma fin2_one_cast : ((1 : Fin 2) : ℝ) = (1 : ℝ) := by norm_num

/-! ### 2. CostTable bridge -/

private def toCostTable (ct : ClmSec8Conclusion.CostTable) : UL.CostTable where
  F := ct.fKnot
  a := ct.aKnot

private lemma exposureKnots_eq (j : Fin 12) :
    ClmSec8Conclusion.exposureKnots j = exposureKnot j := by
  fin_cases j <;> norm_num [ClmSec8Conclusion.exposureKnots, exposureKnot, exposureKnotsQ]

private lemma exposureKnot_strictMono : StrictMono exposureKnot := by
  have hstep : ∀ k : Fin 11, exposureKnot k.castSucc < exposureKnot k.succ := by
    intro k
    match k with
    | 0 => change exposureKnot 0 < exposureKnot 1; norm_num [exposureKnot, exposureKnotsQ]
    | 1 => change exposureKnot 1 < exposureKnot 2; norm_num [exposureKnot, exposureKnotsQ]
    | 2 => change exposureKnot 2 < exposureKnot 3; norm_num [exposureKnot, exposureKnotsQ]
    | 3 => change exposureKnot 3 < exposureKnot 4; norm_num [exposureKnot, exposureKnotsQ]
    | 4 => change exposureKnot 4 < exposureKnot 5; norm_num [exposureKnot, exposureKnotsQ]
    | 5 => change exposureKnot 5 < exposureKnot 6; norm_num [exposureKnot, exposureKnotsQ]
    | 6 => change exposureKnot 6 < exposureKnot 7; norm_num [exposureKnot, exposureKnotsQ]
    | 7 => change exposureKnot 7 < exposureKnot 8; norm_num [exposureKnot, exposureKnotsQ]
    | 8 => change exposureKnot 8 < exposureKnot 9; norm_num [exposureKnot, exposureKnotsQ]
    | 9 => change exposureKnot 9 < exposureKnot 10; norm_num [exposureKnot, exposureKnotsQ]
    | 10 => change exposureKnot 10 < exposureKnot 11; norm_num [exposureKnot, exposureKnotsQ]
  have hnat : ∀ n m : ℕ, (hm : m < 12) → (hnm : n < m) →
      exposureKnot ⟨n, lt_trans hnm hm⟩ < exposureKnot ⟨m, hm⟩ := by
    intro n m
    induction m with
    | zero => intro _ h; exact (Nat.not_lt_zero n h).elim
    | succ m ih =>
      intro hm hnm
      have hm11 : m < 11 := Nat.lt_of_succ_lt_succ hm
      have hs : exposureKnot ⟨m, Nat.lt_of_succ_lt hm⟩ < exposureKnot ⟨m + 1, hm⟩ :=
        hstep ⟨m, hm11⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hnm) with heq | hlt
      · subst heq; exact hs
      · exact lt_trans (ih (Nat.lt_of_succ_lt hm) hlt) hs
  intro i j hij
  exact hnat i.val j.val j.isLt hij

private lemma interpSeg_left {q0 q1 : ℝ} (hne : q1 - q0 ≠ 0) (y0 y1 : ℝ) :
    ClmSec8Conclusion.interpSeg q0 q1 y0 y1 q0 = y0 := by
  unfold ClmSec8Conclusion.interpSeg
  field_simp [hne]
  ring

private lemma interpSeg_right {q0 q1 : ℝ} (hne : q1 - q0 ≠ 0) (y0 y1 : ℝ) :
    ClmSec8Conclusion.interpSeg q0 q1 y0 y1 q1 = y1 := by
  unfold ClmSec8Conclusion.interpSeg
  field_simp [hne]
  ring

private lemma exposureInterp_of_Ico (vals : Fin 12 → ℝ) (j : Fin 11) {q : ℝ}
    (hlo : exposureKnot j.castSucc ≤ q) (hhi : q < exposureKnot j.succ) :
    exposureInterp vals q =
      ClmSec8Conclusion.interpSeg (exposureKnot j.castSucc) (exposureKnot j.succ)
        (vals j.castSucc) (vals j.succ) q := by
  have hlt_j : exposureKnot j.castSucc < exposureKnot j.succ :=
    exposureKnot_strictMono Fin.castSucc_lt_succ
  have hne : exposureKnot j.succ - exposureKnot j.castSucc ≠ 0 := sub_ne_zero.mpr hlt_j.ne'
  unfold exposureInterp
  by_cases h0 : q ≤ exposureKnot 0
  · rw [if_pos h0]
    have hj0 : j.castSucc = 0 := by
      by_contra hne0
      have hpos : (0 : Fin 12) < j.castSucc := Fin.pos_iff_ne_zero.mpr hne0
      linarith [exposureKnot_strictMono hpos]
    have hq0 : q = exposureKnot 0 := by rw [hj0] at hlo; linarith
    rw [hj0, hq0, interpSeg_left (by rwa [← hj0])]
  · rw [if_neg h0]
    have h11 : ¬ exposureKnot 11 ≤ q := by
      have hle : j.succ ≤ (11 : Fin 12) := by change j.val + 1 ≤ 11; exact j.isLt
      linarith [exposureKnot_strictMono.monotone hle]
    rw [if_neg h11, Finset.sum_eq_single j]
    · rw [if_pos ⟨hlo, hhi⟩]
      dsimp only [ClmSec8Conclusion.interpSeg]
      field_simp [hne]
      ring
    · intro i _ hij
      rw [if_neg]
      rintro ⟨hi1, hi2⟩
      rcases lt_or_gt_of_ne hij with h | h
      · have hle : i.succ ≤ j.castSucc := by change i.val + 1 ≤ j.val; exact Nat.succ_le_of_lt h
        linarith [exposureKnot_strictMono.monotone hle]
      · have hle : j.succ ≤ i.castSucc := by change j.val + 1 ≤ i.val; exact Nat.succ_le_of_lt h
        linarith [exposureKnot_strictMono.monotone hle]
    · intro h; exact (h (Finset.mem_univ j)).elim

private lemma exposureInterp_at_knot (vals : Fin 12 → ℝ) (j : Fin 12) :
    exposureInterp vals (exposureKnot j) = vals j := by
  by_cases hj : j = 11
  · subst hj
    unfold exposureInterp
    have h0 : ¬ exposureKnot 11 ≤ exposureKnot 0 :=
      not_le_of_gt (exposureKnot_strictMono (by decide))
    rw [if_neg h0, if_pos le_rfl]
  · have hlt : j.val < 11 := by
      have := j.isLt
      have : j.val ≠ 11 := fun h => hj (Fin.ext h)
      omega
    let j' : Fin 11 := ⟨j.val, hlt⟩
    have hjc : j'.castSucc = j := Fin.ext rfl
    have hstep : exposureKnot j'.castSucc < exposureKnot j'.succ :=
      exposureKnot_strictMono Fin.castSucc_lt_succ
    rw [← hjc, exposureInterp_of_Ico vals j' le_rfl hstep,
      interpSeg_left (sub_ne_zero.mpr hstep.ne')]

private lemma exposureInterp_of_Ioc (vals : Fin 12 → ℝ) (j : Fin 11) {q : ℝ}
    (hlo : exposureKnot j.castSucc < q) (hhi : q ≤ exposureKnot j.succ) :
    ClmSec8Conclusion.interpSeg (exposureKnot j.castSucc) (exposureKnot j.succ)
      (vals j.castSucc) (vals j.succ) q = exposureInterp vals q := by
  rcases eq_or_lt_of_le hhi with rfl | hlt
  · rw [interpSeg_right (sub_ne_zero.mpr hlo.ne'), exposureInterp_at_knot]
  · exact (exposureInterp_of_Ico vals j hlo.le hlt).symm

private lemma interpOnKnots_eq (vals : Fin 12 → ℝ) (q : ℝ) :
    ClmSec8Conclusion.interpOnKnots vals q = exposureInterp vals q := by
  unfold ClmSec8Conclusion.interpOnKnots
  have hseg : ∀ (j : Fin 11) (a b : Fin 12), a = j.castSucc → b = j.succ →
      ¬ q ≤ ClmSec8Conclusion.exposureKnots a →
      q ≤ ClmSec8Conclusion.exposureKnots b →
      ClmSec8Conclusion.interpSeg (ClmSec8Conclusion.exposureKnots a)
        (ClmSec8Conclusion.exposureKnots b) (vals a) (vals b) q = exposureInterp vals q := by
    rintro j _ _ rfl rfl ha hb
    rw [exposureKnots_eq j.castSucc] at ha ⊢
    rw [exposureKnots_eq j.succ] at hb ⊢
    exact exposureInterp_of_Ioc vals j (lt_of_not_ge ha) hb
  by_cases h0 : q ≤ ClmSec8Conclusion.exposureKnots 0
  · rw [if_pos h0]; unfold exposureInterp; rw [exposureKnots_eq 0] at h0; rw [if_pos h0]
  rw [if_neg h0]
  by_cases h1 : q ≤ ClmSec8Conclusion.exposureKnots 1
  · rw [if_pos h1]; exact hseg 0 0 1 rfl rfl h0 h1
  rw [if_neg h1]
  by_cases h2 : q ≤ ClmSec8Conclusion.exposureKnots 2
  · rw [if_pos h2]; exact hseg 1 1 2 rfl rfl h1 h2
  rw [if_neg h2]
  by_cases h3 : q ≤ ClmSec8Conclusion.exposureKnots 3
  · rw [if_pos h3]; exact hseg 2 2 3 rfl rfl h2 h3
  rw [if_neg h3]
  by_cases h4 : q ≤ ClmSec8Conclusion.exposureKnots 4
  · rw [if_pos h4]; exact hseg 3 3 4 rfl rfl h3 h4
  rw [if_neg h4]
  by_cases h5 : q ≤ ClmSec8Conclusion.exposureKnots 5
  · rw [if_pos h5]; exact hseg 4 4 5 rfl rfl h4 h5
  rw [if_neg h5]
  by_cases h6 : q ≤ ClmSec8Conclusion.exposureKnots 6
  · rw [if_pos h6]; exact hseg 5 5 6 rfl rfl h5 h6
  rw [if_neg h6]
  by_cases h7 : q ≤ ClmSec8Conclusion.exposureKnots 7
  · rw [if_pos h7]; exact hseg 6 6 7 rfl rfl h6 h7
  rw [if_neg h7]
  by_cases h8 : q ≤ ClmSec8Conclusion.exposureKnots 8
  · rw [if_pos h8]; exact hseg 7 7 8 rfl rfl h7 h8
  rw [if_neg h8]
  by_cases h9 : q ≤ ClmSec8Conclusion.exposureKnots 9
  · rw [if_pos h9]; exact hseg 8 8 9 rfl rfl h8 h9
  rw [if_neg h9]
  by_cases h10 : q ≤ ClmSec8Conclusion.exposureKnots 10
  · rw [if_pos h10]; exact hseg 9 9 10 rfl rfl h9 h10
  rw [if_neg h10]
  by_cases h11 : q ≤ ClmSec8Conclusion.exposureKnots 11
  · rw [if_pos h11]; exact hseg 10 10 11 rfl rfl h10 h11
  rw [if_neg h11]
  unfold exposureInterp
  rw [exposureKnots_eq 0] at h0
  rw [exposureKnots_eq 11] at h11
  rw [if_neg h0, if_pos (le_of_not_ge h11)]

private lemma interpOnMesh_eq (vals : Fin 21 → ℝ) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    ClmSec8Conclusion.interpOnMesh vals v =
      meshInterp (fun k => if hk : k < 21 then vals ⟨k, hk⟩ else 0) v := by
  unfold ClmSec8Conclusion.interpOnMesh meshInterp
  have hN : meshN = 20 := rfl
  have hNr : (meshN : ℝ) = 20 := by norm_num [hN]
  by_cases hv0 : v ≤ 0
  · have hveq : v = 0 := le_antisymm hv0 hv.1
    rw [if_pos hv0, hveq]
    symm
    rw [Finset.sum_eq_single 0]
    · simp [hN]
    · intro j _ hj0
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
      have habs : |(meshN : ℝ) * 0 - (j : ℝ)| = (j : ℝ) := by
        rw [mul_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg j)]
      rw [habs, max_eq_left (by linarith), mul_zero]
    · intro h; exact (h (by simp [hN])).elim
  · rw [if_neg hv0]
    by_cases hv1 : 1 ≤ v
    · have hveq : v = 1 := le_antisymm hv.2 hv1
      rw [if_pos hv1, hveq]
      symm
      rw [Finset.sum_eq_single 20]
      · simp [hN]
      · intro j hj hj20
        have hjlt : j < 21 := by simpa [hN] using hj
        have hj19 : (j : ℝ) ≤ 19 := by exact_mod_cast (by omega : j ≤ 19)
        have habs : |(meshN : ℝ) * 1 - (j : ℝ)| = 20 - (j : ℝ) := by
          rw [hNr, mul_one, abs_of_nonneg (by linarith)]
        rw [habs, max_eq_left (by linarith), mul_zero]
      · intro h; exact (h (by simp [hN])).elim
    · rw [if_neg hv1]
      have hv_pos : 0 < v := lt_of_not_ge hv0
      have hv_lt : v < 1 := lt_of_not_ge hv1
      set k : ℕ := Nat.floor (20 * v)
      have hk_le : (k : ℝ) ≤ 20 * v := Nat.floor_le (by linarith)
      have hk_lt : 20 * v < (k : ℝ) + 1 := Nat.lt_floor_add_one (20 * v)
      have hk19 : k ≤ 19 := by
        have : k < 20 := (Nat.floor_lt (by linarith : (0 : ℝ) ≤ 20 * v)).mpr (by norm_num; linarith)
        omega
      have haux : ∀ (m : ℕ) (hm : m ≤ 19), m = k →
          ClmSec8Conclusion.interpSeg (meshPoint m) (meshPoint (m + 1))
            (vals ⟨m, by omega⟩) (vals ⟨m + 1, by omega⟩) v =
          ∑ j ∈ Finset.range (meshN + 1),
            (if hj : j < 21 then vals ⟨j, hj⟩ else 0) * max 0 (1 - |(meshN : ℝ) * v - (j : ℝ)|) := by
        intro m _ hmk
        subst m
        have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (meshN + 1) := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          simp only [Finset.mem_range, hN]
          omega
        symm
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by omega : k ≠ k + 1)]
          have hk21 : k < 21 := by omega
          have hk121 : k + 1 < 21 := by omega
          rw [dif_pos hk21, dif_pos hk121, hNr]
          have ha1 : |20 * v - (k : ℝ)| = 20 * v - (k : ℝ) := abs_of_nonneg (by linarith)
          have ha2 : |20 * v - ((k + 1 : ℕ) : ℝ)| = (k : ℝ) + 1 - 20 * v := by
            push_cast; rw [abs_of_nonpos (by linarith)]; ring
          rw [ha1, ha2, max_eq_right (by linarith), max_eq_right (by linarith)]
          unfold ClmSec8Conclusion.interpSeg meshPoint
          rw [hNr]
          push_cast
          have hden : ((k : ℝ) + 1) / 20 - (k : ℝ) / 20 = 1 / 20 := by ring
          rw [hden]
          ring
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          rw [hNr]
          have hge : 1 ≤ |20 * v - (j : ℝ)| := by
            by_cases hjk : j < k
            · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjk
              rw [abs_of_nonneg (by linarith)]; linarith
            · have : k + 2 ≤ j := by omega
              have : (k : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast this
              rw [abs_of_nonpos (by linarith)]; linarith
          rw [max_eq_left (by linarith), mul_zero]
      exact haux (min 19 k) (min_le_left _ _) (min_eq_right hk19)

private lemma tableA_eq (ct : ClmSec8Conclusion.CostTable) (q : ℝ) :
    ClmSec8Conclusion.tableA ct q = (toCostTable ct).evalBaseline q :=
  interpOnKnots_eq ct.aKnot q

private lemma tableF_eq (ct : ClmSec8Conclusion.CostTable) (τ : KeyClass) (e : Fin 2)
    (q : ℝ) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    ClmSec8Conclusion.tableF ct τ e q v = (toCostTable ct).eval τ e q v := by
  unfold ClmSec8Conclusion.tableF CostTable.eval CostTable.evalAtKnot
  rw [interpOnKnots_eq]
  congr 1
  funext j
  exact interpOnMesh_eq (ct.fKnot τ e j) hv

private lemma toCostTable_valid {ct : ClmSec8Conclusion.CostTable}
    (hV1 : ClmSec8Conclusion.V1 ct) : (toCostTable ct).Valid := by
  rcases hV1 with ⟨h0, ha, hf, hconv⟩
  refine ⟨?_, ?_, ?_⟩
  · intro τ e
    have := h0 τ e
    simpa [ClmSec8Conclusion.tableF, ClmSec8Conclusion.interpOnKnots,
      ClmSec8Conclusion.exposureKnots, ClmSec8Conclusion.interpOnMesh, toCostTable] using this
  · intro q hq
    rw [← exposureQ_eq_maxExposure] at hq
    rw [← tableA_eq]
    exact ha q hq
  · intro τ e q hq
    rw [← exposureQ_eq_maxExposure] at hq
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      rw [← tableA_eq, ← tableF_eq ct τ e q hv]
      exact hf τ e q hq v hv
    · exact (hconv τ e q hq).1.congr fun v hv => tableF_eq ct τ e q hv
    · intro v v' hv0 hvv' hv'1
      have hv : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv0, hvv'.trans hv'1⟩
      have hv' : v' ∈ Set.Icc (0 : ℝ) 1 := ⟨hv0.trans hvv', hv'1⟩
      rw [← tableF_eq ct τ e q hv, ← tableF_eq ct τ e q hv']
      exact (hconv τ e q hq).2 v hv v' hv' hvv'

/-! ### 3. Mesh-law integration and universe-polymorphic discrete mesh test -/

private lemma meshPoint_fin_injective :
    Function.Injective (fun j : Fin (meshN + 1) => meshPoint j.val) := by
  intro a b hab
  simp only [meshPoint, meshN] at hab
  push_cast at hab
  have h20 : (20 : ℝ) ≠ 0 := by norm_num
  exact Fin.ext (Nat.cast_injective ((div_left_inj' h20).mp hab))

private lemma meshPoints_eq_finset :
    meshPoints =
      ((Finset.univ.image (fun j : Fin (meshN + 1) => meshPoint j.val) : Finset ℝ) : Set ℝ) := by
  ext v
  simp only [meshPoints, Set.mem_setOf_eq, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Set.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩
  · rintro ⟨j, rfl⟩; exact ⟨j.val, Nat.le_of_lt_succ j.isLt, rfl⟩

private lemma integral_of_isMeshLaw {μ : Measure ℝ} (hμ : IsMeshLaw μ) (f : ℝ → ℝ) :
    ∫ v : ℝ, f v ∂μ =
      ∑ j : Fin (meshN + 1), (μ {meshPoint j.val}).toReal * f (meshPoint j.val) := by
  haveI : IsProbabilityMeasure μ := hμ.1
  have hae : f =ᵐ[μ] fun v => ∑ j : Fin (meshN + 1),
      ({meshPoint j.val} : Set ℝ).indicator (fun _ => f (meshPoint j.val)) v := by
    filter_upwards [hμ.2] with v hv
    rcases hv with ⟨k, hk, rfl⟩
    rw [Finset.sum_eq_single (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (meshN + 1))]
    · simp
    · intro j _ hne
      have hne' : meshPoint k ≠ meshPoint j.val := fun h =>
        hne (meshPoint_fin_injective
          (show meshPoint j.val = meshPoint (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (meshN + 1)).val
            from h.symm))
      simp [Set.indicator_of_notMem, hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [integral_congr_ae hae, integral_finset_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul, Measure.real]
  · intro j _
    exact (integrable_const _).indicator (measurableSet_singleton _)

private noncomputable def diracMeshLaw (w : Fin (meshN + 1) → ℝ) : Measure ℝ :=
  Measure.sum fun j : Fin (meshN + 1) => ENNReal.ofReal (w j) • Measure.dirac (meshPoint j.val)

private lemma diracMeshLaw_isMeshLaw {w : Fin (meshN + 1) → ℝ}
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) : IsMeshLaw (diracMeshLaw w) := by
  refine ⟨⟨?_⟩, ?_⟩
  · simp only [diracMeshLaw, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one, tsum_fintype]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hw0 j), hw1, ENNReal.ofReal_one]
  · rw [ae_iff]
    have hmc : MeasurableSet meshPointsᶜ := by
      rw [meshPoints_eq_finset]; exact (Finset.measurableSet _).compl
    change diracMeshLaw w meshPointsᶜ = 0
    simp only [diracMeshLaw, Measure.sum_apply _ hmc, Measure.smul_apply,
      Measure.dirac_apply' _ hmc, smul_eq_mul, tsum_fintype]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hmem : meshPoint j.val ∈ meshPoints := ⟨j.val, Nat.le_of_lt_succ j.isLt, rfl⟩
    simp [Set.indicator_of_notMem, hmem]

private lemma diracMeshLaw_singleton {w : Fin (meshN + 1) → ℝ}
    (hw0 : ∀ j, 0 ≤ w j) (j₀ : Fin (meshN + 1)) :
    (diracMeshLaw w {meshPoint j₀.val}).toReal = w j₀ := by
  simp only [diracMeshLaw, Measure.sum_apply _ (measurableSet_singleton _), Measure.smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _), smul_eq_mul, tsum_fintype]
  rw [Finset.sum_eq_single j₀]
  · simp [Set.indicator_of_mem, ENNReal.toReal_ofReal (hw0 j₀)]
  · intro j _ hne
    have hne' : meshPoint j.val ≠ meshPoint j₀.val := fun h => hne (meshPoint_fin_injective h)
    simp [Set.indicator_of_notMem, hne']
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma predecessorMass_eq_sum_univ {K : Type*} [Fintype K] [DecidableEq K]
    (prob : K → ℝ) (π : PermanentOrder K) (self : K) :
    predecessorMass prob π.precedes self =
      ∑ j : K, if π.rank j < π.rank self then prob j else 0 := by
  unfold predecessorMass PermanentOrder.precedes
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ self), if_neg (lt_irrefl _), sub_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : π.rank j < π.rank self
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

private lemma predecessorMass_bounds {K : Type*} [Fintype K] [DecidableEq K]
    {prob : K → ℝ} (hnn : ∀ k, 0 ≤ prob k) (hsum : ∑ k, prob k = 1)
    (π : PermanentOrder K) (self : K) :
    0 ≤ predecessorMass prob π.precedes self ∧
      predecessorMass prob π.precedes self + prob self ≤ 1 := by
  rw [predecessorMass_eq_sum_univ]
  constructor
  · exact Finset.sum_nonneg fun j _ => by split_ifs <;> [exact hnn j; exact le_rfl]
  · have hle : ∑ j : K, (if π.rank j < π.rank self then prob j else 0) ≤
        ∑ j ∈ Finset.univ.erase self, prob j := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun j => if π.rank j < π.rank self then prob j else 0) (Finset.mem_univ self),
        if_neg (lt_irrefl _), zero_add]
      exact Finset.sum_le_sum fun j _ => by split_ifs <;> [exact le_rfl; exact hnn j]
    have hadd := Finset.add_sum_erase Finset.univ prob (Finset.mem_univ self)
    linarith

private lemma predecessorMass_restrictOrder {K₁ K₂ : Type*}
    [Fintype K₁] [DecidableEq K₁] [Fintype K₂] [DecidableEq K₂]
    (ι : K₁ → K₂) (hι : Function.Injective ι)
    (prob₁ : K₁ → ℝ) (prob₂ : K₂ → ℝ) (self₁ : K₁) (self₂ : K₂)
    (hself : ι self₁ = self₂)
    (hpin : ∀ u : K₁, prob₂ (ι u) = prob₁ u)
    (hpout : ∀ w : K₂, (∀ u : K₁, ι u ≠ w) → prob₂ w = 0)
    (π₂ : PermanentOrder K₂) :
    predecessorMass prob₁ (restrictOrder ι hι π₂).precedes self₁ =
      predecessorMass prob₂ π₂.precedes self₂ := by
  rw [predecessorMass_eq_sum_univ, predecessorMass_eq_sum_univ]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι))]
  · rw [Finset.sum_image (fun a _ b _ hab => hι hab)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hlt : (restrictOrder ι hι π₂).rank u < (restrictOrder ι hι π₂).rank self₁ ↔
        π₂.rank (ι u) < π₂.rank self₂ := by
      rw [← hself]; exact restrictOrder_rank_lt_iff ι hι π₂ u self₁
    rw [hpin u]
    simp only [hlt]
  · intro w _ hw
    have h0 : prob₂ w = 0 := hpout w fun u hu =>
      hw (hu ▸ Finset.mem_image_of_mem ι (Finset.mem_univ u))
    simp [h0]

private lemma sup'_le_sup'_of_map {α β : Type*} (s : Finset α) (t : Finset β)
    (hs : s.Nonempty) (ht : t.Nonempty) (f : α → ℝ) (g : β → ℝ)
    (h : ∀ a ∈ s, ∃ b ∈ t, f a ≤ g b) :
    s.sup' hs f ≤ t.sup' ht g := by
  refine Finset.sup'_le hs f fun a ha => ?_
  obtain ⟨b, hb, hle⟩ := h a ha
  exact le_trans hle (Finset.le_sup' g hb)

private lemma score_congr {σ g₁ g₂ γ₁ γ₂ b s o₁ o₂ aX₁ aX₂ n₁ n₂ aX'₁ aX'₂ : ℝ}
    (hg : g₁ = g₂) (hγ : γ₁ = γ₂) (ho : o₁ = o₂) (ha : aX₁ = aX₂)
    (hn : n₁ = n₂) (ha' : aX'₁ = aX'₂) :
    σ * (g₁ - γ₁ * b) + (b + s) * (o₁ - aX₁) - s * (n₁ - aX'₁) =
      σ * (g₂ - γ₂ * b) + (b + s) * (o₂ - aX₂) - s * (n₂ - aX'₂) := by
  rw [hg, hγ, ho, ha, hn, ha']

private lemma score_mono {σ g₁ g₂ γ b s o₁ o₂ aX n₁ n₂ aX' : ℝ}
    (hbs : 0 ≤ b + s) (hg : g₁ = g₂) (ho : o₁ ≤ o₂) (hn : n₁ = n₂) :
    σ * (g₁ - γ * b) + (b + s) * (o₁ - aX) - s * (n₁ - aX') ≤
      σ * (g₂ - γ * b) + (b + s) * (o₂ - aX) - s * (n₂ - aX') := by
  rw [hg, hn]
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right ho aX) hbs
  linarith

private lemma score_affine {σ g γ o aX n aX' b₁ s₁ b₂ s₂ l : ℝ}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (h₁ : 0 ≤ σ * (g - γ * b₁) + (b₁ + s₁) * (o - aX) - s₁ * (n - aX'))
    (h₂ : 0 ≤ σ * (g - γ * b₂) + (b₂ + s₂) * (o - aX) - s₂ * (n - aX')) :
    0 ≤ σ * (g - γ * (l * b₁ + (1 - l) * b₂)) +
      ((l * b₁ + (1 - l) * b₂) + (l * s₁ + (1 - l) * s₂)) * (o - aX) -
      (l * s₁ + (1 - l) * s₂) * (n - aX') := by
  have h := add_nonneg (mul_nonneg hl0 h₁) (mul_nonneg (sub_nonneg.mpr hl1) h₂)
  have heq : σ * (g - γ * (l * b₁ + (1 - l) * b₂)) +
      ((l * b₁ + (1 - l) * b₂) + (l * s₁ + (1 - l) * s₂)) * (o - aX) -
      (l * s₁ + (1 - l) * s₂) * (n - aX') =
      l * (σ * (g - γ * b₁) + (b₁ + s₁) * (o - aX) - s₁ * (n - aX')) +
      (1 - l) * (σ * (g - γ * b₂) + (b₂ + s₂) * (o - aX) - s₂ * (n - aX')) := by ring
  linarith

private noncomputable def discExpect {K : Type*} [Fintype K] [DecidableEq K]
    (ν : PermanentOrder K → Fin (meshN + 1) → ℝ)
    (fn : PermanentOrder K → Fin (meshN + 1) → ℝ) : ℝ :=
  ∑ π : PermanentOrder K, (permanentOrderPMF K π).toReal *
    ∑ j : Fin (meshN + 1), ν π j * fn π j

private noncomputable def discGain {K : Type*} [Fintype K] [DecidableEq K]
    (Z : PermanentOrder K → ℝ → ℝ)
    (ν : PermanentOrder K → Fin (meshN + 1) → ℝ) : ℝ :=
  discExpect ν (fun π j => Z π (1 - meshPoint j.val))

private noncomputable def discOldCost (T : UL.CostTable) {K : Type*} [Fintype K] [DecidableEq K]
    (self : K) (q : ℝ) (ν : PermanentOrder K → Fin (meshN + 1) → ℝ) (A : K) : ℝ :=
  discExpect ν (fun π j =>
    T.eval (π.keyClass self) (if π.rank A < π.rank self then 1 else 0) q (meshPoint j.val))

private noncomputable def discNewTerm (T : UL.CostTable) (q t : ℝ) (σ : Fin 2)
    (τ : KeyClass) (eB : Fin 2) (x z v : ℝ) : ℝ :=
  let q' := min maxExposure (q + (σ : ℝ) * t)
  let r := 1 - v
  x * T.eval τ eB q' (if x = 0 then 1 else 1 - ((x + t) * r - z) / x) +
    (1 - x) * T.eval τ eB q'
      (if 1 - x = 0 then 1 else 1 - ((1 - x - t) * r + (1 - (σ : ℝ)) * z) / (1 - x))

private lemma posteriorOp_eq_discNewTerm (T : UL.CostTable) (q t x : ℝ) (Z : ℝ → ℝ)
    (σ : Fin 2) (τ : KeyClass) (eB : Fin 2) (v : ℝ) :
    posteriorOp x t Z (σ : ℝ) (fun u => T.eval τ eB (min maxExposure (q + (σ : ℝ) * t)) u) v =
      discNewTerm T q t σ τ eB x (Z (1 - v)) v := by
  unfold posteriorOp branchCoverage1 branchCoverage0 discNewTerm
  dsimp only
  congr 1
  · by_cases hx : x = 0 <;> simp [hx]
  · by_cases hx : 1 - x = 0
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      exact congrArg (fun u => (1 - x) * T.eval τ eB _ u) (by ring)

private noncomputable def discNewCost (T : UL.CostTable) {K : Type*} [Fintype K] [DecidableEq K]
    (prob : K → ℝ) (self : K) (Z : PermanentOrder K → ℝ → ℝ)
    (q : ℝ) (ν : PermanentOrder K → Fin (meshN + 1) → ℝ) (σ : Fin 2) (B : K) : ℝ :=
  discExpect ν (fun π j =>
    discNewTerm T q (prob self) σ (π.keyClass self)
      (if π.rank B < π.rank self then 1 else 0)
      (predecessorMass prob π.precedes self) (Z π (1 - meshPoint j.val)) (meshPoint j.val))

private noncomputable def discTestValue (T : UL.CostTable) {K : Type*} [Fintype K] [DecidableEq K]
    (prob : K → ℝ) (self : K) (Z : PermanentOrder K → ℝ → ℝ)
    (q X : ℝ) (ν : PermanentOrder K → Fin (meshN + 1) → ℝ)
    (b s : ℝ) (σ : Fin 2) (B : {B : K // B ≠ self}) : ℝ :=
  (σ : ℝ) * (discGain Z ν - targetGamma * b) +
    (b + s) * ((Finset.univ : Finset {A : K // A ≠ self}).sup' ⟨B, Finset.mem_univ B⟩
        (fun A => discOldCost T self q ν A.1) - T.evalBaseline q * X) -
    s * (discNewCost T prob self Z q ν σ B.1 -
      T.evalBaseline (min maxExposure (q + (σ : ℝ) * prob self)) *
        (X + (σ : ℝ) * prob self * (1 - X)))

private def DiscMeshTest (T : UL.CostTable) {K : Type*} [Fintype K] [DecidableEq K]
    (prob : K → ℝ) (self : K) (Z : PermanentOrder K → ℝ → ℝ)
    (b s : ℝ) (σ : Fin 2) (surplus : ℝ → ℝ) : Prop :=
  ∀ q ∈ Set.Icc (0 : ℝ) maxExposure,
  ∀ X ∈ Set.Icc (1 - Real.exp (-q)) (min 1 q),
  ∀ ν : PermanentOrder K → Fin (meshN + 1) → ℝ,
    (∀ π j, 0 ≤ ν π j) →
    (∀ π, ∑ j : Fin (meshN + 1), ν π j = 1) →
    (∀ π, (∑ j : Fin (meshN + 1), ν π j * meshPoint j.val) ∈ Set.Icc X (min 1 q)) →
    ∀ B : {B : K // B ≠ self},
      surplus X ≤ discTestValue T prob self Z q X ν b s σ B

private lemma branch_v1_mem_Icc {t x r z : ℝ}
    (hx0 : 0 ≤ x) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hz_lo : t * r ≤ z) (hz_hi : z ≤ (x + t) * r) :
    (if x = 0 then (1 : ℝ) else 1 - ((x + t) * r - z) / x) ∈ Set.Icc (0 : ℝ) 1 := by
  split_ifs with hx
  · exact ⟨zero_le_one, le_rfl⟩
  · have hxp : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    have hd0 : 0 ≤ ((x + t) * r - z) / x := div_nonneg (by linarith) hxp.le
    have hd1 : ((x + t) * r - z) / x ≤ 1 := (div_le_one hxp).mpr (by nlinarith [hr.2])
    exact ⟨by linarith, by linarith⟩

private lemma branch_v0_mem_Icc {t x r z : ℝ} {σ : Fin 2}
    (ht0 : 0 < t) (hxt : x + t ≤ 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hz_lo : t * r ≤ z) (hz_hi : z ≤ t) :
    1 - ((1 - x - t) * r + (1 - (σ : ℝ)) * z) / (1 - x) ∈ Set.Icc (0 : ℝ) 1 := by
  have h1x : 0 < 1 - x := by linarith
  have hσ0 : (0 : ℝ) ≤ (σ : ℝ) := Nat.cast_nonneg _
  have hσ1 : (σ : ℝ) ≤ 1 := by fin_cases σ <;> norm_num
  have hz0 : 0 ≤ z := le_trans (mul_nonneg ht0.le hr.1) hz_lo
  have hd0 := div_nonneg (by nlinarith [hr.1] : 0 ≤ (1 - x - t) * r + (1 - (σ : ℝ)) * z) h1x.le
  have hd1 := (div_le_one h1x).mpr (by nlinarith [hr.2] : (1 - x - t) * r + (1 - (σ : ℝ)) * z ≤ 1 - x)
  exact ⟨by linarith, by linarith⟩

private lemma sec8_meshTestWithSurplus_iff_disc.{u} (h41 : S_clm_4_1.{u})
    {K : Type} [Fintype K] [DecidableEq K]
    (ct : ClmSec8Conclusion.CostTable)
    {prob : K → ℝ} (hnn : ∀ k, 0 ≤ prob k) (hsum : ∑ k, prob k = 1)
    {self : K} (ht0 : 0 < prob self)
    {Z : PermanentOrder K → ℝ → ℝ}
    (hZ : ∀ π : PermanentOrder K,
      IsControl (prob self) (predecessorMass prob π.precedes self) (Z π))
    (b s : ℝ) (σ : Fin 2) (surplus : ℝ → ℝ) :
    ClmSec8Conclusion.MeshTestWithSurplus ct prob self Z b s σ surplus ↔
      DiscMeshTest (toCostTable ct) prob self Z b s σ surplus := by
  have hval : ∀ q X ν B,
      ClmSec8Conclusion.testValueTB ct prob self Z q X ν b s σ B =
        discTestValue (toCostTable ct) prob self Z q X ν b s σ B := by
    intro q X ν B
    unfold ClmSec8Conclusion.testValueTB discTestValue
    dsimp only
    refine score_congr rfl gammaConst_eq_targetGamma ?_ ?_ ?_ ?_
    · have hA : ∀ A : {A : K // A ≠ self},
          (∑ π : PermanentOrder K, (permanentOrderPMF K π).toReal *
            ∑ k : Fin (meshN + 1), ν π k *
              ClmSec8Conclusion.tableF ct (π.keyClass self)
                (if π.rank A.1 < π.rank self then 1 else 0) q (meshPoint k.val)) =
          discOldCost (toCostTable ct) self q ν A.1 := by
        intro A
        unfold discOldCost discExpect
        refine Finset.sum_congr rfl fun π _ =>
          congrArg (fun x => (permanentOrderPMF K π).toReal * x) ?_
        refine Finset.sum_congr rfl fun k _ => congrArg (fun x => ν π k * x) ?_
        exact tableF_eq ct (π.keyClass self) (if π.rank A.1 < π.rank self then 1 else 0)
          q (meshPoint_mem_Icc_fin k)
      exact le_antisymm
        (sup'_le_sup'_of_map _ _ _ _ _ _ fun A _ => ⟨A, Finset.mem_univ A, (hA A).le⟩)
        (sup'_le_sup'_of_map _ _ _ _ _ _ fun A _ => ⟨A, Finset.mem_univ A, (hA A).symm.le⟩)
    · rw [tableA_eq]
    · unfold discNewCost discExpect discNewTerm
      dsimp only
      refine Finset.sum_congr rfl fun π _ => congrArg _ ?_
      refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
      have ⟨hx0, hxt⟩ := predecessorMass_bounds hnn hsum π self
      have hv := meshPoint_mem_Icc_fin k
      have hr : 1 - meshPoint k.val ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
      have ⟨hz_lo, hz_hi⟩ := isControl_bounds h41 ht0 (by linarith) hx0 hxt (hZ π) _ hr
      have hv1 := branch_v1_mem_Icc hx0 hr hz_lo (hz_hi.trans (min_le_right _ _))
      have hv0 := branch_v0_mem_Icc (σ := σ) ht0 hxt hr hz_lo (hz_hi.trans (min_le_left _ _))
      have h1x : 1 - predecessorMass prob π.precedes self ≠ 0 := by linarith
      rw [exposureQ_eq_maxExposure, if_neg h1x, tableF_eq ct _ _ _ hv1, tableF_eq ct _ _ _ hv0]
    · rw [exposureQ_eq_maxExposure, tableA_eq]
  unfold ClmSec8Conclusion.MeshTestWithSurplus DiscMeshTest
    ClmSec8Conclusion.ellBound ClmSec8Conclusion.uBound
  rw [exposureQ_eq_maxExposure]
  constructor <;> intro h q hq X hX ν hν0 hν1 hνm B
  · rw [← hval]; exact h q hq X hX ν hν0 hν1 hνm B
  · rw [hval]; exact h q hq X hX ν hν0 hν1 hνm B

private lemma base_inj {V : Type*} :
    Function.Injective (WithPhantom.base : V → WithPhantom V) :=
  fun _ _ h => WithPhantom.base.inj h

private lemma predecessorMass_extend_restrict {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (i : V) (πExt : PermanentOrder (WithPhantom V)) :
    predecessorMass d (restrictOrder WithPhantom.base base_inj πExt).precedes i =
      predecessorMass (extendSelectionWithPhantom d) πExt.precedes (.base i) :=
  predecessorMass_restrictOrder WithPhantom.base base_inj d (extendSelectionWithPhantom d)
    i (.base i) rfl (fun _ => rfl)
    (fun w hw => by cases w with | phantom => rfl | base v => exact (hw v rfl).elim) πExt

set_option maxHeartbeats 800000 in
private lemma lawTestValue_eq_disc
    (T : UL.CostTable) {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ)
    (q X b s : ℝ) (σ : Fin 2)
    (ν : PermanentOrder (WithPhantom V) → Measure ℝ)
    (hν : ∀ πExt, IsMeshLaw (ν πExt))
    (B : WithPhantom V) (hB : B ∈ rivalsOf i) :
    lawTestValueWithGamma targetGamma T i d Z q X ν b s (σ : ℝ) B =
      discTestValue T (extendSelectionWithPhantom d) (.base i)
        (fun πExt => Z (restrictOrder WithPhantom.base base_inj πExt))
        q X (fun πExt j => (ν πExt {meshPoint j.val}).toReal) b s σ
        ⟨B, (Finset.mem_erase.mp hB).1⟩ := by
  have hres_inj : ∀ p : (V → ℝ) × ℝ, Function.Injective (extendKeysWithPhantom p.1 p.2) →
      restrictOrder WithPhantom.base base_inj (extendedPermanentOrder p.1 p.2) =
        permanentOrderOfKeys p.1 :=
    fun p hp => restrictOrder_permanentOrderOfKeys WithPhantom.base base_inj hp
  have hpred_inj : ∀ p : (V → ℝ) × ℝ, Function.Injective (extendKeysWithPhantom p.1 p.2) →
      alg1PredMass d (permanentOrderOfKeys p.1) i =
        predecessorMass (extendSelectionWithPhantom d)
          (extendedPermanentOrder p.1 p.2).precedes (.base i) := by
    intro p hp
    rw [← predecessorMass_eq_alg1PredMass, ← hres_inj p hp, predecessorMass_extend_restrict]
  have hind_inj : ∀ (p : (V → ℝ) × ℝ), Function.Injective (extendKeysWithPhantom p.1 p.2) →
      ∀ A : WithPhantom V,
        rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 A i =
          if (extendedPermanentOrder p.1 p.2).rank A <
              (extendedPermanentOrder p.1 p.2).rank (.base i) then 1 else 0 := by
    intro ⟨θ, θp⟩ hinj A
    have hinj_base : Function.Injective θ := fun a b hab =>
      WithPhantom.base.inj (hinj (show extendKeysWithPhantom θ θp (.base a) =
        extendKeysWithPhantom θ θp (.base b) from hab))
    have h1 := hasPermanentOrder_of_injective hinj_base
    have h2 := hasPermanentOrder_of_injective hinj
    unfold rivalIndicatorWithPhantom
    have hiff : rivalPrecedes (permanentOrderOfKeys θ) θ θp A i ↔
        (extendedPermanentOrder θ θp).rank A <
          (extendedPermanentOrder θ θp).rank (.base i) := by
      cases A with
      | base j => exact (h1.1 j i).trans (h2.1 (.base j) (.base i)).symm
      | phantom => exact (h2.1 .phantom (.base i)).symm
    by_cases h : (extendedPermanentOrder θ θp).rank A <
        (extendedPermanentOrder θ θp).rank (.base i)
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  let w : PermanentOrder (WithPhantom V) → Fin (meshN + 1) → ℝ :=
    fun πExt j => (ν πExt {meshPoint j.val}).toReal
  have hgain : lawExpectedGain Z ν =
      discGain (fun πExt => Z (restrictOrder WithPhantom.base base_inj πExt)) w := by
    unfold lawExpectedGain discGain discExpect
    rw [← integral_keyMeasureWithPhantom_extended]
    refine integral_congr_ae ?_
    filter_upwards [keyMeasureWithPhantom_ae_injective V] with p hp
    dsimp only [w]
    rw [← hres_inj p hp, integral_of_isMeshLaw (hν _)]
  have hold : ∀ A : WithPhantom V,
      lawRivalExpectedCost T q i ν A = discOldCost T (.base i) q w A := by
    intro A
    unfold lawRivalExpectedCost discOldCost discExpect
    rw [← integral_keyMeasureWithPhantom_extended]
    refine integral_congr_ae ?_
    filter_upwards [keyMeasureWithPhantom_ae_injective V] with p hp
    dsimp only [w]
    rw [hind_inj p hp A, integral_of_isMeshLaw (hν _)]
    rfl
  have hq' : exposureUpdate q (d i) (σ : ℝ) = min maxExposure (q + (σ : ℝ) * d i) := by
    simp [exposureUpdate, maxExposure_eq_exposureCap]
  have hnew : lawPosteriorExpectedCost T q i d Z ν (σ : ℝ) B =
      discNewCost T (extendSelectionWithPhantom d) (.base i)
        (fun πExt => Z (restrictOrder WithPhantom.base base_inj πExt)) q w σ B := by
    unfold lawPosteriorExpectedCost discNewCost discExpect
    rw [← integral_keyMeasureWithPhantom_extended]
    refine integral_congr_ae ?_
    filter_upwards [keyMeasureWithPhantom_ae_injective V] with p hp
    dsimp only [w, extendSelectionWithPhantom]
    rw [hpred_inj p hp, hind_inj p hp B, ← hres_inj p hp, hq', integral_of_isMeshLaw (hν _)]
    refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
    exact posteriorOp_eq_discNewTerm T q (d i) _ _ σ _ _ (meshPoint j.val)
  have hsup :
      (rivalsOf i).sup'
          ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
          (fun A => lawRivalExpectedCost T q i ν A) =
        (Finset.univ : Finset {A : WithPhantom V // A ≠ .base i}).sup'
          ⟨⟨B, (Finset.mem_erase.mp hB).1⟩, Finset.mem_univ _⟩
          (fun A => discOldCost T (.base i) q w A.1) := by
    apply le_antisymm
    · exact sup'_le_sup'_of_map _ _ _ _ _ _ fun A hA =>
        ⟨⟨A, (Finset.mem_erase.mp hA).1⟩, Finset.mem_univ _, (hold A).le⟩
    · exact sup'_le_sup'_of_map _ _ _ _ _ _ fun A _ =>
        ⟨A.1, Finset.mem_erase.mpr ⟨A.2, Finset.mem_univ _⟩, (hold A.1).symm.le⟩
  unfold lawTestValueWithGamma testValueFromExpWithGamma discTestValue
  dsimp only
  refine score_congr hgain rfl hsup rfl hnew ?_
  change T.evalBaseline (exposureUpdate q (d i) (σ : ℝ)) * indepCoverageUpdate X (d i) (σ : ℝ) =
    T.evalBaseline (min maxExposure (q + (σ : ℝ) * d i)) * (X + (σ : ℝ) * d i * (1 - X))
  rw [hq']
  rfl

private lemma meshTestPassesWithSurplus_iff_disc
    (T : UL.CostTable) {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ)
    (b s : ℝ) (σ : Fin 2) (surplus : ℝ → ℝ) :
    meshTestPassesWithSurplus T i d Z b s (σ : ℝ) surplus ↔
      DiscMeshTest T (extendSelectionWithPhantom d) (.base i)
        (fun πExt => Z (restrictOrder WithPhantom.base base_inj πExt)) b s σ surplus := by
  constructor
  · intro h q hq X hX ν hν0 hν1 hνm B
    let μ : PermanentOrder (WithPhantom V) → Measure ℝ := fun π => diracMeshLaw (ν π)
    have hμ_law : ∀ π, IsMeshLaw (μ π) := fun π => diracMeshLaw_isMeshLaw (hν0 π) (hν1 π)
    have hμ_for : ∀ π, IsMeshLawFor q X (μ π) := by
      intro π
      refine ⟨hμ_law π, ?_⟩
      rw [integral_of_isMeshLaw (hμ_law π) (fun v => v)]
      have hmean : ∑ j : Fin (meshN + 1), (μ π {meshPoint j.val}).toReal * meshPoint j.val =
          ∑ j : Fin (meshN + 1), ν π j * meshPoint j.val :=
        Finset.sum_congr rfl fun j _ => by simp [μ, diracMeshLaw_singleton (hν0 π) j]
      rw [hmean, exposureUpper]
      exact hνm π
    have hq' : q ∈ Set.Icc (0 : ℝ) exposureCap := by rwa [← maxExposure_eq_exposureCap]
    have hB : B.1 ∈ rivalsOf i := Finset.mem_erase.mpr ⟨B.2, Finset.mem_univ _⟩
    have hval := h q hq' X hX μ hμ_for B.1 hB
    rw [lawTestValue_eq_disc T i d Z q X b s σ μ hμ_law B.1 hB] at hval
    have hν_eq : (fun πExt j => (μ πExt {meshPoint (j : Fin (meshN + 1)).val}).toReal) = ν :=
      funext fun π => funext fun j => diracMeshLaw_singleton (hν0 π) j
    rwa [hν_eq] at hval
  · intro h q hq X hX μ hμ B hB
    have hq' : q ∈ Set.Icc (0 : ℝ) maxExposure := by rwa [maxExposure_eq_exposureCap]
    let ν : PermanentOrder (WithPhantom V) → Fin (meshN + 1) → ℝ :=
      fun π j => (μ π {meshPoint j.val}).toReal
    have hν0 : ∀ π j, 0 ≤ ν π j := fun _ _ => ENNReal.toReal_nonneg
    have hν1 : ∀ π, ∑ j, ν π j = 1 := by
      intro π
      haveI := (hμ π).1.1
      have := integral_of_isMeshLaw (hμ π).1 (fun _ => (1 : ℝ))
      simpa [ν] using this.symm
    have hνm : ∀ π, (∑ j, ν π j * meshPoint j.val) ∈ Set.Icc X (min 1 q) := by
      intro π
      have := integral_of_isMeshLaw (hμ π).1 (fun v => v)
      change (∑ j, ν π j * meshPoint j.val) ∈ Set.Icc X (exposureUpper q)
      rw [show (∑ j, ν π j * meshPoint j.val) = ∫ v, v ∂(μ π) from this.symm]
      exact (hμ π).2
    rw [lawTestValue_eq_disc T i d Z q X b s σ μ (fun π => (hμ π).1) B hB]
    exact h q hq' X hX ν hν0 hν1 hνm ⟨B, (Finset.mem_erase.mp hB).1⟩

private lemma meshTestPasses_iff_disc
    (T : UL.CostTable) {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ)
    (b s : ℝ) (σ : Fin 2) :
    meshTestPasses T i d Z b s (σ : ℝ) ↔
      DiscMeshTest T (extendSelectionWithPhantom d) (.base i)
        (fun πExt => Z (restrictOrder WithPhantom.base base_inj πExt)) b s σ (fun _ => 0) :=
  meshTestPassesWithSurplus_iff_disc T i d Z b s σ (fun _ => 0)

set_option maxHeartbeats 800000 in
private lemma discMeshTest_of_embed
    (T : UL.CostTable)
    {K₁ K₂ : Type*} [Fintype K₁] [DecidableEq K₁] [Fintype K₂] [DecidableEq K₂]
    (prob₁ : K₁ → ℝ) (prob₂ : K₂ → ℝ) (self₁ : K₁) (self₂ : K₂)
    (Z₁ : PermanentOrder K₁ → ℝ → ℝ) (Z₂ : PermanentOrder K₂ → ℝ → ℝ)
    (b s : ℝ) (σ : Fin 2) (surplus : ℝ → ℝ)
    (hbs : 0 ≤ b + s)
    (hemb : ∀ B₂ : {B : K₂ // B ≠ self₂},
      ∃ (ι : K₁ → K₂) (hι : Function.Injective ι) (B₁ : {B : K₁ // B ≠ self₁}),
        ι self₁ = self₂ ∧
        ι B₁.1 = B₂.1 ∧
        (∀ u : K₁, prob₂ (ι u) = prob₁ u) ∧
        (∀ w : K₂, (∀ u : K₁, ι u ≠ w) → prob₂ w = 0) ∧
        (∀ π₂ : PermanentOrder K₂, Z₁ (restrictOrder ι hι π₂) = Z₂ π₂))
    (h1 : DiscMeshTest T prob₁ self₁ Z₁ b s σ surplus) :
    DiscMeshTest T prob₂ self₂ Z₂ b s σ surplus := by
  intro q hq X hX ν₂ hν₂0 hν₂1 hν₂m B₂
  obtain ⟨ι, hι, B₁, hself, hB, hpin, hpout, hZ⟩ := hemb B₂
  let res : PermanentOrder K₂ → PermanentOrder K₁ := restrictOrder ι hι
  let P₁ : PermanentOrder K₁ → ℝ := fun π₁ => (permanentOrderPMF K₁ π₁).toReal
  let P₂ : PermanentOrder K₂ → ℝ := fun π₂ => (permanentOrderPMF K₂ π₂).toReal
  let fib : PermanentOrder K₁ → Finset (PermanentOrder K₂) :=
    fun π₁ => Finset.univ.filter (fun π₂ => res π₂ = π₁)
  have hP₁_pos : ∀ π₁, 0 < P₁ π₁ := fun π₁ => permanentOrderPMF_toReal_pos π₁
  have hP₂_nn : ∀ π₂, 0 ≤ P₂ π₂ := fun _ => ENNReal.toReal_nonneg
  have hfib : ∀ π₁, ∑ π₂ ∈ fib π₁, P₂ π₂ = P₁ π₁ :=
    fun π₁ => sum_pmf_fiber_restrictOrder ι hι π₁
  let ν₁ : PermanentOrder K₁ → Fin (meshN + 1) → ℝ :=
    fun π₁ j => (∑ π₂ ∈ fib π₁, P₂ π₂ * ν₂ π₂ j) / P₁ π₁
  have hν₁0 : ∀ π₁ j, 0 ≤ ν₁ π₁ j := fun π₁ j =>
    div_nonneg (Finset.sum_nonneg fun π₂ _ => mul_nonneg (hP₂_nn π₂) (hν₂0 π₂ j)) (hP₁_pos π₁).le
  have hν₁1 : ∀ π₁, ∑ j, ν₁ π₁ j = 1 := by
    intro π₁
    dsimp only [ν₁]
    rw [← Finset.sum_div, Finset.sum_comm]
    have : ∑ π₂ ∈ fib π₁, ∑ j, P₂ π₂ * ν₂ π₂ j = ∑ π₂ ∈ fib π₁, P₂ π₂ :=
      Finset.sum_congr rfl fun π₂ _ => by rw [← Finset.mul_sum, hν₂1 π₂, mul_one]
    rw [this, hfib π₁, div_self (hP₁_pos π₁).ne']
  have hν₁m : ∀ π₁, (∑ j, ν₁ π₁ j * meshPoint j.val) ∈ Set.Icc X (min 1 q) := by
    intro π₁
    have hrew : ∑ j, ν₁ π₁ j * meshPoint j.val =
        (∑ π₂ ∈ fib π₁, P₂ π₂ * ∑ j, ν₂ π₂ j * meshPoint j.val) / P₁ π₁ := by
      dsimp only [ν₁]
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun π₂ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hrew, Set.mem_Icc, le_div_iff₀ (hP₁_pos π₁), div_le_iff₀ (hP₁_pos π₁)]
    constructor
    · calc X * P₁ π₁ = ∑ π₂ ∈ fib π₁, P₂ π₂ * X := by
            rw [← Finset.sum_mul, hfib π₁, mul_comm]
        _ ≤ ∑ π₂ ∈ fib π₁, P₂ π₂ * ∑ j, ν₂ π₂ j * meshPoint j.val :=
            Finset.sum_le_sum fun π₂ _ => mul_le_mul_of_nonneg_left (hν₂m π₂).1 (hP₂_nn π₂)
    · calc ∑ π₂ ∈ fib π₁, P₂ π₂ * ∑ j, ν₂ π₂ j * meshPoint j.val
          ≤ ∑ π₂ ∈ fib π₁, P₂ π₂ * min 1 q :=
            Finset.sum_le_sum fun π₂ _ => mul_le_mul_of_nonneg_left (hν₂m π₂).2 (hP₂_nn π₂)
        _ = min 1 q * P₁ π₁ := by rw [← Finset.sum_mul, hfib π₁, mul_comm]
  have hexp : ∀ fn : PermanentOrder K₁ → Fin (meshN + 1) → ℝ,
      discExpect ν₁ fn = discExpect ν₂ (fun π₂ j => fn (res π₂) j) := by
    intro fn
    unfold discExpect
    have hstep : ∀ π₁ : PermanentOrder K₁,
        P₁ π₁ * ∑ j, ν₁ π₁ j * fn π₁ j =
          ∑ π₂ ∈ fib π₁, P₂ π₂ * ∑ j, ν₂ π₂ j * fn (res π₂) j := by
      intro π₁
      dsimp only [ν₁]
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [mul_div_cancel₀ _ (hP₁_pos π₁).ne']
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π₂ hπ₂ => ?_
      have hres : res π₂ = π₁ := (Finset.mem_filter.mp hπ₂).2
      rw [hres, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    change ∑ π₁, P₁ π₁ * ∑ j, ν₁ π₁ j * fn π₁ j = ∑ π₂, P₂ π₂ * ∑ j, ν₂ π₂ j * fn (res π₂) j
    simp_rw [hstep, fib, Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun π₂ _ => by simp
  have hpred : ∀ π₂, predecessorMass prob₁ (res π₂).precedes self₁ =
      predecessorMass prob₂ π₂.precedes self₂ :=
    predecessorMass_restrictOrder ι hι prob₁ prob₂ self₁ self₂ hself hpin hpout
  have hkey : ∀ π₂, (res π₂).keyClass self₁ = π₂.keyClass self₂ := fun π₂ => by
    rw [← hself]; rfl
  have hrank : ∀ π₂ u, (res π₂).rank u < (res π₂).rank self₁ ↔
      π₂.rank (ι u) < π₂.rank self₂ := fun π₂ u => by
    rw [← hself]; exact restrictOrder_rank_lt_iff ι hι π₂ u self₁
  have ht_eq : prob₁ self₁ = prob₂ self₂ := by rw [← hself, hpin self₁]
  refine le_trans (h1 q hq X hX ν₁ hν₁0 hν₁1 hν₁m B₁) ?_
  unfold discTestValue
  rw [ht_eq]
  refine score_mono hbs ?_ ?_ ?_
  · unfold discGain
    rw [hexp]
    congr 1; funext π₂ j; rw [show Z₁ (res π₂) = Z₂ π₂ from hZ π₂]
  · refine sup'_le_sup'_of_map _ _ _ _ _ _ fun A₁ _ => ?_
    have hA₂_ne : ι A₁.1 ≠ self₂ := by rw [← hself]; exact fun h => A₁.2 (hι h)
    refine ⟨⟨ι A₁.1, hA₂_ne⟩, Finset.mem_univ _, le_of_eq ?_⟩
    unfold discOldCost
    rw [hexp]
    congr 1; funext π₂ j; simp only [hkey π₂, hrank π₂ A₁.1]
  · unfold discNewCost
    rw [hexp]
    congr 1; funext π₂ j
    simp only [ht_eq, hkey π₂, hrank π₂ B₁.1, hB, hpred π₂, show Z₁ (res π₂) = Z₂ π₂ from hZ π₂]

private lemma discMeshTest_of_embed_pred
    (T : UL.CostTable)
    {K₁ K₂ : Type*} [Fintype K₁] [DecidableEq K₁] [Fintype K₂] [DecidableEq K₂]
    (prob₁ : K₁ → ℝ) (prob₂ : K₂ → ℝ) (self₁ : K₁) (self₂ : K₂)
    (fZ : ℝ → ℝ → ℝ)
    (b s : ℝ) (σ : Fin 2) (surplus : ℝ → ℝ)
    (hbs : 0 ≤ b + s)
    (hemb : ∀ B₂ : {B : K₂ // B ≠ self₂},
      ∃ (ι : K₁ → K₂) (B₁ : {B : K₁ // B ≠ self₁}),
        Function.Injective ι ∧
        ι self₁ = self₂ ∧
        ι B₁.1 = B₂.1 ∧
        (∀ u : K₁, prob₂ (ι u) = prob₁ u) ∧
        (∀ w : K₂, (∀ u : K₁, ι u ≠ w) → prob₂ w = 0))
    (h1 : DiscMeshTest T prob₁ self₁
      (fun π => fZ (predecessorMass prob₁ π.precedes self₁)) b s σ surplus) :
    DiscMeshTest T prob₂ self₂
      (fun π => fZ (predecessorMass prob₂ π.precedes self₂)) b s σ surplus :=
  discMeshTest_of_embed T prob₁ prob₂ self₁ self₂ _ _ b s σ surplus hbs
    (fun B₂ => by
      obtain ⟨ι, B₁, hι, hself, hB, hpin, hpout⟩ := hemb B₂
      exact ⟨ι, hι, B₁, hself, hB, hpin, hpout, fun π₂ => by
        rw [predecessorMass_restrictOrder ι hι prob₁ prob₂ self₁ self₂ hself hpin hpout π₂]⟩)
    h1

/-! ### 4. `posRivals`, `rivalListProb`, `profileProb`, and equivalence bridges -/

private lemma posRivals_pos (r : List ℝ) : ∀ w ∈ ClmSec8Conclusion.posRivals r, 0 < w := by
  intro w hw
  unfold ClmSec8Conclusion.posRivals at hw
  simpa using (List.mem_filter.mp hw).2

private lemma posRivals_sum {r : List ℝ} (hr : ∀ w ∈ r, 0 ≤ w) :
    (ClmSec8Conclusion.posRivals r).sum = r.sum := by
  unfold ClmSec8Conclusion.posRivals
  induction r with
  | nil => simp
  | cons x xs ih =>
    have hx := hr x (by simp)
    have hxs : ∀ w ∈ xs, 0 ≤ w := fun w hw => hr w (by simp [hw])
    by_cases hxp : 0 < x
    · rw [List.filter_cons_of_pos (by simpa using hxp), List.sum_cons, List.sum_cons, ih hxs]
    · have hx0 : x = 0 := le_antisymm (le_of_not_gt hxp) hx
      rw [List.filter_cons_of_neg (by simpa using hxp), List.sum_cons, hx0, zero_add, ih hxs]

private lemma exists_emb_filter {α : Type*} (p : α → Bool) (r : List α) :
    ∃ e : Fin (r.filter p).length ↪ Fin r.length,
      (∀ j, r[e j] = (r.filter p)[j]) ∧
      (∀ k : Fin r.length, k ∉ Set.range e → p r[k] = false) := by
  induction r with
  | nil =>
    exact ⟨⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩,
      fun j => Fin.elim0 j, fun k => Fin.elim0 k⟩
  | cons x xs ih =>
    rcases ih with ⟨e, he, hnot⟩
    cases hx : p x with
    | false =>
      have hfeq : (x :: xs).filter p = xs.filter p := List.filter_cons_of_neg (by simp [hx])
      have haux : ∀ (l : List α), l = xs.filter p →
          ∃ e' : Fin l.length ↪ Fin (x :: xs).length,
            (∀ j, (x :: xs)[e' j] = l[j]) ∧
            (∀ k : Fin (x :: xs).length, k ∉ Set.range e' → p (x :: xs)[k] = false) := by
        rintro l rfl
        refine ⟨⟨fun j => (e j).succ, fun a b hab => e.injective (Fin.succ_inj.mp hab)⟩,
          fun j => he j, ?_⟩
        intro k
        refine Fin.cases (fun _ => hx) (fun k' hk' => ?_) k
        exact hnot k' (fun ⟨j, hj⟩ => hk' ⟨j, congrArg Fin.succ hj⟩)
      exact haux _ hfeq
    | true =>
      have hfeq : (x :: xs).filter p = x :: xs.filter p := List.filter_cons_of_pos hx
      have haux : ∀ (l : List α), l = x :: xs.filter p →
          ∃ e' : Fin l.length ↪ Fin (x :: xs).length,
            (∀ j, (x :: xs)[e' j] = l[j]) ∧
            (∀ k : Fin (x :: xs).length, k ∉ Set.range e' → p (x :: xs)[k] = false) := by
        rintro l rfl
        let f : Fin ((xs.filter p).length + 1) → Fin (xs.length + 1) :=
          Fin.cases 0 (fun j => (e j).succ)
        have hf_inj : Function.Injective f := by
          intro a
          refine Fin.cases ?_ (fun a' => ?_) a <;> intro b <;>
            refine Fin.cases ?_ (fun b' => ?_) b
          · intro _; rfl
          · intro h; exact absurd h (Fin.succ_ne_zero _).symm
          · intro h; exact absurd h (Fin.succ_ne_zero _)
          · intro h; exact congrArg Fin.succ (e.injective (Fin.succ_inj.mp h))
        refine ⟨⟨f, hf_inj⟩, ?_, ?_⟩
        · intro j; exact Fin.cases rfl (fun j' => he j') j
        · intro k
          refine Fin.cases (fun hk => (hk ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩).elim) (fun k' hk' => ?_) k
          exact hnot k' (fun ⟨j, hj⟩ => hk' ⟨j.succ, congrArg Fin.succ hj⟩)
      exact haux _ hfeq

private lemma exists_emb_posRivals {r : List ℝ} (hr : ∀ w ∈ r, 0 ≤ w) :
    ∃ e : Fin (ClmSec8Conclusion.posRivals r).length ↪ Fin r.length,
      (∀ j, r[e j] = (ClmSec8Conclusion.posRivals r)[j]) ∧
      (∀ k : Fin r.length, k ∉ Set.range e → r[k] = 0) := by
  let p : ℝ → Bool := open Classical in fun x => decide (0 < x)
  obtain ⟨e, he, hnot⟩ := exists_emb_filter p r
  refine ⟨e, he, fun k hk => ?_⟩
  have hf := hnot k hk
  dsimp only [p] at hf
  have hle : r[k] ≤ 0 := not_lt.mp (by simpa using hf)
  exact le_antisymm hle (hr _ (List.getElem_mem k.isLt))

private lemma sum_fin_getElem (l : List ℝ) : ∑ j : Fin l.length, l[j] = l.sum := by
  rw [← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) (by simp)

private lemma rivalListProb_simplex {t : ℝ} (ht0 : 0 ≤ t) {r : List ℝ}
    (hr : ∀ w ∈ r, 0 ≤ w) (hsum : r.sum = 1 - t) :
    (∀ x, 0 ≤ ClmSec8Conclusion.rivalListProb t r x) ∧
      ∑ x, ClmSec8Conclusion.rivalListProb t r x = 1 := by
  constructor
  · intro x
    rcases x with _ | (_ | j)
    · exact ht0
    · exact le_rfl
    · exact (posRivals_pos r _ (List.getElem_mem j.isLt)).le
  · simp only [Fintype.sum_option, ClmSec8Conclusion.rivalListProb, zero_add]
    rw [sum_fin_getElem, posRivals_sum hr, hsum]
    ring

private lemma rivalProfile_posRivals_simplex {t : ℝ} (ht0 : 0 ≤ t) {r : List ℝ}
    (hr : ∀ w ∈ r, 0 ≤ w) (hsum : r.sum = 1 - t) :
    rivalProfile t (ClmSec8Conclusion.posRivals r) (ClmSec8Conclusion.posRivals r).length ∈
      stdSimplex ℝ (Option (Fin (ClmSec8Conclusion.posRivals r).length)) := by
  rw [rivalProfile_eq_of_length]
  refine ⟨?_, ?_⟩
  · intro x
    cases x with
    | none => exact ht0
    | some j => exact (posRivals_pos r _ (List.getElem_mem j.isLt)).le
  · simp only [Fintype.sum_option]
    rw [sum_fin_getElem, posRivals_sum hr, hsum]
    ring

private lemma profileProb_simplex {V : Type} [Fintype V] {d : V → ℝ}
    (hd : d ∈ stdSimplex ℝ V) :
    (∀ x, 0 ≤ ClmSec8Conclusion.profileProb d x) ∧
      ∑ x, ClmSec8Conclusion.profileProb d x = 1 := by
  refine ⟨fun x => by cases x with | none => exact le_rfl | some v => exact hd.1 v, ?_⟩
  simp [Fintype.sum_option, ClmSec8Conclusion.profileProb, hd.2]

private lemma rivalList_to_auxListTestPassesWithEta.{u} (h41 : S_clm_4_1.{u})
    (ct : ClmSec8Conclusion.CostTable) {η t p f : ℝ} {r : List ℝ}
    (ht0 : 0 < t) (hη : ValidSmoothingParam t η)
    (hr : ∀ w ∈ r, 0 ≤ w) (hsum : r.sum = 1 - t)
    (htest : ClmSec8Conclusion.MeshTestWithSurplus ct
      (ClmSec8Conclusion.rivalListProb t r) none
      (fun π => smoothedControl t
        (predecessorMass (ClmSec8Conclusion.rivalListProb t r) π.precedes none) η)
      p (1 - p) 1 (fun X => f * t * (1 - X))) :
    AuxListTestPassesWithEta (toCostTable ct) η t p f r := by
  have ⟨hnn, hs⟩ := rivalListProb_simplex ht0.le hr hsum
  have hZ : ∀ π : PermanentOrder (Option (Option (Fin (ClmSec8Conclusion.posRivals r).length))),
      IsControl (ClmSec8Conclusion.rivalListProb t r none)
        (predecessorMass (ClmSec8Conclusion.rivalListProb t r) π.precedes none)
        (smoothedControl t
          (predecessorMass (ClmSec8Conclusion.rivalListProb t r) π.precedes none) η) := by
    intro π
    have ⟨hx0, hxt⟩ := predecessorMass_bounds hnn hs π none
    have hxt' : predecessorMass (ClmSec8Conclusion.rivalListProb t r) π.precedes none + t ≤ 1 := hxt
    exact smoothedControl_isControl h41 ht0 (by linarith) hx0 hxt' hη
  have hdisc := (sec8_meshTestWithSurplus_iff_disc h41 ct hnn hs (self := none) ht0 hZ
    p (1 - p) 1 (fun X => f * t * (1 - X))).mp htest
  obtain ⟨e0, he0, hnot0⟩ := exists_emb_posRivals hr
  intro M hM
  dsimp only
  have hiff := meshTestPassesWithSurplus_iff_disc (toCostTable ct) (none : Option (Fin M))
    (rivalProfile t r M)
    (fun π => smoothedControl t (alg1PredMass (rivalProfile t r M) π none) η)
    p (1 - p) 1 (fun X => f * t * (1 - X))
  rw [fin2_one_cast] at hiff
  refine hiff.mpr ?_
  dsimp only
  have hZeq : (fun πExt : PermanentOrder (WithPhantom (Option (Fin M))) =>
      smoothedControl t (alg1PredMass (rivalProfile t r M)
        (restrictOrder WithPhantom.base base_inj πExt) none) η) =
      (fun πExt => smoothedControl t
        (predecessorMass (extendSelectionWithPhantom (rivalProfile t r M))
          πExt.precedes (.base none)) η) := by
    funext πExt
    rw [← predecessorMass_eq_alg1PredMass, predecessorMass_extend_restrict]
  rw [hZeq]
  refine discMeshTest_of_embed_pred (toCostTable ct)
    (ClmSec8Conclusion.rivalListProb t r)
    (extendSelectionWithPhantom (rivalProfile t r M))
    none (.base none) (fun x => smoothedControl t x η)
    p (1 - p) 1 (fun X => f * t * (1 - X)) (by linarith) ?_ hdisc
  intro ⟨B₂, hB₂⟩
  have hzero_of_not : ∀ j : Fin M,
      (∀ a : Fin (ClmSec8Conclusion.posRivals r).length, (e0 a).val ≠ j.val) →
      r.getD j.val 0 = 0 := by
    intro j hj
    by_cases hlt : j.val < r.length
    · rw [List.getD_eq_getElem r 0 hlt]
      exact hnot0 ⟨j.val, hlt⟩ (fun ⟨a, ha⟩ => hj a (congrArg Fin.val ha))
    · exact List.getD_eq_default r 0 (Nat.le_of_not_lt hlt)
  have mk_emb : ∀ (ph : WithPhantom (Option (Fin M))),
      (ph = .phantom ∨ ∃ jp : Fin M,
        (∀ a : Fin (ClmSec8Conclusion.posRivals r).length, (e0 a).val ≠ jp.val) ∧
        ph = .base (some jp)) →
      let ι : Option (Option (Fin (ClmSec8Conclusion.posRivals r).length)) →
          WithPhantom (Option (Fin M)) := fun u => match u with
        | none => .base none
        | some none => ph
        | some (some a) => .base (some ⟨(e0 a).val, lt_of_lt_of_le (e0 a).isLt hM⟩)
      Function.Injective ι ∧
      ι none = .base none ∧
      (∀ u, extendSelectionWithPhantom (rivalProfile t r M) (ι u) =
        ClmSec8Conclusion.rivalListProb t r u) ∧
      (∀ w, (∀ u, ι u ≠ w) → extendSelectionWithPhantom (rivalProfile t r M) w = 0) := by
    intro ph hph
    dsimp only
    refine ⟨?_, rfl, ?_, ?_⟩
    · intro u₁ u₂ hu
      rcases u₁ with _ | (_ | a₁) <;> rcases u₂ with _ | (_ | a₂) <;>
        rcases hph with rfl | ⟨jp, hjp, rfl⟩ <;> dsimp only at hu
      all_goals try rfl
      all_goals try (simp at hu; done)
      · exact (hjp a₂ (congrArg Fin.val (Option.some.inj (WithPhantom.base.inj hu))).symm).elim
      · exact (hjp a₁ (congrArg Fin.val (Option.some.inj (WithPhantom.base.inj hu)))).elim
      · have hfin := Option.some.inj (WithPhantom.base.inj hu)
        have hv0 := congrArg Fin.val hfin
        have hv : (e0 a₁).val = (e0 a₂).val := hv0
        exact congrArg (fun x => some (some x)) (e0.injective (Fin.ext hv))
      · have hfin := Option.some.inj (WithPhantom.base.inj hu)
        have hv0 := congrArg Fin.val hfin
        have hv : (e0 a₁).val = (e0 a₂).val := hv0
        exact congrArg (fun x => some (some x)) (e0.injective (Fin.ext hv))
    · intro u
      rcases u with _ | (_ | a)
      · rfl
      · rcases hph with rfl | ⟨jp, hjp, rfl⟩
        · rfl
        · exact hzero_of_not jp hjp
      · change r.getD (e0 a).val 0 = (ClmSec8Conclusion.posRivals r)[a]
        rw [List.getD_eq_getElem r 0 (e0 a).isLt]
        exact he0 a
    · intro w hw
      rcases w with (_ | j) | _
      · exact (hw none rfl).elim
      · exact hzero_of_not j fun a ha =>
          hw (some (some a))
            (congrArg (fun x : Fin M => WithPhantom.base (some x))
              (Fin.ext ha : (⟨(e0 a).val, lt_of_lt_of_le (e0 a).isLt hM⟩ : Fin M) = j))
      · rfl
  rcases B₂ with (_ | j) | _
  · exact (hB₂ rfl).elim
  · by_cases hex : ∃ a : Fin (ClmSec8Conclusion.posRivals r).length, (e0 a).val = j.val
    · rcases hex with ⟨a, ha⟩
      obtain ⟨hinj, hs', hpin, hpout⟩ := mk_emb .phantom (Or.inl rfl)
      exact ⟨_, ⟨some (some a), by simp⟩, hinj, hs',
        congrArg (fun x : Fin M => WithPhantom.base (some x))
          (Fin.ext ha : (⟨(e0 a).val, lt_of_lt_of_le (e0 a).isLt hM⟩ : Fin M) = j), hpin, hpout⟩
    · push_neg at hex
      obtain ⟨hinj, hs', hpin, hpout⟩ := mk_emb (.base (some j)) (Or.inr ⟨j, hex, rfl⟩)
      exact ⟨_, ⟨some none, by simp⟩, hinj, hs', rfl, hpin, hpout⟩
  · obtain ⟨hinj, hs', hpin, hpout⟩ := mk_emb .phantom (Or.inl rfl)
    exact ⟨_, ⟨some none, by simp⟩, hinj, hs', rfl, hpin, hpout⟩

private lemma rivalList_to_meshTestPasses.{u} (h41 : S_clm_4_1.{u})
    (ct : ClmSec8Conclusion.CostTable) {t η b s : ℝ} {σ : Fin 2} {r : List ℝ}
    (ht0 : 0 < t) (hη : ValidSmoothingParam t η) (hbs : 0 ≤ b + s)
    (hr : ∀ w ∈ r, 0 ≤ w) (hsum : r.sum = 1 - t)
    (htest : ClmSec8Conclusion.MeshTestPasses ct
      (ClmSec8Conclusion.rivalListProb t r) none
      (fun π => smoothedControl t
        (predecessorMass (ClmSec8Conclusion.rivalListProb t r) π.precedes none) η)
      b s σ) :
    let rp := ClmSec8Conclusion.posRivals r
    let dP := rivalProfile t rp rp.length
    meshTestPasses (toCostTable ct) (none : Option (Fin rp.length)) dP
      (fun π => smoothedControl t (alg1PredMass dP π none) η) b s (σ : ℝ) := by
  intro rp dP
  have ⟨hnn, hs⟩ := rivalListProb_simplex ht0.le hr hsum
  have hZ : ∀ π : PermanentOrder (Option (Option (Fin (ClmSec8Conclusion.posRivals r).length))),
      IsControl (ClmSec8Conclusion.rivalListProb t r none)
        (predecessorMass (ClmSec8Conclusion.rivalListProb t r) π.precedes none)
        (smoothedControl t
          (predecessorMass (ClmSec8Conclusion.rivalListProb t r) π.precedes none) η) := by
    intro π
    have ⟨hx0, hxt⟩ := predecessorMass_bounds hnn hs π none
    have hxt' : predecessorMass (ClmSec8Conclusion.rivalListProb t r) π.precedes none + t ≤ 1 := hxt
    exact smoothedControl_isControl h41 ht0 (by linarith) hx0 hxt' hη
  have hdisc := (sec8_meshTestWithSurplus_iff_disc h41 ct hnn hs (self := none) ht0 hZ
    b s σ (fun _ => 0)).mp htest
  rw [meshTestPasses_iff_disc]
  have hZeq : (fun πExt : PermanentOrder (WithPhantom (Option (Fin rp.length))) =>
      smoothedControl t (alg1PredMass dP (restrictOrder WithPhantom.base base_inj πExt) none) η) =
      (fun πExt => smoothedControl t
        (predecessorMass (extendSelectionWithPhantom dP) πExt.precedes (.base none)) η) := by
    funext πExt
    rw [← predecessorMass_eq_alg1PredMass, predecessorMass_extend_restrict]
  rw [hZeq]
  let ι : Option (Option (Fin rp.length)) → WithPhantom (Option (Fin rp.length))
    | none => .base none
    | some none => .phantom
    | some (some j) => .base (some j)
  have hinj : Function.Injective ι := by
    intro u₁ u₂ hu
    rcases u₁ with _ | (_ | j₁) <;> rcases u₂ with _ | (_ | j₂) <;> simp_all [ι]
  have hpin : ∀ u, extendSelectionWithPhantom dP (ι u) =
      ClmSec8Conclusion.rivalListProb t r u := by
    intro u
    rcases u with _ | (_ | j)
    · rfl
    · rfl
    · change rp.getD j.val 0 = rp[j]
      exact List.getD_eq_getElem rp 0 j.isLt
  have hpout : ∀ w, (∀ u, ι u ≠ w) → extendSelectionWithPhantom dP w = 0 := by
    intro w hw
    rcases w with (_ | j) | _
    · exact (hw none rfl).elim
    · exact (hw (some (some j)) rfl).elim
    · rfl
  refine discMeshTest_of_embed_pred (toCostTable ct)
    (ClmSec8Conclusion.rivalListProb t r) (extendSelectionWithPhantom dP)
    none (.base none) (fun x => smoothedControl t x η) b s σ (fun _ => 0) hbs ?_ hdisc
  intro ⟨B₂, hB₂⟩
  rcases B₂ with (_ | j) | _
  · exact (hB₂ rfl).elim
  · exact ⟨ι, ⟨some (some j), by simp⟩, hinj, rfl, rfl, hpin, hpout⟩
  · exact ⟨ι, ⟨some none, by simp⟩, hinj, rfl, rfl, hpin, hpout⟩

private lemma forgetPhantom_rank_lt_iff {V : Type*} [Fintype V] [DecidableEq V]
    (π : PermanentOrder (Option V)) (u v : V) :
    (ClmSec8Conclusion.forgetPhantom π).rank u < (ClmSec8Conclusion.forgetPhantom π).rank v ↔
      π.rank (some u) < π.rank (some v) := by
  have hfwd : ∀ a b : V, π.rank (some a) < π.rank (some b) →
      (ClmSec8Conclusion.forgetPhantom π).rank a < (ClmSec8Conclusion.forgetPhantom π).rank b := by
    intro a b hab
    change (Finset.univ.filter fun w : V => π.rank (some w) < π.rank (some a)).card <
      (Finset.univ.filter fun w : V => π.rank (some w) < π.rank (some b)).card
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩, by simp⟩
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, lt_trans hw.2 hab⟩
  constructor
  · intro h
    by_contra hnot
    by_cases huv : u = v
    · subst huv; exact lt_irrefl _ h
    · have hne : π.rank (some u) ≠ π.rank (some v) := fun heq =>
        huv (Option.some.inj (π.rank.injective heq))
      exact lt_asymm h (hfwd v u (lt_of_le_of_ne (le_of_not_gt hnot) hne.symm))
  · exact hfwd u v

private lemma predecessorMass_profileProb {V : Type} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (π : PermanentOrder (Option V)) (i : V) :
    predecessorMass (ClmSec8Conclusion.profileProb d) π.precedes (some i) =
      predecessorMass d (ClmSec8Conclusion.forgetPhantom π).precedes i := by
  rw [predecessorMass_eq_sum_univ, predecessorMass_eq_sum_univ, Fintype.sum_option]
  simp only [ClmSec8Conclusion.profileProb, ite_self, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [forgetPhantom_rank_lt_iff]

private lemma meshTestPasses_profile_iff.{u} (h41 : S_clm_4_1.{u})
    (ct : ClmSec8Conclusion.CostTable) {V : Type} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) {i : V} (hi : 0 < d i)
    {Z : PermanentOrder V → ℝ → ℝ}
    (hZ : ∀ π : PermanentOrder V, IsControl (d i) (predecessorMass d π.precedes i) (Z π))
    (b s : ℝ) (σ : Fin 2) (hbs : 0 ≤ b + s) :
    meshTestPasses (toCostTable ct) i d Z b s (σ : ℝ) ↔
      ClmSec8Conclusion.MeshTestPasses ct (ClmSec8Conclusion.profileProb d) (some i)
        (fun π => Z (ClmSec8Conclusion.forgetPhantom π)) b s σ := by
  have ⟨hnn, hs⟩ := profileProb_simplex hd
  have hZ' : ∀ π : PermanentOrder (Option V),
      IsControl (ClmSec8Conclusion.profileProb d (some i))
        (predecessorMass (ClmSec8Conclusion.profileProb d) π.precedes (some i))
        (Z (ClmSec8Conclusion.forgetPhantom π)) := by
    intro π; rw [predecessorMass_profileProb]; exact hZ _
  unfold ClmSec8Conclusion.MeshTestPasses
  rw [meshTestPasses_iff_disc,
    sec8_meshTestWithSurplus_iff_disc h41 ct hnn hs (self := some i) hi hZ']
  let eqv := WithPhantom.equivOption V
  constructor
  · intro h
    refine discMeshTest_of_embed (toCostTable ct)
      (extendSelectionWithPhantom d) (ClmSec8Conclusion.profileProb d)
      (.base i) (some i) _ _ b s σ (fun _ => 0) hbs ?_ h
    intro ⟨B₂, hB₂⟩
    refine ⟨eqv, eqv.injective,
      ⟨eqv.symm B₂, fun he => hB₂ ((eqv.apply_symm_apply B₂).symm.trans (congrArg eqv he))⟩,
      rfl, eqv.apply_symm_apply B₂,
      fun u => by cases u <;> rfl,
      fun w hw => (hw (eqv.symm w) (eqv.apply_symm_apply w)).elim,
      fun π₂ => by
        refine congrArg Z (permanentOrder_ext_of_lt (fun u v => ?_) (fun _ => rfl))
        exact (restrictOrder_rank_lt_iff WithPhantom.base base_inj
            (restrictOrder eqv eqv.injective π₂) u v).trans
          ((restrictOrder_rank_lt_iff eqv eqv.injective π₂ (.base u) (.base v)).trans
            (forgetPhantom_rank_lt_iff π₂ u v).symm)⟩
  · intro h
    refine discMeshTest_of_embed (toCostTable ct)
      (ClmSec8Conclusion.profileProb d) (extendSelectionWithPhantom d)
      (some i) (.base i) _ _ b s σ (fun _ => 0) hbs ?_ h
    intro ⟨B₂, hB₂⟩
    refine ⟨eqv.symm, eqv.symm.injective,
      ⟨eqv B₂, fun he => hB₂ (eqv.injective (show eqv B₂ = eqv (.base i) from he))⟩,
      rfl, eqv.symm_apply_apply B₂,
      fun u => by cases u <;> rfl,
      fun w hw => (hw (eqv w) (eqv.symm_apply_apply w)).elim,
      fun π₂ => by
        refine congrArg Z (permanentOrder_ext_of_lt (fun u v => ?_) (fun _ => rfl))
        exact (forgetPhantom_rank_lt_iff (restrictOrder eqv.symm eqv.symm.injective π₂) u v).trans
          ((restrictOrder_rank_lt_iff eqv.symm eqv.symm.injective π₂ (some u) (some v)).trans
            (restrictOrder_rank_lt_iff WithPhantom.base base_inj π₂ u v).symm)⟩

private lemma meshTestPasses_profile_smoothed_iff.{u} (h41 : S_clm_4_1.{u})
    (ct : ClmSec8Conclusion.CostTable) {V : Type} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) {i : V} (hi : 0 < d i)
    {η : ℝ} (hη : ValidSmoothingParam (d i) η)
    (b s : ℝ) (σ : Fin 2) (hbs : 0 ≤ b + s) :
    meshTestPasses (toCostTable ct) i d
        (fun π => smoothedControl (d i) (predecessorMass d π.precedes i) η) b s (σ : ℝ) ↔
      ClmSec8Conclusion.MeshTestPasses ct (ClmSec8Conclusion.profileProb d) (some i)
        (fun π => smoothedControl (d i)
          (predecessorMass (ClmSec8Conclusion.profileProb d) π.precedes (some i)) η) b s σ := by
  have hZ : ∀ π : PermanentOrder V,
      IsControl (d i) (predecessorMass d π.precedes i)
        (smoothedControl (d i) (predecessorMass d π.precedes i) η) := by
    intro π
    have ⟨hx0, hxt⟩ := predecessorMass_bounds hd.1 hd.2 π i
    exact smoothedControl_isControl h41 hi (by linarith) hx0 hxt hη
  rw [meshTestPasses_profile_iff h41 ct hd hi hZ b s σ hbs]
  have hfun : (fun π : PermanentOrder (Option V) =>
      smoothedControl (d i)
        (predecessorMass d (ClmSec8Conclusion.forgetPhantom π).precedes i) η) =
      (fun π : PermanentOrder (Option V) =>
        smoothedControl (d i)
          (predecessorMass (ClmSec8Conclusion.profileProb d) π.precedes (some i)) η) :=
    funext fun π => by rw [predecessorMass_profileProb]
  rw [hfun]

private def withPhantomCongr {V W : Type*} (e : V ≃ W) : WithPhantom V ≃ WithPhantom W where
  toFun
    | .base v => .base (e v)
    | .phantom => .phantom
  invFun
    | .base w => .base (e.symm w)
    | .phantom => .phantom
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

private lemma meshTestPasses_of_equiv_pred {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W)
    {T : UL.CostTable} {i : V} {d : V → ℝ} {fZ : ℝ → ℝ → ℝ} {b s : ℝ} {σ : Fin 2}
    (hbs : 0 ≤ b + s)
    (hW : meshTestPasses T (e i) (d ∘ e.symm)
      (fun π => fZ (predecessorMass (d ∘ e.symm) π.precedes (e i))) b s (σ : ℝ)) :
    meshTestPasses T i d (fun π => fZ (predecessorMass d π.precedes i)) b s (σ : ℝ) := by
  rw [meshTestPasses_iff_disc] at hW ⊢
  simp_rw [predecessorMass_extend_restrict] at hW ⊢
  let ePh := withPhantomCongr e
  refine discMeshTest_of_embed_pred T
    (extendSelectionWithPhantom (d ∘ e.symm)) (extendSelectionWithPhantom d)
    (.base (e i)) (.base i) fZ b s σ (fun _ => 0) hbs ?_ hW
  intro ⟨B₂, hB₂⟩
  refine ⟨ePh.symm, ⟨ePh B₂, fun he => hB₂ (ePh.injective he)⟩,
    ePh.symm.injective, by simp [ePh, withPhantomCongr], ePh.symm_apply_apply B₂,
    fun u => by cases u <;> rfl,
    fun w hw => (hw (ePh w) (ePh.symm_apply_apply w)).elim⟩

private lemma terminal_comparison_smoothed.{u, v} (h_tc : S_clm_terminal_comparison.{u, v})
    {T : UL.CostTable} (hT : T.Valid)
    (hdM :
      let dM : Option Unit → ℝ := fun | none => sec7M | some () => 1 - sec7M
      let ZM : PermanentOrder (Option Unit) → ℝ → ℝ := fun pi =>
        basicControl sec7M (predecessorMass dM pi.precedes none)
      meshTestPasses T none dM ZM 1 0 1)
    {t b η : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hb0 : 0 ≤ b) (hb_le : b ≤ min 1 (t / sec7M))
    {V : Type} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) {i : V} (hdi : d i = t)
    (hη : ValidSmoothingParam t η) :
    meshTestPasses T i d (fun π => smoothedControl t (predecessorMass d π.precedes i) η) b 0 1 := by
  let e : V ≃ ULift.{u} V := Equiv.ulift.symm
  have hd' : d ∘ e.symm ∈ stdSimplex ℝ (ULift.{u} V) :=
    ⟨fun w => hd.1 (e.symm w), by
      simpa [Function.comp_def] using (Equiv.sum_comp e.symm d).trans hd.2⟩
  have hres := ((h_tc T hT hdM t b ht0 ht1 hb0 hb_le (d ∘ e.symm) (e i) hd' hdi).2.1 η hη).2.2
  have h := meshTestPasses_of_equiv_pred e (fZ := fun x => smoothedControl t x η)
    (b := b) (s := 0) (σ := 1) (by linarith) (by rwa [fin2_one_cast])
  rwa [fin2_one_cast] at h

/-! ### 5. Affine interpolation, unmarked terminal, and `r⁰` bridge transfer -/

private lemma ul_meshTest_affine {V : Type*} [Fintype V] [DecidableEq V]
    {T : UL.CostTable} {i : V} {d : V → ℝ} {Z : PermanentOrder V → ℝ → ℝ}
    {σ b₁ s₁ b₂ s₂ l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (h₁ : meshTestPasses T i d Z b₁ s₁ σ)
    (h₂ : meshTestPasses T i d Z b₂ s₂ σ) :
    meshTestPasses T i d Z (l * b₁ + (1 - l) * b₂) (l * s₁ + (1 - l) * s₂) σ := by
  intro q hq X hX ν hν B hB
  exact score_affine hl0 hl1 (h₁ q hq X hX ν hν B hB) (h₂ q hq X hX ν hν B hB)

private lemma ul_meshTest_cont_interp {V : Type*} [Fintype V] [DecidableEq V]
    {T : UL.CostTable} {i : V} {d : V → ℝ} {Z : PermanentOrder V → ℝ → ℝ}
    {σ b₁ b₂ b : ℝ} (hb₁ : b₁ ≤ b) (hb₂ : b ≤ b₂)
    (h₁ : meshTestPasses T i d Z b₁ (1 - b₁) σ)
    (h₂ : meshTestPasses T i d Z b₂ (1 - b₂) σ) :
    meshTestPasses T i d Z b (1 - b) σ := by
  by_cases heq : b₁ = b₂
  · have : b = b₁ := by linarith
    rwa [this]
  · have hden : 0 < b₂ - b₁ := sub_pos.mpr (lt_of_le_of_ne (hb₁.trans hb₂) heq)
    let l : ℝ := (b₂ - b) / (b₂ - b₁)
    have hl0 : 0 ≤ l := div_nonneg (by linarith) hden.le
    have hl1 : l ≤ 1 := (div_le_one hden).mpr (by linarith)
    have h := ul_meshTest_affine hl0 hl1 h₁ h₂
    have hb_eq : l * b₁ + (1 - l) * b₂ = b := by dsimp [l]; field_simp [hden.ne']; ring
    have hs_eq : l * (1 - b₁) + (1 - l) * (1 - b₂) = 1 - b := by
      dsimp [l]; field_simp [hden.ne']; ring
    rwa [hb_eq, hs_eq] at h

private lemma sec8_meshTest_cont_interp_le {K : Type} [Fintype K] [DecidableEq K]
    {ct : ClmSec8Conclusion.CostTable} {prob : K → ℝ} {self : K}
    {Z : PermanentOrder K → ℝ → ℝ} {σ : Fin 2} {b₁ b₂ b : ℝ}
    (hb₁ : b₁ ≤ b) (hb₂ : b ≤ b₂)
    (h₁ : ClmSec8Conclusion.MeshTestPasses ct prob self Z b₁ (1 - b₁) σ)
    (h₂ : ClmSec8Conclusion.MeshTestPasses ct prob self Z b₂ (1 - b₂) σ) :
    ClmSec8Conclusion.MeshTestPasses ct prob self Z b (1 - b) σ := by
  by_cases heq : b₁ = b₂
  · have : b = b₁ := by linarith
    rwa [this]
  · have hden : 0 < b₂ - b₁ := sub_pos.mpr (lt_of_le_of_ne (hb₁.trans hb₂) heq)
    let l : ℝ := (b₂ - b) / (b₂ - b₁)
    have hl0 : 0 ≤ l := div_nonneg (by linarith) hden.le
    have hl1 : l ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hb_eq : l * b₁ + (1 - l) * b₂ = b := by dsimp [l]; field_simp [hden.ne']; ring
    have hs_eq : l * (1 - b₁) + (1 - l) * (1 - b₂) = 1 - b := by
      dsimp [l]; field_simp [hden.ne']; ring
    intro q hq X hX ν hν0 hν1 hνm B
    have h := score_affine hl0 hl1 (h₁ q hq X hX ν hν0 hν1 hνm B) (h₂ q hq X hX ν hν0 hν1 hνm B)
    rw [hb_eq, hs_eq] at h
    exact h

private lemma sec8_meshTest_cont_interp {K : Type} [Fintype K] [DecidableEq K]
    {ct : ClmSec8Conclusion.CostTable} {prob : K → ℝ} {self : K}
    {Z : PermanentOrder K → ℝ → ℝ} {σ : Fin 2} {b₁ b₂ b : ℝ}
    (hb : b ∈ Set.Icc (min b₁ b₂) (max b₁ b₂))
    (h₁ : ClmSec8Conclusion.MeshTestPasses ct prob self Z b₁ (1 - b₁) σ)
    (h₂ : ClmSec8Conclusion.MeshTestPasses ct prob self Z b₂ (1 - b₂) σ) :
    ClmSec8Conclusion.MeshTestPasses ct prob self Z b (1 - b) σ := by
  rcases le_total b₁ b₂ with hle | hle
  · rw [min_eq_left hle, max_eq_right hle] at hb
    exact sec8_meshTest_cont_interp_le hb.1 hb.2 h₁ h₂
  · rw [min_eq_right hle, max_eq_left hle] at hb
    exact sec8_meshTest_cont_interp_le hb.1 hb.2 h₂ h₁

private lemma sum_permanentOrderPMF_toReal (K : Type*) [Fintype K] [DecidableEq K] :
    ∑ π : PermanentOrder K, (permanentOrderPMF K π).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun π _ => PMF.apply_ne_top _ π)]
  have h := (permanentOrderPMF K).tsum_coe
  rw [tsum_fintype] at h
  rw [h, ENNReal.toReal_one]

private lemma score_unmarked_term {σ g γ b o aX n aX' : ℝ} (hσ : σ = 0) :
    σ * (g - γ * b) + (b + 0) * (o - aX) - 0 * (n - aX') = b * (o - aX) := by
  rw [hσ]; ring

private lemma discOldCost_ge_baseline {K : Type*} [Fintype K] [DecidableEq K]
    {T : UL.CostTable} (hT : T.Valid) (self : K)
    {q X : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) maxExposure)
    {ν : PermanentOrder K → Fin (meshN + 1) → ℝ}
    (hν0 : ∀ π j, 0 ≤ ν π j)
    (hνm : ∀ π, (∑ j : Fin (meshN + 1), ν π j * meshPoint j.val) ∈ Set.Icc X (min 1 q))
    (B : K) :
    T.evalBaseline q * X ≤ discOldCost T self q ν B := by
  have ha0 : 0 ≤ T.evalBaseline q := (hT.2.1 q hq).1
  have hinner : ∀ π : PermanentOrder K,
      T.evalBaseline q * X ≤
        ∑ j : Fin (meshN + 1), ν π j *
          T.eval (π.keyClass self) (if π.rank B < π.rank self then 1 else 0) q
            (meshPoint j.val) := by
    intro π
    have h1 : T.evalBaseline q * X ≤
        T.evalBaseline q * ∑ j : Fin (meshN + 1), ν π j * meshPoint j.val :=
      mul_le_mul_of_nonneg_left (hνm π).1 ha0
    have h2 : T.evalBaseline q * ∑ j : Fin (meshN + 1), ν π j * meshPoint j.val =
        ∑ j : Fin (meshN + 1), ν π j * (T.evalBaseline q * meshPoint j.val) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    have h3 : ∑ j : Fin (meshN + 1), ν π j * (T.evalBaseline q * meshPoint j.val) ≤
        ∑ j : Fin (meshN + 1), ν π j *
          T.eval (π.keyClass self) (if π.rank B < π.rank self then 1 else 0) q
            (meshPoint j.val) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        ((hT.2.2 (π.keyClass self) (if π.rank B < π.rank self then 1 else 0) q hq).1
          (meshPoint j.val) (meshPoint_mem_Icc_fin j)).2.1 (hν0 π j)
    exact h1.trans (h2.le.trans h3)
  have hsum : T.evalBaseline q * X =
      ∑ π : PermanentOrder K, (permanentOrderPMF K π).toReal * (T.evalBaseline q * X) := by
    rw [← Finset.sum_mul, sum_permanentOrderPMF_toReal K, one_mul]
  unfold discOldCost discExpect
  exact hsum.le.trans
    (Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (hinner π) ENNReal.toReal_nonneg)

private lemma discMeshTest_unmarked_terminal {K : Type*} [Fintype K] [DecidableEq K]
    {T : UL.CostTable} (hT : T.Valid) (prob : K → ℝ) (self : K)
    (Z : PermanentOrder K → ℝ → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    DiscMeshTest T prob self Z b 0 0 (fun _ => 0) := by
  intro q hq X _ ν hν0 _ hνm B
  change (0 : ℝ) ≤ discTestValue T prob self Z q X ν b 0 0 B
  unfold discTestValue
  rw [score_unmarked_term fin2_zero_cast]
  refine mul_nonneg hb (sub_nonneg.mpr ?_)
  exact (discOldCost_ge_baseline hT self hq hν0 hνm B.1).trans
    (Finset.le_sup'
      (f := fun A : {A : K // A ≠ self} => discOldCost T self q ν A.1)
      (Finset.mem_univ B))

private lemma ul_meshTest_unmarked_terminal {V : Type} [Fintype V] [DecidableEq V]
    {T : UL.CostTable} (hT : T.Valid) (i : V) (d : V → ℝ)
    (Z : PermanentOrder V → ℝ → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    meshTestPasses T i d Z b 0 0 := by
  have h := (meshTestPasses_iff_disc T i d Z b 0 0).mpr
    (discMeshTest_unmarked_terminal hT (extendSelectionWithPhantom d) (.base i)
      (fun πExt => Z (restrictOrder WithPhantom.base base_inj πExt)) hb)
  rwa [fin2_zero_cast] at h

private lemma ul_meshTest_unmarked_cont_mono {V : Type} [Fintype V] [DecidableEq V]
    {T : UL.CostTable} (hT : T.Valid) {i : V} {d : V → ℝ}
    {Z : PermanentOrder V → ℝ → ℝ} {b₀ b : ℝ} (hb₀ : b₀ ≤ b) (hb1 : b ≤ 1)
    (h : meshTestPasses T i d Z b₀ (1 - b₀) 0) :
    meshTestPasses T i d Z b (1 - b) 0 := by
  have h1 : meshTestPasses T i d Z 1 (1 - 1) 0 := by
    rw [sub_self]; exact ul_meshTest_unmarked_terminal hT i d Z zero_le_one
  exact ul_meshTest_cont_interp hb₀ hb1 h h1

private lemma isRivalList_rivalList {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) (i : V) :
    IsRivalList (1 - d i) (rivalList d i) := by
  refine ⟨?_, ?_⟩
  · intro x hx; rcases Multiset.mem_map.mp hx with ⟨j, _, rfl⟩; exact hd.1 j
  · change ∑ j ∈ Finset.univ.erase i, d j = 1 - d i
    have := Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)
    linarith [hd.2]

private lemma isRivalList_singleRivalList {W : ℝ} (hW : 0 ≤ W) :
    IsRivalList W (UL.singleRivalList W : Multiset ℝ) := by
  refine ⟨fun x hx => by simp [UL.singleRivalList] at hx; linarith, by simp [UL.singleRivalList]⟩

private lemma isRivalList_rZeroList {W : ℝ} (hW : 0 ≤ W) :
    IsRivalList W (UL.rZeroList W : Multiset ℝ) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [UL.rZeroList, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact le_min sec7M_pos.le hW
    · exact le_max_right _ _
  · simp only [UL.rZeroList, Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero]
    rcases le_total sec7M W with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring

private lemma sec8_rZeroList_eq (t : ℝ) :
    ClmSec8Conclusion.rZeroList t = UL.rZeroList (1 - t) := by
  simp [ClmSec8Conclusion.rZeroList, UL.rZeroList, capM_eq]

private lemma rZero_smoothed_eq_basic.{u} (h41 : S_clm_4_1.{u})
    {t : ℝ} (ht0 : 0 < t)
    (π : PermanentOrder (Option (Option (Fin (ClmSec8Conclusion.posRivals
      (ClmSec8Conclusion.rZeroList t)).length)))) :
    smoothedControl t
      (predecessorMass (ClmSec8Conclusion.rivalListProb t (ClmSec8Conclusion.rZeroList t))
        π.precedes none)
      (ClmSec8Conclusion.smoothingEta t) =
    basicControl t
      (predecessorMass (ClmSec8Conclusion.rivalListProb t (ClmSec8Conclusion.rZeroList t))
        π.precedes none) := by
  set η := ClmSec8Conclusion.smoothingEta t
  set prob := ClmSec8Conclusion.rivalListProb t (ClmSec8Conclusion.rZeroList t)
  set x := predecessorMass prob π.precedes none
  by_cases hη0 : η = 0
  · rw [hη0]; rfl
  · have hη_info : t ≤ 8 / 100 ∧ η ≤ 60 / 100 ∧ 0 < η := by
      dsimp [η, ClmSec8Conclusion.smoothingEta] at hη0 ⊢
      split_ifs at hη0 ⊢ <;>
        first | exact (hη0 rfl).elim | exact ⟨by linarith, by norm_num, by norm_num⟩
    have hW : 0 ≤ 1 - t := by linarith [hη_info.1]
    have hr0 := isRivalList_rZeroList hW
    rw [← sec8_rZeroList_eq] at hr0
    have ⟨hnn, hs⟩ := rivalListProb_simplex ht0.le (fun w hw => hr0.1 w hw)
      (by simpa using hr0.2)
    have ⟨hx0, hxt⟩ := predecessorMass_bounds hnn hs π none
    have hpos_ge : ∀ w ∈ ClmSec8Conclusion.posRivals (ClmSec8Conclusion.rZeroList t),
        (26 / 100 : ℝ) ≤ w := by
      intro w hw
      have hmem : w ∈ ClmSec8Conclusion.rZeroList t := List.mem_of_mem_filter hw
      simp only [ClmSec8Conclusion.rZeroList, ClmSec8Conclusion.capM, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact le_min (by norm_num) (by linarith [hη_info.1])
      · exact le_trans (by linarith [hη_info.1]) (le_max_left _ _)
    by_cases hxz : x = 0
    · rw [hxz]; exact smoothedControl_zero_eq_basic t η
    · have hx_sum : x = ∑ j, if π.rank j < π.rank none then prob j else 0 :=
        predecessorMass_eq_sum_univ prob π none
      have hex : ∃ j, (if π.rank j < π.rank none then prob j else 0) ≠ 0 := by
        by_contra hall
        push_neg at hall
        exact hxz (hx_sum.trans (Finset.sum_eq_zero fun j _ => hall j))
      rcases hex with ⟨j, hjne⟩
      have hle : (if π.rank j < π.rank none then prob j else 0) ≤ x := by
        rw [hx_sum]
        exact Finset.single_le_sum
          (f := fun k => if π.rank k < π.rank none then prob k else 0)
          (fun k _ => by dsimp only; split_ifs <;> [exact hnn k; exact le_rfl]) (Finset.mem_univ j)
      have hprec : π.rank j < π.rank none := by
        by_contra hp; exact hjne (if_neg hp)
      rw [if_pos hprec] at hjne hle
      have hx_ge : (26 / 100 : ℝ) ≤ x := by
        rcases j with _ | (_ | idx)
        · exact (lt_irrefl _ hprec).elim
        · exact (hjne rfl).elim
        · exact le_trans (hpos_ge _ (List.getElem_mem idx.isLt)) hle
      have hηt : η * t ≤ x := by nlinarith [hη_info.1, hη_info.2.1, hη_info.2.2]
      exact smoothedControl_eq_basic_of_ge h41 ht0 (by linarith [hη_info.1]) hx0 hxt
        (validSmoothingParam_smoothingEta ht0.le) hηt

private lemma rZero_bridge_transfer_ul.{u}
    (h_lem_7_1 : S_lem_7_1.{0}) (h_maj : S_clm_special_lists_majorize)
    (h41 : S_clm_4_1.{u})
    {ct : ClmSec8Conclusion.CostTable} (hV1 : ClmSec8Conclusion.V1 ct)
    {V : Type} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) (hdM : ∀ j, d j ≤ ClmSec8Conclusion.capM)
    {i : V} (hi : 0 < d i)
    (hbr : ClmSec8Conclusion.MeshTestPasses ct
      (ClmSec8Conclusion.rivalListProb (d i) (ClmSec8Conclusion.rZeroList (d i))) none
      (fun π => basicControl (d i)
        (predecessorMass (ClmSec8Conclusion.rivalListProb (d i) (ClmSec8Conclusion.rZeroList (d i)))
          π.precedes none))
      (ClmSec8Conclusion.bridgeRatio (d i) * d i)
      (1 - ClmSec8Conclusion.bridgeRatio (d i) * d i) 1) :
    meshTestPasses (toCostTable ct) i d
      (fun π => smoothedControl (d i) (predecessorMass d π.precedes i)
        (ClmSec8Conclusion.smoothingEta (d i)))
      (ClmSec8Conclusion.bridgeRatio (d i) * d i)
      (1 - ClmSec8Conclusion.bridgeRatio (d i) * d i) 1 := by
  set t := d i
  have htM : t ≤ ClmSec8Conclusion.capM := hdM i
  have ht1 : t ≤ 1 := by unfold ClmSec8Conclusion.capM at htM; linarith
  have hW : 0 ≤ 1 - t := by linarith
  have hr0 := isRivalList_rZeroList hW
  have hbr' : ClmSec8Conclusion.MeshTestPasses ct
      (ClmSec8Conclusion.rivalListProb t (ClmSec8Conclusion.rZeroList t)) none
      (fun π => smoothedControl t
        (predecessorMass (ClmSec8Conclusion.rivalListProb t (ClmSec8Conclusion.rZeroList t))
          π.precedes none) (ClmSec8Conclusion.smoothingEta t))
      (ClmSec8Conclusion.bridgeRatio t * t)
      (1 - ClmSec8Conclusion.bridgeRatio t * t) 1 := by
    have hfun :
        (fun π : PermanentOrder (Option (Option (Fin
            (ClmSec8Conclusion.posRivals (ClmSec8Conclusion.rZeroList t)).length))) =>
          smoothedControl t
            (predecessorMass (ClmSec8Conclusion.rivalListProb t (ClmSec8Conclusion.rZeroList t))
              π.precedes none) (ClmSec8Conclusion.smoothingEta t)) =
        (fun π : PermanentOrder (Option (Option (Fin
            (ClmSec8Conclusion.posRivals (ClmSec8Conclusion.rZeroList t)).length))) =>
          basicControl t
            (predecessorMass (ClmSec8Conclusion.rivalListProb t (ClmSec8Conclusion.rZeroList t))
              π.precedes none)) := funext (rZero_smoothed_eq_basic h41 hi)
    rw [hfun]
    exact hbr
  have hη := validSmoothingParam_smoothingEta hi.le
  have hpass := rivalList_to_meshTestPasses h41 ct hi hη (by linarith)
    (fun w hw => hr0.1 w (by simpa [sec8_rZeroList_eq] using hw))
    (by simpa [sec8_rZeroList_eq] using hr0.2) hbr'
  dsimp only at hpass
  rw [fin2_one_cast] at hpass
  have hκ := bridgeRatio_bounds t
  have hκt0 : 0 ≤ ClmSec8Conclusion.bridgeRatio t * t := by nlinarith
  have hκt1 : ClmSec8Conclusion.bridgeRatio t * t ≤ 1 := by nlinarith
  have hmaj0 : ∀ {m : ℕ} (a : Fin m → ℝ), (List.ofFn a : Multiset ℝ) = rivalList d i →
      Majorizes (fun k : Fin (UL.rZeroList (1 - t)).length => (UL.rZeroList (1 - t))[k]) a := by
    refine (h_maj (1 - t) hW).2 (rivalList d i) (isRivalList_rivalList hd i) ?_
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨j, _, rfl⟩
    rw [← capM_eq]; exact hdM j
  exact lem_7_1_a_of_rivalProfile h_lem_7_1 (toCostTable_valid hV1) hd hi
    (UL.rZeroList (1 - t)) (ClmSec8Conclusion.posRivals (ClmSec8Conclusion.rZeroList t))
    (by rw [sec8_rZeroList_eq]; rfl) hr0 hmaj0 hη
    ⟨hκt0, hκt1, by linarith, le_rfl⟩ hpass

/-! ### 6. Family triples, rounding support bridge, and Part 1 -/

private noncomputable def famTriple : ClmSec8Conclusion.Sec8Family → LayerTriple
  | .bank => bankTriple
  | .small => smallTriple

private lemma famTriple_g (fam : ClmSec8Conclusion.Sec8Family) : (famTriple fam).g = fam.g := by
  cases fam <;> rfl

private lemma famTriple_nu (fam : ClmSec8Conclusion.Sec8Family) : (famTriple fam).ν = fam.nu := by
  cases fam <;> rfl

private lemma famTriple_wbar (fam : ClmSec8Conclusion.Sec8Family) :
    (famTriple fam).wbar = fam.wbar := by
  cases fam <;> rfl

private lemma famTriple_valid (fam : ClmSec8Conclusion.Sec8Family) : (famTriple fam).Valid := by
  cases fam <;> simp only [famTriple, bankTriple, smallTriple, LayerTriple.Valid] <;> norm_num

private lemma famTriple_g_mul_M_lt (fam : ClmSec8Conclusion.Sec8Family) :
    (famTriple fam).g * sec7M < 1 - sec7M := by
  rw [sec7M_eq]
  cases fam <;> simp only [famTriple, bankTriple, smallTriple] <;> norm_num

private lemma round_support_bridge (m : ℕ) (y₀ y₁ : ℝ) (hy₀ : 1 ≤ y₀) (hy₁ : 0 ≤ y₁) :
    open Classical in
    let ω : ℝ := 1 / (2 : ℝ) ^ m
    let ωInv : ℝ := (2 ^ m : ℝ)
    let q₀ : ℤ := ⌊y₀ * ωInv⌋
    let q₁ : ℤ := ⌊y₁ * ωInv⌋
    let f₀ : ℝ := y₀ * ωInv - (q₀ : ℝ)
    let f₁ : ℝ := y₁ * ωInv - (q₁ : ℝ)
    let lo₀ : ℝ := (q₀ : ℝ) / ωInv
    let hi₀ : ℝ := ((q₀ + 1 : ℤ) : ℝ) / ωInv
    let lo₁ : ℝ := (q₁ : ℝ) / ωInv
    let hi₁ : ℝ := ((q₁ + 1 : ℤ) : ℝ) / ωInv
    let pDown : ℝ × ℝ := (lo₀, lo₁)
    let pMid : ℝ × ℝ := if f₀ ≤ f₁ then (lo₀, hi₁) else (hi₀, lo₁)
    let pUp : ℝ × ℝ := (hi₀, hi₁)
    let K : Finset (ℝ × ℝ) :=
      {pDown} ∪ (if f₀ ≠ f₁ then {pMid} else ∅) ∪ (if 0 < min f₀ f₁ then {pUp} else ∅)
    let ρ : ℝ × ℝ → ℝ := fun k =>
      (if k = pDown then 1 - max f₀ f₁ else 0) +
      (if f₀ ≠ f₁ ∧ k = pMid then |f₀ - f₁| else 0) +
      (if 0 < min f₀ f₁ ∧ k = pUp then min f₀ f₁ else 0)
    let rwt := ClmSec8Conclusion.roundWeights ω y₀ y₁
    let rp := ClmSec8Conclusion.roundPairs ω y₀ y₁
    K.card ≤ 3 ∧
    (∀ k ∈ K, 0 < ρ k) ∧
    (∀ k ∈ K, ∃ idx : Fin 3, 0 < rwt idx ∧ rp idx = k) ∧
    (∀ k ∈ K, 0 < k.1 ∧ 0 ≤ k.2 ∧ Nat.ceil k.1 ≤ Nat.ceil y₀ ∧ Nat.ceil k.2 ≤ Nat.ceil y₁) ∧
    (∀ φ : ℝ × ℝ → ℝ, ∑ idx : Fin 3, rwt idx * φ (rp idx) = ∑ k ∈ K, ρ k * φ k) := by
  classical
  intro ω ωInv q₀ q₁ f₀ f₁ lo₀ hi₀ lo₁ hi₁ pDown pMid pUp K ρ rwt rp
  have hωInv_pos : 0 < ωInv := by dsimp [ωInv]; positivity
  have hdiv0 : y₀ / ω = y₀ * ωInv := by dsimp [ω, ωInv]; rw [one_div, div_inv_eq_mul]
  have hdiv1 : y₁ / ω = y₁ * ωInv := by dsimp [ω, ωInv]; rw [one_div, div_inv_eq_mul]
  have hfr0 : Int.fract (y₀ / ω) = f₀ := by rw [hdiv0]; rfl
  have hfr1 : Int.fract (y₁ / ω) = f₁ := by rw [hdiv1]; rfl
  have hf0_nn : 0 ≤ f₀ := hfr0 ▸ Int.fract_nonneg (y₀ / ω)
  have hf0_lt : f₀ < 1 := hfr0 ▸ Int.fract_lt_one (y₀ / ω)
  have hf1_nn : 0 ≤ f₁ := hfr1 ▸ Int.fract_nonneg (y₁ / ω)
  have hf1_lt : f₁ < 1 := hfr1 ▸ Int.fract_lt_one (y₁ / ω)
  have ha0 : ((⌊y₀ / ω⌋ : ℤ) : ℝ) * ω = lo₀ := by
    rw [hdiv0]; dsimp [ω, ωInv, lo₀, q₀]; ring
  have ha1 : ((⌊y₁ / ω⌋ : ℤ) : ℝ) * ω = lo₁ := by
    rw [hdiv1]; dsimp [ω, ωInv, lo₁, q₁]; ring
  have ha0_add : lo₀ + ω = hi₀ := by
    dsimp [ω, ωInv, lo₀, hi₀]; push_cast; ring
  have ha1_add : lo₁ + ω = hi₁ := by
    dsimp [ω, ωInv, lo₁, hi₁]; push_cast; ring
  have hlo0_lt : lo₀ < hi₀ := by
    dsimp [lo₀, hi₀]; rw [div_lt_div_iff_of_pos_right hωInv_pos]; push_cast; linarith
  have hlo1_lt : lo₁ < hi₁ := by
    dsimp [lo₁, hi₁]; rw [div_lt_div_iff_of_pos_right hωInv_pos]; push_cast; linarith
  have hDM : pDown ≠ pMid := by
    intro h; dsimp [pDown, pMid] at h
    split_ifs at h
    · exact hlo1_lt.ne (congrArg Prod.snd h)
    · exact hlo0_lt.ne (congrArg Prod.fst h)
  have hDU : pDown ≠ pUp := fun h => hlo0_lt.ne (congrArg Prod.fst h)
  have hMU : pMid ≠ pUp := by
    intro h; dsimp [pMid, pUp] at h
    split_ifs at h
    · exact hlo0_lt.ne (congrArg Prod.fst h)
    · exact hlo1_lt.ne (congrArg Prod.snd h)
  have hrw0 : rwt 0 = min f₀ f₁ := by
    dsimp [rwt, ClmSec8Conclusion.roundWeights]; rw [hfr0, hfr1]
  have hrw1 : rwt 1 = |f₀ - f₁| := by
    dsimp [rwt, ClmSec8Conclusion.roundWeights]; rw [hfr0, hfr1]
  have hrw2 : rwt 2 = 1 - max f₀ f₁ := by
    dsimp [rwt, ClmSec8Conclusion.roundWeights]; rw [hfr0, hfr1]
  have hrp0 : rp 0 = pUp := by
    dsimp [rp, ClmSec8Conclusion.roundPairs, pUp]; rw [ha0, ha1, ha0_add, ha1_add]
  have hrp2 : rp 2 = pDown := by
    dsimp [rp, ClmSec8Conclusion.roundPairs, pDown]; rw [ha0, ha1]
  have hrp1 : f₀ ≠ f₁ → rp 1 = pMid := by
    intro hne
    dsimp [rp, ClmSec8Conclusion.roundPairs, pMid]
    rw [hfr0, hfr1, ha0, ha1]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [if_neg (not_lt_of_gt hlt), if_pos hlt, if_pos hlt.le, add_zero, ha1_add]
    · rw [if_pos hgt, if_neg (not_lt_of_gt hgt), if_neg (not_le_of_gt hgt), add_zero, ha0_add]
  have hρD : ρ pDown = 1 - max f₀ f₁ := by dsimp [ρ]; simp [hDM, hDU]
  have hρM : f₀ ≠ f₁ → ρ pMid = |f₀ - f₁| := fun hne => by dsimp [ρ]; simp [hDM.symm, hMU, hne]
  have hρU : 0 < min f₀ f₁ → ρ pUp = min f₀ f₁ := fun hp => by
    dsimp [ρ]; simp [hDU.symm, hMU.symm, hp]
  have hlo0_ge1 : 1 ≤ lo₀ := by
    dsimp [lo₀, q₀, ωInv]
    have hp2 : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    rw [le_div_iff₀ hp2, one_mul]
    have h1 : ((2 ^ m : ℤ) : ℝ) ≤ y₀ * (2 ^ m : ℝ) := by push_cast; nlinarith
    have h2 : (2 ^ m : ℤ) ≤ ⌊y₀ * (2 ^ m : ℝ)⌋ := Int.le_floor.mpr h1
    have h3 : ((2 ^ m : ℤ) : ℝ) ≤ (⌊y₀ * (2 ^ m : ℝ)⌋ : ℝ) := Int.cast_le.mpr h2
    simpa using h3
  have hlo1_nn : 0 ≤ lo₁ := by
    have hq1 : (0 : ℤ) ≤ q₁ := Int.floor_nonneg.mpr (mul_nonneg hy₁ hωInv_pos.le)
    have hq1r : (0 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq1
    exact div_nonneg hq1r hωInv_pos.le
  have hcard : K.card ≤ 3 := by
    have hsub : K ⊆ ({pDown, pMid, pUp} : Finset (ℝ × ℝ)) := by
      intro k hk
      simp only [K, Finset.mem_union, Finset.mem_singleton] at hk
      rcases hk with (rfl | hm) | hu
      · simp
      · split_ifs at hm <;> simp_all
      · split_ifs at hu <;> simp_all
    calc K.card ≤ ({pDown, pMid, pUp} : Finset (ℝ × ℝ)).card := Finset.card_le_card hsub
      _ ≤ 3 := by
        refine (Finset.card_insert_le _ _).trans ?_
        have := Finset.card_insert_le pMid ({pUp} : Finset (ℝ × ℝ))
        simp at this ⊢; omega
  have hρ_pos : ∀ k ∈ K, 0 < ρ k := by
    intro k hk
    simp only [K, Finset.mem_union, Finset.mem_singleton] at hk
    rcases hk with (rfl | hm) | hu
    · rw [hρD]; linarith [max_lt hf0_lt hf1_lt]
    · split_ifs at hm with hne
      · rw [Finset.mem_singleton.mp hm, hρM hne]; exact abs_pos.mpr (sub_ne_zero.mpr hne)
      · simp at hm
    · split_ifs at hu with hp
      · rw [Finset.mem_singleton.mp hu, hρU hp]; exact hp
      · simp at hu
  have hK_idx : ∀ k ∈ K, ∃ idx : Fin 3, 0 < rwt idx ∧ rp idx = k := by
    intro k hk
    simp only [K, Finset.mem_union, Finset.mem_singleton] at hk
    rcases hk with (rfl | hm) | hu
    · exact ⟨2, by rw [hrw2]; linarith [max_lt hf0_lt hf1_lt], hrp2⟩
    · split_ifs at hm with hne
      · exact ⟨1, by rw [hrw1]; exact abs_pos.mpr (sub_ne_zero.mpr hne),
          (hrp1 hne).trans (Finset.mem_singleton.mp hm).symm⟩
      · simp at hm
    · split_ifs at hu with hp
      · exact ⟨0, by rw [hrw0]; exact hp, hrp0.trans (Finset.mem_singleton.mp hu).symm⟩
      · simp at hu
  have hK_bnd : ∀ k ∈ K,
      0 < k.1 ∧ 0 ≤ k.2 ∧ Nat.ceil k.1 ≤ Nat.ceil y₀ ∧ Nat.ceil k.2 ≤ Nat.ceil y₁ := by
    intro k hk
    simp only [K, Finset.mem_union, Finset.mem_singleton] at hk
    rcases hk with (rfl | hm) | hu
    · exact ⟨by dsimp [pDown]; linarith, hlo1_nn,
        ceil_round_lo_le y₀ m, ceil_round_lo_le y₁ m⟩
    · split_ifs at hm with hne
      · rw [Finset.mem_singleton.mp hm]
        dsimp [pMid]
        split_ifs with hle
        · have hf1p : 0 < f₁ := lt_of_le_of_lt hf0_nn (lt_of_le_of_ne hle hne)
          exact ⟨by linarith, by linarith, ceil_round_lo_le y₀ m, ceil_round_hi_le y₁ m hf1p⟩
        · have hf0p : 0 < f₀ := lt_of_le_of_lt hf1_nn (lt_of_not_ge hle)
          exact ⟨by linarith, hlo1_nn, ceil_round_hi_le y₀ m hf0p, ceil_round_lo_le y₁ m⟩
      · simp at hm
    · split_ifs at hu with hp
      · rw [Finset.mem_singleton.mp hu]
        have hf0p : 0 < f₀ := lt_of_lt_of_le hp (min_le_left _ _)
        have hf1p : 0 < f₁ := lt_of_lt_of_le hp (min_le_right _ _)
        exact ⟨by dsimp [pUp]; linarith, by dsimp [pUp]; linarith,
          ceil_round_hi_le y₀ m hf0p, ceil_round_hi_le y₁ m hf1p⟩
      · simp at hu
  have hsum_eq : ∀ φ : ℝ × ℝ → ℝ, ∑ idx : Fin 3, rwt idx * φ (rp idx) = ∑ k ∈ K, ρ k * φ k := by
    intro φ
    rw [Fin.sum_univ_three, hrw0, hrw1, hrw2, hrp0, hrp2]
    dsimp only [K]
    by_cases hne : f₀ ≠ f₁ <;> by_cases hp : 0 < min f₀ f₁
    · rw [if_pos hne, if_pos hp, hrp1 hne]
      rw [Finset.sum_union (by simp [hDU, hMU, hDU.symm, hMU.symm]),
          Finset.sum_union (by simp [hDM, hDM.symm])]
      simp only [Finset.sum_singleton, hρD, hρM hne, hρU hp]
      ring
    · have hm0 : min f₀ f₁ = 0 := le_antisymm (le_of_not_gt hp) (le_min hf0_nn hf1_nn)
      rw [if_pos hne, if_neg hp, Finset.union_empty, hrp1 hne, hm0, zero_mul, zero_add]
      rw [Finset.sum_union (by simp [hDM, hDM.symm])]
      simp only [Finset.sum_singleton, hρD, hρM hne]
      ring
    · have heq : f₀ = f₁ := not_not.mp hne
      rw [if_neg hne, Finset.union_empty, if_pos hp, heq, sub_self, abs_zero, zero_mul, add_zero]
      rw [Finset.sum_union (by simp [hDU, hDU.symm])]
      simp only [Finset.sum_singleton, hρD, hρU hp, heq]
      ring
    · have heq : f₀ = f₁ := not_not.mp hne
      have hm0 : min f₀ f₁ = 0 := le_antisymm (le_of_not_gt hp) (le_min hf0_nn hf1_nn)
      rw [if_neg hne, if_neg hp, Finset.union_empty, Finset.union_empty,
        hm0, heq, sub_self, abs_zero, zero_mul, zero_mul, zero_add, zero_add]
      simp only [Finset.sum_singleton, hρD, heq]
  exact ⟨hcard, hρ_pos, hK_idx, hK_bnd, hsum_eq⟩

set_option maxHeartbeats 800000 in
theorem part1_proof.{u}
    (h_lem_8_2 : S_lem_8_2.{0})
    (h_pa : S_clm_price_averaging.{0})
    (h_lem_7_1 : S_lem_7_1.{0})
    (h_lem_8_1 : S_lem_8_1.{0})
    (h_rstar : S_clm_rstar_majorizes.{0})
    (h_adapt : S_clm_adaptive_layer_props.{0})
    (h_maj : S_clm_special_lists_majorize)
    (h41 : S_clm_4_1.{u}) :
    ∀ (ct : ClmSec8Conclusion.CostTable) (fam : ClmSec8Conclusion.Sec8Family)
      (reg : ClmSec8Conclusion.CountRegion)
      {V : Type} [Fintype V] [DecidableEq V] (d : V → ℝ) (i : V) (H : ℝ)
      (c : RoundedCase) (p f : ℝ × ℝ → ℝ),
    ClmSec8Conclusion.V1 ct →
    (∀ j, 0 ≤ d j) → (∑ j, d j = 1) → (∀ j, d j ≤ ClmSec8Conclusion.capM) →
    0 < d i →
    0 < H →
    totalExcess d H + fam.nu * totalExcess d (fam.g * H) = fam.wbar →
    ClmSec8Conclusion.CountRegion.Valid fam reg →
    let t := d i
    let U := totalExcess d (fam.g * H)
    let V_ex := totalExcess d H
    let n0 := (1 - U) / (fam.g * H)
    let n1 := (U - V_ex) / ((1 - fam.g) * H)
    ClmSec8Conclusion.CountRegion.Covers reg d H n0 n1 →
    ClmSec8Conclusion.OccurringCase fam reg H t
      (∀ j₁ j₂ : V, H < d j₁ → H < d j₂ → j₁ = j₂) c →
    let y0 := n0 - min 1 (t / (fam.g * H))
    let y1 := n1 - min 1 (max (t - fam.g * H) 0 / (H - fam.g * H))
    let rwt := ClmSec8Conclusion.roundWeights reg.ω y0 y1
    let rp := ClmSec8Conclusion.roundPairs reg.ω y0 y1
    (∀ m : Fin 3, 0 < rwt m →
      let k := rp m
      0 ≤ p k ∧ p k ≤ t / ClmSec8Conclusion.capM ∧ 0 ≤ f k ∧
      (∀ w ∈ roundedRList fam.g fam.nu fam.wbar c k t, 0 ≤ w) ∧
      ClmSec8Conclusion.MeshTestWithSurplus ct
        (ClmSec8Conclusion.rivalListProb t (roundedRList fam.g fam.nu fam.wbar c k t)) none
        (fun π => smoothedControl t
          (predecessorMass
            (ClmSec8Conclusion.rivalListProb t (roundedRList fam.g fam.nu fam.wbar c k t))
            π.precedes none)
          (ClmSec8Conclusion.smoothingEta t))
        (p k) (1 - p k) 1 (fun X => f k * t * (1 - X))) →
    (∀ m₁ m₂ : Fin 3, 0 < rwt m₁ → 0 < rwt m₂ →
      let k₁ := rp m₁
      let k₂ := rp m₂
      let z₁ := roundedZ fam.g fam.nu fam.wbar c k₁ t
      let z₂ := roundedZ fam.g fam.nu fam.wbar c k₂ t
      let D₁ := roundedD fam.g fam.nu fam.wbar c k₁ t
      let D₂ := roundedD fam.g fam.nu fam.wbar c k₂ t
      2 * t + (reg.alpha z₁ * D₂.1 + reg.beta z₁ * D₂.2) +
        (reg.alpha z₂ * D₁.1 + reg.beta z₂ * D₁.2) ≤ p k₁ + p k₂) →
    (∀ m₁ m₂ : Fin 3, 0 < rwt m₁ → 0 < rwt m₂ → rp m₁ ≠ rp m₂ →
      let k₁ := rp m₁
      let k₂ := rp m₂
      (ClmSec8Conclusion.listL1Dist
          (roundedRList fam.g fam.nu fam.wbar c k₁ t)
          (roundedRList fam.g fam.nu fam.wbar c k₂ t) / 12) *
        |p k₁ / t - p k₂ / t| ≤
        3 * min (f k₁) (f k₂) * max (1 / 2 : ℝ) (1 - t / ClmSec8Conclusion.capM)) →
    ClmSec8Conclusion.MeshTestPasses ct
      (ClmSec8Conclusion.rivalListProb t (ClmSec8Conclusion.rZeroList t)) none
      (fun π => basicControl t
        (predecessorMass
          (ClmSec8Conclusion.rivalListProb t (ClmSec8Conclusion.rZeroList t))
          π.precedes none))
      (ClmSec8Conclusion.bridgeRatio t * t) (1 - ClmSec8Conclusion.bridgeRatio t * t) 1 →
    let lam : Fin 3 → ℝ := fun m =>
      rwt m * H / roundedH fam.g fam.nu fam.wbar c (rp m) t
    let pbar := ∑ m : Fin 3, lam m * p (rp m)
    let Bt := ClmSec8Conclusion.countRegionPrice fam reg H U V_ex t
    let actZ := fun π => smoothedControl t
      (predecessorMass (ClmSec8Conclusion.profileProb d) π.precedes (some i))
      (ClmSec8Conclusion.smoothingEta t)
    ∃ pStar : ℝ,
      pbar ≤ pStar ∧ pStar ≤ t / ClmSec8Conclusion.capM ∧
      ClmSec8Conclusion.MeshTestPasses ct
        (ClmSec8Conclusion.profileProb d) (some i) actZ pStar (1 - pStar) 1 ∧
      (∀ b ∈ Set.Icc
          (min (ClmSec8Conclusion.bridgeRatio t * t) pStar)
          (max (ClmSec8Conclusion.bridgeRatio t * t) pStar),
        ClmSec8Conclusion.MeshTestPasses ct
          (ClmSec8Conclusion.profileProb d) (some i) actZ b (1 - b) 1) ∧
      t + (reg.alpha (H, U) * (max (t - fam.g * H) 0 - t * U) +
        reg.beta (H, U) * (max (t - H) 0 - t * V_ex)) ≤ pbar ∧
      Bt ≤ max (ClmSec8Conclusion.deltaConst * t) pbar ∧
      (ClmSec8Conclusion.deltaConst * t ≤ pbar → Bt ≤ pbar) ∧
      (ClmSec8Conclusion.bridgeRatio t * t < Bt → Bt ≤ pStar) ∧
      ClmSec8Conclusion.deltaConst * t ≤ Bt ∧
      Bt ≤ t / ClmSec8Conclusion.capM ∧
      (ClmSec8Conclusion.bridgeRatio t * t < Bt →
        ClmSec8Conclusion.MeshTestPasses ct
          (ClmSec8Conclusion.profileProb d) (some i) actZ Bt (1 - Bt) 1) := by
  intro ct fam reg V _ _ d i H c p f hV1 hd_nn hd_sum hd_le hi hH_pos hH_root hreg
  intro t U V_ex n0 n1 hcov hocc y0 y1 rwt rp haux hprice_hyp hfee_hyp hbridge
  intro lam pbar Bt actZ
  let tr := famTriple fam
  have htr : tr.Valid := famTriple_valid fam
  have hgM : tr.g * sec7M < 1 - sec7M := famTriple_g_mul_M_lt fam
  have hg_eq : tr.g = fam.g := famTriple_g fam
  have hnu_eq : tr.ν = fam.nu := famTriple_nu fam
  have hw_eq : tr.wbar = fam.wbar := famTriple_wbar fam
  have hg0 : 0 < fam.g := hg_eq ▸ htr.1
  have hg1 : fam.g < 1 := hg_eq ▸ htr.2.1
  have hnu0 : 0 ≤ fam.nu := hnu_eq ▸ htr.2.2.1
  have hnu_lt : fam.nu < fam.wbar := by rw [← hnu_eq, ← hw_eq]; exact htr.2.2.2.1
  have hd : d ∈ stdSimplex ℝ V := ⟨hd_nn, hd_sum⟩
  have hdM' : ∀ j, d j ≤ sec7M := fun j => capM_eq ▸ hd_le j
  have htM : t ≤ sec7M := hdM' i
  have hT : (toCostTable ct).Valid := toCostTable_valid hV1
  obtain ⟨hex, _, _, hHlt, _, hn1_sum, _, _, hn0_ge2, _, _⟩ :=
    h_adapt d hd hdM' tr htr hgM
  have hH_thr : IsLayerThreshold tr d H :=
    ⟨hH_pos, by rw [hg_eq, hnu_eq, hw_eq]; exact hH_root⟩
  have hH_eq : layerH tr d = H :=
    hex.unique (layerH_isLayerThreshold h_adapt tr htr hgM ⟨hd, hdM'⟩) hH_thr
  have hH_lt_M : H < sec7M := hH_eq ▸ hHlt
  have hgH_lt : fam.g * H < 34 / 100 := by
    have h1 : fam.g * H < fam.g * sec7M := mul_lt_mul_of_pos_left hH_lt_M hg0
    have h2 : fam.g * sec7M < 1 - sec7M := hg_eq ▸ hgM
    rw [sec7M_eq] at h1 h2
    linarith
  have hU_eq : layerU tr d = U := by simp [layerU, layerLowerH, hH_eq, hg_eq, U]
  have hV_eq : layerV tr d = V_ex := by simp [layerV, hH_eq, V_ex]
  have hn0_eq : layerN0 tr d = n0 := by simp [layerN0, hU_eq, hH_eq, hg_eq, n0]
  have hn1_eq : layerN1 tr d = n1 := by simp [layerN1, hU_eq, hV_eq, hH_eq, hg_eq, n1]
  have hHsub : H - fam.g * H = (1 - fam.g) * H := by ring
  have hy0_eq : layerRivalY0 tr d t = y0 := by
    simp [layerRivalY0, rstarY0, layerDelta0, layerLowerH, hH_eq, hg_eq, hn0_eq, y0]
  have hy1_eq : layerRivalY1 tr d t = y1 := by
    simp [layerRivalY1, rstarY1, layerDelta1, layerLowerH, hH_eq, hg_eq, hn1_eq, y1]
  have hE_eq : layerRivalExcess tr d t = V_ex - max (t - H) 0 := by
    simp [layerRivalExcess, rstarExcess, hH_eq, hV_eq]
  have hy0_ge1 : 1 ≤ y0 := by
    have : (2 : ℝ) ≤ n0 := hn0_eq ▸ hn0_ge2
    have hmin : min 1 (t / (fam.g * H)) ≤ 1 := min_le_left _ _
    dsimp [y0]; linarith
  have hy1_nn : 0 ≤ y1 := by
    have hden : 0 < H - fam.g * H := by rw [hHsub]; exact mul_pos (by linarith) hH_pos
    have hsingle : layerDelta1 (fam.g * H) H (d i) ≤
        ∑ j : V, layerDelta1 (fam.g * H) H (d j) :=
      Finset.single_le_sum (f := fun j => layerDelta1 (fam.g * H) H (d j))
        (fun j _ => le_min zero_le_one (div_nonneg (le_max_right (d j - fam.g * H) 0) hden.le))
        (Finset.mem_univ i)
    have hs : n1 = ∑ j : V, layerDelta1 (fam.g * H) H (d j) := by
      simpa [hn1_eq, layerLowerH, hH_eq, hg_eq] using hn1_sum
    dsimp [y1, t]
    change 0 ≤ n1 - layerDelta1 (fam.g * H) H (d i)
    linarith
  have hE_nn : 0 ≤ V_ex - max (t - H) 0 :=
    sub_nonneg.mpr (Finset.single_le_sum (f := fun j => max (d j - H) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ i))
  have hc_cond : roundedCaseCond fam.g H n1 t (∀ j, j ≠ i → d j ≤ H) c := by
    cases c with
    | case0 => exact hocc
    | case1 => exact hocc
    | case2 => exact ⟨hocc.1, hocc.2.trans hcov.2.2.1⟩
    | case3 =>
      rcases hocc with ⟨hHt, hb0, hsec⟩
      have hn1_le : n1 ≤ 2 := hcov.2.2.2.1.trans (hreg.2.2.2.2.2.1 hb0)
      refine ⟨hHt, ?_⟩
      rcases lt_or_eq_of_le hn1_le with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, fun j hji => by
          by_contra hgt; exact hji (hsec j i (lt_of_not_ge hgt) hHt)⟩
  obtain ⟨m, hω_eq⟩ := hreg.2.1
  have h81 := h_lem_8_1 d hd_nn hd_sum hd_le i hi fam.g fam.nu fam.wbar H
    hg0 hg1 hnu0 hnu_lt hH_pos hH_root hgH_lt c hc_cond m
  let y1' : ℝ := n1 - min 1 (max (t - fam.g * H) 0 / ((1 - fam.g) * H))
  have hy1'_eq : y1' = y1 := by dsimp [y1', y1]; rw [hHsub]
  have hrb := round_support_bridge m y0 y1' hy0_ge1 (hy1'_eq.symm ▸ hy1_nn)
  let ωInv : ℝ := (2 ^ m : ℝ)
  let q₀ : ℤ := ⌊y0 * ωInv⌋
  let q₁ : ℤ := ⌊y1' * ωInv⌋
  let f₀ : ℝ := y0 * ωInv - (q₀ : ℝ)
  let f₁ : ℝ := y1' * ωInv - (q₁ : ℝ)
  let lo₀ : ℝ := (q₀ : ℝ) / ωInv
  let hi₀ : ℝ := ((q₀ + 1 : ℤ) : ℝ) / ωInv
  let lo₁ : ℝ := (q₁ : ℝ) / ωInv
  let hi₁ : ℝ := ((q₁ + 1 : ℤ) : ℝ) / ωInv
  let pDown : ℝ × ℝ := (lo₀, lo₁)
  let pMid : ℝ × ℝ := open Classical in if f₀ ≤ f₁ then (lo₀, hi₁) else (hi₀, lo₁)
  let pUp : ℝ × ℝ := (hi₀, hi₁)
  let K : Finset (ℝ × ℝ) := open Classical in
    {pDown} ∪ (if f₀ ≠ f₁ then {pMid} else ∅) ∪ (if 0 < min f₀ f₁ then {pUp} else ∅)
  let ρ : ℝ × ℝ → ℝ := open Classical in fun k =>
    (if k = pDown then 1 - max f₀ f₁ else 0) +
    (if f₀ ≠ f₁ ∧ k = pMid then |f₀ - f₁| else 0) +
    (if 0 < min f₀ f₁ ∧ k = pUp then min f₀ f₁ else 0)
  let lamK : ℝ × ℝ → ℝ := fun k => ρ k * H / roundedH fam.g fam.nu fam.wbar c k t
  dsimp only at h81 hrb
  rcases h81 with ⟨hHk_pos, hlam_sum, hz_sum, hD_sum, hr_entry_sum⟩
  rcases hrb with ⟨hK_card, hρ_pos, hK_idx, hK_bnd, hsum_bridge⟩
  have hrw_eq : ClmSec8Conclusion.roundWeights (1 / (2 : ℝ) ^ m) y0 y1' = rwt := by
    dsimp [rwt]; rw [hω_eq, hy1'_eq]
  have hrp_eq : ClmSec8Conclusion.roundPairs (1 / (2 : ℝ) ^ m) y0 y1' = rp := by
    dsimp [rp]; rw [hω_eq, hy1'_eq]
  rw [hrw_eq, hrp_eq] at hK_idx hsum_bridge
  have hlam_nn : ∀ k ∈ K, 0 ≤ lamK k := fun k hk =>
    (div_pos (mul_pos (hρ_pos k hk) hH_pos) (hHk_pos k hk)).le
  have hpbar_eq : pbar = avgPrice K lamK p := by
    unfold avgPrice
    have h1 := hsum_bridge (fun k => H / roundedH fam.g fam.nu fam.wbar c k t * p k)
    calc pbar
        = ∑ idx : Fin 3, rwt idx * (H / roundedH fam.g fam.nu fam.wbar c (rp idx) t * p (rp idx)) :=
          Finset.sum_congr rfl fun idx _ => by dsimp [lam]; ring
      _ = ∑ k ∈ K, ρ k * (H / roundedH fam.g fam.nu fam.wbar c k t * p k) := h1
      _ = ∑ k ∈ K, lamK k * p k :=
          Finset.sum_congr rfl fun k _ => by dsimp [lamK]; ring
  set rStar : List ℝ := layerRStarList tr d t
  have hrStar_def : rStar = rstarList (V_ex - max (t - H) 0) H fam.g y0 y1' := by
    simp [rStar, layerRStarList, hE_eq, hH_eq, hg_eq, hy0_eq, hy1_eq, hy1'_eq]
  have hη : ValidSmoothingParam t (ClmSec8Conclusion.smoothingEta t) :=
    validSmoothingParam_smoothingEta hi.le
  have hr_sum : ∀ k ∈ K, (roundedRList fam.g fam.nu fam.wbar c k t).sum = 1 - t :=
    fun k hk => roundedRList_sum hg0 hg1 hnu0 c (hK_bnd k hk).1 (hK_bnd k hk).2.1 t
  have hr_nn : ∀ k ∈ K, ∀ w ∈ roundedRList fam.g fam.nu fam.wbar c k t, 0 ≤ w := by
    intro k hk
    obtain ⟨idx, hidx, rfl⟩ := hK_idx k hk
    exact (haux idx hidx).2.2.2.1
  have hrStar_getD : ∀ l : ℕ,
      ∑ k ∈ K, lamK k * (roundedRList fam.g fam.nu fam.wbar c k t).getD l 0 =
        rStar.getD l 0 := by
    intro l
    rw [hrStar_def, rstarList_getD]
    simp_rw [roundedRList_getD]
    have he := hr_entry_sum (l + 1) (Nat.succ_pos l)
    change ∑ k ∈ K, lamK k * roundedREntry fam.g fam.nu fam.wbar c k t (l + 1) =
      (if l + 1 = 1 then V_ex - max (t - H) 0 else 0) +
        H * (fam.g * roundedPhi (l + 1) y0 + (1 - fam.g) * roundedPhi (l + 1) y1') at he
    rw [he]
    simp only [rstarEntry, Nat.succ_ne_zero, ↓reduceIte]
    rfl
  obtain ⟨pStar, hpbar_le_pStar, hpStar_valid, hpStar_test⟩ :=
    h_lem_8_2 (toCostTable ct) hT t hi htM (ClmSec8Conclusion.smoothingEta t) hη
      K hK_card (fun k => roundedRList fam.g fam.nu fam.wbar c k t) rStar lamK p f
      hr_nn hr_sum hlam_nn hlam_sum hrStar_getD
      (fun k hk => by
        obtain ⟨idx, hidx, rfl⟩ := hK_idx k hk
        exact ⟨(haux idx hidx).1, capM_eq ▸ (haux idx hidx).2.1⟩)
      (fun k hk => by
        obtain ⟨idx, hidx, rfl⟩ := hK_idx k hk
        exact (haux idx hidx).2.2.1)
      (fun k hk => by
        obtain ⟨idx, hidx, hkeq⟩ := hK_idx k hk
        subst hkeq
        exact rivalList_to_auxListTestPassesWithEta h41 ct hi hη
          (haux idx hidx).2.2.2.1 (hr_sum _ hk) (haux idx hidx).2.2.2.2)
      (fun k₁ hk₁ k₂ hk₂ hne => by
        obtain ⟨i₁, hi₁, rfl⟩ := hK_idx k₁ hk₁
        obtain ⟨i₂, hi₂, rfl⟩ := hK_idx k₂ hk₂
        have hf := hfee_hyp i₁ i₂ hi₁ hi₂ hne
        unfold FeeIneq rivalListDist listL1Dist
        rw [← capM_eq]
        exact hf)
  rw [← hpbar_eq] at hpbar_le_pStar
  have hpStar_le : pStar ≤ t / ClmSec8Conclusion.capM := capM_eq.symm ▸ hpStar_valid.2
  have hpStar_le1 : pStar ≤ 1 :=
    hpStar_valid.2.trans ((div_le_one sec7M_pos).mpr htM)
  have hrk_len : ∀ k ∈ K, (roundedRList fam.g fam.nu fam.wbar c k t).length ≤ rStar.length := by
    intro k hk
    have ⟨_, _, hc0, hc1⟩ := hK_bnd k hk
    rw [hrStar_def]
    simp only [roundedRList, rstarList, List.length_map, List.length_range]
    exact max_le_max le_rfl (max_le_max hc0 hc1)
  have hrStar_pass := hpStar_test rStar.length le_rfl hrk_len
  have hrStar_pos : ∀ x ∈ rStar, 0 < x := by
    rw [hrStar_def]
    exact rstarList_all_pos hE_nn hH_pos hg0 hg1 hy0_ge1
  have hrStar_filt : rStar = (open Classical in rStar.filter (fun x => decide (0 < x))) :=
    (List.filter_eq_self.mpr fun x hx => by simp [hrStar_pos x hx]).symm
  have hrm := h_rstar tr htr d hd i hi
  have hrStar_isRival : IsRivalList (1 - d i) (rStar : Multiset ℝ) :=
    ⟨fun x hx => (hrStar_pos x hx).le, by simpa [rStar, t] using hrm.2.2.2.2.1⟩
  have hrStar_maj : ∀ {n : ℕ} (a : Fin n → ℝ), (List.ofFn a : Multiset ℝ) = rivalList d i →
      Majorizes (fun idx : Fin rStar.length => rStar[idx]) a :=
    fun a ha => majorizes_rivalList_of_equiv hrm.2.2.2.2.2.1 a ha
  have hpStar_ul : meshTestPasses (toCostTable ct) i d
      (fun π => smoothedControl t (predecessorMass d π.precedes i)
        (ClmSec8Conclusion.smoothingEta t))
      pStar (1 - pStar) 1 :=
    lem_7_1_a_of_rivalProfile h_lem_7_1 hT hd hi rStar rStar hrStar_filt
      hrStar_isRival hrStar_maj hη ⟨hpStar_valid.1, hpStar_le1, by linarith, le_rfl⟩ hrStar_pass
  have hpStar_sec8 : ClmSec8Conclusion.MeshTestPasses ct
      (ClmSec8Conclusion.profileProb d) (some i) actZ pStar (1 - pStar) 1 :=
    (meshTestPasses_profile_smoothed_iff h41 ct hd hi hη pStar (1 - pStar) 1 (by linarith)).mp
      (by rwa [fin2_one_cast])
  have hbr_ul := rZero_bridge_transfer_ul h_lem_7_1 h_maj h41 hV1 hd hd_le hi hbridge
  have hbr_sec8 : ClmSec8Conclusion.MeshTestPasses ct
      (ClmSec8Conclusion.profileProb d) (some i) actZ
      (ClmSec8Conclusion.bridgeRatio t * t) (1 - ClmSec8Conclusion.bridgeRatio t * t) 1 :=
    (meshTestPasses_profile_smoothed_iff h41 ct hd hi hη _ _ 1 (by linarith)).mp
      (by rwa [fin2_one_cast])
  have hinterp : ∀ b ∈ Set.Icc
      (min (ClmSec8Conclusion.bridgeRatio t * t) pStar)
      (max (ClmSec8Conclusion.bridgeRatio t * t) pStar),
      ClmSec8Conclusion.MeshTestPasses ct
        (ClmSec8Conclusion.profileProb d) (some i) actZ b (1 - b) 1 :=
    fun b hb => sec8_meshTest_cont_interp hb hbr_sec8 hpStar_sec8
  let L_aff : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
    { toFun := fun z => (reg.alpha z, reg.beta z)
      linear := reg.alpha.linear.prod reg.beta.linear
      map_vadd' := fun q v => Prod.ext (reg.alpha.map_vadd q v) (reg.beta.map_vadd q v) }
  have hpa_res := h_pa K L_aff lamK p
    (fun k => roundedZ fam.g fam.nu fam.wbar c k t)
    (fun k => roundedD fam.g fam.nu fam.wbar c k t)
    (H, U) (max (t - fam.g * H) 0 - t * U, max (t - H) 0 - t * V_ex) t
    hlam_nn hlam_sum hz_sum hD_sum
    (fun k hk _ => by
      obtain ⟨idx, hidx, rfl⟩ := hK_idx k hk
      exact capM_eq ▸ (haux idx hidx).2.1)
    (fun k₁ hk₁ k₂ hk₂ _ _ => by
      obtain ⟨i₁, hi₁, rfl⟩ := hK_idx k₁ hk₁
      obtain ⟨i₂, hi₂, rfl⟩ := hK_idx k₂ hk₂
      exact hprice_hyp i₁ i₂ hi₁ hi₂)
  dsimp only at hpa_res
  rw [← hpbar_eq] at hpa_res
  have hlin_le_pbar : t + (reg.alpha (H, U) * (max (t - fam.g * H) 0 - t * U) +
      reg.beta (H, U) * (max (t - H) 0 - t * V_ex)) ≤ pbar := hpa_res.1
  have hBt_def : Bt = max (ClmSec8Conclusion.deltaConst * t)
      (t + (reg.alpha (H, U) * (max (t - fam.g * H) 0 - t * U) +
        reg.beta (H, U) * (max (t - H) 0 - t * V_ex))) := by
    dsimp [Bt, ClmSec8Conclusion.countRegionPrice]
    congr 1; ring
  have hBt_le_max : Bt ≤ max (ClmSec8Conclusion.deltaConst * t) pbar := by
    rw [hBt_def]; exact max_le_max le_rfl hlin_le_pbar
  have hBt_le_pbar : ClmSec8Conclusion.deltaConst * t ≤ pbar → Bt ≤ pbar := fun h =>
    hBt_le_max.trans (max_le h le_rfl)
  have hδ_lt_κ : ClmSec8Conclusion.deltaConst * t < ClmSec8Conclusion.bridgeRatio t * t :=
    mul_lt_mul_of_pos_right (deltaConst_lt_bridgeRatio t) hi
  have hBt_le_pStar : ClmSec8Conclusion.bridgeRatio t * t < Bt → Bt ≤ pStar := by
    intro hgt
    rw [hBt_def] at hgt ⊢
    rcases max_choice (ClmSec8Conclusion.deltaConst * t)
        (t + (reg.alpha (H, U) * (max (t - fam.g * H) 0 - t * U) +
          reg.beta (H, U) * (max (t - H) 0 - t * V_ex))) with h | h
    · linarith
    · rw [h]; exact hlin_le_pbar.trans hpbar_le_pStar
  have hδ_le_Bt : ClmSec8Conclusion.deltaConst * t ≤ Bt := by
    rw [hBt_def]; exact le_max_left _ _
  have hδ_le_div : ClmSec8Conclusion.deltaConst * t ≤ t / ClmSec8Conclusion.capM := by
    rw [deltaConst_eq, capM_eq]; exact sec7Delta_mul_le_div_sec7M hi.le
  have hBt_le_div : Bt ≤ t / ClmSec8Conclusion.capM :=
    hBt_le_max.trans (max_le hδ_le_div (hpbar_le_pStar.trans hpStar_le))
  have hBt_pass : ClmSec8Conclusion.bridgeRatio t * t < Bt →
      ClmSec8Conclusion.MeshTestPasses ct
        (ClmSec8Conclusion.profileProb d) (some i) actZ Bt (1 - Bt) 1 := fun hgt =>
    hinterp Bt ⟨(min_le_left _ _).trans hgt.le, (hBt_le_pStar hgt).trans (le_max_right _ _)⟩
  exact ⟨pStar, hpbar_le_pStar, hpStar_le, hpStar_sec8, hinterp,
    hlin_le_pbar, hBt_le_max, hBt_le_pbar, hBt_le_pStar, hδ_le_Bt, hBt_le_div, hBt_pass⟩

/-! ### 7. `V2` extraction, fixed boxes, count regions, and Part 2 -/

private lemma v2_bridge_at {ct : ClmSec8Conclusion.CostTable} (hV2 : ClmSec8Conclusion.V2 ct)
    {t : ℝ} (ht0 : 0 < t) (htM : t ≤ ClmSec8Conclusion.capM) :
    ClmSec8Conclusion.MeshTestPasses ct
      (ClmSec8Conclusion.rivalListProb t (ClmSec8Conclusion.rZeroList t)) none
      (fun π => basicControl t
        (predecessorMass (ClmSec8Conclusion.rivalListProb t (ClmSec8Conclusion.rZeroList t))
          π.precedes none))
      (ClmSec8Conclusion.bridgeRatio t * t)
      (1 - ClmSec8Conclusion.bridgeRatio t * t) 1 := by
  have h := (hV2.2.2.1 t ht0 htM).2 (sec7BandOf t) (sec7BandClosed_bandOf ht0 htM)
  dsimp only at h
  change ClmSec8Conclusion.MeshTestPasses ct _ none _ (sec7Kappa t * t) (1 - sec7Kappa t * t) 1 at h
  rwa [← bridgeRatio_eq t] at h

private lemma v2_e3_at {ct : ClmSec8Conclusion.CostTable} (hV2 : ClmSec8Conclusion.V2 ct)
    {V : Type} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) (hdM : ∀ j, d j ≤ ClmSec8Conclusion.capM)
    {i : V} (hi : 0 < d i) :
    ClmSec8Conclusion.MeshTestPasses ct (ClmSec8Conclusion.profileProb d) (some i)
      (fun π => smoothedControl (d i)
        (predecessorMass (ClmSec8Conclusion.profileProb d) π.precedes (some i))
        (ClmSec8Conclusion.smoothingEta (d i)))
      (ClmSec8Conclusion.bridgeRatio (d i) * d i)
      (1 - ClmSec8Conclusion.bridgeRatio (d i) * d i) 0 := by
  have h := hV2.2.2.2 d hd.1 hd.2 hdM i hi (sec7BandOf (d i))
    (sec7BandClosed_bandOf hi (hdM i))
  dsimp only at h
  change ClmSec8Conclusion.MeshTestPasses ct _ (some i)
    (fun π => smoothedControl (d i) _ (sec7Eta (d i)))
    (sec7Kappa (d i) * d i) (1 - sec7Kappa (d i) * d i) 0 at h
  rwa [← bridgeRatio_eq (d i), ← smoothingEta_eq (d i)] at h

private lemma v2_dM_pass.{u} (h41 : S_clm_4_1.{u})
    {ct : ClmSec8Conclusion.CostTable} (hV2 : ClmSec8Conclusion.V2 ct) :
    let dM : Option Unit → ℝ := fun | none => sec7M | some () => 1 - sec7M
    let ZM : PermanentOrder (Option Unit) → ℝ → ℝ := fun pi =>
      basicControl sec7M (predecessorMass dM pi.precedes none)
    meshTestPasses (toCostTable ct) none dM ZM 1 0 1 := by
  intro dM ZM
  have hM0 : 0 < ClmSec8Conclusion.capM := capM_pos
  have h1M : 0 < 1 - ClmSec8Conclusion.capM := by norm_num [ClmSec8Conclusion.capM]
  have hpass := rivalList_to_meshTestPasses h41 ct (t := ClmSec8Conclusion.capM) (η := 0)
    (b := 1) (s := 0) (σ := 1) (r := ClmSec8Conclusion.singleRivalList ClmSec8Conclusion.capM)
    hM0 (validSmoothingParam_zero _) (by norm_num)
    (fun w hw => by simp [ClmSec8Conclusion.singleRivalList] at hw; linarith)
    (by simp [ClmSec8Conclusion.singleRivalList])
    hV2.2.1
  dsimp only at hpass
  have hrp : ClmSec8Conclusion.posRivals
      (ClmSec8Conclusion.singleRivalList ClmSec8Conclusion.capM) =
      [1 - ClmSec8Conclusion.capM] := by
    unfold ClmSec8Conclusion.posRivals ClmSec8Conclusion.singleRivalList
    rw [List.filter_cons_of_pos (by simpa using h1M), List.filter_nil]
  have haux : ∀ (l : List ℝ), l = [1 - ClmSec8Conclusion.capM] →
      meshTestPasses (toCostTable ct) (none : Option (Fin l.length))
        (rivalProfile ClmSec8Conclusion.capM l l.length)
        (fun π => smoothedControl ClmSec8Conclusion.capM
          (alg1PredMass (rivalProfile ClmSec8Conclusion.capM l l.length) π none) 0)
        1 0 ((1 : Fin 2) : ℝ) →
      meshTestPasses (toCostTable ct) none dM ZM 1 0 1 := by
    rintro l rfl hl
    let e : Option Unit ≃ Option (Fin 1) :=
      { toFun := fun x => match x with | none => none | some () => some 0
        invFun := fun x => match x with | none => none | some _ => some ()
        left_inv := fun x => by cases x with | none => rfl | some u => cases u; rfl
        right_inv := fun x => by
          cases x with
          | none => rfl
          | some j => exact congrArg some (Fin.ext (Nat.lt_one_iff.mp j.isLt).symm) }
    have hdeq : dM ∘ e.symm =
        rivalProfile ClmSec8Conclusion.capM [1 - ClmSec8Conclusion.capM] 1 := by
      funext x
      cases x with
      | none => simp [dM, e, rivalProfile, capM_eq]
      | some j =>
        have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
        simp [dM, e, rivalProfile, capM_eq, hj]
    suffices h : meshTestPasses (toCostTable ct) none dM ZM 1 0 ((1 : Fin 2) : ℝ) by
      rwa [fin2_one_cast] at h
    refine meshTestPasses_of_equiv_pred e (fZ := fun x => basicControl sec7M x) (by norm_num) ?_
    change meshTestPasses (toCostTable ct) none (dM ∘ e.symm)
      (fun π => basicControl sec7M (predecessorMass (dM ∘ e.symm) π.precedes none))
      1 0 ((1 : Fin 2) : ℝ)
    rw [hdeq, ← capM_eq]
    have hZeq : (fun π : PermanentOrder (Option (Fin 1)) =>
        basicControl ClmSec8Conclusion.capM
          (predecessorMass (rivalProfile ClmSec8Conclusion.capM [1 - ClmSec8Conclusion.capM] 1)
            π.precedes none)) =
        (fun π : PermanentOrder (Option (Fin 1)) =>
          smoothedControl ClmSec8Conclusion.capM
            (alg1PredMass (rivalProfile ClmSec8Conclusion.capM [1 - ClmSec8Conclusion.capM] 1)
              π none) 0) :=
      funext fun π => by rw [predecessorMass_eq_alg1PredMass]; rfl
    rw [hZeq]
    exact hl
  exact haux _ hrp hpass

private def sec8ToFixedBox (box : ClmSec8Conclusion.FixedBox) : UL.FixedBox where
  h := box.h
  H_minus := box.H_minus
  H := box.H
  l := box.l
  m := box.m
  U := box.U
  V := box.V
  α := box.alpha
  β := box.beta

private lemma sec8ToFixedBox_priceCurve_eq (box : ClmSec8Conclusion.FixedBox) (t : ℝ) :
    (sec8ToFixedBox box).priceCurve t = ClmSec8Conclusion.fixedBoxPrice box t := by
  simp [UL.FixedBox.priceCurve, ClmSec8Conclusion.fixedBoxPrice, sec8ToFixedBox, deltaConst_eq]

private lemma fixedBoxPrice_zero {box : ClmSec8Conclusion.FixedBox} (hbox : box.Valid) :
    ClmSec8Conclusion.fixedBoxPrice box 0 = 0 := by
  rcases hbox with ⟨hh, hhHm, _, _, _⟩
  unfold ClmSec8Conclusion.fixedBoxPrice
  rw [max_eq_right (by linarith : 0 - box.h ≤ 0),
      max_eq_right (by linarith : 0 - box.H_minus ≤ 0)]
  norm_num

private lemma mem_sec8ToFixedBox_region {V : Type} [Fintype V] {box : ClmSec8Conclusion.FixedBox}
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) (hdM : ∀ j, d j ≤ ClmSec8Conclusion.capM)
    (hin : ClmSec8Conclusion.inFixedBox box d) :
    d ∈ (sec8ToFixedBox box).region V :=
  ⟨hd, fun j => capM_eq ▸ hdM j, hin.1, hin.2.1, hin.2.2.1, hin.2.2.2⟩

private lemma totalExcess_nonneg {V : Type*} [Fintype V] (d : V → ℝ) (c : ℝ) :
    0 ≤ totalExcess d c :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

private lemma fixedBox_t_le_cap {V : Type} [Fintype V] {box : ClmSec8Conclusion.FixedBox}
    {d : V → ℝ} (hdM : ∀ j, d j ≤ ClmSec8Conclusion.capM)
    (hin : ClmSec8Conclusion.inFixedBox box d) (i : V) :
    d i ≤ min ClmSec8Conclusion.capM (min (box.h + box.U) (box.H + box.V)) := by
  have h1 : max (d i - box.h) 0 ≤ totalExcess d box.h :=
    Finset.single_le_sum (f := fun j => max (d j - box.h) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ i)
  have h2 : max (d i - box.H) 0 ≤ totalExcess d box.H :=
    Finset.single_le_sum (f := fun j => max (d j - box.H) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ i)
  exact le_min (hdM i) (le_min
    (by linarith [le_max_left (d i - box.h) 0, hin.2.1])
    (by linarith [le_max_left (d i - box.H) 0, hin.2.2.1]))

private lemma fixedBox_sum_ge_one {V : Type} [Fintype V] {box : ClmSec8Conclusion.FixedBox}
    (hbox : box.Valid) {d : V → ℝ} (hd_sum : ∑ j, d j = 1)
    (hin : ClmSec8Conclusion.inFixedBox box d) :
    1 ≤ ∑ i : V, ClmSec8Conclusion.fixedBoxPrice box (d i) := by
  have hle : ∑ i : V,
      (d i + box.alpha * (max (d i - box.h) 0 - box.l * d i) +
        box.beta * (max (d i - box.H_minus) 0 - box.m * d i)) ≤
      ∑ i : V, ClmSec8Conclusion.fixedBoxPrice box (d i) :=
    Finset.sum_le_sum fun i _ => le_max_right _ _
  have hsum : ∑ i : V,
      (d i + box.alpha * (max (d i - box.h) 0 - box.l * d i) +
        box.beta * (max (d i - box.H_minus) 0 - box.m * d i)) =
      1 + box.alpha * (totalExcess d box.h - box.l) +
        box.beta * (totalExcess d box.H_minus - box.m) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      hd_sum, mul_one, totalExcess]
  have hα : 0 ≤ box.alpha * (totalExcess d box.h - box.l) :=
    mul_nonneg hbox.2.2.2.1 (sub_nonneg.mpr hin.1)
  have hβ : 0 ≤ box.beta * (totalExcess d box.H_minus - box.m) := by
    rcases eq_or_lt_of_le hbox.2.2.2.2 with h0 | hp
    · rw [← h0, zero_mul]
    · exact mul_nonneg hp.le (sub_nonneg.mpr (hin.2.2.2 hp))
  linarith

private lemma fixedBoxWorstList_eq_append_zeros {V : Type} [Fintype V]
    {box : ClmSec8Conclusion.FixedBox} (hbox : box.Valid)
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V)
    (hin : ClmSec8Conclusion.inFixedBox box d) (i : V) :
    ∃ r : ℕ, ClmSec8Conclusion.fixedBoxWorstList box (d i) =
      (sec8ToFixedBox box).worstRivalList (d i) ++ List.replicate r 0 := by
  set fb := sec8ToFixedBox box
  set t := d i
  have hh : 0 < fb.h := hbox.1
  have hhH : fb.h ≤ fb.H := hbox.2.1.trans hbox.2.2.1
  have hH : 0 < fb.H := lt_of_lt_of_le hh hhH
  have hU : 0 ≤ fb.U := (totalExcess_nonneg d box.h).trans hin.2.1
  have hV : 0 ≤ fb.V := (totalExcess_nonneg d box.H).trans hin.2.2.1
  have hu : max (t - fb.h) 0 ≤ fb.U :=
    (Finset.single_le_sum (f := fun j => max (d j - box.h) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ i)).trans hin.2.1
  have hv : max (t - fb.H) 0 ≤ fb.V :=
    (Finset.single_le_sum (f := fun j => max (d j - box.H) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ i)).trans hin.2.2.1
  have hlen_le : fb.worstRivalLength ≤ Nat.ceil (1 / box.h) + 1 := by
    unfold UL.FixedBox.worstRivalLength
    rw [min_eq_left (le_min hU hV), min_eq_left hV, sub_zero]
    have hc : Nat.ceil (1 / fb.H) ≤ Nat.ceil (1 / box.h) :=
      Nat.ceil_mono (one_div_le_one_div_of_le hh hhH)
    change max 1 (max (Nat.ceil (1 / box.h)) (Nat.ceil (1 / fb.H))) ≤ Nat.ceil (1 / box.h) + 1
    exact max_le (Nat.le_add_left 1 _) (max_le (Nat.le_succ _) (hc.trans (Nat.le_succ _)))
  set L1 := fb.worstRivalLength
  set r := Nat.ceil (1 / box.h) + 1 - L1
  refine ⟨r, ?_⟩
  have hL : Nat.ceil (1 / box.h) + 1 = L1 + r := by omega
  have hpref : ∀ k, ClmSec8Conclusion.fixedBoxPrefixD box t k = fb.worstRivalPrefix t k :=
    fun _ => rfl
  unfold ClmSec8Conclusion.fixedBoxWorstList UL.FixedBox.worstRivalList
  dsimp only
  rw [hL, List.range_add, List.map_append]
  congr 1
  rw [List.map_map]
  refine List.ext_getElem (by simp) fun j _ hj2 => ?_
  rw [List.getElem_map, List.getElem_range, List.eq_of_mem_replicate (List.getElem_mem hj2)]
  dsimp only [Function.comp_apply]
  rw [hpref (L1 + j + 1), hpref (L1 + j),
    worstRivalPrefix_eq_one_sub hh hH hU hV (show 0 ≤ t from hd.1 i) hu hv
      (show fb.worstRivalLength ≤ L1 + j + 1 from
        Nat.le_trans (Nat.le_add_right L1 j) (Nat.le_succ _)),
    worstRivalPrefix_eq_one_sub hh hH hU hV (show 0 ≤ t from hd.1 i) hu hv
      (show fb.worstRivalLength ≤ L1 + j from Nat.le_add_right L1 j),
    sub_self]

private lemma fixedBox_vertex_ok.{u}
    (h_lem_7_1 : S_lem_7_1.{0}) (h41 : S_clm_4_1.{u})
    {ct : ClmSec8Conclusion.CostTable}
    {tailBoxes bridgeBoxes : List ClmSec8Conclusion.FixedBox}
    {cert : ClmSec8Conclusion.CountCert}
    (hV1 : ClmSec8Conclusion.V1 ct)
    (hV3 : ClmSec8Conclusion.V3 tailBoxes bridgeBoxes)
    (hV5 : ClmSec8Conclusion.V5 ct tailBoxes bridgeBoxes cert)
    {box : ClmSec8Conclusion.FixedBox} (hbox_mem : box ∈ tailBoxes ++ bridgeBoxes)
    {V : Type} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) (hdM : ∀ j, d j ≤ ClmSec8Conclusion.capM)
    (hin : ClmSec8Conclusion.inFixedBox box d)
    {i : V} (hi : 0 < d i) :
    let B := ClmSec8Conclusion.fixedBoxPrice box (d i)
    ClmSec8Conclusion.deltaConst * d i ≤ B ∧
    B ≤ d i / ClmSec8Conclusion.capM ∧
    ClmSec8Conclusion.MeshTestPasses ct (ClmSec8Conclusion.profileProb d) (some i)
      (fun π => smoothedControl (d i)
        (predecessorMass (ClmSec8Conclusion.profileProb d) π.precedes (some i))
        (ClmSec8Conclusion.smoothingEta (d i)))
      B (1 - B) 1 := by
  intro B
  have hbox := hV3.1 box hbox_mem
  have ht_cap := fixedBox_t_le_cap hdM hin i
  have hB_lo : ClmSec8Conclusion.deltaConst * d i ≤ B := le_max_left _ _
  have hB_hi : B ≤ d i / ClmSec8Conclusion.capM := hV3.2.2.2 box hbox_mem (d i) hi.le ht_cap
  refine ⟨hB_lo, hB_hi, ?_⟩
  set fb := sec8ToFixedBox box
  have hreg := mem_sec8ToFixedBox_region hd hdM hin
  have hU : 0 ≤ fb.U := (totalExcess_nonneg d box.h).trans hin.2.1
  have hV : 0 ≤ fb.V := (totalExcess_nonneg d box.H).trans hin.2.2.1
  obtain ⟨hrList, hmaj⟩ :=
    worstRivalList_isRivalList_and_majorizes hbox.1 (hbox.2.1.trans hbox.2.2.1) hU hV hreg i
  obtain ⟨r, happ⟩ := fixedBoxWorstList_eq_append_zeros hbox hd hin i
  have hnn : ∀ w ∈ ClmSec8Conclusion.fixedBoxWorstList box (d i), 0 ≤ w := by
    intro w hw
    rw [happ, List.mem_append] at hw
    rcases hw with h | h
    · exact hrList.1 w h
    · rw [List.eq_of_mem_replicate h]
  have hsum : (ClmSec8Conclusion.fixedBoxWorstList box (d i)).sum = 1 - d i := by
    rw [happ, List.sum_append, List.sum_replicate, nsmul_zero, add_zero]
    simpa using hrList.2
  have hpos_eq : ClmSec8Conclusion.posRivals (ClmSec8Conclusion.fixedBoxWorstList box (d i)) =
      (open Classical in (fb.worstRivalList (d i)).filter (fun x => decide (0 < x))) := by
    have h1 : ClmSec8Conclusion.posRivals (ClmSec8Conclusion.fixedBoxWorstList box (d i)) =
        ClmSec8Conclusion.posRivals (fb.worstRivalList (d i)) := by
      unfold ClmSec8Conclusion.posRivals
      rw [happ, List.filter_append]
      have hrep : (open Classical in (List.replicate r (0 : ℝ)).filter (fun x => decide (0 < x))) =
          [] := List.filter_eq_nil_iff.mpr fun x hx => by
        rw [List.eq_of_mem_replicate hx]; simp
      rw [hrep, List.append_nil]
    exact h1.trans (filter_pos_congr _ _ _ fun x => by simp)
  have hη := validSmoothingParam_smoothingEta hi.le
  have hpass := rivalList_to_meshTestPasses h41 ct hi hη (by linarith) hnn hsum
    (hV5.1 box hbox_mem (d i) hi ht_cap)
  dsimp only at hpass
  rw [fin2_one_cast] at hpass
  have hB0 : 0 ≤ B := le_trans (mul_nonneg (by norm_num [ClmSec8Conclusion.deltaConst]) hi.le) hB_lo
  have hB1 : B ≤ 1 := hB_hi.trans ((div_le_one capM_pos).mpr (hdM i))
  have hul := lem_7_1_a_of_rivalProfile h_lem_7_1 (toCostTable_valid hV1) hd hi
    (fb.worstRivalList (d i))
    (ClmSec8Conclusion.posRivals (ClmSec8Conclusion.fixedBoxWorstList box (d i)))
    hpos_eq hrList hmaj hη ⟨hB0, hB1, by linarith, le_rfl⟩ hpass
  exact (meshTestPasses_profile_smoothed_iff h41 ct hd hi hη B (1 - B) 1 (by linarith)).mp
    (by rwa [fin2_one_cast])

private lemma countRegionPrice_zero (fam : ClmSec8Conclusion.Sec8Family)
    (reg : ClmSec8Conclusion.CountRegion) {H : ℝ} (hH : 0 < H) (U V_ex : ℝ) :
    ClmSec8Conclusion.countRegionPrice fam reg H U V_ex 0 = 0 := by
  have hg0 : 0 < fam.g := (famTriple_g fam) ▸ (famTriple_valid fam).1
  unfold ClmSec8Conclusion.countRegionPrice
  dsimp only
  rw [max_eq_right (by nlinarith : 0 - fam.g * H ≤ 0),
      max_eq_right (by linarith : 0 - H ≤ 0)]
  norm_num

private lemma countRegion_sum_ge_one {V : Type} [Fintype V]
    (fam : ClmSec8Conclusion.Sec8Family) (reg : ClmSec8Conclusion.CountRegion)
    {d : V → ℝ} (hd_sum : ∑ j, d j = 1) (H : ℝ) :
    1 ≤ ∑ i : V, ClmSec8Conclusion.countRegionPrice fam reg H
      (totalExcess d (fam.g * H)) (totalExcess d H) (d i) := by
  set U := totalExcess d (fam.g * H)
  set V_ex := totalExcess d H
  have hle : ∑ i : V,
      (d i + reg.alpha (H, U) * (max (d i - fam.g * H) 0 - d i * U) +
        reg.beta (H, U) * (max (d i - H) 0 - d i * V_ex)) ≤
      ∑ i : V, ClmSec8Conclusion.countRegionPrice fam reg H U V_ex (d i) :=
    Finset.sum_le_sum fun i _ => le_max_right _ _
  have hsum : ∑ i : V,
      (d i + reg.alpha (H, U) * (max (d i - fam.g * H) 0 - d i * U) +
        reg.beta (H, U) * (max (d i - H) 0 - d i * V_ex)) = 1 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hd_sum, one_mul]
    change 1 + reg.alpha (H, U) * (U - U) + reg.beta (H, U) * (V_ex - V_ex) = 1
    ring
  linarith

private lemma exists_occurringCase {V : Type}
    (fam : ClmSec8Conclusion.Sec8Family) (reg : ClmSec8Conclusion.CountRegion)
    {d : V → ℝ} {H n0 n1 t : ℝ} (ht0 : 0 < t)
    (hcov : ClmSec8Conclusion.CountRegion.Covers reg d H n0 n1) :
    ∃ c : RoundedCase, ClmSec8Conclusion.OccurringCase fam reg H t
      (∀ j₁ j₂ : V, H < d j₁ → H < d j₂ → j₁ = j₂) c := by
  by_cases h0 : t ≤ fam.g * H
  · exact ⟨.case0, ht0, h0⟩
  · by_cases h1 : t ≤ H
    · exact ⟨.case1, lt_of_not_ge h0, h1⟩
    · by_cases hb : 2 ≤ reg.b0
      · exact ⟨.case2, lt_of_not_ge h1, hb⟩
      · exact ⟨.case3, lt_of_not_ge h1, lt_of_not_ge hb, hcov.2.2.2.2 (lt_of_not_ge hb)⟩

private lemma countRegion_vertex_ok.{u}
    (h_lem_8_2 : S_lem_8_2.{0}) (h_pa : S_clm_price_averaging.{0})
    (h_lem_7_1 : S_lem_7_1.{0}) (h_lem_8_1 : S_lem_8_1.{0})
    (h_rstar : S_clm_rstar_majorizes.{0}) (h_adapt : S_clm_adaptive_layer_props.{0})
    (h_maj : S_clm_special_lists_majorize) (h41 : S_clm_4_1.{u})
    {ct : ClmSec8Conclusion.CostTable}
    {tailBoxes bridgeBoxes : List ClmSec8Conclusion.FixedBox}
    {cert : ClmSec8Conclusion.CountCert}
    (hV1 : ClmSec8Conclusion.V1 ct) (hV2 : ClmSec8Conclusion.V2 ct)
    (hV4 : ClmSec8Conclusion.V4 cert) (hV5 : ClmSec8Conclusion.V5 ct tailBoxes bridgeBoxes cert)
    (fam : ClmSec8Conclusion.Sec8Family)
    {reg : ClmSec8Conclusion.CountRegion} (hreg_mem : reg ∈ cert.regions fam)
    {V : Type} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) (hdM : ∀ j, d j ≤ ClmSec8Conclusion.capM)
    {H : ℝ} (hH_pos : 0 < H) (hH9 : 9 / 100 ≤ H)
    (hH_root : totalExcess d H + fam.nu * totalExcess d (fam.g * H) = fam.wbar)
    (hcov : ClmSec8Conclusion.CountRegion.Covers reg d H
      ((1 - totalExcess d (fam.g * H)) / (fam.g * H))
      ((totalExcess d (fam.g * H) - totalExcess d H) / ((1 - fam.g) * H)))
    {i : V} (hi : 0 < d i) :
    let B := ClmSec8Conclusion.countRegionPrice fam reg H
      (totalExcess d (fam.g * H)) (totalExcess d H) (d i)
    ClmSec8Conclusion.deltaConst * d i ≤ B ∧
    B ≤ d i / ClmSec8Conclusion.capM ∧
    (ClmSec8Conclusion.bridgeRatio (d i) * d i < B →
      ClmSec8Conclusion.MeshTestPasses ct (ClmSec8Conclusion.profileProb d) (some i)
        (fun π => smoothedControl (d i)
          (predecessorMass (ClmSec8Conclusion.profileProb d) π.precedes (some i))
          (ClmSec8Conclusion.smoothingEta (d i)))
        B (1 - B) 1) := by
  obtain ⟨c, hocc⟩ := exists_occurringCase fam reg hi hcov
  have h4 := hV4.2.2.2 fam reg hreg_mem d H hd.1 hd.2 hdM hH_pos hH_root hH9 hcov i hi c hocc
  have h5 := hV5.2 fam reg hreg_mem d H hd.1 hd.2 hdM hH_pos hH_root hH9 hcov i hi c hocc
  have hbr := v2_bridge_at hV2 hi (hdM i)
  obtain ⟨_, _, _, _, _, _, _, _, _, hlo, hhi, hpass⟩ :=
    part1_proof h_lem_8_2 h_pa h_lem_7_1 h_lem_8_1 h_rstar h_adapt h_maj h41
      ct fam reg d i H c (cert.price fam reg c (d i)) (cert.allow fam reg c (d i))
      hV1 hd.1 hd.2 hdM hi hH_pos hH_root (hV4.1 fam reg hreg_mem) hcov hocc
      (fun m hm => ⟨(h4.1 m hm).1, (h4.1 m hm).2.1, (h4.1 m hm).2.2.1,
        (h4.1 m hm).2.2.2, h5 m hm⟩)
      h4.2.1 h4.2.2 hbr
  exact ⟨hlo, hhi, hpass⟩

private lemma continuous_affineMap_r2 (f : (ℝ × ℝ) →ᵃ[ℝ] ℝ) : Continuous f := by
  have heq : ∀ p : ℝ × ℝ, f p = f (0, 0) + p.1 * f.linear (1, 0) + p.2 * f.linear (0, 1) := by
    intro ⟨x, y⟩
    dsimp only
    have h1 : f (x, y) = f.linear (x, y) + f (0, 0) := by
      have := f.map_vadd (0, 0) (x, y)
      simpa [vadd_eq_add] using this
    have h2 : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [h1, h2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [show (f : ℝ × ℝ → ℝ) = fun p => f (0, 0) + p.1 * f.linear (1, 0) + p.2 * f.linear (0, 1)
    from funext heq]
  exact (continuous_const.add (continuous_fst.mul continuous_const)).add
    (continuous_snd.mul continuous_const)

private def sec8CountRegionSet (ι : Type) [Fintype ι]
    (fam : ClmSec8Conclusion.Sec8Family) (reg : ClmSec8Conclusion.CountRegion) :
    Set (ι → ℝ) :=
  let tr := famTriple fam
  {d : ι → ℝ |
    d ∈ smallSet ι ∧
    (9 / 100 : ℝ) ≤ layerH tr d ∧
    ClmSec8Conclusion.CountRegion.Covers reg d (layerH tr d) (layerN0 tr d) (layerN1 tr d)}

private lemma isClosed_sec8CountRegionSet (ι : Type) [Fintype ι]
    (h_adapt : S_clm_adaptive_layer_props.{0})
    (fam : ClmSec8Conclusion.Sec8Family) (reg : ClmSec8Conclusion.CountRegion) :
    IsClosed (sec8CountRegionSet ι fam reg) := by
  classical
  let tr := famTriple fam
  have htr := famTriple_valid fam
  have hgM := famTriple_g_mul_M_lt fam
  have hS : IsClosed (smallSet ι) := isClosed_smallSet ι
  have hcH := continuousOn_layerH (ι := ι) h_adapt tr htr hgM
  have hcN0 := continuousOn_layerN0 (ι := ι) h_adapt tr htr hgM
  have hcN1 := continuousOn_layerN1 (ι := ι) h_adapt tr htr hgM
  have h1 := hcH.preimage_isClosed_of_isClosed hS (isClosed_Ici (a := (9 / 100 : ℝ)))
  have h2 := hcN0.preimage_isClosed_of_isClosed hS (isClosed_Icc (a := reg.a0) (b := reg.a1))
  have h3 := hcN1.preimage_isClosed_of_isClosed hS (isClosed_Icc (a := reg.b0) (b := reg.b1))
  have hle_closed : ∀ x : ι, IsClosed (smallSet ι ∩ {d : ι → ℝ | d x ≤ layerH tr d}) := by
    intro x
    have hcf : ContinuousOn (fun d : ι → ℝ => d x - layerH tr d) (smallSet ι) :=
      (continuous_apply x).continuousOn.sub hcH
    have hcl := hcf.preimage_isClosed_of_isClosed hS (isClosed_Iic (a := (0 : ℝ)))
    convert hcl using 1
    ext d; simp
  let secSet : Set (ι → ℝ) :=
    if reg.b0 < 2 then
      ⋂ (x1 : ι) (x2 : ι) (_ : x1 ≠ x2),
        ((smallSet ι ∩ {d | d x1 ≤ layerH tr d}) ∪ (smallSet ι ∩ {d | d x2 ≤ layerH tr d}))
    else Set.univ
  have h4 : IsClosed secSet := by
    dsimp only [secSet]
    split_ifs
    · exact isClosed_iInter fun x1 => isClosed_iInter fun x2 => isClosed_iInter fun _ =>
        (hle_closed x1).union (hle_closed x2)
    · exact isClosed_univ
  have heq : sec8CountRegionSet ι fam reg =
      (smallSet ι ∩ layerH tr ⁻¹' Set.Ici (9 / 100 : ℝ)) ∩
      (smallSet ι ∩ layerN0 tr ⁻¹' Set.Icc reg.a0 reg.a1) ∩
      (smallSet ι ∩ layerN1 tr ⁻¹' Set.Icc reg.b0 reg.b1) ∩
      secSet := by
    ext d
    simp only [sec8CountRegionSet, ClmSec8Conclusion.CountRegion.Covers, Set.mem_setOf_eq,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici, Set.mem_Icc, tr, secSet]
    constructor
    · rintro ⟨hdS, hH9, ha0, ha1, hb0, hb1, hsec⟩
      refine ⟨⟨⟨⟨hdS, hH9⟩, ⟨hdS, ha0, ha1⟩⟩, ⟨hdS, hb0, hb1⟩⟩, ?_⟩
      split_ifs with hb
      · simp only [Set.mem_iInter, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
        intro x1 x2 hne
        by_contra h; push_neg at h
        exact hne (hsec hb x1 x2 (h.1 hdS) (h.2 hdS))
      · trivial
    · rintro ⟨⟨⟨⟨hdS, hH9⟩, ⟨_, ha0, ha1⟩⟩, ⟨_, hb0, hb1⟩⟩, hsec⟩
      refine ⟨hdS, hH9, ha0, ha1, hb0, hb1, fun hb x1 x2 hx1 hx2 => ?_⟩
      rw [if_pos hb] at hsec
      simp only [Set.mem_iInter, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq] at hsec
      by_contra hne
      rcases hsec x1 x2 hne with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  rw [heq]
  exact ((h1.inter h2).inter h3).inter h4

private lemma continuousOn_sec8CountRegionPrice (ι : Type) [Fintype ι]
    (h_adapt : S_clm_adaptive_layer_props.{0})
    (fam : ClmSec8Conclusion.Sec8Family) (reg : ClmSec8Conclusion.CountRegion) (k : ι) :
    ContinuousOn (fun d : ι → ℝ =>
      ClmSec8Conclusion.countRegionPrice fam reg
        (layerH (famTriple fam) d) (layerU (famTriple fam) d) (layerV (famTriple fam) d) (d k))
      (sec8CountRegionSet ι fam reg) := by
  let tr := famTriple fam
  have htr := famTriple_valid fam
  have hgM := famTriple_g_mul_M_lt fam
  have hcH := continuousOn_layerH (ι := ι) h_adapt tr htr hgM
  have hcU := continuousOn_layerU (ι := ι) h_adapt tr htr hgM
  have hcV := continuousOn_layerV (ι := ι) h_adapt tr htr hgM
  have hck : ContinuousOn (fun d : ι → ℝ => d k) (smallSet ι) :=
    (continuous_apply k).continuousOn
  have hcZ : ContinuousOn (fun d : ι → ℝ => (layerH tr d, layerU tr d)) (smallSet ι) :=
    hcH.prodMk hcU
  have hcα : ContinuousOn (fun d : ι → ℝ => reg.alpha (layerH tr d, layerU tr d)) (smallSet ι) :=
    (continuous_affineMap_r2 reg.alpha).comp_continuousOn hcZ
  have hcβ : ContinuousOn (fun d : ι → ℝ => reg.beta (layerH tr d, layerU tr d)) (smallSet ι) :=
    (continuous_affineMap_r2 reg.beta).comp_continuousOn hcZ
  have hcD1 : ContinuousOn (fun d : ι → ℝ => max (d k - fam.g * layerH tr d) 0 - d k * layerU tr d)
      (smallSet ι) :=
    (continuousOn_max_real (hck.sub (continuousOn_const.mul hcH)) continuousOn_const).sub
      (hck.mul hcU)
  have hcD2 : ContinuousOn (fun d : ι → ℝ => max (d k - layerH tr d) 0 - d k * layerV tr d)
      (smallSet ι) :=
    (continuousOn_max_real (hck.sub hcH) continuousOn_const).sub (hck.mul hcV)
  have hall : ContinuousOn (fun d : ι → ℝ =>
      ClmSec8Conclusion.countRegionPrice fam reg
        (layerH tr d) (layerU tr d) (layerV tr d) (d k)) (smallSet ι) :=
    continuousOn_max_real (continuousOn_const.mul hck)
      ((hck.add (hcα.mul hcD1)).add (hcβ.mul hcD2))
  exact hall.mono fun _ hd => hd.1

private lemma cover_small
    (h_adapt : S_clm_adaptive_layer_props.{0})
    (h_bs : S_clm_bank_small_ranges.{0})
    {tailBoxes bridgeBoxes : List ClmSec8Conclusion.FixedBox}
    {cert : ClmSec8Conclusion.CountCert}
    (hV3 : ClmSec8Conclusion.V3 tailBoxes bridgeBoxes)
    (hV4 : ClmSec8Conclusion.V4 cert)
    {V : Type} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) (hdM : ∀ j, d j ≤ ClmSec8Conclusion.capM) :
    (∃ box ∈ tailBoxes ++ bridgeBoxes, ClmSec8Conclusion.inFixedBox box d) ∨
    (∃ fam : ClmSec8Conclusion.Sec8Family, ∃ reg ∈ cert.regions fam,
      d ∈ sec8CountRegionSet V fam reg) := by
  by_cases htail : totalExcess d (9 / 100) ≤ 145 / 1000
  · obtain ⟨box, hbox, hin⟩ := hV3.2.1 d hd.1 hd.2 hdM htail
    exact Or.inl ⟨box, List.mem_append_left _ hbox, hin⟩
  · have hgt : (145 / 1000 : ℝ) ≤ totalExcess d (9 / 100) := le_of_not_ge htail
    by_cases hpsi : ClmSec8Conclusion.psiFn d (9 / 100) ≤ 28 / 100
    · obtain ⟨box, hbox, hin⟩ := hV3.2.2.1 d hd.1 hd.2 hdM hgt hpsi
      exact Or.inl ⟨box, List.mem_append_right _ hbox, hin⟩
    · have hpsi' : (28 / 100 : ℝ) ≤ psi d (9 / 100) := le_of_not_ge hpsi
      have hdM' : ∀ j, d j ≤ sec7M := fun j => capM_eq ▸ hdM j
      obtain ⟨hHb, hsmall_imp⟩ := h_bs d hd hpsi' hdM'
      by_cases hn0 : (6 : ℝ) ≤ layerN0 bankTriple d
      · have hthr := layerH_isLayerThreshold h_adapt bankTriple
          (famTriple_valid .bank) (famTriple_g_mul_M_lt .bank) ⟨hd, hdM'⟩
        obtain ⟨reg, hreg, hcov⟩ :=
          hV4.2.1 d (layerH bankTriple d) hd.1 hd.2 hdM hthr.1 hthr.2 hHb hn0
        exact Or.inr ⟨.bank, reg, hreg, ⟨hd, hdM'⟩, hHb, hcov⟩
      · obtain ⟨h1, h2, h3, hn0s⟩ := hsmall_imp (le_of_not_ge hn0)
        have hHs : (9 / 100 : ℝ) ≤ layerH smallTriple d := by linarith
        have hthr := layerH_isLayerThreshold h_adapt smallTriple
          (famTriple_valid .small) (famTriple_g_mul_M_lt .small) ⟨hd, hdM'⟩
        obtain ⟨reg, hreg, hcov⟩ :=
          hV4.2.2.1 d (layerH smallTriple d) hd.1 hd.2 hdM hthr.1 hthr.2 hHs hn0s
        exact Or.inr ⟨.small, reg, hreg, ⟨hd, hdM'⟩, hHs, hcov⟩

private lemma countRegion_set_vertex_ok.{u}
    (h_lem_8_2 : S_lem_8_2.{0}) (h_pa : S_clm_price_averaging.{0})
    (h_lem_7_1 : S_lem_7_1.{0}) (h_lem_8_1 : S_lem_8_1.{0})
    (h_rstar : S_clm_rstar_majorizes.{0}) (h_adapt : S_clm_adaptive_layer_props.{0})
    (h_maj : S_clm_special_lists_majorize) (h41 : S_clm_4_1.{u})
    {ct : ClmSec8Conclusion.CostTable}
    {tailBoxes bridgeBoxes : List ClmSec8Conclusion.FixedBox}
    {cert : ClmSec8Conclusion.CountCert}
    (hV1 : ClmSec8Conclusion.V1 ct) (hV2 : ClmSec8Conclusion.V2 ct)
    (hV4 : ClmSec8Conclusion.V4 cert) (hV5 : ClmSec8Conclusion.V5 ct tailBoxes bridgeBoxes cert)
    (fam : ClmSec8Conclusion.Sec8Family)
    {reg : ClmSec8Conclusion.CountRegion} (hreg_mem : reg ∈ cert.regions fam)
    {V : Type} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hmem : d ∈ sec8CountRegionSet V fam reg)
    {i : V} (hi : 0 < d i) :
    let tr := famTriple fam
    let B := ClmSec8Conclusion.countRegionPrice fam reg
      (layerH tr d) (layerU tr d) (layerV tr d) (d i)
    ClmSec8Conclusion.deltaConst * d i ≤ B ∧
    B ≤ d i / ClmSec8Conclusion.capM ∧
    (ClmSec8Conclusion.bridgeRatio (d i) * d i < B →
      ClmSec8Conclusion.MeshTestPasses ct (ClmSec8Conclusion.profileProb d) (some i)
        (fun π => smoothedControl (d i)
          (predecessorMass (ClmSec8Conclusion.profileProb d) π.precedes (some i))
          (ClmSec8Conclusion.smoothingEta (d i)))
        B (1 - B) 1) := by
  rcases hmem with ⟨hdS, hH9, hcov⟩
  have hthr := layerH_isLayerThreshold h_adapt (famTriple fam)
    (famTriple_valid fam) (famTriple_g_mul_M_lt fam) hdS
  have hdM : ∀ j, d j ≤ ClmSec8Conclusion.capM := fun j => capM_eq.symm ▸ hdS.2 j
  have hroot : totalExcess d (layerH (famTriple fam) d) +
      fam.nu * totalExcess d (fam.g * layerH (famTriple fam) d) = fam.wbar := by
    simpa [famTriple_g, famTriple_nu, famTriple_wbar] using hthr.2
  have hcov' : ClmSec8Conclusion.CountRegion.Covers reg d (layerH (famTriple fam) d)
      ((1 - totalExcess d (fam.g * layerH (famTriple fam) d)) /
        (fam.g * layerH (famTriple fam) d))
      ((totalExcess d (fam.g * layerH (famTriple fam) d) -
        totalExcess d (layerH (famTriple fam) d)) /
        ((1 - fam.g) * layerH (famTriple fam) d)) := by
    simpa [layerN0, layerN1, layerU, layerV, layerLowerH, famTriple_g] using hcov
  have hres := countRegion_vertex_ok h_lem_8_2 h_pa h_lem_7_1 h_lem_8_1 h_rstar h_adapt h_maj h41
    hV1 hV2 hV4 hV5 fam hreg_mem hdS.1 hdM hthr.1 hH9 hroot hcov' hi
  simpa [layerU, layerV, layerLowerH, famTriple_g] using hres

theorem part2_proof.{u}
    (h_lem_8_2 : S_lem_8_2.{0}) (h_pa : S_clm_price_averaging.{0})
    (h_lem_7_1 : S_lem_7_1.{0}) (h_lem_8_1 : S_lem_8_1.{0})
    (h_rstar : S_clm_rstar_majorizes.{0}) (h_adapt : S_clm_adaptive_layer_props.{0})
    (h_bs : S_clm_bank_small_ranges.{0}) (h_maj : S_clm_special_lists_majorize)
    (h41 : S_clm_4_1.{u}) :
    ∀ (ct : ClmSec8Conclusion.CostTable)
      (tailBoxes bridgeBoxes : List ClmSec8Conclusion.FixedBox)
      (cert : ClmSec8Conclusion.CountCert),
    ClmSec8Conclusion.V1 ct →
    ClmSec8Conclusion.V2 ct →
    ClmSec8Conclusion.V3 tailBoxes bridgeBoxes →
    ClmSec8Conclusion.V4 cert →
    ClmSec8Conclusion.V5 ct tailBoxes bridgeBoxes cert →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (d : V → ℝ),
      (∀ j, 0 ≤ d j) → (∑ j, d j = 1) → (∀ j, d j ≤ ClmSec8Conclusion.capM) →
      ∃ B : V → ℝ,
        (∀ i : V, d i = 0 → B i = 0) ∧
        (∀ i : V, 0 < d i →
          ClmSec8Conclusion.deltaConst * d i ≤ B i ∧
          B i ≤ d i / ClmSec8Conclusion.capM ∧
          (ClmSec8Conclusion.bridgeRatio (d i) * d i < B i →
            ClmSec8Conclusion.MeshTestPasses ct (ClmSec8Conclusion.profileProb d) (some i)
              (fun π => smoothedControl (d i)
                (predecessorMass (ClmSec8Conclusion.profileProb d) π.precedes (some i))
                (ClmSec8Conclusion.smoothingEta (d i)))
              (B i) (1 - B i) 1)) ∧
        1 ≤ ∑ i : V, B i := by
  intro ct tailBoxes bridgeBoxes cert hV1 hV2 hV3 hV4 hV5 V _ _ d hd_nn hd_sum hdM
  have hd : d ∈ stdSimplex ℝ V := ⟨hd_nn, hd_sum⟩
  rcases cover_small h_adapt h_bs hV3 hV4 hd hdM with ⟨box, hbox, hin⟩ | ⟨fam, reg, hreg, hmem⟩
  · refine ⟨fun i => ClmSec8Conclusion.fixedBoxPrice box (d i), ?_, ?_, ?_⟩
    · intro i hi0; dsimp only; rw [hi0]; exact fixedBoxPrice_zero (hV3.1 box hbox)
    · intro i hi
      obtain ⟨h1, h2, h3⟩ := fixedBox_vertex_ok h_lem_7_1 h41 hV1 hV3 hV5 hbox hd hdM hin hi
      exact ⟨h1, h2, fun _ => h3⟩
    · exact fixedBox_sum_ge_one (hV3.1 box hbox) hd_sum hin
  · let tr := famTriple fam
    refine ⟨fun i => ClmSec8Conclusion.countRegionPrice fam reg
        (layerH tr d) (layerU tr d) (layerV tr d) (d i), ?_, ?_, ?_⟩
    · intro i hi0
      have hH0 : 0 < layerH tr d :=
        (layerH_isLayerThreshold h_adapt tr (famTriple_valid fam)
          (famTriple_g_mul_M_lt fam) hmem.1).1
      dsimp only; rw [hi0]; exact countRegionPrice_zero fam reg hH0 _ _
    · intro i hi
      exact countRegion_set_vertex_ok h_lem_8_2 h_pa h_lem_7_1 h_lem_8_1 h_rstar h_adapt h_maj h41
        hV1 hV2 hV4 hV5 fam hreg hmem hi
    · have hs := countRegion_sum_ge_one fam reg hd_sum (layerH tr d)
      simpa [layerU, layerV, layerLowerH, tr, famTriple_g] using hs

/-! ### 8. Section 7.4 feasibility, finite-rules selection, and Part 3 -/

private lemma lem_7_1_b_of_rivalProfile
    (h_lem_7_1 : S_lem_7_1.{0})
    {T : UL.CostTable} (hT : T.Valid)
    {V : Type} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) {i : V} (hi : 0 < d i)
    (rStar rPos : List ℝ)
    (hrPos : rPos = (open Classical in rStar.filter (fun x => decide (0 < x))))
    (hrList : IsRivalList (1 - d i) (rStar : Multiset ℝ))
    (hmaj : ∀ {m : ℕ} (a : Fin m → ℝ), (List.ofFn a : Multiset ℝ) = rivalList d i →
      Majorizes (fun k : Fin rStar.length => rStar[k]) a)
    (tests : Set (ℝ × ℝ × ℝ))
    (htests : ∀ p ∈ tests, ValidBenchmarkCoeffs p.1 p.2.1 ∧ IsRelevanceBit p.2.2)
    (fZ : ℝ → ℝ → ℝ)
    (hZc :
      let dP := rivalProfile (d i) rPos rPos.length
      ∀ π : PermanentOrder (Option (Fin rPos.length)),
        IsControl (d i) (predecessorMass dP π.precedes none)
          (fZ (predecessorMass dP π.precedes none)))
    (hZp :
      let dP := rivalProfile (d i) rPos rPos.length
      ∀ p ∈ tests,
        meshTestPasses T (none : Option (Fin rPos.length)) dP
          (fun π => fZ (predecessorMass dP π.precedes none)) p.1 p.2.1 p.2.2) :
    ∃ Z : PermanentOrder V → ℝ → ℝ,
      (∀ π : PermanentOrder V, IsControl (d i) (predecessorMass d π.precedes i) (Z π)) ∧
      ∀ p ∈ tests, meshTestPasses T i d Z p.1 p.2.1 p.2.2 := by
  have hB := (h_lem_7_1 T hT d hd i hi rStar hrList hmaj).2
  subst hrPos
  dsimp only at hZc hZp
  have hd_eq := rivalProfile_eq_of_length (d i)
    (open Classical in rStar.filter (fun x => decide (0 < x)))
  rw [hd_eq] at hZc hZp
  obtain ⟨_, _, _, hZ'c, hZ'p⟩ := hB tests htests _ hZc hZp
  exact ⟨_, hZ'c, hZ'p⟩

private lemma four_tests_valid {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∀ p ∈ ({p : ℝ × ℝ × ℝ | p.1 = b ∧ p.2.1 ∈ ({0, 1 - b} : Set ℝ) ∧
        p.2.2 ∈ ({0, 1} : Set ℝ)}),
      ValidBenchmarkCoeffs p.1 p.2.1 ∧ IsRelevanceBit p.2.2 := by
  rintro ⟨b', s', σ'⟩ ⟨rfl, hs', hσ'⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs' hσ'
  refine ⟨?_, hσ'⟩
  rcases hs' with rfl | rfl
  · exact ⟨hb0, hb1, le_rfl, by linarith⟩
  · exact ⟨hb0, hb1, by linarith, le_rfl⟩

private lemma delta_feasible.{u}
    (h_lem_7_1 : S_lem_7_1.{0}) (h_maj : S_clm_special_lists_majorize)
    (h41 : S_clm_4_1.{u})
    {ct : ClmSec8Conclusion.CostTable}
    (hV1 : ClmSec8Conclusion.V1 ct) (hV2 : ClmSec8Conclusion.V2 ct)
    {V : Type} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) {i : V} (hi : 0 < d i) :
    let b := ClmSec8Conclusion.deltaConst * d i
    ∃ Z : PermanentOrder V → ℝ → ℝ,
      (∀ π : PermanentOrder V, IsControl (d i) (predecessorMass d π.precedes i) (Z π)) ∧
      ∀ s ∈ ({0, 1 - b} : Set ℝ), ∀ σ : Fin 2,
        meshTestPasses (toCostTable ct) i d Z b s (σ : ℝ) := by
  intro b
  set t := d i
  have ht1 : t ≤ 1 := by
    have := Finset.single_le_sum (fun j _ => hd.1 j) (Finset.mem_univ i)
    linarith [hd.2]
  have hW : 0 ≤ 1 - t := by linarith
  have hb0 : 0 ≤ b := mul_nonneg (by norm_num [ClmSec8Conclusion.deltaConst]) hi.le
  have hb1 : b ≤ 1 := by dsimp [b, ClmSec8Conclusion.deltaConst]; linarith
  set rPos := ClmSec8Conclusion.posRivals (ClmSec8Conclusion.singleRivalList t)
  set dP := rivalProfile t rPos rPos.length
  have hdP : dP ∈ stdSimplex ℝ (Option (Fin rPos.length)) :=
    rivalProfile_posRivals_simplex hi.le
      (fun w hw => by simp [ClmSec8Conclusion.singleRivalList] at hw; linarith)
      (by simp [ClmSec8Conclusion.singleRivalList])
  have he1 : ∀ s ∈ ({0, 1 - b} : Set ℝ), ∀ σ : Fin 2,
      meshTestPasses (toCostTable ct) (none : Option (Fin rPos.length)) dP
        (fun π => basicControl t (predecessorMass dP π.precedes none)) b s (σ : ℝ) := by
    intro s hs σ
    have hbs : 0 ≤ b + s := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl <;> linarith
    have hp := rivalList_to_meshTestPasses h41 ct (t := t) (η := 0) hi
      (validSmoothingParam_zero t) hbs
      (fun w hw => by simp [ClmSec8Conclusion.singleRivalList] at hw; linarith)
      (by simp [ClmSec8Conclusion.singleRivalList])
      (hV2.1 t hi ht1 s hs σ)
    dsimp only at hp
    simpa only [basicControl, predecessorMass_eq_alg1PredMass] using hp
  let tests : Set (ℝ × ℝ × ℝ) :=
    {p | p.1 = b ∧ p.2.1 ∈ ({0, 1 - b} : Set ℝ) ∧ p.2.2 ∈ ({0, 1} : Set ℝ)}
  obtain ⟨Z, hZc, hZp⟩ := lem_7_1_b_of_rivalProfile h_lem_7_1 (toCostTable_valid hV1) hd hi
    (UL.singleRivalList (1 - t)) rPos rfl (isRivalList_singleRivalList hW)
    ((h_maj (1 - t) hW).1 (rivalList d i) (isRivalList_rivalList hd i))
    tests (four_tests_valid hb0 hb1) (fun x => basicControl t x)
    (fun π => by
      have ⟨hx0, hxt⟩ := predecessorMass_bounds hdP.1 hdP.2 π none
      exact smoothedControl_isControl h41 hi ht1 hx0 hxt (validSmoothingParam_zero t))
    (by
      dsimp only
      rintro ⟨b', s', σ'⟩ ⟨hb', hs', hσ'⟩
      dsimp only at hb' hs' hσ' ⊢
      subst b'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ'
      rcases hσ' with rfl | rfl
      · have h := he1 s' hs' 0; rw [fin2_zero_cast] at h; exact h
      · have h := he1 s' hs' 1; rw [fin2_one_cast] at h; exact h)
  refine ⟨Z, hZc, fun s hs σ => hZp (b, s, (σ : ℝ)) ⟨rfl, hs, ?_⟩⟩
  fin_cases σ <;> simp

private lemma dominant_vertex_feasible.{u, v, w}
    (h_lem_7_1 : S_lem_7_1.{0}) (h_maj : S_clm_special_lists_majorize)
    (h_tc : S_clm_terminal_comparison.{v, w}) (h41 : S_clm_4_1.{u})
    {ct : ClmSec8Conclusion.CostTable}
    (hV1 : ClmSec8Conclusion.V1 ct) (hV2 : ClmSec8Conclusion.V2 ct)
    {V : Type} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) {i : V} (hMi : ClmSec8Conclusion.capM ≤ d i)
    {b : ℝ} (hb : b ∈ Set.Icc (ClmSec8Conclusion.deltaConst * d i) 1) :
    ∃ Z : PermanentOrder V → ℝ → ℝ,
      (∀ π : PermanentOrder V, IsControl (d i) (predecessorMass d π.precedes i) (Z π)) ∧
      ∀ s ∈ ({0, 1 - b} : Set ℝ), ∀ σ : Fin 2,
        meshTestPasses (toCostTable ct) i d Z b s (σ : ℝ) := by
  set t := d i
  have hT := toCostTable_valid hV1
  have hi : 0 < t := lt_of_lt_of_le capM_pos hMi
  have ht1 : t ≤ 1 := by
    have := Finset.single_le_sum (fun j _ => hd.1 j) (Finset.mem_univ i)
    linarith [hd.2]
  have hW : 0 ≤ 1 - t := by linarith
  set b0 := ClmSec8Conclusion.deltaConst * t
  have hb0_nn : 0 ≤ b0 := mul_nonneg (by norm_num [ClmSec8Conclusion.deltaConst]) hi.le
  have hb0_lt1 : b0 < 1 := by dsimp [b0, ClmSec8Conclusion.deltaConst]; linarith
  have hb_nn : 0 ≤ b := hb0_nn.trans hb.1
  set rPos := ClmSec8Conclusion.posRivals (ClmSec8Conclusion.singleRivalList t)
  set dP := rivalProfile t rPos rPos.length
  have hdP : dP ∈ stdSimplex ℝ (Option (Fin rPos.length)) :=
    rivalProfile_posRivals_simplex hi.le
      (fun x hx => by simp [ClmSec8Conclusion.singleRivalList] at hx; linarith)
      (by simp [ClmSec8Conclusion.singleRivalList])
  let Z0 : PermanentOrder (Option (Fin rPos.length)) → ℝ → ℝ :=
    fun π => basicControl t (predecessorMass dP π.precedes none)
  have he1 : ∀ s ∈ ({0, 1 - b0} : Set ℝ), ∀ σ : Fin 2,
      meshTestPasses (toCostTable ct) (none : Option (Fin rPos.length)) dP Z0 b0 s (σ : ℝ) := by
    intro s hs σ
    have hbs : 0 ≤ b0 + s := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl <;> linarith
    have hp := rivalList_to_meshTestPasses h41 ct (t := t) (η := 0) hi
      (validSmoothingParam_zero t) hbs
      (fun x hx => by simp [ClmSec8Conclusion.singleRivalList] at hx; linarith)
      (by simp [ClmSec8Conclusion.singleRivalList])
      (hV2.1 t hi ht1 s hs σ)
    dsimp only at hp
    simpa only [Z0, basicControl, predecessorMass_eq_alg1PredMass] using hp
  have h1_le_tM : (1 : ℝ) ≤ t / sec7M := (one_le_div sec7M_pos).mpr (capM_eq ▸ hMi)
  have hR : ∀ σ : Fin 2,
      meshTestPasses (toCostTable ct) (none : Option (Fin rPos.length)) dP Z0 1 0 (σ : ℝ) := by
    intro σ
    fin_cases σ
    · change meshTestPasses (toCostTable ct) none dP Z0 1 0 ((0 : ℕ) : ℝ)
      rw [Nat.cast_zero]
      exact ul_meshTest_unmarked_terminal hT none dP Z0 zero_le_one
    · change meshTestPasses (toCostTable ct) none dP Z0 1 0 ((1 : ℕ) : ℝ)
      rw [Nat.cast_one]
      exact terminal_comparison_smoothed h_tc hT (v2_dM_pass h41 hV2) hi ht1 zero_le_one
        (le_min le_rfl h1_le_tM) hdP (i := none) rfl (validSmoothingParam_zero t)
  have hpass_b : ∀ s ∈ ({0, 1 - b} : Set ℝ), ∀ σ : Fin 2,
      meshTestPasses (toCostTable ct) (none : Option (Fin rPos.length)) dP Z0 b s (σ : ℝ) := by
    intro s hs σ
    have hden : 0 < 1 - b0 := by linarith
    let l : ℝ := (1 - b) / (1 - b0)
    have hl0 : 0 ≤ l := div_nonneg (by linarith [hb.2]) hden.le
    have hl1 : l ≤ 1 := (div_le_one hden).mpr (by linarith [hb.1])
    have hbeq : l * b0 + (1 - l) * 1 = b := by dsimp [l]; field_simp [hden.ne']; ring
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl
    · have h := ul_meshTest_affine hl0 hl1 (he1 0 (by simp) σ) (hR σ)
      rw [hbeq, mul_zero, mul_zero, add_zero] at h
      exact h
    · have h := ul_meshTest_affine hl0 hl1 (he1 (1 - b0) (by simp) σ) (hR σ)
      have hseq : l * (1 - b0) + (1 - l) * 0 = 1 - b := by
        dsimp [l]; rw [div_mul_cancel₀ _ hden.ne', mul_zero, add_zero]
      rwa [hbeq, hseq] at h
  let tests : Set (ℝ × ℝ × ℝ) :=
    {p | p.1 = b ∧ p.2.1 ∈ ({0, 1 - b} : Set ℝ) ∧ p.2.2 ∈ ({0, 1} : Set ℝ)}
  obtain ⟨Z, hZc, hZp⟩ := lem_7_1_b_of_rivalProfile h_lem_7_1 hT hd hi
    (UL.singleRivalList (1 - t)) rPos rfl (isRivalList_singleRivalList hW)
    ((h_maj (1 - t) hW).1 (rivalList d i) (isRivalList_rivalList hd i))
    tests (four_tests_valid hb_nn hb.2) (fun x => basicControl t x)
    (fun π => by
      have ⟨hx0, hxt⟩ := predecessorMass_bounds hdP.1 hdP.2 π none
      exact smoothedControl_isControl h41 hi ht1 hx0 hxt (validSmoothingParam_zero t))
    (by
      dsimp only
      rintro ⟨b', s', σ'⟩ ⟨hb', hs', hσ'⟩
      dsimp only at hb' hs' hσ' ⊢
      subst b'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ'
      rcases hσ' with rfl | rfl
      · have h := hpass_b s' hs' 0; rw [fin2_zero_cast] at h; exact h
      · have h := hpass_b s' hs' 1; rw [fin2_one_cast] at h; exact h)
  refine ⟨Z, hZc, fun s hs σ => hZp (b, s, (σ : ℝ)) ⟨rfl, hs, ?_⟩⟩
  fin_cases σ <;> simp

private lemma small_vertex_feasible.{u, v, w}
    (h_lem_7_1 : S_lem_7_1.{0}) (h_maj : S_clm_special_lists_majorize)
    (h_tc : S_clm_terminal_comparison.{v, w}) (h41 : S_clm_4_1.{u})
    {ct : ClmSec8Conclusion.CostTable}
    (hV1 : ClmSec8Conclusion.V1 ct) (hV2 : ClmSec8Conclusion.V2 ct)
    {V : Type} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) (hdM : ∀ j, d j ≤ ClmSec8Conclusion.capM)
    {i : V} (hi : 0 < d i)
    {Bi b : ℝ} (hBi_hi : Bi ≤ d i / ClmSec8Conclusion.capM)
    (hBi_mk : ClmSec8Conclusion.bridgeRatio (d i) * d i < Bi →
      ClmSec8Conclusion.MeshTestPasses ct (ClmSec8Conclusion.profileProb d) (some i)
        (fun π => smoothedControl (d i)
          (predecessorMass (ClmSec8Conclusion.profileProb d) π.precedes (some i))
          (ClmSec8Conclusion.smoothingEta (d i)))
        Bi (1 - Bi) 1)
    (hb : b ∈ Set.Icc (ClmSec8Conclusion.deltaConst * d i) Bi) :
    ∃ Z : PermanentOrder V → ℝ → ℝ,
      (∀ π : PermanentOrder V, IsControl (d i) (predecessorMass d π.precedes i) (Z π)) ∧
      ∀ s ∈ ({0, 1 - b} : Set ℝ), ∀ σ : Fin 2,
        meshTestPasses (toCostTable ct) i d Z b s (σ : ℝ) := by
  set t := d i
  have hT := toCostTable_valid hV1
  have hdM_pass := v2_dM_pass h41 hV2
  have htM : t ≤ ClmSec8Conclusion.capM := hdM i
  have ht1 : t ≤ 1 := by unfold ClmSec8Conclusion.capM at htM; linarith
  have hW : 0 ≤ 1 - t := by linarith
  have hδt_nn : 0 ≤ ClmSec8Conclusion.deltaConst * t :=
    mul_nonneg (by norm_num [ClmSec8Conclusion.deltaConst]) hi.le
  have hδt_le1 : ClmSec8Conclusion.deltaConst * t ≤ 1 := by
    unfold ClmSec8Conclusion.deltaConst; linarith
  have hb_nn : 0 ≤ b := hδt_nn.trans hb.1
  have hb_le_tM : b ≤ t / sec7M := capM_eq ▸ (hb.2.trans hBi_hi)
  have hb_le1 : b ≤ 1 := hb_le_tM.trans ((div_le_one sec7M_pos).mpr (capM_eq ▸ htM))
  have hb_le_min : b ≤ min 1 (t / sec7M) := le_min hb_le1 hb_le_tM
  rcases le_or_gt b (ClmSec8Conclusion.bridgeRatio t * t) with hb_le_κ | hκ_lt_b
  · have hr0 := isRivalList_rZeroList hW
    set r0Pos := ClmSec8Conclusion.posRivals (ClmSec8Conclusion.rZeroList t)
    set d0 := rivalProfile t r0Pos r0Pos.length
    have hr0_nn : ∀ x ∈ ClmSec8Conclusion.rZeroList t, 0 ≤ x :=
      fun x hx => hr0.1 x (by simpa [sec8_rZeroList_eq] using hx)
    have hr0_sum : (ClmSec8Conclusion.rZeroList t).sum = 1 - t := by
      simpa [sec8_rZeroList_eq] using hr0.2
    have hd0 : d0 ∈ stdSimplex ℝ (Option (Fin r0Pos.length)) :=
      rivalProfile_posRivals_simplex hi.le hr0_nn hr0_sum
    let Z0 : PermanentOrder (Option (Fin r0Pos.length)) → ℝ → ℝ :=
      fun π => basicControl t (predecessorMass d0 π.precedes none)
    have h0_unm_term : meshTestPasses (toCostTable ct) (none : Option (Fin r0Pos.length))
        d0 Z0 b 0 0 :=
      ul_meshTest_unmarked_terminal hT none d0 Z0 hb_nn
    have h0_mk_term : meshTestPasses (toCostTable ct) (none : Option (Fin r0Pos.length))
        d0 Z0 b 0 1 :=
      terminal_comparison_smoothed h_tc hT hdM_pass hi ht1 hb_nn hb_le_min hd0 (i := none) rfl
        (validSmoothingParam_zero t)
    have he2_unm : meshTestPasses (toCostTable ct) (none : Option (Fin r0Pos.length))
        d0 Z0 (ClmSec8Conclusion.deltaConst * t) (1 - ClmSec8Conclusion.deltaConst * t) 0 := by
      have hp := rivalList_to_meshTestPasses h41 ct (t := t) (η := 0) hi
        (validSmoothingParam_zero t) (by linarith) hr0_nn hr0_sum (hV2.2.2.1 t hi htM).1
      dsimp only at hp
      simpa only [Z0, basicControl, predecessorMass_eq_alg1PredMass, fin2_zero_cast] using hp
    have h0_unm_cont : meshTestPasses (toCostTable ct) (none : Option (Fin r0Pos.length))
        d0 Z0 b (1 - b) 0 :=
      ul_meshTest_unmarked_cont_mono hT hb.1 hb_le1 he2_unm
    have he2_mk : meshTestPasses (toCostTable ct) (none : Option (Fin r0Pos.length))
        d0 Z0 (ClmSec8Conclusion.bridgeRatio t * t) (1 - ClmSec8Conclusion.bridgeRatio t * t) 1 := by
      have hp := rivalList_to_meshTestPasses h41 ct (t := t) (η := 0) hi
        (validSmoothingParam_zero t) (by linarith) hr0_nn hr0_sum (v2_bridge_at hV2 hi htM)
      dsimp only at hp
      simpa only [Z0, basicControl, predecessorMass_eq_alg1PredMass, fin2_one_cast] using hp
    have h0_mk_δ : meshTestPasses (toCostTable ct) (none : Option (Fin r0Pos.length))
        d0 Z0 (ClmSec8Conclusion.deltaConst * t) (1 - ClmSec8Conclusion.deltaConst * t) 1 := by
      have he1 := rivalList_to_meshTestPasses h41 ct (t := t) (η := 0) hi
        (validSmoothingParam_zero t) (by linarith)
        (fun x hx => by simp [ClmSec8Conclusion.singleRivalList] at hx; linarith)
        (by simp [ClmSec8Conclusion.singleRivalList])
        (hV2.1 t hi ht1 (1 - ClmSec8Conclusion.deltaConst * t) (by simp) 1)
      dsimp only at he1
      rw [fin2_one_cast] at he1
      exact lem_7_1_a_of_rivalProfile h_lem_7_1 hT hd0 (i := none) hi
        (UL.singleRivalList (1 - t))
        (ClmSec8Conclusion.posRivals (ClmSec8Conclusion.singleRivalList t))
        rfl (isRivalList_singleRivalList hW)
        ((h_maj (1 - t) hW).1 (rivalList d0 none) (isRivalList_rivalList hd0 none))
        (validSmoothingParam_zero t) ⟨hδt_nn, hδt_le1, by linarith, le_rfl⟩ he1
    have h0_mk_cont := ul_meshTest_cont_interp hb.1 hb_le_κ h0_mk_δ he2_mk
    have hmaj0 : ∀ {m : ℕ} (a : Fin m → ℝ), (List.ofFn a : Multiset ℝ) = rivalList d i →
        Majorizes (fun k : Fin (UL.rZeroList (1 - t)).length => (UL.rZeroList (1 - t))[k]) a := by
      refine (h_maj (1 - t) hW).2 (rivalList d i) (isRivalList_rivalList hd i) ?_
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨j, _, rfl⟩
      exact capM_eq ▸ hdM j
    let tests : Set (ℝ × ℝ × ℝ) :=
      {p | p.1 = b ∧ p.2.1 ∈ ({0, 1 - b} : Set ℝ) ∧ p.2.2 ∈ ({0, 1} : Set ℝ)}
    obtain ⟨Z, hZc, hZp⟩ := lem_7_1_b_of_rivalProfile h_lem_7_1 hT hd hi
      (UL.rZeroList (1 - t)) r0Pos (by dsimp [r0Pos]; rw [sec8_rZeroList_eq]; rfl)
      hr0 hmaj0 tests (four_tests_valid hb_nn hb_le1) (fun x => basicControl t x)
      (fun π => by
        have ⟨hx0, hxt⟩ := predecessorMass_bounds hd0.1 hd0.2 π none
        exact smoothedControl_isControl h41 hi ht1 hx0 hxt (validSmoothingParam_zero t))
      (by
        dsimp only
        rintro ⟨b', s', σ'⟩ ⟨hb', hs', hσ'⟩
        dsimp only at hb' hs' hσ' ⊢
        subst b'
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs' hσ'
        rcases hs' with rfl | rfl <;> rcases hσ' with rfl | rfl
        · exact h0_unm_term
        · exact h0_mk_term
        · exact h0_unm_cont
        · exact h0_mk_cont)
    refine ⟨Z, hZc, fun s hs σ => hZp (b, s, (σ : ℝ)) ⟨rfl, hs, ?_⟩⟩
    fin_cases σ <;> simp
  · have hη := validSmoothingParam_smoothingEta hi.le
    let Zη : PermanentOrder V → ℝ → ℝ :=
      fun π => smoothedControl t (predecessorMass d π.precedes i) (ClmSec8Conclusion.smoothingEta t)
    have hZc : ∀ π : PermanentOrder V, IsControl t (predecessorMass d π.precedes i) (Zη π) := by
      intro π
      have ⟨hx0, hxt⟩ := predecessorMass_bounds hd.1 hd.2 π i
      exact smoothedControl_isControl h41 hi ht1 hx0 hxt hη
    have h_unm_term := ul_meshTest_unmarked_terminal hT i d Zη hb_nn
    have h_mk_term := terminal_comparison_smoothed h_tc hT hdM_pass hi ht1
      hb_nn hb_le_min hd (i := i) rfl hη
    have he3_ul : meshTestPasses (toCostTable ct) i d Zη
        (ClmSec8Conclusion.bridgeRatio t * t) (1 - ClmSec8Conclusion.bridgeRatio t * t) 0 := by
      have h := (meshTestPasses_profile_smoothed_iff h41 ct hd hi hη
        (ClmSec8Conclusion.bridgeRatio t * t) (1 - ClmSec8Conclusion.bridgeRatio t * t)
        0 (by linarith)).mpr (v2_e3_at hV2 hd hdM hi)
      rwa [fin2_zero_cast] at h
    have h_unm_cont := ul_meshTest_unmarked_cont_mono hT hκ_lt_b.le hb_le1 he3_ul
    have h_mk_κ : meshTestPasses (toCostTable ct) i d Zη
        (ClmSec8Conclusion.bridgeRatio t * t) (1 - ClmSec8Conclusion.bridgeRatio t * t) 1 :=
      rZero_bridge_transfer_ul h_lem_7_1 h_maj h41 hV1 hd hdM hi (v2_bridge_at hV2 hi htM)
    have h_mk_Bi : meshTestPasses (toCostTable ct) i d Zη Bi (1 - Bi) 1 := by
      have h := (meshTestPasses_profile_smoothed_iff h41 ct hd hi hη Bi (1 - Bi)
        1 (by linarith)).mpr (hBi_mk (hκ_lt_b.trans_le hb.2))
      rwa [fin2_one_cast] at h
    have h_mk_cont := ul_meshTest_cont_interp hκ_lt_b.le hb.2 h_mk_κ h_mk_Bi
    refine ⟨Zη, hZc, fun s hs σ => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl <;> fin_cases σ
    · change meshTestPasses (toCostTable ct) i d Zη b 0 ((0 : ℕ) : ℝ)
      rw [Nat.cast_zero]; exact h_unm_term
    · change meshTestPasses (toCostTable ct) i d Zη b 0 ((1 : ℕ) : ℝ)
      rw [Nat.cast_one]; exact h_mk_term
    · change meshTestPasses (toCostTable ct) i d Zη b (1 - b) ((0 : ℕ) : ℝ)
      rw [Nat.cast_zero]; exact h_unm_cont
    · change meshTestPasses (toCostTable ct) i d Zη b (1 - b) ((1 : ℕ) : ℝ)
      rw [Nat.cast_one]; exact h_mk_cont

lemma lower_lem_7_2.{u} (h : S_lem_7_2.{u}) : S_lem_7_2.{0} := by
  intro ι _ hne δ M hδ₀ hδ₁ hM u hu_lo hu_hi hu_sum hClosed p hp
  let e : ι ≃ ULift.{u} ι := Equiv.ulift.symm
  haveI : Nonempty (ULift.{u} ι) := ⟨e hne.some⟩
  have hmem_to : ∀ d' : ULift.{u} ι → ℝ, d' ∈ stdSimplex ℝ (ULift.{u} ι) →
      (fun i => d' (e i)) ∈ stdSimplex ℝ ι := fun d' hd' =>
    ⟨fun i => hd'.1 (e i), (Equiv.sum_comp e d').trans hd'.2⟩
  have hmem_of : ∀ d : ι → ℝ, d ∈ stdSimplex ℝ ι →
      (fun i' => d (e.symm i')) ∈ stdSimplex ℝ (ULift.{u} ι) := fun d hd =>
    ⟨fun i' => hd.1 (e.symm i'), (Equiv.sum_comp e.symm d).trans hd.2⟩
  let u' : (ULift.{u} ι → ℝ) → ULift.{u} ι → ℝ := fun d' i' => u (fun i => d' (e i)) (e.symm i')
  let mapS : stdSimplex ℝ (ULift.{u} ι) → stdSimplex ℝ ι :=
    fun q' => ⟨fun i => (q' : ULift.{u} ι → ℝ) (e i), hmem_to q' q'.2⟩
  have hmap_cont : Continuous mapS := by
    have hval : Continuous (Subtype.val : stdSimplex ℝ (ULift.{u} ι) → (ULift.{u} ι → ℝ)) :=
      continuous_subtype_val
    have hf : Continuous (fun q' : stdSimplex ℝ (ULift.{u} ι) =>
        fun i : ι => q'.1 (e i)) :=
      continuous_pi fun i => (continuous_apply (e i)).comp hval
    dsimp only [mapS]
    exact Continuous.subtype_mk hf (fun q' : stdSimplex ℝ (ULift.{u} ι) => hmem_to q'.1 q'.2)
  have hClosed' : IsClosed {r : stdSimplex ℝ (ULift.{u} ι) × stdSimplex ℝ (ULift.{u} ι) |
      ∀ i', δ * (r.1 : ULift.{u} ι → ℝ) i' ≤ (r.2 : ULift.{u} ι → ℝ) i' ∧
        (r.2 : ULift.{u} ι → ℝ) i' ≤ u' (r.1 : ULift.{u} ι → ℝ) i'} := by
    have hpre := hClosed.preimage
      ((hmap_cont.comp continuous_fst).prodMk (hmap_cont.comp continuous_snd))
    convert hpre using 1
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_preimage, mapS, u']
    constructor
    · intro hr i; simpa [e] using hr (e i)
    · intro hr i'; simpa [e] using hr (e.symm i')
  obtain ⟨d', hd', hdp'⟩ := h δ M hδ₀ hδ₁ hM u'
    (fun d' hd' i' => by simpa [u', e] using hu_lo _ (hmem_to d' hd') (e.symm i'))
    (fun d' hd' i' => by simpa [u', e] using hu_hi _ (hmem_to d' hd') (e.symm i'))
    (fun d' hd' => by
      dsimp only [u']
      rw [Equiv.sum_comp e.symm (u (fun j => d' (e j)))]
      exact hu_sum _ (hmem_to d' hd'))
    hClosed' (fun i' => p (e.symm i')) (hmem_of p hp)
  exact ⟨fun i => d' (e i), hmem_to d' hd', fun i => by simpa [u', e] using hdp' (e i)⟩

private lemma finite_rules_select
    (h_lem_7_2 : S_lem_7_2.{0})
    {ι : Type} [Fintype ι] [Nonempty ι]
    {R : Type} [Fintype R]
    (C : R → Set (ι → ℝ))
    (uRule : R → (ι → ℝ) → ι → ℝ)
    (hC_closed : ∀ r : R, IsClosed (C r))
    (hC_cover : stdSimplex ℝ ι ⊆ ⋃ r : R, C r)
    (hu_cont : ∀ r : R, ∀ i : ι, ContinuousOn (fun d => uRule r d i) (C r))
    (hu_bounds : ∀ r : R, ∀ d ∈ C r,
      (∀ i : ι, ClmSec8Conclusion.deltaConst * d i ≤ uRule r d i ∧
        uRule r d i ≤ d i / ClmSec8Conclusion.capM) ∧
      1 ≤ ∑ i : ι, uRule r d i)
    (p : ι → ℝ) (hp : p ∈ stdSimplex ℝ ι) :
    ∃ d ∈ stdSimplex ℝ ι,
      (∀ i : ι, ClmSec8Conclusion.capM * p i ≤ d i) ∧
      (∀ i : ι, ∃ r : R, d ∈ C r ∧
        p i ∈ Set.Icc (ClmSec8Conclusion.deltaConst * d i) (uRule r d i)) := by
  let u : (ι → ℝ) → ι → ℝ := fun d i => sSup {y : ℝ | ∃ r : R, d ∈ C r ∧ y = uRule r d i}
  have hS_fin : ∀ (d : ι → ℝ) (i : ι),
      {y : ℝ | ∃ r : R, d ∈ C r ∧ y = uRule r d i}.Finite := fun d i =>
    (Set.finite_range (fun r : R => uRule r d i)).subset (by rintro y ⟨r, _, rfl⟩; exact ⟨r, rfl⟩)
  have hu_ge : ∀ d i r, d ∈ C r → uRule r d i ≤ u d i := fun d i r hr =>
    le_csSup (hS_fin d i).bddAbove ⟨r, hr, rfl⟩
  have hu_att : ∀ d ∈ stdSimplex ℝ ι, ∀ i : ι, ∃ r : R, d ∈ C r ∧ u d i = uRule r d i := by
    intro d hd i
    obtain ⟨r₀, hr₀⟩ := Set.mem_iUnion.mp (hC_cover hd)
    exact (hS_fin d i).isClosed.csSup_mem ⟨uRule r₀ d i, r₀, hr₀, rfl⟩ (hS_fin d i).bddAbove
  have hu_lo : ∀ d ∈ stdSimplex ℝ ι, ∀ i, ClmSec8Conclusion.deltaConst * d i ≤ u d i := by
    intro d hd i
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hC_cover hd)
    exact ((hu_bounds r d hr).1 i).1.trans (hu_ge d i r hr)
  have hu_hi : ∀ d ∈ stdSimplex ℝ ι, ∀ i, ClmSec8Conclusion.capM * u d i ≤ d i := by
    intro d hd i
    obtain ⟨r, hr, hreq⟩ := hu_att d hd i
    rw [hreq]
    exact (le_div_iff₀' capM_pos).mp ((hu_bounds r d hr).1 i).2
  have hu_sum : ∀ d ∈ stdSimplex ℝ ι, 1 ≤ ∑ i, u d i := by
    intro d hd
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hC_cover hd)
    exact (hu_bounds r d hr).2.trans (Finset.sum_le_sum fun i _ => hu_ge d i r hr)
  have hClosed : IsClosed {dq : stdSimplex ℝ ι × stdSimplex ℝ ι |
      ∀ i : ι, ClmSec8Conclusion.deltaConst * (dq.1 : ι → ℝ) i ≤ (dq.2 : ι → ℝ) i ∧
        (dq.2 : ι → ℝ) i ≤ u (dq.1 : ι → ℝ) i} := by
    have hEq : {dq : stdSimplex ℝ ι × stdSimplex ℝ ι |
        ∀ i : ι, ClmSec8Conclusion.deltaConst * (dq.1 : ι → ℝ) i ≤ (dq.2 : ι → ℝ) i ∧
          (dq.2 : ι → ℝ) i ≤ u (dq.1 : ι → ℝ) i} =
        ⋂ i : ι,
          ({dq : stdSimplex ℝ ι × stdSimplex ℝ ι |
              ClmSec8Conclusion.deltaConst * (dq.1 : ι → ℝ) i ≤ (dq.2 : ι → ℝ) i} ∩
            ⋃ r : R, {dq : stdSimplex ℝ ι × stdSimplex ℝ ι |
              (dq.1 : ι → ℝ) ∈ C r ∧ (dq.2 : ι → ℝ) i ≤ uRule r (dq.1 : ι → ℝ) i}) := by
      ext dq
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_inter_iff, Set.mem_iUnion]
      constructor
      · intro h i
        obtain ⟨r, hr, hreq⟩ := hu_att dq.1 dq.1.2 i
        exact ⟨(h i).1, r, hr, hreq ▸ (h i).2⟩
      · intro h i
        obtain ⟨h1, r, hr, h2⟩ := h i
        exact ⟨h1, h2.trans (hu_ge dq.1 i r hr)⟩
    rw [hEq]
    refine isClosed_iInter fun i => IsClosed.inter ?_ (isClosed_iUnion_of_finite fun r => ?_)
    · exact isClosed_le
        (continuous_const.mul
          ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)))
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
    · let A : Set (stdSimplex ℝ ι × stdSimplex ℝ ι) := {dq | (dq.1 : ι → ℝ) ∈ C r}
      have hA : IsClosed A := (hC_closed r).preimage (continuous_subtype_val.comp continuous_fst)
      have hB : IsClosed {dq : A | (dq.1.2 : ι → ℝ) i ≤ uRule r (dq.1.1 : ι → ℝ) i} :=
        isClosed_le
          ((continuous_apply i).comp
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
          ((hu_cont r i).comp_continuous
            (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
            (fun dq => dq.2))
      have hImg := hA.isClosedEmbedding_subtypeVal.isClosedMap _ hB
      convert hImg using 1
      ext dq
      exact ⟨fun ⟨hx, hle⟩ => ⟨⟨dq, hx⟩, hle, rfl⟩, fun ⟨⟨_, hx⟩, hle, h⟩ => h ▸ ⟨hx, hle⟩⟩
  obtain ⟨d, hd, hdp⟩ := h_lem_7_2 ClmSec8Conclusion.deltaConst ClmSec8Conclusion.capM
    (by norm_num [ClmSec8Conclusion.deltaConst])
    (by norm_num [ClmSec8Conclusion.deltaConst])
    capM_pos u hu_lo hu_hi hu_sum hClosed p hp
  refine ⟨d, hd, fun i => (mul_le_mul_of_nonneg_left (hdp i).2 capM_pos.le).trans (hu_hi d hd i),
    fun i => ?_⟩
  obtain ⟨r, hr, hreq⟩ := hu_att d hd i
  exact ⟨r, hr, (hdp i).1, hreq ▸ (hdp i).2⟩

inductive Sec8Rule (L : Type) (nBox nBank nSmall : ℕ) : Type
  | dom (v₀ : Option L)
  | box (idx : Fin nBox)
  | bank (idx : Fin nBank)
  | small (idx : Fin nSmall)

def Sec8Rule.equivSum (L : Type) (nBox nBank nSmall : ℕ) :
    Sec8Rule L nBox nBank nSmall ≃ Option L ⊕ (Fin nBox ⊕ (Fin nBank ⊕ Fin nSmall)) where
  toFun
    | .dom v₀ => Sum.inl v₀
    | .box idx => Sum.inr (Sum.inl idx)
    | .bank idx => Sum.inr (Sum.inr (Sum.inl idx))
    | .small idx => Sum.inr (Sum.inr (Sum.inr idx))
  invFun
    | Sum.inl v₀ => .dom v₀
    | Sum.inr (Sum.inl idx) => .box idx
    | Sum.inr (Sum.inr (Sum.inl idx)) => .bank idx
    | Sum.inr (Sum.inr (Sum.inr idx)) => .small idx
  left_inv r := by cases r <;> rfl
  right_inv s := by rcases s with _ | (_ | (_ | _)) <;> rfl

instance (L : Type) [Fintype L] (nBox nBank nSmall : ℕ) :
    Fintype (Sec8Rule L nBox nBank nSmall) :=
  Fintype.ofEquiv _ (Sec8Rule.equivSum L nBox nBank nSmall).symm

theorem part3_proof.{u, v, w}
    (h_lem_8_2 : S_lem_8_2.{0}) (h_pa : S_clm_price_averaging.{0})
    (h_lem_7_1 : S_lem_7_1.{0}) (h_lem_7_2 : S_lem_7_2.{0})
    (h_lem_8_1 : S_lem_8_1.{0}) (h_rstar : S_clm_rstar_majorizes.{0})
    (h_adapt : S_clm_adaptive_layer_props.{0}) (h_bs : S_clm_bank_small_ranges.{0})
    (h_maj : S_clm_special_lists_majorize)
    (h_tc : S_clm_terminal_comparison.{v, w}) (h41 : S_clm_4_1.{u}) :
    ∀ (ct : ClmSec8Conclusion.CostTable)
      (tailBoxes bridgeBoxes : List ClmSec8Conclusion.FixedBox)
      (cert : ClmSec8Conclusion.CountCert),
    ClmSec8Conclusion.V1 ct →
    ClmSec8Conclusion.V2 ct →
    ClmSec8Conclusion.V3 tailBoxes bridgeBoxes →
    ClmSec8Conclusion.V4 cert →
    ClmSec8Conclusion.V5 ct tailBoxes bridgeBoxes cert →
    ∀ {L : Type} [Fintype L] [DecidableEq L] (p : Option L → ℝ),
      (∀ v, 0 ≤ p v) → (∑ v, p v = 1) →
      ∃ (d : Option L → ℝ) (Z : Option L → PermanentOrder (Option L) → ℝ → ℝ),
        (∀ v, 0 ≤ d v) ∧ (∑ v, d v = 1) ∧
        (∀ v : Option L, 0 < d v → ∀ π : PermanentOrder (Option L),
          IsControl (d v) (predecessorMass d π.precedes v) (Z v π)) ∧
        ∀ i : L,
          (d (some i) = 0 → p (some i) = 0) ∧
          (0 < d (some i) →
            ∀ s ∈ ({0, 1 - p (some i)} : Set ℝ), ∀ σ : Fin 2,
              ClmSec8Conclusion.MeshTestPasses ct
                (ClmSec8Conclusion.profileProb d) (some (some i))
                (fun π => Z (some i) (ClmSec8Conclusion.forgetPhantom π))
                (p (some i)) s σ) := by
  intro ct tailBoxes bridgeBoxes cert hV1 hV2 hV3 hV4 hV5 L _ _ p hp_nn hp_sum
  let allBoxes := tailBoxes ++ bridgeBoxes
  let R := Sec8Rule L allBoxes.length cert.bankRegions.length cert.smallRegions.length
  let C : R → Set (Option L → ℝ) := fun r => match r with
    | .dom v₀ => {d | d ∈ stdSimplex ℝ (Option L) ∧ ClmSec8Conclusion.capM ≤ d v₀}
    | .box idx => (sec8ToFixedBox allBoxes[idx]).region (Option L)
    | .bank idx => sec8CountRegionSet (Option L) .bank cert.bankRegions[idx]
    | .small idx => sec8CountRegionSet (Option L) .small cert.smallRegions[idx]
  let uRule : R → (Option L → ℝ) → Option L → ℝ := fun r d k => match r with
    | .dom v₀ => if k = v₀ then 1 else ClmSec8Conclusion.deltaConst * d k
    | .box idx => ClmSec8Conclusion.fixedBoxPrice allBoxes[idx] (d k)
    | .bank idx => ClmSec8Conclusion.countRegionPrice .bank cert.bankRegions[idx]
        (layerH bankTriple d) (layerU bankTriple d) (layerV bankTriple d) (d k)
    | .small idx => ClmSec8Conclusion.countRegionPrice .small cert.smallRegions[idx]
        (layerH smallTriple d) (layerU smallTriple d) (layerV smallTriple d) (d k)
  obtain ⟨d, hd, hMp, hsel⟩ := finite_rules_select h_lem_7_2 C uRule
    (fun r => by
      cases r with
      | dom v₀ =>
        exact (isClosed_stdSimplex (Option L)).inter
          (isClosed_le continuous_const (continuous_apply v₀))
      | box idx => exact isClosed_fixedBox_region _ _
      | bank idx => exact isClosed_sec8CountRegionSet _ h_adapt .bank _
      | small idx => exact isClosed_sec8CountRegionSet _ h_adapt .small _)
    (fun d' hd' => by
      rw [Set.mem_iUnion]
      by_cases hdom : ∃ v₀ : Option L, ClmSec8Conclusion.capM ≤ d' v₀
      · rcases hdom with ⟨v₀, hv₀⟩
        exact ⟨.dom v₀, hd', hv₀⟩
      · push_neg at hdom
        rcases cover_small h_adapt h_bs hV3 hV4 hd' (fun j => (hdom j).le) with
          ⟨box, hbox, hin⟩ | ⟨fam, reg, hreg, hmem⟩
        · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hbox
          exact ⟨.box ⟨idx, hidx⟩, mem_sec8ToFixedBox_region hd' (fun j => (hdom j).le) hin⟩
        · cases fam with
          | bank =>
            dsimp only [ClmSec8Conclusion.CountCert.regions] at hreg
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hreg
            exact ⟨.bank ⟨idx, hidx⟩, hmem⟩
          | small =>
            dsimp only [ClmSec8Conclusion.CountCert.regions] at hreg
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hreg
            exact ⟨.small ⟨idx, hidx⟩, hmem⟩)
    (fun r k => by
      cases r with
      | dom v₀ =>
        dsimp only [uRule]
        by_cases hk : k = v₀
        · simp only [hk, ↓reduceIte]; exact continuousOn_const
        · simp only [hk, ↓reduceIte]
          exact continuousOn_const.mul (continuous_apply k).continuousOn
      | box idx =>
        have hcont : Continuous (ClmSec8Conclusion.fixedBoxPrice allBoxes[idx]) := by
          rw [show ClmSec8Conclusion.fixedBoxPrice allBoxes[idx] =
            (sec8ToFixedBox allBoxes[idx]).priceCurve from
            funext fun t => (sec8ToFixedBox_priceCurve_eq _ t).symm]
          exact continuous_fixedBox_priceCurve _
        exact (hcont.comp (continuous_apply k)).continuousOn
      | bank idx => exact continuousOn_sec8CountRegionPrice _ h_adapt .bank _ k
      | small idx => exact continuousOn_sec8CountRegionPrice _ h_adapt .small _ k)
    (fun r d' hd' => by
      cases r with
      | dom v₀ =>
        rcases hd' with ⟨hdS, hv₀⟩
        refine ⟨fun k => ?_, ?_⟩
        · dsimp only [uRule]
          by_cases hk : k = v₀
          · subst hk; simp only [↓reduceIte]
            have hle1 : d' k ≤ 1 := by
              have := Finset.single_le_sum (fun j _ => hdS.1 j) (Finset.mem_univ k)
              linarith [hdS.2]
            exact ⟨by unfold ClmSec8Conclusion.deltaConst; linarith,
              (one_le_div capM_pos).mpr hv₀⟩
          · simp only [hk, ↓reduceIte]
            refine ⟨le_rfl, ?_⟩
            rw [deltaConst_eq, capM_eq]; exact sec7Delta_mul_le_div_sec7M (hdS.1 k)
        · dsimp only [uRule]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀), if_pos rfl]
          have : 0 ≤ ∑ k ∈ Finset.univ.erase v₀,
              (if k = v₀ then (1 : ℝ) else ClmSec8Conclusion.deltaConst * d' k) :=
            Finset.sum_nonneg fun k hk => by
              rw [if_neg (Finset.mem_erase.mp hk).1]
              exact mul_nonneg (by norm_num [ClmSec8Conclusion.deltaConst]) (hdS.1 k)
          linarith
      | box idx =>
        have hbm : allBoxes[idx] ∈ tailBoxes ++ bridgeBoxes := List.getElem_mem idx.isLt
        have hbv := hV3.1 _ hbm
        rcases hd' with ⟨hdS, hdM', h1, h2, h3, h4⟩
        have hdM : ∀ j, d' j ≤ ClmSec8Conclusion.capM := fun j => capM_eq.symm ▸ hdM' j
        have hin : ClmSec8Conclusion.inFixedBox allBoxes[idx] d' := ⟨h1, h2, h3, h4⟩
        refine ⟨fun k => ⟨le_max_left _ _,
          hV3.2.2.2 _ hbm (d' k) (hdS.1 k) (fixedBox_t_le_cap hdM hin k)⟩,
          fixedBox_sum_ge_one hbv hdS.2 hin⟩
      | bank idx =>
        have hrm : cert.bankRegions[idx] ∈ cert.regions .bank := List.getElem_mem idx.isLt
        have hH0 : 0 < layerH bankTriple d' :=
          (layerH_isLayerThreshold h_adapt bankTriple (famTriple_valid .bank)
            (famTriple_g_mul_M_lt .bank) hd'.1).1
        refine ⟨fun k => ?_, ?_⟩
        · rcases eq_or_lt_of_le (hd'.1.1.1 k) with hk0 | hkp
          · dsimp only [uRule]
            rw [← hk0, countRegionPrice_zero .bank _ hH0, mul_zero, zero_div]
            exact ⟨le_rfl, le_rfl⟩
          · have hok := countRegion_set_vertex_ok h_lem_8_2 h_pa h_lem_7_1 h_lem_8_1 h_rstar
              h_adapt h_maj h41 hV1 hV2 hV4 hV5 .bank hrm hd' hkp
            exact ⟨hok.1, hok.2.1⟩
        · have hs := countRegion_sum_ge_one .bank cert.bankRegions[idx] hd'.1.1.2
            (layerH bankTriple d')
          simpa [uRule, layerU, layerV, layerLowerH, bankTriple,
            ClmSec8Conclusion.Sec8Family.g] using hs
      | small idx =>
        have hrm : cert.smallRegions[idx] ∈ cert.regions .small := List.getElem_mem idx.isLt
        have hH0 : 0 < layerH smallTriple d' :=
          (layerH_isLayerThreshold h_adapt smallTriple (famTriple_valid .small)
            (famTriple_g_mul_M_lt .small) hd'.1).1
        refine ⟨fun k => ?_, ?_⟩
        · rcases eq_or_lt_of_le (hd'.1.1.1 k) with hk0 | hkp
          · dsimp only [uRule]
            rw [← hk0, countRegionPrice_zero .small _ hH0, mul_zero, zero_div]
            exact ⟨le_rfl, le_rfl⟩
          · have hok := countRegion_set_vertex_ok h_lem_8_2 h_pa h_lem_7_1 h_lem_8_1 h_rstar
              h_adapt h_maj h41 hV1 hV2 hV4 hV5 .small hrm hd' hkp
            exact ⟨hok.1, hok.2.1⟩
        · have hs := countRegion_sum_ge_one .small cert.smallRegions[idx] hd'.1.1.2
            (layerH smallTriple d')
          simpa [uRule, layerU, layerV, layerLowerH, smallTriple,
            ClmSec8Conclusion.Sec8Family.g] using hs)
    p ⟨hp_nn, hp_sum⟩
  have hZ_each : ∀ v : Option L, ∃ Zv : PermanentOrder (Option L) → ℝ → ℝ,
      0 < d v →
        (∀ π, IsControl (d v) (predecessorMass d π.precedes v) (Zv π)) ∧
        ∀ s ∈ ({0, 1 - p v} : Set ℝ), ∀ σ : Fin 2,
          meshTestPasses (toCostTable ct) v d Zv (p v) s (σ : ℝ) := by
    intro v
    by_cases hv : 0 < d v
    · obtain ⟨r, hr, hpv⟩ := hsel v
      have hex : ∃ Zv : PermanentOrder (Option L) → ℝ → ℝ,
          (∀ π, IsControl (d v) (predecessorMass d π.precedes v) (Zv π)) ∧
          ∀ s ∈ ({0, 1 - p v} : Set ℝ), ∀ σ : Fin 2,
            meshTestPasses (toCostTable ct) v d Zv (p v) s (σ : ℝ) := by
        cases r with
        | dom v₀ =>
          dsimp only [uRule] at hpv
          by_cases hvv : v = v₀
          · subst hvv
            rw [if_pos rfl] at hpv
            exact dominant_vertex_feasible h_lem_7_1 h_maj h_tc h41 hV1 hV2 hd hr.2 hpv
          · rw [if_neg hvv] at hpv
            have hpeq : p v = ClmSec8Conclusion.deltaConst * d v := le_antisymm hpv.2 hpv.1
            rw [hpeq]
            exact delta_feasible h_lem_7_1 h_maj h41 hV1 hV2 hd hv
        | box idx =>
          have hbm : allBoxes[idx] ∈ tailBoxes ++ bridgeBoxes := List.getElem_mem idx.isLt
          rcases hr with ⟨_, hdM', h1, h2, h3, h4⟩
          have hdM : ∀ j, d j ≤ ClmSec8Conclusion.capM := fun j => capM_eq.symm ▸ hdM' j
          have hok := fixedBox_vertex_ok h_lem_7_1 h41 hV1 hV3 hV5 hbm hd hdM ⟨h1, h2, h3, h4⟩ hv
          exact small_vertex_feasible h_lem_7_1 h_maj h_tc h41 hV1 hV2 hd hdM hv
            hok.2.1 (fun _ => hok.2.2) hpv
        | bank idx =>
          have hrm : cert.bankRegions[idx] ∈ cert.regions .bank := List.getElem_mem idx.isLt
          have hdM : ∀ j, d j ≤ ClmSec8Conclusion.capM := fun j => capM_eq.symm ▸ hr.1.2 j
          have hok := countRegion_set_vertex_ok h_lem_8_2 h_pa h_lem_7_1 h_lem_8_1 h_rstar
            h_adapt h_maj h41 hV1 hV2 hV4 hV5 .bank hrm hr hv
          exact small_vertex_feasible h_lem_7_1 h_maj h_tc h41 hV1 hV2 hd hdM hv
            hok.2.1 hok.2.2 hpv
        | small idx =>
          have hrm : cert.smallRegions[idx] ∈ cert.regions .small := List.getElem_mem idx.isLt
          have hdM : ∀ j, d j ≤ ClmSec8Conclusion.capM := fun j => capM_eq.symm ▸ hr.1.2 j
          have hok := countRegion_set_vertex_ok h_lem_8_2 h_pa h_lem_7_1 h_lem_8_1 h_rstar
            h_adapt h_maj h41 hV1 hV2 hV4 hV5 .small hrm hr hv
          exact small_vertex_feasible h_lem_7_1 h_maj h_tc h41 hV1 hV2 hd hdM hv
            hok.2.1 hok.2.2 hpv
      obtain ⟨Zv, hZv⟩ := hex
      exact ⟨Zv, fun _ => hZv⟩
    · exact ⟨fun _ _ => 0, fun h => (hv h).elim⟩
  choose Z hZ using hZ_each
  refine ⟨d, Z, hd.1, hd.2, fun v hv => (hZ v hv).1, fun i => ⟨?_, ?_⟩⟩
  · intro hd0
    have hle := hMp (some i)
    rw [hd0] at hle
    exact le_antisymm (nonpos_of_mul_nonpos_right hle capM_pos) (hp_nn (some i))
  · intro hi s hs σ
    have hbs : 0 ≤ p (some i) + s := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl <;> linarith [hp_nn (some i)]
    exact (meshTestPasses_profile_iff h41 ct hd hi (hZ (some i) hi).1 (p (some i)) s σ hbs).mp
      ((hZ (some i) hi).2 s hs σ)

end UL.Proof_clm_sec8_conclusion_RaceP2

namespace UL

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_sec8_conclusion (h_lem_8_2 : S_lem_8_2) (h_clm_price_averaging : S_clm_price_averaging) (h_clm_v1 : S_clm_v1) (h_clm_v2 : S_clm_v2) (h_clm_v3 : S_clm_v3) (h_clm_v4 : S_clm_v4) (h_clm_v5 : S_clm_v5) (h_lem_7_1 : S_lem_7_1) (h_lem_7_2 : S_lem_7_2) (h_rem_4_3 : S_rem_4_3) (h_rem_5_5 : S_rem_5_5) (h_prop_6_1 : S_prop_6_1) (h_lem_8_1 : S_lem_8_1) (h_clm_rstar_majorizes : S_clm_rstar_majorizes) (h_clm_adaptive_layer_props : S_clm_adaptive_layer_props) (h_clm_bank_small_ranges : S_clm_bank_small_ranges) (h_clm_fixed_box_worst_rival : S_clm_fixed_box_worst_rival) (h_clm_special_lists_majorize : S_clm_special_lists_majorize) (h_clm_terminal_comparison : S_clm_terminal_comparison) (h_clm_4_1 : S_clm_4_1) : S_clm_sec8_conclusion := by
  have h82 : S_lem_8_2.{0} := Proof_prop_6_1_RaceP.lower_lem_8_2 h_lem_8_2
  have hpa : S_clm_price_averaging.{0} :=
    Proof_prop_6_1_RaceP.lower_price_averaging h_clm_price_averaging
  have h71 : S_lem_7_1.{0} := Proof_prop_6_1_RaceP.lower_lem_7_1 h_lem_7_1
  have h72 : S_lem_7_2.{0} := Proof_clm_sec8_conclusion_RaceP2.lower_lem_7_2 h_lem_7_2
  have h81 : S_lem_8_1.{0} := Proof_prop_6_1_RaceP.lower_lem_8_1 h_lem_8_1
  have hrs : S_clm_rstar_majorizes.{0} :=
    Proof_prop_6_1_RaceP.lower_rstar_majorizes h_clm_rstar_majorizes
  have had : S_clm_adaptive_layer_props.{0} :=
    Proof_prop_6_1_RaceP.lower_adaptive_layer_props h_clm_adaptive_layer_props
  have hbs : S_clm_bank_small_ranges.{0} :=
    Proof_prop_6_1_RaceP.lower_bank_small_ranges h_clm_bank_small_ranges
  exact ⟨
    Proof_clm_sec8_conclusion_RaceP2.part1_proof h82 hpa h71 h81 hrs had
      h_clm_special_lists_majorize h_clm_4_1,
    Proof_clm_sec8_conclusion_RaceP2.part2_proof h82 hpa h71 h81 hrs had hbs
      h_clm_special_lists_majorize h_clm_4_1,
    Proof_clm_sec8_conclusion_RaceP2.part3_proof h82 hpa h71 h72 h81 hrs had hbs
      h_clm_special_lists_majorize h_clm_terminal_comparison h_clm_4_1⟩

end UL
