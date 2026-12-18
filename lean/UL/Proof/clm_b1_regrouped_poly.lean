import UL.Stmt.clm_b1_regrouped_poly
import UL.Stmt.lem_7_1
import UL.Stmt.clm_a1_tilted_old_rival
import UL.Stmt.clm_a2_lower_poly
import UL.Stmt.clm_a3_envelope_split
import UL.Stmt.clm_a3_bernstein_cell
import UL.Stmt.clm_b1_cuts
set_option autoImplicit false

namespace UL

namespace Proof_clm_b1_regrouped_poly

open ClmB1RegroupedPoly Set

/-! ### 1. Exposure knots, `exposureInterp`, and bilinear cell helpers -/

private lemma exposureKnot_zero : exposureKnot 0 = 0 := by
  norm_num [exposureKnot, exposureKnotsQ]

private lemma exposureKnot_last : exposureKnot 11 = maxExposure := by
  norm_num [exposureKnot, exposureKnotsQ, maxExposure, maxExposureQ]

private lemma exposureCap_eq_maxExposure : exposureCap = maxExposure := by
  norm_num [exposureCap, maxExposure, maxExposureQ, exposureKnotsQ]

private lemma exposureKnot_lt_succ (j : Fin 11) :
    exposureKnot j.castSucc < exposureKnot j.succ := by
  fin_cases j <;> norm_num [exposureKnot, exposureKnotsQ]

private lemma exposureKnot_strictMono : StrictMono exposureKnot :=
  Fin.strictMono_iff_lt_succ.mpr exposureKnot_lt_succ

private lemma exposureKnot_mem_Icc (j : Fin 12) :
    exposureKnot j ∈ Icc (0 : ℝ) maxExposure := by
  refine ⟨?_, ?_⟩
  · rw [← exposureKnot_zero]
    exact exposureKnot_strictMono.monotone (Fin.zero_le j)
  · rw [← exposureKnot_last]
    exact exposureKnot_strictMono.monotone (Fin.le_last j)

private lemma exposureKnot_interval_subset (j : Fin 11) :
    Icc (exposureKnot j.castSucc) (exposureKnot j.succ) ⊆ Icc (0 : ℝ) maxExposure := by
  intro q hq
  exact ⟨(exposureKnot_mem_Icc j.castSucc).1.trans hq.1,
    hq.2.trans (exposureKnot_mem_Icc j.succ).2⟩

private lemma exposureKnot_interval_side_one (j : Fin 11) :
    exposureKnot j.succ ≤ 1 ∨ 1 ≤ exposureKnot j.castSucc := by
  fin_cases j <;> norm_num [exposureKnot, exposureKnotsQ]

private lemma exposureInterp_eq_on_interval (g : Fin 12 → ℝ) (j : Fin 11) {q : ℝ}
    (hq : q ∈ Icc (exposureKnot j.castSucc) (exposureKnot j.succ)) :
    exposureInterp g q =
      (1 - (q - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc)) *
        g j.castSucc +
      ((q - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc)) *
        g j.succ := by
  have hd : exposureKnot j.succ - exposureKnot j.castSucc ≠ 0 :=
    (sub_pos.mpr (exposureKnot_lt_succ j)).ne'
  have h0le : exposureKnot 0 ≤ exposureKnot j.castSucc :=
    exposureKnot_strictMono.monotone (Fin.zero_le _)
  have hle11 : exposureKnot j.succ ≤ exposureKnot 11 :=
    exposureKnot_strictMono.monotone (Fin.le_last _)
  unfold exposureInterp
  split_ifs with hq0 hq11
  · have hqeq : q = exposureKnot j.castSucc := le_antisymm (hq0.trans h0le) hq.1
    have hjeq : (0 : Fin 12) = j.castSucc :=
      exposureKnot_strictMono.injective (le_antisymm h0le (hqeq ▸ hq0))
    rw [hqeq, ← hjeq]
    simp
  · have hqeq : q = exposureKnot j.succ := le_antisymm hq.2 (hle11.trans hq11)
    have hjeq : (11 : Fin 12) = j.succ :=
      exposureKnot_strictMono.injective (le_antisymm (hqeq ▸ hq11) hle11)
    rw [hqeq, div_self hd, ← hjeq]
    simp
  · push_neg at hq0 hq11
    rcases lt_or_eq_of_le hq.2 with hlt | heq
    · rw [Finset.sum_eq_single j]
      · simp [hq.1, hlt]
      · intro k _ hkj
        rw [if_neg]
        rintro ⟨hk1, hk2⟩
        rcases lt_or_gt_of_ne hkj with h | h
        · have hle : k.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr h
          linarith [exposureKnot_strictMono.monotone hle, hq.1]
        · have hle : j.succ ≤ k.castSucc := Fin.succ_le_castSucc_iff.mpr h
          linarith [exposureKnot_strictMono.monotone hle]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · have hjlt : j.val + 1 < 11 := by
        by_contra hge
        have : j.succ = (11 : Fin 12) := Fin.ext (by simp; omega)
        rw [this] at heq
        linarith
      let k₁ : Fin 11 := ⟨j.val + 1, hjlt⟩
      have hk1_eq : k₁.castSucc = j.succ := Fin.ext rfl
      rw [Finset.sum_eq_single k₁]
      · rw [if_pos ⟨by rw [hk1_eq, heq], by rw [heq, ← hk1_eq]; exact exposureKnot_lt_succ k₁⟩]
        simp [heq, hk1_eq, div_self hd]
      · intro k _ hkk1
        rw [if_neg]
        rintro ⟨hk1, hk2⟩
        rcases lt_or_gt_of_ne hkk1 with h | h
        · have hle : k.succ ≤ k₁.castSucc := Fin.succ_le_castSucc_iff.mpr h
          have hknot := exposureKnot_strictMono.monotone hle
          rw [hk1_eq, ← heq] at hknot
          linarith
        · have hlt' : k₁.castSucc < k.castSucc := Fin.castSucc_lt_castSucc_iff.mpr h
          have hknot := exposureKnot_strictMono hlt'
          rw [hk1_eq, ← heq] at hknot
          linarith
      · intro hk; exact absurd (Finset.mem_univ k₁) hk

private lemma interp_mem_Icc {a b x y w : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hw : w ∈ Icc (0 : ℝ) 1) :
    (1 - w) * x + w * y ∈ Icc a b :=
  ⟨by nlinarith [hx.1, hy.1, hw.1, hw.2], by nlinarith [hx.2, hy.2, hw.1, hw.2]⟩

private lemma exposureInterp_affine (g : Fin 12 → ℝ) (j : Fin 11) {q₀ q₁ w : ℝ}
    (hq₀ : q₀ ∈ Icc (exposureKnot j.castSucc) (exposureKnot j.succ))
    (hq₁ : q₁ ∈ Icc (exposureKnot j.castSucc) (exposureKnot j.succ))
    (hw : w ∈ Icc (0 : ℝ) 1) :
    exposureInterp g ((1 - w) * q₀ + w * q₁) =
      (1 - w) * exposureInterp g q₀ + w * exposureInterp g q₁ := by
  rw [exposureInterp_eq_on_interval g j (interp_mem_Icc hq₀ hq₁ hw),
    exposureInterp_eq_on_interval g j hq₀, exposureInterp_eq_on_interval g j hq₁]
  ring

private lemma costEval_affine (T : CostTable) (τ : Fin 4) (e : Fin 2) (v : ℝ) (j : Fin 11)
    {q₀ q₁ w : ℝ}
    (hq₀ : q₀ ∈ Icc (exposureKnot j.castSucc) (exposureKnot j.succ))
    (hq₁ : q₁ ∈ Icc (exposureKnot j.castSucc) (exposureKnot j.succ))
    (hw : w ∈ Icc (0 : ℝ) 1) :
    T.eval τ e ((1 - w) * q₀ + w * q₁) v =
      (1 - w) * T.eval τ e q₀ v + w * T.eval τ e q₁ v :=
  exposureInterp_affine _ j hq₀ hq₁ hw

private lemma costBase_affine (T : CostTable) (j : Fin 11) {q₀ q₁ w : ℝ}
    (hq₀ : q₀ ∈ Icc (exposureKnot j.castSucc) (exposureKnot j.succ))
    (hq₁ : q₁ ∈ Icc (exposureKnot j.castSucc) (exposureKnot j.succ))
    (hw : w ∈ Icc (0 : ℝ) 1) :
    T.evalBaseline ((1 - w) * q₀ + w * q₁) =
      (1 - w) * T.evalBaseline q₀ + w * T.evalBaseline q₁ :=
  exposureInterp_affine _ j hq₀ hq₁ hw

private lemma qEnd_mem {qC : Fin 2 → Fin 2 → ℝ} {a b : ℝ}
    (hq : ∀ i r : Fin 2, qC i r ∈ Icc a b) (i : Fin 2) {xi : ℝ} (hxi : xi ∈ Icc (0 : ℝ) 1) :
    qEnd qC i xi ∈ Icc a b :=
  interp_mem_Icc (hq i 0) (hq i 1) hxi

private lemma qCell_mem {qC : Fin 2 → Fin 2 → ℝ} {a b : ℝ}
    (hq : ∀ i r : Fin 2, qC i r ∈ Icc a b)
    {lam xi : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hxi : xi ∈ Icc (0 : ℝ) 1) :
    qCell qC lam xi ∈ Icc a b :=
  interp_mem_Icc (qEnd_mem hq 0 hxi) (qEnd_mem hq 1 hxi) hlam

private lemma qCell_eq_sum (qC : Fin 2 → Fin 2 → ℝ) (lam xi : ℝ) :
    qCell qC lam xi = ∑ e : Fin 2, ∑ r : Fin 2, psi1 e lam * psi1 r xi * qC e r := by
  simp [qCell, qEnd, psi1, Fin.sum_univ_two]
  ring

private lemma psi1_nonneg (i : Fin 2) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ psi1 i x := by
  fin_cases i <;> simp [psi1] <;> linarith [hx.1, hx.2]

private lemma psi_nonneg (n k : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ psi n k x :=
  mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)

private lemma sum_psi1_pair (lam xi : ℝ) :
    ∑ e : Fin 2, ∑ r : Fin 2, psi1 e lam * psi1 r xi = 1 := by
  simp [psi1, Fin.sum_univ_two]
  ring

private lemma qCell_le_of_corners {qC : Fin 2 → Fin 2 → ℝ} {c lam xi : ℝ}
    (h : ∀ i r : Fin 2, qC i r ≤ c) (hlam : lam ∈ Icc (0 : ℝ) 1) (hxi : xi ∈ Icc (0 : ℝ) 1) :
    qCell qC lam xi ≤ c := by
  rw [qCell_eq_sum]
  calc ∑ e : Fin 2, ∑ r : Fin 2, psi1 e lam * psi1 r xi * qC e r
      ≤ ∑ e : Fin 2, ∑ r : Fin 2, psi1 e lam * psi1 r xi * c := by
        refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun r _ => ?_
        exact mul_le_mul_of_nonneg_left (h e r) (mul_nonneg (psi1_nonneg e hlam) (psi1_nonneg r hxi))
    _ = (∑ e : Fin 2, ∑ r : Fin 2, psi1 e lam * psi1 r xi) * c := by
        simp only [Finset.sum_mul]
    _ = c := by rw [sum_psi1_pair, one_mul]

private lemma qCell_ge_of_corners {qC : Fin 2 → Fin 2 → ℝ} {c lam xi : ℝ}
    (h : ∀ i r : Fin 2, c ≤ qC i r) (hlam : lam ∈ Icc (0 : ℝ) 1) (hxi : xi ∈ Icc (0 : ℝ) 1) :
    c ≤ qCell qC lam xi := by
  rw [qCell_eq_sum]
  calc c = (∑ e : Fin 2, ∑ r : Fin 2, psi1 e lam * psi1 r xi) * c := by
        rw [sum_psi1_pair, one_mul]
    _ = ∑ e : Fin 2, ∑ r : Fin 2, psi1 e lam * psi1 r xi * c := by
        simp only [Finset.sum_mul]
    _ ≤ ∑ e : Fin 2, ∑ r : Fin 2, psi1 e lam * psi1 r xi * qC e r := by
        refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun r _ => ?_
        exact mul_le_mul_of_nonneg_left (h e r) (mul_nonneg (psi1_nonneg e hlam) (psi1_nonneg r hxi))

private lemma qPrimeCorner_mem {mode : TestMode} {m : ℕ} {t₀ t₁ b₀ b₁ : ℝ}
    {d₀ d₁ : Fin m → ℝ} {B : Option (Fin m)} {qCorner : Fin 2 → Fin 2 → ℝ} {m₀ : Fin 11}
    (hq : ∀ i r : Fin 2, qCorner i r ∈ Icc (exposureKnot m₀.castSucc) (exposureKnot m₀.succ))
    (hmode : ModeCond mode t₀ t₁ b₀ b₁ d₀ d₁ B qCorner) :
    ∃ m₁ : Fin 11, ∀ i r : Fin 2,
      qPrimeCorner mode t₀ t₁ qCorner i r ∈
        Icc (exposureKnot m₁.castSucc) (exposureKnot m₁.succ) := by
  cases mode with
  | markedCont => exact ⟨hmode.choose, hmode.choose_spec.1⟩
  | unmarkedCont => exact ⟨m₀, hq⟩
  | terminal => exact ⟨m₀, hq⟩

private lemma qPrimeCell_eq_update_marked {t₀ t₁ : ℝ} {qCorner : Fin 2 → Fin 2 → ℝ}
    (hside : (∀ i r : Fin 2, qCorner i r + endpt t₀ t₁ i ≤ maxExposure) ∨
      (∀ i r : Fin 2, maxExposure ≤ qCorner i r + endpt t₀ t₁ i))
    {lam xi : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hxi : xi ∈ Icc (0 : ℝ) 1) :
    qPrimeCell .markedCont t₀ t₁ qCorner lam xi =
      exposureUpdate (qCell qCorner lam xi) (interp1 t₀ t₁ lam) 1 := by
  have hsum_eq :
      qCell qCorner lam xi + interp1 t₀ t₁ lam =
        qCell (fun i r => qCorner i r + endpt t₀ t₁ i) lam xi := by
    simp [qCell, qEnd, interp1, endpt]
    ring
  rcases hside with hle | hge
  · have hc : qCell qCorner lam xi + interp1 t₀ t₁ lam * 1 ≤ exposureCap := by
      rw [mul_one, hsum_eq, exposureCap_eq_maxExposure]
      exact qCell_le_of_corners hle hlam hxi
    have hqC : qPrimeCorner .markedCont t₀ t₁ qCorner = fun i r => qCorner i r + endpt t₀ t₁ i := by
      funext i r
      simp [qPrimeCorner, exposureUpdate, exposureCap_eq_maxExposure, min_eq_right (hle i r)]
    rw [qPrimeCell, hqC, exposureUpdate, one_mul]
    rw [mul_one] at hc
    rw [min_eq_right hc, hsum_eq]
  · have hc : exposureCap ≤ qCell qCorner lam xi + 1 * interp1 t₀ t₁ lam := by
      rw [one_mul, hsum_eq, exposureCap_eq_maxExposure]
      exact qCell_ge_of_corners hge hlam hxi
    have hqC : qPrimeCorner .markedCont t₀ t₁ qCorner = fun _ _ => maxExposure := by
      funext i r
      simp [qPrimeCorner, exposureUpdate, exposureCap_eq_maxExposure, min_eq_left (hge i r)]
    rw [qPrimeCell, hqC, exposureUpdate, min_eq_left hc, exposureCap_eq_maxExposure]
    simp [qCell, qEnd]
    ring

private lemma exposureLower_concave {x y w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    (1 - w) * exposureLower x + w * exposureLower y ≤ exposureLower ((1 - w) * x + w * y) := by
  have h := convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) (sub_nonneg.mpr hw.2) hw.1 (by ring)
  simp only [smul_eq_mul] at h
  have heq : (1 - w) * (-x) + w * (-y) = -((1 - w) * x + w * y) := by ring
  rw [heq] at h
  unfold exposureLower
  linarith

private lemma lBound_le_exposureLower {qCorner lCorner : Fin 2 → Fin 2 → ℝ}
    (hl : ∀ e r : Fin 2, lCorner e r ≤ exposureLower (qCorner e r))
    {lam xi : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hxi : xi ∈ Icc (0 : ℝ) 1) :
    (∑ e : Fin 2, ∑ r : Fin 2, psi1 e lam * psi1 r xi * lCorner e r) ≤
      exposureLower (qCell qCorner lam xi) := by
  have h0 := exposureLower_concave (x := qCorner 0 0) (y := qCorner 0 1) hxi
  have h1 := exposureLower_concave (x := qCorner 1 0) (y := qCorner 1 1) hxi
  have h2 := exposureLower_concave (x := qEnd qCorner 0 xi) (y := qEnd qCorner 1 xi) hlam
  have h00 := mul_le_mul_of_nonneg_left (hl 0 0) (sub_nonneg.mpr hxi.2)
  have h01 := mul_le_mul_of_nonneg_left (hl 0 1) hxi.1
  have h10 := mul_le_mul_of_nonneg_left (hl 1 0) (sub_nonneg.mpr hxi.2)
  have h11 := mul_le_mul_of_nonneg_left (hl 1 1) hxi.1
  have hc0 : (1 - xi) * lCorner 0 0 + xi * lCorner 0 1 ≤ exposureLower (qEnd qCorner 0 xi) := by
    simp only [qEnd]; linarith
  have hc1 : (1 - xi) * lCorner 1 0 + xi * lCorner 1 1 ≤ exposureLower (qEnd qCorner 1 xi) := by
    simp only [qEnd]; linarith
  have hm0 := mul_le_mul_of_nonneg_left hc0 (sub_nonneg.mpr hlam.2)
  have hm1 := mul_le_mul_of_nonneg_left hc1 hlam.1
  simp only [qCell, psi1, Fin.sum_univ_two, ↓reduceIte, one_ne_zero] at h2 ⊢
  linarith

private lemma exposureUpper_le_uBound {qCorner uCorner : Fin 2 → Fin 2 → ℝ} {m₀ : Fin 11}
    (hq : ∀ i r : Fin 2, qCorner i r ∈ Icc (exposureKnot m₀.castSucc) (exposureKnot m₀.succ))
    (hu : ∀ e r : Fin 2, exposureUpper (qCorner e r) ≤ uCorner e r)
    {lam xi : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hxi : xi ∈ Icc (0 : ℝ) 1) :
    exposureUpper (qCell qCorner lam xi) ≤
      ∑ e : Fin 2, ∑ r : Fin 2, psi1 e lam * psi1 r xi * uCorner e r := by
  have hcell_mem := qCell_mem hq hlam hxi
  rcases exposureKnot_interval_side_one m₀ with hle | hge
  · have hqle : qCell qCorner lam xi ≤ 1 := hcell_mem.2.trans hle
    rw [exposureUpper, min_eq_right hqle, qCell_eq_sum]
    refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun r _ => ?_
    have hcr : qCorner e r ≤ 1 := (hq e r).2.trans hle
    have huer : qCorner e r ≤ uCorner e r := by
      simpa [exposureUpper, min_eq_right hcr] using hu e r
    exact mul_le_mul_of_nonneg_left huer (mul_nonneg (psi1_nonneg e hlam) (psi1_nonneg r hxi))
  · have hqge : 1 ≤ qCell qCorner lam xi := hge.trans hcell_mem.1
    rw [exposureUpper, min_eq_left hqge]
    calc (1 : ℝ) = ∑ e : Fin 2, ∑ r : Fin 2, psi1 e lam * psi1 r xi * 1 := by
          simp only [mul_one, sum_psi1_pair]
      _ ≤ ∑ e : Fin 2, ∑ r : Fin 2, psi1 e lam * psi1 r xi * uCorner e r := by
          refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun r _ => ?_
          have hcr : 1 ≤ qCorner e r := hge.trans (hq e r).1
          have huer : 1 ≤ uCorner e r := by
            simpa [exposureUpper, min_eq_left hcr] using hu e r
          exact mul_le_mul_of_nonneg_left huer (mul_nonneg (psi1_nonneg e hlam) (psi1_nonneg r hxi))

/-! ### 2. Atom weights -/

private lemma classPolyIntegral_eq_integral (a b : ℝ) (k n : ℕ) :
    classPolyIntegral a b k n = ∫ θ in a..b, θ ^ k * (1 - θ) ^ n := by
  have hexp : ∀ θ : ℝ, θ ^ k * (1 - θ) ^ n =
      ∑ j ∈ Finset.range (n + 1), ((-1 : ℝ) ^ j * (n.choose j : ℝ)) * θ ^ (k + j) := by
    intro θ
    rw [sub_eq_neg_add, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, pow_add]
    ring
  rw [intervalIntegral.integral_congr (fun θ _ => hexp θ), intervalIntegral.integral_finset_sum]
  · unfold classPolyIntegral
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  · intro j _
    exact (continuous_const.mul (continuous_pow (k + j))).intervalIntegrable a b

private lemma classPolyIntegral_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (k n : ℕ) : 0 ≤ classPolyIntegral a b k n := by
  rw [classPolyIntegral_eq_integral]
  refine intervalIntegral.integral_nonneg hab fun θ hθ => ?_
  exact mul_nonneg (pow_nonneg (ha.trans hθ.1) _) (pow_nonneg (sub_nonneg.mpr (hθ.2.trans hb)) _)

private lemma keyCutPoint_bounds (c : Fin 4) :
    0 ≤ keyCutPoint c.castSucc ∧ keyCutPoint c.castSucc ≤ keyCutPoint c.succ ∧
      keyCutPoint c.succ ≤ 1 := by
  fin_cases c <;> norm_num [keyCutPoint]

private lemma atomWeight_nonneg (m : ℕ) (B : Option (Fin m)) (π : Atom m) :
    0 ≤ atomWeight m B π := by
  have ⟨h1, h2, h3⟩ := keyCutPoint_bounds π.1
  cases B with
  | some r₀ =>
    dsimp only [atomWeight]
    split_ifs
    · exact classPolyIntegral_nonneg h1 h2 h3 _ _
    · exact le_rfl
  | none =>
    dsimp only [atomWeight]
    exact classPolyIntegral_nonneg h1 h2 h3 _ _

private lemma sum_subset_bernstein (m : ℕ) (θ : ℝ) :
    ∑ S : Finset (Fin m), θ ^ S.card * (1 - θ) ^ (m - S.card) = 1 := by
  have h : (∏ _ : Fin m, (θ + (1 - θ))) = 1 := by simp
  rw [Finset.prod_add] at h
  conv_rhs => rw [← h]
  rw [Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_const, ← Finset.compl_eq_univ_sdiff, Finset.prod_const,
    Finset.card_compl, Fintype.card_fin]

private lemma sum_classPolyIntegral_subsets (m : ℕ) (a b : ℝ) :
    ∑ S : Finset (Fin m), classPolyIntegral a b S.card (m - S.card) = b - a := by
  simp_rw [classPolyIntegral_eq_integral]
  rw [← intervalIntegral.integral_finset_sum]
  · simp_rw [sum_subset_bernstein]
    simp
  · intro S _
    exact ((continuous_pow S.card).mul
      ((continuous_const.sub continuous_id).pow (m - S.card))).intervalIntegrable a b

private lemma sum_atomWeight (m : ℕ) (B : Option (Fin m)) :
    ∑ π : Atom m, atomWeight m B π = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hinner : ∀ c : Fin 4,
      (∑ S : Finset (Fin m),
        (atomWeight m B (c, S, true) + atomWeight m B (c, S, false))) =
        keyCutPoint c.succ - keyCutPoint c.castSucc := by
    intro c
    cases B with
    | some r₀ =>
      have hterm : ∀ S : Finset (Fin m),
          atomWeight m (some r₀) (c, S, true) + atomWeight m (some r₀) (c, S, false) =
            classPolyIntegral (keyCutPoint c.castSucc) (keyCutPoint c.succ) S.card (m - S.card) := by
        intro S
        dsimp only [atomWeight]
        by_cases hr : r₀ ∈ S <;> simp [hr]
      simp_rw [hterm]
      exact sum_classPolyIntegral_subsets m _ _
    | none =>
      have hterm : ∀ S : Finset (Fin m),
          atomWeight m none (c, S, true) + atomWeight m none (c, S, false) =
            classPolyIntegral (keyCutPoint c.castSucc) (keyCutPoint c.succ) S.card (m - S.card) := by
        intro S
        simp only [atomWeight, ↓reduceIte, Bool.false_eq_true, add_zero, classPolyIntegral_eq_integral]
        rw [← intervalIntegral.integral_add]
        · refine intervalIntegral.integral_congr fun θ _ => ?_
          rw [pow_succ, pow_succ]
          ring
        · exact ((continuous_pow _).mul ((continuous_const.sub continuous_id).pow _)).intervalIntegrable _ _
        · exact ((continuous_pow _).mul ((continuous_const.sub continuous_id).pow _)).intervalIntegrable _ _
      simp_rw [hterm]
      exact sum_classPolyIntegral_subsets m _ _
  simp_rw [hinner]
  rw [Fin.sum_univ_four]
  change (keyCutPoint 1 - keyCutPoint 0) + (keyCutPoint 2 - keyCutPoint 1) +
    (keyCutPoint 3 - keyCutPoint 2) + (keyCutPoint 4 - keyCutPoint 3) = 1
  norm_num [keyCutPoint]

/-! ### 3. Mesh interpolation, `basicControl`, and perspective convexity -/

private lemma meshN_real_pos : (0 : ℝ) < (meshN : ℝ) := by
  norm_num [meshN]

private lemma meshPoint_mem_Icc {k : ℕ} (hk : k ≤ meshN) : meshPoint k ∈ Icc (0 : ℝ) 1 := by
  unfold meshPoint
  have hk' : (k : ℝ) ≤ (meshN : ℝ) := Nat.cast_le.mpr hk
  exact ⟨div_nonneg (Nat.cast_nonneg k) meshN_real_pos.le,
    (div_le_one meshN_real_pos).mpr hk'⟩

private lemma meshPoint_lt_succ (k : ℕ) : meshPoint k < meshPoint (k + 1) := by
  unfold meshPoint
  refine div_lt_div_of_pos_right ?_ meshN_real_pos
  push_cast
  linarith

private lemma exists_mesh_interval {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ k < meshN, x ∈ Icc (meshPoint k) (meshPoint (k + 1)) := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · refine ⟨meshN - 1, by norm_num [meshN], ?_, ?_⟩ <;> norm_num [meshN, meshPoint]
  · refine ⟨⌊(meshN : ℝ) * x⌋₊, ?_, ?_, ?_⟩
    · exact (Nat.floor_lt (mul_nonneg meshN_real_pos.le hx.1)).mpr (by nlinarith [meshN_real_pos])
    · unfold meshPoint
      exact (div_le_iff₀ meshN_real_pos).mpr (by linarith [Nat.floor_le (mul_nonneg meshN_real_pos.le hx.1)])
    · unfold meshPoint
      push_cast
      exact (le_div_iff₀ meshN_real_pos).mpr (by linarith [Nat.lt_floor_add_one ((meshN : ℝ) * x)])

private lemma meshInterp_weights_sum {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (∑ k ∈ Finset.range (meshN + 1), max 0 (1 - |((meshN : ℝ) * r - (k : ℝ))|) = 1) ∧
    (∑ k ∈ Finset.range (meshN + 1),
      meshPoint k * max 0 (1 - |((meshN : ℝ) * r - (k : ℝ))|) = r) := by
  rcases exists_mesh_interval hr with ⟨k₀, hk₀, hlo, hhi⟩
  have hN := meshN_real_pos
  have hlo' : (k₀ : ℝ) ≤ (meshN : ℝ) * r := by
    unfold meshPoint at hlo; linarith [(div_le_iff₀ hN).mp hlo]
  have hhi' : (meshN : ℝ) * r ≤ (k₀ : ℝ) + 1 := by
    unfold meshPoint at hhi; push_cast at hhi; linarith [(le_div_iff₀ hN).mp hhi]
  have hzero : ∀ k ∈ Finset.range (meshN + 1), k ≠ k₀ → k ≠ k₀ + 1 →
      max 0 (1 - |((meshN : ℝ) * r - (k : ℝ))|) = 0 := by
    intro k _ h1 h2
    refine max_eq_left ?_
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hk : (k : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hk : (k₀ : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (show k₀ + 1 < k by omega)
      rw [abs_of_nonpos (by linarith)]; linarith
  have hw0 : max 0 (1 - |((meshN : ℝ) * r - (k₀ : ℝ))|) = (k₀ : ℝ) + 1 - (meshN : ℝ) * r := by
    rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
  have hw1 : max 0 (1 - |((meshN : ℝ) * r - ((k₀ + 1 : ℕ) : ℝ))|) =
      (meshN : ℝ) * r - (k₀ : ℝ) := by
    push_cast
    rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
  have hmem0 : k₀ ∈ Finset.range (meshN + 1) := Finset.mem_range.mpr (by omega)
  have hmem1 : k₀ + 1 ∈ Finset.range (meshN + 1) := Finset.mem_range.mpr (by omega)
  have hne : k₀ ≠ k₀ + 1 := by omega
  constructor
  · rw [Finset.sum_eq_add k₀ (k₀ + 1) hne (fun k hk ⟨h1, h2⟩ => hzero k hk h1 h2)
      (fun h => absurd hmem0 h) (fun h => absurd hmem1 h), hw0, hw1]
    ring
  · rw [Finset.sum_eq_add k₀ (k₀ + 1) hne
      (fun k hk ⟨h1, h2⟩ => by rw [hzero k hk h1 h2, mul_zero])
      (fun h => absurd hmem0 h) (fun h => absurd hmem1 h), hw0, hw1]
    unfold meshPoint
    push_cast
    have hNne : (meshN : ℝ) ≠ 0 := hN.ne'
    field_simp
    ring

private lemma basicControl_bounds {t x r : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hxt : x + t ≤ 1)
    (hr : r ∈ Icc (0 : ℝ) 1) :
    0 ≤ (x + t) * r - basicControl t x r ∧
    (x + t) * r - basicControl t x r ≤ x ∧
    0 ≤ (1 - (x + t)) * r + basicControl t x r ∧
    (1 - (x + t)) * r + basicControl t x r ≤ 1 - x := by
  have ⟨hs1, hsr⟩ := meshInterp_weights_sum hr
  set w : ℕ → ℝ := fun k => max 0 (1 - |((meshN : ℝ) * r - (k : ℝ))|)
  have hw : ∀ k, 0 ≤ w k := fun k => le_max_left _ _
  have hz : ∀ k ∈ Finset.range (meshN + 1),
      0 ≤ (x + t) * meshPoint k - smoothedControlBreakpoint t x 0 (1 - meshPoint k) ∧
      (x + t) * meshPoint k - smoothedControlBreakpoint t x 0 (1 - meshPoint k) ≤ x ∧
      0 ≤ (1 - (x + t)) * meshPoint k + smoothedControlBreakpoint t x 0 (1 - meshPoint k) ∧
      (1 - (x + t)) * meshPoint k + smoothedControlBreakpoint t x 0 (1 - meshPoint k) ≤ 1 - x := by
    intro k hk
    have hmk := meshPoint_mem_Icc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    simp only [smoothedControlBreakpoint, ↓reduceIte, sub_sub_cancel]
    have hmin_nn : 0 ≤ min (t * (1 - meshPoint k)) (x * meshPoint k) :=
      le_min (mul_nonneg ht (sub_nonneg.mpr hmk.2)) (mul_nonneg hx hmk.1)
    have hmin_l : min (t * (1 - meshPoint k)) (x * meshPoint k) ≤ t * (1 - meshPoint k) :=
      min_le_left _ _
    have hmin_r : min (t * (1 - meshPoint k)) (x * meshPoint k) ≤ x * meshPoint k :=
      min_le_right _ _
    refine ⟨by linarith, by nlinarith [hmk.1, hmk.2], by nlinarith [hmk.1, hmk.2],
      by nlinarith [hmk.1, hmk.2]⟩
  have heq1 : (x + t) * r - basicControl t x r =
      ∑ k ∈ Finset.range (meshN + 1),
        ((x + t) * meshPoint k - smoothedControlBreakpoint t x 0 (1 - meshPoint k)) * w k := by
    simp only [basicControl, smoothedControl, meshInterp, w, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum, hsr]
  have heq2 : (1 - (x + t)) * r + basicControl t x r =
      ∑ k ∈ Finset.range (meshN + 1),
        ((1 - (x + t)) * meshPoint k + smoothedControlBreakpoint t x 0 (1 - meshPoint k)) * w k := by
    simp only [basicControl, smoothedControl, meshInterp, w, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, hsr]
  rw [heq1, heq2]
  refine ⟨Finset.sum_nonneg fun k hk => mul_nonneg (hz k hk).1 (hw k), ?_,
    Finset.sum_nonneg fun k hk => mul_nonneg (hz k hk).2.2.1 (hw k), ?_⟩
  · calc _ ≤ ∑ k ∈ Finset.range (meshN + 1), x * w k :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hz k hk).2.1 (hw k)
      _ = x := by simp only [← Finset.mul_sum, w, hs1, mul_one]
  · calc _ ≤ ∑ k ∈ Finset.range (meshN + 1), (1 - x) * w k :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hz k hk).2.2.2 (hw k)
      _ = 1 - x := by simp only [← Finset.mul_sum, w, hs1, mul_one]

private lemma basicControl_concave {t₀ t₁ x₀ x₁ lam r : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    (1 - lam) * basicControl t₀ x₀ r + lam * basicControl t₁ x₁ r ≤
      basicControl ((1 - lam) * t₀ + lam * t₁) ((1 - lam) * x₀ + lam * x₁) r := by
  simp only [basicControl, smoothedControl, meshInterp, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have hw : 0 ≤ max 0 (1 - |((meshN : ℝ) * r - (k : ℝ))|) := le_max_left _ _
  have hpt :
      (1 - lam) * smoothedControlBreakpoint t₀ x₀ 0 (1 - meshPoint k) +
        lam * smoothedControlBreakpoint t₁ x₁ 0 (1 - meshPoint k) ≤
      smoothedControlBreakpoint ((1 - lam) * t₀ + lam * t₁)
        ((1 - lam) * x₀ + lam * x₁) 0 (1 - meshPoint k) := by
    simp only [smoothedControlBreakpoint, ↓reduceIte, sub_sub_cancel]
    have hml0 := min_le_left (t₀ * (1 - meshPoint k)) (x₀ * meshPoint k)
    have hmr0 := min_le_right (t₀ * (1 - meshPoint k)) (x₀ * meshPoint k)
    have hml1 := min_le_left (t₁ * (1 - meshPoint k)) (x₁ * meshPoint k)
    have hmr1 := min_le_right (t₁ * (1 - meshPoint k)) (x₁ * meshPoint k)
    have hm : (1 - lam) * min (t₀ * (1 - meshPoint k)) (x₀ * meshPoint k) +
        lam * min (t₁ * (1 - meshPoint k)) (x₁ * meshPoint k) ≤
        min (((1 - lam) * t₀ + lam * t₁) * (1 - meshPoint k))
          (((1 - lam) * x₀ + lam * x₁) * meshPoint k) :=
      le_min (by nlinarith [hlam.1, hlam.2]) (by nlinarith [hlam.1, hlam.2])
    linarith
  nlinarith

private lemma perspective_convex {G : ℝ → ℝ} (hG : ConvexOn ℝ (Icc (0 : ℝ) 1) G)
    {p₀ p₁ w₀ w₁ lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hw₀ : w₀ ∈ Icc 0 p₀) (hw₁ : w₁ ∈ Icc 0 p₁) :
    ((1 - lam) * p₀ + lam * p₁) *
        G (1 - ((1 - lam) * w₀ + lam * w₁) / ((1 - lam) * p₀ + lam * p₁)) ≤
      (1 - lam) * (p₀ * G (1 - w₀ / p₀)) + lam * (p₁ * G (1 - w₁ / p₁)) := by
  rcases eq_or_lt_of_le hlam.1 with rfl | hlam0
  · simp
  rcases eq_or_lt_of_le hlam.2 with rfl | hlam1
  · simp
  rcases eq_or_lt_of_le hp₀ with rfl | hp₀'
  · have hw0z : w₀ = 0 := le_antisymm hw₀.2 hw₀.1
    subst hw0z
    simp only [mul_zero, zero_mul, zero_add]
    have hdiv : lam * w₁ / (lam * p₁) = w₁ / p₁ := mul_div_mul_left w₁ p₁ hlam0.ne'
    rw [hdiv, mul_assoc]
  rcases eq_or_lt_of_le hp₁ with rfl | hp₁'
  · have hw1z : w₁ = 0 := le_antisymm hw₁.2 hw₁.1
    subst hw1z
    simp only [mul_zero, zero_mul, add_zero]
    have h1l : 1 - lam ≠ 0 := (sub_pos.mpr hlam1).ne'
    have hdiv : (1 - lam) * w₀ / ((1 - lam) * p₀) = w₀ / p₀ := mul_div_mul_left w₀ p₀ h1l
    rw [hdiv, mul_assoc]
  set p := (1 - lam) * p₀ + lam * p₁
  have hp : 0 < p := by nlinarith [sub_pos.mpr hlam1]
  have hpne : p ≠ 0 := hp.ne'
  set α := (1 - lam) * p₀ / p
  set β := lam * p₁ / p
  have hα : 0 ≤ α := div_nonneg (mul_nonneg (sub_nonneg.mpr hlam.2) hp₀) hp.le
  have hβ : 0 ≤ β := div_nonneg (mul_nonneg hlam.1 hp₁) hp.le
  have hαβ : α + β = 1 := by simp only [α, β]; field_simp; simp only [p]
  have hu₀ : 1 - w₀ / p₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [(div_le_one hp₀').mpr hw₀.2], by linarith [div_nonneg hw₀.1 hp₀]⟩
  have hu₁ : 1 - w₁ / p₁ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [(div_le_one hp₁').mpr hw₁.2], by linarith [div_nonneg hw₁.1 hp₁]⟩
  have hcomb : α * (1 - w₀ / p₀) + β * (1 - w₁ / p₁) =
      1 - ((1 - lam) * w₀ + lam * w₁) / p := by
    simp only [α, β]
    have hp0ne := hp₀'.ne'
    have hp1ne := hp₁'.ne'
    field_simp
    simp only [p]
    ring
  have hconv := hG.2 hu₀ hu₁ hα hβ hαβ
  simp only [smul_eq_mul, hcomb] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv hp.le
  calc p * G (1 - ((1 - lam) * w₀ + lam * w₁) / p)
      ≤ p * (α * G (1 - w₀ / p₀) + β * G (1 - w₁ / p₁)) := hmul
    _ = (1 - lam) * (p₀ * G (1 - w₀ / p₀)) + lam * (p₁ * G (1 - w₁ / p₁)) := by
        simp only [α, β]
        field_simp

/-! ### 4. Polynomial degree helpers and Bernstein reindexing -/

private lemma bideg_const (c : ℝ) : BivariateDegLe 0 0 (fun _ _ => c) :=
  ⟨MvPolynomial.C c, by simp [MvPolynomial.degreeOf_C], by simp [MvPolynomial.degreeOf_C],
    fun _ _ _ _ => by simp⟩

private lemma bideg_lam : BivariateDegLe 1 0 (fun lam _ => lam) :=
  ⟨MvPolynomial.X 0, by simp [MvPolynomial.degreeOf_X], by simp [MvPolynomial.degreeOf_X],
    fun _ _ _ _ => by simp⟩

private lemma bideg_xi : BivariateDegLe 0 1 (fun _ xi => xi) :=
  ⟨MvPolynomial.X 1, by simp [MvPolynomial.degreeOf_X], by simp [MvPolynomial.degreeOf_X],
    fun _ _ _ _ => by simp⟩

private lemma bideg_mono {d₁ d₂ e₁ e₂ : ℕ} {f : ℝ → ℝ → ℝ} (h₁ : d₁ ≤ e₁) (h₂ : d₂ ≤ e₂)
    (hf : BivariateDegLe d₁ d₂ f) : BivariateDegLe e₁ e₂ f := by
  rcases hf with ⟨P, hP0, hP1, hPe⟩
  exact ⟨P, hP0.trans h₁, hP1.trans h₂, hPe⟩

private lemma bideg_congr {d₁ d₂ : ℕ} {f g : ℝ → ℝ → ℝ}
    (h : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ xi ∈ Icc (0 : ℝ) 1, f lam xi = g lam xi)
    (hf : BivariateDegLe d₁ d₂ f) : BivariateDegLe d₁ d₂ g := by
  rcases hf with ⟨P, hP0, hP1, hPe⟩
  exact ⟨P, hP0, hP1, fun lam hl xi hx => (hPe lam hl xi hx).trans (h lam hl xi hx)⟩

private lemma bideg_add {d₁ d₂ : ℕ} {f g : ℝ → ℝ → ℝ}
    (hf : BivariateDegLe d₁ d₂ f) (hg : BivariateDegLe d₁ d₂ g) :
    BivariateDegLe d₁ d₂ (fun lam xi => f lam xi + g lam xi) := by
  rcases hf with ⟨P, hP0, hP1, hPe⟩
  rcases hg with ⟨Q, hQ0, hQ1, hQe⟩
  exact ⟨P + Q, (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le hP0 hQ0),
    (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le hP1 hQ1),
    fun lam hl xi hx => by simp [hPe lam hl xi hx, hQe lam hl xi hx]⟩

private lemma bideg_sub {d₁ d₂ : ℕ} {f g : ℝ → ℝ → ℝ}
    (hf : BivariateDegLe d₁ d₂ f) (hg : BivariateDegLe d₁ d₂ g) :
    BivariateDegLe d₁ d₂ (fun lam xi => f lam xi - g lam xi) := by
  rcases hf with ⟨P, hP0, hP1, hPe⟩
  rcases hg with ⟨Q, hQ0, hQ1, hQe⟩
  exact ⟨P - Q, (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le hP0 hQ0),
    (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le hP1 hQ1),
    fun lam hl xi hx => by simp [hPe lam hl xi hx, hQe lam hl xi hx]⟩

private lemma bideg_mul {d₁ d₂ e₁ e₂ : ℕ} {f g : ℝ → ℝ → ℝ}
    (hf : BivariateDegLe d₁ d₂ f) (hg : BivariateDegLe e₁ e₂ g) :
    BivariateDegLe (d₁ + e₁) (d₂ + e₂) (fun lam xi => f lam xi * g lam xi) := by
  rcases hf with ⟨P, hP0, hP1, hPe⟩
  rcases hg with ⟨Q, hQ0, hQ1, hQe⟩
  exact ⟨P * Q, (MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add hP0 hQ0),
    (MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add hP1 hQ1),
    fun lam hl xi hx => by simp [hPe lam hl xi hx, hQe lam hl xi hx]⟩

private lemma bideg_sum {ι : Type*} (s : Finset ι) {d₁ d₂ : ℕ} (f : ι → ℝ → ℝ → ℝ)
    (hf : ∀ a ∈ s, BivariateDegLe d₁ d₂ (f a)) :
    BivariateDegLe d₁ d₂ (fun lam xi => ∑ a ∈ s, f a lam xi) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bideg_mono (Nat.zero_le d₁) (Nat.zero_le d₂) (bideg_const 0)
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using bideg_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma bideg_pow {d₁ d₂ : ℕ} (k : ℕ) {f : ℝ → ℝ → ℝ}
    (hf : BivariateDegLe d₁ d₂ f) :
    BivariateDegLe (k * d₁) (k * d₂) (fun lam xi => f lam xi ^ k) := by
  rcases hf with ⟨P, hP0, hP1, hPe⟩
  refine ⟨P ^ k, ?_, ?_, fun lam hl xi hx => by simp [hPe lam hl xi hx]⟩
  · exact (MvPolynomial.degreeOf_pow_le 0 P k).trans (Nat.mul_le_mul_left k hP0)
  · exact (MvPolynomial.degreeOf_pow_le 1 P k).trans (Nat.mul_le_mul_left k hP1)

private lemma bideg_psi1_lam (i : Fin 2) : BivariateDegLe 1 0 (fun lam _ => psi1 i lam) := by
  fin_cases i
  · simpa [psi1] using bideg_sub (bideg_mono (by omega) le_rfl (bideg_const 1)) bideg_lam
  · simpa [psi1] using bideg_lam

private lemma bideg_psi1_xi (i : Fin 2) : BivariateDegLe 0 1 (fun _ xi => psi1 i xi) := by
  fin_cases i
  · simpa [psi1] using bideg_sub (bideg_mono le_rfl (by omega) (bideg_const 1)) bideg_xi
  · simpa [psi1] using bideg_xi

private lemma bideg_psi_lam (n k : ℕ) (hk : k ≤ n) :
    BivariateDegLe n 0 (fun lam _ => psi n k lam) := by
  have h1 := bideg_pow k bideg_lam
  have h2 := bideg_pow (n - k) (bideg_sub (bideg_mono (by omega) le_rfl (bideg_const 1)) bideg_lam)
  simpa [psi] using bideg_mono (by omega) (by omega) (bideg_mul h1 h2)

private lemma bideg_affine_xi (c₀ c₁ : ℝ) :
    BivariateDegLe 0 1 (fun _ xi => (1 - xi) * c₀ + xi * c₁) := by
  simpa [psi1] using bideg_add
    (bideg_mono (by omega) (by omega) (bideg_mul (bideg_psi1_xi 0) (bideg_const c₀)))
    (bideg_mono (by omega) (by omega) (bideg_mul (bideg_psi1_xi 1) (bideg_const c₁)))

private lemma psi1_eq_psi (i : Fin 2) (x : ℝ) : psi1 i x = psi 1 i.val x := by
  fin_cases i <;> simp [psi1, psi]

private lemma psi_mul_psi {n₁ k₁ n₂ k₂ : ℕ} (h₁ : k₁ ≤ n₁) (h₂ : k₂ ≤ n₂) (x : ℝ) :
    psi n₁ k₁ x * psi n₂ k₂ x = psi (n₁ + n₂) (k₁ + k₂) x := by
  unfold psi
  have hsub : n₁ + n₂ - (k₁ + k₂) = (n₁ - k₁) + (n₂ - k₂) := by omega
  rw [hsub, pow_add, pow_add]
  ring

private lemma sum_reindex_42 (f : Fin 2 → Fin 2 → Fin 3 → Fin 2 → Fin 2 → ℝ) (lam xi : ℝ) :
    (∑ i : Fin 2, ∑ e : Fin 2, ∑ k : Fin 3, ∑ j : Fin 2, ∑ r : Fin 2,
      psi1 i lam * psi 2 k.val lam * psi1 e lam * (psi1 j xi * psi1 r xi) * f i e k j r) =
    ∑ k' : Fin 5, ∑ j' : Fin 3,
      psi 4 k'.val lam * psi 2 j'.val xi *
        ∑ i : Fin 2, ∑ e : Fin 2, ∑ k : Fin 3, ∑ j : Fin 2, ∑ r : Fin 2,
          if i.val + k.val + e.val = k'.val ∧ j.val + r.val = j'.val then f i e k j r else 0 := by
  symm
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  have h1 : ∀ g : Fin 2 → Fin 2 → Fin 3 → Fin 2 → Fin 2 → ℝ,
      (∑ i : Fin 2, ∑ e : Fin 2, ∑ k : Fin 3, ∑ j : Fin 2, ∑ r : Fin 2, g i e k j r) =
      ∑ q : Fin 2 × Fin 2 × Fin 3 × Fin 2 × Fin 2, g q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
    intro g; simp [Fintype.sum_prod_type]
  have h2 : ∀ g : Fin 5 → Fin 3 → ℝ,
      (∑ k' : Fin 5, ∑ j' : Fin 3, g k' j') = ∑ p : Fin 5 × Fin 3, g p.1 p.2 := by
    intro g; simp [Fintype.sum_prod_type]
  rw [h1, h2]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rcases q with ⟨i, e, k, j, r⟩
  let p₀ : Fin 5 × Fin 3 := (⟨i.val + k.val + e.val, by omega⟩, ⟨j.val + r.val, by omega⟩)
  rw [Finset.sum_eq_single p₀]
  · simp only [p₀, and_self, ↓reduceIte]
    rw [psi1_eq_psi i, psi1_eq_psi e, psi1_eq_psi j, psi1_eq_psi r,
      psi_mul_psi (by omega) (by omega) lam, psi_mul_psi (by omega) (by omega) lam,
      psi_mul_psi (by omega) (by omega) xi]
  · rintro ⟨k', j'⟩ _ hne
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hne
    exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)
  · intro h; exact absurd (Finset.mem_univ p₀) h

/-! ### 5. Piecewise-linear convex functions and supporting lines -/

private lemma bern2_combine (V W : Fin 2 → Fin 2 → ℝ) (lam : ℝ) :
    (∑ k : Fin 3, ((Nat.choose 2 k.val : ℕ) : ℝ) * psi 2 k.val lam *
      ((∑ a : Fin 2, ∑ c : Fin 2, if a.val + c.val = k.val then V a c else 0) /
          ((Nat.choose 2 k.val : ℕ) : ℝ) +
        (∑ a : Fin 2, ∑ c : Fin 2, if a.val + c.val = k.val then W a c else 0) /
          ((Nat.choose 2 k.val : ℕ) : ℝ))) =
      (1 - lam) ^ 2 * (V 0 0 + W 0 0) +
        lam * (1 - lam) * (V 0 1 + V 1 0 + W 0 1 + W 1 0) +
        lam ^ 2 * (V 1 1 + W 1 1) := by
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_two, psi, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

private lemma convexOn_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ (Icc (0 : ℝ) 1) (f i)) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) (convex_Icc (0 : ℝ) 1)
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma isPL_affine (α β : ℝ) : IsPiecewiseLinearOnMesh (fun x => α * x + β) :=
  ⟨((continuous_const.mul continuous_id).add continuous_const).continuousOn,
    fun _ _ => ⟨α, β, fun _ _ => rfl⟩⟩

private lemma isPL_smul {c : ℝ} {f : ℝ → ℝ} (hf : IsPiecewiseLinearOnMesh f) :
    IsPiecewiseLinearOnMesh (fun x => c * f x) :=
  ⟨continuousOn_const.mul hf.1, fun k hk => by
    rcases hf.2 k hk with ⟨a, b, hab⟩
    exact ⟨c * a, c * b, fun r hr => by dsimp only; rw [hab r hr]; ring⟩⟩

private lemma isPL_add {f g : ℝ → ℝ} (hf : IsPiecewiseLinearOnMesh f)
    (hg : IsPiecewiseLinearOnMesh g) : IsPiecewiseLinearOnMesh (fun x => f x + g x) :=
  ⟨hf.1.add hg.1, fun k hk => by
    rcases hf.2 k hk with ⟨a₁, b₁, h1⟩
    rcases hg.2 k hk with ⟨a₂, b₂, h2⟩
    exact ⟨a₁ + a₂, b₁ + b₂, fun r hr => by dsimp only; rw [h1 r hr, h2 r hr]; ring⟩⟩

private lemma isPL_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IsPiecewiseLinearOnMesh (f i)) :
    IsPiecewiseLinearOnMesh (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPL_affine 0 0
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      isPL_add (hf a (Finset.mem_insert_self a s)) (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma convexOn_affine (α β : ℝ) : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun x => α * x + β) := by
  refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => ?_⟩
  simp only [smul_eq_mul]
  exact le_of_eq (by linear_combination -β * hab)

private lemma exists_supporting_affine {f : ℝ → ℝ} (hc : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    (hpl : IsPiecewiseLinearOnMesh f) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) :
    ∃ a b : ℝ, (∀ x ∈ Icc (0 : ℝ) 1, a * x + b ≤ f x) ∧ a * x₀ + b = f x₀ ∧
      (AntitoneOn f (Icc (0 : ℝ) 1) → a ≤ 0) := by
  rcases exists_mesh_interval hx₀ with ⟨k, hk, hx₀k⟩
  rcases hpl.2 k hk with ⟨a, b, hab⟩
  set u := meshPoint k
  set v := meshPoint (k + 1)
  have huv : u < v := meshPoint_lt_succ k
  have hu_mem : u ∈ Icc (0 : ℝ) 1 := meshPoint_mem_Icc (by omega)
  have hv_mem : v ∈ Icc (0 : ℝ) 1 := meshPoint_mem_Icc (by omega)
  have hfu : f u = a * u + b := hab u ⟨le_rfl, huv.le⟩
  have hfv : f v = a * v + b := hab v ⟨huv.le, le_rfl⟩
  refine ⟨a, b, ?_, (hab x₀ hx₀k).symm, ?_⟩
  · intro x hx
    by_cases hxu : x < u
    · set α := (u - x) / (v - x)
      have hvx : 0 < v - x := by linarith
      have hvxne : v - x ≠ 0 := hvx.ne'
      have hα0 : 0 ≤ α := div_nonneg (by linarith) hvx.le
      have h1α : 0 < 1 - α := by simp only [α]; rw [sub_pos, div_lt_one hvx]; linarith
      have hcomb : (1 - α) * x + α * v = u := by simp only [α]; field_simp; ring
      have hcv := hc.2 hx hv_mem h1α.le hα0 (by ring)
      simp only [smul_eq_mul, hcomb, hfu, hfv] at hcv
      have hlin : a * u + b = (1 - α) * (a * x + b) + α * (a * v + b) := by
        rw [← hcomb]; ring
      nlinarith
    · by_cases hxv : v < x
      · set α := (x - v) / (x - u)
        have hxu' : 0 < x - u := by linarith
        have hxune : x - u ≠ 0 := hxu'.ne'
        have hα0 : 0 ≤ α := div_nonneg (by linarith) hxu'.le
        have h1α : 0 < 1 - α := by simp only [α]; rw [sub_pos, div_lt_one hxu']; linarith
        have hcomb : α * u + (1 - α) * x = v := by simp only [α]; field_simp; ring
        have hcv := hc.2 hu_mem hx hα0 h1α.le (by ring)
        simp only [smul_eq_mul, hcomb, hfu, hfv] at hcv
        have hlin : a * v + b = α * (a * u + b) + (1 - α) * (a * x + b) := by
          rw [← hcomb]; ring
        nlinarith
      · exact (hab x ⟨not_lt.mp hxu, not_lt.mp hxv⟩).ge
  · intro hant
    have hle : f v ≤ f u := hant hu_mem hv_mem huv.le
    rw [hfu, hfv] at hle
    nlinarith

private def mkAffine1D (a b : ℝ) : ℝ →ᵃ[ℝ] ℝ where
  toFun x := a * x + b
  linear := a • LinearMap.id
  map_vadd' p v := by simp [vadd_eq_add]; ring

private lemma posteriorOp_affine {x t σ v w : ℝ} {Z G G₀ G₁ : ℝ → ℝ}
    (hG : ∀ u, G u = (1 - w) * G₀ u + w * G₁ u) :
    posteriorOp x t Z σ G v =
      (1 - w) * posteriorOp x t Z σ G₀ v + w * posteriorOp x t Z σ G₁ v := by
  simp only [posteriorOp, hG]
  ring

private lemma atomPredMass_bounds {m : ℕ} {d : Fin m → ℝ} {t : ℝ}
    (hd_nn : ∀ r, 0 ≤ d r) (hd_sum : ∑ r, d r = 1 - t) (π : Atom m) :
    0 ≤ atomPredMass d π ∧ atomPredMass d π + t ≤ 1 := by
  unfold atomPredMass
  refine ⟨Finset.sum_nonneg fun r _ => hd_nn r, ?_⟩
  have hle : ∑ r ∈ π.2.1, d r ≤ ∑ r : Fin m, d r :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ => hd_nn r
  linarith

private lemma bernsteinVPart_affine_xi (T : CostTable) (γ : ℝ) (mode : TestMode)
    {m : ℕ} (t₀ t₁ b₀ b₁ : ℝ) (d₀ d₁ : Fin m → ℝ) (qCorner : Fin 2 → Fin 2 → ℝ)
    {m₀ m₁ : Fin 11}
    (hq₀ : ∀ i r : Fin 2, qCorner i r ∈ Icc (exposureKnot m₀.castSucc) (exposureKnot m₀.succ))
    (hq₁ : ∀ i r : Fin 2, qPrimeCorner mode t₀ t₁ qCorner i r ∈
      Icc (exposureKnot m₁.castSucc) (exposureKnot m₁.succ))
    (i : Fin 2) (k : Fin 3) (π : Atom m) (v : ℝ) {xi : ℝ} (hxi : xi ∈ Icc (0 : ℝ) 1) :
    bernsteinVPart T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner i k π v xi =
      (1 - xi) * bernsteinVPart T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner i k π v 0 +
        xi * bernsteinVPart T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner i k π v 1 := by
  have hF : ∀ (e : Fin 2) (a : Fin 2) (u : ℝ),
      T.eval π.1 e (qEnd qCorner a xi) u =
        (1 - xi) * T.eval π.1 e (qCorner a 0) u + xi * T.eval π.1 e (qCorner a 1) u :=
    fun e a u => costEval_affine T π.1 e u m₀ (hq₀ a 0) (hq₀ a 1) hxi
  have hG : ∀ (e : Fin 2) (a : Fin 2) (u : ℝ),
      T.eval π.1 e (qPrimeEnd mode t₀ t₁ qCorner a xi) u =
        (1 - xi) * T.eval π.1 e (qPrimeCorner mode t₀ t₁ qCorner a 0) u +
          xi * T.eval π.1 e (qPrimeCorner mode t₀ t₁ qCorner a 1) u :=
    fun e a u => costEval_affine T π.1 e u m₁ (hq₁ a 0) (hq₁ a 1) hxi
  unfold bernsteinVPart
  simp only [qPrimeEnd, qEnd, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at hG ⊢
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun aIdx _ => Finset.sum_congr rfl fun cIdx _ => ?_
  by_cases hcond : aIdx.val + cIdx.val = k.val
  · simp only [hcond, ↓reduceIte]
    have hFi : T.eval π.1 (atomBit π) ((1 - xi) * qCorner i 0 + xi * qCorner i 1) v = _ :=
      hF (atomBit π) i v
    have hFa : T.eval π.1 (atomBit π) ((1 - xi) * qCorner aIdx 0 + xi * qCorner aIdx 1) v = _ :=
      hF (atomBit π) aIdx v
    have hFa1 : T.eval π.1 1 ((1 - xi) * qCorner aIdx 0 + xi * qCorner aIdx 1) v = _ :=
      hF 1 aIdx v
    have hFa0 : T.eval π.1 0 ((1 - xi) * qCorner aIdx 0 + xi * qCorner aIdx 1) v = _ :=
      hF 0 aIdx v
    have hGi : T.eval π.1 (atomBit π)
        ((1 - xi) * qPrimeCorner mode t₀ t₁ qCorner i 0 +
          xi * qPrimeCorner mode t₀ t₁ qCorner i 1) v = _ :=
      hG (atomBit π) i v
    have hGa : T.eval π.1 (atomBit π)
        ((1 - xi) * qPrimeCorner mode t₀ t₁ qCorner aIdx 0 +
          xi * qPrimeCorner mode t₀ t₁ qCorner aIdx 1) v = _ :=
      hG (atomBit π) aIdx v
    have hPa := posteriorOp_affine
      (x := atomPredMass (if i = 0 then d₀ else d₁) π)
      (t := endpt t₀ t₁ i)
      (Z := basicControl (endpt t₀ t₁ i) (atomPredMass (if i = 0 then d₀ else d₁) π))
      (σ := mode.sigma) (v := v) (hG := hG (atomBit π) aIdx)
    simp only [hFi, hFa, hFa1, hFa0, hGi, hGa, hPa]
    ring
  · simp only [hcond, ↓reduceIte]
    ring

private lemma bernsteinXPart_affine_xi (T : CostTable) (mode : TestMode)
    (t₀ t₁ b₀ b₁ : ℝ) (qCorner : Fin 2 → Fin 2 → ℝ)
    {m₀ m₁ : Fin 11}
    (hq₀ : ∀ i r : Fin 2, qCorner i r ∈ Icc (exposureKnot m₀.castSucc) (exposureKnot m₀.succ))
    (hq₁ : ∀ i r : Fin 2, qPrimeCorner mode t₀ t₁ qCorner i r ∈
      Icc (exposureKnot m₁.castSucc) (exposureKnot m₁.succ))
    (i : Fin 2) (k : Fin 3) (X : ℝ) {xi : ℝ} (hxi : xi ∈ Icc (0 : ℝ) 1) :
    bernsteinXPart T mode t₀ t₁ b₀ b₁ qCorner i k X xi =
      (1 - xi) * bernsteinXPart T mode t₀ t₁ b₀ b₁ qCorner i k X 0 +
        xi * bernsteinXPart T mode t₀ t₁ b₀ b₁ qCorner i k X 1 := by
  have ha : ∀ a : Fin 2,
      T.evalBaseline ((1 - xi) * qCorner a 0 + xi * qCorner a 1) =
        (1 - xi) * T.evalBaseline (qCorner a 0) + xi * T.evalBaseline (qCorner a 1) :=
    fun a => costBase_affine T m₀ (hq₀ a 0) (hq₀ a 1) hxi
  have ha' : ∀ a : Fin 2,
      T.evalBaseline ((1 - xi) * qPrimeCorner mode t₀ t₁ qCorner a 0 +
          xi * qPrimeCorner mode t₀ t₁ qCorner a 1) =
        (1 - xi) * T.evalBaseline (qPrimeCorner mode t₀ t₁ qCorner a 0) +
          xi * T.evalBaseline (qPrimeCorner mode t₀ t₁ qCorner a 1) :=
    fun a => costBase_affine T m₁ (hq₁ a 0) (hq₁ a 1) hxi
  unfold bernsteinXPart
  simp only [qPrimeEnd, qEnd, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add]
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun aIdx _ => Finset.sum_congr rfl fun cIdx _ => ?_
  split_ifs
  · simp only [ha i, ha aIdx, ha' i, ha' aIdx]; ring
  · ring

private lemma bernsteinXPart_isAffine_X (T : CostTable) (mode : TestMode)
    (t₀ t₁ b₀ b₁ : ℝ) (qCorner : Fin 2 → Fin 2 → ℝ) (i : Fin 2) (k : Fin 3) (xi : ℝ) :
    ∃ α β : ℝ, ∀ X : ℝ, bernsteinXPart T mode t₀ t₁ b₀ b₁ qCorner i k X xi = α * X + β := by
  refine ⟨bernsteinXPart T mode t₀ t₁ b₀ b₁ qCorner i k 1 xi -
      bernsteinXPart T mode t₀ t₁ b₀ b₁ qCorner i k 0 xi,
    bernsteinXPart T mode t₀ t₁ b₀ b₁ qCorner i k 0 xi, fun X => ?_⟩
  simp only [bernsteinXPart]
  rw [← sub_div, div_mul_eq_mul_div, ← add_div]
  congr 1
  simp only [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun aIdx _ => Finset.sum_congr rfl fun cIdx _ => ?_
  by_cases hcond : aIdx.val + cIdx.val = k.val <;> simp only [hcond, ↓reduceIte] <;> ring

private lemma posteriorOp_step_marked {G : ℝ → ℝ}
    (hG_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) G)
    (hG_lip : ∀ v v' : ℝ, 0 ≤ v → v ≤ v' → v' ≤ 1 → G v' - G v ≤ v' - v)
    {t₀ t₁ x₀ x₁ lam s v : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁)
    (hx₀ : 0 ≤ x₀) (hxt₀ : x₀ + t₀ ≤ 1) (hx₁ : 0 ≤ x₁) (hxt₁ : x₁ + t₁ ≤ 1)
    (hlam : lam ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    ((1 - lam) * basicControl t₀ x₀ (1 - v) + lam * basicControl t₁ x₁ (1 - v)) -
      s * ((1 - lam) * posteriorOp x₀ t₀ (basicControl t₀ x₀) 1 G v +
        lam * posteriorOp x₁ t₁ (basicControl t₁ x₁) 1 G v) ≤
    basicControl ((1 - lam) * t₀ + lam * t₁) ((1 - lam) * x₀ + lam * x₁) (1 - v) -
      s * posteriorOp ((1 - lam) * x₀ + lam * x₁) ((1 - lam) * t₀ + lam * t₁)
        (basicControl ((1 - lam) * t₀ + lam * t₁) ((1 - lam) * x₀ + lam * x₁)) 1 G v := by
  set r := 1 - v
  set tl := (1 - lam) * t₀ + lam * t₁
  set xl := (1 - lam) * x₀ + lam * x₁
  set z₀ := basicControl t₀ x₀ r
  set z₁ := basicControl t₁ x₁ r
  set zl := basicControl tl xl r
  set zbar := (1 - lam) * z₀ + lam * z₁
  have hr : r ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hv.2, by linarith [hv.1]⟩
  have htl_nn : 0 ≤ tl := by simp only [tl]; nlinarith [hlam.1, hlam.2]
  have hxl_nn : 0 ≤ xl := by simp only [xl]; nlinarith [hlam.1, hlam.2]
  have hxtl : xl + tl ≤ 1 := by simp only [xl, tl]; nlinarith [hlam.1, hlam.2]
  have hb0_z := basicControl_bounds ht₀ hx₀ hxt₀ hr
  have hb1_z := basicControl_bounds ht₁ hx₁ hxt₁ hr
  have hbl_z := basicControl_bounds htl_nn hxl_nn hxtl hr
  have hz_le : zbar ≤ zl := basicControl_concave hlam
  have hp1 := perspective_convex hG_conv hlam hx₀ hx₁
    (w₀ := (x₀ + t₀) * r - z₀) (w₁ := (x₁ + t₁) * r - z₁)
    ⟨hb0_z.1, hb0_z.2.1⟩ ⟨hb1_z.1, hb1_z.2.1⟩
  have h1x₀ : 0 ≤ 1 - x₀ := by linarith
  have h1x₁ : 0 ≤ 1 - x₁ := by linarith
  have hw0_lo : 0 ≤ (1 - (x₀ + t₀)) * r := mul_nonneg (by linarith) hr.1
  have hw0_hi : (1 - (x₀ + t₀)) * r ≤ 1 - x₀ := by nlinarith [hr.1, hr.2]
  have hw1_lo : 0 ≤ (1 - (x₁ + t₁)) * r := mul_nonneg (by linarith) hr.1
  have hw1_hi : (1 - (x₁ + t₁)) * r ≤ 1 - x₁ := by nlinarith [hr.1, hr.2]
  have hp0 := perspective_convex hG_conv hlam h1x₀ h1x₁ ⟨hw0_lo, hw0_hi⟩ ⟨hw1_lo, hw1_hi⟩
  have heq_p1 : (1 - lam) * x₀ + lam * x₁ = xl := rfl
  have heq_w1 : (1 - lam) * ((x₀ + t₀) * r - z₀) + lam * ((x₁ + t₁) * r - z₁) =
      (xl + tl) * r - zbar := by simp only [xl, tl, zbar]; ring
  have heq_p0 : (1 - lam) * (1 - x₀) + lam * (1 - x₁) = 1 - xl := by simp only [xl]; ring
  have heq_w0 : (1 - lam) * ((1 - (x₀ + t₀)) * r) + lam * ((1 - (x₁ + t₁)) * r) =
      (1 - (xl + tl)) * r := by simp only [xl, tl]; ring
  rw [heq_p1, heq_w1] at hp1
  rw [heq_p0, heq_w0] at hp0
  have hlip : xl * G (1 - ((xl + tl) * r - zl) / xl) -
      xl * G (1 - ((xl + tl) * r - zbar) / xl) ≤ zl - zbar := by
    rcases eq_or_lt_of_le hxl_nn with hxz | hxpos
    · rw [← hxz]; simp only [zero_mul, sub_zero]; linarith
    · have hwb_hi : (xl + tl) * r - zbar ≤ xl := by
        rw [← heq_w1]; simp only [xl]
        exact add_le_add
          (mul_le_mul_of_nonneg_left hb0_z.2.1 (sub_nonneg.mpr hlam.2))
          (mul_le_mul_of_nonneg_left hb1_z.2.1 hlam.1)
      have hu1 : ((xl + tl) * r - zbar) / xl ≤ 1 := (div_le_one hxpos).mpr hwb_hi
      have hu2 : ((xl + tl) * r - zl) / xl ≤ ((xl + tl) * r - zbar) / xl :=
        div_le_div_of_nonneg_right (by linarith only [hz_le]) hxpos.le
      have hu3 : 0 ≤ ((xl + tl) * r - zl) / xl :=
        div_nonneg (show 0 ≤ (xl + tl) * r - zl from hbl_z.1) hxpos.le
      have hstep := hG_lip
        (1 - ((xl + tl) * r - zbar) / xl)
        (1 - ((xl + tl) * r - zl) / xl)
        (by linarith only [hu1]) (by linarith only [hu2]) (by linarith only [hu3])
      have hmul := mul_le_mul_of_nonneg_left hstep hxpos.le
      calc xl * G (1 - ((xl + tl) * r - zl) / xl) - xl * G (1 - ((xl + tl) * r - zbar) / xl)
          = xl * (G (1 - ((xl + tl) * r - zl) / xl) - G (1 - ((xl + tl) * r - zbar) / xl)) := by ring
        _ ≤ xl * ((1 - ((xl + tl) * r - zl) / xl) - (1 - ((xl + tl) * r - zbar) / xl)) := hmul
        _ = zl - zbar := by
            rw [sub_sub_sub_cancel_left, ← sub_div, mul_div_cancel₀ _ hxpos.ne']; ring
  have hP : posteriorOp xl tl (basicControl tl xl) 1 G v -
      ((1 - lam) * posteriorOp x₀ t₀ (basicControl t₀ x₀) 1 G v +
        lam * posteriorOp x₁ t₁ (basicControl t₁ x₁) 1 G v) ≤ zl - zbar := by
    simp only [posteriorOp, branchCoverage1, branchCoverage0, sub_self, zero_mul, add_zero]
    change xl * G (1 - ((xl + tl) * r - zl) / xl) +
        (1 - xl) * G (1 - (1 - (xl + tl)) * r / (1 - xl)) -
      ((1 - lam) * (x₀ * G (1 - ((x₀ + t₀) * r - z₀) / x₀) +
          (1 - x₀) * G (1 - (1 - (x₀ + t₀)) * r / (1 - x₀))) +
        lam * (x₁ * G (1 - ((x₁ + t₁) * r - z₁) / x₁) +
          (1 - x₁) * G (1 - (1 - (x₁ + t₁)) * r / (1 - x₁)))) ≤
      zl - zbar
    simp only [mul_add]
    linarith only [hp1, hp0, hlip]
  have hsl : s * (posteriorOp xl tl (basicControl tl xl) 1 G v -
      ((1 - lam) * posteriorOp x₀ t₀ (basicControl t₀ x₀) 1 G v +
        lam * posteriorOp x₁ t₁ (basicControl t₁ x₁) 1 G v)) ≤ zl - zbar :=
    (mul_le_mul_of_nonneg_left hP hs.1).trans (by nlinarith only [hs.2, hz_le])
  rw [mul_sub] at hsl
  linarith only [hsl]

private lemma posteriorOp_step_unmarked {G : ℝ → ℝ}
    (hG_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) G)
    {t₀ t₁ x₀ x₁ lam v : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁)
    (hx₀ : 0 ≤ x₀) (hxt₀ : x₀ + t₀ ≤ 1) (hx₁ : 0 ≤ x₁) (hxt₁ : x₁ + t₁ ≤ 1)
    (hlam : lam ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (hzl : basicControl ((1 - lam) * t₀ + lam * t₁) ((1 - lam) * x₀ + lam * x₁) (1 - v) =
      (1 - lam) * basicControl t₀ x₀ (1 - v) + lam * basicControl t₁ x₁ (1 - v)) :
    posteriorOp ((1 - lam) * x₀ + lam * x₁) ((1 - lam) * t₀ + lam * t₁)
        (basicControl ((1 - lam) * t₀ + lam * t₁) ((1 - lam) * x₀ + lam * x₁)) 0 G v ≤
      (1 - lam) * posteriorOp x₀ t₀ (basicControl t₀ x₀) 0 G v +
        lam * posteriorOp x₁ t₁ (basicControl t₁ x₁) 0 G v := by
  set r := 1 - v
  set tl := (1 - lam) * t₀ + lam * t₁
  set xl := (1 - lam) * x₀ + lam * x₁
  set z₀ := basicControl t₀ x₀ r
  set z₁ := basicControl t₁ x₁ r
  set zl := basicControl tl xl r
  have hr : r ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hv.2, by linarith [hv.1]⟩
  have hb0_z := basicControl_bounds ht₀ hx₀ hxt₀ hr
  have hb1_z := basicControl_bounds ht₁ hx₁ hxt₁ hr
  have hp1 := perspective_convex hG_conv hlam hx₀ hx₁
    (w₀ := (x₀ + t₀) * r - z₀) (w₁ := (x₁ + t₁) * r - z₁)
    ⟨hb0_z.1, hb0_z.2.1⟩ ⟨hb1_z.1, hb1_z.2.1⟩
  have h1x₀ : 0 ≤ 1 - x₀ := by linarith
  have h1x₁ : 0 ≤ 1 - x₁ := by linarith
  have hp0 := perspective_convex hG_conv hlam h1x₀ h1x₁
    (w₀ := (1 - (x₀ + t₀)) * r + z₀) (w₁ := (1 - (x₁ + t₁)) * r + z₁)
    ⟨hb0_z.2.2.1, hb0_z.2.2.2⟩ ⟨hb1_z.2.2.1, hb1_z.2.2.2⟩
  have hzl' : zl = (1 - lam) * z₀ + lam * z₁ := hzl
  have heq_p1 : (1 - lam) * x₀ + lam * x₁ = xl := rfl
  have heq_w1 : (1 - lam) * ((x₀ + t₀) * r - z₀) + lam * ((x₁ + t₁) * r - z₁) =
      (xl + tl) * r - zl := by rw [hzl']; simp only [xl, tl]; ring
  have heq_p0 : (1 - lam) * (1 - x₀) + lam * (1 - x₁) = 1 - xl := by simp only [xl]; ring
  have heq_w0 : (1 - lam) * ((1 - (x₀ + t₀)) * r + z₀) + lam * ((1 - (x₁ + t₁)) * r + z₁) =
      (1 - (xl + tl)) * r + zl := by rw [hzl']; simp only [xl, tl]; ring
  rw [heq_p1, heq_w1] at hp1
  rw [heq_p0, heq_w0] at hp0
  simp only [posteriorOp, branchCoverage1, branchCoverage0, sub_zero, one_mul]
  change xl * G (1 - ((xl + tl) * r - zl) / xl) +
      (1 - xl) * G (1 - ((1 - (xl + tl)) * r + zl) / (1 - xl)) ≤
    (1 - lam) * (x₀ * G (1 - ((x₀ + t₀) * r - z₀) / x₀) +
        (1 - x₀) * G (1 - ((1 - (x₀ + t₀)) * r + z₀) / (1 - x₀))) +
      lam * (x₁ * G (1 - ((x₁ + t₁) * r - z₁) / x₁) +
        (1 - x₁) * G (1 - ((1 - (x₁ + t₁)) * r + z₁) / (1 - x₁)))
  linarith

end Proof_clm_b1_regrouped_poly

set_option maxHeartbeats 800000

open ClmB1RegroupedPoly Proof_clm_b1_regrouped_poly Set

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_b1_regrouped_poly (h_lem_7_1 : S_lem_7_1) (h_clm_a1_tilted_old_rival : S_clm_a1_tilted_old_rival) (h_clm_a2_lower_poly : S_clm_a2_lower_poly) (h_clm_a3_envelope_split : S_clm_a3_envelope_split) (h_clm_a3_bernstein_cell : S_clm_a3_bernstein_cell) (h_clm_b1_cuts : S_clm_b1_cuts) : S_clm_b1_regrouped_poly := by
  clear h_lem_7_1 h_clm_a1_tilted_old_rival h_clm_a2_lower_poly h_clm_a3_bernstein_cell h_clm_b1_cuts
  intro T γ mode m t₀ t₁ b₀ b₁ d₀ d₁ B qCorner m₀
    hT ht0 ht01 ht1 hb0 hb1 hd0_nn hd1_nn hd0_sum hd1_sum hq_mem hmode
  dsimp only
  rcases qPrimeCorner_mem hq_mem hmode with ⟨m₁, hqp_mem⟩
  have hc_bounds : 0 ≤ mode.tiltC ∧ mode.tiltC ≤ 4 := by
    cases mode <;> norm_num [TestMode.tiltC]
  have ht_end : ∀ i : Fin 2, 0 ≤ endpt t₀ t₁ i ∧ endpt t₀ t₁ i ≤ 1 := by
    intro i; fin_cases i <;> simp [endpt] <;> constructor <;> linarith
  have hd_end_nn : ∀ (i : Fin 2) (r : Fin m), 0 ≤ (if i = 0 then d₀ else d₁) r := by
    intro i r; fin_cases i <;> simp [hd0_nn, hd1_nn]
  have hd_end_sum : ∀ i : Fin 2, ∑ r : Fin m, (if i = 0 then d₀ else d₁) r = 1 - endpt t₀ t₁ i := by
    intro i; fin_cases i <;> simp [endpt, hd0_sum, hd1_sum]
  -- Part (1): Tilting distribution validity and eq. (29)
  have hw_end_nn : ∀ i : Fin 2, ∀ A : Unit ⊕ Fin m,
      0 ≤ endpointOldRivalWeights mode t₀ t₁ d₀ d₁ i A := by
    intro i A
    rcases ht_end i with ⟨hti0, hti1⟩
    cases A with
    | inl u =>
      simp only [endpointOldRivalWeights]
      have hsq : endpt t₀ t₁ i * (1 - endpt t₀ t₁ i) ≤ 1 / 4 := by
        nlinarith [sq_nonneg (2 * endpt t₀ t₁ i - 1)]
      nlinarith [mul_nonneg hti0 (sub_nonneg.mpr hti1), hc_bounds.1, hc_bounds.2]
    | inr r =>
      simp only [endpointOldRivalWeights]
      exact mul_nonneg (mul_nonneg hc_bounds.1 hti0) (hd_end_nn i r)
  have hw_end_sum : ∀ i : Fin 2, ∑ A : Unit ⊕ Fin m,
      endpointOldRivalWeights mode t₀ t₁ d₀ d₁ i A = 1 := by
    intro i
    rw [Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [endpointOldRivalWeights, ← Finset.mul_sum, hd_end_sum i]
    ring
  have hw_interp_nn : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ A : Unit ⊕ Fin m,
      0 ≤ interpOldRivalWeights mode t₀ t₁ d₀ d₁ lam A := fun lam hlam A =>
    add_nonneg (mul_nonneg (sub_nonneg.mpr hlam.2) (hw_end_nn 0 A))
      (mul_nonneg hlam.1 (hw_end_nn 1 A))
  have hw_interp_sum : ∀ lam ∈ Icc (0 : ℝ) 1, ∑ A : Unit ⊕ Fin m,
      interpOldRivalWeights mode t₀ t₁ d₀ d₁ lam A = 1 := by
    intro lam _
    simp only [interpOldRivalWeights, Finset.sum_add_distrib, ← Finset.mul_sum, hw_end_sum]
    ring
  have htilt_id : ∀ (i : Fin 2) (π : Atom m) (v lam xi : ℝ),
      (∑ A : Unit ⊕ Fin m,
        endpointOldRivalWeights mode t₀ t₁ d₀ d₁ i A *
          T.eval π.1 (oldRivalBit A π) (qCell qCorner lam xi) v) -
        T.eval π.1 (atomBit π) (qCell qCorner lam xi) v =
        mode.tiltC * endpt t₀ t₁ i *
          (atomPredMass (if i = 0 then d₀ else d₁) π -
            (1 - endpt t₀ t₁ i) * (if atomBit π = 1 then (1 : ℝ) else 0)) *
          (T.eval π.1 1 (qCell qCorner lam xi) v - T.eval π.1 0 (qCell qCorner lam xi) v) := by
    intro i π v lam xi
    set qv := qCell qCorner lam xi
    rw [Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [endpointOldRivalWeights, oldRivalBit]
    have hsplit : ∀ r : Fin m,
        T.eval π.1 (if r ∈ π.2.1 then 1 else 0) qv v =
          (if r ∈ π.2.1 then (1 : ℝ) else 0) * (T.eval π.1 1 qv v - T.eval π.1 0 qv v) +
            T.eval π.1 0 qv v := by
      intro r; split_ifs <;> ring
    have hsum_r : ∑ r : Fin m,
        mode.tiltC * endpt t₀ t₁ i * (if i = 0 then d₀ else d₁) r *
          T.eval π.1 (if r ∈ π.2.1 then 1 else 0) qv v =
        mode.tiltC * endpt t₀ t₁ i *
          (atomPredMass (if i = 0 then d₀ else d₁) π * (T.eval π.1 1 qv v - T.eval π.1 0 qv v) +
            (1 - endpt t₀ t₁ i) * T.eval π.1 0 qv v) := by
      simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
      have ha : ∑ r : Fin m,
          mode.tiltC * endpt t₀ t₁ i * (if i = 0 then d₀ else d₁) r *
            ((if r ∈ π.2.1 then (1 : ℝ) else 0) * (T.eval π.1 1 qv v - T.eval π.1 0 qv v)) =
          mode.tiltC * endpt t₀ t₁ i *
            (atomPredMass (if i = 0 then d₀ else d₁) π *
              (T.eval π.1 1 qv v - T.eval π.1 0 qv v)) := by
        rw [show (∑ r : Fin m,
            mode.tiltC * endpt t₀ t₁ i * (if i = 0 then d₀ else d₁) r *
              ((if r ∈ π.2.1 then (1 : ℝ) else 0) * (T.eval π.1 1 qv v - T.eval π.1 0 qv v))) =
            mode.tiltC * endpt t₀ t₁ i *
              ((∑ r : Fin m, if r ∈ π.2.1 then (if i = 0 then d₀ else d₁) r else 0) *
                (T.eval π.1 1 qv v - T.eval π.1 0 qv v)) by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs <;> ring]
        simp [atomPredMass]
      have hb : ∑ r : Fin m,
          mode.tiltC * endpt t₀ t₁ i * (if i = 0 then d₀ else d₁) r * T.eval π.1 0 qv v =
          mode.tiltC * endpt t₀ t₁ i * ((1 - endpt t₀ t₁ i) * T.eval π.1 0 qv v) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hd_end_sum i]
        ring
      rw [ha, hb]
    rw [hsum_r]
    have heB : T.eval π.1 (atomBit π) qv v - T.eval π.1 0 qv v =
        (if atomBit π = 1 then (1 : ℝ) else 0) * (T.eval π.1 1 qv v - T.eval π.1 0 qv v) := by
      generalize atomBit π = eB
      fin_cases eB <;> simp
    linarith [show (1 - mode.tiltC * endpt t₀ t₁ i * (1 - endpt t₀ t₁ i)) *
        T.eval π.1 (atomBit π) qv v +
      mode.tiltC * endpt t₀ t₁ i *
        (atomPredMass (if i = 0 then d₀ else d₁) π * (T.eval π.1 1 qv v - T.eval π.1 0 qv v) +
          (1 - endpt t₀ t₁ i) * T.eval π.1 0 qv v) -
      T.eval π.1 (atomBit π) qv v -
      mode.tiltC * endpt t₀ t₁ i *
        (atomPredMass (if i = 0 then d₀ else d₁) π -
          (1 - endpt t₀ t₁ i) * (if atomBit π = 1 then (1 : ℝ) else 0)) *
        (T.eval π.1 1 qv v - T.eval π.1 0 qv v) =
      mode.tiltC * endpt t₀ t₁ i * (1 - endpt t₀ t₁ i) *
        ((if atomBit π = 1 then (1 : ℝ) else 0) * (T.eval π.1 1 qv v - T.eval π.1 0 qv v) -
          (T.eval π.1 (atomBit π) qv v - T.eval π.1 0 qv v)) by ring,
      show mode.tiltC * endpt t₀ t₁ i * (1 - endpt t₀ t₁ i) *
        ((if atomBit π = 1 then (1 : ℝ) else 0) * (T.eval π.1 1 qv v - T.eval π.1 0 qv v) -
          (T.eval π.1 (atomBit π) qv v - T.eval π.1 0 qv v)) = 0 by rw [heB, sub_self, mul_zero]]
  -- Part (2a): Algebraic regrouping identity
  have hregroup : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ xi ∈ Icc (0 : ℝ) 1,
      ∀ (π : Atom m) (v X : ℝ),
        (1 - lam) * regroupedTi T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner 0 π v X lam xi +
          lam * regroupedTi T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner 1 π v X lam xi =
        mode.sigma * (((1 - lam) * basicControl t₀ (atomPredMass d₀ π) (1 - v) +
            lam * basicControl t₁ (atomPredMass d₁ π) (1 - v)) - γ * interp1 b₀ b₁ lam) +
          (∑ A : Unit ⊕ Fin m, interpOldRivalWeights mode t₀ t₁ d₀ d₁ lam A *
            T.eval π.1 (oldRivalBit A π) (qCell qCorner lam xi) v) -
          T.evalBaseline (qCell qCorner lam xi) * X -
          (1 - interp1 b₀ b₁ lam) *
            (((1 - lam) * posteriorOp (atomPredMass d₀ π) t₀
                (basicControl t₀ (atomPredMass d₀ π)) mode.sigma
                (fun u => T.eval π.1 (atomBit π) (qPrimeCell mode t₀ t₁ qCorner lam xi) u) v +
              lam * posteriorOp (atomPredMass d₁ π) t₁
                (basicControl t₁ (atomPredMass d₁ π)) mode.sigma
                (fun u => T.eval π.1 (atomBit π) (qPrimeCell mode t₀ t₁ qCorner lam xi) u) v) -
              T.evalBaseline (qPrimeCell mode t₀ t₁ qCorner lam xi) *
                indepCoverageUpdate X (interp1 t₀ t₁ lam) mode.sigma) := by
    intro lam hlam xi hxi π v X
    have hF := costEval_affine T π.1 (atomBit π) v m₀ (qEnd_mem hq_mem 0 hxi)
      (qEnd_mem hq_mem 1 hxi) hlam
    have hG := costEval_affine T π.1 (atomBit π) v m₁ (qEnd_mem hqp_mem 0 hxi)
      (qEnd_mem hqp_mem 1 hxi) hlam
    have ha := costBase_affine T m₀ (qEnd_mem hq_mem 0 hxi) (qEnd_mem hq_mem 1 hxi) hlam
    have ha' := costBase_affine T m₁ (qEnd_mem hqp_mem 0 hxi) (qEnd_mem hqp_mem 1 hxi) hlam
    have ht0_id := htilt_id 0 π v lam xi
    have ht1_id := htilt_id 1 π v lam xi
    simp only [endpt, ↓reduceIte, one_ne_zero] at ht0_id ht1_id
    unfold regroupedTi
    simp only [endpt, ↓reduceIte, one_ne_zero]
    rw [← ht0_id, ← ht1_id]
    simp only [interpOldRivalWeights, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
      interp1, indepCoverageUpdate]
    simp only [qPrimeCell, qPrimeEnd] at hG ha' ⊢
    simp only [qCell] at hF ha ⊢
    rw [hF, hG, ha, ha']
    ring
  -- Part (2b): Pointwise lower bound
  have hpt_le : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ xi ∈ Icc (0 : ℝ) 1,
      ∀ (π : Atom m) (v : ℝ), v ∈ Icc (0 : ℝ) 1 → ∀ X : ℝ,
        (1 - lam) * regroupedTi T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner 0 π v X lam xi +
          lam * regroupedTi T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner 1 π v X lam xi ≤
        ∑ A : Unit ⊕ Fin m, interpOldRivalWeights mode t₀ t₁ d₀ d₁ lam A *
          localScoreWithGamma γ T π.1 (oldRivalBit A π) (atomBit π)
            (atomPredMass (fun r => interp1 (d₀ r) (d₁ r) lam) π) (interp1 t₀ t₁ lam)
            (basicControl (interp1 t₀ t₁ lam)
              (atomPredMass (fun r => interp1 (d₀ r) (d₁ r) lam) π))
            (qCell qCorner lam xi) X (interp1 b₀ b₁ lam) (1 - interp1 b₀ b₁ lam) mode.sigma v := by
    intro lam hlam xi hxi π v hv X
    rw [hregroup lam hlam xi hxi π v X]
    set x₀ := atomPredMass d₀ π
    set x₁ := atomPredMass d₁ π
    set xl := atomPredMass (fun r => interp1 (d₀ r) (d₁ r) lam) π
    have hxl_eq : xl = (1 - lam) * x₀ + lam * x₁ := by
      simp [xl, x₀, x₁, atomPredMass, interp1, Finset.sum_add_distrib, ← Finset.mul_sum]
    set tl := interp1 t₀ t₁ lam
    set bl := interp1 b₀ b₁ lam
    set sl := 1 - bl
    have hbl_mem : bl ∈ Icc (0 : ℝ) 1 := interp_mem_Icc hb0 hb1 hlam
    have hsl0 : 0 ≤ sl := sub_nonneg.mpr hbl_mem.2
    have hsl1 : sl ≤ 1 := by linarith [hbl_mem.1]
    have hx₀_b := atomPredMass_bounds hd0_nn hd0_sum π
    have hx₁_b := atomPredMass_bounds hd1_nn hd1_sum π
    have ht1_nn : 0 ≤ t₁ := ht0.trans ht01
    have htl_nn : 0 ≤ tl := by simp only [tl, interp1]; nlinarith [hlam.1, hlam.2]
    have hxl_nn : 0 ≤ xl := by rw [hxl_eq]; nlinarith [hlam.1, hlam.2, hx₀_b.1, hx₁_b.1]
    have hxtl : xl + tl ≤ 1 := by
      rw [hxl_eq]; simp only [tl, interp1]; nlinarith [hlam.1, hlam.2, hx₀_b.2, hx₁_b.2]
    have hr : 1 - v ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hv.2, by linarith [hv.1]⟩
    have hrhs : ∑ A : Unit ⊕ Fin m, interpOldRivalWeights mode t₀ t₁ d₀ d₁ lam A *
        localScoreWithGamma γ T π.1 (oldRivalBit A π) (atomBit π) xl tl
          (basicControl tl xl) (qCell qCorner lam xi) X bl sl mode.sigma v =
        mode.sigma * (basicControl tl xl (1 - v) - γ * bl) +
          (∑ A : Unit ⊕ Fin m, interpOldRivalWeights mode t₀ t₁ d₀ d₁ lam A *
            T.eval π.1 (oldRivalBit A π) (qCell qCorner lam xi) v) -
          T.evalBaseline (qCell qCorner lam xi) * X -
          sl * (posteriorOp xl tl (basicControl tl xl) mode.sigma
              (T.eval π.1 (atomBit π) (exposureUpdate (qCell qCorner lam xi) tl mode.sigma)) v -
            T.evalBaseline (exposureUpdate (qCell qCorner lam xi) tl mode.sigma) *
              indepCoverageUpdate X tl mode.sigma) := by
      have hbs : bl + sl = 1 := by simp [sl]
      have h1 := hw_interp_sum lam hlam
      simp only [localScoreWithGamma, hbs, one_mul, mul_sub, mul_add, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul]
      ring
    rw [hrhs]
    have hqp_in : qPrimeCell mode t₀ t₁ qCorner lam xi ∈ Icc (0 : ℝ) maxExposure :=
      exposureKnot_interval_subset m₁ (qCell_mem hqp_mem hlam hxi)
    have hG_valid := hT.2.2 π.1 (atomBit π) (qPrimeCell mode t₀ t₁ qCorner lam xi) hqp_in
    cases mode with
    | markedCont =>
      have hqeq := qPrimeCell_eq_update_marked hmode.choose_spec.2 hlam hxi
      simp only [TestMode.sigma, one_mul]
      rw [← hqeq]
      have hstep := posteriorOp_step_marked hG_valid.2.1
        (fun u₁ u₂ hu₁ h12 hu₂ => (hG_valid.2.2 u₁ u₂ hu₁ h12 hu₂).2)
        ht0 ht1_nn hx₀_b.1 hx₀_b.2 hx₁_b.1 hx₁_b.2 hlam ⟨hsl0, hsl1⟩ hv
      have hstep' :
          ((1 - lam) * basicControl t₀ x₀ (1 - v) + lam * basicControl t₁ x₁ (1 - v)) -
            sl * ((1 - lam) * posteriorOp x₀ t₀ (basicControl t₀ x₀) 1
                (fun u => T.eval π.1 (atomBit π)
                  (qPrimeCell .markedCont t₀ t₁ qCorner lam xi) u) v +
              lam * posteriorOp x₁ t₁ (basicControl t₁ x₁) 1
                (fun u => T.eval π.1 (atomBit π)
                  (qPrimeCell .markedCont t₀ t₁ qCorner lam xi) u) v) ≤
          basicControl tl xl (1 - v) -
            sl * posteriorOp xl tl (basicControl tl xl) 1
              (T.eval π.1 (atomBit π) (qPrimeCell .markedCont t₀ t₁ qCorner lam xi)) v := by
        simpa only [tl, interp1, hxl_eq] using hstep
      rw [mul_sub sl, mul_sub sl]
      linarith [hstep']
    | unmarkedCont =>
      have hq_in : qCell qCorner lam xi ∈ Icc (0 : ℝ) maxExposure :=
        exposureKnot_interval_subset m₀ (qCell_mem hq_mem hlam hxi)
      have hqeq : exposureUpdate (qCell qCorner lam xi) tl 0 =
          qPrimeCell .unmarkedCont t₀ t₁ qCorner lam xi := by
        simp only [exposureUpdate, exposureCap_eq_maxExposure, zero_mul, add_zero,
          min_eq_right hq_in.2]
        simp only [qPrimeCell, qCell, qEnd, qPrimeCorner]
      simp only [TestMode.sigma, zero_mul, zero_add]
      rw [hqeq]
      rcases hmode π.2.1 v hv with ⟨α, β, haff⟩
      have haff0 := haff 0 ⟨le_rfl, zero_le_one⟩
      have haff1 := haff 1 ⟨zero_le_one, le_rfl⟩
      have haffl := haff lam hlam
      have hzl_eq :
          basicControl ((1 - lam) * t₀ + lam * t₁) ((1 - lam) * x₀ + lam * x₁) (1 - v) =
          (1 - lam) * basicControl t₀ x₀ (1 - v) + lam * basicControl t₁ x₁ (1 - v) := by
        have hs0 : (∑ r ∈ π.2.1, d₀ r) = x₀ := rfl
        have hs1 : (∑ r ∈ π.2.1, d₁ r) = x₁ := rfl
        simp only [interp1, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add,
          hs0, hs1] at haff0 haff1
        simp only [interp1, hs0, hs1] at haffl
        rw [haffl, haff0, haff1]
        ring
      have hstep := posteriorOp_step_unmarked hG_valid.2.1
        ht0 ht1_nn hx₀_b.1 hx₀_b.2 hx₁_b.1 hx₁_b.2 hlam hv hzl_eq
      have hstep' :
          posteriorOp xl tl (basicControl tl xl) 0
              (T.eval π.1 (atomBit π) (qPrimeCell .unmarkedCont t₀ t₁ qCorner lam xi)) v ≤
            (1 - lam) * posteriorOp x₀ t₀ (basicControl t₀ x₀) 0
              (fun u => T.eval π.1 (atomBit π)
                (qPrimeCell .unmarkedCont t₀ t₁ qCorner lam xi) u) v +
            lam * posteriorOp x₁ t₁ (basicControl t₁ x₁) 0
              (fun u => T.eval π.1 (atomBit π)
                (qPrimeCell .unmarkedCont t₀ t₁ qCorner lam xi) u) v := by
        simpa only [tl, interp1, hxl_eq] using hstep
      have hsl_le := mul_le_mul_of_nonneg_left hstep' hsl0
      rw [mul_sub sl, mul_sub sl]
      linarith [hsl_le]
    | terminal =>
      rcases hmode with ⟨rfl, rfl, rfl, rfl, rfl, _⟩
      have htl' : tl = sec7M := by simp only [tl, interp1]; ring
      have hbl' : bl = 1 := by simp only [bl, interp1]; ring
      have hsl' : sl = 0 := by simp only [sl, hbl', sub_self]
      have hx10 : x₁ = x₀ := rfl
      have hxl' : xl = x₀ := by rw [hxl_eq, hx10]; ring
      rw [htl', hbl', hsl', hxl', hx10]
      simp only [TestMode.sigma, one_mul, zero_mul, sub_zero]
      linarith [show (1 - lam) * basicControl sec7M x₀ (1 - v) +
        lam * basicControl sec7M x₀ (1 - v) = basicControl sec7M x₀ (1 - v) by ring]
  -- Part (2c): Expectation lower bound against `testValueFromExpWithGamma`
  have hexp_le : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ xi ∈ Icc (0 : ℝ) 1,
      ∀ X ∈ Icc (exposureLower (qCell qCorner lam xi)) (exposureUpper (qCell qCorner lam xi)),
      ∀ ν : Atom m → Fin (meshN + 1) → ℝ,
        ValidMeshLaws X (exposureUpper (qCell qCorner lam xi)) ν →
        ∑ π : Atom m, atomWeight m B π *
          ∑ mv : Fin (meshN + 1), ν π mv *
            ((1 - lam) * regroupedTi T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner 0 π
                (meshPoint mv.val) X lam xi +
              lam * regroupedTi T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner 1 π
                (meshPoint mv.val) X lam xi) ≤
        testValueFromExpWithGamma γ T (Finset.univ : Finset (Unit ⊕ Fin m))
          Finset.univ_nonempty (qCell qCorner lam xi) X (interp1 t₀ t₁ lam)
          (interp1 b₀ b₁ lam) (1 - interp1 b₀ b₁ lam) mode.sigma
          (∑ π : Atom m, atomWeight m B π *
            ∑ mv : Fin (meshN + 1), ν π mv *
              basicControl (interp1 t₀ t₁ lam)
                (atomPredMass (fun r => interp1 (d₀ r) (d₁ r) lam) π)
                (1 - meshPoint mv.val))
          (fun A : Unit ⊕ Fin m =>
            ∑ π : Atom m, atomWeight m B π *
              ∑ mv : Fin (meshN + 1), ν π mv *
                T.eval π.1 (oldRivalBit A π) (qCell qCorner lam xi) (meshPoint mv.val))
          (fun B' : Unit ⊕ Fin m =>
            ∑ π : Atom m, atomWeight m B π *
              ∑ mv : Fin (meshN + 1), ν π mv *
                posteriorOp (atomPredMass (fun r => interp1 (d₀ r) (d₁ r) lam) π)
                  (interp1 t₀ t₁ lam)
                  (basicControl (interp1 t₀ t₁ lam)
                    (atomPredMass (fun r => interp1 (d₀ r) (d₁ r) lam) π))
                  mode.sigma
                  (fun u => T.eval π.1 (oldRivalBit B' π)
                    (exposureUpdate (qCell qCorner lam xi) (interp1 t₀ t₁ lam) mode.sigma) u)
                  (meshPoint mv.val))
          (Sum.inl ()) := by
    intro lam hlam xi hxi X _ ν hν
    have hstep1 : ∑ π : Atom m, atomWeight m B π *
        ∑ mv : Fin (meshN + 1), ν π mv *
          ((1 - lam) * regroupedTi T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner 0 π
              (meshPoint mv.val) X lam xi +
            lam * regroupedTi T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner 1 π
              (meshPoint mv.val) X lam xi) ≤
        ∑ π : Atom m, atomWeight m B π *
          ∑ mv : Fin (meshN + 1), ν π mv *
            ∑ A : Unit ⊕ Fin m, interpOldRivalWeights mode t₀ t₁ d₀ d₁ lam A *
              localScoreWithGamma γ T π.1 (oldRivalBit A π) (atomBit π)
                (atomPredMass (fun r => interp1 (d₀ r) (d₁ r) lam) π) (interp1 t₀ t₁ lam)
                (basicControl (interp1 t₀ t₁ lam)
                  (atomPredMass (fun r => interp1 (d₀ r) (d₁ r) lam) π))
                (qCell qCorner lam xi) X (interp1 b₀ b₁ lam) (1 - interp1 b₀ b₁ lam) mode.sigma
                (meshPoint mv.val) :=
      Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun mv _ => mul_le_mul_of_nonneg_left
          (hpt_le lam hlam xi hxi π (meshPoint mv.val) (meshPoint_mem_Icc (by omega)) X)
          (hν.1 π mv))
        (atomWeight_nonneg m B π)
    refine hstep1.trans ?_
    let E : (Atom m → Fin (meshN + 1) → ℝ) → ℝ := fun f =>
      ∑ π : Atom m, atomWeight m B π * ∑ mv : Fin (meshN + 1), ν π mv * f π mv
    have E_add : ∀ f g, E (fun π mv => f π mv + g π mv) = E f + E g := fun f g => by
      simp [E, mul_add, Finset.sum_add_distrib]
    have E_sub : ∀ f g, E (fun π mv => f π mv - g π mv) = E f - E g := fun f g => by
      simp [E, mul_sub, Finset.sum_sub_distrib]
    have E_mul : ∀ c f, E (fun π mv => c * f π mv) = c * E f := fun c f => by
      simp only [E, Finset.mul_sum]
      exact Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun mv _ => by ring
    have E_const : ∀ c, E (fun _ _ => c) = c := fun c => by
      simp only [E, ← Finset.sum_mul, hν.2.1, one_mul, sum_atomWeight]
    have E_sum : ∀ f : Unit ⊕ Fin m → Atom m → Fin (meshN + 1) → ℝ,
        E (fun π mv => ∑ A : Unit ⊕ Fin m, f A π mv) = ∑ A : Unit ⊕ Fin m, E (f A) := fun f => by
      simp only [E, Finset.mul_sum]
      conv_lhs =>
        arg 2; ext π
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    have hbs : interp1 b₀ b₁ lam + (1 - interp1 b₀ b₁ lam) = 1 := by ring
    have hwA1 := hw_interp_sum lam hlam
    let gFun : Atom m → Fin (meshN + 1) → ℝ := fun π mv =>
      basicControl (interp1 t₀ t₁ lam)
        (atomPredMass (fun r => interp1 (d₀ r) (d₁ r) lam) π) (1 - meshPoint mv.val)
    let fFun : Unit ⊕ Fin m → Atom m → Fin (meshN + 1) → ℝ := fun A π mv =>
      T.eval π.1 (oldRivalBit A π) (qCell qCorner lam xi) (meshPoint mv.val)
    let pFun : Unit ⊕ Fin m → Atom m → Fin (meshN + 1) → ℝ := fun B' π mv =>
      posteriorOp (atomPredMass (fun r => interp1 (d₀ r) (d₁ r) lam) π)
        (interp1 t₀ t₁ lam)
        (basicControl (interp1 t₀ t₁ lam)
          (atomPredMass (fun r => interp1 (d₀ r) (d₁ r) lam) π))
        mode.sigma
        (T.eval π.1 (oldRivalBit B' π)
          (exposureUpdate (qCell qCorner lam xi) (interp1 t₀ t₁ lam) mode.sigma))
        (meshPoint mv.val)
    let qNew := exposureUpdate (qCell qCorner lam xi) (interp1 t₀ t₁ lam) mode.sigma
    let xNew := indepCoverageUpdate X (interp1 t₀ t₁ lam) mode.sigma
    have hscore_eq : ∀ π mv,
        ∑ A : Unit ⊕ Fin m, interpOldRivalWeights mode t₀ t₁ d₀ d₁ lam A *
          localScoreWithGamma γ T π.1 (oldRivalBit A π) (atomBit π)
            (atomPredMass (fun r => interp1 (d₀ r) (d₁ r) lam) π) (interp1 t₀ t₁ lam)
            (basicControl (interp1 t₀ t₁ lam)
              (atomPredMass (fun r => interp1 (d₀ r) (d₁ r) lam) π))
            (qCell qCorner lam xi) X (interp1 b₀ b₁ lam) (1 - interp1 b₀ b₁ lam) mode.sigma
            (meshPoint mv.val) =
        mode.sigma * (gFun π mv - γ * interp1 b₀ b₁ lam) +
          ((∑ A : Unit ⊕ Fin m, interpOldRivalWeights mode t₀ t₁ d₀ d₁ lam A * fFun A π mv) -
            T.evalBaseline (qCell qCorner lam xi) * X) -
          (1 - interp1 b₀ b₁ lam) * (pFun (Sum.inl ()) π mv - T.evalBaseline qNew * xNew) := by
      intro π mv
      simp only [localScoreWithGamma, hbs, one_mul, mul_sub, mul_add, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.sum_mul, hwA1, gFun, fFun, pFun, qNew, xNew, oldRivalBit]
    change E _ ≤ testValueFromExpWithGamma γ T Finset.univ Finset.univ_nonempty
      (qCell qCorner lam xi) X (interp1 t₀ t₁ lam) (interp1 b₀ b₁ lam) (1 - interp1 b₀ b₁ lam)
      mode.sigma (E gFun) (fun A => E (fFun A)) (fun B' => E (pFun B')) (Sum.inl ())
    simp_rw [hscore_eq]
    simp only [E_sub, E_add, E_mul, E_const, E_sum]
    simp only [testValueFromExpWithGamma, hbs, one_mul, qNew, xNew]
    have hsup : ∑ A : Unit ⊕ Fin m, interpOldRivalWeights mode t₀ t₁ d₀ d₁ lam A * E (fFun A) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun A => E (fFun A)) := by
      calc _ ≤ ∑ A : Unit ⊕ Fin m, interpOldRivalWeights mode t₀ t₁ d₀ d₁ lam A *
            Finset.univ.sup' Finset.univ_nonempty (fun A => E (fFun A)) :=
          Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left
            (Finset.le_sup' (f := fun A => E (fFun A)) (Finset.mem_univ A))
            (hw_interp_nn lam hlam A)
        _ = _ := by rw [← Finset.sum_mul, hwA1, one_mul]
    linarith
  -- Part (3a): Bernstein expansion and degree `(2, 1)`
  have hbern_expand : ∀ (i : Fin 2) (π : Atom m) (v X : ℝ),
      ∀ lam ∈ Icc (0 : ℝ) 1, ∀ xi ∈ Icc (0 : ℝ) 1,
        regroupedTi T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner i π v X lam xi =
          ∑ k : Fin 3, ((Nat.choose 2 k.val : ℕ) : ℝ) * psi 2 k.val lam *
            (bernsteinVPart T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner i k π v xi +
              bernsteinXPart T mode t₀ t₁ b₀ b₁ qCorner i k X xi) := by
    intro i π v X lam hlam xi hxi
    have hF : ∀ (e : Fin 2) (u : ℝ),
        T.eval π.1 e (qCell qCorner lam xi) u =
          (1 - lam) * T.eval π.1 e (qEnd qCorner 0 xi) u +
            lam * T.eval π.1 e (qEnd qCorner 1 xi) u :=
      fun e u => costEval_affine T π.1 e u m₀ (qEnd_mem hq_mem 0 hxi) (qEnd_mem hq_mem 1 hxi) hlam
    have hG : ∀ u : ℝ,
        T.eval π.1 (atomBit π) (qPrimeCell mode t₀ t₁ qCorner lam xi) u =
          (1 - lam) * T.eval π.1 (atomBit π) (qPrimeEnd mode t₀ t₁ qCorner 0 xi) u +
            lam * T.eval π.1 (atomBit π) (qPrimeEnd mode t₀ t₁ qCorner 1 xi) u :=
      fun u => costEval_affine T π.1 (atomBit π) u m₁
        (qEnd_mem hqp_mem 0 hxi) (qEnd_mem hqp_mem 1 hxi) hlam
    have ha := costBase_affine T m₀ (qEnd_mem hq_mem 0 hxi) (qEnd_mem hq_mem 1 hxi) hlam
    have ha' := costBase_affine T m₁ (qEnd_mem hqp_mem 0 hxi) (qEnd_mem hqp_mem 1 hxi) hlam
    have hP := posteriorOp_affine
      (x := atomPredMass (if i = 0 then d₀ else d₁) π)
      (t := endpt t₀ t₁ i)
      (Z := basicControl (endpt t₀ t₁ i) (atomPredMass (if i = 0 then d₀ else d₁) π))
      (σ := mode.sigma) (v := v) (hG := hG)
    unfold regroupedTi bernsteinVPart bernsteinXPart
    dsimp only
    rw [bern2_combine]
    simp only [hF (atomBit π) v, hF 1 v, hF 0 v, hG v, hP]
    simp only [interp1, endpt, ↓reduceIte, one_ne_zero]
    simp only [qPrimeCell, qPrimeEnd] at ha' ⊢
    simp only [qCell] at ha ⊢
    simp only [ha, ha']
    ring
  have hdeg_coeff : ∀ (i : Fin 2) (π : Atom m) (v X : ℝ) (k : Fin 3),
      BivariateDegLe 0 1 (fun _ xi =>
        bernsteinVPart T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner i k π v xi +
          bernsteinXPart T mode t₀ t₁ b₀ b₁ qCorner i k X xi) := by
    intro i π v X k
    refine bideg_congr (fun lam _ xi hxi => ?_)
      (bideg_affine_xi
        (bernsteinVPart T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner i k π v 0 +
          bernsteinXPart T mode t₀ t₁ b₀ b₁ qCorner i k X 0)
        (bernsteinVPart T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner i k π v 1 +
          bernsteinXPart T mode t₀ t₁ b₀ b₁ qCorner i k X 1))
    rw [bernsteinVPart_affine_xi T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner hq_mem hqp_mem i k π v hxi,
      bernsteinXPart_affine_xi T mode t₀ t₁ b₀ b₁ qCorner hq_mem hqp_mem i k X hxi]
    ring
  -- Assemble all conjuncts
  refine ⟨hw_end_nn, hw_end_sum, hw_interp_nn, hw_interp_sum, htilt_id,
    hregroup, hpt_le, hexp_le, ?_, ?_⟩
  · intro i π v X
    refine ⟨?_, hdeg_coeff i π v X, hbern_expand i π v X⟩
    refine bideg_congr (fun lam hl xi hx => (hbern_expand i π v X lam hl xi hx).symm) ?_
    refine bideg_sum Finset.univ _ fun k _ => ?_
    have h1 : BivariateDegLe 2 0 _ := bideg_mono (by omega) (by omega)
      (bideg_mul (bideg_const ((Nat.choose 2 k.val : ℕ) : ℝ))
        (bideg_psi_lam 2 k.val (by omega)))
    exact bideg_mono (by omega) (by omega) (bideg_mul h1 (hdeg_coeff i π v X k))
  · -- Part (3b)-(3d): Envelope split, supporting lines, and degree `(4, 2)`
    dsimp only
    refine ⟨fun i k j π => (h_clm_a3_envelope_split _).2.2.2.2.1, ?_⟩
    intro mstar hmstar
    set gEnv := fun (i : Fin 2) (k : Fin 3) (j : Fin 2) (π : Atom m) =>
      lowerEnvOnMesh
        (fun mv => bernsteinVPart T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner i k π
          (meshPoint mv.val) (j.val : ℝ))
    set Gamma1 := fun (i : Fin 2) (k : Fin 3) (j : Fin 2) (X : ℝ) =>
      ∑ π : Atom m, atomWeight m B π * gEnv i k j π (max X (meshPoint (mstar i k j π).val)) +
        bernsteinXPart T mode t₀ t₁ b₀ b₁ qCorner i k X (j.val : ℝ)
    set Gamma2 := fun (i : Fin 2) (k : Fin 3) (j : Fin 2) (u : ℝ) =>
      ∑ π : Atom m, atomWeight m B π *
        (gEnv i k j π (min u (meshPoint (mstar i k j π).val)) -
          gEnv i k j π (meshPoint (mstar i k j π).val))
    have hsplit_env := fun i k j π =>
      (h_clm_a3_envelope_split _).2.2.2.2.2 (mstar i k j π) (hmstar i k j π)
    have hG1_conv : ∀ i k j, ConvexOn ℝ (Icc (0 : ℝ) 1) (Gamma1 i k j) := by
      intro i k j
      have hs : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun X => ∑ π : Atom m,
          atomWeight m B π • gEnv i k j π (max X (meshPoint (mstar i k j π).val))) :=
        convexOn_finset_sum Finset.univ fun π _ =>
          (hsplit_env i k j π).2.2.2.1.smul (atomWeight_nonneg m B π)
      rcases bernsteinXPart_isAffine_X T mode t₀ t₁ b₀ b₁ qCorner i k (j.val : ℝ) with ⟨α, β, hX⟩
      have hXc : ConvexOn ℝ (Icc (0 : ℝ) 1)
          (fun X => bernsteinXPart T mode t₀ t₁ b₀ b₁ qCorner i k X (j.val : ℝ)) := by
        simpa [← hX] using convexOn_affine α β
      simpa [Gamma1, smul_eq_mul] using hs.add hXc
    have hG1_pl : ∀ i k j, IsPiecewiseLinearOnMesh (Gamma1 i k j) := by
      intro i k j
      rcases bernsteinXPart_isAffine_X T mode t₀ t₁ b₀ b₁ qCorner i k (j.val : ℝ) with ⟨α, β, hX⟩
      refine isPL_add (isPL_sum Finset.univ fun π _ =>
        isPL_smul (hsplit_env i k j π).2.1) ?_
      simpa [← hX] using isPL_affine α β
    have hG2_conv : ∀ i k j, ConvexOn ℝ (Icc (0 : ℝ) 1) (Gamma2 i k j) := by
      intro i k j
      simpa [Gamma2, smul_eq_mul] using
        convexOn_finset_sum Finset.univ fun π _ =>
          (hsplit_env i k j π).2.2.2.2.2.2.smul (atomWeight_nonneg m B π)
    have hG2_anti : ∀ i k j, AntitoneOn (Gamma2 i k j) (Icc (0 : ℝ) 1) := by
      intro i k j u₁ hu₁ u₂ hu₂ h12
      exact Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left
        ((hsplit_env i k j π).2.2.2.2.2.1 hu₁ hu₂ h12) (atomWeight_nonneg m B π)
    have hG2_pl : ∀ i k j, IsPiecewiseLinearOnMesh (Gamma2 i k j) := fun i k j =>
      isPL_sum Finset.univ fun π _ => isPL_smul (hsplit_env i k j π).2.2.2.2.1
    have hG_exp : ∀ i k j, ∀ X u : ℝ, 0 ≤ X → X ≤ u → u ≤ 1 →
        ∀ ν : Atom m → Fin (meshN + 1) → ℝ, ValidMeshLaws X u ν →
          Gamma1 i k j X + Gamma2 i k j u ≤
            ∑ π : Atom m, atomWeight m B π *
              ∑ mv : Fin (meshN + 1), ν π mv *
                (bernsteinVPart T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner i k π
                    (meshPoint mv.val) (j.val : ℝ) +
                  bernsteinXPart T mode t₀ t₁ b₀ b₁ qCorner i k X (j.val : ℝ)) := by
      intro i k j X u hX0 hXu hu1 ν hν
      have hX_const : bernsteinXPart T mode t₀ t₁ b₀ b₁ qCorner i k X (j.val : ℝ) =
          ∑ π : Atom m, atomWeight m B π *
            ∑ mv : Fin (meshN + 1), ν π mv *
              bernsteinXPart T mode t₀ t₁ b₀ b₁ qCorner i k X (j.val : ℝ) := by
        simp_rw [← Finset.sum_mul, hν.2.1, one_mul, ← Finset.sum_mul, sum_atomWeight, one_mul]
      have hV_le : ∑ π : Atom m, atomWeight m B π *
          (gEnv i k j π (max X (meshPoint (mstar i k j π).val)) +
            (gEnv i k j π (min u (meshPoint (mstar i k j π).val)) -
              gEnv i k j π (meshPoint (mstar i k j π).val))) ≤
          ∑ π : Atom m, atomWeight m B π *
            ∑ mv : Fin (meshN + 1), ν π mv *
              bernsteinVPart T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner i k π
                (meshPoint mv.val) (j.val : ℝ) := by
        refine Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left ?_ (atomWeight_nonneg m B π)
        set μ := ∑ mv : Fin (meshN + 1), ν π mv * meshPoint mv.val
        have hμ_mem : μ ∈ Icc X u := hν.2.2 π
        have h1 : gEnv i k j π (max X (meshPoint (mstar i k j π).val)) +
            (gEnv i k j π (min u (meshPoint (mstar i k j π).val)) -
              gEnv i k j π (meshPoint (mstar i k j π).val)) ≤ gEnv i k j π μ :=
          ((hsplit_env i k j π).1 X u hX0 hXu hu1).2 ⟨μ, hμ_mem, rfl⟩
        have h2 : gEnv i k j π μ ≤
            ∑ mv : Fin (meshN + 1), ν π mv *
              bernsteinVPart T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner i k π
                (meshPoint mv.val) (j.val : ℝ) :=
          ((h_clm_a3_envelope_split _).2.2.2.1 μ
            ⟨hX0.trans hμ_mem.1, hμ_mem.2.trans hu1⟩).2 ⟨ν π, hν.1 π, hν.2.1 π, rfl, rfl⟩
        exact h1.trans h2
      simp only [Gamma1, Gamma2, mul_add, Finset.sum_add_distrib] at hV_le ⊢
      linarith
    refine ⟨fun i k j => ⟨hG1_conv i k j, hG2_conv i k j, hG2_anti i k j, hG_exp i k j⟩, ?_, ?_⟩
    · -- Part (3c): Supporting lines (32)
      intro i k j
      have hL1 : ∀ X₀ ∈ Icc (0 : ℝ) 1, ∃ L₁ : ℝ →ᵃ[ℝ] ℝ,
          (∀ X ∈ Icc (0 : ℝ) 1, L₁ X ≤ Gamma1 i k j X) ∧ L₁ X₀ = Gamma1 i k j X₀ := by
        intro X₀ hX₀
        rcases exists_supporting_affine (hG1_conv i k j) (hG1_pl i k j) hX₀ with ⟨a, b, hle, heq, _⟩
        exact ⟨mkAffine1D a b, hle, heq⟩
      have hL2 : ∀ u₀ ∈ Icc (0 : ℝ) 1, ∃ L₂ : ℝ →ᵃ[ℝ] ℝ,
          (∀ u ∈ Icc (0 : ℝ) 1, L₂ u ≤ Gamma2 i k j u) ∧
          L₂ u₀ = Gamma2 i k j u₀ ∧ L₂ 1 - L₂ 0 ≤ 0 := by
        intro u₀ hu₀
        rcases exists_supporting_affine (hG2_conv i k j) (hG2_pl i k j) hu₀ with
          ⟨a, b, hle, heq, ha⟩
        exact ⟨mkAffine1D a b, hle, heq,
          by change (a * 1 + b) - (a * 0 + b) ≤ 0; linarith [ha (hG2_anti i k j)]⟩
      refine ⟨hL1, hL2, ?_⟩
      rcases exists_supporting_affine (hG1_conv i k j) (hG1_pl i k j) ⟨le_rfl, zero_le_one⟩ with
        ⟨β₁, α₁, h1le, _, _⟩
      rcases exists_supporting_affine (hG2_conv i k j) (hG2_pl i k j) ⟨le_rfl, zero_le_one⟩ with
        ⟨β₂, α₂, h2le, _, hβ₂'⟩
      have hβ₂ : β₂ ≤ 0 := hβ₂' (hG2_anti i k j)
      by_cases hβ₁ : 0 ≤ β₁
      · refine ⟨α₁ + α₂, β₁, β₂, hβ₁, hβ₂, fun X uq hX0 hXu hu1 => ?_⟩
        linarith [h1le X ⟨hX0, hXu.trans hu1⟩, h2le uq ⟨hX0.trans hXu, hu1⟩]
      · refine ⟨α₁ + α₂, 0, β₁ + β₂, le_rfl, by linarith, fun X uq hX0 hXu hu1 => ?_⟩
        nlinarith [h1le X ⟨hX0, hXu.trans hu1⟩, h2le uq ⟨hX0.trans hXu, hu1⟩]
    · -- Part (3d): Degree `(4, 2)` and Bernstein cell bound (33)
      intro aD bD cD hD lCorner uCorner hlu
      set lBound := fun lam xi =>
        ∑ e : Fin 2, ∑ r : Fin 2, psi1 e lam * psi1 r xi * lCorner e r
      set uBound := fun lam xi =>
        ∑ e : Fin 2, ∑ r : Fin 2, psi1 e lam * psi1 r xi * uCorner e r
      set D := fun (i : Fin 2) (k : Fin 3) (j : Fin 2) (l u : ℝ) =>
        aD i k j + bD i k j * l + cD i k j * u
      set lowerI := fun (i : Fin 2) (lam xi : ℝ) =>
        ∑ k : Fin 3, ((Nat.choose 2 k.val : ℕ) : ℝ) * psi 2 k.val lam *
          ((1 - xi) * D i k 0 (lBound lam xi) (uBound lam xi) +
            xi * D i k 1 (lBound lam xi) (uBound lam xi))
      set lowerPoly := fun lam xi =>
        (1 - lam) * lowerI 0 lam xi + lam * lowerI 1 lam xi
      set coeff33 := fun (k' : Fin 5) (j' : Fin 3) =>
        ∑ i : Fin 2, ∑ e : Fin 2, ∑ k : Fin 3, ∑ j : Fin 2, ∑ r : Fin 2,
          if i.val + k.val + e.val = k'.val ∧ j.val + r.val = j'.val then
            ((Nat.choose 2 k.val : ℕ) : ℝ) * D i k j (lCorner e r) (uCorner e r)
          else 0
      have hdeg_corner : ∀ corner : Fin 2 → Fin 2 → ℝ,
          BivariateDegLe 1 1 (fun lam xi =>
            ∑ e : Fin 2, ∑ r : Fin 2, psi1 e lam * psi1 r xi * corner e r) := by
        intro corner
        refine bideg_sum Finset.univ _ fun e _ => bideg_sum Finset.univ _ fun r _ => ?_
        have h1 : BivariateDegLe 1 1 _ := bideg_mono (by omega) (by omega)
          (bideg_mul (bideg_psi1_lam e) (bideg_psi1_xi r))
        exact bideg_mono (by omega) (by omega) (bideg_mul h1 (bideg_const (corner e r)))
      have hdeg_D : ∀ i k j,
          BivariateDegLe 1 1 (fun lam xi => D i k j (lBound lam xi) (uBound lam xi)) := by
        intro i k j
        refine bideg_add
          (bideg_add (bideg_mono (by omega) (by omega) (bideg_const (aD i k j)))
            (bideg_mono (by omega) (by omega)
              (bideg_mul (bideg_const (bD i k j)) (hdeg_corner lCorner))))
          (bideg_mono (by omega) (by omega)
            (bideg_mul (bideg_const (cD i k j)) (hdeg_corner uCorner)))
      have hdeg_lowerI : ∀ i : Fin 2, BivariateDegLe 3 2 (lowerI i) := by
        intro i
        refine bideg_sum Finset.univ _ fun k _ => ?_
        have hxi_part : BivariateDegLe 1 2 _ := bideg_add
          (bideg_mono (by omega) (by omega) (bideg_mul (bideg_psi1_xi 0) (hdeg_D i k 0)))
          (bideg_mono (by omega) (by omega) (bideg_mul (bideg_psi1_xi 1) (hdeg_D i k 1)))
        have hlam_part : BivariateDegLe 2 0 _ := bideg_mono (by omega) (by omega)
          (bideg_mul (bideg_const ((Nat.choose 2 k.val : ℕ) : ℝ))
            (bideg_psi_lam 2 k.val (by omega)))
        have hmul : BivariateDegLe 3 2 _ := bideg_mul hlam_part hxi_part
        simpa only [psi1, ↓reduceIte, one_ne_zero] using hmul
      have hdeg_psi_lowerI : ∀ i : Fin 2,
          BivariateDegLe 4 2 (fun lam xi => psi1 i lam * lowerI i lam xi) := fun i =>
        bideg_mono (by omega) (by omega) (bideg_mul (bideg_psi1_lam i) (hdeg_lowerI i))
      have hdeg_lowerPoly : BivariateDegLe 4 2 lowerPoly := by
        simpa only [lowerPoly, psi1, ↓reduceIte, one_ne_zero] using
          bideg_add (hdeg_psi_lowerI 0) (hdeg_psi_lowerI 1)
      have hcoeff33_eq : ∀ lam xi : ℝ,
          lowerPoly lam xi =
            ∑ k' : Fin 5, ∑ j' : Fin 3,
              psi 4 k'.val lam * psi 2 j'.val xi * coeff33 k' j' := by
        intro lam xi
        rw [← sum_reindex_42
          (fun i e k j r => ((Nat.choose 2 k.val : ℕ) : ℝ) * D i k j (lCorner e r) (uCorner e r))]
        have hD_expand : ∀ i k j,
            D i k j (lBound lam xi) (uBound lam xi) =
              ∑ e : Fin 2, ∑ r : Fin 2,
                psi1 e lam * psi1 r xi * D i k j (lCorner e r) (uCorner e r) := by
          intro i k j
          simp only [D, lBound, uBound, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          have ha : ∑ e : Fin 2, ∑ r : Fin 2, psi1 e lam * psi1 r xi * aD i k j = aD i k j := by
            simp only [← Finset.sum_mul, sum_psi1_pair, one_mul]
          rw [ha]
          refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_ <;>
            exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun r _ => by ring
        have h1 : lowerPoly lam xi =
            ∑ i : Fin 2, psi1 i lam *
              ∑ k : Fin 3, ((Nat.choose 2 k.val : ℕ) : ℝ) * psi 2 k.val lam *
                ∑ j : Fin 2, psi1 j xi *
                  ∑ e : Fin 2, ∑ r : Fin 2,
                    psi1 e lam * psi1 r xi * D i k j (lCorner e r) (uCorner e r) := by
          simp_rw [← hD_expand]
          simp only [lowerPoly, lowerI, psi1, Fin.sum_univ_two, ↓reduceIte, one_ne_zero]
        rw [h1]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs =>
          arg 2; ext k
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring
      have hlower_bound : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ xi ∈ Icc (0 : ℝ) 1,
          ∀ X ∈ Icc (exposureLower (qCell qCorner lam xi)) (exposureUpper (qCell qCorner lam xi)),
          ∀ ν : Atom m → Fin (meshN + 1) → ℝ,
            ValidMeshLaws X (exposureUpper (qCell qCorner lam xi)) ν →
            (∀ i : Fin 2,
              lowerI i lam xi ≤
                ∑ π : Atom m, atomWeight m B π *
                  ∑ mv : Fin (meshN + 1), ν π mv *
                    regroupedTi T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner i π
                      (meshPoint mv.val) X lam xi) ∧
            lowerPoly lam xi ≤
              ∑ π : Atom m, atomWeight m B π *
                ∑ mv : Fin (meshN + 1), ν π mv *
                  ((1 - lam) * regroupedTi T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner 0 π
                      (meshPoint mv.val) X lam xi +
                    lam * regroupedTi T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner 1 π
                      (meshPoint mv.val) X lam xi) := by
        intro lam hlam xi hxi X hX ν hν
        have hq_in : qCell qCorner lam xi ∈ Icc (0 : ℝ) maxExposure :=
          exposureKnot_interval_subset m₀ (qCell_mem hq_mem hlam hxi)
        have hX0 : 0 ≤ X := by
          have hl0 : 0 ≤ exposureLower (qCell qCorner lam xi) := by
            unfold exposureLower
            linarith [Real.exp_le_one_iff.mpr (by linarith [hq_in.1] : -(qCell qCorner lam xi) ≤ 0)]
          exact hl0.trans hX.1
        have hu1 : exposureUpper (qCell qCorner lam xi) ≤ 1 := min_le_left _ _
        have hlb : lBound lam xi ≤ exposureLower (qCell qCorner lam xi) :=
          lBound_le_exposureLower (fun e r => (hlu e r).1) hlam hxi
        have hub : exposureUpper (qCell qCorner lam xi) ≤ uBound lam xi :=
          exposureUpper_le_uBound hq_mem (fun e r => (hlu e r).2) hlam hxi
        have hi_le : ∀ i : Fin 2,
            lowerI i lam xi ≤
              ∑ π : Atom m, atomWeight m B π *
                ∑ mv : Fin (meshN + 1), ν π mv *
                  regroupedTi T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner i π
                    (meshPoint mv.val) X lam xi := by
          intro i
          have hDij : ∀ k j,
              D i k j (lBound lam xi) (uBound lam xi) ≤
                ∑ π : Atom m, atomWeight m B π *
                  ∑ mv : Fin (meshN + 1), ν π mv *
                    (bernsteinVPart T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner i k π
                        (meshPoint mv.val) (j.val : ℝ) +
                      bernsteinXPart T mode t₀ t₁ b₀ b₁ qCorner i k X (j.val : ℝ)) := by
            intro k j
            have ⟨hbD, hcD, hDle⟩ := hD i k j
            have hmono : D i k j (lBound lam xi) (uBound lam xi) ≤
                D i k j X (exposureUpper (qCell qCorner lam xi)) := by
              simp only [D]
              nlinarith [hlb.trans hX.1, hub]
            exact (hmono.trans (hDle X _ hX0 hX.2 hu1)).trans (hG_exp i k j X _ hX0 hX.2 hu1 ν hν)
          have hDk : ∀ k : Fin 3,
              (1 - xi) * D i k 0 (lBound lam xi) (uBound lam xi) +
                xi * D i k 1 (lBound lam xi) (uBound lam xi) ≤
                ∑ π : Atom m, atomWeight m B π *
                  ∑ mv : Fin (meshN + 1), ν π mv *
                    (bernsteinVPart T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner i k π
                        (meshPoint mv.val) xi +
                      bernsteinXPart T mode t₀ t₁ b₀ b₁ qCorner i k X xi) := by
            intro k
            have hcomb := add_le_add
              (mul_le_mul_of_nonneg_left (hDij k 0) (sub_nonneg.mpr hxi.2))
              (mul_le_mul_of_nonneg_left (hDij k 1) hxi.1)
            refine hcomb.trans_eq ?_
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Fin.val_zero, Fin.val_one,
              Nat.cast_zero, Nat.cast_one]
            refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun mv _ => ?_
            rw [bernsteinVPart_affine_xi T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner hq_mem hqp_mem
                i k π (meshPoint mv.val) hxi,
              bernsteinXPart_affine_xi T mode t₀ t₁ b₀ b₁ qCorner hq_mem hqp_mem i k X hxi]
            ring
          calc lowerI i lam xi
              ≤ ∑ k : Fin 3, ((Nat.choose 2 k.val : ℕ) : ℝ) * psi 2 k.val lam *
                  ∑ π : Atom m, atomWeight m B π *
                    ∑ mv : Fin (meshN + 1), ν π mv *
                      (bernsteinVPart T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner i k π
                          (meshPoint mv.val) xi +
                        bernsteinXPart T mode t₀ t₁ b₀ b₁ qCorner i k X xi) :=
                Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hDk k)
                  (mul_nonneg (Nat.cast_nonneg _) (psi_nonneg 2 k.val hlam))
            _ = ∑ π : Atom m, atomWeight m B π *
                  ∑ mv : Fin (meshN + 1), ν π mv *
                    regroupedTi T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner i π
                      (meshPoint mv.val) X lam xi := by
                conv_rhs =>
                  arg 2; ext π; arg 2; arg 2; ext mv
                  rw [hbern_expand i π (meshPoint mv.val) X lam hlam xi hxi]
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun π _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun mv _ => Finset.sum_congr rfl fun k _ => by ring
        refine ⟨hi_le, ?_⟩
        have hcomb := add_le_add
          (mul_le_mul_of_nonneg_left (hi_le 0) (sub_nonneg.mpr hlam.2))
          (mul_le_mul_of_nonneg_left (hi_le 1) hlam.1)
        refine hcomb.trans_eq ?_
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun mv _ => by ring
      refine ⟨hdeg_lowerI, hdeg_psi_lowerI, hdeg_lowerPoly, hcoeff33_eq, hlower_bound, ?_⟩
      intro hpos lam hlam xi hxi X hX ν hν
      have hlp0 : 0 ≤ lowerPoly lam xi := by
        rw [hcoeff33_eq lam xi]
        exact Finset.sum_nonneg fun k' _ => Finset.sum_nonneg fun j' _ =>
          mul_nonneg (mul_nonneg (psi_nonneg 4 k'.val hlam) (psi_nonneg 2 j'.val hxi)) (hpos k' j')
      exact ⟨hlp0,
        (hlp0.trans (hlower_bound lam hlam xi hxi X hX ν hν).2).trans
          (hexp_le lam hlam xi hxi X hX ν hν)⟩

end UL
