import UL.Proof.clm_e1.Base
set_option autoImplicit false

namespace UL.Proof_clm_e1

/-! ### 1. Analytic properties of `post1`, `z0Val`, and `mkScore` -/

private lemma post1_affine_G (t : ℝ) (pos : Fin 2) (G0 G1 : ℝ → ℝ) (lam v : ℝ) :
    post1 t pos (fun u => (1 - lam) * G0 u + lam * G1 u) v =
      (1 - lam) * post1 t pos G0 v + lam * post1 t pos G1 v := by
  unfold post1; split_ifs <;> ring

private lemma post1_zero (pos : Fin 2) (G : ℝ → ℝ) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    post1 0 pos G v = G v := by
  unfold post1
  fin_cases pos
  · simp
  · simp [min_eq_left hv.2]

private lemma z0Val_zero (pos : Fin 2) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    z0Val 0 pos v = 0 := by
  unfold z0Val
  fin_cases pos
  · simp
  · simp [min_eq_left (sub_nonneg.mpr hv.2)]

private lemma mk_gain_sub_post_concave {G : ℝ → ℝ}
    (hG : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) G)
    (hGs : ∀ u u' : ℝ, 0 ≤ u → u ≤ u' → u' ≤ 1 → 0 ≤ G u' - G u ∧ G u' - G u ≤ u' - u)
    {s t0 t1 lam v : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht0 : t0 ∈ Set.Icc (0 : ℝ) 1) (ht1 : t1 ∈ Set.Icc (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (pos : Fin 2) :
    let t := (1 - lam) * t0 + lam * t1
    (1 - lam) * (z0Val t0 pos v - s * post1 t0 pos G v) +
        lam * (z0Val t1 pos v - s * post1 t1 pos G v) ≤
      z0Val t pos v - s * post1 t pos G v := by
  set t := (1 - lam) * t0 + lam * t1
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [ht0.1, ht1.1, hlam.1, hlam.2], by nlinarith [ht0.2, ht1.2, hlam.1, hlam.2]⟩
  fin_cases pos
  · simp only [Fin.zero_eta, z0Val, post1, ↓reduceIte]
    have hu0 : v + t0 * (1 - v) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hv.1, hv.2, ht0.1], by nlinarith [hv.1, hv.2, ht0.2]⟩
    have hu1 : v + t1 * (1 - v) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hv.1, hv.2, ht1.1], by nlinarith [hv.1, hv.2, ht1.2]⟩
    have hc := hG.2 hu0 hu1 (sub_nonneg.mpr hlam.2) hlam.1 (by ring)
    simp only [smul_eq_mul] at hc
    have harg : (1 - lam) * (v + t0 * (1 - v)) + lam * (v + t1 * (1 - v)) =
        v + t * (1 - v) := by simp only [t]; ring
    rw [harg] at hc
    have hz : t * (1 - v) = (1 - lam) * (t0 * (1 - v)) + lam * (t1 * (1 - v)) := by
      simp only [t]; ring
    nlinarith [hs.1]
  · simp only [Fin.mk_one, z0Val, post1, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    set Z0 := min t0 (1 - v)
    set Z1 := min t1 (1 - v)
    set Z := min t (1 - v)
    set Z' := (1 - lam) * Z0 + lam * Z1
    have hZ'_le : Z' ≤ Z := by
      refine le_min ?_ ?_
      · have := min_le_left t0 (1 - v)
        have := min_le_left t1 (1 - v)
        simp only [Z', t]; nlinarith [hlam.1, hlam.2]
      · have := min_le_right t0 (1 - v)
        have := min_le_right t1 (1 - v)
        simp only [Z']; nlinarith [hlam.1, hlam.2]
    have hmin_id : ∀ a : ℝ, min v (1 - a) = v - a + min a (1 - v) := by
      intro a
      rcases le_total a (1 - v) with h | h
      · rw [min_eq_left (by linarith), min_eq_left h]; ring
      · rw [min_eq_right (by linarith), min_eq_right h]; ring
    set u0 := min v (1 - t0)
    set u1 := min v (1 - t1)
    set u := min v (1 - t)
    set u' := (1 - lam) * u0 + lam * u1
    have hu0_0 : 0 ≤ u0 := le_min hv.1 (sub_nonneg.mpr ht0.2)
    have hu0_a : u0 ≤ 1 - t0 := min_le_right _ _
    have hu1_0 : 0 ≤ u1 := le_min hv.1 (sub_nonneg.mpr ht1.2)
    have hu1_a : u1 ≤ 1 - t1 := min_le_right _ _
    have h1t : (1 - lam) * (1 - t0) + lam * (1 - t1) = 1 - t := by simp only [t]; ring
    have hp := persp_convex hG hu0_0 hu0_a hu1_0 hu1_a hlam
    rw [h1t] at hp
    change (1 - t) * G (u' / (1 - t)) ≤ _ at hp
    have hudiff : u - u' = Z - Z' := by
      simp only [u, u', u0, u1, hmin_id, Z, Z', Z0, Z1, t]; ring
    have hu'_0 : 0 ≤ u' := by simp only [u']; nlinarith [hlam.1, hlam.2]
    have hu'_le_u : u' ≤ u := by linarith
    have hu_le : u ≤ 1 - t := min_le_right _ _
    have hlip : s * ((1 - t) * G (u / (1 - t)) - (1 - t) * G (u' / (1 - t))) ≤ Z - Z' := by
      rcases eq_or_lt_of_le (sub_nonneg.mpr ht.2) with h0 | hpos
      · rw [← h0]; simp; linarith
      · have hq0 : 0 ≤ u' / (1 - t) := div_nonneg hu'_0 hpos.le
        have hq1 : u' / (1 - t) ≤ u / (1 - t) := div_le_div_of_nonneg_right hu'_le_u hpos.le
        have hq2 : u / (1 - t) ≤ 1 := (div_le_one hpos).mpr hu_le
        obtain ⟨hs0, hs1⟩ := hGs _ _ hq0 hq1 hq2
        have hmul0 : 0 ≤ (1 - t) * (G (u / (1 - t)) - G (u' / (1 - t))) :=
          mul_nonneg hpos.le hs0
        have hmul1 : (1 - t) * (G (u / (1 - t)) - G (u' / (1 - t))) ≤ u - u' := by
          have := mul_le_mul_of_nonneg_left hs1 hpos.le
          have heq : (1 - t) * (u / (1 - t) - u' / (1 - t)) = u - u' := by field_simp
          linarith
        nlinarith [hs.1, hs.2]
    have htG1 : t * G 1 = (1 - lam) * (t0 * G 1) + lam * (t1 * G 1) := by
      simp only [t]; ring
    have hZ'eq : Z' = (1 - lam) * Z0 + lam * Z1 := rfl
    nlinarith [hs.1]

/-! ### 2. Exact degree-3 Bernstein coefficients on an edge -/

noncomputable def mkAlpha (opp1 : Bool) (t : ℝ) : ℝ :=
  if opp1 then 33 / 10 * t * (1 - t) else 0

private lemma mkAlpha_mem (opp1 : Bool) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    mkAlpha opp1 t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold mkAlpha
  split_ifs
  · refine ⟨by nlinarith [ht.1, ht.2], ?_⟩
    nlinarith [sq_nonneg (2 * t - 1)]
  · exact ⟨le_rfl, zero_le_one⟩

noncomputable def mkYG (γ : ℝ) (opp1 : Bool) (t0 t1 q0 q1 : ℝ)
    (τ : Fin 4) (eB pos : Fin 2) (v : ℝ) : Fin 4 → ℝ :=
  let q0' := min (7 / 2 : ℝ) (q0 + t0)
  let q1' := min (7 / 2 : ℝ) (q1 + t1)
  let s0 := 1 - 49 / 100 * t0
  let s1 := 1 - 49 / 100 * t1
  let α0 := mkAlpha opp1 t0
  let α1 := mkAlpha opp1 t1
  let gv0 := z0Val t0 pos v - γ * (49 / 100 * t0)
  let gv1 := z0Val t1 pos v - γ * (49 / 100 * t1)
  let f0 := UL.paperCostTable.eval τ eB q0 v
  let f1 := UL.paperCostTable.eval τ eB q1 v
  let ft0 := UL.paperCostTable.eval τ pos q0 v
  let ft1 := UL.paperCostTable.eval τ pos q1 v
  let H00 := (1 - α0) * f0 + α0 * ft0
  let H01 := (1 - α0) * f1 + α0 * ft1
  let H10 := (1 - α1) * f0 + α1 * ft0
  let H11 := (1 - α1) * f1 + α1 * ft1
  let P00 := post1 t0 pos (UL.paperCostTable.eval τ eB q0') v
  let P01 := post1 t0 pos (UL.paperCostTable.eval τ eB q1') v
  let P10 := post1 t1 pos (UL.paperCostTable.eval τ eB q0') v
  let P11 := post1 t1 pos (UL.paperCostTable.eval τ eB q1') v
  fun
  | 0 => gv0 + H00 - s0 * P00
  | 1 => 2 * gv0 + gv1 + (H00 + H01 + H10) - (s0 * (P01 + P10) + s1 * P00)
  | 2 => gv0 + 2 * gv1 + (H01 + H10 + H11) - (s0 * P11 + s1 * (P01 + P10))
  | 3 => gv1 + H11 - s1 * P11

noncomputable def mkC (t0 t1 q0 q1 X : ℝ) : Fin 4 → ℝ :=
  let q0' := min (7 / 2 : ℝ) (q0 + t0)
  let q1' := min (7 / 2 : ℝ) (q1 + t1)
  let s0 := 1 - 49 / 100 * t0
  let s1 := 1 - 49 / 100 * t1
  let x0 := 1 - t0
  let x1 := 1 - t1
  let a0 := UL.paperCostTable.evalBaseline q0
  let a1 := UL.paperCostTable.evalBaseline q1
  let ap0 := UL.paperCostTable.evalBaseline q0'
  let ap1 := UL.paperCostTable.evalBaseline q1'
  fun
  | 0 => s0 * ap0 * t0 + (s0 * ap0 * x0 - a0) * X
  | 1 => (s1 * ap0 * t0 + s0 * ap1 * t0 + s0 * ap0 * t1) +
      (s1 * ap0 * x0 + s0 * ap1 * x0 + s0 * ap0 * x1 - (2 * a0 + a1)) * X
  | 2 => (s1 * ap1 * t0 + s1 * ap0 * t1 + s0 * ap1 * t1) +
      (s1 * ap1 * x0 + s1 * ap0 * x1 + s0 * ap1 * x1 - (a0 + 2 * a1)) * X
  | 3 => s1 * ap1 * t1 + (s1 * ap1 * x1 - a1) * X

private lemma mkY_zero_at_t0 (γ : ℝ) (opp1 : Bool) (t1 q0 q1 : ℝ) (hq0 : q0 ≤ 7 / 2)
    (τ : Fin 4) (eB pos : Fin 2) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    mkYG γ opp1 0 t1 q0 q1 τ eB pos v 0 = 0 := by
  simp only [mkYG, add_zero, min_eq_right hq0, mul_zero, sub_zero, one_mul,
    z0Val_zero pos hv, post1_zero pos _ hv, mkAlpha, ite_self, zero_mul, zero_add, sub_self]

private lemma mkC_zero_at_t0 (t1 q0 q1 X : ℝ) (hq0 : q0 ≤ 7 / 2) :
    mkC 0 t1 q0 q1 X 0 = 0 := by
  simp only [mkC, add_zero, min_eq_right hq0, mul_zero, sub_zero, one_mul, mul_one, zero_add,
    sub_self, zero_mul]

private lemma exposureInterp_bilinear (g : Fin 12 → ℝ) (j : Fin 11)
    {q00 q10 q01 q11 lam xi : ℝ}
    (h00 : q00 ∈ Set.Icc (UL.exposureKnot j.castSucc) (UL.exposureKnot j.succ))
    (h10 : q10 ∈ Set.Icc (UL.exposureKnot j.castSucc) (UL.exposureKnot j.succ))
    (h01 : q01 ∈ Set.Icc (UL.exposureKnot j.castSucc) (UL.exposureKnot j.succ))
    (h11 : q11 ∈ Set.Icc (UL.exposureKnot j.castSucc) (UL.exposureKnot j.succ))
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hxi : xi ∈ Set.Icc (0 : ℝ) 1) :
    UL.exposureInterp g ((1 - xi) * ((1 - lam) * q00 + lam * q10) +
        xi * ((1 - lam) * q01 + lam * q11)) =
      (1 - xi) * ((1 - lam) * UL.exposureInterp g q00 + lam * UL.exposureInterp g q10) +
        xi * ((1 - lam) * UL.exposureInterp g q01 + lam * UL.exposureInterp g q11) := by
  have hL : (1 - lam) * q00 + lam * q10 ∈
      Set.Icc (UL.exposureKnot j.castSucc) (UL.exposureKnot j.succ) :=
    ⟨by nlinarith [h00.1, h10.1, hlam.1, hlam.2], by nlinarith [h00.2, h10.2, hlam.1, hlam.2]⟩
  have hR : (1 - lam) * q01 + lam * q11 ∈
      Set.Icc (UL.exposureKnot j.castSucc) (UL.exposureKnot j.succ) :=
    ⟨by nlinarith [h01.1, h11.1, hlam.1, hlam.2], by nlinarith [h01.2, h11.2, hlam.1, hlam.2]⟩
  rw [exposureInterp_affine_on_seg g j hL hR hxi,
      exposureInterp_affine_on_seg g j h00 h10 hlam,
      exposureInterp_affine_on_seg g j h01 h11 hlam]

private lemma post_bilinear (g : Fin 12 → ℝ) {jp : Nat}
    {p00 p10 p01 p11 lam xi : ℝ}
    (hp : (jp = 11 ∧ 7 / 2 ≤ p00 ∧ 7 / 2 ≤ p10 ∧ 7 / 2 ≤ p01 ∧ 7 / 2 ≤ p11) ∨
      ∃ hjp : jp < 11,
        p00 ∈ Set.Icc (UL.exposureKnot (Fin.mk jp hjp).castSucc) (UL.exposureKnot (Fin.mk jp hjp).succ) ∧
        p10 ∈ Set.Icc (UL.exposureKnot (Fin.mk jp hjp).castSucc) (UL.exposureKnot (Fin.mk jp hjp).succ) ∧
        p01 ∈ Set.Icc (UL.exposureKnot (Fin.mk jp hjp).castSucc) (UL.exposureKnot (Fin.mk jp hjp).succ) ∧
        p11 ∈ Set.Icc (UL.exposureKnot (Fin.mk jp hjp).castSucc) (UL.exposureKnot (Fin.mk jp hjp).succ))
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hxi : xi ∈ Set.Icc (0 : ℝ) 1) :
    let p := (1 - xi) * ((1 - lam) * p00 + lam * p10) + xi * ((1 - lam) * p01 + lam * p11)
    UL.exposureInterp g (min (7 / 2 : ℝ) p) =
      (1 - xi) * ((1 - lam) * UL.exposureInterp g (min (7 / 2) p00) +
          lam * UL.exposureInterp g (min (7 / 2) p10)) +
        xi * ((1 - lam) * UL.exposureInterp g (min (7 / 2) p01) +
          lam * UL.exposureInterp g (min (7 / 2) p11)) := by
  dsimp only
  rcases hp with ⟨_, h00, h10, h01, h11⟩ | ⟨hjp, h00, h10, h01, h11⟩
  · have hL : 7 / 2 ≤ (1 - lam) * p00 + lam * p10 := by nlinarith [hlam.1, hlam.2]
    have hR : 7 / 2 ≤ (1 - lam) * p01 + lam * p11 := by nlinarith [hlam.1, hlam.2]
    have hP : 7 / 2 ≤ (1 - xi) * ((1 - lam) * p00 + lam * p10) +
        xi * ((1 - lam) * p01 + lam * p11) := by nlinarith [hxi.1, hxi.2]
    rw [min_eq_left hP, min_eq_left h00, min_eq_left h10, min_eq_left h01, min_eq_left h11]
    ring
  · have hs : UL.exposureKnot (Fin.mk jp hjp).succ ≤ 7 / 2 := by
      have h := UL.Proof_clm_v1.exposureKnot_strictMono.monotone
        (show (Fin.mk jp hjp).succ ≤ (11 : Fin 12) by change jp + 1 ≤ 11; omega)
      rwa [UL.Proof_clm_v1.exposureKnot_last, maxExposure_eq] at h
    have hL : (1 - lam) * p00 + lam * p10 ≤ 7 / 2 := by nlinarith [h00.2, h10.2, hlam.1, hlam.2]
    have hR : (1 - lam) * p01 + lam * p11 ≤ 7 / 2 := by nlinarith [h01.2, h11.2, hlam.1, hlam.2]
    have hP : (1 - xi) * ((1 - lam) * p00 + lam * p10) +
        xi * ((1 - lam) * p01 + lam * p11) ≤ 7 / 2 := by nlinarith [hxi.1, hxi.2]
    rw [min_eq_right hP, min_eq_right (h00.2.trans hs), min_eq_right (h10.2.trans hs),
        min_eq_right (h01.2.trans hs), min_eq_right (h11.2.trans hs)]
    exact exposureInterp_bilinear g ⟨jp, hjp⟩ h00 h10 h01 h11 hlam hxi

private lemma mkScore_ge_bernstein (γ : ℝ) (opp1 : Bool) (j : Fin 11) {jp : Nat}
    {t0 t1 q00 q10 q01 q11 lam xi X v : ℝ}
    (ht0 : t0 ∈ Set.Icc (0 : ℝ) 1) (ht1 : t1 ∈ Set.Icc (0 : ℝ) 1)
    (h00 : q00 ∈ Set.Icc (UL.exposureKnot j.castSucc) (UL.exposureKnot j.succ))
    (h10 : q10 ∈ Set.Icc (UL.exposureKnot j.castSucc) (UL.exposureKnot j.succ))
    (h01 : q01 ∈ Set.Icc (UL.exposureKnot j.castSucc) (UL.exposureKnot j.succ))
    (h11 : q11 ∈ Set.Icc (UL.exposureKnot j.castSucc) (UL.exposureKnot j.succ))
    (hp : (jp = 11 ∧ 7 / 2 ≤ q00 + t0 ∧ 7 / 2 ≤ q10 + t1 ∧ 7 / 2 ≤ q01 + t0 ∧ 7 / 2 ≤ q11 + t1) ∨
      ∃ hjp : jp < 11,
        q00 + t0 ∈ Set.Icc (UL.exposureKnot (Fin.mk jp hjp).castSucc) (UL.exposureKnot (Fin.mk jp hjp).succ) ∧
        q10 + t1 ∈ Set.Icc (UL.exposureKnot (Fin.mk jp hjp).castSucc) (UL.exposureKnot (Fin.mk jp hjp).succ) ∧
        q01 + t0 ∈ Set.Icc (UL.exposureKnot (Fin.mk jp hjp).castSucc) (UL.exposureKnot (Fin.mk jp hjp).succ) ∧
        q11 + t1 ∈ Set.Icc (UL.exposureKnot (Fin.mk jp hjp).castSucc) (UL.exposureKnot (Fin.mk jp hjp).succ))
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hxi : xi ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (τ : Fin 4) (eB pos : Fin 2) :
    let t := (1 - lam) * t0 + lam * t1
    let q := (1 - xi) * ((1 - lam) * q00 + lam * q10) + xi * ((1 - lam) * q01 + lam * q11)
    let α := (1 - lam) * mkAlpha opp1 t0 + lam * mkAlpha opp1 t1
    let b3 := fun (f : Fin 4 → ℝ) =>
      (1 - lam) ^ 3 * f 0 + (1 - lam) ^ 2 * lam * f 1 +
        (1 - lam) * lam ^ 2 * f 2 + lam ^ 3 * f 3
    (1 - xi) * b3 (fun r => mkYG γ opp1 t0 t1 q00 q10 τ eB pos v r + mkC t0 t1 q00 q10 X r) +
      xi * b3 (fun r => mkYG γ opp1 t0 t1 q01 q11 τ eB pos v r + mkC t0 t1 q01 q11 X r) ≤
      mkScoreG γ τ eB pos t q X α v := by
  set t := (1 - lam) * t0 + lam * t1
  set q := (1 - xi) * ((1 - lam) * q00 + lam * q10) + xi * ((1 - lam) * q01 + lam * q11)
  set α := (1 - lam) * mkAlpha opp1 t0 + lam * mkAlpha opp1 t1
  set q' := min (7 / 2 : ℝ) (q + t)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [ht0.1, ht1.1, hlam.1, hlam.2], by nlinarith [ht0.2, ht1.2, hlam.1, hlam.2]⟩
  have hq0 : 0 ≤ UL.exposureKnot j.castSucc := by
    rw [← UL.Proof_clm_v1.exposureKnot_zero]
    exact UL.Proof_clm_v1.exposureKnot_strictMono.monotone (Fin.zero_le _)
  have hq_nn : 0 ≤ q := by
    have hL : 0 ≤ (1 - lam) * q00 + lam * q10 := by nlinarith [h00.1, h10.1, hlam.1, hlam.2]
    have hR : 0 ≤ (1 - lam) * q01 + lam * q11 := by nlinarith [h01.1, h11.1, hlam.1, hlam.2]
    nlinarith [hxi.1, hxi.2]
  have hq'_mem : q' ∈ Set.Icc (0 : ℝ) UL.maxExposure := by
    rw [maxExposure_eq]
    exact ⟨le_min (by norm_num) (by linarith [ht.1]), min_le_left _ _⟩
  have hGval := paperCostTable_valid.2.2 τ eB q' hq'_mem
  have hs : 1 - 49 / 100 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hconc := mk_gain_sub_post_concave hGval.2.1 hGval.2.2 hs ht0 ht1 hlam hv pos
  dsimp only at hconc
  have hqt : q + t = (1 - xi) * ((1 - lam) * (q00 + t0) + lam * (q10 + t1)) +
      xi * ((1 - lam) * (q01 + t0) + lam * (q11 + t1)) := by
    simp only [q, t]; ring
  have hF : UL.paperCostTable.eval τ eB q v =
      (1 - xi) * ((1 - lam) * UL.paperCostTable.eval τ eB q00 v +
          lam * UL.paperCostTable.eval τ eB q10 v) +
        xi * ((1 - lam) * UL.paperCostTable.eval τ eB q01 v +
          lam * UL.paperCostTable.eval τ eB q11 v) :=
    exposureInterp_bilinear _ j h00 h10 h01 h11 hlam hxi
  have hFt : UL.paperCostTable.eval τ pos q v =
      (1 - xi) * ((1 - lam) * UL.paperCostTable.eval τ pos q00 v +
          lam * UL.paperCostTable.eval τ pos q10 v) +
        xi * ((1 - lam) * UL.paperCostTable.eval τ pos q01 v +
          lam * UL.paperCostTable.eval τ pos q11 v) :=
    exposureInterp_bilinear _ j h00 h10 h01 h11 hlam hxi
  have ha : UL.paperCostTable.evalBaseline q =
      (1 - xi) * ((1 - lam) * UL.paperCostTable.evalBaseline q00 +
          lam * UL.paperCostTable.evalBaseline q10) +
        xi * ((1 - lam) * UL.paperCostTable.evalBaseline q01 +
          lam * UL.paperCostTable.evalBaseline q11) :=
    exposureInterp_bilinear _ j h00 h10 h01 h11 hlam hxi
  have hG : UL.paperCostTable.eval τ eB q' = fun u =>
      (1 - xi) * ((1 - lam) * UL.paperCostTable.eval τ eB (min (7 / 2) (q00 + t0)) u +
          lam * UL.paperCostTable.eval τ eB (min (7 / 2) (q10 + t1)) u) +
        xi * ((1 - lam) * UL.paperCostTable.eval τ eB (min (7 / 2) (q01 + t0)) u +
          lam * UL.paperCostTable.eval τ eB (min (7 / 2) (q11 + t1)) u) := by
    ext u
    change UL.exposureInterp _ (min (7 / 2) (q + t)) = _
    rw [hqt]
    exact post_bilinear _ hp hlam hxi
  have hap : UL.paperCostTable.evalBaseline q' =
      (1 - xi) * ((1 - lam) * UL.paperCostTable.evalBaseline (min (7 / 2) (q00 + t0)) +
          lam * UL.paperCostTable.evalBaseline (min (7 / 2) (q10 + t1))) +
        xi * ((1 - lam) * UL.paperCostTable.evalBaseline (min (7 / 2) (q01 + t0)) +
          lam * UL.paperCostTable.evalBaseline (min (7 / 2) (q11 + t1))) := by
    change UL.exposureInterp _ (min (7 / 2) (q + t)) = _
    rw [hqt]
    exact post_bilinear _ hp hlam hxi
  have hP0 : post1 t0 pos (UL.paperCostTable.eval τ eB q') v =
      (1 - xi) * ((1 - lam) * post1 t0 pos (UL.paperCostTable.eval τ eB (min (7 / 2) (q00 + t0))) v +
          lam * post1 t0 pos (UL.paperCostTable.eval τ eB (min (7 / 2) (q10 + t1))) v) +
        xi * ((1 - lam) * post1 t0 pos (UL.paperCostTable.eval τ eB (min (7 / 2) (q01 + t0))) v +
          lam * post1 t0 pos (UL.paperCostTable.eval τ eB (min (7 / 2) (q11 + t1))) v) := by
    rw [hG, post1_affine_G, post1_affine_G, post1_affine_G]
  have hP1 : post1 t1 pos (UL.paperCostTable.eval τ eB q') v =
      (1 - xi) * ((1 - lam) * post1 t1 pos (UL.paperCostTable.eval τ eB (min (7 / 2) (q00 + t0))) v +
          lam * post1 t1 pos (UL.paperCostTable.eval τ eB (min (7 / 2) (q10 + t1))) v) +
        xi * ((1 - lam) * post1 t1 pos (UL.paperCostTable.eval τ eB (min (7 / 2) (q01 + t0))) v +
          lam * post1 t1 pos (UL.paperCostTable.eval τ eB (min (7 / 2) (q11 + t1))) v) := by
    rw [hG, post1_affine_G, post1_affine_G, post1_affine_G]
  have hstep : (1 - lam) * (z0Val t0 pos v - (1 - 49 / 100 * t) *
          post1 t0 pos (UL.paperCostTable.eval τ eB q') v) +
        lam * (z0Val t1 pos v - (1 - 49 / 100 * t) *
          post1 t1 pos (UL.paperCostTable.eval τ eB q') v) -
        γ * (49 / 100 * t) +
        ((1 - α) * UL.paperCostTable.eval τ eB q v + α * UL.paperCostTable.eval τ pos q v -
          UL.paperCostTable.evalBaseline q * X) +
        (1 - 49 / 100 * t) * (UL.paperCostTable.evalBaseline q' * (X + t * (1 - X))) ≤
      mkScoreG γ τ eB pos t q X α v := by
    simp only [mkScoreG, q']
    linarith
  refine le_trans (le_of_eq ?_) hstep
  rw [hP0, hP1, hF, hFt, ha, hap]
  simp only [mkYG, mkC, t, α]
  ring

/-! ### 3. Soundness of `mkPostHi`, `mkGainRaw`, `mkArcAt`, `mkConstInit`, `computeMkEdge` -/

private lemma mkPostHi_ge {ph : Phase8} {q' : ℝ} (hph : PhaseBounds ph q')
    (τ : Fin 4) (eB pos : Fin 2) {D T : Nat} (hD : 0 < D) (hTD : T ≤ D) (m : Fin 21) :
    (D : ℝ) * (1000000000 * post1 ((T : ℝ) / (D : ℝ)) pos
        (UL.paperCostTable.eval τ eB q') (UL.meshPoint m.val)) ≤
      (mkPostHi (ph.get (τ.val * 2 + eB.val)) D T (D - T) pos.val m.val : ℝ) := by
  set g := ph.get (τ.val * 2 + eB.val)
  let f : ℕ → ℝ := fun k =>
    if hk : k < 21 then UL.paperCostTable.eval τ eB q' (UL.meshPoint k) else 0
  have hf : ∀ k : Fin 21, (1000000000 : ℝ) * f k.val ≤ (g.get k.val : ℝ) + 1 := by
    intro k
    simp only [f, k.isLt, ↓reduceDIte]
    exact (hph.2 τ eB k).2
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hm20 : m.val ≤ 20 := by omega
  have hmsub : ((20 - m.val : Nat) : ℝ) = 20 - (m.val : ℝ) := Nat.cast_sub hm20
  unfold mkPostHi post1
  fin_cases pos
  · simp only [Fin.zero_eta, Fin.val_zero, show Nat.beq 0 0 = true from rfl, cond_true, ↓reduceIte]
    have hidx : D * m.val + T * (20 - m.val) ≤ 20 * D := by
      have : T * (20 - m.val) ≤ D * (20 - m.val) := Nat.mul_le_mul_right _ hTD
      have : D * m.val + D * (20 - m.val) = 20 * D := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hm20, Nat.mul_comm]
      omega
    have hb := blendNat_ge_of_le f g 1000000000 hf D (D * m.val + T * (20 - m.val)) hidx
    have harg : ((D * m.val + T * (20 - m.val) : Nat) : ℝ) / (20 * (D : ℝ)) =
        UL.meshPoint m.val + (T : ℝ) / (D : ℝ) * (1 - UL.meshPoint m.val) := by
      simp only [UL.meshPoint, UL.meshN]
      push_cast [hmsub]; field_simp
    rw [harg, ← eval_eq_meshInterp] at hb
    push_cast; exact hb
  · simp only [Fin.mk_one, Fin.val_one, show Nat.beq 1 0 = false from rfl, cond_false,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    set X := D - T
    have hXR : (X : ℝ) = (D : ℝ) - (T : ℝ) := Nat.cast_sub hTD
    have hb := blendNat_ge_of_le f g 1000000000 hf X (Nat.min (D * m.val) (20 * X))
      (Nat.min_le_right _ _)
    have hmin : ((Nat.min (D * m.val) (20 * X) : Nat) : ℝ) =
        20 * (D : ℝ) * min (UL.meshPoint m.val) (1 - (T : ℝ) / (D : ℝ)) := by
      simp only [UL.meshPoint, UL.meshN, Nat.min_def]
      split_ifs with h
      · have hR : (D : ℝ) * (m.val : ℝ) ≤ 20 * ((D : ℝ) - (T : ℝ)) := by
          have : ((D * m.val : Nat) : ℝ) ≤ ((20 * X : Nat) : ℝ) := by exact_mod_cast h
          push_cast [hXR] at this; exact this
        have hle : (m.val : ℝ) / 20 ≤ 1 - (T : ℝ) / (D : ℝ) := by
          rw [show 1 - (T : ℝ) / (D : ℝ) = ((D : ℝ) - (T : ℝ)) / (D : ℝ) by field_simp,
              div_le_div_iff₀ (by norm_num) hDR]
          linarith
        push_cast; rw [min_eq_left hle]; ring
      · have hR : 20 * ((D : ℝ) - (T : ℝ)) ≤ (D : ℝ) * (m.val : ℝ) := by
          have : ((20 * X : Nat) : ℝ) ≤ ((D * m.val : Nat) : ℝ) := by
            exact_mod_cast (by omega : 20 * X ≤ D * m.val)
          push_cast [hXR] at this; exact this
        have hle : 1 - (T : ℝ) / (D : ℝ) ≤ (m.val : ℝ) / 20 := by
          rw [show 1 - (T : ℝ) / (D : ℝ) = ((D : ℝ) - (T : ℝ)) / (D : ℝ) by field_simp,
              div_le_div_iff₀ hDR (by norm_num)]
          linarith
        push_cast [hXR]; rw [min_eq_right hle]; field_simp
    have harg : ((Nat.min (D * m.val) (20 * X) : Nat) : ℝ) / (20 * (X : ℝ)) =
        min (UL.meshPoint m.val) (1 - (T : ℝ) / (D : ℝ)) / (1 - (T : ℝ) / (D : ℝ)) := by
      by_cases hX0 : X = 0
      · have hTeq : T = D := by omega
        simp [hX0, hTeq, div_self hDR.ne']
      · have hXne : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hX0
        have h1t : 1 - (T : ℝ) / (D : ℝ) = (X : ℝ) / (D : ℝ) := by rw [hXR]; field_simp
        rw [hmin, h1t]; field_simp
    rw [harg, ← eval_eq_meshInterp] at hb
    have h20 : (1000000000 : ℝ) * UL.paperCostTable.eval τ eB q' 1 ≤ (g.v20 : ℝ) + 1 := by
      have hm1 : UL.meshPoint 20 = 1 := by norm_num [UL.meshPoint, UL.meshN]
      have hgv : g.get 20 = g.v20 := rfl
      have := (hph.2 τ eB ⟨20, by omega⟩).2
      simpa [hm1, hgv, g] using this
    have h1t : (D : ℝ) * (1 - (T : ℝ) / (D : ℝ)) = (X : ℝ) := by rw [hXR]; field_simp
    have htD : (D : ℝ) * ((T : ℝ) / (D : ℝ)) = (T : ℝ) := mul_div_cancel₀ _ hDR.ne'
    have hTnn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    have hlhs : (D : ℝ) * (1000000000 *
        ((1 - (T : ℝ) / (D : ℝ)) * UL.paperCostTable.eval τ eB q'
            (min (UL.meshPoint m.val) (1 - (T : ℝ) / (D : ℝ)) / (1 - (T : ℝ) / (D : ℝ))) +
          (T : ℝ) / (D : ℝ) * UL.paperCostTable.eval τ eB q' 1)) =
        (X : ℝ) * (1000000000 * UL.paperCostTable.eval τ eB q'
            (min (UL.meshPoint m.val) (1 - (T : ℝ) / (D : ℝ)) / (1 - (T : ℝ) / (D : ℝ)))) +
          (T : ℝ) * (1000000000 * UL.paperCostTable.eval τ eB q' 1) := by
      set A := UL.paperCostTable.eval τ eB q'
        (min (UL.meshPoint m.val) (1 - (T : ℝ) / (D : ℝ)) / (1 - (T : ℝ) / (D : ℝ)))
      set B := UL.paperCostTable.eval τ eB q' 1
      calc (D : ℝ) * (1000000000 * ((1 - (T : ℝ) / (D : ℝ)) * A + (T : ℝ) / (D : ℝ) * B))
          = ((D : ℝ) * (1 - (T : ℝ) / (D : ℝ))) * (1000000000 * A) +
              ((D : ℝ) * ((T : ℝ) / (D : ℝ))) * (1000000000 * B) := by ring
        _ = (X : ℝ) * (1000000000 * A) + (T : ℝ) * (1000000000 * B) := by rw [h1t, htD]
    rw [hlhs]
    push_cast
    nlinarith

private lemma mkGainRaw_eq {D T : Nat} (hD : 0 < D) (pos : Fin 2) (m : Fin 21) :
    (mkGainRaw D T pos.val m.val : ℝ) =
      (100 * (D : ℝ) * (D : ℝ)) * (1000000000 *
        (z0Val ((T : ℝ) / (D : ℝ)) pos (UL.meshPoint m.val) -
          3 / 5 * (49 / 100 * ((T : ℝ) / (D : ℝ))))) := by
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hmsub : ((20 - m.val : Nat) : ℝ) = 20 - (m.val : ℝ) := Nat.cast_sub (by omega)
  unfold mkGainRaw z0Val
  fin_cases pos
  · simp only [Fin.zero_eta, Fin.val_zero, show Nat.beq 0 0 = true from rfl, cond_true, ↓reduceIte,
      Int.ofNat_eq_natCast, UL.meshPoint, UL.meshN]
    push_cast [hmsub]; field_simp; try ring
  · simp only [Fin.mk_one, Fin.val_one, show Nat.beq 1 0 = false from rfl, cond_false,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Int.ofNat_eq_natCast, UL.meshPoint, UL.meshN]
    have hmin : ((Nat.min (T * 20) (D * (20 - m.val)) : Nat) : ℝ) =
        20 * (D : ℝ) * min ((T : ℝ) / (D : ℝ)) (1 - (m.val : ℝ) / 20) := by
      unfold Nat.min; rw [Nat.min_def]
      split_ifs with h
      · have hR : (T : ℝ) * 20 ≤ (D : ℝ) * (20 - (m.val : ℝ)) := by
          have : ((T * 20 : Nat) : ℝ) ≤ ((D * (20 - m.val) : Nat) : ℝ) := by exact_mod_cast h
          push_cast [hmsub] at this; exact this
        have hle : (T : ℝ) / (D : ℝ) ≤ 1 - (m.val : ℝ) / 20 := by
          rw [show 1 - (m.val : ℝ) / 20 = (20 - (m.val : ℝ)) / 20 by ring,
              div_le_div_iff₀ hDR (by norm_num)]
          linarith
        push_cast; rw [min_eq_left hle]; field_simp; try ring
      · have hR : (D : ℝ) * (20 - (m.val : ℝ)) ≤ (T : ℝ) * 20 := by
          have : ((D * (20 - m.val) : Nat) : ℝ) ≤ ((T * 20 : Nat) : ℝ) := by
            exact_mod_cast (by omega : D * (20 - m.val) ≤ T * 20)
          push_cast [hmsub] at this; exact this
        have hle : 1 - (m.val : ℝ) / 20 ≤ (T : ℝ) / (D : ℝ) := by
          rw [show 1 - (m.val : ℝ) / 20 = (20 - (m.val : ℝ)) / 20 by ring,
              div_le_div_iff₀ (by norm_num) hDR]
          linarith
        push_cast [hmsub]; rw [min_eq_right hle]; ring
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Nat.cast_mul, hmin]
    push_cast
    set M := min ((T : ℝ) / (D : ℝ)) (1 - (m.val : ℝ) / 20)
    field_simp; try ring

private lemma al_le_DD100 (opp1 : Bool) {D T : Nat} (hTD : T ≤ D) :
    cond opp1 (330 * T * (D - T)) 0 ≤ 100 * D * D := by
  cases opp1 with
  | false => simp
  | true =>
    simp only [cond_true]
    have h1 : 4 * (T * (D - T)) ≤ D * D := by
      have hR : 4 * ((T : ℤ) * ((D : ℤ) - (T : ℤ))) ≤ (D : ℤ) * (D : ℤ) := by
        nlinarith [sq_nonneg (2 * (T : ℤ) - (D : ℤ))]
      have hsub : ((D - T : Nat) : ℤ) = (D : ℤ) - (T : ℤ) := by omega
      have hZ : ((4 * (T * (D - T)) : Nat) : ℤ) ≤ ((D * D : Nat) : ℤ) := by
        push_cast [hsub]; exact hR
      exact_mod_cast hZ
    calc 330 * T * (D - T) = 330 * (T * (D - T)) := by ring
      _ ≤ 400 * (T * (D - T)) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 100 * (4 * (T * (D - T))) := by ring
      _ ≤ 100 * (D * D) := Nat.mul_le_mul_left 100 h1
      _ = 100 * D * D := by ring

private lemma al_cast (opp1 : Bool) {D T : Nat} (hD : 0 < D) (hTD : T ≤ D) :
    ((cond opp1 (330 * T * (D - T)) 0 : Nat) : ℝ) =
      (100 * (D : ℝ) * (D : ℝ)) * mkAlpha opp1 ((T : ℝ) / (D : ℝ)) := by
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hsub : ((D - T : Nat) : ℝ) = (D : ℝ) - (T : ℝ) := Nat.cast_sub hTD
  cases opp1 <;> simp [mkAlpha, hsub] <;> field_simp <;> ring

def EdgeLines.get (el : EdgeLines) : Fin 4 → Line3
  | 0 => el.L0
  | 1 => el.L1
  | 2 => el.L2
  | 3 => el.L3

def Int4.get (x : Int4) : Fin 4 → Int
  | 0 => x.x0
  | 1 => x.x1
  | 2 => x.x2
  | 3 => x.x3

private lemma foldArcs4_get (f : Nat → Nat → Int4 → Int4) (r : Fin 4)
    (fr : Nat → Nat → Int → Int)
    (hfr : ∀ tag pos b, (f tag pos b).get r = fr tag pos (b.get r)) :
    ∀ (as : List (Nat × Nat × Nat)) (bs : List Int4) (acc : EdgeLines),
      (foldArcs4 f as bs acc).get r = foldArcs fr as (bs.map fun b => b.get r) (acc.get r)
  | [], _, acc => rfl
  | (tag, pos, w) :: as, bs, acc => by
    cases bs with
    | nil =>
      simp only [foldArcs4, List.map_nil, foldArcs]
      rw [foldArcs4_get f r fr hfr as [] _]
      congr 1
      have h0 : (Int4.mk 0 0 0 0).get r = 0 := by fin_cases r <;> rfl
      have hf := hfr tag pos ⟨0, 0, 0, 0⟩
      rw [h0] at hf
      fin_cases r <;> simp [EdgeLines.get, addArc4, Int4.get] at hf ⊢ <;> rw [hf]
    | cons b bt =>
      simp only [foldArcs4, List.map_cons, foldArcs]
      rw [foldArcs4_get f r fr hfr as bt _]
      congr 1
      have hf := hfr tag pos b
      fin_cases r <;> simp [EdgeLines.get, addArc4, Int4.get] at hf ⊢ <;> rw [hf]

private lemma minLoop4_get (g : Nat → Int4) (r : Fin 4) :
    ∀ n acc, (minLoop4 g n acc).get r = minLoop (fun m => (g m).get r) n (acc.get r)
  | 0, acc => rfl
  | n + 1, acc => by
    simp only [minLoop4, minLoop]
    rw [minLoop4_get g r n]
    congr 1
    fin_cases r <;> rfl

private lemma min21_4_get (g : Nat → Int4) (r : Fin 4) :
    (min21_4 g).get r = min21 (fun m => (g m).get r) :=
  minLoop4_get g r 20 (g 0)

noncomputable def mkEdgeSumG (γ : ℝ) (opp1 : Bool) (t0 t1 q0 q1 X : ℝ)
    (p : Fin 4 → Fin 2 → Fin 2 → Fin 21 → ℝ) (r : Fin 4) : ℝ :=
  if opp1 then
    ∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, (arcW1 τ eB pos : ℝ) *
      ∑ k : Fin 21, p τ eB pos k *
        (mkYG γ true t0 t1 q0 q1 τ eB pos (UL.meshPoint k.val) r + mkC t0 t1 q0 q1 X r)
  else
    ∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ) *
      ∑ k : Fin 21, p τ e e k *
        (mkYG γ false t0 t1 q0 q1 τ e e (UL.meshPoint k.val) r + mkC t0 t1 q0 q1 X r)

def EdgeValidG (γ : ℝ) (opp1 : Bool) (s : EdgeSummary) : Prop :=
  0 < s.D ∧ s.T0 ≤ s.T1 ∧ s.T1 ≤ s.D ∧
  let t0 : ℝ := (s.T0 : ℝ) / (s.D : ℝ)
  let t1 : ℝ := (s.T1 : ℝ) / (s.D : ℝ)
  let q0 : ℝ := (s.q0 : ℝ) / (s.D : ℝ)
  let q1 : ℝ := (s.q1 : ℝ) / (s.D : ℝ)
  (s.l0 : ℝ) / (COORD : ℝ) ≤ 20 * UL.exposureLower q0 ∧
  20 * UL.exposureUpper q0 ≤ (s.u0 : ℝ) / (COORD : ℝ) ∧
  (s.l1 : ℝ) / (COORD : ℝ) ≤ 20 * UL.exposureLower q1 ∧
  20 * UL.exposureUpper q1 ≤ (s.u1 : ℝ) / (COORD : ℝ) ∧
  ∀ (r : Fin 4),
    0 ≤ (s.lines.get r).Sl ∧ (s.lines.get r).Su ≤ 0 ∧
    ∀ {l X u : ℝ}, 0 ≤ l → l ≤ X → X ≤ u →
      ∀ p : Fin 4 → Fin 2 → Fin 2 → Fin 21 → ℝ,
        (∀ τ eB pos, IsMeshVec X u (p τ eB pos)) →
        ((s.lines.get r).A : ℝ) + ((s.lines.get r).Sl : ℝ) * (20 * l) +
          ((s.lines.get r).Su : ℝ) * (20 * u) ≤
          1000000000 * mkEdgeSumG γ opp1 t0 t1 q0 q1 X p r

private lemma mkArcAt_raw_le (opp1 : Bool) {D T0 T1 : Nat} (hD : 0 < D)
    (hT0 : T0 ≤ D) (hT1 : T1 ≤ D)
    {q0 q1 : ℝ} {F0 F1 G0 G1 : Phase8}
    (hF0 : PhaseBounds F0 q0) (hF1 : PhaseBounds F1 q1)
    (hG0 : PhaseBounds G0 (min (7 / 2) (q0 + (T0 : ℝ) / D)))
    (hG1 : PhaseBounds G1 (min (7 / 2) (q1 + (T1 : ℝ) / D)))
    (τ : Fin 4) (eB pos : Fin 2) (b : Int4) (m : Fin 21) (r : Fin 4)
    (hr0 : r = 0 → T0 ≠ 0) :
    let X0 := D - T0; let X1 := D - T1
    let s0 := 100 * D - 49 * T0; let s1 := 100 * D - 49 * T1
    let DD100 := 100 * D * D
    let al0 := cond opp1 (330 * T0 * X0) 0
    let al1 := cond opp1 (330 * T1 * X1) 0
    let tag := τ.val * 2 + eB.val
    let tagPos := τ.val * 2 + pos.val
    ((mkArcAt D T0 T1 X0 X1 s0 s1 al0 al1 DD100
        (F0.get tag) (F1.get tag) (F0.get tagPos) (F1.get tagPos)
        (G0.get tag) (G1.get tag) pos.val b m.val).get r : ℝ) ≤
      (DD100 : ℝ) * (1000000000 *
        mkYG (3 / 5) opp1 ((T0 : ℝ) / D) ((T1 : ℝ) / D) q0 q1 τ eB pos (UL.meshPoint m.val) r -
        (b.get r : ℝ) * (m.val : ℝ)) := by
  dsimp only
  set t0 : ℝ := (T0 : ℝ) / (D : ℝ)
  set t1 : ℝ := (T1 : ℝ) / (D : ℝ)
  set DD : ℝ := 100 * (D : ℝ) * (D : ℝ)
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hDD : ((100 * D * D : Nat) : ℝ) = DD := by simp [DD]
  have hs0 : ((100 * D - 49 * T0 : Nat) : ℝ) = 100 * (D : ℝ) * (1 - 49 / 100 * t0) := by
    rw [Nat.cast_sub (by omega)]; push_cast; simp only [t0]; field_simp
  have hs1 : ((100 * D - 49 * T1 : Nat) : ℝ) = 100 * (D : ℝ) * (1 - 49 / 100 * t1) := by
    rw [Nat.cast_sub (by omega)]; push_cast; simp only [t1]; field_simp
  have hs0_nn : (0 : ℝ) ≤ ((100 * D - 49 * T0 : Nat) : ℝ) := Nat.cast_nonneg _
  have hs1_nn : (0 : ℝ) ≤ ((100 * D - 49 * T1 : Nat) : ℝ) := Nat.cast_nonneg _
  have hal0_le := al_le_DD100 opp1 hT0
  have hal1_le := al_le_DD100 opp1 hT1
  have hal0 := al_cast opp1 hD hT0
  have hal1 := al_cast opp1 hD hT1
  have hc0 : ((100 * D * D - cond opp1 (330 * T0 * (D - T0)) 0 : Nat) : ℝ) =
      DD * (1 - mkAlpha opp1 t0) := by
    rw [Nat.cast_sub hal0_le, hDD, hal0]; ring
  have hc1 : ((100 * D * D - cond opp1 (330 * T1 * (D - T1)) 0 : Nat) : ℝ) =
      DD * (1 - mkAlpha opp1 t1) := by
    rw [Nat.cast_sub hal1_le, hDD, hal1]; ring
  have hc0_nn : (0 : ℝ) ≤ ((100 * D * D - cond opp1 (330 * T0 * (D - T0)) 0 : Nat) : ℝ) := Nat.cast_nonneg _
  have hc1_nn : (0 : ℝ) ≤ ((100 * D * D - cond opp1 (330 * T1 * (D - T1)) 0 : Nat) : ℝ) := Nat.cast_nonneg _
  have hal0_nn : (0 : ℝ) ≤ ((cond opp1 (330 * T0 * (D - T0)) 0 : Nat) : ℝ) := Nat.cast_nonneg _
  have hal1_nn : (0 : ℝ) ≤ ((cond opp1 (330 * T1 * (D - T1)) 0 : Nat) : ℝ) := Nat.cast_nonneg _
  have hf0 := (hF0.2 τ eB m).1
  have hf1 := (hF1.2 τ eB m).1
  have hft0 := (hF0.2 τ pos m).1
  have hft1 := (hF1.2 τ pos m).1
  have hP00 := mkPostHi_ge hG0 τ eB pos hD hT0 m
  have hP01 := mkPostHi_ge hG1 τ eB pos hD hT0 m
  have hP10 := mkPostHi_ge hG0 τ eB pos hD hT1 m
  have hP11 := mkPostHi_ge hG1 τ eB pos hD hT1 m
  have hgv0 := mkGainRaw_eq hD pos m (T := T0)
  have hgv1 := mkGainRaw_eq hD pos m (T := T1)
  have hH00 : ((100 * D * D - cond opp1 (330 * T0 * (D - T0)) 0 : Nat) : ℝ) *
        ((F0.get (τ.val * 2 + eB.val)).get m.val : ℝ) +
      ((cond opp1 (330 * T0 * (D - T0)) 0 : Nat) : ℝ) *
        ((F0.get (τ.val * 2 + pos.val)).get m.val : ℝ) ≤
      DD * (1000000000 * ((1 - mkAlpha opp1 t0) * UL.paperCostTable.eval τ eB q0 (UL.meshPoint m.val) +
        mkAlpha opp1 t0 * UL.paperCostTable.eval τ pos q0 (UL.meshPoint m.val))) := by
    have := add_le_add (mul_le_mul_of_nonneg_left hf0 hc0_nn) (mul_le_mul_of_nonneg_left hft0 hal0_nn)
    refine this.trans_eq ?_; rw [hc0, hal0]; ring
  have hH01 : ((100 * D * D - cond opp1 (330 * T0 * (D - T0)) 0 : Nat) : ℝ) *
        ((F1.get (τ.val * 2 + eB.val)).get m.val : ℝ) +
      ((cond opp1 (330 * T0 * (D - T0)) 0 : Nat) : ℝ) *
        ((F1.get (τ.val * 2 + pos.val)).get m.val : ℝ) ≤
      DD * (1000000000 * ((1 - mkAlpha opp1 t0) * UL.paperCostTable.eval τ eB q1 (UL.meshPoint m.val) +
        mkAlpha opp1 t0 * UL.paperCostTable.eval τ pos q1 (UL.meshPoint m.val))) := by
    have := add_le_add (mul_le_mul_of_nonneg_left hf1 hc0_nn) (mul_le_mul_of_nonneg_left hft1 hal0_nn)
    refine this.trans_eq ?_; rw [hc0, hal0]; ring
  have hH10 : ((100 * D * D - cond opp1 (330 * T1 * (D - T1)) 0 : Nat) : ℝ) *
        ((F0.get (τ.val * 2 + eB.val)).get m.val : ℝ) +
      ((cond opp1 (330 * T1 * (D - T1)) 0 : Nat) : ℝ) *
        ((F0.get (τ.val * 2 + pos.val)).get m.val : ℝ) ≤
      DD * (1000000000 * ((1 - mkAlpha opp1 t1) * UL.paperCostTable.eval τ eB q0 (UL.meshPoint m.val) +
        mkAlpha opp1 t1 * UL.paperCostTable.eval τ pos q0 (UL.meshPoint m.val))) := by
    have := add_le_add (mul_le_mul_of_nonneg_left hf0 hc1_nn) (mul_le_mul_of_nonneg_left hft0 hal1_nn)
    refine this.trans_eq ?_; rw [hc1, hal1]; ring
  have hH11 : ((100 * D * D - cond opp1 (330 * T1 * (D - T1)) 0 : Nat) : ℝ) *
        ((F1.get (τ.val * 2 + eB.val)).get m.val : ℝ) +
      ((cond opp1 (330 * T1 * (D - T1)) 0 : Nat) : ℝ) *
        ((F1.get (τ.val * 2 + pos.val)).get m.val : ℝ) ≤
      DD * (1000000000 * ((1 - mkAlpha opp1 t1) * UL.paperCostTable.eval τ eB q1 (UL.meshPoint m.val) +
        mkAlpha opp1 t1 * UL.paperCostTable.eval τ pos q1 (UL.meshPoint m.val))) := by
    have := add_le_add (mul_le_mul_of_nonneg_left hf1 hc1_nn) (mul_le_mul_of_nonneg_left hft1 hal1_nn)
    refine this.trans_eq ?_; rw [hc1, hal1]; ring
  have hsP : ∀ (sN : Nat) (sR : ℝ) (pN : Nat) (pR : ℝ),
      (sN : ℝ) = 100 * (D : ℝ) * sR →
      (D : ℝ) * (1000000000 * pR) ≤ (pN : ℝ) →
      DD * (1000000000 * (sR * pR)) ≤ (sN : ℝ) * (pN : ℝ) := by
    intro sN sR pN pR hs hp
    have := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg sN)
    refine le_trans (le_of_eq ?_) this
    rw [hs]; simp only [DD]; ring
  have hs0P00 := hsP _ _ _ _ hs0 hP00
  have hs0P01 := hsP _ _ _ _ hs0 hP01
  have hs0P10 := hsP _ _ _ _ hs0 hP10
  have hs0P11 := hsP _ _ _ _ hs0 hP11
  have hs1P00 := hsP _ _ _ _ hs1 hP00
  have hs1P01 := hsP _ _ _ _ hs1 hP01
  have hs1P10 := hsP _ _ _ _ hs1 hP10
  have hs1P11 := hsP _ _ _ _ hs1 hP11
  fin_cases r
  · have hT0ne : Nat.beq T0 0 = false := by
      cases h : Nat.beq T0 0
      · rfl
      · exact absurd (Nat.beq_eq.mp h) (hr0 rfl)
    simp only [Fin.zero_eta, mkArcAt, Int4.get, hT0ne, cond_false, mkYG, Int.ofNat_eq_natCast]
    push_cast
    rw [hgv0]
    simp only [DD, t0, t1] at hH00 hs0P00 ⊢
    linarith
  · simp only [Fin.mk_one, mkArcAt, Int4.get, mkYG, Int.ofNat_eq_natCast]
    push_cast
    rw [hgv0, hgv1]
    simp only [DD, t0, t1] at hH00 hH01 hH10 hs0P01 hs0P10 hs1P00 ⊢
    linarith
  · simp only [mkArcAt, Int4.get, mkYG, Int.ofNat_eq_natCast]
    push_cast
    rw [hgv0, hgv1]
    simp only [DD, t0, t1] at hH01 hH10 hH11 hs0P11 hs1P01 hs1P10 ⊢
    linarith
  · simp only [mkArcAt, Int4.get, mkYG, Int.ofNat_eq_natCast]
    push_cast
    rw [hgv1]
    simp only [DD, t0, t1] at hH11 hs1P11 ⊢
    linarith

private lemma mkConstInit_le (den : Nat) {D T0 T1 : Nat} (hD : 0 < D)
    (hT0 : T0 ≤ D) (hT1 : T1 ≤ D)
    {q0 q1 X : ℝ} (hX0 : 0 ≤ X) {F0 F1 G0 G1 : Phase8}
    (hF0 : PhaseBounds F0 q0) (hF1 : PhaseBounds F1 q1)
    (hG0 : PhaseBounds G0 (min (7 / 2) (q0 + (T0 : ℝ) / D)))
    (hG1 : PhaseBounds G1 (min (7 / 2) (q1 + (T1 : ℝ) / D)))
    (r : Fin 4) (hr0 : r = 0 → T0 ≠ 0) :
    let init := mkConstInit den D T0 T1 (D - T0) (D - T1)
      (100 * D - 49 * T0) (100 * D - 49 * T1) (100 * D * D)
      F0.base F1.base G0.base G1.base
    (init.get r).Su = 0 ∧
    ((init.get r).A : ℝ) + ((init.get r).Sl : ℝ) * (20 * X) ≤
      (den : ℝ) * (1000000000 * mkC ((T0 : ℝ) / D) ((T1 : ℝ) / D) q0 q1 X r) := by
  set t0 : ℝ := (T0 : ℝ) / (D : ℝ)
  set t1 : ℝ := (T1 : ℝ) / (D : ℝ)
  set DD : Nat := 100 * D * D
  have hDD_pos : 0 < DD := by positivity
  have hDD20_pos : 0 < 20 * DD := by positivity
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hDDR : (0 : ℝ) < (DD : ℝ) := Nat.cast_pos.mpr hDD_pos
  have hs0 : ((100 * D - 49 * T0 : Nat) : ℝ) = 100 * (D : ℝ) * (1 - 49 / 100 * t0) := by
    rw [Nat.cast_sub (by omega)]; push_cast; simp only [t0]; field_simp
  have hs1 : ((100 * D - 49 * T1 : Nat) : ℝ) = 100 * (D : ℝ) * (1 - 49 / 100 * t1) := by
    rw [Nat.cast_sub (by omega)]; push_cast; simp only [t1]; field_simp
  have hx0 : ((D - T0 : Nat) : ℝ) = (D : ℝ) * (1 - t0) := by
    rw [Nat.cast_sub hT0]; simp only [t0]; field_simp
  have hx1 : ((D - T1 : Nat) : ℝ) = (D : ℝ) * (1 - t1) := by
    rw [Nat.cast_sub hT1]; simp only [t1]; field_simp
  have ht0' : (T0 : ℝ) = (D : ℝ) * t0 := by simp only [t0]; field_simp
  have ht1' : (T1 : ℝ) = (D : ℝ) * t1 := by simp only [t1]; field_simp
  have htri : ∀ (sN : Nat) (sR : ℝ) (apN : Nat) (apR : ℝ) (uN : Nat) (uR : ℝ),
      (sN : ℝ) = 100 * (D : ℝ) * sR →
      (apN : ℝ) ≤ 1000000000 * apR →
      (uN : ℝ) = (D : ℝ) * uR →
      ((sN * apN * uN : Nat) : ℝ) ≤ (DD : ℝ) * (1000000000 * (sR * apR * uR)) := by
    intro sN sR apN apR uN uR hs hap hu
    push_cast
    have h1 : (sN : ℝ) * (apN : ℝ) * (uN : ℝ) ≤ (sN : ℝ) * (1000000000 * apR) * (uN : ℝ) := by
      have := mul_le_mul_of_nonneg_left hap (Nat.cast_nonneg sN)
      exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg uN)
    refine h1.trans_eq ?_
    rw [hs, hu]; simp only [DD]; push_cast; ring
  have ha0 : (DD : ℝ) * (1000000000 * UL.paperCostTable.evalBaseline q0) ≤
      ((DD * (F0.base + 1) : Nat) : ℝ) := by
    push_cast; exact mul_le_mul_of_nonneg_left hF0.1.2 hDDR.le
  have ha1 : (DD : ℝ) * (1000000000 * UL.paperCostTable.evalBaseline q1) ≤
      ((DD * (F1.base + 1) : Nat) : ℝ) := by
    push_cast; exact mul_le_mul_of_nonneg_left hF1.1.2 hDDR.le
  have hap0 := hG0.1.1
  have hap1 := hG1.1.1
  have hcomb : ∀ (n0 : Nat) (n1 : Int) (R0 R1 : ℝ),
      (n0 : ℝ) ≤ (DD : ℝ) * (1000000000 * R0) →
      (n1 : ℝ) ≤ (DD : ℝ) * (1000000000 * R1) →
      ((Int.ofNat den * Int.ofNat (n0 / DD) : Int) : ℝ) +
        ((Int.ofNat den * (n1 / Int.ofNat (20 * DD)) : Int) : ℝ) * (20 * X) ≤
        (den : ℝ) * (1000000000 * (R0 + R1 * X)) := by
    intro n0 n1 R0 R1 h0 h1
    have hd0 : ((n0 / DD : Nat) : ℝ) ≤ 1000000000 * R0 := by
      refine (nat_div_le_real n0 hDD_pos).trans ?_
      rw [div_le_iff₀ hDDR]; linarith
    have hd1 : ((n1 / Int.ofNat (20 * DD) : Int) : ℝ) ≤ 1000000000 * R1 / 20 := by
      refine (int_ediv_le_real n1 hDD20_pos).trans ?_
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
    have hstep : ((n0 / DD : Nat) : ℝ) + ((n1 / ((20 * DD : Nat) : Int) : Int) : ℝ) * (20 * X) ≤
        1000000000 * (R0 + R1 * X) := by
      have hd1' : ((n1 / ((20 * DD : Nat) : Int) : Int) : ℝ) ≤ 1000000000 * R1 / 20 := by
        simpa [Int.ofNat_eq_natCast] using hd1
      nlinarith
    have hden_nn : (0 : ℝ) ≤ (den : ℝ) := Nat.cast_nonneg den
    have := mul_le_mul_of_nonneg_left hstep hden_nn
    linarith
  dsimp only [mkConstInit]
  fin_cases r
  · have hT0ne : Nat.beq T0 0 = false := by
      cases h : Nat.beq T0 0
      · rfl
      · exact absurd (Nat.beq_eq.mp h) (hr0 rfl)
    simp only [Fin.zero_eta, EdgeLines.get, hT0ne, cond_false, mkC, true_and]
    refine hcomb _ _ _ _ ?_ ?_
    · exact htri _ _ _ _ _ _ hs0 hap0 ht0'
    · have ht := htri _ _ _ _ _ _ hs0 hap0 hx0
      simp only [Int.ofNat_eq_natCast]; push_cast at ht ha0 ⊢; linarith
  · simp only [Fin.mk_one, EdgeLines.get, mkC, true_and]
    refine hcomb _ _ _ _ ?_ ?_
    · have k1 := htri _ _ _ _ _ _ hs1 hap0 ht0'
      have k2 := htri _ _ _ _ _ _ hs0 hap1 ht0'
      have k3 := htri _ _ _ _ _ _ hs0 hap0 ht1'
      push_cast at k1 k2 k3 ⊢; linarith
    · have k1 := htri _ _ _ _ _ _ hs1 hap0 hx0
      have k2 := htri _ _ _ _ _ _ hs0 hap1 hx0
      have k3 := htri _ _ _ _ _ _ hs0 hap0 hx1
      simp only [Int.ofNat_eq_natCast]; push_cast at k1 k2 k3 ha0 ha1 ⊢; linarith
  · simp only [EdgeLines.get, mkC, true_and]
    refine hcomb _ _ _ _ ?_ ?_
    · have k1 := htri _ _ _ _ _ _ hs1 hap1 ht0'
      have k2 := htri _ _ _ _ _ _ hs1 hap0 ht1'
      have k3 := htri _ _ _ _ _ _ hs0 hap1 ht1'
      push_cast at k1 k2 k3 ⊢; linarith
    · have k1 := htri _ _ _ _ _ _ hs1 hap1 hx0
      have k2 := htri _ _ _ _ _ _ hs1 hap0 hx1
      have k3 := htri _ _ _ _ _ _ hs0 hap1 hx1
      simp only [Int.ofNat_eq_natCast]; push_cast at k1 k2 k3 ha0 ha1 ⊢; linarith
  · simp only [EdgeLines.get, mkC, true_and]
    refine hcomb _ _ _ _ ?_ ?_
    · exact htri _ _ _ _ _ _ hs1 hap1 ht1'
    · have ht := htri _ _ _ _ _ _ hs1 hap1 hx1
      simp only [Int.ofNat_eq_natCast]; push_cast at ht ha1 ⊢; linarith

private lemma checkMkEdge_sound {opp1 : Bool} {j : Nat} {s : EdgeSummary}
    {jp : Nat} {bs : List Int4}
    (hchk : checkMkEdge opp1 j s jp bs = true) :
    EdgeValidG (3 / 5) opp1 s := by
  simp only [checkMkEdge, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, EdgeLines.beq_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hD, hT01⟩, hT1D⟩, hq0⟩, hq1⟩, hp0⟩, hp1⟩, hl0⟩, hu0⟩, hl1⟩, hu1⟩, hlines⟩
  have hDpos : 0 < s.D := by omega
  have hT0D : s.T0 ≤ s.D := hT01.trans hT1D
  have hF0 := interpPhase_bounds hDpos hq0
  have hF1 := interpPhase_bounds hDpos hq1
  have hG0 : PhaseBounds (interpPost jp (s.q0 + s.T0) s.D)
      (min (7 / 2) ((s.q0 : ℝ) / s.D + (s.T0 : ℝ) / s.D)) := by
    have := interpPost_bounds hDpos hp0
    rwa [Nat.cast_add, add_div] at this
  have hG1 : PhaseBounds (interpPost jp (s.q1 + s.T1) s.D)
      (min (7 / 2) ((s.q1 : ℝ) / s.D + (s.T1 : ℝ) / s.D)) := by
    have := interpPost_bounds hDpos hp1
    rwa [Nat.cast_add, add_div] at this
  obtain ⟨hj, hq0mem⟩ := inKnotSeg_iff hDpos hq0
  have hq0_le : (s.q0 : ℝ) / (s.D : ℝ) ≤ 7 / 2 := by
    have hs : UL.exposureKnot (Fin.mk j hj).succ ≤ UL.exposureKnot 11 :=
      UL.Proof_clm_v1.exposureKnot_strictMono.monotone (by change j + 1 ≤ 11; omega)
    rw [UL.Proof_clm_v1.exposureKnot_last, maxExposure_eq] at hs
    exact hq0mem.2.trans hs
  refine ⟨hDpos, hT01, hT1D, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hl0]; exact meanLo_le s.q0 hDpos
  · rw [← hu0]; exact le_meanHi s.q0 hDpos
  · rw [← hl1]; exact meanLo_le s.q1 hDpos
  · rw [← hu1]; exact le_meanHi s.q1 hDpos
  intro r
  rw [← hlines]
  by_cases hr0 : r = 0 ∧ s.T0 = 0
  · rcases hr0 with ⟨rfl, hT0z⟩
    have hL0 : (computeMkEdge opp1 j jp s.D s.T0 s.T1 s.q0 s.q1 bs).get 0 = ⟨0, 0, 0⟩ := by
      simp [computeMkEdge, hT0z, EdgeLines.get]
    rw [hL0]
    refine ⟨le_rfl, le_rfl, fun {l X u} _ _ _ p _ => ?_⟩
    simp only [Int.cast_zero, zero_mul, add_zero, mkEdgeSumG, hT0z, Nat.cast_zero, zero_div]
    split_ifs
    · have : ∀ τ eB pos (k : Fin 21),
          mkYG (3 / 5) true 0 ((s.T1 : ℝ) / s.D) ((s.q0 : ℝ) / s.D) ((s.q1 : ℝ) / s.D)
            τ eB pos (UL.meshPoint k.val) 0 +
          mkC 0 ((s.T1 : ℝ) / s.D) ((s.q0 : ℝ) / s.D) ((s.q1 : ℝ) / s.D) X 0 = 0 := by
        intro τ eB pos k
        rw [mkY_zero_at_t0 (3 / 5) _ _ _ _ hq0_le _ _ _ (meshPoint_mem_Icc k),
            mkC_zero_at_t0 _ _ _ _ hq0_le, add_zero]
      simp [this]
    · have : ∀ τ e (k : Fin 21),
          mkYG (3 / 5) false 0 ((s.T1 : ℝ) / s.D) ((s.q0 : ℝ) / s.D) ((s.q1 : ℝ) / s.D)
            τ e e (UL.meshPoint k.val) 0 +
          mkC 0 ((s.T1 : ℝ) / s.D) ((s.q0 : ℝ) / s.D) ((s.q1 : ℝ) / s.D) X 0 = 0 := by
        intro τ e k
        rw [mkY_zero_at_t0 (3 / 5) _ _ _ _ hq0_le _ _ _ (meshPoint_mem_Icc k),
            mkC_zero_at_t0 _ _ _ _ hq0_le, add_zero]
      simp [this]
  · have hr0' : r = 0 → s.T0 ≠ 0 := fun h1 h2 => hr0 ⟨h1, h2⟩
    set F0 := interpPhase j s.q0 s.D
    set F1 := interpPhase j s.q1 s.D
    set G0 := interpPost jp (s.q0 + s.T0) s.D
    set G1 := interpPost jp (s.q1 + s.T1) s.D
    set X0 := s.D - s.T0
    set X1 := s.D - s.T1
    set s0 := 100 * s.D - 49 * s.T0
    set s1 := 100 * s.D - 49 * s.T1
    set DD100 := 100 * s.D * s.D
    set al0 := cond opp1 (330 * s.T0 * X0) 0
    set al1 := cond opp1 (330 * s.T1 * X1) 0
    set den := cond opp1 3000000 20000
    set arcs := cond opp1 arcs1 arcs0
    set init := mkConstInit den s.D s.T0 s.T1 X0 X1 s0 s1 DD100 F0.base F1.base G0.base G1.base
    let f4 : Nat → Nat → Int4 → Int4 := fun tag pos b =>
      let tagPos := 2 * (tag / 2) + pos
      let mn := min21_4 (mkArcAt s.D s.T0 s.T1 X0 X1 s0 s1 al0 al1 DD100
        (F0.get tag) (F1.get tag) (F0.get tagPos) (F1.get tagPos)
        (G0.get tag) (G1.get tag) pos b)
      ⟨cond (Nat.beq s.T0 0) 0 (mn.x0 / Int.ofNat DD100),
       mn.x1 / Int.ofNat DD100, mn.x2 / Int.ofNat DD100, mn.x3 / Int.ofNat DD100⟩
    let mkB : Int → Int4 := fun bi => ⟨bi, bi, bi, bi⟩
    let fr : Nat → Nat → Int → Int := fun tag pos bi =>
      let tagPos := 2 * (tag / 2) + pos
      min21 (fun m => (mkArcAt s.D s.T0 s.T1 X0 X1 s0 s1 al0 al1 DD100
        (F0.get tag) (F1.get tag) (F0.get tagPos) (F1.get tagPos)
        (G0.get tag) (G1.get tag) pos (mkB bi) m).get r) / Int.ofNat DD100
    have hfr : ∀ tag pos b, (f4 tag pos b).get r = fr tag pos (b.get r) := by
      intro tag pos b
      have hproj : ∀ m, (mkArcAt s.D s.T0 s.T1 X0 X1 s0 s1 al0 al1 DD100
          (F0.get tag) (F1.get tag) (F0.get (2 * (tag / 2) + pos)) (F1.get (2 * (tag / 2) + pos))
          (G0.get tag) (G1.get tag) pos b m).get r =
        (mkArcAt s.D s.T0 s.T1 X0 X1 s0 s1 al0 al1 DD100
          (F0.get tag) (F1.get tag) (F0.get (2 * (tag / 2) + pos)) (F1.get (2 * (tag / 2) + pos))
          (G0.get tag) (G1.get tag) pos (mkB (b.get r)) m).get r := by
        intro m; fin_cases r <;> rfl
      have hmn := min21_4_get (mkArcAt s.D s.T0 s.T1 X0 X1 s0 s1 al0 al1 DD100
        (F0.get tag) (F1.get tag) (F0.get (2 * (tag / 2) + pos)) (F1.get (2 * (tag / 2) + pos))
        (G0.get tag) (G1.get tag) pos b) r
      simp only [hproj] at hmn
      fin_cases r
      · have hT0ne : Nat.beq s.T0 0 = false := by
          cases h : Nat.beq s.T0 0
          · rfl
          · exact absurd (Nat.beq_eq.mp h) (hr0' rfl)
        simp only [f4, fr, Int4.get, hT0ne, cond_false] at hmn ⊢
        rw [hmn]
      · simp only [f4, fr, Int4.get] at hmn ⊢; rw [hmn]
      · simp only [f4, fr, Int4.get] at hmn ⊢; rw [hmn]
      · simp only [f4, fr, Int4.get] at hmn ⊢; rw [hmn]
    have hget : (computeMkEdge opp1 j jp s.D s.T0 s.T1 s.q0 s.q1 bs).get r =
        (foldArcs fr arcs (bs.map fun b => b.get r) (init.get r)).fromAcc := by
      have h1 : (computeMkEdge opp1 j jp s.D s.T0 s.T1 s.q0 s.q1 bs).get r =
          ((foldArcs4 f4 arcs bs init).get r).fromAcc := by
        let res := EdgeLines.fromAcc (foldArcs4 f4 arcs bs init)
        have hcomp : computeMkEdge opp1 j jp s.D s.T0 s.T1 s.q0 s.q1 bs =
            cond (Nat.beq s.T0 0) ⟨⟨0, 0, 0⟩, res.L1, res.L2, res.L3⟩ res := rfl
        have hres : ∀ (b : Bool), (b = true → r ≠ 0) →
            (cond b (⟨⟨0, 0, 0⟩, res.L1, res.L2, res.L3⟩ : EdgeLines) res).get r = res.get r := by
          intro b hb
          cases b with
          | false => rfl
          | true =>
            fin_cases r
            · exact absurd rfl (hb rfl)
            · rfl
            · rfl
            · rfl
        rw [hcomp, hres _ (fun ht hr => hr0' hr (Nat.beq_eq.mp ht))]
        fin_cases r <;> rfl
      rw [h1, foldArcs4_get f4 r fr hfr]
    rw [hget]
    -- Prove the bound for all l, X, u, p (and sign of Sl, Su by plugging in l=X=u=0, p = dirac 0!)
    have hmain : ∀ {l X u : ℝ}, 0 ≤ l → l ≤ X → X ≤ u →
        ∀ p : Fin 4 → Fin 2 → Fin 2 → Fin 21 → ℝ,
          (∀ τ eB pos, IsMeshVec X u (p τ eB pos)) →
          0 ≤ (foldArcs fr arcs (bs.map fun b => b.get r) (init.get r)).fromAcc.Sl ∧
          (foldArcs fr arcs (bs.map fun b => b.get r) (init.get r)).fromAcc.Su ≤ 0 ∧
          ((foldArcs fr arcs (bs.map fun b => b.get r) (init.get r)).fromAcc.A : ℝ) +
            ((foldArcs fr arcs (bs.map fun b => b.get r) (init.get r)).fromAcc.Sl : ℝ) * (20 * l) +
            ((foldArcs fr arcs (bs.map fun b => b.get r) (init.get r)).fromAcc.Su : ℝ) * (20 * u) ≤
            1000000000 * mkEdgeSumG (3 / 5) opp1 ((s.T0 : ℝ) / s.D) ((s.T1 : ℝ) / s.D)
              ((s.q0 : ℝ) / s.D) ((s.q1 : ℝ) / s.D) X p r := by
      intro l X u hl0 hlX hXu p hp
      have hX0 : 0 ≤ X := hl0.trans hlX
      obtain ⟨hinitSu, hinitLe⟩ := mkConstInit_le den hDpos hT0D hT1D hX0 hF0 hF1 hG0 hG1 r hr0'
      let τOf : Nat → Fin 4 := fun tag => ⟨(tag / 2) % 4, Nat.mod_lt _ (by norm_num)⟩
      let eOf : Nat → Fin 2 := fun tag => ⟨tag % 2, Nat.mod_lt _ (by norm_num)⟩
      let posOf : Nat → Fin 2 := fun pos => ⟨pos % 2, Nat.mod_lt _ (by norm_num)⟩
      let pFun : Nat → Nat → Fin 21 → ℝ := fun tag pos => p (τOf tag) (eOf tag) (posOf pos)
      let valFun : Nat → Nat → ℝ := fun tag pos =>
        ∑ k : Fin 21, pFun tag pos k * (1000000000 *
          mkYG (3 / 5) opp1 ((s.T0 : ℝ) / s.D) ((s.T1 : ℝ) / s.D)
            ((s.q0 : ℝ) / s.D) ((s.q1 : ℝ) / s.D)
            (τOf tag) (eOf tag) (posOf pos) (UL.meshPoint k.val) r)
      have hDD_pos : 0 < DD100 := by positivity
      have hDDR : (0 : ℝ) < (DD100 : ℝ) := Nat.cast_pos.mpr hDD_pos
      have harc_ok : ∀ a ∈ arcs, a.1 < 8 ∧ a.2.1 < 2 := by
        intro a ha
        cases opp1 with
        | false =>
          simp only [arcs, cond_false, arcs0, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        | true =>
          simp only [arcs, cond_true, arcs1, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hinitSu' : (init.get r).Su = 0 := hinitSu
      have hinitLe' : ((init.get r).A : ℝ) + ((init.get r).Sl : ℝ) * (20 * X) ≤
          (den : ℝ) * (1000000000 * mkC ((s.T0 : ℝ) / s.D) ((s.T1 : ℝ) / s.D)
            ((s.q0 : ℝ) / s.D) ((s.q1 : ℝ) / s.D) X r) := hinitLe
      obtain ⟨hSu, hfold⟩ := foldArcs_sound fr valFun pFun (X := X) (u := u)
        arcs (bs.map fun b => b.get r)
        (init.get r) ((den : ℝ) * (1000000000 * mkC ((s.T0 : ℝ) / s.D) ((s.T1 : ℝ) / s.D)
          ((s.q0 : ℝ) / s.D) ((s.q1 : ℝ) / s.D) X r))
        (by rw [hinitSu'])
        (by rw [hinitSu']; simpa using hinitLe')
        (fun a ha => by
          obtain ⟨ha1, ha2⟩ := harc_ok a ha
          refine ⟨hp _ _ _, fun bi => meshVec_line_le (hp _ _ _) fun m => ?_⟩
          have htag_eq : (τOf a.1).val * 2 + (eOf a.1).val = a.1 := by
            dsimp [τOf, eOf]; omega
          have htp_eq : (τOf a.1).val * 2 + (posOf a.2.1).val = 2 * (a.1 / 2) + a.2.1 := by
            dsimp [τOf, posOf]; omega
          have hpos_eq : (posOf a.2.1).val = a.2.1 := by
            dsimp [posOf]; omega
          have hraw := mkArcAt_raw_le opp1 hDpos hT0D hT1D hF0 hF1 hG0 hG1
            (τOf a.1) (eOf a.1) (posOf a.2.1) (mkB bi) m r hr0'
          dsimp only at hraw
          rw [htag_eq, htp_eq, hpos_eq] at hraw
          have hmkB : (mkB bi).get r = bi := by fin_cases r <;> rfl
          rw [hmkB] at hraw
          have hmin := min21_le (fun k => (mkArcAt s.D s.T0 s.T1 X0 X1 s0 s1 al0 al1 DD100
            (F0.get a.1) (F1.get a.1) (F0.get (2 * (a.1 / 2) + a.2.1))
            (F1.get (2 * (a.1 / 2) + a.2.1))
            (G0.get a.1) (G1.get a.1) a.2.1 (mkB bi) k).get r) m
          have hminR : ((min21 (fun k => (mkArcAt s.D s.T0 s.T1 X0 X1 s0 s1 al0 al1 DD100
              (F0.get a.1) (F1.get a.1) (F0.get (2 * (a.1 / 2) + a.2.1))
              (F1.get (2 * (a.1 / 2) + a.2.1))
              (G0.get a.1) (G1.get a.1) a.2.1 (mkB bi) k).get r) : Int) : ℝ) ≤
              (DD100 : ℝ) * (1000000000 * mkYG (3 / 5) opp1 ((s.T0 : ℝ) / s.D) ((s.T1 : ℝ) / s.D)
                ((s.q0 : ℝ) / s.D) ((s.q1 : ℝ) / s.D)
                (τOf a.1) (eOf a.1) (posOf a.2.1) (UL.meshPoint m.val) r -
                (bi : ℝ) * (m.val : ℝ)) :=
            (Int.cast_le.mpr hmin).trans hraw
          have hfr_le : (fr a.1 a.2.1 bi : ℝ) ≤
              1000000000 * mkYG (3 / 5) opp1 ((s.T0 : ℝ) / s.D) ((s.T1 : ℝ) / s.D)
                ((s.q0 : ℝ) / s.D) ((s.q1 : ℝ) / s.D)
                (τOf a.1) (eOf a.1) (posOf a.2.1) (UL.meshPoint m.val) r -
                (bi : ℝ) * (m.val : ℝ) := by
            refine (int_ediv_le_real _ hDD_pos).trans ?_
            rw [div_le_iff₀ hDDR]; linarith
          linarith)
      have hsum_eq : (den : ℝ) * (1000000000 * mkC ((s.T0 : ℝ) / s.D) ((s.T1 : ℝ) / s.D)
            ((s.q0 : ℝ) / s.D) ((s.q1 : ℝ) / s.D) X r) +
          (arcs.map fun a => (a.2.2 : ℝ) * valFun a.1 a.2.1).sum =
          1000000000 * mkEdgeSumG (3 / 5) opp1 ((s.T0 : ℝ) / s.D) ((s.T1 : ℝ) / s.D)
            ((s.q0 : ℝ) / s.D) ((s.q1 : ℝ) / s.D) X p r := by
        have hval_id : ∀ (τ : Fin 4) (eB pos : Fin 2),
            valFun (τ.val * 2 + eB.val) pos.val =
              1000000000 * ∑ k : Fin 21, p τ eB pos k *
                mkYG (3 / 5) opp1 ((s.T0 : ℝ) / s.D) ((s.T1 : ℝ) / s.D)
                  ((s.q0 : ℝ) / s.D) ((s.q1 : ℝ) / s.D) τ eB pos (UL.meshPoint k.val) r := by
          intro τ eB pos
          have h1 : τOf (τ.val * 2 + eB.val) = τ := by ext; dsimp [τOf]; omega
          have h2 : eOf (τ.val * 2 + eB.val) = eB := by ext; dsimp [eOf]; omega
          have h3 : posOf pos.val = pos := by ext; dsimp [posOf]; omega
          simp only [valFun, pFun, h1, h2, h3, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        set C := mkC ((s.T0 : ℝ) / s.D) ((s.T1 : ℝ) / s.D)
          ((s.q0 : ℝ) / s.D) ((s.q1 : ℝ) / s.D) X r
        have hC : mkC ((s.T0 : ℝ) / s.D) ((s.T1 : ℝ) / s.D)
          ((s.q0 : ℝ) / s.D) ((s.q1 : ℝ) / s.D) X r = C := rfl
        cases opp1 with
        | false =>
          simp only [den, arcs, cond_false, mkEdgeSumG, Bool.false_eq_true, ↓reduceIte,
            arcs0_sum_eq, hC]
          simp_rw [hval_id]
          have hsp : ∀ τ e, ∑ k : Fin 21, p τ e e k *
              (mkYG (3 / 5) false ((s.T0 : ℝ) / s.D) ((s.T1 : ℝ) / s.D)
                ((s.q0 : ℝ) / s.D) ((s.q1 : ℝ) / s.D) τ e e (UL.meshPoint k.val) r + C) =
              (∑ k : Fin 21, p τ e e k * mkYG (3 / 5) false ((s.T0 : ℝ) / s.D) ((s.T1 : ℝ) / s.D)
                ((s.q0 : ℝ) / s.D) ((s.q1 : ℝ) / s.D) τ e e (UL.meshPoint k.val) r) + C := by
            intro τ e
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hp τ e e).2.1, one_mul]
          simp_rw [hsp, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, arcW0_sum]
          push_cast
          have hpull : ∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ) *
              (1000000000 * ∑ k : Fin 21, p τ e e k *
                mkYG (3 / 5) false ((s.T0 : ℝ) / s.D) ((s.T1 : ℝ) / s.D)
                  ((s.q0 : ℝ) / s.D) ((s.q1 : ℝ) / s.D) τ e e (UL.meshPoint k.val) r) =
              1000000000 * ∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ) *
                ∑ k : Fin 21, p τ e e k *
                  mkYG (3 / 5) false ((s.T0 : ℝ) / s.D) ((s.T1 : ℝ) / s.D)
                    ((s.q0 : ℝ) / s.D) ((s.q1 : ℝ) / s.D) τ e e (UL.meshPoint k.val) r := by
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun e _ =>
              Finset.sum_congr rfl fun k _ => by ring
          rw [hpull]; ring
        | true =>
          simp only [den, arcs, cond_true, mkEdgeSumG, ↓reduceIte, arcs1_sum_eq, hC]
          simp_rw [hval_id]
          have hsp : ∀ τ eB pos, ∑ k : Fin 21, p τ eB pos k *
              (mkYG (3 / 5) true ((s.T0 : ℝ) / s.D) ((s.T1 : ℝ) / s.D)
                ((s.q0 : ℝ) / s.D) ((s.q1 : ℝ) / s.D) τ eB pos (UL.meshPoint k.val) r + C) =
              (∑ k : Fin 21, p τ eB pos k * mkYG (3 / 5) true ((s.T0 : ℝ) / s.D) ((s.T1 : ℝ) / s.D)
                ((s.q0 : ℝ) / s.D) ((s.q1 : ℝ) / s.D) τ eB pos (UL.meshPoint k.val) r) + C := by
            intro τ eB pos
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hp τ eB pos).2.1, one_mul]
          simp_rw [hsp, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, arcW1_sum]
          push_cast
          have hpull : ∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, (arcW1 τ eB pos : ℝ) *
              (1000000000 * ∑ k : Fin 21, p τ eB pos k *
                mkYG (3 / 5) true ((s.T0 : ℝ) / s.D) ((s.T1 : ℝ) / s.D)
                  ((s.q0 : ℝ) / s.D) ((s.q1 : ℝ) / s.D) τ eB pos (UL.meshPoint k.val) r) =
              1000000000 * ∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, (arcW1 τ eB pos : ℝ) *
                ∑ k : Fin 21, p τ eB pos k *
                  mkYG (3 / 5) true ((s.T0 : ℝ) / s.D) ((s.T1 : ℝ) / s.D)
                    ((s.q0 : ℝ) / s.D) ((s.q1 : ℝ) / s.D) τ eB pos (UL.meshPoint k.val) r := by
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun eB _ =>
              Finset.sum_congr rfl fun pos _ => Finset.sum_congr rfl fun k _ => by ring
          rw [hpull]; ring
      rw [hsum_eq] at hfold
      exact Line3.fromAcc_sound hSu hlX hXu hfold
    let p0 : Fin 4 → Fin 2 → Fin 2 → Fin 21 → ℝ := fun _ _ _ k => if k = 0 then 1 else 0
    have hp0_mv : ∀ τ eB pos, IsMeshVec 0 0 (p0 τ eB pos) := by
      intro _ _ _
      refine ⟨fun k => by dsimp [p0]; split_ifs <;> norm_num, by simp [p0], ?_, ?_⟩ <;>
        simp [p0, UL.meshPoint]
    obtain ⟨hSl, hSu, _⟩ := hmain le_rfl le_rfl le_rfl p0 hp0_mv
    exact ⟨hSl, hSu, fun hl0 hlX hXu p hp => (hmain hl0 hlX hXu p hp).2.2⟩

/-! ### 4. Soundness of `checkBernstein42`, `checkCell`, `checkStripChain`, `checkTSegChain` -/

private lemma allEdgeChecked_getElem? {opp1 : Bool} {j : Nat} :
    ∀ {es : List EdgeSummary}, AllEdgeChecked opp1 j es →
      ∀ {idx : Nat} {e : EdgeSummary}, es[idx]? = some e → EdgeValidG (3 / 5) opp1 e
  | [], _, idx, _, h => by simp at h
  | s :: ss, ⟨⟨jp, bs, hs⟩, hss⟩, 0, e, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact checkMkEdge_sound hs
  | _ :: ss, ⟨_, hss⟩, idx + 1, e, h => by
    simp only [List.getElem?_cons_succ] at h
    exact allEdgeChecked_getElem? hss h

/-- Every listed edge carries valid supporting lines at target `γ`. -/
def AllEdgeValid (γ : ℝ) (opp1 : Bool) (es : List EdgeSummary) : Prop :=
  ∀ (idx : Nat) (e : EdgeSummary), es[idx]? = some e → EdgeValidG γ opp1 e

lemma allEdgeValid_of_checked {opp1 : Bool} {j : Nat} {es : List EdgeSummary}
    (h : AllEdgeChecked opp1 j es) : AllEdgeValid (3 / 5) opp1 es :=
  fun _ _ he => allEdgeChecked_getElem? h he

private lemma edgeMatches_eq {e : EdgeSummary} {D T0 T1 q0 q1 : Nat}
    (heD : 0 < e.D) (hD : 0 < D) (hm : edgeMatches e D T0 T1 q0 q1 = true) :
    (e.T0 : ℝ) / e.D = (T0 : ℝ) / D ∧
    (e.T1 : ℝ) / e.D = (T1 : ℝ) / D ∧
    (e.q0 : ℝ) / e.D = (q0 : ℝ) / D ∧
    (e.q1 : ℝ) / e.D = (q1 : ℝ) / D := by
  simp only [edgeMatches, Bool.and_eq_true, Nat.beq_eq] at hm
  rcases hm with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  have heDR : (e.D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr heD.ne'
  have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [div_eq_div_iff heDR hDR]
  · exact_mod_cast h1
  · exact_mod_cast h2
  · exact_mod_cast h3
  · exact_mod_cast h4

private lemma checkBernstein42_sound {eL eR : EdgeSummary} {lam xi l u : ℝ}
    {SL SR : Fin 4 → ℝ}
    (hchk : checkBernstein42 eL eR = true)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hxi : xi ∈ Set.Icc (0 : ℝ) 1)
    (hLs : ∀ r : Fin 4, 0 ≤ (eL.lines.get r).Sl ∧ (eL.lines.get r).Su ≤ 0 ∧
      ((eL.lines.get r).A : ℝ) + ((eL.lines.get r).Sl : ℝ) * (20 * l) +
        ((eL.lines.get r).Su : ℝ) * (20 * u) ≤ SL r)
    (hRs : ∀ r : Fin 4, 0 ≤ (eR.lines.get r).Sl ∧ (eR.lines.get r).Su ≤ 0 ∧
      ((eR.lines.get r).A : ℝ) + ((eR.lines.get r).Sl : ℝ) * (20 * l) +
        ((eR.lines.get r).Su : ℝ) * (20 * u) ≤ SR r)
    (hl : (1 - xi) * ((1 - lam) * ((eL.l0 : ℝ) / COORD) + lam * ((eL.l1 : ℝ) / COORD)) +
          xi * ((1 - lam) * ((eR.l0 : ℝ) / COORD) + lam * ((eR.l1 : ℝ) / COORD)) ≤ 20 * l)
    (hu : 20 * u ≤
          (1 - xi) * ((1 - lam) * ((eL.u0 : ℝ) / COORD) + lam * ((eL.u1 : ℝ) / COORD)) +
          xi * ((1 - lam) * ((eR.u0 : ℝ) / COORD) + lam * ((eR.u1 : ℝ) / COORD))) :
    let b3 := fun f : Fin 4 → ℝ =>
      (1 - lam) ^ 3 * f 0 + (1 - lam) ^ 2 * lam * f 1 +
        (1 - lam) * lam ^ 2 * f 2 + lam ^ 3 * f 3
    0 ≤ (1 - xi) * b3 SL + xi * b3 SR := by
  have hC : (0 : ℝ) < (COORD : ℝ) := by norm_num [COORD]
  have hline : ∀ (L : Line3) (S : ℝ),
      0 ≤ L.Sl → L.Su ≤ 0 →
      (L.A : ℝ) + (L.Sl : ℝ) * (20 * l) + (L.Su : ℝ) * (20 * u) ≤ S →
      (1 - xi) * ((1 - lam) * ((L.eval eL.l0 eL.u0 : ℝ) / COORD) +
          lam * ((L.eval eL.l1 eL.u1 : ℝ) / COORD)) +
        xi * ((1 - lam) * ((L.eval eR.l0 eR.u0 : ℝ) / COORD) +
          lam * ((L.eval eR.l1 eR.u1 : ℝ) / COORD)) ≤ S := by
    intro L S hSl hSu hS
    have hSlR : (0 : ℝ) ≤ (L.Sl : ℝ) := by exact_mod_cast hSl
    have hSuR : (L.Su : ℝ) ≤ 0 := by exact_mod_cast hSu
    simp only [Line3.eval_cast]
    set lh := (1 - xi) * ((1 - lam) * ((eL.l0 : ℝ) / COORD) + lam * ((eL.l1 : ℝ) / COORD)) +
      xi * ((1 - lam) * ((eR.l0 : ℝ) / COORD) + lam * ((eR.l1 : ℝ) / COORD))
    set uh := (1 - xi) * ((1 - lam) * ((eL.u0 : ℝ) / COORD) + lam * ((eL.u1 : ℝ) / COORD)) +
      xi * ((1 - lam) * ((eR.u0 : ℝ) / COORD) + lam * ((eR.u1 : ℝ) / COORD))
    have hid : (1 - xi) * ((1 - lam) * ((L.A : ℝ) + (L.Sl : ℝ) * ((eL.l0 : ℝ) / COORD) +
            (L.Su : ℝ) * ((eL.u0 : ℝ) / COORD)) +
          lam * ((L.A : ℝ) + (L.Sl : ℝ) * ((eL.l1 : ℝ) / COORD) +
            (L.Su : ℝ) * ((eL.u1 : ℝ) / COORD))) +
        xi * ((1 - lam) * ((L.A : ℝ) + (L.Sl : ℝ) * ((eR.l0 : ℝ) / COORD) +
            (L.Su : ℝ) * ((eR.u0 : ℝ) / COORD)) +
          lam * ((L.A : ℝ) + (L.Sl : ℝ) * ((eR.l1 : ℝ) / COORD) +
            (L.Su : ℝ) * ((eR.u1 : ℝ) / COORD))) =
        (L.A : ℝ) + (L.Sl : ℝ) * lh + (L.Su : ℝ) * uh := by
      simp only [lh, uh]; ring
    rw [hid]
    nlinarith
  have hL0 := hline _ _ (hLs 0).1 (hLs 0).2.1 (hLs 0).2.2
  have hL1 := hline _ _ (hLs 1).1 (hLs 1).2.1 (hLs 1).2.2
  have hL2 := hline _ _ (hLs 2).1 (hLs 2).2.1 (hLs 2).2.2
  have hL3 := hline _ _ (hLs 3).1 (hLs 3).2.1 (hLs 3).2.2
  have hR0 := hline _ _ (hRs 0).1 (hRs 0).2.1 (hRs 0).2.2
  have hR1 := hline _ _ (hRs 1).1 (hRs 1).2.1 (hRs 1).2.2
  have hR2 := hline _ _ (hRs 2).1 (hRs 2).2.1 (hRs 2).2.2
  have hR3 := hline _ _ (hRs 3).1 (hRs 3).2.1 (hRs 3).2.2
  have hlam0 : 0 ≤ lam := hlam.1
  have hlam1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  have hxi0 : 0 ≤ xi := hxi.1
  have hxi1 : 0 ≤ 1 - xi := sub_nonneg.mpr hxi.2
  simp only [checkBernstein42, Int5.nonneg, Int5.addNonneg, Bool.and_eq_true,
    intNonneg_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, ⟨⟨⟨⟨b0, b1⟩, b2⟩, b3⟩, b4⟩⟩,
    ⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩⟩
  have hpoly4 : ∀ (z0 z1 z2 z3 z4 : Int),
      0 ≤ z0 → 0 ≤ z1 → 0 ≤ z2 → 0 ≤ z3 → 0 ≤ z4 →
      0 ≤ (1 - lam) ^ 4 * ((z0 : ℝ) / COORD) +
          (1 - lam) ^ 3 * lam * ((z1 : ℝ) / COORD) +
          (1 - lam) ^ 2 * lam ^ 2 * ((z2 : ℝ) / COORD) +
          (1 - lam) * lam ^ 3 * ((z3 : ℝ) / COORD) +
          lam ^ 4 * ((z4 : ℝ) / COORD) := by
    intro z0 z1 z2 z3 z4 hz0 hz1 hz2 hz3 hz4
    have r0 : (0 : ℝ) ≤ z0 := by exact_mod_cast hz0
    have r1 : (0 : ℝ) ≤ z1 := by exact_mod_cast hz1
    have r2 : (0 : ℝ) ≤ z2 := by exact_mod_cast hz2
    have r3 : (0 : ℝ) ≤ z3 := by exact_mod_cast hz3
    have r4 : (0 : ℝ) ≤ z4 := by exact_mod_cast hz4
    positivity
  have hpA := hpoly4 _ _ _ _ _ a0 a1 a2 a3 a4
  have hpB := hpoly4 _ _ _ _ _ b0 b1 b2 b3 b4
  have hpC := hpoly4 _ _ _ _ _ c0 c1 c2 c3 c4
  have htot : 0 ≤ (1 - xi) ^ 2 * _ + (1 - xi) * xi * _ + xi ^ 2 * _ :=
    add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) hpA)
      (mul_nonneg (mul_nonneg hxi1 hxi0) hpB)) (mul_nonneg (sq_nonneg _) hpC)
  have hside_le : ∀ (el : EdgeLines) (S : Fin 4 → ℝ),
      (∀ r : Fin 4,
        (1 - xi) * ((1 - lam) * (((el.get r).eval eL.l0 eL.u0 : ℝ) / COORD) +
            lam * (((el.get r).eval eL.l1 eL.u1 : ℝ) / COORD)) +
          xi * ((1 - lam) * (((el.get r).eval eR.l0 eR.u0 : ℝ) / COORD) +
            lam * (((el.get r).eval eR.l1 eR.u1 : ℝ) / COORD)) ≤ S r) →
      (1 - lam) ^ 3 * ((1 - xi) * ((1 - lam) * (((el.get 0).eval eL.l0 eL.u0 : ℝ) / COORD) +
            lam * (((el.get 0).eval eL.l1 eL.u1 : ℝ) / COORD)) +
          xi * ((1 - lam) * (((el.get 0).eval eR.l0 eR.u0 : ℝ) / COORD) +
            lam * (((el.get 0).eval eR.l1 eR.u1 : ℝ) / COORD))) +
      (1 - lam) ^ 2 * lam * ((1 - xi) * ((1 - lam) * (((el.get 1).eval eL.l0 eL.u0 : ℝ) / COORD) +
            lam * (((el.get 1).eval eL.l1 eL.u1 : ℝ) / COORD)) +
          xi * ((1 - lam) * (((el.get 1).eval eR.l0 eR.u0 : ℝ) / COORD) +
            lam * (((el.get 1).eval eR.l1 eR.u1 : ℝ) / COORD))) +
      (1 - lam) * lam ^ 2 * ((1 - xi) * ((1 - lam) * (((el.get 2).eval eL.l0 eL.u0 : ℝ) / COORD) +
            lam * (((el.get 2).eval eL.l1 eL.u1 : ℝ) / COORD)) +
          xi * ((1 - lam) * (((el.get 2).eval eR.l0 eR.u0 : ℝ) / COORD) +
            lam * (((el.get 2).eval eR.l1 eR.u1 : ℝ) / COORD))) +
      lam ^ 3 * ((1 - xi) * ((1 - lam) * (((el.get 3).eval eL.l0 eL.u0 : ℝ) / COORD) +
            lam * (((el.get 3).eval eL.l1 eL.u1 : ℝ) / COORD)) +
          xi * ((1 - lam) * (((el.get 3).eval eR.l0 eR.u0 : ℝ) / COORD) +
            lam * (((el.get 3).eval eR.l1 eR.u1 : ℝ) / COORD))) ≤
      (1 - lam) ^ 3 * S 0 + (1 - lam) ^ 2 * lam * S 1 +
        (1 - lam) * lam ^ 2 * S 2 + lam ^ 3 * S 3 := by
    intro el S h
    exact add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (h 0) (by positivity))
      (mul_le_mul_of_nonneg_left (h 1) (by positivity)))
      (mul_le_mul_of_nonneg_left (h 2) (by positivity)))
      (mul_le_mul_of_nonneg_left (h 3) (by positivity))
  have hSL := hside_le eL.lines SL (fun r => by fin_cases r; exacts [hL0, hL1, hL2, hL3])
  have hSR := hside_le eR.lines SR (fun r => by fin_cases r; exacts [hR0, hR1, hR2, hR3])
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hSL hxi1) (mul_le_mul_of_nonneg_left hSR hxi0)
  dsimp only
  refine htot.trans (le_trans (le_of_eq ?_) hcomb)
  simp only [evalSide, EdgeLines.get, Int.cast_add]
  ring

def MkAt (γ : ℝ) (opp1 : Bool) (t q : ℝ) : Prop :=
  if opp1 then
    ∃ α ∈ Set.Icc (0 : ℝ) 1,
      ∀ X ∈ Set.Icc (UL.exposureLower q) (UL.exposureUpper q),
        ∀ p : Fin 4 → Fin 2 → Fin 2 → Fin 21 → ℝ,
          (∀ τ eB pos, IsMeshVec X (UL.exposureUpper q) (p τ eB pos)) →
          0 ≤ ∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, (arcW1 τ eB pos : ℝ) *
            ∑ k : Fin 21, p τ eB pos k * mkScoreG γ τ eB pos t q X α (UL.meshPoint k.val)
  else
    ∀ X ∈ Set.Icc (UL.exposureLower q) (UL.exposureUpper q),
      ∀ p : Fin 4 → Fin 2 → Fin 21 → ℝ,
        (∀ τ e, IsMeshVec X (UL.exposureUpper q) (p τ e)) →
        0 ≤ ∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ) *
          ∑ k : Fin 21, p τ e k * mkScoreG γ τ e e t q X 0 (UL.meshPoint k.val)

private lemma inPostSeg_four {jp D p00 p10 p01 p11 : Nat} (hD : 0 < D)
    (h00 : inPostSeg jp p00 D = true) (h10 : inPostSeg jp p10 D = true)
    (h01 : inPostSeg jp p01 D = true) (h11 : inPostSeg jp p11 D = true) :
    (jp = 11 ∧ 7 / 2 ≤ (p00 : ℝ) / D ∧ 7 / 2 ≤ (p10 : ℝ) / D ∧
      7 / 2 ≤ (p01 : ℝ) / D ∧ 7 / 2 ≤ (p11 : ℝ) / D) ∨
    ∃ hjp : jp < 11,
      (p00 : ℝ) / D ∈ Set.Icc (UL.exposureKnot (Fin.mk jp hjp).castSucc) (UL.exposureKnot (Fin.mk jp hjp).succ) ∧
      (p10 : ℝ) / D ∈ Set.Icc (UL.exposureKnot (Fin.mk jp hjp).castSucc) (UL.exposureKnot (Fin.mk jp hjp).succ) ∧
      (p01 : ℝ) / D ∈ Set.Icc (UL.exposureKnot (Fin.mk jp hjp).castSucc) (UL.exposureKnot (Fin.mk jp hjp).succ) ∧
      (p11 : ℝ) / D ∈ Set.Icc (UL.exposureKnot (Fin.mk jp hjp).castSucc) (UL.exposureKnot (Fin.mk jp hjp).succ) := by
  unfold inPostSeg at h00 h10 h01 h11
  cases h : Nat.beq jp 11 with
  | true =>
    left
    simp only [h, cond_true, Nat.ble_eq] at h00 h10 h01 h11
    have aux : ∀ p : Nat, 3500 * D ≤ 1000 * p → (7 / 2 : ℝ) ≤ (p : ℝ) / D := by
      intro p hp
      rw [le_div_iff₀ (Nat.cast_pos.mpr hD)]
      have : (3500 : ℝ) * (D : ℝ) ≤ 1000 * (p : ℝ) := by exact_mod_cast hp
      linarith
    exact ⟨Nat.beq_eq.mp h, aux _ h00, aux _ h10, aux _ h01, aux _ h11⟩
  | false =>
    right
    simp only [h, cond_false] at h00 h10 h01 h11
    obtain ⟨hjp, m00⟩ := inKnotSeg_iff hD h00
    obtain ⟨_, m10⟩ := inKnotSeg_iff hD h10
    obtain ⟨_, m01⟩ := inKnotSeg_iff hD h01
    obtain ⟨_, m11⟩ := inKnotSeg_iff hD h11
    exact ⟨hjp, m00, m10, m01, m11⟩

set_option maxHeartbeats 800000 in
private lemma checkCell_sound {γ : ℝ} {opp1 : Bool} {j : Nat} {edges : List EdgeSummary}
    (hedges : AllEdgeValid γ opp1 edges) :
    ∀ (tr : CellTree) {D T0 T1 q00 q10 q01 q11 : Nat},
      0 < D →
      checkCell j edges D T0 T1 q00 q10 q01 q11 tr = true →
      ∀ {lam xi : ℝ}, lam ∈ Set.Icc (0 : ℝ) 1 → xi ∈ Set.Icc (0 : ℝ) 1 →
        MkAt γ opp1
          ((1 - lam) * ((T0 : ℝ) / D) + lam * ((T1 : ℝ) / D))
          ((1 - xi) * ((1 - lam) * ((q00 : ℝ) / D) + lam * ((q10 : ℝ) / D)) +
            xi * ((1 - lam) * ((q01 : ℝ) / D) + lam * ((q11 : ℝ) / D)))
  | .leaf jp idxL idxR, D, T0, T1, q00, q10, q01, q11, hD, hchk, lam, xi, hlam, hxi => by
    simp only [checkCell] at hchk
    cases hL : edges[idxL]? with
    | none => simp [hL] at hchk
    | some eL =>
      cases hR : edges[idxR]? with
      | none => simp [hL, hR] at hchk
      | some eR =>
        simp only [hL, hR, Bool.and_eq_true] at hchk
        rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk00, hk10⟩, hk01⟩, hk11⟩, hp00⟩, hp10⟩, hp01⟩, hp11⟩, hmL⟩, hmR⟩, hb42⟩
        have hvL := hedges _ _ hL
        have hvR := hedges _ _ hR
        obtain ⟨hj, m00⟩ := inKnotSeg_iff hD hk00
        obtain ⟨_, m10⟩ := inKnotSeg_iff hD hk10
        obtain ⟨_, m01⟩ := inKnotSeg_iff hD hk01
        obtain ⟨_, m11⟩ := inKnotSeg_iff hD hk11
        have hp4 := inPostSeg_four hD hp00 hp10 hp01 hp11
        simp only [Nat.cast_add, add_div] at hp4
        obtain ⟨heLt0, heLt1, heLq0, heLq1⟩ := edgeMatches_eq hvL.1 hD hmL
        obtain ⟨heRt0, heRt1, heRq0, heRq1⟩ := edgeMatches_eq hvR.1 hD hmR
        set t0 : ℝ := (T0 : ℝ) / D
        set t1 : ℝ := (T1 : ℝ) / D
        set r00 : ℝ := (q00 : ℝ) / D
        set r10 : ℝ := (q10 : ℝ) / D
        set r01 : ℝ := (q01 : ℝ) / D
        set r11 : ℝ := (q11 : ℝ) / D
        set t := (1 - lam) * t0 + lam * t1
        set q := (1 - xi) * ((1 - lam) * r00 + lam * r10) + xi * ((1 - lam) * r01 + lam * r11)
        have ht0 : t0 ∈ Set.Icc (0 : ℝ) 1 := by
          rw [← heLt0]
          exact ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hvL.1)).mpr
            (by exact_mod_cast hvL.2.1.trans hvL.2.2.1)⟩
        have ht1 : t1 ∈ Set.Icc (0 : ℝ) 1 := by
          rw [← heLt1]
          exact ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hvL.1)).mpr
            (by exact_mod_cast hvL.2.2.1)⟩
        have hq_nn : 0 ≤ q := by
          have hk0 : 0 ≤ UL.exposureKnot (Fin.mk j hj).castSucc := by
            rw [← UL.Proof_clm_v1.exposureKnot_zero]
            exact UL.Proof_clm_v1.exposureKnot_strictMono.monotone (Fin.zero_le _)
          have h1 : 0 ≤ (1 - lam) * r00 + lam * r10 := by
            nlinarith only [hk0, m00.1, m10.1, hlam.1, hlam.2]
          have h2 : 0 ≤ (1 - lam) * r01 + lam * r11 := by
            nlinarith only [hk0, m01.1, m11.1, hlam.1, hlam.2]
          dsimp only [q]
          nlinarith only [h1, h2, hxi.1, hxi.2]
        have hl0 : 0 ≤ UL.exposureLower q := exposureLower_nonneg hq_nn
        have hl_bil : (1 - xi) * ((1 - lam) * ((eL.l0 : ℝ) / COORD) + lam * ((eL.l1 : ℝ) / COORD)) +
            xi * ((1 - lam) * ((eR.l0 : ℝ) / COORD) + lam * ((eR.l1 : ℝ) / COORD)) ≤
            20 * UL.exposureLower q := by
          have a00 := hvL.2.2.2.1; rw [heLq0] at a00
          have a10 := hvL.2.2.2.2.2.1; rw [heLq1] at a10
          have a01 := hvR.2.2.2.1; rw [heRq0] at a01
          have a11 := hvR.2.2.2.2.2.1; rw [heRq1] at a11
          have cL := exposureLower_ge_affine (q0 := r00) (q1 := r10) hlam
          have cR := exposureLower_ge_affine (q0 := r01) (q1 := r11) hlam
          have cM := exposureLower_ge_affine (q0 := (1 - lam) * r00 + lam * r10)
            (q1 := (1 - lam) * r01 + lam * r11) hxi
          have bL : (1 - lam) * ((eL.l0 : ℝ) / COORD) + lam * ((eL.l1 : ℝ) / COORD) ≤
              20 * UL.exposureLower ((1 - lam) * r00 + lam * r10) := by
            nlinarith only [a00, a10, cL, hlam.1, hlam.2]
          have bR : (1 - lam) * ((eR.l0 : ℝ) / COORD) + lam * ((eR.l1 : ℝ) / COORD) ≤
              20 * UL.exposureLower ((1 - lam) * r01 + lam * r11) := by
            nlinarith only [a01, a11, cR, hlam.1, hlam.2]
          dsimp only [q]
          nlinarith only [bL, bR, cM, hxi.1, hxi.2]
        have hu_bil : 20 * UL.exposureUpper q ≤
            (1 - xi) * ((1 - lam) * ((eL.u0 : ℝ) / COORD) + lam * ((eL.u1 : ℝ) / COORD)) +
            xi * ((1 - lam) * ((eR.u0 : ℝ) / COORD) + lam * ((eR.u1 : ℝ) / COORD)) := by
          have a00 := hvL.2.2.2.2.1; rw [heLq0] at a00
          have a10 := hvL.2.2.2.2.2.2.1; rw [heLq1] at a10
          have a01 := hvR.2.2.2.2.1; rw [heRq0] at a01
          have a11 := hvR.2.2.2.2.2.2.1; rw [heRq1] at a11
          have mL : (1 - lam) * r00 + lam * r10 ∈
              Set.Icc (UL.exposureKnot (Fin.mk j hj).castSucc) (UL.exposureKnot (Fin.mk j hj).succ) :=
            ⟨by nlinarith only [m00.1, m10.1, hlam.1, hlam.2],
             by nlinarith only [m00.2, m10.2, hlam.1, hlam.2]⟩
          have mR : (1 - lam) * r01 + lam * r11 ∈
              Set.Icc (UL.exposureKnot (Fin.mk j hj).castSucc) (UL.exposureKnot (Fin.mk j hj).succ) :=
            ⟨by nlinarith only [m01.1, m11.1, hlam.1, hlam.2],
             by nlinarith only [m01.2, m11.2, hlam.1, hlam.2]⟩
          have uM := exposureUpper_affine_on_seg ⟨j, hj⟩ mL mR hxi
          have uL := exposureUpper_affine_on_seg ⟨j, hj⟩ m00 m10 hlam
          have uR := exposureUpper_affine_on_seg ⟨j, hj⟩ m01 m11 hlam
          dsimp only [q]
          rw [uM, uL, uR]
          have bL : 20 * ((1 - lam) * UL.exposureUpper r00 + lam * UL.exposureUpper r10) ≤
              (1 - lam) * ((eL.u0 : ℝ) / COORD) + lam * ((eL.u1 : ℝ) / COORD) := by
            nlinarith only [a00, a10, hlam.1, hlam.2]
          have bR : 20 * ((1 - lam) * UL.exposureUpper r01 + lam * UL.exposureUpper r11) ≤
              (1 - lam) * ((eR.u0 : ℝ) / COORD) + lam * ((eR.u1 : ℝ) / COORD) := by
            nlinarith only [a01, a11, hlam.1, hlam.2]
          nlinarith only [bL, bR, hxi.1, hxi.2]
        have hbern_for : ∀ {X : ℝ}, X ∈ Set.Icc (UL.exposureLower q) (UL.exposureUpper q) →
            ∀ p : Fin 4 → Fin 2 → Fin 2 → Fin 21 → ℝ,
              (∀ τ eB pos, IsMeshVec X (UL.exposureUpper q) (p τ eB pos)) →
              let SL := fun r => 1000000000 * mkEdgeSumG γ opp1 t0 t1 r00 r10 X p r
              let SR := fun r => 1000000000 * mkEdgeSumG γ opp1 t0 t1 r01 r11 X p r
              let b3 := fun f : Fin 4 → ℝ =>
                (1 - lam) ^ 3 * f 0 + (1 - lam) ^ 2 * lam * f 1 +
                  (1 - lam) * lam ^ 2 * f 2 + lam ^ 3 * f 3
              0 ≤ (1 - xi) * b3 SL + xi * b3 SR := by
          intro X hX p hp
          have hLs : ∀ r : Fin 4, 0 ≤ (eL.lines.get r).Sl ∧ (eL.lines.get r).Su ≤ 0 ∧
              ((eL.lines.get r).A : ℝ) + ((eL.lines.get r).Sl : ℝ) * (20 * UL.exposureLower q) +
                ((eL.lines.get r).Su : ℝ) * (20 * UL.exposureUpper q) ≤
                1000000000 * mkEdgeSumG γ opp1 t0 t1 r00 r10 X p r := by
            intro r
            obtain ⟨a, b, c⟩ := hvL.2.2.2.2.2.2.2 r
            refine ⟨a, b, ?_⟩
            have hc := c hl0 hX.1 hX.2 p hp
            rw [heLt0, heLt1, heLq0, heLq1] at hc
            exact hc
          have hRs : ∀ r : Fin 4, 0 ≤ (eR.lines.get r).Sl ∧ (eR.lines.get r).Su ≤ 0 ∧
              ((eR.lines.get r).A : ℝ) + ((eR.lines.get r).Sl : ℝ) * (20 * UL.exposureLower q) +
                ((eR.lines.get r).Su : ℝ) * (20 * UL.exposureUpper q) ≤
                1000000000 * mkEdgeSumG γ opp1 t0 t1 r01 r11 X p r := by
            intro r
            obtain ⟨a, b, c⟩ := hvR.2.2.2.2.2.2.2 r
            refine ⟨a, b, ?_⟩
            have hc := c hl0 hX.1 hX.2 p hp
            rw [heRt0, heRt1, heRq0, heRq1] at hc
            exact hc
          exact checkBernstein42_sound
            (SL := fun r => 1000000000 * mkEdgeSumG γ opp1 t0 t1 r00 r10 X p r)
            (SR := fun r => 1000000000 * mkEdgeSumG γ opp1 t0 t1 r01 r11 X p r)
            hb42 hlam hxi hLs hRs hl_bil hu_bil
        set α := (1 - lam) * mkAlpha opp1 t0 + lam * mkAlpha opp1 t1
        cases opp1 with
        | false =>
          simp only [MkAt, Bool.false_eq_true, ↓reduceIte]
          intro X hX p hp
          let p' : Fin 4 → Fin 2 → Fin 2 → Fin 21 → ℝ := fun τ e _ => p τ e
          have hb := hbern_for hX p' (fun τ e _ => hp τ e)
          dsimp only at hb
          have hα0 : α = 0 := by simp [α, mkAlpha]
          have hle : (1 - xi) *
              ((1 - lam) ^ 3 * (1000000000 * mkEdgeSumG γ false t0 t1 r00 r10 X p' 0) +
               (1 - lam) ^ 2 * lam * (1000000000 * mkEdgeSumG γ false t0 t1 r00 r10 X p' 1) +
               (1 - lam) * lam ^ 2 * (1000000000 * mkEdgeSumG γ false t0 t1 r00 r10 X p' 2) +
               lam ^ 3 * (1000000000 * mkEdgeSumG γ false t0 t1 r00 r10 X p' 3)) +
              xi *
              ((1 - lam) ^ 3 * (1000000000 * mkEdgeSumG γ false t0 t1 r01 r11 X p' 0) +
               (1 - lam) ^ 2 * lam * (1000000000 * mkEdgeSumG γ false t0 t1 r01 r11 X p' 1) +
               (1 - lam) * lam ^ 2 * (1000000000 * mkEdgeSumG γ false t0 t1 r01 r11 X p' 2) +
               lam ^ 3 * (1000000000 * mkEdgeSumG γ false t0 t1 r01 r11 X p' 3)) ≤
              1000000000 * ∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ) *
                ∑ k : Fin 21, p τ e k * mkScoreG γ τ e e t q X 0 (UL.meshPoint k.val) := by
            simp only [mkEdgeSumG, Bool.false_eq_true, ↓reduceIte, p',
              Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun e _ =>
              Finset.sum_le_sum fun k _ => ?_
            have hpt := mkScore_ge_bernstein γ false ⟨j, hj⟩
              (q00 := r00) (q10 := r10) (q01 := r01) (q11 := r11)
              ht0 ht1 m00 m10 m01 m11 hp4 hlam hxi
              (meshPoint_mem_Icc k) τ e e (X := X)
            dsimp only at hpt
            rw [show (1 - lam) * mkAlpha false t0 + lam * mkAlpha false t1 = 0 by simp [mkAlpha]] at hpt
            have hmul : 0 ≤ 1000000000 * ((arcW0 τ e : ℝ) * p τ e k) :=
              mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) ((hp τ e).1 k))
            have hscaled := mul_le_mul_of_nonneg_left hpt hmul
            refine le_trans (le_of_eq ?_) (hscaled.trans_eq ?_)
            · ring
            · dsimp only [t, q]; ring
          linarith only [hb, hle]
        | true =>
          simp only [MkAt, ↓reduceIte]
          have hαmem : α ∈ Set.Icc (0 : ℝ) 1 := by
            have a0 := mkAlpha_mem true ht0
            have a1 := mkAlpha_mem true ht1
            dsimp only [α]
            exact ⟨by nlinarith only [a0.1, a1.1, hlam.1, hlam.2],
                   by nlinarith only [a0.2, a1.2, hlam.1, hlam.2]⟩
          refine ⟨α, hαmem, fun X hX p hp => ?_⟩
          have hb := hbern_for hX p hp
          dsimp only at hb
          have hle : (1 - xi) *
              ((1 - lam) ^ 3 * (1000000000 * mkEdgeSumG γ true t0 t1 r00 r10 X p 0) +
               (1 - lam) ^ 2 * lam * (1000000000 * mkEdgeSumG γ true t0 t1 r00 r10 X p 1) +
               (1 - lam) * lam ^ 2 * (1000000000 * mkEdgeSumG γ true t0 t1 r00 r10 X p 2) +
               lam ^ 3 * (1000000000 * mkEdgeSumG γ true t0 t1 r00 r10 X p 3)) +
              xi *
              ((1 - lam) ^ 3 * (1000000000 * mkEdgeSumG γ true t0 t1 r01 r11 X p 0) +
               (1 - lam) ^ 2 * lam * (1000000000 * mkEdgeSumG γ true t0 t1 r01 r11 X p 1) +
               (1 - lam) * lam ^ 2 * (1000000000 * mkEdgeSumG γ true t0 t1 r01 r11 X p 2) +
               lam ^ 3 * (1000000000 * mkEdgeSumG γ true t0 t1 r01 r11 X p 3)) ≤
              1000000000 * ∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, (arcW1 τ eB pos : ℝ) *
                ∑ k : Fin 21, p τ eB pos k * mkScoreG γ τ eB pos t q X α (UL.meshPoint k.val) := by
            simp only [mkEdgeSumG, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun eB _ =>
              Finset.sum_le_sum fun pos _ => Finset.sum_le_sum fun k _ => ?_
            have hpt := mkScore_ge_bernstein γ true ⟨j, hj⟩
              (q00 := r00) (q10 := r10) (q01 := r01) (q11 := r11)
              ht0 ht1 m00 m10 m01 m11 hp4 hlam hxi
              (meshPoint_mem_Icc k) τ eB pos (X := X)
            dsimp only at hpt
            have hmul : 0 ≤ 1000000000 * ((arcW1 τ eB pos : ℝ) * p τ eB pos k) :=
              mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) ((hp τ eB pos).1 k))
            have hscaled := mul_le_mul_of_nonneg_left hpt hmul
            refine le_trans (le_of_eq ?_) (hscaled.trans_eq ?_)
            · ring
            · dsimp only [t, q, α]; ring
          linarith only [hb, hle]
  | .splitQ lo hi, D, T0, T1, q00, q10, q01, q11, hD, hchk, lam, xi, hlam, hxi => by
    simp only [checkCell, Bool.and_eq_true] at hchk
    have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    by_cases hmid : xi ≤ 1 / 2
    · have ih := checkCell_sound hedges lo (D := 2 * D) (by omega) hchk.1 hlam
        (xi := 2 * xi) ⟨by linarith only [hxi.1], by linarith only [hmid]⟩
      refine Eq.mp ?_ ih
      congr 1 <;> (push_cast; field_simp; try ring)
    · have ih := checkCell_sound hedges hi (D := 2 * D) (by omega) hchk.2 hlam
        (xi := 2 * xi - 1) ⟨by linarith only [hmid], by linarith only [hxi.2]⟩
      refine Eq.mp ?_ ih
      congr 1 <;> (push_cast; field_simp; try ring)
  | .splitT lo hi, D, T0, T1, q00, q10, q01, q11, hD, hchk, lam, xi, hlam, hxi => by
    simp only [checkCell, Bool.and_eq_true] at hchk
    have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    by_cases hmid : lam ≤ 1 / 2
    · have ih := checkCell_sound hedges lo (D := 2 * D) (by omega) hchk.1
        (lam := 2 * lam) ⟨by linarith only [hlam.1], by linarith only [hmid]⟩ hxi
      refine Eq.mp ?_ ih
      congr 1 <;> (push_cast; field_simp; try ring)
    · have ih := checkCell_sound hedges hi (D := 2 * D) (by omega) hchk.2
        (lam := 2 * lam - 1) ⟨by linarith only [hmid], by linarith only [hlam.2]⟩ hxi
      refine Eq.mp ?_ ih
      congr 1 <;> (push_cast; field_simp; try ring)

private lemma checkStripChain_sound {γ : ℝ} {opp1 : Bool} {j : Nat} {edges : List EdgeSummary}
    (hedges : AllEdgeValid γ opp1 edges) {D T0 T1 end0 end1 : Nat} (hD : 0 < D) :
    ∀ (strips : List (Nat × Nat × CellTree)) {cur0 cur1 : Nat},
      checkStripChain j edges D T0 T1 cur0 cur1 end0 end1 strips = true →
      (cur0 < end0 ∨ cur1 < end1 ∨ strips ≠ []) →
      ∀ {lam q : ℝ}, lam ∈ Set.Icc (0 : ℝ) 1 →
        (1 - lam) * ((cur0 : ℝ) / D) + lam * ((cur1 : ℝ) / D) ≤ q →
        q ≤ (1 - lam) * ((end0 : ℝ) / D) + lam * ((end1 : ℝ) / D) →
        MkAt γ opp1 ((1 - lam) * ((T0 : ℝ) / D) + lam * ((T1 : ℝ) / D)) q
  | [], cur0, cur1, hchk, hne, _, _, _, _, _ => by
    simp only [checkStripChain, Bool.and_eq_true, Nat.beq_eq] at hchk
    rcases hne with h | h | h
    · omega
    · omega
    · exact absurd rfl h
  | (nxt0, nxt1, tr) :: rest, cur0, cur1, hchk, _, lam, q, hlam, hlo, hhi => by
    simp only [checkStripChain, Bool.and_eq_true, Nat.ble_eq] at hchk
    rcases hchk with ⟨⟨⟨hc0, hc1⟩, htr⟩, hrest⟩
    set qL := (1 - lam) * ((cur0 : ℝ) / D) + lam * ((cur1 : ℝ) / D)
    set qM := (1 - lam) * ((nxt0 : ℝ) / D) + lam * ((nxt1 : ℝ) / D)
    by_cases hqM : q ≤ qM
    · by_cases heq : qL = qM
      · have hqeq : q = qL := le_antisymm (hqM.trans_eq heq.symm) hlo
        have hc := checkCell_sound hedges tr hD htr hlam (xi := 0) ⟨le_rfl, zero_le_one⟩
        simpa [hqeq, qL] using hc
      · have hlt : qL < qM := lt_of_le_of_ne (hlo.trans hqM) heq
        set xi := (q - qL) / (qM - qL)
        have hxi : xi ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hlt).le,
           (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hqM _)⟩
        have hqeq : (1 - xi) * qL + xi * qM = q := by
          simp only [xi]; have : qM - qL ≠ 0 := (sub_pos.mpr hlt).ne'; field_simp; ring
        have hc := checkCell_sound hedges tr hD htr hlam hxi
        rwa [hqeq] at hc
    · have hgt : qM < q := lt_of_not_ge hqM
      have hrest_ne : nxt0 < end0 ∨ nxt1 < end1 ∨ rest ≠ [] := by
        cases rest with
        | cons _ _ => exact Or.inr (Or.inr (List.cons_ne_nil _ _))
        | nil =>
          simp only [checkStripChain, Bool.and_eq_true, Nat.beq_eq] at hrest
          simp only [qM, hrest.1, hrest.2] at hgt
          linarith
      exact checkStripChain_sound hedges hD rest hrest hrest_ne hlam hgt.le hhi

private lemma checkTSegChain_sound {γ : ℝ} {opp1 : Bool} (j : Fin 11) {edges : List EdgeSummary}
    (hedges : AllEdgeValid γ opp1 edges) :
    ∀ (segs : List (Nat × List (Nat × Nat × CellTree))) {curT : Nat},
      checkTSegChain j.val edges curT segs = true →
      ∀ {t q : ℝ}, (curT : ℝ) / 1000 < t → t ≤ 1 →
        q ∈ Set.Icc (UL.exposureKnot j.castSucc) (UL.exposureKnot j.succ) →
        MkAt γ opp1 t q
  | [], curT, hchk, t, _, hlo, hhi, _ => by
    simp only [checkTSegChain, Nat.beq_eq] at hchk
    rw [hchk] at hlo
    norm_num at hlo
    linarith
  | (nxtT, strips) :: rest, curT, hchk, t, q, hlo, hhi, hq => by
    simp only [checkTSegChain, Bool.and_eq_true, Nat.ble_eq] at hchk
    rcases hchk with ⟨⟨hlt, hst⟩, hrest⟩
    by_cases ht : t ≤ (nxtT : ℝ) / 1000
    · have hdiff : (0 : ℝ) < (nxtT : ℝ) / 1000 - (curT : ℝ) / 1000 := by
        have : (curT : ℝ) < (nxtT : ℝ) := by exact_mod_cast (by omega : curT < nxtT)
        linarith
      set lam := (t - (curT : ℝ) / 1000) / ((nxtT : ℝ) / 1000 - (curT : ℝ) / 1000)
      have hlam : lam ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) hdiff.le, (div_le_one hdiff).mpr (by linarith)⟩
      have hteq : (1 - lam) * ((curT : ℝ) / 1000) + lam * ((nxtT : ℝ) / 1000) = t := by
        have hne : (nxtT : ℝ) - (curT : ℝ) ≠ 0 := by linarith
        simp only [lam]; field_simp; ring
      have hklt : knotNum j.val < knotNum (j.val + 1) := knotNum_strictMono j.isLt
      have hk0 : UL.exposureKnot j.castSucc = (knotNum j.val : ℝ) / 1000 :=
        knotNum_eq_exposureKnot j.castSucc
      have hk1 : UL.exposureKnot j.succ = (knotNum (j.val + 1) : ℝ) / 1000 :=
        knotNum_eq_exposureKnot j.succ
      have hres := checkStripChain_sound hedges (D := 1000) (by norm_num) strips hst
        (Or.inl hklt) (q := q) hlam
        (by push_cast; linarith [hq.1, hk0])
        (by push_cast; linarith [hq.2, hk1])
      push_cast at hres
      rwa [hteq] at hres
    · exact checkTSegChain_sound j hedges rest hrest (lt_of_not_ge ht) hhi hq

theorem discMarked0G_of_valid {γ : ℝ}
    (hall : ∀ j : Fin 11, ∃ sums segs,
      AllEdgeValid γ false sums ∧ checkTSegChain j.val sums 0 segs = true) :
    DiscMarked0G γ := by
  intro t ht q hq
  obtain ⟨j, hj⟩ := exposureKnot_cover hq
  obtain ⟨sums, segs, hs, hc⟩ := hall j
  have h := checkTSegChain_sound j hs segs hc (by simpa using ht.1) ht.2 hj
  simpa [MkAt] using h

theorem discMarked1G_of_valid {γ : ℝ}
    (hall : ∀ j : Fin 11, ∃ sums segs,
      AllEdgeValid γ true sums ∧ checkTSegChain j.val sums 0 segs = true) :
    DiscMarked1G γ := by
  intro t ht q hq
  obtain ⟨j, hj⟩ := exposureKnot_cover hq
  obtain ⟨sums, segs, hs, hc⟩ := hall j
  have h := checkTSegChain_sound j hs segs hc (by simpa using ht.1) ht.2 hj
  simpa [MkAt] using h

theorem discMarked0_of_check
    (hall : ∀ j : Fin 11, ∃ sums segs,
      AllEdgeChecked false j.val sums ∧ checkTSegChain j.val sums 0 segs = true) :
    DiscMarked0 :=
  discMarked0G_of_valid fun j =>
    let ⟨sums, segs, hs, hc⟩ := hall j
    ⟨sums, segs, allEdgeValid_of_checked hs, hc⟩

theorem discMarked1_of_check
    (hall : ∀ j : Fin 11, ∃ sums segs,
      AllEdgeChecked true j.val sums ∧ checkTSegChain j.val sums 0 segs = true) :
    DiscMarked1 :=
  discMarked1G_of_valid fun j =>
    let ⟨sums, segs, hs, hc⟩ := hall j
    ⟨sums, segs, allEdgeValid_of_checked hs, hc⟩

end UL.Proof_clm_e1
