import Mathlib
import UL.Def.def_5_2
import UL.Proof.clm_v1.H1
import UL.Proof.clm_v1.H2
import UL.Proof.clm_e3.Checker
set_option autoImplicit false

/-! Bridges `TableData.lean` (`FALL`, `qKnotNum`, `qLo`, `qHi`, `qCap`, `momI*`) to
`UL.paperCostTable`, `UL.exposureKnot`, and `Real.exp`. -/

namespace UL.Proof_clm_e3

/-- Shifted cost `J_{τ, e, q}(v) = F_{τ, e, q}(v) - a_q * v`. -/
noncomputable def costJ (τ : Fin 4) (e : Fin 2) (q v : ℝ) : ℝ :=
  paperCostTable.eval τ e q v - paperCostTable.evalBaseline q * v

/-- The 14 refined exposure knots (the 12 knots of Definition 5.2 plus midpoints of
`[q_0, q_1]` and `[q_1, q_2]`). -/
noncomputable def refinedQ (m : Fin 14) : ℝ :=
  (qKnotNum m.val : ℝ) / 1000

/-! ### 1. Validity of `paperCostTable` (from `UL.Proof.clm_v1.H1` and `H2`) -/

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

lemma paperCostTable_valid : paperCostTable.Valid := by
  unfold CostTable.Valid
  refine ⟨fun τ e => Proof_clm_v1.paperCostTable_F_zero τ e, fun q hq => ?_, fun τ e q hq => ?_⟩
  · exact (eval_valid_at_q 0 0 hq).1
  · exact (eval_valid_at_q τ e hq).2

lemma maxExposure_eq : maxExposure = (7 : ℝ) / 2 := by
  norm_num [maxExposure, maxExposureQ, exposureKnotsQ]

lemma costJ_convexOn (τ : Fin 4) (e : Fin 2) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (7 / 2)) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (costJ τ e q) := by
  have hq' : q ∈ Set.Icc (0 : ℝ) maxExposure := by rwa [maxExposure_eq]
  have hF := (paperCostTable_valid.2.2 τ e q hq').2.1
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 := hF.2 hx hy ha hb hab
  simp only [costJ, smul_eq_mul] at h1 ⊢
  linarith

lemma costJ_bounds (τ : Fin 4) (e : Fin 2) {q v : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) (7 / 2)) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ costJ τ e q v ∧ costJ τ e q v ≤ 1 := by
  have hq' : q ∈ Set.Icc (0 : ℝ) maxExposure := by rwa [maxExposure_eq]
  have hb := (paperCostTable_valid.2.2 τ e q hq').1 v hv
  simp only [costJ]
  constructor <;> linarith

/-! ### 2. Exposure interpolation and refined 14-knot grid -/

lemma exposureInterp_on_Icc (g : Fin 12 → ℝ) (j : Fin 11) {q : ℝ}
    (hlo : exposureKnot j.castSucc ≤ q) (hhi : q ≤ exposureKnot j.succ) :
    exposureInterp g q =
      (1 - (q - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc)) *
        g j.castSucc +
      ((q - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc)) *
        g j.succ := by
  have hmono := Proof_clm_v1.exposureKnot_strictMono
  have hlt : exposureKnot j.castSucc < exposureKnot j.succ := hmono Fin.castSucc_lt_succ
  have hden : exposureKnot j.succ - exposureKnot j.castSucc ≠ 0 := (sub_pos.mpr hlt).ne'
  by_cases hq0 : q ≤ exposureKnot 0
  · have hj0 : j.castSucc = 0 := by
      by_contra hne
      have : (0 : Fin 12) < j.castSucc := Fin.pos_iff_ne_zero.mpr hne
      have := hmono this
      linarith
    have hqe : q = exposureKnot j.castSucc := by
      rw [hj0] at hlo ⊢; linarith
    simp [exposureInterp, hqe, hj0]
  · by_cases hq11 : exposureKnot 11 ≤ q
    · have hj11 : j.succ = 11 := by
        by_contra hne
        have : j.succ < (11 : Fin 12) := lt_of_le_of_ne (Fin.le_last _) hne
        have := hmono this
        linarith
      have hqe : q = exposureKnot j.succ := by
        rw [hj11] at hhi ⊢; linarith
      simp only [exposureInterp, hq0, hq11, ↓reduceIte]
      rw [hqe, div_self hden, hj11]
      ring
    · rcases eq_or_lt_of_le hhi with rfl | hqlt
      · -- q = exposureKnot j.succ < exposureKnot 11, so j.val + 1 < 11
        have hjlt : j.val + 1 < 11 := by
          by_contra hge
          have : j.succ = 11 := Fin.ext (by simp; omega)
          rw [this] at hq11; exact hq11 le_rfl
        let j' : Fin 11 := ⟨j.val + 1, hjlt⟩
        have hj'c : j'.castSucc = j.succ := Fin.ext rfl
        have hj'lt : exposureKnot j'.castSucc < exposureKnot j'.succ :=
          hmono Fin.castSucc_lt_succ
        simp only [exposureInterp, hq0, hq11, ↓reduceIte, div_self hden, sub_self, zero_mul,
          one_mul, zero_add]
        rw [Finset.sum_eq_single j']
        · simp [hj'c, show exposureKnot j.succ < exposureKnot j'.succ from hj'c ▸ hj'lt]
        · intro i _ hi
          have hnot : ¬ (exposureKnot i.castSucc ≤ exposureKnot j.succ ∧
              exposureKnot j.succ < exposureKnot i.succ) := by
            rintro ⟨h1, h2⟩
            rcases lt_or_gt_of_ne hi with hlt' | hgt'
            · have : i.succ ≤ j'.castSucc := Fin.succ_le_castSucc_iff.mpr hlt'
              rw [hj'c] at this
              exact not_lt_of_ge (hmono.monotone this) h2
            · have : j'.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hgt'
              have := (hj'c ▸ hj'lt).trans_le (hmono.monotone this)
              linarith
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [exposureInterp, hq0, hq11, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp [hlo, hqlt]
        · intro i _ hi
          have hnot : ¬ (exposureKnot i.castSucc ≤ q ∧ q < exposureKnot i.succ) := by
            rintro ⟨h1, h2⟩
            rcases lt_or_gt_of_ne hi with hlt' | hgt'
            · have : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hlt'
              linarith [hmono.monotone this]
            · have : j.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hgt'
              linarith [hmono.monotone this]
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h

lemma exposureInterp_at_knot (g : Fin 12 → ℝ) (j : Fin 12) :
    exposureInterp g (exposureKnot j) = g j := by
  by_cases h : j.val < 11
  · let j' : Fin 11 := ⟨j.val, h⟩
    have hc : j'.castSucc = j := Fin.ext rfl
    have hlt := Proof_clm_v1.exposureKnot_strictMono (Fin.castSucc_lt_succ (i := j'))
    have := exposureInterp_on_Icc g j' (q := exposureKnot j'.castSucc) le_rfl hlt.le
    simpa [hc] using this
  · have hj : j = 11 := Fin.ext (by omega)
    subst hj
    have hlt := Proof_clm_v1.exposureKnot_strictMono (Fin.castSucc_lt_succ (i := (10 : Fin 11)))
    have := exposureInterp_on_Icc g 10 (q := exposureKnot (10 : Fin 11).succ) hlt.le le_rfl
    have hden : exposureKnot (10 : Fin 11).succ - exposureKnot (10 : Fin 11).castSucc ≠ 0 :=
      (sub_pos.mpr hlt).ne'
    rw [div_self hden] at this
    simpa using this

lemma exposureInterp_affine_on_Icc (g : Fin 12 → ℝ) (j : Fin 11) {qa qb ξ : ℝ}
    (ha0 : exposureKnot j.castSucc ≤ qa) (ha1 : qa ≤ exposureKnot j.succ)
    (hb0 : exposureKnot j.castSucc ≤ qb) (hb1 : qb ≤ exposureKnot j.succ)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    exposureInterp g ((1 - ξ) * qa + ξ * qb) =
      (1 - ξ) * exposureInterp g qa + ξ * exposureInterp g qb := by
  have hq0 : exposureKnot j.castSucc ≤ (1 - ξ) * qa + ξ * qb := by nlinarith
  have hq1 : (1 - ξ) * qa + ξ * qb ≤ exposureKnot j.succ := by nlinarith
  rw [exposureInterp_on_Icc g j hq0 hq1,
      exposureInterp_on_Icc g j ha0 ha1,
      exposureInterp_on_Icc g j hb0 hb1]
  have hden : exposureKnot j.succ - exposureKnot j.castSucc ≠ 0 :=
    (sub_pos.mpr (Proof_clm_v1.exposureKnot_strictMono Fin.castSucc_lt_succ)).ne'
  field_simp [hden]
  ring

private lemma qKnotNum_vals :
    qKnotNum 0 = 0 ∧ qKnotNum 1 = 43 ∧ qKnotNum 2 = 86 ∧ qKnotNum 3 = 133 ∧
    qKnotNum 4 = 180 ∧ qKnotNum 5 = 300 ∧ qKnotNum 6 = 430 ∧ qKnotNum 7 = 590 ∧
    qKnotNum 8 = 785 ∧ qKnotNum 9 = 1000 ∧ qKnotNum 10 = 1320 ∧ qKnotNum 11 = 1800 ∧
    qKnotNum 12 = 2480 ∧ qKnotNum 13 = 3500 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma refinedQ_mem_Icc (m : Fin 14) : refinedQ m ∈ Set.Icc (0 : ℝ) (7 / 2) := by
  have hv := qKnotNum_vals
  fin_cases m <;> simp only [refinedQ] <;>
    (try rw [hv.1]) <;> (try rw [hv.2.1]) <;> (try rw [hv.2.2.1]) <;> (try rw [hv.2.2.2.1]) <;>
    (try rw [hv.2.2.2.2.1]) <;> (try rw [hv.2.2.2.2.2.1]) <;> (try rw [hv.2.2.2.2.2.2.1]) <;>
    (try rw [hv.2.2.2.2.2.2.2.1]) <;> (try rw [hv.2.2.2.2.2.2.2.2.1]) <;>
    (try rw [hv.2.2.2.2.2.2.2.2.2.1]) <;> (try rw [hv.2.2.2.2.2.2.2.2.2.2.1]) <;>
    (try rw [hv.2.2.2.2.2.2.2.2.2.2.2.1]) <;> (try rw [hv.2.2.2.2.2.2.2.2.2.2.2.2.1]) <;>
    (try rw [hv.2.2.2.2.2.2.2.2.2.2.2.2.2]) <;>
    norm_num

private def origToRef (j : Nat) : Nat :=
  if j = 0 then 0 else if j = 1 then 2 else j + 2

private lemma refinedQ_orig (j : Fin 12) :
    refinedQ ⟨origToRef j.val, by dsimp [origToRef]; split_ifs <;> omega⟩ = exposureKnot j := by
  rcases qKnotNum_vals with ⟨h0, _, h2, _, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  fin_cases j <;>
    simp [refinedQ, origToRef, exposureKnot, exposureKnotsQ,
      h0, h2, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private lemma refinedQ_mid1 :
    refinedQ 1 = (1 - (1 / 2 : ℝ)) * exposureKnot 0 + (1 / 2 : ℝ) * exposureKnot 1 := by
  have h1 := qKnotNum_vals.2.1
  simp [refinedQ, exposureKnot, exposureKnotsQ, h1]
  norm_num

private lemma refinedQ_mid3 :
    refinedQ 3 = (1 - (1 / 2 : ℝ)) * exposureKnot 1 + (1 / 2 : ℝ) * exposureKnot 2 := by
  have h3 := qKnotNum_vals.2.2.2.1
  simp [refinedQ, exposureKnot, exposureKnotsQ, h3]
  norm_num

private def refIntToOrig (m : Fin 13) : Fin 11 :=
  if m.val < 2 then 0
  else if m.val < 4 then 1
  else ⟨m.val - 2, by omega⟩

private lemma refinedQ_subinterval (m : Fin 13) :
    refinedQ m.castSucc < refinedQ m.succ ∧
    exposureKnot (refIntToOrig m).castSucc ≤ refinedQ m.castSucc ∧
    refinedQ m.succ ≤ exposureKnot (refIntToOrig m).succ ∧
    (refinedQ m.succ ≤ 1 ∨ 1 ≤ refinedQ m.castSucc) := by
  rcases qKnotNum_vals with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  fin_cases m <;>
    simp [refinedQ, refIntToOrig, exposureKnot, exposureKnotsQ,
      h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13] <;>
    norm_num

lemma refinedQ_cover {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (7 / 2)) :
    ∃ (m : Fin 13) (ξ : ℝ), 0 ≤ ξ ∧ ξ ≤ 1 ∧
      q = (1 - ξ) * refinedQ m.castSucc + ξ * refinedQ m.succ ∧
      (∀ (τ : Fin 4) (e : Fin 2) (v : ℝ),
        costJ τ e q v =
          (1 - ξ) * costJ τ e (refinedQ m.castSucc) v +
            ξ * costJ τ e (refinedQ m.succ) v) ∧
      min 1 q = (1 - ξ) * min 1 (refinedQ m.castSucc) + ξ * min 1 (refinedQ m.succ) := by
  have hex : ∃ m : Fin 13, refinedQ m.castSucc ≤ q ∧ q ≤ refinedQ m.succ := by
    rcases qKnotNum_vals with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    have hr : ∀ (m : Fin 14), refinedQ m = (qKnotNum m.val : ℝ) / 1000 := fun _ => rfl
    rcases hq with ⟨hq0, hq1⟩
    by_cases c1 : q ≤ 43 / 1000
    · exact ⟨0, by simp [hr, h0]; linarith, by simp [hr, h1]; linarith⟩
    by_cases c2 : q ≤ 86 / 1000
    · exact ⟨1, by simp [hr, h1]; linarith, by simp [hr, h2]; linarith⟩
    by_cases c3 : q ≤ 133 / 1000
    · exact ⟨2, by simp [hr, h2]; linarith, by simp [hr, h3]; linarith⟩
    by_cases c4 : q ≤ 180 / 1000
    · exact ⟨3, by simp [hr, h3]; linarith, by simp [hr, h4]; linarith⟩
    by_cases c5 : q ≤ 300 / 1000
    · exact ⟨4, by simp [hr, h4]; linarith, by simp [hr, h5]; linarith⟩
    by_cases c6 : q ≤ 430 / 1000
    · exact ⟨5, by simp [hr, h5]; linarith, by simp [hr, h6]; linarith⟩
    by_cases c7 : q ≤ 590 / 1000
    · exact ⟨6, by simp [hr, h6]; linarith, by simp [hr, h7]; linarith⟩
    by_cases c8 : q ≤ 785 / 1000
    · exact ⟨7, by simp [hr, h7]; linarith, by simp [hr, h8]; linarith⟩
    by_cases c9 : q ≤ 1000 / 1000
    · exact ⟨8, by simp [hr, h8]; linarith, by simp [hr, h9]; linarith⟩
    by_cases c10 : q ≤ 1320 / 1000
    · exact ⟨9, by simp [hr, h9]; linarith, by simp [hr, h10]; linarith⟩
    by_cases c11 : q ≤ 1800 / 1000
    · exact ⟨10, by simp [hr, h10]; linarith, by simp [hr, h11]; linarith⟩
    by_cases c12 : q ≤ 2480 / 1000
    · exact ⟨11, by simp [hr, h11]; linarith, by simp [hr, h12]; linarith⟩
    · exact ⟨12, by simp [hr, h12]; linarith, by simp [hr, h13]; linarith⟩
  obtain ⟨m, hmlo, hmhi⟩ := hex
  obtain ⟨hmlt, hsub0, hsub1, hone⟩ := refinedQ_subinterval m
  have hden : 0 < refinedQ m.succ - refinedQ m.castSucc := sub_pos.mpr hmlt
  let ξ : ℝ := (q - refinedQ m.castSucc) / (refinedQ m.succ - refinedQ m.castSucc)
  have hξ0 : 0 ≤ ξ := div_nonneg (sub_nonneg.mpr hmlo) hden.le
  have hξ1 : ξ ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hqeq : q = (1 - ξ) * refinedQ m.castSucc + ξ * refinedQ m.succ := by
    dsimp [ξ]; field_simp [hden.ne']; ring
  refine ⟨m, ξ, hξ0, hξ1, hqeq, ?_, ?_⟩
  · intro τ e v
    have hF := exposureInterp_affine_on_Icc (fun j => paperCostTable.evalAtKnot τ e j v)
      (refIntToOrig m) hsub0 (hmlt.le.trans hsub1) (hsub0.trans hmlt.le) hsub1 hξ0 hξ1
    have ha := exposureInterp_affine_on_Icc paperCostTable.a
      (refIntToOrig m) hsub0 (hmlt.le.trans hsub1) (hsub0.trans hmlt.le) hsub1 hξ0 hξ1
    simp only [costJ, CostTable.eval, CostTable.evalBaseline]
    rw [hqeq, hF, ha]
    ring
  · rcases hone with hle1 | hge1
    · rw [min_eq_right (hmhi.trans hle1), min_eq_right (hmlt.le.trans hle1),
          min_eq_right hle1, hqeq]
    · rw [min_eq_left (hge1.trans hmlo), min_eq_left hge1,
          min_eq_left (hge1.trans hmlt.le)]
      ring

/-! ### 3. Verification that `FALL` matches `paperCostTable` -/

private def checkOrigRow (laneIdx base : Nat) (r : Nat) : List ℤ → Bool
  | [] => Nat.beq r 21
  | y :: ys =>
    match y with
    | Int.ofNat yn =>
      Nat.beq (Nat.add (lane (getF r) laneIdx) (Nat.mul 2 (Nat.mul r base)))
              (Nat.mul 40 yn) &&
      checkOrigRow laneIdx base (Nat.add r 1) ys
    | Int.negSucc _ => false

private def checkOrigGroup (m base : Nat) : Nat → List (List ℤ) → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | k + 1, row :: rows =>
    checkOrigRow (Nat.add (Nat.mul 8 m) (Nat.sub 8 (k + 1))) base 0 row &&
    checkOrigGroup m base k rows

private def checkOrigAll (j : Nat) : List ℤ → List (List ℤ) → Bool
  | [], rows => Nat.beq j 12 && rows.isEmpty
  | b :: bs, rows =>
    match b with
    | Int.ofNat bn =>
      let m := cond (Nat.beq j 0) 0 (cond (Nat.beq j 1) 2 (Nat.add j 2))
      checkOrigGroup m bn 8 rows &&
      checkOrigAll (Nat.add j 1) bs (rows.drop 8)
    | Int.negSucc _ => false

private def checkMidLane (mLo mMid mHi k : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
    Nat.beq (Nat.mul 2 (lane (getF r) (Nat.add (Nat.mul 8 mMid) k)))
            (Nat.add (lane (getF r) (Nat.add (Nat.mul 8 mLo) k))
                     (lane (getF r) (Nat.add (Nat.mul 8 mHi) k))) &&
    checkMidLane mLo mMid mHi k r

private def checkMidAll (mLo mMid mHi : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => checkMidLane mLo mMid mHi k 21 && checkMidAll mLo mMid mHi k

private def checkFall : Bool :=
  checkOrigAll 0 paperBaselineNums paperCostRows &&
  checkMidAll 0 1 2 8 &&
  checkMidAll 2 3 4 8

set_option maxHeartbeats 4000000 in
private theorem checkFall_eq_true : checkFall = true := Eq.refl true

private lemma checkOrigRow_sound (laneIdx base : Nat) :
    ∀ (r : Nat) (ys : List ℤ), checkOrigRow laneIdx base r ys = true →
      ∀ i < ys.length,
        (lane (getF (r + i)) laneIdx : ℤ) =
          2 * (20 * ys.getD i 0 - ((r + i : Nat) : ℤ) * (base : ℤ))
  | _, [], _, i, hi => by simp at hi
  | r, y :: ys, h, i, hi => by
    cases y with
    | negSucc _ => simp [checkOrigRow] at h
    | ofNat yn =>
      simp only [checkOrigRow, Bool.and_eq_true] at h
      cases i with
      | zero =>
        simp only [Nat.add_zero, List.getD_cons_zero, Int.ofNat_eq_natCast]
        have h1 : lane (getF r) laneIdx + 2 * (r * base) = 40 * yn := Nat.eq_of_beq_eq_true h.1
        omega
      | succ i' =>
        simp only [List.length_cons] at hi
        have ih := checkOrigRow_sound laneIdx base (r + 1) ys h.2 i' (by omega)
        rw [show r + (i' + 1) = r + 1 + i' by omega]
        simpa [List.getD_cons_succ] using ih

private lemma checkOrigRow_len (laneIdx base : Nat) :
    ∀ (r : Nat) (ys : List ℤ), checkOrigRow laneIdx base r ys = true → r + ys.length = 21
  | r, [], h => by
    simp only [checkOrigRow] at h
    simpa using Nat.eq_of_beq_eq_true h
  | r, y :: ys, h => by
    cases y with
    | negSucc _ => simp [checkOrigRow] at h
    | ofNat yn =>
      simp only [checkOrigRow, Bool.and_eq_true] at h
      have ih := checkOrigRow_len laneIdx base (r + 1) ys h.2
      simp only [List.length_cons]
      omega

private lemma checkOrigGroup_sound (m base : Nat) :
    ∀ (rem : Nat) (rows : List (List ℤ)), rem ≤ 8 → checkOrigGroup m base rem rows = true →
      rem ≤ rows.length ∧
      ∀ t < rem, checkOrigRow (8 * m + (8 - rem + t)) base 0 (rows.getD t []) = true
  | 0, _, _, _ => ⟨Nat.zero_le _, fun _ ht => by omega⟩
  | k + 1, [], _, h => by simp [checkOrigGroup] at h
  | k + 1, row :: rows, hrem, h => by
    simp only [checkOrigGroup, Bool.and_eq_true] at h
    obtain ⟨hlen, hrest⟩ := checkOrigGroup_sound m base k rows (by omega) h.2
    refine ⟨by simp; omega, fun t ht => ?_⟩
    cases t with
    | zero =>
      simpa [Nat.add_zero, List.getD_cons_zero] using h.1
    | succ t' =>
      have := hrest t' (by omega)
      rw [show 8 - (k + 1) + (t' + 1) = 8 - k + t' by omega]
      simpa [List.getD_cons_succ] using this

private lemma list_getD_drop {α : Type*} (l : List α) (n i : Nat) (d : α) :
    (l.drop n).getD i d = l.getD (n + i) d := by
  simp [List.getD, List.getElem?_drop]

private lemma checkOrigAll_sound :
    ∀ (j : Nat) (bs : List ℤ) (rows : List (List ℤ)),
      checkOrigAll j bs rows = true →
      j + bs.length = 12 ∧
      ∀ (s : Nat), s < bs.length →
        ∀ (k : Nat), k < 8 →
          ∀ (r : Nat), r < 21 →
            (lane (getF r) (8 * origToRef (j + s) + k) : ℤ) =
              2 * (20 * (rows.getD (8 * s + k) []).getD r 0 -
                (r : ℤ) * bs.getD s 0)
  | j, [], rows, h => by
    simp only [checkOrigAll, Bool.and_eq_true] at h
    exact ⟨by simpa using Nat.eq_of_beq_eq_true h.1, fun _ hs => by simp at hs⟩
  | j, b :: bs, rows, h => by
    cases b with
    | negSucc _ => simp [checkOrigAll] at h
    | ofNat bn =>
      simp only [checkOrigAll, Bool.and_eq_true] at h
      obtain ⟨hlen, hrest⟩ := checkOrigAll_sound (j + 1) bs (rows.drop 8) h.2
      refine ⟨by simp; omega, fun s hs k hk r hr => ?_⟩
      cases s with
      | zero =>
        have hm : cond (Nat.beq j 0) 0 (cond (Nat.beq j 1) 2 (Nat.add j 2)) = origToRef j := by
          dsimp [origToRef]
          by_cases h0 : j = 0
          · subst h0; rfl
          · by_cases h1 : j = 1
            · subst h1; rfl
            · have hb0 : Nat.beq j 0 = false := by
                cases h : Nat.beq j 0 with
                | false => rfl
                | true => exact absurd (Nat.eq_of_beq_eq_true h) h0
              have hb1 : Nat.beq j 1 = false := by
                cases h : Nat.beq j 1 with
                | false => rfl
                | true => exact absurd (Nat.eq_of_beq_eq_true h) h1
              simp [hb0, hb1, h0, h1]
        have hg := h.1
        rw [hm] at hg
        obtain ⟨_, hgrp⟩ := checkOrigGroup_sound (origToRef j) bn 8 rows le_rfl hg
        have hrow := hgrp k hk
        simp only [Nat.sub_self, Nat.zero_add] at hrow
        have hrlen := checkOrigRow_len _ _ 0 _ hrow
        have hval := checkOrigRow_sound _ _ 0 _ hrow r (by omega)
        simpa [Nat.zero_add, Nat.add_zero, Nat.mul_zero, List.getD_cons_zero] using hval
      | succ s' =>
        simp only [List.length_cons] at hs
        have hv := hrest s' (by omega) k hk r hr
        rw [list_getD_drop] at hv
        rw [show j + (s' + 1) = j + 1 + s' by omega,
            show 8 * (s' + 1) + k = 8 + (8 * s' + k) by omega]
        simpa [List.getD_cons_succ] using hv

private lemma checkMidLane_sound (mLo mMid mHi k : Nat) :
    ∀ (n : Nat), checkMidLane mLo mMid mHi k n = true →
      ∀ r < n,
        2 * lane (getF r) (8 * mMid + k) =
          lane (getF r) (8 * mLo + k) + lane (getF r) (8 * mHi + k)
  | 0, _, _, hr => by omega
  | n + 1, h, r, hr => by
    simp only [checkMidLane, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with rfl | hlt
    · exact Nat.eq_of_beq_eq_true h.1
    · exact checkMidLane_sound mLo mMid mHi k n h.2 r hlt

private lemma checkMidAll_sound (mLo mMid mHi : Nat) :
    ∀ (n : Nat), checkMidAll mLo mMid mHi n = true →
      ∀ k < n, ∀ r < 21,
        2 * lane (getF r) (8 * mMid + k) =
          lane (getF r) (8 * mLo + k) + lane (getF r) (8 * mHi + k)
  | 0, _, _, hk => by omega
  | n + 1, h, k, hk => by
    simp only [checkMidAll, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
    · exact checkMidLane_sound mLo mMid mHi k 21 h.1
    · exact checkMidAll_sound mLo mMid mHi n h.2 k hlt

private lemma evalAtKnot_at_meshPoint (τ : Fin 4) (e : Fin 2) (j : Fin 12) (r : Fin 21) :
    paperCostTable.evalAtKnot τ e j (meshPoint r.val) = paperCostTable.F τ e j r := by
  unfold CostTable.evalAtKnot
  have hr : r.val ≤ meshN := by simp [meshN]; omega
  by_cases hlt : r.val < meshN
  · have hle : meshPoint r.val ≤ meshPoint (r.val + 1) := by
      simp only [meshPoint, meshN]; push_cast; linarith
    rw [Proof_clm_v1.meshInterp_eq_segLine _ hlt le_rfl hle]
    simp [Proof_clm_v1.segLine, r.isLt]
  · have hr20 : r.val = 20 := by simp [meshN] at hr hlt; omega
    have h19 : (19 : ℕ) < meshN := by simp [meshN]
    have hle : meshPoint 19 ≤ meshPoint 20 := by
      simp only [meshPoint, meshN]; norm_num
    rw [hr20, Proof_clm_v1.meshInterp_eq_segLine _ h19 hle le_rfl]
    have hreq : (⟨20, by omega⟩ : Fin 21) = r := Fin.ext hr20.symm
    simp [Proof_clm_v1.segLine, meshPoint, meshN, hreq]
    ring

private lemma lane_getF_orig (j : Fin 12) (τ : Fin 4) (e : Fin 2) (r : Fin 21) :
    (lane (getF r.val) (8 * origToRef j.val + (2 * τ.val + e.val)) : ℝ) =
      (SCORE_UNIT : ℝ) * costJ τ e (exposureKnot j) (meshPoint r.val) := by
  have hcf := checkFall_eq_true
  simp only [checkFall, Bool.and_eq_true] at hcf
  obtain ⟨hlen, hall⟩ := checkOrigAll_sound 0 paperBaselineNums paperCostRows hcf.1.1
  have hZ := hall j.val (by omega) (2 * τ.val + e.val) (by omega) r.val r.isLt
  simp only [Nat.zero_add] at hZ
  have hR : (lane (getF r.val) (8 * origToRef j.val + (2 * τ.val + e.val)) : ℝ) =
      2 * (20 * ((paperCostRows.getD (8 * j.val + (2 * τ.val + e.val)) []).getD r.val 0 : ℝ) -
        (r.val : ℝ) * (paperBaselineNums.getD j.val 0 : ℝ)) := by
    exact_mod_cast hZ
  rw [hR]
  simp only [costJ, CostTable.eval, CostTable.evalBaseline, exposureInterp_at_knot,
    evalAtKnot_at_meshPoint]
  simp only [paperCostTable, paperEntry, paperBaseline, paperCostDenom,
    meshPoint, meshN, SCORE_UNIT, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  have hidx : j.val * 8 + τ.val * 2 + e.val = 8 * j.val + (2 * τ.val + e.val) := by omega
  rw [hidx]
  push_cast
  ring

lemma lane_getF_eq_costJ (m : Fin 14) (τ : Fin 4) (e : Fin 2) (r : Fin 21) :
    (lane (getF r.val) (8 * m.val + (2 * τ.val + e.val)) : ℝ) =
      (SCORE_UNIT : ℝ) * costJ τ e (refinedQ m) (meshPoint r.val) := by
  have hcf := checkFall_eq_true
  simp only [checkFall, Bool.and_eq_true] at hcf
  have hmid : ∀ (j : Fin 11) (mLo mMid mHi : Fin 14),
      refinedQ mMid = (1 - (1 / 2 : ℝ)) * exposureKnot j.castSucc +
        (1 / 2 : ℝ) * exposureKnot j.succ →
      mLo.val = origToRef j.castSucc.val →
      mHi.val = origToRef j.succ.val →
      2 * lane (getF r.val) (8 * mMid.val + (2 * τ.val + e.val)) =
        lane (getF r.val) (8 * mLo.val + (2 * τ.val + e.val)) +
        lane (getF r.val) (8 * mHi.val + (2 * τ.val + e.val)) →
      (lane (getF r.val) (8 * mMid.val + (2 * τ.val + e.val)) : ℝ) =
        (SCORE_UNIT : ℝ) * costJ τ e (refinedQ mMid) (meshPoint r.val) := by
    intro j mLo mMid mHi hqm hLo hHi hnat
    have hlt := (Proof_clm_v1.exposureKnot_strictMono (Fin.castSucc_lt_succ (i := j))).le
    have hF := exposureInterp_affine_on_Icc
      (fun s => paperCostTable.evalAtKnot τ e s (meshPoint r.val))
      j le_rfl hlt hlt le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have ha := exposureInterp_affine_on_Icc paperCostTable.a
      j le_rfl hlt hlt le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hJ : costJ τ e (refinedQ mMid) (meshPoint r.val) =
        (1 / 2 : ℝ) * costJ τ e (exposureKnot j.castSucc) (meshPoint r.val) +
        (1 / 2 : ℝ) * costJ τ e (exposureKnot j.succ) (meshPoint r.val) := by
      simp only [costJ, CostTable.eval, CostTable.evalBaseline, hqm, hF, ha]
      ring
    have hnatR : (2 : ℝ) * (lane (getF r.val) (8 * mMid.val + (2 * τ.val + e.val)) : ℝ) =
        (lane (getF r.val) (8 * mLo.val + (2 * τ.val + e.val)) : ℝ) +
        (lane (getF r.val) (8 * mHi.val + (2 * τ.val + e.val)) : ℝ) := by
      exact_mod_cast hnat
    rw [hLo, hHi, lane_getF_orig j.castSucc τ e r, lane_getF_orig j.succ τ e r] at hnatR
    rw [hJ]
    linarith
  by_cases hm1 : m = 1
  · subst hm1
    exact hmid 0 0 1 2 refinedQ_mid1 rfl rfl
      (checkMidAll_sound 0 1 2 8 hcf.1.2 (2 * τ.val + e.val) (by omega) r.val r.isLt)
  by_cases hm3 : m = 3
  · subst hm3
    exact hmid 1 2 3 4 refinedQ_mid3 rfl rfl
      (checkMidAll_sound 2 3 4 8 hcf.2 (2 * τ.val + e.val) (by omega) r.val r.isLt)
  · have hex : ∃ j : Fin 12, origToRef j.val = m.val := by
      by_cases hm0 : m.val = 0
      · exact ⟨0, by simp [origToRef, hm0]⟩
      by_cases hm2 : m.val = 2
      · exact ⟨1, by simp [origToRef, hm2]⟩
      · have hne1 : m.val ≠ 1 := fun h => hm1 (Fin.ext h)
        have hne3 : m.val ≠ 3 := fun h => hm3 (Fin.ext h)
        exact ⟨⟨m.val - 2, by omega⟩, by simp [origToRef]; split_ifs <;> omega⟩
    obtain ⟨j, hj⟩ := hex
    have hmeq : (⟨origToRef j.val, by dsimp [origToRef]; split_ifs <;> omega⟩ : Fin 14) = m :=
      Fin.ext hj
    rw [← hmeq, refinedQ_orig j]
    exact lane_getF_orig j τ e r

lemma lane_getF_le_scoreUnit {r : Nat} (hr : r ≤ 20) {idx : Nat} (hidx : idx < 112) :
    lane (getF r) idx ≤ SCORE_UNIT := by
  let m : Fin 14 := ⟨idx / 8, by omega⟩
  let τ : Fin 4 := ⟨(idx % 8) / 2, by omega⟩
  let e : Fin 2 := ⟨(idx % 8) % 2, by omega⟩
  have heq : 8 * m.val + (2 * τ.val + e.val) = idx := by dsimp [m, τ, e]; omega
  have hR := lane_getF_eq_costJ m τ e ⟨r, by omega⟩
  rw [heq] at hR
  have hv : meshPoint r ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [Set.mem_Icc, meshPoint, meshN]
    constructor
    · positivity
    · rw [div_le_one (by norm_num)]; exact_mod_cast hr
  have hb := (costJ_bounds τ e (refinedQ_mem_Icc m) hv).2
  have hSU : (0 : ℝ) ≤ (SCORE_UNIT : ℝ) := by positivity
  have hle : (lane (getF r) idx : ℝ) ≤ (SCORE_UNIT : ℝ) := by
    rw [hR]; nlinarith
  exact_mod_cast hle

/-- Piecewise-linear evaluation of `costJ` on a mesh interval `[i/20, (i+1)/20]`. -/
lemma costJ_on_mesh_seg (τ : Fin 4) (e : Fin 2) (q : ℝ) {i : Nat} (hi : i < 20)
    {v : ℝ} (hv0 : meshPoint i ≤ v) (hv1 : v ≤ meshPoint (i + 1)) :
    costJ τ e q v =
      (1 - (20 * v - (i : ℝ))) * costJ τ e q (meshPoint i) +
      (20 * v - (i : ℝ)) * costJ τ e q (meshPoint (i + 1)) := by
  have hiN : i < meshN := by simpa [meshN] using hi
  have hknot : ∀ j : Fin 12,
      paperCostTable.evalAtKnot τ e j v =
        (1 - (20 * v - (i : ℝ))) * paperCostTable.evalAtKnot τ e j (meshPoint i) +
        (20 * v - (i : ℝ)) * paperCostTable.evalAtKnot τ e j (meshPoint (i + 1)) := by
    intro j
    have hle : meshPoint i ≤ meshPoint (i + 1) := hv0.trans hv1
    unfold CostTable.evalAtKnot
    rw [Proof_clm_v1.meshInterp_eq_segLine _ hiN hv0 hv1,
        Proof_clm_v1.meshInterp_eq_segLine _ hiN le_rfl hle,
        Proof_clm_v1.meshInterp_eq_segLine _ hiN hle le_rfl]
    simp only [Proof_clm_v1.segLine, meshPoint, meshN]
    push_cast
    ring
  have hlin : ∀ (g₁ g₂ : Fin 12 → ℝ) (c₁ c₂ : ℝ),
      exposureInterp (fun j => c₁ * g₁ j + c₂ * g₂ j) q =
        c₁ * exposureInterp g₁ q + c₂ * exposureInterp g₂ q := by
    intro g₁ g₂ c₁ c₂
    unfold exposureInterp
    split_ifs
    · rfl
    · rfl
    · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
  have heval : paperCostTable.eval τ e q v =
      (1 - (20 * v - (i : ℝ))) * paperCostTable.eval τ e q (meshPoint i) +
      (20 * v - (i : ℝ)) * paperCostTable.eval τ e q (meshPoint (i + 1)) := by
    simp only [CostTable.eval]
    rw [show (fun j => paperCostTable.evalAtKnot τ e j v) =
        (fun j => (1 - (20 * v - (i : ℝ))) * paperCostTable.evalAtKnot τ e j (meshPoint i) +
          (20 * v - (i : ℝ)) * paperCostTable.evalAtKnot τ e j (meshPoint (i + 1))) from
      funext hknot]
    exact hlin _ _ _ _
  simp only [costJ, heval, meshPoint, meshN]
  push_cast
  ring

/-! ### 4. Taylor-18 bounds for `qLo`, upper bounds for `qHi`, and `qCap`/`momI*` bounds -/

private def taylorPoly (qn : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.add (Nat.mul (Nat.mul (n + 1) 1000) (taylorPoly qn n)) (Nat.pow qn (n + 1))

private def taylorDen : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.mul (Nat.mul (n + 1) 1000) (taylorDen n)

private lemma taylorDen_eq (n : Nat) :
    (taylorDen n : ℝ) = (Nat.factorial n : ℝ) * (1000 : ℝ) ^ n := by
  induction n with
  | zero => simp [taylorDen]
  | succ n ih =>
    simp only [taylorDen, Nat.mul_eq, Nat.cast_mul, ih, Nat.factorial_succ, pow_succ]
    push_cast
    ring

private lemma taylorPoly_eq (qn n : Nat) :
    (taylorPoly qn n : ℝ) =
      (taylorDen n : ℝ) * ∑ k ∈ Finset.range (n + 1), ((qn : ℝ) / 1000) ^ k / (Nat.factorial k : ℝ) := by
  induction n with
  | zero => simp [taylorPoly, taylorDen]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h1 : (taylorPoly qn (n + 1) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * 1000 * (taylorPoly qn n : ℝ) + (qn : ℝ) ^ (n + 1) := by
      simp [taylorPoly]
    have h2 : (taylorDen (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * 1000 * (taylorDen n : ℝ) := by
      simp [taylorDen]
    rw [h1, ih, h2]
    congr 1
    · ring
    · rw [← h2, taylorDen_eq (n + 1)]
      have hf : (Nat.factorial (n + 1) : ℝ) ≠ 0 := by positivity
      rw [div_pow]
      field_simp [hf]

private def checkQOne (m : Nat) : Bool :=
  let qn := qKnotNum m
  let lo := qLo m
  let hi := qHi m
  let pn := taylorPoly qn 18
  let pd := taylorDen 18
  let c20 := Nat.mul 20 COORD
  let qmin := cond (Nat.ble qn 1000) qn 1000
  Nat.ble lo c20 &&
  Nat.ble hi c20 &&
  Nat.ble (Nat.add (Nat.mul lo pn) (Nat.mul c20 pd)) (Nat.mul c20 pn) &&
  Nat.ble (Nat.mul c20 qmin) (Nat.mul hi 1000) &&
  Nat.ble (qCap m) 180

private def checkQAll : Nat → Bool
  | 0 => true
  | m + 1 => checkQOne m && checkQAll m

private theorem checkQAll_eq_true : checkQAll 14 = true := Eq.refl true

private lemma checkQAll_sound : ∀ n, checkQAll n = true → ∀ m < n, checkQOne m = true
  | 0, _, _, hm => by omega
  | n + 1, h, m, hm => by
    simp only [checkQAll, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm) with rfl | hlt
    · exact h.1
    · exact checkQAll_sound n h.2 m hlt

lemma qLo_qHi_qCap_bounds (m : Fin 14) :
    qLo m.val ≤ 20 * COORD ∧
    qHi m.val ≤ 20 * COORD ∧
    qCap m.val ≤ 180 ∧
    (qLo m.val : ℝ) / (COORD : ℝ) ≤ 20 * (1 - Real.exp (-refinedQ m)) ∧
    20 * min 1 (refinedQ m) ≤ (qHi m.val : ℝ) / (COORD : ℝ) := by
  have hm := checkQAll_sound 14 checkQAll_eq_true m.val m.isLt
  simp only [checkQOne, Bool.and_eq_true] at hm
  rcases hm with ⟨⟨⟨⟨hlo_b, hhi_b⟩, htay_b⟩, hup_b⟩, hcap_b⟩
  have hlo : qLo m.val ≤ 20 * COORD := Nat.le_of_ble_eq_true hlo_b
  have hhi : qHi m.val ≤ 20 * COORD := Nat.le_of_ble_eq_true hhi_b
  have htay : qLo m.val * taylorPoly (qKnotNum m.val) 18 + 20 * COORD * taylorDen 18 ≤
      20 * COORD * taylorPoly (qKnotNum m.val) 18 := Nat.le_of_ble_eq_true htay_b
  have hup : 20 * COORD * cond (Nat.ble (qKnotNum m.val) 1000) (qKnotNum m.val) 1000 ≤
      qHi m.val * 1000 := Nat.le_of_ble_eq_true hup_b
  have hcap : qCap m.val ≤ 180 := Nat.le_of_ble_eq_true hcap_b
  have hC : (0 : ℝ) < (COORD : ℝ) := by norm_num [COORD]
  refine ⟨hlo, hhi, hcap, ?_, ?_⟩
  · let q : ℝ := refinedQ m
    have hq0 : 0 ≤ q := (refinedQ_mem_Icc m).1
    let S : ℝ := ∑ k ∈ Finset.range 19, q ^ k / (Nat.factorial k : ℝ)
    have hpd_pos : (0 : ℝ) < (taylorDen 18 : ℝ) := by
      rw [taylorDen_eq]; positivity
    have hS_pos : 0 < S := by
      dsimp [S]
      rw [Finset.sum_range_succ']
      have h0 : (0 : ℝ) < q ^ 0 / (Nat.factorial 0 : ℝ) := by norm_num
      have hrest : 0 ≤ ∑ k ∈ Finset.range 18, q ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) :=
        Finset.sum_nonneg fun k _ => by positivity
      linarith
    have hpn_eq : (taylorPoly (qKnotNum m.val) 18 : ℝ) = (taylorDen 18 : ℝ) * S :=
      taylorPoly_eq (qKnotNum m.val) 18
    have hS_le : S ≤ Real.exp q := Real.sum_le_exp_of_nonneg hq0 19
    have hinv : Real.exp (-q) ≤ S⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hS_pos hS_le
    have htayR : (qLo m.val : ℝ) * (taylorPoly (qKnotNum m.val) 18 : ℝ) +
        (20 * (COORD : ℝ)) * (taylorDen 18 : ℝ) ≤
        (20 * (COORD : ℝ)) * (taylorPoly (qKnotNum m.val) 18 : ℝ) := by
      exact_mod_cast htay
    rw [hpn_eq] at htayR
    have hdiv : (qLo m.val : ℝ) * S + 20 * (COORD : ℝ) ≤ 20 * (COORD : ℝ) * S := by
      nlinarith
    rw [div_le_iff₀ hC]
    have h1 : (qLo m.val : ℝ) ≤ 20 * (1 - S⁻¹) * (COORD : ℝ) := by
      have hmul : (qLo m.val : ℝ) * S ≤ (20 * (1 - S⁻¹) * (COORD : ℝ)) * S := by
        have : (1 - S⁻¹) * S = S - 1 := by field_simp [hS_pos.ne']
        nlinarith
      exact le_of_mul_le_mul_right hmul hS_pos
    nlinarith
  · rw [le_div_iff₀ hC]
    have hupR : (20 * (COORD : ℝ)) *
        ((cond (Nat.ble (qKnotNum m.val) 1000) (qKnotNum m.val) 1000 : Nat) : ℝ) ≤
        (qHi m.val : ℝ) * 1000 := by
      exact_mod_cast hup
    by_cases hq : qKnotNum m.val ≤ 1000
    · have hb : Nat.ble (qKnotNum m.val) 1000 = true := Nat.ble_eq_true_of_le hq
      rw [hb] at hupR
      simp only [cond_true] at hupR
      have hqR : refinedQ m ≤ 1 := by
        simp only [refinedQ]
        rw [div_le_one (by norm_num)]
        exact_mod_cast hq
      rw [min_eq_right hqR]
      simp only [refinedQ]
      linarith
    · have hb : Nat.ble (qKnotNum m.val) 1000 = false := by
        cases h : Nat.ble (qKnotNum m.val) 1000
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true h) hq
      rw [hb] at hupR
      simp only [cond_false, Nat.cast_ofNat] at hupR
      have hqR : 1 ≤ refinedQ m := by
        simp only [refinedQ]
        rw [one_le_div (by norm_num)]
        have : 1000 ≤ qKnotNum m.val := by omega
        exact_mod_cast this
      rw [min_eq_left hqR]
      linarith

lemma mom_ineq (k : Fin 8) :
    momI1 k.val ≤ momI0 k.val ∧ 2 * momI1 k.val ≤ momI0 k.val + momI2 k.val := by
  fin_cases k <;> decide

end UL.Proof_clm_e3
