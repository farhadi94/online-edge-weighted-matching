import UL.Stmt.clm_c_int_widths
import UL.Stmt.lem_8_1
set_option autoImplicit false

namespace UL

private def intD0Z (fam : WidthFamily) (j : Fin 4) (T : ℤ) : ℤ :=
  match fam, j with
  | .bank, 0 => 95 * (encE : ℤ) - 123 * T
  | .bank, 1 => 95 * (encE : ℤ) - 100 * T
  | .bank, 2 => 95 * (encE : ℤ)
  | .small, 0 => 87 * (encE : ℤ) - 100 * T
  | .small, 1 => 87 * (encE : ℤ) - 100 * T
  | .small, 2 => 87 * (encE : ℤ)
  | _, 3 => (encE : ℤ) - T

private lemma intWidthD0_intCast (fam : WidthFamily) (j : Fin 4) (T : ℤ) :
    intWidthD0 fam j (T : ℝ) = (intD0Z fam j T : ℝ) := by
  cases fam <;> fin_cases j <;> simp [intWidthD0, intD0Z, encE] <;> norm_num

private lemma roundedH_bank_eq_div (j : Fin 4) (i k : ℕ) (T : ℝ) :
    roundedH (ClmCIntWidths.familyG .bank) (ClmCIntWidths.familyNu .bank)
        (ClmCIntWidths.familyWbar .bank) (ClmCIntWidths.caseOfFin j)
        ((i : ℝ) / 32, (k : ℝ) / 32) (T / encE) =
      if j = 3 then
        (intWidthD0 .bank 3 T / encE) / ((intWidthK .bank 3 i k : ℝ) / 3200)
      else
        (intWidthD0 .bank j T / (100 * encE)) / ((intWidthK .bank j i k : ℝ) / 320000) := by
  fin_cases j <;>
    simp [roundedH, ClmCIntWidths.caseOfFin, ClmCIntWidths.familyG, ClmCIntWidths.familyNu,
      ClmCIntWidths.familyWbar, roundedDStar, roundedUk, intWidthD0, intWidthK, WidthFamily.e,
      encE] <;>
    (congr 1 <;> ring)

private lemma roundedH_small_eq_div (j : Fin 4) (i k : ℕ) (T : ℝ) :
    roundedH (ClmCIntWidths.familyG .small) (ClmCIntWidths.familyNu .small)
        (ClmCIntWidths.familyWbar .small) (ClmCIntWidths.caseOfFin j)
        ((i : ℝ) / 32, (k : ℝ) / 32) (T / encE) =
      if j = 3 then
        (intWidthD0 .small 3 T / encE) / ((intWidthK .small 3 i k : ℝ) / 3200)
      else
        (intWidthD0 .small j T / (100 * encE)) / ((intWidthK .small j i k : ℝ) / 320000) := by
  fin_cases j <;>
    simp [roundedH, ClmCIntWidths.caseOfFin, ClmCIntWidths.familyG, ClmCIntWidths.familyNu,
      ClmCIntWidths.familyWbar, roundedDStar, roundedUk, intWidthD0, intWidthK, WidthFamily.e,
      encE] <;>
    (congr 1 <;> ring)

private lemma intWidthHk_eq_roundedH (fam : WidthFamily) (j : Fin 4) (i k : ℕ) (T : ℝ) :
    intWidthHk fam j i k T =
      roundedH (ClmCIntWidths.familyG fam) (ClmCIntWidths.familyNu fam)
        (ClmCIntWidths.familyWbar fam) (ClmCIntWidths.caseOfFin j)
        ((i : ℝ) / 32, (k : ℝ) / 32) (T / encE) := by
  have hdiv :
      roundedH (ClmCIntWidths.familyG fam) (ClmCIntWidths.familyNu fam)
          (ClmCIntWidths.familyWbar fam) (ClmCIntWidths.caseOfFin j)
          ((i : ℝ) / 32, (k : ℝ) / 32) (T / encE) =
        if j = 3 then
          (intWidthD0 fam 3 T / encE) / ((intWidthK fam 3 i k : ℝ) / 3200)
        else
          (intWidthD0 fam j T / (100 * encE)) / ((intWidthK fam j i k : ℝ) / 320000) := by
    cases fam
    · exact roundedH_bank_eq_div j i k T
    · exact roundedH_small_eq_div j i k T
  rw [hdiv, intWidthHk]
  by_cases hK : (intWidthK fam j i k : ℝ) = 0
  · split_ifs with hj
    · subst hj; simp [hK]
    · simp [hK]
  · have hE : (encE : ℝ) ≠ 0 := by simp [encE]
    split_ifs with hj
    · subst hj; field_simp [hK, hE]; try ring
    · field_simp [hK, hE]; try ring

private lemma roundedPhi_eq_min_sub {l : ℕ} (hl : 1 ≤ l) (y : ℝ) :
    roundedPhi l y = min y (l : ℝ) - min y ((l - 1 : ℕ) : ℝ) := by
  have hl0 : l ≠ 0 := by omega
  have hcast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
    rw [Nat.cast_sub hl]; norm_num
  rw [roundedPhi, if_neg hl0, hcast]
  rcases le_or_gt y ((l : ℝ) - 1) with h1 | h1
  · have h2 : y ≤ (l : ℝ) := by linarith
    simp [min_eq_left h1, min_eq_left h2, max_eq_right (show y - (l : ℝ) + 1 ≤ 0 by linarith)]
  · rcases le_or_gt y (l : ℝ) with h2 | h2
    · rw [min_eq_left h2, min_eq_right (le_of_lt h1)]
      rw [max_eq_left (show 0 ≤ y - (l : ℝ) + 1 by linarith)]
      rw [min_eq_right (show y - (l : ℝ) + 1 ≤ 1 by linarith)]
      ring
    · rw [min_eq_right (le_of_lt h2), min_eq_right (show (l : ℝ) - 1 ≤ y by linarith)]
      rw [max_eq_left (show 0 ≤ y - (l : ℝ) + 1 by linarith)]
      rw [min_eq_left (show 1 ≤ y - (l : ℝ) + 1 by linarith)]
      ring

private lemma sum_roundedPhi {y : ℝ} {N : ℕ} (hy0 : 0 ≤ y) (hyN : y ≤ (N : ℝ)) :
    ∑ idx ∈ Finset.range N, roundedPhi (idx + 1) y = y := by
  have hterm : ∀ idx ∈ Finset.range N,
      roundedPhi (idx + 1) y = min y ((idx + 1 : ℕ) : ℝ) - min y (idx : ℝ) := by
    intro idx _
    simpa [Nat.add_sub_cancel] using roundedPhi_eq_min_sub (l := idx + 1) (by omega) y
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun idx => min y (idx : ℝ)) N]
  simp [min_eq_left hyN, min_eq_right hy0]

private lemma list_sum_map_range (f : ℕ → ℝ) (N : ℕ) :
    ((List.range N).map f).sum = ∑ idx ∈ Finset.range N, f idx := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih, Finset.sum_range_succ]

private lemma list_map_range_succ_cons (f : ℕ → ℝ) (M : ℕ) :
    ∃ tl : List ℝ, (List.range (M + 1)).map f = f 0 :: tl := by
  induction M with
  | zero => exact ⟨[], by simp⟩
  | succ m ih =>
    rcases ih with ⟨tl, htl⟩
    refine ⟨tl ++ [f (m + 1)], ?_⟩
    rw [List.range_succ, List.map_append, List.map_singleton, htl, List.cons_append]

private lemma roundedRList_cons_tail (g ν wbar : ℝ) (c : RoundedCase) (kPair : ℝ × ℝ) (t : ℝ) :
    (roundedRList g ν wbar c kPair t).sum =
      roundedREntry g ν wbar c kPair t 1 + (roundedRList g ν wbar c kPair t).tail.sum := by
  let N := max 1 (max (Nat.ceil kPair.1) (Nat.ceil kPair.2))
  have hN : N = (N - 1) + 1 := (Nat.sub_add_cancel (le_max_left 1 _)).symm
  obtain ⟨tl, htl⟩ :=
    list_map_range_succ_cons (fun idx => roundedREntry g ν wbar c kPair t (idx + 1)) (N - 1)
  have hL :
      roundedRList g ν wbar c kPair t = roundedREntry g ν wbar c kPair t 1 :: tl := by
    rw [roundedRList]
    change (List.range N).map (fun idx => roundedREntry g ν wbar c kPair t (idx + 1)) = _
    rw [hN]
    exact htl
  rw [hL]
  simp

private lemma thirtytwo_mul_roundedPhi_nat {l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
    32 * roundedPhi l ((m : ℝ) / 32) = ((min 32 (m - 32 * (l - 1)) : ℕ) : ℝ) := by
  have hl0 : l ≠ 0 := by omega
  rw [roundedPhi, if_neg hl0]
  have hcast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
    rw [Nat.cast_sub hl]; norm_num
  rcases le_or_gt m (32 * (l - 1)) with h1 | h1
  · have hm : m - 32 * (l - 1) = 0 := Nat.sub_eq_zero_of_le h1
    have h1r : (m : ℝ) ≤ 32 * ((l : ℝ) - 1) := by
      rw [← hcast]; exact_mod_cast h1
    have hneg : (m : ℝ) / 32 - (l : ℝ) + 1 ≤ 0 := by linarith
    simp [hm, max_eq_right hneg]
  · rcases le_or_gt (m - 32 * (l - 1)) 32 with h2 | h2
    · have hmin : min 32 (m - 32 * (l - 1)) = m - 32 * (l - 1) := min_eq_right h2
      rw [hmin, Nat.cast_sub (le_of_lt h1)]
      have h1r : 32 * ((l : ℝ) - 1) < (m : ℝ) := by
        rw [← hcast]; exact_mod_cast h1
      have h2r : (m : ℝ) - 32 * ((l : ℝ) - 1) ≤ 32 := by
        rw [← hcast]
        have h2n : (m : ℝ) ≤ ((32 * (l - 1) + 32 : ℕ) : ℝ) := by
          exact_mod_cast (show m ≤ 32 * (l - 1) + 32 by omega)
        push_cast at h2n; linarith
      have hpos : 0 ≤ (m : ℝ) / 32 - (l : ℝ) + 1 := by linarith
      have hle1 : (m : ℝ) / 32 - (l : ℝ) + 1 ≤ 1 := by linarith
      rw [max_eq_left hpos, min_eq_right hle1, Nat.cast_mul, hcast]
      norm_num; ring
    · have hmin : min 32 (m - 32 * (l - 1)) = 32 := min_eq_left (le_of_lt h2)
      rw [hmin]
      have h2r : (32 : ℝ) < (m : ℝ) - 32 * ((l : ℝ) - 1) := by
        rw [← hcast]
        have h2n : ((32 * (l - 1) + 32 : ℕ) : ℝ) < (m : ℝ) := by
          exact_mod_cast (show 32 * (l - 1) + 32 < m by omega)
        push_cast at h2n; linarith
      have hpos : 0 ≤ (m : ℝ) / 32 - (l : ℝ) + 1 := by linarith
      have hge1 : 1 ≤ (m : ℝ) / 32 - (l : ℝ) + 1 := by linarith
      rw [max_eq_left hpos, min_eq_left hge1]
      norm_num

private lemma roundedRList_sum_eq (fam : WidthFamily) (j : Fin 4) (i k : ℕ) (T : ℝ)
    (hK : intWidthK fam j i k ≠ 0) :
    (roundedRList (ClmCIntWidths.familyG fam) (ClmCIntWidths.familyNu fam)
        (ClmCIntWidths.familyWbar fam) (ClmCIntWidths.caseOfFin j)
        ((i : ℝ) / 32, (k : ℝ) / 32) (T / encE)).sum =
      1 - T / encE := by
  set g := ClmCIntWidths.familyG fam
  set ν := ClmCIntWidths.familyNu fam
  set wbar := ClmCIntWidths.familyWbar fam
  set c := ClmCIntWidths.caseOfFin j
  set kp : ℝ × ℝ := ((i : ℝ) / 32, (k : ℝ) / 32)
  set t : ℝ := T / encE
  set N := max 1 (max (Nat.ceil kp.1) (Nat.ceil kp.2))
  have hN1 : kp.1 ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil kp.1) (by exact_mod_cast le_trans (le_max_left _ _) (le_max_right 1 _))
  have hN2 : kp.2 ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil kp.2) (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right 1 _))
  have hk10 : 0 ≤ kp.1 := by positivity
  have hk20 : 0 ≤ kp.2 := by positivity
  have hphi1 : ∑ idx ∈ Finset.range N, roundedPhi (idx + 1) kp.1 = kp.1 := sum_roundedPhi hk10 hN1
  have hphi2 : ∑ idx ∈ Finset.range N, roundedPhi (idx + 1) kp.2 = kp.2 := sum_roundedPhi hk20 hN2
  have hsum : (roundedRList g ν wbar c kp t).sum =
      roundedExcess g ν wbar c kp t +
        roundedH g ν wbar c kp t * (g * kp.1 + (1 - g) * kp.2) := by
    rw [roundedRList, list_sum_map_range]
    have hsplit : ∀ idx ∈ Finset.range N,
        roundedREntry g ν wbar c kp t (idx + 1) =
          (if idx = 0 then roundedExcess g ν wbar c kp t else 0) +
            roundedH g ν wbar c kp t *
              (g * roundedPhi (idx + 1) kp.1 + (1 - g) * roundedPhi (idx + 1) kp.2) := by
      intro idx _
      simp [roundedREntry]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have h0in : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hE : (∑ idx ∈ Finset.range N, if idx = 0 then roundedExcess g ν wbar c kp t else 0) =
        roundedExcess g ν wbar c kp t := by simp [h0in]
    rw [hE, ← Finset.mul_sum]
    have hlin : (∑ idx ∈ Finset.range N,
        (g * roundedPhi (idx + 1) kp.1 + (1 - g) * roundedPhi (idx + 1) kp.2)) =
        g * kp.1 + (1 - g) * kp.2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hphi1, hphi2]
    rw [hlin]
  rw [hsum]
  have hKr : (intWidthK fam j i k : ℝ) ≠ 0 := by exact_mod_cast hK
  have hHk : roundedH g ν wbar c kp t = intWidthHk fam j i k T :=
    (intWidthHk_eq_roundedH fam j i k T).symm
  cases fam <;> fin_cases j
  all_goals
    dsimp only [g, ν, wbar, c, kp, t] at hHk ⊢
    simp [roundedExcess, roundedV, roundedU, roundedJ0, roundedJ1,
      ClmCIntWidths.caseOfFin] at hHk ⊢
    rw [hHk]
    simp [intWidthHk, intWidthD0, intWidthK, WidthFamily.e, encE,
      ClmCIntWidths.familyG, ClmCIntWidths.familyNu, ClmCIntWidths.familyWbar] at hKr ⊢
    field_simp [hKr]
    ring

private lemma tail_width_is_int (fam : WidthFamily) (j : Fin 4) (i k : ℕ) (T : ℤ)
    {l : ℕ} (hl : 2 ≤ l) :
    ∃ z : ℤ,
      (encE : ℝ) * (intWidthK fam j i k : ℝ) *
          roundedREntry (ClmCIntWidths.familyG fam) (ClmCIntWidths.familyNu fam)
            (ClmCIntWidths.familyWbar fam) (ClmCIntWidths.caseOfFin j)
            ((i : ℝ) / 32, (k : ℝ) / 32) ((T : ℝ) / encE) l =
        (z : ℝ) := by
  by_cases hK : intWidthK fam j i k = 0
  · refine ⟨0, ?_⟩
    simp [hK]
  · have hl1 : l ≠ 1 := by omega
    have hl0 : l ≠ 0 := by omega
    have hge1 : 1 ≤ l := by omega
    refine ⟨intD0Z fam j T *
        ((fam.e : ℤ) * ((min 32 (i - 32 * (l - 1)) : ℕ) : ℤ) +
          ((100 - fam.e : ℕ) : ℤ) * ((min 32 (k - 32 * (l - 1)) : ℕ) : ℤ)), ?_⟩
    rw [roundedREntry, if_neg hl0, if_neg hl1, zero_add, ← intWidthHk_eq_roundedH, intWidthHk]
    have hD0 : intWidthD0 fam j (T : ℝ) = (intD0Z fam j T : ℝ) := intWidthD0_intCast fam j T
    have hphi1 := thirtytwo_mul_roundedPhi_nat hge1 i
    have hphi2 := thirtytwo_mul_roundedPhi_nat hge1 k
    have hg : ClmCIntWidths.familyG fam = (fam.e : ℝ) / 100 := by
      cases fam <;> simp [ClmCIntWidths.familyG, WidthFamily.e] <;> norm_num
    have h1g : 1 - ClmCIntWidths.familyG fam = ((100 - fam.e : ℕ) : ℝ) / 100 := by
      cases fam <;> simp [ClmCIntWidths.familyG, WidthFamily.e] <;> norm_num
    have hKr : (intWidthK fam j i k : ℝ) ≠ 0 := by exact_mod_cast hK
    have hEr : (encE : ℝ) ≠ 0 := by simp [encE]
    dsimp only
    rw [hD0, h1g, hg]
    calc
      (encE : ℝ) * (intWidthK fam j i k : ℝ) *
          ((3200 * (intD0Z fam j T : ℝ) / ((encE : ℝ) * (intWidthK fam j i k : ℝ))) *
            (((fam.e : ℝ) / 100) * roundedPhi l ((i : ℝ) / 32) +
              (((100 - fam.e : ℕ) : ℝ) / 100) * roundedPhi l ((k : ℝ) / 32)))
        = (intD0Z fam j T : ℝ) *
            ((fam.e : ℝ) * (32 * roundedPhi l ((i : ℝ) / 32)) +
              ((100 - fam.e : ℕ) : ℝ) * (32 * roundedPhi l ((k : ℝ) / 32))) := by
          field_simp [hKr, hEr]; ring
      _ = (intD0Z fam j T : ℝ) *
            ((fam.e : ℝ) * ((min 32 (i - 32 * (l - 1)) : ℕ) : ℝ) +
              ((100 - fam.e : ℕ) : ℝ) * ((min 32 (k - 32 * (l - 1)) : ℕ) : ℝ)) := by
          rw [hphi1, hphi2]
      _ = _ := by push_cast; ring

private lemma head_width_is_int (fam : WidthFamily) (j : Fin 4) (i k : ℕ) (T : ℤ)
    (hK : intWidthK fam j i k ≠ 0) :
    ∃ z : ℤ,
      (encE : ℝ) * (intWidthK fam j i k : ℝ) *
          roundedREntry (ClmCIntWidths.familyG fam) (ClmCIntWidths.familyNu fam)
            (ClmCIntWidths.familyWbar fam) (ClmCIntWidths.caseOfFin j)
            ((i : ℝ) / 32, (k : ℝ) / 32) ((T : ℝ) / encE) 1 =
        (z : ℝ) := by
  set kp : ℝ × ℝ := ((i : ℝ) / 32, (k : ℝ) / 32)
  set N := max 1 (max (Nat.ceil kp.1) (Nat.ceil kp.2))
  set f := roundedREntry (ClmCIntWidths.familyG fam) (ClmCIntWidths.familyNu fam)
    (ClmCIntWidths.familyWbar fam) (ClmCIntWidths.caseOfFin j) kp ((T : ℝ) / encE)
  have hsum := roundedRList_sum_eq fam j i k (T : ℝ) hK
  have hNge1 : 1 ≤ N := le_max_left _ _
  have hN : N - 1 + 1 = N := Nat.sub_add_cancel hNge1
  have hsplit : (roundedRList (ClmCIntWidths.familyG fam) (ClmCIntWidths.familyNu fam)
      (ClmCIntWidths.familyWbar fam) (ClmCIntWidths.caseOfFin j)
      kp ((T : ℝ) / encE)).sum =
      f 1 + ∑ idx ∈ Finset.range (N - 1), f (idx + 2) := by
    rw [roundedRList, list_sum_map_range]
    have hEq : ∑ idx ∈ Finset.range N, roundedREntry (ClmCIntWidths.familyG fam)
        (ClmCIntWidths.familyNu fam) (ClmCIntWidths.familyWbar fam)
        (ClmCIntWidths.caseOfFin j) ((i : ℝ) / 32, (k : ℝ) / 32) ((T : ℝ) / encE) (idx + 1) =
        ∑ idx ∈ Finset.range N, f (idx + 1) := rfl
    rw [hEq]
    conv_lhs => rw [← hN, Finset.sum_range_succ' (fun idx => f (idx + 1)) (N - 1), add_comm]
  have hf1 : f 1 = 1 - (T : ℝ) / encE - ∑ idx ∈ Finset.range (N - 1), f (idx + 2) := by
    linarith
  have hEr : (encE : ℝ) ≠ 0 := by simp [encE]
  have hrem : (encE : ℝ) * (intWidthK fam j i k : ℝ) * f 1 =
      (((encE : ℤ) - T) * (intWidthK fam j i k : ℤ) : ℝ) -
        ∑ idx ∈ Finset.range (N - 1), (encE : ℝ) * (intWidthK fam j i k : ℝ) * f (idx + 2) := by
    rw [hf1, mul_sub, ← Finset.mul_sum]
    congr 1
    push_cast
    field_simp [hEr]
  choose g hg using fun idx : ℕ => tail_width_is_int fam j i k T (l := idx + 2) (by omega)
  refine ⟨((encE : ℤ) - T) * (intWidthK fam j i k : ℤ) - ∑ idx ∈ Finset.range (N - 1), g idx, ?_⟩
  rw [hrem]
  have hsum_int :
      (∑ idx ∈ Finset.range (N - 1), (encE : ℝ) * (intWidthK fam j i k : ℝ) * f (idx + 2)) =
        ((∑ idx ∈ Finset.range (N - 1), g idx : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl (fun idx _ => hg idx)
  rw [hsum_int]
  push_cast
  ring

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_c_int_widths (h_lem_8_1 : S_lem_8_1) : S_clm_c_int_widths := by
  intro fam j i k t hKpos
  dsimp only
  have hK : intWidthK fam j i k ≠ 0 := Nat.ne_of_gt hKpos
  have hE : (encE : ℝ) ≠ 0 := by simp [encE]
  have hKr : (intWidthK fam j i k : ℝ) ≠ 0 := by exact_mod_cast hK
  have hEKr : (encE : ℝ) * (intWidthK fam j i k : ℝ) ≠ 0 := mul_ne_zero hE hKr
  refine ⟨?_, ?_⟩
  · rw [intWidthHk_eq_roundedH fam j i k ((encE : ℝ) * t), mul_div_cancel_left₀ t hE]
  · intro T hT
    have ht : t = (T : ℝ) / (encE : ℝ) := by
      rw [← hT, mul_div_cancel_left₀ t hE]
    have hEntry :
        ∀ l : ℕ, 1 ≤ l →
          ∃ m : ℤ,
            roundedREntry (ClmCIntWidths.familyG fam) (ClmCIntWidths.familyNu fam)
                (ClmCIntWidths.familyWbar fam) (ClmCIntWidths.caseOfFin j)
                ((i : ℝ) / 32, (k : ℝ) / 32) t l =
              (m : ℝ) / ((encE : ℝ) * (intWidthK fam j i k : ℝ)) := by
      intro l hl
      rw [ht]
      by_cases hl1 : l = 1
      · subst hl1
        obtain ⟨z, hz⟩ := head_width_is_int fam j i k T hK
        refine ⟨z, ?_⟩
        exact (eq_div_iff hEKr).mpr (by rw [mul_comm, hz])
      · have hl2 : 2 ≤ l := by omega
        obtain ⟨z, hz⟩ := tail_width_is_int fam j i k T hl2
        refine ⟨z, ?_⟩
        exact (eq_div_iff hEKr).mpr (by rw [mul_comm, hz])
    refine ⟨hEntry, ?_, ?_⟩
    · intro w hw
      simp only [roundedRList, List.mem_map, List.mem_range] at hw
      rcases hw with ⟨idx, _, rfl⟩
      exact hEntry (idx + 1) (by omega)
    · rw [ht]
      have hLsum :=
        roundedRList_cons_tail (ClmCIntWidths.familyG fam) (ClmCIntWidths.familyNu fam)
          (ClmCIntWidths.familyWbar fam) (ClmCIntWidths.caseOfFin j)
          ((i : ℝ) / 32, (k : ℝ) / 32) ((T : ℝ) / encE)
      have hTotal := roundedRList_sum_eq fam j i k (T : ℝ) hK
      linarith

end UL
