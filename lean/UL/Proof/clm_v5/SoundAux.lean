import UL.Proof.clm_v5.SoundCore
set_option autoImplicit false

/-!
# From `CoreConclusion` of the auxiliary-list law to `auxSegPasses`

For an auxiliary-list row `seg` (of `bank.txt` or `small.txt`), the law `auxLawQ small seg` built
by `Record::check` has exactly the rounded auxiliary list `r^k(t)` of Section 8.4 as its rival
list at every `t` (`listAt_auxLawQ`), its chord price is `p_k(t)`, its fee is `f_k` and its
smoothing parameter is `η(t₁)`.  Hence `CoreConclusion γ₀ (auxLawQ small seg)` gives the
allowance inequality (23) at `γ₀ = 0.60001`, hence at `γ = 0.6`.
-/

namespace UL.Proof_clm_v5

open UL

/-! ## Parsing -/

theorem parseLine_spec {line : String} {seg : ClmV5.AuxSeg}
    (h : ClmV5.parseLine line = some seg) :
    seg.t0Num < seg.t1Num ∧ seg.t1Num ≤ 66000000 := by
  unfold ClmV5.parseLine at h
  split at h
  · split at h
    · split_ifs at h with hc
      · cases h
        exact ⟨hc.2.2.1, hc.2.2.2⟩
    · cases h
  · cases h

/-! ## Smoothing parameter -/

theorem etaOfHi_cast (q : ℚ) : ((etaOfHi q : ℚ) : ℝ) = sec7Eta (q : ℝ) := by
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

/-! ## The law side -/

def caseIdx : RoundedCase → ℕ
  | .case0 => 0 | .case1 => 1 | .case2 => 2 | .case3 => 3

noncomputable def auxScalarR (small : Bool) (j : ℕ) (t : ℝ) : ℝ :=
  if j = 3 then 1 - t
  else if small then 87 - (if j = 2 then 0 else 100) * t
  else 95 - (if j = 0 then 123 else if j = 1 then 100 else 0) * t

theorem auxScalar_cast (small : Bool) (j : ℕ) (q : ℚ) :
    ((auxScalar small j q : ℚ) : ℝ) = auxScalarR small j (q : ℝ) := by
  unfold auxScalar auxScalarR
  split_ifs <;> push_cast <;> ring

theorem auxScalarR_affine (small : Bool) (j : ℕ) (x : ℝ) :
    auxScalarR small j x = auxScalarR small j 0 + (auxScalarR small j 1 - auxScalarR small j 0) * x := by
  unfold auxScalarR
  split_ifs <;> ring

/-- The non-leading widths of the auxiliary law. -/
def auxTail (small : Bool) (seg : ClmV5.AuxSeg) : List (ℚ × ℚ) :=
  auxTailWidths small (caseIdx seg.case) seg.k0Num seg.k1Num (auxLawQ small seg).lo
    (auxLawQ small seg).hi

theorem auxLawQ_widths (small : Bool) (seg : ClmV5.AuxSeg) :
    (auxLawQ small seg).widths =
      ((1 - (auxLawQ small seg).lo) - ((auxTail small seg).map Prod.fst).sum,
        (1 - (auxLawQ small seg).hi) - ((auxTail small seg).map Prod.snd).sum) ::
        auxTail small seg := by
  rcases seg with ⟨_, c, _, _, _, _, _, _, _, _⟩
  cases c <;> rfl

theorem filter_range_eq (i : ℕ) :
    (List.range (i / 32 + 1)).filter (fun s => 1 ≤ s ∧ 32 * s < i) =
      List.range' 1 ((i - 1) / 32) := by
  have h1 : ((List.range (i / 32 + 1)).filter (fun s => 1 ≤ s ∧ 32 * s < i)).Pairwise (· < ·) :=
    (List.pairwise_lt_range).filter _
  have h2 : (List.range' 1 ((i - 1) / 32)).Pairwise (· < ·) := List.pairwise_lt_range'
  have hperm := (List.perm_ext_iff_of_nodup h1.nodup h2.nodup).2 (fun a => by
    simp only [List.mem_filter, List.mem_range, List.mem_range'_1, decide_eq_true_eq]
    omega)
  exact hperm.eq_of_pairwise (fun a b _ _ h h' => le_antisymm h h') (h1.imp le_of_lt)
    (h2.imp le_of_lt)

/-- The `s`-th non-leading width pair. -/
def auxTailEntry (small : Bool) (seg : ClmV5.AuxSeg) (s : ℕ) : ℚ × ℚ :=
  ((auxMult small seg.k0Num seg.k1Num (32 * s) : ℚ) *
      auxScalar small (caseIdx seg.case) (auxLawQ small seg).lo /
      (auxK small (caseIdx seg.case) seg.k0Num seg.k1Num : ℚ),
    (auxMult small seg.k0Num seg.k1Num (32 * s) : ℚ) *
      auxScalar small (caseIdx seg.case) (auxLawQ small seg).hi /
      (auxK small (caseIdx seg.case) seg.k0Num seg.k1Num : ℚ))

theorem auxTail_eq (small : Bool) (seg : ClmV5.AuxSeg) :
    auxTail small seg = (List.range' 1 ((seg.k0Num - 1) / 32)).map (auxTailEntry small seg) := by
  unfold auxTail auxTailWidths
  rw [filter_range_eq]
  rfl

/-! ## Affine interpolation -/

theorem interp_affine (L : LawQ) (hlh : (L.lo : ℝ) < L.hi) (w : ℚ × ℚ) (F : ℝ → ℝ) (a b : ℝ)
    (hF : ∀ x, F x = a + b * x) (h1 : (w.1 : ℝ) = F L.lo) (h2 : (w.2 : ℝ) = F L.hi) (t : ℝ) :
    L.interp w t = F t := by
  have hne : (L.hi : ℝ) - L.lo ≠ 0 := sub_ne_zero.2 (ne_of_gt hlh)
  unfold LawQ.interp
  rw [h1, h2, hF, hF, hF]
  field_simp
  ring

theorem interp_sub (L : LawQ) (a b x y : ℚ) (t : ℝ) :
    L.interp (a - x, b - y) t = L.interp (a, b) t - L.interp (x, y) t := by
  unfold LawQ.interp; push_cast; ring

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

theorem listAt_auxLawQ_form (small : Bool) (seg : ClmV5.AuxSeg)
    (hlh : ((auxLawQ small seg).lo : ℝ) < (auxLawQ small seg).hi) (t : ℝ) :
    (auxLawQ small seg).listAt t =
      ((1 - t) - ((List.range' 1 ((seg.k0Num - 1) / 32)).map
          (fun s => (auxLawQ small seg).interp (auxTailEntry small seg s) t)).sum) ::
        (List.range' 1 ((seg.k0Num - 1) / 32)).map
          (fun s => (auxLawQ small seg).interp (auxTailEntry small seg s) t) := by
  unfold LawQ.listAt
  rw [auxLawQ_widths, List.map_cons, interp_sub, interp_sum, interp_one_sub _ hlh, auxTail_eq,
    List.map_map]
  rfl

theorem interp_auxTailEntry (small : Bool) (seg : ClmV5.AuxSeg)
    (hlh : ((auxLawQ small seg).lo : ℝ) < (auxLawQ small seg).hi) (s : ℕ) (t : ℝ) :
    (auxLawQ small seg).interp (auxTailEntry small seg s) t =
      (auxMult small seg.k0Num seg.k1Num (32 * s) : ℝ) * auxScalarR small (caseIdx seg.case) t /
        (auxK small (caseIdx seg.case) seg.k0Num seg.k1Num : ℝ) := by
  set M : ℝ := (auxMult small seg.k0Num seg.k1Num (32 * s) : ℝ)
  set K : ℝ := (auxK small (caseIdx seg.case) seg.k0Num seg.k1Num : ℝ)
  set A := auxScalarR small (caseIdx seg.case)
  apply interp_affine _ hlh _ (fun x => M * A x / K) (M * A 0 / K) (M * (A 1 - A 0) / K)
  · intro x
    show M * A x / K = _
    rw [show A x = A 0 + (A 1 - A 0) * x from auxScalarR_affine _ _ x]
    ring
  · simp only [auxTailEntry]; push_cast; rw [auxScalar_cast]
  · simp only [auxTailEntry]; push_cast; rw [auxScalar_cast]

/-! ## The rounded side -/

/-- The moving-threshold triple of the `small` (resp. `bank`) family. -/
noncomputable def trOf (small : Bool) : LayerTriple := if small then smallTriple else bankTriple

theorem roundedH_aux (small : Bool) (seg : ClmV5.AuxSeg) (hrow : AuxRowOK seg) (t : ℝ) :
    roundedH (trOf small).g (trOf small).ν (trOf small).wbar seg.case (ClmV5.segK seg) t =
      3200 * auxScalarR small (caseIdx seg.case) t /
        (auxK small (caseIdx seg.case) seg.k0Num seg.k1Num : ℝ) := by
  obtain ⟨h1, -, -, -, -⟩ := hrow
  rcases seg with ⟨_, c, i, k, _, _, _, _, _, _⟩
  simp only at h1 ⊢
  have hi : (32 : ℝ) ≤ i := by exact_mod_cast h1
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  cases small <;> cases c <;>
    simp [roundedH, roundedDStar, roundedUk, ClmV5.segK, auxK, auxScalarR, caseIdx, trOf, smallTriple,
      bankTriple, ClmV5.countScale] <;>
    rw [div_eq_div_iff (by positivity) (by positivity)] <;> ring


theorem roundedPhi_succ (a s : ℕ) :
    roundedPhi (s + 1) ((a : ℝ) / 32) = ((min 32 (a - 32 * s) : ℕ) : ℝ) / 32 := by
  unfold roundedPhi
  rw [if_neg (Nat.succ_ne_zero s)]
  push_cast
  have e : (a : ℝ) / 32 - ((s : ℝ) + 1) + 1 = ((a : ℝ) - 32 * s) / 32 := by ring
  rw [e]
  rcases le_total a (32 * s) with h | h
  · rw [Nat.sub_eq_zero_of_le h]
    have : (a : ℝ) ≤ 32 * s := by exact_mod_cast h
    rw [max_eq_right (by linarith)]
    simp
  · rw [Nat.cast_sub h]
    push_cast
    have : 32 * (s : ℝ) ≤ a := by exact_mod_cast h
    rw [max_eq_left (by linarith)]
    rcases le_total ((a : ℝ) - 32 * s) 32 with h' | h'
    · rw [min_eq_right (by linarith), min_eq_right h']
    · rw [min_eq_left (by linarith), min_eq_left h']; norm_num

theorem sum_roundedPhi (y : ℝ) (hy : 0 ≤ y) (N : ℕ) :
    ((List.range N).map (fun idx => roundedPhi (idx + 1) y)).sum = min y N := by
  induction N with
  | zero => simp [hy]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    unfold roundedPhi
    rw [if_neg (Nat.succ_ne_zero n)]
    push_cast
    have e : y - ((n : ℝ) + 1) + 1 = y - n := by ring
    rw [e]
    rcases le_total y n with h | h
    · have h1 : max (y - n) 0 = 0 := max_eq_right (by linarith)
      have h2 : min y ((n : ℝ) + 1) = y := min_eq_left (by linarith)
      rw [min_eq_left h, h1, h2]; simp
    · have h1 : max (y - n) 0 = y - n := max_eq_left (by linarith)
      rw [min_eq_right h, h1]
      rcases le_total y (n + 1) with h' | h'
      · have h3 : min (1 : ℝ) (y - n) = y - n := min_eq_right (by linarith)
        rw [min_eq_left h', h3]; ring
      · have h3 : min (1 : ℝ) (y - n) = 1 := min_eq_left (by linarith)
        rw [min_eq_right h', h3]

theorem sum_roundedREntry (g ν wbar : ℝ) (c : RoundedCase) (k : ℝ × ℝ) (t : ℝ) (N : ℕ) :
    ((List.range (N + 1)).map (fun idx => roundedREntry g ν wbar c k t (idx + 1))).sum =
      roundedExcess g ν wbar c k t + roundedH g ν wbar c k t *
        (g * ((List.range (N + 1)).map (fun idx => roundedPhi (idx + 1) k.1)).sum +
          (1 - g) * ((List.range (N + 1)).map (fun idx => roundedPhi (idx + 1) k.2)).sum) := by
  induction N with
  | zero => simp [roundedREntry]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    unfold roundedREntry
    rw [if_neg (Nat.succ_ne_zero _), if_neg (by omega)]
    ring

/-- Denominator of `H_k` in case `c`. -/
def roundedHDen (g ν : ℝ) (c : RoundedCase) (k : ℝ × ℝ) : ℝ :=
  match c with
  | .case0 => roundedUk g ν k
  | .case1 => roundedUk g ν k + ν * g
  | .case2 => roundedUk g ν k + 1 + ν * g
  | .case3 => g * k.1 + (1 - g) * k.2

theorem roundedExcess_add (g ν wbar : ℝ) (c : RoundedCase) (k : ℝ × ℝ) (t : ℝ)
    (hd : roundedHDen g ν c k ≠ 0) :
    roundedExcess g ν wbar c k t + roundedH g ν wbar c k t * (g * k.1 + (1 - g) * k.2) =
      1 - t := by
  cases c
  · have hH : roundedH g ν wbar .case0 k t * roundedUk g ν k =
        roundedDStar ν wbar - (1 + ν) * t := div_mul_cancel₀ _ hd
    simp only [roundedExcess, roundedV, roundedU, roundedJ0, roundedJ1, roundedDStar,
      roundedUk] at hH ⊢
    linear_combination hH
  · have hH : roundedH g ν wbar .case1 k t * (roundedUk g ν k + ν * g) =
        roundedDStar ν wbar - t := div_mul_cancel₀ _ hd
    simp only [roundedExcess, roundedV, roundedU, roundedJ0, roundedJ1, roundedDStar,
      roundedUk] at hH ⊢
    linear_combination hH
  · have hH : roundedH g ν wbar .case2 k t * (roundedUk g ν k + 1 + ν * g) =
        roundedDStar ν wbar := div_mul_cancel₀ _ hd
    simp only [roundedExcess, roundedV, roundedU, roundedJ0, roundedJ1, roundedDStar,
      roundedUk] at hH ⊢
    linear_combination hH
  · have hH : roundedH g ν wbar .case3 k t * (g * k.1 + (1 - g) * k.2) = 1 - t :=
      div_mul_cancel₀ _ hd
    simp only [roundedExcess] at hH ⊢
    linear_combination hH

/-! ## The rounded list `r^k(t)` -/

/-- The rounded auxiliary list `r^k(t)` of the row. -/
noncomputable def rlist (small : Bool) (seg : ClmV5.AuxSeg) (t : ℝ) : List ℝ :=
  roundedRList (trOf small).g (trOf small).ν (trOf small).wbar seg.case (ClmV5.segK seg) t

theorem segK_eq (seg : ClmV5.AuxSeg) :
    ClmV5.segK seg = ((seg.k0Num : ℝ) / 32, (seg.k1Num : ℝ) / 32) := by
  simp [ClmV5.segK, ClmV5.countScale]

theorem ceil_div32 (i : ℕ) (hi : 1 ≤ i) : ⌈(i : ℝ) / 32⌉₊ = (i - 1) / 32 + 1 := by
  rw [Nat.ceil_eq_iff (by omega)]
  simp only [Nat.add_sub_cancel]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    have h : (i - 1) / 32 * 32 < i := by omega
    exact_mod_cast h
  · rw [div_le_iff₀ (by norm_num)]
    have h : i ≤ ((i - 1) / 32 + 1) * 32 := by omega
    exact_mod_cast h

theorem rlist_len (seg : ClmV5.AuxSeg) (hrow : AuxRowOK seg) :
    max 1 (max ⌈(ClmV5.segK seg).1⌉₊ ⌈(ClmV5.segK seg).2⌉₊) = (seg.k0Num - 1) / 32 + 1 := by
  obtain ⟨h1, -, h3, -, -⟩ := hrow
  rw [segK_eq]
  simp only
  have hc := ceil_div32 seg.k0Num (by omega)
  have hle : ⌈(seg.k1Num : ℝ) / 32⌉₊ ≤ ⌈(seg.k0Num : ℝ) / 32⌉₊ := by
    apply Nat.ceil_mono
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast h3
  rw [max_eq_left hle, hc]
  omega

theorem rlist_eq (small : Bool) (seg : ClmV5.AuxSeg) (hrow : AuxRowOK seg) (t : ℝ) :
    rlist small seg t = (List.range ((seg.k0Num - 1) / 32 + 1)).map (fun idx =>
      roundedREntry (trOf small).g (trOf small).ν (trOf small).wbar seg.case (ClmV5.segK seg) t
        (idx + 1)) := by
  unfold rlist roundedRList
  rw [rlist_len seg hrow]

theorem rlist_cons (small : Bool) (seg : ClmV5.AuxSeg) (hrow : AuxRowOK seg) (t : ℝ) :
    rlist small seg t =
      roundedREntry (trOf small).g (trOf small).ν (trOf small).wbar seg.case (ClmV5.segK seg) t 1 ::
        (List.range' 1 ((seg.k0Num - 1) / 32)).map (fun s =>
          roundedREntry (trOf small).g (trOf small).ν (trOf small).wbar seg.case
            (ClmV5.segK seg) t (s + 1)) := by
  rw [rlist_eq small seg hrow, List.range_succ_eq_map, List.map_cons, List.map_map,
    List.range'_eq_map_range, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply, Nat.succ_eq_add_one]
  rw [Nat.add_comm 1 a]

theorem auxK_pos (small : Bool) (j : ℕ) (i k : ℕ) (hi : 32 ≤ i) : 0 < auxK small j i k := by
  unfold auxK
  split_ifs <;> omega

theorem roundedREntry_tail (small : Bool) (seg : ClmV5.AuxSeg) (hrow : AuxRowOK seg) (t : ℝ)
    (s : ℕ) (hs : 1 ≤ s) :
    roundedREntry (trOf small).g (trOf small).ν (trOf small).wbar seg.case (ClmV5.segK seg) t
        (s + 1) =
      (auxMult small seg.k0Num seg.k1Num (32 * s) : ℝ) * auxScalarR small (caseIdx seg.case) t /
        (auxK small (caseIdx seg.case) seg.k0Num seg.k1Num : ℝ) := by
  have hK : (auxK small (caseIdx seg.case) seg.k0Num seg.k1Num : ℝ) ≠ 0 := by
    have := auxK_pos small (caseIdx seg.case) seg.k0Num seg.k1Num hrow.1
    positivity
  unfold roundedREntry
  rw [if_neg (by omega), if_neg (by omega), zero_add, roundedH_aux small seg hrow, segK_eq]
  simp only
  rw [roundedPhi_succ, roundedPhi_succ]
  unfold auxMult
  cases small <;> simp [trOf, smallTriple, bankTriple] <;> field_simp <;> ring

theorem roundedHDen_ne (small : Bool) (seg : ClmV5.AuxSeg) (hrow : AuxRowOK seg) :
    roundedHDen (trOf small).g (trOf small).ν seg.case (ClmV5.segK seg) ≠ 0 := by
  rw [segK_eq]
  obtain ⟨h1, -, -, -, -⟩ := hrow
  rcases seg with ⟨_, c, i, k, _, _, _, _, _, _⟩
  simp only at h1 ⊢
  have hi : (32 : ℝ) ≤ i := by exact_mod_cast h1
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  apply ne_of_gt
  cases small <;> cases c <;>
    simp only [roundedHDen, roundedUk, trOf, smallTriple, bankTriple, Bool.false_eq_true,
      if_true, if_false] <;> linarith

theorem rlist_sum (small : Bool) (seg : ClmV5.AuxSeg) (hrow : AuxRowOK seg) (t : ℝ) :
    (rlist small seg t).sum = 1 - t := by
  have hk := segK_eq seg
  have h1 : (0 : ℝ) ≤ (ClmV5.segK seg).1 := by rw [hk]; positivity
  have h2 : (0 : ℝ) ≤ (ClmV5.segK seg).2 := by rw [hk]; positivity
  have hq : (seg.k0Num : ℝ) ≤ (((seg.k0Num - 1) / 32 + 1 : ℕ) : ℝ) * 32 := by
    have : seg.k0Num ≤ ((seg.k0Num - 1) / 32 + 1) * 32 := by omega
    exact_mod_cast this
  have hk10 : (seg.k1Num : ℝ) ≤ seg.k0Num := by exact_mod_cast hrow.2.2.1
  have h1' : (ClmV5.segK seg).1 ≤ (((seg.k0Num - 1) / 32 + 1 : ℕ) : ℝ) := by
    rw [hk]; simp only; rw [div_le_iff₀ (by norm_num)]; exact hq
  have h2' : (ClmV5.segK seg).2 ≤ (((seg.k0Num - 1) / 32 + 1 : ℕ) : ℝ) := by
    rw [hk]; simp only; rw [div_le_iff₀ (by norm_num)]; linarith
  rw [rlist_eq small seg hrow, sum_roundedREntry, sum_roundedPhi _ h1, sum_roundedPhi _ h2,
    min_eq_left h1', min_eq_left h2']
  exact roundedExcess_add _ _ _ _ _ _ (roundedHDen_ne small seg hrow)

/-! ## The law's list is the rounded list -/

theorem listAt_auxLawQ (small : Bool) (seg : ClmV5.AuxSeg) (hrow : AuxRowOK seg)
    (hlh : ((auxLawQ small seg).lo : ℝ) < (auxLawQ small seg).hi) (t : ℝ) :
    (auxLawQ small seg).listAt t = rlist small seg t := by
  have hsum := rlist_sum small seg hrow t
  rw [listAt_auxLawQ_form small seg hlh]
  rw [rlist_cons small seg hrow] at hsum ⊢
  have htail : (List.range' 1 ((seg.k0Num - 1) / 32)).map
      (fun s => (auxLawQ small seg).interp (auxTailEntry small seg s) t) =
      (List.range' 1 ((seg.k0Num - 1) / 32)).map (fun s =>
          roundedREntry (trOf small).g (trOf small).ν (trOf small).wbar seg.case
            (ClmV5.segK seg) t (s + 1)) := by
    apply List.map_congr_left
    intro s hs
    rw [List.mem_range'_1] at hs
    rw [interp_auxTailEntry small seg hlh, roundedREntry_tail small seg hrow t s hs.1]
  rw [htail]
  rw [List.sum_cons] at hsum
  congr 1
  linarith

/-! ## Profiles, price, fee and smoothing parameter -/

theorem lawProfile_castLE (L : LawQ) (m : ℕ) (h : L.n ≤ m) (t : ℝ) :
    lawProfile L m (Fin.castLE h) t = rivalProfile t (L.listAt t) m := by
  funext v
  cases v with
  | none => rfl
  | some v =>
    simp only [lawProfile, rivalProfile]
    by_cases hv : v.1 < L.n
    · have hlen : v.1 < (L.listAt t).length := by simpa [LawQ.listAt, LawQ.n] using hv
      rw [List.getD_eq_getElem _ _ hlen]
      rw [Finset.sum_eq_single (⟨v.1, hv⟩ : Fin L.n)]
      · rw [if_pos (Fin.ext (by simp))]
        simp [LawQ.listAt, LawQ.widthAt]
      · intro b _ hb
        rw [if_neg]
        intro hbv
        apply hb
        apply Fin.ext
        have := congrArg Fin.val hbv
        simpa using this
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · have hlen : (L.listAt t).length ≤ v.1 := by
        simp only [LawQ.listAt, List.length_map]; exact Nat.le_of_not_lt hv
      rw [List.getD_eq_default _ _ hlen]
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      intro hj
      apply hv
      rw [← hj]
      exact j.2

theorem auxLawQ_lo (small : Bool) (seg : ClmV5.AuxSeg) :
    (auxLawQ small seg).lo = (seg.t0Num : ℚ) / EQ := rfl

theorem auxLawQ_hi (small : Bool) (seg : ClmV5.AuxSeg) :
    (auxLawQ small seg).hi = (seg.t1Num : ℚ) / EQ := rfl

theorem auxLawQ_p0 (small : Bool) (seg : ClmV5.AuxSeg) :
    (auxLawQ small seg).p0 = (seg.p0Num : ℚ) / PQ := rfl

theorem auxLawQ_p1 (small : Bool) (seg : ClmV5.AuxSeg) :
    (auxLawQ small seg).p1 = (seg.p1Num : ℚ) / PQ := rfl

theorem auxLawQ_fee (small : Bool) (seg : ClmV5.AuxSeg) :
    (auxLawQ small seg).fee = (seg.feeNum : ℚ) / EQ := rfl

theorem auxLawQ_eta (small : Bool) (seg : ClmV5.AuxSeg) :
    (auxLawQ small seg).eta = etaOfHi ((seg.t1Num : ℚ) / EQ) := rfl

theorem auxLawQ_lo_cast (small : Bool) (seg : ClmV5.AuxSeg) :
    (((auxLawQ small seg).lo : ℚ) : ℝ) = ClmV5.segT0 seg := by
  rw [auxLawQ_lo]; simp [ClmV5.segT0, EQ, ClmV5.spendScale]

theorem auxLawQ_hi_cast (small : Bool) (seg : ClmV5.AuxSeg) :
    (((auxLawQ small seg).hi : ℚ) : ℝ) = ClmV5.segT1 seg := by
  rw [auxLawQ_hi]; simp [ClmV5.segT1, EQ, ClmV5.spendScale]

theorem auxLawQ_price (small : Bool) (seg : ClmV5.AuxSeg)
    (hlh : ((auxLawQ small seg).lo : ℝ) < (auxLawQ small seg).hi) (t : ℝ) :
    (auxLawQ small seg).price t = ClmV5.segPriceAt seg t := by
  have hne : ((auxLawQ small seg).hi : ℝ) - (auxLawQ small seg).lo ≠ 0 :=
    sub_ne_zero.2 (ne_of_gt hlh)
  rw [auxLawQ_lo_cast, auxLawQ_hi_cast] at hne
  unfold LawQ.price LawQ.interp ClmV5.segPriceAt
  rw [auxLawQ_lo_cast, auxLawQ_hi_cast, auxLawQ_p0, auxLawQ_p1]
  have e0 : (((seg.p0Num : ℚ) / PQ : ℚ) : ℝ) = ClmV5.segP0 seg := by
    simp [ClmV5.segP0, PQ, ClmV5.priceScale]
  have e1 : (((seg.p1Num : ℚ) / PQ : ℚ) : ℝ) = ClmV5.segP1 seg := by
    simp [ClmV5.segP1, PQ, ClmV5.priceScale]
  simp only at e0 e1 ⊢
  rw [e0, e1]
  field_simp
  ring

theorem auxLawQ_fee_cast (small : Bool) (seg : ClmV5.AuxSeg) :
    (((auxLawQ small seg).fee : ℚ) : ℝ) = ClmV5.segAllowance seg := by
  rw [auxLawQ_fee]; simp [ClmV5.segAllowance, EQ, ClmV5.spendScale]

theorem auxLawQ_eta_cast (small : Bool) (seg : ClmV5.AuxSeg) :
    (((auxLawQ small seg).eta : ℚ) : ℝ) = ClmV5.segEta seg := by
  rw [auxLawQ_eta, etaOfHi_cast, ClmV5.segEta, ← auxLawQ_hi small seg, auxLawQ_hi_cast]

theorem interp_nonneg (L : LawQ) (w : ℚ × ℚ) (t : ℝ) (hlh : (L.lo : ℝ) < L.hi)
    (h0 : (L.lo : ℝ) ≤ t) (h1 : t ≤ L.hi) (hw1 : 0 ≤ w.1) (hw2 : 0 ≤ w.2) :
    0 ≤ L.interp w t := by
  unfold LawQ.interp
  have hd : 0 < (L.hi : ℝ) - L.lo := sub_pos.2 hlh
  set lam : ℝ := (t - L.lo) / ((L.hi : ℝ) - L.lo)
  have hl0 : 0 ≤ lam := div_nonneg (by linarith) hd.le
  have hl1 : lam ≤ 1 := by rw [div_le_one hd]; linarith
  have a1 : (0 : ℝ) ≤ w.1 := by exact_mod_cast hw1
  have a2 : (0 : ℝ) ≤ w.2 := by exact_mod_cast hw2
  nlinarith

/-! ## Main theorem -/

theorem auxSegPasses_of_core (small : Bool) (seg : ClmV5.AuxSeg) (line : String)
    (hparse : ClmV5.parseLine line = some seg) (hrow : AuxRowOK seg)
    (hW : (auxLawQ small seg).WellFormed)
    (hcore : CoreConclusion gammaChk (auxLawQ small seg)) :
    ClmV5.auxSegPasses (if small then smallTriple else bankTriple) seg := by
  have _hp := parseLine_spec hparse
  set L := auxLawQ small seg with hL
  have hlhQ : L.lo < L.hi := hW.2.1
  have hlh : (L.lo : ℝ) < L.hi := by exact_mod_cast hlhQ
  intro t ht htpos
  have hlo : (L.lo : ℝ) ≤ t := by rw [hL, auxLawQ_lo_cast]; exact ht.1
  have hhi : t ≤ (L.hi : ℝ) := by rw [hL, auxLawQ_hi_cast]; exact ht.2
  have hlist : L.listAt t = rlist small seg t := listAt_auxLawQ small seg hrow hlh t
  show AuxListTestPassesWithEta paperCostTable (ClmV5.segEta seg) t (ClmV5.segPriceAt seg t)
    (ClmV5.segAllowance seg) (rlist small seg t)
  rw [← hlist]
  intro m hm
  have hn : L.n ≤ m := by simpa [LawQ.listAt, LawQ.n] using hm
  have hc := hcore t hlo hhi htpos m (Fin.castLE hn) (Fin.castLE_injective hn)
  rw [lawProfile_castLE L m hn t, auxLawQ_price small seg hlh t, auxLawQ_fee_cast small seg,
    auxLawQ_eta_cast small seg] at hc
  have hb : 0 ≤ ClmV5.segPriceAt seg t := by
    rw [← auxLawQ_price small seg hlh t]
    obtain ⟨-, -, -, -, -, -, -, -, -, hp0, -, hp1, -⟩ := hW
    exact interp_nonneg L _ t hlh hlo hhi hp0 hp1
  exact meshTestPassesWithSurplusWithGamma_anti targetGamma_le_gammaChk paperCostTable _ _ _
    zero_le_one hb _ hc

end UL.Proof_clm_v5
