import UL.Stmt.clm_v4
import UL.Proof.clm_v4.SwarSound
set_option autoImplicit false

/-! Algebraic soundness of `roundedH/U/V/J/D/R`, `distConst`, `mkLoaded`,
`checkPricePair`, and `checkFeePair` for `clm_v4`. -/

namespace UL.Proof_clm_v4

open UL UL.ClmV4

def famP : Family → FamP
  | .bank => bankP
  | .small => smallP

lemma famP_triple (fam : Family) :
    fam.triple.g = ((famP fam).e : ℝ) / 100 ∧
    fam.triple.ν = ((famP fam).s : ℝ) / 100 ∧
    fam.triple.wbar = ((famP fam).c : ℝ) / 100 := by
  cases fam <;> simp [famP, bankP, smallP, Family.triple, bankTriple, smallTriple]

lemma famP_bounds (fam : Family) :
    0 < (famP fam).e ∧ (famP fam).e ≤ 30 ∧ (famP fam).s ≤ 23 ∧
    (famP fam).s < (famP fam).c ∧ (famP fam).c ≤ 28 := by
  cases fam <;> simp [famP, bankP, smallP]

lemma fam_triple_valid (fam : Family) : fam.triple.Valid := by
  cases fam <;>
    simp [Family.triple, bankTriple, smallTriple, LayerTriple.Valid] <;> norm_num

def caseOfNat : Nat → RoundedCase
  | 0 => .case0
  | 1 => .case1
  | 2 => .case2
  | _ => .case3

def natOfCase : RoundedCase → Nat
  | .case0 => 0
  | .case1 => 1
  | .case2 => 2
  | .case3 => 3

lemma caseOfNat_natOfCase (c : RoundedCase) : caseOfNat (natOfCase c) = c := by
  cases c <;> rfl

lemma natOfCase_caseOfNat {j : Nat} (hj : j < 4) : natOfCase (caseOfNat j) = j := by
  interval_cases j <;> rfl

lemma natOfCase_lt (c : RoundedCase) : natOfCase c < 4 := by
  cases c <;> simp [natOfCase]

lemma segRow_roundedCase_eq (r : SegRow) : r.roundedCase = caseOfNat r.j := by
  unfold SegRow.roundedCase caseOfNat; rfl

def RawCell.toCellRow (rc : RawCell) : CellRow :=
  ⟨rc.a, rc.b, rc.h, rc.c0, rc.c1, rc.h0, rc.h1, rc.u0, rc.u1⟩

/-! ### `kOf`, `d0Of`, `d1Of`, `dTau`, and `rounded*` formulas -/

lemma kOf_pos (fam : Family) (j i k : Nat) (hi : 1 ≤ i) : 0 < kOf (famP fam) j i k := by
  have hb := famP_bounds fam
  have he := hb.1
  unfold kOf
  simp only [nat_add_eq, nat_mul_eq, nat_sub_eq]
  split_ifs <;> positivity

lemma d_pos (fam : Family) {j : Nat} {t : ℝ} (hj : j < 4) (ht1 : t ≤ 66 / 100) :
    0 < (d0Of (famP fam) j : ℝ) - (d1Of (famP fam) j : ℝ) * t := by
  cases fam <;> interval_cases j <;>
    simp [famP, bankP, smallP, d0Of, d1Of] <;> linarith

lemma dTau_le (fam : Family) {j tau : Nat} (hj : j < 4) (htau : tau ≤ 132) :
    d1Of (famP fam) j * tau ≤ d0Of (famP fam) j * 200 := by
  cases fam <;> interval_cases j <;>
    simp [famP, bankP, smallP, d0Of, d1Of] <;> omega

lemma dTau_cast (fam : Family) {j tau : Nat} (hj : j < 4) (htau : tau ≤ 132) :
    (dTau (famP fam) j tau : ℝ) =
      200 * ((d0Of (famP fam) j : ℝ) - (d1Of (famP fam) j : ℝ) * ((tau : ℝ) / 200)) := by
  have hle := dTau_le fam hj htau
  unfold dTau
  change ((d0Of (famP fam) j * 200 - d1Of (famP fam) j * tau : Nat) : ℝ) = _
  rw [Nat.cast_sub hle]
  push_cast
  ring

lemma kOf_cast (fam : Family) (j i k : Nat) :
    (kOf (famP fam) j i k : ℝ) =
      let e : ℝ := (famP fam).e
      let s : ℝ := (famP fam).s
      if j = 3 then e * i + (100 - e) * k
      else if j = 0 then (100 + s) * e * i + 100 * (100 - e) * k
      else if j = 1 then (100 + s) * e * i + 100 * (100 - e) * k + s * e * 32
      else (100 + s) * e * i + 100 * (100 - e) * k + s * e * 32 + 320000 := by
  have he : (famP fam).e ≤ 100 := by have := (famP_bounds fam).2.1; omega
  unfold kOf
  simp only [Nat.beq_eq, decide_eq_true_eq, nat_add_eq, nat_mul_eq, nat_sub_eq]
  split_ifs <;> push_cast [Nat.cast_sub he] <;> ring

lemma roundedH_eq (fam : Family) {j i k : Nat} (hj : j < 4) (hi : 1 ≤ i) (t : ℝ) :
    roundedH fam.triple.g fam.triple.ν fam.triple.wbar (caseOfNat j)
      ((i : ℝ) / 32, (k : ℝ) / 32) t =
    3200 * ((d0Of (famP fam) j : ℝ) - (d1Of (famP fam) j : ℝ) * t) /
      (kOf (famP fam) j i k : ℝ) := by
  have hK : (kOf (famP fam) j i k : ℝ) ≠ 0 := by exact_mod_cast (kOf_pos fam j i k hi).ne'
  have hKc := kOf_cast fam j i k
  rcases famP_triple fam with ⟨hg, hν, hw⟩
  have hb := famP_bounds fam
  have hc : (famP fam).c ≤ 100 + (famP fam).s := by omega
  rw [hg, hν, hw]
  interval_cases j <;>
    simp only [caseOfNat, roundedH, roundedDStar, roundedUk, d0Of, d1Of,
      Nat.beq_eq, decide_eq_true_eq, nat_add_eq, nat_sub_eq] <;>
    simp only [↓reduceIte, Nat.reduceEqDiff] at hKc ⊢ <;>
    (try rw [Nat.cast_sub hc]) <;>
    push_cast <;>
    rw [hKc] at hK ⊢ <;>
    rw [div_eq_div_iff (fun hz => hK (by
      first | linear_combination 320000 * hz | linear_combination 3200 * hz)) hK] <;>
    ring

lemma roundedPhi_eq (m x : Nat) :
    roundedPhi (m + 1) ((x : ℝ) / 32) = (phiNat x m : ℝ) / 32 := by
  unfold roundedPhi phiNat
  rw [if_neg (Nat.succ_ne_zero m), nmin_eq]
  change min 1 (max ((x : ℝ) / 32 - ((m + 1 : Nat) : ℝ) + 1) 0) =
    ((min 32 (x - m * 32) : Nat) : ℝ) / 32
  rw [Nat.cast_add, Nat.cast_one]
  by_cases h1 : x ≤ m * 32
  · have h1r : (x : ℝ) ≤ (m : ℝ) * 32 := by exact_mod_cast h1
    rw [Nat.sub_eq_zero_of_le h1, Nat.min_eq_right (by omega)]
    have : (x : ℝ) / 32 - ((m : ℝ) + 1) + 1 ≤ 0 := by linarith
    rw [max_eq_right this, min_eq_right (by norm_num)]
    norm_num
  · by_cases h2 : x - m * 32 ≤ 32
    · have h1r : (m : ℝ) * 32 ≤ (x : ℝ) := by exact_mod_cast Nat.le_of_not_ge h1
      have h2r : (x : ℝ) - (m : ℝ) * 32 ≤ 32 := by
        have : x ≤ m * 32 + 32 := by omega
        have : (x : ℝ) ≤ (m : ℝ) * 32 + 32 := by exact_mod_cast this
        linarith
      rw [Nat.min_eq_right h2, Nat.cast_sub (Nat.le_of_not_ge h1)]
      push_cast
      have ha : 0 ≤ (x : ℝ) / 32 - ((m : ℝ) + 1) + 1 := by linarith
      have hb : (x : ℝ) / 32 - ((m : ℝ) + 1) + 1 ≤ 1 := by linarith
      rw [max_eq_left ha, min_eq_right hb]
      ring
    · have h2r : (m : ℝ) * 32 + 32 ≤ (x : ℝ) := by
        have : m * 32 + 32 ≤ x := by omega
        exact_mod_cast this
      rw [Nat.min_eq_left (by omega)]
      have ha : 0 ≤ (x : ℝ) / 32 - ((m : ℝ) + 1) + 1 := by linarith
      have hb : 1 ≤ (x : ℝ) / 32 - ((m : ℝ) + 1) + 1 := by linarith
      rw [max_eq_left ha, min_eq_left hb]
      norm_num

lemma roundedREntry_ge2 (fam : Family) {j i k m : Nat}
    (hj : j < 4) (hi : 1 ≤ i) (hm : 1 ≤ m) (t : ℝ) :
    roundedREntry fam.triple.g fam.triple.ν fam.triple.wbar (caseOfNat j)
      ((i : ℝ) / 32, (k : ℝ) / 32) t (m + 1) =
    ((d0Of (famP fam) j : ℝ) - (d1Of (famP fam) j : ℝ) * t) *
      (((famP fam).e * phiNat i m + (100 - (famP fam).e) * phiNat k m : Nat) : ℝ) /
      (kOf (famP fam) j i k : ℝ) := by
  have he : (famP fam).e ≤ 100 := by have := (famP_bounds fam).2.1; omega
  unfold roundedREntry
  rw [if_neg (Nat.succ_ne_zero m), if_neg (by omega : m + 1 ≠ 1), zero_add,
      roundedH_eq fam hj hi t, roundedPhi_eq m i, roundedPhi_eq m k, (famP_triple fam).1]
  push_cast [Nat.cast_sub he]
  ring

lemma roundedREntry_one (fam : Family) {j i k : Nat}
    (hj : j < 4) (hi : 1 ≤ i) (t : ℝ) :
    roundedREntry fam.triple.g fam.triple.ν fam.triple.wbar (caseOfNat j)
      ((i : ℝ) / 32, (k : ℝ) / 32) t 1 =
    (1 - t) -
      ((d0Of (famP fam) j : ℝ) - (d1Of (famP fam) j : ℝ) * t) *
        (wRest (famP fam) i k : ℝ) / (kOf (famP fam) j i k : ℝ) := by
  have hK : (kOf (famP fam) j i k : ℝ) ≠ 0 := by exact_mod_cast (kOf_pos fam j i k hi).ne'
  have hKc := kOf_cast fam j i k
  have he : (famP fam).e ≤ 100 := by have := (famP_bounds fam).2.1; omega
  have hc : (famP fam).c ≤ 100 + (famP fam).s := by have := famP_bounds fam; omega
  have hphi_i : (phiNat i 0 : ℝ) + ((i - 32 : Nat) : ℝ) = (i : ℝ) := by
    unfold phiNat; rw [nmin_eq]
    have : min 32 (i - 0 * 32) + (i - 32) = i := by omega
    exact_mod_cast this
  have hphi_k : (phiNat k 0 : ℝ) + ((k - 32 : Nat) : ℝ) = (k : ℝ) := by
    unfold phiNat; rw [nmin_eq]
    have : min 32 (k - 0 * 32) + (k - 32) = k := by omega
    exact_mod_cast this
  have hwr : (wRest (famP fam) i k : ℝ) =
      ((famP fam).e : ℝ) * ((i - 32 : Nat) : ℝ) +
      (100 - ((famP fam).e : ℝ)) * ((k - 32 : Nat) : ℝ) := by
    unfold wRest
    simp only [nat_add_eq, nat_mul_eq, nat_sub_eq]
    push_cast [Nat.cast_sub he]; ring
  have hH := roundedH_eq fam (k := k) hj hi t
  rcases famP_triple fam with ⟨hg, hν, hw⟩
  unfold roundedREntry
  rw [if_neg (by omega : (1 : Nat) ≠ 0), if_pos rfl,
      show (1 : Nat) = 0 + 1 from rfl, roundedPhi_eq 0 i, roundedPhi_eq 0 k]
  rw [show (phiNat i 0 : ℝ) = (i : ℝ) - ((i - 32 : Nat) : ℝ) by linarith,
      show (phiNat k 0 : ℝ) = (k : ℝ) - ((k - 32 : Nat) : ℝ) by linarith, hwr]
  interval_cases j <;>
    simp only [caseOfNat, roundedExcess, roundedV, roundedU, roundedJ0, roundedJ1] <;>
    simp only [caseOfNat] at hH <;>
    rw [hH, hg] <;> (try rw [hν]) <;> (try rw [hw]) <;>
    simp only [d0Of, d1Of, Nat.beq_eq, decide_eq_true_eq, nat_add_eq, nat_sub_eq, ↓reduceIte, Nat.reduceEqDiff] at hKc ⊢ <;>
    (try rw [Nat.cast_sub hc]) <;>
    push_cast <;>
    field_simp [hK] <;>
    rw [hKc] <;>
    ring

lemma affine_interp_eq {a b t : ℝ} (h : a < b) :
    t = (1 - (t - a) / (b - a)) * a + (t - a) / (b - a) * b := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr h.ne'
  field_simp [hne]
  ring

lemma roundedRList_valid (fam : Family) {j i k tLo tHi : Nat}
    (hj : j < 4) (hi : 1 ≤ i) (hle : tLo ≤ tHi) (hHi : tHi ≤ 132)
    (hrLo : dTau (famP fam) j tLo * wRest (famP fam) i k ≤ (200 - tLo) * kOf (famP fam) j i k)
    (hrHi : dTau (famP fam) j tHi * wRest (famP fam) i k ≤ (200 - tHi) * kOf (famP fam) j i k)
    {t : ℝ} (ht0 : (tLo : ℝ) / 200 ≤ t) (ht1 : t ≤ (tHi : ℝ) / 200) :
    0 < roundedH fam.triple.g fam.triple.ν fam.triple.wbar (caseOfNat j)
          ((i : ℝ) / 32, (k : ℝ) / 32) t ∧
    ∀ w ∈ roundedRList fam.triple.g fam.triple.ν fam.triple.wbar (caseOfNat j)
          ((i : ℝ) / 32, (k : ℝ) / 32) t, 0 ≤ w := by
  have hKpos : (0 : ℝ) < (kOf (famP fam) j i k : ℝ) := by exact_mod_cast kOf_pos fam j i k hi
  have htM : t ≤ 66 / 100 := by
    have : (tHi : ℝ) ≤ 132 := by exact_mod_cast hHi
    linarith
  have hdpos := d_pos fam hj htM
  refine ⟨?_, ?_⟩
  · rw [roundedH_eq fam hj hi t]
    positivity
  · intro w hw
    unfold roundedRList at hw
    rcases List.mem_map.mp hw with ⟨m, _, rfl⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [zero_add, roundedREntry_one fam hj hi t]
      have hLo' : (dTau (famP fam) j tLo : ℝ) * (wRest (famP fam) i k : ℝ) ≤
          (200 - (tLo : ℝ)) * (kOf (famP fam) j i k : ℝ) := by
        have : ((dTau (famP fam) j tLo * wRest (famP fam) i k : Nat) : ℝ) ≤
            (((200 - tLo) * kOf (famP fam) j i k : Nat) : ℝ) := by exact_mod_cast hrLo
        rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_ofNat] at this
      have hHi' : (dTau (famP fam) j tHi : ℝ) * (wRest (famP fam) i k : ℝ) ≤
          (200 - (tHi : ℝ)) * (kOf (famP fam) j i k : ℝ) := by
        have : ((dTau (famP fam) j tHi * wRest (famP fam) i k : Nat) : ℝ) ≤
            (((200 - tHi) * kOf (famP fam) j i k : Nat) : ℝ) := by exact_mod_cast hrHi
        rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_ofNat] at this
      rw [dTau_cast fam hj (by omega)] at hLo'
      rw [dTau_cast fam hj hHi] at hHi'
      set K : ℝ := (kOf (famP fam) j i k : ℝ)
      set W : ℝ := (wRest (famP fam) i k : ℝ)
      set d0 : ℝ := (d0Of (famP fam) j : ℝ)
      set d1 : ℝ := (d1Of (famP fam) j : ℝ)
      have ha : (d0 - d1 * ((tLo : ℝ) / 200)) * W ≤ (1 - (tLo : ℝ) / 200) * K := by linarith
      have hb : (d0 - d1 * ((tHi : ℝ) / 200)) * W ≤ (1 - (tHi : ℝ) / 200) * K := by linarith
      have hmid : (d0 - d1 * t) * W ≤ (1 - t) * K := by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · have : t = (tLo : ℝ) / 200 := by linarith
          rwa [this]
        · have hdiff : (0 : ℝ) < (tHi : ℝ) / 200 - (tLo : ℝ) / 200 := by
            have : (tLo : ℝ) < (tHi : ℝ) := by exact_mod_cast hlt
            linarith
          set lam : ℝ := (t - (tLo : ℝ) / 200) / ((tHi : ℝ) / 200 - (tLo : ℝ) / 200)
          have hl0 : 0 ≤ lam := div_nonneg (by linarith) hdiff.le
          have hl1 : 0 ≤ 1 - lam := by
            have : lam ≤ 1 := (div_le_one hdiff).mpr (by linarith)
            linarith
          have ht_eq : t = (1 - lam) * ((tLo : ℝ) / 200) + lam * ((tHi : ℝ) / 200) :=
            affine_interp_eq (by linarith only [hdiff])
          have hc0 := mul_le_mul_of_nonneg_left ha hl1
          have hc1 := mul_le_mul_of_nonneg_left hb hl0
          rw [ht_eq]; linarith only [hc0, hc1]
      have hdiv : (d0 - d1 * t) * W / K ≤ 1 - t := (div_le_iff₀ hKpos).mpr hmid
      linarith
    · rw [roundedREntry_ge2 fam hj hi hm t]
      positivity

/-! ### `distConst` soundness -/

lemma phiNat_eq_32 {x m : Nat} (h : (m + 1) * 32 ≤ x) : phiNat x m = 32 := by
  unfold phiNat; rw [nmin_eq]
  change min 32 (x - m * 32) = 32
  omega

lemma phiNat_eq_0 {x m : Nat} (h : x ≤ m * 32) : phiNat x m = 0 := by
  unfold phiNat; rw [nmin_eq]
  change min 32 (x - m * 32) = 0
  omega

lemma ndiff_mul_left (c a b : Nat) : ndiff (c * a) (c * b) = c * ndiff a b := by
  unfold ndiff
  change c * a - c * b + (c * b - c * a) = c * (a - b + (b - a))
  rw [← Nat.mul_sub, ← Nat.mul_sub, ← Nat.mul_add]

lemma ndiff_comm (a b : Nat) : ndiff a b = ndiff b a := by
  unfold ndiff; change a - b + (b - a) = b - a + (a - b); omega

lemma sum_distTerm_eq (fp : FamP) {i1 k1 K1 wr1 i2 k2 K2 wr2 M : Nat}
    (he : fp.e ≤ 100) (hi2 : 32 ≤ i2) (hi12 : i2 ≤ i1) (hi1 : i1 ≤ i2 + 32)
    (hk12 : k2 ≤ k1) (hk1 : k1 ≤ k2 + 32) (hki2 : k2 ≤ i2) (hki1 : k1 ≤ i1)
    (hM : (i1 + 31) / 32 ≤ M) :
    ndiff (wr1 * K2) (wr2 * K1) +
      ∑ m ∈ Finset.Ico 1 M, distTerm fp.e (100 - fp.e) i1 k1 K1 i2 k2 K2 m =
    distConst fp i1 k1 K1 wr1 i2 k2 K2 wr2 := by
  set e := fp.e
  set e' := 100 - e
  set qk2 := k2 / 32
  set qi2 := i2 / 32
  set f : Nat → Nat := fun m => distTerm e e' i1 k1 K1 i2 k2 K2 m
  have hqk_le : qk2 ≤ qi2 := Nat.div_le_div_right hki2
  have hqi_ge : 1 ≤ qi2 := by omega
  have hf_zero : ∀ m, (i1 + 31) / 32 ≤ m → f m = 0 := by
    intro m hm
    have hm1 : i1 ≤ m * 32 := by omega
    dsimp [f, distTerm]
    split_ifs
    · rfl
    · rw [phiNat_eq_0 hm1, phiNat_eq_0 (by omega), phiNat_eq_0 (by omega), phiNat_eq_0 (by omega)]
      simp [ndiff]
  have hf_zero2 : ∀ m, qi2 + 2 ≤ m → f m = 0 := fun m hm => hf_zero m (by omega)
  have hsum_eq : ∑ m ∈ Finset.Ico 1 M, f m = ∑ m ∈ Finset.Ico 1 (qi2 + 2), f m := by
    by_cases hcmp : M ≤ qi2 + 2
    · rw [← Finset.sum_Ico_consecutive f (by omega : 1 ≤ M) hcmp]
      have hz : ∑ m ∈ Finset.Ico M (qi2 + 2), f m = 0 :=
        Finset.sum_eq_zero fun m hm => hf_zero m (le_trans hM (Finset.mem_Ico.mp hm).1)
      omega
    · rw [← Finset.sum_Ico_consecutive f (by omega : 1 ≤ qi2 + 2) (by omega : qi2 + 2 ≤ M)]
      have hz : ∑ m ∈ Finset.Ico (qi2 + 2) M, f m = 0 :=
        Finset.sum_eq_zero fun m hm => hf_zero2 m (Finset.mem_Ico.mp hm).1
      omega
  have hf_both : ∀ m, 1 ≤ m → m < qk2 → f m = 3200 * ndiff K1 K2 := by
    intro m hm1 hm2
    have hle : (m + 1) * 32 ≤ k2 := by omega
    dsimp [f, distTerm]
    rw [if_neg (by simp [Nat.beq_eq]; omega)]
    rw [phiNat_eq_32 (by omega), phiNat_eq_32 (by omega),
        phiNat_eq_32 (by omega), phiNat_eq_32 hle]
    have hw : e * 32 + e' * 32 = 3200 := by dsimp [e']; omega
    simp only [nat_add_eq, nat_mul_eq, hw, ndiff_mul_left, ndiff_comm K2 K1]
  have hf_low : ∀ m, qk2 + 2 ≤ m → m < qi2 → f m = e * 32 * ndiff K1 K2 := by
    intro m hm1 hm2
    have hk_le : k1 ≤ m * 32 := by omega
    have hi_le : (m + 1) * 32 ≤ i2 := by omega
    dsimp [f, distTerm]
    rw [if_neg (by simp [Nat.beq_eq]; omega)]
    rw [phiNat_eq_32 (by omega), phiNat_eq_0 hk_le,
        phiNat_eq_32 hi_le, phiNat_eq_0 (by omega)]
    simp only [nat_add_eq, nat_mul_eq, mul_zero, add_zero, ndiff_mul_left, ndiff_comm K2 K1]
  have hsum_both : ∑ m ∈ Finset.Ico 1 (qk2 + 2), f m =
      (qk2 - 1) * 3200 * ndiff K1 K2 + (f qk2 + f (qk2 + 1)) := by
    rcases Nat.eq_zero_or_pos qk2 with h0 | hpos
    · have hf0 : f 0 = 0 := by simp [f, distTerm]
      rw [h0, hf0]
      simp [Finset.sum_Ico_succ_top]
    · rw [← Finset.sum_Ico_consecutive f hpos (by omega : qk2 ≤ qk2 + 2)]
      have h1 : ∑ m ∈ Finset.Ico 1 qk2, f m = (qk2 - 1) * (3200 * ndiff K1 K2) := by
        rw [Finset.sum_congr rfl (fun m hm => hf_both m (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2),
            Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      have h2 : ∑ m ∈ Finset.Ico qk2 (qk2 + 2), f m = f qk2 + f (qk2 + 1) := by
        rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega),
            Finset.Ico_self, Finset.sum_empty, zero_add]
      rw [h1, h2, mul_assoc]
  rw [hsum_eq]
  unfold distConst
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, Nat.blt_eq, decide_eq_true_eq]
  change ndiff (wr1 * K2) (wr2 * K1) + ∑ m ∈ Finset.Ico 1 (qi2 + 2), f m =
    (ndiff (wr1 * K2) (wr2 * K1) + ((qk2 - 1) * 3200 * ndiff K1 K2 + (qi2 - (qk2 + 2)) * (e * 32) * ndiff K1 K2) +
      (f qk2 + f (qk2 + 1))) +
    ((if qk2 + 1 < qi2 then f qi2 else 0) + (if qk2 < qi2 then f (qi2 + 1) else 0))
  by_cases hA : qi2 = qk2
  · rw [hA, hsum_both]
    simp only [show qk2 - (qk2 + 2) = 0 by omega, zero_mul, add_zero,
      show ¬ (qk2 + 1 < qk2) by omega, show ¬ (qk2 < qk2) by omega, ↓reduceIte]
    omega
  · by_cases hB : qi2 = qk2 + 1
    · rw [hB, show qk2 + 1 + 2 = (qk2 + 2) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega : 1 ≤ qk2 + 2), hsum_both]
      simp only [show qk2 + 1 - (qk2 + 2) = 0 by omega, zero_mul, add_zero,
        show ¬ (qk2 + 1 < qk2 + 1) by omega, show qk2 < qk2 + 1 by omega,
        show qk2 + 1 + 1 = qk2 + 2 by omega, ↓reduceIte]
      omega
    · have hC : qk2 + 2 ≤ qi2 := by omega
      rw [← Finset.sum_Ico_consecutive f (by omega : 1 ≤ qk2 + 2) (by omega : qk2 + 2 ≤ qi2 + 2),
          ← Finset.sum_Ico_consecutive f hC (by omega : qi2 ≤ qi2 + 2), hsum_both]
      have hmid : ∑ m ∈ Finset.Ico (qk2 + 2) qi2, f m = (qi2 - (qk2 + 2)) * (e * 32 * ndiff K1 K2) := by
        rw [Finset.sum_congr rfl (fun m hm => hf_low m (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2),
            Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      have htop : ∑ m ∈ Finset.Ico qi2 (qi2 + 2), f m = f qi2 + f (qi2 + 1) := by
        rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega),
            Finset.Ico_self, Finset.sum_empty, zero_add]
      rw [hmid, htop, ← mul_assoc (qi2 - (qk2 + 2))]
      simp only [show qk2 + 1 < qi2 by omega, show qk2 < qi2 by omega, ↓reduceIte]
      omega

lemma nat_ceil_div_32 (x : Nat) : Nat.ceil ((x : ℝ) / 32) = (x + 31) / 32 := by
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    have : x ≤ ((x + 31) / 32) * 32 := by omega
    have hr : (x : ℝ) ≤ (((x + 31) / 32 : Nat) : ℝ) * 32 := by exact_mod_cast this
    linarith
  · by_contra hlt
    push_neg at hlt
    set q := Nat.ceil ((x : ℝ) / 32)
    have hq : (x : ℝ) / 32 ≤ (q : ℝ) := Nat.le_ceil _
    have hq' : x ≤ q * 32 := by
      have : (x : ℝ) ≤ ((q * 32 : Nat) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega

lemma roundedRList_getD (fam : Family) {j i k : Nat} (hj : j < 4) (hi : 32 ≤ i) (hki : k ≤ i)
    (t : ℝ) (m : Nat) :
    (roundedRList fam.triple.g fam.triple.ν fam.triple.wbar (caseOfNat j)
      ((i : ℝ) / 32, (k : ℝ) / 32) t).getD m 0 =
    roundedREntry fam.triple.g fam.triple.ν fam.triple.wbar (caseOfNat j)
      ((i : ℝ) / 32, (k : ℝ) / 32) t (m + 1) := by
  unfold roundedRList
  set len := max 1 (max (Nat.ceil ((i : ℝ) / 32)) (Nat.ceil ((k : ℝ) / 32)))
  have hlen : len = (i + 31) / 32 := by
    dsimp [len]; rw [nat_ceil_div_32, nat_ceil_div_32]; omega
  by_cases hm : m < len
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hm]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
    have hm1 : 1 ≤ m := by omega
    rw [roundedREntry_ge2 fam hj (by omega) hm1 t]
    rw [phiNat_eq_0 (by omega), phiNat_eq_0 (by omega)]
    simp

lemma listL1Dist_roundedRList (fam : Family) {j i1 k1 i2 k2 : Nat} {t : ℝ}
    (hj : j < 4) (hi2 : 32 ≤ i2) (hi12 : i2 ≤ i1) (hi1 : i1 ≤ i2 + 32)
    (hk12 : k2 ≤ k1) (hk1 : k1 ≤ k2 + 32) (hki2 : k2 ≤ i2) (hki1 : k1 ≤ i1)
    (ht1 : t ≤ 66 / 100) :
    listL1Dist
      (roundedRList fam.triple.g fam.triple.ν fam.triple.wbar (caseOfNat j) ((i1 : ℝ) / 32, (k1 : ℝ) / 32) t)
      (roundedRList fam.triple.g fam.triple.ν fam.triple.wbar (caseOfNat j) ((i2 : ℝ) / 32, (k2 : ℝ) / 32) t) =
    ((d0Of (famP fam) j : ℝ) - (d1Of (famP fam) j : ℝ) * t) *
      (distConst (famP fam) i1 k1 (kOf (famP fam) j i1 k1) (wRest (famP fam) i1 k1)
        i2 k2 (kOf (famP fam) j i2 k2) (wRest (famP fam) i2 k2) : ℝ) /
      ((kOf (famP fam) j i1 k1 : ℝ) * (kOf (famP fam) j i2 k2 : ℝ)) := by
  set fp := famP fam
  set K1 := kOf fp j i1 k1
  set K2 := kOf fp j i2 k2
  set wr1 := wRest fp i1 k1
  set wr2 := wRest fp i2 k2
  set D : ℝ := (d0Of fp j : ℝ) - (d1Of fp j : ℝ) * t
  have hD : 0 < D := d_pos fam hj ht1
  have hK1 : (0 : ℝ) < (K1 : ℝ) := by exact_mod_cast kOf_pos fam j i1 k1 (by omega)
  have hK2 : (0 : ℝ) < (K2 : ℝ) := by exact_mod_cast kOf_pos fam j i2 k2 (by omega)
  have he : fp.e ≤ 100 := by dsimp [fp]; have := (famP_bounds fam).2.1; omega
  unfold listL1Dist
  set M := (i1 + 31) / 32
  have hlen : max
      (roundedRList fam.triple.g fam.triple.ν fam.triple.wbar (caseOfNat j) ((i1 : ℝ) / 32, (k1 : ℝ) / 32) t).length
      (roundedRList fam.triple.g fam.triple.ν fam.triple.wbar (caseOfNat j) ((i2 : ℝ) / 32, (k2 : ℝ) / 32) t).length = M := by
    simp only [roundedRList, List.length_map, List.length_range, nat_ceil_div_32, M]
    omega
  rw [hlen]
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 1) hM1]
  have h0 : ∑ m ∈ Finset.Ico 0 1,
      |(roundedRList fam.triple.g fam.triple.ν fam.triple.wbar (caseOfNat j) ((i1 : ℝ) / 32, (k1 : ℝ) / 32) t).getD m 0 -
       (roundedRList fam.triple.g fam.triple.ν fam.triple.wbar (caseOfNat j) ((i2 : ℝ) / 32, (k2 : ℝ) / 32) t).getD m 0| =
      D / ((K1 : ℝ) * (K2 : ℝ)) * (ndiff (wr1 * K2) (wr2 * K1) : ℝ) := by
    rw [Finset.sum_Ico_succ_top (by omega), Finset.Ico_self, Finset.sum_empty, zero_add,
        roundedRList_getD fam hj (by omega) hki1 t 0,
        roundedRList_getD fam hj hi2 hki2 t 0,
        zero_add, roundedREntry_one fam hj (by omega) t, roundedREntry_one fam hj (by omega) t]
    have hdiff : ((1 - t) - D * (wr1 : ℝ) / (K1 : ℝ)) - ((1 - t) - D * (wr2 : ℝ) / (K2 : ℝ)) =
        -(D / ((K1 : ℝ) * (K2 : ℝ)) * ((wr1 : ℝ) * (K2 : ℝ) - (wr2 : ℝ) * (K1 : ℝ))) := by
      field_simp [hK1.ne', hK2.ne']; ring
    change |((1 - t) - D * (wr1 : ℝ) / (K1 : ℝ)) - ((1 - t) - D * (wr2 : ℝ) / (K2 : ℝ))| = _
    rw [hdiff, abs_neg, abs_mul, abs_of_pos (div_pos hD (mul_pos hK1 hK2)), ndiff_cast_real]
    push_cast; rfl
  have hrest : ∑ m ∈ Finset.Ico 1 M,
      |(roundedRList fam.triple.g fam.triple.ν fam.triple.wbar (caseOfNat j) ((i1 : ℝ) / 32, (k1 : ℝ) / 32) t).getD m 0 -
       (roundedRList fam.triple.g fam.triple.ν fam.triple.wbar (caseOfNat j) ((i2 : ℝ) / 32, (k2 : ℝ) / 32) t).getD m 0| =
      D / ((K1 : ℝ) * (K2 : ℝ)) *
        (∑ m ∈ Finset.Ico 1 M, (distTerm fp.e (100 - fp.e) i1 k1 K1 i2 k2 K2 m : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    rw [roundedRList_getD fam hj (by omega) hki1 t m,
        roundedRList_getD fam hj hi2 hki2 t m,
        roundedREntry_ge2 fam hj (by omega) hm1 t,
        roundedREntry_ge2 fam hj (by omega) hm1 t]
    set w1 : Nat := fp.e * phiNat i1 m + (100 - fp.e) * phiNat k1 m
    set w2 : Nat := fp.e * phiNat i2 m + (100 - fp.e) * phiNat k2 m
    have hdt : distTerm fp.e (100 - fp.e) i1 k1 K1 i2 k2 K2 m = ndiff (w1 * K2) (w2 * K1) := by
      unfold distTerm
      rw [if_neg (by simp [Nat.beq_eq]; omega)]
      rfl
    rw [hdt, ndiff_cast_real]
    have hdiff : D * (w1 : ℝ) / (K1 : ℝ) - D * (w2 : ℝ) / (K2 : ℝ) =
        D / ((K1 : ℝ) * (K2 : ℝ)) * ((w1 : ℝ) * (K2 : ℝ) - (w2 : ℝ) * (K1 : ℝ)) := by
      field_simp [hK1.ne', hK2.ne']
    change |D * (w1 : ℝ) / (K1 : ℝ) - D * (w2 : ℝ) / (K2 : ℝ)| = _
    rw [hdiff, abs_mul, abs_of_pos (div_pos hD (mul_pos hK1 hK2))]
    push_cast; rfl
  rw [h0, hrest, ← mul_add, ← Nat.cast_sum, ← Nat.cast_add,
      sum_distTerm_eq fp he hi2 hi12 hi1 hk12 hk1 hki2 hki1 le_rfl]
  ring

/-! ### Exact `Int` polynomials and `checkPricePair` / `checkFeePair` soundness -/

structure PolyZ where
  l0a : Int
  l0b : Int
  l1a : Int
  l1b : Int
  d0a : Int
  d0b : Int
  d0c : Int
  d1a : Int
  d1b : Int
  d1c : Int

def polyZOf (fp : FamP) (rc : RawCell) (j i k : Nat) : PolyZ :=
  let K : Int := kOf fp j i k
  let d0 : Int := d0Of fp j
  let d1 : Int := d1Of fp j
  let e : Int := fp.e
  let s : Int := fp.s
  let c : Int := fp.c
  let ip : Int := if j = 0 then (i : Int) else (i : Int) + 32
  let ua : Int := K - e * d0 * ip
  let ub : Int := if j = 0 then e * d1 * ip - K else e * d1 * ip
  let ja0 : Int := if j = 0 then 0 else -(32 * e * d0)
  let jb0 : Int := if j = 0 then 0 else K + 32 * e * d1
  let ja1 : Int := if 2 ≤ j then -(3200 * d0) else 0
  let jb1 : Int := if 2 ≤ j then K + 3200 * d1 else 0
  let va : Int := c * K - s * ua
  { l0a := rc.c0 * K + rc.h0 * (3200 * d0) + rc.u0 * ua
    l0b := rc.u0 * ub - rc.h0 * (3200 * d1)
    l1a := rc.c1 * K + rc.h1 * (3200 * d0) + rc.u1 * ua
    l1b := rc.u1 * ub - rc.h1 * (3200 * d1)
    d0a := 100 * ja0
    d0b := 100 * (jb0 - ua)
    d0c := 100 * (-ub)
    d1a := 100 * ja1
    d1b := 100 * jb1 - va
    d1c := s * ub }

def LoadedModRep (lc : LoadedCand) (pz : PolyZ) : Prop :=
  ModRep lc.l0a pz.l0a ∧ ModRep lc.l0b pz.l0b ∧
  ModRep lc.l1a pz.l1a ∧ ModRep lc.l1b pz.l1b ∧
  ModRep lc.d0a pz.d0a ∧ ModRep lc.d0b pz.d0b ∧ ModRep lc.d0c pz.d0c ∧
  ModRep lc.d1a pz.d1a ∧ ModRep lc.d1b pz.d1b ∧ ModRep lc.d1c pz.d1c

private lemma sum6_le {a b c d e f M : Nat}
    (h : a + b + (c + d) + (e + f) ≤ M) :
    a ≤ M ∧ b ≤ M ∧ c ≤ M ∧ d ≤ M ∧ e ≤ M ∧ f ≤ M := by
  omega

private lemma abs_le_of_natAbs_le {x : Int} {M : Nat} (h : x.natAbs ≤ M) : |x| ≤ (M : Int) :=
  abs_le.mpr ⟨by omega, by omega⟩

lemma mkLoaded_modRep (fp : FamP) (rc : RawCell) (j : Nat) (cd : Cand) (s : Series)
    (hl1 : rc.c0.natAbs + rc.c1.natAbs + (rc.h0.natAbs + rc.h1.natAbs) +
           (rc.u0.natAbs + rc.u1.natAbs) ≤ 40000000000) :
    LoadedModRep (mkLoaded fp rc.toVecMod j cd s) (polyZOf fp rc j cd.i cd.k) := by
  have hbig : (40000000000 : Nat) < 2 ^ 128 := by norm_num
  rcases sum6_le hl1 with ⟨lc0, lc1, lh0, lh1, lu0, lu1⟩
  have hc0 : ModRep rc.toVecMod.c0 rc.c0 := modRep_intToMod (lt_of_le_of_lt lc0 hbig)
  have hc1 : ModRep rc.toVecMod.c1 rc.c1 := modRep_intToMod (lt_of_le_of_lt lc1 hbig)
  have hh0 : ModRep rc.toVecMod.h0 rc.h0 := modRep_intToMod (lt_of_le_of_lt lh0 hbig)
  have hh1 : ModRep rc.toVecMod.h1 rc.h1 := modRep_intToMod (lt_of_le_of_lt lh1 hbig)
  have hu0 : ModRep rc.toVecMod.u0 rc.u0 := modRep_intToMod (lt_of_le_of_lt lu0 hbig)
  have hu1 : ModRep rc.toVecMod.u1 rc.u1 := modRep_intToMod (lt_of_le_of_lt lu1 hbig)
  clear hl1 lc0 lc1 lh0 lh1 lu0 lu1
  set K := kOf fp j cd.i cd.k
  set d0 := d0Of fp j
  set d1 := d1Of fp j
  set ip : Nat := if Nat.beq j 0 then cd.i else Nat.add cd.i 32
  have hip : ModRep ip (if j = 0 then (cd.i : Int) else (cd.i : Int) + 32) := by
    dsimp [ip]; by_cases h : j = 0 <;> simp [h, Nat.beq_eq, nat_add_eq]
    · exact modRep_nat _
    · simpa [Nat.cast_add] using modRep_nat (cd.i + 32)
  have hK := modRep_nat K
  have hd0 := modRep_nat d0
  have hd1 := modRep_nat d1
  have he := modRep_nat fp.e
  have hs := modRep_nat fp.s
  have hc := modRep_nat fp.c
  have hhd0 : ModRep (Nat.mul 3200 d0) (3200 * (d0 : Int)) := modRep_mul (modRep_nat 3200) hd0
  have hhd1 : ModRep (Nat.mul 3200 d1) (3200 * (d1 : Int)) := modRep_mul (modRep_nat 3200) hd1
  have hua : ModRep (msub K (Nat.mul (Nat.mul fp.e d0) ip))
      ((K : Int) - (fp.e : Int) * d0 * (if j = 0 then (cd.i : Int) else (cd.i : Int) + 32)) :=
    modRep_msub hK (modRep_mul (modRep_mul he hd0) hip)
  have hub : ModRep
      (if Nat.beq j 0 then msub (Nat.mul (Nat.mul fp.e d1) ip) K
       else mred (Nat.mul (Nat.mul fp.e d1) ip))
      (if j = 0 then (fp.e : Int) * d1 * (if j = 0 then (cd.i : Int) else (cd.i : Int) + 32) - K
       else (fp.e : Int) * d1 * (if j = 0 then (cd.i : Int) else (cd.i : Int) + 32)) := by
    by_cases h : j = 0
    · simp only [h, Nat.beq_eq, decide_eq_true_eq, ↓reduceIte] at hip ⊢
      exact modRep_msub (modRep_mul (modRep_mul he hd1) hip) hK
    · simp only [h, Nat.beq_eq, decide_eq_true_eq, ↓reduceIte] at hip ⊢
      exact modRep_mred (modRep_mul (modRep_mul he hd1) hip)
  have hja0 : ModRep
      (if Nat.beq j 0 then 0 else mneg (Nat.mul (Nat.mul 32 fp.e) d0))
      (if j = 0 then 0 else -(32 * (fp.e : Int) * d0)) := by
    by_cases h : j = 0 <;> simp only [h, Nat.beq_eq, decide_eq_true_eq, ↓reduceIte]
    · exact modRep_nat 0
    · exact modRep_mneg (modRep_mul (modRep_mul (modRep_nat 32) he) hd0)
  have hjb0 : ModRep
      (if Nat.beq j 0 then 0 else Nat.add K (Nat.mul (Nat.mul 32 fp.e) d1))
      (if j = 0 then 0 else (K : Int) + 32 * (fp.e : Int) * d1) := by
    by_cases h : j = 0 <;> simp only [h, Nat.beq_eq, decide_eq_true_eq, ↓reduceIte]
    · exact modRep_nat 0
    · exact modRep_add hK (modRep_mul (modRep_mul (modRep_nat 32) he) hd1)
  have hja1 : ModRep
      (if Nat.ble 2 j then mneg (Nat.mul 3200 d0) else 0)
      (if 2 ≤ j then -(3200 * (d0 : Int)) else 0) := by
    by_cases h : 2 ≤ j <;> simp only [h, Nat.ble_eq, decide_eq_true_eq, ↓reduceIte]
    · exact modRep_mneg hhd0
    · exact modRep_nat 0
  have hjb1 : ModRep
      (if Nat.ble 2 j then Nat.add K (Nat.mul 3200 d1) else 0)
      (if 2 ≤ j then (K : Int) + 3200 * (d1 : Int) else 0) := by
    by_cases h : 2 ≤ j <;> simp only [h, Nat.ble_eq, decide_eq_true_eq, ↓reduceIte]
    · exact modRep_add hK hhd1
    · exact modRep_nat 0
  have hva := modRep_msub (modRep_mul hc hK) (modRep_mul hs hua)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact modRep_mred (modRep_add (modRep_add (modRep_mul hc0 hK) (modRep_mul hh0 hhd0)) (modRep_mul hu0 hua))
  · exact modRep_msub (modRep_mul hu0 hub) (modRep_mul hh0 hhd1)
  · exact modRep_mred (modRep_add (modRep_add (modRep_mul hc1 hK) (modRep_mul hh1 hhd0)) (modRep_mul hu1 hua))
  · exact modRep_msub (modRep_mul hu1 hub) (modRep_mul hh1 hhd1)
  · exact modRep_mred (modRep_mul (modRep_nat 100) hja0)
  · exact modRep_mred (modRep_mul (modRep_nat 100) (modRep_msub hjb0 hua))
  · exact modRep_mred (modRep_mul (modRep_nat 100) (modRep_mneg hub))
  · exact modRep_mred (modRep_mul (modRep_nat 100) hja1)
  · exact modRep_msub (modRep_mul (modRep_nat 100) hjb1) hva
  · exact modRep_mred (modRep_mul hs hub)

def PolyZBounded (pz : PolyZ) : Prop :=
  |pz.l0a| ≤ 4 * 10 ^ 17 ∧ |pz.l0b| ≤ 4 * 10 ^ 17 ∧
  |pz.l1a| ≤ 4 * 10 ^ 17 ∧ |pz.l1b| ≤ 4 * 10 ^ 17 ∧
  |pz.d0a| ≤ 10 ^ 9 ∧ |pz.d0b| ≤ 10 ^ 9 ∧ |pz.d0c| ≤ 10 ^ 9 ∧
  |pz.d1a| ≤ 10 ^ 9 ∧ |pz.d1b| ≤ 10 ^ 9 ∧ |pz.d1c| ≤ 10 ^ 9

lemma polyZOf_bounded (fam : Family) (rc : RawCell) {j i k : Nat}
    (hj : j < 4) (hi : i ≤ 1200) (hK : kOf (famP fam) j i k ≤ 4000000)
    (hl1 : rc.c0.natAbs + rc.c1.natAbs + (rc.h0.natAbs + rc.h1.natAbs) +
           (rc.u0.natAbs + rc.u1.natAbs) ≤ 40000000000) :
    PolyZBounded (polyZOf (famP fam) rc j i k) := by
  have hb := famP_bounds fam
  have he0 : (0 : Int) ≤ (famP fam).e := Nat.cast_nonneg _
  have he1 : ((famP fam).e : Int) ≤ 30 := by exact_mod_cast hb.2.1
  have hs0 : (0 : Int) ≤ (famP fam).s := Nat.cast_nonneg _
  have hs1 : ((famP fam).s : Int) ≤ 23 := by exact_mod_cast hb.2.2.1
  have hc0' : (0 : Int) ≤ (famP fam).c := Nat.cast_nonneg _
  have hc1' : ((famP fam).c : Int) ≤ 28 := by exact_mod_cast hb.2.2.2.2
  have hd0b : d0Of (famP fam) j ≤ 100 := by
    cases fam <;> interval_cases j <;> simp [famP, bankP, smallP, d0Of]
  have hd1b : d1Of (famP fam) j ≤ 125 := by
    cases fam <;> interval_cases j <;> simp [famP, bankP, smallP, d1Of]
  have hd0_0 : (0 : Int) ≤ d0Of (famP fam) j := Nat.cast_nonneg _
  have hd0_1 : (d0Of (famP fam) j : Int) ≤ 100 := by exact_mod_cast hd0b
  have hd1_0 : (0 : Int) ≤ d1Of (famP fam) j := Nat.cast_nonneg _
  have hd1_1 : (d1Of (famP fam) j : Int) ≤ 125 := by exact_mod_cast hd1b
  have hK0 : (0 : Int) ≤ kOf (famP fam) j i k := Nat.cast_nonneg _
  have hK1 : (kOf (famP fam) j i k : Int) ≤ 4000000 := by exact_mod_cast hK
  rcases sum6_le hl1 with ⟨lc0, lc1, lh0, lh1, lu0, lu1⟩
  have ac0 : |rc.c0| ≤ 40000000000 := abs_le_of_natAbs_le lc0
  have ac1 : |rc.c1| ≤ 40000000000 := abs_le_of_natAbs_le lc1
  have ah0 : |rc.h0| ≤ 40000000000 := abs_le_of_natAbs_le lh0
  have ah1 : |rc.h1| ≤ 40000000000 := abs_le_of_natAbs_le lh1
  have au0 : |rc.u0| ≤ 40000000000 := abs_le_of_natAbs_le lu0
  have au1 : |rc.u1| ≤ 40000000000 := abs_le_of_natAbs_le lu1
  clear hl1 lc0 lc1 lh0 lh1 lu0 lu1
  set ip : Int := if j = 0 then (i : Int) else (i : Int) + 32
  have hip0 : 0 ≤ ip := by dsimp [ip]; split_ifs <;> omega
  have hip1 : ip ≤ 1232 := by dsimp [ip]; split_ifs <;> omega
  have hed0 : 0 ≤ ((famP fam).e : Int) * d0Of (famP fam) j ∧
      ((famP fam).e : Int) * d0Of (famP fam) j ≤ 3000 :=
    ⟨mul_nonneg he0 hd0_0, le_trans (mul_le_mul he1 hd0_1 hd0_0 (by norm_num)) (by norm_num)⟩
  have hed1 : 0 ≤ ((famP fam).e : Int) * d1Of (famP fam) j ∧
      ((famP fam).e : Int) * d1Of (famP fam) j ≤ 3750 :=
    ⟨mul_nonneg he0 hd1_0, le_trans (mul_le_mul he1 hd1_1 hd1_0 (by norm_num)) (by norm_num)⟩
  have hed0ip : 0 ≤ ((famP fam).e : Int) * d0Of (famP fam) j * ip ∧
      ((famP fam).e : Int) * d0Of (famP fam) j * ip ≤ 4000000 :=
    ⟨mul_nonneg hed0.1 hip0, le_trans (mul_le_mul hed0.2 hip1 hip0 (by norm_num)) (by norm_num)⟩
  have hed1ip : 0 ≤ ((famP fam).e : Int) * d1Of (famP fam) j * ip ∧
      ((famP fam).e : Int) * d1Of (famP fam) j * ip ≤ 5000000 :=
    ⟨mul_nonneg hed1.1 hip0, le_trans (mul_le_mul hed1.2 hip1 hip0 (by norm_num)) (by norm_num)⟩
  set ua : Int := (kOf (famP fam) j i k : Int) - (famP fam).e * d0Of (famP fam) j * ip
  set ub : Int := if j = 0 then (famP fam).e * d1Of (famP fam) j * ip - kOf (famP fam) j i k
                  else (famP fam).e * d1Of (famP fam) j * ip
  have hua : |ua| ≤ 4000000 :=
    abs_le.mpr ⟨by dsimp [ua]; omega, by dsimp [ua]; omega⟩
  have hub : |ub| ≤ 5000000 := by
    dsimp [ub]; split_ifs <;> exact abs_le.mpr ⟨by omega, by omega⟩
  have hmul : ∀ (a b A B : Int), |a| ≤ A → |b| ≤ B → |a * b| ≤ A * B := by
    intro a b A B ha hb'
    rw [abs_mul]
    exact mul_le_mul ha hb' (abs_nonneg _) (le_trans (abs_nonneg _) ha)
  have hlin3 : ∀ (cc hh uu : Int), |cc| ≤ 40000000000 → |hh| ≤ 40000000000 → |uu| ≤ 40000000000 →
      |cc * (kOf (famP fam) j i k : Int) + hh * (3200 * d0Of (famP fam) j) + uu * ua| ≤ 4 * 10 ^ 17 := by
    intro cc hh uu hcc hhh huu
    have t1 := hmul cc _ _ 4000000 hcc (abs_le.mpr ⟨by omega, hK1⟩)
    have t2 := hmul hh (3200 * d0Of (famP fam) j) _ 320000 hhh (abs_le.mpr ⟨by omega, by omega⟩)
    have t3 := hmul uu ua _ 4000000 huu hua
    have a1 := abs_add_le (cc * kOf (famP fam) j i k + hh * (3200 * d0Of (famP fam) j)) (uu * ua)
    have a2 := abs_add_le (cc * kOf (famP fam) j i k) (hh * (3200 * d0Of (famP fam) j))
    linarith only [t1, t2, t3, a1, a2]
  have hlin2 : ∀ (hh uu : Int), |hh| ≤ 40000000000 → |uu| ≤ 40000000000 →
      |uu * ub - hh * (3200 * d1Of (famP fam) j)| ≤ 4 * 10 ^ 17 := by
    intro hh uu hhh huu
    have t1 := hmul uu ub _ 5000000 huu hub
    have t2 := hmul hh (3200 * d1Of (famP fam) j) _ 400000 hhh (abs_le.mpr ⟨by omega, by omega⟩)
    have a1 := abs_sub (uu * ub) (hh * (3200 * d1Of (famP fam) j))
    linarith only [t1, t2, a1]
  have hja0 : |(if j = 0 then (0 : Int) else -(32 * (famP fam).e * d0Of (famP fam) j))| ≤ 100000 := by
    split_ifs <;> exact abs_le.mpr ⟨by linarith only [hed0.1, hed0.2], by linarith only [hed0.1, hed0.2]⟩
  have hjb0 : |(if j = 0 then (0 : Int) else (kOf (famP fam) j i k : Int) + 32 * (famP fam).e * d1Of (famP fam) j)| ≤ 4200000 := by
    split_ifs <;> exact abs_le.mpr ⟨by linarith only [hK0, hed1.1], by linarith only [hK1, hed1.2]⟩
  have hja1 : |(if 2 ≤ j then -(3200 * (d0Of (famP fam) j : Int)) else 0)| ≤ 320000 := by
    split_ifs <;> exact abs_le.mpr ⟨by omega, by omega⟩
  have hjb1 : |(if 2 ≤ j then (kOf (famP fam) j i k : Int) + 3200 * (d1Of (famP fam) j : Int) else 0)| ≤ 4400000 := by
    split_ifs <;> exact abs_le.mpr ⟨by omega, by omega⟩
  have hva : |((famP fam).c : Int) * kOf (famP fam) j i k - (famP fam).s * ua| ≤ 250000000 := by
    have t1 := hmul _ _ 28 4000000 (abs_le.mpr ⟨by omega, hc1'⟩) (abs_le.mpr ⟨by omega, hK1⟩)
    have t2 := hmul _ _ 23 4000000 (abs_le.mpr ⟨by omega, hs1⟩) hua
    have a1 := abs_sub (((famP fam).c : Int) * kOf (famP fam) j i k) ((famP fam).s * ua)
    linarith only [t1, t2, a1]
  have hvb : |((famP fam).s : Int) * ub| ≤ 120000000 := by
    have t := hmul _ _ 23 5000000 (abs_le.mpr ⟨by omega, hs1⟩) hub
    linarith only [t]
  refine ⟨hlin3 _ _ _ ac0 ah0 au0, hlin2 _ _ ah0 au0,
          hlin3 _ _ _ ac1 ah1 au1, hlin2 _ _ ah1 au1,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change |100 * (if j = 0 then (0 : Int) else -(32 * (famP fam).e * d0Of (famP fam) j))| ≤ 10 ^ 9
    rw [abs_mul]; norm_num; linarith only [hja0]
  · change |100 * ((if j = 0 then (0 : Int) else (kOf (famP fam) j i k : Int) + 32 * (famP fam).e * d1Of (famP fam) j) - ua)| ≤ 10 ^ 9
    rw [abs_mul, show |(100 : Int)| = 100 by norm_num]
    have hs' := abs_sub (if j = 0 then (0 : Int) else (kOf (famP fam) j i k : Int) + 32 * (famP fam).e * d1Of (famP fam) j) ua
    linarith only [hs', hjb0, hua]
  · change |100 * (-ub)| ≤ 10 ^ 9
    rw [abs_mul, abs_neg]; norm_num; linarith only [hub]
  · change |100 * (if 2 ≤ j then -(3200 * (d0Of (famP fam) j : Int)) else 0)| ≤ 10 ^ 9
    rw [abs_mul]; norm_num; linarith only [hja1]
  · change |100 * (if 2 ≤ j then (kOf (famP fam) j i k : Int) + 3200 * (d1Of (famP fam) j : Int) else 0) -
      (((famP fam).c : Int) * kOf (famP fam) j i k - (famP fam).s * ua)| ≤ 10 ^ 9
    have a1 := abs_le.mp hjb1; have a2 := abs_le.mp hva
    exact abs_le.mpr ⟨by linarith only [a1.1, a2.2], by linarith only [a1.2, a2.1]⟩
  · change |((famP fam).s : Int) * ub| ≤ 10 ^ 9
    linarith only [hvb]

lemma polyZOf_real (fam : Family) (rc : RawCell) {j i k : Nat}
    (hj : j < 4) (hi : 1 ≤ i) (t : ℝ) :
    let tr := fam.triple
    let kp : ℝ × ℝ := ((i : ℝ) / 32, (k : ℝ) / 32)
    let pz := polyZOf (famP fam) rc j i k
    let K : ℝ := (kOf (famP fam) j i k : ℝ)
    let reg := rc.toCellRow.toCountRegion
    (reg.L (roundedZ tr.g tr.ν tr.wbar (caseOfNat j) kp t)).1 =
      ((pz.l0a : ℝ) + (pz.l0b : ℝ) * t) / (10 ^ 9 * K) ∧
    (reg.L (roundedZ tr.g tr.ν tr.wbar (caseOfNat j) kp t)).2 =
      ((pz.l1a : ℝ) + (pz.l1b : ℝ) * t) / (10 ^ 9 * K) ∧
    (roundedD tr.g tr.ν tr.wbar (caseOfNat j) kp t).1 =
      ((pz.d0a : ℝ) + (pz.d0b : ℝ) * t + (pz.d0c : ℝ) * t ^ 2) / (100 * K) ∧
    (roundedD tr.g tr.ν tr.wbar (caseOfNat j) kp t).2 =
      ((pz.d1a : ℝ) + (pz.d1b : ℝ) * t + (pz.d1c : ℝ) * t ^ 2) / (100 * K) := by
  dsimp only
  have hK : (kOf (famP fam) j i k : ℝ) ≠ 0 := by exact_mod_cast (kOf_pos fam j i k hi).ne'
  have hH := roundedH_eq fam (k := k) hj hi t
  rcases famP_triple fam with ⟨hg, hν, hw⟩
  have haff : ∀ (cc ch cu : Int) (z : ℝ × ℝ),
      mkAffineCoeff cc ch cu z = ((cc : ℝ) + (ch : ℝ) * z.1 + (cu : ℝ) * z.2) / 10 ^ 9 := by
    intro cc ch cu z
    simp [mkAffineCoeff, coeffDenom]; norm_num
  interval_cases j <;>
    simp only [CountRegion.L, CellRow.toCountRegion, RawCell.toCellRow, haff,
      roundedZ, roundedD, roundedV, roundedU, roundedJ0, roundedJ1, caseOfNat, polyZOf,
      ↓reduceIte, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.le_refl,
      show ¬ (2 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega, show 2 ≤ 3 by omega] <;>
    simp only [caseOfNat] at hH <;>
    rw [hH, hg] <;> (try rw [hν]) <;> (try rw [hw]) <;>
    push_cast <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    field_simp [hK] <;>
    try ring

lemma seg_priceAt_interp (seg : SegRow) {t0 t1 : Nat} (ht0 : seg.t0 = t0) (ht1 : seg.t1 = t1)
    (hlt : t0 < t1) (t : ℝ) :
    let lam := (t - (t0 : ℝ) / 10 ^ 8) / ((t1 : ℝ) / 10 ^ 8 - (t0 : ℝ) / 10 ^ 8)
    seg.priceAt t = ((1 - lam) * (seg.p0 : ℝ) + lam * (seg.p1 : ℝ)) / 10 ^ 12 := by
  dsimp only
  unfold SegRow.priceAt SegRow.tLoReal SegRow.tHiReal SegRow.pLoReal SegRow.pHiReal spendDenom priceDenom
  rw [ht0, ht1]
  have hd : (t1 : ℝ) - (t0 : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
  push_cast
  field_simp [hd]
  try ring

private lemma bernstein_cubic_id (q0 q1 q2 q3 τ0 τ1 lam : ℝ) :
    let t := ((1 - lam) * τ0 + lam * τ1) / 200
    8000000 * (q0 + q1 * t + q2 * t ^ 2 + q3 * t ^ 3) =
    (q0 * 8000000 + q1 * (40000 * τ0) + q2 * (200 * (τ0 * τ0)) +
      q3 * (τ0 * τ0 * τ0)) * (1 - lam) ^ 3 +
    (q0 * 24000000 + q1 * (40000 * (τ0 + τ0 + τ1)) +
      q2 * (200 * (τ0 * (τ0 + (τ1 + τ1)))) + q3 * (3 * (τ0 * τ0 * τ1))) *
      (lam * (1 - lam) ^ 2) +
    (q0 * 24000000 + q1 * (40000 * (τ0 + (τ1 + τ1))) +
      q2 * (200 * (τ1 * (τ0 + τ0 + τ1))) + q3 * (3 * (τ0 * (τ1 * τ1)))) *
      (lam ^ 2 * (1 - lam)) +
    (q0 * 8000000 + q1 * (40000 * τ1) + q2 * (200 * (τ1 * τ1)) +
      q3 * (τ1 * τ1 * τ1)) * lam ^ 3 := by
  dsimp only; ring

private lemma bernstein_rhs_id (r0 r1 lam : ℝ) :
    (1 - lam) * r0 + lam * r1 =
    r0 * (1 - lam) ^ 3 + (2 * r0 + r1) * (lam * (1 - lam) ^ 2) +
    (r0 + 2 * r1) * (lam ^ 2 * (1 - lam)) + r1 * lam ^ 3 := by
  ring

private lemma price_scale_id
    (xl0a xl0b xl1a xl1b xd0a xd0b xd0c xd1a xd1b xd1c
     yl0a yl0b yl1a yl1b yd0a yd0b yd0c yd1a yd1b yd1c
     K1 K2 t : ℝ) (hK1 : K1 ≠ 0) (hK2 : K2 ≠ 0) :
    (2 * t +
      ((xl0a + xl0b * t) / (10 ^ 9 * K1) * ((yd0a + yd0b * t + yd0c * t ^ 2) / (100 * K2)) +
       (xl1a + xl1b * t) / (10 ^ 9 * K1) * ((yd1a + yd1b * t + yd1c * t ^ 2) / (100 * K2))) +
      ((yl0a + yl0b * t) / (10 ^ 9 * K2) * ((xd0a + xd0b * t + xd0c * t ^ 2) / (100 * K1)) +
       (yl1a + yl1b * t) / (10 ^ 9 * K2) * ((xd1a + xd1b * t + xd1c * t ^ 2) / (100 * K1))) +
      2 / 10 ^ 6 * t) * (8 * 10 ^ 17 * (K1 * K2)) =
    8000000 * (
      ((xl0a * yd0a + xl1a * yd1a) + (yl0a * xd0a + yl1a * xd1a)) +
      (((xl0a * yd0b + xl0b * yd0a) + (xl1a * yd1b + xl1b * yd1a)) +
       ((yl0a * xd0b + yl0b * xd0a) + (yl1a * xd1b + yl1b * xd1a)) +
       200000200000 * (K1 * K2)) * t +
      (((xl0a * yd0c + xl0b * yd0b) + (xl1a * yd1c + xl1b * yd1b)) +
       ((yl0a * xd0c + yl0b * xd0b) + (yl1a * xd1c + yl1b * xd1b))) * t ^ 2 +
      ((xl0b * yd0c + xl1b * yd1c) + (yl0b * xd0c + yl1b * xd1c)) * t ^ 3) := by
  field_simp [hK1, hK2]
  ring

lemma checkPricePair_sound (fam : Family) (rc : RawCell) {j : Nat} (hj : j < 4)
    (cd1 cd2 : Cand) (s1 s2 : Series) (seg1 seg2 : SegRow) {gLo gHi m : Nat}
    (hl1 : rc.c0.natAbs + rc.c1.natAbs + (rc.h0.natAbs + rc.h1.natAbs) +
           (rc.u0.natAbs + rc.u1.natAbs) ≤ 40000000000)
    (hi1_lo : 1 ≤ cd1.i) (hi1_hi : cd1.i ≤ 1200) (hK1 : kOf (famP fam) j cd1.i cd1.k ≤ 4000000)
    (hi2_lo : 1 ≤ cd2.i) (hi2_hi : cd2.i ≤ 1200) (hK2 : kOf (famP fam) j cd2.i cd2.k ≤ 4000000)
    (hp01 : s1.p0v < 2 ^ (67 * 128) ∧ ∀ r < 67, lane s1.p0v r < 2 ^ 40)
    (hp11 : s1.p1v < 2 ^ (67 * 128) ∧ ∀ r < 67, lane s1.p1v r < 2 ^ 40)
    (hp02 : s2.p0v < 2 ^ (67 * 128) ∧ ∀ r < 67, lane s2.p0v r < 2 ^ 40)
    (hp12 : s2.p1v < 2 ^ (67 * 128) ∧ ∀ r < 67, lane s2.p1v r < 2 ^ 40)
    (hm1 : gLo ≤ m) (hm2 : m < gHi) (hhi : gHi ≤ 67)
    (hseg1_t0 : seg1.t0 = gridTau m * 500000) (hseg1_t1 : seg1.t1 = gridTau (m + 1) * 500000)
    (hseg2_t0 : seg2.t0 = gridTau m * 500000) (hseg2_t1 : seg2.t1 = gridTau (m + 1) * 500000)
    (hseg1_p0 : lane s1.p0v m = seg1.p0) (hseg1_p1 : lane s1.p1v m = seg1.p1)
    (hseg2_p0 : lane s2.p0v m = seg2.p0) (hseg2_p1 : lane s2.p1v m = seg2.p1)
    (hok : checkPricePair swarC
      (mkLoaded (famP fam) rc.toVecMod j cd1 s1)
      (mkLoaded (famP fam) rc.toVecMod j cd2 s2)
      (Nat.mul (kOf (famP fam) j cd1.i cd1.k) (kOf (famP fam) j cd2.i cd2.k))
      (rangeSign cSign67 gLo gHi) = true)
    {t : ℝ}
    (ht0 : (gridTau m * 500000 : Nat) / (10 ^ 8 : ℝ) ≤ t)
    (ht1 : t ≤ (gridTau (m + 1) * 500000 : Nat) / (10 ^ 8 : ℝ)) :
    RoundedPriceIneqWithMargin fam.triple.g fam.triple.ν fam.triple.wbar (caseOfNat j)
      rc.toCellRow.toCountRegion t
      ((cd1.i : ℝ) / 32, (cd1.k : ℝ) / 32) ((cd2.i : ℝ) / 32, (cd2.k : ℝ) / 32)
      (seg1.priceAt t) (seg2.priceAt t) ((2 : ℝ) / 10 ^ 6 * t) := by
  set fp := famP fam
  set x := mkLoaded fp rc.toVecMod j cd1 s1
  set y := mkLoaded fp rc.toVecMod j cd2 s2
  set px := polyZOf fp rc j cd1.i cd1.k
  set py := polyZOf fp rc j cd2.i cd2.k
  set K1 := kOf fp j cd1.i cd1.k
  set K2 := kOf fp j cd2.i cd2.k
  set K12 := K1 * K2
  have hmx : LoadedModRep x px := mkLoaded_modRep fp rc j cd1 s1 hl1
  have hmy : LoadedModRep y py := mkLoaded_modRep fp rc j cd2 s2 hl1
  have hbx : PolyZBounded px := polyZOf_bounded fam rc hj hi1_hi hK1 hl1
  have hby : PolyZBounded py := polyZOf_bounded fam rc hj hi2_hi hK2 hl1
  clear hl1
  rcases hmx with ⟨xl0a, xl0b, xl1a, xl1b, xd0a, xd0b, xd0c, xd1a, xd1b, xd1c⟩
  rcases hmy with ⟨yl0a, yl0b, yl1a, yl1b, yd0a, yd0b, yd0c, yd1a, yd1b, yd1c⟩
  rcases hbx with ⟨bxl0a, bxl0b, bxl1a, bxl1b, bxd0a, bxd0b, bxd0c, bxd1a, bxd1b, bxd1c⟩
  rcases hby with ⟨byl0a, byl0b, byl1a, byl1b, byd0a, byd0b, byd0c, byd1a, byd1b, byd1c⟩
  set q0 : Int := (px.l0a * py.d0a + px.l1a * py.d1a) + (py.l0a * px.d0a + py.l1a * px.d1a)
  set q1 : Int := ((px.l0a * py.d0b + px.l0b * py.d0a) + (px.l1a * py.d1b + px.l1b * py.d1a)) +
    ((py.l0a * px.d0b + py.l0b * px.d0a) + (py.l1a * px.d1b + py.l1b * px.d1a)) +
    200000200000 * (K12 : Int)
  set q2 : Int := ((px.l0a * py.d0c + px.l0b * py.d0b) + (px.l1a * py.d1c + px.l1b * py.d1b)) +
    ((py.l0a * px.d0c + py.l0b * px.d0b) + (py.l1a * px.d1c + py.l1b * px.d1b))
  set q3 : Int := (px.l0b * py.d0c + px.l1b * py.d1c) + (py.l0b * px.d0c + py.l1b * px.d1c)
  have hK12 : K12 ≤ 16000000000000 := by
    calc K1 * K2 ≤ 4000000 * 4000000 := Nat.mul_le_mul hK1 hK2
      _ = 16000000000000 := by norm_num
  have hK12z : (K12 : Int) ≤ 16000000000000 := by exact_mod_cast hK12
  have hprod : ∀ a b : Int, |a| ≤ 4 * 10 ^ 17 → |b| ≤ 10 ^ 9 → |a * b| ≤ 4 * 10 ^ 26 := by
    intro a b ha hb
    rw [abs_mul]
    calc |a| * |b| ≤ (4 * 10 ^ 17) * 10 ^ 9 := mul_le_mul ha hb (abs_nonneg _) (by norm_num)
      _ = 4 * 10 ^ 26 := by norm_num
  have hq0_b : |q0| < 2 ^ 95 := by
    have p1 := abs_le.mp (hprod _ _ bxl0a byd0a)
    have p2 := abs_le.mp (hprod _ _ bxl1a byd1a)
    have p3 := abs_le.mp (hprod _ _ byl0a bxd0a)
    have p4 := abs_le.mp (hprod _ _ byl1a bxd1a)
    exact abs_lt.mpr ⟨by dsimp [q0]; linarith only [p1.1, p2.1, p3.1, p4.1],
                      by dsimp [q0]; linarith only [p1.2, p2.2, p3.2, p4.2]⟩
  have hq1_b : |q1| < 2 ^ 95 := by
    have p1 := abs_le.mp (hprod _ _ bxl0a byd0b)
    have p2 := abs_le.mp (hprod _ _ bxl0b byd0a)
    have p3 := abs_le.mp (hprod _ _ bxl1a byd1b)
    have p4 := abs_le.mp (hprod _ _ bxl1b byd1a)
    have p5 := abs_le.mp (hprod _ _ byl0a bxd0b)
    have p6 := abs_le.mp (hprod _ _ byl0b bxd0a)
    have p7 := abs_le.mp (hprod _ _ byl1a bxd1b)
    have p8 := abs_le.mp (hprod _ _ byl1b bxd1a)
    have hK0 : (0 : Int) ≤ K12 := Nat.cast_nonneg _
    exact abs_lt.mpr
      ⟨by dsimp [q1]; linarith only [p1.1, p2.1, p3.1, p4.1, p5.1, p6.1, p7.1, p8.1, hK0],
       by dsimp [q1]; linarith only [p1.2, p2.2, p3.2, p4.2, p5.2, p6.2, p7.2, p8.2, hK12z]⟩
  have hq2_b : |q2| < 2 ^ 95 := by
    have p1 := abs_le.mp (hprod _ _ bxl0a byd0c)
    have p2 := abs_le.mp (hprod _ _ bxl0b byd0b)
    have p3 := abs_le.mp (hprod _ _ bxl1a byd1c)
    have p4 := abs_le.mp (hprod _ _ bxl1b byd1b)
    have p5 := abs_le.mp (hprod _ _ byl0a bxd0c)
    have p6 := abs_le.mp (hprod _ _ byl0b bxd0b)
    have p7 := abs_le.mp (hprod _ _ byl1a bxd1c)
    have p8 := abs_le.mp (hprod _ _ byl1b bxd1b)
    exact abs_lt.mpr
      ⟨by dsimp [q2]; linarith only [p1.1, p2.1, p3.1, p4.1, p5.1, p6.1, p7.1, p8.1],
       by dsimp [q2]; linarith only [p1.2, p2.2, p3.2, p4.2, p5.2, p6.2, p7.2, p8.2]⟩
  have hq3_b : |q3| < 2 ^ 95 := by
    have p1 := abs_le.mp (hprod _ _ bxl0b byd0c)
    have p2 := abs_le.mp (hprod _ _ bxl1b byd1c)
    have p3 := abs_le.mp (hprod _ _ byl0b bxd0c)
    have p4 := abs_le.mp (hprod _ _ byl1b bxd1c)
    exact abs_lt.mpr ⟨by dsimp [q3]; linarith only [p1.1, p2.1, p3.1, p4.1],
                      by dsimp [q3]; linarith only [p1.2, p2.2, p3.2, p4.2]⟩
  have mq0 : ModRep _ q0 :=
    modRep_add (modRep_add (modRep_mul xl0a yd0a) (modRep_mul xl1a yd1a))
               (modRep_add (modRep_mul yl0a xd0a) (modRep_mul yl1a xd1a))
  have mq1 : ModRep _ q1 := modRep_add
    (modRep_add
      (modRep_add (modRep_add (modRep_mul xl0a yd0b) (modRep_mul xl0b yd0a))
                  (modRep_add (modRep_mul xl1a yd1b) (modRep_mul xl1b yd1a)))
      (modRep_add (modRep_add (modRep_mul yl0a xd0b) (modRep_mul yl0b xd0a))
                  (modRep_add (modRep_mul yl1a xd1b) (modRep_mul yl1b xd1a))))
    (modRep_mul (modRep_nat 200000200000) (modRep_nat K12))
  have mq2 : ModRep _ q2 := modRep_add
    (modRep_add (modRep_add (modRep_mul xl0a yd0c) (modRep_mul xl0b yd0b))
                (modRep_add (modRep_mul xl1a yd1c) (modRep_mul xl1b yd1b)))
    (modRep_add (modRep_add (modRep_mul yl0a xd0c) (modRep_mul yl0b xd0b))
                (modRep_add (modRep_mul yl1a xd1c) (modRep_mul yl1b xd1b)))
  have mq3 : ModRep _ q3 :=
    modRep_add (modRep_add (modRep_mul xl0b yd0c) (modRep_mul xl1b yd1c))
               (modRep_add (modRep_mul yl0b xd0c) (modRep_mul yl1b xd1c))
  have hu0 := modRep_unbias mq0 (abs_lt.mp hq0_b).1.le (abs_lt.mp hq0_b).2
  have hu1 := modRep_unbias mq1 (abs_lt.mp hq1_b).1.le (abs_lt.mp hq1_b).2
  have hu2 := modRep_unbias mq2 (abs_lt.mp hq2_b).1.le (abs_lt.mp hq2_b).2
  have hu3 := modRep_unbias mq3 (abs_lt.mp hq3_b).1.le (abs_lt.mp hq3_b).2
  change checkPricePair swarC x y K12 (rangeSign cSign67 gLo gHi) = true at hok
  dsimp only [checkPricePair, swarC] at hok
  have hsw := checkPriceSWAR_sound hu0 hu1 hu2 hu3 hK12 hp01 hp02 hp11 hp12 hm1 hm2 hhi hok
  have hm : m < 67 := by omega
  have hb0 := hsw 0 (by omega)
  have hb1 := hsw 1 (by omega)
  have hb2 := hsw 2 (by omega)
  have hb3 := hsw 3 (by omega)
  set τ0 : Nat := gridTau m
  set τ1 : Nat := gridTau (m + 1)
  have hdiv : ∀ b : Nat, (b * 67 + m) / 67 = b ∧ (b * 67 + m) % 67 = m := fun b => by omega
  simp only [vb0Fn, vb1Fn, vb2Fn, vb3Fn, nat_div_eq, nat_mod_eq, Nat.beq_eq, decide_eq_true_eq, nat_add_eq, nat_mul_eq,
    (hdiv 0).1, (hdiv 0).2, (hdiv 1).1, (hdiv 1).2, (hdiv 2).1, (hdiv 2).2, (hdiv 3).1, (hdiv 3).2,
    ↓reduceIte, Nat.reduceEqDiff, hseg1_p0, hseg1_p1, hseg2_p0, hseg2_p1] at hb0 hb1 hb2 hb3
  have hb0r : (q0 : ℝ) * 8000000 + (q1 : ℝ) * (40000 * τ0) + (q2 : ℝ) * (200 * (τ0 * τ0)) +
      (q3 : ℝ) * (τ0 * τ0 * τ0) ≤
      800000 * (K12 : ℝ) * ((seg1.p0 : ℝ) + seg2.p0) := by exact_mod_cast hb0
  have hb1r : (q0 : ℝ) * 24000000 + (q1 : ℝ) * (40000 * (τ0 + τ0 + τ1)) +
      (q2 : ℝ) * (200 * (τ0 * (τ0 + (τ1 + τ1)))) + (q3 : ℝ) * (3 * (τ0 * τ0 * τ1)) ≤
      2 * (800000 * (K12 : ℝ) * ((seg1.p0 : ℝ) + seg2.p0)) +
        800000 * (K12 : ℝ) * ((seg1.p1 : ℝ) + seg2.p1) := by exact_mod_cast hb1
  have hb2r : (q0 : ℝ) * 24000000 + (q1 : ℝ) * (40000 * (τ0 + (τ1 + τ1))) +
      (q2 : ℝ) * (200 * (τ1 * (τ0 + τ0 + τ1))) + (q3 : ℝ) * (3 * (τ0 * (τ1 * τ1))) ≤
      800000 * (K12 : ℝ) * ((seg1.p0 : ℝ) + seg2.p0) +
        2 * (800000 * (K12 : ℝ) * ((seg1.p1 : ℝ) + seg2.p1)) := by exact_mod_cast hb2
  have hb3r : (q0 : ℝ) * 8000000 + (q1 : ℝ) * (40000 * τ1) + (q2 : ℝ) * (200 * (τ1 * τ1)) +
      (q3 : ℝ) * (τ1 * τ1 * τ1) ≤
      800000 * (K12 : ℝ) * ((seg1.p1 : ℝ) + seg2.p1) := by exact_mod_cast hb3
  have hτlt : τ0 < τ1 := gridTau_strictMono (Nat.lt_succ_self m)
  have htlt : τ0 * 500000 < τ1 * 500000 := by omega
  have hdiff : (0 : ℝ) < ((τ1 * 500000 : Nat) : ℝ) / 10 ^ 8 - ((τ0 * 500000 : Nat) : ℝ) / 10 ^ 8 := by
    have : ((τ0 * 500000 : Nat) : ℝ) < ((τ1 * 500000 : Nat) : ℝ) := by exact_mod_cast htlt
    linarith only [this]
  set lam : ℝ := (t - ((τ0 * 500000 : Nat) : ℝ) / 10 ^ 8) /
    (((τ1 * 500000 : Nat) : ℝ) / 10 ^ 8 - ((τ0 * 500000 : Nat) : ℝ) / 10 ^ 8)
  have hl0 : 0 ≤ lam := div_nonneg (by linarith only [ht0]) hdiff.le
  have hl1' : 0 ≤ 1 - lam := by
    have : lam ≤ 1 := (div_le_one hdiff).mpr (by linarith only [ht1]); linarith only [this]
  have ht_eq : t = ((1 - lam) * (τ0 : ℝ) + lam * (τ1 : ℝ)) / 200 := by
    have h1 : t = (1 - lam) * (((τ0 * 500000 : Nat) : ℝ) / 10 ^ 8) +
        lam * (((τ1 * 500000 : Nat) : ℝ) / 10 ^ 8) :=
      affine_interp_eq (by linarith only [hdiff])
    rw [h1]; push_cast; ring
  have hp1_eq := seg_priceAt_interp seg1 hseg1_t0 hseg1_t1 htlt t
  have hp2_eq := seg_priceAt_interp seg2 hseg2_t0 hseg2_t1 htlt t
  dsimp only at hp1_eq hp2_eq
  have w0 : 0 ≤ (1 - lam) ^ 3 := pow_nonneg hl1' 3
  have w1 : 0 ≤ lam * (1 - lam) ^ 2 := mul_nonneg hl0 (pow_nonneg hl1' 2)
  have w2 : 0 ≤ lam ^ 2 * (1 - lam) := mul_nonneg (pow_nonneg hl0 2) hl1'
  have w3 : 0 ≤ lam ^ 3 := pow_nonneg hl0 3
  have hcomb :
      8000000 * ((q0 : ℝ) + (q1 : ℝ) * t + (q2 : ℝ) * t ^ 2 + (q3 : ℝ) * t ^ 3) ≤
      (1 - lam) * (800000 * (K12 : ℝ) * ((seg1.p0 : ℝ) + seg2.p0)) +
        lam * (800000 * (K12 : ℝ) * ((seg1.p1 : ℝ) + seg2.p1)) := by
    have c0 := mul_le_mul_of_nonneg_right hb0r w0
    have c1 := mul_le_mul_of_nonneg_right hb1r w1
    have c2 := mul_le_mul_of_nonneg_right hb2r w2
    have c3 := mul_le_mul_of_nonneg_right hb3r w3
    have hlhs_id := bernstein_cubic_id (q0 : ℝ) (q1 : ℝ) (q2 : ℝ) (q3 : ℝ) (τ0 : ℝ) (τ1 : ℝ) lam
    dsimp only at hlhs_id
    rw [← ht_eq] at hlhs_id
    have hrhs_id := bernstein_rhs_id
      (800000 * (K12 : ℝ) * ((seg1.p0 : ℝ) + seg2.p0))
      (800000 * (K12 : ℝ) * ((seg1.p1 : ℝ) + seg2.p1)) lam
    rw [hlhs_id, hrhs_id]
    exact add_le_add (add_le_add (add_le_add c0 c1) c2) c3
  rcases polyZOf_real fam rc (k := cd1.k) hj hi1_lo t with ⟨rx0, rx1, rxd0, rxd1⟩
  rcases polyZOf_real fam rc (k := cd2.k) hj hi2_lo t with ⟨ry0, ry1, ryd0, ryd1⟩
  have hK1p : (0 : ℝ) < (K1 : ℝ) := by exact_mod_cast kOf_pos fam j cd1.i cd1.k hi1_lo
  have hK2p : (0 : ℝ) < (K2 : ℝ) := by exact_mod_cast kOf_pos fam j cd2.i cd2.k hi2_lo
  unfold RoundedPriceIneqWithMargin pairDot
  rw [rx0, rx1, rxd0, rxd1, ry0, ry1, ryd0, ryd1, hp1_eq, hp2_eq]
  have hden : (0 : ℝ) < 8 * 10 ^ 17 * ((K1 : ℝ) * (K2 : ℝ)) :=
    mul_pos (by norm_num) (mul_pos hK1p hK2p)
  have hscale :
      (2 * t +
        (((px.l0a : ℝ) + px.l0b * t) / (10 ^ 9 * K1) *
          (((py.d0a : ℝ) + py.d0b * t + py.d0c * t ^ 2) / (100 * K2)) +
         ((px.l1a : ℝ) + px.l1b * t) / (10 ^ 9 * K1) *
          (((py.d1a : ℝ) + py.d1b * t + py.d1c * t ^ 2) / (100 * K2))) +
        (((py.l0a : ℝ) + py.l0b * t) / (10 ^ 9 * K2) *
          (((px.d0a : ℝ) + px.d0b * t + px.d0c * t ^ 2) / (100 * K1)) +
         ((py.l1a : ℝ) + py.l1b * t) / (10 ^ 9 * K2) *
          (((px.d1a : ℝ) + px.d1b * t + px.d1c * t ^ 2) / (100 * K1))) +
        2 / 10 ^ 6 * t) * (8 * 10 ^ 17 * ((K1 : ℝ) * (K2 : ℝ))) =
      8000000 * ((q0 : ℝ) + (q1 : ℝ) * t + (q2 : ℝ) * t ^ 2 + (q3 : ℝ) * t ^ 3) := by
    have h := price_scale_id
      px.l0a px.l0b px.l1a px.l1b px.d0a px.d0b px.d0c px.d1a px.d1b px.d1c
      py.l0a py.l0b py.l1a py.l1b py.d0a py.d0b py.d0c py.d1a py.d1b py.d1c
      K1 K2 t hK1p.ne' hK2p.ne'
    dsimp only [q0, q1, q2, q3, K12]
    push_cast
    exact h
  have hscale_r :
      (((1 - lam) * (seg1.p0 : ℝ) + lam * (seg1.p1 : ℝ)) / 10 ^ 12 +
       ((1 - lam) * (seg2.p0 : ℝ) + lam * (seg2.p1 : ℝ)) / 10 ^ 12) *
        (8 * 10 ^ 17 * ((K1 : ℝ) * (K2 : ℝ))) =
      (1 - lam) * (800000 * (K12 : ℝ) * ((seg1.p0 : ℝ) + seg2.p0)) +
        lam * (800000 * (K12 : ℝ) * ((seg1.p1 : ℝ) + seg2.p1)) := by
    dsimp only [K12]; push_cast; ring
  have hmul_le :
      (2 * t +
        (((px.l0a : ℝ) + px.l0b * t) / (10 ^ 9 * K1) *
          (((py.d0a : ℝ) + py.d0b * t + py.d0c * t ^ 2) / (100 * K2)) +
         ((px.l1a : ℝ) + px.l1b * t) / (10 ^ 9 * K1) *
          (((py.d1a : ℝ) + py.d1b * t + py.d1c * t ^ 2) / (100 * K2))) +
        (((py.l0a : ℝ) + py.l0b * t) / (10 ^ 9 * K2) *
          (((px.d0a : ℝ) + px.d0b * t + px.d0c * t ^ 2) / (100 * K1)) +
         ((py.l1a : ℝ) + py.l1b * t) / (10 ^ 9 * K2) *
          (((px.d1a : ℝ) + px.d1b * t + px.d1c * t ^ 2) / (100 * K1))) +
        2 / 10 ^ 6 * t) ≤
      (((1 - lam) * (seg1.p0 : ℝ) + lam * (seg1.p1 : ℝ)) / 10 ^ 12 +
       ((1 - lam) * (seg2.p0 : ℝ) + lam * (seg2.p1 : ℝ)) / 10 ^ 12) :=
    le_of_mul_le_mul_right (by rw [hscale, hscale_r]; exact hcomb) hden
  exact le_sub_iff_add_le.mpr hmul_le

set_option maxHeartbeats 800000 in
lemma checkFeePair_sound (fam : Family) {j : Nat} (hj : j < 4)
    (x y : LoadedCand) (seg1 seg2 : SegRow) {gLo gHi m : Nat}
    (hxK : x.K = kOf (famP fam) j x.i x.k) (hxW : x.wr = wRest (famP fam) x.i x.k)
    (hyK : y.K = kOf (famP fam) j y.i y.k) (hyW : y.wr = wRest (famP fam) y.i y.k)
    (hK1 : x.K ≤ 4000000) (hK2 : y.K ≤ 4000000)
    (hi2 : 32 ≤ y.i) (hi12 : y.i ≤ x.i) (hi1 : x.i ≤ y.i + 32)
    (hk12 : y.k ≤ x.k) (hk1 : x.k ≤ y.k + 32) (hki2 : y.k ≤ y.i) (hki1 : x.k ≤ x.i)
    (hdp01 : x.s.dp0v < 2 ^ (67 * 128) ∧ ∀ r < 67, lane x.s.dp0v r < 2 ^ 56)
    (hdp11 : x.s.dp1v < 2 ^ (67 * 128) ∧ ∀ r < 67, lane x.s.dp1v r < 2 ^ 56)
    (hdp02 : y.s.dp0v < 2 ^ (67 * 128) ∧ ∀ r < 67, lane y.s.dp0v r < 2 ^ 56)
    (hdp12 : y.s.dp1v < 2 ^ (67 * 128) ∧ ∀ r < 67, lane y.s.dp1v r < 2 ^ 56)
    (hf01 : x.s.f0v < 2 ^ (67 * 128) ∧ ∀ r < 67, lane x.s.f0v r < 2 ^ 40)
    (hf11 : x.s.f1v < 2 ^ (67 * 128) ∧ ∀ r < 67, lane x.s.f1v r < 2 ^ 40)
    (hf02 : y.s.f0v < 2 ^ (67 * 128) ∧ ∀ r < 67, lane y.s.f0v r < 2 ^ 40)
    (hf12 : y.s.f1v < 2 ^ (67 * 128) ∧ ∀ r < 67, lane y.s.f1v r < 2 ^ 40)
    (hm1 : gLo ≤ m) (hm2 : m < gHi) (hhi : gHi ≤ 67)
    (hseg1_t0 : seg1.t0 = gridTau m * 500000) (hseg1_t1 : seg1.t1 = gridTau (m + 1) * 500000)
    (hseg2_t0 : seg2.t0 = gridTau m * 500000) (hseg2_t1 : seg2.t1 = gridTau (m + 1) * 500000)
    (hl_dp01 : lane x.s.dp0v m = dTau (famP fam) j (gridTau m) * seg1.p0)
    (hl_dp11 : lane x.s.dp1v m = dTau (famP fam) j (gridTau m) * seg1.p1)
    (hl_dp02 : lane y.s.dp0v m = dTau (famP fam) j (gridTau m) * seg2.p0)
    (hl_dp12 : lane y.s.dp1v m = dTau (famP fam) j (gridTau m) * seg2.p1)
    (hl_f01 : lane x.s.f0v m = s2Tau (gridTau (m + 1)) * gridTau m * seg1.fee)
    (hl_f11 : lane x.s.f1v m = s2Tau (gridTau (m + 1)) * gridTau (m + 1) * seg1.fee)
    (hl_f02 : lane y.s.f0v m = s2Tau (gridTau (m + 1)) * gridTau m * seg2.fee)
    (hl_f12 : lane y.s.f1v m = s2Tau (gridTau (m + 1)) * gridTau (m + 1) * seg2.fee)
    (hok : checkFeePair swarC (famP fam) x y (Nat.mul x.K y.K) (rangeSign cSign67 gLo gHi) = true)
    {t : ℝ} (htpos : 0 < t)
    (ht0 : (gridTau m * 500000 : Nat) / (10 ^ 8 : ℝ) ≤ t)
    (ht1 : t ≤ (gridTau (m + 1) * 500000 : Nat) / (10 ^ 8 : ℝ)) :
    RoundedFeeIneq fam.triple.g fam.triple.ν fam.triple.wbar (caseOfNat j) t
      ((x.i : ℝ) / 32, (x.k : ℝ) / 32) ((y.i : ℝ) / 32, (y.k : ℝ) / 32)
      (seg1.priceAt t) (seg2.priceAt t) seg1.feeReal seg2.feeReal := by
  unfold checkFeePair at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨hdc_le, hok0, hok1⟩
  set dc := distConst (famP fam) x.i x.k x.K x.wr y.i y.k y.K y.wr
  have hdc : dc ≤ 2 ^ 40 := by have := Nat.le_of_ble_eq_true hdc_le; dsimp [dc]; omega
  have hcD : 11 * dc < 2 ^ 44 := by omega
  have hcK : 30000 * (x.K * y.K) < 2 ^ 59 := by
    have : x.K * y.K ≤ 16000000000000 := Nat.mul_le_mul hK1 hK2
    omega
  dsimp only [swarC] at hok0 hok1
  have hi0 := checkFeeEnd_sound hcD hcK hdp01 hdp02 hf01 hf02 hm1 hm2 hhi hok0
  have hi1' := checkFeeEnd_sound hcD hcK hdp11 hdp12 hf11 hf12 hm1 hm2 hhi hok1
  rw [hl_dp01, hl_dp02, hl_f01, hl_f02] at hi0
  rw [hl_dp11, hl_dp12, hl_f11, hl_f12] at hi1'
  set τ0 := gridTau m
  set τ1 := gridTau (m + 1)
  set dt := dTau (famP fam) j τ0
  set s2 := s2Tau τ1
  set K12 : ℝ := (x.K : ℝ) * (y.K : ℝ)
  set mf : ℝ := min (seg1.fee : ℝ) (seg2.fee : ℝ)
  have e0 : 11 * (dc : ℝ) * (dt : ℝ) * |(seg1.p0 : ℝ) - (seg2.p0 : ℝ)| ≤
      30000 * K12 * ((s2 : ℝ) * (τ0 : ℝ) * mf) := by
    have hr : ((11 * dc : Nat) : ℝ) * |((dt * seg1.p0 : Nat) : ℝ) - ((dt * seg2.p0 : Nat) : ℝ)| ≤
        ((30000 * (x.K * y.K) : Nat) : ℝ) *
          min ((s2 * τ0 * seg1.fee : Nat) : ℝ) ((s2 * τ0 * seg2.fee : Nat) : ℝ) := by
      exact_mod_cast hi0
    push_cast at hr
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg dt),
        ← mul_min_of_nonneg _ _ (mul_nonneg (Nat.cast_nonneg (α := ℝ) s2) (Nat.cast_nonneg τ0))] at hr
    dsimp only [K12, mf]; linarith only [hr]
  have e1 : 11 * (dc : ℝ) * (dt : ℝ) * |(seg1.p1 : ℝ) - (seg2.p1 : ℝ)| ≤
      30000 * K12 * ((s2 : ℝ) * (τ1 : ℝ) * mf) := by
    have hr : ((11 * dc : Nat) : ℝ) * |((dt * seg1.p1 : Nat) : ℝ) - ((dt * seg2.p1 : Nat) : ℝ)| ≤
        ((30000 * (x.K * y.K) : Nat) : ℝ) *
          min ((s2 * τ1 * seg1.fee : Nat) : ℝ) ((s2 * τ1 * seg2.fee : Nat) : ℝ) := by
      exact_mod_cast hi1'
    push_cast at hr
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg dt),
        ← mul_min_of_nonneg _ _ (mul_nonneg (Nat.cast_nonneg (α := ℝ) s2) (Nat.cast_nonneg τ1))] at hr
    dsimp only [K12, mf]; linarith only [hr]
  have hτlt : τ0 < τ1 := gridTau_strictMono (Nat.lt_succ_self m)
  have hτ1_le : τ1 ≤ 132 := gridTau_le_132 (by omega)
  have htlt : τ0 * 500000 < τ1 * 500000 := by omega
  have hdiff : (0 : ℝ) < ((τ1 * 500000 : Nat) : ℝ) / 10 ^ 8 - ((τ0 * 500000 : Nat) : ℝ) / 10 ^ 8 := by
    have : ((τ0 * 500000 : Nat) : ℝ) < ((τ1 * 500000 : Nat) : ℝ) := by exact_mod_cast htlt
    linarith only [this]
  set lam : ℝ := (t - ((τ0 * 500000 : Nat) : ℝ) / 10 ^ 8) /
    (((τ1 * 500000 : Nat) : ℝ) / 10 ^ 8 - ((τ0 * 500000 : Nat) : ℝ) / 10 ^ 8)
  have hl0 : 0 ≤ lam := div_nonneg (by linarith only [ht0]) hdiff.le
  have hl1' : 0 ≤ 1 - lam := by
    have : lam ≤ 1 := (div_le_one hdiff).mpr (by linarith only [ht1]); linarith only [this]
  have ht_eq : (1 - lam) * (τ0 : ℝ) + lam * (τ1 : ℝ) = 200 * t := by
    have h1 : t = (1 - lam) * (((τ0 * 500000 : Nat) : ℝ) / 10 ^ 8) +
        lam * (((τ1 * 500000 : Nat) : ℝ) / 10 ^ 8) :=
      affine_interp_eq (by linarith only [hdiff])
    rw [h1]; push_cast; ring
  have ht0' : (τ0 : ℝ) / 200 ≤ t := by push_cast at ht0; linarith only [ht0]
  have ht1' : t ≤ (τ1 : ℝ) / 200 := by push_cast at ht1; linarith only [ht1]
  have htM : t ≤ 66 / 100 := by
    have : (τ1 : ℝ) ≤ 132 := by exact_mod_cast hτ1_le
    linarith only [ht1', this]
  have hp1_eq := seg_priceAt_interp seg1 hseg1_t0 hseg1_t1 htlt t
  have hp2_eq := seg_priceAt_interp seg2 hseg2_t0 hseg2_t1 htlt t
  dsimp only at hp1_eq hp2_eq
  have hpdiff : |seg1.priceAt t - seg2.priceAt t| ≤
      ((1 - lam) * |(seg1.p0 : ℝ) - seg2.p0| + lam * |(seg1.p1 : ℝ) - seg2.p1|) / 10 ^ 12 := by
    rw [hp1_eq, hp2_eq, show ((1 - lam) * (seg1.p0 : ℝ) + lam * seg1.p1) / 10 ^ 12 -
        ((1 - lam) * (seg2.p0 : ℝ) + lam * seg2.p1) / 10 ^ 12 =
        ((1 - lam) * ((seg1.p0 : ℝ) - seg2.p0) + lam * ((seg1.p1 : ℝ) - seg2.p1)) / 10 ^ 12 by ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 12)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    calc |(1 - lam) * ((seg1.p0 : ℝ) - seg2.p0) + lam * ((seg1.p1 : ℝ) - seg2.p1)|
        ≤ |(1 - lam) * ((seg1.p0 : ℝ) - seg2.p0)| + |lam * ((seg1.p1 : ℝ) - seg2.p1)| := abs_add_le _ _
      _ = (1 - lam) * |(seg1.p0 : ℝ) - seg2.p0| + lam * |(seg1.p1 : ℝ) - seg2.p1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hl1', abs_of_nonneg hl0]
  have hK1p : (0 : ℝ) < (x.K : ℝ) := by rw [hxK]; exact_mod_cast kOf_pos fam j x.i x.k (by omega)
  have hK2p : (0 : ℝ) < (y.K : ℝ) := by rw [hyK]; exact_mod_cast kOf_pos fam j y.i y.k (by omega)
  have hK12p : 0 < K12 := mul_pos hK1p hK2p
  have hD_le : (d0Of (famP fam) j : ℝ) - (d1Of (famP fam) j : ℝ) * t ≤ (dt : ℝ) / 200 := by
    rw [show (dt : ℝ) = _ from dTau_cast fam hj (by omega)]
    have hm' := mul_le_mul_of_nonneg_left ht0' (Nat.cast_nonneg (α := ℝ) (d1Of (famP fam) j))
    linarith only [hm']
  have hdist := listL1Dist_roundedRList fam hj hi2 hi12 hi1 hk12 hk1 hki2 hki1 htM
  rw [← hxK, ← hxW, ← hyK, ← hyW] at hdist
  have hdist_le :
      rivalListDist
        (roundedRList fam.triple.g fam.triple.ν fam.triple.wbar (caseOfNat j) ((x.i : ℝ) / 32, (x.k : ℝ) / 32) t)
        (roundedRList fam.triple.g fam.triple.ν fam.triple.wbar (caseOfNat j) ((y.i : ℝ) / 32, (y.k : ℝ) / 32) t) ≤
      (dt : ℝ) * (dc : ℝ) / (2400 * K12) := by
    unfold rivalListDist
    rw [hdist]
    have h1 : ((d0Of (famP fam) j : ℝ) - (d1Of (famP fam) j : ℝ) * t) * (dc : ℝ) ≤
        ((dt : ℝ) / 200) * (dc : ℝ) :=
      mul_le_mul_of_nonneg_right hD_le (Nat.cast_nonneg dc)
    have h2 : ((d0Of (famP fam) j : ℝ) - (d1Of (famP fam) j : ℝ) * t) * (dc : ℝ) / K12 / 12 ≤
        ((dt : ℝ) / 200) * (dc : ℝ) / K12 / 12 := by
      gcongr
    have h3 : ((dt : ℝ) / 200) * (dc : ℝ) / K12 / 12 = (dt : ℝ) * (dc : ℝ) / (2400 * K12) := by ring
    exact le_trans h2 h3.le
  have hcomb : 11 * (dc : ℝ) * (dt : ℝ) *
      ((1 - lam) * |(seg1.p0 : ℝ) - seg2.p0| + lam * |(seg1.p1 : ℝ) - seg2.p1|) ≤
      30000 * K12 * ((s2 : ℝ) * (200 * t) * mf) := by
    have c0 := mul_le_mul_of_nonneg_left e0 hl1'
    have c1 := mul_le_mul_of_nonneg_left e1 hl0
    rw [← ht_eq]
    linarith only [c0, c1]
  have hs2_le : (s2 : ℝ) / 132 ≤ max (1 / 2 : ℝ) (1 - t / sec7M) := by
    have hM : sec7M = 66 / 100 := by simp [sec7M, sec7MQ]
    rw [hM]
    dsimp [s2, s2Tau]
    rw [nmax_eq]
    change ((max 66 (132 - τ1) : Nat) : ℝ) / 132 ≤ _
    rw [Nat.cast_max, Nat.cast_sub hτ1_le]
    push_cast
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 132)]
    apply max_le
    · have : (1 / 2 : ℝ) ≤ max (1 / 2 : ℝ) (1 - t / (66 / 100)) := le_max_left _ _
      linarith only [this]
    · have : 1 - t / (66 / 100) ≤ max (1 / 2 : ℝ) (1 - t / (66 / 100)) := le_max_right _ _
      linarith only [this, ht1']
  have hmf_eq : min seg1.feeReal seg2.feeReal = mf / 10 ^ 8 := by
    unfold SegRow.feeReal
    rw [show (spendDenom : ℝ) = 10 ^ 8 by norm_num [spendDenom]]
    dsimp [mf]
    rcases le_total (seg1.fee : ℝ) (seg2.fee : ℝ) with h | h
    · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 10 ^ 8))]
    · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 10 ^ 8))]
  unfold RoundedFeeIneq FeeIneq
  rw [← sub_div, abs_div, abs_of_pos htpos, hmf_eq]
  have hstep1 :
      rivalListDist
        (roundedRList fam.triple.g fam.triple.ν fam.triple.wbar (caseOfNat j) ((x.i : ℝ) / 32, (x.k : ℝ) / 32) t)
        (roundedRList fam.triple.g fam.triple.ν fam.triple.wbar (caseOfNat j) ((y.i : ℝ) / 32, (y.k : ℝ) / 32) t) *
        (|seg1.priceAt t - seg2.priceAt t| / t) ≤
      ((dt : ℝ) * (dc : ℝ) / (2400 * K12)) *
        (((1 - lam) * |(seg1.p0 : ℝ) - seg2.p0| + lam * |(seg1.p1 : ℝ) - seg2.p1|) / 10 ^ 12 / t) := by
    exact mul_le_mul hdist_le (div_le_div_of_nonneg_right hpdiff htpos.le)
      (div_nonneg (abs_nonneg _) htpos.le)
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (mul_nonneg (by norm_num) hK12p.le))
  have hstep2 :
      ((dt : ℝ) * (dc : ℝ) / (2400 * K12)) *
        (((1 - lam) * |(seg1.p0 : ℝ) - seg2.p0| + lam * |(seg1.p1 : ℝ) - seg2.p1|) / 10 ^ 12 / t) ≤
      3 * (mf / 10 ^ 8) * ((s2 : ℝ) / 132) := by
    have hden : (0 : ℝ) < 11 * 2400 * K12 * 10 ^ 12 * t :=
      mul_pos (mul_pos (mul_pos (by norm_num) hK12p) (by norm_num)) htpos
    apply le_of_mul_le_mul_right _ hden
    have hl : ((dt : ℝ) * (dc : ℝ) / (2400 * K12)) *
        (((1 - lam) * |(seg1.p0 : ℝ) - seg2.p0| + lam * |(seg1.p1 : ℝ) - seg2.p1|) / 10 ^ 12 / t) *
        (11 * 2400 * K12 * 10 ^ 12 * t) =
        11 * (dc : ℝ) * (dt : ℝ) *
          ((1 - lam) * |(seg1.p0 : ℝ) - seg2.p0| + lam * |(seg1.p1 : ℝ) - seg2.p1|) := by
      field_simp [hK12p.ne', htpos.ne']; try ring
    have hr : 3 * (mf / 10 ^ 8) * ((s2 : ℝ) / 132) * (11 * 2400 * K12 * 10 ^ 12 * t) =
        30000 * K12 * ((s2 : ℝ) * (200 * t) * mf) := by ring
    rw [hl, hr]; exact hcomb
  have hstep3 : 3 * (mf / 10 ^ 8) * ((s2 : ℝ) / 132) ≤
      3 * (mf / 10 ^ 8) * max (1 / 2 : ℝ) (1 - t / sec7M) := by
    have hmf0 : 0 ≤ mf := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left hs2_le (mul_nonneg (by norm_num) (div_nonneg hmf0 (by norm_num)))
  exact le_trans hstep1 (le_trans hstep2 hstep3)

lemma roundedPriceIneqWithMargin_symm {g ν wbar : ℝ} {c : RoundedCase} {reg : CountRegion}
    {t : ℝ} {k1 k2 : ℝ × ℝ} {p1 p2 margin : ℝ}
    (h : RoundedPriceIneqWithMargin g ν wbar c reg t k1 k2 p1 p2 margin) :
    RoundedPriceIneqWithMargin g ν wbar c reg t k2 k1 p2 p1 margin := by
  unfold RoundedPriceIneqWithMargin at *; linarith

lemma roundedPriceIneq_of_margin {g ν wbar : ℝ} {c : RoundedCase} {reg : CountRegion}
    {t : ℝ} {k1 k2 : ℝ × ℝ} {p1 p2 : ℝ} (ht : 0 ≤ t)
    (h : RoundedPriceIneqWithMargin g ν wbar c reg t k1 k2 p1 p2 ((2 : ℝ) / 10 ^ 6 * t)) :
    RoundedPriceIneq g ν wbar c reg t k1 k2 p1 p2 := by
  unfold RoundedPriceIneqWithMargin at h
  unfold RoundedPriceIneq PriceIneq
  linarith

lemma listL1Dist_comm (r1 r2 : List ℝ) : listL1Dist r1 r2 = listL1Dist r2 r1 := by
  unfold listL1Dist
  rw [max_comm]
  exact Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

lemma roundedFeeIneq_symm {g ν wbar : ℝ} {c : RoundedCase} {t : ℝ}
    {k1 k2 : ℝ × ℝ} {p1 p2 f1 f2 : ℝ}
    (h : RoundedFeeIneq g ν wbar c t k1 k2 p1 p2 f1 f2) :
    RoundedFeeIneq g ν wbar c t k2 k1 p2 p1 f2 f1 := by
  unfold RoundedFeeIneq FeeIneq rivalListDist at *
  rwa [listL1Dist_comm, abs_sub_comm, min_comm]

end UL.Proof_clm_v4
