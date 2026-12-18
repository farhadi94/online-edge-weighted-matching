import UL.Stmt.clm_a4_count_plane_cover
import UL.Proof.clm_v4.SegSound
set_option autoImplicit false

/-! Soundness of `checkCellBasic`, `rangesOf`, `visitCell` (count-plane cover),
`roundCountSupport` candidate localization, and `checkCell` for `clm_v4`. -/

namespace UL.Proof_clm_v4

open UL UL.ClmV4

/-! ### Linking `RawCell` lists to `CellRow` lists -/

def intBeq : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.negSucc a, Int.negSucc b => Nat.beq a b
  | _, _ => false

lemma intBeq_eq {a b : Int} (h : intBeq a b = true) : a = b := by
  cases a <;> cases b <;> simp [intBeq] at h
  · rw [h]
  · rw [h]

def rawCellEq (rc : RawCell) (cr : CellRow) : Bool :=
  Bool.and (Nat.beq rc.a cr.a)
  (Bool.and (Nat.beq rc.b cr.b)
  (Bool.and (Nat.beq rc.h cr.h)
  (Bool.and (intBeq rc.c0 cr.c0)
  (Bool.and (intBeq rc.c1 cr.c1)
  (Bool.and (intBeq rc.h0 cr.h0)
  (Bool.and (intBeq rc.h1 cr.h1)
  (Bool.and (intBeq rc.u0 cr.u0)
            (intBeq rc.u1 cr.u1))))))))

def rawCellListEq : List RawCell → List CellRow → Bool
  | [], [] => true
  | r :: rs, c :: cs => Bool.and (rawCellEq r c) (rawCellListEq rs cs)
  | _, _ => false

lemma rawCellListEq_sound : ∀ (rs : List RawCell) (cs : List CellRow),
    rawCellListEq rs cs = true → cs = rs.map RawCell.toCellRow
  | [], [], _ => rfl
  | r :: rs, c :: cs, h => by
    simp only [rawCellListEq, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩
    simp only [rawCellEq, Bool.and_eq_true] at h1
    rcases h1 with ⟨ha, hb, hh, hc0, hc1, hh0, hh1, hu0, hu1⟩
    cases c
    simp only [List.map_cons, RawCell.toCellRow, List.cons.injEq, CellRow.mk.injEq]
    exact ⟨⟨(Nat.eq_of_beq_eq_true ha).symm, (Nat.eq_of_beq_eq_true hb).symm,
      (Nat.eq_of_beq_eq_true hh).symm, (intBeq_eq hc0).symm, (intBeq_eq hc1).symm,
      (intBeq_eq hh0).symm, (intBeq_eq hh1).symm, (intBeq_eq hu0).symm, (intBeq_eq hu1).symm⟩,
      rawCellListEq_sound rs cs h2⟩
  | [], _ :: _, h => by simp [rawCellListEq] at h
  | _ :: _, [], h => by simp [rawCellListEq] at h

lemma sideBOf_eq (a b h : Nat) :
    sideBOf a b h = if b = 64 ∧ a < 96 then 0 else h := by
  unfold sideBOf
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq]

@[simp] lemma cellRow_mk_sideB (a b h : Nat) (c0 c1 h0 h1 u0 u1 : Int) :
    (CellRow.mk a b h c0 c1 h0 h1 u0 u1).sideB = sideBOf a b h := by
  rw [sideBOf_eq]
  simp [CellRow.sideB, countDenom]

lemma toCellRow_sideB (rc : RawCell) :
    rc.toCellRow.sideB = sideBOf rc.a rc.b rc.h :=
  cellRow_mk_sideB rc.a rc.b rc.h rc.c0 rc.c1 rc.h0 rc.h1 rc.u0 rc.u1

/-! ### Affine functions on closed rectangles -/

lemma affine2_nonneg_of_corners {a0 a1 b0 b1 A B C x y : ℝ}
    (hx0 : a0 ≤ x) (hx1 : x ≤ a1) (hy0 : b0 ≤ y) (hy1 : y ≤ b1)
    (h00 : 0 ≤ A * a0 + B * b0 + C) (h01 : 0 ≤ A * a0 + B * b1 + C)
    (h10 : 0 ≤ A * a1 + B * b0 + C) (h11 : 0 ≤ A * a1 + B * b1 + C) :
    0 ≤ A * x + B * y + C := by
  rcases le_total 0 A with hA | hA <;> rcases le_total 0 B with hB | hB <;> nlinarith

lemma countRegionDenom_eq (fam : Family) (n0 n1 : ℝ) :
    320000 * countRegionDenom fam.triple n0 n1 =
      (100 + ((famP fam).s : ℝ)) * (famP fam).e * (32 * n0) +
      100 * (100 - ((famP fam).e : ℝ)) * (32 * n1) := by
  rcases famP_triple fam with ⟨hg, hν, _⟩
  unfold countRegionDenom
  rw [hg, hν]; ring

lemma countRegionDenom_pos (fam : Family) {n0 n1 : ℝ} (hn0 : 0 < n0) (hn1 : 0 ≤ n1) :
    0 < countRegionDenom fam.triple n0 n1 := by
  have hv := fam_triple_valid fam
  rcases hv with ⟨hg0, hg1, hν0, _, _⟩
  unfold countRegionDenom
  have h1 : 0 < (1 + fam.triple.ν) * fam.triple.g * n0 :=
    mul_pos (mul_pos (by linarith) hg0) hn0
  have h2 : 0 ≤ (1 - fam.triple.g) * n1 :=
    mul_nonneg (by linarith) hn1
  linarith

/-! ### `checkCellBasic` soundness -/

structure CellBasicSpec (fam : Family) (rc : RawCell) : Prop where
  h_valid : rc.h = 4 ∨ rc.h = 8 ∨ rc.h = 16 ∨ rc.h = 32
  a_mod : rc.a % rc.h = 0
  b_mod : rc.b % rc.h = 0
  a_ge : 64 ≤ rc.a
  b_ge : 32 ≤ rc.b
  b_lt : rc.b < 1000
  l1_le : rc.c0.natAbs + rc.c1.natAbs + (rc.h0.natAbs + rc.h1.natAbs) +
          (rc.u0.natAbs + rc.u1.natAbs) ≤ 40000000000
  is_rect : rc.toCellRow.toCountRegion.IsCountRectangle rc.toCellRow.omega
  valid : rc.toCellRow.toCountRegion.Valid fam.triple
  norm_le : rc.toCellRow.coeffL1Norm ≤ 40

lemma checkCornerAlpha_sound (fam : Family) (rc : RawCell) (i k : Nat)
    (h : checkCornerAlpha (famP fam) rc i k = true) :
    let e : ℝ := (famP fam).e
    let s : ℝ := (famP fam).s
    let D : ℝ := 100 + s - (famP fam).c
    let den : ℝ := (100 + s) * e * i + 100 * (100 - e) * k
    0 ≤ (rc.c0 : ℝ) * den + (rc.h0 : ℝ) * (3200 * D) + (rc.u0 : ℝ) * (den - e * D * i) ∧
    0 ≤ (rc.c1 : ℝ) * den + (rc.h1 : ℝ) * (3200 * D) + (rc.u1 : ℝ) * (den - e * D * i) := by
  dsimp only
  unfold checkCornerAlpha at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨hle, h0, h1⟩
  have hle' := Nat.le_of_ble_eq_true hle
  have d0 := dot3Nonneg_sound h0
  have d1 := dot3Nonneg_sound h1
  have hb := famP_bounds fam
  have he : (famP fam).e ≤ 100 := by omega
  have hc : (famP fam).c ≤ 100 + (famP fam).s := by omega
  set fp := famP fam
  set den : Nat := (100 + fp.s) * fp.e * i + 100 * (100 - fp.e) * k
  set D : Nat := 100 + fp.s - fp.c
  have hle'' : fp.e * D * i ≤ den := hle'
  have d0' : (0 : Int) ≤ rc.c0 * (den : Int) + rc.h0 * ((3200 * D : Nat) : Int) +
      rc.u0 * ((den - fp.e * D * i : Nat) : Int) := d0
  have d1' : (0 : Int) ≤ rc.c1 * (den : Int) + rc.h1 * ((3200 * D : Nat) : Int) +
      rc.u1 * ((den - fp.e * D * i : Nat) : Int) := d1
  have hD_r : (D : ℝ) = 100 + (fp.s : ℝ) - (fp.c : ℝ) := by
    dsimp [D, fp]; rw [Nat.cast_sub hc]; push_cast; rfl
  have hden_r : (den : ℝ) = (100 + (fp.s : ℝ)) * fp.e * i + 100 * (100 - (fp.e : ℝ)) * k := by
    dsimp [den, fp]; push_cast; rw [Nat.cast_sub he]; push_cast; rfl
  have hconv : ∀ (cc ch cu : Int),
      (0 : Int) ≤ cc * (den : Int) + ch * ((3200 * D : Nat) : Int) +
        cu * ((den - fp.e * D * i : Nat) : Int) →
      (0 : ℝ) ≤ (cc : ℝ) * (den : ℝ) + (ch : ℝ) * (3200 * (D : ℝ)) +
        (cu : ℝ) * ((den : ℝ) - (fp.e : ℝ) * (D : ℝ) * (i : ℝ)) := by
    intro cc ch cu hd
    have hdr : (0 : ℝ) ≤ ((cc * (den : Int) + ch * ((3200 * D : Nat) : Int) +
        cu * ((den - fp.e * D * i : Nat) : Int) : Int) : ℝ) := Int.cast_nonneg hd
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hdr
    rw [Nat.cast_sub hle''] at hdr
    push_cast at hdr
    exact hdr
  have r0 := hconv _ _ _ d0'
  have r1 := hconv _ _ _ d1'
  rw [hD_r, hden_r] at r0 r1
  exact ⟨r0, r1⟩

lemma checkCellBasic_sound (fam : Family) (rc : RawCell)
    (h : checkCellBasic (famP fam) rc = true) : CellBasicSpec fam rc := by
  unfold checkCellBasic at h
  simp only [Bool.and_eq_true, isValidH, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq,
    nat_mod_eq, nat_add_eq] at h
  rcases h with ⟨hh, ham, hbm, ha, hb, hblt, hl1, hc00, hc01, hc10, hc11⟩
  have hh_pos : 0 < rc.h := by rcases hh with h' | h' | h' | h' <;> rw [h'] <;> decide
  have hrect : rc.toCellRow.toCountRegion.IsCountRectangle rc.toCellRow.omega := by
    unfold CountRegion.IsCountRectangle IsCountRectangleBounds CellRow.toCountRegion
      CellRow.omega RawCell.toCellRow countDenom
    refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hh with h' | h' | h' | h' <;> rw [h']
      · exact ⟨3, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
    · refine ⟨(rc.a / rc.h : Nat), ?_⟩
      have : rc.a / rc.h * rc.h = rc.a := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ham)
      have hr : ((rc.a / rc.h : Nat) : ℝ) * (rc.h : ℝ) = (rc.a : ℝ) := by exact_mod_cast this
      dsimp only; rw [Int.cast_natCast, ← hr]; ring
    · refine ⟨(rc.b / rc.h : Nat), ?_⟩
      have : rc.b / rc.h * rc.h = rc.b := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hbm)
      have hr : ((rc.b / rc.h : Nat) : ℝ) * (rc.h : ℝ) = (rc.b : ℝ) := by exact_mod_cast this
      dsimp only; rw [Int.cast_natCast, ← hr]; ring
    · push_cast; ring
    · rw [cellRow_mk_sideB, sideBOf_eq]
      split_ifs
      · right; push_cast; ring
      · left; push_cast; ring
  have hvalid : rc.toCellRow.toCountRegion.Valid fam.triple := by
    unfold CountRegion.Valid
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [CellRow.toCountRegion, RawCell.toCellRow, countDenom]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) rc.h]
    · simp only [CellRow.toCountRegion, RawCell.toCellRow, cellRow_mk_sideB, countDenom]; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (sideBOf rc.a rc.b rc.h)]
    · intro p hp
      simp only [CountRegion.rect, Set.mem_prod, Set.mem_Icc, CellRow.toCountRegion,
        RawCell.toCellRow, countDenom] at hp
      have ha' : (0 : ℝ) < (rc.a : ℝ) := by exact_mod_cast (by clear hl1; omega : 0 < rc.a)
      have hb' : (0 : ℝ) ≤ (rc.b : ℝ) := Nat.cast_nonneg _
      push_cast at hp
      exact countRegionDenom_pos fam (by linarith) (by linarith)
    · intro p hp
      simp only [CountRegion.rect, Set.mem_prod, Set.mem_Icc, CellRow.toCountRegion,
        RawCell.toCellRow, countDenom] at hp
      have hsb : (CellRow.mk rc.a rc.b rc.h rc.c0 rc.c1 rc.h0 rc.h1 rc.u0 rc.u1).sideB =
          sideBOf rc.a rc.b rc.h := toCellRow_sideB rc
      rw [hsb] at hp
      push_cast at hp
      set w := sideBOf rc.a rc.b rc.h
      have ha' : (0 : ℝ) < (rc.a : ℝ) := by exact_mod_cast (by clear hl1; omega : 0 < rc.a)
      have hden_pos : 0 < countRegionDenom fam.triple p.1 p.2 :=
        countRegionDenom_pos fam (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) rc.b])
      have k00 := checkCornerAlpha_sound fam rc rc.a rc.b hc00
      have k01 := checkCornerAlpha_sound fam rc rc.a (rc.b + w) hc01
      have k10 := checkCornerAlpha_sound fam rc (rc.a + rc.h) rc.b hc10
      have k11 := checkCornerAlpha_sound fam rc (rc.a + rc.h) (rc.b + w) hc11
      dsimp only at k00 k01 k10 k11
      push_cast at k01 k10 k11
      set e : ℝ := ((famP fam).e : ℝ)
      set s : ℝ := ((famP fam).s : ℝ)
      set D : ℝ := 100 + s - ((famP fam).c : ℝ)
      rcases famP_triple fam with ⟨hg, hν, hw⟩
      have haff_ok : ∀ (cc ch cu : Int),
          0 ≤ (cc : ℝ) * ((100 + s) * e * rc.a + 100 * (100 - e) * rc.b) +
              (ch : ℝ) * (3200 * D) +
              (cu : ℝ) * ((100 + s) * e * rc.a + 100 * (100 - e) * rc.b - e * D * rc.a) →
          0 ≤ (cc : ℝ) * ((100 + s) * e * rc.a + 100 * (100 - e) * (rc.b + w)) +
              (ch : ℝ) * (3200 * D) +
              (cu : ℝ) * ((100 + s) * e * rc.a + 100 * (100 - e) * (rc.b + w) - e * D * rc.a) →
          0 ≤ (cc : ℝ) * ((100 + s) * e * (rc.a + rc.h) + 100 * (100 - e) * rc.b) +
              (ch : ℝ) * (3200 * D) +
              (cu : ℝ) * ((100 + s) * e * (rc.a + rc.h) + 100 * (100 - e) * rc.b - e * D * (rc.a + rc.h)) →
          0 ≤ (cc : ℝ) * ((100 + s) * e * (rc.a + rc.h) + 100 * (100 - e) * (rc.b + w)) +
              (ch : ℝ) * (3200 * D) +
              (cu : ℝ) * ((100 + s) * e * (rc.a + rc.h) + 100 * (100 - e) * (rc.b + w) - e * D * (rc.a + rc.h)) →
          0 ≤ mkAffineCoeff cc ch cu (countRegionZ fam.triple p.1 p.2) := by
        intro cc ch cu q00 q01 q10 q11
        set A : ℝ := (cc : ℝ) * ((100 + s) * e) + (cu : ℝ) * ((100 + s) * e - e * D)
        set B : ℝ := ((cc : ℝ) + (cu : ℝ)) * (100 * (100 - e))
        set C : ℝ := (ch : ℝ) * (3200 * D)
        have hnn := affine2_nonneg_of_corners
          (a0 := (rc.a : ℝ)) (a1 := (rc.a : ℝ) + rc.h)
          (b0 := (rc.b : ℝ)) (b1 := (rc.b : ℝ) + w)
          (A := A) (B := B) (C := C) (x := 32 * p.1) (y := 32 * p.2)
          (by linarith only [hp.1.1]) (by linarith only [hp.1.2])
          (by linarith only [hp.2.1]) (by linarith only [hp.2.2])
          (by dsimp [A, B, C]; linarith only [q00]) (by dsimp [A, B, C]; linarith only [q01])
          (by dsimp [A, B, C]; linarith only [q10]) (by dsimp [A, B, C]; linarith only [q11])
        have hval : mkAffineCoeff cc ch cu (countRegionZ fam.triple p.1 p.2) *
            (320000 * countRegionDenom fam.triple p.1 p.2 * 10 ^ 9) =
            A * (32 * p.1) + B * (32 * p.2) + C := by
          have hd := countRegionDenom_eq fam p.1 p.2
          simp only [mkAffineCoeff, AffineMap.coe_mk, coeffDenom, countRegionZ,
            countRegionU, countRegionH]
          push_cast
          field_simp [hden_pos.ne']
          rw [hg, hν, hw]
          dsimp [A, B, C, D, e, s]
          unfold countRegionDenom at *
          rw [hg, hν]
          ring
        have hpos : 0 < 320000 * countRegionDenom fam.triple p.1 p.2 * 10 ^ 9 := by positivity
        exact nonneg_of_mul_nonneg_left (by linarith only [hval, hnn]) hpos
      exact ⟨haff_ok _ _ _ k00.1 k01.1 k10.1 k11.1, haff_ok _ _ _ k00.2 k01.2 k10.2 k11.2⟩
  have hnorm : rc.toCellRow.coeffL1Norm ≤ 40 := by
    unfold CellRow.coeffL1Norm RawCell.toCellRow coeffDenom
    have hz : |rc.c0| + |rc.c1| + |rc.h0| + |rc.h1| + |rc.u0| + |rc.u1| ≤ 40000000000 := by
      have h' : ((rc.c0.natAbs + rc.c1.natAbs + (rc.h0.natAbs + rc.h1.natAbs) +
          (rc.u0.natAbs + rc.u1.natAbs) : Nat) : Int) ≤ 40000000000 := by exact_mod_cast hl1
      push_cast at h'
      linarith only [h']
    have hr : ((|rc.c0| + |rc.c1| + |rc.h0| + |rc.h1| + |rc.u0| + |rc.u1| : Int) : ℝ) ≤
        40000000000 := by exact_mod_cast hz
    push_cast at hr ⊢
    linarith only [hr]
  exact ⟨hh, ham, hbm, ha, hb, hblt, hl1, hrect, hvalid, hnorm⟩

/-! ### `cornerRange` and `rangesOf` soundness -/

lemma cornerRange_sound (fam : Family) {i k : Nat} (hi : 1 ≤ i) :
    let (rLo, rHi, tLo, tHi) := cornerRange (famP fam) i k
    let H := countRegionH fam.triple ((i : ℝ) / 32) ((k : ℝ) / 32)
    let V := countRegionV fam.triple (countRegionU fam.triple ((i : ℝ) / 32) ((k : ℝ) / 32))
    (rLo : ℝ) / 10 ^ 8 ≤ H ∧ H ≤ (rHi : ℝ) / 10 ^ 8 ∧
    (tLo : ℝ) / 10 ^ 8 ≤ H + V ∧ H + V ≤ (tHi : ℝ) / 10 ^ 8 := by
  have hb := famP_bounds fam
  have he : (famP fam).e ≤ 100 := by omega
  have hc : (famP fam).c ≤ 100 + (famP fam).s := by omega
  have hcs : (famP fam).s ≤ (famP fam).c := hb.2.2.2.1.le
  set fp := famP fam
  set den : Nat := (100 + fp.s) * fp.e * i + 100 * (100 - fp.e) * k
  set num : Nat := (100 + fp.s - fp.c) * 320000000000
  set x : Nat := den * (fp.c - fp.s) * 320000000000 + (320000 + fp.s * fp.e * i) * num
  set y : Nat := 320000 * den
  have hden_pos : 0 < den := by dsimp [den, fp]; have := hb.1; positivity
  have hy_pos : 0 < y := by dsimp [y]; omega
  have hden_r : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
  have hy_r : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy_pos
  rcases famP_triple fam with ⟨hg, hν, hw⟩
  have hH_eq : countRegionH fam.triple ((i : ℝ) / 32) ((k : ℝ) / 32) =
      (num : ℝ) / ((den : ℝ) * 10 ^ 8) := by
    unfold countRegionH countRegionDenom
    rw [hg, hν, hw]
    dsimp [num, den, fp]
    push_cast
    rw [Nat.cast_sub he, Nat.cast_sub hc]
    push_cast
    have hne : (100 + ((famP fam).s : ℝ)) * (famP fam).e * i + 100 * (100 - (famP fam).e) * k ≠ 0 := by
      have : ((den : Nat) : ℝ) ≠ 0 := hden_r.ne'
      dsimp [den, fp] at this; push_cast at this; rw [Nat.cast_sub he] at this; push_cast at this; exact this
    rw [div_eq_div_iff (fun hz => hne (by linear_combination 320000 * hz)) (mul_ne_zero hne (by positivity))]
    ring
  have hHV_eq : countRegionH fam.triple ((i : ℝ) / 32) ((k : ℝ) / 32) +
      countRegionV fam.triple (countRegionU fam.triple ((i : ℝ) / 32) ((k : ℝ) / 32)) =
      (x : ℝ) / ((y : ℝ) * 10 ^ 8) := by
    unfold countRegionV countRegionU
    rw [hH_eq, hg, hν, hw]
    dsimp [x, y, num, fp]
    push_cast
    rw [Nat.cast_sub hc, Nat.cast_sub hcs]
    push_cast
    field_simp [hden_r.ne']; ring
  dsimp only [cornerRange]
  change ((num / den : Nat) : ℝ) / 10 ^ 8 ≤ _ ∧ _ ≤ ((divUp num den : Nat) : ℝ) / 10 ^ 8 ∧
    ((x / y : Nat) : ℝ) / 10 ^ 8 ≤ _ ∧ _ ≤ ((divUp x y : Nat) : ℝ) / 10 ^ 8
  rw [hHV_eq, hH_eq]
  have hr1 : ((num / den : Nat) : ℝ) * den ≤ num := by exact_mod_cast Nat.div_mul_le_self num den
  have hr2 : (num : ℝ) ≤ ((divUp num den : Nat) : ℝ) * den := by exact_mod_cast le_divUp_mul hden_pos
  have ht1 : ((x / y : Nat) : ℝ) * y ≤ x := by exact_mod_cast Nat.div_mul_le_self x y
  have ht2 : (x : ℝ) ≤ ((divUp x y : Nat) : ℝ) * y := by exact_mod_cast le_divUp_mul hy_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith

lemma rect_H_HV_bounds (fam : Family) {a b h : Nat} (ha : 1 ≤ a) {rLo rHi tLo tHi : ℝ}
    (hc : ∀ i ∈ ({a, a + h} : Set Nat), ∀ k ∈ ({b, b + sideBOf a b h} : Set Nat),
      let H := countRegionH fam.triple ((i : ℝ) / 32) ((k : ℝ) / 32)
      let V := countRegionV fam.triple (countRegionU fam.triple ((i : ℝ) / 32) ((k : ℝ) / 32))
      rLo ≤ H ∧ H ≤ rHi ∧ tLo ≤ H + V ∧ H + V ≤ tHi)
    {n0 n1 : ℝ}
    (hn0a : (a : ℝ) / 32 ≤ n0) (hn0b : n0 ≤ ((a + h : Nat) : ℝ) / 32)
    (hn1a : (b : ℝ) / 32 ≤ n1) (hn1b : n1 ≤ ((b + sideBOf a b h : Nat) : ℝ) / 32) :
    let H := countRegionH fam.triple n0 n1
    let V := countRegionV fam.triple (countRegionU fam.triple n0 n1)
    rLo ≤ H ∧ H ≤ rHi ∧ tLo ≤ H + V ∧ H + V ≤ tHi := by
  dsimp only
  set tr := fam.triple
  set w := sideBOf a b h
  have hdp : ∀ x y : ℝ, (a : ℝ) / 32 ≤ x → (b : ℝ) / 32 ≤ y → 0 < countRegionDenom tr x y := by
    intro x y hx hy
    have : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    exact countRegionDenom_pos fam (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) b])
  have hd_p := hdp n0 n1 hn0a hn1a
  have hH_mul : ∀ x y : ℝ, 0 < countRegionDenom tr x y →
      countRegionH tr x y * countRegionDenom tr x y = 1 + tr.ν - tr.wbar := fun x y hd => by
    unfold countRegionH; exact div_mul_cancel₀ _ hd.ne'
  have hHV_mul : ∀ x y : ℝ, 0 < countRegionDenom tr x y →
      (countRegionH tr x y + countRegionV tr (countRegionU tr x y)) * countRegionDenom tr x y =
      (tr.wbar - tr.ν) * countRegionDenom tr x y + (1 + tr.ν * tr.g * x) * (1 + tr.ν - tr.wbar) := by
    intro x y hd
    unfold countRegionV countRegionU countRegionH
    field_simp [hd.ne']; ring
  set α : ℝ := (1 + tr.ν) * tr.g
  set β : ℝ := 1 - tr.g
  set D : ℝ := 1 + tr.ν - tr.wbar
  have hden_lin : ∀ x y : ℝ, countRegionDenom tr x y = α * x + β * y := fun _ _ => rfl
  have c00 := hc a (by simp) b (by simp)
  have c01 := hc a (by simp) (b + w) (by simp)
  have c10 := hc (a + h) (by simp) b (by simp)
  have c11 := hc (a + h) (by simp) (b + w) (by simp)
  have d00 := hdp ((a : ℝ) / 32) ((b : ℝ) / 32) le_rfl le_rfl
  have d01 := hdp ((a : ℝ) / 32) (((b + w : Nat) : ℝ) / 32) le_rfl (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) w])
  have d10 := hdp (((a + h : Nat) : ℝ) / 32) ((b : ℝ) / 32) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) h]) le_rfl
  have d11 := hdp (((a + h : Nat) : ℝ) / 32) (((b + w : Nat) : ℝ) / 32)
    (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) h]) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) w])
  have hH_lo : ∀ x y, 0 < countRegionDenom tr x y → rLo ≤ countRegionH tr x y →
      0 ≤ -rLo * α * x + -rLo * β * y + D := fun x y hd hle => by
    have hm := mul_le_mul_of_nonneg_right hle hd.le
    rw [hH_mul x y hd, hden_lin x y] at hm
    dsimp only [D]; linarith only [hm]
  have hH_hi : ∀ x y, 0 < countRegionDenom tr x y → countRegionH tr x y ≤ rHi →
      0 ≤ rHi * α * x + rHi * β * y + -D := fun x y hd hle => by
    have hm := mul_le_mul_of_nonneg_right hle hd.le
    rw [hH_mul x y hd, hden_lin x y] at hm
    dsimp only [D]; linarith only [hm]
  have hHV_lo : ∀ x y, 0 < countRegionDenom tr x y →
      tLo ≤ countRegionH tr x y + countRegionV tr (countRegionU tr x y) →
      0 ≤ ((tr.wbar - tr.ν - tLo) * α + tr.ν * tr.g * D) * x +
          (tr.wbar - tr.ν - tLo) * β * y + D := fun x y hd hle => by
    have hm := mul_le_mul_of_nonneg_right hle hd.le
    rw [hHV_mul x y hd, hden_lin x y] at hm
    dsimp only [D]; linarith only [hm]
  have hHV_hi : ∀ x y, 0 < countRegionDenom tr x y →
      countRegionH tr x y + countRegionV tr (countRegionU tr x y) ≤ tHi →
      0 ≤ ((tHi - (tr.wbar - tr.ν)) * α - tr.ν * tr.g * D) * x +
          (tHi - (tr.wbar - tr.ν)) * β * y + -D := fun x y hd hle => by
    have hm := mul_le_mul_of_nonneg_right hle hd.le
    rw [hHV_mul x y hd, hden_lin x y] at hm
    dsimp only [D]; linarith only [hm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hnn := affine2_nonneg_of_corners hn0a hn0b hn1a hn1b
      (hH_lo _ _ d00 c00.1) (hH_lo _ _ d01 c01.1) (hH_lo _ _ d10 c10.1) (hH_lo _ _ d11 c11.1)
    apply le_of_mul_le_mul_right _ hd_p
    rw [hH_mul _ _ hd_p, hden_lin n0 n1]; dsimp only [D] at hnn; linarith only [hnn]
  · have hnn := affine2_nonneg_of_corners hn0a hn0b hn1a hn1b
      (hH_hi _ _ d00 c00.2.1) (hH_hi _ _ d01 c01.2.1) (hH_hi _ _ d10 c10.2.1) (hH_hi _ _ d11 c11.2.1)
    apply le_of_mul_le_mul_right _ hd_p
    rw [hH_mul _ _ hd_p, hden_lin n0 n1]; dsimp only [D] at hnn; linarith only [hnn]
  · have hnn := affine2_nonneg_of_corners hn0a hn0b hn1a hn1b
      (hHV_lo _ _ d00 c00.2.2.1) (hHV_lo _ _ d01 c01.2.2.1) (hHV_lo _ _ d10 c10.2.2.1) (hHV_lo _ _ d11 c11.2.2.1)
    apply le_of_mul_le_mul_right _ hd_p
    rw [hHV_mul _ _ hd_p, hden_lin n0 n1]; dsimp only [D] at hnn; linarith only [hnn]
  · have hnn := affine2_nonneg_of_corners hn0a hn0b hn1a hn1b
      (hHV_hi _ _ d00 c00.2.2.2) (hHV_hi _ _ d01 c01.2.2.2) (hHV_hi _ _ d10 c10.2.2.2) (hHV_hi _ _ d11 c11.2.2.2)
    apply le_of_mul_le_mul_right _ hd_p
    rw [hHV_mul _ _ hd_p, hden_lin n0 n1]; dsimp only [D] at hnn; linarith only [hnn]

noncomputable def a4Fam : Family → ClmA4CountPlaneCover.Family
  | .bank => ClmA4CountPlaneCover.bankFamily
  | .small => ClmA4CountPlaneCover.smallFamily

noncomputable def toA4Cell (a b h : Nat) : ClmA4CountPlaneCover.Cell :=
  ⟨(a : ℝ) / 32, ((a + h : Nat) : ℝ) / 32, (b : ℝ) / 32, ((b + sideBOf a b h : Nat) : ℝ) / 32⟩

lemma a4_H_V_eq (fam : Family) (n0 n1 : ℝ) :
    ClmA4CountPlaneCover.H_of (a4Fam fam) n0 n1 = countRegionH fam.triple n0 n1 ∧
    ClmA4CountPlaneCover.V_of (a4Fam fam) n0 n1 =
      countRegionV fam.triple (countRegionU fam.triple n0 n1) := by
  cases fam <;>
    simp [a4Fam, ClmA4CountPlaneCover.bankFamily, ClmA4CountPlaneCover.smallFamily,
      ClmA4CountPlaneCover.H_of, ClmA4CountPlaneCover.V_of, ClmA4CountPlaneCover.U_of,
      ClmA4CountPlaneCover.denom, Family.triple, bankTriple, smallTriple,
      countRegionH, countRegionV, countRegionU, countRegionDenom]

lemma rangesOf_corners (fam : Family) {a b h : Nat} (ha : 1 ≤ a) :
    let w := sideBOf a b h
    let c0 := cornerRange (famP fam) a b
    let c1 := cornerRange (famP fam) a (b + w)
    let c2 := cornerRange (famP fam) (a + h) b
    let c3 := cornerRange (famP fam) (a + h) (b + w)
    let rmin := min (min c0.1 c1.1) (min c2.1 c3.1)
    let rmax := max (max c0.2.1 c1.2.1) (max c2.2.1 c3.2.1)
    let tmin := min (min c0.2.2.1 c1.2.2.1) (min c2.2.2.1 c3.2.2.1)
    let tmax := max (max c0.2.2.2 c1.2.2.2) (max c2.2.2.2 c3.2.2.2)
    ∀ {n0 n1 : ℝ},
      (a : ℝ) / 32 ≤ n0 → n0 ≤ ((a + h : Nat) : ℝ) / 32 →
      (b : ℝ) / 32 ≤ n1 → n1 ≤ ((b + w : Nat) : ℝ) / 32 →
      (rmin : ℝ) / 10 ^ 8 ≤ countRegionH fam.triple n0 n1 ∧
      countRegionH fam.triple n0 n1 ≤ (rmax : ℝ) / 10 ^ 8 ∧
      (tmin : ℝ) / 10 ^ 8 ≤ countRegionH fam.triple n0 n1 +
        countRegionV fam.triple (countRegionU fam.triple n0 n1) ∧
      countRegionH fam.triple n0 n1 +
        countRegionV fam.triple (countRegionU fam.triple n0 n1) ≤ (tmax : ℝ) / 10 ^ 8 := by
  dsimp only
  intro n0 n1 h1 h2 h3 h4
  have s0 := cornerRange_sound fam (i := a) (k := b) ha
  have s1 := cornerRange_sound fam (i := a) (k := b + sideBOf a b h) ha
  have s2 := cornerRange_sound fam (i := a + h) (k := b) (by omega)
  have s3 := cornerRange_sound fam (i := a + h) (k := b + sideBOf a b h) (by omega)
  have hle_div : ∀ u v : Nat, u ≤ v → (u : ℝ) / 10 ^ 8 ≤ (v : ℝ) / 10 ^ 8 := fun u v huv => by
    have : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
    linarith
  apply rect_H_HV_bounds fam ha _ h1 h2 h3 h4
  intro i hi k hk
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hk
  rcases hi with rfl | rfl <;> rcases hk with rfl | rfl
  · exact ⟨(hle_div _ _ ((min_le_left _ _).trans (min_le_left _ _))).trans s0.1,
           s0.2.1.trans (hle_div _ _ ((le_max_left _ _).trans (le_max_left _ _))),
           (hle_div _ _ ((min_le_left _ _).trans (min_le_left _ _))).trans s0.2.2.1,
           s0.2.2.2.trans (hle_div _ _ ((le_max_left _ _).trans (le_max_left _ _)))⟩
  · exact ⟨(hle_div _ _ ((min_le_left _ _).trans (min_le_right _ _))).trans s1.1,
           s1.2.1.trans (hle_div _ _ ((le_max_right _ _).trans (le_max_left _ _))),
           (hle_div _ _ ((min_le_left _ _).trans (min_le_right _ _))).trans s1.2.2.1,
           s1.2.2.2.trans (hle_div _ _ ((le_max_right _ _).trans (le_max_left _ _)))⟩
  · exact ⟨(hle_div _ _ ((min_le_right _ _).trans (min_le_left _ _))).trans s2.1,
           s2.2.1.trans (hle_div _ _ ((le_max_left _ _).trans (le_max_right _ _))),
           (hle_div _ _ ((min_le_right _ _).trans (min_le_left _ _))).trans s2.2.2.1,
           s2.2.2.2.trans (hle_div _ _ ((le_max_left _ _).trans (le_max_right _ _)))⟩
  · exact ⟨(hle_div _ _ ((min_le_right _ _).trans (min_le_right _ _))).trans s3.1,
           s3.2.1.trans (hle_div _ _ ((le_max_right _ _).trans (le_max_right _ _))),
           (hle_div _ _ ((min_le_right _ _).trans (min_le_right _ _))).trans s3.2.2.1,
           s3.2.2.2.trans (hle_div _ _ ((le_max_right _ _).trans (le_max_right _ _)))⟩

lemma rangesOf_none_sound (fam : Family) {a b h : Nat} (ha : 1 ≤ a)
    (hr : rangesOf (famP fam) a b h = none) :
    ClmA4CountPlaneCover.OmittedValid (a4Fam fam) (toA4Cell a b h) := by
  unfold rangesOf at hr
  simp only [nat_add_eq, nmin_eq, nmax_eq] at hr
  split_ifs at hr with hc
  · simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at hc
    rcases hc with hrm | ⟨hb, htm⟩
    · left
      intro p hp
      rcases hp with ⟨h1, h2, h3, h4⟩
      have hbd := (rangesOf_corners fam ha h1 h2 h3 h4).2.1
      rw [(a4_H_V_eq fam p.1 p.2).1, ClmA4CountPlaneCover.H_min]
      have hrm' := (Nat.cast_lt (α := ℝ)).mpr hrm
      push_cast at hrm' hbd
      linarith
    · right
      refine ⟨?_, fun p hp => ?_⟩
      · simp only [toA4Cell]
        have : (b : ℝ) < 64 := by exact_mod_cast hb
        linarith
      · rcases hp with ⟨h1, h2, h3, h4⟩
        have hbd := (rangesOf_corners fam ha h1 h2 h3 h4).2.2.1
        rw [(a4_H_V_eq fam p.1 p.2).1, (a4_H_V_eq fam p.1 p.2).2, ClmA4CountPlaneCover.M_bound]
        have htm' := (Nat.cast_lt (α := ℝ)).mpr htm
        push_cast at htm' hbd
        linarith

lemma rangesOf_some_sound (fam : Family) {a b h : Nat} {rg : CellRanges} (ha : 1 ≤ a)
    (hr : rangesOf (famP fam) a b h = some rg) :
    rg.w = sideBOf a b h ∧ 9000000 ≤ rg.rm ∧ rg.tx ≤ 66000000 ∧
    ∀ {n0 n1 : ℝ},
      (a : ℝ) / 32 ≤ n0 → n0 ≤ ((a + h : Nat) : ℝ) / 32 →
      (b : ℝ) / 32 ≤ n1 → n1 ≤ ((b + sideBOf a b h : Nat) : ℝ) / 32 →
      (9 / 100 : ℝ) ≤ countRegionH fam.triple n0 n1 →
      (rg.rm : ℝ) / 10 ^ 8 ≤ countRegionH fam.triple n0 n1 ∧
      countRegionH fam.triple n0 n1 ≤ (rg.rx : ℝ) / 10 ^ 8 ∧
      (rg.tm : ℝ) / 10 ^ 8 ≤ countRegionH fam.triple n0 n1 +
        countRegionV fam.triple (countRegionU fam.triple n0 n1) ∧
      min (countRegionH fam.triple n0 n1 +
        countRegionV fam.triple (countRegionU fam.triple n0 n1)) (66 / 100) ≤
        (rg.tx : ℝ) / 10 ^ 8 := by
  unfold rangesOf at hr
  simp only [nat_add_eq, nmin_eq, nmax_eq] at hr
  split_ifs at hr with hc
  · cases hr
    refine ⟨rfl, le_max_left _ _, min_le_right _ _, fun {n0 n1} h1 h2 h3 h4 hH9 => ?_⟩
    have hbd := rangesOf_corners fam ha h1 h2 h3 h4
    refine ⟨?_, hbd.2.1, hbd.2.2.1, ?_⟩
    · simp only [Nat.cast_max]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 10 ^ 8)]
      exact max_le (by push_cast; linarith) (by linarith [hbd.1])
    · simp only [Nat.cast_min]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 10 ^ 8)]
      apply le_min
      · have := min_le_left (countRegionH fam.triple n0 n1 +
          countRegionV fam.triple (countRegionU fam.triple n0 n1)) (66 / 100 : ℝ)
        linarith [hbd.2.2.2]
      · have := min_le_right (countRegionH fam.triple n0 n1 +
          countRegionV fam.triple (countRegionU fam.triple n0 n1)) (66 / 100 : ℝ)
        push_cast; linarith

private def visitCellAux (rng : Nat → Nat → Nat → Option CellRanges)
    (bst : NatBST) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | Nat.succ fuel, a, b, h =>
    match rng a b h with
    | none => true
    | some _ =>
      @ite Bool (bst.mem (cellKeyNat a b h) = true) (instDecidableEqBool _ _) true
        (let d := Nat.div h (nat_lit 2)
        @ite Bool (Bool.and (Nat.blt (nat_lit 0) d) (Nat.beq h (Nat.add d d)) = true)
          (instDecidableEqBool _ _)
          (@ite Bool (Bool.and (Nat.beq b (nat_lit 64)) (Nat.blt a (nat_lit 96)) = true)
            (instDecidableEqBool _ _)
            (Bool.and (visitCellAux rng bst fuel a b d)
                      (visitCellAux rng bst fuel (Nat.add a d) b d))
            (Bool.and
              (Bool.and (visitCellAux rng bst fuel a b d)
                        (visitCellAux rng bst fuel a (Nat.add b d) d))
              (Bool.and (visitCellAux rng bst fuel (Nat.add a d) b d)
                        (visitCellAux rng bst fuel (Nat.add a d) (Nat.add b d) d))))
          false)

private lemma visitCell_eq_aux (fp : FamP) (bst : NatBST) :
    visitCell fp bst = visitCellAux (rangesOf fp) bst := by
  delta visitCell visitCellAux
  generalize rangesOf fp = rng
  rfl

private lemma visitCell_zero (fp : FamP) (bst : NatBST) (a b h : Nat) :
    visitCell fp bst 0 a b h = false := rfl

private lemma visitCellAux_succ_some (rng : Nat → Nat → Nat → Option CellRanges)
    (bst : NatBST) (fuel a b h : Nat) (rg : CellRanges) (hr : rng a b h = some rg) :
    visitCellAux rng bst (fuel + 1) a b h =
      (if bst.mem (cellKeyNat a b h) then true
       else
         let d := Nat.div h (nat_lit 2)
         if Bool.and (Nat.blt (nat_lit 0) d) (Nat.beq h (Nat.add d d)) then
           if Bool.and (Nat.beq b (nat_lit 64)) (Nat.blt a (nat_lit 96)) then
             Bool.and (visitCellAux rng bst fuel a b d)
                      (visitCellAux rng bst fuel (Nat.add a d) b d)
           else
             Bool.and
               (Bool.and (visitCellAux rng bst fuel a b d)
                         (visitCellAux rng bst fuel a (Nat.add b d) d))
               (Bool.and (visitCellAux rng bst fuel (Nat.add a d) b d)
                         (visitCellAux rng bst fuel (Nat.add a d) (Nat.add b d) d))
         else false) := by
  simp only [visitCellAux, hr]

private lemma visitCell_succ_some (fp : FamP) (bst : NatBST) (fuel a b h : Nat)
    (rg : CellRanges) (hr : rangesOf fp a b h = some rg) :
    visitCell fp bst (fuel + 1) a b h =
      (if bst.mem (cellKeyNat a b h) then true
       else
         let d := Nat.div h (nat_lit 2)
         if Bool.and (Nat.blt (nat_lit 0) d) (Nat.beq h (Nat.add d d)) then
           if Bool.and (Nat.beq b (nat_lit 64)) (Nat.blt a (nat_lit 96)) then
             Bool.and (visitCell fp bst fuel a b d)
                      (visitCell fp bst fuel (Nat.add a d) b d)
           else
             Bool.and
               (Bool.and (visitCell fp bst fuel a b d)
                         (visitCell fp bst fuel a (Nat.add b d) d))
               (Bool.and (visitCell fp bst fuel (Nat.add a d) b d)
                         (visitCell fp bst fuel (Nat.add a d) (Nat.add b d) d))
         else false) := by
  rw [visitCell_eq_aux]
  exact visitCellAux_succ_some (rangesOf fp) bst fuel a b h rg hr

private lemma cellCover_congr {K O : ClmA4CountPlaneCover.Cell → Prop}
    {c1 c2 : ClmA4CountPlaneCover.Cell} (h : c1 = c2)
    (hc : ClmA4CountPlaneCover.CellCover K O c1) :
    ClmA4CountPlaneCover.CellCover K O c2 := h ▸ hc

/-! ### Quadtree cover soundness -/

lemma visitCell_sound (fam : Family) (bst : NatBST) (rcs : List RawCell)
    (hbst : bst.toListAcc [] = rcs.map fun r => cellKeyNat r.a r.b r.h)
    (hrcs : ∀ r ∈ rcs, r.b < 1000 ∧ r.h < 1000) :
    ∀ (fuel a b h : Nat),
      1 ≤ a → 0 < h → h ≤ 32 → b + h < 1000 →
      (b = 64 → a < 96 → a + h ≤ 96) →
      (b < 64 → b + h ≤ 64) →
      visitCell (famP fam) bst fuel a b h = true →
      ClmA4CountPlaneCover.CellCover
        (fun c => ∃ r ∈ rcs, c = toA4Cell r.a r.b r.h)
        (ClmA4CountPlaneCover.OmittedValid (a4Fam fam))
        (toA4Cell a b h) := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b h _ _ _ _ _ _ hv
    rw [visitCell_zero] at hv
    cases hv
  | succ fuel ih =>
    intro a b h ha hh0 hh32 hbh hdeg hbl hv
    cases hr : rangesOf (famP fam) a b h with
    | none => exact .omit _ (rangesOf_none_sound fam ha hr)
    | some rg =>
      rw [visitCell_succ_some _ _ _ _ _ _ rg hr] at hv
      dsimp only at hv
      split_ifs at hv with hmem hdiv hdeq
      · have hin := NatBST_mem_sound bst (cellKeyNat a b h) hmem
        rw [hbst, List.mem_map] at hin
        rcases hin with ⟨r, hrm, hkeq⟩
        have ⟨hrb, hrh⟩ := hrcs r hrm
        have ⟨ea, eb, eh⟩ := cellKeyNat_inj hrb hrh (by omega) (by omega) hkeq
        exact .keep _ ⟨r, hrm, by rw [ea, eb, eh]⟩
      · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, nat_div_eq, nat_add_eq] at hdiv hdeq hv
        set d := h / 2
        have hd0 : 0 < d := hdiv.1
        have hhd : h = d + d := hdiv.2
        have hsb : sideBOf a b h = 0 := by rw [sideBOf_eq, if_pos hdeq]
        have hsb1 : sideBOf a b d = 0 := by rw [sideBOf_eq, if_pos hdeq]
        have had : a + d < 96 := by have := hdeg hdeq.1 hdeq.2; omega
        have hsb2 : sideBOf (a + d) b d = 0 := by rw [sideBOf_eq, if_pos ⟨hdeq.1, had⟩]
        have hh0_r : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh0
        have halt : (a : ℝ) / 32 < ((a + h : Nat) : ℝ) / 32 := by push_cast; linarith
        apply ClmA4CountPlaneCover.CellCover.bisect _ (Or.inl halt)
        intro c' hc'
        simp only [ClmA4CountPlaneCover.bisectPositive, toA4Cell, hsb, add_zero,
          if_pos halt, lt_irrefl, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
          List.map_cons, List.map_nil, List.append_nil, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl
        · have h1 := ih a b d ha hd0 (by omega)
            (by omega) (fun _ _ => by omega) (fun _ => by omega) hv.1
          refine cellCover_congr ?_ h1
          dsimp only [toA4Cell]; rw [hsb1, hhd]; congr 1 <;> (try push_cast) <;> ring
        · have h2 := ih (a + d) b d (by omega) hd0 (by omega)
            (by omega) (fun _ _ => by have := hdeg hdeq.1 hdeq.2; omega) (fun _ => by omega) hv.2
          refine cellCover_congr ?_ h2
          dsimp only [toA4Cell]; rw [hsb2, hhd]; congr 1 <;> (try push_cast) <;> ring
      · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, nat_div_eq, nat_add_eq] at hdiv hv
        have hndeg : ¬ (b = 64 ∧ a < 96) := by
          intro hc; apply hdeq
          simp [Nat.blt_eq, hc.1, hc.2]
        set d := h / 2
        have hd0 : 0 < d := hdiv.1
        have hhd : h = d + d := hdiv.2
        have hsb : sideBOf a b h = h := by rw [sideBOf_eq, if_neg hndeg]
        have hsb00 : sideBOf a b d = d := by rw [sideBOf_eq, if_neg hndeg]
        have hsb01 : sideBOf a (b + d) d = d := by
          rw [sideBOf_eq, if_neg]; rintro ⟨hb', _⟩; have := hbl (by omega); omega
        have hsb10 : sideBOf (a + d) b d = d := by
          rw [sideBOf_eq, if_neg]; rintro ⟨hb', ha'⟩; exact hndeg ⟨hb', by omega⟩
        have hsb11 : sideBOf (a + d) (b + d) d = d := by
          rw [sideBOf_eq, if_neg]; rintro ⟨hb', _⟩; have := hbl (by omega); omega
        have hh0_r : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh0
        have halt : (a : ℝ) / 32 < ((a + h : Nat) : ℝ) / 32 := by push_cast; linarith
        have hblt : (b : ℝ) / 32 < ((b + h : Nat) : ℝ) / 32 := by push_cast; linarith
        apply ClmA4CountPlaneCover.CellCover.bisect _ (Or.inl halt)
        intro c' hc'
        simp only [ClmA4CountPlaneCover.bisectPositive, toA4Cell, hsb,
          if_pos halt, if_pos hblt, List.flatMap_cons, List.flatMap_nil,
          List.map_cons, List.map_nil, List.append_nil, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl | rfl | rfl
        · have hsub := ih a b d ha hd0 (by omega)
            (by omega) (fun h1 h2 => absurd ⟨h1, h2⟩ hndeg) (fun h1 => by have := hbl h1; omega) hv.1.1
          refine cellCover_congr ?_ hsub
          dsimp only [toA4Cell]; rw [hsb00, hhd]; congr 1 <;> (try push_cast) <;> ring
        · have hsub := ih a (b + d) d ha hd0 (by omega)
            (by omega) (fun h1 _ => by have := hbl (by omega); omega)
            (fun h1 => by have := hbl (by omega); omega) hv.1.2
          refine cellCover_congr ?_ hsub
          dsimp only [toA4Cell]; rw [hsb01, hhd]; congr 1 <;> (try push_cast) <;> ring
        · have hsub := ih (a + d) b d (by omega) hd0 (by omega)
            (by omega) (fun h1 h2 => absurd ⟨h1, by omega⟩ hndeg)
            (fun h1 => by have := hbl h1; omega) hv.2.1
          refine cellCover_congr ?_ hsub
          dsimp only [toA4Cell]; rw [hsb10, hhd]; congr 1 <;> (try push_cast) <;> ring
        · have hsub := ih (a + d) (b + d) d (by omega) hd0 (by omega)
            (by omega) (fun h1 _ => by have := hbl (by omega); omega)
            (fun h1 => by have := hbl (by omega); omega) hv.2.2
          refine cellCover_congr ?_ hsub
          dsimp only [toA4Cell]; rw [hsb11, hhd]; congr 1 <;> (try push_cast) <;> ring

lemma cellCovers_of_a4 {ι : Type} [Fintype ι] (r : RawCell) (tr : LayerTriple)
    (d : ι → ℝ) (H : ℝ)
    (hc : ClmA4CountPlaneCover.CellCoversProfile (toA4Cell r.a r.b r.h) d H
      ((1 - totalExcess d (tr.g * H)) / (tr.g * H))
      ((totalExcess d (tr.g * H) - totalExcess d H) / ((1 - tr.g) * H))) :
    cellCovers r.toCellRow tr d H := by
  rcases hc with ⟨⟨h1, h2, h3, h4⟩, hsec⟩
  refine ⟨?_, ?_⟩
  · simp only [CountRegion.rect, Set.mem_prod, Set.mem_Icc, CellRow.toCountRegion,
      RawCell.toCellRow, cellRow_mk_sideB, countDenom]
    simp only [toA4Cell] at h1 h2 h3 h4
    push_cast at h1 h2 h3 h4 ⊢
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  · intro hb
    apply hsec
    simp only [toA4Cell]
    change r.b < 64 at hb
    have : (r.b : ℝ) < 64 := by exact_mod_cast hb
    linarith

lemma bankCover_sound (ha4 : S_clm_a4_count_plane_cover) (bst : NatBST) (rcs : List RawCell)
    (hbst : bst.toListAcc [] = rcs.map fun r => cellKeyNat r.a r.b r.h)
    (hrcs : ∀ r ∈ rcs, r.b < 1000 ∧ r.h < 1000)
    (hcov : checkBankCover bst = true)
    {ι : Type} [Fintype ι] (d : ι → ℝ) (H : ℝ)
    (hd : d ∈ stdSimplex ℝ ι) (hdM : ∀ x, d x ≤ sec7M)
    (hH : IsLayerThreshold bankTriple d H) (hH9 : (9 / 100 : ℝ) ≤ H)
    (hn0 : 6 ≤ (1 - totalExcess d (bankTriple.g * H)) / (bankTriple.g * H)) :
    ∃ cell ∈ rcs.map RawCell.toCellRow, cellCovers cell bankTriple d H := by
  have hstart : ∀ c₀, ClmA4CountPlaneCover.isBankStartCell c₀ →
      ClmA4CountPlaneCover.CellCover
        (fun c => ∃ r ∈ rcs, c = toA4Cell r.a r.b r.h)
        (ClmA4CountPlaneCover.OmittedValid (a4Fam .bank)) c₀ := by
    rintro c₀ ⟨m, a, hm1, hm2, ha1, ha2, rfl⟩
    have hm_ok := checkRangeAll_sound 10 1 hcov m hm1 (by omega)
    dsimp only at hm_ok
    rw [nmax_eq] at hm_ok
    have ha_ok := checkRangeAll_sound (40 - max 6 (m + 1)) (max 6 (m + 1)) hm_ok a ha1 (by omega)
    have hv := visitCell_sound .bank bst rcs hbst hrcs 6 (a * 32) (m * 32) 32
      (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) ha_ok
    have hsb : sideBOf (a * 32) (m * 32) 32 = 32 := by rw [sideBOf_eq, if_neg (by omega)]
    have hceq : toA4Cell (a * 32) (m * 32) 32 = ⟨(a : ℝ), (a : ℝ) + 1, (m : ℝ), (m : ℝ) + 1⟩ := by
      simp only [toA4Cell, hsb, ClmA4CountPlaneCover.Cell.mk.injEq]
      push_cast; refine ⟨by ring, by ring, by ring, by ring⟩
    rwa [hceq] at hv
  have hM : ∀ x, d x ≤ ClmA4CountPlaneCover.M_bound := fun x => by
    simpa [sec7M, sec7MQ, ClmA4CountPlaneCover.M_bound] using hdM x
  obtain ⟨c, ⟨r, hr, rfl⟩, hcp⟩ := ha4.2.1 _ _ hstart (fun _ h => h) d H hd.1 hd.2 hM hH.1 hH.2 hH9 hn0
  exact ⟨r.toCellRow, List.mem_map_of_mem hr, cellCovers_of_a4 r bankTriple d H hcp⟩

lemma smallCover_sound (ha4 : S_clm_a4_count_plane_cover) (bst : NatBST) (rcs : List RawCell)
    (hbst : bst.toListAcc [] = rcs.map fun r => cellKeyNat r.a r.b r.h)
    (hrcs : ∀ r ∈ rcs, r.b < 1000 ∧ r.h < 1000)
    (hcov : checkSmallCover bst = true)
    {ι : Type} [Fintype ι] (d : ι → ℝ) (H : ℝ)
    (hd : d ∈ stdSimplex ℝ ι) (hdM : ∀ x, d x ≤ sec7M)
    (hH : IsLayerThreshold smallTriple d H) (hH9 : (9 / 100 : ℝ) ≤ H)
    (hn0 : (1 - totalExcess d (smallTriple.g * H)) / (smallTriple.g * H) ≤ 6) :
    ∃ cell ∈ rcs.map RawCell.toCellRow, cellCovers cell smallTriple d H := by
  have hstart : ∀ c₀, ClmA4CountPlaneCover.isSmallStartCell c₀ →
      ClmA4CountPlaneCover.CellCover
        (fun c => ∃ r ∈ rcs, c = toA4Cell r.a r.b r.h)
        (ClmA4CountPlaneCover.OmittedValid (a4Fam .small)) c₀ := by
    rintro c₀ ⟨m, a, hm1, hm2, ha1, ha2, rfl⟩
    have hm_ok := checkRangeAll_sound 5 1 hcov m hm1 (by omega)
    dsimp only at hm_ok
    simp only [nmax_eq, Nat.beq_eq, Nat.blt_eq, nat_add_eq, nat_sub_eq] at hm_ok
    set lo := if m = 2 then 2 else max 2 (m + 1)
    set hi := if m < 5 then 6 else 7
    have ha_ok := checkRangeAll_sound (hi - lo) lo hm_ok a ha1 (by omega)
    have hv := visitCell_sound .small bst rcs hbst hrcs 6 (a * 32) (m * 32) 32
      (by dsimp [lo] at ha1; split_ifs at ha1 <;> omega) (by omega) le_rfl (by omega)
      (by omega) (by omega) ha_ok
    have hceq : toA4Cell (a * 32) (m * 32) 32 =
        ⟨(a : ℝ), (a : ℝ) + 1, (m : ℝ), (m : ℝ) + if m = 2 ∧ a < 3 then 0 else 1⟩ := by
      simp only [toA4Cell, sideBOf_eq, ClmA4CountPlaneCover.Cell.mk.injEq]
      by_cases hd' : m = 2 ∧ a < 3
      · rw [if_pos ⟨by omega, by omega⟩, if_pos hd']
        push_cast; refine ⟨by ring, by ring, by ring, by ring⟩
      · rw [if_neg (by omega), if_neg hd']
        push_cast; refine ⟨by ring, by ring, by ring, by ring⟩
    rwa [hceq] at hv
  have hM : ∀ x, d x ≤ ClmA4CountPlaneCover.M_bound := fun x => by
    simpa [sec7M, sec7MQ, ClmA4CountPlaneCover.M_bound] using hdM x
  obtain ⟨c, ⟨r, hr, rfl⟩, hcp⟩ := ha4.2.2.1 _ _ hstart (fun _ h => h) d H hd.1 hd.2 hM hH.1 hH.2 hH9 hn0
  exact ⟨r.toCellRow, List.mem_map_of_mem hr, cellCovers_of_a4 r smallTriple d H hcp⟩

/-! ### Profile layer-count identities and `roundCountSupport` -/

lemma profile_layer_props {ι : Type} [Fintype ι] {tr : LayerTriple} (htr : tr.Valid)
    {d : ι → ℝ} (hd : d ∈ stdSimplex ℝ ι) {H : ℝ} (hH : IsLayerThreshold tr d H) :
    let U := totalExcess d (tr.g * H)
    let V := totalExcess d H
    let n0 := (1 - U) / (tr.g * H)
    let n1 := (U - V) / ((1 - tr.g) * H)
    0 < V ∧
    H = countRegionH tr n0 n1 ∧
    U = countRegionU tr n0 n1 ∧
    V = countRegionV tr U ∧
    n0 = ∑ x : ι, layerDelta0 (tr.g * H) (d x) ∧
    n1 = ∑ x : ι, layerDelta1 (tr.g * H) H (d x) := by
  dsimp only
  rcases htr with ⟨hg0, hg1, hν0, hνw, hw1⟩
  rcases hH with ⟨hH0, hHeq⟩
  have hgh : 0 < tr.g * H := mul_pos hg0 hH0
  have h1gh : 0 < (1 - tr.g) * H := mul_pos (by linarith) hH0
  set U := totalExcess d (tr.g * H)
  set V := totalExcess d H
  have hU_le : U ≤ 1 := by
    calc U = ∑ x, max (d x - tr.g * H) 0 := rfl
      _ ≤ ∑ x, d x := Finset.sum_le_sum fun x _ => max_le (by linarith) (hd.1 x)
      _ = 1 := hd.2
  have hV_pos : 0 < V := by nlinarith
  have hV_eq : V = countRegionV tr U := by unfold countRegionV; linarith
  set n0 := (1 - U) / (tr.g * H)
  set n1 := (U - V) / ((1 - tr.g) * H)
  have hn0_mul : tr.g * H * n0 = 1 - U := mul_div_cancel₀ _ hgh.ne'
  have hn1_mul : (1 - tr.g) * H * n1 = U - V := mul_div_cancel₀ _ h1gh.ne'
  have hden_mul : countRegionDenom tr n0 n1 * H = 1 + tr.ν - tr.wbar := by
    unfold countRegionDenom; nlinarith
  have hden_pos : 0 < countRegionDenom tr n0 n1 := by
    by_contra hle; push_neg at hle; nlinarith
  have hH_eq : H = countRegionH tr n0 n1 := by
    unfold countRegionH; exact (eq_div_iff hden_pos.ne').mpr (by linarith)
  have hU_eq : U = countRegionU tr n0 n1 := by
    unfold countRegionU; rw [← hH_eq]; linarith
  have hn0_sum : n0 = ∑ x : ι, layerDelta0 (tr.g * H) (d x) := by
    apply (div_eq_iff hgh.ne').mpr
    rw [Finset.sum_mul, ← hd.2]
    change ∑ x, d x - ∑ x, max (d x - tr.g * H) 0 = _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro x _
    unfold layerDelta0
    rcases le_total (d x) (tr.g * H) with hx | hx
    · rw [max_eq_right (by linarith), min_eq_right ((div_le_one hgh).mpr hx),
          div_mul_cancel₀ _ hgh.ne', sub_zero]
    · rw [max_eq_left (by linarith), min_eq_left ((one_le_div hgh).mpr hx)]; ring
  have hn1_sum : n1 = ∑ x : ι, layerDelta1 (tr.g * H) H (d x) := by
    apply (div_eq_iff h1gh.ne').mpr
    rw [Finset.sum_mul]
    change ∑ x, max (d x - tr.g * H) 0 - ∑ x, max (d x - H) 0 = _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro x _
    unfold layerDelta1
    rw [show H - tr.g * H = (1 - tr.g) * H by ring]
    by_cases h1 : d x ≤ tr.g * H
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), zero_div,
          min_eq_right (by norm_num)]; ring
    · by_cases h2 : d x ≤ H
      · rw [max_eq_left (by linarith), max_eq_right (by linarith),
            min_eq_right ((div_le_one h1gh).mpr (by linarith)),
            div_mul_cancel₀ _ h1gh.ne', sub_zero]
      · rw [max_eq_left (by linarith), max_eq_left (by linarith),
            min_eq_left ((one_le_div h1gh).mpr (by linarith))]; ring
  exact ⟨hV_pos, hH_eq, hU_eq, hV_eq, hn0_sum, hn1_sum⟩

lemma rival_counts_props {ι : Type} [Fintype ι] {tr : LayerTriple} (htr : tr.Valid)
    {d : ι → ℝ} (hd : d ∈ stdSimplex ℝ ι) {H : ℝ} (hH : IsLayerThreshold tr d H) (v : ι) :
    let U := totalExcess d (tr.g * H)
    let V := totalExcess d H
    let y0 := (1 - U) / (tr.g * H) - layerDelta0 (tr.g * H) (d v)
    let y1 := (U - V) / ((1 - tr.g) * H) - layerDelta1 (tr.g * H) H (d v)
    0 ≤ y1 ∧ (Nat.ceil y1 : ℝ) ≤ y0 ∧
    (d v ≤ H → 1 ≤ y1) ∧
    (H < d v → d v ≤ H + V) ∧
    (H < d v → (∀ x1 x2, H < d x1 → H < d x2 → x1 = x2) → d v = H + V) := by
  classical
  dsimp only
  obtain ⟨hV_pos, _, _, _, hn0_sum, hn1_sum⟩ := profile_layer_props htr hd hH
  rcases htr with ⟨hg0, hg1, _, _, _⟩
  have hH0 := hH.1
  have hgh : 0 < tr.g * H := mul_pos hg0 hH0
  have h1gh : 0 < H - tr.g * H := by nlinarith
  have hy0 : (1 - totalExcess d (tr.g * H)) / (tr.g * H) - layerDelta0 (tr.g * H) (d v) =
      ∑ x ∈ Finset.univ.erase v, layerDelta0 (tr.g * H) (d x) := by
    rw [hn0_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]; ring
  have hy1 : (totalExcess d (tr.g * H) - totalExcess d H) / ((1 - tr.g) * H) -
      layerDelta1 (tr.g * H) H (d v) =
      ∑ x ∈ Finset.univ.erase v, layerDelta1 (tr.g * H) H (d x) := by
    rw [hn1_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]; ring
  have hd0_nn : ∀ x, 0 ≤ layerDelta0 (tr.g * H) (d x) := fun x =>
    le_min (by norm_num) (div_nonneg (hd.1 x) hgh.le)
  have hd1_nn : ∀ x, 0 ≤ layerDelta1 (tr.g * H) H (d x) := fun x =>
    le_min (by norm_num) (div_nonneg (le_max_right _ _) h1gh.le)
  have hd1_le1 : ∀ x, layerDelta1 (tr.g * H) H (d x) ≤ 1 := fun _ => min_le_left _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hy1]; exact Finset.sum_nonneg fun x _ => hd1_nn x
  · rw [hy0, hy1]
    set S := (Finset.univ.erase v).filter (fun x => tr.g * H < d x)
    have h1 : ∑ x ∈ Finset.univ.erase v, layerDelta1 (tr.g * H) H (d x) ≤ (S.card : ℝ) := by
      calc ∑ x ∈ Finset.univ.erase v, layerDelta1 (tr.g * H) H (d x)
          = ∑ x ∈ S, layerDelta1 (tr.g * H) H (d x) := by
            symm; apply Finset.sum_subset (Finset.filter_subset _ _)
            intro x hx hxS
            simp only [Finset.mem_filter, hx, true_and, not_lt] at hxS
            unfold layerDelta1
            rw [max_eq_right (by linarith), zero_div, min_eq_right (by norm_num)]
        _ ≤ ∑ _x ∈ S, (1 : ℝ) := Finset.sum_le_sum fun x _ => hd1_le1 x
        _ = (S.card : ℝ) := by simp
    have h2 : (S.card : ℝ) ≤ ∑ x ∈ Finset.univ.erase v, layerDelta0 (tr.g * H) (d x) := by
      calc (S.card : ℝ) = ∑ _x ∈ S, (1 : ℝ) := by simp
        _ ≤ ∑ x ∈ S, layerDelta0 (tr.g * H) (d x) := by
          apply Finset.sum_le_sum; intro x hx
          have hlt := (Finset.mem_filter.mp hx).2
          unfold layerDelta0
          rw [min_eq_left ((one_le_div hgh).mpr hlt.le)]
        _ ≤ ∑ x ∈ Finset.univ.erase v, layerDelta0 (tr.g * H) (d x) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => hd0_nn x)
    have hc : Nat.ceil (∑ x ∈ Finset.univ.erase v, layerDelta1 (tr.g * H) H (d x)) ≤ S.card :=
      Nat.ceil_le.mpr h1
    exact le_trans (by exact_mod_cast hc) h2
  · intro hle
    rw [hy1]
    have hex : ∃ x ∈ Finset.univ, 0 < max (d x - H) 0 := by
      by_contra hall; push_neg at hall
      have : totalExcess d H ≤ 0 := Finset.sum_nonpos hall
      linarith
    rcases hex with ⟨x, _, hx⟩
    have hxH : H < d x := by
      by_contra hc; push_neg at hc
      rw [max_eq_right (by linarith)] at hx; linarith
    have hxv : x ≠ v := fun heq => by subst heq; linarith
    have hdx : layerDelta1 (tr.g * H) H (d x) = 1 := by
      unfold layerDelta1
      rw [max_eq_left (by linarith), min_eq_left ((one_le_div h1gh).mpr (by linarith))]
    calc (1 : ℝ) = layerDelta1 (tr.g * H) H (d x) := hdx.symm
      _ ≤ ∑ y ∈ Finset.univ.erase v, layerDelta1 (tr.g * H) H (d y) :=
        Finset.single_le_sum (fun y _ => hd1_nn y) (Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩)
  · intro hgt
    have h1 : d v - H ≤ totalExcess d H := by
      calc d v - H = max (d v - H) 0 := (max_eq_left (by linarith)).symm
        _ ≤ ∑ x, max (d x - H) 0 :=
          Finset.single_le_sum (f := fun x => max (d x - H) 0) (fun x _ => le_max_right (d x - H) 0) (Finset.mem_univ v)
    linarith
  · intro hgt huniq
    have hV : totalExcess d H = d v - H := by
      unfold totalExcess
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), max_eq_left (by linarith)]
      have hz : ∑ x ∈ Finset.univ.erase v, max (d x - H) 0 = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        have hxv := (Finset.mem_erase.mp hx).1
        have hle : d x ≤ H := by
          by_contra hc; push_neg at hc; exact hxv (huniq x v hc hgt)
        exact max_eq_right (by linarith)
      linarith
    linarith

lemma roundCountCoord_abs_lt {ω y ϑ : ℝ} (hω : 0 < ω) (hϑ : ϑ ∈ Set.Ico (0 : ℝ) 1) :
    |roundCountCoord ω y ϑ - y| < ω := by
  unfold roundCountCoord
  have hf0 : 0 ≤ Int.fract (y / ω) := Int.fract_nonneg _
  have hf1 : Int.fract (y / ω) < 1 := Int.fract_lt_one _
  have hfeq : (⌊y / ω⌋ : ℝ) + Int.fract (y / ω) = y / ω := Int.floor_add_fract _
  have hy : y = ((⌊y / ω⌋ : ℝ) + Int.fract (y / ω)) * ω := by
    rw [hfeq, div_mul_cancel₀ _ hω.ne']
  split_ifs with hlt
  · push_cast
    have : 0 < Int.fract (y / ω) := lt_of_le_of_lt hϑ.1 hlt
    rw [abs_lt]; constructor <;> nlinarith
  · push_cast
    rw [abs_lt]; constructor <;> nlinarith

lemma roundCountCoord_antitone {ω y ϑ1 ϑ2 : ℝ} (hω : 0 < ω) (h : ϑ1 ≤ ϑ2) :
    roundCountCoord ω y ϑ2 ≤ roundCountCoord ω y ϑ1 ∧
    roundCountCoord ω y ϑ1 - roundCountCoord ω y ϑ2 ≤ ω := by
  unfold roundCountCoord
  split_ifs with h1 h2 <;> push_cast <;> constructor <;> nlinarith

lemma roundCountCoord_mult {ω y ϑ : ℝ} :
    ∃ q : ℤ, roundCountCoord ω y ϑ = (q : ℝ) * ω :=
  ⟨_, rfl⟩

lemma mem_roundCountSupport_exists {ω y0 y1 : ℝ} {kp : ℝ × ℝ}
    (h : kp ∈ roundCountSupport ω y0 y1) :
    ∃ ϑ ∈ Set.Ico (0 : ℝ) 1, roundCountPair ω y0 y1 ϑ = kp := by
  unfold roundCountSupport at h
  have hpos := (Finset.mem_filter.mp h).2
  unfold roundCountProb roundUniformMeasure at hpos
  by_contra hne
  push_neg at hne
  have hempty : {ϑ : ℝ | roundCountPair ω y0 y1 ϑ = kp} ∩ Set.Ico 0 1 = ∅ := by
    ext ϑ; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨heq, hI⟩; exact hne ϑ hI heq
  rw [MeasureTheory.Measure.restrict_apply' measurableSet_Ico, hempty,
      MeasureTheory.measure_empty, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

lemma round_ge_int_mult {ω y r : ℝ} {q m : ℤ} (hω : 0 < ω)
    (hr : r = (q : ℝ) * ω) (hdist : |r - y| < ω) (hy : (m : ℝ) * ω ≤ y) : m ≤ q := by
  have hd := (abs_lt.mp hdist).1
  have : ((m : ℝ) - 1) * ω < (q : ℝ) * ω := by nlinarith
  have : (m : ℝ) - 1 < (q : ℝ) := lt_of_mul_lt_mul_right this hω.le
  have : m - 1 < q := by exact_mod_cast this
  omega

lemma round_le_int_mult {ω y r : ℝ} {q m : ℤ} (hω : 0 < ω)
    (hr : r = (q : ℝ) * ω) (hdist : |r - y| < ω) (hy : y ≤ (m : ℝ) * ω) : q ≤ m := by
  have hd := (abs_lt.mp hdist).2
  have : (q : ℝ) * ω < ((m : ℝ) + 1) * ω := by nlinarith
  have : (q : ℝ) < (m : ℝ) + 1 := lt_of_mul_lt_mul_right this hω.le
  have : q < m + 1 := by exact_mod_cast this
  omega

/-! ### `candidatesOf`, `loadCands`, `checkAllPairs`, `checkCell` soundness -/

lemma mem_filterCandsK {fp a b h rg j i} :
    ∀ (ks : List Nat) (acc : List Cand) (cd : Cand),
      (cd ∈ acc ∨ ∃ k ∈ ks, mkCand fp a b h rg j i k = some cd) →
      cd ∈ filterCandsK fp a b h rg j i ks acc
  | [], acc, cd, hcd => by rcases hcd with hcd | ⟨_, hk, _⟩; exact hcd; cases hk
  | k :: ks, acc, cd, hcd => by
    simp only [filterCandsK]
    cases hm : mkCand fp a b h rg j i k with
    | none =>
      apply mem_filterCandsK ks acc cd
      rcases hcd with hcd | ⟨k', hk', hmk⟩
      · exact Or.inl hcd
      · rcases List.mem_cons.mp hk' with rfl | hk''
        · simp [hm] at hmk
        · exact Or.inr ⟨k', hk'', hmk⟩
    | some cd' =>
      rcases hcd with hcd | ⟨k', hk', hmk⟩
      · exact List.mem_cons_of_mem _ (mem_filterCandsK ks acc cd (Or.inl hcd))
      · rcases List.mem_cons.mp hk' with rfl | hk''
        · rw [hm] at hmk; cases hmk; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_filterCandsK ks acc cd (Or.inr ⟨k', hk'', hmk⟩))

lemma mem_candidatesOf {fp a b h rg j i k cd}
    (hi : i ∈ candIList a h j) (hk : k ∈ candKList b h rg.w j)
    (hm : mkCand fp a b h rg j i k = some cd) :
    cd ∈ candidatesOf fp a b h rg j := by
  unfold candidatesOf
  have haux : ∀ (is : List Nat), i ∈ is →
      cd ∈ filterCandsI fp a b h rg j (candKList b h rg.w j) is := by
    intro is
    induction is with
    | nil => intro h; cases h
    | cons i' is' ih =>
      intro hin
      simp only [filterCandsI]
      apply mem_filterCandsK
      rcases List.mem_cons.mp hin with rfl | hin'
      · exact Or.inr ⟨k, hk, hm⟩
      · exact Or.inl (ih hin')
  exact haux _ hi

lemma loadCands_sound {d : Nat} {tree : BTree Series} {fp : FamP} {vm : VecMod} {h j : Nat} :
    ∀ (cds : List Cand) (sids : List Nat) (loaded : List LoadedCand),
      loadCands d tree fp vm h j cds sids = some loaded →
      ∀ cd ∈ cds, ∃ sid s,
        BTree.getAt d tree sid = some s ∧
        s.h = h ∧ s.j = j ∧ s.i = cd.i ∧ s.k = cd.k ∧
        s.gLo ≤ bisectLo cd.lo ∧ bisectHi cd.hi ≤ s.gHi ∧
        mkLoaded fp vm j cd s ∈ loaded
  | [], [], _, _, _, hcd => by cases hcd
  | [], _ :: _, _, hl, _, _ => by simp [loadCands] at hl
  | _ :: _, [], _, hl, _, _ => by simp [loadCands] at hl
  | cd :: cds, sid :: sids, loaded, hl, cd', hcd' => by
    simp only [loadCands] at hl
    cases hg : BTree.getAt d tree sid with
    | none => simp [hg] at hl
    | some s =>
      simp only [hg] at hl
      split_ifs at hl with hc
      · cases hr : loadCands d tree fp vm h j cds sids with
        | none => simp [hr] at hl
        | some rest =>
          simp only [hr, Option.some.injEq] at hl
          subst hl
          simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hc
          rcases List.mem_cons.mp hcd' with rfl | hmem
          · exact ⟨sid, s, hg, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2,
              List.mem_cons_self⟩
          · obtain ⟨sid', s', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
              loadCands_sound cds sids rest hr cd' hmem
            exact ⟨sid', s', h1, h2, h3, h4, h5, h6, h7, List.mem_cons_of_mem _ h8⟩

lemma checkPairsWith_sound {sc fp h x} :
    ∀ (ys : List LoadedCand), checkPairsWith sc fp h x ys = true →
      ∀ y ∈ ys, checkOnePair sc fp h x y = true
  | [], _, _, hy => by cases hy
  | y :: ys, hc, y', hy' => by
    simp only [checkPairsWith, Bool.and_eq_true] at hc
    rcases List.mem_cons.mp hy' with rfl | hmem
    · exact hc.1
    · exact checkPairsWith_sound ys hc.2 y' hmem

lemma checkAllPairs_sound {sc fp h all} :
    ∀ (xs : List LoadedCand), checkAllPairs sc fp h all xs = true →
      ∀ x ∈ xs, ∀ y ∈ all, checkOnePair sc fp h x y = true
  | [], _, _, hx => by cases hx
  | x :: xs, hc, x', hx' => by
    simp only [checkAllPairs, Bool.and_eq_true] at hc
    rcases List.mem_cons.mp hx' with rfl | hmem
    · exact checkPairsWith_sound all hc.1
    · exact checkAllPairs_sound xs hc.2 x' hmem

lemma checkCellList_sound {sc d tree fp} :
    ∀ (rcs : List RawCell) (cws : List CellW),
      checkCellList sc d tree fp rcs cws = true →
      ∀ rc ∈ rcs, ∃ cw, checkCell sc d tree fp rc cw = true
  | [], [], _, _, h => by cases h
  | [], _ :: _, hc, _, _ => by simp [checkCellList] at hc
  | _ :: _, [], hc, _, _ => by simp [checkCellList] at hc
  | rc :: rcs, cw :: cws, hc, rc', hmem => by
    simp only [checkCellList, Bool.and_eq_true] at hc
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact ⟨cw, hc.1⟩
    · exact checkCellList_sound rcs cws hc.2 rc' hmem'

lemma checkCell_basic {sc d tree fp rc cw}
    (hc : checkCell sc d tree fp rc cw = true) : checkCellBasic fp rc = true := by
  unfold checkCell at hc
  cases hb : checkCellBasic fp rc
  · simp [hb] at hc
  · rfl

lemma cand_finish_bounds {c : RoundedCase} {t : ℝ} (ht_le_M : t ≤ 66 / 100)
    (lo hi0 : Nat)
    (hlo : (lo : ℝ) ≤ t * 10 ^ 8) (hhi : t * 10 ^ 8 ≤ (hi0 : ℝ))
    (hstr : c ≠ .case3 → (lo : ℝ) < t * 10 ^ 8) :
    let hi := min hi0 66000000
    let lo' := min lo 65999999
    let hi' := min 66000000 (max hi (lo + 1))
    lo ≤ hi ∧ (lo' : ℝ) ≤ t * 10 ^ 8 ∧ t * 10 ^ 8 ≤ (hi' : ℝ) ∧
    (c ≠ .case3 → (lo' : ℝ) < t * 10 ^ 8) ∧ lo' < hi' ∧ hi' ≤ 66000000 := by
  dsimp only
  have htE : t * 10 ^ 8 ≤ 66000000 := by linarith
  have hlo_M : lo ≤ 66000000 := by
    have : (lo : ℝ) ≤ (66000000 : Nat) := by push_cast; linarith
    exact_mod_cast this
  have hlo_hi0 : lo ≤ hi0 := by
    have : (lo : ℝ) ≤ (hi0 : ℝ) := by linarith
    exact_mod_cast this
  have hlo_hi : lo ≤ min hi0 66000000 := le_min hlo_hi0 hlo_M
  have hhi_ge : t * 10 ^ 8 ≤ ((min hi0 66000000 : Nat) : ℝ) := by
    rw [Nat.cast_min]; push_cast; exact le_min hhi htE
  have hhi'_ge : ((min hi0 66000000 : Nat) : ℝ) ≤
      ((min 66000000 (max (min hi0 66000000) (lo + 1)) : Nat) : ℝ) := by
    exact_mod_cast (by omega : min hi0 66000000 ≤ min 66000000 (max (min hi0 66000000) (lo + 1)))
  refine ⟨hlo_hi, ?_, hhi_ge.trans hhi'_ge, fun hnc => ?_, by omega, by omega⟩
  · rw [Nat.cast_min]; push_cast; exact le_trans (min_le_left _ _) hlo
  · rw [Nat.cast_min]; push_cast; exact lt_of_le_of_lt (min_le_left _ _) (hstr hnc)

set_option maxHeartbeats 800000 in
lemma mkCand_enclosure (fam : Family) (rc : RawCell) (rg : CellRanges)
    (c : RoundedCase) (H V n0 n1 t : ℝ) (i k : Nat)
    (hH0 : 0 < H) (htpos : 0 < t) (ht_le_M : t ≤ 66 / 100)
    (hn0a : (rc.a : ℝ) / 32 ≤ n0) (hn0b : n0 ≤ ((rc.a : ℝ) + (rc.h : ℝ)) / 32)
    (hn1a : (rc.b : ℝ) / 32 ≤ n1) (hn1b : n1 ≤ ((rc.b : ℝ) + (sideBOf rc.a rc.b rc.h : ℝ)) / 32)
    (hrg_w : rg.w = sideBOf rc.a rc.b rc.h)
    (_hrg_rm9 : 9000000 ≤ rg.rm) (hrg_txM : rg.tx ≤ 66000000)
    (hH_lo : (rg.rm : ℝ) / 10 ^ 8 ≤ H) (hH_hi : H ≤ (rg.rx : ℝ) / 10 ^ 8)
    (hHV_lo : (rg.tm : ℝ) / 10 ^ 8 ≤ H + V)
    (hHV_hi : min (H + V) (66 / 100) ≤ (rg.tx : ℝ) / 10 ^ 8)
    (hd0 : |(i : ℝ) / 32 - (n0 - layerDelta0 (fam.triple.g * H) t)| < (rc.h : ℝ) / 32)
    (hd1 : |(k : ℝ) / 32 - (n1 - layerDelta1 (fam.triple.g * H) H t)| < (rc.h : ℝ) / 32)
    (hi_mem : i ∈ candIList rc.a rc.h (natOfCase c))
    (hk_mem : k ∈ candKList rc.b rc.h rg.w (natOfCase c))
    (hnot_skip : ¬ (k < (if natOfCase c = 3 then 0 else 32) ∨ i < max 32 (divUp k 32 * 32)))
    (hc0 : c = .case0 → t ≤ fam.triple.g * H)
    (hc1 : c = .case1 → fam.triple.g * H < t ∧ t ≤ H)
    (hc2 : c = .case2 → H < t ∧ t ≤ H + V)
    (hc3 : c = .case3 → t = H + V) :
    ∃ cd ∈ candidatesOf (famP fam) rc.a rc.b rc.h rg (natOfCase c),
      ((cd.i : ℝ) / 32, (cd.k : ℝ) / 32) = ((i : ℝ) / 32, (k : ℝ) / 32) ∧
      (cd.lo : ℝ) ≤ t * 10 ^ 8 ∧ t * 10 ^ 8 ≤ (cd.hi : ℝ) ∧
      (c ≠ .case3 → (cd.lo : ℝ) < t * 10 ^ 8) ∧
      cd.lo < cd.hi ∧ cd.hi ≤ 66000000 ∧
      (c = .case3 → cd.lo = min rg.tm 65999999 ∧ cd.hi = min 66000000 (max rg.tx (rg.tm + 1))) := by
  set tr := fam.triple
  set fp := famP fam
  have htr := fam_triple_valid fam
  have hfb := famP_bounds fam
  rcases famP_triple fam with ⟨hg_eq, _, _⟩
  have hgh : 0 < tr.g * H := mul_pos htr.1 hH0
  have h1gh : 0 < (1 - tr.g) * H := mul_pos (by linarith [htr.2.1]) hH0
  cases c with
  | case0 =>
    have ht_le_gH : t ≤ tr.g * H := hc0 rfl
    have hΔ : layerDelta0 (tr.g * H) t = t / (tr.g * H) :=
      min_eq_right ((div_le_one hgh).mpr ht_le_gH)
    set Δ := t / (tr.g * H)
    have hΔ0 : 0 < Δ := div_pos htpos hgh
    have hΔ1 : Δ ≤ 1 := (div_le_one hgh).mpr ht_le_gH
    have hd0' := abs_lt.mp hd0
    have hΔ_lo : ((rc.a : ℝ) - i - rc.h) / 32 < Δ := by rw [hΔ] at hd0'; linarith
    have hΔ_hi : Δ < ((rc.a : ℝ) + rc.h - i + rc.h) / 32 := by rw [hΔ] at hd0'; linarith
    have hns1 : ¬ (i + rc.h + 32 ≤ rc.a) := by
      intro hc; have : ((i + rc.h + 32 : Nat) : ℝ) ≤ rc.a := by exact_mod_cast hc
      push_cast at this; linarith
    have hns2 : ¬ (rc.a + rc.h + rc.h ≤ i) := by
      intro hc; have : ((rc.a + rc.h + rc.h : Nat) : ℝ) ≤ i := by exact_mod_cast hc
      push_cast at this; linarith
    set left := rc.a - (i + rc.h)
    set right := min 32 (rc.a + rc.h + rc.h - i)
    have hleft : (left : ℝ) / 32 < Δ := by
      dsimp [left]
      by_cases hc : i + rc.h ≤ rc.a
      · rw [Nat.cast_sub hc]; push_cast; linarith
      · rw [Nat.sub_eq_zero_of_le (by omega)]; simpa using hΔ0
    have hright : Δ ≤ (right : ℝ) / 32 := by
      dsimp [right]
      rw [Nat.cast_min, Nat.cast_sub (by omega), le_div_iff₀ (by norm_num : (0 : ℝ) < 32)]
      push_cast
      exact le_min (by linarith) (by linarith)
    set lo := fp.e * left * rg.rm / 3200
    set hi0 := divUp (fp.e * right * rg.rx) 3200
    have he_pos : (0 : ℝ) < (fp.e : ℝ) := by exact_mod_cast hfb.1
    have ht_Δ : t = ((fp.e : ℝ) / 100) * H * Δ := by
      rw [← hg_eq]; dsimp [Δ]; exact (mul_div_cancel₀ _ hgh.ne').symm
    have hlo_lt : (lo : ℝ) < t * 10 ^ 8 := by
      have h1 : (lo : ℝ) * 3200 ≤ (fp.e : ℝ) * left * rg.rm := by
        exact_mod_cast Nat.div_mul_le_self (fp.e * left * rg.rm) 3200
      have h2 : (fp.e : ℝ) * (left : ℝ) * (rg.rm : ℝ) <
          (fp.e : ℝ) * (32 * Δ) * (H * 10 ^ 8) := by
        have ha' : (left : ℝ) < 32 * Δ := by linarith
        have hb' : (rg.rm : ℝ) ≤ H * 10 ^ 8 := by linarith
        have h3 : (fp.e : ℝ) * left < (fp.e : ℝ) * (32 * Δ) := mul_lt_mul_of_pos_left ha' he_pos
        exact lt_of_le_of_lt
          (mul_le_mul_of_nonneg_left hb' (mul_nonneg he_pos.le (Nat.cast_nonneg _)))
          (mul_lt_mul_of_pos_right h3 (mul_pos hH0 (by norm_num)))
      rw [ht_Δ]; linarith only [h1, h2]
    have hhi_ge : t * 10 ^ 8 ≤ (hi0 : ℝ) := by
      have h1 : (fp.e : ℝ) * right * rg.rx ≤ (hi0 : ℝ) * 3200 := by
        exact_mod_cast le_divUp_mul (x := fp.e * right * rg.rx) (by omega : 0 < 3200)
      have h2 : (fp.e : ℝ) * (32 * Δ) * (H * 10 ^ 8) ≤
          (fp.e : ℝ) * (right : ℝ) * (rg.rx : ℝ) := by
        have ha' : 32 * Δ ≤ (right : ℝ) := by linarith
        have hb' : H * 10 ^ 8 ≤ (rg.rx : ℝ) := by linarith
        have h3 : (fp.e : ℝ) * (32 * Δ) ≤ (fp.e : ℝ) * right := mul_le_mul_of_nonneg_left ha' he_pos.le
        exact mul_le_mul h3 hb' (mul_nonneg hH0.le (by norm_num))
          (mul_nonneg he_pos.le (Nat.cast_nonneg _))
      rw [ht_Δ]; linarith only [h1, h2]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cand_finish_bounds ht_le_M lo hi0 hlo_lt.le hhi_ge (fun _ => hlo_lt)
    have hmk : mkCand fp rc.a rc.b rc.h rg 0 i k =
        some ⟨i, k, min lo 65999999, min 66000000 (max (min hi0 66000000) (lo + 1))⟩ := by
      unfold mkCand
      simp only [nmin_eq, nmax_eq, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, nat_add_eq,
        nat_sub_eq, nat_mul_eq, nat_div_eq, Bool.or_eq_true,
        ↓reduceIte, Nat.reduceEqDiff]
      simp only [natOfCase, Nat.reduceEqDiff, ↓reduceIte] at hnot_skip
      rw [if_neg hnot_skip, if_neg (by tauto)]
      dsimp only
      rw [if_pos h1]
    exact ⟨_, mem_candidatesOf hi_mem hk_mem hmk, rfl, h2, h3, h4, h5, h6, fun h => by cases h⟩
  | case1 =>
    obtain ⟨ht_gt, ht_le⟩ := hc1 rfl
    set Δ := (t - tr.g * H) / ((1 - tr.g) * H)
    have hΔ : layerDelta1 (tr.g * H) H t = Δ := by
      unfold layerDelta1
      rw [show H - tr.g * H = (1 - tr.g) * H by ring, max_eq_left (by linarith),
          min_eq_right ((div_le_one h1gh).mpr (by linarith))]
    have hΔ0 : 0 < Δ := div_pos (by linarith) h1gh
    have hΔ1 : Δ ≤ 1 := (div_le_one h1gh).mpr (by linarith)
    have hd1' := abs_lt.mp hd1
    have hΔ_lo : ((rc.b : ℝ) - k - rc.h) / 32 < Δ := by rw [hΔ] at hd1'; linarith
    have hΔ_hi : Δ < ((rc.b : ℝ) + rg.w - k + rc.h) / 32 := by
      rw [hΔ] at hd1'; rw [hrg_w]; linarith
    have hns1 : ¬ (k + rc.h + 32 ≤ rc.b) := by
      intro hc; have : ((k + rc.h + 32 : Nat) : ℝ) ≤ rc.b := by exact_mod_cast hc
      push_cast at this; linarith
    have hns2 : ¬ (rc.b + rg.w + rc.h ≤ k) := by
      intro hc; have : ((rc.b + rg.w + rc.h : Nat) : ℝ) ≤ k := by exact_mod_cast hc
      push_cast at this; linarith
    set left := rc.b - (k + rc.h)
    set right := min 32 (rc.b + rg.w + rc.h - k)
    have hleft : (left : ℝ) / 32 < Δ := by
      dsimp [left]
      by_cases hc : k + rc.h ≤ rc.b
      · rw [Nat.cast_sub hc]; push_cast; linarith
      · rw [Nat.sub_eq_zero_of_le (by omega)]; simpa using hΔ0
    have hright : Δ ≤ (right : ℝ) / 32 := by
      dsimp [right]
      rw [Nat.cast_min, Nat.cast_sub (by omega), le_div_iff₀ (by norm_num : (0 : ℝ) < 32)]
      push_cast
      exact le_min (by linarith) (by linarith)
    set sz := 100 - fp.e
    set bs := fp.e * 32
    set lo := (bs + sz * left) * rg.rm / 3200
    set hi0 := divUp ((bs + sz * right) * rg.rx) 3200
    have he100 : fp.e ≤ 100 := by dsimp [fp]; have := hfb.2.1; omega
    have hsz_pos : (0 : ℝ) < (sz : ℝ) := by
      dsimp [sz, fp]; exact_mod_cast (by have := hfb.2.1; omega : 0 < 100 - (famP fam).e)
    have ht_Δ : t * 3200 = ((bs : ℝ) + (sz : ℝ) * (32 * Δ)) * H := by
      have h1 : Δ * ((1 - tr.g) * H) = t - tr.g * H := div_mul_cancel₀ _ h1gh.ne'
      rw [hg_eq] at h1
      dsimp [bs, sz, fp]; rw [Nat.cast_sub he100]; push_cast; linarith only [h1]
    have hlo_lt : (lo : ℝ) < t * 10 ^ 8 := by
      have h1 : (lo : ℝ) * 3200 ≤ ((bs : ℝ) + (sz : ℝ) * left) * rg.rm := by
        exact_mod_cast Nat.div_mul_le_self ((bs + sz * left) * rg.rm) 3200
      have ha' : (bs : ℝ) + (sz : ℝ) * left < (bs : ℝ) + (sz : ℝ) * (32 * Δ) := by
        have := mul_lt_mul_of_pos_left (by linarith only [hleft] : (left : ℝ) < 32 * Δ) hsz_pos
        linarith only [this]
      have hb' : (rg.rm : ℝ) ≤ H * 10 ^ 8 := by linarith
      have hnn : (0 : ℝ) ≤ (bs : ℝ) + (sz : ℝ) * left :=
        add_nonneg (Nat.cast_nonneg _) (mul_nonneg hsz_pos.le (Nat.cast_nonneg _))
      have h2 : ((bs : ℝ) + (sz : ℝ) * left) * (rg.rm : ℝ) <
          ((bs : ℝ) + (sz : ℝ) * (32 * Δ)) * (H * 10 ^ 8) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb' hnn)
          (mul_lt_mul_of_pos_right ha' (mul_pos hH0 (by norm_num)))
      linarith only [h1, h2, ht_Δ]
    have hhi_ge : t * 10 ^ 8 ≤ (hi0 : ℝ) := by
      have h1 : ((bs : ℝ) + (sz : ℝ) * right) * rg.rx ≤ (hi0 : ℝ) * 3200 := by
        exact_mod_cast le_divUp_mul (x := (bs + sz * right) * rg.rx) (by omega : 0 < 3200)
      have ha' : (bs : ℝ) + (sz : ℝ) * (32 * Δ) ≤ (bs : ℝ) + (sz : ℝ) * right := by
        have := mul_le_mul_of_nonneg_left (by linarith only [hright] : 32 * Δ ≤ (right : ℝ)) hsz_pos.le
        linarith only [this]
      have hb' : H * 10 ^ 8 ≤ (rg.rx : ℝ) := by linarith
      have h2 : ((bs : ℝ) + (sz : ℝ) * (32 * Δ)) * (H * 10 ^ 8) ≤
          ((bs : ℝ) + (sz : ℝ) * right) * (rg.rx : ℝ) :=
        mul_le_mul ha' hb' (mul_nonneg hH0.le (by norm_num))
          (add_nonneg (Nat.cast_nonneg _) (mul_nonneg hsz_pos.le (Nat.cast_nonneg _)))
      linarith only [h1, h2, ht_Δ]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cand_finish_bounds ht_le_M lo hi0 hlo_lt.le hhi_ge (fun _ => hlo_lt)
    have hmk : mkCand fp rc.a rc.b rc.h rg 1 i k =
        some ⟨i, k, min lo 65999999, min 66000000 (max (min hi0 66000000) (lo + 1))⟩ := by
      unfold mkCand
      simp only [nmin_eq, nmax_eq, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, nat_add_eq,
        nat_sub_eq, nat_mul_eq, nat_div_eq, Bool.or_eq_true,
        ↓reduceIte, Nat.reduceEqDiff]
      simp only [natOfCase, Nat.reduceEqDiff, ↓reduceIte] at hnot_skip
      rw [if_neg hnot_skip, if_neg (by tauto)]
      dsimp only
      rw [if_pos h1]
    exact ⟨_, mem_candidatesOf hi_mem hk_mem hmk, rfl, h2, h3, h4, h5, h6, fun h => by cases h⟩
  | case2 =>
    obtain ⟨ht_gt, ht_HV⟩ := hc2 rfl
    have hlo_lt : (rg.rm : ℝ) < t * 10 ^ 8 := by linarith
    have hhi_ge : t * 10 ^ 8 ≤ (rg.tx : ℝ) := by
      have : t ≤ min (H + V) (66 / 100) := le_min ht_HV ht_le_M
      linarith
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cand_finish_bounds ht_le_M rg.rm rg.tx hlo_lt.le hhi_ge (fun _ => hlo_lt)
    have hmk : mkCand fp rc.a rc.b rc.h rg 2 i k =
        some ⟨i, k, min rg.rm 65999999, min 66000000 (max (min rg.tx 66000000) (rg.rm + 1))⟩ := by
      unfold mkCand
      simp only [nmin_eq, nmax_eq, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, nat_add_eq,
        nat_mul_eq, Bool.or_eq_true, ↓reduceIte, Nat.reduceEqDiff]
      simp only [natOfCase, Nat.reduceEqDiff, ↓reduceIte] at hnot_skip
      rw [if_neg hnot_skip, if_pos h1]
    exact ⟨_, mem_candidatesOf hi_mem hk_mem hmk, rfl, h2, h3, h4, h5, h6, fun h => by cases h⟩
  | case3 =>
    have htHV : t = H + V := hc3 rfl
    have hlo_le : (rg.tm : ℝ) ≤ t * 10 ^ 8 := by linarith
    have hhi_ge : t * 10 ^ 8 ≤ (rg.tx : ℝ) := by
      have : t ≤ min (H + V) (66 / 100) := le_min htHV.le ht_le_M
      linarith
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      cand_finish_bounds (c := .case3) ht_le_M rg.tm rg.tx hlo_le hhi_ge (fun h => absurd rfl h)
    have hmk : mkCand fp rc.a rc.b rc.h rg 3 i k =
        some ⟨i, k, min rg.tm 65999999, min 66000000 (max (min rg.tx 66000000) (rg.tm + 1))⟩ := by
      unfold mkCand
      simp only [nmin_eq, nmax_eq, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, nat_add_eq,
        nat_mul_eq, Bool.or_eq_true, ↓reduceIte, Nat.reduceEqDiff]
      simp only [natOfCase, ↓reduceIte] at hnot_skip
      rw [if_neg hnot_skip, if_pos h1]
    exact ⟨_, mem_candidatesOf hi_mem hk_mem hmk, rfl, h2, h3, h4, h5, h6,
      fun _ => ⟨rfl, by rw [min_eq_left hrg_txM]⟩⟩

set_option maxHeartbeats 800000 in
lemma cand_of_supp_sound (fam : Family) (rc : RawCell) (rg : CellRanges)
    (hbs : CellBasicSpec fam rc)
    (c : RoundedCase) (H V n0 n1 t : ℝ)
    (hH0 : 0 < H) (htpos : 0 < t) (ht_le_M : t ≤ 66 / 100)
    (hn0a : (rc.a : ℝ) / 32 ≤ n0) (hn0b : n0 ≤ ((rc.a : ℝ) + (rc.h : ℝ)) / 32)
    (hn1a : (rc.b : ℝ) / 32 ≤ n1) (hn1b : n1 ≤ ((rc.b : ℝ) + (sideBOf rc.a rc.b rc.h : ℝ)) / 32)
    (hrg_w : rg.w = sideBOf rc.a rc.b rc.h)
    (hrg_rm9 : 9000000 ≤ rg.rm) (hrg_txM : rg.tx ≤ 66000000)
    (hH_lo : (rg.rm : ℝ) / 10 ^ 8 ≤ H) (hH_hi : H ≤ (rg.rx : ℝ) / 10 ^ 8)
    (hHV_lo : (rg.tm : ℝ) / 10 ^ 8 ≤ H + V)
    (hHV_hi : min (H + V) (66 / 100) ≤ (rg.tx : ℝ) / 10 ^ 8)
    (hy1_nn : 0 ≤ n1 - layerDelta1 (fam.triple.g * H) H t)
    (hceil_y : (Nat.ceil (n1 - layerDelta1 (fam.triple.g * H) H t) : ℝ) ≤
      n0 - layerDelta0 (fam.triple.g * H) t)
    (hy1_ge1 : t ≤ H → 1 ≤ n1 - layerDelta1 (fam.triple.g * H) H t)
    (hc0 : c = .case0 → t ≤ fam.triple.g * H)
    (hc1 : c = .case1 → fam.triple.g * H < t ∧ t ≤ H)
    (hc2 : c = .case2 → H < t ∧ 64 ≤ rc.b ∧ t ≤ H + V)
    (hc3 : c = .case3 → H < t ∧ t = H + V) :
    let tr := fam.triple
    let y0 := n0 - layerDelta0 (tr.g * H) t
    let y1 := n1 - layerDelta1 (tr.g * H) H t
    ∀ kp ∈ roundCountSupport rc.toCellRow.omega y0 y1,
      ∃ cd ∈ candidatesOf (famP fam) rc.a rc.b rc.h rg (natOfCase c),
        kp = ((cd.i : ℝ) / 32, (cd.k : ℝ) / 32) ∧
        (cd.lo : ℝ) ≤ t * 10 ^ 8 ∧ t * 10 ^ 8 ≤ (cd.hi : ℝ) ∧
        (c ≠ .case3 → (cd.lo : ℝ) < t * 10 ^ 8) ∧
        cd.lo < cd.hi ∧ cd.hi ≤ 66000000 ∧
        (c = .case3 → cd.lo = min rg.tm 65999999 ∧ cd.hi = min 66000000 (max rg.tx (rg.tm + 1))) := by
  dsimp only
  set tr := fam.triple
  set y0 := n0 - layerDelta0 (tr.g * H) t
  set y1 := n1 - layerDelta1 (tr.g * H) H t
  set ω := rc.toCellRow.omega
  set j := natOfCase c
  have htr := fam_triple_valid fam
  have hh_pos : 0 < rc.h := by rcases hbs.h_valid with h | h | h | h <;> omega
  have hh_dvd32 : rc.h ∣ 32 := by rcases hbs.h_valid with h | h | h | h <;> rw [h] <;> decide
  have hh_dvd_a : rc.h ∣ rc.a := Nat.dvd_of_mod_eq_zero hbs.a_mod
  have hh_dvd_b : rc.h ∣ rc.b := Nat.dvd_of_mod_eq_zero hbs.b_mod
  have hω_eq : ω = (rc.h : ℝ) / 32 := by simp [ω, CellRow.omega, RawCell.toCellRow, countDenom]
  have hω_pos : 0 < ω := by rw [hω_eq]; exact div_pos (by exact_mod_cast hh_pos) (by norm_num)
  have h32_eq : 32 / rc.h * rc.h = 32 := Nat.div_mul_cancel hh_dvd32
  have h1_mult : ∀ m : Nat, ((m * (32 / rc.h) : Nat) : ℤ) * ω = (m : ℝ) := by
    intro m
    rw [Int.cast_natCast, hω_eq]; push_cast
    have h32r : ((32 / rc.h : Nat) : ℝ) * (rc.h : ℝ) = 32 := by exact_mod_cast h32_eq
    linear_combination (m : ℝ) / 32 * h32r
  have hmult_of_dvd : ∀ x : Nat, rc.h ∣ x → ((x / rc.h : Nat) : ℤ) * ω = (x : ℝ) / 32 := by
    intro x hx
    rw [Int.cast_natCast, hω_eq]; push_cast
    have hr : ((x / rc.h : Nat) : ℝ) * (rc.h : ℝ) = (x : ℝ) := by exact_mod_cast Nat.div_mul_cancel hx
    linear_combination hr / 32
  have hw_dvd : rc.h ∣ rg.w := by
    rw [hrg_w, sideBOf_eq]; split_ifs <;> simp
  have hgh : 0 < tr.g * H := mul_pos htr.1 hH0
  have h1gh : 0 < (1 - tr.g) * H := mul_pos (by linarith [htr.2.1]) hH0
  intro kp hkp
  obtain ⟨ϑ, hϑ, hϑeq⟩ := mem_roundCountSupport_exists hkp
  have hkp1 : kp.1 = roundCountCoord ω y0 ϑ := (congrArg Prod.fst hϑeq).symm
  have hkp2 : kp.2 = roundCountCoord ω y1 ϑ := (congrArg Prod.snd hϑeq).symm
  obtain ⟨q0, hq0⟩ := roundCountCoord_mult (ω := ω) (y := y0) (ϑ := ϑ)
  obtain ⟨q1, hq1⟩ := roundCountCoord_mult (ω := ω) (y := y1) (ϑ := ϑ)
  rw [← hkp1] at hq0; rw [← hkp2] at hq1
  have hd0 : |kp.1 - y0| < ω := hkp1 ▸ roundCountCoord_abs_lt hω_pos hϑ
  have hd1 : |kp.2 - y1| < ω := hkp2 ▸ roundCountCoord_abs_lt hω_pos hϑ
  have hΔ0_le : layerDelta0 (tr.g * H) t ≤ 1 := min_le_left _ _
  have hΔ0_nn : 0 ≤ layerDelta0 (tr.g * H) t := le_min (by norm_num) (div_nonneg htpos.le hgh.le)
  have hΔ1_le : layerDelta1 (tr.g * H) H t ≤ 1 := min_le_left _ _
  have hΔ1_nn : 0 ≤ layerDelta1 (tr.g * H) H t :=
    le_min (by norm_num) (div_nonneg (le_max_right _ _) (by linarith))
  have hy0_ge1 : 1 ≤ y0 := by
    have : (64 : ℝ) ≤ (rc.a : ℝ) := by exact_mod_cast hbs.a_ge
    dsimp [y0]; linarith
  have hq0_ge : ((32 / rc.h : Nat) : ℤ) ≤ q0 := by
    apply round_ge_int_mult hω_pos hq0 hd0
    have h1m := h1_mult 1
    simp only [one_mul, Nat.cast_one] at h1m
    linarith
  have hq1_ge0 : (0 : ℤ) ≤ q1 :=
    round_ge_int_mult hω_pos hq1 hd1 (by simpa only [Int.cast_zero, zero_mul] using hy1_nn)
  set q0n : Nat := q0.toNat
  set q1n : Nat := q1.toNat
  have hq0n : (q0n : ℤ) = q0 := Int.toNat_of_nonneg (le_trans (Int.natCast_nonneg _) hq0_ge)
  have hq1n : (q1n : ℤ) = q1 := Int.toNat_of_nonneg hq1_ge0
  set i : Nat := q0n * rc.h
  set k : Nat := q1n * rc.h
  have hkp_eq : kp = ((i : ℝ) / 32, (k : ℝ) / 32) := by
    ext
    · rw [hq0, ← hq0n, hω_eq]; dsimp [i]; push_cast; ring
    · rw [hq1, ← hq1n, hω_eq]; dsimp [k]; push_cast; ring
  have hi_ge32 : 32 ≤ i := by
    have : 32 / rc.h ≤ q0n := by omega
    calc 32 = 32 / rc.h * rc.h := h32_eq.symm
      _ ≤ q0n * rc.h := Nat.mul_le_mul_right _ this
  have hceil_ik : divUp k 32 * 32 ≤ i := by
    set cy := Nat.ceil y1
    have hq1_le : q1 ≤ ((cy * (32 / rc.h) : Nat) : ℤ) := by
      apply round_le_int_mult hω_pos hq1 hd1
      rw [h1_mult cy]; exact Nat.le_ceil y1
    have hq0_ge' : ((cy * (32 / rc.h) : Nat) : ℤ) ≤ q0 := by
      apply round_ge_int_mult hω_pos hq0 hd0
      rw [h1_mult cy]; exact hceil_y
    have hk_le : k ≤ cy * 32 := by
      have : q1n ≤ cy * (32 / rc.h) := by omega
      calc k = q1n * rc.h := rfl
        _ ≤ cy * (32 / rc.h) * rc.h := Nat.mul_le_mul_right _ this
        _ = cy * 32 := by rw [mul_assoc, h32_eq]
    have hi_ge : cy * 32 ≤ i := by
      have : cy * (32 / rc.h) ≤ q0n := by omega
      calc cy * 32 = cy * (32 / rc.h) * rc.h := by rw [mul_assoc, h32_eq]
        _ ≤ q0n * rc.h := Nat.mul_le_mul_right _ this
    have hdu : divUp k 32 ≤ cy := divUp_le_of_le_mul (by omega) hk_le
    omega
  have hk_ge : (if j = 3 then 0 else 32) ≤ k := by
    by_cases hj3 : j = 3
    · simp [hj3]
    · simp only [hj3, ↓reduceIte]
      have hy1_1 : 1 ≤ y1 := by
        cases c with
        | case0 =>
          apply hy1_ge1
          have : tr.g * H ≤ H := by linarith only [h1gh]
          linarith [hc0 rfl]
        | case1 => exact hy1_ge1 (hc1 rfl).2
        | case2 =>
          have hb64 : (64 : ℝ) ≤ (rc.b : ℝ) := by exact_mod_cast (hc2 rfl).2.1
          dsimp [y1]; linarith
        | case3 => exact absurd rfl hj3
      have hq1_1 : ((32 / rc.h : Nat) : ℤ) ≤ q1 := by
        apply round_ge_int_mult hω_pos hq1 hd1
        have h1m := h1_mult 1
        simp only [one_mul, Nat.cast_one] at h1m
        linarith
      have : 32 / rc.h ≤ q1n := by omega
      calc 32 = 32 / rc.h * rc.h := h32_eq.symm
        _ ≤ q1n * rc.h := Nat.mul_le_mul_right _ this
  have hbound_i : ∀ (loN hiN : Nat), rc.h ∣ loN → rc.h ∣ hiN →
      (loN : ℝ) / 32 ≤ y0 → y0 ≤ (hiN : ℝ) / 32 →
      loN / rc.h ≤ q0n ∧ q0n ≤ hiN / rc.h := by
    intro loN hiN dlo dhi hlo hhi
    have a1 := round_ge_int_mult hω_pos hq0 hd0 (by rw [hmult_of_dvd loN dlo]; exact hlo)
    have a2 := round_le_int_mult hω_pos hq0 hd0 (by rw [hmult_of_dvd hiN dhi]; exact hhi)
    omega
  have hbound_k : ∀ (loN hiN : Nat), rc.h ∣ loN → rc.h ∣ hiN →
      (loN : ℝ) / 32 ≤ y1 → y1 ≤ (hiN : ℝ) / 32 →
      loN / rc.h ≤ q1n ∧ q1n ≤ hiN / rc.h := by
    intro loN hiN dlo dhi hlo hhi
    have a1 := round_ge_int_mult hω_pos hq1 hd1 (by rw [hmult_of_dvd loN dlo]; exact hlo)
    have a2 := round_le_int_mult hω_pos hq1 hd1 (by rw [hmult_of_dvd hiN dhi]; exact hhi)
    omega
  have hmem_step : ∀ (loN hiN qn : Nat), rc.h ∣ loN → rc.h ∣ hiN → loN ≤ hiN →
      loN / rc.h ≤ qn → qn ≤ hiN / rc.h →
      qn * rc.h ∈ stepList ((hiN - loN) / rc.h + 1) loN rc.h := by
    intro loN hiN qn dlo dhi hle h1 h2
    have hsub : (hiN - loN) / rc.h = hiN / rc.h - loN / rc.h := by
      have e1 := Nat.div_mul_cancel dlo
      have e2 := Nat.div_mul_cancel dhi
      have e3 : (hiN / rc.h - loN / rc.h) * rc.h = hiN - loN := by
        rw [Nat.sub_mul, e1, e2]
      rw [← e3, Nat.mul_div_cancel _ hh_pos]
    have heq : qn * rc.h = loN + (qn - loN / rc.h) * rc.h := by
      rw [Nat.sub_mul, Nat.div_mul_cancel dlo]
      have : loN ≤ qn * rc.h := by
        calc loN = loN / rc.h * rc.h := (Nat.div_mul_cancel dlo).symm
          _ ≤ qn * rc.h := Nat.mul_le_mul_right _ h1
      omega
    rw [heq]
    exact mem_stepList_of_mul _ _ _ _ (by omega)
  have ha32 : 32 ≤ rc.a := by have := hbs.a_ge; omega
  have hb32 : 32 ≤ rc.b := hbs.b_ge
  have hda32 : rc.h ∣ rc.a - 32 := Nat.dvd_sub hh_dvd_a hh_dvd32
  have hdb32 : rc.h ∣ rc.b - 32 := Nat.dvd_sub hh_dvd_b hh_dvd32
  have hi_mem : i ∈ candIList rc.a rc.h j := by
    unfold candIList
    simp only [nat_sub_eq, nat_add_eq, nat_div_eq, Nat.beq_eq]
    by_cases hj0 : j = 0
    · rw [if_pos hj0]
      have ⟨b1, b2⟩ := hbound_i (rc.a - 32) (rc.a + rc.h) hda32 (dvd_add hh_dvd_a dvd_rfl)
        (by rw [Nat.cast_sub ha32]; push_cast; dsimp [y0]; linarith)
        (by push_cast; dsimp [y0]; linarith)
      have hcnt : (rc.a + rc.h - (rc.a - 32)) / rc.h + 1 = 32 / rc.h + 2 := by
        rw [show rc.a + rc.h - (rc.a - 32) = 32 + rc.h by omega,
            Nat.add_div_right _ hh_pos]
      rw [← hcnt]
      exact hmem_step _ _ q0n hda32 (dvd_add hh_dvd_a dvd_rfl) (by omega) b1 b2
    · rw [if_neg hj0]
      have hΔ0_eq : layerDelta0 (tr.g * H) t = 1 := by
        have hgt : tr.g * H < t := by
          cases c with
          | case0 => exact absurd rfl hj0
          | case1 => exact (hc1 rfl).1
          | case2 => linarith only [(hc2 rfl).1, h1gh]
          | case3 => linarith only [(hc3 rfl).1, h1gh]
        unfold layerDelta0; exact min_eq_left ((one_le_div hgh).mpr hgt.le)
      have ⟨b1, b2⟩ := hbound_i (rc.a - 32) (rc.a - 32 + rc.h) hda32 (dvd_add hda32 dvd_rfl)
        (by rw [Nat.cast_sub ha32]; push_cast; dsimp [y0]; linarith)
        (by rw [Nat.cast_add, Nat.cast_sub ha32]; push_cast; dsimp [y0]; linarith)
      have hcnt : (rc.a - 32 + rc.h - (rc.a - 32)) / rc.h + 1 = 2 := by
        rw [Nat.add_sub_cancel_left, Nat.div_self hh_pos]
      rw [← hcnt]
      exact hmem_step _ _ q0n hda32 (dvd_add hda32 dvd_rfl) (by omega) b1 b2
  have hk_mem : k ∈ candKList rc.b rc.h rg.w j := by
    unfold candKList
    simp only [nat_sub_eq, nat_add_eq, nat_div_eq, Nat.beq_eq, Nat.ble_eq]
    cases c with
    | case0 =>
      simp only [j, natOfCase, ↓reduceIte, show ¬ (2 ≤ 0) by omega]
      have hΔ1_eq : layerDelta1 (tr.g * H) H t = 0 := by
        unfold layerDelta1
        rw [max_eq_right (by linarith [hc0 rfl]), zero_div, min_eq_right (by norm_num)]
      have ⟨b1, b2⟩ := hbound_k rc.b (rc.b + rg.w) hh_dvd_b (dvd_add hh_dvd_b hw_dvd)
        (by dsimp [y1]; linarith)
        (by rw [hrg_w, Nat.cast_add]; dsimp [y1]; linarith)
      exact hmem_step _ _ q1n hh_dvd_b (dvd_add hh_dvd_b hw_dvd) (by omega) b1 b2
    | case1 =>
      simp only [j, natOfCase, Nat.reduceEqDiff, ↓reduceIte, show ¬ (2 ≤ 1) by omega]
      have ⟨b1, b2⟩ := hbound_k (rc.b - 32) (rc.b + rg.w) hdb32 (dvd_add hh_dvd_b hw_dvd)
        (by rw [Nat.cast_sub hb32]; push_cast; dsimp [y1]; linarith)
        (by rw [hrg_w, Nat.cast_add]; dsimp [y1]; linarith)
      exact hmem_step _ _ q1n hdb32 (dvd_add hh_dvd_b hw_dvd) (by omega) b1 b2
    | case2 =>
      simp only [j, natOfCase, Nat.reduceEqDiff, ↓reduceIte, le_refl]
      have hΔ1_eq : layerDelta1 (tr.g * H) H t = 1 := by
        unfold layerDelta1
        rw [max_eq_left (by linarith only [(hc2 rfl).1, h1gh]),
            min_eq_left ((one_le_div (by linarith)).mpr (by linarith [(hc2 rfl).1]))]
      have ⟨b1, b2⟩ := hbound_k (rc.b - 32) (rc.b - 32 + rg.w) hdb32 (dvd_add hdb32 hw_dvd)
        (by rw [Nat.cast_sub hb32]; push_cast; dsimp [y1]; linarith)
        (by rw [hrg_w, Nat.cast_add, Nat.cast_sub hb32]; push_cast; dsimp [y1]; linarith)
      exact hmem_step _ _ q1n hdb32 (dvd_add hdb32 hw_dvd) (by omega) b1 b2
    | case3 =>
      simp only [j, natOfCase, Nat.reduceEqDiff, ↓reduceIte, show 2 ≤ 3 by omega]
      have hΔ1_eq : layerDelta1 (tr.g * H) H t = 1 := by
        unfold layerDelta1
        rw [max_eq_left (by linarith only [(hc3 rfl).1, h1gh]),
            min_eq_left ((one_le_div (by linarith)).mpr (by linarith [(hc3 rfl).1]))]
      have ⟨b1, b2⟩ := hbound_k (rc.b - 32) (rc.b - 32 + rg.w) hdb32 (dvd_add hdb32 hw_dvd)
        (by rw [Nat.cast_sub hb32]; push_cast; dsimp [y1]; linarith)
        (by rw [hrg_w, Nat.cast_add, Nat.cast_sub hb32]; push_cast; dsimp [y1]; linarith)
      exact hmem_step _ _ q1n hdb32 (dvd_add hdb32 hw_dvd) (by omega) b1 b2
  have hnot_skip : ¬ (k < (if j = 3 then 0 else 32) ∨ i < max 32 (divUp k 32 * 32)) := by
    omega
  have hkp1_r : kp.1 = (i : ℝ) / 32 := congrArg Prod.fst hkp_eq
  have hkp2_r : kp.2 = (k : ℝ) / 32 := congrArg Prod.snd hkp_eq
  rw [hkp1_r, hω_eq] at hd0
  rw [hkp2_r, hω_eq] at hd1
  obtain ⟨cd, hcd_mem, hcd_ik, h2, h3, h4, h5, h6, h7⟩ :=
    mkCand_enclosure fam rc rg c H V n0 n1 t i k hH0 htpos ht_le_M
      hn0a hn0b hn1a hn1b hrg_w hrg_rm9 hrg_txM hH_lo hH_hi hHV_lo hHV_hi
      hd0 hd1 hi_mem hk_mem hnot_skip
      hc0 hc1 (fun h => ⟨(hc2 h).1, (hc2 h).2.2⟩) (fun h => (hc3 h).2)
  exact ⟨cd, hcd_mem, hkp_eq.trans hcd_ik.symm, h2, h3, h4, h5, h6, h7⟩

lemma pick_common_grid_seg (rg : CellRanges) (c : RoundedCase) (H V t : ℝ)
    (htpos : 0 < t) (ht_le_M : t ≤ 66 / 100)
    (hHV_lo : (rg.tm : ℝ) / 10 ^ 8 ≤ H + V)
    (hHV_hi : min (H + V) (66 / 100) ≤ (rg.tx : ℝ) / 10 ^ 8)
    (hc3_eq : c = .case3 → t = H + V) :
    ∃ m < 67,
      ((gridTau m * 500000 : Nat) : ℝ) ≤ t * 10 ^ 8 ∧
      t * 10 ^ 8 ≤ ((gridTau (m + 1) * 500000 : Nat) : ℝ) ∧
      (c ≠ .case3 → ((gridTau m * 500000 : Nat) : ℝ) < t * 10 ^ 8) ∧
      (c = .case3 →
        min rg.tm 65999999 < gridTau (m + 1) * 500000 ∧
        gridTau m * 500000 < min 66000000 (max rg.tx (rg.tm + 1))) := by
  by_cases hc3 : c = .case3
  · set L := min rg.tm 65999999
    set R := min 66000000 (max rg.tx (rg.tm + 1))
    have htHV : t = H + V := hc3_eq hc3
    have hL_le : (L : ℝ) ≤ t * 10 ^ 8 := by
      dsimp [L]; rw [Nat.cast_min]; push_cast; linarith [min_le_left (rg.tm : ℝ) 65999999]
    have hR_ge : t * 10 ^ 8 ≤ (R : ℝ) := by
      have h1 : t ≤ min (H + V) (66 / 100) := le_min htHV.le ht_le_M
      dsimp [R]; rw [Nat.cast_min, Nat.cast_max]; push_cast
      exact le_min (by linarith only [ht_le_M])
        (le_max_of_le_left (by linarith only [h1, hHV_hi]))
    have hLR : L < R := by dsimp [L, R]; omega
    by_cases heq : t * 10 ^ 8 = (L : ℝ)
    · have hltM : t * 10 ^ 8 < 66000000 := by
        rw [heq]; have : L < 66000000 := by dsimp [L]; omega
        exact_mod_cast this
      obtain ⟨m, hm, hm0, hm1⟩ := exists_grid_Ico (by linarith) hltM
      refine ⟨m, hm, hm0, hm1.le, fun h => absurd hc3 h, fun _ => ⟨?_, ?_⟩⟩
      · have : (L : ℝ) < ((gridTau (m + 1) * 500000 : Nat) : ℝ) := by linarith
        exact_mod_cast this
      · have hLRr : (L : ℝ) < (R : ℝ) := by exact_mod_cast hLR
        have : ((gridTau m * 500000 : Nat) : ℝ) < (R : ℝ) := by linarith
        exact_mod_cast this
    · have hgt : (L : ℝ) < t * 10 ^ 8 := lt_of_le_of_ne hL_le (Ne.symm heq)
      obtain ⟨m, hm, hm0, hm1⟩ := exists_grid_Ioc (x := t * 10 ^ 8) (by linarith only [htpos]) (by linarith only [ht_le_M])
      refine ⟨m, hm, hm0.le, hm1, fun h => absurd hc3 h, fun _ => ⟨?_, ?_⟩⟩
      · have : (L : ℝ) < ((gridTau (m + 1) * 500000 : Nat) : ℝ) := by linarith
        exact_mod_cast this
      · have : ((gridTau m * 500000 : Nat) : ℝ) < (R : ℝ) := by linarith
        exact_mod_cast this
  · obtain ⟨m, hm, hm0, hm1⟩ := exists_grid_Ioc (x := t * 10 ^ 8) (by linarith only [htpos]) (by linarith only [ht_le_M])
    exact ⟨m, hm, hm0.le, hm1, fun _ => hm0, fun h => absurd h hc3⟩

private lemma mkLoaded_s (fp vm j cd s) : (mkLoaded fp vm j cd s).s = s := rfl
private lemma mkLoaded_i (fp vm j cd s) : (mkLoaded fp vm j cd s).i = cd.i := rfl
private lemma mkLoaded_k (fp vm j cd s) : (mkLoaded fp vm j cd s).k = cd.k := rfl
private lemma mkLoaded_lo (fp vm j cd s) : (mkLoaded fp vm j cd s).lo = cd.lo := rfl
private lemma mkLoaded_hi (fp vm j cd s) : (mkLoaded fp vm j cd s).hi = cd.hi := rfl
private lemma mkLoaded_K (fp vm j cd s) : (mkLoaded fp vm j cd s).K = kOf fp j cd.i cd.k := rfl
private lemma swarC_sign67 : swarC.sign67 = cSign67 := rfl

set_option maxHeartbeats 800000 in
lemma ordered_pair_sound (fam : Family) {d : Nat} {tree : BTree Series} {segs : List SegRow}
    (spec : SegTableSpec fam d tree segs)
    (rc : RawCell) (rg : CellRanges) (hbs : CellBasicSpec fam rc)
    (c : RoundedCase) (loaded : List LoadedCand)
    (hloaded : ∀ cd ∈ candidatesOf (famP fam) rc.a rc.b rc.h rg (natOfCase c),
      ∃ sid s,
        BTree.getAt d tree sid = some s ∧
        s.h = rc.h ∧ s.j = natOfCase c ∧ s.i = cd.i ∧ s.k = cd.k ∧
        s.gLo ≤ bisectLo cd.lo ∧ bisectHi cd.hi ≤ s.gHi ∧
        mkLoaded (famP fam) rc.toVecMod (natOfCase c) cd s ∈ loaded)
    (hpairs : ∀ x ∈ loaded, ∀ y ∈ loaded, checkOnePair swarC (famP fam) rc.h x y = true)
    (m : Nat) (hm_lt : m < 67) (t : ℝ) (htpos : 0 < t)
    (hm0 : ((gridTau m * 500000 : Nat) : ℝ) ≤ t * 10 ^ 8)
    (hm1 : t * 10 ^ 8 ≤ ((gridTau (m + 1) * 500000 : Nat) : ℝ))
    (hm_in_cd : ∀ cd : Cand,
      (cd.lo : ℝ) ≤ t * 10 ^ 8 → t * 10 ^ 8 ≤ (cd.hi : ℝ) →
      (c ≠ .case3 → (cd.lo : ℝ) < t * 10 ^ 8) →
      cd.lo < cd.hi → cd.hi ≤ 66000000 →
      (c = .case3 → cd.lo = min rg.tm 65999999 ∧ cd.hi = min 66000000 (max rg.tx (rg.tm + 1))) →
      cd.lo < gridTau (m + 1) * 500000 ∧ gridTau m * 500000 < cd.hi ∧
      bisectLo cd.lo ≤ m ∧ m < bisectHi cd.hi)
    (supp : Finset (ℝ × ℝ))
    (hcand_of_supp : ∀ kp ∈ supp,
      ∃ cd ∈ candidatesOf (famP fam) rc.a rc.b rc.h rg (natOfCase c),
        kp = ((cd.i : ℝ) / 32, (cd.k : ℝ) / 32) ∧
        (cd.lo : ℝ) ≤ t * 10 ^ 8 ∧ t * 10 ^ 8 ≤ (cd.hi : ℝ) ∧
        (c ≠ .case3 → (cd.lo : ℝ) < t * 10 ^ 8) ∧
        cd.lo < cd.hi ∧ cd.hi ≤ 66000000 ∧
        (c = .case3 → cd.lo = min rg.tm 65999999 ∧ cd.hi = min 66000000 (max rg.tx (rg.tm + 1))))
    (kp1 kp2 : ℝ × ℝ) (seg1 seg2 : SegRow)
    (hkp1 : kp1 ∈ supp) (hkp2 : kp2 ∈ supp)
    (ho1 : kp2.1 ≤ kp1.1) (hd1' : kp1.1 - kp2.1 ≤ rc.toCellRow.omega)
    (ho2 : kp2.2 ≤ kp1.2) (hd2' : kp1.2 - kp2.2 ≤ rc.toCellRow.omega)
    (hseg1 : seg1 ∈ segs)
    (hmk1 : seg1.matchesKey rc.h c kp1 (gridTau m * 500000) (gridTau (m + 1) * 500000))
    (hseg2 : seg2 ∈ segs)
    (hmk2 : seg2.matchesKey rc.h c kp2 (gridTau m * 500000) (gridTau (m + 1) * 500000)) :
    RoundedPriceIneqWithMargin fam.triple.g fam.triple.ν fam.triple.wbar c
      rc.toCellRow.toCountRegion t kp1 kp2
      (seg1.priceAt t) (seg2.priceAt t) ((2 : ℝ) / 10 ^ 6 * t) ∧
    (kp1 ≠ kp2 →
      RoundedFeeIneq fam.triple.g fam.triple.ν fam.triple.wbar c t kp1 kp2
        (seg1.priceAt t) (seg2.priceAt t) seg1.feeReal seg2.feeReal) := by
  set j := natOfCase c
  set fp := famP fam
  have hj_lt : j < 4 := natOfCase_lt c
  have hω_eq : rc.toCellRow.omega = (rc.h : ℝ) / 32 := by
    simp [CellRow.omega, RawCell.toCellRow, countDenom]
  have ht0_r : ((gridTau m * 500000 : Nat) : ℝ) / 10 ^ 8 ≤ t := by linarith
  have ht1_r : t ≤ ((gridTau (m + 1) * 500000 : Nat) : ℝ) / 10 ^ 8 := by linarith
  obtain ⟨cd1, hcd1, heq1, hlo1, hhi1, hstr1, hlr1, hM1, hc31⟩ := hcand_of_supp kp1 hkp1
  obtain ⟨cd2, hcd2, heq2, hlo2, hhi2, hstr2, hlr2, hM2, hc32⟩ := hcand_of_supp kp2 hkp2
  obtain ⟨hlt11, hlt12, hmlo1, hmhi1⟩ := hm_in_cd cd1 hlo1 hhi1 hstr1 hlr1 hM1 hc31
  obtain ⟨hlt21, hlt22, hmlo2, hmhi2⟩ := hm_in_cd cd2 hlo2 hhi2 hstr2 hlr2 hM2 hc32
  obtain ⟨sid1, s1, hg1, hsh1, hsj1, hsi1, hsk1, hsglo1, hsghi1, hld1⟩ := hloaded cd1 hcd1
  obtain ⟨sid2, s2, hg2, hsh2, hsj2, hsi2, hsk2, hsglo2, hsghi2, hld2⟩ := hloaded cd2 hcd2
  have hsv1 := spec.series_valid sid1 s1 hg1
  have hsv2 := spec.series_valid sid2 s2 hg2
  have hsm1 := spec.unique_match hg1 (le_trans hsglo1 hmlo1) (lt_of_lt_of_le hmhi1 hsghi1) hseg1
    (by rw [hsh1, hsj1, hsi1, hsk1, caseOfNat_natOfCase, ← heq1]; exact hmk1)
  have hsm2 := spec.unique_match hg2 (le_trans hsglo2 hmlo2) (lt_of_lt_of_le hmhi2 hsghi2) hseg2
    (by rw [hsh2, hsj2, hsi2, hsk2, caseOfNat_natOfCase, ← heq2]; exact hmk2)
  rw [heq1, heq2] at ho1 hd1' ho2 hd2'
  rw [hω_eq] at hd1' hd2'
  have hi12 : cd2.i ≤ cd1.i := by
    have : (cd2.i : ℝ) ≤ (cd1.i : ℝ) := by dsimp at ho1; linarith
    exact_mod_cast this
  have hi_sub : cd1.i - cd2.i ≤ rc.h := by
    have : (cd1.i : ℝ) ≤ (cd2.i : ℝ) + rc.h := by dsimp at hd1'; linarith
    have : cd1.i ≤ cd2.i + rc.h := by exact_mod_cast this
    omega
  have hk12 : cd2.k ≤ cd1.k := by
    have : (cd2.k : ℝ) ≤ (cd1.k : ℝ) := by dsimp at ho2; linarith
    exact_mod_cast this
  have hk_sub : cd1.k - cd2.k ≤ rc.h := by
    have : (cd1.k : ℝ) ≤ (cd2.k : ℝ) + rc.h := by dsimp at hd2'; linarith
    have : cd1.k ≤ cd2.k + rc.h := by exact_mod_cast this
    omega
  set left := max cd1.lo cd2.lo
  set right := min cd1.hi cd2.hi
  have hlr : left < right := by
    by_cases hc3 : c = .case3
    · dsimp [left, right]
      rw [(hc31 hc3).1, (hc32 hc3).1, (hc31 hc3).2, (hc32 hc3).2]; omega
    · have : (left : ℝ) < (right : ℝ) := by
        dsimp [left, right]; rw [Nat.cast_max, Nat.cast_min]
        exact lt_of_lt_of_le (max_lt (hstr1 hc3) (hstr2 hc3)) (le_min hhi1 hhi2)
      exact_mod_cast this
  have hrightM : right ≤ 66000000 := by dsimp [right]; omega
  have hgm1 : bisectLo left ≤ m :=
    (bisectLo_le_iff (by omega) hm_lt).mpr (by dsimp [left]; omega)
  have hgm2 : m < bisectHi right :=
    (lt_bisectHi_iff hrightM hm_lt).mpr (by dsimp [right]; omega)
  have hghi : bisectHi right ≤ 67 := bisectHi_le_67 hrightM
  have hop := hpairs _ hld1 _ hld2
  unfold checkOnePair at hop
  dsimp only at hop
  simp only [mkLoaded_i, mkLoaded_k, mkLoaded_lo, mkLoaded_hi, mkLoaded_K,
    swarC_sign67, nmax_eq, nmin_eq] at hop
  have hcond1 : Bool.and (Nat.ble cd2.i cd1.i)
      (Bool.and (Nat.ble (Nat.sub cd1.i cd2.i) rc.h)
      (Bool.and (Nat.ble cd2.k cd1.k)
                (Nat.ble (Nat.sub cd1.k cd2.k) rc.h))) = true := by
    simp only [Bool.and_eq_true, Nat.ble_eq, nat_sub_eq]
    exact ⟨hi12, hi_sub, hk12, hk_sub⟩
  have hcond2 : Nat.blt (max cd1.lo cd2.lo) (min cd1.hi cd2.hi) = true := by
    rw [Nat.blt_eq]; exact hlr
  rw [if_pos hcond1, if_pos hcond2] at hop
  have hpr_ok : checkPricePair swarC
      (mkLoaded fp rc.toVecMod j cd1 s1) (mkLoaded fp rc.toVecMod j cd2 s2)
      (Nat.mul (kOf fp j cd1.i cd1.k) (kOf fp j cd2.i cd2.k))
      (rangeSign cSign67 (bisectLo left) (bisectHi right)) = true := by
    by_cases heq_b : Bool.and (Nat.beq cd1.i cd2.i) (Nat.beq cd1.k cd2.k) = true
    · rw [if_pos heq_b] at hop; exact hop
    · rw [if_neg heq_b, Bool.and_eq_true] at hop; exact hop.1
  have hpr := checkPricePair_sound fam rc hj_lt cd1 cd2 s1 s2 seg1 seg2 hbs.l1_le
    (by have := hsv1.i_ge; omega) (by rw [← hsi1]; exact hsv1.i_le)
    (by rw [← hsj1, ← hsi1, ← hsk1]; exact hsv1.K_le)
    (by have := hsv2.i_ge; omega) (by rw [← hsi2]; exact hsv2.i_le)
    (by rw [← hsj2, ← hsi2, ← hsk2]; exact hsv2.K_le)
    hsv1.p0_bd hsv1.p1_bd hsv2.p0_bd hsv2.p1_bd
    hgm1 hgm2 hghi hsm1.t0_eq hsm1.t1_eq hsm2.t0_eq hsm2.t1_eq
    hsm1.p0_eq hsm1.p1_eq hsm2.p0_eq hsm2.p1_eq hpr_ok ht0_r ht1_r
  dsimp only [j] at hpr; rw [caseOfNat_natOfCase, ← heq1, ← heq2] at hpr
  refine ⟨hpr, fun hne => ?_⟩
  have hne_ik : ¬ (cd1.i = cd2.i ∧ cd1.k = cd2.k) := by
    rintro ⟨e1, e2⟩; exact hne (by rw [heq1, heq2, e1, e2])
  have hfee_ok : checkFeePair swarC fp
      (mkLoaded fp rc.toVecMod j cd1 s1) (mkLoaded fp rc.toVecMod j cd2 s2)
      (Nat.mul (kOf fp j cd1.i cd1.k) (kOf fp j cd2.i cd2.k))
      (rangeSign cSign67 (bisectLo left) (bisectHi right)) = true := by
    by_cases heq_b : Bool.and (Nat.beq cd1.i cd2.i) (Nat.beq cd1.k cd2.k) = true
    · simp only [Bool.and_eq_true, Nat.beq_eq] at heq_b
      exact absurd heq_b hne_ik
    · rw [if_neg heq_b, Bool.and_eq_true] at hop; exact hop.2
  have hfee := checkFeePair_sound fam hj_lt
    (mkLoaded fp rc.toVecMod j cd1 s1) (mkLoaded fp rc.toVecMod j cd2 s2)
    seg1 seg2 rfl rfl rfl rfl
    (by change kOf fp j cd1.i cd1.k ≤ _; rw [← hsj1, ← hsi1, ← hsk1]; exact hsv1.K_le)
    (by change kOf fp j cd2.i cd2.k ≤ _; rw [← hsj2, ← hsi2, ← hsk2]; exact hsv2.K_le)
    (by change 32 ≤ cd2.i; rw [← hsi2]; exact hsv2.i_ge)
    hi12 (by change cd1.i ≤ cd2.i + 32; have := hbs.h_valid; rcases this with h | h | h | h <;> omega)
    hk12 (by change cd1.k ≤ cd2.k + 32; have := hbs.h_valid; rcases this with h | h | h | h <;> omega)
    (by change cd2.k ≤ cd2.i; have := hsv2.ceil_le; omega)
    (by change cd1.k ≤ cd1.i; have := hsv1.ceil_le; omega)
    hsv1.dp0_bd hsv1.dp1_bd hsv2.dp0_bd hsv2.dp1_bd
    hsv1.f0_bd hsv1.f1_bd hsv2.f0_bd hsv2.f1_bd
    hgm1 hgm2 hghi hsm1.t0_eq hsm1.t1_eq hsm2.t0_eq hsm2.t1_eq
    (by rw [mkLoaded_s, ← hsj1]; exact hsm1.dp0_eq)
    (by rw [mkLoaded_s, ← hsj1]; exact hsm1.dp1_eq)
    (by rw [mkLoaded_s, ← hsj2]; exact hsm2.dp0_eq)
    (by rw [mkLoaded_s, ← hsj2]; exact hsm2.dp1_eq)
    hsm1.f0_eq hsm1.f1_eq hsm2.f0_eq hsm2.f1_eq
    (by rw [mkLoaded_K, mkLoaded_K]; exact hfee_ok) htpos ht0_r ht1_r
  simp only [mkLoaded_i, mkLoaded_k] at hfee
  dsimp only [j] at hfee; rwa [caseOfNat_natOfCase, ← heq1, ← heq2] at hfee

set_option maxHeartbeats 800000 in
/-- Main soundness lemma for Conjunct (4) on a single verified `RawCell`. -/
lemma checkCell_sound (fam : Family) {d : Nat} {tree : BTree Series} {segs : List SegRow}
    (spec : SegTableSpec fam d tree segs)
    {rc : RawCell} {cw : CellW}
    (hcell : checkCell swarC d tree (famP fam) rc cw = true)
    {ι : Type} [Fintype ι] (prof : ι → ℝ) (H : ℝ)
    (hprof : prof ∈ stdSimplex ℝ ι) (hprofM : ∀ x, prof x ≤ sec7M)
    (hH : IsLayerThreshold fam.triple prof H) (hH9 : (9 / 100 : ℝ) ≤ H)
    (hcov : cellCovers rc.toCellRow fam.triple prof H)
    (v : ι) (htpos : 0 < prof v) (c : RoundedCase)
    (hocc : occCase rc.toCellRow fam.triple H (prof v)
      (∀ x1 x2 : ι, H < prof x1 → H < prof x2 → x1 = x2) c) :
    let t := prof v
    let tr := fam.triple
    let U := totalExcess prof (tr.g * H)
    let V := totalExcess prof H
    let n0 := (1 - U) / (tr.g * H)
    let n1 := (U - V) / ((1 - tr.g) * H)
    let y0 := n0 - layerDelta0 (tr.g * H) t
    let y1 := n1 - layerDelta1 (tr.g * H) H t
    let supp := roundCountSupport rc.toCellRow.omega y0 y1
    ∃ t0 t1 : Nat,
      IsCommonGridSeg t0 t1 ∧
      (t0 : ℝ) / (spendDenom : ℝ) ≤ t ∧
      t ≤ (t1 : ℝ) / (spendDenom : ℝ) ∧
      (c ≠ .case3 → (t0 : ℝ) / (spendDenom : ℝ) < t) ∧
      (∀ kp ∈ supp, ∃ seg ∈ segs, seg.matchesKey rc.toCellRow.h c kp t0 t1) ∧
      (∀ kp1 ∈ supp, ∀ seg1 ∈ segs, seg1.matchesKey rc.toCellRow.h c kp1 t0 t1 →
        ∀ kp2 ∈ supp, ∀ seg2 ∈ segs, seg2.matchesKey rc.toCellRow.h c kp2 t0 t1 →
          RoundedPriceIneqWithMargin tr.g tr.ν tr.wbar c rc.toCellRow.toCountRegion t kp1 kp2
            (seg1.priceAt t) (seg2.priceAt t) ((2 : ℝ) / 10 ^ 6 * t) ∧
          RoundedPriceIneq tr.g tr.ν tr.wbar c rc.toCellRow.toCountRegion t kp1 kp2
            (seg1.priceAt t) (seg2.priceAt t) ∧
          (kp1 ≠ kp2 →
            RoundedFeeIneq tr.g tr.ν tr.wbar c t kp1 kp2
              (seg1.priceAt t) (seg2.priceAt t) seg1.feeReal seg2.feeReal)) := by
  dsimp only
  have hbasic : checkCellBasic (famP fam) rc = true := checkCell_basic hcell
  unfold checkCell at hcell
  rw [if_pos hbasic] at hcell
  have hbs := checkCellBasic_sound fam rc hbasic
  cases hrg : rangesOf (famP fam) rc.a rc.b rc.h with
  | none => simp [hrg] at hcell
  | some rg =>
    simp only [hrg, Bool.and_eq_true] at hcell
    rcases hcell with ⟨hc0, hc1, hc2⟩
    set tr := fam.triple
    set fp := famP fam
    set t := prof v
    set U := totalExcess prof (tr.g * H)
    set V := totalExcess prof H
    set n0 := (1 - U) / (tr.g * H)
    set n1 := (U - V) / ((1 - tr.g) * H)
    set y0 := n0 - layerDelta0 (tr.g * H) t
    set y1 := n1 - layerDelta1 (tr.g * H) H t
    set ω := rc.toCellRow.omega
    set supp := roundCountSupport ω y0 y1
    set j := natOfCase c
    have hj_lt : j < 4 := natOfCase_lt c
    have htr := fam_triple_valid fam
    obtain ⟨_, hH_eq, hU_eq, hV_eq, _, _⟩ := profile_layer_props htr hprof hH
    obtain ⟨hy1_nn, hceil_y, hy1_ge1, ht_le_HV, ht_eq_HV⟩ := rival_counts_props htr hprof hH v
    have hM_eq : sec7M = 66 / 100 := by simp [sec7M, sec7MQ]
    have ht_le_M : t ≤ 66 / 100 := hM_eq ▸ hprofM v
    have hrect_mem := hcov.1
    simp only [CountRegion.rect, Set.mem_prod, Set.mem_Icc, CellRow.toCountRegion,
      RawCell.toCellRow, cellRow_mk_sideB, countDenom] at hrect_mem
    push_cast at hrect_mem
    rcases hrect_mem with ⟨⟨hn0a, hn0b⟩, ⟨hn1a, hn1b⟩⟩
    have hn0b' : n0 ≤ ((rc.a + rc.h : Nat) : ℝ) / 32 := by push_cast; exact hn0b
    have hn1b' : n1 ≤ ((rc.b + sideBOf rc.a rc.b rc.h : Nat) : ℝ) / 32 := by push_cast; exact hn1b
    obtain ⟨hrg_w, hrg_rm9, hrg_txM, hrg_bd⟩ := rangesOf_some_sound fam (by have := hbs.a_ge; omega) hrg
    have hbd := hrg_bd hn0a hn0b' hn1a hn1b' (hH_eq ▸ hH9)
    rw [← hH_eq, ← hU_eq, ← hV_eq] at hbd
    rcases hbd with ⟨hH_lo, hH_hi, hHV_lo, hHV_hi⟩
    have hcase_ok : ∃ sids, checkCellCase swarC d tree fp rc.toVecMod rc.a rc.b rc.h rg j sids = true := by
      cases c with
      | case0 => exact ⟨cw.s0, hc0⟩
      | case1 => exact ⟨cw.s1, hc1⟩
      | case2 =>
        have hb64 : 64 ≤ rc.b := hocc.2
        refine ⟨cw.s2, ?_⟩
        simpa [j, natOfCase, Nat.ble_eq, hb64] using hc2
      | case3 =>
        have hb64 : rc.b < 64 := hocc.2.1
        refine ⟨cw.s2, ?_⟩
        simpa [j, natOfCase, Nat.ble_eq, show ¬ (64 ≤ rc.b) by omega] using hc2
    rcases hcase_ok with ⟨sids, hcase_ok⟩
    unfold checkCellCase at hcase_ok
    cases hload : loadCands d tree fp rc.toVecMod rc.h j (candidatesOf fp rc.a rc.b rc.h rg j) sids with
    | none => simp [hload] at hcase_ok
    | some loaded =>
      simp only [hload] at hcase_ok
      have hloaded := loadCands_sound _ _ _ hload
      have hpairs := checkAllPairs_sound loaded hcase_ok
      have hh_pos : 0 < rc.h := by rcases hbs.h_valid with h | h | h | h <;> omega
      have hω_eq : ω = (rc.h : ℝ) / 32 := by simp [ω, CellRow.omega, RawCell.toCellRow, countDenom]
      have hω_pos : 0 < ω := by rw [hω_eq]; exact div_pos (by exact_mod_cast hh_pos) (by norm_num)
      have hcand_of_supp := cand_of_supp_sound fam rc rg hbs c H V n0 n1 t
        hH.1 htpos ht_le_M hn0a hn0b hn1a hn1b hrg_w hrg_rm9 hrg_txM
        hH_lo hH_hi hHV_lo hHV_hi hy1_nn hceil_y hy1_ge1
        (fun h => by subst h; exact hocc.2)
        (fun h => by subst h; exact hocc)
        (fun h => by subst h; exact ⟨hocc.1, hocc.2, ht_le_HV hocc.1⟩)
        (fun h => by subst h; exact ⟨hocc.1, ht_eq_HV hocc.1 hocc.2.2⟩)
      obtain ⟨m, hm_lt, hm0, hm1, hm_str, hm_c3⟩ :=
        pick_common_grid_seg rg c H V t htpos ht_le_M hHV_lo hHV_hi
          (fun h => by subst h; exact ht_eq_HV hocc.1 hocc.2.2)
      set t0 := gridTau m * 500000
      set t1 := gridTau (m + 1) * 500000
      have hm_in_cd : ∀ cd : Cand,
          (cd.lo : ℝ) ≤ t * 10 ^ 8 → t * 10 ^ 8 ≤ (cd.hi : ℝ) →
          (c ≠ .case3 → (cd.lo : ℝ) < t * 10 ^ 8) →
          cd.lo < cd.hi → cd.hi ≤ 66000000 →
          (c = .case3 → cd.lo = min rg.tm 65999999 ∧ cd.hi = min 66000000 (max rg.tx (rg.tm + 1))) →
          cd.lo < t1 ∧ t0 < cd.hi ∧ bisectLo cd.lo ≤ m ∧ m < bisectHi cd.hi := by
        intro cd hlo hhi hstr hlr hhiM hc3eq
        have hlt1 : cd.lo < t1 := by
          by_cases hc3 : c = .case3
          · rw [(hc3eq hc3).1]; exact (hm_c3 hc3).1
          · have : (cd.lo : ℝ) < (t1 : ℝ) := lt_of_lt_of_le (hstr hc3) hm1
            exact_mod_cast this
        have hlt2 : t0 < cd.hi := by
          by_cases hc3 : c = .case3
          · rw [(hc3eq hc3).2]; exact (hm_c3 hc3).2
          · have : (t0 : ℝ) < (cd.hi : ℝ) := lt_of_lt_of_le (hm_str hc3) hhi
            exact_mod_cast this
        exact ⟨hlt1, hlt2, (bisectLo_le_iff (by omega) hm_lt).mpr hlt1,
               (lt_bisectHi_iff hhiM hm_lt).mpr hlt2⟩
      refine ⟨t0, t1, isCommonGridSeg_of_lt hm_lt,
        by rw [show (spendDenom : ℝ) = 10 ^ 8 by norm_num [spendDenom]]; linarith only [hm0],
        by rw [show (spendDenom : ℝ) = 10 ^ 8 by norm_num [spendDenom]]; linarith only [hm1],
        fun hnc => by
          have := hm_str hnc
          rw [show (spendDenom : ℝ) = 10 ^ 8 by norm_num [spendDenom]]
          linarith only [this],
        ?_, ?_⟩
      · intro kp hkp
        obtain ⟨cd, hcd_mem, hkp_eq, hlo, hhi, hstr, hlr, hhiM, hc3eq⟩ := hcand_of_supp kp hkp
        obtain ⟨_, _, hm_lo, hm_hi⟩ := hm_in_cd cd hlo hhi hstr hlr hhiM hc3eq
        obtain ⟨sid, s, hg, hsh, hsj, hsi, hsk, hsglo, hsghi, _⟩ := hloaded cd hcd_mem
        obtain ⟨seg, hseg, hsm⟩ := spec.series_to_seg sid s m hg (le_trans hsglo hm_lo) (lt_of_lt_of_le hm_hi hsghi)
        refine ⟨seg, hseg, ?_⟩
        refine ⟨hsm.h_eq.trans hsh, by rw [hsm.j_eq, hsj]; exact hj_lt,
          by rw [segRow_roundedCase_eq, hsm.j_eq, hsj, caseOfNat_natOfCase],
          by simp [SegRow.kPair, countDenom, hsm.i_eq, hsm.k_eq, hsi, hsk, hkp_eq],
          hsm.t0_eq, hsm.t1_eq⟩
      · intro kp1 hkp1 seg1 hseg1 hmk1 kp2 hkp2 seg2 hseg2 hmk2
        obtain ⟨ϑ1, _, h1⟩ := mem_roundCountSupport_exists hkp1
        obtain ⟨ϑ2, _, h2⟩ := mem_roundCountSupport_exists hkp2
        rcases le_total ϑ1 ϑ2 with hϑ | hϑ
        · have a0 := roundCountCoord_antitone (y := y0) hω_pos hϑ
          have a1 := roundCountCoord_antitone (y := y1) hω_pos hϑ
          obtain ⟨hpr, hfee⟩ := ordered_pair_sound fam spec rc rg hbs c loaded hloaded hpairs
            m hm_lt t htpos hm0 hm1 hm_in_cd supp hcand_of_supp
            kp1 kp2 seg1 seg2 hkp1 hkp2
            (by rw [← h1, ← h2]; exact a0.1) (by rw [← h1, ← h2]; exact a0.2)
            (by rw [← h1, ← h2]; exact a1.1) (by rw [← h1, ← h2]; exact a1.2)
            hseg1 hmk1 hseg2 hmk2
          exact ⟨hpr, roundedPriceIneq_of_margin htpos.le hpr, hfee⟩
        · have a0 := roundCountCoord_antitone (y := y0) hω_pos hϑ
          have a1 := roundCountCoord_antitone (y := y1) hω_pos hϑ
          obtain ⟨hpr, hfee⟩ := ordered_pair_sound fam spec rc rg hbs c loaded hloaded hpairs
            m hm_lt t htpos hm0 hm1 hm_in_cd supp hcand_of_supp
            kp2 kp1 seg2 seg1 hkp2 hkp1
            (by rw [← h1, ← h2]; exact a0.1) (by rw [← h1, ← h2]; exact a0.2)
            (by rw [← h1, ← h2]; exact a1.1) (by rw [← h1, ← h2]; exact a1.2)
            hseg2 hmk2 hseg1 hmk1
          have hpr' := roundedPriceIneqWithMargin_symm hpr
          exact ⟨hpr', roundedPriceIneq_of_margin htpos.le hpr',
            fun hne => roundedFeeIneq_symm (hfee (Ne.symm hne))⟩

end UL.Proof_clm_v4
