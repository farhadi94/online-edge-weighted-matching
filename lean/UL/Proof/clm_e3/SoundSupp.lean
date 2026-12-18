import UL.Proof.clm_e3.Swar
import UL.Proof.clm_e3.TableBridge
import UL.Proof.clm_e3.Convex
set_option autoImplicit false

namespace UL.Proof_clm_e3

private lemma s_ble_true {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private lemma s_blt_true {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private lemma s_beq_true {a b : Nat} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private lemma s_cond_ble_eq_min (a b : Nat) : cond (Nat.ble a b) a b = min a b := by
  cases h : Nat.ble a b
  · have hlt : b < a := Nat.gt_of_not_le fun hle => by
      have : Nat.ble a b = true := by simp [hle]
      rw [this] at h; cases h
    simp [Nat.min_eq_right hlt.le]
  · simp [Nat.min_eq_left (Nat.le_of_ble_eq_true h)]

private lemma coord_pos : (0 : ℝ) < (COORD : ℝ) := by
  rw [show COORD = 100000000 from rfl]; norm_num

private lemma scale_pos : (0 : ℝ) < (SCALE : ℝ) := by
  rw [show SCALE = 10000000000 from rfl]; norm_num

private lemma mom_den_pos : (0 : ℝ) < (MOM_DEN : ℝ) := by
  rw [show MOM_DEN = 1200000000 from rfl]; norm_num

/-! ### 4. `checkZ`, `checkSupport`, `evalSupport`, `checkPiece`, `checkHCert` soundness -/

noncomputable def suppC0 (s : SupportCert) (τ : Fin 4) (e : Fin 2) : ℝ :=
  ((lane s.c0p (2 * τ.val + e.val) : ℝ) - (OFF : ℝ)) / (SCALE : ℝ)

noncomputable def suppC1 (s : SupportCert) (τ : Fin 4) (e : Fin 2) : ℝ :=
  ((lane s.c1p (2 * τ.val + e.val) : ℝ) - (OFF : ℝ)) / (SCALE : ℝ)

noncomputable def rateOf (v : Nat) (τ : Fin 4) (e : Fin 2) : ℝ :=
  (lane v (2 * τ.val + e.val) : ℝ) / (SCALE : ℝ)

noncomputable def muObj (a_hat μ : ℝ) (c0 c1 α β : Fin 4 → Fin 2 → ℝ) : ℝ :=
  ∑ τ : Fin 4, ∑ e : Fin 2,
    let k := 2 * τ.val + e.val
    let I0 : ℝ := (momI0 k : ℝ) / (MOM_DEN : ℝ)
    let I1 : ℝ := (momI1 k : ℝ) / (MOM_DEN : ℝ)
    let I2 : ℝ := (momI2 k : ℝ) / (MOM_DEN : ℝ)
    let eb : ℝ := if e = 1 then 1 else 0
    let r : ℝ := min a_hat μ
    c0 τ e * I0 + c1 τ e * ((1 - μ) * I1 + μ * eb * I0) -
      α τ e * ((a_hat - r) * (I0 - 2 * I1 + I2) + r * (1 - eb) * (I0 - I1)) -
      β τ e * ((a_hat - r) * I2 + r * eb * I1)

lemma checkZ_sound {wc al be c0p c1p cPos cNeg z : Nat}
    (hwc : wc ≤ COORD) (hz : z ≤ COORD)
    (hal : LanesLt 8 (2 ^ 35) al) (hbe : LanesLt 8 (2 ^ 35) be)
    (hc0 : LanesLt 8 (2 ^ 38) c0p) (hc1 : LanesLt 8 (2 ^ 38) c1p)
    (hcp : LanesLt 8 (2 ^ 71) cPos) (hcn : LanesLt 8 (2 ^ 71) cNeg)
    (hchk : checkZ wc al be c0p c1p cPos cNeg z = true)
    (τ : Fin 4) (e : Fin 2) :
    let k := 2 * τ.val + e.val
    let a_hat : ℝ := (wc : ℝ) / (COORD : ℝ)
    let zR : ℝ := (z : ℝ) / (COORD : ℝ)
    ((lane c0p k : ℝ) - (OFF : ℝ)) / (SCALE : ℝ) +
      (((lane c1p k : ℝ) - (OFF : ℝ)) / (SCALE : ℝ)) * zR ≤
      ((lane cPos k : ℝ) - (lane cNeg k : ℝ)) / ((SCALE : ℝ) * (COORD : ℝ)) +
        rateOf al τ e * tailL a_hat zR + rateOf be τ e * tailD a_hat zR := by
  have hC : COORD = 100000000 := rfl
  have hOFF : OFF = 137438953472 := rfl
  have h1 := lanesLt_mul_right hc0 (c := COORD) (by rw [hC]; omega)
  have h2 := lanesLt_mul_right hc1 (c := z) (by omega)
  have h12 := lanesLt_add h1.1 h2.1 (by rw [hC]; omega)
  have hlhs := lanesLt_add h12.1 hcn (by rw [hC]; omega)
  have hlhs_bd : COORD * 2 ^ 38 + 1 + (z * 2 ^ 38 + 1) + 2 ^ 71 ≤ 2 ^ 127 := by rw [hC]; omega
  have hoff := off8_lanes
  have hr1 := lanesLt_mul_right hoff.1 (c := COORD + z) (by rw [hC, hOFF]; omega)
  have hr12 := lanesLt_add hr1.1 hcp (by rw [hC, hOFF]; omega)
  have hr3 := lanesLt_mul_right hal (c := wc - z) (by omega)
  have hr4 := lanesLt_mul_right hbe (c := z + wc - COORD) (by omega)
  have hr34 := lanesLt_add hr3.1 hr4.1 (by omega)
  have hrhs_bd : (COORD + z) * (OFF + 1) + 1 + 2 ^ 71 +
      ((wc - z) * 2 ^ 35 + 1 + ((z + wc - COORD) * 2 ^ 35 + 1)) ≤ 2 ^ 127 := by
    rw [hC, hOFF]; omega
  have hrhs := lanesLt_add hr12.1 hr34.1 (hrhs_bd.trans (by omega))
  set k := 2 * τ.val + e.val
  have hk : k < 8 := by dsimp [k]; omega
  have hle := swarLe8_sound (lanesLt_mono hlhs.1 hlhs_bd) (lanesLt_mono hrhs.1 hrhs_bd) hchk k hk
  rw [hlhs.2 k hk, h12.2 k hk, h1.2 k hk, h2.2 k hk,
      hrhs.2 k hk, hr12.2 k hk, hr1.2 k hk, hoff.2 k hk,
      hr34.2 k hk, hr3.2 k hk, hr4.2 k hk] at hle
  have hleR : (lane c0p k : ℝ) * (COORD : ℝ) + (lane c1p k : ℝ) * (z : ℝ) + (lane cNeg k : ℝ) ≤
      (OFF : ℝ) * ((COORD : ℝ) + (z : ℝ)) + (lane cPos k : ℝ) +
      ((lane al k : ℝ) * ((wc - z : Nat) : ℝ) +
       (lane be k : ℝ) * ((z + wc - COORD : Nat) : ℝ)) := by
    exact_mod_cast hle
  have hCpos : (0 : ℝ) < (COORD : ℝ) := coord_pos
  have hSpos : (0 : ℝ) < (SCALE : ℝ) := scale_pos
  have htL : ((wc - z : Nat) : ℝ) = (COORD : ℝ) * tailL ((wc : ℝ) / (COORD : ℝ)) ((z : ℝ) / (COORD : ℝ)) := by
    unfold tailL
    by_cases h : z ≤ wc
    · have hR : (z : ℝ) ≤ (wc : ℝ) := by exact_mod_cast h
      rw [Nat.cast_sub h, max_eq_left (by rw [sub_nonneg]; exact div_le_div_of_nonneg_right hR hCpos.le)]
      field_simp [hCpos.ne']
    · have hR : (wc : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show wc ≤ z by omega)
      rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero,
          max_eq_right (by rw [sub_nonpos]; exact div_le_div_of_nonneg_right hR hCpos.le), mul_zero]
  have htD : ((z + wc - COORD : Nat) : ℝ) =
      (COORD : ℝ) * tailD ((wc : ℝ) / (COORD : ℝ)) ((z : ℝ) / (COORD : ℝ)) := by
    unfold tailD
    have hrew : (z : ℝ) / (COORD : ℝ) - 1 + (wc : ℝ) / (COORD : ℝ) =
        ((z : ℝ) + (wc : ℝ) - (COORD : ℝ)) / (COORD : ℝ) := by field_simp [hCpos.ne']; ring
    rw [hrew]
    by_cases h : COORD ≤ z + wc
    · have hR : (COORD : ℝ) ≤ (z : ℝ) + (wc : ℝ) := by exact_mod_cast h
      rw [Nat.cast_sub h, Nat.cast_add, max_eq_left (div_nonneg (sub_nonneg.mpr hR) hCpos.le)]
      field_simp [hCpos.ne']
    · have hR : (z : ℝ) + (wc : ℝ) ≤ (COORD : ℝ) := by
        exact_mod_cast (show z + wc ≤ COORD by omega)
      rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero,
          max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hR) hCpos.le), mul_zero]
  rw [htL, htD] at hleR
  dsimp only [rateOf]
  rw [← sub_nonneg]
  apply nonneg_of_mul_nonneg_left _ (mul_pos hSpos hCpos)
  have hring :
      (((lane cPos k : ℝ) - (lane cNeg k : ℝ)) / ((SCALE : ℝ) * (COORD : ℝ)) +
        (lane al k : ℝ) / (SCALE : ℝ) * tailL ((wc : ℝ) / (COORD : ℝ)) ((z : ℝ) / (COORD : ℝ)) +
        (lane be k : ℝ) / (SCALE : ℝ) * tailD ((wc : ℝ) / (COORD : ℝ)) ((z : ℝ) / (COORD : ℝ)) -
        (((lane c0p k : ℝ) - (OFF : ℝ)) / (SCALE : ℝ) +
          ((lane c1p k : ℝ) - (OFF : ℝ)) / (SCALE : ℝ) * ((z : ℝ) / (COORD : ℝ)))) *
        ((SCALE : ℝ) * (COORD : ℝ)) =
      ((OFF : ℝ) * ((COORD : ℝ) + (z : ℝ)) + (lane cPos k : ℝ) +
        ((lane al k : ℝ) * ((COORD : ℝ) * tailL ((wc : ℝ) / (COORD : ℝ)) ((z : ℝ) / (COORD : ℝ))) +
         (lane be k : ℝ) * ((COORD : ℝ) * tailD ((wc : ℝ) / (COORD : ℝ)) ((z : ℝ) / (COORD : ℝ))))) -
      ((lane c0p k : ℝ) * (COORD : ℝ) + (lane c1p k : ℝ) * (z : ℝ) + (lane cNeg k : ℝ)) := by
    field_simp [hSpos.ne', hCpos.ne']
    ring
  have h0 := sub_nonneg.mpr hleR
  rw [← hring] at h0
  exact h0

lemma checkSupportList_sound (wc al be c0p c1p : Nat) :
    ∀ pcs, checkSupportList wc al be c0p c1p pcs = true →
      ∀ pc ∈ pcs,
        checkZ wc al be c0p c1p pc.cPos pc.cNeg pc.zL = true ∧
        checkZ wc al be c0p c1p pc.cPos pc.cNeg pc.zR = true
  | [], _, _, h => by simp at h
  | pc :: pcs, h, q, hq => by
    simp only [checkSupportList, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases List.mem_cons.mp hq with rfl | hmem
    · refine ⟨h.1.1, ?_⟩
      rcases h.1.2 with heq | hR
      · rw [← s_beq_true heq]; exact h.1.1
      · exact hR
    · exact checkSupportList_sound wc al be c0p c1p pcs h.2 q hmem

private lemma evalTerm_sound {wc mu al be c0p c1p : Nat} (hmu : mu ≤ COORD)
    (τ : Fin 4) (e : Fin 2) :
    let k := 2 * τ.val + e.val
    let rc := min wc mu
    let isOne : Bool := decide (e = 1)
    let ep := evalTerm wc rc mu al be c0p c1p k isOne
    let a_hat : ℝ := (wc : ℝ) / (COORD : ℝ)
    let μ : ℝ := (mu : ℝ) / (COORD : ℝ)
    let I0 : ℝ := (momI0 k : ℝ) / (MOM_DEN : ℝ)
    let I1 : ℝ := (momI1 k : ℝ) / (MOM_DEN : ℝ)
    let I2 : ℝ := (momI2 k : ℝ) / (MOM_DEN : ℝ)
    let eb : ℝ := if e = 1 then 1 else 0
    let r : ℝ := min a_hat μ
    ((ep.1 : ℝ) - (ep.2 : ℝ)) / ((SCALE : ℝ) * (MOM_DEN : ℝ) * (COORD : ℝ)) =
      (((lane c0p k : ℝ) - (OFF : ℝ)) / (SCALE : ℝ)) * I0 +
      (((lane c1p k : ℝ) - (OFF : ℝ)) / (SCALE : ℝ)) * ((1 - μ) * I1 + μ * eb * I0) -
      ((lane al k : ℝ) / (SCALE : ℝ)) * ((a_hat - r) * (I0 - 2 * I1 + I2) + r * (1 - eb) * (I0 - I1)) -
      ((lane be k : ℝ) / (SCALE : ℝ)) * ((a_hat - r) * I2 + r * eb * I1) := by
  dsimp only [evalTerm]
  set k := 2 * τ.val + e.val
  have hk : k < 8 := by dsimp only [k]; omega
  obtain ⟨hm10, hm2⟩ := mom_ineq ⟨k, hk⟩
  dsimp only at hm10 hm2
  have hrc_le : min wc mu ≤ wc := Nat.min_le_left _ _
  have hCpos : (0 : ℝ) < (COORD : ℝ) := coord_pos
  have hSpos : (0 : ℝ) < (SCALE : ℝ) := scale_pos
  have hMpos : (0 : ℝ) < (MOM_DEN : ℝ) := mom_den_pos
  have hr_eq : min ((wc : ℝ) / (COORD : ℝ)) ((mu : ℝ) / (COORD : ℝ)) =
      ((min wc mu : Nat) : ℝ) / (COORD : ℝ) := by
    by_cases h : wc ≤ mu
    · have hR : (wc : ℝ) ≤ (mu : ℝ) := by exact_mod_cast h
      rw [min_eq_left (div_le_div_of_nonneg_right hR hCpos.le), Nat.min_eq_left h]
    · have hle : mu ≤ wc := Nat.le_of_not_ge h
      have hR : (mu : ℝ) ≤ (wc : ℝ) := by exact_mod_cast hle
      rw [min_eq_right (div_le_div_of_nonneg_right hR hCpos.le), Nat.min_eq_right hle]
  have hmul2 : Nat.mul (nat_lit 2) (momI1 k) = 2 * momI1 k := rfl
  have h0c : ((nat_lit 0 : Nat) : ℝ) = 0 := Nat.cast_zero
  have h2c : ((2 : Nat) : ℝ) = 2 := by norm_num
  rw [hr_eq, hmul2]
  by_cases he : e = 1
  · simp only [decide_eq_true he, if_pos he, cond_true,
      Nat.add_eq, Nat.mul_eq, Nat.sub_eq,
      Nat.cast_add, Nat.cast_mul, h0c, h2c,
      Nat.cast_sub hmu, Nat.cast_sub hrc_le, Nat.cast_sub hm2]
    field_simp [hCpos.ne', hSpos.ne', hMpos.ne']
    ring
  · simp only [decide_eq_false he, if_neg he, cond_false,
      Nat.add_eq, Nat.mul_eq, Nat.sub_eq,
      Nat.cast_add, Nat.cast_mul, h0c, h2c,
      Nat.cast_sub hmu, Nat.cast_sub hrc_le, Nat.cast_sub hm10, Nat.cast_sub hm2]
    field_simp [hCpos.ne', hSpos.ne', hMpos.ne']
    ring

private lemma addPair_sub_cast (p q : Nat × Nat) :
    ((addPair p q).1 : ℝ) - ((addPair p q).2 : ℝ) =
      ((p.1 : ℝ) - (p.2 : ℝ)) + ((q.1 : ℝ) - (q.2 : ℝ)) := by
  simp only [addPair, Nat.add_eq, Nat.cast_add]
  ring

private lemma evalSupport_sound {wc al be mu : Nat} (s : SupportCert) (hmu : mu ≤ COORD) :
    (((evalSupport wc al be s mu).1 : ℝ) - ((evalSupport wc al be s mu).2 : ℝ)) /
        ((SCALE : ℝ) * (MOM_DEN : ℝ) * (COORD : ℝ)) =
      muObj ((wc : ℝ) / (COORD : ℝ)) ((mu : ℝ) / (COORD : ℝ))
        (suppC0 s) (suppC1 s) (rateOf al) (rateOf be) := by
  have hsum :
      muObj ((wc : ℝ) / (COORD : ℝ)) ((mu : ℝ) / (COORD : ℝ))
        (suppC0 s) (suppC1 s) (rateOf al) (rateOf be) =
      ∑ τ : Fin 4, ∑ e : Fin 2,
        (((evalTerm wc (min wc mu) mu al be s.c0p s.c1p
            (2 * τ.val + e.val) (decide (e = 1))).1 : ℝ) -
         ((evalTerm wc (min wc mu) mu al be s.c0p s.c1p
            (2 * τ.val + e.val) (decide (e = 1))).2 : ℝ)) /
          ((SCALE : ℝ) * (MOM_DEN : ℝ) * (COORD : ℝ)) := by
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun e _ => ?_
    exact (evalTerm_sound (wc := wc) (al := al) (be := be)
      (c0p := s.c0p) (c1p := s.c1p) hmu τ e).symm
  have hterm : ∀ (τ : Fin 4) (e : Fin 2) (k : Nat) (b : Bool),
      2 * τ.val + e.val = k → decide (e = 1) = b →
      evalTerm wc (min wc mu) mu al be s.c0p s.c1p (2 * τ.val + e.val) (decide (e = 1)) =
      evalTerm wc (min wc mu) mu al be s.c0p s.c1p k b := by
    rintro _ _ _ _ rfl rfl; rfl
  rw [hsum, Fin.sum_univ_four,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      hterm 0 0 (nat_lit 0) false rfl rfl,
      hterm 0 1 (nat_lit 1) true rfl rfl,
      hterm 1 0 (nat_lit 2) false rfl rfl,
      hterm 1 1 (nat_lit 3) true rfl rfl,
      hterm 2 0 (nat_lit 4) false rfl rfl,
      hterm 2 1 (nat_lit 5) true rfl rfl,
      hterm 3 0 (nat_lit 6) false rfl rfl,
      hterm 3 1 (nat_lit 7) true rfl rfl]
  simp only [evalSupport, s_cond_ble_eq_min, addPair_sub_cast, add_div, add_assoc]

private lemma muObj_affine_on_piece {a_hat μ₀ μ₁ l : ℝ}
    (c0 c1 α β : Fin 4 → Fin 2 → ℝ)
    (hside : (μ₀ ≤ a_hat ∧ μ₁ ≤ a_hat) ∨ (a_hat ≤ μ₀ ∧ a_hat ≤ μ₁))
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    muObj a_hat ((1 - l) * μ₀ + l * μ₁) c0 c1 α β =
      (1 - l) * muObj a_hat μ₀ c0 c1 α β + l * muObj a_hat μ₁ c0 c1 α β := by
  unfold muObj
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  dsimp only
  rcases hside with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hm : (1 - l) * μ₀ + l * μ₁ ≤ a_hat := by nlinarith only [h0, h1, hl0, hl1]
    rw [min_eq_right hm, min_eq_right h0, min_eq_right h1]; ring
  · have hm : a_hat ≤ (1 - l) * μ₀ + l * μ₁ := by nlinarith only [h0, h1, hl0, hl1]
    rw [min_eq_left hm, min_eq_left h0, min_eq_left h1]; ring

private lemma checkPiece_sound {wc al be mu0 mu1 : Nat} {pcs : List PathC} {pc : PieceCert}
    (hmu01 : mu0 ≤ mu1) (hmu1 : mu1 ≤ COORD)
    (hside : mu1 ≤ wc ∨ wc ≤ mu0)
    (hchk : checkPiece wc al be pcs mu0 mu1 pc = true)
    {μ : ℝ} (hμ0 : (mu0 : ℝ) / (COORD : ℝ) ≤ μ) (hμ1 : μ ≤ (mu1 : ℝ) / (COORD : ℝ)) :
    ∃ s : SupportCert,
      checkSupport wc al be pcs s = true ∧
      0 ≤ muObj ((wc : ℝ) / (COORD : ℝ)) μ (suppC0 s) (suppC1 s) (rateOf al) (rateOf be) := by
  have hCpos : (0 : ℝ) < (COORD : ℝ) := coord_pos
  have hden : (0 : ℝ) < (SCALE : ℝ) * (MOM_DEN : ℝ) * (COORD : ℝ) :=
    mul_pos (mul_pos scale_pos mom_den_pos) coord_pos
  have hmu0C : mu0 ≤ COORD := hmu01.trans hmu1
  set μ₀ : ℝ := (mu0 : ℝ) / (COORD : ℝ)
  set μ₁ : ℝ := (mu1 : ℝ) / (COORD : ℝ)
  set a_hat : ℝ := (wc : ℝ) / (COORD : ℝ)
  have hsideR : (μ₀ ≤ a_hat ∧ μ₁ ≤ a_hat) ∨ (a_hat ≤ μ₀ ∧ a_hat ≤ μ₁) := by
    rcases hside with h | h
    · left; exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hmu01.trans h) hCpos.le,
                   div_le_div_of_nonneg_right (by exact_mod_cast h) hCpos.le⟩
    · right; exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast h) hCpos.le,
                    div_le_div_of_nonneg_right (by exact_mod_cast h.trans hmu01) hCpos.le⟩
  obtain ⟨l, hl0, hl1, hμeq⟩ : ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ μ = (1 - l) * μ₀ + l * μ₁ := by
    rcases eq_or_lt_of_le (hμ0.trans hμ1) with heq | hlt
    · exact ⟨0, le_rfl, zero_le_one, by linarith only [heq, hμ0, hμ1]⟩
    · refine ⟨(μ - μ₀) / (μ₁ - μ₀), div_nonneg (sub_nonneg.mpr hμ0) (sub_nonneg.mpr hlt.le),
        (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hμ1 μ₀), ?_⟩
      field_simp [(sub_pos.mpr hlt).ne']; ring
  cases pc with
  | one s =>
    simp only [checkPiece, Bool.and_eq_true] at hchk
    refine ⟨s, hchk.1.1, ?_⟩
    have he0 := evalSupport_sound (wc := wc) (al := al) (be := be) s hmu0C
    have he1 := evalSupport_sound (wc := wc) (al := al) (be := be) s hmu1
    have hn0 : (0 : ℝ) ≤ ((evalSupport wc al be s mu0).1 : ℝ) - ((evalSupport wc al be s mu0).2 : ℝ) :=
      sub_nonneg.mpr (by exact_mod_cast s_ble_true hchk.1.2)
    have hn1 : (0 : ℝ) ≤ ((evalSupport wc al be s mu1).1 : ℝ) - ((evalSupport wc al be s mu1).2 : ℝ) :=
      sub_nonneg.mpr (by exact_mod_cast s_ble_true hchk.2)
    have hv0 : 0 ≤ muObj a_hat μ₀ (suppC0 s) (suppC1 s) (rateOf al) (rateOf be) := by
      rw [← he0]; exact div_nonneg hn0 hden.le
    have hv1 : 0 ≤ muObj a_hat μ₁ (suppC0 s) (suppC1 s) (rateOf al) (rateOf be) := by
      rw [← he1]; exact div_nonneg hn1 hden.le
    rw [hμeq, muObj_affine_on_piece _ _ _ _ hsideR hl0 hl1]
    nlinarith only [hv0, hv1, hl0, hl1]
  | two r f =>
    simp only [checkPiece, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨hsr, hsf⟩, hr0_b⟩, hr1_b⟩, hf0_b⟩, hf1_b⟩, hcross_b⟩
    have hr0_lt : (evalSupport wc al be r mu0).1 < (evalSupport wc al be r mu0).2 := s_blt_true hr0_b
    have hr1_le : (evalSupport wc al be r mu1).2 ≤ (evalSupport wc al be r mu1).1 := s_ble_true hr1_b
    have hf0_le : (evalSupport wc al be f mu0).2 ≤ (evalSupport wc al be f mu0).1 := s_ble_true hf0_b
    have hf1_lt : (evalSupport wc al be f mu1).1 < (evalSupport wc al be f mu1).2 := s_blt_true hf1_b
    have hcross := s_ble_true hcross_b
    set a := ((evalSupport wc al be r mu0).1 : ℝ) - ((evalSupport wc al be r mu0).2 : ℝ)
    set b := ((evalSupport wc al be r mu1).1 : ℝ) - ((evalSupport wc al be r mu1).2 : ℝ)
    set c := ((evalSupport wc al be f mu0).1 : ℝ) - ((evalSupport wc al be f mu0).2 : ℝ)
    set d := ((evalSupport wc al be f mu1).1 : ℝ) - ((evalSupport wc al be f mu1).2 : ℝ)
    have ha : a < 0 := sub_neg.mpr (by exact_mod_cast hr0_lt)
    have hb : 0 ≤ b := sub_nonneg.mpr (by exact_mod_cast hr1_le)
    have hc : 0 ≤ c := sub_nonneg.mpr (by exact_mod_cast hf0_le)
    have hd : d < 0 := sub_neg.mpr (by exact_mod_cast hf1_lt)
    have had : a * d ≤ b * c := by
      simp only [Nat.mul_eq, Nat.sub_eq] at hcross
      have hcast : (((evalSupport wc al be r mu0).2 - (evalSupport wc al be r mu0).1 : Nat) : ℝ) *
          (((evalSupport wc al be f mu1).2 - (evalSupport wc al be f mu1).1 : Nat) : ℝ) ≤
          (((evalSupport wc al be r mu1).1 - (evalSupport wc al be r mu1).2 : Nat) : ℝ) *
          (((evalSupport wc al be f mu0).1 - (evalSupport wc al be f mu0).2 : Nat) : ℝ) := by
        exact_mod_cast hcross
      rw [Nat.cast_sub hr0_lt.le, Nat.cast_sub hf1_lt.le,
          Nat.cast_sub hr1_le, Nat.cast_sub hf0_le] at hcast
      have hflip : a * d =
          (((evalSupport wc al be r mu0).2 : ℝ) - ((evalSupport wc al be r mu0).1 : ℝ)) *
          (((evalSupport wc al be f mu1).2 : ℝ) - ((evalSupport wc al be f mu1).1 : ℝ)) := by
        dsimp only [a, d]; ring
      exact hflip.trans_le hcast
    rcases two_supports_nonneg ha hb hc hd had hl0 hl1 with hr_ok | hf_ok
    · refine ⟨r, hsr, ?_⟩
      rw [hμeq, muObj_affine_on_piece _ _ _ _ hsideR hl0 hl1,
          ← evalSupport_sound r hmu0C, ← evalSupport_sound r hmu1]
      have hcomb : (1 - l) * (a / ((SCALE : ℝ) * (MOM_DEN : ℝ) * (COORD : ℝ))) +
          l * (b / ((SCALE : ℝ) * (MOM_DEN : ℝ) * (COORD : ℝ))) =
          ((1 - l) * a + l * b) / ((SCALE : ℝ) * (MOM_DEN : ℝ) * (COORD : ℝ)) := by ring
      have hnn := div_nonneg hr_ok hden.le
      rw [← hcomb] at hnn
      exact hnn
    · refine ⟨f, hsf, ?_⟩
      rw [hμeq, muObj_affine_on_piece _ _ _ _ hsideR hl0 hl1,
          ← evalSupport_sound f hmu0C, ← evalSupport_sound f hmu1]
      have hcomb : (1 - l) * (c / ((SCALE : ℝ) * (MOM_DEN : ℝ) * (COORD : ℝ))) +
          l * (d / ((SCALE : ℝ) * (MOM_DEN : ℝ) * (COORD : ℝ))) =
          ((1 - l) * c + l * d) / ((SCALE : ℝ) * (MOM_DEN : ℝ) * (COORD : ℝ)) := by ring
      have hnn := div_nonneg hf_ok hden.le
      rw [← hcomb] at hnn
      exact hnn

lemma checkHCert_sound {wc alR beR scVal muMax : Nat} {pcs : List PathC} {hc : HCert}
    (hmuPos : 0 < muMax) (hmuMax : muMax ≤ COORD) (hsc : scVal ≤ 360)
    (halR : LanesLt 8 (2 ^ 16) alR) (hbeR : LanesLt 8 (2 ^ 16) beR)
    (hchk : checkHCert wc alR beR scVal muMax pcs hc = true)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ (muMax : ℝ) / (COORD : ℝ)) :
    let al := alR * (scVal * 1000)
    let be := beR * (scVal * 1000)
    LanesLt 8 (2 ^ 35) al ∧ LanesLt 8 (2 ^ 35) be ∧
    ∃ s : SupportCert,
      checkSupport wc al be pcs s = true ∧
      0 ≤ muObj ((wc : ℝ) / (COORD : ℝ)) μ (suppC0 s) (suppC1 s) (rateOf al) (rateOf be) := by
  have hal := lanesLt_mul_right halR (c := scVal * 1000) (by omega)
  have hbe := lanesLt_mul_right hbeR (c := scVal * 1000) (by omega)
  have hbd : scVal * 1000 * 2 ^ 16 + 1 ≤ 2 ^ 35 := by omega
  refine ⟨lanesLt_mono hal.1 hbd, lanesLt_mono hbe.1 hbd, ?_⟩
  simp only [checkHCert, s_cond_ble_eq_min, Bool.and_eq_true, Bool.or_eq_true] at hchk
  set k0 := min wc muMax
  have hCpos : (0 : ℝ) < (COORD : ℝ) := coord_pos
  by_cases hk0 : k0 = 0
  · have hhi : checkPiece wc (alR * (scVal * 1000)) (beR * (scVal * 1000)) pcs k0 muMax hc.hi = true := by
      rcases hchk.2 with hle | h
      · have := s_ble_true hle; omega
      · exact h
    have hwc0 : wc = 0 := by dsimp [k0] at hk0; omega
    exact checkPiece_sound (by omega) hmuMax (Or.inr (by omega)) hhi
      (by simp [hk0, hμ0]) hμ1
  · by_cases hμk : μ ≤ (k0 : ℝ) / (COORD : ℝ)
    · have hlo : checkPiece wc (alR * (scVal * 1000)) (beR * (scVal * 1000)) pcs 0 k0 hc.lo = true := by
        rcases hchk.1 with hz | h
        · exact absurd (s_beq_true hz) hk0
        · exact h
      exact checkPiece_sound (Nat.zero_le _) ((Nat.min_le_right _ _).trans hmuMax)
        (Or.inl (Nat.min_le_left _ _)) hlo (by simp [hμ0]) hμk
    · have hk0_lt : k0 < muMax := by
        by_contra hge
        have : (muMax : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast (show muMax ≤ k0 by omega)
        have : (muMax : ℝ) / (COORD : ℝ) ≤ (k0 : ℝ) / (COORD : ℝ) :=
          div_le_div_of_nonneg_right this hCpos.le
        linarith only [hμ1, hμk, this]
      have hhi : checkPiece wc (alR * (scVal * 1000)) (beR * (scVal * 1000)) pcs k0 muMax hc.hi = true := by
        rcases hchk.2 with hle | h
        · have := s_ble_true hle; omega
        · exact h
      have hwc_eq : wc = k0 := by dsimp [k0] at hk0_lt ⊢; omega
      exact checkPiece_sound hk0_lt.le hmuMax (Or.inr (by omega)) hhi (le_of_not_ge hμk) hμ1

/-! ### 5. List-indexing lemmas for `prepPaths`, `mkKnotCs`, `mkMidCs`, `checkKnotCerts`, `checkMidCerts` -/

lemma mem_prepPaths {p : PathCert} :
    ∀ {ps : List PathCert}, p ∈ ps →
      (⟨p.zL, p.zR, p.ap, (splitSigned112 p.bs).1, (splitSigned112 p.bs).2⟩ : PrepPath) ∈
        prepPaths ps
  | [], h => by simp at h
  | q :: qs, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_prepPaths hmem)

lemma mem_mkKnotCs (m lm um : Nat) {pp : PrepPath} :
    ∀ {pps : List PrepPath}, pp ∈ pps →
      (⟨pp.zL, pp.zR,
        slice8 pp.ap m * COORD + slice8 pp.bp m * lm,
        OFF8 * COORD + slice8 pp.bm m * um⟩ : PathC) ∈ mkKnotCs m lm um pps
  | [], h => by simp at h
  | q :: qs, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_mkKnotCs m lm um hmem)

lemma mem_mkMidCs (m la ua lb ub : Nat) {pp : PrepPath} :
    ∀ {pps : List PrepPath}, pp ∈ pps →
      (⟨pp.zL, pp.zR,
        (slice8 pp.ap m + slice8 pp.ap (m + 1)) * COORD +
          slice8 pp.bp m * lb + slice8 pp.bp (m + 1) * la,
        OFF8 * 200000000 + slice8 pp.bm m * ub + slice8 pp.bm (m + 1) * ua⟩ : PathC) ∈
        mkMidCs m la ua lb ub pps
  | [], h => by simp at h
  | q :: qs, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_mkMidCs m la ua lb ub hmem)

lemma checkKnotCerts_sound (wc alR beR muMax : Nat) (pp : List PrepPath) :
    ∀ (m : Nat) (hcs : List HCert),
      checkKnotCerts wc alR beR muMax pp m hcs = true →
      ∀ k, m ≤ k → k < 14 →
        ∃ hc : HCert,
          checkHCert wc alR beR (qCap k) muMax (mkKnotCs k (qLo k) (qHi k) pp) hc = true
  | m, [], h, k, hmk, hk14 => by
    simp only [checkKnotCerts] at h
    have : m = 14 := s_beq_true h; omega
  | m, hc :: hcs, h, k, hmk, hk14 => by
    simp only [checkKnotCerts, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · exact ⟨hc, h.1⟩
    · exact checkKnotCerts_sound wc alR beR muMax pp (m + 1) hcs h.2 k (by omega) hk14

lemma checkMidCerts_sound (wc alR beR muMax : Nat) (pp : List PrepPath) :
    ∀ (m : Nat) (hcs : List HCert),
      checkMidCerts wc alR beR muMax pp m hcs = true →
      ∀ k, m ≤ k → k < 13 →
        ∃ hc : HCert,
          checkHCert wc alR beR (qCap k + qCap (k + 1)) muMax
            (mkMidCs k (qLo k) (qHi k) (qLo (k + 1)) (qHi (k + 1)) pp) hc = true
  | m, [], h, k, hmk, hk13 => by
    simp only [checkMidCerts] at h
    have : m = 13 := s_beq_true h; omega
  | m, hc :: hcs, h, k, hmk, hk13 => by
    simp only [checkMidCerts, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · exact ⟨hc, h.1⟩
    · exact checkMidCerts_sound wc alR beR muMax pp (m + 1) hcs h.2 k (by omega) hk13

end UL.Proof_clm_e3
