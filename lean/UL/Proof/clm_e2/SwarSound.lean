import UL.Proof.clm_e2.Analytic
import UL.Proof.clm_e2.SwarBits

set_option autoImplicit false

/-! Soundness of `checkMarkedSeg` and `checkUnmSeg` from `Core.lean`,
connecting the 672-lane SWAR checker (`SwarBits`) to `DiscreteRangeOK` (`Analytic`). -/

namespace UL.Proof_clm_e2

/-! ### 1. Basic integer / boolean helpers -/

private lemma intNonneg_eq_true (z : Int) : intNonneg z = true ↔ 0 ≤ z := by
  cases z with
  | ofNat n => simp [intNonneg]
  | negSucc n => simp only [intNonneg, Bool.false_eq_true, false_iff]; omega

private lemma int_ediv_le_real (a b : Int) (hb : 0 < b) :
    ((a / b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hmul : (a / b) * b ≤ a := Int.ediv_mul_le a (ne_of_gt hb)
  have hmulR : ((a / b : Int) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hmul
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  exact (le_div_iff₀ hbR).mpr hmulR

lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl

lemma nat_ble_true {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

lemma nat_beq_true {a b : Nat} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private lemma arcTag_eq_tau_bit (a : Fin 32) :
    arcTag a = ⟨(arcTau a).val * 2 + (arcBit a).val, by omega⟩ := by
  ext; dsimp [arcTag, arcTau, arcBit]; omega

private lemma swarDataUnit_real : (swarDataUnit : ℝ) = (10 : ℝ) ^ 9 := by
  norm_num [swarDataUnit]

private lemma swarDataUnit_pos : (0 : ℝ) < (swarDataUnit : ℝ) := by
  norm_num [swarDataUnit]

private lemma swarSCALE_pos : (0 : ℝ) < (swarSCALE : ℝ) := by
  norm_num [swarSCALE]

private lemma swarCOORD_pos : (0 : ℝ) < (swarCOORD : ℝ) := by
  norm_num [swarCOORD]

/-! ### 2. Real-valued semantics of `posMassNatFn`, `gainNat`, `postEntryNat`, `evalAtKnot` -/

private lemma posMassNatFn_real (two : Bool) (D T : Nat) (hD : 0 < D)
    (hD50 : D % 50 = 0) (hT : T ≤ if two then 17 * (D / 50) else D) (pos : Fin 4) :
    (posMassNatFn two D T pos : ℝ) / (D : ℝ) = posMass two ((T : ℝ) / (D : ℝ)) pos := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hD_eq : D = 50 * (D / 50) := by omega
  have hD_eqR : (D : ℝ) = 50 * ((D / 50 : Nat) : ℝ) := by exact_mod_cast hD_eq
  cases two <;> simp only [Bool.false_eq_true, ↓reduceIte] at hT
  · fin_cases pos
    · simp [posMassNatFn, posMass]
    · simp only [posMassNatFn, posMass, Nat.cast_sub hT]
      field_simp [hDR.ne']
    · simp [posMassNatFn, posMass]
    · simp [posMassNatFn, posMass]
  · have hTD : T ≤ D := by omega
    have hmD : 33 * (D / 50) ≤ D - T := by omega
    fin_cases pos
    · simp [posMassNatFn, posMass]
    · simp only [posMassNatFn, posMass, Nat.cast_sub hTD]
      field_simp [hDR.ne']
    · simp only [posMassNatFn, posMass, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
      rw [hD_eqR]
      have hk : ((D / 50 : Nat) : ℝ) ≠ 0 := by
        have : 0 < D / 50 := by omega
        exact_mod_cast this.ne'
      field_simp [hk]
    · simp only [posMassNatFn, posMass, ↓reduceIte, Nat.cast_sub hmD, Nat.cast_sub hTD,
        Nat.cast_mul, Nat.cast_ofNat]
      rw [hD_eqR]
      have hk : ((D / 50 : Nat) : ℝ) ≠ 0 := by
        have : 0 < D / 50 := by omega
        exact_mod_cast this.ne'
      field_simp [hk]

private lemma validT_of_nat (two : Bool) (D T : Nat) (hD : 0 < D)
    (hD50 : D % 50 = 0) (hT : T ≤ if two then 17 * (D / 50) else D) :
    ValidT two ((T : ℝ) / (D : ℝ)) := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  refine ⟨div_nonneg (Nat.cast_nonneg _) hDR.le, ?_⟩
  cases two <;> simp only [Bool.false_eq_true, ↓reduceIte] at hT ⊢
  · exact (div_le_one hDR).mpr (by exact_mod_cast hT)
  · rw [div_le_iff₀ hDR]
    have hD_eq : 50 * T ≤ 17 * D := by omega
    have hR : (50 : ℝ) * (T : ℝ) ≤ 17 * (D : ℝ) := by exact_mod_cast hD_eq
    linarith

private lemma gainNat_real (D T x : Nat) (hD : 0 < D) (j : Fin 21) :
    (gainNat T x j.val : ℝ) / (20 * (D : ℝ)) =
      gainVal ((T : ℝ) / (D : ℝ)) ((x : ℝ) / (D : ℝ)) j := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hj : j.val ≤ 20 := by omega
  rw [gainNat_eq]
  have hmin : T * (20 - j.val) + min (T * j.val) (x * (20 - j.val)) =
      min (20 * T) ((x + T) * (20 - j.val)) := by
    rcases le_total (T * j.val) (x * (20 - j.val)) with h | h
    · rw [Nat.min_eq_left h, Nat.min_eq_left]
      · rw [← mul_add, show 20 - j.val + j.val = 20 by omega, mul_comm]
      · have : T * (20 - j.val) + T * j.val = 20 * T := by
          rw [← mul_add, show 20 - j.val + j.val = 20 by omega, mul_comm]
        have : (x + T) * (20 - j.val) = x * (20 - j.val) + T * (20 - j.val) := by ring
        omega
    · rw [Nat.min_eq_right h, Nat.min_eq_right]
      · ring
      · have : T * (20 - j.val) + T * j.val = 20 * T := by
          rw [← mul_add, show 20 - j.val + j.val = 20 by omega, mul_comm]
        have : (x + T) * (20 - j.val) = x * (20 - j.val) + T * (20 - j.val) := by ring
        omega
  rw [hmin, gainVal]
  have h20D : (0 : ℝ) < 20 * (D : ℝ) := by positivity
  rw [Nat.cast_min]
  have hmd : ∀ u v : ℝ, min u v / (20 * (D : ℝ)) =
      min (u / (20 * (D : ℝ))) (v / (20 * (D : ℝ))) := fun u v => by
    rcases le_total u v with h | h
    · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h h20D.le)]
    · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h h20D.le)]
  rw [hmd]
  congr 1
  · push_cast; field_simp [hDR.ne']
  · simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hj, Nat.cast_ofNat]
    field_simp [hDR.ne']

private lemma evalAtKnot_at_mesh (τ : Fin 4) (e : Fin 2) (m : Fin 12) (j : Fin 21) :
    paperCostTable.evalAtKnot τ e m ((j.val : ℝ) / 20) =
      (costEntryNat m ⟨τ.val * 2 + e.val, by omega⟩ j : ℝ) / (swarDataUnit : ℝ) := by
  let row : Nat → Nat := fun k =>
    if hk : k < 21 then costEntryNat m ⟨τ.val * 2 + e.val, by omega⟩ ⟨k, hk⟩ else 0
  have h := evalAtKnot_blend τ e m 1 j.val (by omega) row (fun k => by
    simp only [row, k.isLt, ↓reduceDIte, Fin.eta, paperCostTable_F_eq, swarDataUnit_real])
  simp only [Nat.cast_one, one_mul, mul_one, one_ne_zero, ↓reduceIte, Nat.div_one,
    Nat.mod_one, Nat.sub_zero, add_zero, row, j.isLt, ↓reduceDIte, Fin.eta] at h
  rw [h, swarDataUnit_real]

private lemma blendNat_real (τ : Fin 4) (e : Fin 2) (m : Fin 12) (mass idx : Nat)
    (hidx : idx ≤ 20 * mass) :
    (blendNat m ⟨τ.val * 2 + e.val, by omega⟩ mass idx : ℝ) / (swarDataUnit : ℝ) =
      (mass : ℝ) * paperCostTable.evalAtKnot τ e m ((idx : ℝ) / (20 * (mass : ℝ))) := by
  let row : Nat → Nat := fun k =>
    if hk : k < 21 then costEntryNat m ⟨τ.val * 2 + e.val, by omega⟩ ⟨k, hk⟩ else 0
  have h := evalAtKnot_blend τ e m mass idx hidx row (fun k => by
    simp only [row, k.isLt, ↓reduceDIte, Fin.eta, paperCostTable_F_eq, swarDataUnit_real])
  rw [h, swarDataUnit_real]
  try rfl

private lemma postEntryNat_real (mark : Bool) (D T x : Nat) (hD : 0 < D)
    (hT : T ≤ D) (hx : x ≤ D - T) (m : Fin 12) (τ : Fin 4) (e : Fin 2) (j : Fin 21) :
    (postEntryNat mark D T x m ⟨τ.val * 2 + e.val, by omega⟩ j : ℝ) =
      (D : ℝ) * (swarDataUnit : ℝ) *
        postVal ((x : ℝ) / D) ((T : ℝ) / D)
          (gainVal ((T : ℝ) / D) ((x : ℝ) / D) j)
          (if mark then 1 else 0) ((j.val : ℝ) / 20)
          (fun u => paperCostTable.evalAtKnot τ e m u) := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hUR : (0 : ℝ) < (swarDataUnit : ℝ) := swarDataUnit_pos
  have hj : j.val ≤ 20 := by omega
  have hxD : x ≤ D := by omega
  set rj := 20 - j.val
  set g := min (T * j.val) (x * rj)
  set lf := x * j.val + g
  set dmx := D - x
  set rt := if mark then dmx * j.val + T * rj else dmx * j.val - g
  have hlf : lf ≤ 20 * x := by
    have : g ≤ x * rj := Nat.min_le_right _ _
    have : x * j.val + x * rj = 20 * x := by
      rw [← mul_add, show j.val + rj = 20 by omega, mul_comm]
    omega
  have hg_le_dmx : g ≤ dmx * j.val :=
    le_trans (Nat.min_le_left _ _) (Nat.mul_le_mul_right _ (by omega))
  have hrt : rt ≤ 20 * dmx := by
    dsimp [rt]; cases mark
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have : dmx * j.val ≤ dmx * 20 := Nat.mul_le_mul_left _ hj
      omega
    · simp only [↓reduceIte]
      have : T * rj ≤ dmx * rj := Nat.mul_le_mul_right _ (by omega)
      have : dmx * j.val + dmx * rj = 20 * dmx := by
        rw [← mul_add, show j.val + rj = 20 by omega, mul_comm]
      omega
  have hbl := blendNat_real τ e m x lf hlf
  have hbr := blendNat_real τ e m dmx rt hrt
  have hz : gainVal ((T : ℝ) / D) ((x : ℝ) / D) j =
      ((T : ℝ) * (20 - (j.val : ℝ)) + (g : ℝ)) / (20 * (D : ℝ)) := by
    rw [← gainNat_real D T x hD j, gainNat_eq]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hj, Nat.cast_ofNat, rj, g]
  have hleft_eq :
      (x : ℝ) * paperCostTable.evalAtKnot τ e m ((lf : ℝ) / (20 * (x : ℝ))) =
      (D : ℝ) * (((x : ℝ) / D) * paperCostTable.evalAtKnot τ e m
        (1 - (((x : ℝ) / D + (T : ℝ) / D) * (1 - (j.val : ℝ) / 20) -
          gainVal ((T : ℝ) / D) ((x : ℝ) / D) j) / ((x : ℝ) / D))) := by
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hxR : (x : ℝ) ≠ 0 := by exact_mod_cast hx0
      have harg : (lf : ℝ) / (20 * (x : ℝ)) =
          1 - (((x : ℝ) / D + (T : ℝ) / D) * (1 - (j.val : ℝ) / 20) -
            gainVal ((T : ℝ) / D) ((x : ℝ) / D) j) / ((x : ℝ) / D) := by
        rw [hz]
        simp only [lf, Nat.cast_add, Nat.cast_mul]
        field_simp [hDR.ne', hxR]
        ring
      rw [harg]
      field_simp [hDR.ne']
  have hright_eq :
      (dmx : ℝ) * paperCostTable.evalAtKnot τ e m ((rt : ℝ) / (20 * (dmx : ℝ))) =
      (D : ℝ) * ((1 - (x : ℝ) / D) * paperCostTable.evalAtKnot τ e m
        (1 - ((1 - (x : ℝ) / D - (T : ℝ) / D) * (1 - (j.val : ℝ) / 20) +
          (1 - (if mark then (1 : ℝ) else 0)) *
            gainVal ((T : ℝ) / D) ((x : ℝ) / D) j) / (1 - (x : ℝ) / D))) := by
    by_cases hd0 : dmx = 0
    · have hxeq : x = D := by omega
      simp [hd0, hxeq, div_self hDR.ne']
    · have hdR : (dmx : ℝ) ≠ 0 := by exact_mod_cast hd0
      have hdcast : (dmx : ℝ) = (D : ℝ) - (x : ℝ) := by
        simp [dmx, Nat.cast_sub hxD]
      have h1x : 1 - (x : ℝ) / (D : ℝ) = (dmx : ℝ) / (D : ℝ) := by
        rw [hdcast]; field_simp [hDR.ne']
      have harg : (rt : ℝ) / (20 * (dmx : ℝ)) =
          1 - ((1 - (x : ℝ) / D - (T : ℝ) / D) * (1 - (j.val : ℝ) / 20) +
            (1 - (if mark then (1 : ℝ) else 0)) *
              gainVal ((T : ℝ) / D) ((x : ℝ) / D) j) / (1 - (x : ℝ) / D) := by
        rw [hz, h1x]
        cases mark
        · simp only [rt, Bool.false_eq_true, ↓reduceIte, sub_zero, one_mul,
            Nat.cast_sub hg_le_dmx, Nat.cast_mul]
          field_simp [hDR.ne', hdR]
          rw [hdcast]; ring
        · simp only [rt, ↓reduceIte, sub_self, zero_mul, add_zero,
            Nat.cast_add, Nat.cast_mul, rj, Nat.cast_sub hj, Nat.cast_ofNat]
          field_simp [hDR.ne', hdR]
          rw [hdcast]; ring
      rw [harg, h1x]
      field_simp [hDR.ne']
  have hsum : (postEntryNat mark D T x m ⟨τ.val * 2 + e.val, by omega⟩ j : ℝ) /
      (swarDataUnit : ℝ) =
      (blendNat m ⟨τ.val * 2 + e.val, by omega⟩ x lf : ℝ) / swarDataUnit +
      (blendNat m ⟨τ.val * 2 + e.val, by omega⟩ dmx rt : ℝ) / swarDataUnit := by
    simp only [postEntryNat, Nat.cast_add, add_div, rj, g, lf, dmx, rt]
  rw [hbl, hbr, hleft_eq, hright_eq] at hsum
  rw [div_eq_iff hUR.ne'] at hsum
  rw [hsum]
  unfold postVal
  dsimp only
  ring

private lemma postVal_linear (x t z σ v α β : ℝ) (G0 G1 : ℝ → ℝ) :
    postVal x t z σ v (fun u => α * G0 u + β * G1 u) =
      α * postVal x t z σ v G0 + β * postVal x t z σ v G1 := by
  unfold postVal; dsimp only; ring

/-! ### 3. Knot-interval and post-exposure interpolation witnesses -/

private lemma inKnotNat_sound {qMul m qn : Nat} (hqm : 0 < qMul) (hm : m < 11)
    (h : inKnotNat qMul m qn = true) :
    InKnotInterval ⟨m, hm⟩ ((qn : ℝ) / (1000 * (qMul : ℝ))) := by
  simp only [inKnotNat, Bool.and_eq_true, Nat.mul_eq, Nat.add_eq] at h
  have h0 := nat_ble_true h.1
  have h1 := nat_ble_true h.2
  have hqmR : (0 : ℝ) < (qMul : ℝ) := by exact_mod_cast hqm
  have hqdR : (0 : ℝ) < 1000 * (qMul : ℝ) := by positivity
  unfold InKnotInterval
  rw [knot1000_eq, knot1000_eq]
  dsimp only [Fin.val_castSucc, Fin.val_succ]
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hqdR]
    have : (knot1000 m : ℝ) * (qMul : ℝ) ≤ (qn : ℝ) := by exact_mod_cast h0
    linarith
  · rw [div_le_div_iff₀ hqdR (by norm_num)]
    have : (qn : ℝ) ≤ (knot1000 (m + 1) : ℝ) * (qMul : ℝ) := by exact_mod_cast h1
    linarith

private lemma inPostNat_sound {qMul m qt : Nat} (hqm : 0 < qMul) (hm : m < 12)
    (h : inPostNat qMul m qt = true) :
    InPostInterval ⟨m, hm⟩ ((qt : ℝ) / (1000 * (qMul : ℝ))) := by
  unfold inPostNat at h
  unfold InPostInterval
  by_cases hm11 : m < 11
  · have hne : Nat.beq m 11 = false := by
      cases hb : Nat.beq m 11
      · rfl
      · have := nat_beq_true hb; omega
    rw [hne, cond_false] at h
    simp only [hm11, ↓reduceDIte]
    exact inKnotNat_sound hqm hm11 h
  · have heq : m = 11 := by omega
    subst heq
    simp only [Nat.beq_refl, cond_true, Nat.mul_eq] at h
    simp only [hm11, ↓reduceDIte]
    have h0 : (3500 : ℝ) * (qMul : ℝ) ≤ (qt : ℝ) := by exact_mod_cast nat_ble_true h
    have hqmR : (0 : ℝ) < (qMul : ℝ) := by exact_mod_cast hqm
    rw [le_div_iff₀ (by positivity)]
    linarith

private lemma checkKnotWit_sound {qMul Ufac qn m w0 w1 : Nat}
    (hqm : 0 < qMul) (hU : 0 < Ufac)
    (h : checkKnotWit qMul Ufac qn m w0 w1 = true) :
    ∃ hm : m < 11,
      w0 + w1 = Ufac ∧
      InKnotInterval ⟨m, hm⟩ ((qn : ℝ) / (1000 * (qMul : ℝ))) ∧
      ∀ g : Fin 12 → ℝ,
        (Ufac : ℝ) * exposureInterp g ((qn : ℝ) / (1000 * (qMul : ℝ))) =
          (w0 : ℝ) * g ⟨m, by omega⟩ + (w1 : ℝ) * g ⟨m + 1, by omega⟩ := by
  simp only [checkKnotWit, Bool.and_eq_true, Nat.mul_eq, Nat.add_eq, Nat.sub_eq] at h
  rcases h with ⟨⟨⟨⟨hm10, hk0⟩, hk1⟩, hwsum⟩, hwmul⟩
  have hm : m < 11 := by have := nat_ble_true hm10; omega
  have h0 := nat_ble_true hk0
  have h1 := nat_ble_true hk1
  have hws := nat_beq_true hwsum
  have hwm := nat_beq_true hwmul
  have hin : InKnotInterval ⟨m, hm⟩ ((qn : ℝ) / (1000 * (qMul : ℝ))) := by
    apply inKnotNat_sound hqm hm
    simp [inKnotNat, hk0, hk1]
  refine ⟨hm, hws, hin, fun g => ?_⟩
  rw [exposureInterp_eq_on_knot ⟨m, hm⟩ g hin]
  have hqmR : (0 : ℝ) < (qMul : ℝ) := by exact_mod_cast hqm
  have hUR : (0 : ℝ) < (Ufac : ℝ) := by exact_mod_cast hU
  have hklt : knot1000 m < knot1000 (m + 1) := knot1000_lt ⟨m, hm⟩
  have hk01 : knot1000 m * qMul ≤ knot1000 (m + 1) * qMul := Nat.mul_le_mul_right _ hklt.le
  have hdiff_pos : (0 : ℝ) < (knot1000 (m + 1) : ℝ) - (knot1000 m : ℝ) := by
    have : (knot1000 m : ℝ) < (knot1000 (m + 1) : ℝ) := by exact_mod_cast hklt
    linarith
  have hwmR : (w1 : ℝ) * ((knot1000 (m + 1) : ℝ) * qMul - (knot1000 m : ℝ) * qMul) =
      (Ufac : ℝ) * ((qn : ℝ) - (knot1000 m : ℝ) * qMul) := by
    have := congrArg (Nat.cast (R := ℝ)) hwm
    simpa only [Nat.cast_mul, Nat.cast_sub hk01, Nat.cast_sub h0] using this
  have hwsR : (w0 : ℝ) + (w1 : ℝ) = (Ufac : ℝ) := by exact_mod_cast hws
  have hw_eq : ((qn : ℝ) / (1000 * (qMul : ℝ)) - exposureKnot (Fin.castSucc ⟨m, hm⟩)) /
      (exposureKnot (Fin.succ ⟨m, hm⟩) - exposureKnot (Fin.castSucc ⟨m, hm⟩)) =
      (w1 : ℝ) / (Ufac : ℝ) := by
    rw [knot1000_eq, knot1000_eq]
    dsimp only [Fin.val_castSucc, Fin.val_succ]
    have hden : (knot1000 (m + 1) : ℝ) / 1000 - (knot1000 m : ℝ) / 1000 ≠ 0 := by linarith
    rw [div_eq_div_iff hden hUR.ne']
    field_simp [hqmR.ne']
    linarith [hwmR]
  rw [hw_eq]
  change (Ufac : ℝ) * ((1 - (w1 : ℝ) / (Ufac : ℝ)) * g ⟨m, _⟩ +
    (w1 : ℝ) / (Ufac : ℝ) * g ⟨m + 1, _⟩) = _
  field_simp [hUR.ne']
  rw [show (Ufac : ℝ) - (w1 : ℝ) = (w0 : ℝ) by linarith]
  ring

private lemma exposureKnot_le_cap (m : Fin 12) : exposureKnot m ≤ 7 / 2 := by
  rw [knot1000_eq]
  fin_cases m <;> norm_num [knot1000]

/-- Unified interpolation predicate for `mix2 w0 w1 (f m) (f (m + 1))` against `exposureInterp`. -/
private def IsInterpWit (Ufac m w0 w1 : Nat) (q : ℝ) : Prop :=
  (∃ hm : m < 11, w0 + w1 = Ufac ∧
    ∀ g : Fin 12 → ℝ, (Ufac : ℝ) * exposureInterp g q =
      (w0 : ℝ) * g ⟨m, by omega⟩ + (w1 : ℝ) * g ⟨m + 1, by omega⟩) ∨
  (m = 11 ∧ w0 = Ufac ∧ w1 = 0 ∧
    ∀ g : Fin 12 → ℝ, (Ufac : ℝ) * exposureInterp g q = (Ufac : ℝ) * g 11)

private lemma isInterpWit_of_knot {qMul Ufac qn m w0 w1 : Nat}
    (hqm : 0 < qMul) (hU : 0 < Ufac)
    (h : checkKnotWit qMul Ufac qn m w0 w1 = true) :
    IsInterpWit Ufac m w0 w1 ((qn : ℝ) / (1000 * (qMul : ℝ))) := by
  obtain ⟨hm, hws, _, hg⟩ := checkKnotWit_sound hqm hU h
  exact Or.inl ⟨hm, hws, hg⟩

private lemma isInterpWit_of_post {qMul Ufac qt mp wp0 wp1 : Nat}
    (hqm : 0 < qMul) (hU : 0 < Ufac)
    (h : checkPostWit qMul Ufac qt mp wp0 wp1 = true) :
    IsInterpWit Ufac mp wp0 wp1 (min (7 / 2) ((qt : ℝ) / (1000 * (qMul : ℝ)))) := by
  unfold checkPostWit at h
  cases hb : Nat.beq mp 11
  · rw [hb, cond_false] at h
    obtain ⟨hm, hws, hin, hg⟩ := checkKnotWit_sound hqm hU h
    have hle : (qt : ℝ) / (1000 * (qMul : ℝ)) ≤ 7 / 2 :=
      hin.2.trans (exposureKnot_le_cap (Fin.succ ⟨mp, hm⟩))
    rw [min_eq_right hle]
    exact Or.inl ⟨hm, hws, hg⟩
  · have hmp : mp = 11 := nat_beq_true hb
    rw [hb, cond_true] at h
    simp only [Bool.and_eq_true, Nat.mul_eq] at h
    have hge : (7 / 2 : ℝ) ≤ (qt : ℝ) / (1000 * (qMul : ℝ)) := by
      have hqmR : (0 : ℝ) < (qMul : ℝ) := by exact_mod_cast hqm
      rw [le_div_iff₀ (by positivity)]
      have : (3500 : ℝ) * (qMul : ℝ) ≤ (qt : ℝ) := by exact_mod_cast nat_ble_true h.1.1
      linarith
    rw [min_eq_left hge]
    refine Or.inr ⟨hmp, nat_beq_true h.1.2, nat_beq_true h.2, fun g => ?_⟩
    rw [exposureInterp_at_cap g le_rfl]

private lemma IsInterpWit.baseNum {Ufac m w0 w1 : Nat} {q : ℝ}
    (hw : IsInterpWit Ufac m w0 w1 q) :
    (mix2 w0 w1 (baseNum m) (baseNum (m + 1)) : ℝ) =
      ((Ufac * swarDataUnit : Nat) : ℝ) * paperCostTable.evalBaseline q := by
  rw [mix2_eq]
  have hUR : (swarDataUnit : ℝ) ≠ 0 := swarDataUnit_pos.ne'
  rcases hw with ⟨hm, _, hg⟩ | ⟨rfl, rfl, rfl, hg⟩
  · have h := hg paperCostTable.a
    simp only [CostTable.evalBaseline]
    rw [baseNum_eq ⟨m, by omega⟩, baseNum_eq ⟨m + 1, by omega⟩] at h
    dsimp only at h
    push_cast
    have : (Ufac : ℝ) * exposureInterp paperCostTable.a q * (swarDataUnit : ℝ) =
        (w0 : ℝ) * (UL.Proof_clm_e2.baseNum m : ℝ) +
          (w1 : ℝ) * (UL.Proof_clm_e2.baseNum (m + 1) : ℝ) := by
      rw [h]; field_simp [hUR]
    linarith
  · have h := hg paperCostTable.a
    simp only [CostTable.evalBaseline, zero_mul, add_zero]
    rw [baseNum_eq 11, show (11 : Fin 12).val = 11 from rfl] at h
    push_cast
    have : (w0 : ℝ) * exposureInterp paperCostTable.a q * (swarDataUnit : ℝ) =
        (w0 : ℝ) * (UL.Proof_clm_e2.baseNum 11 : ℝ) := by
      rw [h]; field_simp [hUR]
    linarith

private lemma IsInterpWit.costFull {Ufac m w0 w1 : Nat} {q : ℝ}
    (hw : IsInterpWit Ufac m w0 w1 q) :
    ∃ fn : Fin 32 → Fin 21 → Nat,
      Packs672 (mix2 w0 w1 (costFull m) (costFull (m + 1))) fn ∧
      (∀ a j, fn a j ≤ Ufac * swarDataUnit) ∧
      (∀ a j, (fn a j : ℝ) = ((Ufac * swarDataUnit : Nat) : ℝ) *
        paperCostTable.eval (arcTau a) (arcBit a) q ((j.val : ℝ) / 20)) := by
  have hUR : (swarDataUnit : ℝ) ≠ 0 := swarDataUnit_pos.ne'
  rcases hw with ⟨hm, hws, hg⟩ | ⟨rfl, rfl, rfl, hg⟩
  · refine ⟨fun a j => w0 * costEntryNat ⟨m, by omega⟩ (arcTag a) j +
        w1 * costEntryNat ⟨m + 1, by omega⟩ (arcTag a) j,
      (costFull_packs ⟨m, by omega⟩).mix2 w0 w1 (costFull_packs ⟨m + 1, by omega⟩),
      fun a j => ?_, fun a j => ?_⟩
    · calc _ ≤ w0 * swarDataUnit + w1 * swarDataUnit :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (costEntryNat_le _ _ _))
              (Nat.mul_le_mul_left _ (costEntryNat_le _ _ _))
        _ = Ufac * swarDataUnit := by rw [← add_mul, hws]
    · have h := hg (fun k => paperCostTable.evalAtKnot (arcTau a) (arcBit a) k ((j.val : ℝ) / 20))
      simp only [CostTable.eval]
      rw [evalAtKnot_at_mesh, evalAtKnot_at_mesh] at h
      simp only [← arcTag_eq_tau_bit a] at h
      push_cast
      have : (Ufac : ℝ) * exposureInterp
          (fun k => paperCostTable.evalAtKnot (arcTau a) (arcBit a) k ((j.val : ℝ) / 20)) q *
          swarDataUnit =
          (w0 : ℝ) * costEntryNat ⟨m, by omega⟩ (arcTag a) j +
          (w1 : ℝ) * costEntryNat ⟨m + 1, by omega⟩ (arcTag a) j := by
        rw [h]; field_simp [hUR]
      linarith
  · refine ⟨fun a j => w0 * costEntryNat 11 (arcTag a) j, ?_, fun a j => ?_, fun a j => ?_⟩
    · rw [mix2_eq, zero_mul, add_zero]
      have hc := (costFull_packs 11).mul_left w0
      rwa [show (11 : Fin 12).val = 11 from rfl] at hc
    · exact Nat.mul_le_mul_left _ (costEntryNat_le _ _ _)
    · have h := hg (fun k => paperCostTable.evalAtKnot (arcTau a) (arcBit a) k ((j.val : ℝ) / 20))
      simp only [CostTable.eval]
      rw [evalAtKnot_at_mesh, ← arcTag_eq_tau_bit a] at h
      push_cast
      have : (w0 : ℝ) * exposureInterp
          (fun k => paperCostTable.evalAtKnot (arcTau a) (arcBit a) k ((j.val : ℝ) / 20)) q *
          swarDataUnit = (w0 : ℝ) * costEntryNat 11 (arcTag a) j := by
        rw [h]; field_simp [hUR]
      linarith

private lemma IsInterpWit.costEvenOdd {Ufac m w0 w1 : Nat} {q : ℝ}
    (hw : IsInterpWit Ufac m w0 w1 q) (hm11 : m < 11) :
    ∃ fe fo : Fin 4 → Fin 21 → Nat,
      PacksEven (mix2 w0 w1 (costEven m) (costEven (m + 1))) fe ∧
      PacksEven (mix2 w0 w1 (costOdd m) (costOdd (m + 1))) fo ∧
      (∀ τ j, fe τ j ≤ Ufac * swarDataUnit) ∧
      (∀ τ j, fo τ j ≤ Ufac * swarDataUnit) ∧
      (∀ τ j, (fe τ j : ℝ) = ((Ufac * swarDataUnit : Nat) : ℝ) *
        paperCostTable.eval τ 0 q ((j.val : ℝ) / 20)) ∧
      (∀ τ j, (fo τ j : ℝ) = ((Ufac * swarDataUnit : Nat) : ℝ) *
        paperCostTable.eval τ 1 q ((j.val : ℝ) / 20)) := by
  rcases hw with ⟨hm, hws, hg⟩ | ⟨rfl, _, _, _⟩
  · have hUR : (swarDataUnit : ℝ) ≠ 0 := swarDataUnit_pos.ne'
    refine ⟨fun τ j => w0 * costEntryNat ⟨m, by omega⟩ ⟨τ.val * 2, by omega⟩ j +
              w1 * costEntryNat ⟨m + 1, by omega⟩ ⟨τ.val * 2, by omega⟩ j,
            fun τ j => w0 * costEntryNat ⟨m, by omega⟩ ⟨τ.val * 2 + 1, by omega⟩ j +
              w1 * costEntryNat ⟨m + 1, by omega⟩ ⟨τ.val * 2 + 1, by omega⟩ j,
            (costEven_packs ⟨m, by omega⟩).mix2 w0 w1 (costEven_packs ⟨m + 1, by omega⟩),
            (costOdd_packs ⟨m, by omega⟩).mix2 w0 w1 (costOdd_packs ⟨m + 1, by omega⟩),
            fun τ j => ?_, fun τ j => ?_, fun τ j => ?_, fun τ j => ?_⟩
    · calc _ ≤ w0 * swarDataUnit + w1 * swarDataUnit :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (costEntryNat_le _ _ _))
              (Nat.mul_le_mul_left _ (costEntryNat_le _ _ _))
        _ = Ufac * swarDataUnit := by rw [← add_mul, hws]
    · calc _ ≤ w0 * swarDataUnit + w1 * swarDataUnit :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (costEntryNat_le _ _ _))
              (Nat.mul_le_mul_left _ (costEntryNat_le _ _ _))
        _ = Ufac * swarDataUnit := by rw [← add_mul, hws]
    · have h := hg (fun k => paperCostTable.evalAtKnot τ 0 k ((j.val : ℝ) / 20))
      simp only [CostTable.eval]
      rw [evalAtKnot_at_mesh, evalAtKnot_at_mesh] at h
      simp only [Fin.val_zero, add_zero] at h
      push_cast
      have : (Ufac : ℝ) * exposureInterp
          (fun k => paperCostTable.evalAtKnot τ 0 k ((j.val : ℝ) / 20)) q * swarDataUnit =
          (w0 : ℝ) * costEntryNat ⟨m, by omega⟩ ⟨τ.val * 2, by omega⟩ j +
          (w1 : ℝ) * costEntryNat ⟨m + 1, by omega⟩ ⟨τ.val * 2, by omega⟩ j := by
        rw [h]; field_simp [hUR]
      linarith
    · have h := hg (fun k => paperCostTable.evalAtKnot τ 1 k ((j.val : ℝ) / 20))
      simp only [CostTable.eval]
      rw [evalAtKnot_at_mesh, evalAtKnot_at_mesh] at h
      simp only [Fin.val_one] at h
      push_cast
      have : (Ufac : ℝ) * exposureInterp
          (fun k => paperCostTable.evalAtKnot τ 1 k ((j.val : ℝ) / 20)) q * swarDataUnit =
          (w0 : ℝ) * costEntryNat ⟨m, by omega⟩ ⟨τ.val * 2 + 1, by omega⟩ j +
          (w1 : ℝ) * costEntryNat ⟨m + 1, by omega⟩ ⟨τ.val * 2 + 1, by omega⟩ j := by
        rw [h]; field_simp [hUR]
      linarith
  · omega

private lemma IsInterpWit.post {Ufac m w0 w1 : Nat} {q : ℝ}
    (hw : IsInterpWit Ufac m w0 w1 q) (hU : 0 < Ufac)
    (two mark : Bool) (D T : Nat) (hD : 0 < D) (hD50 : D % 50 = 0)
    (hT : T ≤ if two then 17 * (D / 50) else D)
    (hDB : D * swarDataUnit < swarB) :
    let x := posMassNatFn two D T
    let pa := postAll two mark D T (x 0) (x 1) (x 2) (x 3)
    ∃ fp : Fin 32 → Fin 21 → Nat,
      Packs672 (mix2 w0 w1 (extractKnot pa m) (extractKnot pa (m + 1))) fp ∧
      (∀ a j, fp a j ≤ D * (Ufac * swarDataUnit)) ∧
      (∀ a j, (fp a j : ℝ) = (D : ℝ) * ((Ufac * swarDataUnit : Nat) : ℝ) *
        postVal (posMass two ((T : ℝ) / D) (arcPos a)) ((T : ℝ) / D)
          (gainVal ((T : ℝ) / D) (posMass two ((T : ℝ) / D) (arcPos a)) j)
          (if mark then 1 else 0) ((j.val : ℝ) / 20)
          (fun u => paperCostTable.eval (arcTau a) (arcBit a) q u)) := by
  intro x pa
  have hTD : T ≤ D := by cases two <;> simp at hT <;> omega
  have hx : ∀ pos, x pos ≤ D - T := posMassNatFn_le two D T hD50 hT
  have hUfR : (Ufac : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  rcases hw with ⟨hm, hws, hg⟩ | ⟨rfl, rfl, rfl, hg⟩
  · refine ⟨fun a j => w0 * postEntryNat mark D T (x (arcPos a)) ⟨m, by omega⟩ (arcTag a) j +
        w1 * postEntryNat mark D T (x (arcPos a)) ⟨m + 1, by omega⟩ (arcTag a) j,
      (extractKnot_postAll_packs two mark D T hD50 hT hDB ⟨m, by omega⟩).mix2 w0 w1
        (extractKnot_postAll_packs two mark D T hD50 hT hDB ⟨m + 1, by omega⟩),
      fun a j => ?_, fun a j => ?_⟩
    · calc _ ≤ w0 * (D * swarDataUnit) + w1 * (D * swarDataUnit) :=
            Nat.add_le_add
              (Nat.mul_le_mul_left _ (postEntryNat_le _ _ _ _ (le_trans (hx _) (Nat.sub_le _ _)) _ _ _))
              (Nat.mul_le_mul_left _ (postEntryNat_le _ _ _ _ (le_trans (hx _) (Nat.sub_le _ _)) _ _ _))
        _ = D * (Ufac * swarDataUnit) := by rw [← add_mul, hws]; ring
    · have hG : (fun u => paperCostTable.eval (arcTau a) (arcBit a) q u) =
          fun u => ((w0 : ℝ) / Ufac) * paperCostTable.evalAtKnot (arcTau a) (arcBit a) ⟨m, by omega⟩ u +
                   ((w1 : ℝ) / Ufac) * paperCostTable.evalAtKnot (arcTau a) (arcBit a) ⟨m + 1, by omega⟩ u := by
        ext u
        have hu := hg (fun k => paperCostTable.evalAtKnot (arcTau a) (arcBit a) k u)
        simp only [CostTable.eval]
        field_simp [hUfR]; linarith
      rw [hG, postVal_linear, ← posMassNatFn_real two D T hD hD50 hT (arcPos a)]
      have hp0 := postEntryNat_real mark D T (x (arcPos a)) hD hTD (hx _) ⟨m, by omega⟩ (arcTau a) (arcBit a) j
      have hp1 := postEntryNat_real mark D T (x (arcPos a)) hD hTD (hx _) ⟨m + 1, by omega⟩ (arcTau a) (arcBit a) j
      simp only [← arcTag_eq_tau_bit a] at hp0 hp1
      push_cast
      rw [hp0, hp1]
      dsimp only [x]
      field_simp [hUfR]
      try ring
  · refine ⟨fun a j => w0 * postEntryNat mark D T (x (arcPos a)) 11 (arcTag a) j,
      ?_, fun a j => ?_, fun a j => ?_⟩
    · rw [mix2_eq, zero_mul, add_zero]
      have hp := (extractKnot_postAll_packs two mark D T hD50 hT hDB 11).mul_left w0
      rwa [show (11 : Fin 12).val = 11 from rfl] at hp
    · calc _ ≤ w0 * (D * swarDataUnit) :=
            Nat.mul_le_mul_left _ (postEntryNat_le _ _ _ _ (le_trans (hx _) (Nat.sub_le _ _)) _ _ _)
        _ = D * (w0 * swarDataUnit) := by ring
    · have hG : (fun u => paperCostTable.eval (arcTau a) (arcBit a) q u) =
          fun u => paperCostTable.evalAtKnot (arcTau a) (arcBit a) 11 u := by
        ext u
        have hu := hg (fun k => paperCostTable.evalAtKnot (arcTau a) (arcBit a) k u)
        simp only [CostTable.eval]
        exact mul_left_cancel₀ hUfR hu
      rw [hG, ← posMassNatFn_real two D T hD hD50 hT (arcPos a)]
      have hp := postEntryNat_real mark D T (x (arcPos a)) hD hTD (hx _) 11 (arcTau a) (arcBit a) j
      simp only [← arcTag_eq_tau_bit a] at hp
      push_cast
      rw [hp]; dsimp only [x]; ring

/-! ### 4. `meanBounds`, `SignedPacks`, `mkAffZ`, `checkSupWit` -/

private lemma meanBounds_sound (qn qd : Nat) (hqd : 0 < qd) :
    ((meanBounds qn qd).1 : ℝ) / (swarCOORD : ℝ) ≤
      20 * (1 - Real.exp (-((qn : ℝ) / (qd : ℝ)))) ∧
    20 * min 1 ((qn : ℝ) / (qd : ℝ)) ≤
      ((meanBounds qn qd).2 : ℝ) / (swarCOORD : ℝ) := by
  constructor
  · have h1 : (meanBounds qn qd).1 =
        20 * swarCOORD * (expHornerAux swarEXPK qn qd swarEXPN swarEXPK - swarEXPK) /
          expHornerAux swarEXPK qn qd swarEXPN swarEXPK := by
      rw [meanBounds]; dsimp only
      rw [nat_div_eq, Nat.mul_eq, Nat.mul_eq, Nat.sub_eq]
    rw [h1]
    have hK : 0 < swarEXPK := by rw [swarEXPK_eq]; exact Nat.two_pow_pos 48
    have hC : 0 < swarCOORD := by rw [swarCOORD_eq]; exact Nat.two_pow_pos 24
    exact expHornerAux_bound swarEXPK qn qd swarEXPN swarCOORD hK hqd hC
  · have h2 : (meanBounds qn qd).2 =
        cond (Nat.ble (20 * swarCOORD) ((20 * swarCOORD * qn + (qd - 1)) / qd))
          (20 * swarCOORD) ((20 * swarCOORD * qn + (qd - 1)) / qd) := by
      rw [meanBounds]; dsimp only
      rw [nat_div_eq, Nat.add_eq, Nat.mul_eq, Nat.mul_eq, Nat.sub_eq]
    rw [h2]
    have hCR : (0 : ℝ) < (swarCOORD : ℝ) := swarCOORD_pos
    have hqdR : (0 : ℝ) < (qd : ℝ) := by exact_mod_cast hqd
    generalize hC : 20 * swarCOORD = c20
    generalize hu : (c20 * qn + (qd - 1)) / qd = uRaw
    cases hb : Nat.ble c20 uRaw
    · rw [cond_false]
      have hceil : c20 * qn ≤ uRaw * qd := by
        have hdm : qd * uRaw + (c20 * qn + (qd - 1)) % qd = c20 * qn + (qd - 1) := by
          rw [← hu]; exact Nat.div_add_mod (c20 * qn + (qd - 1)) qd
        have hmod := Nat.mod_lt (c20 * qn + (qd - 1)) hqd
        rw [mul_comm uRaw qd]
        omega
      have hceilR : (20 : ℝ) * (swarCOORD : ℝ) * (qn : ℝ) ≤ (uRaw : ℝ) * (qd : ℝ) := by
        have : ((c20 * qn : Nat) : ℝ) ≤ ((uRaw * qd : Nat) : ℝ) := Nat.cast_le.mpr hceil
        rw [← hC] at this
        simpa [mul_assoc] using this
      calc 20 * min 1 ((qn : ℝ) / (qd : ℝ))
          ≤ 20 * ((qn : ℝ) / (qd : ℝ)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
        _ ≤ (uRaw : ℝ) / (swarCOORD : ℝ) := by
            rw [mul_div_assoc', div_le_div_iff₀ hqdR hCR]; linarith
    · rw [cond_true, ← hC]
      have hc : ((20 * swarCOORD : Nat) : ℝ) / (swarCOORD : ℝ) = 20 := by
        rw [Nat.cast_mul, Nat.cast_ofNat]; field_simp [hCR.ne']
      rw [hc]
      have := min_le_left (1 : ℝ) ((qn : ℝ) / (qd : ℝ))
      linarith

def AffZ.toReal (d : AffZ) : AffBound := ⟨(d.A : ℝ), (d.Bl : ℝ), (d.Bu : ℝ)⟩

private lemma evalAffZ_real (d : AffZ) (l u : Nat) :
    (evalAffZ d l u : ℝ) =
      (swarCOORD : ℝ) * d.toReal.eval ((l : ℝ) / swarCOORD) ((u : ℝ) / swarCOORD) := by
  have hCR : (swarCOORD : ℝ) ≠ 0 := swarCOORD_pos.ne'
  simp only [evalAffZ, AffZ.toReal, AffBound.eval, Int.ofNat_eq_natCast,
    Int.cast_add, Int.cast_mul, Int.cast_natCast]
  field_simp [hCR]

private def SignedPacks (scale K yp yn : Nat) (Y : Fin 32 → Fin 21 → ℝ) : Prop :=
  ∃ fp fn : Fin 32 → Fin 21 → Nat,
    Packs672 yp fp ∧ Packs672 yn fn ∧
    (∀ a j, fp a j ≤ K * scale) ∧ (∀ a j, fn a j ≤ K * scale) ∧
    (∀ a j, (fp a j : ℝ) - (fn a j : ℝ) = (scale : ℝ) * Y a j)

private lemma SignedPacks.add {scale K1 K2 : Nat} {x y : Nat × Nat}
    {Y1 Y2 : Fin 32 → Fin 21 → ℝ}
    (h1 : SignedPacks scale K1 x.1 x.2 Y1)
    (h2 : SignedPacks scale K2 y.1 y.2 Y2) :
    SignedPacks scale (K1 + K2) (addPair x y).1 (addPair x y).2
      (fun a j => Y1 a j + Y2 a j) := by
  rcases h1 with ⟨fp1, fn1, hp1, hn1, hbp1, hbn1, he1⟩
  rcases h2 with ⟨fp2, fn2, hp2, hn2, hbp2, hbn2, he2⟩
  refine ⟨fun a j => fp1 a j + fp2 a j, fun a j => fn1 a j + fn2 a j,
    hp1.add hp2, hn1.add hn2,
    fun a j => by rw [add_mul]; exact Nat.add_le_add (hbp1 a j) (hbp2 a j),
    fun a j => by rw [add_mul]; exact Nat.add_le_add (hbn1 a j) (hbn2 a j),
    fun a j => by push_cast; linarith [he1 a j, he2 a j]⟩

private lemma SignedPacks.mono {scale K1 K2 yp yn : Nat} {Y : Fin 32 → Fin 21 → ℝ}
    (hK : K1 ≤ K2) (h : SignedPacks scale K1 yp yn Y) :
    SignedPacks scale K2 yp yn Y := by
  rcases h with ⟨fp, fn, hp, hn, hbp, hbn, he⟩
  exact ⟨fp, fn, hp, hn,
    fun a j => (hbp a j).trans (Nat.mul_le_mul_right _ hK),
    fun a j => (hbn a j).trans (Nat.mul_le_mul_right _ hK), he⟩

private lemma SignedPacks.congr {scale K yp yn : Nat} {Y1 Y2 : Fin 32 → Fin 21 → ℝ}
    (h : SignedPacks scale K yp yn Y1) (heq : ∀ a j, Y1 a j = Y2 a j) :
    SignedPacks scale K yp yn Y2 := by
  have : Y1 = Y2 := funext fun a => funext fun j => heq a j
  rwa [← this]

private lemma mkAffZ_sound (two : Bool) (opp : Fin 3)
    {scale yp yn p : Nat} {Y : Fin 32 → Fin 21 → ℝ} {C : ℝ → ℝ} {c0 c1 : Int}
    (hs0 : 0 < scale) (hsmax : scale ≤ swarMaxScale)
    (hY : SignedPacks scale 24 yp yn Y)
    (hC_aff : ∀ X, C X = (1 - X) * C 0 + X * C 1)
    (hc0 : (c0 : ℝ) ≤ (swarSCALE : ℝ) * C 0)
    (hc1 : (c0 : ℝ) + 20 * (c1 : ℝ) ≤ (swarSCALE : ℝ) * C 1)
    (hchk : checkSwarLe scale yp yn p = true) :
    IsEdgeSupport two opp Y C (swarSCALE : ℝ)
      (mkAffZ (arcDen two opp) (mkWRev two opp) c0 c1 p).toReal := by
  rcases hY with ⟨fp, fn, hp, hn, hbp, hbn, he⟩
  have hle := checkSwarLe_sound hsmax hp hn hbp hbn hchk
  have hsR : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hs0
  let cFn : Fin 32 → ℝ := fun a => (witC p a : ℝ) - (swarCB : ℝ)
  let bpFn : Fin 32 → ℝ := fun a => (witBp p a : ℝ)
  let bnFn : Fin 32 → ℝ := fun a => (witBn p a : ℝ)
  have hYle : ∀ a : Fin 32, arcWeight two opp a ≠ 0 →
      ∀ j : Fin 21, cFn a + (bpFn a - bnFn a) * (j.val : ℝ) ≤ (swarSCALE : ℝ) * Y a j := by
    intro a _ j
    have hR : ((scale * (witC p a + witBp p a * j.val) + swarSCALE * fn a j : Nat) : ℝ) ≤
        ((scale * (swarCB + witBn p a * j.val) + swarSCALE * fp a j : Nat) : ℝ) := by
      exact_mod_cast hle a j
    push_cast at hR
    have hmul : (scale : ℝ) * (cFn a + (bpFn a - bnFn a) * (j.val : ℝ)) ≤
        (scale : ℝ) * ((swarSCALE : ℝ) * Y a j) := by
      dsimp [cFn, bpFn, bnFn]
      have he'' : (swarSCALE : ℝ) * ((fp a j : ℝ) - (fn a j : ℝ)) =
          (swarSCALE : ℝ) * ((scale : ℝ) * Y a j) := congrArg _ (he a j)
      linarith
    exact le_of_mul_le_mul_left hmul hsR
  have hsup := isEdgeSupport_of_single_slope two opp Y C (swarSCALE : ℝ) hC_aff
    cFn bpFn bnFn (c0 : ℝ) (c1 : ℝ)
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) hYle hc0 hc1
  dsimp only at hsup
  have hdc := dot32_eq (unpackC_packs p) (fun a => lane32_lt _ a) two opp
  have hdbp := dot32_eq (unpackBp_packs p) (fun a => lane32_lt _ a) two opp
  have hdbn := dot32_eq (unpackBn_packs p) (fun a => lane32_lt _ a) two opp
  have hsumw : ∑ a : Fin 32, (arcWeight two opp a : ℝ) = (arcDen two opp : ℝ) := by
    exact_mod_cast arcWeight_sum two opp
  have hA : ((mkAffZ (arcDen two opp) (mkWRev two opp) c0 c1 p).A : ℝ) =
      (∑ a : Fin 32, (arcWeight two opp a : ℝ) * cFn a) + (arcDen two opp : ℝ) * (c0 : ℝ) := by
    simp only [mkAffZ, Int.ofNat_eq_natCast, Int.cast_add, Int.cast_sub,
      Int.cast_mul, Int.cast_natCast]
    rw [hdc, Nat.mul_eq]
    simp only [Nat.cast_sum, Nat.cast_mul, cFn, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hsumw]
    have hcomm : ∑ a : Fin 32, (witC p a : ℝ) * (arcWeight two opp a : ℝ) =
        ∑ a : Fin 32, (arcWeight two opp a : ℝ) * (witC p a : ℝ) :=
      Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [hcomm]
  set BXz : Int := Int.ofNat (dot32 (unpackBp p) (mkWRev two opp)) +
    Int.ofNat (arcDen two opp) * c1
  have hBX : (BXz : ℝ) =
      (∑ a : Fin 32, (arcWeight two opp a : ℝ) * bpFn a) + (arcDen two opp : ℝ) * (c1 : ℝ) := by
    simp only [BXz, Int.ofNat_eq_natCast, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [hdbp]
    simp only [Nat.cast_sum, Nat.cast_mul, bpFn]
    have hcomm : ∑ a : Fin 32, (witBp p a : ℝ) * (arcWeight two opp a : ℝ) =
        ∑ a : Fin 32, (arcWeight two opp a : ℝ) * (witBp p a : ℝ) :=
      Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [hcomm]
  have hBN : ((dot32 (unpackBn p) (mkWRev two opp) : Nat) : ℝ) =
      ∑ a : Fin 32, (arcWeight two opp a : ℝ) * bnFn a := by
    simp only [hdbn, Nat.cast_sum, Nat.cast_mul, bnFn]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hBl : ((mkAffZ (arcDen two opp) (mkWRev two opp) c0 c1 p).Bl : ℝ) = max (BXz : ℝ) 0 := by
    change ((cond (intNonneg BXz) BXz 0 : Int) : ℝ) = _
    cases hb : intNonneg BXz
    · have hlt : BXz < 0 := by
        by_contra hge; push_neg at hge
        rw [(intNonneg_eq_true BXz).mpr hge] at hb; exact Bool.false_ne_true hb.symm
      have hltR : (BXz : ℝ) ≤ 0 := by exact_mod_cast hlt.le
      simp [max_eq_right hltR]
    · have hge : 0 ≤ BXz := (intNonneg_eq_true BXz).mp hb
      have hgeR : (0 : ℝ) ≤ (BXz : ℝ) := by exact_mod_cast hge
      simp [max_eq_left hgeR]
  have hBu : ((mkAffZ (arcDen two opp) (mkWRev two opp) c0 c1 p).Bu : ℝ) =
      min (BXz : ℝ) 0 - ∑ a : Fin 32, (arcWeight two opp a : ℝ) * bnFn a := by
    change ((cond (intNonneg BXz) 0 BXz -
      Int.ofNat (dot32 (unpackBn p) (mkWRev two opp)) : Int) : ℝ) = _
    rw [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast, hBN]
    congr 1
    cases hb : intNonneg BXz
    · have hlt : BXz < 0 := by
        by_contra hge; push_neg at hge
        rw [(intNonneg_eq_true BXz).mpr hge] at hb; exact Bool.false_ne_true hb.symm
      have hltR : (BXz : ℝ) ≤ 0 := by exact_mod_cast hlt.le
      simp [min_eq_left hltR]
    · have hge : 0 ≤ BXz := (intNonneg_eq_true BXz).mp hb
      have hgeR : (0 : ℝ) ≤ (BXz : ℝ) := by exact_mod_cast hge
      simp [min_eq_right hgeR]
  have heq : (mkAffZ (arcDen two opp) (mkWRev two opp) c0 c1 p).toReal =
      ⟨(∑ a : Fin 32, (arcWeight two opp a : ℝ) * cFn a) + (arcDen two opp : ℝ) * (c0 : ℝ),
       max ((∑ a : Fin 32, (arcWeight two opp a : ℝ) * bpFn a) + (arcDen two opp : ℝ) * (c1 : ℝ)) 0,
       min ((∑ a : Fin 32, (arcWeight two opp a : ℝ) * bpFn a) + (arcDen two opp : ℝ) * (c1 : ℝ)) 0 -
         ∑ a : Fin 32, (arcWeight two opp a : ℝ) * bnFn a⟩ := by
    simp only [AffZ.toReal, hA, hBl, hBu, hBX]
  rwa [heq]

def OppAff.get (o : OppAff) : Fin 3 → AffZ
  | 0 => o.o0
  | 1 => o.o1
  | 2 => o.o2

private def SupWit.pick : SupWit → Fin 3 → Nat
  | .shared p, _ => p
  | .perOpp p0 _ _, 0 => p0
  | .perOpp _ p1 _, 1 => p1
  | .perOpp _ _ p2, 2 => p2

private lemma mkOppAff_get (two : Bool) (c0 c1 : Int) (w : SupWit) (opp : Fin 3)
    (hopp : two = true ∨ opp.val < 2) :
    (mkOppAff two c0 c1 w).get opp =
      mkAffZ (arcDen two opp) (mkWRev two opp) c0 c1 (w.pick opp) := by
  have hf0 : (20000 : Nat) = arcDen false 0 := rfl
  have hf1 : (3000000 : Nat) = arcDen false 1 := rfl
  have ht0 : (3000000 : Nat) = arcDen true 0 := rfl
  have ht1 : (3000000 : Nat) = arcDen true 1 := rfl
  have ht2 : (1200000000 : Nat) = arcDen true 2 := rfl
  have hwf0 : wRevF0 = mkWRev false 0 := rfl
  have hwf1 : wRevF1 = mkWRev false 1 := rfl
  have hwt0 : wRevT0 = mkWRev true 0 := rfl
  have hwt1 : wRevT1 = mkWRev true 1 := rfl
  have hwt2 : wRevT2 = mkWRev true 2 := rfl
  cases w <;> cases two <;> match opp with
    | 0 =>
      first
      | (rw [mkOppAff, cond_false, OppAff.get, SupWit.pick, hf0, hwf0])
      | (rw [mkOppAff, cond_true, OppAff.get, SupWit.pick, ht0, hwt0])
    | 1 =>
      first
      | (rw [mkOppAff, cond_false, OppAff.get, SupWit.pick, hf1, hwf1])
      | (rw [mkOppAff, cond_true, OppAff.get, SupWit.pick, ht1, hwt1])
    | 2 =>
      first
      | (rw [mkOppAff, cond_true, OppAff.get, SupWit.pick, ht2, hwt2])
      | exact (hopp.elim (fun h => absurd h Bool.false_ne_true) (fun h => absurd h (by decide)))

private lemma checkSupWit_sound (two : Bool)
    {scale yp yn : Nat} {w : SupWit} {Y : Fin 32 → Fin 21 → ℝ} {C : ℝ → ℝ} {c0 c1 : Int}
    (hs0 : 0 < scale) (hsmax : scale ≤ swarMaxScale)
    (hY : SignedPacks scale 24 yp yn Y)
    (hC_aff : ∀ X, C X = (1 - X) * C 0 + X * C 1)
    (hc0 : (c0 : ℝ) ≤ (swarSCALE : ℝ) * C 0)
    (hc1 : (c0 : ℝ) + 20 * (c1 : ℝ) ≤ (swarSCALE : ℝ) * C 1)
    (hchk : checkSupWit two scale yp yn w = true) :
    ∀ opp : Fin 3, (two = true ∨ opp.val < 2) →
      IsEdgeSupport two opp Y C (swarSCALE : ℝ) ((mkOppAff two c0 c1 w).get opp).toReal := by
  intro opp hopp
  rw [mkOppAff_get two c0 c1 w opp hopp]
  have hpick : checkSwarLe scale yp yn (w.pick opp) = true := by
    cases w with
    | shared p =>
      rw [SupWit.pick]
      rw [checkSupWit] at hchk
      exact hchk
    | perOpp p0 p1 p2 =>
      rw [checkSupWit, Bool.and_eq_true, Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨h0, h1⟩, h2⟩
      match opp with
      | 0 => rw [SupWit.pick]; exact h0
      | 1 => rw [SupWit.pick]; exact h1
      | 2 =>
        rw [SupWit.pick]
        rcases hopp with rfl | hlt
        · rw [cond_true] at h2; exact h2
        · exact absurd hlt (by decide)
  exact mkAffZ_sound two opp hs0 hsmax hY hC_aff hc0 hc1 hpick

private lemma mkC01_sound {scale : Nat} (hs : 0 < scale) {rc : Int × Int} {C0 C1 : ℝ}
    (h0 : (rc.1 : ℝ) = (scale : ℝ) * C0) (h1 : (rc.2 : ℝ) = (scale : ℝ) * C1) :
    ((mkC01 scale rc).1 : ℝ) ≤ (swarSCALE : ℝ) * C0 ∧
    ((mkC01 scale rc).1 : ℝ) + 20 * ((mkC01 scale rc).2 : ℝ) ≤ (swarSCALE : ℝ) * C1 := by
  have hsZ : (0 : Int) < Int.ofNat scale := by
    rw [Int.ofNat_eq_natCast]; exact_mod_cast hs
  have hsR : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hs
  have hd0 := int_ediv_le_real (Int.ofNat swarSCALE * rc.1) (Int.ofNat scale) hsZ
  have hd1 := int_ediv_le_real (Int.ofNat swarSCALE * rc.2) (Int.ofNat scale) hsZ
  set c0 : Int := (Int.ofNat swarSCALE * rc.1) / Int.ofNat scale
  set cN : Int := (Int.ofNat swarSCALE * rc.2) / Int.ofNat scale
  have hd2 := int_ediv_le_real (cN - c0) 20 (by norm_num)
  have hd0' : (c0 : ℝ) ≤ (swarSCALE : ℝ) * C0 := by
    refine hd0.trans_eq ?_
    simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast, h0]
    field_simp [hsR.ne']
  have hd1' : (cN : ℝ) ≤ (swarSCALE : ℝ) * C1 := by
    refine hd1.trans_eq ?_
    simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast, h1]
    field_simp [hsR.ne']
  simp only [Int.cast_sub, Int.cast_ofNat] at hd2
  exact ⟨hd0', by change (c0 : ℝ) + 20 * (((cN - c0) / 20 : Int) : ℝ) ≤ _; linarith⟩

/-! ### 5. Soundness of `checkMarkedSeg` -/

private lemma mkMarkedEnd_pa (two : Bool) (R D T : Nat) :
    (mkMarkedEnd two R D T).pa =
      postAll two true D T (posMassNatFn two D T 0) (posMassNatFn two D T 1)
        (posMassNatFn two D T 2) (posMassNatFn two D T 3) := by
  cases two <;>
    simp only [mkMarkedEnd, posMassNatFn, cond_false, cond_true, Bool.false_eq_true,
      ↓reduceIte, Nat.mul_eq, Nat.sub_eq, nat_div_eq]

private lemma mkMarkedEnd_zv (two : Bool) (R D T : Nat) :
    (mkMarkedEnd two R D T).zv =
      gainVec T (posMassNatFn two D T 0) (posMassNatFn two D T 1)
        (posMassNatFn two D T 2) (posMassNatFn two D T 3) := by
  cases two <;>
    simp only [mkMarkedEnd, posMassNatFn, cond_false, cond_true, Bool.false_eq_true,
      ↓reduceIte, Nat.mul_eq, Nat.sub_eq, nat_div_eq]

private lemma mkMarkedEnd_tx (two : Bool) (R D T : Nat) :
    (mkMarkedEnd two R D T).tx =
      mkTiltTx T (posMassNatFn two D T 0) (posMassNatFn two D T 1)
        (posMassNatFn two D T 2) (posMassNatFn two D T 3) := by
  cases two <;>
    simp only [mkMarkedEnd, posMassNatFn, cond_false, cond_true, Bool.false_eq_true,
      ↓reduceIte, Nat.mul_eq, Nat.sub_eq, nat_div_eq]

private lemma mkMarkedEnd_ty (two : Bool) (R D T : Nat) :
    (mkMarkedEnd two R D T).ty =
      mkTiltTy D T (posMassNatFn two D T 0) (posMassNatFn two D T 1)
        (posMassNatFn two D T 2) (posMassNatFn two D T 3) := by
  cases two <;>
    simp only [mkMarkedEnd, posMassNatFn, cond_false, cond_true, Bool.false_eq_true,
      ↓reduceIte, Nat.mul_eq, Nat.sub_eq, nat_div_eq]

set_option maxHeartbeats 800000 in
private lemma mkTripleY_sound (two : Bool) (R D Ufac : Nat)
    (hD : 0 < D) (hD50 : D % 50 = 0) (hU : 0 < Ufac) (hR : R ≤ 200)
    (T0 T1 : Nat) (hT0 : T0 ≤ if two then 17 * (D / 50) else D)
    (hT1 : T1 ≤ if two then 17 * (D / 50) else D)
    (qs : Fin 2 → ℝ) (i a c : Fin 2)
    (fi gi fa ga pg_ia ev_a od_a : Nat)
    (ffi fgi ffa fga fpg : Fin 32 → Fin 21 → Nat)
    (fev fod : Fin 4 → Fin 21 → Nat)
    (hfi : Packs672 fi ffi) (hgi : Packs672 gi fgi)
    (hfa : Packs672 fa ffa) (hga : Packs672 ga fga)
    (hpg : Packs672 pg_ia fpg) (hev : PacksEven ev_a fev) (hod : PacksEven od_a fod)
    (hfi_le : ∀ r j, ffi r j ≤ Ufac * swarDataUnit)
    (hgi_le : ∀ r j, fgi r j ≤ Ufac * swarDataUnit)
    (hfa_le : ∀ r j, ffa r j ≤ Ufac * swarDataUnit)
    (hga_le : ∀ r j, fga r j ≤ Ufac * swarDataUnit)
    (hpg_le : ∀ r j, fpg r j ≤ D * (Ufac * swarDataUnit))
    (hev_le : ∀ τ j, fev τ j ≤ Ufac * swarDataUnit)
    (hod_le : ∀ τ j, fod τ j ≤ Ufac * swarDataUnit)
    (hfi_r : ∀ r j, (ffi r j : ℝ) = ((Ufac * swarDataUnit : Nat) : ℝ) *
      paperCostTable.eval (arcTau r) (arcBit r) (qs i) ((j.val : ℝ) / 20))
    (hgi_r : ∀ r j, (fgi r j : ℝ) = ((Ufac * swarDataUnit : Nat) : ℝ) *
      paperCostTable.eval (arcTau r) (arcBit r)
        (min (7 / 2) (qs i + ((if i = 0 then T0 else T1 : Nat) : ℝ) / D)) ((j.val : ℝ) / 20))
    (hfa_r : ∀ r j, (ffa r j : ℝ) = ((Ufac * swarDataUnit : Nat) : ℝ) *
      paperCostTable.eval (arcTau r) (arcBit r) (qs a) ((j.val : ℝ) / 20))
    (hga_r : ∀ r j, (fga r j : ℝ) = ((Ufac * swarDataUnit : Nat) : ℝ) *
      paperCostTable.eval (arcTau r) (arcBit r)
        (min (7 / 2) (qs a + ((if a = 0 then T0 else T1 : Nat) : ℝ) / D)) ((j.val : ℝ) / 20))
    (hpg_r : ∀ r j, (fpg r j : ℝ) = (D : ℝ) * ((Ufac * swarDataUnit : Nat) : ℝ) *
      let ti := ((if i = 0 then T0 else T1 : Nat) : ℝ) / D
      let ta := ((if a = 0 then T0 else T1 : Nat) : ℝ) / D
      postVal (posMass two ti (arcPos r)) ti
        (gainVal ti (posMass two ti (arcPos r)) j) 1 ((j.val : ℝ) / 20)
        (fun u => paperCostTable.eval (arcTau r) (arcBit r) (min (7 / 2) (qs a + ta)) u))
    (hev_r : ∀ τ j, (fev τ j : ℝ) = ((Ufac * swarDataUnit : Nat) : ℝ) *
      paperCostTable.eval τ 0 (qs a) ((j.val : ℝ) / 20))
    (hod_r : ∀ τ j, (fod τ j : ℝ) = ((Ufac * swarDataUnit : Nat) : ℝ) *
      paperCostTable.eval τ 1 (qs a) ((j.val : ℝ) / 20)) :
    let Ti := if i = 0 then T0 else T1
    let Tc := if c = 0 then T0 else T1
    let ei := mkMarkedEnd two R D Ti
    let ec := mkMarkedEnd two R D Tc
    let U := Ufac * swarDataUnit
    let Bd := 200 * D
    let scale := 20 * D * (U * Bd)
    let tp := od_a * ei.tx + ev_a * ei.ty
    let tn := ev_a * ei.tx + od_a * ei.ty
    let ts : Fin 2 → ℝ := fun k => ((if k = 0 then T0 else T1 : Nat) : ℝ) / D
    let res := mkTripleY D U Bd ei.b ei.zv fi gi fa ga pg_ia tp tn ec.s
    SignedPacks scale 8 res.1 res.2
      (markedYTripleG (3 / 5) two ((R : ℝ) / 200) ts qs i a c) := by
  intro Ti Tc ei ec U Bd scale tp tn ts res
  have hTi_bd : Ti ≤ if two then 17 * (D / 50) else D := by
    dsimp only [Ti]; by_cases h : i = 0
    · rw [if_pos h]; exact hT0
    · rw [if_neg h]; exact hT1
  have hTc_bd : Tc ≤ if two then 17 * (D / 50) else D := by
    dsimp only [Tc]; by_cases h : c = 0
    · rw [if_pos h]; exact hT0
    · rw [if_neg h]; exact hT1
  have hTiD : Ti ≤ D := by cases two <;> simp at hTi_bd <;> omega
  have hTcD : Tc ≤ D := by cases two <;> simp at hTc_bd <;> omega
  let xi := posMassNatFn two D Ti
  have hxi_le : ∀ pos, xi pos ≤ D - Ti := posMassNatFn_le two D Ti hD50 hTi_bd
  have hzv_eq : ei.zv = gainVec Ti (xi 0) (xi 1) (xi 2) (xi 3) := by
    dsimp only [ei, xi]; exact mkMarkedEnd_zv two R D Ti
  have htx_eq : ei.tx = mkTiltTx Ti (xi 0) (xi 1) (xi 2) (xi 3) := by
    dsimp only [ei, xi]; exact mkMarkedEnd_tx two R D Ti
  have hty_eq : ei.ty = mkTiltTy D Ti (xi 0) (xi 1) (xi 2) (xi 3) := by
    dsimp only [ei, xi]; exact mkMarkedEnd_ty two R D Ti
  have hbi_eq : ei.b = R * Ti := rfl
  have hsc_eq : ec.s = Bd - R * Tc := rfl
  have hbi_le : ei.b ≤ Bd := by rw [hbi_eq]; exact Nat.mul_le_mul hR hTiD
  have hsc_le : ec.s ≤ Bd := by rw [hsc_eq]; exact Nat.sub_le _ _
  have hbc_le : R * Tc ≤ Bd := Nat.mul_le_mul hR hTcD
  have hzv : Packs672 ei.zv (fun r j => gainNat Ti (xi (arcPos r)) j.val) := by
    rw [hzv_eq]; exact gainVec_packs Ti xi
  have htp : Packs672 tp (fun r j =>
      if (arcBit r).val = 0 then 13200 * Ti * xi (arcPos r) * fod (arcTau r) j
      else 13200 * Ti * (D - Ti - xi (arcPos r)) * fev (arcTau r) j) := by
    dsimp [tp]; rw [htx_eq, hty_eq]; exact tilt_mul_packs hev hod D Ti xi
  have htn : Packs672 tn (fun r j =>
      if (arcBit r).val = 0 then 13200 * Ti * xi (arcPos r) * fev (arcTau r) j
      else 13200 * Ti * (D - Ti - xi (arcPos r)) * fod (arcTau r) j) := by
    dsimp [tn]; rw [htx_eq, hty_eq]; exact tilt_mul_packs hod hev D Ti xi
  have hpos_pk :=
    ((hzv.mul_left (U * Bd)).add (hfa.mul_left (20 * D * ei.b))).add
      (((hfi.add hga).mul_left (20 * ec.s * D)).add htp)
  have hneg_pk :=
    ((ones672_packs.mul_left (12 * U * (D * ei.b))).add (hgi.mul_left (20 * ec.s * D))).add
      ((hpg.mul_left (20 * ec.s)).add htn)
  refine ⟨_, _, hpos_pk, hneg_pk, fun r j => ?_, fun r j => ?_, fun r j => ?_⟩
  · have hz := gainNat_le D Ti (xi (arcPos r)) hTiD j
    have t1 : U * Bd * gainNat Ti (xi (arcPos r)) j.val ≤ scale := by
      calc _ ≤ U * Bd * (20 * D) := Nat.mul_le_mul_left _ hz
        _ = scale := by dsimp [scale]; ring
    have t2 : 20 * D * ei.b * ffa r j ≤ scale := by
      calc _ ≤ 20 * D * Bd * U := Nat.mul_le_mul (Nat.mul_le_mul_left _ hbi_le) (hfa_le r j)
        _ = scale := by dsimp [scale]; ring
    have t3 : 20 * ec.s * D * (ffi r j + fga r j) ≤ 2 * scale := by
      calc _ ≤ 20 * Bd * D * (U + U) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsc_le))
              (Nat.add_le_add (hfi_le r j) (hga_le r j))
        _ = 2 * scale := by dsimp [scale]; ring
    have t4 : (if (arcBit r).val = 0 then 13200 * Ti * xi (arcPos r) * fod (arcTau r) j
        else 13200 * Ti * (D - Ti - xi (arcPos r)) * fev (arcTau r) j) ≤ 4 * scale := by
      have hsc4 : 13200 * D * D * U ≤ 4 * scale := by
        have : 4 * scale = 16000 * D * D * U := by dsimp [scale, Bd]; ring
        rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
      split_ifs
      · exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hTiD)
          (le_trans (hxi_le _) (Nat.sub_le _ _))) (hod_le _ _)).trans hsc4
      · exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hTiD)
          (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))) (hev_le _ _)).trans hsc4
    omega
  · have t1 : 12 * U * (D * ei.b) * 1 ≤ scale := by
      calc _ ≤ 20 * U * (D * Bd) * 1 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num))
              (Nat.mul_le_mul_left _ hbi_le))
        _ = scale := by dsimp [scale]; ring
    have t2 : 20 * ec.s * D * fgi r j ≤ scale := by
      calc _ ≤ 20 * Bd * D * U :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsc_le)) (hgi_le r j)
        _ = scale := by dsimp [scale]; ring
    have t3 : 20 * ec.s * fpg r j ≤ scale := by
      calc _ ≤ 20 * Bd * (D * U) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hsc_le) (hpg_le r j)
        _ = scale := by dsimp [scale]; ring
    have t4 : (if (arcBit r).val = 0 then 13200 * Ti * xi (arcPos r) * fev (arcTau r) j
        else 13200 * Ti * (D - Ti - xi (arcPos r)) * fod (arcTau r) j) ≤ 4 * scale := by
      have hsc4 : 13200 * D * D * U ≤ 4 * scale := by
        have : 4 * scale = 16000 * D * D * U := by dsimp [scale, Bd]; ring
        rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
      split_ifs
      · exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hTiD)
          (le_trans (hxi_le _) (Nat.sub_le _ _))) (hev_le _ _)).trans hsc4
      · exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hTiD)
          (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))) (hod_le _ _)).trans hsc4
    omega
  · have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    have hxiR : (xi (arcPos r) : ℝ) / (D : ℝ) =
        posMass two ((Ti : ℝ) / (D : ℝ)) (arcPos r) :=
      posMassNatFn_real two D Ti hD hD50 hTi_bd (arcPos r)
    have hzvR := gainNat_real D Ti (xi (arcPos r)) hD j
    rw [hxiR] at hzvR
    have hzvR' : (gainNat Ti (xi (arcPos r)) j.val : ℝ) =
        20 * (D : ℝ) * gainVal ((Ti : ℝ) / D) (posMass two ((Ti : ℝ) / D) (arcPos r)) j := by
      rw [← hzvR]; field_simp [hDR]
    have hxiR' : (xi (arcPos r) : ℝ) = (D : ℝ) * posMass two ((Ti : ℝ) / D) (arcPos r) := by
      rw [← hxiR]; field_simp [hDR]
    have htilt :
        ((if (arcBit r).val = 0 then 13200 * Ti * xi (arcPos r) * fod (arcTau r) j
          else 13200 * Ti * (D - Ti - xi (arcPos r)) * fev (arcTau r) j : Nat) : ℝ) -
        ((if (arcBit r).val = 0 then 13200 * Ti * xi (arcPos r) * fev (arcTau r) j
          else 13200 * Ti * (D - Ti - xi (arcPos r)) * fod (arcTau r) j : Nat) : ℝ) =
        (scale : ℝ) * ((33 / 10 : ℝ) * ((Ti : ℝ) / D) *
          (posMass two ((Ti : ℝ) / D) (arcPos r) - (1 - (Ti : ℝ) / D) * ((arcBit r).val : ℝ)) *
          (paperCostTable.eval (arcTau r) 1 (qs a) ((j.val : ℝ) / 20) -
           paperCostTable.eval (arcTau r) 0 (qs a) ((j.val : ℝ) / 20))) := by
      have hbit : (arcBit r).val = 0 ∨ (arcBit r).val = 1 := by
        have := (arcBit r).isLt; omega
      rcases hbit with hb | hb
      · simp only [hb, ↓reduceIte, Nat.cast_zero, mul_zero, sub_zero, Nat.cast_mul, Nat.cast_ofNat]
        rw [hod_r, hev_r, hxiR']
        simp only [scale, Bd, U, Nat.cast_mul, Nat.cast_ofNat]
        field_simp [hDR]; ring
      · simp only [hb, one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_sub (hxi_le (arcPos r)), Nat.cast_sub hTiD]
        rw [hod_r, hev_r, hxiR']
        simp only [scale, Bd, U, Nat.cast_mul, Nat.cast_ofNat]
        field_simp [hDR]; ring
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add]
    have h1 : ((U * Bd * gainNat Ti (xi (arcPos r)) j.val : Nat) : ℝ) =
        (scale : ℝ) * gainVal ((Ti : ℝ) / D) (posMass two ((Ti : ℝ) / D) (arcPos r)) j := by
      simp only [Nat.cast_mul, hzvR', scale, Nat.cast_ofNat]; ring
    have h2 : ((20 * D * ei.b * ffa r j : Nat) : ℝ) =
        (scale : ℝ) * (((R : ℝ) / 200) * ((Ti : ℝ) / D) *
          paperCostTable.eval (arcTau r) (arcBit r) (qs a) ((j.val : ℝ) / 20)) := by
      simp only [hbi_eq, Nat.cast_mul, Nat.cast_ofNat, hfa_r, scale, Bd, U]
      field_simp [hDR]
    have h3 : ((20 * ec.s * D * (ffi r j + fga r j) : Nat) : ℝ) -
        ((20 * ec.s * D * fgi r j : Nat) : ℝ) -
        ((20 * ec.s * fpg r j : Nat) : ℝ) =
        -(scale : ℝ) * ((1 - ((R : ℝ) / 200) * ((Tc : ℝ) / D)) *
          ((paperCostTable.eval (arcTau r) (arcBit r) (min (7 / 2) (qs i + (Ti : ℝ) / D)) ((j.val : ℝ) / 20) -
            paperCostTable.eval (arcTau r) (arcBit r) (qs i) ((j.val : ℝ) / 20)) +
           (postVal (posMass two ((Ti : ℝ) / D) (arcPos r)) ((Ti : ℝ) / D)
              (gainVal ((Ti : ℝ) / D) (posMass two ((Ti : ℝ) / D) (arcPos r)) j) 1 ((j.val : ℝ) / 20)
              (fun u => paperCostTable.eval (arcTau r) (arcBit r) (min (7 / 2) (qs a + ts a)) u) -
            paperCostTable.eval (arcTau r) (arcBit r) (min (7 / 2) (qs a + ts a)) ((j.val : ℝ) / 20)))) := by
      rw [hsc_eq]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hbc_le, Nat.cast_ofNat]
      simp only [hfi_r, hga_r, hgi_r, hpg_r, scale, Bd, U, ts, Ti, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDR]; try ring
    have h4 : ((12 * U * (D * ei.b) * 1 : Nat) : ℝ) =
        (scale : ℝ) * ((3 / 5 : ℝ) * (((R : ℝ) / 200) * ((Ti : ℝ) / D))) := by
      simp only [hbi_eq, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, scale, Bd, U]
      field_simp [hDR]; ring
    unfold markedYTripleG
    dsimp only [ts, Ti, Tc] at h1 h2 h3 h4 htilt ⊢
    conv_rhs => rw [mul_add, mul_sub, mul_add, mul_sub]
    rw [neg_mul] at h3
    linarith only [h1, h2, h3, h4, htilt]

private lemma mkTripleC_sound (R D Ufac : Nat) (hD : 0 < D) (hR : R ≤ 200)
    (T0 T1 : Nat) (hT0 : T0 ≤ D) (hT1 : T1 ≤ D)
    (qs : Fin 2 → ℝ) (i a c : Fin 2) (ai api aa apa : Nat)
    (hai : (ai : ℝ) = ((Ufac * swarDataUnit : Nat) : ℝ) * paperCostTable.evalBaseline (qs i))
    (hapi : (api : ℝ) = ((Ufac * swarDataUnit : Nat) : ℝ) *
      paperCostTable.evalBaseline (min (7 / 2) (qs i + ((if i = 0 then T0 else T1 : Nat) : ℝ) / D)))
    (haa : (aa : ℝ) = ((Ufac * swarDataUnit : Nat) : ℝ) * paperCostTable.evalBaseline (qs a))
    (hapa : (apa : ℝ) = ((Ufac * swarDataUnit : Nat) : ℝ) *
      paperCostTable.evalBaseline (min (7 / 2) (qs a + ((if a = 0 then T0 else T1 : Nat) : ℝ) / D))) :
    let Ti := if i = 0 then T0 else T1
    let Tc := if c = 0 then T0 else T1
    let Bd := 200 * D
    let scale := 20 * D * (Ufac * swarDataUnit * Bd)
    let ts : Fin 2 → ℝ := fun k => ((if k = 0 then T0 else T1 : Nat) : ℝ) / D
    let rc := mkTripleC D Ti (R * Ti) ai api aa apa (Bd - R * Tc)
    (rc.1 : ℝ) = (scale : ℝ) * markedCTriple ((R : ℝ) / 200) ts qs i a c 0 ∧
    (rc.2 : ℝ) = (scale : ℝ) * markedCTriple ((R : ℝ) / 200) ts qs i a c 1 := by
  intro Ti Tc Bd scale ts rc
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hTcD : Tc ≤ D := by dsimp [Tc]; split_ifs <;> assumption
  have hbc : R * Tc ≤ Bd := Nat.mul_le_mul hR hTcD
  constructor
  · simp only [rc, mkTripleC, markedCTriple, Int.ofNat_eq_natCast, Int.cast_natCast]
    simp only [Nat.mul_eq, Nat.cast_mul, Nat.cast_sub hbc, Nat.cast_ofNat]
    simp only [hapa, scale, Bd, ts, Ti, Tc, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hDR]; try ring
  · simp only [rc, mkTripleC, markedCTriple, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_sub,
      Int.cast_natCast, Nat.mul_eq, Nat.cast_mul, Nat.cast_sub hbc, Nat.cast_ofNat]
    simp only [hai, hapi, haa, scale, Bd, ts, Ti, Tc, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hDR]; try ring

def MarkedEdgeOut.getD (o : MarkedEdgeOut) : Fin 4 → OppAff
  | 0 => o.d0
  | 1 => o.d1
  | 2 => o.d2
  | 3 => o.d3

def MarkedEdgeValid (γ : ℝ) (two : Bool) (R D T0 T1 qMul : Nat) (o : MarkedEdgeOut) : Prop :=
  let qd : ℝ := 1000 * (qMul : ℝ)
  let ts : Fin 2 → ℝ := fun k => ((if k = 0 then T0 else T1 : Nat) : ℝ) / D
  let qs : Fin 2 → ℝ := fun k => ((if k = 0 then o.qn0 else o.qn1 : Nat) : ℝ) / qd
  (o.l0 : ℝ) / swarCOORD ≤ 20 * (1 - Real.exp (-(qs 0))) ∧
  20 * min 1 (qs 0) ≤ (o.u0 : ℝ) / swarCOORD ∧
  (o.l1 : ℝ) / swarCOORD ≤ 20 * (1 - Real.exp (-(qs 1))) ∧
  20 * min 1 (qs 1) ≤ (o.u1 : ℝ) / swarCOORD ∧
  ∀ (m : Fin 4) (opp : Fin 3), (two = true ∨ opp.val < 2) →
    IsEdgeSupport two opp (markedYMG γ two ((R : ℝ) / 200) ts qs m)
      (markedCM ((R : ℝ) / 200) ts qs m) (swarSCALE : ℝ) ((o.getD m).get opp).toReal

lemma sum_triples_fin2 (f : Fin 2 → Fin 2 → Fin 2 → ℝ) :
    (∑ i : Fin 2, ∑ a : Fin 2, ∑ c : Fin 2, if i.val + a.val + c.val = 0 then f i a c else 0) =
      f 0 0 0 ∧
    (∑ i : Fin 2, ∑ a : Fin 2, ∑ c : Fin 2, if i.val + a.val + c.val = 1 then f i a c else 0) =
      f 0 0 1 + (f 0 1 0 + f 1 0 0) ∧
    (∑ i : Fin 2, ∑ a : Fin 2, ∑ c : Fin 2, if i.val + a.val + c.val = 2 then f i a c else 0) =
      f 0 1 1 + (f 1 0 1 + f 1 1 0) ∧
    (∑ i : Fin 2, ∑ a : Fin 2, ∑ c : Fin 2, if i.val + a.val + c.val = 3 then f i a c else 0) =
      f 1 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]; norm_num; try ring)

set_option maxHeartbeats 800000 in
lemma evalMarkedEdge_sound (two : Bool) (R D T0 T1 qMul : Nat)
    (hD : 0 < D) (hD50 : D % 50 = 0) (hqm : 0 < qMul)
    (hqdD : (1000 * qMul) % D = 0)
    (hT0 : T0 ≤ if two then 17 * (D / 50) else D)
    (hT1 : T1 ≤ if two then 17 * (D / 50) else D)
    (hR : R ≤ 200) (ed : MarkedEdge)
    (hok : (evalMarkedEdge two D qMul (T0 * (1000 * qMul / D)) (T1 * (1000 * qMul / D))
      (mkMarkedEnd two R D T0) (mkMarkedEnd two R D T1) ed).1 = true) :
    MarkedEdgeValid (3 / 5) two R D T0 T1 qMul
      (evalMarkedEdge two D qMul (T0 * (1000 * qMul / D)) (T1 * (1000 * qMul / D))
        (mkMarkedEnd two R D T0) (mkMarkedEnd two R D T1) ed).2 := by
  set tq0 := T0 * (1000 * qMul / D)
  set tq1 := T1 * (1000 * qMul / D)
  set e0 := mkMarkedEnd two R D T0
  set e1 := mkMarkedEnd two R D T1
  set Ufac := ed.Ufac
  set U := Ufac * swarDataUnit
  set Bd := 200 * D
  set scale := 20 * D * (U * Bd)
  set qd := 1000 * qMul
  unfold evalMarkedEdge at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, Nat.mul_eq, Nat.add_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hU1, hsmax⟩, hkq0⟩, hkq1⟩, hkp0⟩, hkp1⟩, ⟨⟨⟨hy0, hy1⟩, hy2⟩, hy3⟩⟩
  have hU : 0 < Ufac := nat_ble_true hU1
  have hsle : scale ≤ swarMaxScale := nat_ble_true hsmax
  have hs0 : 0 < scale := by
    dsimp [scale, U, Bd, swarDataUnit]; positivity
  have hDB : D * swarDataUnit < swarB := by
    have h1 : D * swarDataUnit ≤ scale := by
      have : 1 ≤ Ufac := hU
      have : 1 ≤ Bd := by dsimp [Bd]; omega
      calc D * swarDataUnit ≤ D * (Ufac * swarDataUnit) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hU)
        _ ≤ (20 * D) * (U * Bd) :=
            Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_right _ (by dsimp [Bd]; omega))
    have h2 : swarMaxScale < swarB := by rw [swarMaxScale_eq, swarB_eq]; norm_num
    exact lt_of_le_of_lt (h1.trans hsle) h2
  have hT0D : T0 ≤ D := by cases two <;> simp at hT0 <;> omega
  have hT1D : T1 ≤ D := by cases two <;> simp at hT1 <;> omega
  have hqd_pos : 0 < qd := by dsimp [qd]; positivity
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hqmR : (qMul : ℝ) ≠ 0 := by exact_mod_cast hqm.ne'
  have hqd_eq : (qd : ℝ) = 1000 * (qMul : ℝ) := by simp [qd]
  have htq_eq : ∀ T : Nat, ((T * (1000 * qMul / D) : Nat) : ℝ) / (1000 * (qMul : ℝ)) =
      (T : ℝ) / (D : ℝ) := by
    intro T
    have hdiv : D * (1000 * qMul / D) = 1000 * qMul := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hqdD)
    have hdivR : (D : ℝ) * ((1000 * qMul / D : Nat) : ℝ) = 1000 * (qMul : ℝ) := by
      exact_mod_cast hdiv
    rw [Nat.cast_mul, ← hdivR]
    have hqf : ((1000 * qMul / D : Nat) : ℝ) ≠ 0 := by
      have : 0 < 1000 * qMul / D := by
        by_contra h0; push_neg at h0
        have : 1000 * qMul / D = 0 := Nat.eq_zero_of_le_zero h0
        rw [this, mul_zero] at hdiv; omega
      exact_mod_cast this.ne'
    field_simp [hDR, hqf]
  let qs : Fin 2 → ℝ := fun k => ((if k = 0 then ed.qn0 else ed.qn1 : Nat) : ℝ) / (1000 * (qMul : ℝ))
  let ts : Fin 2 → ℝ := fun k => ((if k = 0 then T0 else T1 : Nat) : ℝ) / D
  have hqt0 : ((ed.qn0 + T0 * (1000 * qMul / D) : Nat) : ℝ) / (1000 * (qMul : ℝ)) =
      qs 0 + (T0 : ℝ) / D := by
    dsimp only [qs]; rw [Nat.cast_add, add_div, htq_eq T0]; try simp only [↓reduceIte]
  have hqt1 : ((ed.qn1 + T1 * (1000 * qMul / D) : Nat) : ℝ) / (1000 * (qMul : ℝ)) =
      qs 1 + (T1 : ℝ) / D := by
    dsimp only [qs]; rw [Nat.cast_add, add_div, htq_eq T1]; try simp only [one_ne_zero, ↓reduceIte]
  obtain ⟨hmq0, _, _, _⟩ := checkKnotWit_sound hqm hU hkq0
  obtain ⟨hmq1, _, _, _⟩ := checkKnotWit_sound hqm hU hkq1
  have hwq0 := isInterpWit_of_knot hqm hU hkq0
  have hwq1 := isInterpWit_of_knot hqm hU hkq1
  have hwp0 : IsInterpWit Ufac ed.mp0 ed.wp00 ed.wp01 (min (7 / 2) (qs 0 + (T0 : ℝ) / D)) := by
    have h := isInterpWit_of_post hqm hU hkp0; rwa [hqt0] at h
  have hwp1 : IsInterpWit Ufac ed.mp1 ed.wp10 ed.wp11 (min (7 / 2) (qs 1 + (T1 : ℝ) / D)) := by
    have h := isInterpWit_of_post hqm hU hkp1; rwa [hqt1] at h
  obtain ⟨ff0, hf0, hf0_le, hf0_r⟩ := hwq0.costFull
  obtain ⟨ff1, hf1, hf1_le, hf1_r⟩ := hwq1.costFull
  obtain ⟨fg0, hg0, hg0_le, hg0_r⟩ := hwp0.costFull
  obtain ⟨fg1, hg1, hg1_le, hg1_r⟩ := hwp1.costFull
  obtain ⟨fe0, fo0, he0, ho0, he0_le, ho0_le, he0_r, ho0_r⟩ := hwq0.costEvenOdd hmq0
  obtain ⟨fe1, fo1, he1, ho1, he1_le, ho1_le, he1_r, ho1_r⟩ := hwq1.costEvenOdd hmq1
  set a0 := mix2 ed.wq00 ed.wq01 (baseNum ed.mq0) (baseNum (ed.mq0 + 1))
  set a1 := mix2 ed.wq10 ed.wq11 (baseNum ed.mq1) (baseNum (ed.mq1 + 1))
  set ap0 := mix2 ed.wp00 ed.wp01 (baseNum ed.mp0) (baseNum (ed.mp0 + 1))
  set ap1 := mix2 ed.wp10 ed.wp11 (baseNum ed.mp1) (baseNum (ed.mp1 + 1))
  have ha0 : (a0 : ℝ) = _ := hwq0.baseNum
  have ha1 : (a1 : ℝ) = _ := hwq1.baseNum
  have hap0 : (ap0 : ℝ) = _ := hwp0.baseNum
  have hap1 : (ap1 : ℝ) = _ := hwp1.baseNum
  obtain ⟨fp00, hp00, hp00_le, hp00_r⟩ := hwp0.post hU two true D T0 hD hD50 hT0 hDB
  obtain ⟨fp01, hp01, hp01_le, hp01_r⟩ := hwp1.post hU two true D T0 hD hD50 hT0 hDB
  obtain ⟨fp10, hp10, hp10_le, hp10_r⟩ := hwp0.post hU two true D T1 hD hD50 hT1 hDB
  obtain ⟨fp11, hp11, hp11_le, hp11_r⟩ := hwp1.post hU two true D T1 hD hD50 hT1 hDB
  have hpa0 : e0.pa = postAll two true D T0 (posMassNatFn two D T0 0) (posMassNatFn two D T0 1)
      (posMassNatFn two D T0 2) (posMassNatFn two D T0 3) := by
    dsimp only [e0]; exact mkMarkedEnd_pa two R D T0
  have hpa1 : e1.pa = postAll two true D T1 (posMassNatFn two D T1 0) (posMassNatFn two D T1 1)
      (posMassNatFn two D T1 2) (posMassNatFn two D T1 3) := by
    dsimp only [e1]; exact mkMarkedEnd_pa two R D T1
  rw [← hpa0] at hp00 hp01
  rw [← hpa1] at hp10 hp11
  -- Build the 8 SignedPacks for (i, a, c)
  have hT000 := mkTripleY_sound two R D Ufac hD hD50 hU hR T0 T1 hT0 hT1 qs 0 0 0
    _ _ _ _ _ _ _ ff0 fg0 ff0 fg0 fp00 fe0 fo0 hf0 hg0 hf0 hg0 hp00 he0 ho0
    hf0_le hg0_le hf0_le hg0_le hp00_le he0_le ho0_le
    hf0_r (by simpa using hg0_r) hf0_r (by simpa using hg0_r) (by simpa using hp00_r) he0_r ho0_r
  have hT001 := mkTripleY_sound two R D Ufac hD hD50 hU hR T0 T1 hT0 hT1 qs 0 0 1
    _ _ _ _ _ _ _ ff0 fg0 ff0 fg0 fp00 fe0 fo0 hf0 hg0 hf0 hg0 hp00 he0 ho0
    hf0_le hg0_le hf0_le hg0_le hp00_le he0_le ho0_le
    hf0_r (by simpa using hg0_r) hf0_r (by simpa using hg0_r) (by simpa using hp00_r) he0_r ho0_r
  have hT010 := mkTripleY_sound two R D Ufac hD hD50 hU hR T0 T1 hT0 hT1 qs 0 1 0
    _ _ _ _ _ _ _ ff0 fg0 ff1 fg1 fp01 fe1 fo1 hf0 hg0 hf1 hg1 hp01 he1 ho1
    hf0_le hg0_le hf1_le hg1_le hp01_le he1_le ho1_le
    hf0_r (by simpa using hg0_r) hf1_r (by simpa using hg1_r) (by simpa using hp01_r) he1_r ho1_r
  have hT100 := mkTripleY_sound two R D Ufac hD hD50 hU hR T0 T1 hT0 hT1 qs 1 0 0
    _ _ _ _ _ _ _ ff1 fg1 ff0 fg0 fp10 fe0 fo0 hf1 hg1 hf0 hg0 hp10 he0 ho0
    hf1_le hg1_le hf0_le hg0_le hp10_le he0_le ho0_le
    hf1_r (by simpa using hg1_r) hf0_r (by simpa using hg0_r) (by simpa using hp10_r) he0_r ho0_r
  have hT011 := mkTripleY_sound two R D Ufac hD hD50 hU hR T0 T1 hT0 hT1 qs 0 1 1
    _ _ _ _ _ _ _ ff0 fg0 ff1 fg1 fp01 fe1 fo1 hf0 hg0 hf1 hg1 hp01 he1 ho1
    hf0_le hg0_le hf1_le hg1_le hp01_le he1_le ho1_le
    hf0_r (by simpa using hg0_r) hf1_r (by simpa using hg1_r) (by simpa using hp01_r) he1_r ho1_r
  have hT101 := mkTripleY_sound two R D Ufac hD hD50 hU hR T0 T1 hT0 hT1 qs 1 0 1
    _ _ _ _ _ _ _ ff1 fg1 ff0 fg0 fp10 fe0 fo0 hf1 hg1 hf0 hg0 hp10 he0 ho0
    hf1_le hg1_le hf0_le hg0_le hp10_le he0_le ho0_le
    hf1_r (by simpa using hg1_r) hf0_r (by simpa using hg0_r) (by simpa using hp10_r) he0_r ho0_r
  have hT110 := mkTripleY_sound two R D Ufac hD hD50 hU hR T0 T1 hT0 hT1 qs 1 1 0
    _ _ _ _ _ _ _ ff1 fg1 ff1 fg1 fp11 fe1 fo1 hf1 hg1 hf1 hg1 hp11 he1 ho1
    hf1_le hg1_le hf1_le hg1_le hp11_le he1_le ho1_le
    hf1_r (by simpa using hg1_r) hf1_r (by simpa using hg1_r) (by simpa using hp11_r) he1_r ho1_r
  have hT111 := mkTripleY_sound two R D Ufac hD hD50 hU hR T0 T1 hT0 hT1 qs 1 1 1
    _ _ _ _ _ _ _ ff1 fg1 ff1 fg1 fp11 fe1 fo1 hf1 hg1 hf1 hg1 hp11 he1 ho1
    hf1_le hg1_le hf1_le hg1_le hp11_le he1_le ho1_le
    hf1_r (by simpa using hg1_r) hf1_r (by simpa using hg1_r) (by simpa using hp11_r) he1_r ho1_r
  -- Build the 8 C triples
  have hC000 := mkTripleC_sound R D Ufac hD hR T0 T1 hT0D hT1D qs 0 0 0 a0 ap0 a0 ap0 ha0 (by simpa using hap0) ha0 (by simpa using hap0)
  have hC001 := mkTripleC_sound R D Ufac hD hR T0 T1 hT0D hT1D qs 0 0 1 a0 ap0 a0 ap0 ha0 (by simpa using hap0) ha0 (by simpa using hap0)
  have hC010 := mkTripleC_sound R D Ufac hD hR T0 T1 hT0D hT1D qs 0 1 0 a0 ap0 a1 ap1 ha0 (by simpa using hap0) ha1 (by simpa using hap1)
  have hC100 := mkTripleC_sound R D Ufac hD hR T0 T1 hT0D hT1D qs 1 0 0 a1 ap1 a0 ap0 ha1 (by simpa using hap1) ha0 (by simpa using hap0)
  have hC011 := mkTripleC_sound R D Ufac hD hR T0 T1 hT0D hT1D qs 0 1 1 a0 ap0 a1 ap1 ha0 (by simpa using hap0) ha1 (by simpa using hap1)
  have hC101 := mkTripleC_sound R D Ufac hD hR T0 T1 hT0D hT1D qs 1 0 1 a1 ap1 a0 ap0 ha1 (by simpa using hap1) ha0 (by simpa using hap0)
  have hC110 := mkTripleC_sound R D Ufac hD hR T0 T1 hT0D hT1D qs 1 1 0 a1 ap1 a1 ap1 ha1 (by simpa using hap1) ha1 (by simpa using hap1)
  have hC111 := mkTripleC_sound R D Ufac hD hR T0 T1 hT0D hT1D qs 1 1 1 a1 ap1 a1 ap1 ha1 (by simpa using hap1) ha1 (by simpa using hap1)
  have hmb0 := meanBounds_sound ed.qn0 qd hqd_pos
  have hmb1 := meanBounds_sound ed.qn1 qd hqd_pos
  rw [hqd_eq] at hmb0 hmb1
  refine ⟨hmb0.1, hmb0.2, hmb1.1, hmb1.2, fun m => ?_⟩
  have hsumC0 := sum_triples_fin2 (fun i a c => markedCTriple ((R : ℝ) / 200) ts qs i a c 0)
  have hsumC1 := sum_triples_fin2 (fun i a c => markedCTriple ((R : ℝ) / 200) ts qs i a c 1)
  fin_cases m
  · have hsp := (hT000.mono (by norm_num : 8 ≤ 24)).congr fun r j =>
      (sum_triples_fin2 (fun i a c => markedYTripleG (3 / 5) two ((R : ℝ) / 200) ts qs i a c r j)).1.symm
    have hc := mkC01_sound hs0
      (rc := mkTripleC D e0.T e0.b a0 ap0 a0 ap0 e0.s)
      (C0 := markedCM ((R : ℝ) / 200) ts qs 0 0)
      (C1 := markedCM ((R : ℝ) / 200) ts qs 0 1)
      (by simp only [markedCM, Fin.val_zero, hsumC0.1]; exact hC000.1)
      (by simp only [markedCM, Fin.val_zero, hsumC1.1]; exact hC000.2)
    exact checkSupWit_sound two hs0 hsle hsp (markedCM_affine _ _ _ 0) hc.1 hc.2 hy0
  · have hsp := (hT001.add (hT010.add hT100)).congr fun r j =>
      (sum_triples_fin2 (fun i a c => markedYTripleG (3 / 5) two ((R : ℝ) / 200) ts qs i a c r j)).2.1.symm
    have hc := mkC01_sound hs0
      (rc := addIntPair (mkTripleC D e0.T e0.b a0 ap0 a0 ap0 e1.s)
        (addIntPair (mkTripleC D e0.T e0.b a0 ap0 a1 ap1 e0.s)
          (mkTripleC D e1.T e1.b a1 ap1 a0 ap0 e0.s)))
      (C0 := markedCM ((R : ℝ) / 200) ts qs 1 0)
      (C1 := markedCM ((R : ℝ) / 200) ts qs 1 1)
      (by simp only [addIntPair, Int.cast_add, markedCM, Fin.val_one, hsumC0.2.1, mul_add]
          have k1 : ((mkTripleC D e0.T e0.b a0 ap0 a0 ap0 e1.s).1 : ℝ) = _ := hC001.1
          have k2 : ((mkTripleC D e0.T e0.b a0 ap0 a1 ap1 e0.s).1 : ℝ) = _ := hC010.1
          have k3 : ((mkTripleC D e1.T e1.b a1 ap1 a0 ap0 e0.s).1 : ℝ) = _ := hC100.1
          rw [k1, k2, k3]; try rfl)
      (by simp only [addIntPair, Int.cast_add, markedCM, Fin.val_one, hsumC1.2.1, mul_add]
          have k1 : ((mkTripleC D e0.T e0.b a0 ap0 a0 ap0 e1.s).2 : ℝ) = _ := hC001.2
          have k2 : ((mkTripleC D e0.T e0.b a0 ap0 a1 ap1 e0.s).2 : ℝ) = _ := hC010.2
          have k3 : ((mkTripleC D e1.T e1.b a1 ap1 a0 ap0 e0.s).2 : ℝ) = _ := hC100.2
          rw [k1, k2, k3]; try rfl)
    exact checkSupWit_sound two hs0 hsle hsp (markedCM_affine _ _ _ 1) hc.1 hc.2 hy1
  · have hsp := (hT011.add (hT101.add hT110)).congr fun r j =>
      (sum_triples_fin2 (fun i a c => markedYTripleG (3 / 5) two ((R : ℝ) / 200) ts qs i a c r j)).2.2.1.symm
    have hc := mkC01_sound hs0
      (rc := addIntPair (mkTripleC D e0.T e0.b a0 ap0 a1 ap1 e1.s)
        (addIntPair (mkTripleC D e1.T e1.b a1 ap1 a0 ap0 e1.s)
          (mkTripleC D e1.T e1.b a1 ap1 a1 ap1 e0.s)))
      (C0 := markedCM ((R : ℝ) / 200) ts qs 2 0)
      (C1 := markedCM ((R : ℝ) / 200) ts qs 2 1)
      (by simp only [addIntPair, Int.cast_add, markedCM, Fin.val_two, hsumC0.2.2.1, mul_add]
          have k1 : ((mkTripleC D e0.T e0.b a0 ap0 a1 ap1 e1.s).1 : ℝ) = _ := hC011.1
          have k2 : ((mkTripleC D e1.T e1.b a1 ap1 a0 ap0 e1.s).1 : ℝ) = _ := hC101.1
          have k3 : ((mkTripleC D e1.T e1.b a1 ap1 a1 ap1 e0.s).1 : ℝ) = _ := hC110.1
          rw [k1, k2, k3]; try rfl)
      (by simp only [addIntPair, Int.cast_add, markedCM, Fin.val_two, hsumC1.2.2.1, mul_add]
          have k1 : ((mkTripleC D e0.T e0.b a0 ap0 a1 ap1 e1.s).2 : ℝ) = _ := hC011.2
          have k2 : ((mkTripleC D e1.T e1.b a1 ap1 a0 ap0 e1.s).2 : ℝ) = _ := hC101.2
          have k3 : ((mkTripleC D e1.T e1.b a1 ap1 a1 ap1 e0.s).2 : ℝ) = _ := hC110.2
          rw [k1, k2, k3]; try rfl)
    exact checkSupWit_sound two hs0 hsle hsp (markedCM_affine _ _ _ 2) hc.1 hc.2 hy2
  · have hsp := (hT111.mono (by norm_num : 8 ≤ 24)).congr fun r j =>
      (sum_triples_fin2 (fun i a c => markedYTripleG (3 / 5) two ((R : ℝ) / 200) ts qs i a c r j)).2.2.2.symm
    have hc := mkC01_sound hs0
      (rc := mkTripleC D e1.T e1.b a1 ap1 a1 ap1 e1.s)
      (C0 := markedCM ((R : ℝ) / 200) ts qs 3 0)
      (C1 := markedCM ((R : ℝ) / 200) ts qs 3 1)
      (by simp only [markedCM, show (3 : Fin 4).val = 3 from rfl, hsumC0.2.2.2]; exact hC111.1)
      (by simp only [markedCM, show (3 : Fin 4).val = 3 from rfl, hsumC1.2.2.2]; exact hC111.2)
    exact checkSupWit_sound two hs0 hsle hsp (markedCM_affine _ _ _ 3) hc.1 hc.2 hy3

set_option maxHeartbeats 800000 in
private lemma checkMarkedCellOpp_sound (L R : MarkedEdgeOut) (opp : Fin 3)
    (h : checkMarkedCellOpp L R (fun o => o.get opp) = true) :
    let d : Fin 2 → Fin 4 → AffBound := fun s m =>
      (((if s = 0 then L else R).getD m).get opp).toReal
    let l : Fin 2 → Fin 2 → ℝ := fun s e =>
      ((if e = 0 then (if s = 0 then L else R).l0 else (if s = 0 then L else R).l1 : Nat) : ℝ) /
        swarCOORD
    let u : Fin 2 → Fin 2 → ℝ := fun s e =>
      ((if e = 0 then (if s = 0 then L else R).u0 else (if s = 0 then L else R).u1 : Nat) : ℝ) /
        swarCOORD
    ∀ (kp : Fin 5) (jp : Fin 3),
      0 ≤ ∑ s : Fin 2, ∑ r : Fin 2, ∑ m : Fin 4, ∑ e : Fin 2,
        if m.val + e.val = kp.val ∧ s.val + r.val = jp.val then
          (d s m).eval (l r e) (u r e)
        else 0 := by
  intro d l u kp jp
  simp only [checkMarkedCellOpp, checkBern5, checkBern5Cross, Bool.and_eq_true,
    intNonneg_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h03⟩, h04⟩, ⟨⟨⟨⟨h10, h11⟩, h12⟩, h13⟩, h14⟩⟩,
    ⟨⟨⟨⟨h20, h21⟩, h22⟩, h23⟩, h24⟩⟩
  have hCR : (0 : ℝ) < (swarCOORD : ℝ) := swarCOORD_pos
  have hpos : ∀ z : Int, 0 ≤ z → (0 : ℝ) ≤ (z : ℝ) := fun z hz => by exact_mod_cast hz
  apply le_of_mul_le_mul_left _ hCR
  rw [mul_zero]
  fin_cases jp <;> fin_cases kp <;>
    simp only [Fin.sum_univ_two, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.isValue, d, l, u, MarkedEdgeOut.getD] <;>
    norm_num <;>
    try simp only [mul_add]
  · simpa [evalAffZ_real] using hpos _ h00
  · have := hpos _ h01; simp only [Int.cast_add, evalAffZ_real] at this; linarith
  · have := hpos _ h02; simp only [Int.cast_add, evalAffZ_real] at this; linarith
  · have := hpos _ h03; simp only [Int.cast_add, evalAffZ_real] at this; linarith
  · simpa [evalAffZ_real] using hpos _ h04
  · have := hpos _ h10; simp only [Int.cast_add, evalAffZ_real] at this; linarith
  · have := hpos _ h11; simp only [Int.cast_add, evalAffZ_real] at this; linarith
  · have := hpos _ h12; simp only [Int.cast_add, evalAffZ_real] at this; linarith
  · have := hpos _ h13; simp only [Int.cast_add, evalAffZ_real] at this; linarith
  · have := hpos _ h14; simp only [Int.cast_add, evalAffZ_real] at this; linarith
  · simpa [evalAffZ_real] using hpos _ h20
  · have := hpos _ h21; simp only [Int.cast_add, evalAffZ_real] at this; linarith
  · have := hpos _ h22; simp only [Int.cast_add, evalAffZ_real] at this; linarith
  · have := hpos _ h23; simp only [Int.cast_add, evalAffZ_real] at this; linarith
  · simpa [evalAffZ_real] using hpos _ h24

lemma checkMarkedCell_sound {γ : ℝ} (two : Bool) (R D T0 T1 qMul m0 m1 : Nat)
    (hD : 0 < D) (hD50 : D % 50 = 0) (hqm : 0 < qMul)
    (hqdD : (1000 * qMul) % D = 0)
    (hTle : T0 ≤ T1) (hT1 : T1 ≤ if two then 17 * (D / 50) else D)
    (hRT1 : R * T1 ≤ 200 * D)
    (L Ro : MarkedEdgeOut)
    (hL : MarkedEdgeValid γ two R D T0 T1 qMul L)
    (hR : MarkedEdgeValid γ two R D T0 T1 qMul Ro)
    (hchk : checkMarkedCell two qMul (T0 * (1000 * qMul / D)) (T1 * (1000 * qMul / D))
      m0 m1 L Ro = true) :
    L.qn0 ≤ Ro.qn0 ∧ L.qn1 ≤ Ro.qn1 ∧
    TrapOKG γ two true ((R : ℝ) / 200) ((T0 : ℝ) / D) ((T1 : ℝ) / D)
      ((L.qn0 : ℝ) / (1000 * (qMul : ℝ))) ((L.qn1 : ℝ) / (1000 * (qMul : ℝ)))
      ((Ro.qn0 : ℝ) / (1000 * (qMul : ℝ))) ((Ro.qn1 : ℝ) / (1000 * (qMul : ℝ))) := by
  simp only [checkMarkedCell, Bool.and_eq_true, Nat.add_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq0, hq1⟩, hm0_le⟩, hk00⟩, hk01⟩, hk10⟩, hk11⟩, hm1_le⟩,
    hp00⟩, hp01⟩, hp10⟩, hp11⟩, ho0⟩, ho1⟩, ho2⟩
  refine ⟨nat_ble_true hq0, nat_ble_true hq1, ?_⟩
  have hm0 : m0 < 11 := by have := nat_ble_true hm0_le; omega
  have hm1 : m1 < 12 := by have := nat_ble_true hm1_le; omega
  have hT0 : T0 ≤ if two then 17 * (D / 50) else D := hTle.trans hT1
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have htq_eq : ∀ T : Nat, ((T * (1000 * qMul / D) : Nat) : ℝ) / (1000 * (qMul : ℝ)) =
      (T : ℝ) / (D : ℝ) := by
    intro T
    have hdiv : D * (1000 * qMul / D) = 1000 * qMul := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hqdD)
    have hdivR : (D : ℝ) * ((1000 * qMul / D : Nat) : ℝ) = 1000 * (qMul : ℝ) := by exact_mod_cast hdiv
    rw [Nat.cast_mul, ← hdivR]
    have hqf : ((1000 * qMul / D : Nat) : ℝ) ≠ 0 := by
      have : 0 < 1000 * qMul / D := by
        by_contra h0; push_neg at h0
        have : 1000 * qMul / D = 0 := Nat.eq_zero_of_le_zero h0
        rw [this, mul_zero] at hdiv; omega
      exact_mod_cast this.ne'
    field_simp [hDR.ne', hqf]
  have hpost_eq : ∀ qn T : Nat,
      ((qn + T * (1000 * qMul / D) : Nat) : ℝ) / (1000 * (qMul : ℝ)) =
        (qn : ℝ) / (1000 * (qMul : ℝ)) + (T : ℝ) / (D : ℝ) := fun qn T => by
    rw [Nat.cast_add, add_div, htq_eq T]
  intro lam hlam xi hxi
  dsimp only
  intro opp hopp
  have hopp_chk : checkMarkedCellOpp L Ro (fun o => o.get opp) = true := by
    fin_cases opp
    · exact ho0
    · exact ho1
    · rcases hopp with rfl | hlt
      · simpa using ho2
      · simp at hlt
  let ts : Fin 2 → ℝ := fun k => ((if k = 0 then T0 else T1 : Nat) : ℝ) / D
  let qs : Fin 2 → Fin 2 → ℝ := fun s e =>
    ((if e = 0 then (if s = 0 then L else Ro).qn0 else (if s = 0 then L else Ro).qn1 : Nat) : ℝ) /
      (1000 * (qMul : ℝ))
  let l : Fin 2 → Fin 2 → ℝ := fun s e =>
    ((if e = 0 then (if s = 0 then L else Ro).l0 else (if s = 0 then L else Ro).l1 : Nat) : ℝ) /
      swarCOORD
  let u : Fin 2 → Fin 2 → ℝ := fun s e =>
    ((if e = 0 then (if s = 0 then L else Ro).u0 else (if s = 0 then L else Ro).u1 : Nat) : ℝ) /
      swarCOORD
  let d : Fin 2 → Fin 4 → AffBound := fun s m =>
    (((if s = 0 then L else Ro).getD m).get opp).toReal
  have hres := marked_cell_opp_sound two opp ((R : ℝ) / 200) (swarSCALE : ℝ) swarSCALE_pos
    ts qs
    (validT_of_nat two D T0 hD hD50 hT0)
    (validT_of_nat two D T1 hD hD50 hT1)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hTle) hDR.le)
    (by positivity)
    (by
      change ((R : ℝ) / 200) * ((T1 : ℝ) / D) ≤ 1
      rw [div_mul_div_comm, div_le_one (by positivity)]
      exact_mod_cast hRT1)
    ⟨m0, hm0⟩
    (fun s e => by
      fin_cases s <;> fin_cases e
      · exact inKnotNat_sound hqm hm0 hk00
      · exact inKnotNat_sound hqm hm0 hk01
      · exact inKnotNat_sound hqm hm0 hk10
      · exact inKnotNat_sound hqm hm0 hk11)
    ⟨m1, hm1⟩
    (fun s e => by
      fin_cases s <;> fin_cases e
      · have h := inPostNat_sound hqm hm1 hp00; rw [hpost_eq] at h; exact h
      · have h := inPostNat_sound hqm hm1 hp01; rw [hpost_eq] at h; exact h
      · have h := inPostNat_sound hqm hm1 hp10; rw [hpost_eq] at h; exact h
      · have h := inPostNat_sound hqm hm1 hp11; rw [hpost_eq] at h; exact h)
    l u
    (fun s e => by
      fin_cases s <;> fin_cases e
      · exact hL.1
      · exact hL.2.2.1
      · exact hR.1
      · exact hR.2.2.1)
    (fun s e => by
      fin_cases s <;> fin_cases e
      · exact hL.2.1
      · exact hL.2.2.2.1
      · exact hR.2.1
      · exact hR.2.2.2.1)
    d
    (fun s m => by
      fin_cases s
      · exact hL.2.2.2.2 m opp hopp
      · exact hR.2.2.2.2 m opp hopp)
    (checkMarkedCellOpp_sound L Ro opp hopp_chk)
    lam hlam xi hxi
  exact hres

private lemma checkMarkedChain_sound (two : Bool) (R D T0 T1 qMul : Nat)
    (hD : 0 < D) (hD50 : D % 50 = 0) (hqm : 0 < qMul)
    (hqdD : (1000 * qMul) % D = 0)
    (hTle : T0 ≤ T1) (hT1 : T1 ≤ if two then 17 * (D / 50) else D)
    (hR : R ≤ 200) (hRT1 : R * T1 ≤ 200 * D) :
    ∀ (steps : List MarkedStep) (prev : MarkedEdgeOut),
      steps ≠ [] →
      MarkedEdgeValid (3 / 5) two R D T0 T1 qMul prev →
      checkMarkedChain two D qMul (T0 * (1000 * qMul / D)) (T1 * (1000 * qMul / D))
        (mkMarkedEnd two R D T0) (mkMarkedEnd two R D T1) prev steps = true →
      prev.qn0 ≤ 3500 * qMul ∧ prev.qn1 ≤ 3500 * qMul ∧
      TrapOKG (3 / 5) two true ((R : ℝ) / 200) ((T0 : ℝ) / D) ((T1 : ℝ) / D)
        ((prev.qn0 : ℝ) / (1000 * (qMul : ℝ))) ((prev.qn1 : ℝ) / (1000 * (qMul : ℝ)))
        (7 / 2) (7 / 2)
  | [], _, hne, _, _ => absurd rfl hne
  | st :: rest, prev, _, hprev, hchk => by
    simp only [checkMarkedChain, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hres, hcell⟩, hrest⟩
    have hT0 := hTle.trans hT1
    have hnext := evalMarkedEdge_sound two R D T0 T1 qMul hD hD50 hqm hqdD hT0 hT1 hR st.edge hres
    obtain ⟨hle0, hle1, htrap⟩ := checkMarkedCell_sound two R D T0 T1 qMul st.m0 st.m1
      hD hD50 hqm hqdD hTle hT1 hRT1 prev _ hprev hnext hcell
    have hqmR : (0 : ℝ) < (qMul : ℝ) := by exact_mod_cast hqm
    have hqdR : (0 : ℝ) < 1000 * (qMul : ℝ) := by positivity
    have hcap : ((3500 * qMul : Nat) : ℝ) / (1000 * (qMul : ℝ)) = 7 / 2 := by
      push_cast; field_simp [hqmR.ne']; norm_num
    cases rest with
    | nil =>
      simp only [checkMarkedChain, Bool.and_eq_true, Nat.mul_eq] at hrest
      have he0 := nat_beq_true hrest.1
      have he1 := nat_beq_true hrest.2
      rw [he0, he1, hcap] at htrap
      exact ⟨he0 ▸ hle0, he1 ▸ hle1, htrap⟩
    | cons st' rest' =>
      obtain ⟨hr0, hr1, htrapR⟩ := checkMarkedChain_sound two R D T0 T1 qMul
        hD hD50 hqm hqdD hTle hT1 hR hRT1 (st' :: rest') _ (List.cons_ne_nil _ _) hnext hrest
      refine ⟨hle0.trans hr0, hle1.trans hr1, ?_⟩
      refine trapOK_split_q
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle0) hqdR.le)
        ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hr0) hqdR.le).trans_eq hcap)
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle1) hqdR.le)
        ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hr1) hqdR.le).trans_eq hcap)
        htrap htrapR

theorem checkMarkedSeg_sound {two : Bool} {R : Nat} {seg : MarkedSeg}
    (h : checkMarkedSeg two R seg = true) :
    DiscreteRangeOKG (3 / 5) two true ((R : ℝ) / 200)
      ((seg.T0 : ℝ) / (seg.D : ℝ)) ((seg.T1 : ℝ) / (seg.D : ℝ)) := by
  unfold checkMarkedSeg at h
  dsimp only at h
  simp only [Bool.and_eq_true, Nat.mul_eq, nat_mod_eq, nat_div_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hD1, hD50⟩, hqm1⟩, hqdD⟩, hTle⟩, hT1⟩, hR⟩, hRT1⟩, hz0⟩, hz1⟩, hr0⟩, hch⟩
  have hD : 0 < seg.D := nat_ble_true hD1
  have hD50' : seg.D % 50 = 0 := nat_beq_true hD50
  have hqm : 0 < seg.qMul := nat_ble_true hqm1
  have hqdD' : (1000 * seg.qMul) % seg.D = 0 := nat_beq_true hqdD
  have hTle' : seg.T0 ≤ seg.T1 := nat_ble_true hTle
  have hT1' : seg.T1 ≤ if two then 17 * (seg.D / 50) else seg.D := by
    have := nat_ble_true hT1; cases two <;> simpa using this
  have hR' : R ≤ 200 := nat_ble_true hR
  have hRT1' : R * seg.T1 ≤ 200 * seg.D := nat_ble_true hRT1
  have hz0' := nat_beq_true hz0
  have hz1' := nat_beq_true hz1
  have hne : seg.steps ≠ [] := by
    intro hnil
    rw [hnil] at hch
    simp only [checkMarkedChain, Bool.and_eq_true, Nat.mul_eq] at hch
    have := nat_beq_true hch.1
    omega
  have hfirst := evalMarkedEdge_sound two R seg.D seg.T0 seg.T1 seg.qMul
    hD hD50' hqm hqdD' (hTle'.trans hT1') hT1' hR' seg.first hr0
  obtain ⟨_, _, htrap⟩ := checkMarkedChain_sound two R seg.D seg.T0 seg.T1 seg.qMul
    hD hD50' hqm hqdD' hTle' hT1' hR' hRT1' seg.steps _ hne hfirst hch
  rw [hz0', hz1'] at htrap
  simp only [Nat.cast_zero, zero_div] at htrap
  exact discreteRangeOK_of_trapOK htrap

/-! ### 6. Soundness of `checkUnmSeg` -/

private lemma checkGainPos_sound (T0 T1 x0 x1 : Nat) :
    ∀ n, checkGainPos T0 T1 x0 x1 n = true →
      ∀ j < n,
        (T0 * j ≤ x0 * (20 - j) ∧ T1 * j ≤ x1 * (20 - j)) ∨
        (x0 * (20 - j) ≤ T0 * j ∧ x1 * (20 - j) ≤ T1 * j)
  | 0, _, j, hj => by omega
  | n + 1, h, j, hj => by
    simp only [checkGainPos, Bool.and_eq_true, Bool.or_eq_true, Nat.sub_eq, Nat.mul_eq] at h
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
    · rcases h.1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨nat_ble_true ha, nat_ble_true hb⟩
      · exact Or.inr ⟨nat_ble_true ha, nat_ble_true hb⟩
    · exact checkGainPos_sound T0 T1 x0 x1 n h.2 j hlt

private def UnmEdgeValid (two : Bool) (R D T0 T1 qMul : Nat) (o : UnmEdgeOut) : Prop :=
  let q : ℝ := (o.qn : ℝ) / (1000 * (qMul : ℝ))
  let t0 : ℝ := (T0 : ℝ) / D
  let t1 : ℝ := (T1 : ℝ) / D
  (o.l : ℝ) / swarCOORD ≤ 20 * (1 - Real.exp (-q)) ∧
  20 * min 1 q ≤ (o.u : ℝ) / swarCOORD ∧
  (∀ opp : Fin 3, (two = true ∨ opp.val < 2) →
    IsEdgeSupport two opp (unmarkedYI two ((R : ℝ) / 200) t0 t0 q)
      (unmarkedCI ((R : ℝ) / 200) t0 q) (swarSCALE : ℝ) (o.d0.get opp).toReal) ∧
  (∀ opp : Fin 3, (two = true ∨ opp.val < 2) →
    IsEdgeSupport two opp (unmarkedYI two ((R : ℝ) / 200) t0 t1 q)
      (unmarkedCI ((R : ℝ) / 200) t1 q) (swarSCALE : ℝ) (o.d1.get opp).toReal)

private lemma evalUnmEdge_sound (two : Bool) (R D T0 T1 qMul : Nat)
    (hD : 0 < D) (hD50 : D % 50 = 0) (hqm : 0 < qMul)
    (hT0 : T0 ≤ if two then 17 * (D / 50) else D)
    (hT1 : T1 ≤ if two then 17 * (D / 50) else D)
    (hR : R ≤ 200) (ed : UnmEdge) :
    let x0 := posMassNatFn two D T0
    let x1 := posMassNatFn two D T1
    let pa0 := postAll two false D T0 (x0 0) (x0 1) (x0 2) (x0 3)
    let pa1 := postAll two false D T1 (x1 0) (x1 1) (x1 2) (x1 3)
    (evalUnmEdge two D qMul (R * T0) (R * T1) (200 * D - R * T0) pa0 pa1 ed).1 = true →
    UnmEdgeValid two R D T0 T1 qMul
      (evalUnmEdge two D qMul (R * T0) (R * T1) (200 * D - R * T0) pa0 pa1 ed).2 := by
  intro x0 x1 pa0 pa1 hok
  set Ufac := ed.Ufac
  set U := Ufac * swarDataUnit
  set Bd := 200 * D
  set b0 := R * T0
  set b1 := R * T1
  set s0 := Bd - b0
  set scale := D * (U * Bd)
  set qd := 1000 * qMul
  unfold evalUnmEdge at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, Nat.mul_eq, Nat.add_eq] at hok
  rcases hok with ⟨⟨⟨hU1, hsmax⟩, hkq⟩, ⟨hy0, hy1⟩⟩
  have hU : 0 < Ufac := nat_ble_true hU1
  have hsle : scale ≤ swarMaxScale := nat_ble_true hsmax
  have hs0 : 0 < scale := by dsimp [scale, U, Bd, swarDataUnit]; positivity
  have hDB : D * swarDataUnit < swarB := by
    have h1 : D * swarDataUnit ≤ scale :=
      calc D * swarDataUnit ≤ D * U := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hU)
        _ ≤ D * (U * Bd) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by dsimp [Bd]; omega))
    have h2 : swarMaxScale < swarB := by rw [swarMaxScale_eq, swarB_eq]; norm_num
    exact lt_of_le_of_lt (h1.trans hsle) h2
  have hT0D : T0 ≤ D := by cases two <;> simp at hT0 <;> omega
  have hT1D : T1 ≤ D := by cases two <;> simp at hT1 <;> omega
  have hb0 : b0 ≤ Bd := Nat.mul_le_mul hR hT0D
  have hb1 : b1 ≤ Bd := Nat.mul_le_mul hR hT1D
  have hs0_le : s0 ≤ Bd := Nat.sub_le _ _
  have hwq := isInterpWit_of_knot hqm hU hkq
  obtain ⟨ff, hf, hf_le, hf_r⟩ := hwq.costFull
  have haq := hwq.baseNum
  obtain ⟨fp0, hp0, hp0_le, hp0_r⟩ := hwq.post hU two false D T0 hD hD50 hT0 hDB
  obtain ⟨fp1, hp1, hp1_le, hp1_r⟩ := hwq.post hU two false D T1 hD hD50 hT1 hDB
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hsR : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hs0
  have hsp_of : ∀ (Ti : Nat) (hbi : R * Ti ≤ Bd) (pgi : Nat) (fpi : Fin 32 → Fin 21 → Nat),
      Packs672 pgi fpi →
      (∀ r j, fpi r j ≤ D * U) →
      (∀ r j, (fpi r j : ℝ) = (D : ℝ) * (U : ℝ) *
        postVal (posMass two ((Ti : ℝ) / D) (arcPos r)) ((Ti : ℝ) / D)
          (gainVal ((Ti : ℝ) / D) (posMass two ((Ti : ℝ) / D) (arcPos r)) j) 0 ((j.val : ℝ) / 20)
          (fun u => paperCostTable.eval (arcTau r) (arcBit r) ((ed.qn : ℝ) / (1000 * qMul)) u)) →
      SignedPacks scale 24 ((R * Ti + s0) * D * mix2 ed.wq0 ed.wq1 (costFull ed.mq) (costFull (ed.mq + 1)))
        (s0 * pgi)
        (unmarkedYI two ((R : ℝ) / 200) ((T0 : ℝ) / D) ((Ti : ℝ) / D) ((ed.qn : ℝ) / (1000 * qMul))) := by
    intro Ti hbi pgi fpi hpi hpi_le hpi_r
    refine ⟨_, _, hf.mul_left ((R * Ti + s0) * D), hpi.mul_left s0, fun r j => ?_, fun r j => ?_, fun r j => ?_⟩
    · calc (R * Ti + s0) * D * ff r j ≤ (Bd + Bd) * D * U :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.add_le_add hbi hs0_le)) (hf_le r j)
        _ = 2 * scale := by dsimp [scale]; ring
        _ ≤ 24 * scale := Nat.mul_le_mul_right _ (by norm_num)
    · calc s0 * fpi r j ≤ Bd * (D * U) := Nat.mul_le_mul hs0_le (hpi_le r j)
        _ = 1 * scale := by dsimp [scale]; ring
        _ ≤ 24 * scale := Nat.mul_le_mul_right _ (by norm_num)
    · have hb0' : R * T0 ≤ Bd := hb0
      simp only [s0, b0, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hb0']
      simp only [unmarkedYI, hf_r, hpi_r, scale, Bd, U, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hDR]; try ring
  have hc_of : ∀ (Ti : Nat),
      ((0 : Int) : ℝ) + 20 *
        (((-(Int.ofNat swarSCALE * Int.ofNat (R * Ti * D *
            mix2 ed.wq0 ed.wq1 (baseNum ed.mq) (baseNum (ed.mq + 1))))) /
          Int.ofNat (20 * scale) : Int) : ℝ) ≤
      (swarSCALE : ℝ) * unmarkedCI ((R : ℝ) / 200) ((Ti : ℝ) / D) ((ed.qn : ℝ) / (1000 * qMul)) 1 := by
    intro Ti
    have hd := int_ediv_le_real
      (-(Int.ofNat swarSCALE * Int.ofNat (R * Ti * D *
          mix2 ed.wq0 ed.wq1 (baseNum ed.mq) (baseNum (ed.mq + 1)))))
      (Int.ofNat (20 * scale)) (by rw [Int.ofNat_eq_natCast]; exact_mod_cast (by omega : 0 < 20 * scale))
    rw [Int.cast_zero, zero_add]
    refine (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 20)).trans_eq ?_
    simp only [Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_mul, Int.cast_natCast,
      Nat.cast_mul, Nat.cast_ofNat, haq, unmarkedCI, mul_one, scale, Bd, U]
    have hUR : (Ufac : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
    have hduR : (swarDataUnit : ℝ) ≠ 0 := swarDataUnit_pos.ne'
    field_simp [hDR, hUR, hduR]; try ring
  have hmb := meanBounds_sound ed.qn qd (by dsimp [qd]; positivity)
  have hqd_eq : (qd : ℝ) = 1000 * (qMul : ℝ) := by simp [qd]
  rw [hqd_eq] at hmb
  refine ⟨hmb.1, hmb.2, ?_, ?_⟩
  · exact checkSupWit_sound two hs0 hsle
      (hsp_of T0 hb0 _ fp0 hp0 hp0_le (by simpa [U] using hp0_r))
      (unmarkedCI_affine _ _ _) (by simp [unmarkedCI]) (hc_of T0) hy0
  · exact checkSupWit_sound two hs0 hsle
      (hsp_of T1 hb1 _ fp1 hp1 hp1_le (by simpa [U] using hp1_r))
      (unmarkedCI_affine _ _ _) (by simp [unmarkedCI]) (hc_of T1) hy1

private lemma checkUnmCell_sound {γ : ℝ} (two : Bool) (R D T0 T1 qMul m0 : Nat)
    (hD : 0 < D) (hD50 : D % 50 = 0) (hqm : 0 < qMul)
    (hTle : T0 ≤ T1) (hT1 : T1 ≤ if two then 17 * (D / 50) else D)
    (hRT1 : R * T1 ≤ 200 * D)
    (hgain : GainSameBranch two ((T0 : ℝ) / D) ((T1 : ℝ) / D))
    (L Ro : UnmEdgeOut)
    (hL : UnmEdgeValid two R D T0 T1 qMul L)
    (hR : UnmEdgeValid two R D T0 T1 qMul Ro)
    (hchk : checkUnmCell two qMul m0 L Ro = true) :
    L.qn ≤ Ro.qn ∧
    TrapOKG γ two false ((R : ℝ) / 200) ((T0 : ℝ) / D) ((T1 : ℝ) / D)
      ((L.qn : ℝ) / (1000 * (qMul : ℝ))) ((L.qn : ℝ) / (1000 * (qMul : ℝ)))
      ((Ro.qn : ℝ) / (1000 * (qMul : ℝ))) ((Ro.qn : ℝ) / (1000 * (qMul : ℝ))) := by
  simp only [checkUnmCell, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hq, hm0_le⟩, hk0⟩, hk1⟩, ho0⟩, ho1⟩, ho2⟩
  refine ⟨nat_ble_true hq, ?_⟩
  have hm0 : m0 < 11 := by have := nat_ble_true hm0_le; omega
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hCR : (0 : ℝ) < (swarCOORD : ℝ) := swarCOORD_pos
  intro lam hlam xi hxi
  dsimp only
  intro opp hopp
  have hopp_chk : checkUnmCellOpp L Ro (fun o => o.get opp) = true := by
    fin_cases opp
    · exact ho0
    · exact ho1
    · rcases hopp with rfl | hlt
      · simpa using ho2
      · simp at hlt
  simp only [checkUnmCellOpp, Bool.and_eq_true, intNonneg_eq_true] at hopp_chk
  rcases hopp_chk with ⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h10⟩, h11⟩, h12⟩
  have hpos : ∀ z : Int, 0 ≤ z → (0 : ℝ) ≤ (z : ℝ) := fun z hz => by exact_mod_cast hz
  let ts : Fin 2 → ℝ := fun k => ((if k = 0 then T0 else T1 : Nat) : ℝ) / D
  let qE : Fin 2 → ℝ := fun s => ((if s = 0 then L.qn else Ro.qn : Nat) : ℝ) / (1000 * (qMul : ℝ))
  let l : Fin 2 → ℝ := fun s => ((if s = 0 then L.l else Ro.l : Nat) : ℝ) / swarCOORD
  let u : Fin 2 → ℝ := fun s => ((if s = 0 then L.u else Ro.u : Nat) : ℝ) / swarCOORD
  let d : Fin 2 → Fin 2 → AffBound := fun s i =>
    ((if i = 0 then (if s = 0 then L else Ro).d0 else (if s = 0 then L else Ro).d1).get opp).toReal
  have hres := unmarked_cell_opp_sound (γ := γ) two opp ((R : ℝ) / 200) (swarSCALE : ℝ) swarSCALE_pos
    ts qE
    (validT_of_nat two D T0 hD hD50 (hTle.trans hT1))
    (validT_of_nat two D T1 hD hD50 hT1)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hTle) hDR.le)
    (by positivity)
    (by
      change ((R : ℝ) / 200) * ((T1 : ℝ) / D) ≤ 1
      rw [div_mul_div_comm, div_le_one (by positivity)]
      exact_mod_cast hRT1)
    hgain ⟨m0, hm0⟩
    (fun s => by fin_cases s; exact inKnotNat_sound hqm hm0 hk0; exact inKnotNat_sound hqm hm0 hk1)
    l u
    (fun s => by fin_cases s; exact hL.1; exact hR.1)
    (fun s => by fin_cases s; exact hL.2.1; exact hR.2.1)
    d
    (fun s i => by
      fin_cases s <;> fin_cases i
      · exact hL.2.2.1 opp hopp
      · exact hL.2.2.2 opp hopp
      · exact hR.2.2.1 opp hopp
      · exact hR.2.2.2 opp hopp)
    (fun i jp => by
      apply le_of_mul_le_mul_left _ hCR
      rw [mul_zero]
      fin_cases i <;> fin_cases jp <;>
        simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.isValue, d, l, u] <;>
        norm_num <;>
        try simp only [mul_add]
      · simpa [evalAffZ_real] using hpos _ h00
      · have := hpos _ h01; simp only [Int.cast_add, evalAffZ_real] at this; linarith
      · simpa [evalAffZ_real] using hpos _ h02
      · simpa [evalAffZ_real] using hpos _ h10
      · have := hpos _ h11; simp only [Int.cast_add, evalAffZ_real] at this; linarith
      · simpa [evalAffZ_real] using hpos _ h12)
    lam hlam xi hxi
  have hqeq : (1 - xi) * ((1 - lam) * ((L.qn : ℝ) / (1000 * (qMul : ℝ))) +
        lam * ((L.qn : ℝ) / (1000 * (qMul : ℝ)))) +
      xi * ((1 - lam) * ((Ro.qn : ℝ) / (1000 * (qMul : ℝ))) +
        lam * ((Ro.qn : ℝ) / (1000 * (qMul : ℝ)))) =
      (1 - xi) * ((L.qn : ℝ) / (1000 * (qMul : ℝ))) +
        xi * ((Ro.qn : ℝ) / (1000 * (qMul : ℝ))) := by ring
  rw [hqeq]
  exact hres

private lemma checkUnmChain_sound {γ : ℝ} (two : Bool) (R D T0 T1 qMul : Nat)
    (hD : 0 < D) (hD50 : D % 50 = 0) (hqm : 0 < qMul)
    (hTle : T0 ≤ T1) (hT1 : T1 ≤ if two then 17 * (D / 50) else D)
    (hR : R ≤ 200) (hRT1 : R * T1 ≤ 200 * D)
    (hgain : GainSameBranch two ((T0 : ℝ) / D) ((T1 : ℝ) / D)) :
    let x0 := posMassNatFn two D T0
    let x1 := posMassNatFn two D T1
    let pa0 := postAll two false D T0 (x0 0) (x0 1) (x0 2) (x0 3)
    let pa1 := postAll two false D T1 (x1 0) (x1 1) (x1 2) (x1 3)
    ∀ (steps : List UnmStep) (prev : UnmEdgeOut),
      steps ≠ [] →
      UnmEdgeValid two R D T0 T1 qMul prev →
      checkUnmChain two D qMul (R * T0) (R * T1) (200 * D - R * T0) pa0 pa1 prev steps = true →
      prev.qn ≤ 3500 * qMul ∧
      TrapOKG γ two false ((R : ℝ) / 200) ((T0 : ℝ) / D) ((T1 : ℝ) / D)
        ((prev.qn : ℝ) / (1000 * (qMul : ℝ))) ((prev.qn : ℝ) / (1000 * (qMul : ℝ)))
        (7 / 2) (7 / 2) := by
  intro x0 x1 pa0 pa1 steps
  induction steps with
  | nil => intro _ hne; exact absurd rfl hne
  | cons st rest ih =>
    intro prev _ hprev hchk
    simp only [checkUnmChain, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hres, hcell⟩, hrest⟩
    have hnext := evalUnmEdge_sound two R D T0 T1 qMul hD hD50 hqm (hTle.trans hT1) hT1 hR
      st.edge hres
    obtain ⟨hle, htrap⟩ := checkUnmCell_sound two R D T0 T1 qMul st.m0
      hD hD50 hqm hTle hT1 hRT1 hgain prev _ hprev hnext hcell
    have hqmR : (0 : ℝ) < (qMul : ℝ) := by exact_mod_cast hqm
    have hqdR : (0 : ℝ) < 1000 * (qMul : ℝ) := by positivity
    have hcap : ((3500 * qMul : Nat) : ℝ) / (1000 * (qMul : ℝ)) = 7 / 2 := by
      push_cast; field_simp [hqmR.ne']; norm_num
    cases rest with
    | nil =>
      simp only [checkUnmChain, Nat.mul_eq] at hrest
      have he := nat_beq_true hrest
      rw [he, hcap] at htrap
      exact ⟨he ▸ hle, htrap⟩
    | cons st' rest' =>
      obtain ⟨hr, htrapR⟩ := ih _ (List.cons_ne_nil _ _) hnext hrest
      refine ⟨hle.trans hr, trapOK_split_q
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hqdR.le)
        ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hr) hqdR.le).trans_eq hcap)
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hqdR.le)
        ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hr) hqdR.le).trans_eq hcap)
        htrap htrapR⟩

theorem checkUnmSeg_sound {γ : ℝ} {two : Bool} {R : Nat} {seg : UnmSeg}
    (h : checkUnmSeg two R seg = true) :
    DiscreteRangeOKG γ two false ((R : ℝ) / 200)
      ((seg.T0 : ℝ) / (seg.D : ℝ)) ((seg.T1 : ℝ) / (seg.D : ℝ)) := by
  unfold checkUnmSeg at h
  dsimp only at h
  simp only [Bool.and_eq_true, Nat.mul_eq, nat_mod_eq, nat_div_eq, Nat.sub_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hD1, hD50⟩, hqm1⟩, hTle⟩, hT1⟩, hR⟩, hRT1⟩,
    hg0⟩, hg1⟩, hg2⟩, hg3⟩, hz⟩, hr0⟩, hch⟩
  have hD : 0 < seg.D := nat_ble_true hD1
  have hD50' : seg.D % 50 = 0 := nat_beq_true hD50
  have hqm : 0 < seg.qMul := nat_ble_true hqm1
  have hTle' : seg.T0 ≤ seg.T1 := nat_ble_true hTle
  have hT1' : seg.T1 ≤ if two then 17 * (seg.D / 50) else seg.D := by
    have := nat_ble_true hT1; cases two <;> simpa using this
  have hT0' := hTle'.trans hT1'
  have hR' : R ≤ 200 := nat_ble_true hR
  have hRT1' : R * seg.T1 ≤ 200 * seg.D := nat_ble_true hRT1
  have hz' := nat_beq_true hz
  have hDR : (0 : ℝ) < (seg.D : ℝ) := by exact_mod_cast hD
  have hgain : GainSameBranch two ((seg.T0 : ℝ) / seg.D) ((seg.T1 : ℝ) / seg.D) := by
    intro pos j
    have hnat : checkGainPos seg.T0 seg.T1 (posMassNatFn two seg.D seg.T0 pos)
        (posMassNatFn two seg.D seg.T1 pos) 21 = true := by
      cases two <;> fin_cases pos <;>
        first
        | simpa [posMassNatFn] using hg0
        | simpa [posMassNatFn] using hg1
        | simpa [posMassNatFn] using hg2
        | simpa [posMassNatFn] using hg3
    have hj := checkGainPos_sound _ _ _ _ 21 hnat j.val j.isLt
    have hj20 : j.val ≤ 20 := by omega
    dsimp only
    rw [← posMassNatFn_real two seg.D seg.T0 hD hD50' hT0' pos,
        ← posMassNatFn_real two seg.D seg.T1 hD hD50' hT1' pos]
    have conv : ∀ a b : Nat, a * j.val ≤ b * (20 - j.val) →
        ((a : ℝ) / seg.D) * (j.val : ℝ) ≤ ((b : ℝ) / seg.D) * (20 - (j.val : ℝ)) := by
      intro a b hab
      have hR_ : (a : ℝ) * (j.val : ℝ) ≤ (b : ℝ) * (20 - (j.val : ℝ)) := by
        have : ((a * j.val : Nat) : ℝ) ≤ ((b * (20 - j.val) : Nat) : ℝ) := by exact_mod_cast hab
        simpa [Nat.cast_sub hj20] using this
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hR_ hDR.le
    have conv' : ∀ a b : Nat, b * (20 - j.val) ≤ a * j.val →
        ((b : ℝ) / seg.D) * (20 - (j.val : ℝ)) ≤ ((a : ℝ) / seg.D) * (j.val : ℝ) := by
      intro a b hab
      have hR_ : (b : ℝ) * (20 - (j.val : ℝ)) ≤ (a : ℝ) * (j.val : ℝ) := by
        have : ((b * (20 - j.val) : Nat) : ℝ) ≤ ((a * j.val : Nat) : ℝ) := by exact_mod_cast hab
        simpa [Nat.cast_sub hj20] using this
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hR_ hDR.le
    rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨conv _ _ ha, conv _ _ hb⟩
    · exact Or.inr ⟨conv' _ _ ha, conv' _ _ hb⟩
  have hne : seg.steps ≠ [] := by
    intro hnil
    rw [hnil] at hch
    simp only [checkUnmChain, Nat.mul_eq] at hch
    have := nat_beq_true hch
    omega
  have hpa_eq : ∀ T,
      postAll two false seg.D T 0 (seg.D - T)
        (cond two (33 * (seg.D / 50)) 0) (cond two (seg.D - T - 33 * (seg.D / 50)) 0) =
      postAll two false seg.D T (posMassNatFn two seg.D T 0) (posMassNatFn two seg.D T 1)
        (posMassNatFn two seg.D T 2) (posMassNatFn two seg.D T 3) := by
    intro T; cases two <;> rfl
  rw [hpa_eq seg.T0, hpa_eq seg.T1] at hr0 hch hz'
  have hfirst := evalUnmEdge_sound two R seg.D seg.T0 seg.T1 seg.qMul
    hD hD50' hqm hT0' hT1' hR' seg.first hr0
  obtain ⟨_, htrap⟩ := checkUnmChain_sound two R seg.D seg.T0 seg.T1 seg.qMul
    hD hD50' hqm hTle' hT1' hR' hRT1' hgain seg.steps _ hne hfirst hch
  rw [hz'] at htrap
  simp only [Nat.cast_zero, zero_div] at htrap
  exact discreteRangeOK_of_trapOK htrap

/-- Convenience wrapper avoiding unfolding large `MarkedSeg` definitions. -/
theorem markedSeg_range {two : Bool} {R D T0 T1 : Nat} {seg : MarkedSeg} {ratio lo hi : ℝ}
    (hok : checkMarkedSeg two R seg = true)
    (hhdr : seg.D = D ∧ seg.T0 = T0 ∧ seg.T1 = T1)
    (hr : ratio = (R : ℝ) / 200)
    (hlo : lo = (T0 : ℝ) / (D : ℝ)) (hhi : hi = (T1 : ℝ) / (D : ℝ)) :
    DiscreteRangeOKG (3 / 5) two true ratio lo hi := by
  have h := checkMarkedSeg_sound hok
  rw [hhdr.1, hhdr.2.1, hhdr.2.2, ← hr, ← hlo, ← hhi] at h
  exact h

/-- Convenience wrapper avoiding unfolding large `UnmSeg` definitions. -/
theorem unmSeg_range {γ : ℝ} {two : Bool} {R D T0 T1 : Nat} {seg : UnmSeg} {ratio lo hi : ℝ}
    (hok : checkUnmSeg two R seg = true)
    (hhdr : seg.D = D ∧ seg.T0 = T0 ∧ seg.T1 = T1)
    (hr : ratio = (R : ℝ) / 200)
    (hlo : lo = (T0 : ℝ) / (D : ℝ)) (hhi : hi = (T1 : ℝ) / (D : ℝ)) :
    DiscreteRangeOKG γ two false ratio lo hi := by
  have h := checkUnmSeg_sound (γ := γ) hok
  rw [hhdr.1, hhdr.2.1, hhdr.2.2, ← hr, ← hlo, ← hhi] at h
  exact h

end UL.Proof_clm_e2
