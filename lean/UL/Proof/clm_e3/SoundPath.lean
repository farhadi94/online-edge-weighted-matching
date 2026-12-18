import UL.Proof.clm_e3.Swar
import UL.Proof.clm_e3.TableBridge
import UL.Proof.clm_e3.Convex
set_option autoImplicit false

namespace UL.Proof_clm_e3

/-! ### 0. Small `Nat` Bool-reflection helpers -/

lemma nat_ble_true {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

lemma nat_blt_true {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

lemma nat_beq_true {a b : Nat} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

lemma cond_ble_eq_min (a b : Nat) : cond (Nat.ble a b) a b = min a b := by
  cases h : Nat.ble a b
  · have hlt : b < a := Nat.gt_of_not_le fun hle => by
      have : Nat.ble a b = true := by simp [hle]
      rw [this] at h; cases h
    simp [Nat.min_eq_right hlt.le]
  · have hle : a ≤ b := Nat.le_of_ble_eq_true h
    simp [Nat.min_eq_left hle]

private lemma const_vals :
    SCALE = 10000000000 ∧ SCORE_UNIT = 40000000000 ∧ COORD = 100000000 ∧
    R_DEN = 1000000 ∧ MOM_DEN = 1200000000 ∧ OFF = 137438953472 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 1. `getF` and `blendW` soundness -/

lemma getF_lanesLt {j : Nat} (hj : j ≤ 20) : LanesLt 112 (SCORE_UNIT + 1) (getF j) :=
  ⟨getF_lt j, fun _ hr => Nat.lt_succ_of_le (lane_getF_le_scoreUnit hj hr)⟩

private lemma lanesLt_mul_le {L B c x : Nat} (hx : LanesLt L (B + 1) x)
    (hB : c * B < 2 ^ 128) :
    LanesLt L (c * B + 1) (c * x) ∧ ∀ r < L, lane (c * x) r = c * lane x r := by
  have hmul := lane_mul hx.1 fun r hr =>
    lt_of_le_of_lt (Nat.mul_le_mul_left c (Nat.lt_succ_iff.mp (hx.2 r hr))) hB
  refine ⟨⟨hmul.1, fun r hr => ?_⟩, hmul.2⟩
  rw [hmul.2 r hr]
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_left c (Nat.lt_succ_iff.mp (hx.2 r hr)))

lemma blendW_sound {mass idx : Nat} (hmass : mass < 2 ^ 24) (hidx : idx ≤ 20 * mass) :
    LanesLt 112 (mass * SCORE_UNIT + 1) (blendW mass idx) ∧
    ∀ (m : Fin 14) (τ : Fin 4) (e : Fin 2),
      (lane (blendW mass idx) (8 * m.val + (2 * τ.val + e.val)) : ℝ) =
        if mass = 0 then 0
        else (mass : ℝ) * (SCORE_UNIT : ℝ) *
          costJ τ e (refinedQ m) ((idx : ℝ) / (20 * (mass : ℝ))) := by
  have hSU : SCORE_UNIT = 40000000000 := rfl
  by_cases hm0 : mass = 0
  · subst hm0
    have hbw : blendW 0 idx = 0 := rfl
    rw [hbw]
    refine ⟨lanesLt_zero 112 _ (by omega), fun m τ e => ?_⟩
    simp [lane_zero]
  · have hbeq : Nat.beq mass 0 = false := by
      cases h : Nat.beq mass 0
      · rfl
      · exact absurd (nat_beq_true h) hm0
    have hmpos : 0 < mass := Nat.pos_of_ne_zero hm0
    have hmR : (0 : ℝ) < (mass : ℝ) := by exact_mod_cast hmpos
    set i := idx / mass
    set rem := idx % mass
    have hrem_lt : rem < mass := Nat.mod_lt idx hmpos
    have hdiv_eq : mass * i + rem = idx := Nat.div_add_mod idx mass
    have hi_le : i ≤ 20 := by
      by_contra hgt
      have : 21 * mass ≤ mass * i := by nlinarith
      omega
    have hbw : blendW mass idx = (mass - rem) * getF i + rem * getF (i + 1) := by
      simp only [blendW, hbeq, cond_false]
      rfl
    have hmsu_lt : mass * SCORE_UNIT < 2 ^ 128 := by
      rw [hSU]; omega
    rw [hbw]
    rcases eq_or_lt_of_le hi_le with hi20 | hilt
    · have hrem0 : rem = 0 := by
        rw [hi20] at hdiv_eq; omega
      have hbw20 : (mass - rem) * getF i + rem * getF (i + 1) = mass * getF i := by
        rw [hrem0, Nat.sub_zero, Nat.zero_mul, Nat.add_zero]
      rw [hbw20]
      have hF := getF_lanesLt (j := i) hi_le
      obtain ⟨hmul_lt, hmul_eq⟩ := lanesLt_mul_le (c := mass) hF hmsu_lt
      refine ⟨hmul_lt, fun m τ e => ?_⟩
      simp only [hm0, ↓reduceIte]
      have hr : 8 * m.val + (2 * τ.val + e.val) < 112 := by omega
      have hLi : (lane (getF i) (8 * m.val + (2 * τ.val + e.val)) : ℝ) =
          (SCORE_UNIT : ℝ) * costJ τ e (refinedQ m) (meshPoint i) :=
        lane_getF_eq_costJ m τ e ⟨i, by omega⟩
      rw [hmul_eq _ hr, Nat.cast_mul, hLi]
      have hidx_eq : idx = 20 * mass := by rw [hi20, hrem0] at hdiv_eq; omega
      have hv : (idx : ℝ) / (20 * (mass : ℝ)) = meshPoint i := by
        rw [hidx_eq, hi20]
        simp only [Nat.cast_mul, Nat.cast_ofNat, meshPoint, meshN]
        rw [div_self (mul_ne_zero (by norm_num : (20 : ℝ) ≠ 0) hmR.ne'),
            div_self (by norm_num : (20 : ℝ) ≠ 0)]
      rw [hv, mul_assoc]
    · have hFi := getF_lanesLt (j := i) hilt.le
      have hFi1 := getF_lanesLt (j := i + 1) (by omega)
      have hm1 := lane_mul (L := 112) (c := mass - rem) hFi.1 (fun r hr => by
        have h1 := Nat.lt_succ_iff.mp (hFi.2 r hr)
        have h2 : (mass - rem) * lane (getF i) r ≤ mass * SCORE_UNIT :=
          Nat.mul_le_mul (Nat.sub_le _ _) h1
        omega)
      have hm2 := lane_mul (L := 112) (c := rem) hFi1.1 (fun r hr => by
        have h1 := Nat.lt_succ_iff.mp (hFi1.2 r hr)
        have h2 : rem * lane (getF (i + 1)) r ≤ mass * SCORE_UNIT :=
          Nat.mul_le_mul hrem_lt.le h1
        omega)
      have hsum_le : ∀ r < 112,
          (mass - rem) * lane (getF i) r + rem * lane (getF (i + 1)) r ≤ mass * SCORE_UNIT := by
        intro r hr
        have h1 := Nat.lt_succ_iff.mp (hFi.2 r hr)
        have h2 := Nat.lt_succ_iff.mp (hFi1.2 r hr)
        calc (mass - rem) * lane (getF i) r + rem * lane (getF (i + 1)) r
            ≤ (mass - rem) * SCORE_UNIT + rem * SCORE_UNIT :=
              Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
          _ = (mass - rem + rem) * SCORE_UNIT := by rw [Nat.add_mul]
          _ = mass * SCORE_UNIT := by rw [Nat.sub_add_cancel hrem_lt.le]
      have hadd := lane_add hm1.1 hm2.1 (fun r hr => by
        rw [hm1.2 r hr, hm2.2 r hr]
        exact lt_of_le_of_lt (hsum_le r hr) hmsu_lt)
      refine ⟨⟨hadd.1, fun r hr => ?_⟩, fun m τ e => ?_⟩
      · rw [hadd.2 r hr, hm1.2 r hr, hm2.2 r hr]
        exact Nat.lt_succ_of_le (hsum_le r hr)
      · simp only [hm0, ↓reduceIte]
        have hr : 8 * m.val + (2 * τ.val + e.val) < 112 := by omega
        rw [hadd.2 _ hr, hm1.2 _ hr, hm2.2 _ hr]
        have hdivR : (mass : ℝ) * (i : ℝ) + (rem : ℝ) = (idx : ℝ) := by exact_mod_cast hdiv_eq
        have hremR : (rem : ℝ) ≤ (mass : ℝ) := by exact_mod_cast hrem_lt.le
        have hrem0R : (0 : ℝ) ≤ (rem : ℝ) := Nat.cast_nonneg _
        set v : ℝ := (idx : ℝ) / (20 * (mass : ℝ))
        have hv0 : meshPoint i ≤ v := by
          simp only [meshPoint, meshN, v, Nat.cast_ofNat]
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith
        have hv1 : v ≤ meshPoint (i + 1) := by
          simp only [meshPoint, meshN, v, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have hseg := costJ_on_mesh_seg τ e (refinedQ m) hilt hv0 hv1
        have hLi := lane_getF_eq_costJ m τ e ⟨i, by omega⟩
        have hLi1 := lane_getF_eq_costJ m τ e ⟨i + 1, by omega⟩
        push_cast [Nat.cast_sub hrem_lt.le]
        rw [hLi, hLi1, hseg]
        have h20v : 20 * v - (i : ℝ) = (rem : ℝ) / (mass : ℝ) := by
          dsimp [v]; field_simp [hmR.ne']; linarith
        rw [h20v]
        field_simp [hmR.ne']

/-! ### 2. `checkEnd` soundness -/

private lemma check21_sound {D T X denom rk bkrkd ap bs : Nat}
    (h : check21 D T X denom rk bkrkd ap bs = true) (j : Fin 21) :
    checkOne D T X denom rk bkrkd ap bs j.val = true := by
  simp only [check21, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20

set_option maxHeartbeats 400000 in
lemma checkEnd_sound {D T X kNum rNum ap bs : Nat}
    (hk : kNum ≤ 1000) (hr : rNum ≤ R_DEN)
    (hap : LanesLt 112 (2 ^ 38) ap) (hbs : LanesLt 112 (2 ^ 38) bs)
    (hchk : checkEnd D T X kNum rNum ap bs = true) :
    0 < T ∧ T + X ≤ D ∧ D < 2 ^ 24 ∧
    ∀ (m : Fin 14) (τ : Fin 4) (e : Fin 2) (j : Fin 21),
      let idx := 8 * m.val + (2 * τ.val + e.val)
      let t : ℝ := (T : ℝ) / (D : ℝ)
      let x : ℝ := (X : ℝ) / (D : ℝ)
      let v : ℝ := meshPoint j.val
      ((lane ap idx : ℝ) - (OFF : ℝ)) / (SCALE : ℝ) +
        (((lane bs idx : ℝ) - (OFF : ℝ)) / (SCALE : ℝ)) * (j.val : ℝ) ≤
        ((kNum : ℝ) / 1000) * costJ τ e (refinedQ m) v -
          ((rNum : ℝ) / (R_DEN : ℝ)) *
            (postGap (costJ τ e (refinedQ m)) x (min (t * v) (x * (1 - v))) v / t) := by
  simp only [checkEnd, Bool.and_eq_true] at hchk
  have hT : 0 < T := nat_blt_true hchk.1.1.1
  have hTX : T + X ≤ D := nat_ble_true hchk.1.1.2
  have hD : D < 2 ^ 24 := by
    have := nat_blt_true hchk.1.2
    exact lt_of_lt_of_eq this (by norm_num)
  have h21 := hchk.2
  refine ⟨hT, hTX, hD, fun m τ e j => ?_⟩
  have h1 := check21_sound h21 j
  dsimp only [checkOne] at h1
  set denom : Nat := 4000000000 * T
  set rk : Nat := 1000 * rNum
  set bkrkd : Nat := kNum * 1000000 * T + rk * D
  set g : Nat := min (T * j.val) (X * (20 - j.val))
  have hg_eq : cond (Nat.ble (T * j.val) (X * (20 - j.val))) (T * j.val) (X * (20 - j.val)) = g :=
    cond_ble_eq_min _ _
  have hj20 : j.val ≤ 20 := by omega
  have hg_le1 : g ≤ T * j.val := Nat.min_le_left _ _
  have hg_le2 : g ≤ X * (20 - j.val) := Nat.min_le_right _ _
  have hp_le : X * j.val + g ≤ 20 * X := by
    calc X * j.val + g ≤ X * j.val + X * (20 - j.val) := Nat.add_le_add_left hg_le2 _
      _ = X * (j.val + (20 - j.val)) := by rw [Nat.mul_add]
      _ = 20 * X := by rw [Nat.add_sub_cancel' hj20, Nat.mul_comm]
  have hg_le_dx : g ≤ (D - X) * j.val :=
    hg_le1.trans (Nat.mul_le_mul_right _ (by omega))
  have hq_le : (D - X) * j.val - g ≤ 20 * (D - X) := by
    calc (D - X) * j.val - g ≤ (D - X) * j.val := Nat.sub_le _ _
      _ ≤ (D - X) * 20 := Nat.mul_le_mul_left _ hj20
      _ = 20 * (D - X) := Nat.mul_comm _ _
  have hX_lt : X < 2 ^ 24 := by omega
  have hDX_lt : D - X < 2 ^ 24 := by omega
  obtain ⟨hb1_lt, hb1_eq⟩ := blendW_sound hX_lt hp_le
  obtain ⟨hb2_lt, hb2_eq⟩ := blendW_sound hDX_lt hq_le
  set b1 := blendW X (X * j.val + g)
  set b2 := blendW (D - X) ((D - X) * j.val - g)
  -- Overflow bounds in 128-bit lanes
  have hRD : R_DEN = 1000000 := rfl
  have hSU : SCORE_UNIT = 40000000000 := rfl
  have hOFF : OFF = 137438953472 := rfl
  have hdenom_lt : denom < 2 ^ 56 := by
    dsimp [denom]; omega
  have hrk_le : rk ≤ 10 ^ 9 := by
    dsimp [rk]; omega
  have hbkrkd_lt : bkrkd < 2 ^ 55 := by
    dsimp [bkrkd]
    have h1' : kNum * 1000000 * T ≤ 1000 * 1000000 * D :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hk) (by omega)
    have h2' : rk * D ≤ 10 ^ 9 * D := Nat.mul_le_mul_right _ hrk_le
    omega
  have hjbs := lanesLt_mul_left hbs (c := j.val) (by omega)
  have hap_jbs := lanesLt_add hap hjbs.1 (by omega)
  have hap_jbs_bd : 2 ^ 38 + (j.val * 2 ^ 38 + 1) ≤ 2 ^ 43 := by omega
  have hl1 := lanesLt_mul_right (lanesLt_mono hap_jbs.1 hap_jbs_bd) (c := denom) (by omega)
  have hb12 := lanesLt_add hb1_lt hb2_lt (by rw [hSU]; omega)
  have hb12_bd : X * SCORE_UNIT + 1 + ((D - X) * SCORE_UNIT + 1) ≤ 2 ^ 60 := by
    rw [hSU]; omega
  have hl2 := lanesLt_mul_left (lanesLt_mono hb12.1 hb12_bd) (c := rk) (by omega)
  have hlhs_bd : denom * 2 ^ 43 + 1 + (rk * 2 ^ 60 + 1) ≤ 2 ^ 127 := by omega
  have hlhs := lanesLt_add hl1.1 hl2.1 (by omega)
  have hoff := off112_lanes
  have hr1_c : (1 + j.val) * denom < 2 ^ 61 := by
    have : (1 + j.val) * denom ≤ 21 * denom := Nat.mul_le_mul_right _ (by omega)
    omega
  have hr1 := lanesLt_mul_left hoff.1 (c := (1 + j.val) * denom) (by rw [hOFF]; omega)
  have hFj := getF_lanesLt hj20
  have hr2 := lanesLt_mul_left hFj (c := bkrkd) (by rw [hSU]; omega)
  have hrhs_bd : (1 + j.val) * denom * (OFF + 1) + 1 + (bkrkd * (SCORE_UNIT + 1) + 1) ≤ 2 ^ 127 := by
    rw [hOFF, hSU]; omega
  have hrhs := lanesLt_add hr1.1 hr2.1 (by omega)
  have hswar : swarLe112 ((ap + j.val * bs) * denom + rk * (b1 + b2))
      ((1 + j.val) * denom * OFF112 + bkrkd * getF j.val) = true := by
    change swarLe112 _ _ = true at h1
    simpa only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, hg_eq, denom, rk, bkrkd, b1, b2] using h1
  set idx := 8 * m.val + (2 * τ.val + e.val)
  have hidx : idx < 112 := by dsimp [idx]; omega
  have hle_nat := swarLe112_sound (lanesLt_mono hlhs.1 hlhs_bd) (lanesLt_mono hrhs.1 hrhs_bd)
    hswar idx hidx
  rw [hlhs.2 idx hidx, hl1.2 idx hidx, hap_jbs.2 idx hidx, hjbs.2 idx hidx,
      hl2.2 idx hidx, hb12.2 idx hidx,
      hrhs.2 idx hidx, hr1.2 idx hidx, hoff.2 idx hidx, hr2.2 idx hidx] at hle_nat
  -- Cast to ℝ and relate to postGap
  have hleR : ((lane ap idx : ℝ) + (j.val : ℝ) * (lane bs idx : ℝ)) * (denom : ℝ) +
      (rk : ℝ) * ((lane b1 idx : ℝ) + (lane b2 idx : ℝ)) ≤
      (1 + (j.val : ℝ)) * (denom : ℝ) * (OFF : ℝ) + (bkrkd : ℝ) * (lane (getF j.val) idx : ℝ) := by
    exact_mod_cast hle_nat
  have hTR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hDR : (0 : ℝ) < (D : ℝ) := by
    have : 0 < D := by omega
    exact_mod_cast this
  have hDX_pos : 0 < D - X := by omega
  have hDXR : (0 : ℝ) < ((D - X : Nat) : ℝ) := by exact_mod_cast hDX_pos
  have hSUR : (SCORE_UNIT : ℝ) = 40000000000 := by norm_num [SCORE_UNIT]
  have hSCR : (SCALE : ℝ) = 10000000000 := by norm_num [SCALE]
  have hRDR : (R_DEN : ℝ) = 1000000 := by norm_num [R_DEN]
  set J := costJ τ e (refinedQ m)
  set t : ℝ := (T : ℝ) / (D : ℝ)
  set x : ℝ := (X : ℝ) / (D : ℝ)
  set v : ℝ := meshPoint j.val
  have hv_eq : v = (j.val : ℝ) / 20 := by simp [v, meshPoint, meshN]
  have hgR : min (t * v) (x * (1 - v)) = (g : ℝ) / (20 * (D : ℝ)) := by
    have hg_cast : (g : ℝ) = min ((T : ℝ) * (j.val : ℝ)) ((X : ℝ) * (20 - (j.val : ℝ))) := by
      dsimp [g]
      rw [Nat.cast_min, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj20]
      norm_num
    rw [hg_cast, ← min_div_div_right (by positivity : (0 : ℝ) ≤ 20 * (D : ℝ))]
    congr 1
    · simp only [t, hv_eq]
      rw [div_mul_div_comm, mul_comm (D : ℝ) 20]
    · simp only [x, hv_eq]
      have h1v : (1 : ℝ) - (j.val : ℝ) / 20 = (20 - (j.val : ℝ)) / 20 := by ring
      rw [h1v, div_mul_div_comm, mul_comm (D : ℝ) 20]
  have hp1 : (lane b1 idx : ℝ) = (D : ℝ) * (SCORE_UNIT : ℝ) *
      persp J x (x * v + (g : ℝ) / (20 * (D : ℝ))) := by
    rw [hb1_eq m τ e]
    by_cases hX0 : X = 0
    · simp [hX0, x, persp]
    · have hXR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hX0
      have hx_ne : x ≠ 0 := div_ne_zero hXR.ne' hDR.ne'
      simp only [hX0, ↓reduceIte, persp, hx_ne]
      have harg : ((X * j.val + g : Nat) : ℝ) / (20 * (X : ℝ)) =
          (x * v + (g : ℝ) / (20 * (D : ℝ))) / x := by
        push_cast
        simp only [x, hv_eq]
        field_simp [hXR.ne', hDR.ne']
      rw [harg]
      simp only [x, J]
      field_simp [hDR.ne']
  have hp2 : (lane b2 idx : ℝ) = (D : ℝ) * (SCORE_UNIT : ℝ) *
      persp J (1 - x) ((1 - x) * v - (g : ℝ) / (20 * (D : ℝ))) := by
    rw [hb2_eq m τ e]
    have hDX_ne : D - X ≠ 0 := hDX_pos.ne'
    have h1x : 1 - x = ((D - X : Nat) : ℝ) / (D : ℝ) := by
      rw [Nat.cast_sub (by omega : X ≤ D)]
      simp only [x]; field_simp [hDR.ne']
    have h1x_ne : 1 - x ≠ 0 := by rw [h1x]; exact div_ne_zero hDXR.ne' hDR.ne'
    simp only [hDX_ne, ↓reduceIte, persp, h1x_ne]
    have harg : (((D - X) * j.val - g : Nat) : ℝ) / (20 * ((D - X : Nat) : ℝ)) =
        ((1 - x) * v - (g : ℝ) / (20 * (D : ℝ))) / (1 - x) := by
      rw [Nat.cast_sub hg_le_dx, Nat.cast_mul, h1x, hv_eq]
      field_simp [hDXR.ne', hDR.ne']
    rw [harg, h1x]
    simp only [J]
    field_simp [hDR.ne']
  have hFjR : (lane (getF j.val) idx : ℝ) = (SCORE_UNIT : ℝ) * J v :=
    lane_getF_eq_costJ m τ e j
  have hgap : postGap J x (min (t * v) (x * (1 - v))) v / t =
      ((lane b1 idx : ℝ) + (lane b2 idx : ℝ) - (D : ℝ) * (lane (getF j.val) idx : ℝ)) /
        ((T : ℝ) * (SCORE_UNIT : ℝ)) := by
    rw [hgR, postGap, hp1, hp2, hFjR]
    simp only [t]
    have hSU_ne : (SCORE_UNIT : ℝ) ≠ 0 := by rw [hSUR]; norm_num
    field_simp [hDR.ne', hTR.ne', hSU_ne]
  dsimp only
  rw [hgap]
  have hdenomR : (denom : ℝ) = 4000000000 * (T : ℝ) := by simp [denom]
  have hrkR : (rk : ℝ) = 1000 * (rNum : ℝ) := by simp [rk]
  have hbkrkdR : (bkrkd : ℝ) = (kNum : ℝ) * 1000000 * (T : ℝ) + 1000 * (rNum : ℝ) * (D : ℝ) := by
    simp [bkrkd, rk]
  rw [hdenomR, hrkR, hbkrkdR, hFjR, hSUR] at hleR
  rw [hFjR, hSUR, hSCR, hRDR]
  have hpos : (0 : ℝ) < 40000000000000000000 * (T : ℝ) := by positivity
  rw [← sub_nonneg]
  apply nonneg_of_mul_nonneg_left _ hpos
  have hring :
      ((kNum : ℝ) / 1000 * J v -
        (rNum : ℝ) / 1000000 *
          (((lane b1 idx : ℝ) + (lane b2 idx : ℝ) - (D : ℝ) * (40000000000 * J v)) /
            ((T : ℝ) * 40000000000)) -
        (((lane ap idx : ℝ) - (OFF : ℝ)) / 10000000000 +
          ((lane bs idx : ℝ) - (OFF : ℝ)) / 10000000000 * (j.val : ℝ))) *
        (40000000000000000000 * (T : ℝ)) =
      ((1 + (j.val : ℝ)) * (4000000000 * (T : ℝ)) * (OFF : ℝ) +
        ((kNum : ℝ) * 1000000 * (T : ℝ) + 1000 * (rNum : ℝ) * (D : ℝ)) * (40000000000 * J v)) -
      (((lane ap idx : ℝ) + (j.val : ℝ) * (lane bs idx : ℝ)) * (4000000000 * (T : ℝ)) +
        1000 * (rNum : ℝ) * ((lane b1 idx : ℝ) + (lane b2 idx : ℝ))) := by
    field_simp [hTR.ne']
    ring
  linarith only [hring, hleR]

/-! ### 3. `checkPath` and `checkCover` soundness -/

noncomputable def pathVal (p : PathCert) (t : ℝ) : ℝ :=
  if p.isW then ((p.cn : ℝ) / (p.cd : ℝ)) * (1 - t)
  else ((p.cn : ℝ) / (p.cd : ℝ)) * t

private lemma checkNoCross_sound (t0n t0d t1n t1d cn cd : Nat) :
    ∀ n, checkNoCross t0n t0d t1n t1d cn cd n = true →
      ∀ k, 1 ≤ k → k ≤ n → checkNoCrossOne t0n t0d t1n t1d cn cd k = true
  | 0, _, _, hk1, hkn => by omega
  | n + 1, h, k, hk1, hkn => by
    simp only [checkNoCross, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · exact h.1
    · exact checkNoCross_sound t0n t0d t1n t1d cn cd n h.2 k hk1 (by omega)

lemma checkPaths_sound (kNum etaNum wNum rNum t0n t0d t1n t1d : Nat) :
    ∀ ps, checkPaths kNum etaNum wNum rNum t0n t0d t1n t1d ps = true →
      ∀ p ∈ ps, checkPath kNum etaNum wNum rNum t0n t0d t1n t1d p = true
  | [], _, _, hp => by simp at hp
  | p :: ps, h, q, hq => by
    simp only [checkPaths, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact h.1
    · exact checkPaths_sound _ _ _ _ _ _ _ _ ps h.2 q hmem

lemma hasPath_sound (isW : Bool) (cn cd : Nat) :
    ∀ ps, hasPath isW cn cd ps = true →
      ∃ p ∈ ps, p.isW = isW ∧ p.cn = cn ∧ p.cd = cd
  | [], h => by simp [hasPath] at h
  | p :: ps, h => by
    simp only [hasPath, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hw, hcn⟩, hcd⟩ | hrest
    · exact ⟨p, List.mem_cons_self, hw, nat_beq_true hcn, nat_beq_true hcd⟩
    · obtain ⟨q, hq, h1, h2, h3⟩ := hasPath_sound isW cn cd ps hrest
      exact ⟨q, List.mem_cons_of_mem _ hq, h1, h2, h3⟩

lemma checkMeshCover_sound (etaNum t0n t0d : Nat) (ps : List PathCert) :
    ∀ n, checkMeshCover etaNum t0n t0d ps n = true →
      ∀ j, 1 ≤ j → j ≤ n →
        j * 1000 ≤ etaNum * (20 - j) ∨
        (t0d - t0n) * (20 - j) ≤ t0n * j ∨
        hasPath false j (20 - j) ps = true
  | 0, _, _, h1, h2 => by omega
  | n + 1, h, j, h1, h2 => by
    simp only [checkMeshCover, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases eq_or_lt_of_le h2 with rfl | hlt
    · rcases h.1 with (ha | hb) | hc
      · exact Or.inl (nat_ble_true ha)
      · exact Or.inr (Or.inl (nat_ble_true hb))
      · exact Or.inr (Or.inr hc)
    · exact checkMeshCover_sound etaNum t0n t0d ps n h.2 j h1 (by omega)

set_option maxHeartbeats 800000 in
lemma checkPath_sound {kNum etaNum wNum rNum t0n t0d t1n t1d : Nat} {p : PathCert}
    (ht0d : 0 < t0d) (ht1d : 0 < t1d)
    (ht01 : t0n * t1d ≤ t1n * t0d) (ht1_le : 100 * t1n ≤ 66 * t1d)
    (hk : kNum ≤ 1000) (hr : rNum ≤ R_DEN) (hw : wNum ≤ 500)
    (hp : checkPath kNum etaNum wNum rNum t0n t0d t1n t1d p = true) :
    let a_hat : ℝ := (wNum : ℝ) / 1000
    let η : ℝ := (etaNum : ℝ) / 1000
    let κ : ℝ := (kNum : ℝ) / 1000
    let rr : ℝ := (rNum : ℝ) / (R_DEN : ℝ)
    let t₀ : ℝ := (t0n : ℝ) / (t0d : ℝ)
    let t₁ : ℝ := (t1n : ℝ) / (t1d : ℝ)
    LanesLt 112 (2 ^ 38) p.ap ∧
    LanesLt 112 (2 ^ 38) p.bs ∧
    p.zL ≤ p.zR ∧ p.zR ≤ COORD ∧
    ((p.zR : ℝ) / (COORD : ℝ) ≤ a_hat ∨ a_hat ≤ (p.zL : ℝ) / (COORD : ℝ)) ∧
    ((p.zR : ℝ) / (COORD : ℝ) ≤ 1 - a_hat ∨ 1 - a_hat ≤ (p.zL : ℝ) / (COORD : ℝ)) ∧
    ∀ t : ℝ, 0 < t → t₀ ≤ t → t ≤ t₁ →
      0 ≤ pathVal p t ∧ pathVal p t ≤ 1 - t ∧
      (p.zL : ℝ) / (COORD : ℝ) ≤ pathVal p t / (1 - t) ∧
      pathVal p t / (1 - t) ≤ (p.zR : ℝ) / (COORD : ℝ) ∧
      ∀ (m : Fin 14) (τ : Fin 4) (e : Fin 2) (j : Fin 21),
        let idx := 8 * m.val + (2 * τ.val + e.val)
        let v := meshPoint j.val
        ((lane p.ap idx : ℝ) - (OFF : ℝ)) / (SCALE : ℝ) +
          (((lane p.bs idx : ℝ) - (OFF : ℝ)) / (SCALE : ℝ)) * (j.val : ℝ) ≤
          κ * costJ τ e (refinedQ m) v -
            rr * (postGap (costJ τ e (refinedQ m)) (pathVal p t)
              (excessGain t (pathVal p t) η v) v / t) := by
  dsimp only [checkPath] at hp
  simp only [Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨hcd_b, hzLR_b⟩, hzRC_b⟩, hap_b⟩, hbs_b⟩, hside_b⟩, hkind_b⟩, hend0_b⟩, hend1_b⟩
  have hcd : 0 < p.cd := nat_blt_true hcd_b
  have hzLR : p.zL ≤ p.zR := nat_ble_true hzLR_b
  have hzRC : p.zR ≤ COORD := nat_ble_true hzRC_b
  have hap : LanesLt 112 (2 ^ 38) p.ap := lanesLt_of_mask38_112 (nat_beq_true hap_b)
  have hbs : LanesLt 112 (2 ^ 38) p.bs := lanesLt_of_mask38_112 (nat_beq_true hbs_b)
  have hCR : (COORD : ℝ) = 100000000 := by norm_num [COORD]
  have hCpos : (0 : ℝ) < (COORD : ℝ) := by rw [hCR]; norm_num
  have hwc_le : wNum * 100000 ≤ COORD := by
    change wNum * 100000 ≤ 100000000; omega
  have hside :
      ((p.zR : ℝ) / (COORD : ℝ) ≤ (wNum : ℝ) / 1000 ∨
        (wNum : ℝ) / 1000 ≤ (p.zL : ℝ) / (COORD : ℝ)) ∧
      ((p.zR : ℝ) / (COORD : ℝ) ≤ 1 - (wNum : ℝ) / 1000 ∨
        1 - (wNum : ℝ) / 1000 ≤ (p.zL : ℝ) / (COORD : ℝ)) := by
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hside_b
    rcases hside_b with hw0 | ⟨hs1, hs2⟩
    · have hw0' : wNum = 0 := nat_beq_true hw0
      rw [hw0']
      refine ⟨Or.inr (by simp; positivity), Or.inl ?_⟩
      simp only [Nat.cast_zero, zero_div, sub_zero]
      exact (div_le_one hCpos).mpr (by exact_mod_cast hzRC)
    · have hwcR : ((wNum * 100000 : Nat) : ℝ) / (COORD : ℝ) = (wNum : ℝ) / 1000 := by
        rw [hCR]; push_cast; ring
      have hwcR' : ((COORD - wNum * 100000 : Nat) : ℝ) / (COORD : ℝ) = 1 - (wNum : ℝ) / 1000 := by
        rw [Nat.cast_sub hwc_le, hCR]; push_cast; ring
      constructor
      · rcases hs1 with h1 | h1
        · left; rw [← hwcR]; exact div_le_div_of_nonneg_right (by exact_mod_cast nat_ble_true h1) hCpos.le
        · right; rw [← hwcR]; exact div_le_div_of_nonneg_right (by exact_mod_cast nat_ble_true h1) hCpos.le
      · rcases hs2 with h2 | h2
        · left; rw [← hwcR']; exact div_le_div_of_nonneg_right (by exact_mod_cast nat_ble_true h2) hCpos.le
        · right; rw [← hwcR']; exact div_le_div_of_nonneg_right (by exact_mod_cast nat_ble_true h2) hCpos.le
  obtain ⟨ht1s_pos, htx1_le, _, hend1⟩ := checkEnd_sound hk hr hap hbs hend1_b
  have ht0dR : (0 : ℝ) < (t0d : ℝ) := by exact_mod_cast ht0d
  have ht1dR : (0 : ℝ) < (t1d : ℝ) := by exact_mod_cast ht1d
  have hcdR : (0 : ℝ) < (p.cd : ℝ) := by exact_mod_cast hcd
  have ht1n_lt : t1n < t1d := by omega
  have ht0n_lt : t0n < t0d := by
    by_contra hge
    have h1 : t0d * t1d ≤ t0n * t1d := Nat.mul_le_mul_right _ (by omega)
    have h2 : t1n * t0d < t1d * t0d := Nat.mul_lt_mul_of_pos_right ht1n_lt ht0d
    rw [Nat.mul_comm t1d t0d] at h2
    omega
  set t₀ : ℝ := (t0n : ℝ) / (t0d : ℝ)
  set t₁ : ℝ := (t1n : ℝ) / (t1d : ℝ)
  set η : ℝ := (etaNum : ℝ) / 1000
  set κ : ℝ := (kNum : ℝ) / 1000
  set rr : ℝ := (rNum : ℝ) / (R_DEN : ℝ)
  have ht0_nn : 0 ≤ t₀ := by positivity
  have ht01R : t₀ ≤ t₁ := by
    dsimp [t₀, t₁]; rw [div_le_div_iff₀ ht0dR ht1dR]; exact_mod_cast ht01
  have ht1_lt1 : t₁ < 1 := by
    dsimp [t₁]; rw [div_lt_one ht1dR]; exact_mod_cast ht1n_lt
  have hη_nn : 0 ≤ η := by positivity
  have hrr_nn : 0 ≤ rr := by positivity
  have hd1R : (0 : ℝ) < (p.d1 : ℝ) := by
    have : 0 < p.d1 := by omega
    exact_mod_cast this
  -- Establish path properties uniformly for both isW = true and isW = false
  have hprops :
      (∃ c₀ c₁ : ℝ, ∀ s ∈ Set.Icc t₀ t₁, pathVal p s = c₀ + c₁ * s) ∧
      (∀ s ∈ Set.Icc t₀ t₁, 0 ≤ pathVal p s ∧ pathVal p s ≤ 1 - s) ∧
      (∀ s ∈ Set.Icc t₀ t₁,
        (p.zL : ℝ) / (COORD : ℝ) ≤ pathVal p s / (1 - s) ∧
        pathVal p s / (1 - s) ≤ (p.zR : ℝ) / (COORD : ℝ)) ∧
      (∀ s ∈ Set.Icc t₀ t₁, ∀ j : Fin 21,
        excessGain s (pathVal p s) η (meshPoint j.val) =
          min (s * meshPoint j.val) (pathVal p s * (1 - meshPoint j.val))) ∧
      (∀ j : Fin 21, ∃ c₀ c₁ : ℝ, ∀ s ∈ Set.Icc t₀ t₁,
        min (s * meshPoint j.val) (pathVal p s * (1 - meshPoint j.val)) = c₀ + c₁ * s) ∧
      ((p.t1s : ℝ) / (p.d1 : ℝ) = t₁ ∧ (p.x1s : ℝ) / (p.d1 : ℝ) = pathVal p t₁) ∧
      (t0n ≠ 0 → 0 < p.d0 ∧ (p.t0s : ℝ) / (p.d0 : ℝ) = t₀ ∧
        (p.x0s : ℝ) / (p.d0 : ℝ) = pathVal p t₀) := by
    cases hW : p.isW
    · -- propT: x(s) = (cn/cd) * s
      rw [hW] at hkind_b
      simp only [cond_false, Bool.and_eq_true, Bool.or_eq_true] at hkind_b
      rcases hkind_b with ⟨⟨⟨⟨⟨he0, ht1eq_b⟩, hx1eq_b⟩, hzL_b⟩, hzR_b⟩, heta_b⟩
      have ht1eq : (p.t1s : ℝ) / (p.d1 : ℝ) = t₁ := by
        dsimp [t₁]; rw [div_eq_div_iff hd1R.ne' ht1dR.ne']
        exact_mod_cast nat_beq_true ht1eq_b
      have hx1eq : (p.x1s : ℝ) / (p.d1 : ℝ) = ((p.cn : ℝ) / (p.cd : ℝ)) * t₁ := by
        have h1 : (p.x1s : ℝ) * (p.cd : ℝ) = (p.t1s : ℝ) * (p.cn : ℝ) := by
          exact_mod_cast nat_beq_true hx1eq_b
        rw [← ht1eq]
        field_simp [hd1R.ne', hcdR.ne']
        linarith
      have hpv : ∀ s, pathVal p s = ((p.cn : ℝ) / (p.cd : ℝ)) * s := fun s => by
        simp [pathVal, hW]
      have hc_nn : 0 ≤ (p.cn : ℝ) / (p.cd : ℝ) := by positivity
      have hx1_le : ((p.cn : ℝ) / (p.cd : ℝ)) * t₁ ≤ 1 - t₁ := by
        rw [← hx1eq, ← ht1eq]
        have : (p.t1s : ℝ) + (p.x1s : ℝ) ≤ (p.d1 : ℝ) := by exact_mod_cast htx1_le
        rw [le_sub_iff_add_le, ← add_div, div_le_one hd1R]
        linarith
      refine ⟨⟨0, (p.cn : ℝ) / (p.cd : ℝ), fun s _ => by rw [hpv]; ring⟩,
        fun s hs => ?_, fun s hs => ?_, fun s hs j => ?_, fun j => ?_,
        ⟨ht1eq, by rw [hpv]; exact hx1eq⟩, fun ht0ne => ?_⟩
      · rw [hpv]
        have hs0 : 0 ≤ s := ht0_nn.trans hs.1
        refine ⟨mul_nonneg hc_nn hs0, ?_⟩
        linarith only [mul_le_mul_of_nonneg_left hs.2 hc_nn, hx1_le, hs.2]
      · rw [hpv]
        have h1s : 0 < 1 - s := by linarith [hs.2, ht1_lt1]
        have h1t0 : 0 < 1 - t₀ := by linarith [ht01R, ht1_lt1]
        have h1t1 : 0 < 1 - t₁ := by linarith [ht1_lt1]
        have hzL_t0 : (p.zL : ℝ) / (COORD : ℝ) ≤ ((p.cn : ℝ) / (p.cd : ℝ)) * t₀ / (1 - t₀) := by
          have hn : (p.zL : ℝ) * ((t0d : ℝ) - (t0n : ℝ)) * (p.cd : ℝ) ≤
              (COORD : ℝ) * (t0n : ℝ) * (p.cn : ℝ) := by
            have := nat_ble_true hzL_b
            have hcast : ((p.zL * (t0d - t0n) * p.cd : Nat) : ℝ) ≤
                ((COORD * t0n * p.cn : Nat) : ℝ) := by exact_mod_cast this
            simpa [Nat.cast_sub ht0n_lt.le] using hcast
          have h1t0' : 1 - t₀ = ((t0d : ℝ) - (t0n : ℝ)) / (t0d : ℝ) := by
            dsimp [t₀]; field_simp [ht0dR.ne']
          rw [h1t0']
          dsimp [t₀]
          have hsub_pos : 0 < (t0d : ℝ) - (t0n : ℝ) := by
            have : (t0n : ℝ) < (t0d : ℝ) := by exact_mod_cast ht0n_lt
            linarith
          rw [div_le_div_iff₀ hCpos (div_pos hsub_pos ht0dR)]
          field_simp [ht0dR.ne', hcdR.ne']
          linarith only [hn]
        have hzR_t1 : ((p.cn : ℝ) / (p.cd : ℝ)) * t₁ / (1 - t₁) ≤ (p.zR : ℝ) / (COORD : ℝ) := by
          have hn : (COORD : ℝ) * (t1n : ℝ) * (p.cn : ℝ) ≤
              (p.zR : ℝ) * ((t1d : ℝ) - (t1n : ℝ)) * (p.cd : ℝ) := by
            have := nat_ble_true hzR_b
            have hcast : ((COORD * t1n * p.cn : Nat) : ℝ) ≤
                ((p.zR * (t1d - t1n) * p.cd : Nat) : ℝ) := by exact_mod_cast this
            simpa [Nat.cast_sub ht1n_lt.le] using hcast
          have h1t1' : 1 - t₁ = ((t1d : ℝ) - (t1n : ℝ)) / (t1d : ℝ) := by
            dsimp [t₁]; field_simp [ht1dR.ne']
          rw [h1t1']
          dsimp [t₁]
          have hsub_pos : 0 < (t1d : ℝ) - (t1n : ℝ) := by
            have : (t1n : ℝ) < (t1d : ℝ) := by exact_mod_cast ht1n_lt
            linarith
          rw [div_le_div_iff₀ (div_pos hsub_pos ht1dR) hCpos]
          field_simp [ht1dR.ne', hcdR.ne']
          linarith only [hn]
        have hmono1 : ((p.cn : ℝ) / (p.cd : ℝ)) * t₀ / (1 - t₀) ≤
            ((p.cn : ℝ) / (p.cd : ℝ)) * s / (1 - s) := by
          rw [div_le_div_iff₀ h1t0 h1s]
          have hmul := mul_le_mul_of_nonneg_left hs.1 hc_nn
          linarith only [hmul]
        have hmono2 : ((p.cn : ℝ) / (p.cd : ℝ)) * s / (1 - s) ≤
            ((p.cn : ℝ) / (p.cd : ℝ)) * t₁ / (1 - t₁) := by
          rw [div_le_div_iff₀ h1s h1t1]
          have hmul := mul_le_mul_of_nonneg_left hs.2 hc_nn
          linarith only [hmul]
        exact ⟨hzL_t0.trans hmono1, hmono2.trans hzR_t1⟩
      · rw [hpv]
        have hs0 : 0 ≤ s := ht0_nn.trans hs.1
        have hv0 : 0 ≤ meshPoint j.val := by simp [meshPoint, meshN]; positivity
        rcases heta_b with hcn0 | heta_le
        · have : p.cn = 0 := nat_beq_true hcn0
          simp only [this, Nat.cast_zero, zero_div, zero_mul]
          rw [excessGain_zero_x hs0 hv0, min_eq_right (mul_nonneg hs0 hv0)]
        · have hle : η ≤ (p.cn : ℝ) / (p.cd : ℝ) := by
            dsimp [η]; rw [div_le_div_iff₀ (by norm_num) hcdR]
            exact_mod_cast nat_ble_true heta_le
          exact excessGain_eq_basic_of_ge hη_nn (mul_le_mul_of_nonneg_right hle hs0) hv0
      · refine ⟨0, min (meshPoint j.val) (((p.cn : ℝ) / (p.cd : ℝ)) * (1 - meshPoint j.val)),
          fun s hs => ?_⟩
        have hs0 : 0 ≤ s := ht0_nn.trans hs.1
        rw [hpv, zero_add, min_mul_of_nonneg _ _ hs0]
        congr 1 <;> ring
      · simp only [Bool.or_eq_true] at hend0_b
        have hend0' : checkEnd p.d0 p.t0s p.x0s kNum rNum p.ap p.bs = true := by
          rcases hend0_b with h0 | h0
          · exact absurd (nat_beq_true h0) ht0ne
          · exact h0
        obtain ⟨ht0s_pos, htx0_le, _, _⟩ := checkEnd_sound hk hr hap hbs hend0'
        have hd0 : 0 < p.d0 := by omega
        have hd0R : (0 : ℝ) < (p.d0 : ℝ) := by exact_mod_cast hd0
        rcases he0 with h0 | ⟨ht0eq_b, hx0eq_b⟩
        · exact absurd (nat_beq_true h0) ht0ne
        · have ht0eq : (p.t0s : ℝ) / (p.d0 : ℝ) = t₀ := by
            dsimp [t₀]; rw [div_eq_div_iff hd0R.ne' ht0dR.ne']
            exact_mod_cast nat_beq_true ht0eq_b
          have hx0eq : (p.x0s : ℝ) / (p.d0 : ℝ) = pathVal p t₀ := by
            rw [hpv, ← ht0eq]
            have h1 : (p.x0s : ℝ) * (p.cd : ℝ) = (p.t0s : ℝ) * (p.cn : ℝ) := by
              exact_mod_cast nat_beq_true hx0eq_b
            field_simp [hd0R.ne', hcdR.ne']; linarith
          exact ⟨hd0, ht0eq, hx0eq⟩
    · -- propW: x(s) = (cn/cd) * (1 - s)
      rw [hW] at hkind_b
      simp only [cond_true, Bool.and_eq_true, Bool.or_eq_true] at hkind_b
      rcases hkind_b with ⟨⟨⟨⟨⟨⟨⟨hcn_le_b, he0⟩, ht1eq_b⟩, hx1eq_b⟩, hzL_b⟩, hzR_b⟩, heta_b⟩, hnc_b⟩
      have hcn_le : p.cn ≤ p.cd := nat_ble_true hcn_le_b
      set c : ℝ := (p.cn : ℝ) / (p.cd : ℝ)
      have hc0 : 0 ≤ c := by positivity
      have hc1 : c ≤ 1 := (div_le_one hcdR).mpr (by exact_mod_cast hcn_le)
      have hpv : ∀ s, pathVal p s = c * (1 - s) := fun s => by simp [pathVal, hW, c]
      have ht1eq : (p.t1s : ℝ) / (p.d1 : ℝ) = t₁ := by
        dsimp [t₁]; rw [div_eq_div_iff hd1R.ne' ht1dR.ne']
        exact_mod_cast nat_beq_true ht1eq_b
      have hx1eq : (p.x1s : ℝ) / (p.d1 : ℝ) = c * (1 - t₁) := by
        have h1 : (p.x1s : ℝ) * (p.cd : ℝ) = ((p.d1 : ℝ) - (p.t1s : ℝ)) * (p.cn : ℝ) := by
          have hcast : ((p.x1s * p.cd : Nat) : ℝ) = (((p.d1 - p.t1s) * p.cn : Nat) : ℝ) := by
            exact_mod_cast nat_beq_true hx1eq_b
          simpa [Nat.cast_sub (show p.t1s ≤ p.d1 by omega)] using hcast
        rw [← ht1eq]; dsimp [c]
        field_simp [hd1R.ne', hcdR.ne']; linarith
      refine ⟨⟨c, -c, fun s _ => by rw [hpv]; ring⟩,
        fun s hs => ?_, fun s hs => ?_, fun s hs j => ?_, fun j => ?_,
        ⟨ht1eq, by rw [hpv]; exact hx1eq⟩, fun ht0ne => ?_⟩
      · rw [hpv]
        have h1s : 0 ≤ 1 - s := by linarith [hs.2, ht1_lt1]
        exact ⟨mul_nonneg hc0 h1s, by linarith only [mul_le_mul_of_nonneg_right hc1 h1s]⟩
      · rw [hpv]
        have h1s : 1 - s ≠ 0 := by linarith [hs.2, ht1_lt1]
        rw [mul_div_cancel_right₀ c h1s]
        constructor
        · dsimp [c]; rw [div_le_div_iff₀ hCpos hcdR]
          have h : p.zL * p.cd ≤ COORD * p.cn := nat_ble_true hzL_b
          rw [Nat.mul_comm COORD p.cn] at h
          exact_mod_cast h
        · dsimp [c]; rw [div_le_div_iff₀ hcdR hCpos]
          have h : COORD * p.cn ≤ p.zR * p.cd := nat_ble_true hzR_b
          rw [Nat.mul_comm COORD p.cn] at h
          exact_mod_cast h
      · rw [hpv]
        have hv0 : 0 ≤ meshPoint j.val := by simp [meshPoint, meshN]; positivity
        have heta1 : η * t₁ ≤ c * (1 - t₁) := by
          have hcast : ((etaNum * t1n * p.cd : Nat) : ℝ) ≤
              ((p.cn * 1000 * (t1d - t1n) : Nat) : ℝ) := by
            exact_mod_cast nat_ble_true heta_b
          simp only [Nat.cast_mul, Nat.cast_sub ht1n_lt.le, Nat.cast_ofNat] at hcast
          dsimp [η, t₁, c]
          have h1 : 1 - (t1n : ℝ) / (t1d : ℝ) = ((t1d : ℝ) - (t1n : ℝ)) / (t1d : ℝ) := by
            field_simp [ht1dR.ne']
          rw [h1, div_mul_div_comm, div_mul_div_comm,
              div_le_div_iff₀ (by positivity) (by positivity)]
          have hm := mul_le_mul_of_nonneg_right hcast ht1dR.le
          linarith only [hm]
        have hetas : η * s ≤ c * (1 - s) := by
          have ha := mul_le_mul_of_nonneg_left hs.2 hη_nn
          have hb := mul_le_mul_of_nonneg_left (show 1 - t₁ ≤ 1 - s by linarith only [hs.2]) hc0
          linarith only [ha, hb, heta1]
        exact excessGain_eq_basic_of_ge hη_nn hetas hv0
      · by_cases hj0 : j.val = 0
        · refine ⟨0, 0, fun s hs => ?_⟩
          have h1s : 0 ≤ 1 - s := by linarith [hs.2, ht1_lt1]
          simp [hpv, hj0, meshPoint, min_eq_left (mul_nonneg hc0 h1s)]
        · by_cases hj20 : j.val = 20
          · refine ⟨0, 0, fun s hs => ?_⟩
            have hs0 : 0 ≤ s := ht0_nn.trans hs.1
            simp [hpv, hj20, meshPoint, meshN, min_eq_right hs0]
          · have hnc := checkNoCross_sound t0n t0d t1n t1d p.cn p.cd 19 hnc_b j.val
              (by omega) (by omega)
            simp only [checkNoCrossOne, Bool.or_eq_true] at hnc
            have hjle : j.val ≤ 20 := by omega
            have hv_eq : meshPoint j.val = (j.val : ℝ) / 20 := by simp [meshPoint, meshN]
            rcases hnc with hleft | hright
            · have hcast : ((t1n * j.val * p.cd : Nat) : ℝ) ≤
                  ((p.cn * (t1d - t1n) * (20 - j.val) : Nat) : ℝ) := by
                exact_mod_cast nat_ble_true hleft
              simp only [Nat.cast_mul, Nat.cast_sub ht1n_lt.le, Nat.cast_sub hjle,
                Nat.cast_ofNat] at hcast
              have hle1 : t₁ * (j.val : ℝ) ≤ c * (1 - t₁) * (20 - (j.val : ℝ)) := by
                dsimp [t₁, c]
                have h1 : 1 - (t1n : ℝ) / (t1d : ℝ) = ((t1d : ℝ) - (t1n : ℝ)) / (t1d : ℝ) := by
                  field_simp [ht1dR.ne']
                rw [h1]
                have hpos : (0 : ℝ) < (t1d : ℝ) * (p.cd : ℝ) := by positivity
                apply le_of_mul_le_mul_right _ hpos
                field_simp [ht1dR.ne', hcdR.ne']
                linarith
              refine ⟨0, meshPoint j.val, fun s hs => ?_⟩
              rw [hpv, zero_add, mul_comm (meshPoint j.val) s]
              apply min_eq_left
              rw [hv_eq]
              have hjR : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
              have hj20R : (j.val : ℝ) ≤ 20 := by exact_mod_cast hjle
              have hs_le : s * (j.val : ℝ) ≤ c * (1 - s) * (20 - (j.val : ℝ)) := by
                have ha := mul_le_mul_of_nonneg_right hs.2 hjR
                have hb := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (show 1 - t₁ ≤ 1 - s by linarith only [hs.2]) hc0)
                  (show 0 ≤ 20 - (j.val : ℝ) by linarith only [hj20R])
                linarith only [ha, hle1, hb]
              linarith
            · have hcast : ((p.cn * (t0d - t0n) * (20 - j.val) : Nat) : ℝ) ≤
                  ((t0n * j.val * p.cd : Nat) : ℝ) := by
                exact_mod_cast nat_ble_true hright
              simp only [Nat.cast_mul, Nat.cast_sub ht0n_lt.le, Nat.cast_sub hjle,
                Nat.cast_ofNat] at hcast
              have hle0 : c * (1 - t₀) * (20 - (j.val : ℝ)) ≤ t₀ * (j.val : ℝ) := by
                dsimp [t₀, c]
                have h1 : 1 - (t0n : ℝ) / (t0d : ℝ) = ((t0d : ℝ) - (t0n : ℝ)) / (t0d : ℝ) := by
                  field_simp [ht0dR.ne']
                rw [h1]
                have hpos : (0 : ℝ) < (t0d : ℝ) * (p.cd : ℝ) := by positivity
                apply le_of_mul_le_mul_right _ hpos
                field_simp [ht0dR.ne', hcdR.ne']
                linarith
              refine ⟨c * (1 - meshPoint j.val), -(c * (1 - meshPoint j.val)), fun s hs => ?_⟩
              rw [hpv]
              have hjR : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
              have hj20R : (j.val : ℝ) ≤ 20 := by exact_mod_cast hjle
              have hs_le : c * (1 - s) * (20 - (j.val : ℝ)) ≤ s * (j.val : ℝ) := by
                have ha := mul_le_mul_of_nonneg_right hs.1 hjR
                have hb := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (show 1 - s ≤ 1 - t₀ by linarith only [hs.1]) hc0)
                  (show 0 ≤ 20 - (j.val : ℝ) by linarith only [hj20R])
                linarith only [ha, hle0, hb]
              rw [min_eq_right (by rw [hv_eq]; linarith)]
              ring
      · simp only [Bool.or_eq_true] at hend0_b
        have hend0' : checkEnd p.d0 p.t0s p.x0s kNum rNum p.ap p.bs = true := by
          rcases hend0_b with h0 | h0
          · exact absurd (nat_beq_true h0) ht0ne
          · exact h0
        obtain ⟨ht0s_pos, htx0_le, _, _⟩ := checkEnd_sound hk hr hap hbs hend0'
        have hd0 : 0 < p.d0 := by omega
        have hd0R : (0 : ℝ) < (p.d0 : ℝ) := by exact_mod_cast hd0
        rcases he0 with h0 | ⟨ht0eq_b, hx0eq_b⟩
        · exact absurd (nat_beq_true h0) ht0ne
        · have ht0eq : (p.t0s : ℝ) / (p.d0 : ℝ) = t₀ := by
            dsimp [t₀]; rw [div_eq_div_iff hd0R.ne' ht0dR.ne']
            exact_mod_cast nat_beq_true ht0eq_b
          have hx0eq : (p.x0s : ℝ) / (p.d0 : ℝ) = pathVal p t₀ := by
            rw [hpv, ← ht0eq]; dsimp [c]
            have hcast : ((p.x0s * p.cd : Nat) : ℝ) = (((p.d0 - p.t0s) * p.cn : Nat) : ℝ) := by
              exact_mod_cast nat_beq_true hx0eq_b
            simp only [Nat.cast_mul, Nat.cast_sub (show p.t0s ≤ p.d0 by omega)] at hcast
            field_simp [hd0R.ne', hcdR.ne']; linarith
          exact ⟨hd0, ht0eq, hx0eq⟩
  rcases hprops with ⟨hx_aff, hx_bd, hz_bd, heg_eq, hg_aff, ⟨ht1eq, hx1eq⟩, he0_eq⟩
  refine ⟨hap, hbs, hzLR, hzRC, hside.1, hside.2, fun t ht_pos ht0t htt1 => ?_⟩
  have ht_mem : t ∈ Set.Icc t₀ t₁ := ⟨ht0t, htt1⟩
  refine ⟨(hx_bd t ht_mem).1, (hx_bd t ht_mem).2, (hz_bd t ht_mem).1, (hz_bd t ht_mem).2,
    fun m τ e j => ?_⟩
  dsimp only
  rw [heg_eq t ht_mem j]
  set v := meshPoint j.val
  have hv0 : 0 ≤ v := by simp [v, meshPoint, meshN]; positivity
  have hv1 : v ≤ 1 := by
    simp only [v, meshPoint, meshN, Nat.cast_ofNat]
    rw [div_le_one (by norm_num)]; exact_mod_cast (show j.val ≤ 20 by omega)
  have hJ := costJ_convexOn τ e (refinedQ_mem_Icc m)
  let gfn : ℝ → ℝ := fun s => min (s * v) (pathVal p s * (1 - v))
  have hx_bd' : ∀ s ∈ Set.Icc t₀ t₁, 0 ≤ pathVal p s ∧ pathVal p s ≤ 1 := fun s hs =>
    ⟨(hx_bd s hs).1, by linarith [(hx_bd s hs).2, ht0_nn, hs.1]⟩
  have hg_bd : ∀ s ∈ Set.Icc t₀ t₁,
      0 ≤ gfn s ∧ gfn s ≤ pathVal p s * (1 - v) ∧ gfn s ≤ (1 - pathVal p s) * v := by
    intro s hs
    have hs0 : 0 ≤ s := ht0_nn.trans hs.1
    obtain ⟨hxs0, hxs1⟩ := hx_bd s hs
    refine ⟨le_min (mul_nonneg hs0 hv0) (mul_nonneg hxs0 (by linarith)),
      min_le_right _ _, (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (by linarith only [hxs1]) hv0)⟩
  have he1 := hend1 m τ e j
  dsimp only at he1
  rw [ht1eq, hx1eq] at he1
  by_cases ht0z : t0n = 0
  · have ht0_eq0 : t₀ = 0 := by simp [t₀, ht0z]
    rw [ht0_eq0] at hx_aff hx_bd' hg_bd
    have hg_aff0 := hg_aff j
    rw [ht0_eq0] at hg_aff0
    have hg0 : gfn 0 = 0 := by
      have h0 : 0 ≤ pathVal p 0 := (hx_bd' 0 ⟨le_rfl, ht_pos.le.trans htt1⟩).1
      simp [gfn, min_eq_left (mul_nonneg h0 (by linarith : 0 ≤ 1 - v))]
    have hdiv := postGap_div_t_le_of_zero hJ ht_pos htt1 hv0 hv1 hx_aff hg_aff0 hx_bd' hg_bd hg0
    linarith only [he1, mul_le_mul_of_nonneg_left hdiv hrr_nn]
  · have ht0_pos : 0 < t₀ := by
      dsimp [t₀]; exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero ht0z) ht0dR
    simp only [Bool.or_eq_true] at hend0_b
    have hend0' : checkEnd p.d0 p.t0s p.x0s kNum rNum p.ap p.bs = true := by
      rcases hend0_b with h0 | h0
      · exact absurd (nat_beq_true h0) ht0z
      · exact h0
    obtain ⟨_, _, _, hend0⟩ := checkEnd_sound hk hr hap hbs hend0'
    obtain ⟨_, ht0eq, hx0eq⟩ := he0_eq ht0z
    have he0 := hend0 m τ e j
    dsimp only at he0
    rw [ht0eq, hx0eq] at he0
    have hdiv := postGap_div_t_le_of_pos hJ ht0_pos ht0t htt1 hv0 hv1 hx_aff (hg_aff j) hx_bd' hg_bd
    rcases le_total (postGap (costJ τ e (refinedQ m)) (pathVal p t₀) (gfn t₀) v / t₀)
        (postGap (costJ τ e (refinedQ m)) (pathVal p t₁) (gfn t₁) v / t₁) with hle | hle
    · rw [max_eq_right hle] at hdiv; linarith only [he1, mul_le_mul_of_nonneg_left hdiv hrr_nn]
    · rw [max_eq_left hle] at hdiv
      dsimp only [gfn] at hdiv
      rw [show (kNum : ℝ) / 1000 = κ from rfl, show (rNum : ℝ) / (R_DEN : ℝ) = rr from rfl,
          show meshPoint j.val = v from rfl] at he0
      rw [show meshPoint j.val = v from rfl] at hdiv
      exact he0.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hdiv hrr_nn)
        (κ * costJ τ e (refinedQ m) v))

end UL.Proof_clm_e3
