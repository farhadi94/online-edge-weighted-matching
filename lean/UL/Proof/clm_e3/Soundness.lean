import UL.Proof.clm_e3.SoundPath
import UL.Proof.clm_e3.SoundSupp
set_option autoImplicit false

namespace UL.Proof_clm_e3

/-! ### 6. Main soundness theorem `checkSeg_sound` -/

private lemma knotC_lanes {apa bpa bma lm um : Nat}
    (hapa : LanesLt 8 (2 ^ 38) apa) (hbpa : LanesLt 8 (2 ^ 38) bpa)
    (hbma : LanesLt 8 (2 ^ 38) bma) (hlm : lm ≤ 20 * COORD) (hum : um ≤ 20 * COORD) :
    LanesLt 8 (2 ^ 71) (apa * COORD + bpa * lm) ∧
    LanesLt 8 (2 ^ 71) (OFF8 * COORD + bma * um) ∧
    ∀ k < 8,
      lane (apa * COORD + bpa * lm) k = lane apa k * COORD + lane bpa k * lm ∧
      lane (OFF8 * COORD + bma * um) k = OFF * COORD + lane bma k * um := by
  have hC : COORD = 100000000 := rfl
  have hOFF : OFF = 137438953472 := rfl
  have hoff8 := off8_lanes
  have hp1 := lanesLt_mul_right hapa (c := COORD) (by rw [hC]; omega)
  have hp2 := lanesLt_mul_right hbpa (c := lm) (by omega)
  have hp := lanesLt_add hp1.1 hp2.1 (by rw [hC]; omega)
  have hn1 := lanesLt_mul_right hoff8.1 (c := COORD) (by rw [hC, hOFF]; omega)
  have hn2 := lanesLt_mul_right hbma (c := um) (by omega)
  have hn := lanesLt_add hn1.1 hn2.1 (by rw [hC, hOFF]; omega)
  refine ⟨lanesLt_mono hp.1 (by rw [hC]; omega),
          lanesLt_mono hn.1 (by rw [hC, hOFF]; omega), fun k hk => ?_⟩
  rw [hp.2 k hk, hp1.2 k hk, hp2.2 k hk, hn.2 k hk, hn1.2 k hk, hoff8.2 k hk, hn2.2 k hk]
  exact ⟨rfl, rfl⟩

private lemma midC_lanes {apa bpa bma apb bpb bmb la ua lb ub : Nat}
    (hapa : LanesLt 8 (2 ^ 38) apa) (hbpa : LanesLt 8 (2 ^ 38) bpa)
    (hbma : LanesLt 8 (2 ^ 38) bma) (hapb : LanesLt 8 (2 ^ 38) apb)
    (hbpb : LanesLt 8 (2 ^ 38) bpb) (hbmb : LanesLt 8 (2 ^ 38) bmb)
    (hla : la ≤ 20 * COORD) (hua : ua ≤ 20 * COORD)
    (hlb : lb ≤ 20 * COORD) (hub : ub ≤ 20 * COORD) :
    LanesLt 8 (2 ^ 71) ((apa + apb) * COORD + bpa * lb + bpb * la) ∧
    LanesLt 8 (2 ^ 71) (OFF8 * 200000000 + bma * ub + bmb * ua) ∧
    ∀ k < 8,
      lane ((apa + apb) * COORD + bpa * lb + bpb * la) k =
        (lane apa k + lane apb k) * COORD + lane bpa k * lb + lane bpb k * la ∧
      lane (OFF8 * 200000000 + bma * ub + bmb * ua) k =
        OFF * 200000000 + lane bma k * ub + lane bmb k * ua := by
  have hC : COORD = 100000000 := rfl
  have hOFF : OFF = 137438953472 := rfl
  have hoff8 := off8_lanes
  have hpa := lanesLt_add hapa hapb (by omega)
  have hp1 := lanesLt_mul_right hpa.1 (c := COORD) (by rw [hC]; omega)
  have hp2 := lanesLt_mul_right hbpa (c := lb) (by omega)
  have hp3 := lanesLt_mul_right hbpb (c := la) (by omega)
  have hp12 := lanesLt_add hp1.1 hp2.1 (by rw [hC]; omega)
  have hp := lanesLt_add hp12.1 hp3.1 (by rw [hC]; omega)
  have hn1 := lanesLt_mul_right hoff8.1 (c := 200000000) (by rw [hOFF]; omega)
  have hn2 := lanesLt_mul_right hbma (c := ub) (by omega)
  have hn3 := lanesLt_mul_right hbmb (c := ua) (by omega)
  have hn12 := lanesLt_add hn1.1 hn2.1 (by rw [hOFF]; omega)
  have hn := lanesLt_add hn12.1 hn3.1 (by rw [hOFF]; omega)
  refine ⟨lanesLt_mono hp.1 (by rw [hC]; omega),
          lanesLt_mono hn.1 (by rw [hOFF]; omega), fun k hk => ?_⟩
  rw [hp.2 k hk, hp12.2 k hk, hp1.2 k hk, hpa.2 k hk, hp2.2 k hk, hp3.2 k hk,
      hn.2 k hk, hn12.2 k hk, hn1.2 k hk, hoff8.2 k hk, hn2.2 k hk, hn3.2 k hk]
  exact ⟨rfl, rfl⟩

set_option maxHeartbeats 800000 in
theorem checkSeg_sound {kNum etaNum wNum alR beR t0n t0d t1n t1d : Nat} {sc : SegCert}
    (hchk : checkSeg kNum etaNum wNum alR beR t0n t0d t1n t1d sc = true)
    {t : ℝ} (ht_pos : 0 < t)
    (ht0 : (t0n : ℝ) / (t0d : ℝ) ≤ t) (ht1 : t ≤ (t1n : ℝ) / (t1d : ℝ))
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (7 / 2))
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ min 1 (((66 : ℝ) / 100) / (1 - t))) :
    let κ : ℝ := (kNum : ℝ) / 1000
    let η : ℝ := (etaNum : ℝ) / 1000
    ∃ (a_hat : ℝ) (c0 c1 α β : Fin 4 → Fin 2 → ℝ),
      0 ≤ a_hat ∧
      (0 < a_hat → a_hat ≤ 1 - ((66 : ℝ) / 100) / (1 - t) ∧ a_hat ≤ 1 / 2) ∧
      (∀ τ e, 0 ≤ α τ e ∧ 0 ≤ β τ e) ∧
      (∀ (τ : Fin 4) (e : Fin 2) (x : ℝ), 0 ≤ x → x ≤ 1 - t →
        ∀ (w : Fin 21 → ℝ), (∀ j, 0 ≤ w j) → (∑ j, w j = 1) →
          1 - Real.exp (-q) ≤ ∑ j : Fin 21, w j * meshPoint j.val →
          ∑ j : Fin 21, w j * meshPoint j.val ≤ min 1 q →
          let J : ℝ → ℝ := costJ τ e q
          let z : ℝ := x / (1 - t)
          c0 τ e + c1 τ e * z - α τ e * max (a_hat - z) 0 - β τ e * max (z - 1 + a_hat) 0 ≤
            ∑ j : Fin 21, w j * (κ * J (meshPoint j.val) -
              (1 - κ * t) * ((posteriorOp x t (smoothedControl t x η) 0 J (meshPoint j.val) -
                J (meshPoint j.val)) / t))) ∧
      0 ≤ muObj a_hat μ c0 c1 α β := by
  dsimp only [checkSeg] at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hhdr, hcov⟩, hpaths⟩, hkc⟩, hmc⟩
  -- Unpack header
  simp only [checkSegHeader, Bool.and_eq_true, Bool.or_eq_true] at hhdr
  rcases hhdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht0d_b, ht1d_b⟩, ht01_b⟩, _⟩, ht1M_b⟩, hk_b⟩, hr_b⟩,
    hr_lo_b⟩, hw_b⟩, hw_up_b⟩, hmuM_b⟩, hmu_lo_b⟩, halR_b⟩, hbeR_b⟩, _⟩
  have ht0d : 0 < t0d := nat_blt_true ht0d_b
  have ht1d : 0 < t1d := nat_blt_true ht1d_b
  have ht01 : t0n * t1d ≤ t1n * t0d := nat_ble_true ht01_b
  have ht1M : 100 * t1n ≤ 66 * t1d := nat_ble_true ht1M_b
  have hk : kNum ≤ 1000 := nat_ble_true hk_b
  have hr : sc.rNum ≤ R_DEN := nat_ble_true hr_b
  have hw : wNum ≤ 500 := nat_ble_true hw_b
  have hmuMax : sc.muMax ≤ COORD := nat_ble_true hmuM_b
  have halR : LanesLt 8 (2 ^ 16) alR := lanesLt_of_mask16_8 (nat_beq_true halR_b)
  have hbeR : LanesLt 8 (2 ^ 16) beR := lanesLt_of_mask16_8 (nat_beq_true hbeR_b)
  have ht1n_lt : t1n < t1d := by omega
  have ht0n_lt : t0n < t0d := by
    by_contra hge
    have h1 : t0d * t1d ≤ t0n * t1d := Nat.mul_le_mul_right _ (by omega)
    have h2 : t1n * t0d < t1d * t0d := Nat.mul_lt_mul_of_pos_right ht1n_lt ht0d
    rw [Nat.mul_comm t1d t0d] at h2
    omega
  have ht0dR : (0 : ℝ) < (t0d : ℝ) := by exact_mod_cast ht0d
  have ht1dR : (0 : ℝ) < (t1d : ℝ) := by exact_mod_cast ht1d
  have hC : COORD = 100000000 := rfl
  have hS : SCALE = 10000000000 := rfl
  have hRD : R_DEN = 1000000 := rfl
  have hCpos : (0 : ℝ) < (COORD : ℝ) := by rw [hC]; norm_num
  have hSpos : (0 : ℝ) < (SCALE : ℝ) := by rw [hS]; norm_num
  have hRDpos : (0 : ℝ) < (R_DEN : ℝ) := by rw [hRD]; norm_num
  have ht1_leM : (t1n : ℝ) / (t1d : ℝ) ≤ 66 / 100 := by
    rw [div_le_div_iff₀ ht1dR (by norm_num)]
    have : (100 : ℝ) * (t1n : ℝ) ≤ 66 * (t1d : ℝ) := by exact_mod_cast ht1M
    linarith
  have ht_lt1 : t < 1 := by linarith
  have h1t_pos : 0 < 1 - t := by linarith
  have h1t1_pos : 0 < 1 - (t1n : ℝ) / (t1d : ℝ) := by linarith
  have h1t1_eq : 1 - (t1n : ℝ) / (t1d : ℝ) = ((t1d : ℝ) - (t1n : ℝ)) / (t1d : ℝ) := by
    rw [sub_div, div_self ht1dR.ne']
  have hsub1_pos : 0 < (t1d : ℝ) - (t1n : ℝ) := by
    have : (t1n : ℝ) < (t1d : ℝ) := by exact_mod_cast ht1n_lt
    linarith
  set wc : Nat := wNum * 100000
  have hwc_le : wc ≤ COORD := by dsimp [wc]; rw [hC]; omega
  set a_hat : ℝ := (wNum : ℝ) / 1000
  have ha_eq : (wc : ℝ) / (COORD : ℝ) = a_hat := by
    dsimp [wc, a_hat]; rw [hC]; push_cast; ring
  have ha0 : 0 ≤ a_hat := by positivity
  have ha_half : a_hat ≤ 1 / 2 := by
    dsimp [a_hat]; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    have : (wNum : ℝ) ≤ 500 := by exact_mod_cast hw
    linarith
  have ha_up : 0 < a_hat → a_hat ≤ 1 - ((66 : ℝ) / 100) / (1 - t) ∧ a_hat ≤ 1 / 2 := by
    intro hapos
    refine ⟨?_, ha_half⟩
    have hwne : wNum ≠ 0 := by
      intro h0; simp [a_hat, h0] at hapos
    rcases hw_up_b with h0 | hup
    · exact absurd (nat_beq_true h0) hwne
    · have hcast : ((66 * t1d * 1000 : Nat) : ℝ) ≤
          (((1000 - wNum) * 100 * (t1d - t1n) : Nat) : ℝ) :=
        Nat.cast_le.mpr (nat_ble_true hup)
      simp only [Nat.cast_mul, Nat.cast_sub (show wNum ≤ 1000 by omega),
        Nat.cast_sub ht1n_lt.le, Nat.cast_ofNat] at hcast
      have h1 : ((66 : ℝ) / 100) / (1 - (t1n : ℝ) / (t1d : ℝ)) ≤ 1 - a_hat := by
        rw [h1t1_eq, div_div_eq_mul_div, div_le_iff₀ hsub1_pos]
        dsimp [a_hat]; linarith only [hcast]
      have h2 : ((66 : ℝ) / 100) / (1 - t) ≤ ((66 : ℝ) / 100) / (1 - (t1n : ℝ) / (t1d : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) h1t1_pos (by linarith)
      linarith
  have hmuPos : 0 < sc.muMax := by
    rcases hmu_lo_b with heq | hlo
    · rw [nat_beq_true heq, hC]; norm_num
    · have hle : 66 * t1d * COORD ≤ sc.muMax * 100 * (t1d - t1n) := nat_ble_true hlo
      by_contra hz
      have h0 : sc.muMax = 0 := by omega
      rw [h0, hC] at hle
      simp at hle
      omega
  have hμ_le_max : μ ≤ (sc.muMax : ℝ) / (COORD : ℝ) := by
    rcases hmu_lo_b with heq | hlo
    · rw [nat_beq_true heq, div_self hCpos.ne']
      exact hμ1.trans (min_le_left _ _)
    · have hcast : ((66 * t1d * COORD : Nat) : ℝ) ≤
          ((sc.muMax * 100 * (t1d - t1n) : Nat) : ℝ) :=
        Nat.cast_le.mpr (nat_ble_true hlo)
      simp only [Nat.cast_mul, Nat.cast_sub ht1n_lt.le, Nat.cast_ofNat] at hcast
      have h1 : ((66 : ℝ) / 100) / (1 - (t1n : ℝ) / (t1d : ℝ)) ≤ (sc.muMax : ℝ) / (COORD : ℝ) := by
        rw [h1t1_eq, div_div_eq_mul_div, div_le_div_iff₀ hsub1_pos hCpos]
        linarith only [hcast]
      have h2 : ((66 : ℝ) / 100) / (1 - t) ≤ ((66 : ℝ) / 100) / (1 - (t1n : ℝ) / (t1d : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) h1t1_pos (by linarith)
      exact hμ1.trans ((min_le_right _ _).trans (h2.trans h1))
  set κ : ℝ := (kNum : ℝ) / 1000
  set η : ℝ := (etaNum : ℝ) / 1000
  set rr : ℝ := (sc.rNum : ℝ) / (R_DEN : ℝ)
  have hκ_nn : 0 ≤ κ := by positivity
  have hη_nn : 0 ≤ η := by positivity
  have hrr_nn : 0 ≤ rr := by positivity
  have hr_ge : 1 - κ * t ≤ rr := by
    have hkt_le : kNum * t0n ≤ 1000 * t0d := Nat.mul_le_mul hk ht0n_lt.le
    have hcast : (((1000 * t0d - kNum * t0n) * R_DEN : Nat) : ℝ) ≤
        ((sc.rNum * 1000 * t0d : Nat) : ℝ) :=
      Nat.cast_le.mpr (nat_ble_true hr_lo_b)
    simp only [Nat.cast_mul, Nat.cast_sub hkt_le, Nat.cast_ofNat] at hcast
    have h0 : 1 - κ * ((t0n : ℝ) / (t0d : ℝ)) ≤ rr := by
      dsimp [κ, rr]
      rw [le_div_iff₀ hRDpos]
      have heq : (1 - (kNum : ℝ) / 1000 * ((t0n : ℝ) / (t0d : ℝ))) * (R_DEN : ℝ) *
          (1000 * (t0d : ℝ)) =
          (1000 * (t0d : ℝ) - (kNum : ℝ) * (t0n : ℝ)) * (R_DEN : ℝ) := by
        field_simp [ht0dR.ne']; try ring
      exact le_of_mul_le_mul_right (by linarith only [heq, hcast]) (by positivity : (0 : ℝ) < 1000 * (t0d : ℝ))
    linarith only [h0, mul_le_mul_of_nonneg_left ht0 hκ_nn]
  -- Locate q in refined 14-knot grid
  obtain ⟨m, ξ, hξ0, hξ1, hqeq, hJ_aff, hmin_aff⟩ := refinedQ_cover hq
  obtain ⟨hla_le, hua_le, hcapa, hla_R, hua_R⟩ := qLo_qHi_qCap_bounds m.castSucc
  obtain ⟨hlb_le, hub_le, hcapb, hlb_R, hub_R⟩ := qLo_qHi_qCap_bounds m.succ
  set pp := prepPaths sc.paths
  obtain ⟨hc0, hhc0⟩ := checkKnotCerts_sound wc alR beR sc.muMax pp 0 sc.knotCerts hkc
    m.val (Nat.zero_le _) (by omega)
  obtain ⟨hc2, hhc2⟩ := checkKnotCerts_sound wc alR beR sc.muMax pp 0 sc.knotCerts hkc
    (m.val + 1) (Nat.zero_le _) (by omega)
  obtain ⟨hc1, hhc1⟩ := checkMidCerts_sound wc alR beR sc.muMax pp 0 sc.midCerts hmc
    m.val (Nat.zero_le _) m.isLt
  obtain ⟨hal0, hbe0, s0, hs0, hobj0⟩ := checkHCert_sound hmuPos hmuMax
    (by simp only [Fin.val_castSucc] at hcapa; omega) halR hbeR hhc0 hμ0 hμ_le_max
  obtain ⟨hal1, hbe1, s1, hs1, hobj1⟩ := checkHCert_sound hmuPos hmuMax
    (by simp only [Fin.val_castSucc] at hcapa; simp only [Fin.val_succ] at hcapb; omega)
    halR hbeR hhc1 hμ0 hμ_le_max
  obtain ⟨hal2, hbe2, s2, hs2, hobj2⟩ := checkHCert_sound hmuPos hmuMax
    (by simp only [Fin.val_succ] at hcapb; omega) halR hbeR hhc2 hμ0 hμ_le_max
  set al0 := alR * (qCap m.val * 1000)
  set be0 := beR * (qCap m.val * 1000)
  set al1 := alR * ((qCap m.val + qCap (m.val + 1)) * 1000)
  set be1 := beR * ((qCap m.val + qCap (m.val + 1)) * 1000)
  set al2 := alR * (qCap (m.val + 1) * 1000)
  set be2 := beR * (qCap (m.val + 1) * 1000)
  set w0 : ℝ := (1 - ξ) ^ 2
  set w1 : ℝ := ξ * (1 - ξ)
  set w2 : ℝ := ξ ^ 2
  have hw0 : 0 ≤ w0 := by positivity
  have hw1 : 0 ≤ w1 := mul_nonneg hξ0 (sub_nonneg.mpr hξ1)
  have hw2 : 0 ≤ w2 := by positivity
  let c0 : Fin 4 → Fin 2 → ℝ := fun τ e =>
    w0 * suppC0 s0 τ e + w1 * suppC0 s1 τ e + w2 * suppC0 s2 τ e
  let c1 : Fin 4 → Fin 2 → ℝ := fun τ e =>
    w0 * suppC1 s0 τ e + w1 * suppC1 s1 τ e + w2 * suppC1 s2 τ e
  let α : Fin 4 → Fin 2 → ℝ := fun τ e =>
    w0 * rateOf al0 τ e + w1 * rateOf al1 τ e + w2 * rateOf al2 τ e
  let β : Fin 4 → Fin 2 → ℝ := fun τ e =>
    w0 * rateOf be0 τ e + w1 * rateOf be1 τ e + w2 * rateOf be2 τ e
  refine ⟨a_hat, c0, c1, α, β, ha0, ha_up, ?_, ?_, ?_⟩
  · intro τ e
    have hr_nn : ∀ v, 0 ≤ rateOf v τ e := fun v => div_nonneg (Nat.cast_nonneg _) hSpos.le
    exact ⟨add_nonneg (add_nonneg (mul_nonneg hw0 (hr_nn al0)) (mul_nonneg hw1 (hr_nn al1))) (mul_nonneg hw2 (hr_nn al2)),
           add_nonneg (add_nonneg (mul_nonneg hw0 (hr_nn be0)) (mul_nonneg hw1 (hr_nn be1))) (mul_nonneg hw2 (hr_nn be2))⟩
  · intro τ e x hx0 hxW w hw_nn hw_sum hw_lo hw_hi
    dsimp only
    classical
    let S : Finset ℝ := (sc.paths.map (fun p => pathVal p t)).toFinset
    have hmem_S : ∀ {isW cn cd}, hasPath isW cn cd sc.paths = true →
        (if isW then ((cn : ℝ) / (cd : ℝ)) * (1 - t) else ((cn : ℝ) / (cd : ℝ)) * t) ∈ S := by
      intro isW cn cd hh
      obtain ⟨p, hp, h1, h2, h3⟩ := hasPath_sound isW cn cd sc.paths hh
      simp only [S, List.mem_toFinset, List.mem_map]
      exact ⟨p, hp, by simp [pathVal, h1, h2, h3]⟩
    simp only [checkCover, Bool.and_eq_true, Bool.or_eq_true] at hcov
    rcases hcov with ⟨⟨⟨⟨hc_zero, hc_one⟩, hc_eta⟩, hc_w⟩, hc_mesh⟩
    have hS0 : (0 : ℝ) ∈ S := by
      have hm := hmem_S (isW := false) (cn := 0) (cd := 1) hc_zero
      simpa using hm
    have hSW : 1 - t ∈ S := by
      have hm := hmem_S (isW := true) (cn := 1) (cd := 1) hc_one
      simpa using hm
    have hSη : η = 0 ∨ η * t ∈ S := by
      rcases hc_eta with h0 | hh
      · have h0' : etaNum = 0 := nat_beq_true h0
        left; simp [η, h0']
      · right
        have hm := hmem_S (isW := false) (cn := etaNum) (cd := 1000) hh
        simpa [η] using hm
    have hSa : a_hat = 0 ∨ (a_hat * (1 - t) ∈ S ∧ (1 - a_hat) * (1 - t) ∈ S) := by
      rcases hc_w with h0 | ⟨hh1, hh2⟩
      · have h0' : wNum = 0 := nat_beq_true h0
        left; simp [a_hat, h0']
      · right
        have hm1 := hmem_S (isW := true) (cn := wNum) (cd := 1000) hh1
        have hm2 := hmem_S (isW := true) (cn := 1000 - wNum) (cd := 1000) hh2
        refine ⟨by simpa [a_hat] using hm1, ?_⟩
        rw [if_pos rfl] at hm2
        simp only [Nat.cast_sub (show wNum ≤ 1000 by omega), Nat.cast_ofNat] at hm2
        have heq : (1000 - (wNum : ℝ)) / 1000 = 1 - a_hat := by dsimp [a_hat]; ring
        rwa [heq] at hm2
    have hSm : ∀ k : ℕ, 1 ≤ k → k ≤ 19 →
        η * t < t * meshPoint k / (1 - meshPoint k) →
        t * meshPoint k / (1 - meshPoint k) < 1 - t →
        t * meshPoint k / (1 - meshPoint k) ∈ S := by
      intro k hk1 hk19 hgt hlt
      have hmc_k := checkMeshCover_sound etaNum t0n t0d sc.paths 19 hc_mesh k hk1 hk19
      have h20k : (0 : ℝ) < 20 - (k : ℝ) := by
        have : (k : ℝ) ≤ 19 := by exact_mod_cast hk19
        linarith
      have hratio : t * meshPoint k / (1 - meshPoint k) = ((k : ℝ) / (20 - (k : ℝ))) * t := by
        simp only [meshPoint, meshN, Nat.cast_ofNat]
        rw [show (1 : ℝ) - (k : ℝ) / 20 = (20 - (k : ℝ)) / 20 by ring]
        field_simp [h20k.ne']; try ring
      rcases hmc_k with h1 | h2 | h3
      · exfalso
        have hcast : (k : ℝ) * 1000 ≤ (etaNum : ℝ) * (20 - (k : ℝ)) := by
          have : ((k * 1000 : Nat) : ℝ) ≤ ((etaNum * (20 - k) : Nat) : ℝ) := by exact_mod_cast h1
          simpa [Nat.cast_sub (show k ≤ 20 by omega)] using this
        rw [hratio] at hgt
        have : (k : ℝ) / (20 - (k : ℝ)) ≤ η := by
          dsimp [η]; rw [div_le_div_iff₀ h20k (by norm_num)]; linarith
        linarith only [hgt, mul_le_mul_of_nonneg_right this ht_pos.le]
      · exfalso
        have hcast : ((t0d : ℝ) - (t0n : ℝ)) * (20 - (k : ℝ)) ≤ (t0n : ℝ) * (k : ℝ) := by
          have : (((t0d - t0n) * (20 - k) : Nat) : ℝ) ≤ ((t0n * k : Nat) : ℝ) := by
            exact_mod_cast h2
          simpa [Nat.cast_sub ht0n_lt.le, Nat.cast_sub (show k ≤ 20 by omega)] using this
        rw [hratio] at hlt
        have ht0_mul : (t0n : ℝ) ≤ t * (t0d : ℝ) := (div_le_iff₀ ht0dR).mp ht0
        have hlt_mul : (k : ℝ) * t < (1 - t) * (20 - (k : ℝ)) := by
          have hlt' : (k : ℝ) * t / (20 - (k : ℝ)) < 1 - t := by
            rwa [show (k : ℝ) * t / (20 - (k : ℝ)) = ((k : ℝ) / (20 - (k : ℝ))) * t by ring]
          exact (div_lt_iff₀ h20k).mp hlt'
        have h1 : (20 : ℝ) * t < 20 - (k : ℝ) := by linarith only [hlt_mul]
        have h2' : (t0d : ℝ) * (20 - (k : ℝ)) ≤ 20 * (t0n : ℝ) := by linarith only [hcast]
        nlinarith only [ht0dR, ht0_mul, h1, h2']
      · have hm3 := hmem_S h3
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_sub (show k ≤ 20 by omega),
          Nat.cast_ofNat] at hm3
        rwa [hratio]
    -- Mean bounds for s_mean = 20 * ∑ w j * meshPoint j
    set sm : ℝ := ∑ j : Fin 21, w j * (j.val : ℝ)
    have hsm_eq : sm = 20 * ∑ j : Fin 21, w j * meshPoint j.val := by
      dsimp [sm]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [meshPoint, meshN, Nat.cast_ofNat]; ring
    have hsm_lo : (1 - ξ) * ((qLo m.val : ℝ) / (COORD : ℝ)) +
        ξ * ((qLo (m.val + 1) : ℝ) / (COORD : ℝ)) ≤ sm := by
      have hconc := one_sub_exp_neg_concave (q₀ := refinedQ m.castSucc) (q₁ := refinedQ m.succ)
        hξ0 hξ1
      rw [← hqeq] at hconc
      dsimp only [Fin.val_castSucc, Fin.val_succ] at hla_R hlb_R
      rw [hsm_eq]
      linarith only [mul_le_mul_of_nonneg_left hla_R (sub_nonneg.mpr hξ1),
        mul_le_mul_of_nonneg_left hlb_R hξ0, hconc, hw_lo]
    have hsm_hi : sm ≤ (1 - ξ) * ((qHi m.val : ℝ) / (COORD : ℝ)) +
        ξ * ((qHi (m.val + 1) : ℝ) / (COORD : ℝ)) := by
      dsimp only [Fin.val_castSucc, Fin.val_succ] at hua_R hub_R
      rw [hsm_eq]
      linarith only [mul_le_mul_of_nonneg_left hua_R (sub_nonneg.mpr hξ1),
        mul_le_mul_of_nonneg_left hub_R hξ0, hmin_aff, hw_hi]
    -- Unpack checkSupport for s0, s1, s2
    simp only [checkSupport, Bool.and_eq_true] at hs0 hs1 hs2
    have hs0_c0 := lanesLt_of_mask38_8 (nat_beq_true hs0.1.1)
    have hs0_c1 := lanesLt_of_mask38_8 (nat_beq_true hs0.1.2)
    have hs1_c0 := lanesLt_of_mask38_8 (nat_beq_true hs1.1.1)
    have hs1_c1 := lanesLt_of_mask38_8 (nat_beq_true hs1.1.2)
    have hs2_c0 := lanesLt_of_mask38_8 (nat_beq_true hs2.1.1)
    have hs2_c1 := lanesLt_of_mask38_8 (nat_beq_true hs2.1.2)
    -- Verify minorant at every s ∈ S
    have hbound : ∀ s ∈ S, s ∈ Set.Icc (0 : ℝ) (1 - t) →
        c0 τ e + c1 τ e * (s / (1 - t)) ≤
          (∑ j : Fin 21, w j * (κ * costJ τ e q (meshPoint j.val) -
            rr * (postGap (costJ τ e q) s (excessGain t s η (meshPoint j.val))
              (meshPoint j.val) / t))) +
          α τ e * tailL a_hat (s / (1 - t)) + β τ e * tailD a_hat (s / (1 - t)) := by
      intro s hs _
      simp only [S, List.mem_toFinset, List.mem_map] at hs
      obtain ⟨p, hp_mem, rfl⟩ := hs
      have hp_chk := checkPaths_sound _ _ _ _ _ _ _ _ sc.paths hpaths p hp_mem
      obtain ⟨hap, hbs, hzLR, hzRC, hside1, hside2, hp_t⟩ :=
        checkPath_sound ht0d ht1d ht01 ht1M hk hr hw hp_chk
      obtain ⟨_, _, hzL_t, hzR_t, hp_line⟩ := hp_t t ht_pos ht0 ht1
      obtain ⟨hbp, hbm, hsp_eq⟩ := splitSigned112_sound hbs
      set bp := (splitSigned112 p.bs).1
      set bm := (splitSigned112 p.bs).2
      have hpp_mem : (⟨p.zL, p.zR, p.ap, bp, bm⟩ : PrepPath) ∈ pp := mem_prepPaths hp_mem
      set k := 2 * τ.val + e.val
      have hk8 : k < 8 := by dsimp [k]; omega
      have hma : m.val < 14 := by omega
      have hmb : m.val + 1 < 14 := by omega
      obtain ⟨hapa_lt, hapa_eq⟩ := slice8_lanesLt hap hma
      obtain ⟨hbpa_lt, hbpa_eq⟩ := slice8_lanesLt hbp hma
      obtain ⟨hbma_lt, hbma_eq⟩ := slice8_lanesLt hbm hma
      obtain ⟨hapb_lt, hapb_eq⟩ := slice8_lanesLt hap hmb
      obtain ⟨hbpb_lt, hbpb_eq⟩ := slice8_lanesLt hbp hmb
      obtain ⟨hbmb_lt, hbmb_eq⟩ := slice8_lanesLt hbm hmb
      dsimp only [Fin.val_castSucc, Fin.val_succ] at hla_le hua_le hlb_le hub_le
      -- Helper for a single (cPos, cNeg)
      have hline_of_pc : ∀ {al be : Nat} {sv : SupportCert} {pcs : List PathC}
          {cPos cNeg : Nat},
          LanesLt 8 (2 ^ 35) al → LanesLt 8 (2 ^ 35) be →
          LanesLt 8 (2 ^ 38) sv.c0p → LanesLt 8 (2 ^ 38) sv.c1p →
          LanesLt 8 (2 ^ 71) cPos → LanesLt 8 (2 ^ 71) cNeg →
          checkSupportList wc al be sv.c0p sv.c1p pcs = true →
          (⟨p.zL, p.zR, cPos, cNeg⟩ : PathC) ∈ pcs →
          suppC0 sv τ e + suppC1 sv τ e * (pathVal p t / (1 - t)) ≤
            ((lane cPos k : ℝ) - (lane cNeg k : ℝ)) / ((SCALE : ℝ) * (COORD : ℝ)) +
            rateOf al τ e * tailL a_hat (pathVal p t / (1 - t)) +
            rateOf be τ e * tailD a_hat (pathVal p t / (1 - t)) := by
        intro al be sv pcs cPos cNeg hal hbe hc0' hc1' hcp hcn hsl hmem
        obtain ⟨hzL_ok, hzR_ok⟩ := checkSupportList_sound wc al be sv.c0p sv.c1p pcs hsl _ hmem
        have hL := checkZ_sound hwc_le (hzLR.trans hzRC) hal hbe hc0' hc1' hcp hcn hzL_ok τ e
        have hR := checkZ_sound hwc_le hzRC hal hbe hc0' hc1' hcp hcn hzR_ok τ e
        dsimp only at hL hR
        rw [ha_eq] at hL hR
        exact affine_le_add_tails_on_Icc hzL_t hzR_t hside1 hside2 hL hR
      -- Bounds and lane values for C0, C1, C2
      obtain ⟨h0p_lt, h0n_lt, h0_eq⟩ := knotC_lanes hapa_lt hbpa_lt hbma_lt hla_le hua_le
      have hC0 := hline_of_pc hal0 hbe0 hs0_c0 hs0_c1 h0p_lt h0n_lt
        hs0.2 (mem_mkKnotCs m.val (qLo m.val) (qHi m.val) hpp_mem)
      rw [(h0_eq k hk8).1, (h0_eq k hk8).2,
          hapa_eq k hk8, hbpa_eq k hk8, hbma_eq k hk8] at hC0

      obtain ⟨h2p_lt, h2n_lt, h2_eq⟩ := knotC_lanes hapb_lt hbpb_lt hbmb_lt hlb_le hub_le
      have hC2 := hline_of_pc hal2 hbe2 hs2_c0 hs2_c1 h2p_lt h2n_lt
        hs2.2 (mem_mkKnotCs (m.val + 1) (qLo (m.val + 1)) (qHi (m.val + 1)) hpp_mem)
      rw [(h2_eq k hk8).1, (h2_eq k hk8).2,
          hapb_eq k hk8, hbpb_eq k hk8, hbmb_eq k hk8] at hC2

      obtain ⟨h1p_lt, h1n_lt, h1_eq⟩ := midC_lanes hapa_lt hbpa_lt hbma_lt
        hapb_lt hbpb_lt hbmb_lt hla_le hua_le hlb_le hub_le
      have hC1 := hline_of_pc hal1 hbe1 hs1_c0 hs1_c1 h1p_lt h1n_lt
        hs1.2 (mem_mkMidCs m.val (qLo m.val) (qHi m.val) (qLo (m.val + 1)) (qHi (m.val + 1)) hpp_mem)
      rw [(h1_eq k hk8).1, (h1_eq k hk8).2,
          hapa_eq k hk8, hapb_eq k hk8, hbpa_eq k hk8, hbpb_eq k hk8,
          hbma_eq k hk8, hbmb_eq k hk8] at hC1
      -- Rewrite C0, C1, C2 in terms of Aa, Bap, Bam, Ab, Bbp, Bbm
      set ia := 8 * m.val + k
      set ib := 8 * (m.val + 1) + k
      set Aa : ℝ := ((lane p.ap ia : ℝ) - (OFF : ℝ)) / (SCALE : ℝ)
      set Bap : ℝ := (lane bp ia : ℝ) / (SCALE : ℝ)
      set Bam : ℝ := (lane bm ia : ℝ) / (SCALE : ℝ)
      set Ab : ℝ := ((lane p.ap ib : ℝ) - (OFF : ℝ)) / (SCALE : ℝ)
      set Bbp : ℝ := (lane bp ib : ℝ) / (SCALE : ℝ)
      set Bbm : ℝ := (lane bm ib : ℝ) / (SCALE : ℝ)
      set la : ℝ := (qLo m.val : ℝ) / (COORD : ℝ)
      set ua : ℝ := (qHi m.val : ℝ) / (COORD : ℝ)
      set lb : ℝ := (qLo (m.val + 1) : ℝ) / (COORD : ℝ)
      set ub : ℝ := (qHi (m.val + 1) : ℝ) / (COORD : ℝ)
      have hC0_eq : (((lane p.ap ia * COORD + lane bp ia * qLo m.val : Nat) : ℝ) -
          ((OFF * COORD + lane bm ia * qHi m.val : Nat) : ℝ)) / ((SCALE : ℝ) * (COORD : ℝ)) =
          Aa + Bap * la - Bam * ua := by
        push_cast; dsimp [Aa, Bap, Bam, la, ua]; field_simp [hSpos.ne', hCpos.ne']; try ring
      have hC2_eq : (((lane p.ap ib * COORD + lane bp ib * qLo (m.val + 1) : Nat) : ℝ) -
          ((OFF * COORD + lane bm ib * qHi (m.val + 1) : Nat) : ℝ)) / ((SCALE : ℝ) * (COORD : ℝ)) =
          Ab + Bbp * lb - Bbm * ub := by
        push_cast; dsimp [Ab, Bbp, Bbm, lb, ub]; field_simp [hSpos.ne', hCpos.ne']; try ring
      have hC1_eq : ((((lane p.ap ia + lane p.ap ib) * COORD + lane bp ia * qLo (m.val + 1) +
          lane bp ib * qLo m.val : Nat) : ℝ) -
          ((OFF * 200000000 + lane bm ia * qHi (m.val + 1) +
            lane bm ib * qHi m.val : Nat) : ℝ)) / ((SCALE : ℝ) * (COORD : ℝ)) =
          (Aa + Ab) + Bap * lb - Bam * ub + Bbp * la - Bbm * ua := by
        have h2C : (200000000 : ℝ) = 2 * (COORD : ℝ) := by rw [hC]; norm_num
        push_cast; rw [h2C]; dsimp [Aa, Ab, Bap, Bam, Bbp, Bbm, la, ua, lb, ub]
        field_simp [hSpos.ne', hCpos.ne']; try ring
      rw [hC0_eq] at hC0
      rw [hC1_eq] at hC1
      rw [hC2_eq] at hC2
      have hbern := bernstein_line_bound
        (Aa := Aa) (Bap := Bap) (Bam := Bam) (Ab := Ab) (Bbp := Bbp) (Bbm := Bbm)
        (div_nonneg (Nat.cast_nonneg _) hSpos.le) (div_nonneg (Nat.cast_nonneg _) hSpos.le)
        (div_nonneg (Nat.cast_nonneg _) hSpos.le) (div_nonneg (Nat.cast_nonneg _) hSpos.le)
        hξ0 hξ1 hsm_lo hsm_hi
      have hBa : Bap - Bam = ((lane p.bs ia : ℝ) - (OFF : ℝ)) / (SCALE : ℝ) := by
        have hZ := hsp_eq ia (by dsimp [ia]; omega)
        have hR : (lane bp ia : ℝ) - (lane bm ia : ℝ) = (lane p.bs ia : ℝ) - (OFF : ℝ) := by
          have := congrArg (Int.cast (R := ℝ)) hZ
          push_cast at this
          exact this
        dsimp [Bap, Bam]; rw [← sub_div, hR]
      have hBb : Bbp - Bbm = ((lane p.bs ib : ℝ) - (OFF : ℝ)) / (SCALE : ℝ) := by
        have hZ := hsp_eq ib (by dsimp [ib]; omega)
        have hR : (lane bp ib : ℝ) - (lane bm ib : ℝ) = (lane p.bs ib : ℝ) - (OFF : ℝ) := by
          have := congrArg (Int.cast (R := ℝ)) hZ
          push_cast at this
          exact this
        dsimp [Bbp, Bbm]; rw [← sub_div, hR]
      rw [hBa, hBb] at hbern
      have hsum_a : Aa + ((lane p.bs ia : ℝ) - (OFF : ℝ)) / (SCALE : ℝ) * sm ≤
          ∑ j : Fin 21, w j * (κ * costJ τ e (refinedQ m.castSucc) (meshPoint j.val) -
            rr * (postGap (costJ τ e (refinedQ m.castSucc)) (pathVal p t)
              (excessGain t (pathVal p t) η (meshPoint j.val)) (meshPoint j.val) / t)) := by
        have hlhs_eq : Aa + ((lane p.bs ia : ℝ) - (OFF : ℝ)) / (SCALE : ℝ) * sm =
            ∑ j : Fin 21, w j * (Aa + ((lane p.bs ia : ℝ) - (OFF : ℝ)) / (SCALE : ℝ) * (j.val : ℝ)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul]
          congr 1
          dsimp [sm]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hlhs_eq]
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw_nn j)
        exact hp_line m.castSucc τ e j
      have hsum_b : Ab + ((lane p.bs ib : ℝ) - (OFF : ℝ)) / (SCALE : ℝ) * sm ≤
          ∑ j : Fin 21, w j * (κ * costJ τ e (refinedQ m.succ) (meshPoint j.val) -
            rr * (postGap (costJ τ e (refinedQ m.succ)) (pathVal p t)
              (excessGain t (pathVal p t) η (meshPoint j.val)) (meshPoint j.val) / t)) := by
        have hlhs_eq : Ab + ((lane p.bs ib : ℝ) - (OFF : ℝ)) / (SCALE : ℝ) * sm =
            ∑ j : Fin 21, w j * (Ab + ((lane p.bs ib : ℝ) - (OFF : ℝ)) / (SCALE : ℝ) * (j.val : ℝ)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul]
          congr 1
          dsimp [sm]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hlhs_eq]
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw_nn j)
        exact hp_line m.succ τ e j
      have hsum_q :
          (1 - ξ) * (∑ j : Fin 21, w j * (κ * costJ τ e (refinedQ m.castSucc) (meshPoint j.val) -
            rr * (postGap (costJ τ e (refinedQ m.castSucc)) (pathVal p t)
              (excessGain t (pathVal p t) η (meshPoint j.val)) (meshPoint j.val) / t))) +
          ξ * (∑ j : Fin 21, w j * (κ * costJ τ e (refinedQ m.succ) (meshPoint j.val) -
            rr * (postGap (costJ τ e (refinedQ m.succ)) (pathVal p t)
              (excessGain t (pathVal p t) η (meshPoint j.val)) (meshPoint j.val) / t))) =
          ∑ j : Fin 21, w j * (κ * costJ τ e q (meshPoint j.val) -
            rr * (postGap (costJ τ e q) (pathVal p t)
              (excessGain t (pathVal p t) η (meshPoint j.val)) (meshPoint j.val) / t)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hJfn : costJ τ e q = fun u =>
            (1 - ξ) * costJ τ e (refinedQ m.castSucc) u + ξ * costJ τ e (refinedQ m.succ) u :=
          funext (hJ_aff τ e)
        rw [hJfn, postGap_linear_J]
        dsimp only
        ring
      dsimp only [c0, c1, α, β]
      have hm0 := mul_le_mul_of_nonneg_left hC0 hw0
      have hm1 := mul_le_mul_of_nonneg_left hC1 hw1
      have hm2 := mul_le_mul_of_nonneg_left hC2 hw2
      have hma' := mul_le_mul_of_nonneg_left hsum_a (sub_nonneg.mpr hξ1)
      have hmb' := mul_le_mul_of_nonneg_left hsum_b hξ0
      have hbern' : w0 * (Aa + Bap * la - Bam * ua) +
          w1 * ((Aa + Ab) + Bap * lb - Bam * ub + Bbp * la - Bbm * ua) +
          w2 * (Ab + Bbp * lb - Bbm * ub) ≤
          (1 - ξ) * (Aa + ((lane p.bs ia : ℝ) - (OFF : ℝ)) / (SCALE : ℝ) * sm) +
          ξ * (Ab + ((lane p.bs ib : ℝ) - (OFF : ℝ)) / (SCALE : ℝ) * sm) := hbern
      linarith only [hm0, hm1, hm2, hbern', hma', hmb', hsum_q]
    have hJq := costJ_convexOn τ e hq
    have hmin_x := minorant_of_candFinset ht_pos ht_lt1 hη_nn ha0 ha_half hrr_nn hJq hw_nn
      hS0 hSW hSη hSa hSm hbound hx0 hxW
    simp only [tailL, tailD] at hmin_x
    refine hmin_x.trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw_nn j))
    have hjN : j.val ≤ meshN := by simp [meshN]; omega
    rw [posteriorOp_zero_sub_eq_postGap (costJ τ e q) ht_pos hx0 (by linarith only [hxW]) hjN]
    have hv0 : 0 ≤ meshPoint j.val := by unfold meshPoint meshN; positivity
    have hv1 : meshPoint j.val ≤ 1 := by
      simp only [meshPoint, meshN, Nat.cast_ofNat]
      rw [div_le_one (by norm_num)]; exact_mod_cast (show j.val ≤ 20 by omega)
    obtain ⟨hg0, hg_le⟩ := excessGain_bounds ht_pos.le hx0 hη_nn hv0 hv1
    have hgap_nn := postGap_nonneg hJq hx0 (by linarith only [hxW, ht_pos]) hv0 hv1 hg0
      (hg_le.trans (min_le_right _ _))
      ((hg_le.trans (min_le_left _ _)).trans (mul_le_mul_of_nonneg_right (by linarith only [hxW]) hv0))
    have hdiv_nn : 0 ≤ postGap (costJ τ e q) x (excessGain t x η (meshPoint j.val))
        (meshPoint j.val) / t := div_nonneg hgap_nn ht_pos.le
    linarith only [mul_le_mul_of_nonneg_right hr_ge hdiv_nn]
  · -- muObj ≥ 0 by linearity of muObj in (c0, c1, α, β)
    rw [ha_eq] at hobj0 hobj1 hobj2
    have hlin : muObj a_hat μ c0 c1 α β =
        w0 * muObj a_hat μ (suppC0 s0) (suppC1 s0) (rateOf al0) (rateOf be0) +
        w1 * muObj a_hat μ (suppC0 s1) (suppC1 s1) (rateOf al1) (rateOf be1) +
        w2 * muObj a_hat μ (suppC0 s2) (suppC1 s2) (rateOf al2) (rateOf be2) := by
      unfold muObj
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun e _ => ?_
      dsimp only [c0, c1, α, β]
      ring
    rw [hlin]
    exact add_nonneg (add_nonneg (mul_nonneg hw0 hobj0) (mul_nonneg hw1 hobj1)) (mul_nonneg hw2 hobj2)

end UL.Proof_clm_e3
