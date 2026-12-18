import UL.Stmt.clm_rounded_count_properties
set_option autoImplicit false

namespace UL

private noncomputable def delta0 (g H x : ℝ) : ℝ :=
  min 1 (x / (g * H))

private noncomputable def delta1 (g H x : ℝ) : ℝ :=
  min 1 (max (x - g * H) 0 / ((1 - g) * H))

private noncomputable def roundGridInv (ωInv y ϑ : ℝ)
    [Decidable (ϑ < Int.fract (y * ωInv))] : ℝ :=
  ((⌊y * ωInv⌋ + if ϑ < Int.fract (y * ωInv) then (1 : ℤ) else 0 : ℤ) : ℝ) / ωInv

private lemma roundGridInv_ge_int {m : ℕ} {y ϑ : ℝ} {Z : ℤ}
    [Decidable (ϑ < Int.fract (y * (2 ^ m : ℝ)))]
    (hZ : (Z : ℝ) ≤ y) :
    (Z : ℝ) ≤ roundGridInv (2 ^ m : ℝ) y ϑ := by
  have hω_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hZmul : ((Z * (2 : ℤ) ^ m : ℤ) : ℝ) ≤ y * (2 ^ m : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right hZ hω_pos.le
  have hfl : Z * (2 : ℤ) ^ m ≤ ⌊y * (2 ^ m : ℝ)⌋ := Int.le_floor.mpr hZmul
  have hstep : Z * (2 : ℤ) ^ m ≤
      ⌊y * (2 ^ m : ℝ)⌋ + if ϑ < Int.fract (y * (2 ^ m : ℝ)) then (1 : ℤ) else 0 := by
    split_ifs <;> omega
  unfold roundGridInv
  rw [le_div_iff₀ hω_pos]
  have hcast : ((Z * (2 : ℤ) ^ m : ℤ) : ℝ) ≤
      ((⌊y * (2 ^ m : ℝ)⌋ + if ϑ < Int.fract (y * (2 ^ m : ℝ)) then (1 : ℤ) else 0 : ℤ) : ℝ) :=
    Int.cast_le.mpr hstep
  simpa using hcast

private lemma roundGridInv_le_int {m : ℕ} {y ϑ : ℝ}
    [Decidable (ϑ < Int.fract (y * (2 ^ m : ℝ)))]
    (hϑ0 : 0 ≤ ϑ) {Z : ℤ} (hZ : y ≤ (Z : ℝ)) :
    roundGridInv (2 ^ m : ℝ) y ϑ ≤ (Z : ℝ) := by
  have hω_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hZmul : y * (2 ^ m : ℝ) ≤ ((Z * (2 : ℤ) ^ m : ℤ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right hZ hω_pos.le
  unfold roundGridInv
  rw [div_le_iff₀ hω_pos]
  split_ifs with hlt
  · have hfr_pos : 0 < Int.fract (y * (2 ^ m : ℝ)) := lt_of_le_of_lt hϑ0 hlt
    have hfl_lt : (⌊y * (2 ^ m : ℝ)⌋ : ℝ) < y * (2 ^ m : ℝ) := by
      rw [Int.fract] at hfr_pos
      linarith
    have hltZ : ⌊y * (2 ^ m : ℝ)⌋ < Z * (2 : ℤ) ^ m := by
      rw [← Int.cast_lt (R := ℝ)]
      exact lt_of_lt_of_le hfl_lt hZmul
    have hleZ : ⌊y * (2 ^ m : ℝ)⌋ + 1 ≤ Z * (2 : ℤ) ^ m := by omega
    have hcast : ((⌊y * (2 ^ m : ℝ)⌋ + 1 : ℤ) : ℝ) ≤ ((Z * (2 : ℤ) ^ m : ℤ) : ℝ) :=
      Int.cast_le.mpr hleZ
    simpa using hcast
  · have hfl : (⌊y * (2 ^ m : ℝ)⌋ : ℝ) ≤ y * (2 ^ m : ℝ) := Int.floor_le (y * (2 ^ m : ℝ))
    have hle : (⌊y * (2 ^ m : ℝ)⌋ : ℝ) ≤ ((Z * (2 : ℤ) ^ m : ℤ) : ℝ) := le_trans hfl hZmul
    simpa using hle

private lemma roundGridInv_ge_nat {m : ℕ} {y ϑ : ℝ}
    [Decidable (ϑ < Int.fract (y * (2 ^ m : ℝ)))]
    {n : ℕ} (hn : (n : ℝ) ≤ y) :
    (n : ℝ) ≤ roundGridInv (2 ^ m : ℝ) y ϑ := by
  simpa using roundGridInv_ge_int (m := m) (y := y) (ϑ := ϑ) (Z := (n : ℤ)) (by simpa using hn)

private lemma roundGridInv_le_nat {m : ℕ} {y ϑ : ℝ}
    [Decidable (ϑ < Int.fract (y * (2 ^ m : ℝ)))]
    (hϑ0 : 0 ≤ ϑ) {n : ℕ} (hn : y ≤ (n : ℝ)) :
    roundGridInv (2 ^ m : ℝ) y ϑ ≤ (n : ℝ) := by
  simpa using roundGridInv_le_int (m := m) hϑ0 (Z := (n : ℤ)) (by simpa using hn)

private lemma sub_max_eq_mul_delta0 {g H x : ℝ} (hgH : 0 < g * H) :
    x - max (x - g * H) 0 = (g * H) * delta0 g H x := by
  unfold delta0
  by_cases h : x ≤ g * H
  · rw [max_eq_right (sub_nonpos.mpr h), sub_zero]
    rw [min_eq_right ((div_le_one hgH).mpr h), mul_div_cancel₀ _ hgH.ne']
  · have hlt : g * H < x := lt_of_not_ge h
    rw [max_eq_left (sub_nonneg.mpr hlt.le)]
    rw [min_eq_left ((one_le_div hgH).mpr hlt.le)]
    ring

private lemma max_sub_max_eq_mul_delta1 {g H x : ℝ} (hg : g < 1) (hH : 0 < H) :
    max (x - g * H) 0 - max (x - H) 0 = ((1 - g) * H) * delta1 g H x := by
  unfold delta1
  have h1gH : 0 < (1 - g) * H := mul_pos (sub_pos.mpr hg) hH
  have hgH_lt_H : g * H < H := by nlinarith
  by_cases h1 : x ≤ g * H
  · have hxH : x ≤ H := le_trans h1 hgH_lt_H.le
    rw [max_eq_right (sub_nonpos.mpr h1), max_eq_right (sub_nonpos.mpr hxH)]
    rw [zero_div, min_eq_right zero_le_one, mul_zero, sub_zero]
  · have hgt1 : g * H < x := lt_of_not_ge h1
    rw [max_eq_left (sub_nonneg.mpr hgt1.le)]
    by_cases h2 : x ≤ H
    · rw [max_eq_right (sub_nonpos.mpr h2), sub_zero]
      have hdiv : (x - g * H) / ((1 - g) * H) ≤ 1 := by
        rw [div_le_one h1gH]
        linarith
      rw [min_eq_right hdiv, mul_div_cancel₀ _ h1gH.ne']
    · have hgt2 : H < x := lt_of_not_ge h2
      rw [max_eq_left (sub_nonneg.mpr hgt2.le)]
      have hdiv : 1 ≤ (x - g * H) / ((1 - g) * H) := by
        rw [one_le_div h1gH]
        linarith
      rw [min_eq_left hdiv]
      ring

private lemma delta1_eq_one_of_H_le {g H x : ℝ} (hg : g < 1) (hH : 0 < H) (hx : H ≤ x) :
    delta1 g H x = 1 := by
  unfold delta1
  have h1gH : 0 < (1 - g) * H := mul_pos (sub_pos.mpr hg) hH
  apply min_eq_left
  rw [one_le_div h1gH]
  have hle : (1 - g) * H ≤ x - g * H := by linarith
  exact le_trans hle (le_max_left _ _)

private lemma exists_gt_H_of_root {ι : Type*} [Fintype ι]
    (d : ι → ℝ) (hd_nonneg : ∀ j, 0 ≤ d j) (hd_sum : ∑ j, d j = 1)
    {g ν wbar H : ℝ} (hg_pos : 0 < g) (hν_nonneg : 0 ≤ ν) (hν_lt_wbar : ν < wbar)
    (hH_pos : 0 < H)
    (hH_root : (∑ j, max (d j - H) 0) + ν * (∑ j, max (d j - g * H) 0) = wbar) :
    ∃ j₀ : ι, H < d j₀ := by
  have hV_nonneg : 0 ≤ ∑ j, max (d j - H) 0 :=
    Finset.sum_nonneg (fun j _ => le_max_right _ _)
  have hV_pos : 0 < ∑ j, max (d j - H) 0 := by
    by_contra hle
    push_neg at hle
    have hV0 : ∑ j, max (d j - H) 0 = 0 := le_antisymm hle hV_nonneg
    have hU_le : ∑ j, max (d j - g * H) 0 ≤ 1 := by
      calc
        ∑ j, max (d j - g * H) 0 ≤ ∑ j, d j := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          exact max_le (by linarith [mul_nonneg hg_pos.le hH_pos.le]) (hd_nonneg j)
        _ = 1 := hd_sum
    have hwbar_le : wbar ≤ ν := by
      rw [← hH_root, hV0, zero_add]
      exact mul_le_of_le_one_right hν_nonneg hU_le
    linarith
  by_contra hall
  push_neg at hall
  have hle0 : ∑ j, max (d j - H) 0 ≤ 0 :=
    Finset.sum_nonpos (fun j _ => max_le (sub_nonpos.mpr (hall j)) le_rfl)
  linarith

private lemma rounded_count_core {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hd_nonneg : ∀ j, 0 ≤ d j) (hd_sum : ∑ j, d j = 1)
    (hd_le_M : ∀ j, d j ≤ 66 / 100) (i : ι)
    (g ν wbar H : ℝ) (hg_pos : 0 < g) (hg_lt : g < 1)
    (hν_nonneg : 0 ≤ ν) (hν_lt_wbar : ν < wbar) (hH_pos : 0 < H)
    (hH_root : (∑ j, max (d j - H) 0) + ν * (∑ j, max (d j - g * H) 0) = wbar)
    (hgH_lt : g * H < 34 / 100)
    (c : RoundedCase)
    (hc : roundedCaseCond g H (∑ j, delta1 g H (d j)) (d i) (∀ j, j ≠ i → d j ≤ H) c)
    (m : ℕ) (ϑ : ℝ) (hϑ_nonneg : 0 ≤ ϑ)
    [Decidable (ϑ < Int.fract ((∑ j ∈ Finset.univ.erase i, delta0 g H (d j)) * (2 ^ m : ℝ)))]
    [Decidable (ϑ < Int.fract ((∑ j ∈ Finset.univ.erase i, delta1 g H (d j)) * (2 ^ m : ℝ)))] :
    let S := Finset.univ.erase i
    let y₀ := ∑ j ∈ S, delta0 g H (d j)
    let y₁ := ∑ j ∈ S, delta1 g H (d j)
    let k₀ := roundGridInv (2 ^ m : ℝ) y₀ ϑ
    let k₁ := roundGridInv (2 ^ m : ℝ) y₁ ϑ
    0 ≤ k₁ ∧
      (Nat.ceil k₁ : ℝ) ≤ k₀ ∧
      (y₀ ≤ (S.card : ℝ) ∧ k₀ ≤ (S.card : ℝ)) ∧
      1 ≤ k₀ ∧
      ((c = .case0 ∨ c = .case1 ∨ c = .case2) → 1 ≤ k₁) ∧
      (c = .case3 → (∀ j, j ≠ i → d j ≤ H) ∧ d i = H + ∑ j, max (d j - H) 0) := by
  intro S y₀ y₁ k₀ k₁
  have hgH_pos : 0 < g * H := mul_pos hg_pos hH_pos
  have h1gH_pos : 0 < (1 - g) * H := mul_pos (sub_pos.mpr hg_lt) hH_pos
  have hd0_nonneg : ∀ j, 0 ≤ delta0 g H (d j) := fun j =>
    le_min zero_le_one (div_nonneg (hd_nonneg j) hgH_pos.le)
  have hd1_nonneg : ∀ x, 0 ≤ delta1 g H x := fun x =>
    le_min zero_le_one (div_nonneg (le_max_right _ _) h1gH_pos.le)
  have hy₁_nonneg : 0 ≤ y₁ :=
    Finset.sum_nonneg (fun j _ => hd1_nonneg (d j))
  have hk₁_nonneg : 0 ≤ k₁ := by
    simpa using roundGridInv_ge_nat (m := m) (y := y₁) (ϑ := ϑ) (n := 0) (by simpa using hy₁_nonneg)
  let S_gt : Finset ι := S.filter (fun j => g * H < d j)
  have hy₁_le_Sgt : y₁ ≤ (S_gt.card : ℝ) := by
    have hsplit : y₁ = ∑ j ∈ S_gt, delta1 g H (d j) +
        ∑ j ∈ S.filter (fun j => ¬ g * H < d j), delta1 g H (d j) :=
      (Finset.sum_filter_add_sum_filter_not S (fun j => g * H < d j)
        (fun j => delta1 g H (d j))).symm
    have h0 : ∑ j ∈ S.filter (fun j => ¬ g * H < d j), delta1 g H (d j) = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hle : d j ≤ g * H := not_lt.mp (Finset.mem_filter.mp hj).2
      unfold delta1
      rw [max_eq_right (sub_nonpos.mpr hle), zero_div, min_eq_right zero_le_one]
    have hle1 : ∑ j ∈ S_gt, delta1 g H (d j) ≤ (S_gt.card : ℝ) := by
      calc
        ∑ j ∈ S_gt, delta1 g H (d j) ≤ ∑ _j ∈ S_gt, (1 : ℝ) :=
          Finset.sum_le_sum (fun j _ => min_le_left _ _)
        _ = (S_gt.card : ℝ) := by simp
    linarith
  have hy₀_ge_Sgt : (S_gt.card : ℝ) ≤ y₀ := by
    have hsplit : y₀ = ∑ j ∈ S_gt, delta0 g H (d j) +
        ∑ j ∈ S.filter (fun j => ¬ g * H < d j), delta0 g H (d j) :=
      (Finset.sum_filter_add_sum_filter_not S (fun j => g * H < d j)
        (fun j => delta0 g H (d j))).symm
    have hge : (S_gt.card : ℝ) ≤ ∑ j ∈ S_gt, delta0 g H (d j) := by
      calc
        (S_gt.card : ℝ) = ∑ _j ∈ S_gt, (1 : ℝ) := by simp
        _ ≤ ∑ j ∈ S_gt, delta0 g H (d j) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hgt : g * H < d j := (Finset.mem_filter.mp hj).2
          unfold delta0
          exact le_min le_rfl ((one_le_div hgH_pos).mpr hgt.le)
    have hnn : 0 ≤ ∑ j ∈ S.filter (fun j => ¬ g * H < d j), delta0 g H (d j) :=
      Finset.sum_nonneg (fun j _ => hd0_nonneg j)
    linarith
  have hNatCeil : (Nat.ceil k₁ : ℝ) ≤ k₀ := by
    have hk₁_le_Sgt : k₁ ≤ (S_gt.card : ℝ) :=
      roundGridInv_le_nat hϑ_nonneg hy₁_le_Sgt
    have hk₀_ge_Sgt : (S_gt.card : ℝ) ≤ k₀ :=
      roundGridInv_ge_nat hy₀_ge_Sgt
    exact le_trans (Nat.cast_le.mpr (Nat.ceil_le.mpr hk₁_le_Sgt)) hk₀_ge_Sgt
  have hy₀_le_card : y₀ ≤ (S.card : ℝ) := by
    calc
      y₀ = ∑ j ∈ S, delta0 g H (d j) := rfl
      _ ≤ ∑ _j ∈ S, (1 : ℝ) := Finset.sum_le_sum (fun j _ => min_le_left _ _)
      _ = (S.card : ℝ) := by simp
  have hk₀_le_card : k₀ ≤ (S.card : ℝ) :=
    roundGridInv_le_nat hϑ_nonneg hy₀_le_card
  have hy₀_ge_1 : 1 ≤ y₀ := by
    by_cases hex : ∃ j ∈ S, g * H ≤ d j
    · obtain ⟨j₀, hj₀S, hj₀⟩ := hex
      have hterm : delta0 g H (d j₀) = 1 := by
        unfold delta0
        exact min_eq_left ((one_le_div hgH_pos).mpr hj₀)
      have hle : delta0 g H (d j₀) ≤ y₀ :=
        Finset.single_le_sum (fun j _ => hd0_nonneg j) hj₀S
      linarith
    · push_neg at hex
      have hsum_rivals : ∑ j ∈ S, d j = 1 - d i := by
        have h := Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)
        linarith [hd_sum]
      have hy₀_sum_eq : y₀ = (1 - d i) / (g * H) := by
        calc
          y₀ = ∑ j ∈ S, delta0 g H (d j) := rfl
          _ = ∑ j ∈ S, d j / (g * H) := by
            refine Finset.sum_congr rfl (fun j hj => ?_)
            unfold delta0
            exact min_eq_right ((div_le_one hgH_pos).mpr (hex j hj).le)
          _ = (∑ j ∈ S, d j) / (g * H) := (Finset.sum_div S d (g * H)).symm
          _ = (1 - d i) / (g * H) := by rw [hsum_rivals]
      have ht_le : d i ≤ 66 / 100 := hd_le_M i
      rw [hy₀_sum_eq, one_le_div hgH_pos]
      linarith
  have hk₀_ge_1 : 1 ≤ k₀ := by
    simpa using roundGridInv_ge_nat (m := m) (y := y₀) (ϑ := ϑ) (n := 1) (by simpa using hy₀_ge_1)
  have hex_gt_H := exists_gt_H_of_root d hd_nonneg hd_sum hg_pos hν_nonneg hν_lt_wbar hH_pos hH_root
  refine ⟨hk₁_nonneg, hNatCeil, ⟨hy₀_le_card, hk₀_le_card⟩, hk₀_ge_1, ?_, ?_⟩
  · intro hc_cases
    have hy₁_of_le_H : d i ≤ H → 1 ≤ y₁ := by
      intro ht_le_H
      obtain ⟨j₀, hj₀⟩ := hex_gt_H
      have hj₀_ne : j₀ ≠ i := fun heq => by subst heq; linarith
      have hj₀S : j₀ ∈ S := Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ j₀⟩
      have hterm : delta1 g H (d j₀) = 1 := delta1_eq_one_of_H_le hg_lt hH_pos hj₀.le
      have hle : delta1 g H (d j₀) ≤ y₁ :=
        Finset.single_le_sum (fun j _ => hd1_nonneg (d j)) hj₀S
      linarith
    have hy₁_ge_1 : 1 ≤ y₁ := by
      rcases hc_cases with rfl | rfl | rfl
      · exact hy₁_of_le_H (by have := hc.2; nlinarith [hg_lt, hH_pos])
      · exact hy₁_of_le_H hc.2
      · have ht_gt_H : H < d i := hc.1
        have hn₁_ge2 : 2 ≤ ∑ j, delta1 g H (d j) := hc.2
        have hsplit := Finset.add_sum_erase Finset.univ (fun j => delta1 g H (d j))
          (Finset.mem_univ i)
        have hdi : delta1 g H (d i) = 1 := delta1_eq_one_of_H_le hg_lt hH_pos ht_gt_H.le
        change 1 ≤ ∑ j ∈ S, delta1 g H (d j)
        linarith
    simpa using roundGridInv_ge_nat (m := m) (y := y₁) (ϑ := ϑ) (n := 1) (by simpa using hy₁_ge_1)
  · intro hc3
    subst hc3
    rcases hc with ⟨ht_gt_H, hn₁_cond⟩
    have hrivals_le_H : ∀ j, j ≠ i → d j ≤ H := by
      rcases hn₁_cond with hn₁_lt | ⟨_, hs2⟩
      · have hsplit := Finset.add_sum_erase Finset.univ (fun j => delta1 g H (d j))
          (Finset.mem_univ i)
        have hdi : delta1 g H (d i) = 1 := delta1_eq_one_of_H_le hg_lt hH_pos ht_gt_H.le
        have hy₁_lt1 : y₁ < 1 := by
          change ∑ j ∈ S, delta1 g H (d j) < 1
          linarith
        intro j hj
        by_contra hgt
        push_neg at hgt
        have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
        have hterm : delta1 g H (d j) = 1 := delta1_eq_one_of_H_le hg_lt hH_pos hgt.le
        have hle : delta1 g H (d j) ≤ y₁ :=
          Finset.single_le_sum (fun j' _ => hd1_nonneg (d j')) hjS
        linarith
      · exact hs2
    refine ⟨hrivals_le_H, ?_⟩
    rw [← Finset.add_sum_erase Finset.univ (fun j => max (d j - H) 0) (Finset.mem_univ i)]
    have h_zero : ∑ j ∈ Finset.univ.erase i, max (d j - H) 0 = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      exact max_eq_right (sub_nonpos.mpr (hrivals_le_H j hne))
    have hi_eq : max (d i - H) 0 = d i - H := max_eq_left (sub_nonneg.mpr ht_gt_H.le)
    rw [h_zero, add_zero, hi_eq]
    ring

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_rounded_count_properties : S_clm_rounded_count_properties := by
  unfold S_clm_rounded_count_properties
  intro ι _ _ d hd_nonneg hd_sum hd_le_M i _ht_pos g ν wbar H hg_pos hg_lt
    hν_nonneg hν_lt_wbar hH_pos hH_root hgH_lt c hc m ϑ hϑ_nonneg _hϑ_lt
  classical
  intro t U V n₀ n₁ Δ₀ Δ₁ y₀ y₁ ωInv k₀ k₁
  have hgH_pos : 0 < g * H := mul_pos hg_pos hH_pos
  have h1gH_pos : 0 < (1 - g) * H := mul_pos (sub_pos.mpr hg_lt) hH_pos
  have hn₀_eq : n₀ = ∑ j, delta0 g H (d j) := by
    have hsum : 1 - U = (g * H) * ∑ j, delta0 g H (d j) := by
      calc
        1 - U = ∑ j, d j - ∑ j, max (d j - g * H) 0 := by rw [hd_sum]
        _ = ∑ j, (d j - max (d j - g * H) 0) := (Finset.sum_sub_distrib _ _).symm
        _ = ∑ j, (g * H) * delta0 g H (d j) :=
          Finset.sum_congr rfl (fun j _ => sub_max_eq_mul_delta0 hgH_pos)
        _ = (g * H) * ∑ j, delta0 g H (d j) := (Finset.mul_sum _ _ _).symm
    change (1 - U) / (g * H) = ∑ j, delta0 g H (d j)
    rw [hsum, mul_div_cancel_left₀ _ hgH_pos.ne']
  have hn₁_eq : n₁ = ∑ j, delta1 g H (d j) := by
    have hsum : U - V = ((1 - g) * H) * ∑ j, delta1 g H (d j) := by
      calc
        U - V = ∑ j, (max (d j - g * H) 0 - max (d j - H) 0) :=
          (Finset.sum_sub_distrib _ _).symm
        _ = ∑ j, ((1 - g) * H) * delta1 g H (d j) :=
          Finset.sum_congr rfl (fun j _ => max_sub_max_eq_mul_delta1 hg_lt hH_pos)
        _ = ((1 - g) * H) * ∑ j, delta1 g H (d j) := (Finset.mul_sum _ _ _).symm
    change (U - V) / ((1 - g) * H) = ∑ j, delta1 g H (d j)
    rw [hsum, mul_div_cancel_left₀ _ h1gH_pos.ne']
  have hy₀_eq : y₀ = ∑ j ∈ Finset.univ.erase i, delta0 g H (d j) := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => delta0 g H (d j)) (Finset.mem_univ i)
    have hΔ₀ : Δ₀ = delta0 g H (d i) := rfl
    change n₀ - Δ₀ = ∑ j ∈ Finset.univ.erase i, delta0 g H (d j)
    rw [hn₀_eq, hΔ₀, ← hsplit]
    ring
  have hy₁_eq : y₁ = ∑ j ∈ Finset.univ.erase i, delta1 g H (d j) := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => delta1 g H (d j)) (Finset.mem_univ i)
    have hΔ₁ : Δ₁ = delta1 g H (d i) := rfl
    change n₁ - Δ₁ = ∑ j ∈ Finset.univ.erase i, delta1 g H (d j)
    rw [hn₁_eq, hΔ₁, ← hsplit]
    ring
  have hk₀_eq : k₀ = roundGridInv (2 ^ m : ℝ) y₀ ϑ := rfl
  have hk₁_eq : k₁ = roundGridInv (2 ^ m : ℝ) y₁ ϑ := rfl
  have hc' : roundedCaseCond g H (∑ j, delta1 g H (d j)) (d i) (∀ j, j ≠ i → d j ≤ H) c := by
    rwa [← hn₁_eq]
  have hcore := rounded_count_core d hd_nonneg hd_sum hd_le_M i g ν wbar H
    hg_pos hg_lt hν_nonneg hν_lt_wbar hH_pos hH_root hgH_lt c hc' m ϑ hϑ_nonneg
  rw [hk₀_eq, hk₁_eq, hy₀_eq, hy₁_eq]
  exact hcore

end UL
