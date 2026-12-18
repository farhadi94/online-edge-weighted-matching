import UL.Stmt.clm_v3
import UL.Proof.clm_v3.Race5.Data
set_option autoImplicit false

namespace UL

section Helpers

open UL.ClmV3
open UL.Proof_clm_v3.Race5

private lemma mkBoxZ_h (x : BoxZ) : ((mkBoxZ x).h : ℝ) = (x.h : ℝ) / 100000000 := by
  unfold mkBoxZ mkBox; push_cast; rfl

private lemma mkBoxZ_H (x : BoxZ) : ((mkBoxZ x).H : ℝ) = (x.H : ℝ) / 100000000 := by
  unfold mkBoxZ mkBox; push_cast; rfl

private lemma mkBoxZ_Hm (x : BoxZ) : ((mkBoxZ x).H_minus : ℝ) = (x.Hm : ℝ) / 100000000 := by
  unfold mkBoxZ mkBox; push_cast; rfl

private lemma mkBoxZ_l (x : BoxZ) : ((mkBoxZ x).l : ℝ) = (x.l : ℝ) / 100000000 := by
  unfold mkBoxZ mkBox; push_cast; rfl

private lemma mkBoxZ_m (x : BoxZ) : ((mkBoxZ x).m : ℝ) = (x.m : ℝ) / 100000000 := by
  unfold mkBoxZ mkBox; push_cast; rfl

private lemma mkBoxZ_U (x : BoxZ) : ((mkBoxZ x).U : ℝ) = (x.U : ℝ) / 100000000 := by
  unfold mkBoxZ mkBox; push_cast; rfl

private lemma mkBoxZ_V (x : BoxZ) : ((mkBoxZ x).V : ℝ) = (x.V : ℝ) / 100000000 := by
  unfold mkBoxZ mkBox; push_cast; rfl

private lemma mkBoxZ_alpha (x : BoxZ) : ((mkBoxZ x).alpha : ℝ) = (x.a : ℝ) / 100000000 := by
  unfold mkBoxZ mkBox; push_cast; rfl

private lemma mkBoxZ_beta (x : BoxZ) : ((mkBoxZ x).beta : ℝ) = (x.b : ℝ) / 100000000 := by
  unfold mkBoxZ mkBox; push_cast; rfl

private lemma fixedBox_valid_of_boxZValid (x : BoxZ) (hx : boxZValid x = true) :
    FixedBox.Valid (mkBoxZ x) := by
  simp only [boxZValid, Bool.and_eq_true, decide_eq_true_eq] at hx
  rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  unfold FixedBox.Valid mkBoxZ mkBox
  have hE : (0 : ℚ) < 100000000 := by norm_num
  have hE0 : (0 : ℚ) ≤ 100000000 := hE.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · exact div_pos (by exact_mod_cast h1) hE
  · exact div_le_div_of_nonneg_right (by exact_mod_cast h2) hE0
  · exact div_le_div_of_nonneg_right (by exact_mod_cast h3) hE0
  · exact div_nonneg (by exact_mod_cast h4) hE0
  · exact div_le_div_of_nonneg_right (by exact_mod_cast h5) hE0
  · exact (div_le_one hE).mpr (by exact_mod_cast h6)
  · exact div_nonneg (by exact_mod_cast h7) hE0
  · exact div_le_div_of_nonneg_right (by exact_mod_cast h8) hE0
  · exact (div_le_one hE).mpr (by exact_mod_cast h9)
  · exact div_nonneg (by exact_mod_cast h10) hE0
  · exact div_nonneg (by exact_mod_cast h11) hE0

private lemma excess_nonneg {ι : Type} [Fintype ι] (d : ι → ℝ) (c : ℝ) :
    0 ≤ excess d c :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

private lemma excess_antitone {ι : Type} [Fintype ι] (d : ι → ℝ) {c₁ c₂ : ℝ} (h : c₁ ≤ c₂) :
    excess d c₂ ≤ excess d c₁ := by
  refine Finset.sum_le_sum fun j _ => ?_
  exact max_le (le_trans (sub_le_sub_left h (d j)) (le_max_left _ _)) (le_max_right _ _)

private lemma excess_continuous {ι : Type} [Fintype ι] (d : ι → ℝ) :
    Continuous (fun c => excess d c) := by
  unfold excess
  exact continuous_finset_sum _ fun _ _ => (continuous_const.sub continuous_id).max continuous_const

private lemma excess_lower_of_pos {ι : Type} [Fintype ι] (d : ι → ℝ) {h c : ℝ}
    (hpos : 0 < excess d c) (hle : h ≤ c) :
    excess d c + (c - h) ≤ excess d h := by
  letI := Classical.decEq ι
  have hsum_pos : ∑ _j : ι, (0 : ℝ) < ∑ j : ι, max (d j - c) 0 := by
    simpa [excess] using hpos
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_lt_of_sum_lt hsum_pos
  have hc_lt : c < d j₀ := by
    rcases le_or_gt (d j₀) c with hdc | hcd
    · rw [max_eq_right (sub_nonpos.mpr hdc)] at hj₀
      exact False.elim (lt_irrefl 0 hj₀)
    · exact hcd
  have h_eq : max (d j₀ - h) 0 = max (d j₀ - c) 0 + (c - h) := by
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  have h_erase : ∑ j ∈ Finset.univ.erase j₀, max (d j - c) 0 ≤
      ∑ j ∈ Finset.univ.erase j₀, max (d j - h) 0 := by
    refine Finset.sum_le_sum fun j _ => ?_
    exact max_le (le_trans (sub_le_sub_left hle (d j)) (le_max_left _ _)) (le_max_right _ _)
  rw [excess, excess,
    ← Finset.add_sum_erase Finset.univ (fun j => max (d j - c) 0) (Finset.mem_univ j₀),
    ← Finset.add_sum_erase Finset.univ (fun j => max (d j - h) 0) (Finset.mem_univ j₀)]
  linarith

private lemma excess_upper_ratio {ι : Type} [Fintype ι] (d : ι → ℝ)
    (hd_nonneg : ∀ j, 0 ≤ d j) (hd_sum : ∑ j, d j = 1)
    {h c : ℝ} (hh : 0 ≤ h) (hle : h ≤ c) (hc : 0 < c) :
    excess d h ≤ 1 - (h / c) * (1 - excess d c) := by
  have hdecomp : ∀ r : ℝ, excess d r + ∑ j : ι, min (d j) r = 1 := by
    intro r
    unfold excess
    rw [← Finset.sum_add_distrib, ← hd_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases le_total (d j) r with hdr | hrd
    · rw [max_eq_right (sub_nonpos.mpr hdr), min_eq_left hdr, zero_add]
    · rw [max_eq_left (sub_nonneg.mpr hrd), min_eq_right hrd, sub_add_cancel]
  have hterm : ∀ j : ι, (h / c) * min (d j) c ≤ min (d j) h := by
    intro j
    apply le_min
    · have hhc1 : h / c ≤ 1 := (div_le_one hc).mpr hle
      have hmin_nonneg : 0 ≤ min (d j) c := le_min (hd_nonneg j) hc.le
      calc
        (h / c) * min (d j) c ≤ 1 * min (d j) c := mul_le_mul_of_nonneg_right hhc1 hmin_nonneg
        _ = min (d j) c := one_mul _
        _ ≤ d j := min_le_left _ _
    · have hhc0 : 0 ≤ h / c := div_nonneg hh hc.le
      calc
        (h / c) * min (d j) c ≤ (h / c) * c := mul_le_mul_of_nonneg_left (min_le_right _ _) hhc0
        _ = h := div_mul_cancel₀ h hc.ne'
  have hsum_le : (h / c) * ∑ j : ι, min (d j) c ≤ ∑ j : ι, min (d j) h := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hterm j
  have h1 : ∑ j : ι, min (d j) c = 1 - excess d c := eq_sub_of_add_eq' (hdecomp c)
  have h2 : ∑ j : ι, min (d j) h = 1 - excess d h := eq_sub_of_add_eq' (hdecomp h)
  rw [h1, h2] at hsum_le
  linarith

private lemma int_ediv_le_div_real (b q : ℤ) (hq : 0 < q) :
    ((b / q : ℤ) : ℝ) ≤ (b : ℝ) / (q : ℝ) := by
  have hmul : (b / q) * q ≤ b := Int.ediv_mul_le b (ne_of_gt hq)
  have hmulR : ((b / q : ℤ) : ℝ) * (q : ℝ) ≤ (b : ℝ) := by exact_mod_cast hmul
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  exact (le_div_iff₀ hqR).mpr hmulR

private lemma hinge_ratio_le {c t top : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (htt : t ≤ top) :
    top * max (t - c) 0 ≤ t * max (top - c) 0 := by
  rcases le_total t c with htc | hct
  · rw [max_eq_right (sub_nonpos.mpr htc), mul_zero]
    exact mul_nonneg ht (le_max_right _ _)
  · rw [max_eq_left (sub_nonneg.mpr hct), max_eq_left (by linarith)]
    nlinarith

private lemma div_min_cast (a b : ℤ) :
    ((min a b : ℤ) : ℝ) / 100000000 = min ((a : ℝ) / 100000000) ((b : ℝ) / 100000000) := by
  rcases le_total a b with hab | hba
  · have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    rw [min_eq_left hab, min_eq_left (div_le_div_of_nonneg_right habR (by norm_num))]
  · have hbaR : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
    rw [min_eq_right hba, min_eq_right (div_le_div_of_nonneg_right hbaR (by norm_num))]

private lemma boxes_valid_all :
    ∀ b ∈ tailBoxes ++ bridgeBoxes, FixedBox.Valid b := by
  intro b hb
  rw [List.mem_append, tailBoxes_eq, bridgeBoxes_eq, mem_mapBox, mem_mapBox] at hb
  rcases hb with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact fixedBox_valid_of_boxZValid x (tailRaw_valid hx)
  · exact fixedBox_valid_of_boxZValid x (bridgeRaw_valid hx)

private lemma dispersed_cover {ι : Type} [Fintype ι] (d : ι → ℝ)
    (hd0 : ∀ j, 0 ≤ d j) (hd1 : ∑ j, d j = 1)
    (hA9 : excess d (9 / 100) ≤ 145 / 1000) :
    ∃ b ∈ tailBoxes, inRegion b d := by
  rcases le_or_gt (excess d (15 / 1000)) (145 / 1000) with h15 | h15
  · -- Residual region: h = 300000, Hm = H = 1500000, V = 14500000, beta = 0
    have hres := tail_residual_z
    unfold checkTailResidualZ at hres
    simp only [Bool.and_eq_true] at hres
    rcases hres with ⟨hchk, hcov⟩
    set grp := tailRaw.filter (fun x => decide (x.Hm = 1500000 ∧ x.H = 1500000))
    have hchk' : ∀ x ∈ grp, x.h = 300000 ∧ x.V = 14500000 ∧ x.b = 0 := by
      intro x hx
      have hx' := allCheck_iff.mp hchk x hx
      simpa only [decide_eq_true_eq] using hx'
    have hlo : ((0 : ℤ) : ℝ) / 100000000 ≤ excess d (300000 / 100000000) := by
      simpa using excess_nonneg d (300000 / 100000000)
    have hup : excess d (300000 / 100000000) ≤
        ((100000000 - (85500000 * 300000) / 1500000 : ℤ) : ℝ) / 100000000 := by
      have hrat := excess_upper_ratio d hd0 hd1
        (h := 300000 / 100000000) (c := 15 / 1000) (by norm_num) (by norm_num) (by norm_num)
      have h15_le : 1 - (145 / 1000 : ℝ) ≤ 1 - excess d (15 / 1000) := by linarith
      have hcoeff : (0 : ℝ) ≤ (300000 / 100000000 : ℝ) / (15 / 1000) := by norm_num
      have hmul := mul_le_mul_of_nonneg_left h15_le hcoeff
      norm_num at hmul ⊢
      linarith
    obtain ⟨x, hxgrp, hxl, hxU⟩ := coversZ_box_LU hcov hlo hup
    have hx_mem : x ∈ tailRaw := (List.mem_filter.mp hxgrp).1
    have hx_HHm : x.Hm = 1500000 ∧ x.H = 1500000 := by
      simpa only [decide_eq_true_eq] using (List.mem_filter.mp hxgrp).2
    obtain ⟨hxh, hxV, hxb⟩ := hchk' x hxgrp
    refine ⟨mkBoxZ x, ?_, ?_⟩
    · rw [tailBoxes_eq, mem_mapBox]
      exact ⟨x, hx_mem, rfl⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [mkBoxZ_l, mkBoxZ_h, hxh]; exact hxl
      · rw [mkBoxZ_U, mkBoxZ_h, hxh]; exact hxU
      · rw [mkBoxZ_H, mkBoxZ_V, hx_HHm.2, hxV]
        rw [show ((1500000 : ℤ) : ℝ) / 100000000 = 15 / 1000 by norm_num,
            show ((14500000 : ℤ) : ℝ) / 100000000 = 145 / 1000 by norm_num]
        exact h15
      · intro hbeta
        simp only [mkBoxZ, mkBox, hxb] at hbeta
        norm_num at hbeta
  · -- Intermediate value theorem on [15/1000, 9/100]
    have hivt : ∃ Hstar ∈ Set.Icc (15 / 1000 : ℝ) (9 / 100),
        excess d Hstar = (145 / 1000 : ℝ) :=
      intermediate_value_Icc' (by norm_num) (excess_continuous d).continuousOn ⟨hA9, h15.le⟩
    obtain ⟨Hstar, ⟨hHstar_lo, hHstar_hi⟩, hHstar_val⟩ := hivt
    have hHstar_lo' : ((1500000 : ℤ) : ℝ) / 100000000 ≤ Hstar := by
      have : ((1500000 : ℤ) : ℝ) / 100000000 = 15 / 1000 := by norm_num
      linarith
    have hHstar_hi' : Hstar ≤ ((9000000 : ℤ) : ℝ) / 100000000 := by
      have : ((9000000 : ℤ) : ℝ) / 100000000 = 9 / 100 := by norm_num
      linarith
    obtain ⟨p, hp_rev, hp1, hp2⟩ := coversZ_sound tail_ranges_z hHstar_lo' hHstar_hi'
    have hp : p ∈ tailRangesZ := List.mem_reverse.mp hp_rev
    have hgrp_chk := allCheck_iff.mp tail_groups_z p hp
    unfold checkTailGroupZ at hgrp_chk
    set grp := tailRaw.filter (fun x => decide (x.Hm = p.1 ∧ x.H = p.2))
    cases hgrp_eq : grp with
    | nil =>
      rw [hgrp_eq] at hgrp_chk
      simp at hgrp_chk
    | cons x₀ rest =>
      rw [hgrp_eq] at hgrp_chk
      simp only [Bool.and_eq_true] at hgrp_chk
      rcases hgrp_chk with ⟨hchk, hcov⟩
      have hx₀_mem : x₀ ∈ grp := by rw [hgrp_eq]; exact List.mem_cons_self
      have hx₀_tail : x₀ ∈ tailRaw := (List.mem_filter.mp hx₀_mem).1
      have hx₀_p : x₀.Hm = p.1 ∧ x₀.H = p.2 := by
        simpa only [decide_eq_true_eq] using (List.mem_filter.mp hx₀_mem).2
      have hx₀_valid := tailRaw_valid hx₀_tail
      simp only [boxZValid, Bool.and_eq_true, decide_eq_true_eq] at hx₀_valid
      rcases hx₀_valid with ⟨hh_pos, hh_Hm, hHm_H, _⟩
      have h_le_p1 : x₀.h ≤ p.1 := by omega
      have hp1_le_p2 : p.1 ≤ p.2 := by omega
      have hp2_pos : 0 < p.2 := by omega
      have hlo_bound : ((14500000 + p.1 - x₀.h : ℤ) : ℝ) / 100000000 ≤
          excess d ((x₀.h : ℝ) / 100000000) := by
        have hpos_star : 0 < excess d Hstar := by linarith
        have hle_h_star : (x₀.h : ℝ) / 100000000 ≤ Hstar := by
          have : (x₀.h : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast h_le_p1
          linarith
        have hlow := excess_lower_of_pos d hpos_star hle_h_star
        rw [hHstar_val] at hlow
        push_cast
        linarith
      have hhi_bound : excess d ((x₀.h : ℝ) / 100000000) ≤
          ((100000000 - (85500000 * x₀.h) / p.2 : ℤ) : ℝ) / 100000000 := by
        have hh_nonneg : (0 : ℝ) ≤ (x₀.h : ℝ) / 100000000 := by
          have : (0 : ℝ) < (x₀.h : ℝ) := by exact_mod_cast hh_pos
          linarith
        have hp2_posR : (0 : ℝ) < (p.2 : ℝ) / 100000000 := by
          have : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast hp2_pos
          linarith
        have hh_le_p2 : (x₀.h : ℝ) / 100000000 ≤ (p.2 : ℝ) / 100000000 := by
          have : (x₀.h : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast (le_trans h_le_p1 hp1_le_p2)
          linarith
        have hrat := excess_upper_ratio d hd0 hd1 hh_nonneg hh_le_p2 hp2_posR
        have hAp2 : excess d ((p.2 : ℝ) / 100000000) ≤ 145 / 1000 := by
          rw [← hHstar_val]
          exact excess_antitone d hp2
        have h1m : 1 - (145 / 1000 : ℝ) ≤ 1 - excess d ((p.2 : ℝ) / 100000000) := by linarith
        have hratio_eq : ((x₀.h : ℝ) / 100000000) / ((p.2 : ℝ) / 100000000) =
            (x₀.h : ℝ) / (p.2 : ℝ) := by field_simp
        have hratio_nonneg : 0 ≤ (x₀.h : ℝ) / (p.2 : ℝ) := by
          have h1 : (0 : ℝ) < (x₀.h : ℝ) := by exact_mod_cast hh_pos
          have h2 : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast hp2_pos
          exact div_nonneg h1.le h2.le
        rw [hratio_eq] at hrat
        have hmul := mul_le_mul_of_nonneg_left h1m hratio_nonneg
        have hed := int_ediv_le_div_real (85500000 * x₀.h) p.2 hp2_pos
        have hcomb : 1 - ((x₀.h : ℝ) / (p.2 : ℝ)) * (1 - 145 / 1000) =
            ((100000000 : ℝ) - ((85500000 * x₀.h : ℤ) : ℝ) / (p.2 : ℝ)) / 100000000 := by
          push_cast
          ring
        have hed2 : ((100000000 : ℝ) - ((85500000 * x₀.h : ℤ) : ℝ) / (p.2 : ℝ)) / 100000000 ≤
            ((100000000 - (85500000 * x₀.h) / p.2 : ℤ) : ℝ) / 100000000 := by
          push_cast at hed ⊢
          linarith
        have hsub : 1 - ((x₀.h : ℝ) / (p.2 : ℝ)) * (1 - excess d ((p.2 : ℝ) / 100000000)) ≤
            1 - ((x₀.h : ℝ) / (p.2 : ℝ)) * (1 - 145 / 1000) := sub_le_sub_left hmul 1
        linarith
      have hcov' : coversZ (14500000 + p.1 - x₀.h) (100000000 - (85500000 * x₀.h) / p.2)
          (((x₀ :: rest).map (fun x => (x.l, x.U))).reverse) = true := hcov
      rw [← hgrp_eq] at hcov'
      obtain ⟨x, hxgrp, hxl, hxU⟩ := coversZ_box_LU hcov' hlo_bound hhi_bound
      have hx_tail : x ∈ tailRaw := (List.mem_filter.mp hxgrp).1
      have hx_p : x.Hm = p.1 ∧ x.H = p.2 := by
        simpa only [decide_eq_true_eq] using (List.mem_filter.mp hxgrp).2
      have hchk_x := allCheck_iff.mp hchk x (by rw [← hgrp_eq]; exact hxgrp)
      simp only [decide_eq_true_eq] at hchk_x
      rcases hchk_x with ⟨hxh, hxV, hxm, _⟩
      refine ⟨mkBoxZ x, ?_, ?_⟩
      · rw [tailBoxes_eq, mem_mapBox]
        exact ⟨x, hx_tail, rfl⟩
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [mkBoxZ_l, mkBoxZ_h, hxh]; exact hxl
        · rw [mkBoxZ_U, mkBoxZ_h, hxh]; exact hxU
        · rw [mkBoxZ_H, mkBoxZ_V, hx_p.2, hxV]
          have hAp2 : excess d ((p.2 : ℝ) / 100000000) ≤ 145 / 1000 := by
            rw [← hHstar_val]
            exact excess_antitone d hp2
          rw [show ((14500000 : ℤ) : ℝ) / 100000000 = 145 / 1000 by norm_num]
          exact hAp2
        · intro _
          rw [mkBoxZ_m, mkBoxZ_Hm, hxm, hx_p.1]
          have hAp1 : 145 / 1000 ≤ excess d ((p.1 : ℝ) / 100000000) := by
            rw [← hHstar_val]
            exact excess_antitone d hp1
          rw [show ((14500000 : ℤ) : ℝ) / 100000000 = 145 / 1000 by norm_num]
          exact hAp1

private lemma transition_cover {ι : Type} [Fintype ι] (d : ι → ℝ)
    (hd0 : ∀ j, 0 ≤ d j) (hd1 : ∑ j, d j = 1)
    (hA9_lo : 145 / 1000 ≤ excess d (9 / 100))
    (hpsi : psi d (9 / 100) ≤ 28 / 100) :
    ∃ b ∈ bridgeBoxes, inRegion b d := by
  have h_small_eq : (23 / 100 : ℝ) * (9 / 100) = 2070000 / 100000000 := by norm_num
  have hA9_pos : 0 < excess d (9 / 100) := by linarith
  have hlow_s := excess_lower_of_pos d hA9_pos (h := 2070000 / 100000000) (by norm_num)
  have hpsi' : excess d (9 / 100) + (23 / 100 : ℝ) * excess d (2070000 / 100000000) ≤ 28 / 100 := by
    simpa only [psi, h_small_eq] using hpsi
  have hA9_up : excess d (9 / 100) ≤ ((21468374 : ℤ) : ℝ) / 100000000 := by
    norm_num
    linarith
  have hA9_lo' : ((14500000 : ℤ) : ℝ) / 100000000 ≤ excess d (9 / 100) := by
    linarith
  obtain ⟨p, hp, hp1, hp2⟩ := coversZ_sound bridge_ranges_z hA9_lo' hA9_up
  have hgrp_chk := allCheck_iff.mp bridge_groups_z p hp
  unfold checkBridgeGroupZ at hgrp_chk
  set grp := bridgeRaw.filter (fun x => decide (x.m = p.1 ∧ x.V = p.2))
  cases hgrp_eq : grp with
  | nil =>
    rw [hgrp_eq] at hgrp_chk
    simp at hgrp_chk
  | cons x₀ rest =>
    rw [hgrp_eq] at hgrp_chk
    simp only [Bool.and_eq_true] at hgrp_chk
    rcases hgrp_chk with ⟨hchk, hcov⟩
    have hx₀_mem : x₀ ∈ grp := by rw [hgrp_eq]; exact List.mem_cons_self
    have hx₀_p : x₀.m = p.1 ∧ x₀.V = p.2 := by
      simpa only [decide_eq_true_eq] using (List.mem_filter.mp hx₀_mem).2
    have hchk_x₀ := allCheck_iff.mp hchk x₀ (by rw [← hgrp_eq]; exact hx₀_mem)
    simp only [decide_eq_true_eq] at hchk_x₀
    rcases hchk_x₀ with ⟨_, hx₀_h_pos, hx₀_h_le, _, _, hx₀_m_ge, _⟩
    have hp1_ge : 14500000 ≤ p.1 := by omega
    have hlo_bound : ((p.1 + 9000000 - x₀.h : ℤ) : ℝ) / 100000000 ≤
        excess d ((x₀.h : ℝ) / 100000000) := by
      have hh_le_9 : (x₀.h : ℝ) / 100000000 ≤ 9 / 100 := by
        have : (x₀.h : ℝ) ≤ 2070000 := by exact_mod_cast hx₀_h_le
        linarith
      have hlow := excess_lower_of_pos d hA9_pos hh_le_9
      push_cast
      linarith
    have hhi_bound : excess d ((x₀.h : ℝ) / 100000000) ≤
        ((100000000 - (100000000 * x₀.h * (p.1 - 5000000)) / (2070000 * 23000000) : ℤ) : ℝ) /
          100000000 := by
      have hh_nonneg : (0 : ℝ) ≤ (x₀.h : ℝ) / 100000000 := by
        have : (0 : ℝ) < (x₀.h : ℝ) := by exact_mod_cast hx₀_h_pos
        linarith
      have hh_le_s : (x₀.h : ℝ) / 100000000 ≤ 2070000 / 100000000 := by
        have : (x₀.h : ℝ) ≤ 2070000 := by exact_mod_cast hx₀_h_le
        linarith
      have hrat := excess_upper_ratio d hd0 hd1 hh_nonneg hh_le_s (by norm_num)
      have hAs_bound : ((p.1 : ℝ) - 5000000) / 23000000 ≤
          1 - excess d (2070000 / 100000000) := by
        linarith
      have hratio_eq : ((x₀.h : ℝ) / 100000000) / (2070000 / 100000000 : ℝ) =
          (x₀.h : ℝ) / 2070000 := by ring
      have hratio_nonneg : 0 ≤ (x₀.h : ℝ) / 2070000 := by
        have : (0 : ℝ) < (x₀.h : ℝ) := by exact_mod_cast hx₀_h_pos
        linarith
      rw [hratio_eq] at hrat
      have hmul := mul_le_mul_of_nonneg_left hAs_bound hratio_nonneg
      have hden_pos : (0 : ℤ) < 2070000 * 23000000 := by norm_num
      have hed := int_ediv_le_div_real (100000000 * x₀.h * (p.1 - 5000000))
        (2070000 * 23000000) hden_pos
      have hcomb : 1 - ((x₀.h : ℝ) / 2070000) * (((p.1 : ℝ) - 5000000) / 23000000) =
          ((100000000 : ℝ) -
            ((100000000 * x₀.h * (p.1 - 5000000) : ℤ) : ℝ) / ((2070000 * 23000000 : ℤ) : ℝ)) /
              100000000 := by
        push_cast
        ring
      have hed2 : ((100000000 : ℝ) -
            ((100000000 * x₀.h * (p.1 - 5000000) : ℤ) : ℝ) / ((2070000 * 23000000 : ℤ) : ℝ)) /
              100000000 ≤
          ((100000000 - (100000000 * x₀.h * (p.1 - 5000000)) / (2070000 * 23000000) : ℤ) : ℝ) /
            100000000 := by
        push_cast at hed ⊢
        linarith
      have hsub : 1 - ((x₀.h : ℝ) / 2070000) * (1 - excess d (2070000 / 100000000)) ≤
          1 - ((x₀.h : ℝ) / 2070000) * (((p.1 : ℝ) - 5000000) / 23000000) :=
        sub_le_sub_left hmul 1
      linarith
    have hcov' : coversZ (p.1 + 9000000 - x₀.h)
        (100000000 - (100000000 * x₀.h * (p.1 - 5000000)) / (2070000 * 23000000))
        (((x₀ :: rest).map (fun x => (x.l, x.U))).reverse) = true := hcov
    rw [← hgrp_eq] at hcov'
    obtain ⟨x, hxgrp, hxl, hxU⟩ := coversZ_box_LU hcov' hlo_bound hhi_bound
    have hx_bridge : x ∈ bridgeRaw := (List.mem_filter.mp hxgrp).1
    have hx_p : x.m = p.1 ∧ x.V = p.2 := by
      simpa only [decide_eq_true_eq] using (List.mem_filter.mp hxgrp).2
    have hchk_x := allCheck_iff.mp hchk x (by rw [← hgrp_eq]; exact hxgrp)
    simp only [decide_eq_true_eq] at hchk_x
    rcases hchk_x with ⟨hxh, _, _, hxH, hxHm, _, _⟩
    refine ⟨mkBoxZ x, ?_, ?_⟩
    · rw [bridgeBoxes_eq, mem_mapBox]
      exact ⟨x, hx_bridge, rfl⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [mkBoxZ_l, mkBoxZ_h, hxh]; exact hxl
      · rw [mkBoxZ_U, mkBoxZ_h, hxh]; exact hxU
      · rw [mkBoxZ_H, mkBoxZ_V, hxH, hx_p.2]
        have : ((9000000 : ℤ) : ℝ) / 100000000 = (9 / 100 : ℝ) := by norm_num
        rw [this]
        exact hp2
      · intro _
        rw [mkBoxZ_m, mkBoxZ_Hm, hxHm, hx_p.1]
        have : ((9000000 : ℤ) : ℝ) / 100000000 = (9 / 100 : ℝ) := by norm_num
        rw [this]
        exact hp1

private lemma priceCurve_bound :
    ∀ b ∈ tailBoxes ++ bridgeBoxes, ∀ t : ℝ,
      0 ≤ t → t ≤ min M (min ((b.h : ℝ) + (b.U : ℝ)) ((b.H : ℝ) + (b.V : ℝ))) →
      priceCurve b t ≤ t / M := by
  intro b hb t ht0 httop
  rw [List.mem_append, tailBoxes_eq, bridgeBoxes_eq, mem_mapBox, mem_mapBox] at hb
  have hx_ex : ∃ x : BoxZ, mkBoxZ x = b ∧ boxZValid x = true ∧ boxZPriceTop x = true := by
    rcases hb with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨x, rfl, tailRaw_valid hx, tailRaw_price hx⟩
    · exact ⟨x, rfl, bridgeRaw_valid hx, bridgeRaw_price hx⟩
  obtain ⟨x, rfl, hval, hpt⟩ := hx_ex
  unfold priceCurve
  apply max_le
  · unfold delta M
    linarith
  · simp only [boxZValid, Bool.and_eq_true, decide_eq_true_eq] at hval
    rcases hval with ⟨hh_pos, hh_Hm, hHm_H, hl0, hlU, hU1, hm0, hmV, hV1, ha0, hb0⟩
    set topZ : ℤ := min 66000000 (min (x.h + x.U) (x.H + x.V))
    set topR : ℝ := (topZ : ℝ) / 100000000
    have htopZ_pos : 0 < topZ := by
      simp only [topZ, lt_min_iff]
      refine ⟨by norm_num, ?_, ?_⟩
      · omega
      · omega
    have htopR_pos : 0 < topR := by
      have : (0 : ℝ) < (topZ : ℝ) := by exact_mod_cast htopZ_pos
      dsimp [topR]
      linarith
    have htopR_eq : topR = min M (min (((mkBoxZ x).h : ℝ) + ((mkBoxZ x).U : ℝ))
        (((mkBoxZ x).H : ℝ) + ((mkBoxZ x).V : ℝ))) := by
      dsimp [topR, topZ]
      rw [div_min_cast, div_min_cast]
      have hM : ((66000000 : ℤ) : ℝ) / 100000000 = M := by unfold M; norm_num
      have h1 : ((x.h + x.U : ℤ) : ℝ) / 100000000 =
          ((mkBoxZ x).h : ℝ) + ((mkBoxZ x).U : ℝ) := by
        rw [mkBoxZ_h, mkBoxZ_U]; push_cast; ring
      have h2 : ((x.H + x.V : ℤ) : ℝ) / 100000000 =
          ((mkBoxZ x).H : ℝ) + ((mkBoxZ x).V : ℝ) := by
        rw [mkBoxZ_H, mkBoxZ_V]; push_cast; ring
      rw [hM, h1, h2]
    have ht_le_top : t ≤ topR := by rwa [htopR_eq]
    have hhinge1 : topR * max (t - ((mkBoxZ x).h : ℝ)) 0 ≤
        t * max (topR - ((mkBoxZ x).h : ℝ)) 0 := by
      refine hinge_ratio_le ?_ ht0 ht_le_top
      rw [mkBoxZ_h]
      have : (0 : ℝ) < (x.h : ℝ) := by exact_mod_cast hh_pos
      linarith
    have hhinge2 : topR * max (t - ((mkBoxZ x).H_minus : ℝ)) 0 ≤
        t * max (topR - ((mkBoxZ x).H_minus : ℝ)) 0 := by
      refine hinge_ratio_le ?_ ht0 ht_le_top
      rw [mkBoxZ_Hm]
      have : (0 : ℝ) < (x.Hm : ℝ) := by exact_mod_cast (lt_of_lt_of_le hh_pos hh_Hm)
      linarith
    have haR : 0 ≤ ((mkBoxZ x).alpha : ℝ) := by
      rw [mkBoxZ_alpha]
      have : (0 : ℝ) ≤ (x.a : ℝ) := by exact_mod_cast ha0
      linarith
    have hbR : 0 ≤ ((mkBoxZ x).beta : ℝ) := by
      rw [mkBoxZ_beta]
      have : (0 : ℝ) ≤ (x.b : ℝ) := by exact_mod_cast hb0
      linarith
    have h_ratio_lin :
        topR * (t + ((mkBoxZ x).alpha : ℝ) * (max (t - ((mkBoxZ x).h : ℝ)) 0 -
              ((mkBoxZ x).l : ℝ) * t) +
            ((mkBoxZ x).beta : ℝ) * (max (t - ((mkBoxZ x).H_minus : ℝ)) 0 -
              ((mkBoxZ x).m : ℝ) * t)) ≤
        t * (topR + ((mkBoxZ x).alpha : ℝ) * (max (topR - ((mkBoxZ x).h : ℝ)) 0 -
              ((mkBoxZ x).l : ℝ) * topR) +
            ((mkBoxZ x).beta : ℝ) * (max (topR - ((mkBoxZ x).H_minus : ℝ)) 0 -
              ((mkBoxZ x).m : ℝ) * topR)) := by
      have ha_mul := mul_le_mul_of_nonneg_left hhinge1 haR
      have hb_mul := mul_le_mul_of_nonneg_left hhinge2 hbR
      nlinarith
    have hpt' : 66 * (100000000 * 100000000 * topZ +
        x.a * (100000000 * max (topZ - x.h) 0 - x.l * topZ) +
        x.b * (100000000 * max (topZ - x.Hm) 0 - x.m * topZ)) ≤
        100 * 100000000 * 100000000 * topZ := by
      simpa only [boxZPriceTop, decide_eq_true_eq] using hpt
    have hptR : (66 : ℝ) * ((100000000 : ℝ) * 100000000 * (topZ : ℝ) +
        (x.a : ℝ) * (100000000 * max ((topZ : ℝ) - (x.h : ℝ)) 0 - (x.l : ℝ) * (topZ : ℝ)) +
        (x.b : ℝ) * (100000000 * max ((topZ : ℝ) - (x.Hm : ℝ)) 0 - (x.m : ℝ) * (topZ : ℝ))) ≤
        100 * 100000000 * 100000000 * (topZ : ℝ) := by
      exact_mod_cast hpt'
    have hmax1 : max (topR - ((mkBoxZ x).h : ℝ)) 0 =
        max ((topZ : ℝ) - (x.h : ℝ)) 0 / 100000000 := by
      rw [mkBoxZ_h]
      dsimp [topR]
      rcases le_total (topZ : ℝ) (x.h : ℝ) with h | h
      · rw [max_eq_right (sub_nonpos.mpr h), max_eq_right, zero_div]
        linarith
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_left, sub_div]
        linarith
    have hmax2 : max (topR - ((mkBoxZ x).H_minus : ℝ)) 0 =
        max ((topZ : ℝ) - (x.Hm : ℝ)) 0 / 100000000 := by
      rw [mkBoxZ_Hm]
      dsimp [topR]
      rcases le_total (topZ : ℝ) (x.Hm : ℝ) with h | h
      · rw [max_eq_right (sub_nonpos.mpr h), max_eq_right, zero_div]
        linarith
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_left, sub_div]
        linarith
    have hL_top :
        topR + ((mkBoxZ x).alpha : ℝ) * (max (topR - ((mkBoxZ x).h : ℝ)) 0 -
              ((mkBoxZ x).l : ℝ) * topR) +
            ((mkBoxZ x).beta : ℝ) * (max (topR - ((mkBoxZ x).H_minus : ℝ)) 0 -
              ((mkBoxZ x).m : ℝ) * topR) ≤ topR / M := by
      have hscaled : (topR + ((mkBoxZ x).alpha : ℝ) * (max (topR - ((mkBoxZ x).h : ℝ)) 0 -
              ((mkBoxZ x).l : ℝ) * topR) +
            ((mkBoxZ x).beta : ℝ) * (max (topR - ((mkBoxZ x).H_minus : ℝ)) 0 -
              ((mkBoxZ x).m : ℝ) * topR)) * (66 * (100000000 : ℝ) * 100000000 * 100000000) ≤
          (topR / M) * (66 * (100000000 : ℝ) * 100000000 * 100000000) := by
        rw [hmax1, hmax2, mkBoxZ_alpha, mkBoxZ_l, mkBoxZ_beta, mkBoxZ_m]
        dsimp [topR]
        unfold M
        calc
          _ = (66 : ℝ) * ((100000000 : ℝ) * 100000000 * (topZ : ℝ) +
                (x.a : ℝ) * (100000000 * max ((topZ : ℝ) - (x.h : ℝ)) 0 - (x.l : ℝ) * (topZ : ℝ)) +
                (x.b : ℝ) * (100000000 * max ((topZ : ℝ) - (x.Hm : ℝ)) 0 - (x.m : ℝ) * (topZ : ℝ))) := by ring
          _ ≤ 100 * 100000000 * 100000000 * (topZ : ℝ) := hptR
          _ = _ := by ring
      exact le_of_mul_le_mul_right hscaled (by norm_num)
    have hmul_top :
        t * (topR + ((mkBoxZ x).alpha : ℝ) * (max (topR - ((mkBoxZ x).h : ℝ)) 0 -
              ((mkBoxZ x).l : ℝ) * topR) +
            ((mkBoxZ x).beta : ℝ) * (max (topR - ((mkBoxZ x).H_minus : ℝ)) 0 -
              ((mkBoxZ x).m : ℝ) * topR)) ≤ t * (topR / M) :=
      mul_le_mul_of_nonneg_left hL_top ht0
    have hfinal :
        topR * (t + ((mkBoxZ x).alpha : ℝ) * (max (t - ((mkBoxZ x).h : ℝ)) 0 -
              ((mkBoxZ x).l : ℝ) * t) +
            ((mkBoxZ x).beta : ℝ) * (max (t - ((mkBoxZ x).H_minus : ℝ)) 0 -
              ((mkBoxZ x).m : ℝ) * t)) ≤ topR * (t / M) := by
      calc
        topR * (t + ((mkBoxZ x).alpha : ℝ) * (max (t - ((mkBoxZ x).h : ℝ)) 0 -
              ((mkBoxZ x).l : ℝ) * t) +
            ((mkBoxZ x).beta : ℝ) * (max (t - ((mkBoxZ x).H_minus : ℝ)) 0 -
              ((mkBoxZ x).m : ℝ) * t))
          ≤ t * (topR + ((mkBoxZ x).alpha : ℝ) * (max (topR - ((mkBoxZ x).h : ℝ)) 0 -
              ((mkBoxZ x).l : ℝ) * topR) +
            ((mkBoxZ x).beta : ℝ) * (max (topR - ((mkBoxZ x).H_minus : ℝ)) 0 -
              ((mkBoxZ x).m : ℝ) * topR)) := h_ratio_lin
        _ ≤ t * (topR / M) := hmul_top
        _ = topR * (t / M) := by ring
    exact le_of_mul_le_mul_left hfinal htopR_pos

end Helpers

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_v3 : S_clm_v3 := by
  refine ⟨boxes_valid_all, ?_, ?_, priceCurve_bound⟩
  · intro ι _ d hd0 hd1 _ hA9
    exact dispersed_cover d hd0 hd1 hA9
  · intro ι _ d hd0 hd1 _ hA9_lo hpsi
    exact transition_cover d hd0 hd1 hA9_lo hpsi

end UL
