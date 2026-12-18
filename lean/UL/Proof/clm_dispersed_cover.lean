import UL.Stmt.clm_dispersed_cover
import UL.Stmt.clm_excess_ac_props
set_option autoImplicit false

namespace UL

private lemma dispersed_continuous {ι : Type*} [Fintype ι] (d : ι → ℝ) :
    Continuous (fun c => totalExcess d c) := by
  unfold totalExcess
  refine continuous_finset_sum Finset.univ fun j _ => ?_
  exact (continuous_const.sub continuous_id).max continuous_const

private lemma dispersed_antitone {ι : Type*} [Fintype ι] (d : ι → ℝ) :
    Antitone (fun c => totalExcess d c) := by
  intro a b hab
  refine Finset.sum_le_sum fun j _ => ?_
  exact max_le_max_right 0 (sub_le_sub_left hab (d j))

private lemma dispersed_entry_cap {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (h09 : totalExcess d (9 / 100) ≤ (145 / 1000 : ℝ)) (j : ι) :
    d j ≤ sec7M := by
  have hj : max (d j - 9 / 100) 0 ≤ totalExcess d (9 / 100) :=
    Finset.single_le_sum (f := fun k => max (d k - 9 / 100) 0)
      (fun k _ => le_max_right _ _) (Finset.mem_univ j)
  have hdj : d j - 9 / 100 ≤ max (d j - 9 / 100) 0 := le_max_left _ _
  have hsec : sec7M = (66 / 100 : ℝ) := by unfold sec7M sec7MQ; norm_num
  rw [hsec]
  linarith

private lemma dispersed_lower_of_pos {ι : Type*} [Fintype ι] (d : ι → ℝ)
    {h H_minus : ℝ} (hh : h ≤ H_minus) (hpos : 0 < totalExcess d H_minus) :
    totalExcess d H_minus + H_minus - h ≤ totalExcess d h := by
  have hex : ∃ j₀ : ι, H_minus < d j₀ := by
    by_contra hno
    push_neg at hno
    have hle : totalExcess d H_minus ≤ 0 :=
      Finset.sum_nonpos fun j _ => max_le (sub_nonpos.mpr (hno j)) le_rfl
    exact hpos.not_ge hle
  obtain ⟨j₀, hj₀⟩ := hex
  have hterm : ∀ j : ι, 0 ≤ max (d j - h) 0 - max (d j - H_minus) 0 := fun j =>
    sub_nonneg.mpr (max_le_max_right 0 (sub_le_sub_left hh (d j)))
  have hj₀_term : max (d j₀ - h) 0 - max (d j₀ - H_minus) 0 = H_minus - h := by
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  have hsingle := Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ j₀)
  rw [hj₀_term, Finset.sum_sub_distrib] at hsingle
  change H_minus - h ≤ totalExcess d h - totalExcess d H_minus at hsingle
  linarith

private lemma dispersed_upper_ratio {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (hd : d ∈ stdSimplex ℝ ι) {h H : ℝ} (hh : 0 ≤ h) (hH : h ≤ H) (hH_pos : 0 < H) :
    totalExcess d h ≤ 1 - (h / H) * (1 - totalExcess d H) := by
  have hpt : ∀ j : ι, (h / H) * (d j - max (d j - H) 0) ≤ d j - max (d j - h) 0 := by
    intro j
    have hdj : 0 ≤ d j := hd.1 j
    have hr1 : d j - max (d j - H) 0 = min (d j) H := by
      rcases le_total (d j) H with hle | hle
      · rw [max_eq_right (sub_nonpos.mpr hle), min_eq_left hle, sub_zero]
      · rw [max_eq_left (sub_nonneg.mpr hle), min_eq_right hle]; ring
    have hr2 : d j - max (d j - h) 0 = min (d j) h := by
      rcases le_total (d j) h with hle | hle
      · rw [max_eq_right (sub_nonpos.mpr hle), min_eq_left hle, sub_zero]
      · rw [max_eq_left (sub_nonneg.mpr hle), min_eq_right hle]; ring
    rw [hr1, hr2]
    rcases le_total (d j) h with hle | hle
    · rw [min_eq_left hle, min_eq_left (hle.trans hH)]
      calc (h / H) * d j ≤ 1 * d j :=
            mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hH hH_pos.le) hdj
        _ = d j := one_mul _
    · rw [min_eq_right hle]
      calc (h / H) * min (d j) H ≤ (h / H) * H :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (div_nonneg hh hH_pos.le)
        _ = h := div_mul_cancel₀ h hH_pos.ne'
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt j
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hd.2] at hsum
  change (h / H) * (1 - totalExcess d H) ≤ 1 - totalExcess d h at hsum
  linarith

private lemma dispersed_root_exists {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (h09 : totalExcess d (9 / 100) ≤ (145 / 1000 : ℝ))
    (h15 : (145 / 1000 : ℝ) ≤ totalExcess d (15 / 1000)) :
    ∃ r ∈ Set.Icc (15 / 1000 : ℝ) (9 / 100), totalExcess d r = (145 / 1000 : ℝ) :=
  intermediate_value_Icc' (by norm_num) (dispersed_continuous d).continuousOn ⟨h09, h15⟩

private lemma dispersed_bracket_bounds {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (hd : d ∈ stdSimplex ℝ ι) {r H_minus H h : ℝ} (hH_pos : 0 < H)
    (hh_nonneg : 0 ≤ h) (hh_le : h ≤ H_minus) (hHm_le : H_minus ≤ H)
    (hr_mem : r ∈ Set.Icc H_minus H) (hr_eq : totalExcess d r = (145 / 1000 : ℝ)) :
    totalExcess d H ≤ (145 / 1000 : ℝ) ∧
      (145 / 1000 : ℝ) ≤ totalExcess d H_minus ∧
      (145 / 1000 : ℝ) + H_minus - h ≤ totalExcess d h ∧
      totalExcess d h ≤ 1 - (h / H) * (1 - (145 / 1000 : ℝ)) := by
  have hAH_le : totalExcess d H ≤ (145 / 1000 : ℝ) := by
    calc totalExcess d H ≤ totalExcess d r := dispersed_antitone d hr_mem.2
      _ = (145 / 1000 : ℝ) := hr_eq
  have hAHm_ge : (145 / 1000 : ℝ) ≤ totalExcess d H_minus := by
    calc (145 / 1000 : ℝ) = totalExcess d r := hr_eq.symm
      _ ≤ totalExcess d H_minus := dispersed_antitone d hr_mem.1
  have hAh_lb : (145 / 1000 : ℝ) + H_minus - h ≤ totalExcess d h := by
    have hpos : 0 < totalExcess d H_minus := by linarith
    have hlb := dispersed_lower_of_pos d hh_le hpos
    linarith
  have hAh_ub : totalExcess d h ≤ 1 - (h / H) * (1 - (145 / 1000 : ℝ)) := by
    have hratio := dispersed_upper_ratio d hd hh_nonneg (hh_le.trans hHm_le) hH_pos
    have hmul : (h / H) * (1 - (145 / 1000 : ℝ)) ≤ (h / H) * (1 - totalExcess d H) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hh_nonneg hH_pos.le)
    linarith
  exact ⟨hAH_le, hAHm_ge, hAh_lb, hAh_ub⟩

private lemma dispersed_residual_bounds {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (hd : d ∈ stdSimplex ℝ ι) (h15V : totalExcess d (15 / 1000) ≤ (145 / 1000 : ℝ))
    {h : ℝ} (hh_nonneg : 0 ≤ h) (hh_15 : h ≤ (15 / 1000 : ℝ)) :
    0 ≤ totalExcess d h ∧
      totalExcess d h ≤ 1 - (h / (15 / 1000 : ℝ)) * (1 - (145 / 1000 : ℝ)) := by
  have hAh_lb : 0 ≤ totalExcess d h := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hratio := dispersed_upper_ratio d hd hh_nonneg hh_15 (by norm_num)
  have hmul :
      (h / (15 / 1000 : ℝ)) * (1 - (145 / 1000 : ℝ)) ≤
        (h / (15 / 1000 : ℝ)) * (1 - totalExcess d (15 / 1000)) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hh_nonneg (by norm_num))
  exact ⟨hAh_lb, by linarith⟩

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_dispersed_cover (h_clm_excess_ac_props : S_clm_excess_ac_props) : S_clm_dispersed_cover := by
  unfold S_clm_dispersed_cover
  refine ⟨?_, ?_⟩
  · intro ι _ d hd h09
    dsimp only
    refine ⟨?_, ?_⟩
    · intro hV15
      obtain ⟨r, hr_mem, hr_eq⟩ := dispersed_root_exists d h09 hV15
      refine ⟨r, hr_mem, hr_eq, fun H_minus H h15_Hm hHm_H _ hr_sub h hh_pos hh_Hm => ?_⟩
      exact dispersed_bracket_bounds d hd (by linarith) hh_pos.le hh_Hm hHm_H hr_sub hr_eq
    · intro h15V
      refine ⟨h15V, fun hbeta => by linarith, fun h hh_pos hh_15 => ?_⟩
      exact dispersed_residual_bounds d hd h15V hh_pos.le hh_15
  · intro ranges boxes
    dsimp only
    intro hranges_sub hranges_cov hboxes_range hboxes_res ι _ d hd h09
    have hdM : ∀ j, d j ≤ sec7M := dispersed_entry_cap d h09
    rcases le_total (145 / 1000 : ℝ) (totalExcess d (15 / 1000)) with hV15 | h15V
    · obtain ⟨r, hr_mem, hr_eq⟩ := dispersed_root_exists d h09 hV15
      have hr_cov := hranges_cov hr_mem
      simp only [Set.mem_iUnion, exists_prop] at hr_cov
      obtain ⟨p, hp_mem, hp_lo, hp_hi⟩ := hr_cov
      obtain ⟨h15_p1, hp1_p2, _⟩ := hranges_sub p hp_mem
      obtain ⟨h, hh_nonneg, hh_p1, hcov_Ah⟩ := hboxes_range p hp_mem
      obtain ⟨hAH_le, hAHm_ge, hAh_lb, hAh_ub⟩ := dispersed_bracket_bounds d hd
        (by linarith) hh_nonneg hh_p1 hp1_p2 ⟨hp_lo, hp_hi⟩ hr_eq
      have hmem := hcov_Ah ⟨hAh_lb, hAh_ub⟩
      simp only [Set.mem_iUnion, Set.mem_sep_iff, exists_prop] at hmem
      obtain ⟨box, ⟨hbox_in, hbox_valid, hbox_h, hbox_Hm, hbox_H, hbox_V, hbox_m⟩, hbox_l, hbox_U⟩ := hmem
      refine ⟨box, hbox_in, hbox_valid, hd, hdM, ?_, ?_, ?_, ?_⟩
      · rwa [hbox_h]
      · rwa [hbox_h]
      · rwa [hbox_H, hbox_V]
      · intro _; rwa [hbox_Hm, hbox_m]
    · obtain ⟨h, hh_nonneg, hh_15, hcov_Ah⟩ := hboxes_res
      obtain ⟨hAh_lb, hAh_ub⟩ := dispersed_residual_bounds d hd h15V hh_nonneg hh_15
      have hmem := hcov_Ah ⟨hAh_lb, hAh_ub⟩
      simp only [Set.mem_iUnion, Set.mem_sep_iff, exists_prop] at hmem
      obtain ⟨box, ⟨hbox_in, hbox_valid, hbox_h, hbox_Hm, hbox_H, hbox_beta, hbox_V, hbox_m⟩, hbox_l, hbox_U⟩ := hmem
      refine ⟨box, hbox_in, hbox_valid, hd, hdM, ?_, ?_, ?_, ?_⟩
      · rwa [hbox_h]
      · rwa [hbox_h]
      · rwa [hbox_H, hbox_V]
      · intro hbeta_pos; linarith

end UL
