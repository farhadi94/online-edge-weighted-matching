import UL.Stmt.clm_transition_cover
import UL.Stmt.clm_excess_ac_props
set_option autoImplicit false

namespace UL

private lemma excess_lower_of_pos {ι : Type*} [Fintype ι]
    (d : ι → ℝ) {c h : ℝ} (hc : 0 < totalExcess d c) (hhc : h ≤ c) :
    totalExcess d h ≥ totalExcess d c + c - h := by
  classical
  have hsum : ∑ _j : ι, (0 : ℝ) < ∑ j : ι, max (d j - c) 0 := by
    simpa [totalExcess] using hc
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_lt_of_sum_lt hsum
  have hdj₀ : c < d j₀ := by
    rcases lt_max_iff.mp hj₀ with h1 | h2
    · linarith
    · exact False.elim (lt_irrefl 0 h2)
  have h_erase :
      ∑ j ∈ Finset.univ.erase j₀, max (d j - c) 0 ≤
        ∑ j ∈ Finset.univ.erase j₀, max (d j - h) 0 :=
    Finset.sum_le_sum fun j _ => max_le_max (sub_le_sub_left hhc (d j)) le_rfl
  have hs1 := Finset.add_sum_erase Finset.univ (fun j => max (d j - c) 0) (Finset.mem_univ j₀)
  have hs2 := Finset.add_sum_erase Finset.univ (fun j => max (d j - h) 0) (Finset.mem_univ j₀)
  have hm1 : max (d j₀ - c) 0 = d j₀ - c := max_eq_left (by linarith)
  have hm2 : max (d j₀ - h) 0 = d j₀ - h := max_eq_left (by linarith)
  dsimp only [totalExcess]
  linarith

private lemma one_sub_excess_eq_sum_min {ι : Type*} [Fintype ι]
    {d : ι → ℝ} (hd : d ∈ stdSimplex ℝ ι) (r : ℝ) :
    1 - totalExcess d r = ∑ j : ι, min (d j) r := by
  have hpt : ∀ j : ι, min (d j) r = d j - max (d j - r) 0 := fun j => by
    rcases le_total (d j) r with h | h <;>
      simp [max_eq_left, max_eq_right, h, sub_nonneg, sub_nonpos]
  simp_rw [hpt, Finset.sum_sub_distrib, hd.2, totalExcess]

private lemma one_sub_excess_ge {ι : Type*} [Fintype ι]
    {d : ι → ℝ} (hd : d ∈ stdSimplex ℝ ι) {h c : ℝ} (hh : 0 ≤ h) (hhc : h ≤ c) (hc : 0 < c) :
    1 - totalExcess d h ≥ (h / c) * (1 - totalExcess d c) := by
  rw [one_sub_excess_eq_sum_min hd h, one_sub_excess_eq_sum_min hd c, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => le_min ?_ ?_
  · exact (mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hhc hc.le)
      (le_min (hd.1 j) (hh.trans hhc))).trans ((one_mul _).trans_le (min_le_left _ _))
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (div_nonneg hh hc.le)).trans_eq
      (div_mul_cancel₀ h hc.ne')

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_transition_cover (h_clm_excess_ac_props : S_clm_excess_ac_props) : S_clm_transition_cover := by
  intro ι _ d hd hdM h_low h_psi H H_minus e₀
  have he₀_eq : (23 / 100 : ℝ) * (9 / 100 : ℝ) = 207 / 10000 := by norm_num
  have h_pos : 0 < totalExcess d H := by
    dsimp [H]
    linarith
  have hAe₀ : totalExcess d e₀ ≥ totalExcess d H + H - e₀ :=
    excess_lower_of_pos d h_pos (by dsimp [H, e₀]; norm_num)
  have h_psi' : totalExcess d H + (23 / 100 : ℝ) * totalExcess d e₀ ≤ 28 / 100 := by
    simpa [psi, H, e₀, he₀_eq] using h_psi
  have h_AH_range :
      (145 / 1000 : ℝ) ≤ totalExcess d H ∧
        totalExcess d H ≤ (28 / 100 - 23 / 100 * (H - e₀)) / (123 / 100) := by
    refine ⟨by simpa [H] using h_low, ?_⟩
    dsimp [H, e₀] at hAe₀ h_psi' ⊢
    linarith
  have h_Ah_range :
      ∀ m V h : ℝ,
        (145 / 1000 : ℝ) ≤ m →
        totalExcess d H ∈ Set.Icc m V →
        0 < h →
        h ≤ e₀ →
        m + H - h ≤ totalExcess d h ∧
          totalExcess d h ≤ 1 - (h / e₀) * (1 - (28 / 100 - m) / (23 / 100)) := by
    intro m V h _hm hmem hh_pos hhe₀
    have hmA : m ≤ totalExcess d H := hmem.1
    have hhH : h ≤ H := by
      dsimp [H, e₀] at *
      linarith
    have hAh_low : totalExcess d h ≥ totalExcess d H + H - h :=
      excess_lower_of_pos d h_pos hhH
    have hAe₀_up : totalExcess d e₀ ≤ (28 / 100 - m) / (23 / 100) := by
      rw [le_div_iff₀ (by norm_num)]
      calc
        totalExcess d e₀ * (23 / 100 : ℝ)
            = (23 / 100 : ℝ) * totalExcess d e₀ := mul_comm _ _
        _ ≤ 28 / 100 - totalExcess d H := le_sub_iff_add_le'.mpr h_psi'
        _ ≤ 28 / 100 - m := sub_le_sub_left hmA _
    have h_ratio :
        1 - totalExcess d h ≥ (h / e₀) * (1 - totalExcess d e₀) :=
      one_sub_excess_ge hd hh_pos.le hhe₀ (by dsimp [e₀]; norm_num)
    have h_mono :
        (h / e₀) * (1 - (28 / 100 - m) / (23 / 100)) ≤
          (h / e₀) * (1 - totalExcess d e₀) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hh_pos.le (by dsimp [e₀]; norm_num))
    constructor <;> linarith
  refine ⟨h_AH_range, h_Ah_range, ?_⟩
  intro boxes bands h_cov_bands h_cov_boxes
  have h_mem := h_cov_bands h_AH_range
  rw [Set.mem_iUnion₂] at h_mem
  obtain ⟨p, hp_mem, hp_Icc⟩ := h_mem
  obtain ⟨hm_ge, h, hh_pos, hhe₀, h_cov_Ah⟩ := h_cov_boxes p hp_mem
  have h_Ah := h_Ah_range p.1 p.2 h hm_ge hp_Icc hh_pos hhe₀
  have h_mem2 := h_cov_Ah h_Ah
  rw [Set.mem_iUnion₂] at h_mem2
  obtain ⟨box, hbox_mem, hbox_Icc⟩ := h_mem2
  obtain ⟨hbox_in, hh_eq, hH_minus_eq, hH_eq, hm_eq, hV_eq⟩ := hbox_mem
  refine ⟨box, hbox_in, hd, hdM, ?_, ?_, ?_, ?_⟩
  · simpa [hh_eq] using hbox_Icc.1
  · simpa [hh_eq] using hbox_Icc.2
  · simpa [hH_eq, hV_eq] using hp_Icc.2
  · intro _
    simpa [hH_minus_eq, H_minus, hm_eq] using hp_Icc.1

end UL
