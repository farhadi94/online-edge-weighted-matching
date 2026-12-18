import UL.Stmt.clm_bank_small_ranges
import UL.Stmt.clm_adaptive_layer_props
import UL.Stmt.clm_excess_ac_props
set_option autoImplicit false

namespace UL

private lemma totalExcess_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (d : ι → ℝ) (c : ℝ) :
    totalExcess (d ∘ e) c = totalExcess d c := by
  unfold totalExcess
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private lemma stdSimplex_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) {d : ι → ℝ} (hd : d ∈ stdSimplex ℝ ι) :
    (d ∘ e) ∈ stdSimplex ℝ ι' := by
  refine ⟨fun x => hd.1 (e x), ?_⟩
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hd.2

private lemma adaptive_props_at {ι : Type*} [Fintype ι]
    (h_ad : S_clm_adaptive_layer_props)
    (d : ι → ℝ) (hd : d ∈ stdSimplex ℝ ι) (hd_le_M : ∀ j : ι, d j ≤ sec7M)
    (tr : LayerTriple) (htr : tr.Valid) (hM : tr.g * sec7M < 1 - sec7M) :
    IsLayerThreshold tr d (layerH tr d) ∧
      0 < totalExcess d (layerH tr d) ∧
      layerN0 tr d = ∑ j : ι, layerDelta0 (tr.g * layerH tr d) (d j) ∧
      (Int.ceil (layerN1 tr d) : ℝ) ≤ layerN0 tr d ∧
      2 ≤ layerN0 tr d ∧
      layerH tr d = (1 + tr.ν - tr.wbar) /
        ((1 + tr.ν) * tr.g * layerN0 tr d + (1 - tr.g) * layerN1 tr d) ∧
      totalExcess d (tr.g * layerH tr d) = 1 - tr.g * layerH tr d * layerN0 tr d := by
  let e : ULift (Fin (Fintype.card ι)) ≃ ι := Equiv.ulift.trans (Fintype.equivFin ι).symm
  have hd' : (d ∘ e) ∈ stdSimplex ℝ (ULift (Fin (Fintype.card ι))) := stdSimplex_equiv e hd
  have hd'_le : ∀ x, (d ∘ e) x ≤ sec7M := fun x => hd_le_M (e x)
  obtain ⟨huniq', _, hAH_pos', _, hn0_sum', _, hceil', _, hn0_ge2', hH_eq', hU_eq'⟩ :=
    h_ad (d ∘ e) hd' hd'_le tr htr hM
  have hiff : ∀ H' : ℝ, IsLayerThreshold tr (d ∘ e) H' ↔ IsLayerThreshold tr d H' := by
    intro H'
    simp only [IsLayerThreshold, totalExcess_equiv e]
  have hIs' : IsLayerThreshold tr (d ∘ e) (layerH tr (d ∘ e)) := by
    unfold layerH
    split_ifs with hex
    · exact Classical.choose_spec hex
    · exact absurd huniq'.exists hex
  have huniq : ∃! H' : ℝ, IsLayerThreshold tr d H' := by
    obtain ⟨H₀, hH₀, hH₀_u⟩ := huniq'
    exact ⟨H₀, (hiff H₀).mp hH₀, fun y hy => hH₀_u y ((hiff y).mpr hy)⟩
  have hIs : IsLayerThreshold tr d (layerH tr d) := by
    unfold layerH
    split_ifs with hex
    · exact Classical.choose_spec hex
    · exact absurd huniq.exists hex
  have hH_eq_layer : layerH tr (d ∘ e) = layerH tr d :=
    huniq.unique ((hiff _).mp hIs') hIs
  have hh_eq : layerLowerH tr (d ∘ e) = layerLowerH tr d := by
    simp only [layerLowerH, hH_eq_layer]
  have hU_eq_layer : layerU tr (d ∘ e) = layerU tr d := by
    simp only [layerU, hh_eq, totalExcess_equiv e]
  have hV_eq_layer : layerV tr (d ∘ e) = layerV tr d := by
    simp only [layerV, hH_eq_layer, totalExcess_equiv e]
  have hn0_eq_layer : layerN0 tr (d ∘ e) = layerN0 tr d := by
    simp only [layerN0, hU_eq_layer, hH_eq_layer]
  have hn1_eq_layer : layerN1 tr (d ∘ e) = layerN1 tr d := by
    simp only [layerN1, hU_eq_layer, hV_eq_layer, hH_eq_layer]
  have hn0_sum : layerN0 tr d = ∑ j : ι, layerDelta0 (tr.g * layerH tr d) (d j) := by
    rw [← hn0_eq_layer, hn0_sum', hh_eq]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hAH_pos : 0 < totalExcess d (layerH tr d) := by
    rw [totalExcess_equiv e, hH_eq_layer] at hAH_pos'
    exact hAH_pos'
  have hU_eq_final : totalExcess d (tr.g * layerH tr d) = 1 - tr.g * layerH tr d * layerN0 tr d := by
    dsimp only [layerU, layerLowerH] at hU_eq'
    rw [totalExcess_equiv e, hH_eq_layer, hn0_eq_layer] at hU_eq'
    exact hU_eq'
  refine ⟨hIs, hAH_pos, hn0_sum, ?_, ?_, ?_, hU_eq_final⟩
  · rwa [hn1_eq_layer, hn0_eq_layer] at hceil'
  · rwa [hn0_eq_layer] at hn0_ge2'
  · rwa [hH_eq_layer, hn0_eq_layer, hn1_eq_layer] at hH_eq'

private lemma excess_ac_props_at {ι : Type*} [Fintype ι]
    (h_ac : S_clm_excess_ac_props)
    (d : ι → ℝ) (c : ℝ) (hd : d ∈ stdSimplex ℝ ι) (hc : 0 ≤ c) :
    (0 < totalExcess d c → ∃ j : ι, c < d j) ∧
      ((∃ j : ι, c < d j) → ∀ h : ℝ, 0 ≤ h → h ≤ c →
        totalExcess d h ≥ totalExcess d c + c - h) := by
  let e : ULift (Fin (Fintype.card ι)) ≃ ι := Equiv.ulift.trans (Fintype.equivFin ι).symm
  have hd' : (d ∘ e) ∈ stdSimplex ℝ (ULift (Fin (Fintype.card ι))) := stdSimplex_equiv e hd
  obtain ⟨_, _, _, _, _, hpos', hlb', _⟩ := h_ac (d ∘ e) c hd' hc
  refine ⟨?_, ?_⟩
  · intro hpos
    rw [← totalExcess_equiv e] at hpos
    obtain ⟨x, hx⟩ := hpos' hpos
    exact ⟨e x, hx⟩
  · intro ⟨j, hj⟩ h hh0 hhc
    have hex' : ∃ x, c < (d ∘ e) x := ⟨e.symm j, by simpa using hj⟩
    have h1 := hlb' hex' h hh0 hhc
    rwa [totalExcess_equiv e, totalExcess_equiv e] at h1

private lemma bank_small_core {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (hd_nonneg : ∀ j : ι, 0 ≤ d j)
    (hpsi : (28 / 100 : ℝ) ≤ totalExcess d (9 / 100) + (23 / 100 : ℝ) * totalExcess d ((23 / 100 : ℝ) * (9 / 100)))
    (H n₀ n₁ H_small n₀_small : ℝ)
    (hH_bank_pos : 0 < H)
    (hbank_eq : totalExcess d H + (23 / 100 : ℝ) * totalExcess d ((23 / 100 : ℝ) * H) = 28 / 100)
    (hbank_AH_pos : 0 < totalExcess d H)
    (hbank_n0_sum : n₀ = ∑ j : ι, layerDelta0 ((23 / 100 : ℝ) * H) (d j))
    (hn1_le_n0 : n₁ ≤ n₀)
    (hn0_ge2 : 2 ≤ n₀)
    (hbank_H_eq : H = (1 + (23 / 100 : ℝ) - 28 / 100) /
      ((1 + (23 / 100 : ℝ)) * (23 / 100 : ℝ) * n₀ + (1 - (23 / 100 : ℝ)) * n₁))
    (hbank_U_eq : totalExcess d ((23 / 100 : ℝ) * H) = 1 - (23 / 100 : ℝ) * H * n₀)
    (hH_small_pos : 0 < H_small)
    (hsmall_AH_eq : totalExcess d H_small = 13 / 100)
    (hsmall_n0_sum : n₀_small = ∑ j : ι, layerDelta0 ((30 / 100 : ℝ) * H_small) (d j))
    (h_ac_pos_imp_exists : 0 < totalExcess d H → ∃ j : ι, H < d j)
    (h_ac_lb : (∃ j : ι, H < d j) → ∀ h : ℝ, 0 ≤ h → h ≤ H →
      totalExcess d h ≥ totalExcess d H + H - h) :
    (9 / 100 : ℝ) ≤ H ∧
      (n₀ ≤ 6 →
        (23 / 30 : ℝ) * H < H_small ∧
        (115 / 1000 : ℝ) ≤ (23 / 30 : ℝ) * H ∧
        (9 / 100 : ℝ) < (115 / 1000 : ℝ) ∧
        n₀_small ≤ 6) := by
  have h_totalExcess_antitone : Antitone (totalExcess d) := by
    intro c₁ c₂ hc
    unfold totalExcess
    refine Finset.sum_le_sum ?_
    intro j _
    exact max_le_max (sub_le_sub_left hc (d j)) le_rfl
  have hH_ge_009 : (9 / 100 : ℝ) ≤ H := by
    by_contra hlt
    push_neg at hlt
    have hA1 : totalExcess d (9 / 100) < totalExcess d H := by
      obtain ⟨j₀, hj₀⟩ := h_ac_pos_imp_exists hbank_AH_pos
      unfold totalExcess
      refine Finset.sum_lt_sum (fun j _ => max_le_max (sub_le_sub_left hlt.le (d j)) le_rfl) ?_
      refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
      exact max_lt_iff.mpr ⟨lt_max_of_lt_left (by linarith), lt_max_of_lt_left (by linarith)⟩
    have hA2 : totalExcess d ((23 / 100 : ℝ) * (9 / 100)) ≤
        totalExcess d ((23 / 100 : ℝ) * H) :=
      h_totalExcess_antitone (by linarith)
    linarith
  refine ⟨hH_ge_009, ?_⟩
  intro hn0_le6
  have hn0_pos : 0 < n₀ := by linarith
  have hdenom_pos : 0 < (1 + (23 / 100 : ℝ)) * (23 / 100 : ℝ) * n₀ + (1 - (23 / 100 : ℝ)) * n₁ := by
    have hnum_pos : (0 : ℝ) < 1 + (23 / 100 : ℝ) - 28 / 100 := by norm_num
    by_contra hle
    push_neg at hle
    have hH_le : H ≤ 0 := by
      rw [hbank_H_eq]
      exact div_nonpos_of_nonneg_of_nonpos hnum_pos.le hle
    linarith
  have hdenom_ub :
      (1 + (23 / 100 : ℝ)) * (23 / 100 : ℝ) * n₀ + (1 - (23 / 100 : ℝ)) * n₁ ≤
        (10529 / 10000 : ℝ) * n₀ := by
    nlinarith
  have hH_lb_n0 : (95 / 100 : ℝ) / ((10529 / 10000 : ℝ) * n₀) ≤ H := by
    rw [hbank_H_eq]
    have h95 : (1 + (23 / 100 : ℝ) - 28 / 100 : ℝ) = 95 / 100 := by norm_num
    rw [h95]
    exact div_le_div_of_nonneg_left (by norm_num) hdenom_pos hdenom_ub
  have hH_ge_015 : (15 / 100 : ℝ) ≤ H := by
    have h1 : (15 / 100 : ℝ) ≤ (95 / 100 : ℝ) / ((10529 / 10000 : ℝ) * n₀) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have h_23_30_ge : (115 / 1000 : ℝ) ≤ (23 / 30 : ℝ) * H := by linarith
  have h_0115_gt : (9 / 100 : ℝ) < (115 / 1000 : ℝ) := by norm_num
  have hV_simp : totalExcess d H = (5 / 100 : ℝ) + (529 / 10000 : ℝ) * n₀ * H := by
    linarith
  have h_excess_23_30 :
      totalExcess d H + (7 / 30 : ℝ) * H ≤ totalExcess d ((23 / 30 : ℝ) * H) := by
    have hex_gt : ∃ j : ι, H < d j := h_ac_pos_imp_exists hbank_AH_pos
    have h1 := h_ac_lb hex_gt ((23 / 30 : ℝ) * H) (mul_nonneg (by norm_num) hH_bank_pos.le)
      (mul_le_of_le_one_left hH_bank_pos.le (by norm_num))
    linarith
  have h_A_gt_013 : (13 / 100 : ℝ) < totalExcess d ((23 / 30 : ℝ) * H) := by
    have h1 : (5 / 100 : ℝ) + ((529 / 10000 : ℝ) * n₀ + 7 / 30) * H ≤
        totalExcess d ((23 / 30 : ℝ) * H) := by
      rw [hV_simp] at h_excess_23_30
      linarith
    have h2 : (5 / 100 : ℝ) + ((529 / 10000 : ℝ) * n₀ + 7 / 30) *
        ((95 / 100 : ℝ) / ((10529 / 10000 : ℝ) * n₀)) ≤
        (5 / 100 : ℝ) + ((529 / 10000 : ℝ) * n₀ + 7 / 30) * H := by
      have hpos : 0 ≤ (529 / 10000 : ℝ) * n₀ + 7 / 30 := by positivity
      linarith [mul_le_mul_of_nonneg_left hH_lb_n0 hpos]
    have h3 : (13 / 100 : ℝ) <
        (5 / 100 : ℝ) + ((529 / 10000 : ℝ) * n₀ + 7 / 30) *
          ((95 / 100 : ℝ) / ((10529 / 10000 : ℝ) * n₀)) := by
      have h_id :
          ((529 / 10000 : ℝ) * n₀ + 7 / 30) *
            ((95 / 100 : ℝ) / ((10529 / 10000 : ℝ) * n₀)) =
          (95 / 100 : ℝ) / (10529 / 10000 : ℝ) *
            ((529 / 10000 : ℝ) + (7 / 30 : ℝ) / n₀) := by
        have hn0_ne : n₀ ≠ 0 := hn0_pos.ne'
        field_simp
      rw [h_id]
      have hdiv_le : (7 / 180 : ℝ) ≤ (7 / 30 : ℝ) / n₀ := by
        rw [le_div_iff₀ hn0_pos]
        linarith
      have hnum : (13 / 100 : ℝ) <
          (5 / 100 : ℝ) + (95 / 100 : ℝ) / (10529 / 10000 : ℝ) * ((529 / 10000 : ℝ) + 7 / 180) := by
        norm_num
      have hmul :
          (95 / 100 : ℝ) / (10529 / 10000 : ℝ) * ((529 / 10000 : ℝ) + 7 / 180) ≤
          (95 / 100 : ℝ) / (10529 / 10000 : ℝ) * ((529 / 10000 : ℝ) + (7 / 30 : ℝ) / n₀) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      linarith
    linarith
  have hH_small_gt : (23 / 30 : ℝ) * H < H_small := by
    by_contra hle
    push_neg at hle
    have := h_totalExcess_antitone hle
    linarith
  have hn0_small_le_bank : n₀_small ≤ n₀ := by
    rw [hsmall_n0_sum, hbank_n0_sum]
    refine Finset.sum_le_sum ?_
    intro j _
    unfold layerDelta0
    refine min_le_min_left 1 ?_
    exact div_le_div_of_nonneg_left (hd_nonneg j) (by positivity) (by linarith)
  exact ⟨hH_small_gt, h_23_30_ge, h_0115_gt, hn0_small_le_bank.trans hn0_le6⟩

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_bank_small_ranges (h_clm_adaptive_layer_props : S_clm_adaptive_layer_props) (h_clm_excess_ac_props : S_clm_excess_ac_props) : S_clm_bank_small_ranges := by
  unfold S_clm_bank_small_ranges
  intro ι _ d hd hpsi hd_le_M
  dsimp only
  have hbank_valid : bankTriple.Valid := by
    unfold LayerTriple.Valid bankTriple
    norm_num
  have hbank_M : bankTriple.g * sec7M < 1 - sec7M := by
    unfold bankTriple sec7M sec7MQ
    norm_num
  have hsmall_valid : smallTriple.Valid := by
    unfold LayerTriple.Valid smallTriple
    norm_num
  have hsmall_M : smallTriple.g * sec7M < 1 - sec7M := by
    unfold smallTriple sec7M sec7MQ
    norm_num
  obtain ⟨hIs_bank, hbank_AH_pos, hbank_n0_sum, hbank_ceil, hbank_n0_ge2,
      hbank_H_eq, hbank_U_eq⟩ :=
    adaptive_props_at h_clm_adaptive_layer_props d hd hd_le_M bankTriple hbank_valid hbank_M
  obtain ⟨hIs_small, _, hsmall_n0_sum, _⟩ :=
    adaptive_props_at h_clm_adaptive_layer_props d hd hd_le_M smallTriple hsmall_valid hsmall_M
  obtain ⟨h_ac_pos_imp_exists, h_ac_lb⟩ :=
    excess_ac_props_at h_clm_excess_ac_props d (layerH bankTriple d) hd hIs_bank.1.le
  have hpsi' : (28 / 100 : ℝ) ≤ totalExcess d (9 / 100) +
      (23 / 100 : ℝ) * totalExcess d ((23 / 100 : ℝ) * (9 / 100)) := hpsi
  have hbank_eq' : totalExcess d (layerH bankTriple d) +
      (23 / 100 : ℝ) * totalExcess d ((23 / 100 : ℝ) * layerH bankTriple d) = 28 / 100 :=
    hIs_bank.2
  have hbank_n0_sum' : layerN0 bankTriple d =
      ∑ j : ι, layerDelta0 ((23 / 100 : ℝ) * layerH bankTriple d) (d j) :=
    hbank_n0_sum
  have hn1_le_n0 : layerN1 bankTriple d ≤ layerN0 bankTriple d :=
    (Int.le_ceil _).trans hbank_ceil
  have hbank_H_eq' : layerH bankTriple d = (1 + (23 / 100 : ℝ) - 28 / 100) /
      ((1 + (23 / 100 : ℝ)) * (23 / 100 : ℝ) * layerN0 bankTriple d +
        (1 - (23 / 100 : ℝ)) * layerN1 bankTriple d) :=
    hbank_H_eq
  have hbank_U_eq' : totalExcess d ((23 / 100 : ℝ) * layerH bankTriple d) =
      1 - (23 / 100 : ℝ) * layerH bankTriple d * layerN0 bankTriple d :=
    hbank_U_eq
  have hsmall_AH_eq : totalExcess d (layerH smallTriple d) = 13 / 100 := by
    have h := hIs_small.2
    change totalExcess d (layerH smallTriple d) +
        0 * totalExcess d ((30 / 100 : ℝ) * layerH smallTriple d) = 13 / 100 at h
    simpa only [zero_mul, add_zero] using h
  have hsmall_n0_sum' : layerN0 smallTriple d =
      ∑ j : ι, layerDelta0 ((30 / 100 : ℝ) * layerH smallTriple d) (d j) :=
    hsmall_n0_sum
  exact bank_small_core d hd.1 hpsi'
    (layerH bankTriple d) (layerN0 bankTriple d) (layerN1 bankTriple d)
    (layerH smallTriple d) (layerN0 smallTriple d)
    hIs_bank.1 hbank_eq' hbank_AH_pos hbank_n0_sum' hn1_le_n0 hbank_n0_ge2
    hbank_H_eq' hbank_U_eq' hIs_small.1 hsmall_AH_eq hsmall_n0_sum'
    h_ac_pos_imp_exists h_ac_lb

end UL
