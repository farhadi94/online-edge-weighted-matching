import UL.Stmt.cit_hoe63
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace UL

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_cit_hoe63 : S_cit_hoe63 := by
  unfold S_cit_hoe63
  intro Ω _ P _ r hr X h_meas h_indep h_bdd u hu Xbar
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have h_int : ∀ k, Integrable (X k) P := fun k ↦
    Integrable.of_mem_Icc 0 1 (h_meas k) (h_bdd k)
  have h_subG : ∀ k, HasSubgaussianMGF (fun ω ↦ X k ω - P[X k]) (1 / 4 : ℝ≥0) P := by
    intro k
    have h := hasSubgaussianMGF_of_mem_Icc (h_meas k) (h_bdd k)
    convert h using 2
    norm_num
  have h_indep_c : iIndepFun (fun k ω ↦ X k ω - P[X k]) P := by
    change iIndepFun (fun k ↦ (fun x ↦ x - P[X k]) ∘ X k) P
    exact h_indep.comp (fun k x ↦ x - P[X k]) (fun _ ↦ measurable_id.sub_const _)
  have h_exp_bar : P[Xbar] = (1 / (r : ℝ)) * ∑ k, P[X k] := by
    change P[fun ω ↦ (1 / (r : ℝ)) * ∑ k, X k ω] = _
    rw [integral_const_mul, integral_finset_sum Finset.univ (fun k _ ↦ h_int k)]
  have h_sub : ∀ ω, Xbar ω - P[Xbar] = (1 / (r : ℝ)) * ∑ k, (X k ω - P[X k]) := by
    intro ω
    dsimp [Xbar]
    rw [h_exp_bar, ← mul_sub, Finset.sum_sub_distrib]
  have h_upper :
      P.real {ω | (r : ℝ) * u ≤ ∑ k, (X k ω - P[X k])} ≤ Real.exp (-2 * (r : ℝ) * u ^ 2) := by
    have h_tail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h_indep_c
      (c := fun _ ↦ (1 / 4 : ℝ≥0)) (s := Finset.univ)
      (fun k _ ↦ h_subG k) (mul_nonneg hr_pos.le hu.le)
    refine h_tail.trans_eq ?_
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    field_simp
    ring
  have h_lower :
      P.real {ω | (r : ℝ) * u ≤ ∑ k, (-(X k ω - P[X k]))} ≤ Real.exp (-2 * (r : ℝ) * u ^ 2) := by
    have h_indep_neg : iIndepFun (fun k ω ↦ -(X k ω - P[X k])) P := by
      change iIndepFun (fun k ↦ (fun x ↦ -x) ∘ (fun ω ↦ X k ω - P[X k])) P
      exact h_indep_c.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
    have h_tail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h_indep_neg
      (c := fun _ ↦ (1 / 4 : ℝ≥0)) (s := Finset.univ)
      (fun k _ ↦ (h_subG k).neg) (mul_nonneg hr_pos.le hu.le)
    refine h_tail.trans_eq ?_
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    field_simp
    ring
  have h_subset :
      {ω | |Xbar ω - P[Xbar]| > u} ⊆
        {ω | (r : ℝ) * u ≤ ∑ k, (X k ω - P[X k])} ∪
        {ω | (r : ℝ) * u ≤ ∑ k, (-(X k ω - P[X k]))} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, Set.mem_union, gt_iff_lt] at hω ⊢
    rw [h_sub ω, abs_mul, abs_of_pos (one_div_pos.mpr hr_pos)] at hω
    have h_lt : (r : ℝ) * u < |∑ k, (X k ω - P[X k])| := by
      rwa [one_div, inv_mul_eq_div, lt_div_iff₀ hr_pos, mul_comm _ (r : ℝ)] at hω
    rcases le_or_gt 0 (∑ k, (X k ω - P[X k])) with h_nonneg | h_neg
    · left
      rw [abs_of_nonneg h_nonneg] at h_lt
      exact h_lt.le
    · right
      rw [abs_of_neg h_neg] at h_lt
      simpa [Finset.sum_neg_distrib] using h_lt.le
  calc
    P.real {ω | |Xbar ω - P[Xbar]| > u}
      ≤ P.real ({ω | (r : ℝ) * u ≤ ∑ k, (X k ω - P[X k])} ∪
          {ω | (r : ℝ) * u ≤ ∑ k, (-(X k ω - P[X k]))}) :=
        measureReal_mono h_subset
    _ ≤ P.real {ω | (r : ℝ) * u ≤ ∑ k, (X k ω - P[X k])} +
          P.real {ω | (r : ℝ) * u ≤ ∑ k, (-(X k ω - P[X k]))} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * (r : ℝ) * u ^ 2) + Real.exp (-2 * (r : ℝ) * u ^ 2) :=
        add_le_add h_upper h_lower
    _ = 2 * Real.exp (-2 * (r : ℝ) * u ^ 2) := by ring

end UL
