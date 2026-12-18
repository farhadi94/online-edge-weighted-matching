import UL.Stmt.clm_a4_fee_inequality
import UL.Stmt.lem_8_2
set_option autoImplicit false

namespace UL

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_a4_fee_inequality (h_lem_8_2 : S_lem_8_2) : S_clm_a4_fee_inequality := by
  have _ := h_lem_8_2
  unfold S_clm_a4_fee_inequality
  intro M t₀ t₁ ht₀ ht₀₁ ht₁ n r_i r_k hr_i hr_k p_i p_k hp_i hp_k hpi_mem hpk_mem f_i f_k hf_i hf_k
  dsimp only
  have hM : 0 < M := lt_of_le_of_lt ht₀ (lt_of_lt_of_le ht₀₁ ht₁)
  have ht_pos : 0 < t₁ - t₀ := sub_pos.mpr ht₀₁
  have hlam_mem : ∀ t ∈ Set.Icc t₀ t₁, (t - t₀) / (t₁ - t₀) ∈ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    refine ⟨div_nonneg (sub_nonneg.mpr ht.1) ht_pos.le, ?_⟩
    rw [div_le_one ht_pos]
    linarith [ht.2]
  have hlam_eq : ∀ t : ℝ,
      (1 - (t - t₀) / (t₁ - t₀)) * t₀ + ((t - t₀) / (t₁ - t₀)) * t₁ = t := by
    intro t
    field_simp [ht_pos.ne']
    ring
  -- Affine representation of r_i - r_k and p_i - p_k on [t₀, t₁]
  have hr_aff : ∀ t ∈ Set.Icc t₀ t₁, ∀ l : Fin n,
      r_i t l - r_k t l =
        (1 - (t - t₀) / (t₁ - t₀)) * (r_i t₀ l - r_k t₀ l) +
          ((t - t₀) / (t₁ - t₀)) * (r_i t₁ l - r_k t₁ l) := by
    intro t ht l
    have h1 := hr_i ((t - t₀) / (t₁ - t₀)) (hlam_mem t ht) l
    have h2 := hr_k ((t - t₀) / (t₁ - t₀)) (hlam_mem t ht) l
    rw [hlam_eq t] at h1 h2
    rw [h1, h2]
    ring
  have hp_aff : ∀ t ∈ Set.Icc t₀ t₁,
      p_i t - p_k t =
        (1 - (t - t₀) / (t₁ - t₀)) * (p_i t₀ - p_k t₀) +
          ((t - t₀) / (t₁ - t₀)) * (p_i t₁ - p_k t₁) := by
    intro t ht
    have h1 := hp_i ((t - t₀) / (t₁ - t₀)) (hlam_mem t ht)
    have h2 := hp_k ((t - t₀) / (t₁ - t₀)) (hlam_mem t ht)
    rw [hlam_eq t] at h1 h2
    rw [h1, h2]
    ring
  -- 1. Convexity of d_ik on [t₀, t₁]
  have hd_conv : ConvexOn ℝ (Set.Icc t₀ t₁)
      (fun t => (∑ l : Fin n, |r_i t l - r_k t l|) / 12) := by
    let affDiff : Fin n → ℝ →ᵃ[ℝ] ℝ := fun l =>
      let m := ((r_i t₁ l - r_k t₁ l) - (r_i t₀ l - r_k t₀ l)) / (t₁ - t₀)
      let c := (r_i t₀ l - r_k t₀ l) - m * t₀
      AffineMap.mk (fun t => m * t + c) (LinearMap.mul ℝ ℝ m)
        (fun x y => by simp [LinearMap.mul_apply']; ring)
    have h_eq : Set.EqOn (fun t => (∑ l : Fin n, |r_i t l - r_k t l|) / 12)
        ((1 / 12 : ℝ) • fun t => ∑ l : Fin n, ‖affDiff l t‖) (Set.Icc t₀ t₁) := by
      intro t ht
      dsimp only [Pi.smul_apply, smul_eq_mul]
      rw [div_eq_inv_mul, one_div]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Real.norm_eq_abs, hr_aff t ht l]
      congr 1
      dsimp [affDiff, AffineMap.coe_mk]
      field_simp [ht_pos.ne']
      ring
    have h_sum : ConvexOn ℝ (Set.Icc t₀ t₁) (fun t => ∑ l : Fin n, ‖affDiff l t‖) := by
      have hterm : ∀ l : Fin n, ConvexOn ℝ (Set.Icc t₀ t₁) (fun t => ‖affDiff l t‖) := fun l => by
        have hc : ConvexOn ℝ Set.univ (norm ∘ affDiff l) :=
          convexOn_univ_norm.comp_affineMap (affDiff l)
        exact hc.subset (Set.subset_univ _) (convex_Icc t₀ t₁)
      have hfin : ∀ s : Finset (Fin n),
          ConvexOn ℝ (Set.Icc t₀ t₁) (fun t => ∑ l ∈ s, ‖affDiff l t‖) := by
        intro s
        induction s using Finset.induction with
        | empty =>
          simpa using convexOn_const (0 : ℝ) (convex_Icc t₀ t₁)
        | insert a s ha ih =>
          have heq : (fun t => ∑ l ∈ insert a s, ‖affDiff l t‖) =
              (fun t => ‖affDiff a t‖) + (fun t => ∑ l ∈ s, ‖affDiff l t‖) := by
            ext t
            simp [Finset.sum_insert ha]
          rw [heq]
          exact (hterm a).add ih
      exact hfin Finset.univ
    exact (h_sum.smul (by norm_num : (0 : ℝ) ≤ 1 / 12)).congr h_eq.symm
  -- 2. Endpoint maximum bound for d_ik
  have hd_max : ∀ t ∈ Set.Icc t₀ t₁,
      (∑ l : Fin n, |r_i t l - r_k t l|) / 12 ≤
        max ((∑ l : Fin n, |r_i t₀ l - r_k t₀ l|) / 12)
            ((∑ l : Fin n, |r_i t₁ l - r_k t₁ l|) / 12) := by
    intro t ht
    exact hd_conv.le_max_of_mem_Icc
      (Set.left_mem_Icc.mpr ht₀₁.le) (Set.right_mem_Icc.mpr ht₀₁.le) ht
  -- 3. Monotonicity / antitonicity of (p_i t - p_k t) / t on [t₀, t₁] ∩ (0, ∞)
  let a : ℝ := ((p_i t₁ - p_k t₁) - (p_i t₀ - p_k t₀)) / (t₁ - t₀)
  let b : ℝ := (p_i t₀ - p_k t₀) - a * t₀
  have hp_ab : ∀ t ∈ Set.Icc t₀ t₁, 0 < t → (p_i t - p_k t) / t = a + b * t⁻¹ := by
    intro t ht htp
    rw [hp_aff t ht]
    dsimp [a, b]
    field_simp [ht_pos.ne', htp.ne']
    ring
  have hp_mono : MonotoneOn (fun t => (p_i t - p_k t) / t) (Set.Icc t₀ t₁ ∩ Set.Ioi 0) ∨
      AntitoneOn (fun t => (p_i t - p_k t) / t) (Set.Icc t₀ t₁ ∩ Set.Ioi 0) := by
    rcases le_total 0 b with hb | hb
    · right
      intro x hx y hy hxy
      dsimp only
      rw [hp_ab x hx.1 hx.2, hp_ab y hy.1 hy.2]
      have hinv : y⁻¹ ≤ x⁻¹ := inv_antitoneOn_Ioi hx.2 hy.2 hxy
      linarith [mul_le_mul_of_nonneg_left hinv hb]
    · left
      intro x hx y hy hxy
      dsimp only
      rw [hp_ab x hx.1 hx.2, hp_ab y hy.1 hy.2]
      have hinv : y⁻¹ ≤ x⁻¹ := inv_antitoneOn_Ioi hx.2 hy.2 hxy
      linarith [mul_le_mul_of_nonpos_left hinv hb]
  -- Helper when t₀ = 0: p_i 0 = 0 and p_k 0 = 0, so the ratio is constant on (0, t₁]
  have hzero_eq : t₀ = 0 → ∀ t ∈ Set.Ioc 0 t₁,
      |p_i t - p_k t| / t = |p_i t₁ - p_k t₁| / t₁ := by
    intro ht0_eq t ht
    have ht1_pos : 0 < t₁ := ht0_eq ▸ ht₀₁
    have ht₀_mem : (0 : ℝ) ∈ Set.Icc t₀ t₁ := by
      rw [ht0_eq]
      exact Set.left_mem_Icc.mpr ht1_pos.le
    have hpi0 : p_i 0 = 0 := by
      have h := hpi_mem 0 ht₀_mem
      simp only [zero_div, Set.mem_Icc] at h
      linarith
    have hpk0 : p_k 0 = 0 := by
      have h := hpk_mem 0 ht₀_mem
      simp only [zero_div, Set.mem_Icc] at h
      linarith
    have ht_mem : t ∈ Set.Icc t₀ t₁ := by
      rw [ht0_eq]
      exact ⟨ht.1.le, ht.2⟩
    have hdiff := hp_aff t ht_mem
    simp only [ht0_eq, hpi0, hpk0, sub_zero, mul_zero, zero_add] at hdiff
    rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg ht.1.le ht1_pos.le)]
    field_simp [ht.1.ne', ht1_pos.ne']
  -- 4. Right limit at 0
  let q_left : ℝ := if t₀ = 0 then |p_i t₁ - p_k t₁| / t₁ else |p_i t₀ - p_k t₀| / t₀
  have htend : t₀ = 0 →
      Filter.Tendsto (fun t => |p_i t - p_k t| / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds q_left) := by
    intro ht0_eq
    have hql : q_left = |p_i t₁ - p_k t₁| / t₁ := if_pos ht0_eq
    rw [hql]
    have ht1_pos : 0 < t₁ := ht0_eq ▸ ht₀₁
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht1_pos] with t ht
    exact (hzero_eq ht0_eq t ⟨ht.1, ht.2.le⟩).symm
  -- 5. Endpoint bound for |p_i t - p_k t| / t
  have hp_max : ∀ t ∈ Set.Icc t₀ t₁, 0 < t →
      |p_i t - p_k t| / t ≤ max q_left (|p_i t₁ - p_k t₁| / t₁) := by
    intro t ht htp
    by_cases ht0_eq : t₀ = 0
    · have hconst := hzero_eq ht0_eq t ⟨htp, ht.2⟩
      have hql : q_left = |p_i t₁ - p_k t₁| / t₁ := if_pos ht0_eq
      rw [hconst, ← hql]
      exact le_max_left _ _
    · have ht0_pos : 0 < t₀ := lt_of_le_of_ne ht₀ (Ne.symm ht0_eq)
      have hql : q_left = |p_i t₀ - p_k t₀| / t₀ := if_neg ht0_eq
      have ht0_in : t₀ ∈ Set.Icc t₀ t₁ ∩ Set.Ioi 0 :=
        ⟨Set.left_mem_Icc.mpr ht₀₁.le, ht0_pos⟩
      have ht_in : t ∈ Set.Icc t₀ t₁ ∩ Set.Ioi 0 := ⟨ht, htp⟩
      have ht1_in : t₁ ∈ Set.Icc t₀ t₁ ∩ Set.Ioi 0 :=
        ⟨Set.right_mem_Icc.mpr ht₀₁.le, ht0_pos.trans ht₀₁⟩
      have hrew : ∀ s : ℝ, 0 < s → |p_i s - p_k s| / s = |(p_i s - p_k s) / s| := by
        intro s hs
        rw [abs_div, abs_of_pos hs]
      rw [hrew t htp, hql, hrew t₀ ht0_pos, hrew t₁ (ht0_pos.trans ht₀₁)]
      rcases hp_mono with hm | ha
      · have h1 : (p_i t₀ - p_k t₀) / t₀ ≤ (p_i t - p_k t) / t := hm ht0_in ht_in ht.1
        have h2 : (p_i t - p_k t) / t ≤ (p_i t₁ - p_k t₁) / t₁ := hm ht_in ht1_in ht.2
        rw [abs_le]
        constructor
        · linarith [neg_abs_le ((p_i t₀ - p_k t₀) / t₀),
            le_max_left |(p_i t₀ - p_k t₀) / t₀| |(p_i t₁ - p_k t₁) / t₁|]
        · exact h2.trans ((le_abs_self _).trans (le_max_right _ _))
      · have h1 : (p_i t - p_k t) / t ≤ (p_i t₀ - p_k t₀) / t₀ := ha ht0_in ht_in ht.1
        have h2 : (p_i t₁ - p_k t₁) / t₁ ≤ (p_i t - p_k t) / t := ha ht_in ht1_in ht.2
        rw [abs_le]
        constructor
        · linarith [neg_abs_le ((p_i t₁ - p_k t₁) / t₁),
            le_max_right |(p_i t₀ - p_k t₀) / t₀| |(p_i t₁ - p_k t₁) / t₁|]
        · exact h1.trans ((le_abs_self _).trans (le_max_left _ _))
  -- 6. Right endpoint bound for max (1/2) (1 - t/M)
  have hmax_mono : ∀ t ∈ Set.Icc t₀ t₁,
      max (1 / 2 : ℝ) (1 - t₁ / M) ≤ max (1 / 2 : ℝ) (1 - t / M) := by
    intro t ht
    apply max_le_max_left
    have hdiv : t / M ≤ t₁ / M := div_le_div_of_nonneg_right ht.2 hM.le
    linarith
  -- 7. Fee inequality on the segment
  refine ⟨hd_conv, hd_max, hp_mono, htend, hp_max, hmax_mono, ?_⟩
  intro h_end t ht htp
  have hrew : |p_i t / t - p_k t / t| = |p_i t - p_k t| / t := by
    rw [← sub_div, abs_div, abs_of_pos htp]
  rw [hrew]
  have hd_nn : 0 ≤ (∑ l : Fin n, |r_i t l - r_k t l|) / 12 :=
    div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  have hp_nn : 0 ≤ |p_i t - p_k t| / t := div_nonneg (abs_nonneg _) htp.le
  have hprod :
      ((∑ l : Fin n, |r_i t l - r_k t l|) / 12) * (|p_i t - p_k t| / t) ≤
        max ((∑ l : Fin n, |r_i t₀ l - r_k t₀ l|) / 12)
            ((∑ l : Fin n, |r_i t₁ l - r_k t₁ l|) / 12) *
          max q_left (|p_i t₁ - p_k t₁| / t₁) :=
    mul_le_mul (hd_max t ht) (hp_max t ht htp) hp_nn
      (le_trans hd_nn (hd_max t ht))
  have hf_nn : 0 ≤ 3 * min f_i f_k := by
    have hmin : 0 ≤ min f_i f_k := le_min hf_i hf_k
    linarith
  calc
    ((∑ l : Fin n, |r_i t l - r_k t l|) / 12) * (|p_i t - p_k t| / t)
        ≤ max ((∑ l : Fin n, |r_i t₀ l - r_k t₀ l|) / 12)
              ((∑ l : Fin n, |r_i t₁ l - r_k t₁ l|) / 12) *
            max q_left (|p_i t₁ - p_k t₁| / t₁) := hprod
    _ ≤ 3 * min f_i f_k * max (1 / 2 : ℝ) (1 - t₁ / M) := h_end
    _ ≤ 3 * min f_i f_k * max (1 / 2 : ℝ) (1 - t / M) :=
        mul_le_mul_of_nonneg_left (hmax_mono t ht) hf_nn

end UL
