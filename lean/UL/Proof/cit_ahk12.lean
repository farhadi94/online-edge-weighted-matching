import UL.Stmt.cit_ahk12
set_option autoImplicit false

namespace UL

section Helpers

open Finset Real

private theorem cit_ahk12_core
    {n T : ℕ} (η : ℝ) (hη : 0 < η) (g_hat : ℕ → Fin (n + 1) → ℝ)
    (hpos : ∀ h i, 0 < 1 - η * g_hat h i + η ^ 2 * g_hat h i ^ 2)
    (hlog : ∀ u : ℝ, -u - u ^ 2 ≤ Real.log (1 - u + u ^ 2))
    (p : Fin (n + 1) → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) :
    let φ : ℕ → Fin (n + 1) → ℝ := fun h i => 1 - η * g_hat h i + η ^ 2 * g_hat h i ^ 2
    let a : ℕ → Fin (n + 1) → ℝ := fun h i => ∏ s ∈ range h, φ s i
    let Φ : ℕ → ℝ := fun h => ∑ i, a h i
    let p_step : ℕ → Fin (n + 1) → ℝ := fun h i => a h i / Φ h
    ∑ h ∈ range T, ∑ i, g_hat h i * (p_step h i - p i) ≤
      Real.log (n + 1 : ℝ) / η + η * ∑ h ∈ range T, ∑ i, (p_step h i + p i) * g_hat h i ^ 2 := by
  intro φ a Φ p_step
  have ha_pos : ∀ h i, 0 < a h i := fun h i => prod_pos fun s _ => hpos s i
  have hΦ_pos : ∀ h, 0 < Φ h := fun h => sum_pos (fun i _ => ha_pos h i) univ_nonempty
  have hp_step_nn : ∀ h i, 0 ≤ p_step h i := fun h i => div_nonneg (ha_pos h i).le (hΦ_pos h).le
  have hp_step_sum : ∀ h, ∑ i, p_step h i = 1 := fun h => by
    simp only [p_step, ← sum_div]
    exact div_self (hΦ_pos h).ne'
  have hΦ_zero : Φ 0 = (n + 1 : ℝ) := by
    simp [Φ, a, range_zero, prod_empty, sum_const, card_univ, Fintype.card_fin]
  have hΦ_succ : ∀ h, Φ (h + 1) = Φ h * ∑ i, p_step h i * φ h i := fun h => by
    simp only [Φ, a, prod_range_succ, p_step]
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hΦne : (∑ j, ∏ s ∈ range h, φ s j) ≠ 0 := (hΦ_pos h).ne'
    field_simp
  have hS_pos : ∀ h, 0 < ∑ i, p_step h i * φ h i := fun h =>
    pos_of_mul_pos_right (hΦ_succ h ▸ hΦ_pos (h + 1)) (hΦ_pos h).le
  have hlog_Φ : Real.log (Φ T) =
      Real.log (n + 1 : ℝ) + ∑ h ∈ range T, Real.log (∑ i, p_step h i * φ h i) := by
    induction T with
    | zero => simp [hΦ_zero]
    | succ T ih =>
      rw [hΦ_succ, Real.log_mul (hΦ_pos T).ne' (hS_pos T).ne', ih, sum_range_succ, add_assoc]
  have hup_step : ∀ h, Real.log (∑ i, p_step h i * φ h i) ≤
      -(η * ∑ i, p_step h i * g_hat h i) + η ^ 2 * ∑ i, p_step h i * g_hat h i ^ 2 := fun h => by
    have h1 : Real.log (∑ i, p_step h i * φ h i) ≤ (∑ i, p_step h i * φ h i) - 1 :=
      Real.log_le_sub_one_of_pos (hS_pos h)
    have h2 : ∑ i, p_step h i * φ h i =
        1 - η * ∑ i, p_step h i * g_hat h i + η ^ 2 * ∑ i, p_step h i * g_hat h i ^ 2 := by
      simp only [φ, mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, hp_step_sum h,
        mul_sum, mul_left_comm]
    linarith
  have hup : Real.log (Φ T) ≤
      Real.log (n + 1 : ℝ) - η * ∑ h ∈ range T, ∑ i, p_step h i * g_hat h i +
        η ^ 2 * ∑ h ∈ range T, ∑ i, p_step h i * g_hat h i ^ 2 := by
    have hs := sum_le_sum fun h (_ : h ∈ range T) => hup_step h
    rw [sum_add_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum] at hs
    linarith [hlog_Φ]
  have hlow_i : ∀ i,
      -(η * ∑ h ∈ range T, g_hat h i) - η ^ 2 * ∑ h ∈ range T, g_hat h i ^ 2 ≤
        Real.log (Φ T) := fun i => by
    have haΦ : Real.log (a T i) ≤ Real.log (Φ T) :=
      Real.log_le_log (ha_pos T i) (single_le_sum (fun j _ => (ha_pos T j).le) (mem_univ i))
    have hlog_a : Real.log (a T i) = ∑ h ∈ range T, Real.log (φ h i) :=
      Real.log_prod fun s _ => (hpos s i).ne'
    have hsum_low : ∑ h ∈ range T, (-(η * g_hat h i) - (η * g_hat h i) ^ 2) ≤
        ∑ h ∈ range T, Real.log (φ h i) := sum_le_sum fun h _ => by
      have hu := hlog (η * g_hat h i)
      have hφeq : φ h i = 1 - η * g_hat h i + (η * g_hat h i) ^ 2 := by simp [φ]; ring
      rw [hφeq]
      exact hu
    have hrew : ∑ h ∈ range T, (-(η * g_hat h i) - (η * g_hat h i) ^ 2) =
        -(η * ∑ h ∈ range T, g_hat h i) - η ^ 2 * ∑ h ∈ range T, g_hat h i ^ 2 := by
      simp only [sum_sub_distrib, sum_neg_distrib, mul_sum, mul_pow]
    linarith
  have havg :
      -(η * ∑ h ∈ range T, ∑ i, p i * g_hat h i) - η ^ 2 * ∑ h ∈ range T, ∑ i, p i * g_hat h i ^ 2 ≤
        Real.log (Φ T) := by
    have hsum := sum_le_sum fun i (_ : i ∈ univ) =>
      mul_le_mul_of_nonneg_left (hlow_i i) (hp_nn i)
    have hrhs : ∑ i, p i * Real.log (Φ T) = Real.log (Φ T) := by
      rw [← sum_mul, hp_sum, one_mul]
    have hlhs :
        ∑ i, p i * (-(η * ∑ h ∈ range T, g_hat h i) - η ^ 2 * ∑ h ∈ range T, g_hat h i ^ 2) =
          -(η * ∑ h ∈ range T, ∑ i, p i * g_hat h i) -
            η ^ 2 * ∑ h ∈ range T, ∑ i, p i * g_hat h i ^ 2 := by
      simp only [mul_sub, mul_neg, sum_sub_distrib, sum_neg_distrib, mul_sum]
      rw [sum_comm (s := univ), sum_comm (s := univ)]
      simp only [mul_left_comm]
    linarith
  refine le_of_mul_le_mul_left ?_ hη
  have hmul : η * (Real.log (n + 1 : ℝ) / η + η * ∑ h ∈ range T, ∑ i, (p_step h i + p i) * g_hat h i ^ 2) =
      Real.log (n + 1 : ℝ) + η ^ 2 * (∑ h ∈ range T, ∑ i, p_step h i * g_hat h i ^ 2 +
        ∑ h ∈ range T, ∑ i, p i * g_hat h i ^ 2) := by
    rw [mul_add, mul_div_cancel₀ _ hη.ne']
    have hsplit : ∑ h ∈ range T, ∑ i, (p_step h i + p i) * g_hat h i ^ 2 =
        (∑ h ∈ range T, ∑ i, p_step h i * g_hat h i ^ 2) +
          ∑ h ∈ range T, ∑ i, p i * g_hat h i ^ 2 := by
      simp only [add_mul, sum_add_distrib]
    rw [hsplit]
    ring
  have hlhs_eq : η * ∑ h ∈ range T, ∑ i, g_hat h i * (p_step h i - p i) =
      η * ∑ h ∈ range T, ∑ i, p_step h i * g_hat h i - η * ∑ h ∈ range T, ∑ i, p i * g_hat h i := by
    simp only [mul_sub, sum_sub_distrib, mul_sum]
    congr 1 <;> refine sum_congr rfl fun h _ => sum_congr rfl fun i _ => by ring
  linarith

end Helpers

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_cit_ahk12 : S_cit_ahk12 := by
  unfold S_cit_ahk12
  intro n T eta_mw g_hat a ph ha0 hph ha_succ heta hpos hlog p hp_nn hp_sum
  let g_nat : ℕ → Fin (n + 1) → ℝ := fun s i => if hs : s < T then g_hat ⟨s, hs⟩ i else 0
  have hpos_nat : ∀ s i, 0 < 1 - eta_mw * g_nat s i + eta_mw ^ 2 * g_nat s i ^ 2 := by
    intro s i
    by_cases hs : s < T
    · simp only [g_nat, dif_pos hs]
      exact hpos ⟨s, hs⟩ i
    · simp only [g_nat, dif_neg hs]
      norm_num
  have hlog' : ∀ u : ℝ, -u - u ^ 2 ≤ Real.log (1 - u + u ^ 2) := fun u => hlog u
  have hcore := cit_ahk12_core (T := T) eta_mw heta g_nat hpos_nat hlog' p hp_nn hp_sum
  dsimp only at hcore
  let φ : ℕ → Fin (n + 1) → ℝ := fun s i => 1 - eta_mw * g_nat s i + eta_mw ^ 2 * g_nat s i ^ 2
  let a_nat : ℕ → Fin (n + 1) → ℝ := fun h i => ∏ s ∈ Finset.range h, φ s i
  let Φ : ℕ → ℝ := fun h => ∑ i, a_nat h i
  let p_step : ℕ → Fin (n + 1) → ℝ := fun h i => a_nat h i / Φ h
  have ha_eq : ∀ (h : ℕ) (hh : h ≤ T) (i : Fin (n + 1)),
      a ⟨h, Nat.lt_succ_of_le hh⟩ i = a_nat h i := by
    intro h
    induction h with
    | zero =>
      intro hh i
      have h0 : (⟨0, Nat.lt_succ_of_le hh⟩ : Fin (T + 1)) = 0 := rfl
      rw [h0, ha0 i]
      simp [a_nat]
    | succ h ih =>
      intro hh i
      have hlt : h < T := hh
      let hf : Fin T := ⟨h, hlt⟩
      have hsucc : (⟨h + 1, Nat.lt_succ_of_le hh⟩ : Fin (T + 1)) = hf.succ := rfl
      have hcast : hf.castSucc = ⟨h, Nat.lt_succ_of_le hlt.le⟩ := rfl
      rw [hsucc, ha_succ hf i, hcast, ih hlt.le i]
      have hφ : 1 - eta_mw * g_hat hf i + eta_mw ^ 2 * g_hat hf i ^ 2 = φ h i := by
        simp [φ, g_nat, dif_pos hlt, hf]
      rw [hφ]
      simp [a_nat, Finset.prod_range_succ]
  have hph_eq : ∀ (h : Fin T) (i : Fin (n + 1)), ph h i = p_step h.1 i := by
    intro h i
    rw [hph h i]
    have hcast : h.castSucc = ⟨h.1, Nat.lt_succ_of_le h.2.le⟩ := rfl
    simp only [p_step, Φ]
    rw [hcast]
    simp_rw [ha_eq h.1 h.2.le]
  have hlhs :
      (∑ h : Fin T, ∑ i : Fin (n + 1), g_hat h i * (ph h i - p i)) =
        ∑ h ∈ Finset.range T, ∑ i : Fin (n + 1), g_nat h i * (p_step h i - p i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => ∑ i : Fin (n + 1), g_nat k i * (p_step k i - p i))]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun i _ => ?_
    simp [g_nat, dif_pos h.2, hph_eq h i]
  have hrhs :
      (∑ h : Fin T, ∑ i : Fin (n + 1), (ph h i + p i) * g_hat h i ^ 2) =
        ∑ h ∈ Finset.range T, ∑ i : Fin (n + 1), (p_step h i + p i) * g_nat h i ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => ∑ i : Fin (n + 1), (p_step k i + p i) * g_nat k i ^ 2)]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun i _ => ?_
    simp [g_nat, dif_pos h.2, hph_eq h i]
  rw [hlhs, hrhs]
  simpa using hcore

end UL
