import Mathlib
import UL.Stmt.cit_ahk12
set_option autoImplicit false

namespace UL

theorem W_cit_ahk12 :
    ∃ n : ℕ, ∃ T : ℕ, ∃ eta_mw : ℝ,
      ∃ g_hat : Fin T → Fin (n + 1) → ℝ,
      ∃ a : Fin (T + 1) → Fin (n + 1) → ℝ,
      ∃ ph : Fin T → Fin (n + 1) → ℝ,
      ∃ p : Fin (n + 1) → ℝ,
        (∀ i : Fin (n + 1), a 0 i = 1) ∧
        (∀ (h : Fin T) (i : Fin (n + 1)),
          ph h i = a h.castSucc i / ∑ j : Fin (n + 1), a h.castSucc j) ∧
        (∀ (h : Fin T) (i : Fin (n + 1)),
          a h.succ i = a h.castSucc i * (1 - eta_mw * g_hat h i + eta_mw ^ 2 * g_hat h i ^ 2)) ∧
        (0 < eta_mw) ∧
        (∀ (h : Fin T) (i : Fin (n + 1)),
          0 < 1 - eta_mw * g_hat h i + eta_mw ^ 2 * g_hat h i ^ 2) ∧
        (∀ u : ℝ, Real.log (1 - u + u ^ 2) ≥ -u - u ^ 2) ∧
        (∀ i : Fin (n + 1), 0 ≤ p i) ∧
        (∑ i : Fin (n + 1), p i = 1) := by
  refine ⟨1, 1, 1, fun _ _ => 0, fun _ _ => 1, fun _ _ => 1 / 2, fun _ => 1 / 2,
    fun _ => rfl, fun _ _ => by norm_num, fun _ _ => by norm_num, by norm_num,
    fun _ _ => by norm_num, ?_, fun _ => by norm_num, by norm_num⟩
  intro u
  have h1 : 0 < 1 - u + u ^ 2 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hprod : 1 ≤ (1 + u + u ^ 2) * (1 - u + u ^ 2) := by nlinarith [sq_nonneg u]
  have h2 : 0 < 1 + u + u ^ 2 := by nlinarith
  have hle : Real.log (1 + u + u ^ 2) ≤ u + u ^ 2 := by
    linarith [Real.log_le_sub_one_of_pos h2]
  have hlog_nonneg : 0 ≤ Real.log ((1 + u + u ^ 2) * (1 - u + u ^ 2)) :=
    Real.log_nonneg hprod
  rw [Real.log_mul h2.ne' h1.ne'] at hlog_nonneg
  linarith

end UL
