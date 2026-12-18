import UL.Stmt.clm_e_log_ineq
set_option autoImplicit false

namespace UL

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_e_log_ineq : S_clm_e_log_ineq := by
  unfold S_clm_e_log_ineq
  intro u
  have h1 : 1 + u + u ^ 2 ≤ Real.exp (u + u ^ 2) := by
    linarith [Real.add_one_le_exp (u + u ^ 2)]
  have h2 : 0 < 1 - u + u ^ 2 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have h3 : 1 ≤ (1 - u + u ^ 2) * Real.exp (u + u ^ 2) := by
    have hmul : 1 ≤ (1 - u + u ^ 2) * (1 + u + u ^ 2) := by
      nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
    nlinarith
  have h4 : Real.exp (-u - u ^ 2) ≤ 1 - u + u ^ 2 := by
    have hexp_mul : Real.exp (-u - u ^ 2) * Real.exp (u + u ^ 2) = 1 := by
      rw [← Real.exp_add]
      have hz : -u - u ^ 2 + (u + u ^ 2) = 0 := by ring
      rw [hz, Real.exp_zero]
    have hexp_pos : 0 < Real.exp (-u - u ^ 2) := Real.exp_pos _
    have h5 := mul_le_mul_of_nonneg_left h3 hexp_pos.le
    nlinarith
  calc
    -u - u ^ 2 = Real.log (Real.exp (-u - u ^ 2)) := (Real.log_exp _).symm
    _ ≤ Real.log (1 - u + u ^ 2) := Real.log_le_log (Real.exp_pos _) h4

end UL
