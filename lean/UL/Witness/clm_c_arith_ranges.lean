import Mathlib
import UL.Stmt.clm_c_arith_ranges
set_option autoImplicit false

namespace UL

theorem W_clm_c_arith_ranges :
    ∃ K : ℕ, ∃ n' : ℕ, K ≤ 6 * 10 ^ 6 ∧ n' < 370 :=
  ⟨1, 0, by norm_num, by norm_num⟩

end UL
