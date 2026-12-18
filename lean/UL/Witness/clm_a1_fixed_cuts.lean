import Mathlib
import UL.Stmt.clm_a1_fixed_cuts
set_option autoImplicit false

namespace UL

theorem W_clm_a1_fixed_cuts :
    ∃ h H_minus H l m U V α β : ℝ,
      0 ≤ h ∧ h ≤ H_minus ∧ H_minus ≤ H ∧
      0 ≤ l ∧ 0 ≤ m ∧ 0 ≤ U ∧ 0 ≤ V ∧ 0 ≤ α ∧ 0 ≤ β :=
  ⟨1 / 50, 1 / 20, 9 / 100, 1 / 10, 1 / 10, 1 / 5, 1 / 5, 1, 1, by norm_num⟩

end UL
