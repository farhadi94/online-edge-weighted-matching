import UL.Stmt.clm_e1_hi
import UL.Stmt.clm_terminal_comparison_hi
import UL.Proof.clm_d_appE.Transfer
set_option autoImplicit false

namespace UL

/-- Terminal comparison at `γ = 0.60001`: the proof of `P_clm_terminal_comparison` does not use the value of `γ`
(see `UL/Proof/clm_d_appE/Transfer.lean`). -/
theorem P_clm_terminal_comparison_hi (h_clm_e1_hi : S_clm_e1_hi) : S_clm_terminal_comparison_hi :=
  AppE.P_clm_terminal_comparison h_clm_e1_hi

end UL
