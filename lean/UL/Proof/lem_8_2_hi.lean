import UL.Stmt.clm_gain_potential_lipschitz
import UL.Stmt.clm_predecessor_mass_coupling
import UL.Stmt.lem_5_1
import UL.Stmt.lem_7_1_hi
import UL.Stmt.lem_8_1
import UL.Stmt.lem_8_2_hi
import UL.Proof.clm_d_appE.Transfer
set_option autoImplicit false

namespace UL

/-- Lemma 8.2 at `γ = 0.60001`: the proof of `P_lem_8_2` does not use the value of `γ`
(see `UL/Proof/clm_d_appE/Transfer.lean`). -/
theorem P_lem_8_2_hi (h_lem_8_1 : S_lem_8_1) (h_clm_predecessor_mass_coupling : S_clm_predecessor_mass_coupling) (h_clm_gain_potential_lipschitz : S_clm_gain_potential_lipschitz) (h_lem_7_1_hi : S_lem_7_1_hi) (h_lem_5_1 : S_lem_5_1) : S_lem_8_2_hi :=
  AppE.P_lem_8_2 h_lem_8_1 h_clm_predecessor_mass_coupling h_clm_gain_potential_lipschitz h_lem_7_1_hi h_lem_5_1

end UL
