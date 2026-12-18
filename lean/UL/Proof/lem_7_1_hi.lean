import UL.Stmt.cit_t2
import UL.Stmt.clm_t1
import UL.Stmt.lem_4_2
import UL.Stmt.lem_7_1_hi
import UL.Proof.clm_d_appE.Transfer
set_option autoImplicit false

namespace UL

/-- Lemma 7.1 at `γ = 0.60001`: the proof of `P_lem_7_1` does not use the value of `γ`
(see `UL/Proof/clm_d_appE/Transfer.lean`). -/
theorem P_lem_7_1_hi (h_clm_t1 : S_clm_t1) (h_cit_t2 : S_cit_t2) (h_lem_4_2 : S_lem_4_2) : S_lem_7_1_hi :=
  AppE.P_lem_7_1 h_clm_t1 h_cit_t2 h_lem_4_2

end UL
