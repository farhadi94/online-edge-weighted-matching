import UL.Stmt.clm_dominant_vertex_hi
import UL.Stmt.clm_e1_hi
import UL.Stmt.clm_special_lists_majorize
import UL.Stmt.clm_terminal_comparison_hi
import UL.Stmt.lem_5_1
import UL.Stmt.lem_7_1_hi
import UL.Stmt.rem_4_3
import UL.Stmt.rem_5_5
import UL.Proof.clm_d_appE.Transfer
set_option autoImplicit false

namespace UL

/-- One dominant vertex at `γ = 0.60001`: the proof of `P_clm_dominant_vertex` does not use the value of `γ`
(see `UL/Proof/clm_d_appE/Transfer.lean`). -/
theorem P_clm_dominant_vertex_hi (h_rem_4_3 : S_rem_4_3) (h_lem_5_1 : S_lem_5_1) (h_rem_5_5 : S_rem_5_5) (h_lem_7_1_hi : S_lem_7_1_hi) (h_clm_special_lists_majorize : S_clm_special_lists_majorize) (h_clm_e1_hi : S_clm_e1_hi) (h_clm_terminal_comparison_hi : S_clm_terminal_comparison_hi) : S_clm_dominant_vertex_hi :=
  AppE.P_clm_dominant_vertex h_rem_4_3 h_lem_5_1 h_rem_5_5 h_lem_7_1_hi h_clm_special_lists_majorize h_clm_e1_hi h_clm_terminal_comparison_hi

end UL
