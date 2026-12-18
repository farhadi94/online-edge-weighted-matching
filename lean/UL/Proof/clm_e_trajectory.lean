import UL.Stmt.clm_e_trajectory
import UL.Stmt.lem_4_2
import UL.Proof.clm_e_trajectory.Race2.P12
import UL.Proof.clm_e_trajectory.Race2.P3
import UL.Proof.clm_e_trajectory.Race2.P4
import UL.Proof.clm_e_trajectory.Race2.P5
set_option autoImplicit false

namespace UL

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_e_trajectory (h_lem_4_2 : S_lem_4_2) : S_clm_e_trajectory :=
  ⟨Proof_clm_e_trajectory_Race2.P12.part1,
   Proof_clm_e_trajectory_Race2.P12.part2,
   Proof_clm_e_trajectory_Race2.P3.part3,
   Proof_clm_e_trajectory_Race2.P4.part4a h_lem_4_2,
   Proof_clm_e_trajectory_Race2.P4.part4b h_lem_4_2,
   Proof_clm_e_trajectory_Race2.P5.part5a,
   Proof_clm_e_trajectory_Race2.P5.part5b,
   Proof_clm_e_trajectory_Race2.P5.part5c⟩

end UL
