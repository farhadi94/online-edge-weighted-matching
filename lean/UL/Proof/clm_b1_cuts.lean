import UL.Stmt.clm_b1_cuts
import UL.Stmt.lem_5_1
import UL.Proof.clm_b1_cuts.H1
import UL.Proof.clm_b1_cuts.H2
import UL.Proof.clm_b1_cuts.H3
import UL.Proof.clm_b1_cuts.H4
set_option autoImplicit false

namespace UL

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_b1_cuts (h_lem_5_1 : S_lem_5_1) : S_clm_b1_cuts := by
  refine ⟨Proof_clm_b1_cuts.part1_joint_law,
    Proof_clm_b1_cuts.part1_subset_masses,
    ⟨Proof_clm_b1_cuts.part2a_cuts_partition, Proof_clm_b1_cuts.part2a_segment⟩,
    Proof_clm_b1_cuts.part2b_exposure,
    Proof_clm_b1_cuts.part2b_single_partition,
    Proof_clm_b1_cuts.part2b_two_partition,
    Proof_clm_b1_cuts.part2b_single_affine,
    Proof_clm_b1_cuts.part2b_two_affine,
    Proof_clm_b1_cuts.part3_terminal⟩

end UL
