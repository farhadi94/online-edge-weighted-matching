import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

theorem smallGroup12_eq :
    ClmV5.smallLines60 = ClmV4.smallSegChunk24.map fmtStr := by
  exact @Eq.refl (List String) _

theorem smallGroup12_bd0 : allBounded ClmV4.smallSegChunk24 = true := rfl

end UL.Proof_clm_d_main.V4V5
