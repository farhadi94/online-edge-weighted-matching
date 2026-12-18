import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem bank14_p0 :
    ClmV5.bankLines70.take 50 = (ClmV4.bankSegChunk28.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank14_p1 :
    ClmV5.bankLines70.drop 50 = ((ClmV4.bankSegChunk28.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank14_p2 :
    ClmV5.bankLines71.take 50 = ((ClmV4.bankSegChunk28.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank14_p3 :
    ClmV5.bankLines71.drop 50 = ((ClmV4.bankSegChunk28.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank14_p4 :
    ClmV5.bankLines72.take 50 = (ClmV4.bankSegChunk28.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank14_p5 :
    ClmV5.bankLines72.drop 50 = (ClmV4.bankSegChunk29.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank14_p6 :
    ClmV5.bankLines73.take 50 = ((ClmV4.bankSegChunk29.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank14_p7 :
    ClmV5.bankLines73.drop 50 = ((ClmV4.bankSegChunk29.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank14_p8 :
    ClmV5.bankLines74.take 50 = ((ClmV4.bankSegChunk29.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank14_p9 :
    ClmV5.bankLines74.drop 50 = (ClmV4.bankSegChunk29.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem bankGroup14_eq :
    ClmV5.bankLines70 ++ ClmV5.bankLines71 ++ ClmV5.bankLines72 ++ ClmV5.bankLines73 ++ ClmV5.bankLines74 =
    ClmV4.bankSegChunk28.map fmtStr ++ ClmV4.bankSegChunk29.map fmtStr :=
  glue500 bank14_p0 bank14_p1 bank14_p2 bank14_p3 bank14_p4 bank14_p5 bank14_p6 bank14_p7 bank14_p8 bank14_p9

theorem bankGroup14_bd0 : allBounded ClmV4.bankSegChunk28 = true := rfl
theorem bankGroup14_bd1 : allBounded ClmV4.bankSegChunk29 = true := rfl

end UL.Proof_clm_d_main.V4V5
