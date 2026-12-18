import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem bank15_p0 :
    ClmV5.bankLines75.take 50 = (ClmV4.bankSegChunk30.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank15_p1 :
    ClmV5.bankLines75.drop 50 = ((ClmV4.bankSegChunk30.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank15_p2 :
    ClmV5.bankLines76.take 50 = ((ClmV4.bankSegChunk30.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank15_p3 :
    ClmV5.bankLines76.drop 50 = ((ClmV4.bankSegChunk30.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank15_p4 :
    ClmV5.bankLines77.take 50 = (ClmV4.bankSegChunk30.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank15_p5 :
    ClmV5.bankLines77.drop 50 = (ClmV4.bankSegChunk31.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank15_p6 :
    ClmV5.bankLines78.take 50 = ((ClmV4.bankSegChunk31.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank15_p7 :
    ClmV5.bankLines78.drop 50 = ((ClmV4.bankSegChunk31.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank15_p8 :
    ClmV5.bankLines79.take 50 = ((ClmV4.bankSegChunk31.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank15_p9 :
    ClmV5.bankLines79.drop 50 = (ClmV4.bankSegChunk31.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem bankGroup15_eq :
    ClmV5.bankLines75 ++ ClmV5.bankLines76 ++ ClmV5.bankLines77 ++ ClmV5.bankLines78 ++ ClmV5.bankLines79 =
    ClmV4.bankSegChunk30.map fmtStr ++ ClmV4.bankSegChunk31.map fmtStr :=
  glue500 bank15_p0 bank15_p1 bank15_p2 bank15_p3 bank15_p4 bank15_p5 bank15_p6 bank15_p7 bank15_p8 bank15_p9

theorem bankGroup15_bd0 : allBounded ClmV4.bankSegChunk30 = true := rfl
theorem bankGroup15_bd1 : allBounded ClmV4.bankSegChunk31 = true := rfl

end UL.Proof_clm_d_main.V4V5
