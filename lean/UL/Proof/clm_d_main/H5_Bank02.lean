import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem bank02_p0 :
    ClmV5.bankLines10.take 50 = (ClmV4.bankSegChunk04.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank02_p1 :
    ClmV5.bankLines10.drop 50 = ((ClmV4.bankSegChunk04.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank02_p2 :
    ClmV5.bankLines11.take 50 = ((ClmV4.bankSegChunk04.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank02_p3 :
    ClmV5.bankLines11.drop 50 = ((ClmV4.bankSegChunk04.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank02_p4 :
    ClmV5.bankLines12.take 50 = (ClmV4.bankSegChunk04.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank02_p5 :
    ClmV5.bankLines12.drop 50 = (ClmV4.bankSegChunk05.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank02_p6 :
    ClmV5.bankLines13.take 50 = ((ClmV4.bankSegChunk05.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank02_p7 :
    ClmV5.bankLines13.drop 50 = ((ClmV4.bankSegChunk05.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank02_p8 :
    ClmV5.bankLines14.take 50 = ((ClmV4.bankSegChunk05.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank02_p9 :
    ClmV5.bankLines14.drop 50 = (ClmV4.bankSegChunk05.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem bankGroup02_eq :
    ClmV5.bankLines10 ++ ClmV5.bankLines11 ++ ClmV5.bankLines12 ++ ClmV5.bankLines13 ++ ClmV5.bankLines14 =
    ClmV4.bankSegChunk04.map fmtStr ++ ClmV4.bankSegChunk05.map fmtStr :=
  glue500 bank02_p0 bank02_p1 bank02_p2 bank02_p3 bank02_p4 bank02_p5 bank02_p6 bank02_p7 bank02_p8 bank02_p9

theorem bankGroup02_bd0 : allBounded ClmV4.bankSegChunk04 = true := rfl
theorem bankGroup02_bd1 : allBounded ClmV4.bankSegChunk05 = true := rfl

end UL.Proof_clm_d_main.V4V5
