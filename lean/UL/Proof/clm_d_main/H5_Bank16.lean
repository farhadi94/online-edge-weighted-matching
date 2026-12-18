import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem bank16_p0 :
    ClmV5.bankLines80.take 50 = (ClmV4.bankSegChunk32.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank16_p1 :
    ClmV5.bankLines80.drop 50 = ((ClmV4.bankSegChunk32.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank16_p2 :
    ClmV5.bankLines81.take 50 = ((ClmV4.bankSegChunk32.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank16_p3 :
    ClmV5.bankLines81.drop 50 = ((ClmV4.bankSegChunk32.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank16_p4 :
    ClmV5.bankLines82.take 50 = (ClmV4.bankSegChunk32.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank16_p5 :
    ClmV5.bankLines82.drop 50 = (ClmV4.bankSegChunk33.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank16_p6 :
    ClmV5.bankLines83.take 50 = ((ClmV4.bankSegChunk33.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank16_p7 :
    ClmV5.bankLines83.drop 50 = ((ClmV4.bankSegChunk33.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank16_p8 :
    ClmV5.bankLines84.take 50 = ((ClmV4.bankSegChunk33.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank16_p9 :
    ClmV5.bankLines84.drop 50 = (ClmV4.bankSegChunk33.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem bankGroup16_eq :
    ClmV5.bankLines80 ++ ClmV5.bankLines81 ++ ClmV5.bankLines82 ++ ClmV5.bankLines83 ++ ClmV5.bankLines84 =
    ClmV4.bankSegChunk32.map fmtStr ++ ClmV4.bankSegChunk33.map fmtStr :=
  glue500 bank16_p0 bank16_p1 bank16_p2 bank16_p3 bank16_p4 bank16_p5 bank16_p6 bank16_p7 bank16_p8 bank16_p9

theorem bankGroup16_bd0 : allBounded ClmV4.bankSegChunk32 = true := rfl
theorem bankGroup16_bd1 : allBounded ClmV4.bankSegChunk33 = true := rfl

end UL.Proof_clm_d_main.V4V5
