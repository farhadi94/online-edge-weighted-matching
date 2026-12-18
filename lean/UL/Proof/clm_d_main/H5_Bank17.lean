import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem bank17_p0 :
    ClmV5.bankLines85.take 50 = (ClmV4.bankSegChunk34.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank17_p1 :
    ClmV5.bankLines85.drop 50 = ((ClmV4.bankSegChunk34.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank17_p2 :
    ClmV5.bankLines86.take 50 = ((ClmV4.bankSegChunk34.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank17_p3 :
    ClmV5.bankLines86.drop 50 = ((ClmV4.bankSegChunk34.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank17_p4 :
    ClmV5.bankLines87.take 50 = (ClmV4.bankSegChunk34.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank17_p5 :
    ClmV5.bankLines87.drop 50 = (ClmV4.bankSegChunk35.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank17_p6 :
    ClmV5.bankLines88.take 50 = ((ClmV4.bankSegChunk35.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank17_p7 :
    ClmV5.bankLines88.drop 50 = ((ClmV4.bankSegChunk35.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank17_p8 :
    ClmV5.bankLines89.take 50 = ((ClmV4.bankSegChunk35.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank17_p9 :
    ClmV5.bankLines89.drop 50 = (ClmV4.bankSegChunk35.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem bankGroup17_eq :
    ClmV5.bankLines85 ++ ClmV5.bankLines86 ++ ClmV5.bankLines87 ++ ClmV5.bankLines88 ++ ClmV5.bankLines89 =
    ClmV4.bankSegChunk34.map fmtStr ++ ClmV4.bankSegChunk35.map fmtStr :=
  glue500 bank17_p0 bank17_p1 bank17_p2 bank17_p3 bank17_p4 bank17_p5 bank17_p6 bank17_p7 bank17_p8 bank17_p9

theorem bankGroup17_bd0 : allBounded ClmV4.bankSegChunk34 = true := rfl
theorem bankGroup17_bd1 : allBounded ClmV4.bankSegChunk35 = true := rfl

end UL.Proof_clm_d_main.V4V5
