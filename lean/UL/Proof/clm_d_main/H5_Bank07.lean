import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem bank07_p0 :
    ClmV5.bankLines35.take 50 = (ClmV4.bankSegChunk14.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank07_p1 :
    ClmV5.bankLines35.drop 50 = ((ClmV4.bankSegChunk14.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank07_p2 :
    ClmV5.bankLines36.take 50 = ((ClmV4.bankSegChunk14.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank07_p3 :
    ClmV5.bankLines36.drop 50 = ((ClmV4.bankSegChunk14.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank07_p4 :
    ClmV5.bankLines37.take 50 = (ClmV4.bankSegChunk14.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank07_p5 :
    ClmV5.bankLines37.drop 50 = (ClmV4.bankSegChunk15.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank07_p6 :
    ClmV5.bankLines38.take 50 = ((ClmV4.bankSegChunk15.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank07_p7 :
    ClmV5.bankLines38.drop 50 = ((ClmV4.bankSegChunk15.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank07_p8 :
    ClmV5.bankLines39.take 50 = ((ClmV4.bankSegChunk15.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank07_p9 :
    ClmV5.bankLines39.drop 50 = (ClmV4.bankSegChunk15.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem bankGroup07_eq :
    ClmV5.bankLines35 ++ ClmV5.bankLines36 ++ ClmV5.bankLines37 ++ ClmV5.bankLines38 ++ ClmV5.bankLines39 =
    ClmV4.bankSegChunk14.map fmtStr ++ ClmV4.bankSegChunk15.map fmtStr :=
  glue500 bank07_p0 bank07_p1 bank07_p2 bank07_p3 bank07_p4 bank07_p5 bank07_p6 bank07_p7 bank07_p8 bank07_p9

theorem bankGroup07_bd0 : allBounded ClmV4.bankSegChunk14 = true := rfl
theorem bankGroup07_bd1 : allBounded ClmV4.bankSegChunk15 = true := rfl

end UL.Proof_clm_d_main.V4V5
