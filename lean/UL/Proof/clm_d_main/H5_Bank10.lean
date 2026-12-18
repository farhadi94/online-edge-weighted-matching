import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem bank10_p0 :
    ClmV5.bankLines50.take 50 = (ClmV4.bankSegChunk20.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank10_p1 :
    ClmV5.bankLines50.drop 50 = ((ClmV4.bankSegChunk20.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank10_p2 :
    ClmV5.bankLines51.take 50 = ((ClmV4.bankSegChunk20.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank10_p3 :
    ClmV5.bankLines51.drop 50 = ((ClmV4.bankSegChunk20.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank10_p4 :
    ClmV5.bankLines52.take 50 = (ClmV4.bankSegChunk20.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank10_p5 :
    ClmV5.bankLines52.drop 50 = (ClmV4.bankSegChunk21.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank10_p6 :
    ClmV5.bankLines53.take 50 = ((ClmV4.bankSegChunk21.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank10_p7 :
    ClmV5.bankLines53.drop 50 = ((ClmV4.bankSegChunk21.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank10_p8 :
    ClmV5.bankLines54.take 50 = ((ClmV4.bankSegChunk21.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank10_p9 :
    ClmV5.bankLines54.drop 50 = (ClmV4.bankSegChunk21.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem bankGroup10_eq :
    ClmV5.bankLines50 ++ ClmV5.bankLines51 ++ ClmV5.bankLines52 ++ ClmV5.bankLines53 ++ ClmV5.bankLines54 =
    ClmV4.bankSegChunk20.map fmtStr ++ ClmV4.bankSegChunk21.map fmtStr :=
  glue500 bank10_p0 bank10_p1 bank10_p2 bank10_p3 bank10_p4 bank10_p5 bank10_p6 bank10_p7 bank10_p8 bank10_p9

theorem bankGroup10_bd0 : allBounded ClmV4.bankSegChunk20 = true := rfl
theorem bankGroup10_bd1 : allBounded ClmV4.bankSegChunk21 = true := rfl

end UL.Proof_clm_d_main.V4V5
