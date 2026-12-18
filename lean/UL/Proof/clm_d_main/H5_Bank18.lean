import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem bank18_p0 :
    ClmV5.bankLines90.take 50 = (ClmV4.bankSegChunk36.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank18_p1 :
    ClmV5.bankLines90.drop 50 = ((ClmV4.bankSegChunk36.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank18_p2 :
    ClmV5.bankLines91.take 50 = ((ClmV4.bankSegChunk36.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank18_p3 :
    ClmV5.bankLines91.drop 50 = ((ClmV4.bankSegChunk36.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank18_p4 :
    ClmV5.bankLines92.take 50 = (ClmV4.bankSegChunk36.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank18_p5 :
    ClmV5.bankLines92.drop 50 = (ClmV4.bankSegChunk37.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank18_p6 :
    ClmV5.bankLines93.take 50 = ((ClmV4.bankSegChunk37.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank18_p7 :
    ClmV5.bankLines93.drop 50 = ((ClmV4.bankSegChunk37.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank18_p8 :
    ClmV5.bankLines94.take 50 = ((ClmV4.bankSegChunk37.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank18_p9 :
    ClmV5.bankLines94.drop 50 = (ClmV4.bankSegChunk37.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem bankGroup18_eq :
    ClmV5.bankLines90 ++ ClmV5.bankLines91 ++ ClmV5.bankLines92 ++ ClmV5.bankLines93 ++ ClmV5.bankLines94 =
    ClmV4.bankSegChunk36.map fmtStr ++ ClmV4.bankSegChunk37.map fmtStr :=
  glue500 bank18_p0 bank18_p1 bank18_p2 bank18_p3 bank18_p4 bank18_p5 bank18_p6 bank18_p7 bank18_p8 bank18_p9

theorem bankGroup18_bd0 : allBounded ClmV4.bankSegChunk36 = true := rfl
theorem bankGroup18_bd1 : allBounded ClmV4.bankSegChunk37 = true := rfl

end UL.Proof_clm_d_main.V4V5
