import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem bank04_p0 :
    ClmV5.bankLines20.take 50 = (ClmV4.bankSegChunk08.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank04_p1 :
    ClmV5.bankLines20.drop 50 = ((ClmV4.bankSegChunk08.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank04_p2 :
    ClmV5.bankLines21.take 50 = ((ClmV4.bankSegChunk08.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank04_p3 :
    ClmV5.bankLines21.drop 50 = ((ClmV4.bankSegChunk08.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank04_p4 :
    ClmV5.bankLines22.take 50 = (ClmV4.bankSegChunk08.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank04_p5 :
    ClmV5.bankLines22.drop 50 = (ClmV4.bankSegChunk09.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank04_p6 :
    ClmV5.bankLines23.take 50 = ((ClmV4.bankSegChunk09.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank04_p7 :
    ClmV5.bankLines23.drop 50 = ((ClmV4.bankSegChunk09.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank04_p8 :
    ClmV5.bankLines24.take 50 = ((ClmV4.bankSegChunk09.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank04_p9 :
    ClmV5.bankLines24.drop 50 = (ClmV4.bankSegChunk09.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem bankGroup04_eq :
    ClmV5.bankLines20 ++ ClmV5.bankLines21 ++ ClmV5.bankLines22 ++ ClmV5.bankLines23 ++ ClmV5.bankLines24 =
    ClmV4.bankSegChunk08.map fmtStr ++ ClmV4.bankSegChunk09.map fmtStr :=
  glue500 bank04_p0 bank04_p1 bank04_p2 bank04_p3 bank04_p4 bank04_p5 bank04_p6 bank04_p7 bank04_p8 bank04_p9

theorem bankGroup04_bd0 : allBounded ClmV4.bankSegChunk08 = true := rfl
theorem bankGroup04_bd1 : allBounded ClmV4.bankSegChunk09 = true := rfl

end UL.Proof_clm_d_main.V4V5
