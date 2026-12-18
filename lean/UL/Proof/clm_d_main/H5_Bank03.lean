import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem bank03_p0 :
    ClmV5.bankLines15.take 50 = (ClmV4.bankSegChunk06.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank03_p1 :
    ClmV5.bankLines15.drop 50 = ((ClmV4.bankSegChunk06.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank03_p2 :
    ClmV5.bankLines16.take 50 = ((ClmV4.bankSegChunk06.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank03_p3 :
    ClmV5.bankLines16.drop 50 = ((ClmV4.bankSegChunk06.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank03_p4 :
    ClmV5.bankLines17.take 50 = (ClmV4.bankSegChunk06.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank03_p5 :
    ClmV5.bankLines17.drop 50 = (ClmV4.bankSegChunk07.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank03_p6 :
    ClmV5.bankLines18.take 50 = ((ClmV4.bankSegChunk07.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank03_p7 :
    ClmV5.bankLines18.drop 50 = ((ClmV4.bankSegChunk07.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank03_p8 :
    ClmV5.bankLines19.take 50 = ((ClmV4.bankSegChunk07.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank03_p9 :
    ClmV5.bankLines19.drop 50 = (ClmV4.bankSegChunk07.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem bankGroup03_eq :
    ClmV5.bankLines15 ++ ClmV5.bankLines16 ++ ClmV5.bankLines17 ++ ClmV5.bankLines18 ++ ClmV5.bankLines19 =
    ClmV4.bankSegChunk06.map fmtStr ++ ClmV4.bankSegChunk07.map fmtStr :=
  glue500 bank03_p0 bank03_p1 bank03_p2 bank03_p3 bank03_p4 bank03_p5 bank03_p6 bank03_p7 bank03_p8 bank03_p9

theorem bankGroup03_bd0 : allBounded ClmV4.bankSegChunk06 = true := rfl
theorem bankGroup03_bd1 : allBounded ClmV4.bankSegChunk07 = true := rfl

end UL.Proof_clm_d_main.V4V5
