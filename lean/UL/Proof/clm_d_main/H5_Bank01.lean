import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem bank01_p0 :
    ClmV5.bankLines5.take 50 = (ClmV4.bankSegChunk02.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank01_p1 :
    ClmV5.bankLines5.drop 50 = ((ClmV4.bankSegChunk02.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank01_p2 :
    ClmV5.bankLines6.take 50 = ((ClmV4.bankSegChunk02.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank01_p3 :
    ClmV5.bankLines6.drop 50 = ((ClmV4.bankSegChunk02.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank01_p4 :
    ClmV5.bankLines7.take 50 = (ClmV4.bankSegChunk02.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank01_p5 :
    ClmV5.bankLines7.drop 50 = (ClmV4.bankSegChunk03.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank01_p6 :
    ClmV5.bankLines8.take 50 = ((ClmV4.bankSegChunk03.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank01_p7 :
    ClmV5.bankLines8.drop 50 = ((ClmV4.bankSegChunk03.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank01_p8 :
    ClmV5.bankLines9.take 50 = ((ClmV4.bankSegChunk03.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank01_p9 :
    ClmV5.bankLines9.drop 50 = (ClmV4.bankSegChunk03.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem bankGroup01_eq :
    ClmV5.bankLines5 ++ ClmV5.bankLines6 ++ ClmV5.bankLines7 ++ ClmV5.bankLines8 ++ ClmV5.bankLines9 =
    ClmV4.bankSegChunk02.map fmtStr ++ ClmV4.bankSegChunk03.map fmtStr :=
  glue500 bank01_p0 bank01_p1 bank01_p2 bank01_p3 bank01_p4 bank01_p5 bank01_p6 bank01_p7 bank01_p8 bank01_p9

theorem bankGroup01_bd0 : allBounded ClmV4.bankSegChunk02 = true := rfl
theorem bankGroup01_bd1 : allBounded ClmV4.bankSegChunk03 = true := rfl

end UL.Proof_clm_d_main.V4V5
