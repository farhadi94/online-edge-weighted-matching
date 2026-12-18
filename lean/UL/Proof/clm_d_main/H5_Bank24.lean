import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem bank24_p0 :
    ClmV5.bankLines120.take 50 = (ClmV4.bankSegChunk48.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank24_p1 :
    ClmV5.bankLines120.drop 50 = ((ClmV4.bankSegChunk48.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank24_p2 :
    ClmV5.bankLines121.take 50 = ((ClmV4.bankSegChunk48.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank24_p3 :
    ClmV5.bankLines121.drop 50 = ((ClmV4.bankSegChunk48.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank24_p4 :
    ClmV5.bankLines122.take 50 = (ClmV4.bankSegChunk48.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank24_p5 :
    ClmV5.bankLines122.drop 50 = (ClmV4.bankSegChunk49.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank24_p6 :
    ClmV5.bankLines123.take 50 = ((ClmV4.bankSegChunk49.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank24_p7 :
    ClmV5.bankLines123.drop 50 = ((ClmV4.bankSegChunk49.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank24_p8 :
    ClmV5.bankLines124.take 50 = ((ClmV4.bankSegChunk49.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank24_p9 :
    ClmV5.bankLines124.drop 50 = (ClmV4.bankSegChunk49.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem bankGroup24_eq :
    ClmV5.bankLines120 ++ ClmV5.bankLines121 ++ ClmV5.bankLines122 ++ ClmV5.bankLines123 ++ ClmV5.bankLines124 =
    ClmV4.bankSegChunk48.map fmtStr ++ ClmV4.bankSegChunk49.map fmtStr :=
  glue500 bank24_p0 bank24_p1 bank24_p2 bank24_p3 bank24_p4 bank24_p5 bank24_p6 bank24_p7 bank24_p8 bank24_p9

theorem bankGroup24_bd0 : allBounded ClmV4.bankSegChunk48 = true := rfl
theorem bankGroup24_bd1 : allBounded ClmV4.bankSegChunk49 = true := rfl

end UL.Proof_clm_d_main.V4V5
