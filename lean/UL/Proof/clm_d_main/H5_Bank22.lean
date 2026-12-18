import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem bank22_p0 :
    ClmV5.bankLines110.take 50 = (ClmV4.bankSegChunk44.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank22_p1 :
    ClmV5.bankLines110.drop 50 = ((ClmV4.bankSegChunk44.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank22_p2 :
    ClmV5.bankLines111.take 50 = ((ClmV4.bankSegChunk44.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank22_p3 :
    ClmV5.bankLines111.drop 50 = ((ClmV4.bankSegChunk44.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank22_p4 :
    ClmV5.bankLines112.take 50 = (ClmV4.bankSegChunk44.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank22_p5 :
    ClmV5.bankLines112.drop 50 = (ClmV4.bankSegChunk45.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank22_p6 :
    ClmV5.bankLines113.take 50 = ((ClmV4.bankSegChunk45.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank22_p7 :
    ClmV5.bankLines113.drop 50 = ((ClmV4.bankSegChunk45.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank22_p8 :
    ClmV5.bankLines114.take 50 = ((ClmV4.bankSegChunk45.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank22_p9 :
    ClmV5.bankLines114.drop 50 = (ClmV4.bankSegChunk45.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem bankGroup22_eq :
    ClmV5.bankLines110 ++ ClmV5.bankLines111 ++ ClmV5.bankLines112 ++ ClmV5.bankLines113 ++ ClmV5.bankLines114 =
    ClmV4.bankSegChunk44.map fmtStr ++ ClmV4.bankSegChunk45.map fmtStr :=
  glue500 bank22_p0 bank22_p1 bank22_p2 bank22_p3 bank22_p4 bank22_p5 bank22_p6 bank22_p7 bank22_p8 bank22_p9

theorem bankGroup22_bd0 : allBounded ClmV4.bankSegChunk44 = true := rfl
theorem bankGroup22_bd1 : allBounded ClmV4.bankSegChunk45 = true := rfl

end UL.Proof_clm_d_main.V4V5
