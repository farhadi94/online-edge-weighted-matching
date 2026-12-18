import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem bank08_p0 :
    ClmV5.bankLines40.take 50 = (ClmV4.bankSegChunk16.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank08_p1 :
    ClmV5.bankLines40.drop 50 = ((ClmV4.bankSegChunk16.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank08_p2 :
    ClmV5.bankLines41.take 50 = ((ClmV4.bankSegChunk16.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank08_p3 :
    ClmV5.bankLines41.drop 50 = ((ClmV4.bankSegChunk16.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank08_p4 :
    ClmV5.bankLines42.take 50 = (ClmV4.bankSegChunk16.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank08_p5 :
    ClmV5.bankLines42.drop 50 = (ClmV4.bankSegChunk17.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank08_p6 :
    ClmV5.bankLines43.take 50 = ((ClmV4.bankSegChunk17.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank08_p7 :
    ClmV5.bankLines43.drop 50 = ((ClmV4.bankSegChunk17.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank08_p8 :
    ClmV5.bankLines44.take 50 = ((ClmV4.bankSegChunk17.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank08_p9 :
    ClmV5.bankLines44.drop 50 = (ClmV4.bankSegChunk17.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem bankGroup08_eq :
    ClmV5.bankLines40 ++ ClmV5.bankLines41 ++ ClmV5.bankLines42 ++ ClmV5.bankLines43 ++ ClmV5.bankLines44 =
    ClmV4.bankSegChunk16.map fmtStr ++ ClmV4.bankSegChunk17.map fmtStr :=
  glue500 bank08_p0 bank08_p1 bank08_p2 bank08_p3 bank08_p4 bank08_p5 bank08_p6 bank08_p7 bank08_p8 bank08_p9

theorem bankGroup08_bd0 : allBounded ClmV4.bankSegChunk16 = true := rfl
theorem bankGroup08_bd1 : allBounded ClmV4.bankSegChunk17 = true := rfl

end UL.Proof_clm_d_main.V4V5
