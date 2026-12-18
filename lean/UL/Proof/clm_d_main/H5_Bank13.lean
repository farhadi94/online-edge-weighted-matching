import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem bank13_p0 :
    ClmV5.bankLines65.take 50 = (ClmV4.bankSegChunk26.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank13_p1 :
    ClmV5.bankLines65.drop 50 = ((ClmV4.bankSegChunk26.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank13_p2 :
    ClmV5.bankLines66.take 50 = ((ClmV4.bankSegChunk26.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank13_p3 :
    ClmV5.bankLines66.drop 50 = ((ClmV4.bankSegChunk26.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank13_p4 :
    ClmV5.bankLines67.take 50 = (ClmV4.bankSegChunk26.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank13_p5 :
    ClmV5.bankLines67.drop 50 = (ClmV4.bankSegChunk27.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank13_p6 :
    ClmV5.bankLines68.take 50 = ((ClmV4.bankSegChunk27.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank13_p7 :
    ClmV5.bankLines68.drop 50 = ((ClmV4.bankSegChunk27.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank13_p8 :
    ClmV5.bankLines69.take 50 = ((ClmV4.bankSegChunk27.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank13_p9 :
    ClmV5.bankLines69.drop 50 = (ClmV4.bankSegChunk27.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem bankGroup13_eq :
    ClmV5.bankLines65 ++ ClmV5.bankLines66 ++ ClmV5.bankLines67 ++ ClmV5.bankLines68 ++ ClmV5.bankLines69 =
    ClmV4.bankSegChunk26.map fmtStr ++ ClmV4.bankSegChunk27.map fmtStr :=
  glue500 bank13_p0 bank13_p1 bank13_p2 bank13_p3 bank13_p4 bank13_p5 bank13_p6 bank13_p7 bank13_p8 bank13_p9

theorem bankGroup13_bd0 : allBounded ClmV4.bankSegChunk26 = true := rfl
theorem bankGroup13_bd1 : allBounded ClmV4.bankSegChunk27 = true := rfl

end UL.Proof_clm_d_main.V4V5
