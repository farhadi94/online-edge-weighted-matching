import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem bank23_p0 :
    ClmV5.bankLines115.take 50 = (ClmV4.bankSegChunk46.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank23_p1 :
    ClmV5.bankLines115.drop 50 = ((ClmV4.bankSegChunk46.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank23_p2 :
    ClmV5.bankLines116.take 50 = ((ClmV4.bankSegChunk46.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank23_p3 :
    ClmV5.bankLines116.drop 50 = ((ClmV4.bankSegChunk46.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank23_p4 :
    ClmV5.bankLines117.take 50 = (ClmV4.bankSegChunk46.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank23_p5 :
    ClmV5.bankLines117.drop 50 = (ClmV4.bankSegChunk47.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank23_p6 :
    ClmV5.bankLines118.take 50 = ((ClmV4.bankSegChunk47.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank23_p7 :
    ClmV5.bankLines118.drop 50 = ((ClmV4.bankSegChunk47.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank23_p8 :
    ClmV5.bankLines119.take 50 = ((ClmV4.bankSegChunk47.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank23_p9 :
    ClmV5.bankLines119.drop 50 = (ClmV4.bankSegChunk47.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem bankGroup23_eq :
    ClmV5.bankLines115 ++ ClmV5.bankLines116 ++ ClmV5.bankLines117 ++ ClmV5.bankLines118 ++ ClmV5.bankLines119 =
    ClmV4.bankSegChunk46.map fmtStr ++ ClmV4.bankSegChunk47.map fmtStr :=
  glue500 bank23_p0 bank23_p1 bank23_p2 bank23_p3 bank23_p4 bank23_p5 bank23_p6 bank23_p7 bank23_p8 bank23_p9

theorem bankGroup23_bd0 : allBounded ClmV4.bankSegChunk46 = true := rfl
theorem bankGroup23_bd1 : allBounded ClmV4.bankSegChunk47 = true := rfl

end UL.Proof_clm_d_main.V4V5
