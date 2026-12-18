import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem small00_p0 :
    ClmV5.smallLines0.take 50 = (ClmV4.smallSegChunk00.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small00_p1 :
    ClmV5.smallLines0.drop 50 = ((ClmV4.smallSegChunk00.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small00_p2 :
    ClmV5.smallLines1.take 50 = ((ClmV4.smallSegChunk00.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small00_p3 :
    ClmV5.smallLines1.drop 50 = ((ClmV4.smallSegChunk00.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small00_p4 :
    ClmV5.smallLines2.take 50 = (ClmV4.smallSegChunk00.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small00_p5 :
    ClmV5.smallLines2.drop 50 = (ClmV4.smallSegChunk01.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small00_p6 :
    ClmV5.smallLines3.take 50 = ((ClmV4.smallSegChunk01.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small00_p7 :
    ClmV5.smallLines3.drop 50 = ((ClmV4.smallSegChunk01.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small00_p8 :
    ClmV5.smallLines4.take 50 = ((ClmV4.smallSegChunk01.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small00_p9 :
    ClmV5.smallLines4.drop 50 = (ClmV4.smallSegChunk01.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem smallGroup00_eq :
    ClmV5.smallLines0 ++ ClmV5.smallLines1 ++ ClmV5.smallLines2 ++ ClmV5.smallLines3 ++ ClmV5.smallLines4 =
    ClmV4.smallSegChunk00.map fmtStr ++ ClmV4.smallSegChunk01.map fmtStr :=
  glue500 small00_p0 small00_p1 small00_p2 small00_p3 small00_p4 small00_p5 small00_p6 small00_p7 small00_p8 small00_p9

theorem smallGroup00_bd0 : allBounded ClmV4.smallSegChunk00 = true := rfl
theorem smallGroup00_bd1 : allBounded ClmV4.smallSegChunk01 = true := rfl

end UL.Proof_clm_d_main.V4V5
