import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem small01_p0 :
    ClmV5.smallLines5.take 50 = (ClmV4.smallSegChunk02.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small01_p1 :
    ClmV5.smallLines5.drop 50 = ((ClmV4.smallSegChunk02.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small01_p2 :
    ClmV5.smallLines6.take 50 = ((ClmV4.smallSegChunk02.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small01_p3 :
    ClmV5.smallLines6.drop 50 = ((ClmV4.smallSegChunk02.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small01_p4 :
    ClmV5.smallLines7.take 50 = (ClmV4.smallSegChunk02.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small01_p5 :
    ClmV5.smallLines7.drop 50 = (ClmV4.smallSegChunk03.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small01_p6 :
    ClmV5.smallLines8.take 50 = ((ClmV4.smallSegChunk03.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small01_p7 :
    ClmV5.smallLines8.drop 50 = ((ClmV4.smallSegChunk03.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small01_p8 :
    ClmV5.smallLines9.take 50 = ((ClmV4.smallSegChunk03.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small01_p9 :
    ClmV5.smallLines9.drop 50 = (ClmV4.smallSegChunk03.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem smallGroup01_eq :
    ClmV5.smallLines5 ++ ClmV5.smallLines6 ++ ClmV5.smallLines7 ++ ClmV5.smallLines8 ++ ClmV5.smallLines9 =
    ClmV4.smallSegChunk02.map fmtStr ++ ClmV4.smallSegChunk03.map fmtStr :=
  glue500 small01_p0 small01_p1 small01_p2 small01_p3 small01_p4 small01_p5 small01_p6 small01_p7 small01_p8 small01_p9

theorem smallGroup01_bd0 : allBounded ClmV4.smallSegChunk02 = true := rfl
theorem smallGroup01_bd1 : allBounded ClmV4.smallSegChunk03 = true := rfl

end UL.Proof_clm_d_main.V4V5
