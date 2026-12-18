import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem small03_p0 :
    ClmV5.smallLines15.take 50 = (ClmV4.smallSegChunk06.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small03_p1 :
    ClmV5.smallLines15.drop 50 = ((ClmV4.smallSegChunk06.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small03_p2 :
    ClmV5.smallLines16.take 50 = ((ClmV4.smallSegChunk06.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small03_p3 :
    ClmV5.smallLines16.drop 50 = ((ClmV4.smallSegChunk06.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small03_p4 :
    ClmV5.smallLines17.take 50 = (ClmV4.smallSegChunk06.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small03_p5 :
    ClmV5.smallLines17.drop 50 = (ClmV4.smallSegChunk07.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small03_p6 :
    ClmV5.smallLines18.take 50 = ((ClmV4.smallSegChunk07.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small03_p7 :
    ClmV5.smallLines18.drop 50 = ((ClmV4.smallSegChunk07.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small03_p8 :
    ClmV5.smallLines19.take 50 = ((ClmV4.smallSegChunk07.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small03_p9 :
    ClmV5.smallLines19.drop 50 = (ClmV4.smallSegChunk07.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem smallGroup03_eq :
    ClmV5.smallLines15 ++ ClmV5.smallLines16 ++ ClmV5.smallLines17 ++ ClmV5.smallLines18 ++ ClmV5.smallLines19 =
    ClmV4.smallSegChunk06.map fmtStr ++ ClmV4.smallSegChunk07.map fmtStr :=
  glue500 small03_p0 small03_p1 small03_p2 small03_p3 small03_p4 small03_p5 small03_p6 small03_p7 small03_p8 small03_p9

theorem smallGroup03_bd0 : allBounded ClmV4.smallSegChunk06 = true := rfl
theorem smallGroup03_bd1 : allBounded ClmV4.smallSegChunk07 = true := rfl

end UL.Proof_clm_d_main.V4V5
