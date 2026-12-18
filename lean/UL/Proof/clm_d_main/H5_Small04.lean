import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem small04_p0 :
    ClmV5.smallLines20.take 50 = (ClmV4.smallSegChunk08.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small04_p1 :
    ClmV5.smallLines20.drop 50 = ((ClmV4.smallSegChunk08.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small04_p2 :
    ClmV5.smallLines21.take 50 = ((ClmV4.smallSegChunk08.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small04_p3 :
    ClmV5.smallLines21.drop 50 = ((ClmV4.smallSegChunk08.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small04_p4 :
    ClmV5.smallLines22.take 50 = (ClmV4.smallSegChunk08.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small04_p5 :
    ClmV5.smallLines22.drop 50 = (ClmV4.smallSegChunk09.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small04_p6 :
    ClmV5.smallLines23.take 50 = ((ClmV4.smallSegChunk09.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small04_p7 :
    ClmV5.smallLines23.drop 50 = ((ClmV4.smallSegChunk09.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small04_p8 :
    ClmV5.smallLines24.take 50 = ((ClmV4.smallSegChunk09.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small04_p9 :
    ClmV5.smallLines24.drop 50 = (ClmV4.smallSegChunk09.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem smallGroup04_eq :
    ClmV5.smallLines20 ++ ClmV5.smallLines21 ++ ClmV5.smallLines22 ++ ClmV5.smallLines23 ++ ClmV5.smallLines24 =
    ClmV4.smallSegChunk08.map fmtStr ++ ClmV4.smallSegChunk09.map fmtStr :=
  glue500 small04_p0 small04_p1 small04_p2 small04_p3 small04_p4 small04_p5 small04_p6 small04_p7 small04_p8 small04_p9

theorem smallGroup04_bd0 : allBounded ClmV4.smallSegChunk08 = true := rfl
theorem smallGroup04_bd1 : allBounded ClmV4.smallSegChunk09 = true := rfl

end UL.Proof_clm_d_main.V4V5
