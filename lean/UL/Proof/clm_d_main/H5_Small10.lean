import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem small10_p0 :
    ClmV5.smallLines50.take 50 = (ClmV4.smallSegChunk20.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small10_p1 :
    ClmV5.smallLines50.drop 50 = ((ClmV4.smallSegChunk20.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small10_p2 :
    ClmV5.smallLines51.take 50 = ((ClmV4.smallSegChunk20.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small10_p3 :
    ClmV5.smallLines51.drop 50 = ((ClmV4.smallSegChunk20.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small10_p4 :
    ClmV5.smallLines52.take 50 = (ClmV4.smallSegChunk20.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small10_p5 :
    ClmV5.smallLines52.drop 50 = (ClmV4.smallSegChunk21.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small10_p6 :
    ClmV5.smallLines53.take 50 = ((ClmV4.smallSegChunk21.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small10_p7 :
    ClmV5.smallLines53.drop 50 = ((ClmV4.smallSegChunk21.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small10_p8 :
    ClmV5.smallLines54.take 50 = ((ClmV4.smallSegChunk21.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small10_p9 :
    ClmV5.smallLines54.drop 50 = (ClmV4.smallSegChunk21.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem smallGroup10_eq :
    ClmV5.smallLines50 ++ ClmV5.smallLines51 ++ ClmV5.smallLines52 ++ ClmV5.smallLines53 ++ ClmV5.smallLines54 =
    ClmV4.smallSegChunk20.map fmtStr ++ ClmV4.smallSegChunk21.map fmtStr :=
  glue500 small10_p0 small10_p1 small10_p2 small10_p3 small10_p4 small10_p5 small10_p6 small10_p7 small10_p8 small10_p9

theorem smallGroup10_bd0 : allBounded ClmV4.smallSegChunk20 = true := rfl
theorem smallGroup10_bd1 : allBounded ClmV4.smallSegChunk21 = true := rfl

end UL.Proof_clm_d_main.V4V5
