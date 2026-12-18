import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem small09_p0 :
    ClmV5.smallLines45.take 50 = (ClmV4.smallSegChunk18.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small09_p1 :
    ClmV5.smallLines45.drop 50 = ((ClmV4.smallSegChunk18.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small09_p2 :
    ClmV5.smallLines46.take 50 = ((ClmV4.smallSegChunk18.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small09_p3 :
    ClmV5.smallLines46.drop 50 = ((ClmV4.smallSegChunk18.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small09_p4 :
    ClmV5.smallLines47.take 50 = (ClmV4.smallSegChunk18.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small09_p5 :
    ClmV5.smallLines47.drop 50 = (ClmV4.smallSegChunk19.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small09_p6 :
    ClmV5.smallLines48.take 50 = ((ClmV4.smallSegChunk19.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small09_p7 :
    ClmV5.smallLines48.drop 50 = ((ClmV4.smallSegChunk19.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small09_p8 :
    ClmV5.smallLines49.take 50 = ((ClmV4.smallSegChunk19.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small09_p9 :
    ClmV5.smallLines49.drop 50 = (ClmV4.smallSegChunk19.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem smallGroup09_eq :
    ClmV5.smallLines45 ++ ClmV5.smallLines46 ++ ClmV5.smallLines47 ++ ClmV5.smallLines48 ++ ClmV5.smallLines49 =
    ClmV4.smallSegChunk18.map fmtStr ++ ClmV4.smallSegChunk19.map fmtStr :=
  glue500 small09_p0 small09_p1 small09_p2 small09_p3 small09_p4 small09_p5 small09_p6 small09_p7 small09_p8 small09_p9

theorem smallGroup09_bd0 : allBounded ClmV4.smallSegChunk18 = true := rfl
theorem smallGroup09_bd1 : allBounded ClmV4.smallSegChunk19 = true := rfl

end UL.Proof_clm_d_main.V4V5
