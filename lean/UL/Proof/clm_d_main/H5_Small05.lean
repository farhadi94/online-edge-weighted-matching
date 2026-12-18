import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem small05_p0 :
    ClmV5.smallLines25.take 50 = (ClmV4.smallSegChunk10.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small05_p1 :
    ClmV5.smallLines25.drop 50 = ((ClmV4.smallSegChunk10.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small05_p2 :
    ClmV5.smallLines26.take 50 = ((ClmV4.smallSegChunk10.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small05_p3 :
    ClmV5.smallLines26.drop 50 = ((ClmV4.smallSegChunk10.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small05_p4 :
    ClmV5.smallLines27.take 50 = (ClmV4.smallSegChunk10.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small05_p5 :
    ClmV5.smallLines27.drop 50 = (ClmV4.smallSegChunk11.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small05_p6 :
    ClmV5.smallLines28.take 50 = ((ClmV4.smallSegChunk11.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small05_p7 :
    ClmV5.smallLines28.drop 50 = ((ClmV4.smallSegChunk11.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small05_p8 :
    ClmV5.smallLines29.take 50 = ((ClmV4.smallSegChunk11.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small05_p9 :
    ClmV5.smallLines29.drop 50 = (ClmV4.smallSegChunk11.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem smallGroup05_eq :
    ClmV5.smallLines25 ++ ClmV5.smallLines26 ++ ClmV5.smallLines27 ++ ClmV5.smallLines28 ++ ClmV5.smallLines29 =
    ClmV4.smallSegChunk10.map fmtStr ++ ClmV4.smallSegChunk11.map fmtStr :=
  glue500 small05_p0 small05_p1 small05_p2 small05_p3 small05_p4 small05_p5 small05_p6 small05_p7 small05_p8 small05_p9

theorem smallGroup05_bd0 : allBounded ClmV4.smallSegChunk10 = true := rfl
theorem smallGroup05_bd1 : allBounded ClmV4.smallSegChunk11 = true := rfl

end UL.Proof_clm_d_main.V4V5
