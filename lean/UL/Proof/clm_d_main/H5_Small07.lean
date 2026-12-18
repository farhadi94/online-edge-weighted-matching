import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem small07_p0 :
    ClmV5.smallLines35.take 50 = (ClmV4.smallSegChunk14.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small07_p1 :
    ClmV5.smallLines35.drop 50 = ((ClmV4.smallSegChunk14.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small07_p2 :
    ClmV5.smallLines36.take 50 = ((ClmV4.smallSegChunk14.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small07_p3 :
    ClmV5.smallLines36.drop 50 = ((ClmV4.smallSegChunk14.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small07_p4 :
    ClmV5.smallLines37.take 50 = (ClmV4.smallSegChunk14.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small07_p5 :
    ClmV5.smallLines37.drop 50 = (ClmV4.smallSegChunk15.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small07_p6 :
    ClmV5.smallLines38.take 50 = ((ClmV4.smallSegChunk15.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small07_p7 :
    ClmV5.smallLines38.drop 50 = ((ClmV4.smallSegChunk15.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small07_p8 :
    ClmV5.smallLines39.take 50 = ((ClmV4.smallSegChunk15.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small07_p9 :
    ClmV5.smallLines39.drop 50 = (ClmV4.smallSegChunk15.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem smallGroup07_eq :
    ClmV5.smallLines35 ++ ClmV5.smallLines36 ++ ClmV5.smallLines37 ++ ClmV5.smallLines38 ++ ClmV5.smallLines39 =
    ClmV4.smallSegChunk14.map fmtStr ++ ClmV4.smallSegChunk15.map fmtStr :=
  glue500 small07_p0 small07_p1 small07_p2 small07_p3 small07_p4 small07_p5 small07_p6 small07_p7 small07_p8 small07_p9

theorem smallGroup07_bd0 : allBounded ClmV4.smallSegChunk14 = true := rfl
theorem smallGroup07_bd1 : allBounded ClmV4.smallSegChunk15 = true := rfl

end UL.Proof_clm_d_main.V4V5
