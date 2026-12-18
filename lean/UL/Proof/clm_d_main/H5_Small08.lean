import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem small08_p0 :
    ClmV5.smallLines40.take 50 = (ClmV4.smallSegChunk16.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small08_p1 :
    ClmV5.smallLines40.drop 50 = ((ClmV4.smallSegChunk16.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small08_p2 :
    ClmV5.smallLines41.take 50 = ((ClmV4.smallSegChunk16.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small08_p3 :
    ClmV5.smallLines41.drop 50 = ((ClmV4.smallSegChunk16.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small08_p4 :
    ClmV5.smallLines42.take 50 = (ClmV4.smallSegChunk16.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small08_p5 :
    ClmV5.smallLines42.drop 50 = (ClmV4.smallSegChunk17.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small08_p6 :
    ClmV5.smallLines43.take 50 = ((ClmV4.smallSegChunk17.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small08_p7 :
    ClmV5.smallLines43.drop 50 = ((ClmV4.smallSegChunk17.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small08_p8 :
    ClmV5.smallLines44.take 50 = ((ClmV4.smallSegChunk17.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small08_p9 :
    ClmV5.smallLines44.drop 50 = (ClmV4.smallSegChunk17.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem smallGroup08_eq :
    ClmV5.smallLines40 ++ ClmV5.smallLines41 ++ ClmV5.smallLines42 ++ ClmV5.smallLines43 ++ ClmV5.smallLines44 =
    ClmV4.smallSegChunk16.map fmtStr ++ ClmV4.smallSegChunk17.map fmtStr :=
  glue500 small08_p0 small08_p1 small08_p2 small08_p3 small08_p4 small08_p5 small08_p6 small08_p7 small08_p8 small08_p9

theorem smallGroup08_bd0 : allBounded ClmV4.smallSegChunk16 = true := rfl
theorem smallGroup08_bd1 : allBounded ClmV4.smallSegChunk17 = true := rfl

end UL.Proof_clm_d_main.V4V5
