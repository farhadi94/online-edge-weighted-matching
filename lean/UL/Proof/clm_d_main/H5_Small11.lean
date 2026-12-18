import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem small11_p0 :
    ClmV5.smallLines55.take 50 = (ClmV4.smallSegChunk22.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small11_p1 :
    ClmV5.smallLines55.drop 50 = ((ClmV4.smallSegChunk22.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small11_p2 :
    ClmV5.smallLines56.take 50 = ((ClmV4.smallSegChunk22.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small11_p3 :
    ClmV5.smallLines56.drop 50 = ((ClmV4.smallSegChunk22.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small11_p4 :
    ClmV5.smallLines57.take 50 = (ClmV4.smallSegChunk22.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small11_p5 :
    ClmV5.smallLines57.drop 50 = (ClmV4.smallSegChunk23.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small11_p6 :
    ClmV5.smallLines58.take 50 = ((ClmV4.smallSegChunk23.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small11_p7 :
    ClmV5.smallLines58.drop 50 = ((ClmV4.smallSegChunk23.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small11_p8 :
    ClmV5.smallLines59.take 50 = ((ClmV4.smallSegChunk23.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small11_p9 :
    ClmV5.smallLines59.drop 50 = (ClmV4.smallSegChunk23.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem smallGroup11_eq :
    ClmV5.smallLines55 ++ ClmV5.smallLines56 ++ ClmV5.smallLines57 ++ ClmV5.smallLines58 ++ ClmV5.smallLines59 =
    ClmV4.smallSegChunk22.map fmtStr ++ ClmV4.smallSegChunk23.map fmtStr :=
  glue500 small11_p0 small11_p1 small11_p2 small11_p3 small11_p4 small11_p5 small11_p6 small11_p7 small11_p8 small11_p9

theorem smallGroup11_bd0 : allBounded ClmV4.smallSegChunk22 = true := rfl
theorem smallGroup11_bd1 : allBounded ClmV4.smallSegChunk23 = true := rfl

end UL.Proof_clm_d_main.V4V5
