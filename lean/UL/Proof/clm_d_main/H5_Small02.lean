import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem small02_p0 :
    ClmV5.smallLines10.take 50 = (ClmV4.smallSegChunk04.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small02_p1 :
    ClmV5.smallLines10.drop 50 = ((ClmV4.smallSegChunk04.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small02_p2 :
    ClmV5.smallLines11.take 50 = ((ClmV4.smallSegChunk04.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small02_p3 :
    ClmV5.smallLines11.drop 50 = ((ClmV4.smallSegChunk04.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small02_p4 :
    ClmV5.smallLines12.take 50 = (ClmV4.smallSegChunk04.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small02_p5 :
    ClmV5.smallLines12.drop 50 = (ClmV4.smallSegChunk05.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small02_p6 :
    ClmV5.smallLines13.take 50 = ((ClmV4.smallSegChunk05.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small02_p7 :
    ClmV5.smallLines13.drop 50 = ((ClmV4.smallSegChunk05.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small02_p8 :
    ClmV5.smallLines14.take 50 = ((ClmV4.smallSegChunk05.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small02_p9 :
    ClmV5.smallLines14.drop 50 = (ClmV4.smallSegChunk05.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem smallGroup02_eq :
    ClmV5.smallLines10 ++ ClmV5.smallLines11 ++ ClmV5.smallLines12 ++ ClmV5.smallLines13 ++ ClmV5.smallLines14 =
    ClmV4.smallSegChunk04.map fmtStr ++ ClmV4.smallSegChunk05.map fmtStr :=
  glue500 small02_p0 small02_p1 small02_p2 small02_p3 small02_p4 small02_p5 small02_p6 small02_p7 small02_p8 small02_p9

theorem smallGroup02_bd0 : allBounded ClmV4.smallSegChunk04 = true := rfl
theorem smallGroup02_bd1 : allBounded ClmV4.smallSegChunk05 = true := rfl

end UL.Proof_clm_d_main.V4V5
