import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem small06_p0 :
    ClmV5.smallLines30.take 50 = (ClmV4.smallSegChunk12.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small06_p1 :
    ClmV5.smallLines30.drop 50 = ((ClmV4.smallSegChunk12.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small06_p2 :
    ClmV5.smallLines31.take 50 = ((ClmV4.smallSegChunk12.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small06_p3 :
    ClmV5.smallLines31.drop 50 = ((ClmV4.smallSegChunk12.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small06_p4 :
    ClmV5.smallLines32.take 50 = (ClmV4.smallSegChunk12.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small06_p5 :
    ClmV5.smallLines32.drop 50 = (ClmV4.smallSegChunk13.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small06_p6 :
    ClmV5.smallLines33.take 50 = ((ClmV4.smallSegChunk13.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small06_p7 :
    ClmV5.smallLines33.drop 50 = ((ClmV4.smallSegChunk13.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small06_p8 :
    ClmV5.smallLines34.take 50 = ((ClmV4.smallSegChunk13.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem small06_p9 :
    ClmV5.smallLines34.drop 50 = (ClmV4.smallSegChunk13.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem smallGroup06_eq :
    ClmV5.smallLines30 ++ ClmV5.smallLines31 ++ ClmV5.smallLines32 ++ ClmV5.smallLines33 ++ ClmV5.smallLines34 =
    ClmV4.smallSegChunk12.map fmtStr ++ ClmV4.smallSegChunk13.map fmtStr :=
  glue500 small06_p0 small06_p1 small06_p2 small06_p3 small06_p4 small06_p5 small06_p6 small06_p7 small06_p8 small06_p9

theorem smallGroup06_bd0 : allBounded ClmV4.smallSegChunk12 = true := rfl
theorem smallGroup06_bd1 : allBounded ClmV4.smallSegChunk13 = true := rfl

end UL.Proof_clm_d_main.V4V5
