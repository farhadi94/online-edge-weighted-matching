import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem bank20_p0 :
    ClmV5.bankLines100.take 50 = (ClmV4.bankSegChunk40.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank20_p1 :
    ClmV5.bankLines100.drop 50 = ((ClmV4.bankSegChunk40.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank20_p2 :
    ClmV5.bankLines101.take 50 = ((ClmV4.bankSegChunk40.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank20_p3 :
    ClmV5.bankLines101.drop 50 = ((ClmV4.bankSegChunk40.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank20_p4 :
    ClmV5.bankLines102.take 50 = (ClmV4.bankSegChunk40.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank20_p5 :
    ClmV5.bankLines102.drop 50 = (ClmV4.bankSegChunk41.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank20_p6 :
    ClmV5.bankLines103.take 50 = ((ClmV4.bankSegChunk41.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank20_p7 :
    ClmV5.bankLines103.drop 50 = ((ClmV4.bankSegChunk41.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank20_p8 :
    ClmV5.bankLines104.take 50 = ((ClmV4.bankSegChunk41.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank20_p9 :
    ClmV5.bankLines104.drop 50 = (ClmV4.bankSegChunk41.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem bankGroup20_eq :
    ClmV5.bankLines100 ++ ClmV5.bankLines101 ++ ClmV5.bankLines102 ++ ClmV5.bankLines103 ++ ClmV5.bankLines104 =
    ClmV4.bankSegChunk40.map fmtStr ++ ClmV4.bankSegChunk41.map fmtStr :=
  glue500 bank20_p0 bank20_p1 bank20_p2 bank20_p3 bank20_p4 bank20_p5 bank20_p6 bank20_p7 bank20_p8 bank20_p9

theorem bankGroup20_bd0 : allBounded ClmV4.bankSegChunk40 = true := rfl
theorem bankGroup20_bd1 : allBounded ClmV4.bankSegChunk41 = true := rfl

end UL.Proof_clm_d_main.V4V5
