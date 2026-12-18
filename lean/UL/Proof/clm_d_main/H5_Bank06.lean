import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem bank06_p0 :
    ClmV5.bankLines30.take 50 = (ClmV4.bankSegChunk12.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank06_p1 :
    ClmV5.bankLines30.drop 50 = ((ClmV4.bankSegChunk12.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank06_p2 :
    ClmV5.bankLines31.take 50 = ((ClmV4.bankSegChunk12.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank06_p3 :
    ClmV5.bankLines31.drop 50 = ((ClmV4.bankSegChunk12.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank06_p4 :
    ClmV5.bankLines32.take 50 = (ClmV4.bankSegChunk12.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank06_p5 :
    ClmV5.bankLines32.drop 50 = (ClmV4.bankSegChunk13.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank06_p6 :
    ClmV5.bankLines33.take 50 = ((ClmV4.bankSegChunk13.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank06_p7 :
    ClmV5.bankLines33.drop 50 = ((ClmV4.bankSegChunk13.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank06_p8 :
    ClmV5.bankLines34.take 50 = ((ClmV4.bankSegChunk13.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank06_p9 :
    ClmV5.bankLines34.drop 50 = (ClmV4.bankSegChunk13.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem bankGroup06_eq :
    ClmV5.bankLines30 ++ ClmV5.bankLines31 ++ ClmV5.bankLines32 ++ ClmV5.bankLines33 ++ ClmV5.bankLines34 =
    ClmV4.bankSegChunk12.map fmtStr ++ ClmV4.bankSegChunk13.map fmtStr :=
  glue500 bank06_p0 bank06_p1 bank06_p2 bank06_p3 bank06_p4 bank06_p5 bank06_p6 bank06_p7 bank06_p8 bank06_p9

theorem bankGroup06_bd0 : allBounded ClmV4.bankSegChunk12 = true := rfl
theorem bankGroup06_bd1 : allBounded ClmV4.bankSegChunk13 = true := rfl

end UL.Proof_clm_d_main.V4V5
