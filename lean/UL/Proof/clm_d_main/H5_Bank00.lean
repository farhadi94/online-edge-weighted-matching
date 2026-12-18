import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem bank00_p0 :
    ClmV5.bankLines0.take 50 = (ClmV4.bankSegChunk00.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank00_p1 :
    ClmV5.bankLines0.drop 50 = ((ClmV4.bankSegChunk00.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank00_p2 :
    ClmV5.bankLines1.take 50 = ((ClmV4.bankSegChunk00.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank00_p3 :
    ClmV5.bankLines1.drop 50 = ((ClmV4.bankSegChunk00.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank00_p4 :
    ClmV5.bankLines2.take 50 = (ClmV4.bankSegChunk00.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank00_p5 :
    ClmV5.bankLines2.drop 50 = (ClmV4.bankSegChunk01.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank00_p6 :
    ClmV5.bankLines3.take 50 = ((ClmV4.bankSegChunk01.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank00_p7 :
    ClmV5.bankLines3.drop 50 = ((ClmV4.bankSegChunk01.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank00_p8 :
    ClmV5.bankLines4.take 50 = ((ClmV4.bankSegChunk01.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank00_p9 :
    ClmV5.bankLines4.drop 50 = (ClmV4.bankSegChunk01.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem bankGroup00_eq :
    ClmV5.bankLines0 ++ ClmV5.bankLines1 ++ ClmV5.bankLines2 ++
      ClmV5.bankLines3 ++ ClmV5.bankLines4 =
    ClmV4.bankSegChunk00.map fmtStr ++ ClmV4.bankSegChunk01.map fmtStr :=
  glue500 bank00_p0 bank00_p1 bank00_p2 bank00_p3 bank00_p4
    bank00_p5 bank00_p6 bank00_p7 bank00_p8 bank00_p9

theorem bankGroup00_bd0 : allBounded ClmV4.bankSegChunk00 = true := rfl
theorem bankGroup00_bd1 : allBounded ClmV4.bankSegChunk01 = true := rfl

end UL.Proof_clm_d_main.V4V5
