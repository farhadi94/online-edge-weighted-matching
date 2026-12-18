import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem bank05_p0 :
    ClmV5.bankLines25.take 50 = (ClmV4.bankSegChunk10.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank05_p1 :
    ClmV5.bankLines25.drop 50 = ((ClmV4.bankSegChunk10.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank05_p2 :
    ClmV5.bankLines26.take 50 = ((ClmV4.bankSegChunk10.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank05_p3 :
    ClmV5.bankLines26.drop 50 = ((ClmV4.bankSegChunk10.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank05_p4 :
    ClmV5.bankLines27.take 50 = (ClmV4.bankSegChunk10.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank05_p5 :
    ClmV5.bankLines27.drop 50 = (ClmV4.bankSegChunk11.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank05_p6 :
    ClmV5.bankLines28.take 50 = ((ClmV4.bankSegChunk11.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank05_p7 :
    ClmV5.bankLines28.drop 50 = ((ClmV4.bankSegChunk11.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank05_p8 :
    ClmV5.bankLines29.take 50 = ((ClmV4.bankSegChunk11.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank05_p9 :
    ClmV5.bankLines29.drop 50 = (ClmV4.bankSegChunk11.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem bankGroup05_eq :
    ClmV5.bankLines25 ++ ClmV5.bankLines26 ++ ClmV5.bankLines27 ++ ClmV5.bankLines28 ++ ClmV5.bankLines29 =
    ClmV4.bankSegChunk10.map fmtStr ++ ClmV4.bankSegChunk11.map fmtStr :=
  glue500 bank05_p0 bank05_p1 bank05_p2 bank05_p3 bank05_p4 bank05_p5 bank05_p6 bank05_p7 bank05_p8 bank05_p9

theorem bankGroup05_bd0 : allBounded ClmV4.bankSegChunk10 = true := rfl
theorem bankGroup05_bd1 : allBounded ClmV4.bankSegChunk11 = true := rfl

end UL.Proof_clm_d_main.V4V5
