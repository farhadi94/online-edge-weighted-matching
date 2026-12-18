import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem bank21_p0 :
    ClmV5.bankLines105.take 50 = (ClmV4.bankSegChunk42.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank21_p1 :
    ClmV5.bankLines105.drop 50 = ((ClmV4.bankSegChunk42.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank21_p2 :
    ClmV5.bankLines106.take 50 = ((ClmV4.bankSegChunk42.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank21_p3 :
    ClmV5.bankLines106.drop 50 = ((ClmV4.bankSegChunk42.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank21_p4 :
    ClmV5.bankLines107.take 50 = (ClmV4.bankSegChunk42.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank21_p5 :
    ClmV5.bankLines107.drop 50 = (ClmV4.bankSegChunk43.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank21_p6 :
    ClmV5.bankLines108.take 50 = ((ClmV4.bankSegChunk43.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank21_p7 :
    ClmV5.bankLines108.drop 50 = ((ClmV4.bankSegChunk43.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank21_p8 :
    ClmV5.bankLines109.take 50 = ((ClmV4.bankSegChunk43.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank21_p9 :
    ClmV5.bankLines109.drop 50 = (ClmV4.bankSegChunk43.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem bankGroup21_eq :
    ClmV5.bankLines105 ++ ClmV5.bankLines106 ++ ClmV5.bankLines107 ++ ClmV5.bankLines108 ++ ClmV5.bankLines109 =
    ClmV4.bankSegChunk42.map fmtStr ++ ClmV4.bankSegChunk43.map fmtStr :=
  glue500 bank21_p0 bank21_p1 bank21_p2 bank21_p3 bank21_p4 bank21_p5 bank21_p6 bank21_p7 bank21_p8 bank21_p9

theorem bankGroup21_bd0 : allBounded ClmV4.bankSegChunk42 = true := rfl
theorem bankGroup21_bd1 : allBounded ClmV4.bankSegChunk43 = true := rfl

end UL.Proof_clm_d_main.V4V5
