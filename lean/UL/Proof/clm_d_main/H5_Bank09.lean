import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem bank09_p0 :
    ClmV5.bankLines45.take 50 = (ClmV4.bankSegChunk18.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank09_p1 :
    ClmV5.bankLines45.drop 50 = ((ClmV4.bankSegChunk18.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank09_p2 :
    ClmV5.bankLines46.take 50 = ((ClmV4.bankSegChunk18.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank09_p3 :
    ClmV5.bankLines46.drop 50 = ((ClmV4.bankSegChunk18.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank09_p4 :
    ClmV5.bankLines47.take 50 = (ClmV4.bankSegChunk18.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank09_p5 :
    ClmV5.bankLines47.drop 50 = (ClmV4.bankSegChunk19.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank09_p6 :
    ClmV5.bankLines48.take 50 = ((ClmV4.bankSegChunk19.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank09_p7 :
    ClmV5.bankLines48.drop 50 = ((ClmV4.bankSegChunk19.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank09_p8 :
    ClmV5.bankLines49.take 50 = ((ClmV4.bankSegChunk19.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank09_p9 :
    ClmV5.bankLines49.drop 50 = (ClmV4.bankSegChunk19.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem bankGroup09_eq :
    ClmV5.bankLines45 ++ ClmV5.bankLines46 ++ ClmV5.bankLines47 ++ ClmV5.bankLines48 ++ ClmV5.bankLines49 =
    ClmV4.bankSegChunk18.map fmtStr ++ ClmV4.bankSegChunk19.map fmtStr :=
  glue500 bank09_p0 bank09_p1 bank09_p2 bank09_p3 bank09_p4 bank09_p5 bank09_p6 bank09_p7 bank09_p8 bank09_p9

theorem bankGroup09_bd0 : allBounded ClmV4.bankSegChunk18 = true := rfl
theorem bankGroup09_bd1 : allBounded ClmV4.bankSegChunk19 = true := rfl

end UL.Proof_clm_d_main.V4V5
