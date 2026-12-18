import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem bank11_p0 :
    ClmV5.bankLines55.take 50 = (ClmV4.bankSegChunk22.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank11_p1 :
    ClmV5.bankLines55.drop 50 = ((ClmV4.bankSegChunk22.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank11_p2 :
    ClmV5.bankLines56.take 50 = ((ClmV4.bankSegChunk22.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank11_p3 :
    ClmV5.bankLines56.drop 50 = ((ClmV4.bankSegChunk22.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank11_p4 :
    ClmV5.bankLines57.take 50 = (ClmV4.bankSegChunk22.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank11_p5 :
    ClmV5.bankLines57.drop 50 = (ClmV4.bankSegChunk23.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank11_p6 :
    ClmV5.bankLines58.take 50 = ((ClmV4.bankSegChunk23.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank11_p7 :
    ClmV5.bankLines58.drop 50 = ((ClmV4.bankSegChunk23.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank11_p8 :
    ClmV5.bankLines59.take 50 = ((ClmV4.bankSegChunk23.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank11_p9 :
    ClmV5.bankLines59.drop 50 = (ClmV4.bankSegChunk23.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem bankGroup11_eq :
    ClmV5.bankLines55 ++ ClmV5.bankLines56 ++ ClmV5.bankLines57 ++ ClmV5.bankLines58 ++ ClmV5.bankLines59 =
    ClmV4.bankSegChunk22.map fmtStr ++ ClmV4.bankSegChunk23.map fmtStr :=
  glue500 bank11_p0 bank11_p1 bank11_p2 bank11_p3 bank11_p4 bank11_p5 bank11_p6 bank11_p7 bank11_p8 bank11_p9

theorem bankGroup11_bd0 : allBounded ClmV4.bankSegChunk22 = true := rfl
theorem bankGroup11_bd1 : allBounded ClmV4.bankSegChunk23 = true := rfl

end UL.Proof_clm_d_main.V4V5
