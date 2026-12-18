import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem bank12_p0 :
    ClmV5.bankLines60.take 50 = (ClmV4.bankSegChunk24.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank12_p1 :
    ClmV5.bankLines60.drop 50 = ((ClmV4.bankSegChunk24.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank12_p2 :
    ClmV5.bankLines61.take 50 = ((ClmV4.bankSegChunk24.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank12_p3 :
    ClmV5.bankLines61.drop 50 = ((ClmV4.bankSegChunk24.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank12_p4 :
    ClmV5.bankLines62.take 50 = (ClmV4.bankSegChunk24.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank12_p5 :
    ClmV5.bankLines62.drop 50 = (ClmV4.bankSegChunk25.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank12_p6 :
    ClmV5.bankLines63.take 50 = ((ClmV4.bankSegChunk25.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank12_p7 :
    ClmV5.bankLines63.drop 50 = ((ClmV4.bankSegChunk25.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank12_p8 :
    ClmV5.bankLines64.take 50 = ((ClmV4.bankSegChunk25.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank12_p9 :
    ClmV5.bankLines64.drop 50 = (ClmV4.bankSegChunk25.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem bankGroup12_eq :
    ClmV5.bankLines60 ++ ClmV5.bankLines61 ++ ClmV5.bankLines62 ++ ClmV5.bankLines63 ++ ClmV5.bankLines64 =
    ClmV4.bankSegChunk24.map fmtStr ++ ClmV4.bankSegChunk25.map fmtStr :=
  glue500 bank12_p0 bank12_p1 bank12_p2 bank12_p3 bank12_p4 bank12_p5 bank12_p6 bank12_p7 bank12_p8 bank12_p9

theorem bankGroup12_bd0 : allBounded ClmV4.bankSegChunk24 = true := rfl
theorem bankGroup12_bd1 : allBounded ClmV4.bankSegChunk25 = true := rfl

end UL.Proof_clm_d_main.V4V5
