import UL.Proof.clm_d_main.H5_FmtCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace UL.Proof_clm_d_main.V4V5

attribute [local irreducible] String.ofList

private theorem bank19_p0 :
    ClmV5.bankLines95.take 50 = (ClmV4.bankSegChunk38.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank19_p1 :
    ClmV5.bankLines95.drop 50 = ((ClmV4.bankSegChunk38.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank19_p2 :
    ClmV5.bankLines96.take 50 = ((ClmV4.bankSegChunk38.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank19_p3 :
    ClmV5.bankLines96.drop 50 = ((ClmV4.bankSegChunk38.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank19_p4 :
    ClmV5.bankLines97.take 50 = (ClmV4.bankSegChunk38.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank19_p5 :
    ClmV5.bankLines97.drop 50 = (ClmV4.bankSegChunk39.take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank19_p6 :
    ClmV5.bankLines98.take 50 = ((ClmV4.bankSegChunk39.drop 50).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank19_p7 :
    ClmV5.bankLines98.drop 50 = ((ClmV4.bankSegChunk39.drop 100).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank19_p8 :
    ClmV5.bankLines99.take 50 = ((ClmV4.bankSegChunk39.drop 150).take 50).map fmtStr := by
  exact @Eq.refl (List String) _

private theorem bank19_p9 :
    ClmV5.bankLines99.drop 50 = (ClmV4.bankSegChunk39.drop 200).map fmtStr := by
  exact @Eq.refl (List String) _

theorem bankGroup19_eq :
    ClmV5.bankLines95 ++ ClmV5.bankLines96 ++ ClmV5.bankLines97 ++ ClmV5.bankLines98 ++ ClmV5.bankLines99 =
    ClmV4.bankSegChunk38.map fmtStr ++ ClmV4.bankSegChunk39.map fmtStr :=
  glue500 bank19_p0 bank19_p1 bank19_p2 bank19_p3 bank19_p4 bank19_p5 bank19_p6 bank19_p7 bank19_p8 bank19_p9

theorem bankGroup19_bd0 : allBounded ClmV4.bankSegChunk38 = true := rfl
theorem bankGroup19_bd1 : allBounded ClmV4.bankSegChunk39 = true := rfl

end UL.Proof_clm_d_main.V4V5
