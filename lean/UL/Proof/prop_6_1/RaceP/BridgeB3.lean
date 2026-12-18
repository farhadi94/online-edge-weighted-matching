import UL.Stmt.clm_v4
import UL.Stmt.clm_v5
import UL.Proof.prop_6_1.RaceP.BridgeFmt
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace UL.Proof_prop_6_1_RaceP

section
attribute [local irreducible] String.ofList Char.ofNat

private theorem bank_pair_15_0 : fmtList (ClmV4.bankSegChunk30.take 100) = ClmV5.bankLines75 := by rfl
private theorem bank_pair_15_1 : fmtList ((ClmV4.bankSegChunk30.drop 100).take 100) = ClmV5.bankLines76 := by rfl
private theorem bank_pair_15_2 : fmtList (ClmV4.bankSegChunk30.drop 200 ++ ClmV4.bankSegChunk31.take 50) = ClmV5.bankLines77 := by rfl
private theorem bank_pair_15_3 : fmtList ((ClmV4.bankSegChunk31.drop 50).take 100) = ClmV5.bankLines78 := by rfl
private theorem bank_pair_15_4 : fmtList (ClmV4.bankSegChunk31.drop 150) = ClmV5.bankLines79 := by rfl
theorem bank_pair_15 : fmtList ClmV4.bankSegChunk30 ++ fmtList ClmV4.bankSegChunk31 = ClmV5.bankLines75 ++ (ClmV5.bankLines76 ++ (ClmV5.bankLines77 ++ (ClmV5.bankLines78 ++ ClmV5.bankLines79))) :=
  fmtList_pair bank_pair_15_0 bank_pair_15_1 bank_pair_15_2 bank_pair_15_3 bank_pair_15_4

private theorem bank_pair_16_0 : fmtList (ClmV4.bankSegChunk32.take 100) = ClmV5.bankLines80 := by rfl
private theorem bank_pair_16_1 : fmtList ((ClmV4.bankSegChunk32.drop 100).take 100) = ClmV5.bankLines81 := by rfl
private theorem bank_pair_16_2 : fmtList (ClmV4.bankSegChunk32.drop 200 ++ ClmV4.bankSegChunk33.take 50) = ClmV5.bankLines82 := by rfl
private theorem bank_pair_16_3 : fmtList ((ClmV4.bankSegChunk33.drop 50).take 100) = ClmV5.bankLines83 := by rfl
private theorem bank_pair_16_4 : fmtList (ClmV4.bankSegChunk33.drop 150) = ClmV5.bankLines84 := by rfl
theorem bank_pair_16 : fmtList ClmV4.bankSegChunk32 ++ fmtList ClmV4.bankSegChunk33 = ClmV5.bankLines80 ++ (ClmV5.bankLines81 ++ (ClmV5.bankLines82 ++ (ClmV5.bankLines83 ++ ClmV5.bankLines84))) :=
  fmtList_pair bank_pair_16_0 bank_pair_16_1 bank_pair_16_2 bank_pair_16_3 bank_pair_16_4

private theorem bank_pair_17_0 : fmtList (ClmV4.bankSegChunk34.take 100) = ClmV5.bankLines85 := by rfl
private theorem bank_pair_17_1 : fmtList ((ClmV4.bankSegChunk34.drop 100).take 100) = ClmV5.bankLines86 := by rfl
private theorem bank_pair_17_2 : fmtList (ClmV4.bankSegChunk34.drop 200 ++ ClmV4.bankSegChunk35.take 50) = ClmV5.bankLines87 := by rfl
private theorem bank_pair_17_3 : fmtList ((ClmV4.bankSegChunk35.drop 50).take 100) = ClmV5.bankLines88 := by rfl
private theorem bank_pair_17_4 : fmtList (ClmV4.bankSegChunk35.drop 150) = ClmV5.bankLines89 := by rfl
theorem bank_pair_17 : fmtList ClmV4.bankSegChunk34 ++ fmtList ClmV4.bankSegChunk35 = ClmV5.bankLines85 ++ (ClmV5.bankLines86 ++ (ClmV5.bankLines87 ++ (ClmV5.bankLines88 ++ ClmV5.bankLines89))) :=
  fmtList_pair bank_pair_17_0 bank_pair_17_1 bank_pair_17_2 bank_pair_17_3 bank_pair_17_4

private theorem bank_pair_18_0 : fmtList (ClmV4.bankSegChunk36.take 100) = ClmV5.bankLines90 := by rfl
private theorem bank_pair_18_1 : fmtList ((ClmV4.bankSegChunk36.drop 100).take 100) = ClmV5.bankLines91 := by rfl
private theorem bank_pair_18_2 : fmtList (ClmV4.bankSegChunk36.drop 200 ++ ClmV4.bankSegChunk37.take 50) = ClmV5.bankLines92 := by rfl
private theorem bank_pair_18_3 : fmtList ((ClmV4.bankSegChunk37.drop 50).take 100) = ClmV5.bankLines93 := by rfl
private theorem bank_pair_18_4 : fmtList (ClmV4.bankSegChunk37.drop 150) = ClmV5.bankLines94 := by rfl
theorem bank_pair_18 : fmtList ClmV4.bankSegChunk36 ++ fmtList ClmV4.bankSegChunk37 = ClmV5.bankLines90 ++ (ClmV5.bankLines91 ++ (ClmV5.bankLines92 ++ (ClmV5.bankLines93 ++ ClmV5.bankLines94))) :=
  fmtList_pair bank_pair_18_0 bank_pair_18_1 bank_pair_18_2 bank_pair_18_3 bank_pair_18_4

private theorem bank_pair_19_0 : fmtList (ClmV4.bankSegChunk38.take 100) = ClmV5.bankLines95 := by rfl
private theorem bank_pair_19_1 : fmtList ((ClmV4.bankSegChunk38.drop 100).take 100) = ClmV5.bankLines96 := by rfl
private theorem bank_pair_19_2 : fmtList (ClmV4.bankSegChunk38.drop 200 ++ ClmV4.bankSegChunk39.take 50) = ClmV5.bankLines97 := by rfl
private theorem bank_pair_19_3 : fmtList ((ClmV4.bankSegChunk39.drop 50).take 100) = ClmV5.bankLines98 := by rfl
private theorem bank_pair_19_4 : fmtList (ClmV4.bankSegChunk39.drop 150) = ClmV5.bankLines99 := by rfl
theorem bank_pair_19 : fmtList ClmV4.bankSegChunk38 ++ fmtList ClmV4.bankSegChunk39 = ClmV5.bankLines95 ++ (ClmV5.bankLines96 ++ (ClmV5.bankLines97 ++ (ClmV5.bankLines98 ++ ClmV5.bankLines99))) :=
  fmtList_pair bank_pair_19_0 bank_pair_19_1 bank_pair_19_2 bank_pair_19_3 bank_pair_19_4

end

end UL.Proof_prop_6_1_RaceP
