import UL.Stmt.clm_v4
import UL.Stmt.clm_v5
import UL.Proof.prop_6_1.RaceP.BridgeFmt
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace UL.Proof_prop_6_1_RaceP

section
attribute [local irreducible] String.ofList Char.ofNat

private theorem bank_pair_10_0 : fmtList (ClmV4.bankSegChunk20.take 100) = ClmV5.bankLines50 := by rfl
private theorem bank_pair_10_1 : fmtList ((ClmV4.bankSegChunk20.drop 100).take 100) = ClmV5.bankLines51 := by rfl
private theorem bank_pair_10_2 : fmtList (ClmV4.bankSegChunk20.drop 200 ++ ClmV4.bankSegChunk21.take 50) = ClmV5.bankLines52 := by rfl
private theorem bank_pair_10_3 : fmtList ((ClmV4.bankSegChunk21.drop 50).take 100) = ClmV5.bankLines53 := by rfl
private theorem bank_pair_10_4 : fmtList (ClmV4.bankSegChunk21.drop 150) = ClmV5.bankLines54 := by rfl
theorem bank_pair_10 : fmtList ClmV4.bankSegChunk20 ++ fmtList ClmV4.bankSegChunk21 = ClmV5.bankLines50 ++ (ClmV5.bankLines51 ++ (ClmV5.bankLines52 ++ (ClmV5.bankLines53 ++ ClmV5.bankLines54))) :=
  fmtList_pair bank_pair_10_0 bank_pair_10_1 bank_pair_10_2 bank_pair_10_3 bank_pair_10_4

private theorem bank_pair_11_0 : fmtList (ClmV4.bankSegChunk22.take 100) = ClmV5.bankLines55 := by rfl
private theorem bank_pair_11_1 : fmtList ((ClmV4.bankSegChunk22.drop 100).take 100) = ClmV5.bankLines56 := by rfl
private theorem bank_pair_11_2 : fmtList (ClmV4.bankSegChunk22.drop 200 ++ ClmV4.bankSegChunk23.take 50) = ClmV5.bankLines57 := by rfl
private theorem bank_pair_11_3 : fmtList ((ClmV4.bankSegChunk23.drop 50).take 100) = ClmV5.bankLines58 := by rfl
private theorem bank_pair_11_4 : fmtList (ClmV4.bankSegChunk23.drop 150) = ClmV5.bankLines59 := by rfl
theorem bank_pair_11 : fmtList ClmV4.bankSegChunk22 ++ fmtList ClmV4.bankSegChunk23 = ClmV5.bankLines55 ++ (ClmV5.bankLines56 ++ (ClmV5.bankLines57 ++ (ClmV5.bankLines58 ++ ClmV5.bankLines59))) :=
  fmtList_pair bank_pair_11_0 bank_pair_11_1 bank_pair_11_2 bank_pair_11_3 bank_pair_11_4

private theorem bank_pair_12_0 : fmtList (ClmV4.bankSegChunk24.take 100) = ClmV5.bankLines60 := by rfl
private theorem bank_pair_12_1 : fmtList ((ClmV4.bankSegChunk24.drop 100).take 100) = ClmV5.bankLines61 := by rfl
private theorem bank_pair_12_2 : fmtList (ClmV4.bankSegChunk24.drop 200 ++ ClmV4.bankSegChunk25.take 50) = ClmV5.bankLines62 := by rfl
private theorem bank_pair_12_3 : fmtList ((ClmV4.bankSegChunk25.drop 50).take 100) = ClmV5.bankLines63 := by rfl
private theorem bank_pair_12_4 : fmtList (ClmV4.bankSegChunk25.drop 150) = ClmV5.bankLines64 := by rfl
theorem bank_pair_12 : fmtList ClmV4.bankSegChunk24 ++ fmtList ClmV4.bankSegChunk25 = ClmV5.bankLines60 ++ (ClmV5.bankLines61 ++ (ClmV5.bankLines62 ++ (ClmV5.bankLines63 ++ ClmV5.bankLines64))) :=
  fmtList_pair bank_pair_12_0 bank_pair_12_1 bank_pair_12_2 bank_pair_12_3 bank_pair_12_4

private theorem bank_pair_13_0 : fmtList (ClmV4.bankSegChunk26.take 100) = ClmV5.bankLines65 := by rfl
private theorem bank_pair_13_1 : fmtList ((ClmV4.bankSegChunk26.drop 100).take 100) = ClmV5.bankLines66 := by rfl
private theorem bank_pair_13_2 : fmtList (ClmV4.bankSegChunk26.drop 200 ++ ClmV4.bankSegChunk27.take 50) = ClmV5.bankLines67 := by rfl
private theorem bank_pair_13_3 : fmtList ((ClmV4.bankSegChunk27.drop 50).take 100) = ClmV5.bankLines68 := by rfl
private theorem bank_pair_13_4 : fmtList (ClmV4.bankSegChunk27.drop 150) = ClmV5.bankLines69 := by rfl
theorem bank_pair_13 : fmtList ClmV4.bankSegChunk26 ++ fmtList ClmV4.bankSegChunk27 = ClmV5.bankLines65 ++ (ClmV5.bankLines66 ++ (ClmV5.bankLines67 ++ (ClmV5.bankLines68 ++ ClmV5.bankLines69))) :=
  fmtList_pair bank_pair_13_0 bank_pair_13_1 bank_pair_13_2 bank_pair_13_3 bank_pair_13_4

private theorem bank_pair_14_0 : fmtList (ClmV4.bankSegChunk28.take 100) = ClmV5.bankLines70 := by rfl
private theorem bank_pair_14_1 : fmtList ((ClmV4.bankSegChunk28.drop 100).take 100) = ClmV5.bankLines71 := by rfl
private theorem bank_pair_14_2 : fmtList (ClmV4.bankSegChunk28.drop 200 ++ ClmV4.bankSegChunk29.take 50) = ClmV5.bankLines72 := by rfl
private theorem bank_pair_14_3 : fmtList ((ClmV4.bankSegChunk29.drop 50).take 100) = ClmV5.bankLines73 := by rfl
private theorem bank_pair_14_4 : fmtList (ClmV4.bankSegChunk29.drop 150) = ClmV5.bankLines74 := by rfl
theorem bank_pair_14 : fmtList ClmV4.bankSegChunk28 ++ fmtList ClmV4.bankSegChunk29 = ClmV5.bankLines70 ++ (ClmV5.bankLines71 ++ (ClmV5.bankLines72 ++ (ClmV5.bankLines73 ++ ClmV5.bankLines74))) :=
  fmtList_pair bank_pair_14_0 bank_pair_14_1 bank_pair_14_2 bank_pair_14_3 bank_pair_14_4

end

end UL.Proof_prop_6_1_RaceP
