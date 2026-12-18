import UL.Stmt.clm_v4
import UL.Stmt.clm_v5
import UL.Proof.prop_6_1.RaceP.BridgeFmt
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace UL.Proof_prop_6_1_RaceP

section
attribute [local irreducible] String.ofList Char.ofNat

private theorem bank_pair_20_0 : fmtList (ClmV4.bankSegChunk40.take 100) = ClmV5.bankLines100 := by rfl
private theorem bank_pair_20_1 : fmtList ((ClmV4.bankSegChunk40.drop 100).take 100) = ClmV5.bankLines101 := by rfl
private theorem bank_pair_20_2 : fmtList (ClmV4.bankSegChunk40.drop 200 ++ ClmV4.bankSegChunk41.take 50) = ClmV5.bankLines102 := by rfl
private theorem bank_pair_20_3 : fmtList ((ClmV4.bankSegChunk41.drop 50).take 100) = ClmV5.bankLines103 := by rfl
private theorem bank_pair_20_4 : fmtList (ClmV4.bankSegChunk41.drop 150) = ClmV5.bankLines104 := by rfl
theorem bank_pair_20 : fmtList ClmV4.bankSegChunk40 ++ fmtList ClmV4.bankSegChunk41 = ClmV5.bankLines100 ++ (ClmV5.bankLines101 ++ (ClmV5.bankLines102 ++ (ClmV5.bankLines103 ++ ClmV5.bankLines104))) :=
  fmtList_pair bank_pair_20_0 bank_pair_20_1 bank_pair_20_2 bank_pair_20_3 bank_pair_20_4

private theorem bank_pair_21_0 : fmtList (ClmV4.bankSegChunk42.take 100) = ClmV5.bankLines105 := by rfl
private theorem bank_pair_21_1 : fmtList ((ClmV4.bankSegChunk42.drop 100).take 100) = ClmV5.bankLines106 := by rfl
private theorem bank_pair_21_2 : fmtList (ClmV4.bankSegChunk42.drop 200 ++ ClmV4.bankSegChunk43.take 50) = ClmV5.bankLines107 := by rfl
private theorem bank_pair_21_3 : fmtList ((ClmV4.bankSegChunk43.drop 50).take 100) = ClmV5.bankLines108 := by rfl
private theorem bank_pair_21_4 : fmtList (ClmV4.bankSegChunk43.drop 150) = ClmV5.bankLines109 := by rfl
theorem bank_pair_21 : fmtList ClmV4.bankSegChunk42 ++ fmtList ClmV4.bankSegChunk43 = ClmV5.bankLines105 ++ (ClmV5.bankLines106 ++ (ClmV5.bankLines107 ++ (ClmV5.bankLines108 ++ ClmV5.bankLines109))) :=
  fmtList_pair bank_pair_21_0 bank_pair_21_1 bank_pair_21_2 bank_pair_21_3 bank_pair_21_4

private theorem bank_pair_22_0 : fmtList (ClmV4.bankSegChunk44.take 100) = ClmV5.bankLines110 := by rfl
private theorem bank_pair_22_1 : fmtList ((ClmV4.bankSegChunk44.drop 100).take 100) = ClmV5.bankLines111 := by rfl
private theorem bank_pair_22_2 : fmtList (ClmV4.bankSegChunk44.drop 200 ++ ClmV4.bankSegChunk45.take 50) = ClmV5.bankLines112 := by rfl
private theorem bank_pair_22_3 : fmtList ((ClmV4.bankSegChunk45.drop 50).take 100) = ClmV5.bankLines113 := by rfl
private theorem bank_pair_22_4 : fmtList (ClmV4.bankSegChunk45.drop 150) = ClmV5.bankLines114 := by rfl
theorem bank_pair_22 : fmtList ClmV4.bankSegChunk44 ++ fmtList ClmV4.bankSegChunk45 = ClmV5.bankLines110 ++ (ClmV5.bankLines111 ++ (ClmV5.bankLines112 ++ (ClmV5.bankLines113 ++ ClmV5.bankLines114))) :=
  fmtList_pair bank_pair_22_0 bank_pair_22_1 bank_pair_22_2 bank_pair_22_3 bank_pair_22_4

private theorem bank_pair_23_0 : fmtList (ClmV4.bankSegChunk46.take 100) = ClmV5.bankLines115 := by rfl
private theorem bank_pair_23_1 : fmtList ((ClmV4.bankSegChunk46.drop 100).take 100) = ClmV5.bankLines116 := by rfl
private theorem bank_pair_23_2 : fmtList (ClmV4.bankSegChunk46.drop 200 ++ ClmV4.bankSegChunk47.take 50) = ClmV5.bankLines117 := by rfl
private theorem bank_pair_23_3 : fmtList ((ClmV4.bankSegChunk47.drop 50).take 100) = ClmV5.bankLines118 := by rfl
private theorem bank_pair_23_4 : fmtList (ClmV4.bankSegChunk47.drop 150) = ClmV5.bankLines119 := by rfl
theorem bank_pair_23 : fmtList ClmV4.bankSegChunk46 ++ fmtList ClmV4.bankSegChunk47 = ClmV5.bankLines115 ++ (ClmV5.bankLines116 ++ (ClmV5.bankLines117 ++ (ClmV5.bankLines118 ++ ClmV5.bankLines119))) :=
  fmtList_pair bank_pair_23_0 bank_pair_23_1 bank_pair_23_2 bank_pair_23_3 bank_pair_23_4

private theorem bank_pair_24_0 : fmtList (ClmV4.bankSegChunk48.take 100) = ClmV5.bankLines120 := by rfl
private theorem bank_pair_24_1 : fmtList ((ClmV4.bankSegChunk48.drop 100).take 100) = ClmV5.bankLines121 := by rfl
private theorem bank_pair_24_2 : fmtList (ClmV4.bankSegChunk48.drop 200 ++ ClmV4.bankSegChunk49.take 50) = ClmV5.bankLines122 := by rfl
private theorem bank_pair_24_3 : fmtList ((ClmV4.bankSegChunk49.drop 50).take 100) = ClmV5.bankLines123 := by rfl
private theorem bank_pair_24_4 : fmtList (ClmV4.bankSegChunk49.drop 150) = ClmV5.bankLines124 := by rfl
theorem bank_pair_24 : fmtList ClmV4.bankSegChunk48 ++ fmtList ClmV4.bankSegChunk49 = ClmV5.bankLines120 ++ (ClmV5.bankLines121 ++ (ClmV5.bankLines122 ++ (ClmV5.bankLines123 ++ ClmV5.bankLines124))) :=
  fmtList_pair bank_pair_24_0 bank_pair_24_1 bank_pair_24_2 bank_pair_24_3 bank_pair_24_4

end

end UL.Proof_prop_6_1_RaceP
