import UL.Stmt.clm_v4
import UL.Stmt.clm_v5
import UL.Proof.prop_6_1.RaceP.BridgeFmt
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace UL.Proof_prop_6_1_RaceP

section
attribute [local irreducible] String.ofList Char.ofNat

private theorem bank_pair_00_0 : fmtList (ClmV4.bankSegChunk00.take 100) = ClmV5.bankLines0 := by rfl
private theorem bank_pair_00_1 : fmtList ((ClmV4.bankSegChunk00.drop 100).take 100) = ClmV5.bankLines1 := by rfl
private theorem bank_pair_00_2 : fmtList (ClmV4.bankSegChunk00.drop 200 ++ ClmV4.bankSegChunk01.take 50) = ClmV5.bankLines2 := by rfl
private theorem bank_pair_00_3 : fmtList ((ClmV4.bankSegChunk01.drop 50).take 100) = ClmV5.bankLines3 := by rfl
private theorem bank_pair_00_4 : fmtList (ClmV4.bankSegChunk01.drop 150) = ClmV5.bankLines4 := by rfl
theorem bank_pair_00 : fmtList ClmV4.bankSegChunk00 ++ fmtList ClmV4.bankSegChunk01 = ClmV5.bankLines0 ++ (ClmV5.bankLines1 ++ (ClmV5.bankLines2 ++ (ClmV5.bankLines3 ++ ClmV5.bankLines4))) :=
  fmtList_pair bank_pair_00_0 bank_pair_00_1 bank_pair_00_2 bank_pair_00_3 bank_pair_00_4

private theorem bank_pair_01_0 : fmtList (ClmV4.bankSegChunk02.take 100) = ClmV5.bankLines5 := by rfl
private theorem bank_pair_01_1 : fmtList ((ClmV4.bankSegChunk02.drop 100).take 100) = ClmV5.bankLines6 := by rfl
private theorem bank_pair_01_2 : fmtList (ClmV4.bankSegChunk02.drop 200 ++ ClmV4.bankSegChunk03.take 50) = ClmV5.bankLines7 := by rfl
private theorem bank_pair_01_3 : fmtList ((ClmV4.bankSegChunk03.drop 50).take 100) = ClmV5.bankLines8 := by rfl
private theorem bank_pair_01_4 : fmtList (ClmV4.bankSegChunk03.drop 150) = ClmV5.bankLines9 := by rfl
theorem bank_pair_01 : fmtList ClmV4.bankSegChunk02 ++ fmtList ClmV4.bankSegChunk03 = ClmV5.bankLines5 ++ (ClmV5.bankLines6 ++ (ClmV5.bankLines7 ++ (ClmV5.bankLines8 ++ ClmV5.bankLines9))) :=
  fmtList_pair bank_pair_01_0 bank_pair_01_1 bank_pair_01_2 bank_pair_01_3 bank_pair_01_4

private theorem bank_pair_02_0 : fmtList (ClmV4.bankSegChunk04.take 100) = ClmV5.bankLines10 := by rfl
private theorem bank_pair_02_1 : fmtList ((ClmV4.bankSegChunk04.drop 100).take 100) = ClmV5.bankLines11 := by rfl
private theorem bank_pair_02_2 : fmtList (ClmV4.bankSegChunk04.drop 200 ++ ClmV4.bankSegChunk05.take 50) = ClmV5.bankLines12 := by rfl
private theorem bank_pair_02_3 : fmtList ((ClmV4.bankSegChunk05.drop 50).take 100) = ClmV5.bankLines13 := by rfl
private theorem bank_pair_02_4 : fmtList (ClmV4.bankSegChunk05.drop 150) = ClmV5.bankLines14 := by rfl
theorem bank_pair_02 : fmtList ClmV4.bankSegChunk04 ++ fmtList ClmV4.bankSegChunk05 = ClmV5.bankLines10 ++ (ClmV5.bankLines11 ++ (ClmV5.bankLines12 ++ (ClmV5.bankLines13 ++ ClmV5.bankLines14))) :=
  fmtList_pair bank_pair_02_0 bank_pair_02_1 bank_pair_02_2 bank_pair_02_3 bank_pair_02_4

private theorem bank_pair_03_0 : fmtList (ClmV4.bankSegChunk06.take 100) = ClmV5.bankLines15 := by rfl
private theorem bank_pair_03_1 : fmtList ((ClmV4.bankSegChunk06.drop 100).take 100) = ClmV5.bankLines16 := by rfl
private theorem bank_pair_03_2 : fmtList (ClmV4.bankSegChunk06.drop 200 ++ ClmV4.bankSegChunk07.take 50) = ClmV5.bankLines17 := by rfl
private theorem bank_pair_03_3 : fmtList ((ClmV4.bankSegChunk07.drop 50).take 100) = ClmV5.bankLines18 := by rfl
private theorem bank_pair_03_4 : fmtList (ClmV4.bankSegChunk07.drop 150) = ClmV5.bankLines19 := by rfl
theorem bank_pair_03 : fmtList ClmV4.bankSegChunk06 ++ fmtList ClmV4.bankSegChunk07 = ClmV5.bankLines15 ++ (ClmV5.bankLines16 ++ (ClmV5.bankLines17 ++ (ClmV5.bankLines18 ++ ClmV5.bankLines19))) :=
  fmtList_pair bank_pair_03_0 bank_pair_03_1 bank_pair_03_2 bank_pair_03_3 bank_pair_03_4

private theorem bank_pair_04_0 : fmtList (ClmV4.bankSegChunk08.take 100) = ClmV5.bankLines20 := by rfl
private theorem bank_pair_04_1 : fmtList ((ClmV4.bankSegChunk08.drop 100).take 100) = ClmV5.bankLines21 := by rfl
private theorem bank_pair_04_2 : fmtList (ClmV4.bankSegChunk08.drop 200 ++ ClmV4.bankSegChunk09.take 50) = ClmV5.bankLines22 := by rfl
private theorem bank_pair_04_3 : fmtList ((ClmV4.bankSegChunk09.drop 50).take 100) = ClmV5.bankLines23 := by rfl
private theorem bank_pair_04_4 : fmtList (ClmV4.bankSegChunk09.drop 150) = ClmV5.bankLines24 := by rfl
theorem bank_pair_04 : fmtList ClmV4.bankSegChunk08 ++ fmtList ClmV4.bankSegChunk09 = ClmV5.bankLines20 ++ (ClmV5.bankLines21 ++ (ClmV5.bankLines22 ++ (ClmV5.bankLines23 ++ ClmV5.bankLines24))) :=
  fmtList_pair bank_pair_04_0 bank_pair_04_1 bank_pair_04_2 bank_pair_04_3 bank_pair_04_4

end

end UL.Proof_prop_6_1_RaceP
