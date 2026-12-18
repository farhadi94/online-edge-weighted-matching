import UL.Stmt.clm_v4
import UL.Stmt.clm_v5
import UL.Proof.prop_6_1.RaceP.BridgeFmt
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace UL.Proof_prop_6_1_RaceP

section
attribute [local irreducible] String.ofList Char.ofNat

private theorem bank_pair_05_0 : fmtList (ClmV4.bankSegChunk10.take 100) = ClmV5.bankLines25 := by rfl
private theorem bank_pair_05_1 : fmtList ((ClmV4.bankSegChunk10.drop 100).take 100) = ClmV5.bankLines26 := by rfl
private theorem bank_pair_05_2 : fmtList (ClmV4.bankSegChunk10.drop 200 ++ ClmV4.bankSegChunk11.take 50) = ClmV5.bankLines27 := by rfl
private theorem bank_pair_05_3 : fmtList ((ClmV4.bankSegChunk11.drop 50).take 100) = ClmV5.bankLines28 := by rfl
private theorem bank_pair_05_4 : fmtList (ClmV4.bankSegChunk11.drop 150) = ClmV5.bankLines29 := by rfl
theorem bank_pair_05 : fmtList ClmV4.bankSegChunk10 ++ fmtList ClmV4.bankSegChunk11 = ClmV5.bankLines25 ++ (ClmV5.bankLines26 ++ (ClmV5.bankLines27 ++ (ClmV5.bankLines28 ++ ClmV5.bankLines29))) :=
  fmtList_pair bank_pair_05_0 bank_pair_05_1 bank_pair_05_2 bank_pair_05_3 bank_pair_05_4

private theorem bank_pair_06_0 : fmtList (ClmV4.bankSegChunk12.take 100) = ClmV5.bankLines30 := by rfl
private theorem bank_pair_06_1 : fmtList ((ClmV4.bankSegChunk12.drop 100).take 100) = ClmV5.bankLines31 := by rfl
private theorem bank_pair_06_2 : fmtList (ClmV4.bankSegChunk12.drop 200 ++ ClmV4.bankSegChunk13.take 50) = ClmV5.bankLines32 := by rfl
private theorem bank_pair_06_3 : fmtList ((ClmV4.bankSegChunk13.drop 50).take 100) = ClmV5.bankLines33 := by rfl
private theorem bank_pair_06_4 : fmtList (ClmV4.bankSegChunk13.drop 150) = ClmV5.bankLines34 := by rfl
theorem bank_pair_06 : fmtList ClmV4.bankSegChunk12 ++ fmtList ClmV4.bankSegChunk13 = ClmV5.bankLines30 ++ (ClmV5.bankLines31 ++ (ClmV5.bankLines32 ++ (ClmV5.bankLines33 ++ ClmV5.bankLines34))) :=
  fmtList_pair bank_pair_06_0 bank_pair_06_1 bank_pair_06_2 bank_pair_06_3 bank_pair_06_4

private theorem bank_pair_07_0 : fmtList (ClmV4.bankSegChunk14.take 100) = ClmV5.bankLines35 := by rfl
private theorem bank_pair_07_1 : fmtList ((ClmV4.bankSegChunk14.drop 100).take 100) = ClmV5.bankLines36 := by rfl
private theorem bank_pair_07_2 : fmtList (ClmV4.bankSegChunk14.drop 200 ++ ClmV4.bankSegChunk15.take 50) = ClmV5.bankLines37 := by rfl
private theorem bank_pair_07_3 : fmtList ((ClmV4.bankSegChunk15.drop 50).take 100) = ClmV5.bankLines38 := by rfl
private theorem bank_pair_07_4 : fmtList (ClmV4.bankSegChunk15.drop 150) = ClmV5.bankLines39 := by rfl
theorem bank_pair_07 : fmtList ClmV4.bankSegChunk14 ++ fmtList ClmV4.bankSegChunk15 = ClmV5.bankLines35 ++ (ClmV5.bankLines36 ++ (ClmV5.bankLines37 ++ (ClmV5.bankLines38 ++ ClmV5.bankLines39))) :=
  fmtList_pair bank_pair_07_0 bank_pair_07_1 bank_pair_07_2 bank_pair_07_3 bank_pair_07_4

private theorem bank_pair_08_0 : fmtList (ClmV4.bankSegChunk16.take 100) = ClmV5.bankLines40 := by rfl
private theorem bank_pair_08_1 : fmtList ((ClmV4.bankSegChunk16.drop 100).take 100) = ClmV5.bankLines41 := by rfl
private theorem bank_pair_08_2 : fmtList (ClmV4.bankSegChunk16.drop 200 ++ ClmV4.bankSegChunk17.take 50) = ClmV5.bankLines42 := by rfl
private theorem bank_pair_08_3 : fmtList ((ClmV4.bankSegChunk17.drop 50).take 100) = ClmV5.bankLines43 := by rfl
private theorem bank_pair_08_4 : fmtList (ClmV4.bankSegChunk17.drop 150) = ClmV5.bankLines44 := by rfl
theorem bank_pair_08 : fmtList ClmV4.bankSegChunk16 ++ fmtList ClmV4.bankSegChunk17 = ClmV5.bankLines40 ++ (ClmV5.bankLines41 ++ (ClmV5.bankLines42 ++ (ClmV5.bankLines43 ++ ClmV5.bankLines44))) :=
  fmtList_pair bank_pair_08_0 bank_pair_08_1 bank_pair_08_2 bank_pair_08_3 bank_pair_08_4

private theorem bank_pair_09_0 : fmtList (ClmV4.bankSegChunk18.take 100) = ClmV5.bankLines45 := by rfl
private theorem bank_pair_09_1 : fmtList ((ClmV4.bankSegChunk18.drop 100).take 100) = ClmV5.bankLines46 := by rfl
private theorem bank_pair_09_2 : fmtList (ClmV4.bankSegChunk18.drop 200 ++ ClmV4.bankSegChunk19.take 50) = ClmV5.bankLines47 := by rfl
private theorem bank_pair_09_3 : fmtList ((ClmV4.bankSegChunk19.drop 50).take 100) = ClmV5.bankLines48 := by rfl
private theorem bank_pair_09_4 : fmtList (ClmV4.bankSegChunk19.drop 150) = ClmV5.bankLines49 := by rfl
theorem bank_pair_09 : fmtList ClmV4.bankSegChunk18 ++ fmtList ClmV4.bankSegChunk19 = ClmV5.bankLines45 ++ (ClmV5.bankLines46 ++ (ClmV5.bankLines47 ++ (ClmV5.bankLines48 ++ ClmV5.bankLines49))) :=
  fmtList_pair bank_pair_09_0 bank_pair_09_1 bank_pair_09_2 bank_pair_09_3 bank_pair_09_4

end

end UL.Proof_prop_6_1_RaceP
