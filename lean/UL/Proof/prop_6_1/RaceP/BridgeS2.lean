import UL.Stmt.clm_v4
import UL.Stmt.clm_v5
import UL.Proof.prop_6_1.RaceP.BridgeFmt
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace UL.Proof_prop_6_1_RaceP

section
attribute [local irreducible] String.ofList Char.ofNat

private theorem small_pair_08_0 : fmtList (ClmV4.smallSegChunk16.take 100) = ClmV5.smallLines40 := by rfl
private theorem small_pair_08_1 : fmtList ((ClmV4.smallSegChunk16.drop 100).take 100) = ClmV5.smallLines41 := by rfl
private theorem small_pair_08_2 : fmtList (ClmV4.smallSegChunk16.drop 200 ++ ClmV4.smallSegChunk17.take 50) = ClmV5.smallLines42 := by rfl
private theorem small_pair_08_3 : fmtList ((ClmV4.smallSegChunk17.drop 50).take 100) = ClmV5.smallLines43 := by rfl
private theorem small_pair_08_4 : fmtList (ClmV4.smallSegChunk17.drop 150) = ClmV5.smallLines44 := by rfl
theorem small_pair_08 : fmtList ClmV4.smallSegChunk16 ++ fmtList ClmV4.smallSegChunk17 = ClmV5.smallLines40 ++ (ClmV5.smallLines41 ++ (ClmV5.smallLines42 ++ (ClmV5.smallLines43 ++ ClmV5.smallLines44))) :=
  fmtList_pair small_pair_08_0 small_pair_08_1 small_pair_08_2 small_pair_08_3 small_pair_08_4

private theorem small_pair_09_0 : fmtList (ClmV4.smallSegChunk18.take 100) = ClmV5.smallLines45 := by rfl
private theorem small_pair_09_1 : fmtList ((ClmV4.smallSegChunk18.drop 100).take 100) = ClmV5.smallLines46 := by rfl
private theorem small_pair_09_2 : fmtList (ClmV4.smallSegChunk18.drop 200 ++ ClmV4.smallSegChunk19.take 50) = ClmV5.smallLines47 := by rfl
private theorem small_pair_09_3 : fmtList ((ClmV4.smallSegChunk19.drop 50).take 100) = ClmV5.smallLines48 := by rfl
private theorem small_pair_09_4 : fmtList (ClmV4.smallSegChunk19.drop 150) = ClmV5.smallLines49 := by rfl
theorem small_pair_09 : fmtList ClmV4.smallSegChunk18 ++ fmtList ClmV4.smallSegChunk19 = ClmV5.smallLines45 ++ (ClmV5.smallLines46 ++ (ClmV5.smallLines47 ++ (ClmV5.smallLines48 ++ ClmV5.smallLines49))) :=
  fmtList_pair small_pair_09_0 small_pair_09_1 small_pair_09_2 small_pair_09_3 small_pair_09_4

private theorem small_pair_10_0 : fmtList (ClmV4.smallSegChunk20.take 100) = ClmV5.smallLines50 := by rfl
private theorem small_pair_10_1 : fmtList ((ClmV4.smallSegChunk20.drop 100).take 100) = ClmV5.smallLines51 := by rfl
private theorem small_pair_10_2 : fmtList (ClmV4.smallSegChunk20.drop 200 ++ ClmV4.smallSegChunk21.take 50) = ClmV5.smallLines52 := by rfl
private theorem small_pair_10_3 : fmtList ((ClmV4.smallSegChunk21.drop 50).take 100) = ClmV5.smallLines53 := by rfl
private theorem small_pair_10_4 : fmtList (ClmV4.smallSegChunk21.drop 150) = ClmV5.smallLines54 := by rfl
theorem small_pair_10 : fmtList ClmV4.smallSegChunk20 ++ fmtList ClmV4.smallSegChunk21 = ClmV5.smallLines50 ++ (ClmV5.smallLines51 ++ (ClmV5.smallLines52 ++ (ClmV5.smallLines53 ++ ClmV5.smallLines54))) :=
  fmtList_pair small_pair_10_0 small_pair_10_1 small_pair_10_2 small_pair_10_3 small_pair_10_4

private theorem small_pair_11_0 : fmtList (ClmV4.smallSegChunk22.take 100) = ClmV5.smallLines55 := by rfl
private theorem small_pair_11_1 : fmtList ((ClmV4.smallSegChunk22.drop 100).take 100) = ClmV5.smallLines56 := by rfl
private theorem small_pair_11_2 : fmtList (ClmV4.smallSegChunk22.drop 200 ++ ClmV4.smallSegChunk23.take 50) = ClmV5.smallLines57 := by rfl
private theorem small_pair_11_3 : fmtList ((ClmV4.smallSegChunk23.drop 50).take 100) = ClmV5.smallLines58 := by rfl
private theorem small_pair_11_4 : fmtList (ClmV4.smallSegChunk23.drop 150) = ClmV5.smallLines59 := by rfl
theorem small_pair_11 : fmtList ClmV4.smallSegChunk22 ++ fmtList ClmV4.smallSegChunk23 = ClmV5.smallLines55 ++ (ClmV5.smallLines56 ++ (ClmV5.smallLines57 ++ (ClmV5.smallLines58 ++ ClmV5.smallLines59))) :=
  fmtList_pair small_pair_11_0 small_pair_11_1 small_pair_11_2 small_pair_11_3 small_pair_11_4

theorem small_last : fmtList ClmV4.smallSegChunk24 = ClmV5.smallLines60 := by rfl

end

end UL.Proof_prop_6_1_RaceP
