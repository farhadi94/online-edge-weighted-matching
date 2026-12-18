import UL.Proof.clm_v4.BankSeries
import UL.Proof.clm_v4.BankCellsData
set_option autoImplicit false
set_option maxHeartbeats 16000000

namespace UL.Proof_clm_v4

def bankCellW15 : List CellW := [
  ⟨[nat_lit 782, nat_lit 783, nat_lit 786, nat_lit 787, nat_lit 790, nat_lit 791], [nat_lit 966, nat_lit 967, nat_lit 968, nat_lit 970, nat_lit 971, nat_lit 972], [nat_lit 1122, nat_lit 1123, nat_lit 1125, nat_lit 1126]⟩,
  ⟨[nat_lit 785, nat_lit 786, nat_lit 789, nat_lit 790, nat_lit 792, nat_lit 793], [nat_lit 970, nat_lit 971, nat_lit 973, nat_lit 974], [nat_lit 1179, nat_lit 1180, nat_lit 1181, nat_lit 1182]⟩,
  ⟨[nat_lit 786, nat_lit 787, nat_lit 790, nat_lit 791, nat_lit 793, nat_lit 794], [nat_lit 970, nat_lit 971, nat_lit 972, nat_lit 973, nat_lit 974, nat_lit 975], [nat_lit 1125, nat_lit 1126, nat_lit 1127, nat_lit 1128]⟩,
  ⟨[nat_lit 789, nat_lit 790, nat_lit 792, nat_lit 793, nat_lit 795, nat_lit 796], [nat_lit 973, nat_lit 974, nat_lit 976, nat_lit 977], [nat_lit 1181, nat_lit 1182, nat_lit 1183, nat_lit 1184]⟩,
  ⟨[nat_lit 792, nat_lit 793, nat_lit 795, nat_lit 796, nat_lit 797, nat_lit 798], [nat_lit 976, nat_lit 977, nat_lit 978, nat_lit 979], [nat_lit 1183, nat_lit 1184, nat_lit 1185, nat_lit 1186]⟩,
  ⟨[nat_lit 795, nat_lit 796, nat_lit 797, nat_lit 798, nat_lit 799, nat_lit 800], [nat_lit 978, nat_lit 979, nat_lit 980, nat_lit 981], [nat_lit 1185, nat_lit 1186, nat_lit 1187, nat_lit 1188]⟩
]
theorem bankShard15_ok : checkCellList swarC bankSDepth bankSTree bankP bankRawCells15 bankCellW15 = true := by decide +kernel

end UL.Proof_clm_v4
