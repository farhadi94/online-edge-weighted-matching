import UL.Proof.clm_v4.BankSeries
import UL.Proof.clm_v4.BankCellsData
set_option autoImplicit false
set_option maxHeartbeats 16000000

namespace UL.Proof_clm_v4

def bankCellW13 : List CellW := [
  ⟨[nat_lit 739, nat_lit 740, nat_lit 746, nat_lit 747, nat_lit 752, nat_lit 753], [nat_lit 926, nat_lit 927, nat_lit 928, nat_lit 932, nat_lit 933, nat_lit 934], [nat_lit 1090, nat_lit 1091, nat_lit 1095, nat_lit 1096]⟩,
  ⟨[nat_lit 740, nat_lit 741, nat_lit 747, nat_lit 748, nat_lit 753, nat_lit 754], [nat_lit 927, nat_lit 928, nat_lit 929, nat_lit 933, nat_lit 934, nat_lit 935], [nat_lit 1091, nat_lit 1092, nat_lit 1096, nat_lit 1097]⟩,
  ⟨[nat_lit 741, nat_lit 742, nat_lit 748, nat_lit 749, nat_lit 754, nat_lit 755], [nat_lit 928, nat_lit 929, nat_lit 930, nat_lit 934, nat_lit 935, nat_lit 936], [nat_lit 1092, nat_lit 1093, nat_lit 1097, nat_lit 1098]⟩,
  ⟨[nat_lit 744, nat_lit 745, nat_lit 750, nat_lit 751, nat_lit 756, nat_lit 757], [nat_lit 931, nat_lit 932, nat_lit 937, nat_lit 938], [nat_lit 1163, nat_lit 1164, nat_lit 1165, nat_lit 1166]⟩,
  ⟨[nat_lit 745, nat_lit 746, nat_lit 751, nat_lit 752, nat_lit 757, nat_lit 758], [nat_lit 931, nat_lit 932, nat_lit 933, nat_lit 937, nat_lit 938, nat_lit 939], [nat_lit 1094, nat_lit 1095, nat_lit 1099, nat_lit 1100]⟩,
  ⟨[nat_lit 746, nat_lit 747, nat_lit 752, nat_lit 753, nat_lit 758, nat_lit 759], [nat_lit 932, nat_lit 933, nat_lit 934, nat_lit 938, nat_lit 939, nat_lit 940], [nat_lit 1095, nat_lit 1096, nat_lit 1100, nat_lit 1101]⟩,
  ⟨[nat_lit 747, nat_lit 748, nat_lit 753, nat_lit 754, nat_lit 759, nat_lit 760], [nat_lit 933, nat_lit 934, nat_lit 935, nat_lit 939, nat_lit 940, nat_lit 941], [nat_lit 1096, nat_lit 1097, nat_lit 1101, nat_lit 1102]⟩,
  ⟨[nat_lit 748, nat_lit 749, nat_lit 754, nat_lit 755, nat_lit 760, nat_lit 761], [nat_lit 934, nat_lit 935, nat_lit 936, nat_lit 940, nat_lit 941, nat_lit 942], [nat_lit 1097, nat_lit 1098, nat_lit 1102, nat_lit 1103]⟩,
  ⟨[nat_lit 750, nat_lit 751, nat_lit 756, nat_lit 757, nat_lit 762, nat_lit 763], [nat_lit 937, nat_lit 938, nat_lit 943, nat_lit 944], [nat_lit 1165, nat_lit 1166, nat_lit 1167, nat_lit 1168]⟩,
  ⟨[nat_lit 751, nat_lit 752, nat_lit 757, nat_lit 758, nat_lit 763, nat_lit 764], [nat_lit 937, nat_lit 938, nat_lit 939, nat_lit 943, nat_lit 944, nat_lit 945], [nat_lit 1099, nat_lit 1100, nat_lit 1104, nat_lit 1105]⟩,
  ⟨[nat_lit 752, nat_lit 753, nat_lit 758, nat_lit 759, nat_lit 764, nat_lit 765], [nat_lit 938, nat_lit 939, nat_lit 940, nat_lit 944, nat_lit 945, nat_lit 946], [nat_lit 1100, nat_lit 1101, nat_lit 1105, nat_lit 1106]⟩,
  ⟨[nat_lit 753, nat_lit 754, nat_lit 759, nat_lit 760, nat_lit 765, nat_lit 766], [nat_lit 939, nat_lit 940, nat_lit 941, nat_lit 945, nat_lit 946, nat_lit 947], [nat_lit 1101, nat_lit 1102, nat_lit 1106, nat_lit 1107]⟩,
  ⟨[nat_lit 756, nat_lit 757, nat_lit 762, nat_lit 763, nat_lit 767, nat_lit 768], [nat_lit 943, nat_lit 944, nat_lit 948, nat_lit 949], [nat_lit 1167, nat_lit 1168, nat_lit 1169, nat_lit 1170]⟩,
  ⟨[nat_lit 757, nat_lit 758, nat_lit 763, nat_lit 764, nat_lit 768, nat_lit 769], [nat_lit 943, nat_lit 944, nat_lit 945, nat_lit 948, nat_lit 949, nat_lit 950], [nat_lit 1104, nat_lit 1105, nat_lit 1108, nat_lit 1109]⟩,
  ⟨[nat_lit 758, nat_lit 759, nat_lit 764, nat_lit 765, nat_lit 769, nat_lit 770], [nat_lit 944, nat_lit 945, nat_lit 946, nat_lit 949, nat_lit 950, nat_lit 951], [nat_lit 1105, nat_lit 1106, nat_lit 1109, nat_lit 1110]⟩
]
theorem bankShard13_ok : checkCellList swarC bankSDepth bankSTree bankP bankRawCells13 bankCellW13 = true := by decide +kernel

end UL.Proof_clm_v4
