import UL.Proof.clm_v4.BankSeries
import UL.Proof.clm_v4.BankCellsData
set_option autoImplicit false
set_option maxHeartbeats 16000000

namespace UL.Proof_clm_v4

def bankCellW12 : List CellW := [
  ⟨[nat_lit 718, nat_lit 719, nat_lit 726, nat_lit 727, nat_lit 734, nat_lit 735], [nat_lit 906, nat_lit 907, nat_lit 908, nat_lit 914, nat_lit 915, nat_lit 916], [nat_lit 1073, nat_lit 1074, nat_lit 1080, nat_lit 1081]⟩,
  ⟨[nat_lit 719, nat_lit 720, nat_lit 727, nat_lit 728, nat_lit 735, nat_lit 736], [nat_lit 907, nat_lit 908, nat_lit 909, nat_lit 915, nat_lit 916, nat_lit 917], [nat_lit 1074, nat_lit 1075, nat_lit 1081, nat_lit 1082]⟩,
  ⟨[nat_lit 722, nat_lit 723, nat_lit 730, nat_lit 731, nat_lit 737, nat_lit 738], [nat_lit 911, nat_lit 912, nat_lit 918, nat_lit 919], [nat_lit 1157, nat_lit 1158, nat_lit 1159, nat_lit 1160]⟩,
  ⟨[nat_lit 723, nat_lit 724, nat_lit 731, nat_lit 732, nat_lit 738, nat_lit 739], [nat_lit 911, nat_lit 912, nat_lit 913, nat_lit 918, nat_lit 919, nat_lit 920], [nat_lit 1077, nat_lit 1078, nat_lit 1083, nat_lit 1084]⟩,
  ⟨[nat_lit 724, nat_lit 725, nat_lit 732, nat_lit 733, nat_lit 739, nat_lit 740], [nat_lit 912, nat_lit 913, nat_lit 914, nat_lit 919, nat_lit 920, nat_lit 921], [nat_lit 1078, nat_lit 1079, nat_lit 1084, nat_lit 1085]⟩,
  ⟨[nat_lit 725, nat_lit 726, nat_lit 733, nat_lit 734, nat_lit 740, nat_lit 741], [nat_lit 913, nat_lit 914, nat_lit 915, nat_lit 920, nat_lit 921, nat_lit 922], [nat_lit 1079, nat_lit 1080, nat_lit 1085, nat_lit 1086]⟩,
  ⟨[nat_lit 726, nat_lit 727, nat_lit 734, nat_lit 735, nat_lit 741, nat_lit 742], [nat_lit 914, nat_lit 915, nat_lit 916, nat_lit 921, nat_lit 922, nat_lit 923], [nat_lit 1080, nat_lit 1081, nat_lit 1086, nat_lit 1087]⟩,
  ⟨[nat_lit 727, nat_lit 728, nat_lit 735, nat_lit 736, nat_lit 742, nat_lit 743], [nat_lit 915, nat_lit 916, nat_lit 917, nat_lit 922, nat_lit 923, nat_lit 924], [nat_lit 1081, nat_lit 1082, nat_lit 1087, nat_lit 1088]⟩,
  ⟨[nat_lit 730, nat_lit 731, nat_lit 737, nat_lit 738, nat_lit 744, nat_lit 745], [nat_lit 918, nat_lit 919, nat_lit 925, nat_lit 926], [nat_lit 1159, nat_lit 1160, nat_lit 1161, nat_lit 1162]⟩,
  ⟨[nat_lit 731, nat_lit 732, nat_lit 738, nat_lit 739, nat_lit 745, nat_lit 746], [nat_lit 918, nat_lit 919, nat_lit 920, nat_lit 925, nat_lit 926, nat_lit 927], [nat_lit 1083, nat_lit 1084, nat_lit 1089, nat_lit 1090]⟩,
  ⟨[nat_lit 732, nat_lit 733, nat_lit 739, nat_lit 740, nat_lit 746, nat_lit 747], [nat_lit 919, nat_lit 920, nat_lit 921, nat_lit 926, nat_lit 927, nat_lit 928], [nat_lit 1084, nat_lit 1085, nat_lit 1090, nat_lit 1091]⟩,
  ⟨[nat_lit 733, nat_lit 734, nat_lit 740, nat_lit 741, nat_lit 747, nat_lit 748], [nat_lit 920, nat_lit 921, nat_lit 922, nat_lit 927, nat_lit 928, nat_lit 929], [nat_lit 1085, nat_lit 1086, nat_lit 1091, nat_lit 1092]⟩,
  ⟨[nat_lit 734, nat_lit 735, nat_lit 741, nat_lit 742, nat_lit 748, nat_lit 749], [nat_lit 921, nat_lit 922, nat_lit 923, nat_lit 928, nat_lit 929, nat_lit 930], [nat_lit 1086, nat_lit 1087, nat_lit 1092, nat_lit 1093]⟩,
  ⟨[nat_lit 737, nat_lit 738, nat_lit 744, nat_lit 745, nat_lit 750, nat_lit 751], [nat_lit 925, nat_lit 926, nat_lit 931, nat_lit 932], [nat_lit 1161, nat_lit 1162, nat_lit 1163, nat_lit 1164]⟩,
  ⟨[nat_lit 738, nat_lit 739, nat_lit 745, nat_lit 746, nat_lit 751, nat_lit 752], [nat_lit 925, nat_lit 926, nat_lit 927, nat_lit 931, nat_lit 932, nat_lit 933], [nat_lit 1089, nat_lit 1090, nat_lit 1094, nat_lit 1095]⟩
]
theorem bankShard12_ok : checkCellList swarC bankSDepth bankSTree bankP bankRawCells12 bankCellW12 = true := by decide +kernel

end UL.Proof_clm_v4
