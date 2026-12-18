import UL.Proof.clm_v4.BankSeries
import UL.Proof.clm_v4.BankCellsData
set_option autoImplicit false
set_option maxHeartbeats 16000000

namespace UL.Proof_clm_v4

def bankCellW11 : List CellW := [
  ⟨[nat_lit 700, nat_lit 701, nat_lit 709, nat_lit 710, nat_lit 717, nat_lit 718], [nat_lit 889, nat_lit 890, nat_lit 891, nat_lit 897, nat_lit 898, nat_lit 899], [nat_lit 1058, nat_lit 1059, nat_lit 1065, nat_lit 1066]⟩,
  ⟨[nat_lit 701, nat_lit 702, nat_lit 710, nat_lit 711, nat_lit 718, nat_lit 719], [nat_lit 890, nat_lit 891, nat_lit 892, nat_lit 898, nat_lit 899, nat_lit 900], [nat_lit 1059, nat_lit 1060, nat_lit 1066, nat_lit 1067]⟩,
  ⟨[nat_lit 702, nat_lit 703, nat_lit 711, nat_lit 712, nat_lit 719, nat_lit 720], [nat_lit 891, nat_lit 892, nat_lit 893, nat_lit 899, nat_lit 900, nat_lit 901], [nat_lit 1060, nat_lit 1061, nat_lit 1067, nat_lit 1068]⟩,
  ⟨[nat_lit 703, nat_lit 704, nat_lit 712, nat_lit 713, nat_lit 720, nat_lit 721], [nat_lit 892, nat_lit 893, nat_lit 894, nat_lit 900, nat_lit 901, nat_lit 902], [nat_lit 1061, nat_lit 1062, nat_lit 1068, nat_lit 1069]⟩,
  ⟨[nat_lit 706, nat_lit 707, nat_lit 714, nat_lit 715, nat_lit 722, nat_lit 723], [nat_lit 895, nat_lit 896, nat_lit 903, nat_lit 904], [nat_lit 1153, nat_lit 1154, nat_lit 1155, nat_lit 1156]⟩,
  ⟨[nat_lit 707, nat_lit 708, nat_lit 715, nat_lit 716, nat_lit 723, nat_lit 724], [nat_lit 895, nat_lit 896, nat_lit 897, nat_lit 903, nat_lit 904, nat_lit 905], [nat_lit 1063, nat_lit 1064, nat_lit 1070, nat_lit 1071]⟩,
  ⟨[nat_lit 708, nat_lit 709, nat_lit 716, nat_lit 717, nat_lit 724, nat_lit 725], [nat_lit 896, nat_lit 897, nat_lit 898, nat_lit 904, nat_lit 905, nat_lit 906], [nat_lit 1064, nat_lit 1065, nat_lit 1071, nat_lit 1072]⟩,
  ⟨[nat_lit 709, nat_lit 710, nat_lit 717, nat_lit 718, nat_lit 725, nat_lit 726], [nat_lit 897, nat_lit 898, nat_lit 899, nat_lit 905, nat_lit 906, nat_lit 907], [nat_lit 1065, nat_lit 1066, nat_lit 1072, nat_lit 1073]⟩,
  ⟨[nat_lit 710, nat_lit 711, nat_lit 718, nat_lit 719, nat_lit 726, nat_lit 727], [nat_lit 898, nat_lit 899, nat_lit 900, nat_lit 906, nat_lit 907, nat_lit 908], [nat_lit 1066, nat_lit 1067, nat_lit 1073, nat_lit 1074]⟩,
  ⟨[nat_lit 711, nat_lit 712, nat_lit 719, nat_lit 720, nat_lit 727, nat_lit 728], [nat_lit 899, nat_lit 900, nat_lit 901, nat_lit 907, nat_lit 908, nat_lit 909], [nat_lit 1067, nat_lit 1068, nat_lit 1074, nat_lit 1075]⟩,
  ⟨[nat_lit 712, nat_lit 713, nat_lit 720, nat_lit 721, nat_lit 728, nat_lit 729], [nat_lit 900, nat_lit 901, nat_lit 902, nat_lit 908, nat_lit 909, nat_lit 910], [nat_lit 1068, nat_lit 1069, nat_lit 1075, nat_lit 1076]⟩,
  ⟨[nat_lit 714, nat_lit 715, nat_lit 722, nat_lit 723, nat_lit 730, nat_lit 731], [nat_lit 903, nat_lit 904, nat_lit 911, nat_lit 912], [nat_lit 1155, nat_lit 1156, nat_lit 1157, nat_lit 1158]⟩,
  ⟨[nat_lit 715, nat_lit 716, nat_lit 723, nat_lit 724, nat_lit 731, nat_lit 732], [nat_lit 903, nat_lit 904, nat_lit 905, nat_lit 911, nat_lit 912, nat_lit 913], [nat_lit 1070, nat_lit 1071, nat_lit 1077, nat_lit 1078]⟩,
  ⟨[nat_lit 716, nat_lit 717, nat_lit 724, nat_lit 725, nat_lit 732, nat_lit 733], [nat_lit 904, nat_lit 905, nat_lit 906, nat_lit 912, nat_lit 913, nat_lit 914], [nat_lit 1071, nat_lit 1072, nat_lit 1078, nat_lit 1079]⟩,
  ⟨[nat_lit 717, nat_lit 718, nat_lit 725, nat_lit 726, nat_lit 733, nat_lit 734], [nat_lit 905, nat_lit 906, nat_lit 907, nat_lit 913, nat_lit 914, nat_lit 915], [nat_lit 1072, nat_lit 1073, nat_lit 1079, nat_lit 1080]⟩
]
theorem bankShard11_ok : checkCellList swarC bankSDepth bankSTree bankP bankRawCells11 bankCellW11 = true := by decide +kernel

end UL.Proof_clm_v4
