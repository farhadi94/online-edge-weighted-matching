import UL.Proof.clm_v4.BankSeries
import UL.Proof.clm_v4.BankCellsData
set_option autoImplicit false
set_option maxHeartbeats 16000000

namespace UL.Proof_clm_v4

def bankCellW09 : List CellW := [
  ⟨[nat_lit 663, nat_lit 664, nat_lit 673, nat_lit 674, nat_lit 683, nat_lit 684], [nat_lit 853, nat_lit 854, nat_lit 855, nat_lit 863, nat_lit 864, nat_lit 865], [nat_lit 1026, nat_lit 1027, nat_lit 1035, nat_lit 1036]⟩,
  ⟨[nat_lit 664, nat_lit 665, nat_lit 674, nat_lit 675, nat_lit 684, nat_lit 685], [nat_lit 854, nat_lit 855, nat_lit 856, nat_lit 864, nat_lit 865, nat_lit 866], [nat_lit 1027, nat_lit 1028, nat_lit 1036, nat_lit 1037]⟩,
  ⟨[nat_lit 665, nat_lit 666, nat_lit 675, nat_lit 676, nat_lit 685, nat_lit 686], [nat_lit 855, nat_lit 856, nat_lit 857, nat_lit 865, nat_lit 866, nat_lit 867], [nat_lit 1028, nat_lit 1029, nat_lit 1037, nat_lit 1038]⟩,
  ⟨[nat_lit 666, nat_lit 667, nat_lit 676, nat_lit 677, nat_lit 686, nat_lit 687], [nat_lit 856, nat_lit 857, nat_lit 858, nat_lit 866, nat_lit 867, nat_lit 868], [nat_lit 1029, nat_lit 1030, nat_lit 1038, nat_lit 1039]⟩,
  ⟨[nat_lit 669, nat_lit 670, nat_lit 679, nat_lit 680, nat_lit 688, nat_lit 689], [nat_lit 860, nat_lit 861, nat_lit 869, nat_lit 870], [nat_lit 1145, nat_lit 1146, nat_lit 1147, nat_lit 1148]⟩,
  ⟨[nat_lit 670, nat_lit 671, nat_lit 680, nat_lit 681, nat_lit 689, nat_lit 690], [nat_lit 860, nat_lit 861, nat_lit 862, nat_lit 869, nat_lit 870, nat_lit 871], [nat_lit 1032, nat_lit 1033, nat_lit 1040, nat_lit 1041]⟩,
  ⟨[nat_lit 671, nat_lit 672, nat_lit 681, nat_lit 682, nat_lit 690, nat_lit 691], [nat_lit 861, nat_lit 862, nat_lit 863, nat_lit 870, nat_lit 871, nat_lit 872], [nat_lit 1033, nat_lit 1034, nat_lit 1041, nat_lit 1042]⟩,
  ⟨[nat_lit 672, nat_lit 673, nat_lit 682, nat_lit 683, nat_lit 691, nat_lit 692], [nat_lit 862, nat_lit 863, nat_lit 864, nat_lit 871, nat_lit 872, nat_lit 873], [nat_lit 1034, nat_lit 1035, nat_lit 1042, nat_lit 1043]⟩,
  ⟨[nat_lit 673, nat_lit 674, nat_lit 683, nat_lit 684, nat_lit 692, nat_lit 693], [nat_lit 863, nat_lit 864, nat_lit 865, nat_lit 872, nat_lit 873, nat_lit 874], [nat_lit 1035, nat_lit 1036, nat_lit 1043, nat_lit 1044]⟩,
  ⟨[nat_lit 674, nat_lit 675, nat_lit 684, nat_lit 685, nat_lit 693, nat_lit 694], [nat_lit 864, nat_lit 865, nat_lit 866, nat_lit 873, nat_lit 874, nat_lit 875], [nat_lit 1036, nat_lit 1037, nat_lit 1044, nat_lit 1045]⟩,
  ⟨[nat_lit 675, nat_lit 676, nat_lit 685, nat_lit 686, nat_lit 694, nat_lit 695], [nat_lit 865, nat_lit 866, nat_lit 867, nat_lit 874, nat_lit 875, nat_lit 876], [nat_lit 1037, nat_lit 1038, nat_lit 1045, nat_lit 1046]⟩,
  ⟨[nat_lit 676, nat_lit 677, nat_lit 686, nat_lit 687, nat_lit 695, nat_lit 696], [nat_lit 866, nat_lit 867, nat_lit 868, nat_lit 875, nat_lit 876, nat_lit 877], [nat_lit 1038, nat_lit 1039, nat_lit 1046, nat_lit 1047]⟩,
  ⟨[nat_lit 679, nat_lit 680, nat_lit 688, nat_lit 689, nat_lit 697, nat_lit 698], [nat_lit 869, nat_lit 870, nat_lit 878, nat_lit 879], [nat_lit 1147, nat_lit 1148, nat_lit 1149, nat_lit 1150]⟩,
  ⟨[nat_lit 680, nat_lit 681, nat_lit 689, nat_lit 690, nat_lit 698, nat_lit 699], [nat_lit 869, nat_lit 870, nat_lit 871, nat_lit 878, nat_lit 879, nat_lit 880], [nat_lit 1040, nat_lit 1041, nat_lit 1048, nat_lit 1049]⟩,
  ⟨[nat_lit 681, nat_lit 682, nat_lit 690, nat_lit 691, nat_lit 699, nat_lit 700], [nat_lit 870, nat_lit 871, nat_lit 872, nat_lit 879, nat_lit 880, nat_lit 881], [nat_lit 1041, nat_lit 1042, nat_lit 1049, nat_lit 1050]⟩
]
theorem bankShard09_ok : checkCellList swarC bankSDepth bankSTree bankP bankRawCells09 bankCellW09 = true := by decide +kernel

end UL.Proof_clm_v4
