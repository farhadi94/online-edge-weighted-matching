import UL.Proof.clm_v4.BankSeries
import UL.Proof.clm_v4.BankCellsData
set_option autoImplicit false
set_option maxHeartbeats 16000000

namespace UL.Proof_clm_v4

def bankCellW10 : List CellW := [
  ⟨[nat_lit 682, nat_lit 683, nat_lit 691, nat_lit 692, nat_lit 700, nat_lit 701], [nat_lit 871, nat_lit 872, nat_lit 873, nat_lit 880, nat_lit 881, nat_lit 882], [nat_lit 1042, nat_lit 1043, nat_lit 1050, nat_lit 1051]⟩,
  ⟨[nat_lit 683, nat_lit 684, nat_lit 692, nat_lit 693, nat_lit 701, nat_lit 702], [nat_lit 872, nat_lit 873, nat_lit 874, nat_lit 881, nat_lit 882, nat_lit 883], [nat_lit 1043, nat_lit 1044, nat_lit 1051, nat_lit 1052]⟩,
  ⟨[nat_lit 684, nat_lit 685, nat_lit 693, nat_lit 694, nat_lit 702, nat_lit 703], [nat_lit 873, nat_lit 874, nat_lit 875, nat_lit 882, nat_lit 883, nat_lit 884], [nat_lit 1044, nat_lit 1045, nat_lit 1052, nat_lit 1053]⟩,
  ⟨[nat_lit 685, nat_lit 686, nat_lit 694, nat_lit 695, nat_lit 703, nat_lit 704], [nat_lit 874, nat_lit 875, nat_lit 876, nat_lit 883, nat_lit 884, nat_lit 885], [nat_lit 1045, nat_lit 1046, nat_lit 1053, nat_lit 1054]⟩,
  ⟨[nat_lit 686, nat_lit 687, nat_lit 695, nat_lit 696, nat_lit 704, nat_lit 705], [nat_lit 875, nat_lit 876, nat_lit 877, nat_lit 884, nat_lit 885, nat_lit 886], [nat_lit 1046, nat_lit 1047, nat_lit 1054, nat_lit 1055]⟩,
  ⟨[nat_lit 688, nat_lit 689, nat_lit 697, nat_lit 698, nat_lit 706, nat_lit 707], [nat_lit 878, nat_lit 879, nat_lit 887, nat_lit 888], [nat_lit 1149, nat_lit 1150, nat_lit 1151, nat_lit 1152]⟩,
  ⟨[nat_lit 689, nat_lit 690, nat_lit 698, nat_lit 699, nat_lit 707, nat_lit 708], [nat_lit 878, nat_lit 879, nat_lit 880, nat_lit 887, nat_lit 888, nat_lit 889], [nat_lit 1048, nat_lit 1049, nat_lit 1056, nat_lit 1057]⟩,
  ⟨[nat_lit 690, nat_lit 691, nat_lit 699, nat_lit 700, nat_lit 708, nat_lit 709], [nat_lit 879, nat_lit 880, nat_lit 881, nat_lit 888, nat_lit 889, nat_lit 890], [nat_lit 1049, nat_lit 1050, nat_lit 1057, nat_lit 1058]⟩,
  ⟨[nat_lit 691, nat_lit 692, nat_lit 700, nat_lit 701, nat_lit 709, nat_lit 710], [nat_lit 880, nat_lit 881, nat_lit 882, nat_lit 889, nat_lit 890, nat_lit 891], [nat_lit 1050, nat_lit 1051, nat_lit 1058, nat_lit 1059]⟩,
  ⟨[nat_lit 692, nat_lit 693, nat_lit 701, nat_lit 702, nat_lit 710, nat_lit 711], [nat_lit 881, nat_lit 882, nat_lit 883, nat_lit 890, nat_lit 891, nat_lit 892], [nat_lit 1051, nat_lit 1052, nat_lit 1059, nat_lit 1060]⟩,
  ⟨[nat_lit 693, nat_lit 694, nat_lit 702, nat_lit 703, nat_lit 711, nat_lit 712], [nat_lit 882, nat_lit 883, nat_lit 884, nat_lit 891, nat_lit 892, nat_lit 893], [nat_lit 1052, nat_lit 1053, nat_lit 1060, nat_lit 1061]⟩,
  ⟨[nat_lit 694, nat_lit 695, nat_lit 703, nat_lit 704, nat_lit 712, nat_lit 713], [nat_lit 883, nat_lit 884, nat_lit 885, nat_lit 892, nat_lit 893, nat_lit 894], [nat_lit 1053, nat_lit 1054, nat_lit 1061, nat_lit 1062]⟩,
  ⟨[nat_lit 697, nat_lit 698, nat_lit 706, nat_lit 707, nat_lit 714, nat_lit 715], [nat_lit 887, nat_lit 888, nat_lit 895, nat_lit 896], [nat_lit 1151, nat_lit 1152, nat_lit 1153, nat_lit 1154]⟩,
  ⟨[nat_lit 698, nat_lit 699, nat_lit 707, nat_lit 708, nat_lit 715, nat_lit 716], [nat_lit 887, nat_lit 888, nat_lit 889, nat_lit 895, nat_lit 896, nat_lit 897], [nat_lit 1056, nat_lit 1057, nat_lit 1063, nat_lit 1064]⟩,
  ⟨[nat_lit 699, nat_lit 700, nat_lit 708, nat_lit 709, nat_lit 716, nat_lit 717], [nat_lit 888, nat_lit 889, nat_lit 890, nat_lit 896, nat_lit 897, nat_lit 898], [nat_lit 1057, nat_lit 1058, nat_lit 1064, nat_lit 1065]⟩
]
theorem bankShard10_ok : checkCellList swarC bankSDepth bankSTree bankP bankRawCells10 bankCellW10 = true := by decide +kernel

end UL.Proof_clm_v4
