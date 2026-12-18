import UL.Proof.clm_v4.BankSeries
import UL.Proof.clm_v4.BankCellsData
set_option autoImplicit false
set_option maxHeartbeats 16000000

namespace UL.Proof_clm_v4

def bankCellW14 : List CellW := [
  ⟨[nat_lit 759, nat_lit 760, nat_lit 765, nat_lit 766, nat_lit 770, nat_lit 771], [nat_lit 945, nat_lit 946, nat_lit 947, nat_lit 950, nat_lit 951, nat_lit 952], [nat_lit 1106, nat_lit 1107, nat_lit 1110, nat_lit 1111]⟩,
  ⟨[nat_lit 762, nat_lit 763, nat_lit 767, nat_lit 768, nat_lit 772, nat_lit 773], [nat_lit 948, nat_lit 949, nat_lit 953, nat_lit 954], [nat_lit 1169, nat_lit 1170, nat_lit 1171, nat_lit 1172]⟩,
  ⟨[nat_lit 763, nat_lit 764, nat_lit 768, nat_lit 769, nat_lit 773, nat_lit 774], [nat_lit 948, nat_lit 949, nat_lit 950, nat_lit 953, nat_lit 954, nat_lit 955], [nat_lit 1108, nat_lit 1109, nat_lit 1112, nat_lit 1113]⟩,
  ⟨[nat_lit 764, nat_lit 765, nat_lit 769, nat_lit 770, nat_lit 774, nat_lit 775], [nat_lit 949, nat_lit 950, nat_lit 951, nat_lit 954, nat_lit 955, nat_lit 956], [nat_lit 1109, nat_lit 1110, nat_lit 1113, nat_lit 1114]⟩,
  ⟨[nat_lit 765, nat_lit 766, nat_lit 770, nat_lit 771, nat_lit 775, nat_lit 776], [nat_lit 950, nat_lit 951, nat_lit 952, nat_lit 955, nat_lit 956, nat_lit 957], [nat_lit 1110, nat_lit 1111, nat_lit 1114, nat_lit 1115]⟩,
  ⟨[nat_lit 767, nat_lit 768, nat_lit 772, nat_lit 773, nat_lit 777, nat_lit 778], [nat_lit 953, nat_lit 954, nat_lit 958, nat_lit 959], [nat_lit 1171, nat_lit 1172, nat_lit 1173, nat_lit 1174]⟩,
  ⟨[nat_lit 768, nat_lit 769, nat_lit 773, nat_lit 774, nat_lit 778, nat_lit 779], [nat_lit 953, nat_lit 954, nat_lit 955, nat_lit 958, nat_lit 959, nat_lit 960], [nat_lit 1112, nat_lit 1113, nat_lit 1116, nat_lit 1117]⟩,
  ⟨[nat_lit 769, nat_lit 770, nat_lit 774, nat_lit 775, nat_lit 779, nat_lit 780], [nat_lit 954, nat_lit 955, nat_lit 956, nat_lit 959, nat_lit 960, nat_lit 961], [nat_lit 1113, nat_lit 1114, nat_lit 1117, nat_lit 1118]⟩,
  ⟨[nat_lit 772, nat_lit 773, nat_lit 777, nat_lit 778, nat_lit 781, nat_lit 782], [nat_lit 958, nat_lit 959, nat_lit 962, nat_lit 963], [nat_lit 1173, nat_lit 1174, nat_lit 1175, nat_lit 1176]⟩,
  ⟨[nat_lit 773, nat_lit 774, nat_lit 778, nat_lit 779, nat_lit 782, nat_lit 783], [nat_lit 958, nat_lit 959, nat_lit 960, nat_lit 962, nat_lit 963, nat_lit 964], [nat_lit 1116, nat_lit 1117, nat_lit 1119, nat_lit 1120]⟩,
  ⟨[nat_lit 774, nat_lit 775, nat_lit 779, nat_lit 780, nat_lit 783, nat_lit 784], [nat_lit 959, nat_lit 960, nat_lit 961, nat_lit 963, nat_lit 964, nat_lit 965], [nat_lit 1117, nat_lit 1118, nat_lit 1120, nat_lit 1121]⟩,
  ⟨[nat_lit 777, nat_lit 778, nat_lit 781, nat_lit 782, nat_lit 785, nat_lit 786], [nat_lit 962, nat_lit 963, nat_lit 966, nat_lit 967], [nat_lit 1175, nat_lit 1176, nat_lit 1177, nat_lit 1178]⟩,
  ⟨[nat_lit 778, nat_lit 779, nat_lit 782, nat_lit 783, nat_lit 786, nat_lit 787], [nat_lit 962, nat_lit 963, nat_lit 964, nat_lit 966, nat_lit 967, nat_lit 968], [nat_lit 1119, nat_lit 1120, nat_lit 1122, nat_lit 1123]⟩,
  ⟨[nat_lit 779, nat_lit 780, nat_lit 783, nat_lit 784, nat_lit 787, nat_lit 788], [nat_lit 963, nat_lit 964, nat_lit 965, nat_lit 967, nat_lit 968, nat_lit 969], [nat_lit 1120, nat_lit 1121, nat_lit 1123, nat_lit 1124]⟩,
  ⟨[nat_lit 781, nat_lit 782, nat_lit 785, nat_lit 786, nat_lit 789, nat_lit 790], [nat_lit 966, nat_lit 967, nat_lit 970, nat_lit 971], [nat_lit 1177, nat_lit 1178, nat_lit 1179, nat_lit 1180]⟩
]
theorem bankShard14_ok : checkCellList swarC bankSDepth bankSTree bankP bankRawCells14 bankCellW14 = true := by decide +kernel

end UL.Proof_clm_v4
