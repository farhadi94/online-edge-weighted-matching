import UL.Proof.clm_v4.BankSeries
import UL.Proof.clm_v4.BankCellsData
set_option autoImplicit false
set_option maxHeartbeats 16000000

namespace UL.Proof_clm_v4

def bankCellW08 : List CellW := [
  ⟨[nat_lit 398, nat_lit 399, nat_lit 403, nat_lit 404, nat_lit 406, nat_lit 407, nat_lit 409, nat_lit 410], [nat_lit 515, nat_lit 516, nat_lit 517, nat_lit 518, nat_lit 520, nat_lit 521, nat_lit 522, nat_lit 523], [nat_lit 607, nat_lit 608, nat_lit 610, nat_lit 611]⟩,
  ⟨[nat_lit 399, nat_lit 400, nat_lit 404, nat_lit 405, nat_lit 407, nat_lit 408, nat_lit 410, nat_lit 411], [nat_lit 516, nat_lit 517, nat_lit 518, nat_lit 519, nat_lit 521, nat_lit 522, nat_lit 523, nat_lit 524], [nat_lit 608, nat_lit 609, nat_lit 611, nat_lit 612]⟩,
  ⟨[nat_lit 649, nat_lit 650, nat_lit 659, nat_lit 660, nat_lit 669, nat_lit 670], [nat_lit 840, nat_lit 841, nat_lit 850, nat_lit 851], [nat_lit 1141, nat_lit 1142, nat_lit 1143, nat_lit 1144]⟩,
  ⟨[nat_lit 650, nat_lit 651, nat_lit 660, nat_lit 661, nat_lit 670, nat_lit 671], [nat_lit 840, nat_lit 841, nat_lit 842, nat_lit 850, nat_lit 851, nat_lit 852], [nat_lit 1014, nat_lit 1015, nat_lit 1023, nat_lit 1024]⟩,
  ⟨[nat_lit 651, nat_lit 652, nat_lit 661, nat_lit 662, nat_lit 671, nat_lit 672], [nat_lit 841, nat_lit 842, nat_lit 843, nat_lit 851, nat_lit 852, nat_lit 853], [nat_lit 1015, nat_lit 1016, nat_lit 1024, nat_lit 1025]⟩,
  ⟨[nat_lit 652, nat_lit 653, nat_lit 662, nat_lit 663, nat_lit 672, nat_lit 673], [nat_lit 842, nat_lit 843, nat_lit 844, nat_lit 852, nat_lit 853, nat_lit 854], [nat_lit 1016, nat_lit 1017, nat_lit 1025, nat_lit 1026]⟩,
  ⟨[nat_lit 653, nat_lit 654, nat_lit 663, nat_lit 664, nat_lit 673, nat_lit 674], [nat_lit 843, nat_lit 844, nat_lit 845, nat_lit 853, nat_lit 854, nat_lit 855], [nat_lit 1017, nat_lit 1018, nat_lit 1026, nat_lit 1027]⟩,
  ⟨[nat_lit 654, nat_lit 655, nat_lit 664, nat_lit 665, nat_lit 674, nat_lit 675], [nat_lit 844, nat_lit 845, nat_lit 846, nat_lit 854, nat_lit 855, nat_lit 856], [nat_lit 1018, nat_lit 1019, nat_lit 1027, nat_lit 1028]⟩,
  ⟨[nat_lit 655, nat_lit 656, nat_lit 665, nat_lit 666, nat_lit 675, nat_lit 676], [nat_lit 845, nat_lit 846, nat_lit 847, nat_lit 855, nat_lit 856, nat_lit 857], [nat_lit 1019, nat_lit 1020, nat_lit 1028, nat_lit 1029]⟩,
  ⟨[nat_lit 656, nat_lit 657, nat_lit 666, nat_lit 667, nat_lit 676, nat_lit 677], [nat_lit 846, nat_lit 847, nat_lit 848, nat_lit 856, nat_lit 857, nat_lit 858], [nat_lit 1020, nat_lit 1021, nat_lit 1029, nat_lit 1030]⟩,
  ⟨[nat_lit 657, nat_lit 658, nat_lit 667, nat_lit 668, nat_lit 677, nat_lit 678], [nat_lit 847, nat_lit 848, nat_lit 849, nat_lit 857, nat_lit 858, nat_lit 859], [nat_lit 1021, nat_lit 1022, nat_lit 1030, nat_lit 1031]⟩,
  ⟨[nat_lit 659, nat_lit 660, nat_lit 669, nat_lit 670, nat_lit 679, nat_lit 680], [nat_lit 850, nat_lit 851, nat_lit 860, nat_lit 861], [nat_lit 1143, nat_lit 1144, nat_lit 1145, nat_lit 1146]⟩,
  ⟨[nat_lit 660, nat_lit 661, nat_lit 670, nat_lit 671, nat_lit 680, nat_lit 681], [nat_lit 850, nat_lit 851, nat_lit 852, nat_lit 860, nat_lit 861, nat_lit 862], [nat_lit 1023, nat_lit 1024, nat_lit 1032, nat_lit 1033]⟩,
  ⟨[nat_lit 661, nat_lit 662, nat_lit 671, nat_lit 672, nat_lit 681, nat_lit 682], [nat_lit 851, nat_lit 852, nat_lit 853, nat_lit 861, nat_lit 862, nat_lit 863], [nat_lit 1024, nat_lit 1025, nat_lit 1033, nat_lit 1034]⟩,
  ⟨[nat_lit 662, nat_lit 663, nat_lit 672, nat_lit 673, nat_lit 682, nat_lit 683], [nat_lit 852, nat_lit 853, nat_lit 854, nat_lit 862, nat_lit 863, nat_lit 864], [nat_lit 1025, nat_lit 1026, nat_lit 1034, nat_lit 1035]⟩
]
theorem bankShard08_ok : checkCellList swarC bankSDepth bankSTree bankP bankRawCells08 bankCellW08 = true := by decide +kernel

end UL.Proof_clm_v4
