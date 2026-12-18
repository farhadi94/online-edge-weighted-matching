import UL.Proof.clm_v4.BankSeries
import UL.Proof.clm_v4.BankCellsData
set_option autoImplicit false
set_option maxHeartbeats 16000000

namespace UL.Proof_clm_v4

def bankCellW07 : List CellW := [
  ⟨[nat_lit 638, nat_lit 647, nat_lit 648, nat_lit 657, nat_lit 658], [nat_lit 828, nat_lit 829, nat_lit 837, nat_lit 838, nat_lit 839], [nat_lit 1003, nat_lit 1004, nat_lit 1012, nat_lit 1013]⟩,
  ⟨[nat_lit 382, nat_lit 383, nat_lit 389, nat_lit 390, nat_lit 396, nat_lit 397, nat_lit 401, nat_lit 402], [nat_lit 501, nat_lit 502, nat_lit 503, nat_lit 504, nat_lit 508, nat_lit 509, nat_lit 510, nat_lit 511], [nat_lit 597, nat_lit 598, nat_lit 602, nat_lit 603]⟩,
  ⟨[nat_lit 383, nat_lit 384, nat_lit 390, nat_lit 391, nat_lit 397, nat_lit 398, nat_lit 402, nat_lit 403], [nat_lit 502, nat_lit 503, nat_lit 504, nat_lit 505, nat_lit 509, nat_lit 510, nat_lit 511, nat_lit 512], [nat_lit 598, nat_lit 599, nat_lit 603, nat_lit 604]⟩,
  ⟨[nat_lit 384, nat_lit 385, nat_lit 391, nat_lit 392, nat_lit 398, nat_lit 399, nat_lit 403, nat_lit 404], [nat_lit 503, nat_lit 504, nat_lit 505, nat_lit 506, nat_lit 510, nat_lit 511, nat_lit 512, nat_lit 513], [nat_lit 599, nat_lit 600, nat_lit 604, nat_lit 605]⟩,
  ⟨[nat_lit 385, nat_lit 386, nat_lit 392, nat_lit 393, nat_lit 399, nat_lit 400, nat_lit 404, nat_lit 405], [nat_lit 504, nat_lit 505, nat_lit 506, nat_lit 507, nat_lit 511, nat_lit 512, nat_lit 513, nat_lit 514], [nat_lit 600, nat_lit 601, nat_lit 605, nat_lit 606]⟩,
  ⟨[nat_lit 639, nat_lit 640, nat_lit 649, nat_lit 650, nat_lit 659, nat_lit 660], [nat_lit 830, nat_lit 831, nat_lit 840, nat_lit 841], [nat_lit 1139, nat_lit 1140, nat_lit 1141, nat_lit 1142]⟩,
  ⟨[nat_lit 640, nat_lit 641, nat_lit 650, nat_lit 651, nat_lit 660, nat_lit 661], [nat_lit 830, nat_lit 831, nat_lit 832, nat_lit 840, nat_lit 841, nat_lit 842], [nat_lit 1005, nat_lit 1006, nat_lit 1014, nat_lit 1015]⟩,
  ⟨[nat_lit 641, nat_lit 642, nat_lit 651, nat_lit 652, nat_lit 661, nat_lit 662], [nat_lit 831, nat_lit 832, nat_lit 833, nat_lit 841, nat_lit 842, nat_lit 843], [nat_lit 1006, nat_lit 1007, nat_lit 1015, nat_lit 1016]⟩,
  ⟨[nat_lit 642, nat_lit 643, nat_lit 652, nat_lit 653, nat_lit 662, nat_lit 663], [nat_lit 832, nat_lit 833, nat_lit 834, nat_lit 842, nat_lit 843, nat_lit 844], [nat_lit 1007, nat_lit 1008, nat_lit 1016, nat_lit 1017]⟩,
  ⟨[nat_lit 391, nat_lit 392, nat_lit 398, nat_lit 399, nat_lit 403, nat_lit 404, nat_lit 406, nat_lit 407], [nat_lit 510, nat_lit 511, nat_lit 512, nat_lit 513, nat_lit 515, nat_lit 516, nat_lit 517, nat_lit 518], [nat_lit 604, nat_lit 605, nat_lit 607, nat_lit 608]⟩,
  ⟨[nat_lit 392, nat_lit 393, nat_lit 399, nat_lit 400, nat_lit 404, nat_lit 405, nat_lit 407, nat_lit 408], [nat_lit 511, nat_lit 512, nat_lit 513, nat_lit 514, nat_lit 516, nat_lit 517, nat_lit 518, nat_lit 519], [nat_lit 605, nat_lit 606, nat_lit 608, nat_lit 609]⟩,
  ⟨[nat_lit 644, nat_lit 645, nat_lit 654, nat_lit 655, nat_lit 664, nat_lit 665], [nat_lit 834, nat_lit 835, nat_lit 836, nat_lit 844, nat_lit 845, nat_lit 846], [nat_lit 1009, nat_lit 1010, nat_lit 1018, nat_lit 1019]⟩,
  ⟨[nat_lit 645, nat_lit 646, nat_lit 655, nat_lit 656, nat_lit 665, nat_lit 666], [nat_lit 835, nat_lit 836, nat_lit 837, nat_lit 845, nat_lit 846, nat_lit 847], [nat_lit 1010, nat_lit 1011, nat_lit 1019, nat_lit 1020]⟩,
  ⟨[nat_lit 646, nat_lit 647, nat_lit 656, nat_lit 657, nat_lit 666, nat_lit 667], [nat_lit 836, nat_lit 837, nat_lit 838, nat_lit 846, nat_lit 847, nat_lit 848], [nat_lit 1011, nat_lit 1012, nat_lit 1020, nat_lit 1021]⟩,
  ⟨[nat_lit 647, nat_lit 648, nat_lit 657, nat_lit 658, nat_lit 667, nat_lit 668], [nat_lit 837, nat_lit 838, nat_lit 839, nat_lit 847, nat_lit 848, nat_lit 849], [nat_lit 1012, nat_lit 1013, nat_lit 1021, nat_lit 1022]⟩
]
theorem bankShard07_ok : checkCellList swarC bankSDepth bankSTree bankP bankRawCells07 bankCellW07 = true := by decide +kernel

end UL.Proof_clm_v4
