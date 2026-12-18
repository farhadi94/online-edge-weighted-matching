import UL.Proof.clm_v4.BankSeries
import UL.Proof.clm_v4.BankCellsData
set_option autoImplicit false
set_option maxHeartbeats 16000000

namespace UL.Proof_clm_v4

def bankCellW06 : List CellW := [
  ⟨[nat_lit 367, nat_lit 368, nat_lit 376, nat_lit 377, nat_lit 383, nat_lit 384, nat_lit 390, nat_lit 391], [nat_lit 484, nat_lit 485, nat_lit 486, nat_lit 487, nat_lit 493, nat_lit 494, nat_lit 495, nat_lit 496], [nat_lit 584, nat_lit 585, nat_lit 591, nat_lit 592]⟩,
  ⟨[nat_lit 368, nat_lit 369, nat_lit 377, nat_lit 378, nat_lit 384, nat_lit 385, nat_lit 391, nat_lit 392], [nat_lit 485, nat_lit 486, nat_lit 487, nat_lit 488, nat_lit 494, nat_lit 495, nat_lit 496, nat_lit 497], [nat_lit 585, nat_lit 586, nat_lit 592, nat_lit 593]⟩,
  ⟨[nat_lit 369, nat_lit 370, nat_lit 378, nat_lit 379, nat_lit 385, nat_lit 386, nat_lit 392, nat_lit 393], [nat_lit 486, nat_lit 487, nat_lit 488, nat_lit 489, nat_lit 495, nat_lit 496, nat_lit 497, nat_lit 498], [nat_lit 586, nat_lit 587, nat_lit 593, nat_lit 594]⟩,
  ⟨[nat_lit 370, nat_lit 371, nat_lit 379, nat_lit 380, nat_lit 386, nat_lit 387, nat_lit 393, nat_lit 394], [nat_lit 487, nat_lit 488, nat_lit 489, nat_lit 490, nat_lit 496, nat_lit 497, nat_lit 498, nat_lit 499], [nat_lit 587, nat_lit 588, nat_lit 594, nat_lit 595]⟩,
  ⟨[nat_lit 371, nat_lit 372, nat_lit 380, nat_lit 381, nat_lit 387, nat_lit 388, nat_lit 394, nat_lit 395], [nat_lit 488, nat_lit 489, nat_lit 490, nat_lit 491, nat_lit 497, nat_lit 498, nat_lit 499, nat_lit 500], [nat_lit 588, nat_lit 589, nat_lit 595, nat_lit 596]⟩,
  ⟨[nat_lit 631, nat_lit 632, nat_lit 639, nat_lit 640, nat_lit 649, nat_lit 650], [nat_lit 821, nat_lit 822, nat_lit 830, nat_lit 831], [nat_lit 1137, nat_lit 1138, nat_lit 1139, nat_lit 1140]⟩,
  ⟨[nat_lit 632, nat_lit 633, nat_lit 640, nat_lit 641, nat_lit 650, nat_lit 651], [nat_lit 821, nat_lit 822, nat_lit 823, nat_lit 830, nat_lit 831, nat_lit 832], [nat_lit 997, nat_lit 998, nat_lit 1005, nat_lit 1006]⟩,
  ⟨[nat_lit 633, nat_lit 634, nat_lit 641, nat_lit 642, nat_lit 651, nat_lit 652], [nat_lit 822, nat_lit 823, nat_lit 824, nat_lit 831, nat_lit 832, nat_lit 833], [nat_lit 998, nat_lit 999, nat_lit 1006, nat_lit 1007]⟩,
  ⟨[nat_lit 375, nat_lit 376, nat_lit 382, nat_lit 383, nat_lit 389, nat_lit 390, nat_lit 396, nat_lit 397], [nat_lit 492, nat_lit 493, nat_lit 494, nat_lit 495, nat_lit 501, nat_lit 502, nat_lit 503, nat_lit 504], [nat_lit 590, nat_lit 591, nat_lit 597, nat_lit 598]⟩,
  ⟨[nat_lit 376, nat_lit 377, nat_lit 383, nat_lit 384, nat_lit 390, nat_lit 391, nat_lit 397, nat_lit 398], [nat_lit 493, nat_lit 494, nat_lit 495, nat_lit 496, nat_lit 502, nat_lit 503, nat_lit 504, nat_lit 505], [nat_lit 591, nat_lit 592, nat_lit 598, nat_lit 599]⟩,
  ⟨[nat_lit 377, nat_lit 378, nat_lit 384, nat_lit 385, nat_lit 391, nat_lit 392, nat_lit 398, nat_lit 399], [nat_lit 494, nat_lit 495, nat_lit 496, nat_lit 497, nat_lit 503, nat_lit 504, nat_lit 505, nat_lit 506], [nat_lit 592, nat_lit 593, nat_lit 599, nat_lit 600]⟩,
  ⟨[nat_lit 378, nat_lit 379, nat_lit 385, nat_lit 386, nat_lit 392, nat_lit 393, nat_lit 399, nat_lit 400], [nat_lit 495, nat_lit 496, nat_lit 497, nat_lit 498, nat_lit 504, nat_lit 505, nat_lit 506, nat_lit 507], [nat_lit 593, nat_lit 594, nat_lit 600, nat_lit 601]⟩,
  ⟨[nat_lit 635, nat_lit 636, nat_lit 644, nat_lit 645, nat_lit 654, nat_lit 655], [nat_lit 825, nat_lit 826, nat_lit 827, nat_lit 834, nat_lit 835, nat_lit 836], [nat_lit 1000, nat_lit 1001, nat_lit 1009, nat_lit 1010]⟩,
  ⟨[nat_lit 636, nat_lit 637, nat_lit 645, nat_lit 646, nat_lit 655, nat_lit 656], [nat_lit 826, nat_lit 827, nat_lit 828, nat_lit 835, nat_lit 836, nat_lit 837], [nat_lit 1001, nat_lit 1002, nat_lit 1010, nat_lit 1011]⟩,
  ⟨[nat_lit 637, nat_lit 638, nat_lit 646, nat_lit 647, nat_lit 656, nat_lit 657], [nat_lit 827, nat_lit 828, nat_lit 829, nat_lit 836, nat_lit 837, nat_lit 838], [nat_lit 1002, nat_lit 1003, nat_lit 1011, nat_lit 1012]⟩
]
theorem bankShard06_ok : checkCellList swarC bankSDepth bankSTree bankP bankRawCells06 bankCellW06 = true := by decide +kernel

end UL.Proof_clm_v4
