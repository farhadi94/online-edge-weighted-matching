import UL.Proof.clm_v4.BankSeries
import UL.Proof.clm_v4.BankCellsData
set_option autoImplicit false
set_option maxHeartbeats 16000000

namespace UL.Proof_clm_v4

def bankCellW05 : List CellW := [
  ⟨[nat_lit 351, nat_lit 352, nat_lit 360, nat_lit 361, nat_lit 369, nat_lit 370, nat_lit 378, nat_lit 379], [nat_lit 466, nat_lit 467, nat_lit 468, nat_lit 469, nat_lit 477, nat_lit 478, nat_lit 479, nat_lit 480], [nat_lit 570, nat_lit 571, nat_lit 579, nat_lit 580]⟩,
  ⟨[nat_lit 352, nat_lit 353, nat_lit 361, nat_lit 362, nat_lit 370, nat_lit 371, nat_lit 379, nat_lit 380], [nat_lit 467, nat_lit 468, nat_lit 469, nat_lit 470, nat_lit 478, nat_lit 479, nat_lit 480, nat_lit 481], [nat_lit 571, nat_lit 572, nat_lit 580, nat_lit 581]⟩,
  ⟨[nat_lit 353, nat_lit 354, nat_lit 362, nat_lit 363, nat_lit 371, nat_lit 372, nat_lit 380, nat_lit 381], [nat_lit 468, nat_lit 469, nat_lit 470, nat_lit 471, nat_lit 479, nat_lit 480, nat_lit 481, nat_lit 482], [nat_lit 572, nat_lit 573, nat_lit 581, nat_lit 582]⟩,
  ⟨[nat_lit 624, nat_lit 625, nat_lit 631, nat_lit 632, nat_lit 639, nat_lit 640], [nat_lit 814, nat_lit 815, nat_lit 821, nat_lit 822], [nat_lit 1135, nat_lit 1136, nat_lit 1137, nat_lit 1138]⟩,
  ⟨[nat_lit 625, nat_lit 626, nat_lit 632, nat_lit 633, nat_lit 640, nat_lit 641], [nat_lit 814, nat_lit 815, nat_lit 816, nat_lit 821, nat_lit 822, nat_lit 823], [nat_lit 991, nat_lit 992, nat_lit 997, nat_lit 998]⟩,
  ⟨[nat_lit 626, nat_lit 627, nat_lit 633, nat_lit 634, nat_lit 641, nat_lit 642], [nat_lit 815, nat_lit 816, nat_lit 817, nat_lit 822, nat_lit 823, nat_lit 824], [nat_lit 992, nat_lit 993, nat_lit 998, nat_lit 999]⟩,
  ⟨[nat_lit 357, nat_lit 358, nat_lit 366, nat_lit 367, nat_lit 375, nat_lit 376, nat_lit 382, nat_lit 383], [nat_lit 474, nat_lit 475, nat_lit 476, nat_lit 477, nat_lit 483, nat_lit 484, nat_lit 485, nat_lit 486], [nat_lit 576, nat_lit 577, nat_lit 583, nat_lit 584]⟩,
  ⟨[nat_lit 358, nat_lit 359, nat_lit 367, nat_lit 368, nat_lit 376, nat_lit 377, nat_lit 383, nat_lit 384], [nat_lit 475, nat_lit 476, nat_lit 477, nat_lit 478, nat_lit 484, nat_lit 485, nat_lit 486, nat_lit 487], [nat_lit 577, nat_lit 578, nat_lit 584, nat_lit 585]⟩,
  ⟨[nat_lit 359, nat_lit 360, nat_lit 368, nat_lit 369, nat_lit 377, nat_lit 378, nat_lit 384, nat_lit 385], [nat_lit 476, nat_lit 477, nat_lit 478, nat_lit 479, nat_lit 485, nat_lit 486, nat_lit 487, nat_lit 488], [nat_lit 578, nat_lit 579, nat_lit 585, nat_lit 586]⟩,
  ⟨[nat_lit 360, nat_lit 361, nat_lit 369, nat_lit 370, nat_lit 378, nat_lit 379, nat_lit 385, nat_lit 386], [nat_lit 477, nat_lit 478, nat_lit 479, nat_lit 480, nat_lit 486, nat_lit 487, nat_lit 488, nat_lit 489], [nat_lit 579, nat_lit 580, nat_lit 586, nat_lit 587]⟩,
  ⟨[nat_lit 361, nat_lit 362, nat_lit 370, nat_lit 371, nat_lit 379, nat_lit 380, nat_lit 386, nat_lit 387], [nat_lit 478, nat_lit 479, nat_lit 480, nat_lit 481, nat_lit 487, nat_lit 488, nat_lit 489, nat_lit 490], [nat_lit 580, nat_lit 581, nat_lit 587, nat_lit 588]⟩,
  ⟨[nat_lit 362, nat_lit 363, nat_lit 371, nat_lit 372, nat_lit 380, nat_lit 381, nat_lit 387, nat_lit 388], [nat_lit 479, nat_lit 480, nat_lit 481, nat_lit 482, nat_lit 488, nat_lit 489, nat_lit 490, nat_lit 491], [nat_lit 581, nat_lit 582, nat_lit 588, nat_lit 589]⟩,
  ⟨[nat_lit 629, nat_lit 630, nat_lit 636, nat_lit 637, nat_lit 645, nat_lit 646], [nat_lit 818, nat_lit 819, nat_lit 820, nat_lit 826, nat_lit 827, nat_lit 828], [nat_lit 994, nat_lit 995, nat_lit 1001, nat_lit 1002]⟩,
  ⟨[nat_lit 630, nat_lit 637, nat_lit 638, nat_lit 646, nat_lit 647], [nat_lit 819, nat_lit 820, nat_lit 827, nat_lit 828, nat_lit 829], [nat_lit 995, nat_lit 996, nat_lit 1002, nat_lit 1003]⟩,
  ⟨[nat_lit 366, nat_lit 367, nat_lit 375, nat_lit 376, nat_lit 382, nat_lit 383, nat_lit 389, nat_lit 390], [nat_lit 483, nat_lit 484, nat_lit 485, nat_lit 486, nat_lit 492, nat_lit 493, nat_lit 494, nat_lit 495], [nat_lit 583, nat_lit 584, nat_lit 590, nat_lit 591]⟩
]
theorem bankShard05_ok : checkCellList swarC bankSDepth bankSTree bankP bankRawCells05 bankCellW05 = true := by decide +kernel

end UL.Proof_clm_v4
