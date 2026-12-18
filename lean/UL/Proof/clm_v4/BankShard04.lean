import UL.Proof.clm_v4.BankSeries
import UL.Proof.clm_v4.BankCellsData
set_option autoImplicit false
set_option maxHeartbeats 16000000

namespace UL.Proof_clm_v4

def bankCellW04 : List CellW := [
  ⟨[nat_lit 620, nat_lit 621, nat_lit 625, nat_lit 626, nat_lit 632, nat_lit 633], [nat_lit 808, nat_lit 809, nat_lit 810, nat_lit 814, nat_lit 815, nat_lit 816], [nat_lit 986, nat_lit 987, nat_lit 991, nat_lit 992]⟩,
  ⟨[nat_lit 337, nat_lit 338, nat_lit 346, nat_lit 347, nat_lit 355, nat_lit 356, nat_lit 364, nat_lit 365], [nat_lit 450, nat_lit 451, nat_lit 452, nat_lit 453, nat_lit 461, nat_lit 462, nat_lit 463, nat_lit 464], [nat_lit 556, nat_lit 557, nat_lit 565, nat_lit 566]⟩,
  ⟨[nat_lit 338, nat_lit 339, nat_lit 347, nat_lit 348, nat_lit 356, nat_lit 357, nat_lit 365, nat_lit 366], [nat_lit 451, nat_lit 452, nat_lit 453, nat_lit 454, nat_lit 462, nat_lit 463, nat_lit 464, nat_lit 465], [nat_lit 557, nat_lit 558, nat_lit 566, nat_lit 567]⟩,
  ⟨[nat_lit 339, nat_lit 340, nat_lit 348, nat_lit 349, nat_lit 357, nat_lit 358, nat_lit 366, nat_lit 367], [nat_lit 452, nat_lit 453, nat_lit 454, nat_lit 455, nat_lit 463, nat_lit 464, nat_lit 465, nat_lit 466], [nat_lit 558, nat_lit 559, nat_lit 567, nat_lit 568]⟩,
  ⟨[nat_lit 340, nat_lit 341, nat_lit 349, nat_lit 350, nat_lit 358, nat_lit 359, nat_lit 367, nat_lit 368], [nat_lit 453, nat_lit 454, nat_lit 455, nat_lit 456, nat_lit 464, nat_lit 465, nat_lit 466, nat_lit 467], [nat_lit 559, nat_lit 560, nat_lit 568, nat_lit 569]⟩,
  ⟨[nat_lit 341, nat_lit 342, nat_lit 350, nat_lit 351, nat_lit 359, nat_lit 360, nat_lit 368, nat_lit 369], [nat_lit 454, nat_lit 455, nat_lit 456, nat_lit 457, nat_lit 465, nat_lit 466, nat_lit 467, nat_lit 468], [nat_lit 560, nat_lit 561, nat_lit 569, nat_lit 570]⟩,
  ⟨[nat_lit 342, nat_lit 343, nat_lit 351, nat_lit 352, nat_lit 360, nat_lit 361, nat_lit 369, nat_lit 370], [nat_lit 455, nat_lit 456, nat_lit 457, nat_lit 458, nat_lit 466, nat_lit 467, nat_lit 468, nat_lit 469], [nat_lit 561, nat_lit 562, nat_lit 570, nat_lit 571]⟩,
  ⟨[nat_lit 343, nat_lit 344, nat_lit 352, nat_lit 353, nat_lit 361, nat_lit 362, nat_lit 370, nat_lit 371], [nat_lit 456, nat_lit 457, nat_lit 458, nat_lit 459, nat_lit 467, nat_lit 468, nat_lit 469, nat_lit 470], [nat_lit 562, nat_lit 563, nat_lit 571, nat_lit 572]⟩,
  ⟨[nat_lit 344, nat_lit 345, nat_lit 353, nat_lit 354, nat_lit 362, nat_lit 363, nat_lit 371, nat_lit 372], [nat_lit 457, nat_lit 458, nat_lit 459, nat_lit 460, nat_lit 468, nat_lit 469, nat_lit 470, nat_lit 471], [nat_lit 563, nat_lit 564, nat_lit 572, nat_lit 573]⟩,
  ⟨[nat_lit 623, nat_lit 629, nat_lit 630, nat_lit 636, nat_lit 637], [nat_lit 812, nat_lit 813, nat_lit 818, nat_lit 819, nat_lit 820], [nat_lit 989, nat_lit 990, nat_lit 994, nat_lit 995]⟩,
  ⟨[nat_lit 346, nat_lit 347, nat_lit 355, nat_lit 356, nat_lit 364, nat_lit 365, nat_lit 373, nat_lit 374], [nat_lit 461, nat_lit 462, nat_lit 463, nat_lit 464, nat_lit 472, nat_lit 473, nat_lit 474, nat_lit 475], [nat_lit 565, nat_lit 566, nat_lit 574, nat_lit 575]⟩,
  ⟨[nat_lit 347, nat_lit 348, nat_lit 356, nat_lit 357, nat_lit 365, nat_lit 366, nat_lit 374, nat_lit 375], [nat_lit 462, nat_lit 463, nat_lit 464, nat_lit 465, nat_lit 473, nat_lit 474, nat_lit 475, nat_lit 476], [nat_lit 566, nat_lit 567, nat_lit 575, nat_lit 576]⟩,
  ⟨[nat_lit 348, nat_lit 349, nat_lit 357, nat_lit 358, nat_lit 366, nat_lit 367, nat_lit 375, nat_lit 376], [nat_lit 463, nat_lit 464, nat_lit 465, nat_lit 466, nat_lit 474, nat_lit 475, nat_lit 476, nat_lit 477], [nat_lit 567, nat_lit 568, nat_lit 576, nat_lit 577]⟩,
  ⟨[nat_lit 349, nat_lit 350, nat_lit 358, nat_lit 359, nat_lit 367, nat_lit 368, nat_lit 376, nat_lit 377], [nat_lit 464, nat_lit 465, nat_lit 466, nat_lit 467, nat_lit 475, nat_lit 476, nat_lit 477, nat_lit 478], [nat_lit 568, nat_lit 569, nat_lit 577, nat_lit 578]⟩,
  ⟨[nat_lit 350, nat_lit 351, nat_lit 359, nat_lit 360, nat_lit 368, nat_lit 369, nat_lit 377, nat_lit 378], [nat_lit 465, nat_lit 466, nat_lit 467, nat_lit 468, nat_lit 476, nat_lit 477, nat_lit 478, nat_lit 479], [nat_lit 569, nat_lit 570, nat_lit 578, nat_lit 579]⟩
]
theorem bankShard04_ok : checkCellList swarC bankSDepth bankSTree bankP bankRawCells04 bankCellW04 = true := by decide +kernel

end UL.Proof_clm_v4
