import UL.Proof.clm_v4.SmallSeries
import UL.Proof.clm_v4.SmallCellsData
set_option autoImplicit false
set_option maxHeartbeats 16000000

namespace UL.Proof_clm_v4

def smallCellW00 : List CellW := [
  ⟨[nat_lit 280, nat_lit 281, nat_lit 282, nat_lit 283, nat_lit 285, nat_lit 286], [nat_lit 347, nat_lit 348], [nat_lit 438, nat_lit 439, nat_lit 441, nat_lit 442]⟩,
  ⟨[nat_lit 283, nat_lit 284, nat_lit 286, nat_lit 287], [nat_lit 347, nat_lit 348], [nat_lit 439, nat_lit 440, nat_lit 442, nat_lit 443]⟩,
  ⟨[nat_lit 284, nat_lit 287], [nat_lit 347, nat_lit 348], [nat_lit 395, nat_lit 396]⟩,
  ⟨[nat_lit 281, nat_lit 282, nat_lit 283, nat_lit 285, nat_lit 286, nat_lit 288, nat_lit 289], [nat_lit 348, nat_lit 349, nat_lit 350], [nat_lit 441, nat_lit 442, nat_lit 444, nat_lit 445]⟩,
  ⟨[nat_lit 283, nat_lit 284, nat_lit 286, nat_lit 287, nat_lit 289, nat_lit 290], [nat_lit 348, nat_lit 349, nat_lit 350, nat_lit 351], [nat_lit 442, nat_lit 443, nat_lit 445, nat_lit 446]⟩,
  ⟨[nat_lit 284, nat_lit 287, nat_lit 290], [nat_lit 348, nat_lit 349, nat_lit 350, nat_lit 351], [nat_lit 396, nat_lit 397]⟩,
  ⟨[nat_lit 282, nat_lit 283, nat_lit 285, nat_lit 286, nat_lit 288, nat_lit 289, nat_lit 293, nat_lit 294], [nat_lit 349, nat_lit 350, nat_lit 352, nat_lit 353], [nat_lit 444, nat_lit 445, nat_lit 447, nat_lit 448]⟩,
  ⟨[nat_lit 283, nat_lit 284, nat_lit 286, nat_lit 287, nat_lit 289, nat_lit 290, nat_lit 294, nat_lit 295], [nat_lit 349, nat_lit 350, nat_lit 351, nat_lit 352, nat_lit 353, nat_lit 354], [nat_lit 445, nat_lit 446, nat_lit 448, nat_lit 449]⟩,
  ⟨[nat_lit 284, nat_lit 287, nat_lit 290, nat_lit 291, nat_lit 295, nat_lit 296], [nat_lit 349, nat_lit 350, nat_lit 351, nat_lit 352, nat_lit 353, nat_lit 354], [nat_lit 397, nat_lit 398, nat_lit 400, nat_lit 401]⟩,
  ⟨[nat_lit 291, nat_lit 292, nat_lit 296, nat_lit 297], [nat_lit 350, nat_lit 351, nat_lit 353, nat_lit 354], [nat_lit 398, nat_lit 399, nat_lit 401, nat_lit 402]⟩,
  ⟨[nat_lit 285, nat_lit 286, nat_lit 288, nat_lit 289, nat_lit 293, nat_lit 294, nat_lit 298, nat_lit 299], [nat_lit 352, nat_lit 353, nat_lit 355, nat_lit 356], [nat_lit 447, nat_lit 448, nat_lit 450, nat_lit 451]⟩,
  ⟨[nat_lit 286, nat_lit 287, nat_lit 289, nat_lit 290, nat_lit 294, nat_lit 295, nat_lit 299, nat_lit 300], [nat_lit 352, nat_lit 353, nat_lit 354, nat_lit 355, nat_lit 356, nat_lit 357], [nat_lit 448, nat_lit 449, nat_lit 451, nat_lit 452]⟩,
  ⟨[nat_lit 287, nat_lit 290, nat_lit 291, nat_lit 295, nat_lit 296, nat_lit 300, nat_lit 301], [nat_lit 352, nat_lit 353, nat_lit 354, nat_lit 355, nat_lit 356, nat_lit 357, nat_lit 358], [nat_lit 400, nat_lit 401, nat_lit 403, nat_lit 404]⟩,
  ⟨[nat_lit 291, nat_lit 292, nat_lit 296, nat_lit 297, nat_lit 301, nat_lit 302], [nat_lit 353, nat_lit 354, nat_lit 356, nat_lit 357, nat_lit 358, nat_lit 359], [nat_lit 401, nat_lit 402, nat_lit 404, nat_lit 405]⟩
]
theorem smallShard00_ok : checkCellList swarC smallSDepth smallSTree smallP smallRawCells00 smallCellW00 = true := by decide +kernel

end UL.Proof_clm_v4
