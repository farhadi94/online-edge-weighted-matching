import UL.Proof.clm_v4.SmallSeries
import UL.Proof.clm_v4.SmallCellsData
set_option autoImplicit false
set_option maxHeartbeats 16000000

namespace UL.Proof_clm_v4

def smallCellW01 : List CellW := [
  ⟨[nat_lit 288, nat_lit 289, nat_lit 293, nat_lit 294, nat_lit 298, nat_lit 299, nat_lit 305, nat_lit 306], [nat_lit 355, nat_lit 356, nat_lit 360, nat_lit 361], [nat_lit 450, nat_lit 451, nat_lit 453, nat_lit 454]⟩,
  ⟨[nat_lit 289, nat_lit 290, nat_lit 294, nat_lit 295, nat_lit 299, nat_lit 300, nat_lit 306, nat_lit 307], [nat_lit 355, nat_lit 356, nat_lit 357, nat_lit 360, nat_lit 361, nat_lit 362], [nat_lit 451, nat_lit 452, nat_lit 454, nat_lit 455]⟩,
  ⟨[nat_lit 290, nat_lit 291, nat_lit 295, nat_lit 296, nat_lit 300, nat_lit 301, nat_lit 307, nat_lit 308], [nat_lit 355, nat_lit 356, nat_lit 357, nat_lit 358, nat_lit 360, nat_lit 361, nat_lit 362, nat_lit 363], [nat_lit 403, nat_lit 404, nat_lit 408, nat_lit 409]⟩,
  ⟨[nat_lit 75, nat_lit 76, nat_lit 78, nat_lit 79, nat_lit 81, nat_lit 82, nat_lit 84, nat_lit 85, nat_lit 87, nat_lit 88, nat_lit 94, nat_lit 95], [nat_lit 148, nat_lit 149, nat_lit 150, nat_lit 151, nat_lit 152, nat_lit 153, nat_lit 155, nat_lit 156, nat_lit 157, nat_lit 158, nat_lit 159, nat_lit 160], [nat_lit 223, nat_lit 224, nat_lit 228, nat_lit 229]⟩,
  ⟨[nat_lit 76, nat_lit 77, nat_lit 79, nat_lit 80, nat_lit 82, nat_lit 83, nat_lit 85, nat_lit 86, nat_lit 88, nat_lit 89, nat_lit 95, nat_lit 96], [nat_lit 149, nat_lit 150, nat_lit 151, nat_lit 152, nat_lit 153, nat_lit 154, nat_lit 156, nat_lit 157, nat_lit 158, nat_lit 159, nat_lit 160, nat_lit 161], [nat_lit 224, nat_lit 225, nat_lit 229, nat_lit 230]⟩,
  ⟨[nat_lit 77, nat_lit 80, nat_lit 83, nat_lit 86, nat_lit 89, nat_lit 90, nat_lit 96, nat_lit 97], [nat_lit 150, nat_lit 151, nat_lit 152, nat_lit 153, nat_lit 154, nat_lit 157, nat_lit 158, nat_lit 159, nat_lit 160, nat_lit 161], [nat_lit 225, nat_lit 226, nat_lit 230, nat_lit 231]⟩,
  ⟨[nat_lit 90, nat_lit 91, nat_lit 97, nat_lit 98], [nat_lit 151, nat_lit 152, nat_lit 153, nat_lit 154, nat_lit 158, nat_lit 159, nat_lit 160, nat_lit 161], [nat_lit 226, nat_lit 227, nat_lit 231, nat_lit 232]⟩,
  ⟨[nat_lit 303, nat_lit 304, nat_lit 310, nat_lit 311], [nat_lit 358, nat_lit 359, nat_lit 363, nat_lit 364], [nat_lit 406, nat_lit 407, nat_lit 410, nat_lit 411]⟩,
  ⟨[nat_lit 78, nat_lit 79, nat_lit 81, nat_lit 82, nat_lit 84, nat_lit 85, nat_lit 87, nat_lit 88, nat_lit 94, nat_lit 95, nat_lit 101, nat_lit 102], [nat_lit 155, nat_lit 156, nat_lit 157, nat_lit 158, nat_lit 159, nat_lit 160, nat_lit 162, nat_lit 163, nat_lit 164, nat_lit 165, nat_lit 166, nat_lit 167], [nat_lit 228, nat_lit 229, nat_lit 233, nat_lit 234]⟩,
  ⟨[nat_lit 79, nat_lit 80, nat_lit 82, nat_lit 83, nat_lit 85, nat_lit 86, nat_lit 88, nat_lit 89, nat_lit 95, nat_lit 96, nat_lit 102, nat_lit 103], [nat_lit 156, nat_lit 157, nat_lit 158, nat_lit 159, nat_lit 160, nat_lit 161, nat_lit 163, nat_lit 164, nat_lit 165, nat_lit 166, nat_lit 167, nat_lit 168], [nat_lit 229, nat_lit 230, nat_lit 234, nat_lit 235]⟩,
  ⟨[nat_lit 80, nat_lit 83, nat_lit 86, nat_lit 89, nat_lit 90, nat_lit 96, nat_lit 97, nat_lit 103, nat_lit 104], [nat_lit 157, nat_lit 158, nat_lit 159, nat_lit 160, nat_lit 161, nat_lit 164, nat_lit 165, nat_lit 166, nat_lit 167, nat_lit 168], [nat_lit 230, nat_lit 231, nat_lit 235, nat_lit 236]⟩,
  ⟨[nat_lit 90, nat_lit 91, nat_lit 97, nat_lit 98, nat_lit 104, nat_lit 105], [nat_lit 158, nat_lit 159, nat_lit 160, nat_lit 161, nat_lit 165, nat_lit 166, nat_lit 167, nat_lit 168], [nat_lit 231, nat_lit 232, nat_lit 236, nat_lit 237]⟩,
  ⟨[nat_lit 293, nat_lit 294, nat_lit 298, nat_lit 299, nat_lit 305, nat_lit 306, nat_lit 312, nat_lit 313], [nat_lit 360, nat_lit 361, nat_lit 365, nat_lit 366], [nat_lit 453, nat_lit 454, nat_lit 456, nat_lit 457]⟩,
  ⟨[nat_lit 294, nat_lit 295, nat_lit 299, nat_lit 300, nat_lit 306, nat_lit 307, nat_lit 313, nat_lit 314], [nat_lit 360, nat_lit 361, nat_lit 362, nat_lit 365, nat_lit 366, nat_lit 367], [nat_lit 454, nat_lit 455, nat_lit 457, nat_lit 458]⟩
]
theorem smallShard01_ok : checkCellList swarC smallSDepth smallSTree smallP smallRawCells01 smallCellW01 = true := by decide +kernel

end UL.Proof_clm_v4
