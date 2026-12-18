import UL.Proof.clm_v4.SmallSeries
import UL.Proof.clm_v4.SmallCellsData
set_option autoImplicit false
set_option maxHeartbeats 16000000

namespace UL.Proof_clm_v4

def smallCellW05 : List CellW := [
  ⟨[nat_lit 310, nat_lit 311, nat_lit 317, nat_lit 318, nat_lit 326, nat_lit 327, nat_lit 335, nat_lit 336], [nat_lit 374, nat_lit 375, nat_lit 376, nat_lit 377, nat_lit 381, nat_lit 382, nat_lit 383, nat_lit 384], [nat_lit 419, nat_lit 420, nat_lit 426, nat_lit 427]⟩,
  ⟨[nat_lit 311, nat_lit 318, nat_lit 319, nat_lit 327, nat_lit 328, nat_lit 336, nat_lit 337], [nat_lit 375, nat_lit 376, nat_lit 377, nat_lit 382, nat_lit 383, nat_lit 384, nat_lit 385], [nat_lit 420, nat_lit 421, nat_lit 427, nat_lit 428]⟩,
  ⟨[nat_lit 319, nat_lit 320, nat_lit 328, nat_lit 329, nat_lit 337, nat_lit 338], [nat_lit 376, nat_lit 377, nat_lit 383, nat_lit 384, nat_lit 385, nat_lit 386], [nat_lit 421, nat_lit 422, nat_lit 428, nat_lit 429]⟩,
  ⟨[nat_lit 110, nat_lit 111, nat_lit 117, nat_lit 118, nat_lit 126, nat_lit 127, nat_lit 135, nat_lit 136, nat_lit 142, nat_lit 143, nat_lit 145, nat_lit 146], [nat_lit 209, nat_lit 210, nat_lit 211, nat_lit 212, nat_lit 213, nat_lit 214, nat_lit 216, nat_lit 217, nat_lit 218, nat_lit 219, nat_lit 220, nat_lit 221], [nat_lit 274, nat_lit 275, nat_lit 277, nat_lit 278]⟩,
  ⟨[nat_lit 111, nat_lit 112, nat_lit 118, nat_lit 119, nat_lit 127, nat_lit 128, nat_lit 136, nat_lit 137, nat_lit 143, nat_lit 144, nat_lit 146, nat_lit 147], [nat_lit 210, nat_lit 211, nat_lit 212, nat_lit 213, nat_lit 214, nat_lit 215, nat_lit 217, nat_lit 218, nat_lit 219, nat_lit 220, nat_lit 221, nat_lit 222], [nat_lit 275, nat_lit 276, nat_lit 278, nat_lit 279]⟩,
  ⟨[nat_lit 320, nat_lit 329, nat_lit 338, nat_lit 339, nat_lit 341, nat_lit 342], [nat_lit 384, nat_lit 385, nat_lit 386, nat_lit 387, nat_lit 388, nat_lit 389], [nat_lit 429, nat_lit 430, nat_lit 432, nat_lit 433]⟩,
  ⟨[nat_lit 339, nat_lit 340, nat_lit 342, nat_lit 343], [nat_lit 385, nat_lit 386, nat_lit 388, nat_lit 389], [nat_lit 430, nat_lit 431, nat_lit 433, nat_lit 434]⟩,
  ⟨[nat_lit 329, nat_lit 338, nat_lit 339, nat_lit 341, nat_lit 342, nat_lit 344, nat_lit 345], [nat_lit 387, nat_lit 388, nat_lit 389, nat_lit 390, nat_lit 391, nat_lit 392, nat_lit 393], [nat_lit 432, nat_lit 433, nat_lit 435, nat_lit 436]⟩,
  ⟨[nat_lit 339, nat_lit 340, nat_lit 342, nat_lit 343, nat_lit 345, nat_lit 346], [nat_lit 388, nat_lit 389, nat_lit 391, nat_lit 392, nat_lit 393, nat_lit 394], [nat_lit 433, nat_lit 434, nat_lit 436, nat_lit 437]⟩
]
theorem smallShard05_ok : checkCellList swarC smallSDepth smallSTree smallP smallRawCells05 smallCellW05 = true := by decide +kernel

end UL.Proof_clm_v4
