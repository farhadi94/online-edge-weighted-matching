import UL.Proof.clm_v4.SmallSeries
import UL.Proof.clm_v4.SmallCellsData
set_option autoImplicit false
set_option maxHeartbeats 16000000

namespace UL.Proof_clm_v4

def smallCellW04 : List CellW := [
  ⟨[nat_lit 94, nat_lit 95, nat_lit 101, nat_lit 102, nat_lit 108, nat_lit 109, nat_lit 115, nat_lit 116, nat_lit 124, nat_lit 125, nat_lit 133, nat_lit 134], [nat_lit 187, nat_lit 188, nat_lit 189, nat_lit 190, nat_lit 191, nat_lit 192, nat_lit 198, nat_lit 199, nat_lit 200, nat_lit 201, nat_lit 202, nat_lit 203], [nat_lit 256, nat_lit 257, nat_lit 265, nat_lit 266]⟩,
  ⟨[nat_lit 95, nat_lit 96, nat_lit 102, nat_lit 103, nat_lit 109, nat_lit 110, nat_lit 116, nat_lit 117, nat_lit 125, nat_lit 126, nat_lit 134, nat_lit 135], [nat_lit 188, nat_lit 189, nat_lit 190, nat_lit 191, nat_lit 192, nat_lit 193, nat_lit 199, nat_lit 200, nat_lit 201, nat_lit 202, nat_lit 203, nat_lit 204], [nat_lit 257, nat_lit 258, nat_lit 266, nat_lit 267]⟩,
  ⟨[nat_lit 96, nat_lit 97, nat_lit 103, nat_lit 104, nat_lit 110, nat_lit 111, nat_lit 117, nat_lit 118, nat_lit 126, nat_lit 127, nat_lit 135, nat_lit 136], [nat_lit 189, nat_lit 190, nat_lit 191, nat_lit 192, nat_lit 193, nat_lit 194, nat_lit 200, nat_lit 201, nat_lit 202, nat_lit 203, nat_lit 204, nat_lit 205], [nat_lit 258, nat_lit 259, nat_lit 267, nat_lit 268]⟩,
  ⟨[nat_lit 97, nat_lit 98, nat_lit 104, nat_lit 105, nat_lit 111, nat_lit 112, nat_lit 118, nat_lit 119, nat_lit 127, nat_lit 128, nat_lit 136, nat_lit 137], [nat_lit 190, nat_lit 191, nat_lit 192, nat_lit 193, nat_lit 194, nat_lit 195, nat_lit 201, nat_lit 202, nat_lit 203, nat_lit 204, nat_lit 205, nat_lit 206], [nat_lit 259, nat_lit 260, nat_lit 268, nat_lit 269]⟩,
  ⟨[nat_lit 98, nat_lit 99, nat_lit 105, nat_lit 106, nat_lit 112, nat_lit 113, nat_lit 119, nat_lit 120, nat_lit 128, nat_lit 129, nat_lit 137, nat_lit 138], [nat_lit 191, nat_lit 192, nat_lit 193, nat_lit 194, nat_lit 195, nat_lit 196, nat_lit 202, nat_lit 203, nat_lit 204, nat_lit 205, nat_lit 206, nat_lit 207], [nat_lit 260, nat_lit 261, nat_lit 269, nat_lit 270]⟩,
  ⟨[nat_lit 99, nat_lit 100, nat_lit 106, nat_lit 107, nat_lit 113, nat_lit 114, nat_lit 120, nat_lit 121, nat_lit 129, nat_lit 130, nat_lit 138, nat_lit 139], [nat_lit 192, nat_lit 193, nat_lit 194, nat_lit 195, nat_lit 196, nat_lit 197, nat_lit 203, nat_lit 204, nat_lit 205, nat_lit 206, nat_lit 207, nat_lit 208], [nat_lit 261, nat_lit 262, nat_lit 270, nat_lit 271]⟩,
  ⟨[nat_lit 100, nat_lit 107, nat_lit 114, nat_lit 121, nat_lit 122, nat_lit 130, nat_lit 131, nat_lit 139, nat_lit 140], [nat_lit 193, nat_lit 194, nat_lit 195, nat_lit 196, nat_lit 197, nat_lit 204, nat_lit 205, nat_lit 206, nat_lit 207, nat_lit 208], [nat_lit 262, nat_lit 263, nat_lit 271, nat_lit 272]⟩,
  ⟨[nat_lit 122, nat_lit 123, nat_lit 131, nat_lit 132, nat_lit 140, nat_lit 141], [nat_lit 194, nat_lit 195, nat_lit 196, nat_lit 197, nat_lit 205, nat_lit 206, nat_lit 207, nat_lit 208], [nat_lit 263, nat_lit 264, nat_lit 272, nat_lit 273]⟩,
  ⟨[nat_lit 305, nat_lit 306, nat_lit 312, nat_lit 313, nat_lit 321, nat_lit 322, nat_lit 330, nat_lit 331], [nat_lit 371, nat_lit 372, nat_lit 378, nat_lit 379], [nat_lit 459, nat_lit 460, nat_lit 462, nat_lit 463]⟩,
  ⟨[nat_lit 306, nat_lit 307, nat_lit 313, nat_lit 314, nat_lit 322, nat_lit 323, nat_lit 331, nat_lit 332], [nat_lit 371, nat_lit 372, nat_lit 373, nat_lit 378, nat_lit 379, nat_lit 380], [nat_lit 460, nat_lit 461, nat_lit 463, nat_lit 464]⟩,
  ⟨[nat_lit 307, nat_lit 308, nat_lit 314, nat_lit 315, nat_lit 323, nat_lit 324, nat_lit 332, nat_lit 333], [nat_lit 371, nat_lit 372, nat_lit 373, nat_lit 374, nat_lit 378, nat_lit 379, nat_lit 380, nat_lit 381], [nat_lit 416, nat_lit 417, nat_lit 423, nat_lit 424]⟩,
  ⟨[nat_lit 308, nat_lit 309, nat_lit 315, nat_lit 316, nat_lit 324, nat_lit 325, nat_lit 333, nat_lit 334], [nat_lit 372, nat_lit 373, nat_lit 374, nat_lit 375, nat_lit 379, nat_lit 380, nat_lit 381, nat_lit 382], [nat_lit 417, nat_lit 418, nat_lit 424, nat_lit 425]⟩,
  ⟨[nat_lit 103, nat_lit 104, nat_lit 110, nat_lit 111, nat_lit 117, nat_lit 118, nat_lit 126, nat_lit 127, nat_lit 135, nat_lit 136, nat_lit 142, nat_lit 143], [nat_lit 200, nat_lit 201, nat_lit 202, nat_lit 203, nat_lit 204, nat_lit 205, nat_lit 209, nat_lit 210, nat_lit 211, nat_lit 212, nat_lit 213, nat_lit 214], [nat_lit 267, nat_lit 268, nat_lit 274, nat_lit 275]⟩,
  ⟨[nat_lit 104, nat_lit 105, nat_lit 111, nat_lit 112, nat_lit 118, nat_lit 119, nat_lit 127, nat_lit 128, nat_lit 136, nat_lit 137, nat_lit 143, nat_lit 144], [nat_lit 201, nat_lit 202, nat_lit 203, nat_lit 204, nat_lit 205, nat_lit 206, nat_lit 210, nat_lit 211, nat_lit 212, nat_lit 213, nat_lit 214, nat_lit 215], [nat_lit 268, nat_lit 269, nat_lit 275, nat_lit 276]⟩
]
theorem smallShard04_ok : checkCellList swarC smallSDepth smallSTree smallP smallRawCells04 smallCellW04 = true := by decide +kernel

end UL.Proof_clm_v4
