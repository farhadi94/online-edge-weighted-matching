import UL.Proof.clm_v4.BankSeries
import UL.Proof.clm_v4.BankCellsData
set_option autoImplicit false
set_option maxHeartbeats 16000000

namespace UL.Proof_clm_v4

def bankCellW03 : List CellW := [
  ⟨[nat_lit 173, nat_lit 174, nat_lit 180, nat_lit 181, nat_lit 187, nat_lit 188, nat_lit 192, nat_lit 193, nat_lit 197, nat_lit 198, nat_lit 200, nat_lit 201], [nat_lit 250, nat_lit 251, nat_lit 252, nat_lit 253, nat_lit 254, nat_lit 255, nat_lit 257, nat_lit 258, nat_lit 259, nat_lit 260, nat_lit 261, nat_lit 262], [nat_lit 297, nat_lit 298, nat_lit 300, nat_lit 301]⟩,
  ⟨[nat_lit 174, nat_lit 175, nat_lit 181, nat_lit 182, nat_lit 188, nat_lit 189, nat_lit 193, nat_lit 194, nat_lit 198, nat_lit 199, nat_lit 201, nat_lit 202], [nat_lit 251, nat_lit 252, nat_lit 253, nat_lit 254, nat_lit 255, nat_lit 256, nat_lit 258, nat_lit 259, nat_lit 260, nat_lit 261, nat_lit 262, nat_lit 263], [nat_lit 298, nat_lit 299, nat_lit 301, nat_lit 302]⟩,
  ⟨[nat_lit 322, nat_lit 323, nat_lit 331, nat_lit 332, nat_lit 340, nat_lit 341, nat_lit 349, nat_lit 350], [nat_lit 435, nat_lit 436, nat_lit 437, nat_lit 438, nat_lit 444, nat_lit 445, nat_lit 446, nat_lit 447], [nat_lit 545, nat_lit 546, nat_lit 552, nat_lit 553]⟩,
  ⟨[nat_lit 323, nat_lit 324, nat_lit 332, nat_lit 333, nat_lit 341, nat_lit 342, nat_lit 350, nat_lit 351], [nat_lit 436, nat_lit 437, nat_lit 438, nat_lit 439, nat_lit 445, nat_lit 446, nat_lit 447, nat_lit 448], [nat_lit 546, nat_lit 547, nat_lit 553, nat_lit 554]⟩,
  ⟨[nat_lit 324, nat_lit 325, nat_lit 333, nat_lit 334, nat_lit 342, nat_lit 343, nat_lit 351, nat_lit 352], [nat_lit 437, nat_lit 438, nat_lit 439, nat_lit 440, nat_lit 446, nat_lit 447, nat_lit 448, nat_lit 449], [nat_lit 547, nat_lit 548, nat_lit 554, nat_lit 555]⟩,
  ⟨[nat_lit 618, nat_lit 622, nat_lit 623, nat_lit 628, nat_lit 629], [nat_lit 806, nat_lit 807, nat_lit 811, nat_lit 812, nat_lit 813], [nat_lit 984, nat_lit 985, nat_lit 988, nat_lit 989]⟩,
  ⟨[nat_lit 180, nat_lit 181, nat_lit 187, nat_lit 188, nat_lit 192, nat_lit 193, nat_lit 197, nat_lit 198, nat_lit 200, nat_lit 201, nat_lit 203, nat_lit 204], [nat_lit 257, nat_lit 258, nat_lit 259, nat_lit 260, nat_lit 261, nat_lit 262, nat_lit 264, nat_lit 265, nat_lit 266, nat_lit 267, nat_lit 268, nat_lit 269], [nat_lit 300, nat_lit 301, nat_lit 303, nat_lit 304]⟩,
  ⟨[nat_lit 181, nat_lit 182, nat_lit 188, nat_lit 189, nat_lit 193, nat_lit 194, nat_lit 198, nat_lit 199, nat_lit 201, nat_lit 202, nat_lit 204, nat_lit 205], [nat_lit 258, nat_lit 259, nat_lit 260, nat_lit 261, nat_lit 262, nat_lit 263, nat_lit 265, nat_lit 266, nat_lit 267, nat_lit 268, nat_lit 269, nat_lit 270], [nat_lit 301, nat_lit 302, nat_lit 304, nat_lit 305]⟩,
  ⟨[nat_lit 328, nat_lit 329, nat_lit 337, nat_lit 338, nat_lit 346, nat_lit 347, nat_lit 355, nat_lit 356], [nat_lit 441, nat_lit 442, nat_lit 443, nat_lit 444, nat_lit 450, nat_lit 451, nat_lit 452, nat_lit 453], [nat_lit 549, nat_lit 550, nat_lit 556, nat_lit 557]⟩,
  ⟨[nat_lit 329, nat_lit 330, nat_lit 338, nat_lit 339, nat_lit 347, nat_lit 348, nat_lit 356, nat_lit 357], [nat_lit 442, nat_lit 443, nat_lit 444, nat_lit 445, nat_lit 451, nat_lit 452, nat_lit 453, nat_lit 454], [nat_lit 550, nat_lit 551, nat_lit 557, nat_lit 558]⟩,
  ⟨[nat_lit 330, nat_lit 331, nat_lit 339, nat_lit 340, nat_lit 348, nat_lit 349, nat_lit 357, nat_lit 358], [nat_lit 443, nat_lit 444, nat_lit 445, nat_lit 446, nat_lit 452, nat_lit 453, nat_lit 454, nat_lit 455], [nat_lit 551, nat_lit 552, nat_lit 558, nat_lit 559]⟩,
  ⟨[nat_lit 331, nat_lit 332, nat_lit 340, nat_lit 341, nat_lit 349, nat_lit 350, nat_lit 358, nat_lit 359], [nat_lit 444, nat_lit 445, nat_lit 446, nat_lit 447, nat_lit 453, nat_lit 454, nat_lit 455, nat_lit 456], [nat_lit 552, nat_lit 553, nat_lit 559, nat_lit 560]⟩,
  ⟨[nat_lit 332, nat_lit 333, nat_lit 341, nat_lit 342, nat_lit 350, nat_lit 351, nat_lit 359, nat_lit 360], [nat_lit 445, nat_lit 446, nat_lit 447, nat_lit 448, nat_lit 454, nat_lit 455, nat_lit 456, nat_lit 457], [nat_lit 553, nat_lit 554, nat_lit 560, nat_lit 561]⟩,
  ⟨[nat_lit 333, nat_lit 334, nat_lit 342, nat_lit 343, nat_lit 351, nat_lit 352, nat_lit 360, nat_lit 361], [nat_lit 446, nat_lit 447, nat_lit 448, nat_lit 449, nat_lit 455, nat_lit 456, nat_lit 457, nat_lit 458], [nat_lit 554, nat_lit 555, nat_lit 561, nat_lit 562]⟩,
  ⟨[nat_lit 619, nat_lit 620, nat_lit 624, nat_lit 625, nat_lit 631, nat_lit 632], [nat_lit 808, nat_lit 809, nat_lit 814, nat_lit 815], [nat_lit 1133, nat_lit 1134, nat_lit 1135, nat_lit 1136]⟩
]
theorem bankShard03_ok : checkCellList swarC bankSDepth bankSTree bankP bankRawCells03 bankCellW03 = true := by decide +kernel

end UL.Proof_clm_v4
