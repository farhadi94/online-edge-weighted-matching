import UL.Proof.clm_v4.BankSeries
import UL.Proof.clm_v4.BankCellsData
set_option autoImplicit false
set_option maxHeartbeats 16000000

namespace UL.Proof_clm_v4

def bankCellW02 : List CellW := [
  ⟨[nat_lit 157, nat_lit 158, nat_lit 164, nat_lit 165, nat_lit 171, nat_lit 172, nat_lit 178, nat_lit 179, nat_lit 185, nat_lit 186, nat_lit 190, nat_lit 191], [nat_lit 230, nat_lit 231, nat_lit 232, nat_lit 233, nat_lit 234, nat_lit 235, nat_lit 239, nat_lit 240, nat_lit 241, nat_lit 242, nat_lit 243, nat_lit 244], [nat_lit 285, nat_lit 286, nat_lit 290, nat_lit 291]⟩,
  ⟨[nat_lit 158, nat_lit 159, nat_lit 165, nat_lit 166, nat_lit 172, nat_lit 173, nat_lit 179, nat_lit 180, nat_lit 186, nat_lit 187, nat_lit 191, nat_lit 192], [nat_lit 231, nat_lit 232, nat_lit 233, nat_lit 234, nat_lit 235, nat_lit 236, nat_lit 240, nat_lit 241, nat_lit 242, nat_lit 243, nat_lit 244, nat_lit 245], [nat_lit 286, nat_lit 287, nat_lit 291, nat_lit 292]⟩,
  ⟨[nat_lit 159, nat_lit 160, nat_lit 166, nat_lit 167, nat_lit 173, nat_lit 174, nat_lit 180, nat_lit 181, nat_lit 187, nat_lit 188, nat_lit 192, nat_lit 193], [nat_lit 232, nat_lit 233, nat_lit 234, nat_lit 235, nat_lit 236, nat_lit 237, nat_lit 241, nat_lit 242, nat_lit 243, nat_lit 244, nat_lit 245, nat_lit 246], [nat_lit 287, nat_lit 288, nat_lit 292, nat_lit 293]⟩,
  ⟨[nat_lit 160, nat_lit 161, nat_lit 167, nat_lit 168, nat_lit 174, nat_lit 175, nat_lit 181, nat_lit 182, nat_lit 188, nat_lit 189, nat_lit 193, nat_lit 194], [nat_lit 233, nat_lit 234, nat_lit 235, nat_lit 236, nat_lit 237, nat_lit 238, nat_lit 242, nat_lit 243, nat_lit 244, nat_lit 245, nat_lit 246, nat_lit 247], [nat_lit 288, nat_lit 289, nat_lit 293, nat_lit 294]⟩,
  ⟨[nat_lit 315, nat_lit 316, nat_lit 322, nat_lit 323, nat_lit 331, nat_lit 332, nat_lit 340, nat_lit 341], [nat_lit 426, nat_lit 427, nat_lit 428, nat_lit 429, nat_lit 435, nat_lit 436, nat_lit 437, nat_lit 438], [nat_lit 536, nat_lit 537, nat_lit 545, nat_lit 546]⟩,
  ⟨[nat_lit 316, nat_lit 323, nat_lit 324, nat_lit 332, nat_lit 333, nat_lit 341, nat_lit 342], [nat_lit 427, nat_lit 428, nat_lit 429, nat_lit 436, nat_lit 437, nat_lit 438, nat_lit 439], [nat_lit 537, nat_lit 538, nat_lit 546, nat_lit 547]⟩,
  ⟨[nat_lit 324, nat_lit 325, nat_lit 333, nat_lit 334, nat_lit 342, nat_lit 343], [nat_lit 428, nat_lit 429, nat_lit 437, nat_lit 438, nat_lit 439, nat_lit 440], [nat_lit 538, nat_lit 539, nat_lit 547, nat_lit 548]⟩,
  ⟨[nat_lit 164, nat_lit 165, nat_lit 171, nat_lit 172, nat_lit 178, nat_lit 179, nat_lit 185, nat_lit 186, nat_lit 190, nat_lit 191, nat_lit 195, nat_lit 196], [nat_lit 239, nat_lit 240, nat_lit 241, nat_lit 242, nat_lit 243, nat_lit 244, nat_lit 248, nat_lit 249, nat_lit 250, nat_lit 251, nat_lit 252, nat_lit 253], [nat_lit 290, nat_lit 291, nat_lit 295, nat_lit 296]⟩,
  ⟨[nat_lit 165, nat_lit 166, nat_lit 172, nat_lit 173, nat_lit 179, nat_lit 180, nat_lit 186, nat_lit 187, nat_lit 191, nat_lit 192, nat_lit 196, nat_lit 197], [nat_lit 240, nat_lit 241, nat_lit 242, nat_lit 243, nat_lit 244, nat_lit 245, nat_lit 249, nat_lit 250, nat_lit 251, nat_lit 252, nat_lit 253, nat_lit 254], [nat_lit 291, nat_lit 292, nat_lit 296, nat_lit 297]⟩,
  ⟨[nat_lit 166, nat_lit 167, nat_lit 173, nat_lit 174, nat_lit 180, nat_lit 181, nat_lit 187, nat_lit 188, nat_lit 192, nat_lit 193, nat_lit 197, nat_lit 198], [nat_lit 241, nat_lit 242, nat_lit 243, nat_lit 244, nat_lit 245, nat_lit 246, nat_lit 250, nat_lit 251, nat_lit 252, nat_lit 253, nat_lit 254, nat_lit 255], [nat_lit 292, nat_lit 293, nat_lit 297, nat_lit 298]⟩,
  ⟨[nat_lit 167, nat_lit 168, nat_lit 174, nat_lit 175, nat_lit 181, nat_lit 182, nat_lit 188, nat_lit 189, nat_lit 193, nat_lit 194, nat_lit 198, nat_lit 199], [nat_lit 242, nat_lit 243, nat_lit 244, nat_lit 245, nat_lit 246, nat_lit 247, nat_lit 251, nat_lit 252, nat_lit 253, nat_lit 254, nat_lit 255, nat_lit 256], [nat_lit 293, nat_lit 294, nat_lit 298, nat_lit 299]⟩,
  ⟨[nat_lit 615, nat_lit 616, nat_lit 619, nat_lit 620, nat_lit 624, nat_lit 625], [nat_lit 803, nat_lit 804, nat_lit 808, nat_lit 809], [nat_lit 1131, nat_lit 1132, nat_lit 1133, nat_lit 1134]⟩,
  ⟨[nat_lit 616, nat_lit 617, nat_lit 620, nat_lit 621, nat_lit 625, nat_lit 626], [nat_lit 803, nat_lit 804, nat_lit 805, nat_lit 808, nat_lit 809, nat_lit 810], [nat_lit 982, nat_lit 983, nat_lit 986, nat_lit 987]⟩,
  ⟨[nat_lit 319, nat_lit 320, nat_lit 328, nat_lit 329, nat_lit 337, nat_lit 338, nat_lit 346, nat_lit 347], [nat_lit 432, nat_lit 433, nat_lit 434, nat_lit 435, nat_lit 441, nat_lit 442, nat_lit 443, nat_lit 444], [nat_lit 542, nat_lit 543, nat_lit 549, nat_lit 550]⟩,
  ⟨[nat_lit 320, nat_lit 321, nat_lit 329, nat_lit 330, nat_lit 338, nat_lit 339, nat_lit 347, nat_lit 348], [nat_lit 433, nat_lit 434, nat_lit 435, nat_lit 436, nat_lit 442, nat_lit 443, nat_lit 444, nat_lit 445], [nat_lit 543, nat_lit 544, nat_lit 550, nat_lit 551]⟩
]
theorem bankShard02_ok : checkCellList swarC bankSDepth bankSTree bankP bankRawCells02 bankCellW02 = true := by decide +kernel

end UL.Proof_clm_v4
