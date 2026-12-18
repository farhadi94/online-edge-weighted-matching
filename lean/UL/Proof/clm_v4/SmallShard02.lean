import UL.Proof.clm_v4.SmallSeries
import UL.Proof.clm_v4.SmallCellsData
set_option autoImplicit false
set_option maxHeartbeats 16000000

namespace UL.Proof_clm_v4

def smallCellW02 : List CellW := [
  ⟨[nat_lit 295, nat_lit 296, nat_lit 300, nat_lit 301, nat_lit 307, nat_lit 308, nat_lit 314, nat_lit 315], [nat_lit 360, nat_lit 361, nat_lit 362, nat_lit 363, nat_lit 365, nat_lit 366, nat_lit 367, nat_lit 368], [nat_lit 408, nat_lit 409, nat_lit 412, nat_lit 413]⟩,
  ⟨[nat_lit 81, nat_lit 82, nat_lit 84, nat_lit 85, nat_lit 87, nat_lit 88, nat_lit 94, nat_lit 95, nat_lit 101, nat_lit 102, nat_lit 108, nat_lit 109], [nat_lit 162, nat_lit 163, nat_lit 164, nat_lit 165, nat_lit 166, nat_lit 167, nat_lit 169, nat_lit 170, nat_lit 171, nat_lit 172, nat_lit 173, nat_lit 174], [nat_lit 233, nat_lit 234, nat_lit 240, nat_lit 241]⟩,
  ⟨[nat_lit 82, nat_lit 83, nat_lit 85, nat_lit 86, nat_lit 88, nat_lit 89, nat_lit 95, nat_lit 96, nat_lit 102, nat_lit 103, nat_lit 109, nat_lit 110], [nat_lit 163, nat_lit 164, nat_lit 165, nat_lit 166, nat_lit 167, nat_lit 168, nat_lit 170, nat_lit 171, nat_lit 172, nat_lit 173, nat_lit 174, nat_lit 175], [nat_lit 234, nat_lit 235, nat_lit 241, nat_lit 242]⟩,
  ⟨[nat_lit 83, nat_lit 86, nat_lit 89, nat_lit 90, nat_lit 96, nat_lit 97, nat_lit 103, nat_lit 104, nat_lit 110, nat_lit 111], [nat_lit 164, nat_lit 165, nat_lit 166, nat_lit 167, nat_lit 168, nat_lit 171, nat_lit 172, nat_lit 173, nat_lit 174, nat_lit 175], [nat_lit 235, nat_lit 236, nat_lit 242, nat_lit 243]⟩,
  ⟨[nat_lit 90, nat_lit 91, nat_lit 97, nat_lit 98, nat_lit 104, nat_lit 105, nat_lit 111, nat_lit 112], [nat_lit 165, nat_lit 166, nat_lit 167, nat_lit 168, nat_lit 172, nat_lit 173, nat_lit 174, nat_lit 175], [nat_lit 236, nat_lit 237, nat_lit 243, nat_lit 244]⟩,
  ⟨[nat_lit 91, nat_lit 92, nat_lit 98, nat_lit 99, nat_lit 105, nat_lit 106, nat_lit 112, nat_lit 113], [nat_lit 166, nat_lit 167, nat_lit 168, nat_lit 173, nat_lit 174, nat_lit 175], [nat_lit 237, nat_lit 238, nat_lit 244, nat_lit 245]⟩,
  ⟨[nat_lit 92, nat_lit 93, nat_lit 99, nat_lit 100, nat_lit 106, nat_lit 107, nat_lit 113, nat_lit 114], [nat_lit 167, nat_lit 168, nat_lit 174, nat_lit 175], [nat_lit 238, nat_lit 239, nat_lit 245, nat_lit 246]⟩,
  ⟨[nat_lit 84, nat_lit 85, nat_lit 87, nat_lit 88, nat_lit 94, nat_lit 95, nat_lit 101, nat_lit 102, nat_lit 108, nat_lit 109, nat_lit 115, nat_lit 116], [nat_lit 169, nat_lit 170, nat_lit 171, nat_lit 172, nat_lit 173, nat_lit 174, nat_lit 176, nat_lit 177, nat_lit 178, nat_lit 179, nat_lit 180, nat_lit 181], [nat_lit 240, nat_lit 241, nat_lit 247, nat_lit 248]⟩,
  ⟨[nat_lit 85, nat_lit 86, nat_lit 88, nat_lit 89, nat_lit 95, nat_lit 96, nat_lit 102, nat_lit 103, nat_lit 109, nat_lit 110, nat_lit 116, nat_lit 117], [nat_lit 170, nat_lit 171, nat_lit 172, nat_lit 173, nat_lit 174, nat_lit 175, nat_lit 177, nat_lit 178, nat_lit 179, nat_lit 180, nat_lit 181, nat_lit 182], [nat_lit 241, nat_lit 242, nat_lit 248, nat_lit 249]⟩,
  ⟨[nat_lit 86, nat_lit 89, nat_lit 90, nat_lit 96, nat_lit 97, nat_lit 103, nat_lit 104, nat_lit 110, nat_lit 111, nat_lit 117, nat_lit 118], [nat_lit 171, nat_lit 172, nat_lit 173, nat_lit 174, nat_lit 175, nat_lit 178, nat_lit 179, nat_lit 180, nat_lit 181, nat_lit 182, nat_lit 183], [nat_lit 242, nat_lit 243, nat_lit 249, nat_lit 250]⟩,
  ⟨[nat_lit 90, nat_lit 91, nat_lit 97, nat_lit 98, nat_lit 104, nat_lit 105, nat_lit 111, nat_lit 112, nat_lit 118, nat_lit 119], [nat_lit 172, nat_lit 173, nat_lit 174, nat_lit 175, nat_lit 179, nat_lit 180, nat_lit 181, nat_lit 182, nat_lit 183, nat_lit 184], [nat_lit 243, nat_lit 244, nat_lit 250, nat_lit 251]⟩,
  ⟨[nat_lit 91, nat_lit 92, nat_lit 98, nat_lit 99, nat_lit 105, nat_lit 106, nat_lit 112, nat_lit 113, nat_lit 119, nat_lit 120], [nat_lit 173, nat_lit 174, nat_lit 175, nat_lit 180, nat_lit 181, nat_lit 182, nat_lit 183, nat_lit 184, nat_lit 185], [nat_lit 244, nat_lit 245, nat_lit 251, nat_lit 252]⟩,
  ⟨[nat_lit 92, nat_lit 93, nat_lit 99, nat_lit 100, nat_lit 106, nat_lit 107, nat_lit 113, nat_lit 114, nat_lit 120, nat_lit 121], [nat_lit 174, nat_lit 175, nat_lit 181, nat_lit 182, nat_lit 183, nat_lit 184, nat_lit 185, nat_lit 186], [nat_lit 245, nat_lit 246, nat_lit 252, nat_lit 253]⟩,
  ⟨[nat_lit 298, nat_lit 299, nat_lit 305, nat_lit 306, nat_lit 312, nat_lit 313, nat_lit 321, nat_lit 322], [nat_lit 365, nat_lit 366, nat_lit 371, nat_lit 372], [nat_lit 456, nat_lit 457, nat_lit 459, nat_lit 460]⟩
]
theorem smallShard02_ok : checkCellList swarC smallSDepth smallSTree smallP smallRawCells02 smallCellW02 = true := by decide +kernel

end UL.Proof_clm_v4
