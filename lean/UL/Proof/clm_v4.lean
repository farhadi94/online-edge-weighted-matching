import UL.Stmt.clm_a4_count_plane_cover
import UL.Stmt.clm_v4
import UL.Proof.clm_v4.RaceP.CellSoundAll
import UL.Proof.clm_v4.AllShards
import UL.Proof.clm_v4.BankSegLink0
import UL.Proof.clm_v4.BankSegLink1
import UL.Proof.clm_v4.SmallSegLink0
set_option autoImplicit false
set_option maxHeartbeats 8000000

namespace UL

namespace Proof_clm_v4

private theorem bankCells_eq_raw_bool :
    rawCellListEq bankRawCells ClmV4.bankCells = true := by decide +kernel

private theorem smallCells_eq_raw_bool :
    rawCellListEq smallRawCells ClmV4.smallCells = true := by decide +kernel

private theorem bankCells_eq_raw :
    ClmV4.bankCells = bankRawCells.map RawCell.toCellRow :=
  rawCellListEq_sound _ _ bankCells_eq_raw_bool

private theorem smallCells_eq_raw :
    ClmV4.smallCells = smallRawCells.map RawCell.toCellRow :=
  rawCellListEq_sound _ _ smallCells_eq_raw_bool

private theorem bankChunks_forall2 :
    List.Forall₂ (fun rs cs => checkChunkRuns bankSDepth bankSTree (famP .bank) rs cs = true)
      bankAllRuns ClmV4.bankSegChunks :=
  List.Forall₂.cons bankChunk00_ok (List.Forall₂.cons bankChunk01_ok (List.Forall₂.cons bankChunk02_ok (List.Forall₂.cons bankChunk03_ok (List.Forall₂.cons bankChunk04_ok (List.Forall₂.cons bankChunk05_ok (List.Forall₂.cons bankChunk06_ok (List.Forall₂.cons bankChunk07_ok (List.Forall₂.cons bankChunk08_ok (List.Forall₂.cons bankChunk09_ok (List.Forall₂.cons bankChunk10_ok (List.Forall₂.cons bankChunk11_ok (List.Forall₂.cons bankChunk12_ok (List.Forall₂.cons bankChunk13_ok (List.Forall₂.cons bankChunk14_ok (List.Forall₂.cons bankChunk15_ok (List.Forall₂.cons bankChunk16_ok (List.Forall₂.cons bankChunk17_ok (List.Forall₂.cons bankChunk18_ok (List.Forall₂.cons bankChunk19_ok (List.Forall₂.cons bankChunk20_ok (List.Forall₂.cons bankChunk21_ok (List.Forall₂.cons bankChunk22_ok (List.Forall₂.cons bankChunk23_ok (List.Forall₂.cons bankChunk24_ok (List.Forall₂.cons bankChunk25_ok (List.Forall₂.cons bankChunk26_ok (List.Forall₂.cons bankChunk27_ok (List.Forall₂.cons bankChunk28_ok (List.Forall₂.cons bankChunk29_ok (List.Forall₂.cons bankChunk30_ok (List.Forall₂.cons bankChunk31_ok (List.Forall₂.cons bankChunk32_ok (List.Forall₂.cons bankChunk33_ok (List.Forall₂.cons bankChunk34_ok (List.Forall₂.cons bankChunk35_ok (List.Forall₂.cons bankChunk36_ok (List.Forall₂.cons bankChunk37_ok (List.Forall₂.cons bankChunk38_ok (List.Forall₂.cons bankChunk39_ok (List.Forall₂.cons bankChunk40_ok (List.Forall₂.cons bankChunk41_ok (List.Forall₂.cons bankChunk42_ok (List.Forall₂.cons bankChunk43_ok (List.Forall₂.cons bankChunk44_ok (List.Forall₂.cons bankChunk45_ok (List.Forall₂.cons bankChunk46_ok (List.Forall₂.cons bankChunk47_ok (List.Forall₂.cons bankChunk48_ok (List.Forall₂.cons bankChunk49_ok (List.Forall₂.nil))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem smallChunks_forall2 :
    List.Forall₂ (fun rs cs => checkChunkRuns smallSDepth smallSTree (famP .small) rs cs = true)
      smallAllRuns ClmV4.smallSegChunks :=
  List.Forall₂.cons smallChunk00_ok (List.Forall₂.cons smallChunk01_ok (List.Forall₂.cons smallChunk02_ok (List.Forall₂.cons smallChunk03_ok (List.Forall₂.cons smallChunk04_ok (List.Forall₂.cons smallChunk05_ok (List.Forall₂.cons smallChunk06_ok (List.Forall₂.cons smallChunk07_ok (List.Forall₂.cons smallChunk08_ok (List.Forall₂.cons smallChunk09_ok (List.Forall₂.cons smallChunk10_ok (List.Forall₂.cons smallChunk11_ok (List.Forall₂.cons smallChunk12_ok (List.Forall₂.cons smallChunk13_ok (List.Forall₂.cons smallChunk14_ok (List.Forall₂.cons smallChunk15_ok (List.Forall₂.cons smallChunk16_ok (List.Forall₂.cons smallChunk17_ok (List.Forall₂.cons smallChunk18_ok (List.Forall₂.cons smallChunk19_ok (List.Forall₂.cons smallChunk20_ok (List.Forall₂.cons smallChunk21_ok (List.Forall₂.cons smallChunk22_ok (List.Forall₂.cons smallChunk23_ok (List.Forall₂.cons smallChunk24_ok (List.Forall₂.nil)))))))))))))))))))))))))

private theorem bankSegSpec :
    SegTableSpec .bank bankSDepth bankSTree ClmV4.bankSegs :=
  segTableSpec_of_checks .bank bankSTree_ok bankChunks_forall2 bankMasks_ok

private theorem smallSegSpec :
    SegTableSpec .small smallSDepth smallSTree ClmV4.smallSegs :=
  segTableSpec_of_checks .small smallSTree_ok smallChunks_forall2 smallMasks_ok

private theorem bankRawCells_checked :
    ∀ rc ∈ bankRawCells, ∃ cw, checkCell swarC bankSDepth bankSTree bankP rc cw = true := by
  intro rc hrc
  unfold bankRawCells bankRawCellShards at hrc
  simp only [List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at hrc
  rcases hrc with ⟨sh, hsh, hmem⟩
  rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkCellList_sound _ _ bankShard00_ok rc hmem
  · exact checkCellList_sound _ _ bankShard01_ok rc hmem
  · exact checkCellList_sound _ _ bankShard02_ok rc hmem
  · exact checkCellList_sound _ _ bankShard03_ok rc hmem
  · exact checkCellList_sound _ _ bankShard04_ok rc hmem
  · exact checkCellList_sound _ _ bankShard05_ok rc hmem
  · exact checkCellList_sound _ _ bankShard06_ok rc hmem
  · exact checkCellList_sound _ _ bankShard07_ok rc hmem
  · exact checkCellList_sound _ _ bankShard08_ok rc hmem
  · exact checkCellList_sound _ _ bankShard09_ok rc hmem
  · exact checkCellList_sound _ _ bankShard10_ok rc hmem
  · exact checkCellList_sound _ _ bankShard11_ok rc hmem
  · exact checkCellList_sound _ _ bankShard12_ok rc hmem
  · exact checkCellList_sound _ _ bankShard13_ok rc hmem
  · exact checkCellList_sound _ _ bankShard14_ok rc hmem
  · exact checkCellList_sound _ _ bankShard15_ok rc hmem

private theorem smallRawCells_checked :
    ∀ rc ∈ smallRawCells, ∃ cw, checkCell swarC smallSDepth smallSTree smallP rc cw = true := by
  intro rc hrc
  unfold smallRawCells smallRawCellShards at hrc
  simp only [List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at hrc
  rcases hrc with ⟨sh, hsh, hmem⟩
  rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkCellList_sound _ _ smallShard00_ok rc hmem
  · exact checkCellList_sound _ _ smallShard01_ok rc hmem
  · exact checkCellList_sound _ _ smallShard02_ok rc hmem
  · exact checkCellList_sound _ _ smallShard03_ok rc hmem
  · exact checkCellList_sound _ _ smallShard04_ok rc hmem
  · exact checkCellList_sound _ _ smallShard05_ok rc hmem

private theorem cells_key_nodup {rcs : List RawCell}
    (hs : checkCellsSorted rcs 0 = true) :
    ((rcs.map RawCell.toCellRow).map ClmV4.CellRow.key).Nodup := by
  have hnd := checkCellsSorted_nodup rcs 0 hs
  have heq : ((rcs.map RawCell.toCellRow).map ClmV4.CellRow.key).map
      (fun k : Nat × Nat × Nat => cellKeyNat k.1 k.2.1 k.2.2) =
      rcs.map (fun r => cellKeyNat r.a r.b r.h) := by
    simp [List.map_map, Function.comp_def, ClmV4.CellRow.key, RawCell.toCellRow]
  exact List.Nodup.of_map _ (heq ▸ hnd)

end Proof_clm_v4

open Proof_clm_v4

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_v4 (h_clm_a4_count_plane_cover : S_clm_a4_count_plane_cover) : S_clm_v4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro fam
    cases fam with
    | bank =>
      exact ⟨by rw [ClmV4.cellsOf, bankCells_eq_raw]; exact cells_key_nodup bankCells_sorted,
             bankSegSpec.keys_nodup⟩
    | small =>
      exact ⟨by rw [ClmV4.cellsOf, smallCells_eq_raw]; exact cells_key_nodup smallCells_sorted,
             smallSegSpec.keys_nodup⟩
  · intro fam cell hcell
    cases fam with
    | bank =>
      rw [ClmV4.cellsOf, bankCells_eq_raw, List.mem_map] at hcell
      rcases hcell with ⟨rc, hrc, rfl⟩
      obtain ⟨cw, hcw⟩ := bankRawCells_checked rc hrc
      have hb := checkCellBasic_sound .bank rc (checkCell_basic hcw)
      exact ⟨hb.is_rect, hb.valid, hb.norm_le⟩
    | small =>
      rw [ClmV4.cellsOf, smallCells_eq_raw, List.mem_map] at hcell
      rcases hcell with ⟨rc, hrc, rfl⟩
      obtain ⟨cw, hcw⟩ := smallRawCells_checked rc hrc
      have hb := checkCellBasic_sound .small rc (checkCell_basic hcw)
      exact ⟨hb.is_rect, hb.valid, hb.norm_le⟩
  · intro fam
    cases fam with
    | bank => exact bankSegSpec.all_segs_valid
    | small => exact smallSegSpec.all_segs_valid
  · intro ι _ d H hd hdM hH hH9 hn0
    rw [bankCells_eq_raw]
    refine bankCover_sound h_clm_a4_count_plane_cover bankCellBST bankRawCells
      (listNatEq_sound _ _ bankCellBST_eq) ?_ bankCover_ok d H hd hdM hH hH9 hn0
    intro r hr
    obtain ⟨cw, hcw⟩ := bankRawCells_checked r hr
    have hb := checkCellBasic_sound .bank r (checkCell_basic hcw)
    refine ⟨hb.b_lt, ?_⟩
    rcases hb.h_valid with h | h | h | h <;> omega
  · intro ι _ d H hd hdM hH hH9 hn0
    rw [smallCells_eq_raw]
    refine smallCover_sound h_clm_a4_count_plane_cover smallCellBST smallRawCells
      (listNatEq_sound _ _ smallCellBST_eq) ?_ smallCover_ok d H hd hdM hH hH9 hn0
    intro r hr
    obtain ⟨cw, hcw⟩ := smallRawCells_checked r hr
    have hb := checkCellBasic_sound .small r (checkCell_basic hcw)
    refine ⟨hb.b_lt, ?_⟩
    rcases hb.h_valid with h | h | h | h <;> omega
  · intro fam cell hcell ι _ d H hd hdM hH hH9 hcov v hv
    dsimp only
    intro c hocc
    cases fam with
    | bank =>
      rw [ClmV4.cellsOf, bankCells_eq_raw, List.mem_map] at hcell
      rcases hcell with ⟨rc, hrc, rfl⟩
      obtain ⟨cw, hcw⟩ := bankRawCells_checked rc hrc
      exact checkCell_sound .bank bankSegSpec hcw d H hd hdM hH hH9 hcov v hv c hocc
    | small =>
      rw [ClmV4.cellsOf, smallCells_eq_raw, List.mem_map] at hcell
      rcases hcell with ⟨rc, hrc, rfl⟩
      obtain ⟨cw, hcw⟩ := smallRawCells_checked rc hrc
      exact checkCell_sound .small smallSegSpec hcw d H hd hdM hH hH9 hcov v hv c hocc

end UL
