import Mathlib
import UL.Stmt.clm_a4_locating_rounded_lists

set_option autoImplicit false

namespace UL.Proof_clm_a4_locating_rounded_lists.RaceT

open ClmA4LocatingRoundedLists

private noncomputable def gridFn (j : ℕ) : ℝ :=
  if j < 13 then (j : ℝ) / 100
  else if j = 13 then 1 / 8
  else ((j - 1 : ℕ) : ℝ) / 100

private lemma gridFn_lt_succ (j : ℕ) : gridFn j < gridFn (j + 1) := by
  unfold gridFn
  by_cases h1 : j < 12
  · have h1' : j < 13 := by omega
    have h2' : j + 1 < 13 := by omega
    simp only [h1', h2', ↓reduceIte, Nat.cast_add, Nat.cast_one]
    linarith
  · by_cases h2 : j = 12
    · subst h2
      norm_num
    · by_cases h3 : j = 13
      · subst h3
        norm_num
      · have ha : ¬ j < 13 := by omega
        have hb : ¬ j + 1 < 13 := by omega
        have hc : j + 1 ≠ 13 := by omega
        simp only [ha, h3, hb, hc, ↓reduceIte, Nat.add_sub_cancel]
        have hlt : ((j - 1 : ℕ) : ℝ) < (j : ℝ) := by
          exact_mod_cast (show j - 1 < j by omega)
        linarith

private lemma gridFn_strictMono : StrictMono gridFn :=
  strictMono_nat_of_lt_succ gridFn_lt_succ

private lemma gridFn_0 : gridFn 0 = 0 := by norm_num [gridFn]
private lemma gridFn_2 : gridFn 2 = 2 / 100 := by norm_num [gridFn]
private lemma gridFn_5 : gridFn 5 = 5 / 100 := by norm_num [gridFn]
private lemma gridFn_8 : gridFn 8 = 8 / 100 := by norm_num [gridFn]
private lemma gridFn_11 : gridFn 11 = 11 / 100 := by norm_num [gridFn]
private lemma gridFn_16 : gridFn 16 = 15 / 100 := by norm_num [gridFn]
private lemma gridFn_21 : gridFn 21 = 20 / 100 := by norm_num [gridFn]
private lemma gridFn_25 : gridFn 25 = 24 / 100 := by norm_num [gridFn]
private lemma gridFn_26 : gridFn 26 = 25 / 100 := by norm_num [gridFn]
private lemma gridFn_67 : gridFn 67 = 66 / 100 := by norm_num [gridFn]

private lemma commonGrid_eq : commonGrid = (List.range 68).map gridFn := by
  apply List.ext_getElem
  · simp [commonGrid]
  · intro i _ h2
    simp only [List.length_map, List.length_range] at h2
    simp only [commonGrid, List.append_assoc, List.singleton_append, List.getElem_map,
      List.getElem_range, gridFn]
    by_cases hi1 : i < 13
    · rw [List.getElem_append_left (by simp [hi1])]
      simp [hi1]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range]
      by_cases hi2 : i = 13
      · subst hi2
        simp
      · have hpos : i - 13 = (i - 14) + 1 := by omega
        simp only [hpos, List.getElem_cons_succ, List.getElem_map, List.getElem_range, hi1, hi2,
          ↓reduceIte]
        have heq : i - 14 + 13 = i - 1 := by omega
        rw [heq]

private lemma commonGridSegments_eq :
    commonGridSegments = (List.range 67).map (fun j => (gridFn j, gridFn (j + 1))) := by
  apply List.ext_getElem
  · simp [commonGridSegments, commonGrid_eq]
  · intro i _ _
    simp only [commonGridSegments, commonGrid_eq, List.getElem_zip, List.getElem_drop,
      List.getElem_map, List.getElem_range, Nat.add_comm 1 i]

private lemma mem_commonGrid_iff {t : ℝ} :
    t ∈ commonGrid ↔ ∃ j < 68, gridFn j = t := by
  simp [commonGrid_eq]

private lemma mem_commonGridSegments_iff {seg : ℝ × ℝ} :
    seg ∈ commonGridSegments ↔ ∃ j < 67, seg = (gridFn j, gridFn (j + 1)) := by
  simp [commonGridSegments_eq, eq_comm]

private lemma exists_grid_interval {t : ℝ} :
    ∀ n : ℕ, 0 < n → gridFn 0 ≤ t → t ≤ gridFn n →
      ∃ j < n, gridFn j ≤ t ∧ t ≤ gridFn (j + 1)
  | 0, hn, _, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, h0, h1 => ⟨0, by omega, h0, h1⟩
  | k + 2, _, h0, h1 => by
    by_cases hk : t ≤ gridFn (k + 1)
    · rcases exists_grid_interval (k + 1) (by omega) h0 hk with ⟨j, hj, hjl, hjr⟩
      exact ⟨j, by omega, hjl, hjr⟩
    · exact ⟨k + 1, by omega, le_of_not_ge hk, h1⟩

theorem commonGrid_seg_lt : ∀ seg ∈ commonGridSegments, seg.1 < seg.2 := by
  intro seg hseg
  rcases mem_commonGridSegments_iff.mp hseg with ⟨j, _, rfl⟩
  exact gridFn_lt_succ j

theorem commonGrid_left_of_mem {t : ℝ} (ht : 0 < t) (hmem : t ∈ commonGrid) :
    ∃ seg ∈ commonGridSegments, seg.2 = t ∧ seg.1 < t := by
  rcases mem_commonGrid_iff.mp hmem with ⟨j, hj, rfl⟩
  cases j with
  | zero =>
    rw [gridFn_0] at ht
    linarith
  | succ k =>
    refine ⟨(gridFn k, gridFn (k + 1)), ?_, rfl, gridFn_lt_succ k⟩
    exact mem_commonGridSegments_iff.mpr ⟨k, by omega, rfl⟩

theorem commonGrid_right_of_mem {t : ℝ} (ht : t < M_const) (hmem : t ∈ commonGrid) :
    ∃ seg ∈ commonGridSegments, seg.1 = t ∧ t < seg.2 := by
  rcases mem_commonGrid_iff.mp hmem with ⟨j, hj, rfl⟩
  have hj' : j < 67 := by
    by_contra h
    have heq : j = 67 := by omega
    subst heq
    rw [gridFn_67, M_const] at ht
    linarith
  refine ⟨(gridFn j, gridFn (j + 1)), ?_, rfl, gridFn_lt_succ j⟩
  exact mem_commonGridSegments_iff.mpr ⟨j, hj', rfl⟩

theorem commonGrid_strict_of_not_mem {t : ℝ} (ht0 : 0 < t) (htM : t ≤ M_const)
    (hnot : t ∉ commonGrid) :
    ∃ seg ∈ commonGridSegments, seg.1 < t ∧ t < seg.2 := by
  have h0 : gridFn 0 ≤ t := by rw [gridFn_0]; linarith
  have h67 : t ≤ gridFn 67 := by rw [gridFn_67]; simpa [M_const] using htM
  rcases exists_grid_interval 67 (by omega) h0 h67 with ⟨j, hj, hjl, hjr⟩
  have hne1 : gridFn j ≠ t := fun h => hnot (mem_commonGrid_iff.mpr ⟨j, by omega, h⟩)
  have hne2 : gridFn (j + 1) ≠ t := fun h => hnot (mem_commonGrid_iff.mpr ⟨j + 1, by omega, h⟩)
  exact ⟨(gridFn j, gridFn (j + 1)), mem_commonGridSegments_iff.mpr ⟨j, hj, rfl⟩,
    lt_of_le_of_ne hjl hne1, lt_of_le_of_ne hjr (Ne.symm hne2)⟩

theorem case3_exists_seg {lo hi t : ℝ} (ht0 : 0 < t) (htM : t ≤ M_const)
    (hlo : lo ≤ t) (hhi : t ≤ hi) (hhiM : hi ≤ M_const) :
    ∃ seg ∈ commonGridSegments, seg.1 ≤ t ∧ t ≤ seg.2 ∧
      meetsPos seg.1 seg.2 (extendIfSingleton lo hi).1 (extendIfSingleton lo hi).2 := by
  by_cases hlt : lo < hi
  · have hext : extendIfSingleton lo hi = (lo, hi) := by
      simp [extendIfSingleton, hlt]
    rw [hext]
    by_cases hmem : t ∈ commonGrid
    · by_cases hlot : lo < t
      · rcases commonGrid_left_of_mem ht0 hmem with ⟨seg, hseg, h2, h1⟩
        refine ⟨seg, hseg, le_of_lt h1, le_of_eq h2.symm, ?_⟩
        simp only [meetsPos, max_lt_iff, lt_min_iff]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hlt⟩⟩
      · have hthi : t < hi := by linarith
        have htM' : t < M_const := lt_of_lt_of_le hthi hhiM
        rcases commonGrid_right_of_mem htM' hmem with ⟨seg, hseg, h1, h2⟩
        refine ⟨seg, hseg, le_of_eq h1, le_of_lt h2, ?_⟩
        simp only [meetsPos, max_lt_iff, lt_min_iff]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hlt⟩⟩
    · rcases commonGrid_strict_of_not_mem ht0 htM hmem with ⟨seg, hseg, h1, h2⟩
      refine ⟨seg, hseg, le_of_lt h1, le_of_lt h2, ?_⟩
      simp only [meetsPos, max_lt_iff, lt_min_iff]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hlt⟩⟩
  · have hlo_eq : lo = t := by linarith
    unfold extendIfSingleton
    rw [if_neg hlt]
    split
    · next seg hfind =>
      have hseg : seg ∈ commonGridSegments := List.mem_of_find?_eq_some hfind
      have hp : seg.1 ≤ lo ∧ (lo < seg.2 ∨ (lo = M_const ∧ seg.2 = M_const)) := by
        have hp0 := List.find?_some hfind
        simp only [decide_eq_true_eq] at hp0
        exact hp0
      have hseg_lt : seg.1 < seg.2 := commonGrid_seg_lt seg hseg
      refine ⟨seg, hseg, by linarith [hp.1], ?_, ?_⟩
      · rcases hp.2 with h | ⟨h1, h2⟩ <;> linarith
      · try rw [hfind]
        simpa [meetsPos] using hseg_lt
    · next hnone =>
      exfalso
      have hex : ∃ seg ∈ commonGridSegments,
          seg.1 ≤ lo ∧ (lo < seg.2 ∨ (lo = M_const ∧ seg.2 = M_const)) := by
        rw [hlo_eq]
        by_cases ht_eq : t = M_const
        · refine ⟨(gridFn 66, gridFn 67), mem_commonGridSegments_iff.mpr ⟨66, by omega, rfl⟩,
            ?_, Or.inr ⟨ht_eq, by rw [gridFn_67, M_const]⟩⟩
          have h66 : gridFn 66 < gridFn 67 := gridFn_lt_succ 66
          rw [gridFn_67] at h66
          rw [ht_eq, M_const]
          exact le_of_lt h66
        · have htM' : t < M_const := lt_of_le_of_ne htM ht_eq
          by_cases hmem : t ∈ commonGrid
          · rcases commonGrid_right_of_mem htM' hmem with ⟨seg, hseg, h1, h2⟩
            exact ⟨seg, hseg, le_of_eq h1, Or.inl h2⟩
          · rcases commonGrid_strict_of_not_mem ht0 htM hmem with ⟨seg, hseg, h1, h2⟩
            exact ⟨seg, hseg, le_of_lt h1, Or.inl h2⟩
      rcases hex with ⟨seg, hseg, hp⟩
      have hf := List.find?_eq_none.mp hnone seg hseg
      have hf' : ¬ (seg.1 ≤ lo ∧ (lo < seg.2 ∨ (lo = M_const ∧ seg.2 = M_const))) := by
        simpa using hf
      exact hf' hp

private lemma segSmoothing_eq_60 {l r : ℝ} (hr : r ≤ 2 / 100) :
    segSmoothing l r = 60 / 100 := by
  simp [segSmoothing, hr]

private lemma segSmoothing_eq_45 {l r : ℝ} (h1 : 2 / 100 < r) (h2 : r ≤ 5 / 100) :
    segSmoothing l r = 45 / 100 := by
  simp [segSmoothing, not_le.mpr h1, h2]

private lemma segSmoothing_eq_30 {l r : ℝ} (h1 : 5 / 100 < r) (h2 : r ≤ 8 / 100) :
    segSmoothing l r = 30 / 100 := by
  have h0 : ¬ r ≤ 2 / 100 := by linarith
  simp [segSmoothing, h0, not_le.mpr h1, h2]

private lemma segSmoothing_eq_0 {l r : ℝ} (h1 : 8 / 100 < r) :
    segSmoothing l r = 0 := by
  have h0 : ¬ r ≤ 2 / 100 := by linarith
  have h2 : ¬ r ≤ 5 / 100 := by linarith
  simp [segSmoothing, h0, h2, not_le.mpr h1]

private lemma seg_bounds {a b j : ℕ} {seg : ℝ × ℝ}
    (hseg : seg = (gridFn j, gridFn (j + 1))) (ha : a ≤ j) (hb : j + 1 ≤ b) :
    gridFn a ≤ seg.1 ∧ seg.1 < seg.2 ∧ seg.2 ≤ gridFn b := by
  subst hseg
  exact ⟨gridFn_strictMono.monotone ha, gridFn_lt_succ j, gridFn_strictMono.monotone hb⟩

theorem exists_band_for_seg (ct : CostTable)
    (hbridge : ∀ band ∈ sec7Bands, ∀ t' ∈ Set.Icc band.1 band.2.1, 0 < t' →
      BridgeChecked ct t' band.2.2.1 band.2.2.2)
    {seg : ℝ × ℝ} (hseg : seg ∈ commonGridSegments)
    {t : ℝ} (ht_pos : 0 < t) (ht_mem : t ∈ Set.Icc seg.1 seg.2) :
    ∃ band ∈ sec7Bands,
      band.1 ≤ t ∧ t ≤ band.2.1 ∧
      band.2.2.2 = segSmoothing seg.1 seg.2 ∧
      ValidSmoothingParam t band.2.2.2 ∧
      ((band.1 ≤ seg.1 ∧ seg.2 ≤ band.2.1) ∨ seg = (24 / 100, 25 / 100)) ∧
      BridgeChecked ct t band.2.2.1 band.2.2.2 ∧
      (isSmoothingBreakpoint t →
        ∃ bL bR : ℝ × ℝ × ℝ × ℝ,
          bL ∈ sec7Bands ∧ bR ∈ sec7Bands ∧
          bL.2.1 = t ∧ bR.1 = t ∧ bL.2.2.2 ≠ bR.2.2.2 ∧
          BridgeChecked ct t bL.2.2.1 bL.2.2.2 ∧
          BridgeChecked ct t bR.2.2.1 bR.2.2.2 ∧
          ((band = bL ∧ bL.1 ≤ seg.1 ∧ seg.2 ≤ bL.2.1 ∧ bL.2.2.2 = segSmoothing seg.1 seg.2) ∨
           (band = bR ∧ bR.1 ≤ seg.1 ∧ seg.2 ≤ bR.2.1 ∧ bR.2.2.2 = segSmoothing seg.1 seg.2))) := by
  let b0 : ℝ × ℝ × ℝ × ℝ := (0, 2 / 100, 630 / 1000, 60 / 100)
  let b1 : ℝ × ℝ × ℝ × ℝ := (2 / 100, 5 / 100, 670 / 1000, 45 / 100)
  let b2 : ℝ × ℝ × ℝ × ℝ := (5 / 100, 8 / 100, 700 / 1000, 30 / 100)
  let b3 : ℝ × ℝ × ℝ × ℝ := (8 / 100, 11 / 100, 735 / 1000, 0)
  let b4 : ℝ × ℝ × ℝ × ℝ := (11 / 100, 15 / 100, 755 / 1000, 0)
  let b5 : ℝ × ℝ × ℝ × ℝ := (15 / 100, 20 / 100, 770 / 1000, 0)
  let b6 : ℝ × ℝ × ℝ × ℝ := (20 / 100, 245 / 1000, 790 / 1000, 0)
  let b7 : ℝ × ℝ × ℝ × ℝ := (245 / 1000, 66 / 100, 800 / 1000, 0)
  have hb0 : b0 ∈ sec7Bands := by simp [b0, sec7Bands]
  have hb1 : b1 ∈ sec7Bands := by simp [b1, sec7Bands]
  have hb2 : b2 ∈ sec7Bands := by simp [b2, sec7Bands]
  have hb3 : b3 ∈ sec7Bands := by simp [b3, sec7Bands]
  have hb4 : b4 ∈ sec7Bands := by simp [b4, sec7Bands]
  have hb5 : b5 ∈ sec7Bands := by simp [b5, sec7Bands]
  have hb6 : b6 ∈ sec7Bands := by simp [b6, sec7Bands]
  have hb7 : b7 ∈ sec7Bands := by simp [b7, sec7Bands]
  have ht1 : seg.1 ≤ t := ht_mem.1
  have ht2 : t ≤ seg.2 := ht_mem.2
  have mk_bp_left : ∀ (bL bR : ℝ × ℝ × ℝ × ℝ),
      bL ∈ sec7Bands → bR ∈ sec7Bands →
      bL.1 ≤ seg.1 → seg.2 ≤ bL.2.1 → bL.2.1 = t → bR.1 = t → bR.1 ≤ bR.2.1 →
      bL.2.2.2 ≠ bR.2.2.2 → bL.2.2.2 = segSmoothing seg.1 seg.2 →
      ∃ xL xR : ℝ × ℝ × ℝ × ℝ,
        xL ∈ sec7Bands ∧ xR ∈ sec7Bands ∧
        xL.2.1 = t ∧ xR.1 = t ∧ xL.2.2.2 ≠ xR.2.2.2 ∧
        BridgeChecked ct t xL.2.2.1 xL.2.2.2 ∧
        BridgeChecked ct t xR.2.2.1 xR.2.2.2 ∧
        ((bL = xL ∧ xL.1 ≤ seg.1 ∧ seg.2 ≤ xL.2.1 ∧ xL.2.2.2 = segSmoothing seg.1 seg.2) ∨
         (bL = xR ∧ xR.1 ≤ seg.1 ∧ seg.2 ≤ xR.2.1 ∧ xR.2.2.2 = segSmoothing seg.1 seg.2)) := by
    intro bL bR hmL hmR hs1 hs2 heL heR hRle hne hsm
    exact ⟨bL, bR, hmL, hmR, heL, heR, hne,
      hbridge bL hmL t ⟨by linarith, by linarith⟩ ht_pos,
      hbridge bR hmR t ⟨by linarith, by linarith⟩ ht_pos,
      Or.inl ⟨rfl, hs1, hs2, hsm⟩⟩
  have mk_bp_right : ∀ (bL bR : ℝ × ℝ × ℝ × ℝ),
      bL ∈ sec7Bands → bR ∈ sec7Bands →
      bL.1 ≤ bL.2.1 → bR.1 ≤ seg.1 → seg.2 ≤ bR.2.1 → bL.2.1 = t → bR.1 = t →
      bL.2.2.2 ≠ bR.2.2.2 → bR.2.2.2 = segSmoothing seg.1 seg.2 →
      ∃ xL xR : ℝ × ℝ × ℝ × ℝ,
        xL ∈ sec7Bands ∧ xR ∈ sec7Bands ∧
        xL.2.1 = t ∧ xR.1 = t ∧ xL.2.2.2 ≠ xR.2.2.2 ∧
        BridgeChecked ct t xL.2.2.1 xL.2.2.2 ∧
        BridgeChecked ct t xR.2.2.1 xR.2.2.2 ∧
        ((bR = xL ∧ xL.1 ≤ seg.1 ∧ seg.2 ≤ xL.2.1 ∧ xL.2.2.2 = segSmoothing seg.1 seg.2) ∨
         (bR = xR ∧ xR.1 ≤ seg.1 ∧ seg.2 ≤ xR.2.1 ∧ xR.2.2.2 = segSmoothing seg.1 seg.2)) := by
    intro bL bR hmL hmR hLle hs1 hs2 heL heR hne hsm
    exact ⟨bL, bR, hmL, hmR, heL, heR, hne,
      hbridge bL hmL t ⟨by linarith, by linarith⟩ ht_pos,
      hbridge bR hmR t ⟨by linarith, by linarith⟩ ht_pos,
      Or.inr ⟨rfl, hs1, hs2, hsm⟩⟩
  have mk_zero : ∀ b : ℝ × ℝ × ℝ × ℝ,
      b ∈ sec7Bands → b.2.2.2 = 0 → 8 / 100 < b.1 →
      b.1 ≤ seg.1 → seg.2 ≤ b.2.1 →
      ∃ band ∈ sec7Bands,
        band.1 ≤ t ∧ t ≤ band.2.1 ∧
        band.2.2.2 = segSmoothing seg.1 seg.2 ∧
        ValidSmoothingParam t band.2.2.2 ∧
        ((band.1 ≤ seg.1 ∧ seg.2 ≤ band.2.1) ∨ seg = (24 / 100, 25 / 100)) ∧
        BridgeChecked ct t band.2.2.1 band.2.2.2 ∧
        (isSmoothingBreakpoint t →
          ∃ bL bR : ℝ × ℝ × ℝ × ℝ,
            bL ∈ sec7Bands ∧ bR ∈ sec7Bands ∧
            bL.2.1 = t ∧ bR.1 = t ∧ bL.2.2.2 ≠ bR.2.2.2 ∧
            BridgeChecked ct t bL.2.2.1 bL.2.2.2 ∧
            BridgeChecked ct t bR.2.2.1 bR.2.2.2 ∧
            ((band = bL ∧ bL.1 ≤ seg.1 ∧ seg.2 ≤ bL.2.1 ∧ bL.2.2.2 = segSmoothing seg.1 seg.2) ∨
             (band = bR ∧ bR.1 ≤ seg.1 ∧ seg.2 ≤ bR.2.1 ∧
               bR.2.2.2 = segSmoothing seg.1 seg.2))) := by
    intro b hbm hbz hbgt hs1 hs2
    have hsm : segSmoothing seg.1 seg.2 = 0 := segSmoothing_eq_0 (by linarith)
    refine ⟨b, hbm, by linarith, by linarith, by rw [hbz, hsm], ?_, Or.inl ⟨hs1, hs2⟩,
      hbridge b hbm t ⟨by linarith, by linarith⟩ ht_pos, ?_⟩
    · simp [ValidSmoothingParam, hbz]
    · rintro (h | h | h) <;> linarith
  rcases mem_commonGridSegments_iff.mp hseg with ⟨j, hj, hseg_eq⟩
  by_cases h0 : j < 2
  · rcases seg_bounds hseg_eq (Nat.zero_le j) (show j + 1 ≤ 2 by omega) with ⟨hs1, _, hs2⟩
    rw [gridFn_0] at hs1; rw [gridFn_2] at hs2
    have hsm : b0.2.2.2 = segSmoothing seg.1 seg.2 := (segSmoothing_eq_60 hs2).symm
    refine ⟨b0, hb0, by dsimp [b0]; linarith, by dsimp [b0]; linarith, hsm, ?_,
      Or.inl ⟨hs1, hs2⟩, hbridge b0 hb0 t ⟨by dsimp [b0]; linarith, by dsimp [b0]; linarith⟩ ht_pos,
      ?_⟩
    · refine ⟨by norm_num [b0], fun _ => by dsimp [b0]; linarith⟩
    · rintro (h | h | h)
      · exact mk_bp_left b0 b1 hb0 hb1 hs1 hs2 h.symm h.symm (by norm_num [b1])
          (by norm_num [b0, b1]) hsm
      · linarith
      · linarith
  · by_cases h1 : j < 5
    · rcases seg_bounds hseg_eq (show 2 ≤ j by omega) (show j + 1 ≤ 5 by omega) with
        ⟨hs1, hslt, hs2⟩
      rw [gridFn_2] at hs1; rw [gridFn_5] at hs2
      have hsm : b1.2.2.2 = segSmoothing seg.1 seg.2 :=
        (segSmoothing_eq_45 (by linarith) hs2).symm
      refine ⟨b1, hb1, by dsimp [b1]; linarith, by dsimp [b1]; linarith, hsm, ?_,
        Or.inl ⟨hs1, hs2⟩,
        hbridge b1 hb1 t ⟨by dsimp [b1]; linarith, by dsimp [b1]; linarith⟩ ht_pos, ?_⟩
      · refine ⟨by norm_num [b1], fun _ => by dsimp [b1]; linarith⟩
      · rintro (h | h | h)
        · exact mk_bp_right b0 b1 hb0 hb1 (by norm_num [b0]) hs1 hs2 h.symm h.symm
            (by norm_num [b0, b1]) hsm
        · exact mk_bp_left b1 b2 hb1 hb2 hs1 hs2 h.symm h.symm (by norm_num [b2])
            (by norm_num [b1, b2]) hsm
        · linarith
    · by_cases h2 : j < 8
      · rcases seg_bounds hseg_eq (show 5 ≤ j by omega) (show j + 1 ≤ 8 by omega) with
          ⟨hs1, hslt, hs2⟩
        rw [gridFn_5] at hs1; rw [gridFn_8] at hs2
        have hsm : b2.2.2.2 = segSmoothing seg.1 seg.2 :=
          (segSmoothing_eq_30 (by linarith) hs2).symm
        refine ⟨b2, hb2, by dsimp [b2]; linarith, by dsimp [b2]; linarith, hsm, ?_,
          Or.inl ⟨hs1, hs2⟩,
          hbridge b2 hb2 t ⟨by dsimp [b2]; linarith, by dsimp [b2]; linarith⟩ ht_pos, ?_⟩
        · refine ⟨by norm_num [b2], fun _ => by dsimp [b2]; linarith⟩
        · rintro (h | h | h)
          · linarith
          · exact mk_bp_right b1 b2 hb1 hb2 (by norm_num [b1]) hs1 hs2 h.symm h.symm
              (by norm_num [b1, b2]) hsm
          · exact mk_bp_left b2 b3 hb2 hb3 hs1 hs2 h.symm h.symm (by norm_num [b3])
              (by norm_num [b2, b3]) hsm
      · by_cases h3 : j < 11
        · rcases seg_bounds hseg_eq (show 8 ≤ j by omega) (show j + 1 ≤ 11 by omega) with
            ⟨hs1, hslt, hs2⟩
          rw [gridFn_8] at hs1; rw [gridFn_11] at hs2
          have hsm : b3.2.2.2 = segSmoothing seg.1 seg.2 :=
            (segSmoothing_eq_0 (by linarith)).symm
          refine ⟨b3, hb3, by dsimp [b3]; linarith, by dsimp [b3]; linarith, hsm,
            by simp [ValidSmoothingParam, b3], Or.inl ⟨hs1, hs2⟩,
            hbridge b3 hb3 t ⟨by dsimp [b3]; linarith, by dsimp [b3]; linarith⟩ ht_pos, ?_⟩
          rintro (h | h | h)
          · linarith
          · linarith
          · exact mk_bp_right b2 b3 hb2 hb3 (by norm_num [b2]) hs1 hs2 h.symm h.symm
              (by norm_num [b2, b3]) hsm
        · by_cases h4 : j < 16
          · rcases seg_bounds hseg_eq (show 11 ≤ j by omega) (show j + 1 ≤ 16 by omega) with
              ⟨hs1, _, hs2⟩
            rw [gridFn_11] at hs1; rw [gridFn_16] at hs2
            exact mk_zero b4 hb4 rfl (by norm_num [b4]) hs1 hs2
          · by_cases h5 : j < 21
            · rcases seg_bounds hseg_eq (show 16 ≤ j by omega) (show j + 1 ≤ 21 by omega) with
                ⟨hs1, _, hs2⟩
              rw [gridFn_16] at hs1; rw [gridFn_21] at hs2
              exact mk_zero b5 hb5 rfl (by norm_num [b5]) hs1 hs2
            · by_cases h6 : j < 25
              · rcases seg_bounds hseg_eq (show 21 ≤ j by omega) (show j + 1 ≤ 25 by omega) with
                  ⟨hs1, _, hs2⟩
                rw [gridFn_21] at hs1; rw [gridFn_25] at hs2
                exact mk_zero b6 hb6 rfl (by norm_num [b6]) hs1 (by dsimp [b6]; linarith)
              · by_cases h7 : j = 25
                · subst h7
                  rw [gridFn_25, gridFn_26] at hseg_eq
                  have hs1 : seg.1 = 24 / 100 := by rw [hseg_eq]
                  have hs2 : seg.2 = 25 / 100 := by rw [hseg_eq]
                  have hsm : segSmoothing seg.1 seg.2 = 0 := segSmoothing_eq_0 (by linarith)
                  by_cases htm : t ≤ 245 / 1000
                  · refine ⟨b6, hb6, by dsimp [b6]; linarith, htm, hsm.symm,
                      by simp [ValidSmoothingParam, b6], Or.inr hseg_eq,
                      hbridge b6 hb6 t ⟨by dsimp [b6]; linarith, htm⟩ ht_pos, ?_⟩
                    rintro (h | h | h) <;> linarith
                  · refine ⟨b7, hb7, by dsimp [b7]; linarith, by dsimp [b7]; linarith, hsm.symm,
                      by simp [ValidSmoothingParam, b7], Or.inr hseg_eq,
                      hbridge b7 hb7 t ⟨by dsimp [b7]; linarith, by dsimp [b7]; linarith⟩ ht_pos,
                      ?_⟩
                    rintro (h | h | h) <;> linarith
                · rcases seg_bounds hseg_eq (show 26 ≤ j by omega) (show j + 1 ≤ 67 by omega) with
                    ⟨hs1, _, hs2⟩
                  rw [gridFn_26] at hs1; rw [gridFn_67] at hs2
                  exact mk_zero b7 hb7 rfl (by norm_num [b7]) (by dsimp [b7]; linarith) hs2

end UL.Proof_clm_a4_locating_rounded_lists.RaceT
