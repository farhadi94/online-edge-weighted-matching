import Mathlib
import UL.Stmt.clm_d_main
import UL.Stmt.clm_d_controls
import UL.Def.def_4_1
import UL.Def.def_4_1_order
import UL.Def.def_4_1_selection_masses
import UL.Def.alg_1
import UL.Def.def_5_1_exposure
import UL.Def.def_5_2
import UL.Def.def_5_2_rivals
import UL.Def.def_5_4
import UL.Def.def_5_7
import UL.Def.def_rival_list

set_option autoImplicit false

namespace UL.Proof_clm_d_main

open MeasureTheory
open scoped Topology

/-! ### 1. Order conversions -/

def toULOrder {V : Type} [Fintype V] (π : ClmDMain.PermanentOrder V) : UL.PermanentOrder V :=
  ⟨π.rank, π.keyClass, π.mono⟩

def ofULOrder {V : Type} [Fintype V] (π : UL.PermanentOrder V) : ClmDMain.PermanentOrder V :=
  ⟨π.rank, π.keyClass, π.mono⟩

@[simp]
theorem toULOrder_ofULOrder {V : Type} [Fintype V] (π : UL.PermanentOrder V) :
    toULOrder (ofULOrder π) = π := by
  cases π; rfl

@[simp]
theorem ofULOrder_toULOrder {V : Type} [Fintype V] (π : ClmDMain.PermanentOrder V) :
    ofULOrder (toULOrder π) = π := by
  cases π; rfl

private lemma permanentOrder_ext {V : Type*} [Fintype V] {π₁ π₂ : UL.PermanentOrder V}
    (hr : π₁.rank = π₂.rank) (hc : π₁.keyClass = π₂.keyClass) : π₁ = π₂ := by
  cases π₁; cases π₂
  simp only at hr hc
  subst hr; subst hc; rfl

private lemma fin_card_Iio {n : ℕ} (k : Fin n) :
    (Finset.univ.filter fun j : Fin n => j < k).card = k.1 := by
  have h : (Finset.univ.filter fun j : Fin n => j < k).card = (Finset.range k.1).card := by
    refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro m hm
      have hm' : m < k.1 := Finset.mem_range.mp hm
      exact ⟨⟨m, lt_trans hm' k.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
  rw [h, Finset.card_range]

private lemma permanentOrder_rank_val {V : Type*} [Fintype V] [DecidableEq V]
    (π : UL.PermanentOrder V) (v : V) :
    (π.rank v).1 = (Finset.univ.filter fun u : V => π.rank u < π.rank v).card := by
  rw [← fin_card_Iio (π.rank v)]
  symm
  refine Finset.card_bij (fun u _ => π.rank u) ?_ ?_ ?_
  · intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
  · intro u₁ _ u₂ _ h
    exact π.rank.injective h
  · intro k hk
    refine ⟨π.rank.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      π.rank.apply_symm_apply k⟩
    simpa using (Finset.mem_filter.mp hk).2

private lemma permanentOrder_eq_of_rank_lt_iff {V : Type*} [Fintype V]
    {π₁ π₂ : UL.PermanentOrder V}
    (hr : ∀ u v, π₁.rank u < π₁.rank v ↔ π₂.rank u < π₂.rank v)
    (hc : ∀ u, π₁.keyClass u = π₂.keyClass u) : π₁ = π₂ := by
  classical
  refine permanentOrder_ext ?_ (funext hc)
  ext v
  rw [permanentOrder_rank_val π₁ v, permanentOrder_rank_val π₂ v]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr]

private lemma clmDMain_permanentOrder_eq_of_rank_lt_iff {V : Type} [Fintype V]
    {π₁ π₂ : ClmDMain.PermanentOrder V}
    (hr : ∀ u v, π₁.rank u < π₁.rank v ↔ π₂.rank u < π₂.rank v)
    (hc : ∀ u, π₁.keyClass u = π₂.keyClass u) : π₁ = π₂ := by
  have h : toULOrder π₁ = toULOrder π₂ := permanentOrder_eq_of_rank_lt_iff hr hc
  simpa using congrArg ofULOrder h

private lemma controls_orderOfInj_rank_lt_iff {V : Type*} [Fintype V] [DecidableEq V]
    (key : V → ℕ) (hkey : Function.Injective key)
    (τ : V → KeyClass) (hmono : ∀ {u v : V}, key u < key v → τ u ≤ τ v) (u v : V) :
    (ClmDControls.orderOfInj key hkey τ hmono).rank u <
      (ClmDControls.orderOfInj key hkey τ hmono).rank v ↔ key u < key v := by
  have hfwd : ∀ {a b : V}, key a < key b →
      (ClmDControls.orderOfInj key hkey τ hmono).rank a <
        (ClmDControls.orderOfInj key hkey τ hmono).rank b := by
    intro a b hab
    change (Finset.univ.filter fun w : V => key w < key a).card <
      (Finset.univ.filter fun w : V => key w < key b).card
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩, by simp⟩
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, lt_trans hw.2 hab⟩
  refine ⟨fun h => ?_, hfwd⟩
  rcases lt_trichotomy (key u) (key v) with hlt | heq | hgt
  · exact hlt
  · rw [hkey heq] at h; exact absurd h (lt_irrefl _)
  · exact absurd (hfwd hgt) (not_lt_of_gt h)

private lemma clmDMain_orderOfInj_rank_lt_iff {V : Type} [Fintype V] [DecidableEq V]
    (key : V → ℕ) (hkey : Function.Injective key)
    (τ : V → Fin 4) (hmono : ∀ {u v : V}, key u < key v → τ u ≤ τ v) (u v : V) :
    (ClmDMain.orderOfInj key hkey τ hmono).rank u <
      (ClmDMain.orderOfInj key hkey τ hmono).rank v ↔ key u < key v :=
  controls_orderOfInj_rank_lt_iff key hkey τ hmono u v

private def mapULOrder {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (e : W₁ ≃ W₂) (π : UL.PermanentOrder W₁) : UL.PermanentOrder W₂ where
  rank := e.symm.trans (π.rank.trans (finCongr (Fintype.card_congr e)))
  keyClass := fun w => π.keyClass (e.symm w)
  mono := by
    intro j i hji
    simp only [Equiv.trans_apply, finCongr_apply, Fin.cast_lt_cast] at hji
    exact π.mono hji

private lemma mapULOrder_rank_lt_iff {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (e : W₁ ≃ W₂) (π : UL.PermanentOrder W₁) (u v : W₁) :
    (mapULOrder e π).rank (e u) < (mapULOrder e π).rank (e v) ↔ π.rank u < π.rank v := by
  simp [mapULOrder]

private lemma mapULOrder_keyClass {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (e : W₁ ≃ W₂) (π : UL.PermanentOrder W₁) (u : W₁) :
    (mapULOrder e π).keyClass (e u) = π.keyClass u := by
  simp [mapULOrder]

/-! ### 2. Mesh interpolation & control validity -/

lemma meshInterp_on_Icc (g : ℕ → ℝ) {m : ℕ} (hm : m < 20) {r : ℝ}
    (hr1 : (m : ℝ) / 20 ≤ r) (hr2 : r ≤ ((m + 1 : ℕ) : ℝ) / 20) :
    meshInterp g r = (1 - (20 * r - (m : ℝ))) * g m + (20 * r - (m : ℝ)) * g (m + 1) := by
  have hN : (meshN : ℝ) = 20 := by norm_num [meshN]
  have hlo : (m : ℝ) ≤ 20 * r := by linarith
  have hhi : 20 * r ≤ (m : ℝ) + 1 := by push_cast at hr2; linarith
  have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (meshN + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range, meshN] at hk ⊢
    omega
  have hzero : ∀ k ∈ Finset.range (meshN + 1), k ∉ ({m, m + 1} : Finset ℕ) →
      g k * max 0 (1 - |((meshN : ℝ) * r - (k : ℝ))|) = 0 := by
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [hN]
    have h1 : 1 ≤ |20 * r - (k : ℝ)| := by
      rcases (show k + 1 ≤ m ∨ m + 2 ≤ k by omega) with hkm | hmk
      · have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm
        exact le_trans (by linarith) (le_abs_self _)
      · have : (m : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hmk
        exact le_trans (by linarith) (neg_le_abs _)
    rw [max_eq_left (by linarith), mul_zero]
  rw [meshInterp, ← Finset.sum_subset hsub hzero, Finset.sum_pair (by omega), hN]
  have habs1 : |20 * r - (m : ℝ)| = 20 * r - (m : ℝ) := abs_of_nonneg (by linarith)
  have habs2 : |20 * r - ((m + 1 : ℕ) : ℝ)| = (m : ℝ) + 1 - 20 * r := by
    rw [abs_of_nonpos (by push_cast; linarith)]; push_cast; ring
  rw [habs1, habs2, max_eq_right (by linarith),
    show 1 - ((m : ℝ) + 1 - 20 * r) = 20 * r - (m : ℝ) by ring,
    max_eq_right (by linarith)]
  ring

private lemma meshInterp_at_fin (f : Fin 21 → ℝ) (k : Fin 21) :
    meshInterp (fun j => if h : j < 21 then f ⟨j, h⟩ else 0) ((k.1 : ℝ) / 20) = f k := by
  by_cases hk : k.1 < 20
  · rw [meshInterp_on_Icc _ hk le_rfl (by push_cast; linarith)]
    simp only [show k.1 + 1 < 21 by omega, ↓reduceDIte]
    have h1 : 20 * ((k.1 : ℝ) / 20) - (k.1 : ℝ) = 0 := by ring
    rw [h1]
    simp
  · have hk20 : k.1 = 20 := by omega
    have hkeq : k = ⟨20, by omega⟩ := Fin.ext hk20
    rw [hk20, meshInterp_on_Icc _ (m := 19) (by omega) (by norm_num) (by norm_num)]
    norm_num [hkeq]

theorem interpMesh_eq_meshInterp (f : Fin 21 → ℝ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ClmDMain.interpMesh f v = meshInterp (fun k => if h : k < 21 then f ⟨k, h⟩ else 0) v := by
  unfold ClmDMain.interpMesh
  by_cases h0 : v ≤ 0
  · have hv : v = 0 := le_antisymm h0 hv0
    rw [if_pos h0, hv]
    have := meshInterp_at_fin f 0
    simpa using this.symm
  · rw [if_neg h0]
    by_cases h1 : 1 ≤ v
    · have hv : v = 1 := le_antisymm hv1 h1
      rw [if_pos h1, hv]
      have := meshInterp_at_fin f ⟨20, by omega⟩
      norm_num at this
      exact this.symm
    · rw [if_neg h1]
      dsimp only
      have hvlt : v < 1 := lt_of_not_ge h1
      set m : ℕ := Nat.floor (20 * v) with hm_def
      have hm_lt : m < 20 := by
        rw [hm_def, Nat.floor_lt (by linarith)]
        norm_num; linarith
      have hmin : min 19 (Nat.floor (20 * v)) = m := by rw [← hm_def]; omega
      have hf0 : (⟨min 19 (Nat.floor (20 * v)), by omega⟩ : Fin 21) = ⟨m, by omega⟩ :=
        Fin.ext hmin
      have hf1 : (⟨min 19 (Nat.floor (20 * v)) + 1, by omega⟩ : Fin 21) = ⟨m + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hlo : (m : ℝ) ≤ 20 * v := by rw [hm_def]; exact Nat.floor_le (by linarith)
      have hhi : 20 * v < (m : ℝ) + 1 := by rw [hm_def]; exact Nat.lt_floor_add_one (20 * v)
      rw [meshInterp_on_Icc _ hm_lt (by linarith) (by push_cast; linarith)]
      simp only [show m < 21 by omega, show m + 1 < 21 by omega, ↓reduceDIte]
      rw [hf0, hf1, hmin]

theorem evalRationalControl_eq (z : Fin 21 → ℚ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ClmDMain.evalRationalControl z r = ClmDControls.controlOfRatBreakpoints z r := by
  exact interpMesh_eq_meshInterp (fun k => (z k : ℝ)) hr0 hr1

lemma controlOfRatBreakpoints_at_fin (z : Fin 21 → ℚ) (k : Fin 21) :
    ClmDControls.controlOfRatBreakpoints z ((k.1 : ℝ) / 20) = (z k : ℝ) :=
  meshInterp_at_fin (fun j => (z j : ℝ)) k

theorem isRationalControl_of_isControl {t x : ℚ} {z : Fin 21 → ℚ}
    (h : IsControl (t : ℝ) (x : ℝ) (ClmDControls.controlOfRatBreakpoints z)) :
    ClmDMain.IsRationalControl t x z := by
  rcases h with ⟨_, hz0, hz1, hderiv, hlb⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 := controlOfRatBreakpoints_at_fin z 0
    simp only [Fin.val_zero, Nat.cast_zero, zero_div] at h0
    have : (z 0 : ℝ) = (0 : ℚ) := by simpa [h0] using hz0
    exact_mod_cast this
  · have h1 := controlOfRatBreakpoints_at_fin z ⟨20, by omega⟩
    norm_num at h1
    have : (z ⟨20, by omega⟩ : ℝ) = (t : ℝ) := by rw [← h1, hz1]
    exact_mod_cast this
  · intro k
    set a : ℝ := ((z k.succ : ℝ) - (z k.castSucc : ℝ)) * 20
    set c : ℝ := (z k.castSucc : ℝ) - a * ((k.1 : ℝ) / 20)
    set r₀ : ℝ := ((k.1 : ℝ) + 1 / 2) / 20
    have hr₀_lo : (k.1 : ℝ) / 20 < r₀ := by dsimp [r₀]; linarith
    have hr₀_hi : r₀ < ((k.1 + 1 : ℕ) : ℝ) / 20 := by dsimp [r₀]; push_cast; linarith
    have hev : ClmDControls.controlOfRatBreakpoints z =ᶠ[𝓝 r₀] fun r => a * r + c := by
      filter_upwards [Ioo_mem_nhds hr₀_lo hr₀_hi] with r hr
      change meshInterp (fun j => if hj : j < 21 then (z ⟨j, hj⟩ : ℝ) else 0) r = a * r + c
      rw [meshInterp_on_Icc _ k.2 hr.1.le hr.2.le]
      simp only [show k.1 < 21 by omega, show k.1 + 1 < 21 by omega, ↓reduceDIte]
      change (1 - (20 * r - (k.1 : ℝ))) * (z k.castSucc : ℝ) +
        (20 * r - (k.1 : ℝ)) * (z k.succ : ℝ) = a * r + c
      dsimp [a, c]
      ring
    have hda_lin : HasDerivAt (fun r : ℝ => a * r + c) a r₀ := by
      simpa using ((hasDerivAt_id r₀).const_mul a).add_const c
    have hda : HasDerivAt (ClmDControls.controlOfRatBreakpoints z) a r₀ :=
      hda_lin.congr_of_eventuallyEq hev
    have hr₀_mem : r₀ ∈ Set.Ioo (meshPoint k.1) (meshPoint (k.1 + 1)) := by
      simp only [Set.mem_Ioo, meshPoint, meshN, Nat.cast_ofNat]
      exact ⟨hr₀_lo, hr₀_hi⟩
    have hb := hderiv k.1 k.2 r₀ hr₀_mem
    rw [hda.deriv] at hb
    dsimp [a] at hb
    refine ⟨(Rat.cast_le (K := ℝ)).mp (by push_cast; exact hb.1),
      (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hb.2)⟩
  · intro k
    have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) / 20 := by positivity
    have hk1 : (k.1 : ℝ) / 20 ≤ 1 := by
      have : (k.1 : ℝ) ≤ 20 := by exact_mod_cast Nat.le_of_lt_succ k.2
      linarith
    have hb := hlb ((k.1 : ℝ) / 20) ⟨hk0, hk1⟩
    rw [controlOfRatBreakpoints_at_fin z k] at hb
    exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hb)

theorem controlOfRatBreakpoints_smoothed (t x η : ℚ) :
    ClmDControls.controlOfRatBreakpoints (ClmDControls.smoothedBreakpointsQ t x η) =
      smoothedControl (t : ℝ) (x : ℝ) (η : ℝ) := by
  funext r
  unfold ClmDControls.controlOfRatBreakpoints smoothedControl meshInterp
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < meshN + 1 := Finset.mem_range.mp hk
  dsimp only
  rw [dif_pos hk']
  congr 1
  simp only [ClmDControls.smoothedBreakpointsQ, ClmDControls.smoothedControlBreakpointQ,
    smoothedControlBreakpoint, meshPoint]
  by_cases hη : η = 0
  · subst hη
    simp [Rat.cast_min]
  · have hηR : (η : ℝ) ≠ 0 := by exact_mod_cast hη
    simp [hη, hηR, Rat.cast_min]

/-! ### 3. Cost table & baseline equality -/

private lemma array_getD_eq_toList_getD {α : Type*} (a : Array α) (i : ℕ) (d : α) :
    a.getD i d = a.toList.getD i d := by
  by_cases h : i < a.size <;> simp [Array.getD, List.getD, h]

private lemma exposureKnotQ_eq (j : Fin 12) :
    ClmDMain.exposureKnot j.1 = UL.exposureKnotsQ j := by
  unfold ClmDMain.exposureKnot
  rw [array_getD_eq_toList_getD]
  have h : ∀ (n : ℕ) (q : ℚ), ClmDMain.exposureKnotsArray.toList.getD j.1 0 = n →
      (n : ℚ) / 10 ^ 4 = q → UL.exposureKnotsQ j = q →
      (ClmDMain.exposureKnotsArray.toList.getD j.1 0 : ℚ) / 10 ^ 4 = UL.exposureKnotsQ j := by
    rintro n q h1 h2 h3; rw [h1, h2, h3]
  fin_cases j
  · exact h 0 0 rfl (by norm_num) rfl
  · exact h 860 (86 / 1000) rfl (by norm_num) rfl
  · exact h 1800 (180 / 1000) rfl (by norm_num) rfl
  · exact h 3000 (300 / 1000) rfl (by norm_num) rfl
  · exact h 4300 (430 / 1000) rfl (by norm_num) rfl
  · exact h 5900 (590 / 1000) rfl (by norm_num) rfl
  · exact h 7850 (785 / 1000) rfl (by norm_num) rfl
  · exact h 10000 1 rfl (by norm_num) rfl
  · exact h 13200 (1320 / 1000) rfl (by norm_num) rfl
  · exact h 18000 (1800 / 1000) rfl (by norm_num) rfl
  · exact h 24800 (2480 / 1000) rfl (by norm_num) rfl
  · exact h 35000 (3500 / 1000) rfl (by norm_num) rfl

private lemma exposureKnot_eq (j : Fin 12) :
    (ClmDMain.exposureKnot j.1 : ℝ) = UL.exposureKnot j := by
  rw [exposureKnotQ_eq j, UL.exposureKnot]

private lemma exposureKnotsQ_lt_succ (i : Fin 11) :
    UL.exposureKnotsQ i.castSucc < UL.exposureKnotsQ i.succ := by
  fin_cases i
  · change (0 : ℚ) < 86 / 1000; norm_num
  · change (86 / 1000 : ℚ) < 180 / 1000; norm_num
  · change (180 / 1000 : ℚ) < 300 / 1000; norm_num
  · change (300 / 1000 : ℚ) < 430 / 1000; norm_num
  · change (430 / 1000 : ℚ) < 590 / 1000; norm_num
  · change (590 / 1000 : ℚ) < 785 / 1000; norm_num
  · change (785 / 1000 : ℚ) < 1; norm_num
  · change (1 : ℚ) < 1320 / 1000; norm_num
  · change (1320 / 1000 : ℚ) < 1800 / 1000; norm_num
  · change (1800 / 1000 : ℚ) < 2480 / 1000; norm_num
  · change (2480 / 1000 : ℚ) < 3500 / 1000; norm_num

private lemma exposureKnotsQ_strictMono : StrictMono UL.exposureKnotsQ := by
  intro a b hab
  have h : ∀ k (hk : k < 12), a.1 < k → UL.exposureKnotsQ a < UL.exposureKnotsQ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _ h; omega
    | succ k ih =>
      intro hk hak
      have hstep : UL.exposureKnotsQ ⟨k, by omega⟩ < UL.exposureKnotsQ ⟨k + 1, hk⟩ :=
        exposureKnotsQ_lt_succ ⟨k, by omega⟩
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hak) with heq | hlt
      · have ha : a = ⟨k, by omega⟩ := Fin.ext heq
        rwa [ha]
      · exact lt_trans (ih (by omega) hlt) hstep
  exact h b.1 b.2 hab

private lemma exposureKnot_strictMono : StrictMono UL.exposureKnot := by
  intro i j hij
  exact Rat.cast_strictMono (exposureKnotsQ_strictMono hij)

private lemma exposureKnot_zero : UL.exposureKnot 0 = 0 := by
  simp [UL.exposureKnot, UL.exposureKnotsQ]

private lemma exposureKnot_eleven : UL.exposureKnot 11 = (ClmDMain.exposureQ : ℝ) := by
  norm_num [UL.exposureKnot, UL.exposureKnotsQ, ClmDMain.exposureQ]

private lemma interpExposureAux_on_seg (ys : Fin 12 → ℝ) (q : ℝ) :
    ∀ (m : ℕ), m ≤ 10 → ∀ (j : Fin 11), j.1 ≤ m →
      UL.exposureKnot j.castSucc ≤ q → q ≤ UL.exposureKnot j.succ →
      ClmDMain.interpExposureAux ys q m =
        (1 - (q - UL.exposureKnot j.castSucc) /
            (UL.exposureKnot j.succ - UL.exposureKnot j.castSucc)) * ys j.castSucc +
        ((q - UL.exposureKnot j.castSucc) /
            (UL.exposureKnot j.succ - UL.exposureKnot j.castSucc)) * ys j.succ
  | 0, _, j, hj, _, _ => by
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    simp only [ClmDMain.interpExposureAux, Fin.castSucc_zero, Fin.succ_zero_eq_one]
    rw [show (ClmDMain.exposureKnot 0 : ℝ) = UL.exposureKnot 0 from exposureKnot_eq 0,
        show (ClmDMain.exposureKnot 1 : ℝ) = UL.exposureKnot 1 from exposureKnot_eq 1]
  | i + 1, hm, j, hj, hlo, hhi => by
    have hi1 : (ClmDMain.exposureKnot (i + 1) : ℝ) = UL.exposureKnot ⟨i + 1, by omega⟩ :=
      exposureKnot_eq ⟨i + 1, by omega⟩
    have hi2 : (ClmDMain.exposureKnot (i + 2) : ℝ) = UL.exposureKnot ⟨i + 2, by omega⟩ :=
      exposureKnot_eq ⟨i + 2, by omega⟩
    simp only [ClmDMain.interpExposureAux]
    by_cases hji : j.1 ≤ i
    · have hqle : q ≤ (ClmDMain.exposureKnot (i + 1) : ℝ) := by
        rw [hi1]
        refine hhi.trans (exposureKnot_strictMono.monotone ?_)
        change j.1 + 1 ≤ i + 1
        omega
      rw [if_pos hqle]
      exact interpExposureAux_on_seg ys q i (by omega) j hji hlo hhi
    · have hi1_lt : i + 1 < 11 := Nat.lt_succ_of_le hm
      have hjeq : j = ⟨i + 1, hi1_lt⟩ := Fin.ext (by dsimp; omega)
      subst hjeq
      by_cases hqle : q ≤ (ClmDMain.exposureKnot (i + 1) : ℝ)
      · rw [if_pos hqle]
        have hi1_lt12 : i + 1 < 12 := Nat.lt_succ_of_lt hi1_lt
        have hqeq : q = UL.exposureKnot ⟨i + 1, hi1_lt12⟩ := by
          rw [hi1] at hqle
          exact le_antisymm hqle hlo
        let j' : Fin 11 := ⟨i, Nat.lt_of_succ_lt hi1_lt⟩
        have hlt' : UL.exposureKnot j'.castSucc < UL.exposureKnot j'.succ :=
          exposureKnot_strictMono (show j'.castSucc < j'.succ from Fin.castSucc_lt_succ)
        have hsucc' : j'.succ = ⟨i + 1, hi1_lt12⟩ := rfl
        have hih := interpExposureAux_on_seg ys q i (by omega) j' le_rfl
          (by rw [hqeq, ← hsucc']; exact hlt'.le) (by rw [hqeq, ← hsucc'])
        have hne' : UL.exposureKnot j'.succ - UL.exposureKnot j'.castSucc ≠ 0 :=
          sub_ne_zero.mpr hlt'.ne'
        have hcs : (⟨i + 1, hi1_lt⟩ : Fin 11).castSucc = j'.succ := rfl
        rw [hih, hqeq, ← hsucc', hcs, div_self hne']
        simp
      · rw [if_neg hqle, hi1, hi2]
        have hm1 : min 11 (i + 1) = i + 1 := by omega
        have hm2 : min 11 (i + 2) = i + 2 := by omega
        simp only [hm1, hm2]
        rfl

private lemma exists_exposure_seg (q : ℝ) :
    ∀ (m : ℕ) (hm : m ≤ 11), UL.exposureKnot 0 ≤ q → q < UL.exposureKnot ⟨m, by omega⟩ →
      ∃ j : Fin 11, j.1 < m ∧ UL.exposureKnot j.castSucc ≤ q ∧ q < UL.exposureKnot j.succ
  | 0, _, h0, hlt => absurd hlt (not_lt_of_ge h0)
  | m + 1, hm, h0, hlt => by
    by_cases hq : q < UL.exposureKnot ⟨m, by omega⟩
    · obtain ⟨j, hjm, h1, h2⟩ := exists_exposure_seg q m (by omega) h0 hq
      exact ⟨j, by omega, h1, h2⟩
    · exact ⟨⟨m, by omega⟩, Nat.lt_succ_self m, not_lt.mp hq, hlt⟩

private lemma interpExposureAux_eq_exposureInterp (ys : Fin 12 → ℝ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ (ClmDMain.exposureQ : ℝ)) :
    ClmDMain.interpExposureAux ys q 10 = UL.exposureInterp ys q := by
  unfold UL.exposureInterp
  by_cases h0 : q ≤ UL.exposureKnot 0
  · rw [if_pos h0]
    have hqeq : q = UL.exposureKnot 0 := le_antisymm h0 (by rwa [exposureKnot_zero])
    have hlt : UL.exposureKnot (0 : Fin 11).castSucc < UL.exposureKnot (0 : Fin 11).succ :=
      exposureKnot_strictMono Fin.castSucc_lt_succ
    rw [interpExposureAux_on_seg ys q 10 le_rfl 0 (by omega) (by rw [hqeq]; rfl)
      (by rw [hqeq]; exact hlt.le)]
    simp [hqeq]
  · rw [if_neg h0]
    by_cases h11 : UL.exposureKnot 11 ≤ q
    · rw [if_pos h11]
      have hqeq : q = UL.exposureKnot 11 := le_antisymm (by rwa [exposureKnot_eleven]) h11
      let j10 : Fin 11 := ⟨10, by omega⟩
      have hlt : UL.exposureKnot j10.castSucc < UL.exposureKnot j10.succ :=
        exposureKnot_strictMono Fin.castSucc_lt_succ
      have hsucc : j10.succ = (11 : Fin 12) := rfl
      rw [interpExposureAux_on_seg ys q 10 le_rfl j10 le_rfl
        (by rw [hqeq, ← hsucc]; exact hlt.le) (by rw [hqeq, ← hsucc])]
      rw [hqeq, ← hsucc, div_self (sub_ne_zero.mpr hlt.ne')]
      simp [hsucc]
    · rw [if_neg h11]
      obtain ⟨j, _, hj1, hj2⟩ := exists_exposure_seg q 11 le_rfl
        (le_of_not_ge h0) (lt_of_not_ge h11)
      rw [interpExposureAux_on_seg ys q 10 le_rfl j (by omega) hj1 hj2.le]
      symm
      rw [Finset.sum_eq_single j]
      · rw [if_pos ⟨hj1, hj2⟩]
      · intro j' _ hne
        rw [if_neg]
        rintro ⟨h1', h2'⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : j'.succ ≤ j.castSucc := by
            change j'.1 + 1 ≤ j.1; exact hlt
          exact absurd (lt_of_lt_of_le h2' (exposureKnot_strictMono.monotone this))
            (not_lt_of_ge hj1)
        · have : j.succ ≤ j'.castSucc := by
            change j.1 + 1 ≤ j'.1; exact hgt
          exact absurd (lt_of_lt_of_le hj2 (exposureKnot_strictMono.monotone this))
            (not_lt_of_ge h1')
      · intro h; exact absurd (Finset.mem_univ j) h

private def eqRowNatInt : List ℕ → List ℤ → Bool
  | [], [] => true
  | n :: ns, Int.ofNat m :: ms => Nat.beq n m && eqRowNatInt ns ms
  | _, _ => false

private lemma eqRowNatInt_sound : ∀ (ns : List ℕ) (zs : List ℤ),
    eqRowNatInt ns zs = true → ∀ k, (ns.getD k 0 : ℤ) = zs.getD k 0
  | [], [], _, k => by simp [List.getD]
  | n :: ns, Int.ofNat m :: ms, h, k => by
    simp only [eqRowNatInt, Bool.and_eq_true] at h
    have hnm : n = m := Nat.eq_of_beq_eq_true h.1
    cases k with
    | zero => simp [List.getD, hnm]
    | succ k => simpa [List.getD] using eqRowNatInt_sound ns ms h.2 k
  | [], _ :: _, h, _ => by simp [eqRowNatInt] at h
  | _ :: _, [], h, _ => by simp [eqRowNatInt] at h
  | _ :: _, Int.negSucc _ :: _, h, _ => by simp [eqRowNatInt] at h

private def eqRowsNatInt : List (Array ℕ) → List (List ℤ) → Bool
  | [], [] => true
  | a :: as, r :: rs => eqRowNatInt a.toList r && eqRowsNatInt as rs
  | _, _ => false

private lemma eqRowsNatInt_sound : ∀ (as : List (Array ℕ)) (rs : List (List ℤ)),
    eqRowsNatInt as rs = true →
    ∀ i k, ((as.getD i #[]).toList.getD k 0 : ℤ) = (rs.getD i []).getD k 0
  | [], [], _, i, k => by simp [List.getD]
  | a :: as, r :: rs, h, i, k => by
    simp only [eqRowsNatInt, Bool.and_eq_true] at h
    cases i with
    | zero => simpa [List.getD] using eqRowNatInt_sound a.toList r h.1 k
    | succ i => simpa [List.getD] using eqRowsNatInt_sound as rs h.2 i k
  | [], _ :: _, h, _, _ => by simp [eqRowsNatInt] at h
  | _ :: _, [], h, _, _ => by simp [eqRowsNatInt] at h

private def checkAllKnots : List (List (Array ℕ)) → List (List ℤ) → Bool
  | [], [] => true
  | c :: cs, rs => eqRowsNatInt c (rs.take 8) && checkAllKnots cs (rs.drop 8)
  | [], _ :: _ => false

private lemma checkAllKnots_sound : ∀ (cs : List (List (Array ℕ))) (rs : List (List ℤ)),
    checkAllKnots cs rs = true →
    ∀ j < cs.length, ∀ r < 8, ∀ k,
      (((cs.getD j []).getD r #[]).toList.getD k 0 : ℤ) = (rs.getD (j * 8 + r) []).getD k 0
  | [], _, _, j, hj, _, _, _ => by simp at hj
  | c :: cs, rs, h, j, hj, r, hr, k => by
    simp only [checkAllKnots, Bool.and_eq_true] at h
    cases j with
    | zero =>
      have h0 := eqRowsNatInt_sound c (rs.take 8) h.1 r k
      have htake : (rs.take 8).getD r [] = rs.getD r [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hr]
      rw [htake] at h0
      simpa [List.getD] using h0
    | succ j =>
      simp only [List.length_cons] at hj
      have ih := checkAllKnots_sound cs (rs.drop 8) h.2 j (by omega) r hr k
      have hdrop : (rs.drop 8).getD (j * 8 + r) [] = rs.getD ((j + 1) * 8 + r) [] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
        congr 2; omega
      rw [hdrop] at ih
      simpa [List.getD] using ih

private def knotRowsList : List (List (Array ℕ)) :=
  [ClmDMain.costKnot0.toList, ClmDMain.costKnot1.toList, ClmDMain.costKnot2.toList,
   ClmDMain.costKnot3.toList, ClmDMain.costKnot4.toList, ClmDMain.costKnot5.toList,
   ClmDMain.costKnot6.toList, ClmDMain.costKnot7.toList, ClmDMain.costKnot8.toList,
   ClmDMain.costKnot9.toList, ClmDMain.costKnot10.toList, ClmDMain.costKnot11.toList]

private lemma checkBaseline_eq_true :
    eqRowNatInt ClmDMain.baselineArray.toList paperBaselineNums = true := by
  decide +kernel

private lemma checkAllKnots_eq_true :
    checkAllKnots knotRowsList paperCostRows = true := by
  decide +kernel

private lemma baselineKnot_eq (j : Fin 12) :
    ClmDMain.baselineKnot j.1 = paperBaseline j := by
  have hz : (ClmDMain.baselineArray.getD j.1 0 : ℤ) = paperBaselineNums.getD j.1 0 := by
    rw [array_getD_eq_toList_getD]
    exact eqRowNatInt_sound _ _ checkBaseline_eq_true j.1
  have hq : (ClmDMain.baselineArray.getD j.1 0 : ℚ) = (paperBaselineNums.getD j.1 0 : ℚ) := by
    exact_mod_cast hz
  simp only [ClmDMain.baselineKnot, paperBaseline, paperCostDenom, hq]
  norm_num

private lemma knotRowsList_getD (j : Fin 12) :
    knotRowsList.getD j.1 [] = (ClmDMain.costKnotRows j.1).toList := by
  fin_cases j <;> rfl

private lemma costTableKnot_eq (j : Fin 12) (τ : Fin 4) (e : Bool) (k : Fin 21) :
    ClmDMain.costTableKnot j.1 τ e k.1 = paperEntry τ (if e then 1 else 0) j k := by
  set r : ℕ := τ.1 * 2 + (if e then 1 else 0)
  have hr : r < 8 := by dsimp [r]; cases e <;> simp <;> omega
  have hj : j.1 < knotRowsList.length := j.2
  have hz := checkAllKnots_sound knotRowsList paperCostRows checkAllKnots_eq_true j.1 hj r hr k.1
  rw [knotRowsList_getD j] at hz
  rw [← array_getD_eq_toList_getD, ← array_getD_eq_toList_getD] at hz
  have hidx : j.1 * 8 + r = j.1 * 8 + τ.1 * 2 + (if e then (1 : Fin 2) else 0).1 := by
    dsimp [r]
    cases e
    · simp
    · simp; omega
  rw [hidx] at hz
  have hq : (((ClmDMain.costKnotRows j.1).getD r #[]).getD k.1 0 : ℚ) =
      ((paperCostRows.getD (j.1 * 8 + τ.1 * 2 + (if e then (1 : Fin 2) else 0).1) []).getD
        k.1 0 : ℚ) := by
    exact_mod_cast hz
  simp only [ClmDMain.costTableKnot, paperEntry, paperCostDenom]
  change (((ClmDMain.costKnotRows j.1).getD r #[]).getD k.1 0 : ℚ) / 10 ^ 9 = _
  rw [hq]
  norm_num

theorem baselineAt_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ (ClmDMain.exposureQ : ℝ)) :
    ClmDMain.baselineAt q = paperCostTable.evalBaseline q := by
  unfold ClmDMain.baselineAt CostTable.evalBaseline
  rw [interpExposureAux_eq_exposureInterp _ hq0 hq1]
  congr 1
  funext j
  simp [paperCostTable, baselineKnot_eq j]

theorem costAt_eq (τ : Fin 4) (e : Bool) {q v : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ (ClmDMain.exposureQ : ℝ))
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ClmDMain.costAt τ e q v = paperCostTable.eval τ (if e then 1 else 0) q v := by
  unfold ClmDMain.costAt CostTable.eval
  rw [interpExposureAux_eq_exposureInterp _ hq0 hq1]
  congr 1
  funext j
  rw [interpMesh_eq_meshInterp _ hv0 hv1]
  unfold CostTable.evalAtKnot
  congr 1
  funext k
  by_cases hk : k < 21
  · simp [hk, paperCostTable, costTableKnot_eq j τ e ⟨k, hk⟩]
  · simp [hk]

/-! ### 4. Predecessor mass equalities -/

theorem alg1PredMass_eq_predecessorMass {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (π : UL.PermanentOrder V) (i : V) :
    alg1PredMass d π i = predecessorMass d π.precedes i := by
  unfold alg1PredMass predecessorMass
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), if_neg (lt_irrefl _), zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : π.rank j < π.rank i
  · simp [UL.PermanentOrder.precedes, h]
  · simp [UL.PermanentOrder.precedes, h]

theorem orderPredecessorMass_eq_predecessorMass {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (π : UL.PermanentOrder V) (i : V) :
    orderPredecessorMass π d i = predecessorMass d π.precedes i := by
  rw [← alg1PredMass_eq_predecessorMass]
  unfold orderPredecessorMass alg1PredMass
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : π.rank j < π.rank i
  · simp [UL.PermanentOrder.precedes, h]
  · simp [UL.PermanentOrder.precedes, h]

theorem clmDMain_predMass_eq_controls {n : ℕ} (d : Option (Fin n) → ℚ)
    (π : ClmDMain.PermanentOrder (Option (Fin n))) (v : Option (Fin n)) :
    ClmDMain.predecessorMassRat d π v = ClmDControls.predecessorMassRat d (toULOrder π) v :=
  rfl

theorem controls_predMass_cast {n : ℕ} (d : Option (Fin n) → ℚ)
    (π : UL.PermanentOrder (Option (Fin n))) (v : Option (Fin n)) :
    (ClmDControls.predecessorMassRat d π v : ℝ) =
      orderPredecessorMass π (fun u => (d u : ℝ)) v := by
  unfold ClmDControls.predecessorMassRat orderPredecessorMass
  push_cast
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : π.rank u < π.rank v
  · simp [UL.PermanentOrder.precedes, h]
  · simp [UL.PermanentOrder.precedes, h]

/-! ### 5. Measure-theoretic helpers & `meshTestPassesWithGamma → passesMeshTestsOn` -/

private lemma meshPoints_subset_Icc : meshPoints ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro v ⟨k, hk, rfl⟩
  simp only [Set.mem_Icc, meshPoint, meshN, Nat.cast_ofNat]
  have hk' : (k : ℝ) ≤ 20 := by exact_mod_cast hk
  constructor <;> [positivity; linarith]

private lemma meshPoints_measurableSet : MeasurableSet meshPoints := by
  have hfin : meshPoints.Finite := by
    refine (Set.finite_Iic meshN).image meshPoint |>.subset ?_
    rintro v ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩
  exact hfin.measurableSet

private noncomputable def meshMeasureOfWeights (w : Fin (meshN + 1) → ℝ) : Measure ℝ :=
  ∑ k : Fin (meshN + 1), ENNReal.ofReal (w k) • Measure.dirac (meshPoint k.1)

private lemma ae_eq_const_dirac (g : ℝ → ℝ) (x : ℝ) :
    g =ᵐ[Measure.dirac x] fun _ => g x := by
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (t := ({x} : Set ℝ)ᶜ) ?_ ?_
  · intro v hv hmem
    simp only [Set.mem_singleton_iff] at hmem
    exact hv (by simp [hmem])
  · rw [Measure.dirac_apply' x (measurableSet_singleton x).compl]
    simp

private lemma integral_meshMeasureOfWeights (w : Fin (meshN + 1) → ℝ)
    (hw : ∀ k, 0 ≤ w k) (g : ℝ → ℝ) :
    ∫ v, g v ∂(meshMeasureOfWeights w) = ∑ k : Fin (meshN + 1), w k * g (meshPoint k.1) := by
  unfold meshMeasureOfWeights
  rw [integral_finset_sum_measure]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hw k)]
    congr 1
    rw [integral_congr_ae (ae_eq_const_dirac g (meshPoint k.1)), integral_const]
    simp
  · intro k _
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact (integrable_const (g (meshPoint k.1))).congr (ae_eq_const_dirac g (meshPoint k.1)).symm

private lemma isMeshLawFor_meshMeasureOfWeights {q X : ℝ} (w : Fin (meshN + 1) → ℝ)
    (hw_nn : ∀ k, 0 ≤ w k) (hw_sum : ∑ k, w k = 1)
    (hw_mean : X ≤ ∑ k, w k * meshPoint k.1 ∧ ∑ k, w k * meshPoint k.1 ≤ exposureUpper q) :
    IsMeshLawFor q X (meshMeasureOfWeights w) := by
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · simp only [meshMeasureOfWeights, Measure.finset_sum_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hw_nn k), hw_sum, ENNReal.ofReal_one]
  · rw [ae_iff]
    change meshMeasureOfWeights w meshPointsᶜ = 0
    simp only [meshMeasureOfWeights, Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul,
      Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left]
    intro k
    rw [Measure.dirac_apply' _ meshPoints_measurableSet.compl,
      Set.indicator_of_notMem (by simp [meshPoints]; exact ⟨k.1, Nat.le_of_lt_succ k.2, rfl⟩),
      mul_zero]
  · rw [integral_meshMeasureOfWeights w hw_nn (fun v => v)]
    exact hw_mean

private lemma uniformUnitMeasure_eq :
    uniformUnitMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  unfold uniformUnitMeasure ProbabilityTheory.cond
  simp [Real.volume_Icc]

private lemma isProbabilityMeasure_uniformUnitMeasure :
    IsProbabilityMeasure uniformUnitMeasure := by
  refine ⟨?_⟩
  rw [uniformUnitMeasure_eq, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private lemma noAtoms_uniformUnitMeasure : NoAtoms uniformUnitMeasure := by
  refine ⟨fun x => ?_⟩
  rw [uniformUnitMeasure_eq, Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null Set.inter_subset_left (measure_singleton x)

private lemma isProbabilityMeasure_keyMeasure (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasure V) := by
  haveI := isProbabilityMeasure_uniformUnitMeasure
  unfold keyMeasure
  infer_instance

private lemma setOf_keyClassOfKey_zero :
    {x : ℝ | keyClassOfKey x = 0} = Set.Iio (9 / 100) := by
  ext x; simp only [Set.mem_setOf_eq, Set.mem_Iio, keyClassOfKey]
  split_ifs with h1 h2 h3
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩

private lemma setOf_keyClassOfKey_one :
    {x : ℝ | keyClassOfKey x = 1} = Set.Ico (9 / 100) (24 / 100) := by
  ext x; simp only [Set.mem_setOf_eq, Set.mem_Ico, keyClassOfKey]
  split_ifs with h1 h2 h3
  · exact ⟨fun h => absurd h (by decide), fun h => by linarith [h.1]⟩
  · exact ⟨fun _ => ⟨not_lt.mp h1, h2⟩, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h.2 h2⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h.2 h2⟩

private lemma setOf_keyClassOfKey_two :
    {x : ℝ | keyClassOfKey x = 2} = Set.Ico (24 / 100) (1 / 2) := by
  ext x; simp only [Set.mem_setOf_eq, Set.mem_Ico, keyClassOfKey]
  split_ifs with h1 h2 h3
  · exact ⟨fun h => absurd h (by decide), fun h => by linarith [h.1]⟩
  · exact ⟨fun h => absurd h (by decide), fun h => by linarith [h.1]⟩
  · exact ⟨fun _ => ⟨not_lt.mp h2, h3⟩, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h.2 h3⟩

private lemma setOf_keyClassOfKey_three :
    {x : ℝ | keyClassOfKey x = 3} = Set.Ici (1 / 2) := by
  ext x; simp only [Set.mem_setOf_eq, Set.mem_Ici, keyClassOfKey]
  split_ifs with h1 h2 h3
  · exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩
  · exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩
  · exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩
  · exact ⟨fun _ => not_lt.mp h3, fun _ => rfl⟩

private lemma measurableSet_keyClassOfKey_eq (c : KeyClass) :
    MeasurableSet {x : ℝ | keyClassOfKey x = c} := by
  match c with
  | 0 => rw [setOf_keyClassOfKey_zero]; exact measurableSet_Iio
  | 1 => rw [setOf_keyClassOfKey_one]; exact measurableSet_Ico
  | 2 => rw [setOf_keyClassOfKey_two]; exact measurableSet_Ico
  | 3 => rw [setOf_keyClassOfKey_three]; exact measurableSet_Ici

private lemma keyClassProb_nonneg (c : KeyClass) : 0 ≤ keyClassProb c := by
  match c with
  | 0 | 1 | 2 | 3 => norm_num [keyClassProb]

private lemma uniformUnitMeasure_keyClassOfKey (c : KeyClass) :
    uniformUnitMeasure {x : ℝ | keyClassOfKey x = c} = ENNReal.ofReal (keyClassProb c) := by
  rw [uniformUnitMeasure_eq, Measure.restrict_apply (measurableSet_keyClassOfKey_eq c)]
  match c with
  | 0 =>
    have h : Set.Iio (9 / 100 : ℝ) ∩ Set.Icc 0 1 = Set.Ico 0 (9 / 100) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      exact ⟨fun ⟨a, b, _⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a, by linarith⟩⟩
    rw [setOf_keyClassOfKey_zero, h, Real.volume_Ico]; norm_num [keyClassProb]
  | 1 =>
    have h : Set.Ico (9 / 100 : ℝ) (24 / 100) ∩ Set.Icc 0 1 = Set.Ico (9 / 100) (24 / 100) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc]
      exact ⟨fun ⟨a, _⟩ => a, fun ⟨a, b⟩ => ⟨⟨a, b⟩, by linarith, by linarith⟩⟩
    rw [setOf_keyClassOfKey_one, h, Real.volume_Ico]; norm_num [keyClassProb]
  | 2 =>
    have h : Set.Ico (24 / 100 : ℝ) (1 / 2) ∩ Set.Icc 0 1 = Set.Ico (24 / 100) (1 / 2) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc]
      exact ⟨fun ⟨a, _⟩ => a, fun ⟨a, b⟩ => ⟨⟨a, b⟩, by linarith, by linarith⟩⟩
    rw [setOf_keyClassOfKey_two, h, Real.volume_Ico]; norm_num [keyClassProb]
  | 3 =>
    have h : Set.Ici (1 / 2 : ℝ) ∩ Set.Icc 0 1 = Set.Icc (1 / 2) 1 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun ⟨a, _, c⟩ => ⟨a, c⟩, fun ⟨a, b⟩ => ⟨a, by linarith, b⟩⟩
    rw [setOf_keyClassOfKey_three, h, Real.volume_Icc]; norm_num [keyClassProb]

private lemma ae_injective_keyMeasure (V : Type*) [Fintype V] :
    ∀ᵐ θ ∂(keyMeasure V), Function.Injective θ := by
  classical
  haveI := isProbabilityMeasure_uniformUnitMeasure
  haveI := noAtoms_uniformUnitMeasure
  rw [ae_iff]
  have hsub : {θ : V → ℝ | ¬ Function.Injective θ} ⊆
      ⋃ u : V, ⋃ v : V, if u = v then ∅ else {θ : V → ℝ | θ u = θ v} := by
    intro θ hθ
    simp only [Set.mem_setOf_eq, Function.Injective, not_forall] at hθ
    obtain ⟨u, v, huv, hne⟩ := hθ
    exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨v, by simp [hne, huv]⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun u => measure_iUnion_null fun v => ?_)
  by_cases huv : u = v
  · simp [huv]
  · rw [if_neg huv]
    let f : (V → ℝ) → ℝ × ℝ := fun θ => (θ u, θ v)
    have hf : Measurable f := (measurable_pi_apply u).prodMk (measurable_pi_apply v)
    have hmap : (keyMeasure V).map f = uniformUnitMeasure.prod uniformUnitMeasure := by
      refine (Measure.prod_eq fun s t hs ht => ?_).symm
      rw [Measure.map_apply hf (hs.prod ht)]
      have hpre : f ⁻¹' (s ×ˢ t) =
          Set.univ.pi (fun w : V => if w = u then s else if w = v then t else Set.univ) := by
        ext θ
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, f]
        constructor
        · rintro ⟨hsu, htv⟩ w
          split_ifs with hwu hwv
          · rwa [hwu]
          · rwa [hwv]
          · trivial
        · intro h
          refine ⟨by simpa using h u, ?_⟩
          have hv := h v
          simpa [Ne.symm huv] using hv
      rw [hpre, keyMeasure, Measure.pi_pi]
      rw [← Finset.prod_subset (s₁ := ({u, v} : Finset V)) (Finset.subset_univ _)]
      · rw [Finset.prod_pair huv]
        simp [Ne.symm huv]
      · intro w _ hw
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        simp [hw.1, hw.2]
    have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have : keyMeasure V {θ : V → ℝ | θ u = θ v} =
        ((keyMeasure V).map f) {p : ℝ × ℝ | p.1 = p.2} :=
      (Measure.map_apply hf hdiag).symm
    rw [this, hmap, Measure.prod_apply hdiag]
    simp

private def extendKeysEquiv (V : Type*) : ((V → ℝ) × ℝ) ≃ᵐ (WithPhantom V → ℝ) where
  toFun p := extendKeysWithPhantom p.1 p.2
  invFun θ := (fun v => θ (.base v), θ .phantom)
  left_inv p := by cases p; rfl
  right_inv θ := by funext w; cases w <;> rfl
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun w => ?_
    cases w with
    | base v => exact (measurable_pi_apply v).comp measurable_fst
    | phantom => exact measurable_snd
  measurable_invFun :=
    (measurable_pi_iff.mpr fun v => measurable_pi_apply (WithPhantom.base v)).prodMk
      (measurable_pi_apply WithPhantom.phantom)

private lemma measurePreserving_extendKeys (V : Type*) [Fintype V] :
    MeasurePreserving (extendKeysEquiv V) (keyMeasureWithPhantom V)
      (keyMeasure (WithPhantom V)) := by
  haveI := isProbabilityMeasure_uniformUnitMeasure
  haveI := isProbabilityMeasure_keyMeasure V
  refine ⟨(extendKeysEquiv V).measurable, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (extendKeysEquiv V).measurable (MeasurableSet.univ_pi hs)]
  have hpre : extendKeysEquiv V ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun v : V => s (.base v)) ×ˢ s .phantom := by
    ext ⟨θ, θ_ph⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, extendKeysEquiv,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · intro h
      exact ⟨fun v => h (.base v), h .phantom⟩
    · rintro ⟨h1, h2⟩ w
      cases w with
      | base v => exact h1 v
      | phantom => exact h2
  rw [hpre, keyMeasureWithPhantom, Measure.prod_prod, keyMeasure, Measure.pi_pi]
  have hprod : (∏ w : WithPhantom V, uniformUnitMeasure (s w)) =
      uniformUnitMeasure (s .phantom) * ∏ v : V, uniformUnitMeasure (s (.base v)) := by
    calc (∏ w : WithPhantom V, uniformUnitMeasure (s w))
        = ∏ o : Option V, uniformUnitMeasure (s ((WithPhantom.equivOption V).symm o)) :=
          Fintype.prod_equiv (WithPhantom.equivOption V) _ _ (fun w => by cases w <;> rfl)
      _ = uniformUnitMeasure (s .phantom) * ∏ v : V, uniformUnitMeasure (s (.base v)) := by
          rw [Fintype.prod_option]; rfl
  rw [hprod, mul_comm]

private def piCompEquiv {V₁ V₂ : Type*} (e : V₁ ≃ V₂) : (V₂ → ℝ) ≃ᵐ (V₁ → ℝ) where
  toFun θ := θ ∘ e
  invFun θ := θ ∘ e.symm
  left_inv θ := by funext v; simp
  right_inv θ := by funext v; simp
  measurable_toFun := measurable_pi_iff.mpr fun v => measurable_pi_apply (e v)
  measurable_invFun := measurable_pi_iff.mpr fun v => measurable_pi_apply (e.symm v)

private lemma measurePreserving_piCompEquiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) :
    MeasurePreserving (piCompEquiv e) (keyMeasure V₂) (keyMeasure V₁) := by
  haveI := isProbabilityMeasure_uniformUnitMeasure
  refine ⟨(piCompEquiv e).measurable, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (piCompEquiv e).measurable (MeasurableSet.univ_pi hs)]
  have hpre : piCompEquiv e ⁻¹' Set.univ.pi s = Set.univ.pi (fun w : V₂ => s (e.symm w)) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_univ_pi, piCompEquiv, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk, Function.comp_apply]
    constructor
    · intro h w; simpa using h (e.symm w)
    · intro h v; simpa using h (e v)
  rw [hpre, keyMeasure, Measure.pi_pi]
  exact (Fintype.prod_equiv e _ _ (fun v => by simp)).symm

private lemma permanentOrderOfKeys_rank_lt_iff {V : Type*} [Fintype V]
    {θ : V → ℝ} (hθ : Function.Injective θ) (u v : V) :
    (permanentOrderOfKeys θ).rank u < (permanentOrderOfKeys θ).rank v ↔ θ u < θ v := by
  dsimp only [permanentOrderOfKeys]
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let f : V → Lex (ℝ × Fin (Fintype.card V)) := fun w => toLex (θ w, e₀ w)
  have h_inj : Function.Injective f := fun a b hab => by
    have h1 : (θ a, e₀ a) = (θ b, e₀ b) := ofLex.injective hab
    exact e₀.injective (Prod.ext_iff.mp h1).2
  letI : LinearOrder V := LinearOrder.lift' f h_inj
  let iso : Fin (Fintype.card V) ≃o V := monoEquivOfFin V rfl
  change iso.symm u < iso.symm v ↔ θ u < θ v
  rw [iso.symm.lt_iff_lt]
  change f u < f v ↔ θ u < θ v
  rw [Prod.Lex.lt_iff]
  constructor
  · rintro (hlt | ⟨heq, hlt⟩)
    · exact hlt
    · exact absurd (congrArg e₀ (hθ heq)) hlt.ne
  · intro hlt
    exact Or.inl hlt

private lemma permanentOrderOfKeys_keyClass {V : Type*} [Fintype V] (θ : V → ℝ) (u : V) :
    (permanentOrderOfKeys θ).keyClass u = keyClassOfKey (θ u) :=
  rfl

private lemma mapULOrder_permanentOrderOfKeys {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (e : W₁ ≃ W₂) {θ : W₂ → ℝ} (hθ : Function.Injective θ) :
    mapULOrder e (permanentOrderOfKeys (θ ∘ e)) = permanentOrderOfKeys θ := by
  have hθe : Function.Injective (θ ∘ e) := hθ.comp e.injective
  refine permanentOrder_eq_of_rank_lt_iff (fun w₁ w₂ => ?_) (fun w => ?_)
  · have h1 := mapULOrder_rank_lt_iff e (permanentOrderOfKeys (θ ∘ e)) (e.symm w₁) (e.symm w₂)
    simp only [Equiv.apply_symm_apply] at h1
    rw [h1, permanentOrderOfKeys_rank_lt_iff hθe, permanentOrderOfKeys_rank_lt_iff hθ]
    simp
  · simp [mapULOrder, permanentOrderOfKeys_keyClass]

private lemma restrictOrder_permanentOrderOfKeys {K : Type*} [Fintype K] [DecidableEq K]
    {θ : WithPhantom K → ℝ} (hθ : Function.Injective θ) :
    ClmDControls.restrictOrder (permanentOrderOfKeys θ) =
      permanentOrderOfKeys (fun u => θ (.base u)) := by
  have hbase : Function.Injective (fun u : K => θ (.base u)) :=
    fun _ _ h => WithPhantom.base.inj (hθ h)
  refine permanentOrder_eq_of_rank_lt_iff (fun u v => ?_) (fun u => rfl)
  unfold ClmDControls.restrictOrder
  rw [controls_orderOfInj_rank_lt_iff]
  change (permanentOrderOfKeys θ).rank (.base u) < (permanentOrderOfKeys θ).rank (.base v) ↔ _
  rw [permanentOrderOfKeys_rank_lt_iff hθ, permanentOrderOfKeys_rank_lt_iff hbase]

private lemma rivalIndicatorWithPhantom_of_inj {K : Type*} [Fintype K]
    {θ : WithPhantom K → ℝ} (hθ : Function.Injective θ)
    (A : WithPhantom K) (self : K) :
    rivalIndicatorWithPhantom (permanentOrderOfKeys (fun u => θ (.base u)))
        (fun u => θ (.base u)) (θ .phantom) A self =
      if (permanentOrderOfKeys θ).rank A < (permanentOrderOfKeys θ).rank (.base self)
      then 1 else 0 := by
  have hbase : Function.Injective (fun u : K => θ (.base u)) :=
    fun _ _ h => WithPhantom.base.inj (hθ h)
  have hiff : rivalPrecedes (permanentOrderOfKeys (fun u => θ (.base u)))
      (fun u => θ (.base u)) (θ .phantom) A self ↔
      (permanentOrderOfKeys θ).rank A < (permanentOrderOfKeys θ).rank (.base self) := by
    cases A with
    | base j =>
      simp only [rivalPrecedes, UL.PermanentOrder.precedes,
        permanentOrderOfKeys_rank_lt_iff hbase, permanentOrderOfKeys_rank_lt_iff hθ]
    | phantom =>
      simp only [rivalPrecedes, permanentOrderOfKeys_rank_lt_iff hθ]
  unfold rivalIndicatorWithPhantom
  by_cases h : (permanentOrderOfKeys θ).rank A < (permanentOrderOfKeys θ).rank (.base self)
  · simp [hiff.mpr h, h]
  · simp [mt hiff.mp h, h]

private lemma injOrderSet_eq {W : Type*} [Fintype W] (π : UL.PermanentOrder W) :
    {θ : W → ℝ | Function.Injective θ ∧ permanentOrderOfKeys θ = π} =
      (⋂ u : W, {θ : W → ℝ | keyClassOfKey (θ u) = π.keyClass u}) ∩
      (⋂ u : W, ⋂ v : W, if π.rank u < π.rank v then {θ : W → ℝ | θ u < θ v} else Set.univ) := by
  ext θ
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
  constructor
  · rintro ⟨hinj, rfl⟩
    refine ⟨fun u => rfl, fun u v => ?_⟩
    split_ifs with h
    · exact (permanentOrderOfKeys_rank_lt_iff hinj u v).mp h
    · trivial
  · rintro ⟨hc, hlt⟩
    have hlt' : ∀ u v, π.rank u < π.rank v → θ u < θ v := by
      intro u v h
      have := hlt u v
      rwa [if_pos h] at this
    have hinj : Function.Injective θ := by
      intro u v huv
      by_contra hne
      rcases lt_or_gt_of_ne (π.rank.injective.ne hne) with h | h
      · exact (hlt' u v h).ne huv
      · exact (hlt' v u h).ne huv.symm
    refine ⟨hinj, permanentOrder_eq_of_rank_lt_iff (fun u v => ?_) hc⟩
    rw [permanentOrderOfKeys_rank_lt_iff hinj]
    refine ⟨fun h => ?_, hlt' u v⟩
    by_contra hnot
    rcases lt_or_eq_of_le (not_lt.mp hnot) with hgt | heq
    · exact absurd (hlt' v u hgt) (not_lt_of_gt h)
    · rw [π.rank.injective heq] at h; exact lt_irrefl _ h

private lemma measurableSet_injOrderSet {W : Type*} [Fintype W] (π : UL.PermanentOrder W) :
    MeasurableSet {θ : W → ℝ | Function.Injective θ ∧ permanentOrderOfKeys θ = π} := by
  rw [injOrderSet_eq]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun u =>
      (measurableSet_keyClassOfKey_eq (π.keyClass u)).preimage (measurable_pi_apply u)
  · refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_
    split_ifs
    · exact measurableSet_lt (measurable_pi_apply u) (measurable_pi_apply v)
    · exact MeasurableSet.univ

private lemma keyClass_lt_iff_rank_lt_card {W : Type*} [Fintype W] [DecidableEq W]
    (π : UL.PermanentOrder W) (u : W) (c : KeyClass) :
    π.keyClass u < c ↔
      (π.rank u).1 < (Finset.univ.filter fun w : W => π.keyClass w < c).card := by
  rw [permanentOrder_rank_val π u]
  constructor
  · intro huc
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huc⟩, by simp⟩
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨Finset.mem_univ w, lt_of_le_of_lt (π.mono hw.2) huc⟩
  · intro hcard
    by_contra hnot
    have hcu : c ≤ π.keyClass u := not_lt.mp hnot
    have hsub : (Finset.univ.filter fun w : W => π.keyClass w < c) ⊆
        (Finset.univ.filter fun w : W => π.rank w < π.rank u) := by
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨Finset.mem_univ w, ?_⟩
      by_contra hle
      rcases lt_or_eq_of_le (not_lt.mp hle) with hgt | heq
      · exact absurd (π.mono hgt) (not_le_of_gt (lt_of_lt_of_le hw.2 hcu))
      · rw [← π.rank.injective heq] at hw
        exact absurd hw.2 (not_lt_of_ge hcu)
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hcard)

private lemma keyClass_trans_eq {W : Type*} [Fintype W] [DecidableEq W]
    {τ : W → KeyClass} {π₁ π₂ : UL.PermanentOrder W}
    (h₁ : π₁.keyClass = τ) (h₂ : π₂.keyClass = τ) (u : W) :
    τ ((π₁.rank.trans π₂.rank.symm) u) = τ u := by
  set g := π₁.rank.trans π₂.rank.symm
  have hrank : π₂.rank (g u) = π₁.rank u := by simp [g]
  have hiff : ∀ c : KeyClass, τ (g u) < c ↔ τ u < c := by
    intro c
    have a1 := keyClass_lt_iff_rank_lt_card π₁ u c
    have a2 := keyClass_lt_iff_rank_lt_card π₂ (g u) c
    rw [h₁] at a1
    rw [h₂, hrank] at a2
    exact a2.trans a1.symm
  refine le_antisymm ?_ ?_
  · exact not_lt.mp fun h => lt_irrefl _ ((hiff (τ (g u))).mpr h)
  · exact not_lt.mp fun h => lt_irrefl _ ((hiff (τ u)).mp h)

private lemma integral_permanentOrderOfKeys {W : Type} [Fintype W] [DecidableEq W]
    (F : UL.PermanentOrder W → ℝ) :
    ∫ θ, F (permanentOrderOfKeys θ) ∂(keyMeasure W) =
      ∑ τ : W → KeyClass, ∑ σ_ord : Equiv.Perm W,
        ((∏ u : W, keyClassProb (τ u)) / ((Nat.factorial (Fintype.card W) : ℕ) : ℝ)) *
          F (ClmDControls.orderOfClassPerm τ σ_ord) := by
  haveI := isProbabilityMeasure_uniformUnitMeasure
  haveI := isProbabilityMeasure_keyMeasure W
  let A : UL.PermanentOrder W → Set (W → ℝ) :=
    fun π => {θ | Function.Injective θ ∧ permanentOrderOfKeys θ = π}
  let S : (W → KeyClass) → Finset (UL.PermanentOrder W) :=
    fun τ => Finset.univ.filter (fun π => π.keyClass = τ)
  -- Step 1: rewrite integral as finite sum over `π : PermanentOrder W`.
  have hint : ∫ θ, F (permanentOrderOfKeys θ) ∂(keyMeasure W) =
      ∑ π : UL.PermanentOrder W, (keyMeasure W (A π)).toReal * F π := by
    have hae : (fun θ => F (permanentOrderOfKeys θ)) =ᵐ[keyMeasure W]
        fun θ => ∑ π : UL.PermanentOrder W, (A π).indicator (fun _ => F π) θ := by
      filter_upwards [ae_injective_keyMeasure W] with θ hθ
      symm
      rw [Finset.sum_eq_single (permanentOrderOfKeys θ)]
      · exact Set.indicator_of_mem (show θ ∈ A (permanentOrderOfKeys θ) from ⟨hθ, rfl⟩) _
      · intro π _ hne
        exact Set.indicator_of_notMem (fun h => hne h.2.symm) _
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [integral_congr_ae hae, integral_finset_sum]
    · refine Finset.sum_congr rfl fun π _ => ?_
      rw [integral_indicator_const _ (measurableSet_injOrderSet π), smul_eq_mul, measureReal_def]
    · intro π _
      exact (integrable_const (F π)).indicator (measurableSet_injOrderSet π)
  -- Step 2: compute `(keyMeasure W (A π)).toReal` for `π ∈ S τ`.
  have hmeas_eq : ∀ (τ : W → KeyClass) (π : UL.PermanentOrder W), π ∈ S τ →
      (keyMeasure W (A π)).toReal = (∏ u : W, keyClassProb (τ u)) / ((S τ).card : ℝ) := by
    intro τ π hπ
    have hπc : π.keyClass = τ := (Finset.mem_filter.mp hπ).2
    have hsame : ∀ π' ∈ S τ, keyMeasure W (A π') = keyMeasure W (A π) := by
      intro π' hπ'
      have hπ'c : π'.keyClass = τ := (Finset.mem_filter.mp hπ').2
      let g : Equiv.Perm W := π.rank.trans π'.rank.symm
      have hg_cls : ∀ u, τ (g u) = τ u := keyClass_trans_eq hπc hπ'c
      have hg_rank : ∀ u, π'.rank (g u) = π.rank u := fun u => by simp [g]
      have hpre : piCompEquiv g ⁻¹' A π = A π' := by
        ext θ
        simp only [Set.mem_preimage, Set.mem_setOf_eq, A, piCompEquiv,
          MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
        constructor
        · rintro ⟨hinj, heq⟩
          have hθ : Function.Injective θ := by
            intro a b hab
            have := hinj (a₁ := g.symm a) (a₂ := g.symm b) (by simpa using hab)
            simpa using congrArg g this
          refine ⟨hθ, permanentOrder_eq_of_rank_lt_iff (fun w₁ w₂ => ?_) (fun w => ?_)⟩
          · rw [permanentOrderOfKeys_rank_lt_iff hθ]
            have h1 := permanentOrderOfKeys_rank_lt_iff hinj (g.symm w₁) (g.symm w₂)
            rw [heq] at h1
            simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
            rw [← h1, ← hg_rank (g.symm w₁), ← hg_rank (g.symm w₂)]
            simp
          · have h1 := congrArg (fun p => p.keyClass (g.symm w)) heq
            simp only [permanentOrderOfKeys_keyClass, Function.comp_apply,
              Equiv.apply_symm_apply, hπc] at h1
            rw [permanentOrderOfKeys_keyClass, h1, hπ'c]
            have := hg_cls (g.symm w)
            simpa using this.symm
        · rintro ⟨hθ, heq⟩
          have hinj : Function.Injective (θ ∘ g) := hθ.comp g.injective
          refine ⟨hinj, permanentOrder_eq_of_rank_lt_iff (fun u v => ?_) (fun u => ?_)⟩
          · rw [permanentOrderOfKeys_rank_lt_iff hinj, Function.comp_apply, Function.comp_apply,
              ← permanentOrderOfKeys_rank_lt_iff hθ, heq, hg_rank, hg_rank]
          · rw [permanentOrderOfKeys_keyClass, Function.comp_apply,
              ← permanentOrderOfKeys_keyClass θ (g u), heq, hπ'c, hg_cls, hπc]
      rw [← hpre, (measurePreserving_piCompEquiv g).measure_preimage
        (measurableSet_injOrderSet π).nullMeasurableSet]
    have hdisj : Set.PairwiseDisjoint (S τ : Set (UL.PermanentOrder W)) A := by
      intro π₁ _ π₂ _ hne
      refine Set.disjoint_left.mpr fun θ h1 h2 => hne (h1.2.symm.trans h2.2)
    have hunion : (⋃ π' ∈ S τ, A π') =
        {θ : W → ℝ | Function.Injective θ} ∩
          Set.univ.pi (fun u : W => {x : ℝ | keyClassOfKey x = τ u}) := by
      ext θ
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_univ_pi,
        A, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨π', hπ'c, hinj, rfl⟩
        exact ⟨hinj, fun u => congrFun hπ'c u⟩
      · rintro ⟨hinj, hc⟩
        exact ⟨permanentOrderOfKeys θ, funext hc, hinj, rfl⟩
    let B : Set (W → ℝ) := Set.univ.pi (fun u : W => {x : ℝ | keyClassOfKey x = τ u})
    have hB_eq : keyMeasure W ({θ : W → ℝ | Function.Injective θ} ∩ B) = keyMeasure W B := by
      have hdiff : B \ {θ : W → ℝ | Function.Injective θ} ⊆
          {θ : W → ℝ | ¬ Function.Injective θ} := fun _ hθ => hθ.2
      have hnull : keyMeasure W (B \ {θ : W → ℝ | Function.Injective θ}) = 0 :=
        measure_mono_null hdiff (ae_iff.mp (ae_injective_keyMeasure W))
      refine le_antisymm (measure_mono Set.inter_subset_right) ?_
      calc keyMeasure W B
          ≤ keyMeasure W (B ∩ {θ : W → ℝ | Function.Injective θ}) +
              keyMeasure W (B \ {θ : W → ℝ | Function.Injective θ}) :=
            measure_le_inter_add_diff _ _ _
        _ = keyMeasure W ({θ : W → ℝ | Function.Injective θ} ∩ B) := by
            rw [hnull, add_zero, Set.inter_comm]
    have hsum_enn : ∑ π' ∈ S τ, keyMeasure W (A π') =
        ∏ u : W, ENNReal.ofReal (keyClassProb (τ u)) := by
      rw [← measure_biUnion_finset hdisj (fun π' _ => measurableSet_injOrderSet π'),
        hunion, hB_eq]
      dsimp [B]
      rw [keyMeasure, Measure.pi_pi]
      exact Finset.prod_congr rfl fun u _ => uniformUnitMeasure_keyClassOfKey (τ u)
    have hsum_real : ∑ π' ∈ S τ, (keyMeasure W (A π')).toReal = ∏ u : W, keyClassProb (τ u) := by
      rw [← ENNReal.toReal_sum (fun π' _ => measure_ne_top _ _), hsum_enn, ENNReal.toReal_prod]
      exact Finset.prod_congr rfl fun u _ => ENNReal.toReal_ofReal (keyClassProb_nonneg (τ u))
    have hconst : ∑ π' ∈ S τ, (keyMeasure W (A π')).toReal =
        ((S τ).card : ℝ) * (keyMeasure W (A π)).toReal := by
      rw [Finset.sum_congr rfl (fun π' hπ' => by rw [hsame π' hπ']),
        Finset.sum_const, nsmul_eq_mul]
    have hcard_pos : (0 : ℝ) < ((S τ).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨π, hπ⟩
    rw [eq_div_iff hcard_pos.ne', mul_comm, ← hconst, hsum_real]
  -- Step 3: compute fiber cardinality of `orderOfClassPerm τ` over `π ∈ S τ`.
  have hfiber_eq : ∀ (τ : W → KeyClass) (π : UL.PermanentOrder W), π ∈ S τ →
      ((Finset.univ.filter fun σ : Equiv.Perm W =>
          ClmDControls.orderOfClassPerm τ σ = π).card : ℝ) /
        ((Nat.factorial (Fintype.card W) : ℕ) : ℝ) = 1 / ((S τ).card : ℝ) := by
    intro τ π hπ
    have hπc : π.keyClass = τ := (Finset.mem_filter.mp hπ).2
    have hsame : ∀ π' ∈ S τ,
        (Finset.univ.filter fun σ : Equiv.Perm W =>
            ClmDControls.orderOfClassPerm τ σ = π').card =
        (Finset.univ.filter fun σ : Equiv.Perm W =>
            ClmDControls.orderOfClassPerm τ σ = π).card := by
      intro π' hπ'
      have hπ'c : π'.keyClass = τ := (Finset.mem_filter.mp hπ').2
      let g : Equiv.Perm W := π.rank.trans π'.rank.symm
      have hg_cls : ∀ u, τ (g u) = τ u := keyClass_trans_eq hπc hπ'c
      have hg_rank : ∀ u, π'.rank (g u) = π.rank u := fun u => by simp [g]
      have hact : ∀ σ : Equiv.Perm W,
          ClmDControls.orderOfClassPerm τ (g.trans σ) = π ↔
            ClmDControls.orderOfClassPerm τ σ = π' := by
        intro σ
        have hlt_act : ∀ u v,
            (ClmDControls.orderOfClassPerm τ (g.trans σ)).rank u <
              (ClmDControls.orderOfClassPerm τ (g.trans σ)).rank v ↔
            (ClmDControls.orderOfClassPerm τ σ).rank (g u) <
              (ClmDControls.orderOfClassPerm τ σ).rank (g v) := by
          intro u v
          unfold ClmDControls.orderOfClassPerm
          rw [controls_orderOfInj_rank_lt_iff, controls_orderOfInj_rank_lt_iff]
          simp only [Equiv.trans_apply, hg_cls]
        constructor
        · intro h
          refine permanentOrder_eq_of_rank_lt_iff (fun w₁ w₂ => ?_) (fun w => (congrFun hπ'c w).symm)
          have h1 := hlt_act (g.symm w₁) (g.symm w₂)
          rw [h] at h1
          simp only [Equiv.apply_symm_apply] at h1
          rw [← h1, ← hg_rank (g.symm w₁), ← hg_rank (g.symm w₂)]
          simp
        · intro h
          refine permanentOrder_eq_of_rank_lt_iff (fun u v => ?_) (fun u => (congrFun hπc u).symm)
          rw [hlt_act, h, hg_rank, hg_rank]
      refine Finset.card_bij (fun σ _ => g.trans σ) ?_ ?_ ?_
      · intro σ hσ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hact σ).mpr (Finset.mem_filter.mp hσ).2⟩
      · intro σ₁ _ σ₂ _ h
        ext w
        have := Equiv.congr_fun h (g.symm w)
        simpa using this
      · intro σ hσ
        refine ⟨g.symm.trans σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [← hact]
          have : g.trans (g.symm.trans σ) = σ := by ext w; simp
          rw [this]
          exact (Finset.mem_filter.mp hσ).2
        · ext w; simp
    have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm W)),
        ClmDControls.orderOfClassPerm τ σ ∈ S τ := by
      intro σ _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hsum : (Finset.univ : Finset (Equiv.Perm W)).card =
        ∑ π' ∈ S τ, (Finset.univ.filter fun σ : Equiv.Perm W =>
          ClmDControls.orderOfClassPerm τ σ = π').card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_univ, Fintype.card_perm,
      Finset.sum_congr rfl (fun π' hπ' => hsame π' hπ'),
      Finset.sum_const, smul_eq_mul] at hsum
    have hsumR : ((Nat.factorial (Fintype.card W) : ℕ) : ℝ) =
        ((S τ).card : ℝ) * ((Finset.univ.filter fun σ : Equiv.Perm W =>
          ClmDControls.orderOfClassPerm τ σ = π).card : ℝ) := by
      exact_mod_cast hsum
    have hcard_ne : ((S τ).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr ⟨π, hπ⟩).ne'
    have hfac_ne : ((Nat.factorial (Fintype.card W) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos _).ne'
    rw [div_eq_div_iff hfac_ne hcard_ne, one_mul, mul_comm, hsumR]
  -- Step 4: combine both sides.
  rw [hint, ← Finset.sum_fiberwise_of_maps_to (g := UL.PermanentOrder.keyClass)
    (t := (Finset.univ : Finset (W → KeyClass))) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := ClmDControls.orderOfClassPerm τ) (t := S τ)
    (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)]
  refine Finset.sum_congr rfl fun π hπ => ?_
  have hinner : ∑ σ ∈ Finset.univ.filter (fun σ => ClmDControls.orderOfClassPerm τ σ = π),
      ((∏ u : W, keyClassProb (τ u)) / ((Nat.factorial (Fintype.card W) : ℕ) : ℝ)) *
        F (ClmDControls.orderOfClassPerm τ σ) =
      ((Finset.univ.filter fun σ => ClmDControls.orderOfClassPerm τ σ = π).card : ℝ) *
        (((∏ u : W, keyClassProb (τ u)) / ((Nat.factorial (Fintype.card W) : ℕ) : ℝ)) * F π) := by
    rw [Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [hinner, hmeas_eq τ π hπ]
  have hf := hfiber_eq τ π hπ
  calc ((Finset.univ.filter fun σ => ClmDControls.orderOfClassPerm τ σ = π).card : ℝ) *
        (((∏ u : W, keyClassProb (τ u)) / ((Nat.factorial (Fintype.card W) : ℕ) : ℝ)) * F π)
      = (∏ u : W, keyClassProb (τ u)) *
          (((Finset.univ.filter fun σ => ClmDControls.orderOfClassPerm τ σ = π).card : ℝ) /
            ((Nat.factorial (Fintype.card W) : ℕ) : ℝ)) * F π := by ring
    _ = (∏ u : W, keyClassProb (τ u)) * (1 / ((S τ).card : ℝ)) * F π := by rw [hf]
    _ = ((∏ u : W, keyClassProb (τ u)) / ((S τ).card : ℝ)) * F π := by ring

private lemma integral_keyMeasureWithPhantom_eq {K : Type} [Fintype K] [DecidableEq K]
    (G : (K → ℝ) × ℝ → ℝ) (F : UL.PermanentOrder (WithPhantom K) → ℝ)
    (hGF : ∀ θ : WithPhantom K → ℝ, Function.Injective θ →
      G ((extendKeysEquiv K).symm θ) = F (permanentOrderOfKeys θ)) :
    ∫ p, G p ∂(keyMeasureWithPhantom K) =
      ∑ τ : WithPhantom K → KeyClass, ∑ σ_ord : Equiv.Perm (WithPhantom K),
        ((∏ u, keyClassProb (τ u)) / ((Nat.factorial (Fintype.card (WithPhantom K)) : ℕ) : ℝ)) *
          F (ClmDControls.orderOfClassPerm τ σ_ord) := by
  have hmp := measurePreserving_extendKeys K
  have h1 : ∫ p, G p ∂(keyMeasureWithPhantom K) =
      ∫ θ, G ((extendKeysEquiv K).symm θ) ∂(keyMeasure (WithPhantom K)) := by
    rw [← hmp.integral_comp (extendKeysEquiv K).measurableEmbedding
      (fun θ => G ((extendKeysEquiv K).symm θ))]
    simp
  rw [h1]
  have hae : (fun θ => G ((extendKeysEquiv K).symm θ)) =ᵐ[keyMeasure (WithPhantom K)]
      fun θ => F (permanentOrderOfKeys θ) := by
    filter_upwards [ae_injective_keyMeasure (WithPhantom K)] with θ hθ
    exact hGF θ hθ
  rw [integral_congr_ae hae, integral_permanentOrderOfKeys]

/-- The inequality tested by `ClmDControls.passesMeshTestsOn` for fixed `(q, X, ν, B)`. -/
private noncomputable def onBody {K : Type} [Fintype K] [DecidableEq K]
    (γ : ℝ) (prob : K → ℝ) (self : K) (Z : UL.PermanentOrder K → ℝ → ℝ)
    (b s : ℝ) (σ : Bool) (q X : ℝ)
    (ν : UL.PermanentOrder (WithPhantom K) → Fin (meshN + 1) → ℝ) (B : WithPhantom K) : Prop :=
    let t : ℝ := prob self
    let V := WithPhantom K
    let selfV : V := .base self
    let wt : (V → KeyClass) → ℝ := fun τ =>
      (∏ u : V, keyClassProb (τ u)) / ((Nat.factorial (Fintype.card V) : ℕ) : ℝ)
    let σr : ℝ := if σ then 1 else 0
    let q1 : ℝ := exposureUpdate q t σr
    let X1 : ℝ := indepCoverageUpdate X t σr
    let E_gain : ℝ :=
      if σ then
        ∑ τ : V → KeyClass, ∑ σ_ord : Equiv.Perm V,
          wt τ * ∑ k : Fin (meshN + 1),
            let π := ClmDControls.orderOfClassPerm τ σ_ord
            ν π k * Z (ClmDControls.restrictOrder π) (1 - meshPoint k.1)
      else 0
    let E_old : WithPhantom K → ℝ := fun A =>
      ∑ τ : V → KeyClass, ∑ σ_ord : Equiv.Perm V,
        wt τ * ∑ k : Fin (meshN + 1),
          let π := ClmDControls.orderOfClassPerm τ σ_ord
          let eA : Fin 2 := if π.rank A < π.rank selfV then 1 else 0
          ν π k * paperCostTable.eval (π.keyClass selfV) eA q (meshPoint k.1)
    let oldPot : ℝ :=
      (rivalsOf self).sup'
        ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
        E_old - paperCostTable.evalBaseline q * X
      let E_new : ℝ :=
        ∑ τ : V → KeyClass, ∑ σ_ord : Equiv.Perm V,
          wt τ * ∑ k : Fin (meshN + 1),
            let π := ClmDControls.orderOfClassPerm τ σ_ord
            let x : ℝ := orderPredecessorMass (ClmDControls.restrictOrder π) prob self
            let y : ℝ := x + t
            let r : ℝ := 1 - meshPoint k.1
            let Zπr : ℝ := Z (ClmDControls.restrictOrder π) r
            let v1 : ℝ := if x = 0 then 0 else 1 - (y * r - Zπr) / x
            let v0 : ℝ :=
              if 1 - x = 0 then 0
              else 1 - ((1 - y) * r + (if σ then 0 else Zπr)) / (1 - x)
            let eB : Fin 2 := if π.rank B < π.rank selfV then 1 else 0
            let c_i : KeyClass := π.keyClass selfV
            ν π k * (x * paperCostTable.eval c_i eB q1 v1 +
              (1 - x) * paperCostTable.eval c_i eB q1 v0)
      let newPot : ℝ := E_new - paperCostTable.evalBaseline q1 * X1
      0 ≤ (if σ then E_gain - γ * b else 0) + (b + s) * oldPot - s * newPot

private theorem lawTest_iff_onBody {K : Type} [Fintype K] [DecidableEq K]
    (γ : ℝ) (prob : K → ℝ) (self : K) (Z : UL.PermanentOrder K → ℝ → ℝ)
    (b s : ℝ) (σ : Bool) (q X : ℝ)
    (ν : UL.PermanentOrder (WithPhantom K) → Fin (meshN + 1) → ℝ)
    (hν_nn : ∀ π k, 0 ≤ ν π k) (B : WithPhantom K) :
    0 ≤ lawTestValueWithGamma γ paperCostTable self prob Z q X
        (fun π => meshMeasureOfWeights (ν π)) b s (if σ then 1 else 0) B ↔
      onBody γ prob self Z b s σ q X ν B := by
  let μ : UL.PermanentOrder (WithPhantom K) → Measure ℝ :=
    fun π => meshMeasureOfWeights (ν π)
  change 0 ≤ lawTestValueWithGamma γ paperCostTable self prob Z q X μ b s (if σ then 1 else 0) B ↔ _
  unfold lawTestValueWithGamma testValueFromExpWithGamma
  let wt : (WithPhantom K → KeyClass) → ℝ := fun τ =>
    (∏ u, keyClassProb (τ u)) / ((Nat.factorial (Fintype.card (WithPhantom K)) : ℕ) : ℝ)
  have hgain : lawExpectedGain Z μ =
      ∑ τ : WithPhantom K → KeyClass, ∑ σ_ord : Equiv.Perm (WithPhantom K),
        wt τ * ∑ k : Fin (meshN + 1),
          let π := ClmDControls.orderOfClassPerm τ σ_ord
          ν π k * Z (ClmDControls.restrictOrder π) (1 - meshPoint k.1) := by
    unfold lawExpectedGain
    refine integral_keyMeasureWithPhantom_eq _
      (fun π => ∑ k : Fin (meshN + 1), ν π k * Z (ClmDControls.restrictOrder π) (1 - meshPoint k.1))
      fun θ hθ => ?_
    have hext : extendedPermanentOrder (fun u => θ (.base u)) (θ .phantom) =
        permanentOrderOfKeys θ := by
      unfold extendedPermanentOrder
      congr 1; funext w; cases w <;> rfl
    change ∫ v, Z (permanentOrderOfKeys (fun u => θ (.base u))) (1 - v)
        ∂(μ (extendedPermanentOrder (fun u => θ (.base u)) (θ .phantom))) = _
    rw [hext, ← restrictOrder_permanentOrderOfKeys hθ]
    exact integral_meshMeasureOfWeights (ν _) (hν_nn _) _
  have hold : ∀ A : WithPhantom K,
      lawRivalExpectedCost paperCostTable q self μ A =
        ∑ τ : WithPhantom K → KeyClass, ∑ σ_ord : Equiv.Perm (WithPhantom K),
          wt τ * ∑ k : Fin (meshN + 1),
            let π := ClmDControls.orderOfClassPerm τ σ_ord
            let eA : Fin 2 := if π.rank A < π.rank (.base self) then 1 else 0
            ν π k * paperCostTable.eval (π.keyClass (.base self)) eA q (meshPoint k.1) := by
    intro A
    unfold lawRivalExpectedCost
    refine integral_keyMeasureWithPhantom_eq _
      (fun π => ∑ k : Fin (meshN + 1),
        ν π k * paperCostTable.eval (π.keyClass (.base self))
          (if π.rank A < π.rank (.base self) then 1 else 0) q (meshPoint k.1))
      fun θ hθ => ?_
    have hext : extendedPermanentOrder (fun u => θ (.base u)) (θ .phantom) =
        permanentOrderOfKeys θ := by
      unfold extendedPermanentOrder
      congr 1; funext w; cases w <;> rfl
    change ∫ v, paperCostTable.eval
        ((permanentOrderOfKeys (fun u => θ (.base u))).keyClass self)
        (rivalIndicatorWithPhantom (permanentOrderOfKeys (fun u => θ (.base u)))
          (fun u => θ (.base u)) (θ .phantom) A self) q v
        ∂(μ (extendedPermanentOrder (fun u => θ (.base u)) (θ .phantom))) = _
    rw [hext, rivalIndicatorWithPhantom_of_inj hθ A self]
    exact integral_meshMeasureOfWeights (ν _) (hν_nn _) _
  let σr : ℝ := if σ then 1 else 0
  let q1 : ℝ := exposureUpdate q (prob self) σr
  have hnew : lawPosteriorExpectedCost paperCostTable q self prob Z μ σr B =
      ∑ τ : WithPhantom K → KeyClass, ∑ σ_ord : Equiv.Perm (WithPhantom K),
        wt τ * ∑ k : Fin (meshN + 1),
          let π := ClmDControls.orderOfClassPerm τ σ_ord
          let x : ℝ := orderPredecessorMass (ClmDControls.restrictOrder π) prob self
          let y : ℝ := x + prob self
          let r : ℝ := 1 - meshPoint k.1
          let Zπr : ℝ := Z (ClmDControls.restrictOrder π) r
          let v1 : ℝ := if x = 0 then 0 else 1 - (y * r - Zπr) / x
          let v0 : ℝ :=
            if 1 - x = 0 then 0
            else 1 - ((1 - y) * r + (if σ then 0 else Zπr)) / (1 - x)
          let eB : Fin 2 := if π.rank B < π.rank (.base self) then 1 else 0
          let c_i : KeyClass := π.keyClass (.base self)
          ν π k * (x * paperCostTable.eval c_i eB q1 v1 +
            (1 - x) * paperCostTable.eval c_i eB q1 v0) := by
    unfold lawPosteriorExpectedCost
    refine integral_keyMeasureWithPhantom_eq _
      (fun π => ∑ k : Fin (meshN + 1),
        let x : ℝ := orderPredecessorMass (ClmDControls.restrictOrder π) prob self
        let y : ℝ := x + prob self
        let r : ℝ := 1 - meshPoint k.1
        let Zπr : ℝ := Z (ClmDControls.restrictOrder π) r
        let v1 : ℝ := if x = 0 then 0 else 1 - (y * r - Zπr) / x
        let v0 : ℝ :=
          if 1 - x = 0 then 0
          else 1 - ((1 - y) * r + (if σ then 0 else Zπr)) / (1 - x)
        let eB : Fin 2 := if π.rank B < π.rank (.base self) then 1 else 0
        let c_i : KeyClass := π.keyClass (.base self)
        ν π k * (x * paperCostTable.eval c_i eB q1 v1 +
          (1 - x) * paperCostTable.eval c_i eB q1 v0))
      fun θ hθ => ?_
    have hext : extendedPermanentOrder (fun u => θ (.base u)) (θ .phantom) =
        permanentOrderOfKeys θ := by
      unfold extendedPermanentOrder
      congr 1; funext w; cases w <;> rfl
    change ∫ v, posteriorOp (alg1PredMass prob (permanentOrderOfKeys (fun u => θ (.base u))) self)
        (prob self) (Z (permanentOrderOfKeys (fun u => θ (.base u)))) σr
        (fun u => paperCostTable.eval
          ((permanentOrderOfKeys (fun u => θ (.base u))).keyClass self)
          (rivalIndicatorWithPhantom (permanentOrderOfKeys (fun u => θ (.base u)))
            (fun u => θ (.base u)) (θ .phantom) B self) q1 u) v
        ∂(μ (extendedPermanentOrder (fun u => θ (.base u)) (θ .phantom))) = _
    rw [hext, rivalIndicatorWithPhantom_of_inj hθ B self, ← restrictOrder_permanentOrderOfKeys hθ,
      alg1PredMass_eq_predecessorMass, ← orderPredecessorMass_eq_predecessorMass]
    dsimp only [μ]
    rw [integral_meshMeasureOfWeights (ν _) (hν_nn _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    congr 1
    set x := orderPredecessorMass (ClmDControls.restrictOrder (permanentOrderOfKeys θ)) prob self
    unfold posteriorOp branchCoverage1 branchCoverage0
    dsimp only
    have hc : (ClmDControls.restrictOrder (permanentOrderOfKeys θ)).keyClass self =
        (permanentOrderOfKeys θ).keyClass (.base self) := rfl
    rw [hc]
    congr 1
    · by_cases hx : x = 0
      · simp only [hx, ↓reduceIte, zero_mul]
      · simp only [hx, ↓reduceIte]
    · by_cases hx1 : 1 - x = 0
      · simp only [hx1, ↓reduceIte, zero_mul]
      · cases σ
        · simp only [hx1, ↓reduceIte, Bool.false_eq_true, σr, sub_zero, one_mul]
        · simp only [hx1, ↓reduceIte, σr, sub_self, zero_mul]
  have hold_fun : (fun A => lawRivalExpectedCost paperCostTable q self μ A) = _ := funext hold
  have hgain_term : (if σ then (1 : ℝ) else 0) * (lawExpectedGain Z μ - γ * b) =
      if σ then (if σ then lawExpectedGain Z μ else 0) - γ * b else 0 := by
    cases σ <;> simp
  have hnew' : lawPosteriorExpectedCost paperCostTable q self prob Z μ
      (if σ then 1 else 0) B = _ := hnew
  dsimp only
  rw [hgain_term, hgain, hold_fun, hnew']
  exact Iff.rfl

theorem passesMeshTestsOn_of_meshTestPasses {K : Type} [Fintype K] [DecidableEq K]
    (γ : ℝ) (prob : K → ℝ) (self : K) (Z : UL.PermanentOrder K → ℝ → ℝ)
    (b s : ℝ) (σ : Bool)
    (h : meshTestPassesWithGamma γ paperCostTable self prob Z b s (if σ then 1 else 0)) :
    ClmDControls.passesMeshTestsOn γ prob self Z b s σ := by
  intro q hq0 hq1 X hX0 hX1 ν hν_nn hν_sum hν_mean σr q1 X1 E_gain E_old oldPot B hB
  exact (lawTest_iff_onBody γ prob self Z b s σ q X ν hν_nn B).1
    (h q ⟨hq0, hq1⟩ X ⟨hX0, hX1⟩ _
      (fun π => isMeshLawFor_meshMeasureOfWeights (ν π) (hν_nn π) (hν_sum π) (hν_mean π)) B hB)

private lemma meshPoint_injective : Function.Injective fun k : Fin (meshN + 1) => meshPoint k.1 := by
  intro a b hab
  simp only [meshPoint, meshN, Nat.cast_ofNat] at hab
  have h : (a.1 : ℝ) = b.1 := by
    field_simp at hab
    exact hab
  exact Fin.ext (by exact_mod_cast h)

/-- A mesh law is the finite sum of its atoms. -/
private lemma eq_meshMeasureOfWeights {μ : Measure ℝ} (hμ : IsMeshLaw μ) :
    μ = meshMeasureOfWeights fun k => μ.real {meshPoint k.1} := by
  haveI := hμ.1
  ext s hs
  have hnull : μ meshPointsᶜ = 0 := hμ.2
  have h1 : μ s = μ (⋃ k ∈ (Finset.univ : Finset (Fin (meshN + 1))), s ∩ {meshPoint k.1}) := by
    refine le_antisymm ?_ (measure_mono (by
      intro v hv
      simp only [Set.mem_iUnion] at hv
      obtain ⟨_, _, hv⟩ := hv
      exact hv.1))
    have hsub : s ⊆ (⋃ k ∈ (Finset.univ : Finset (Fin (meshN + 1))), s ∩ {meshPoint k.1}) ∪
        meshPointsᶜ := by
      intro v hv
      by_cases hm : v ∈ meshPoints
      · left
        obtain ⟨k, hk, rfl⟩ := hm
        simp only [Set.mem_iUnion]
        exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, Finset.mem_univ _, hv, rfl⟩
      · right; exact hm
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [hnull, add_zero]
  rw [h1, measure_biUnion_finset]
  · simp only [meshMeasureOfWeights, Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Measure.dirac_apply' _ hs, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    by_cases hk : meshPoint k.1 ∈ s
    · rw [Set.indicator_of_mem hk, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hk)]
      simp
    · rw [Set.indicator_of_notMem hk, Set.inter_singleton_eq_empty.2 hk]
      simp
  · intro a _ b _ hab
    refine Set.disjoint_left.2 fun v hv hv' => hab (meshPoint_injective ?_)
    exact (hv.2 : v = _).symm.trans hv'.2
  · exact fun k _ => hs.inter (measurableSet_singleton _)

/-- Converse of `passesMeshTestsOn_of_meshTestPasses`: every mesh law is a finite weight vector. -/
theorem meshTestPasses_of_passesMeshTestsOn {K : Type} [Fintype K] [DecidableEq K]
    (γ : ℝ) (prob : K → ℝ) (self : K) (Z : UL.PermanentOrder K → ℝ → ℝ)
    (b s : ℝ) (σ : Bool)
    (h : ClmDControls.passesMeshTestsOn γ prob self Z b s σ) :
    meshTestPassesWithGamma γ paperCostTable self prob Z b s (if σ then 1 else 0) := by
  intro q hq X hX ν hν B hB
  let w : UL.PermanentOrder (WithPhantom K) → Fin (meshN + 1) → ℝ :=
    fun π k => (ν π).real {meshPoint k.1}
  have hw_nn : ∀ π k, 0 ≤ w π k := fun _ _ => measureReal_nonneg
  have hνw : ν = fun π => meshMeasureOfWeights (w π) :=
    funext fun π => eq_meshMeasureOfWeights (hν π).1
  have hsum : ∀ π, ∑ k : Fin (meshN + 1), w π k = 1 := by
    intro π
    have h1 := integral_meshMeasureOfWeights (w π) (hw_nn π) (fun _ => 1)
    rw [← congrFun hνw π] at h1
    haveI := (hν π).1.1
    simpa using h1.symm
  have hmean : ∀ π, X ≤ (∑ k : Fin (meshN + 1), w π k * meshPoint k.1) ∧
      (∑ k : Fin (meshN + 1), w π k * meshPoint k.1) ≤ exposureUpper q := by
    intro π
    have h1 := integral_meshMeasureOfWeights (w π) (hw_nn π) (fun v => v)
    rw [← congrFun hνw π] at h1
    rw [← h1]
    exact (hν π).2
  rw [hνw]
  exact (lawTest_iff_onBody γ prob self Z b s σ q X w hw_nn B).2
    (h q hq.1 hq.2 X hX.1 hX.2 w hw_nn hsum hmean B hB)

/-! ### 6. Bridge `ClmDControls.passesMeshTestsOn → ClmDMain.passesMeshTests` -/

private def withPhantomEquivSum (K : Type) : WithPhantom K ≃ K ⊕ Unit where
  toFun
    | .base v => .inl v
    | .phantom => .inr ()
  invFun
    | .inl v => .base v
    | .inr () => .phantom
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with v | ⟨⟩ <;> rfl

private lemma classProb_eq_keyClassProb (c : Fin 4) :
    ClmDMain.classProb c = keyClassProb c := by
  fin_cases c <;> rfl

private lemma isRationalControl_bounds {t x : ℚ} {z : Fin 21 → ℚ}
    (hz : ClmDMain.IsRationalControl t x z) (m : Fin 21) :
    0 ≤ z m ∧ t * ((m.1 : ℚ) / 20) ≤ z m ∧ z m ≤ t ∧ z m ≤ (x + t) * ((m.1 : ℚ) / 20) := by
  rcases hz with ⟨hz0, hz20, hslope, hlb⟩
  have hstep_le : ∀ j (hj : j < 20), z ⟨j, by omega⟩ ≤ z ⟨j + 1, by omega⟩ := by
    intro j hj
    have := (hslope ⟨j, hj⟩).1
    change 0 ≤ (z ⟨j + 1, by omega⟩ - z ⟨j, by omega⟩) * 20 at this
    linarith
  have hstep_up : ∀ j (hj : j < 20), z ⟨j + 1, by omega⟩ ≤ z ⟨j, by omega⟩ + (x + t) / 20 := by
    intro j hj
    have := (hslope ⟨j, hj⟩).2
    change (z ⟨j + 1, by omega⟩ - z ⟨j, by omega⟩) * 20 ≤ x + t at this
    linarith
  have hmono : ∀ a b (ha : a < 21) (hb : b < 21), a ≤ b → z ⟨a, ha⟩ ≤ z ⟨b, hb⟩ := by
    intro a b
    induction b with
    | zero =>
      intro ha hb hab
      have : a = 0 := by omega
      subst this; exact le_rfl
    | succ b ih =>
      intro ha hb hab
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih ha (by omega) (by omega)).trans (hstep_le b (by omega))
  have hup : ∀ a (ha : a < 21), z ⟨a, ha⟩ ≤ (x + t) * ((a : ℚ) / 20) := by
    intro a
    induction a with
    | zero =>
      intro ha
      change z 0 ≤ _
      simp [hz0]
    | succ a ih =>
      intro ha
      have h1 := hstep_up a (by omega)
      have h2 := ih (by omega)
      push_cast
      linarith
  refine ⟨?_, hlb m, ?_, hup m.1 m.2⟩
  · rw [← hz0]; exact hmono 0 m.1 (by omega) m.2 (Nat.zero_le _)
  · rw [← hz20]; exact hmono m.1 20 m.2 (by omega) (by omega)

private def mapOrdBridge (n : ℕ)
    (π : UL.PermanentOrder (WithPhantom (Option (Fin n)))) :
    ClmDMain.PermanentOrder (Option (Fin n) ⊕ Unit) :=
  ofULOrder (mapULOrder (withPhantomEquivSum (Option (Fin n))) π)

private lemma sum_orderOfClassPerm_bridge (n : ℕ)
    (G : ClmDMain.PermanentOrder (Option (Fin n) ⊕ Unit) → ℝ) :
    (∑ τ₁ : WithPhantom (Option (Fin n)) → KeyClass,
      ∑ σ₁ : Equiv.Perm (WithPhantom (Option (Fin n))),
        ((∏ u, keyClassProb (τ₁ u)) /
            ((Nat.factorial (Fintype.card (WithPhantom (Option (Fin n)))) : ℕ) : ℝ)) *
          G (mapOrdBridge n (ClmDControls.orderOfClassPerm τ₁ σ₁))) =
    (∑ τ₂ : (Option (Fin n) ⊕ Unit) → Fin 4,
      ∑ σ₂ : Equiv.Perm (Option (Fin n) ⊕ Unit),
        ((∏ u, ClmDMain.classProb (τ₂ u)) / ((Nat.factorial (n + 2) : ℕ) : ℝ)) *
          G (ClmDMain.orderOfClassPerm n τ₂ σ₂)) := by
  let φ := withPhantomEquivSum (Option (Fin n))
  have hcard : Fintype.card (WithPhantom (Option (Fin n))) = n + 2 := by
    simpa using Fintype.card_congr (φ.trans (ClmDMain.extFinEquiv n))
  let ψ : WithPhantom (Option (Fin n)) ≃ (Option (Fin n) ⊕ Unit) :=
    (Fintype.equivFin (WithPhantom (Option (Fin n)))).trans
      ((finCongr hcard).trans (ClmDMain.extFinEquiv n).symm)
  let eτ : (WithPhantom (Option (Fin n)) → KeyClass) ≃ ((Option (Fin n) ⊕ Unit) → Fin 4) :=
    { toFun := fun τ₁ w => τ₁ (φ.symm w)
      invFun := fun τ₂ u => τ₂ (φ u)
      left_inv := fun τ₁ => funext fun u => by simp only [Equiv.symm_apply_apply]
      right_inv := fun τ₂ => funext fun w => by simp only [Equiv.apply_symm_apply] }
  let eσ : Equiv.Perm (WithPhantom (Option (Fin n))) ≃ Equiv.Perm (Option (Fin n) ⊕ Unit) :=
    { toFun := fun σ₁ => φ.symm.trans (σ₁.trans ψ)
      invFun := fun σ₂ => φ.trans (σ₂.trans ψ.symm)
      left_inv := fun σ₁ => Equiv.ext fun u => by
        change ψ.symm (ψ (σ₁ (φ.symm (φ u)))) = σ₁ u
        rw [ψ.symm_apply_apply, φ.symm_apply_apply]
      right_inv := fun σ₂ => Equiv.ext fun w => by
        change ψ (ψ.symm (σ₂ (φ (φ.symm w)))) = σ₂ w
        rw [ψ.apply_symm_apply, φ.apply_symm_apply] }
  refine Fintype.sum_equiv eτ _ _ fun τ₁ => ?_
  refine Fintype.sum_equiv eσ _ _ fun σ₁ => ?_
  have hwt : (∏ u : WithPhantom (Option (Fin n)), keyClassProb (τ₁ u)) /
        ((Nat.factorial (Fintype.card (WithPhantom (Option (Fin n)))) : ℕ) : ℝ) =
      (∏ w : Option (Fin n) ⊕ Unit, ClmDMain.classProb (eτ τ₁ w)) /
        ((Nat.factorial (n + 2) : ℕ) : ℝ) := by
    rw [hcard]
    congr 1
    refine Fintype.prod_equiv φ _ _ fun u => ?_
    simp only [eτ, Equiv.coe_fn_mk, Equiv.symm_apply_apply, classProb_eq_keyClassProb]
  have hord : mapOrdBridge n (ClmDControls.orderOfClassPerm τ₁ σ₁) =
      ClmDMain.orderOfClassPerm n (eτ τ₁) (eσ σ₁) := by
    refine clmDMain_permanentOrder_eq_of_rank_lt_iff (fun w₁ w₂ => ?_) (fun w => ?_)
    · obtain ⟨u₁, rfl⟩ := φ.surjective w₁
      obtain ⟨u₂, rfl⟩ := φ.surjective w₂
      change (mapULOrder φ (ClmDControls.orderOfClassPerm τ₁ σ₁)).rank (φ u₁) <
          (mapULOrder φ (ClmDControls.orderOfClassPerm τ₁ σ₁)).rank (φ u₂) ↔ _
      rw [mapULOrder_rank_lt_iff]
      unfold ClmDControls.orderOfClassPerm ClmDMain.orderOfClassPerm
      dsimp only
      rw [controls_orderOfInj_rank_lt_iff, clmDMain_orderOfInj_rank_lt_iff]
      have hψ : ∀ u : WithPhantom (Option (Fin n)),
          (ClmDMain.extFinEquiv n (eσ σ₁ (φ u))).1 =
            (Fintype.equivFin (WithPhantom (Option (Fin n))) (σ₁ u)).1 := by
        intro u
        change (ClmDMain.extFinEquiv n ((ClmDMain.extFinEquiv n).symm
          (finCongr hcard (Fintype.equivFin _ (σ₁ (φ.symm (φ u))))))).1 = _
        rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        rfl
      simp only [eτ, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
      have hm1 : (τ₁ u₁).1 * Fintype.card (WithPhantom (Option (Fin n))) = (τ₁ u₁).1 * (n + 2) :=
        congrArg ((τ₁ u₁).1 * ·) hcard
      have hm2 : (τ₁ u₂).1 * Fintype.card (WithPhantom (Option (Fin n))) = (τ₁ u₂).1 * (n + 2) :=
        congrArg ((τ₁ u₂).1 * ·) hcard
      rw [hψ u₁, hψ u₂, hm1, hm2]
    · rfl
  rw [hwt, hord]

private lemma restrictOrder_mapOrd {n : ℕ}
    (π : UL.PermanentOrder (WithPhantom (Option (Fin n)))) :
    ClmDMain.restrictOrder (mapOrdBridge n π) =
      ofULOrder (ClmDControls.restrictOrder π) := by
  refine clmDMain_permanentOrder_eq_of_rank_lt_iff (fun u v => ?_) (fun u => rfl)
  unfold ClmDMain.restrictOrder ClmDControls.restrictOrder ofULOrder
  dsimp only
  rw [clmDMain_orderOfInj_rank_lt_iff, controls_orderOfInj_rank_lt_iff]
  exact mapULOrder_rank_lt_iff (withPhantomEquivSum (Option (Fin n))) π (.base u) (.base v)

private lemma newCost_summand_eq {n : ℕ}
    (d : Option (Fin n) → ℚ) (hd_nn : ∀ v, 0 ≤ d v) (hd_sum : ∑ v, d v = 1)
    (i : Fin n) (hi : 0 < d (some i)) (σ : Bool)
    {q' : ℝ} (hq'0 : 0 ≤ q') (hq'1 : q' ≤ (ClmDMain.exposureQ : ℝ))
    (zFn : Option (Fin n) → ClmDMain.PermanentOrder (Option (Fin n)) → Fin 21 → ℚ)
    (hz : ∀ π₀, ClmDMain.IsRationalControl (d (some i))
      (ClmDMain.predecessorMassRat d π₀ (some i)) (zFn (some i) π₀))
    (B₂ : Option (Fin n) ⊕ Unit)
    (π₁ : UL.PermanentOrder (WithPhantom (Option (Fin n)))) (k : Fin 21) :
    let t : ℝ := (d (some i) : ℝ)
    let x₁ : ℝ := orderPredecessorMass (ClmDControls.restrictOrder π₁)
      (fun v => (d v : ℝ)) (some i)
    let r₁ : ℝ := 1 - meshPoint k.1
    let Z₁ : ℝ := ClmDControls.controlOfRatBreakpoints
      (zFn (some i) (ofULOrder (ClmDControls.restrictOrder π₁))) r₁
    let v1₁ : ℝ := if x₁ = 0 then 0 else 1 - ((x₁ + t) * r₁ - Z₁) / x₁
    let v0₁ : ℝ :=
      if 1 - x₁ = 0 then 0 else 1 - ((1 - (x₁ + t)) * r₁ + (if σ then 0 else Z₁)) / (1 - x₁)
    let eB₁ : Fin 2 :=
      if π₁.rank ((withPhantomEquivSum (Option (Fin n))).symm B₂) < π₁.rank (.base (some i))
      then 1 else 0
    let c₁ : KeyClass := π₁.keyClass (.base (some i))
    let π₂ := mapOrdBridge n π₁
    let x₂ : ℝ := (ClmDMain.predecessorMassRat d (ClmDMain.restrictOrder π₂) (some i) : ℝ)
    let r₂ : ℝ := 1 - (k.1 : ℝ) / 20
    let Z₂ : ℝ := ClmDMain.evalRationalControl (zFn (some i) (ClmDMain.restrictOrder π₂)) r₂
    let v1₂ : ℝ := if x₂ = 0 then 0 else 1 - ((x₂ + t) * r₂ - Z₂) / x₂
    let v0₂ : ℝ :=
      if 1 - x₂ = 0 then 0 else 1 - ((1 - (x₂ + t)) * r₂ + (if σ then 0 else Z₂)) / (1 - x₂)
    let eB₂ : Bool := decide (π₂.rank B₂ < π₂.rank (.inl (some i)))
    let c₂ : Fin 4 := π₂.keyClass (.inl (some i))
    x₁ * paperCostTable.eval c₁ eB₁ q' v1₁ + (1 - x₁) * paperCostTable.eval c₁ eB₁ q' v0₁ =
      x₂ * ClmDMain.costAt c₂ eB₂ q' v1₂ + (1 - x₂) * ClmDMain.costAt c₂ eB₂ q' v0₂ := by
  dsimp only
  set π₀ := ofULOrder (ClmDControls.restrictOrder π₁)
  have hres : ClmDMain.restrictOrder (mapOrdBridge n π₁) = π₀ := restrictOrder_mapOrd π₁
  have hx_eq : orderPredecessorMass (ClmDControls.restrictOrder π₁)
      (fun v => (d v : ℝ)) (some i) =
      (ClmDMain.predecessorMassRat d π₀ (some i) : ℝ) := by
    rw [clmDMain_predMass_eq_controls, toULOrder_ofULOrder, controls_predMass_cast]
  have hmp : meshPoint k.1 = (k.1 : ℝ) / 20 := by simp [meshPoint, meshN]
  have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) / 20 := by positivity
  have hk1 : (k.1 : ℝ) / 20 ≤ 1 := by
    have : (k.1 : ℝ) ≤ 20 := by exact_mod_cast Nat.le_of_lt_succ k.2
    linarith
  have hr0 : 0 ≤ 1 - (k.1 : ℝ) / 20 := by linarith
  have hr1 : 1 - (k.1 : ℝ) / 20 ≤ 1 := by linarith
  have hZ_eq : ClmDMain.evalRationalControl (zFn (some i) π₀) (1 - (k.1 : ℝ) / 20) =
      ClmDControls.controlOfRatBreakpoints (zFn (some i) π₀) (1 - (k.1 : ℝ) / 20) :=
    evalRationalControl_eq _ hr0 hr1
  have hcls : (mapOrdBridge n π₁).keyClass (.inl (some i)) = π₁.keyClass (.base (some i)) := rfl
  have hltB : (mapOrdBridge n π₁).rank B₂ < (mapOrdBridge n π₁).rank (.inl (some i)) ↔
      π₁.rank ((withPhantomEquivSum (Option (Fin n))).symm B₂) < π₁.rank (.base (some i)) := by
    have h := mapULOrder_rank_lt_iff (withPhantomEquivSum (Option (Fin n))) π₁
      ((withPhantomEquivSum (Option (Fin n))).symm B₂) (.base (some i))
    rw [Equiv.apply_symm_apply] at h
    exact h
  rw [hres, hx_eq, hmp, hZ_eq, hcls]
  set xQ : ℚ := ClmDMain.predecessorMassRat d π₀ (some i)
  have hxQ_nn : 0 ≤ xQ := by
    unfold xQ ClmDMain.predecessorMassRat
    exact Finset.sum_nonneg fun u _ => by split_ifs <;> [exact hd_nn u; exact le_rfl]
  have hxtQ_le : xQ + d (some i) ≤ 1 := by
    have hsplit : d (some i) + ∑ u ∈ Finset.univ.erase (some i), d u = 1 := by
      rw [Finset.add_sum_erase Finset.univ d (Finset.mem_univ (some i)), hd_sum]
    have hxle : xQ ≤ ∑ u ∈ Finset.univ.erase (some i), d u := by
      unfold xQ ClmDMain.predecessorMassRat
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (some i)),
        if_neg (lt_irrefl _), zero_add]
      refine Finset.sum_le_sum fun u _ => ?_
      split_ifs <;> [exact le_rfl; exact hd_nn u]
    linarith
  have ht_pos : (0 : ℝ) < (d (some i) : ℝ) := (Rat.cast_pos (K := ℝ)).mpr hi
  have hx_nn : (0 : ℝ) ≤ (xQ : ℝ) := (Rat.cast_nonneg (K := ℝ)).mpr hxQ_nn
  have hxt_le : (xQ : ℝ) + (d (some i) : ℝ) ≤ 1 := by
    have := (Rat.cast_le (K := ℝ)).mpr hxtQ_le
    push_cast at this; exact this
  let m : Fin 21 := ⟨20 - k.1, by omega⟩
  have hr_eq : 1 - (k.1 : ℝ) / 20 = (m.1 : ℝ) / 20 := by
    have hk20 : k.1 ≤ 20 := Nat.le_of_lt_succ k.2
    dsimp [m]; rw [Nat.cast_sub hk20]; push_cast; ring
  set r : ℝ := 1 - (k.1 : ℝ) / 20
  set Zπr : ℝ := ClmDControls.controlOfRatBreakpoints (zFn (some i) π₀) r
  have hZ_val : Zπr = (zFn (some i) π₀ m : ℝ) := by
    dsimp only [Zπr]; rw [hr_eq, controlOfRatBreakpoints_at_fin]
  obtain ⟨hb0, hblb, hbt, hby⟩ := isRationalControl_bounds (hz π₀) m
  have hZ0 : 0 ≤ Zπr := by rw [hZ_val]; exact (Rat.cast_nonneg (K := ℝ)).mpr hb0
  have hZlb : (d (some i) : ℝ) * r ≤ Zπr := by
    have := (Rat.cast_le (K := ℝ)).mpr hblb
    push_cast at this
    rw [hZ_val, show r = (m.1 : ℝ) / 20 from hr_eq]; exact this
  have hZt : Zπr ≤ (d (some i) : ℝ) := by
    rw [hZ_val]; exact (Rat.cast_le (K := ℝ)).mpr hbt
  have hZy : Zπr ≤ ((xQ : ℝ) + (d (some i) : ℝ)) * r := by
    have := (Rat.cast_le (K := ℝ)).mpr hby
    push_cast at this
    rw [hZ_val, show r = (m.1 : ℝ) / 20 from hr_eq]; exact this
  congr 1
  · by_cases hx0 : (xQ : ℝ) = 0
    · simp only [hx0, zero_mul]
    · have hx_pos : 0 < (xQ : ℝ) := lt_of_le_of_ne hx_nn (Ne.symm hx0)
      have hv1_lo : 0 ≤ 1 - (((xQ : ℝ) + (d (some i) : ℝ)) * r - Zπr) / (xQ : ℝ) := by
        rw [sub_nonneg, div_le_one hx_pos]
        have hxr : (xQ : ℝ) * r ≤ (xQ : ℝ) := mul_le_of_le_one_right hx_nn hr1
        linarith
      have hv1_hi : 1 - (((xQ : ℝ) + (d (some i) : ℝ)) * r - Zπr) / (xQ : ℝ) ≤ 1 := by
        rw [sub_le_self_iff]
        exact div_nonneg (by linarith) hx_pos.le
      rw [if_neg hx0, costAt_eq _ _ hq'0 hq'1 hv1_lo hv1_hi]
      simp only [decide_eq_true_eq, hltB]
  · by_cases hx1 : 1 - (xQ : ℝ) = 0
    · simp only [hx1, zero_mul]
    · have hx1_pos : 0 < 1 - (xQ : ℝ) := by linarith
      set addZ : ℝ := if σ then 0 else Zπr
      have hadd0 : 0 ≤ addZ := by dsimp [addZ]; cases σ <;> simp [hZ0]
      have haddt : addZ ≤ (d (some i) : ℝ) := by
        dsimp [addZ]; cases σ <;> simp [ht_pos.le, hZt]
      have hv0_lo : 0 ≤ 1 - ((1 - ((xQ : ℝ) + (d (some i) : ℝ))) * r + addZ) / (1 - (xQ : ℝ)) := by
        rw [sub_nonneg, div_le_one hx1_pos]
        have hyr : (1 - ((xQ : ℝ) + (d (some i) : ℝ))) * r ≤ 1 - ((xQ : ℝ) + (d (some i) : ℝ)) :=
          mul_le_of_le_one_right (by linarith) hr1
        linarith
      have hv0_hi : 1 - ((1 - ((xQ : ℝ) + (d (some i) : ℝ))) * r + addZ) / (1 - (xQ : ℝ)) ≤ 1 := by
        rw [sub_le_self_iff]
        exact div_nonneg (add_nonneg (mul_nonneg (by linarith) hr0) hadd0) hx1_pos.le
      rw [if_neg hx1, costAt_eq _ _ hq'0 hq'1 hv0_lo hv0_hi]
      simp only [decide_eq_true_eq, hltB]

theorem clmDMain_passesMeshTests_of_passesMeshTestsOn {n : ℕ}
    (d : Option (Fin n) → ℚ) (hd_nn : ∀ v, 0 ≤ d v) (hd_sum : ∑ v, d v = 1)
    (i : Fin n) (hi : 0 < d (some i)) (b : ℝ)
    (zFn : Option (Fin n) → ClmDMain.PermanentOrder (Option (Fin n)) → Fin 21 → ℚ)
    (hz : ∀ π₀, ClmDMain.IsRationalControl (d (some i))
      (ClmDMain.predecessorMassRat d π₀ (some i)) (zFn (some i) π₀))
    (hpass : ∀ s : ℝ, (s = 0 ∨ s = 1 - b) → ∀ σ : Bool,
      ClmDControls.passesMeshTestsOn targetGamma (fun v => (d v : ℝ)) (some i)
        (fun π => ClmDControls.controlOfRatBreakpoints (zFn (some i) (ofULOrder π)))
        b s σ) :
    ClmDMain.passesMeshTests d
      (fun v π₀ => ClmDMain.evalRationalControl (zFn v π₀)) i b := by
  unfold ClmDMain.passesMeshTests
  dsimp only
  intro s hs σ q hq0 hq1 X hX0 hX1 ν₂ hν_nn hν_sum hν_mean B₂
  let φ := withPhantomEquivSum (Option (Fin n))
  have hQ : (ClmDMain.exposureQ : ℝ) = exposureCap := by
    norm_num [ClmDMain.exposureQ, exposureCap]
  have hmp : ∀ k : Fin 21, meshPoint k.1 = (k.1 : ℝ) / 20 := by
    intro k; simp [meshPoint, meshN]
  let ν₁ : UL.PermanentOrder (WithPhantom (Option (Fin n))) → Fin (meshN + 1) → ℝ :=
    fun π k => ν₂ (mapOrdBridge n π) k
  have hB₁ : φ.symm B₂.1 ∈ rivalsOf (some i) := by
    refine Finset.mem_erase.mpr ⟨fun heq => B₂.2 ?_, Finset.mem_univ _⟩
    have h' := congrArg φ heq
    rw [Equiv.apply_symm_apply] at h'
    exact h'
  have hp := hpass s hs σ q hq0 (by rwa [← hQ]) X hX0 hX1 ν₁
    (fun π k => hν_nn (mapOrdBridge n π) k)
    (fun π => hν_sum (mapOrdBridge n π))
    (fun π => by
      have hm := hν_mean (mapOrdBridge n π)
      change X ≤ ∑ k : Fin 21, ν₂ (mapOrdBridge n π) k * meshPoint k.1 ∧
        ∑ k : Fin 21, ν₂ (mapOrdBridge n π) k * meshPoint k.1 ≤ min 1 q
      simpa only [hmp] using hm)
    (φ.symm B₂.1) hB₁
  have ht_pos : (0 : ℝ) < (d (some i) : ℝ) := (Rat.cast_pos (K := ℝ)).mpr hi
  let t : ℝ := (d (some i) : ℝ)
  let q' : ℝ := min (ClmDMain.exposureQ : ℝ) (q + if σ then t else 0)
  have hq'_eq : exposureUpdate q t (if σ then 1 else 0) = q' := by
    unfold exposureUpdate
    rw [← hQ]
    cases σ <;> simp [q']
  have hq'0 : 0 ≤ q' := by
    refine le_min (by norm_num [ClmDMain.exposureQ]) ?_
    cases σ <;> simp [t] <;> linarith
  have hq'1 : q' ≤ (ClmDMain.exposureQ : ℝ) := min_le_left _ _
  have hX'_eq : indepCoverageUpdate X t (if σ then 1 else 0) =
      X + if σ then t * (1 - X) else 0 := by
    unfold indepCoverageUpdate
    cases σ <;> simp
  have hγ : targetGamma = (ClmDMain.gammaConst : ℝ) := rfl
  have hk_Icc : ∀ k : Fin 21, 0 ≤ (k.1 : ℝ) / 20 ∧ (k.1 : ℝ) / 20 ≤ 1 := by
    intro k
    have : (k.1 : ℝ) ≤ 20 := by exact_mod_cast Nat.le_of_lt_succ k.2
    constructor <;> [positivity; linarith]
  -- Gain equality
  let E_gain₁ : ℝ :=
    ∑ τ₁ : WithPhantom (Option (Fin n)) → KeyClass,
      ∑ σ₁ : Equiv.Perm (WithPhantom (Option (Fin n))),
        ((∏ u, keyClassProb (τ₁ u)) /
            ((Nat.factorial (Fintype.card (WithPhantom (Option (Fin n)))) : ℕ) : ℝ)) *
          ∑ k : Fin (meshN + 1),
            ν₁ (ClmDControls.orderOfClassPerm τ₁ σ₁) k * ClmDControls.controlOfRatBreakpoints
              (zFn (some i) (ofULOrder (ClmDControls.restrictOrder
                (ClmDControls.orderOfClassPerm τ₁ σ₁)))) (1 - meshPoint k.1)
  let E_gain₂ : ℝ :=
    ∑ τ₂ : (Option (Fin n) ⊕ Unit) → Fin 4,
      ∑ σ₂ : Equiv.Perm (Option (Fin n) ⊕ Unit),
        ((∏ u, ClmDMain.classProb (τ₂ u)) / ((Nat.factorial (n + 2) : ℕ) : ℝ)) *
          ∑ k : Fin 21,
            ν₂ (ClmDMain.orderOfClassPerm n τ₂ σ₂) k * ClmDMain.evalRationalControl
              (zFn (some i) (ClmDMain.restrictOrder
                (ClmDMain.orderOfClassPerm n τ₂ σ₂))) (1 - (k.1 : ℝ) / 20)
  have hgain : E_gain₁ = E_gain₂ := by
    dsimp only [E_gain₁, E_gain₂]
    rw [← sum_orderOfClassPerm_bridge n
      (fun π => ∑ k : Fin 21, ν₂ π k * ClmDMain.evalRationalControl
        (zFn (some i) (ClmDMain.restrictOrder π)) (1 - (k.1 : ℝ) / 20))]
    refine Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun σ₁ _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [ν₁]
    rw [restrictOrder_mapOrd, hmp k,
      evalRationalControl_eq _ (by linarith [(hk_Icc k).2]) (by linarith [(hk_Icc k).1])]
  -- Old cost equality for each rival
  let E_old₁ : WithPhantom (Option (Fin n)) → ℝ := fun A₁ =>
    ∑ τ₁ : WithPhantom (Option (Fin n)) → KeyClass,
      ∑ σ₁ : Equiv.Perm (WithPhantom (Option (Fin n))),
        ((∏ u, keyClassProb (τ₁ u)) /
            ((Nat.factorial (Fintype.card (WithPhantom (Option (Fin n)))) : ℕ) : ℝ)) *
          ∑ k : Fin (meshN + 1),
            ν₁ (ClmDControls.orderOfClassPerm τ₁ σ₁) k *
              paperCostTable.eval
                ((ClmDControls.orderOfClassPerm τ₁ σ₁).keyClass (.base (some i)))
                (if (ClmDControls.orderOfClassPerm τ₁ σ₁).rank A₁ <
                    (ClmDControls.orderOfClassPerm τ₁ σ₁).rank (.base (some i)) then 1 else 0)
                q (meshPoint k.1)
  let E_old₂ : { A : Option (Fin n) ⊕ Unit // A ≠ .inl (some i) } → ℝ := fun A₂ =>
    ∑ τ₂ : (Option (Fin n) ⊕ Unit) → Fin 4,
      ∑ σ₂ : Equiv.Perm (Option (Fin n) ⊕ Unit),
        ((∏ u, ClmDMain.classProb (τ₂ u)) / ((Nat.factorial (n + 2) : ℕ) : ℝ)) *
          ∑ k : Fin 21,
            ν₂ (ClmDMain.orderOfClassPerm n τ₂ σ₂) k *
              ClmDMain.costAt
                ((ClmDMain.orderOfClassPerm n τ₂ σ₂).keyClass (.inl (some i)))
                (decide ((ClmDMain.orderOfClassPerm n τ₂ σ₂).rank A₂.1 <
                  (ClmDMain.orderOfClassPerm n τ₂ σ₂).rank (.inl (some i))))
                q ((k.1 : ℝ) / 20)
  have hold_eq : ∀ (A₁ : WithPhantom (Option (Fin n)))
      (A₂ : { A : Option (Fin n) ⊕ Unit // A ≠ .inl (some i) }),
      φ A₁ = A₂.1 → E_old₁ A₁ = E_old₂ A₂ := by
    intro A₁ A₂ hA
    dsimp only [E_old₁, E_old₂]
    rw [← sum_orderOfClassPerm_bridge n
      (fun π => ∑ k : Fin 21, ν₂ π k * ClmDMain.costAt (π.keyClass (.inl (some i)))
        (decide (π.rank A₂.1 < π.rank (.inl (some i)))) q ((k.1 : ℝ) / 20))]
    refine Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun σ₁ _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [ν₁]
    rw [hmp k, costAt_eq _ _ hq0 hq1 (hk_Icc k).1 (hk_Icc k).2, ← hA]
    have hlt : (mapOrdBridge n (ClmDControls.orderOfClassPerm τ₁ σ₁)).rank (φ A₁) <
        (mapOrdBridge n (ClmDControls.orderOfClassPerm τ₁ σ₁)).rank (.inl (some i)) ↔
        (ClmDControls.orderOfClassPerm τ₁ σ₁).rank A₁ <
        (ClmDControls.orderOfClassPerm τ₁ σ₁).rank (.base (some i)) :=
      mapULOrder_rank_lt_iff φ _ A₁ (.base (some i))
    have hcls : (mapOrdBridge n (ClmDControls.orderOfClassPerm τ₁ σ₁)).keyClass
        (.inl (some i)) = (ClmDControls.orderOfClassPerm τ₁ σ₁).keyClass (.base (some i)) := rfl
    rw [hcls]
    simp only [decide_eq_true_eq, hlt]
  have hne₁ : (rivalsOf (some i : Option (Fin n))).Nonempty :=
    ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
  have hne₂ : (Finset.univ : Finset { A : Option (Fin n) ⊕ Unit // A ≠ .inl (some i) }).Nonempty :=
    ⟨⟨.inl none, fun h => by cases h⟩, Finset.mem_univ _⟩
  have hsup : (rivalsOf (some i)).sup' hne₁ E_old₁ = Finset.univ.sup' hne₂ E_old₂ := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hne₁ _ fun A₁ hA₁ => ?_
      have hne : φ A₁ ≠ .inl (some i) := fun heq =>
        (Finset.mem_erase.mp hA₁).1 (φ.injective heq)
      rw [hold_eq A₁ ⟨φ A₁, hne⟩ rfl]
      exact Finset.le_sup' E_old₂ (Finset.mem_univ _)
    · refine Finset.sup'_le hne₂ _ fun A₂ _ => ?_
      have hmem : φ.symm A₂.1 ∈ rivalsOf (some i) := by
        refine Finset.mem_erase.mpr ⟨fun heq => A₂.2 ?_, Finset.mem_univ _⟩
        have h' := congrArg φ heq
        rw [Equiv.apply_symm_apply] at h'
        exact h'
      rw [← hold_eq (φ.symm A₂.1) A₂ (φ.apply_symm_apply A₂.1)]
      exact Finset.le_sup' E_old₁ hmem
  -- New cost equality
  let q1 : ℝ := exposureUpdate q t (if σ then 1 else 0)
  let E_new₁ : ℝ :=
    ∑ τ₁ : WithPhantom (Option (Fin n)) → KeyClass,
      ∑ σ₁ : Equiv.Perm (WithPhantom (Option (Fin n))),
        ((∏ u, keyClassProb (τ₁ u)) /
            ((Nat.factorial (Fintype.card (WithPhantom (Option (Fin n)))) : ℕ) : ℝ)) *
          ∑ k : Fin (meshN + 1),
            let π := ClmDControls.orderOfClassPerm τ₁ σ₁
            let x : ℝ := orderPredecessorMass (ClmDControls.restrictOrder π)
              (fun v => (d v : ℝ)) (some i)
            let y : ℝ := x + t
            let r : ℝ := 1 - meshPoint k.1
            let Zπr : ℝ := ClmDControls.controlOfRatBreakpoints
              (zFn (some i) (ofULOrder (ClmDControls.restrictOrder π))) r
            let v1 : ℝ := if x = 0 then 0 else 1 - (y * r - Zπr) / x
            let v0 : ℝ :=
              if 1 - x = 0 then 0
              else 1 - ((1 - y) * r + (if σ then 0 else Zπr)) / (1 - x)
            let eB : Fin 2 := if π.rank (φ.symm B₂.1) < π.rank (.base (some i)) then 1 else 0
            let c_i : KeyClass := π.keyClass (.base (some i))
            ν₁ π k * (x * paperCostTable.eval c_i eB q1 v1 +
              (1 - x) * paperCostTable.eval c_i eB q1 v0)
  let E_new₂ : ℝ :=
    ∑ τ₂ : (Option (Fin n) ⊕ Unit) → Fin 4,
      ∑ σ₂ : Equiv.Perm (Option (Fin n) ⊕ Unit),
        ((∏ u, ClmDMain.classProb (τ₂ u)) / ((Nat.factorial (n + 2) : ℕ) : ℝ)) *
          ∑ k : Fin 21,
            let π := ClmDMain.orderOfClassPerm n τ₂ σ₂
            let x : ℝ := (ClmDMain.predecessorMassRat d (ClmDMain.restrictOrder π) (some i) : ℝ)
            let y : ℝ := x + t
            let r : ℝ := 1 - (k.1 : ℝ) / 20
            let Zπr : ℝ := ClmDMain.evalRationalControl
              (zFn (some i) (ClmDMain.restrictOrder π)) r
            let v1 : ℝ := if x = 0 then 0 else 1 - (y * r - Zπr) / x
            let v0 : ℝ :=
              if 1 - x = 0 then 0
              else 1 - ((1 - y) * r + (if σ then 0 else Zπr)) / (1 - x)
            let eB : Bool := decide (π.rank B₂.1 < π.rank (.inl (some i)))
            let c_i : Fin 4 := π.keyClass (.inl (some i))
            ν₂ π k * (x * ClmDMain.costAt c_i eB q' v1 +
              (1 - x) * ClmDMain.costAt c_i eB q' v0)
  have hnew : E_new₁ = E_new₂ := by
    dsimp only [E_new₁, E_new₂]
    rw [← sum_orderOfClassPerm_bridge n
      (fun π => ∑ k : Fin 21,
        let x : ℝ := (ClmDMain.predecessorMassRat d (ClmDMain.restrictOrder π) (some i) : ℝ)
        let y : ℝ := x + t
        let r : ℝ := 1 - (k.1 : ℝ) / 20
        let Zπr : ℝ := ClmDMain.evalRationalControl
          (zFn (some i) (ClmDMain.restrictOrder π)) r
        let v1 : ℝ := if x = 0 then 0 else 1 - (y * r - Zπr) / x
        let v0 : ℝ :=
          if 1 - x = 0 then 0
          else 1 - ((1 - y) * r + (if σ then 0 else Zπr)) / (1 - x)
        let eB : Bool := decide (π.rank B₂.1 < π.rank (.inl (some i)))
        let c_i : Fin 4 := π.keyClass (.inl (some i))
        ν₂ π k * (x * ClmDMain.costAt c_i eB q' v1 +
          (1 - x) * ClmDMain.costAt c_i eB q' v0))]
    refine Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun σ₁ _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [ν₁]
    congr 1
    rw [show q1 = q' from hq'_eq]
    exact newCost_summand_eq d hd_nn hd_sum i hi σ hq'0 hq'1 zFn hz B₂.1
      (ClmDControls.orderOfClassPerm τ₁ σ₁) k
  have hp' : 0 ≤ (if σ then (if σ then E_gain₁ else 0) - targetGamma * b else 0) +
      (b + s) * ((rivalsOf (some i)).sup' hne₁ E_old₁ - paperCostTable.evalBaseline q * X) -
      s * (E_new₁ - paperCostTable.evalBaseline q1 *
        indepCoverageUpdate X t (if σ then 1 else 0)) := hp
  show 0 ≤ (if σ then (if σ then E_gain₂ else 0) - (ClmDMain.gammaConst : ℝ) * b else 0) +
      (b + s) * (Finset.univ.sup' hne₂ E_old₂ - ClmDMain.baselineAt q * X) -
      s * (E_new₂ - ClmDMain.baselineAt q' * (X + if σ then t * (1 - X) else 0))
  rw [← hgain, ← hγ, ← hsup, baselineAt_eq hq0 hq1, ← hnew, baselineAt_eq hq'0 hq'1,
    ← show q1 = q' from hq'_eq, ← hX'_eq]
  exact hp'

/-! ### 7. Small `meshTestPasses` utilities -/

private lemma posteriorOp_congr_Z {x t σ v : ℝ} {Z₁ Z₂ G : ℝ → ℝ}
    (h : Z₁ (1 - v) = Z₂ (1 - v)) :
    posteriorOp x t Z₁ σ G v = posteriorOp x t Z₂ σ G v := by
  simp only [posteriorOp, branchCoverage1, branchCoverage0, h]

theorem meshTestPasses_congr_Z {V : Type*} [Fintype V] [DecidableEq V]
    {T : CostTable} {i : V} {d : V → ℝ}
    {Z₁ Z₂ : UL.PermanentOrder V → ℝ → ℝ} {b s σ : ℝ}
    (hZ : ∀ π, ∀ r ∈ Set.Icc (0 : ℝ) 1, Z₁ π r = Z₂ π r) :
    meshTestPasses T i d Z₁ b s σ ↔ meshTestPasses T i d Z₂ b s σ := by
  have hval : ∀ q X (ν : UL.PermanentOrder (WithPhantom V) → Measure ℝ),
      (∀ πExt, IsMeshLawFor q X (ν πExt)) → ∀ B,
      lawTestValueWithGamma targetGamma T i d Z₁ q X ν b s σ B =
        lawTestValueWithGamma targetGamma T i d Z₂ q X ν b s σ B := by
    intro q X ν hν B
    have hgain : lawExpectedGain Z₁ ν = lawExpectedGain Z₂ ν := by
      unfold lawExpectedGain
      congr 1; funext p
      refine integral_congr_ae ?_
      filter_upwards [(hν _).1.2] with v hv
      have hv' := meshPoints_subset_Icc hv
      exact hZ _ (1 - v) ⟨by linarith [hv'.2], by linarith [hv'.1]⟩
    have hpost : lawPosteriorExpectedCost T q i d Z₁ ν σ B =
        lawPosteriorExpectedCost T q i d Z₂ ν σ B := by
      unfold lawPosteriorExpectedCost
      dsimp only
      congr 1; funext p
      refine integral_congr_ae ?_
      filter_upwards [(hν _).1.2] with v hv
      have hv' := meshPoints_subset_Icc hv
      exact posteriorOp_congr_Z (hZ _ (1 - v) ⟨by linarith [hv'.2], by linarith [hv'.1]⟩)
    simp only [lawTestValueWithGamma, testValueFromExpWithGamma, hgain, hpost]
  constructor <;> intro h q hq X hX ν hν B hB
  · rw [← hval q X ν hν B]; exact h q hq X hX ν hν B hB
  · rw [hval q X ν hν B]; exact h q hq X hX ν hν B hB

theorem meshTestPasses_segment_cont {V : Type*} [Fintype V] [DecidableEq V]
    {T : CostTable} {i : V} {d : V → ℝ} {Z : UL.PermanentOrder V → ℝ → ℝ}
    {b₀ b₁ b σ : ℝ} (hb₀ : b₀ ≤ b) (hb₁ : b ≤ b₁)
    (h₀ : meshTestPasses T i d Z b₀ (1 - b₀) σ)
    (h₁ : meshTestPasses T i d Z b₁ (1 - b₁) σ) :
    meshTestPasses T i d Z b (1 - b) σ := by
  by_cases heq : b₀ = b₁
  · have : b = b₀ := le_antisymm (heq ▸ hb₁) hb₀
    rwa [this]
  · have hlt : 0 < b₁ - b₀ := sub_pos.mpr (lt_of_le_of_ne (hb₀.trans hb₁) heq)
    set lam : ℝ := (b - b₀) / (b₁ - b₀)
    have hl0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hb₀) hlt.le
    have hl1 : 0 ≤ 1 - lam := sub_nonneg.mpr ((div_le_one hlt).mpr (by linarith))
    have hb_eq : b = (1 - lam) * b₀ + lam * b₁ := by
      dsimp [lam]; field_simp [hlt.ne']; ring
    intro q hq X hX ν hν B hB
    have v0 := h₀ q hq X hX ν hν B hB
    have v1 := h₁ q hq X hX ν hν B hB
    simp only [lawTestValueWithGamma, testValueFromExpWithGamma] at v0 v1 ⊢
    have hne : (rivalsOf i).Nonempty :=
      ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
    set eg : ℝ := lawExpectedGain Z ν
    set oldP : ℝ := (rivalsOf i).sup' hne (fun A => lawRivalExpectedCost T q i ν A) -
      T.evalBaseline q * X
    set newP : ℝ := lawPosteriorExpectedCost T q i d Z ν σ B -
      T.evalBaseline (exposureUpdate q (d i) σ) * indepCoverageUpdate X (d i) σ
    rw [hb_eq]
    have hcomb :
        σ * (eg - targetGamma * ((1 - lam) * b₀ + lam * b₁)) +
          (((1 - lam) * b₀ + lam * b₁) + (1 - ((1 - lam) * b₀ + lam * b₁))) * oldP -
          (1 - ((1 - lam) * b₀ + lam * b₁)) * newP =
        (1 - lam) * (σ * (eg - targetGamma * b₀) + (b₀ + (1 - b₀)) * oldP - (1 - b₀) * newP) +
          lam * (σ * (eg - targetGamma * b₁) + (b₁ + (1 - b₁)) * oldP - (1 - b₁) * newP) := by
      ring
    rw [hcomb]
    exact add_nonneg (mul_nonneg hl1 v0) (mul_nonneg hl0 v1)

private def withPhantomCongr {V₁ V₂ : Type*} (e : V₁ ≃ V₂) :
    WithPhantom V₁ ≃ WithPhantom V₂ where
  toFun
    | .base v => .base (e v)
    | .phantom => .phantom
  invFun
    | .base v => .base (e.symm v)
    | .phantom => .phantom
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

theorem meshTestPasses_equiv {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (e : V₁ ≃ V₂)
    {T : CostTable} {i : V₁} {d₁ : V₁ → ℝ} {d₂ : V₂ → ℝ}
    {Z₁ : UL.PermanentOrder V₁ → ℝ → ℝ} {Z₂ : UL.PermanentOrder V₂ → ℝ → ℝ}
    {b s σ : ℝ}
    (hd : ∀ v, d₂ (e v) = d₁ v)
    (hZ : ∀ (π₁ : UL.PermanentOrder V₁) (π₂ : UL.PermanentOrder V₂),
      (∀ u v, π₂.rank (e u) < π₂.rank (e v) ↔ π₁.rank u < π₁.rank v) →
      (∀ u, π₂.keyClass (e u) = π₁.keyClass u) →
      ∀ r ∈ Set.Icc (0 : ℝ) 1, Z₂ π₂ r = Z₁ π₁ r)
    (h : meshTestPasses T i d₁ Z₁ b s σ) :
    meshTestPasses T (e i) d₂ Z₂ b s σ := by
  haveI := isProbabilityMeasure_uniformUnitMeasure
  haveI := isProbabilityMeasure_keyMeasure V₁
  haveI := isProbabilityMeasure_keyMeasure V₂
  let eP : WithPhantom V₁ ≃ WithPhantom V₂ := withPhantomCongr e
  let Φ : ((V₂ → ℝ) × ℝ) ≃ᵐ ((V₁ → ℝ) × ℝ) :=
    (piCompEquiv e).prodCongr (MeasurableEquiv.refl ℝ)
  have hΦ : MeasurePreserving Φ (keyMeasureWithPhantom V₂) (keyMeasureWithPhantom V₁) :=
    (measurePreserving_piCompEquiv e).prod (MeasurePreserving.id uniformUnitMeasure)
  have hae_inj : ∀ᵐ p : (V₂ → ℝ) × ℝ ∂(keyMeasureWithPhantom V₂),
      Function.Injective (extendKeysWithPhantom p.1 p.2) :=
    (measurePreserving_extendKeys V₂).quasiMeasurePreserving.ae
      (ae_injective_keyMeasure (WithPhantom V₂))
  have hext_eq : ∀ p : (V₂ → ℝ) × ℝ,
      Function.Injective (extendKeysWithPhantom p.1 p.2) →
      mapULOrder eP (extendedPermanentOrder (p.1 ∘ e) p.2) =
        extendedPermanentOrder p.1 p.2 := by
    intro p hp
    have hcomp : extendKeysWithPhantom (p.1 ∘ e) p.2 =
        extendKeysWithPhantom p.1 p.2 ∘ eP := by
      funext w; cases w <;> rfl
    unfold extendedPermanentOrder
    rw [hcomp]
    exact mapULOrder_permanentOrderOfKeys eP hp
  have hbase_inj : ∀ p : (V₂ → ℝ) × ℝ,
      Function.Injective (extendKeysWithPhantom p.1 p.2) → Function.Injective p.1 :=
    fun p hp _ _ hab => WithPhantom.base.inj (hp hab)
  have hbase_rel : ∀ p : (V₂ → ℝ) × ℝ, Function.Injective p.1 →
      ∀ u v : V₁, (permanentOrderOfKeys p.1).rank (e u) < (permanentOrderOfKeys p.1).rank (e v) ↔
        (permanentOrderOfKeys (p.1 ∘ e)).rank u < (permanentOrderOfKeys (p.1 ∘ e)).rank v := by
    intro p hp u v
    rw [permanentOrderOfKeys_rank_lt_iff hp,
      permanentOrderOfKeys_rank_lt_iff (hp.comp e.injective)]
    rfl
  have hrival_eq : ∀ p : (V₂ → ℝ) × ℝ, Function.Injective p.1 → ∀ A₁ : WithPhantom V₁,
      rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 (eP A₁) (e i) =
        rivalIndicatorWithPhantom (permanentOrderOfKeys (p.1 ∘ e)) (p.1 ∘ e) p.2 A₁ i := by
    intro p hp A₁
    have hiff : rivalPrecedes (permanentOrderOfKeys p.1) p.1 p.2 (eP A₁) (e i) ↔
        rivalPrecedes (permanentOrderOfKeys (p.1 ∘ e)) (p.1 ∘ e) p.2 A₁ i := by
      cases A₁ with
      | base j => exact hbase_rel p hp j i
      | phantom => rfl
    unfold rivalIndicatorWithPhantom
    by_cases h1 : rivalPrecedes (permanentOrderOfKeys (p.1 ∘ e)) (p.1 ∘ e) p.2 A₁ i
    · simp [hiff.mpr h1, h1]
    · simp [mt hiff.mp h1, h1]
  intro q hq X hX ν₂ hν₂ B₂ hB₂
  let ν₁ : UL.PermanentOrder (WithPhantom V₁) → Measure ℝ :=
    fun πExt => ν₂ (mapULOrder eP πExt)
  have hν₁ : ∀ πExt, IsMeshLawFor q X (ν₁ πExt) := fun πExt => hν₂ _
  have hΦ_apply : ∀ p : (V₂ → ℝ) × ℝ, Φ p = (p.1 ∘ e, p.2) := fun _ => rfl
  have hgain : lawExpectedGain Z₂ ν₂ = lawExpectedGain Z₁ ν₁ := by
    unfold lawExpectedGain
    rw [← hΦ.integral_comp Φ.measurableEmbedding]
    refine integral_congr_ae ?_
    filter_upwards [hae_inj] with p hp
    have hp1 := hbase_inj p hp
    dsimp only
    rw [hΦ_apply p]
    dsimp only [ν₁]
    rw [hext_eq p hp]
    refine integral_congr_ae ?_
    filter_upwards [(hν₂ _).1.2] with v hv
    have hv' := meshPoints_subset_Icc hv
    exact hZ _ _ (hbase_rel p hp1) (fun _ => rfl) (1 - v)
      ⟨by linarith [hv'.2], by linarith [hv'.1]⟩
  have hold : ∀ A₁ : WithPhantom V₁,
      lawRivalExpectedCost T q (e i) ν₂ (eP A₁) = lawRivalExpectedCost T q i ν₁ A₁ := by
    intro A₁
    unfold lawRivalExpectedCost
    rw [← hΦ.integral_comp Φ.measurableEmbedding]
    refine integral_congr_ae ?_
    filter_upwards [hae_inj] with p hp
    have hp1 := hbase_inj p hp
    dsimp only
    rw [hΦ_apply p]
    dsimp only [ν₁]
    rw [hext_eq p hp, hrival_eq p hp1 A₁]
    rfl
  have hpost : ∀ B₁ : WithPhantom V₁,
      lawPosteriorExpectedCost T q (e i) d₂ Z₂ ν₂ σ (eP B₁) =
        lawPosteriorExpectedCost T q i d₁ Z₁ ν₁ σ B₁ := by
    intro B₁
    unfold lawPosteriorExpectedCost
    dsimp only
    rw [← hΦ.integral_comp Φ.measurableEmbedding]
    refine integral_congr_ae ?_
    filter_upwards [hae_inj] with p hp
    have hp1 := hbase_inj p hp
    have hpm : alg1PredMass d₂ (permanentOrderOfKeys p.1) (e i) =
        alg1PredMass d₁ (permanentOrderOfKeys (p.1 ∘ e)) i := by
      unfold alg1PredMass
      refine (Fintype.sum_equiv e _ _ fun u => ?_).symm
      simp only [hbase_rel p hp1 u i, hd u]
    rw [hΦ_apply p]
    dsimp only [ν₁]
    rw [hext_eq p hp, hrival_eq p hp1 B₁, hpm, hd i]
    refine integral_congr_ae ?_
    filter_upwards [(hν₂ _).1.2] with v hv
    have hv' := meshPoints_subset_Icc hv
    exact posteriorOp_congr_Z
      (hZ _ _ (hbase_rel p hp1) (fun _ => rfl) (1 - v)
        ⟨by linarith [hv'.2], by linarith [hv'.1]⟩)
  have hne₁ : (rivalsOf i).Nonempty :=
    ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
  have hne₂ : (rivalsOf (e i)).Nonempty :=
    ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
  have hsup : (rivalsOf (e i)).sup' hne₂ (fun A => lawRivalExpectedCost T q (e i) ν₂ A) =
      (rivalsOf i).sup' hne₁ (fun A => lawRivalExpectedCost T q i ν₁ A) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hne₂ _ fun A₂ hA₂ => ?_
      have hmem : eP.symm A₂ ∈ rivalsOf i := by
        refine Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp hA₂).1 ?_,
          Finset.mem_univ _⟩
        have h' := congrArg eP heq
        rw [Equiv.apply_symm_apply] at h'
        exact h'
      have heq := hold (eP.symm A₂)
      rw [Equiv.apply_symm_apply] at heq
      rw [heq]
      exact Finset.le_sup' (fun A => lawRivalExpectedCost T q i ν₁ A) hmem
    · refine Finset.sup'_le hne₁ _ fun A₁ hA₁ => ?_
      have hmem : eP A₁ ∈ rivalsOf (e i) := by
        refine Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp hA₁).1 ?_,
          Finset.mem_univ _⟩
        exact eP.injective heq
      rw [← hold A₁]
      exact Finset.le_sup' (fun A => lawRivalExpectedCost T q (e i) ν₂ A) hmem
  have hB₁ : eP.symm B₂ ∈ rivalsOf i := by
    refine Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp hB₂).1 ?_, Finset.mem_univ _⟩
    have h' := congrArg eP heq
    rw [Equiv.apply_symm_apply] at h'
    exact h'
  have h1 := h q hq X hX ν₁ hν₁ (eP.symm B₂) hB₁
  have hpB := hpost (eP.symm B₂)
  rw [Equiv.apply_symm_apply] at hpB
  simp only [lawTestValueWithGamma, testValueFromExpWithGamma, hgain, hsup, hpB, hd i]
  exact h1

end UL.Proof_clm_d_main
