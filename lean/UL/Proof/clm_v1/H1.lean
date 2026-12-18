import UL.Stmt.clm_v1
import UL.Proof.clm_v1.H0

set_option autoImplicit false

namespace UL.Proof_clm_v1

lemma exposureKnot_strictMono : StrictMono UL.exposureKnot := by
  intro i j hij
  exact Rat.cast_strictMono (exposureKnotsQ_strictMono hij)

lemma exposureKnot_zero : UL.exposureKnot 0 = 0 := by
  simp [UL.exposureKnot, UL.exposureKnotsQ]

lemma exposureKnot_last : UL.exposureKnot 11 = UL.maxExposure := by
  simp [UL.exposureKnot, UL.maxExposure, UL.maxExposureQ]

lemma list_all_getD {α : Type*} (P : α → Bool) (d : α) :
    ∀ (l : List α), l.all P = true → ∀ k < l.length, P (l.getD k d) = true
  | [], _, k, hk => by simp at hk
  | _ :: _, h, 0, _ => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simpa [List.getD] using h.1
  | _ :: xs, h, k + 1, hk => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.length_cons] at hk
    simpa [List.getD] using list_all_getD P d xs h.2 k (by omega)

lemma checkLowerBoundZ_sound (n a : ℤ) :
    ∀ (k₀ : ℕ) (l : List ℤ), checkLowerBoundZ n a k₀ l = true →
      ∀ i < l.length, ((k₀ + i : ℕ) : ℤ) * a ≤ n * l.getD i 0
  | _, [], _, i, hi => by simp at hi
  | _, _ :: _, h, 0, _ => by
    simp only [checkLowerBoundZ, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa [List.getD] using h.1
  | k₀, _ :: rest, h, i + 1, hi => by
    simp only [checkLowerBoundZ, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.length_cons] at hi
    have ih := checkLowerBoundZ_sound n a (k₀ + 1) rest h.2 i (by omega)
    rw [show k₀ + (i + 1) = k₀ + 1 + i by omega]
    simpa [List.getD] using ih

lemma checkSlopesZ_sound (unit n : ℤ) :
    ∀ (l : List ℤ), checkSlopesZ unit n l = true →
      ∀ k, k + 1 < l.length →
        l.getD k 0 ≤ l.getD (k + 1) 0 ∧ n * (l.getD (k + 1) 0 - l.getD k 0) ≤ unit
  | [], _, k, hk => by simp at hk
  | [_], _, k, hk => by simp at hk
  | _ :: b :: rest, h, 0, _ => by
    simp only [checkSlopesZ, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa [List.getD] using h.1
  | _ :: b :: rest, h, k + 1, hk => by
    simp only [checkSlopesZ, Bool.and_eq_true, decide_eq_true_eq] at h
    have hk' : k + 1 < (b :: rest).length := by
      simp only [List.length_cons] at hk ⊢
      omega
    simpa [List.getD] using checkSlopesZ_sound unit n (b :: rest) h.2 k hk'

lemma checkConvexZ_sound :
    ∀ (l : List ℤ), checkConvexZ l = true →
      ∀ k, k + 2 < l.length →
        2 * l.getD (k + 1) 0 ≤ l.getD k 0 + l.getD (k + 2) 0
  | [], _, k, hk => by simp at hk
  | [_], _, k, hk => by simp at hk
  | [_, _], _, k, hk => by simp at hk
  | _ :: b :: c :: rest, h, 0, _ => by
    simp only [checkConvexZ, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa [List.getD] using h.1
  | _ :: b :: c :: rest, h, k + 1, hk => by
    simp only [checkConvexZ, Bool.and_eq_true, decide_eq_true_eq] at h
    have hk' : k + 2 < (b :: c :: rest).length := by
      simp only [List.length_cons] at hk ⊢
      omega
    simpa [List.getD] using checkConvexZ_sound (b :: c :: rest) h.2 k hk'

private lemma list_getD_zero_eq_headD (l : List ℤ) (h : l.length = 21) :
    l.getD 0 0 = l.headD 1 := by
  cases l with
  | nil => simp at h
  | cons _ _ => rfl

private lemma baseline_checks (j : Fin 12) :
    0 ≤ UL.paperBaselineNums.getD j.val 0 ∧
      UL.paperBaselineNums.getD j.val 0 ≤ (UL.paperCostDenom : ℤ) ∧
      ∀ (τ : Fin 4) (e : Fin 2),
        checkRowZ (j.val == 0) (UL.paperBaselineNums.getD j.val 0)
          (UL.paperCostRows.getD (j.val * 8 + τ.val * 2 + e.val) []) = true := by
  have hchk := checkPaperCostTable_eq_true
  simp only [checkPaperCostTable, Bool.and_eq_true] at hchk
  have hj := List.all_eq_true.mp hchk.2 j (List.mem_finRange j)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
  refine ⟨hj.1.1, hj.1.2, fun τ e => ?_⟩
  let r : Fin 8 := ⟨τ.val * 2 + e.val, by omega⟩
  have hr := List.all_eq_true.mp hj.2 r (List.mem_finRange r)
  have hidx : j.val * 8 + r.val = j.val * 8 + τ.val * 2 + e.val := by
    dsimp [r]; omega
  rwa [← hidx]

lemma paperCostTable_a_bounds (j : Fin 12) :
    0 ≤ UL.paperCostTable.a j ∧ UL.paperCostTable.a j ≤ 1 := by
  obtain ⟨h0, h1, _⟩ := baseline_checks j
  have hden : (0 : ℝ) < (UL.paperCostDenom : ℝ) := by norm_num [UL.paperCostDenom]
  have h0R : (0 : ℝ) ≤ (UL.paperBaselineNums.getD j.val 0 : ℝ) := by exact_mod_cast h0
  have h1R : (UL.paperBaselineNums.getD j.val 0 : ℝ) ≤ (UL.paperCostDenom : ℝ) := by
    exact_mod_cast h1
  simp only [UL.paperCostTable, UL.paperBaseline, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  constructor
  · exact div_nonneg h0R hden.le
  · exact (div_le_one hden).mpr h1R

lemma paperCostTable_F_zero (τ : Fin 4) (e : Fin 2) :
    UL.paperCostTable.F τ e 0 0 = 0 := by
  obtain ⟨_, _, hrow⟩ := baseline_checks 0
  have hr := hrow τ e
  simp only [checkRowZ, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hr
  have hlen : (UL.paperCostRows.getD (0 * 8 + τ.val * 2 + e.val) []).length = 21 :=
    hr.1.1.1.1.1
  have hhead : (UL.paperCostRows.getD (0 * 8 + τ.val * 2 + e.val) []).headD 1 = 0 := by
    rcases hr.1.1.1.1.2 with h0 | h1
    · simp at h0
    · exact h1
  have hz : (UL.paperCostRows.getD (0 * 8 + τ.val * 2 + e.val) []).getD 0 0 = 0 := by
    rw [list_getD_zero_eq_headD _ hlen, hhead]
  simp only [UL.paperCostTable, UL.paperEntry, Fin.val_zero]
  rw [hz]
  norm_num

noncomputable def knotFn (τ : Fin 4) (e : Fin 2) (j : Fin 12) (k : ℕ) : ℝ :=
  if hk : k < 21 then UL.paperCostTable.F τ e j ⟨k, hk⟩ else 0

private lemma row_props (τ : Fin 4) (e : Fin 2) (j : Fin 12) :
    let row := UL.paperCostRows.getD (j.val * 8 + τ.val * 2 + e.val) []
    row.length = 21 ∧
    (∀ k : ℕ, k < 21 → 0 ≤ row.getD k 0 ∧ row.getD k 0 ≤ (UL.paperCostDenom : ℤ)) ∧
    (∀ k : ℕ, k < 21 → (k : ℤ) * UL.paperBaselineNums.getD j.val 0 ≤ 20 * row.getD k 0) ∧
    (∀ k : ℕ, k + 1 < 21 →
      row.getD k 0 ≤ row.getD (k + 1) 0 ∧ 20 * (row.getD (k + 1) 0 - row.getD k 0) ≤ (UL.paperCostDenom : ℤ)) ∧
    (∀ k : ℕ, k + 2 < 21 → 2 * row.getD (k + 1) 0 ≤ row.getD k 0 + row.getD (k + 2) 0) := by
  obtain ⟨_, _, hrow⟩ := baseline_checks j
  have hr := hrow τ e
  simp only [checkRowZ, Bool.and_eq_true, beq_iff_eq] at hr
  have hlen : (UL.paperCostRows.getD (j.val * 8 + τ.val * 2 + e.val) []).length = 21 :=
    hr.1.1.1.1.1
  refine ⟨hlen, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have hall := list_all_getD
      (fun y => decide (0 ≤ y) && decide (y ≤ (UL.paperCostDenom : ℤ))) 0 _ hr.1.1.1.2 k
      (by omega)
    simpa [Bool.and_eq_true, decide_eq_true_eq] using hall
  · intro k hk
    simpa using checkLowerBoundZ_sound 20 (UL.paperBaselineNums.getD j.val 0) 0 _
      hr.1.1.2 k (by omega)
  · intro k hk
    exact checkSlopesZ_sound (UL.paperCostDenom : ℤ) 20 _ hr.1.2 k (by omega)
  · intro k hk
    exact checkConvexZ_sound _ hr.2 k (by omega)

lemma knotFn_low (τ : Fin 4) (e : Fin 2) (j : Fin 12) (k : ℕ) (hk : k ≤ UL.meshN) :
    UL.paperCostTable.a j * UL.meshPoint k ≤ knotFn τ e j k := by
  have hk21 : k < 21 := by simp [UL.meshN] at hk; omega
  obtain ⟨_, _, hlow, _, _⟩ := row_props τ e j
  have hZ := hlow k hk21
  have hR : ((k : ℤ) * UL.paperBaselineNums.getD j.val 0 : ℝ) ≤
      (20 * (UL.paperCostRows.getD (j.val * 8 + τ.val * 2 + e.val) []).getD k 0 : ℝ) := by
    exact_mod_cast hZ
  have hden : (0 : ℝ) < (UL.paperCostDenom : ℝ) := by norm_num [UL.paperCostDenom]
  simp only [knotFn, hk21, ↓reduceDIte, UL.paperCostTable, UL.paperEntry, UL.paperBaseline,
    UL.meshPoint, UL.meshN, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  push_cast at hR ⊢
  rw [show (UL.paperBaselineNums.getD j.val 0 : ℝ) / (UL.paperCostDenom : ℝ) * ((k : ℝ) / 20) =
      ((k : ℝ) * (UL.paperBaselineNums.getD j.val 0 : ℝ)) / (20 * (UL.paperCostDenom : ℝ)) by ring]
  rw [div_le_div_iff₀ (by positivity) hden]
  nlinarith

lemma knotFn_up (τ : Fin 4) (e : Fin 2) (j : Fin 12) (k : ℕ) (hk : k ≤ UL.meshN) :
    knotFn τ e j k ≤ 1 := by
  have hk21 : k < 21 := by simp [UL.meshN] at hk; omega
  obtain ⟨_, hup, _, _, _⟩ := row_props τ e j
  have hZ := (hup k hk21).2
  have hR : ((UL.paperCostRows.getD (j.val * 8 + τ.val * 2 + e.val) []).getD k 0 : ℝ) ≤
      (UL.paperCostDenom : ℝ) := by
    exact_mod_cast hZ
  have hden : (0 : ℝ) < (UL.paperCostDenom : ℝ) := by norm_num [UL.paperCostDenom]
  simp only [knotFn, hk21, ↓reduceDIte, UL.paperCostTable, UL.paperEntry,
    Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  exact (div_le_one hden).mpr hR

lemma knotFn_slope_nonneg (τ : Fin 4) (e : Fin 2) (j : Fin 12) (k : ℕ) (hk : k < UL.meshN) :
    0 ≤ knotFn τ e j (k + 1) - knotFn τ e j k := by
  have hk21 : k < 21 := by simp [UL.meshN] at hk; omega
  have hk1_21 : k + 1 < 21 := by simp [UL.meshN] at hk; omega
  obtain ⟨_, _, _, hslope, _⟩ := row_props τ e j
  have hZ := (hslope k hk1_21).1
  have hR : ((UL.paperCostRows.getD (j.val * 8 + τ.val * 2 + e.val) []).getD k 0 : ℝ) ≤
      ((UL.paperCostRows.getD (j.val * 8 + τ.val * 2 + e.val) []).getD (k + 1) 0 : ℝ) := by
    exact_mod_cast hZ
  have hden : (0 : ℝ) < (UL.paperCostDenom : ℝ) := by norm_num [UL.paperCostDenom]
  simp only [knotFn, hk21, hk1_21, ↓reduceDIte, UL.paperCostTable, UL.paperEntry,
    Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  rw [sub_nonneg]
  exact div_le_div_of_nonneg_right hR hden.le

lemma knotFn_slope_le_one (τ : Fin 4) (e : Fin 2) (j : Fin 12) (k : ℕ) (hk : k < UL.meshN) :
    (UL.meshN : ℝ) * (knotFn τ e j (k + 1) - knotFn τ e j k) ≤ 1 := by
  have hk21 : k < 21 := by simp [UL.meshN] at hk; omega
  have hk1_21 : k + 1 < 21 := by simp [UL.meshN] at hk; omega
  obtain ⟨_, _, _, hslope, _⟩ := row_props τ e j
  have hZ := (hslope k hk1_21).2
  have hR : (20 : ℝ) * (((UL.paperCostRows.getD (j.val * 8 + τ.val * 2 + e.val) []).getD (k + 1) 0 : ℝ) -
      ((UL.paperCostRows.getD (j.val * 8 + τ.val * 2 + e.val) []).getD k 0 : ℝ)) ≤
      (UL.paperCostDenom : ℝ) := by
    exact_mod_cast hZ
  have hden : (0 : ℝ) < (UL.paperCostDenom : ℝ) := by norm_num [UL.paperCostDenom]
  simp only [knotFn, hk21, hk1_21, ↓reduceDIte, UL.paperCostTable, UL.paperEntry, UL.meshN,
    Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  push_cast
  rw [show (20 : ℝ) * (((UL.paperCostRows.getD (j.val * 8 + τ.val * 2 + e.val) []).getD (k + 1) 0 : ℝ) /
      (UL.paperCostDenom : ℝ) -
      ((UL.paperCostRows.getD (j.val * 8 + τ.val * 2 + e.val) []).getD k 0 : ℝ) /
      (UL.paperCostDenom : ℝ)) =
      (20 * (((UL.paperCostRows.getD (j.val * 8 + τ.val * 2 + e.val) []).getD (k + 1) 0 : ℝ) -
      ((UL.paperCostRows.getD (j.val * 8 + τ.val * 2 + e.val) []).getD k 0 : ℝ))) /
      (UL.paperCostDenom : ℝ) by ring]
  exact (div_le_one hden).mpr hR

lemma knotFn_convex (τ : Fin 4) (e : Fin 2) (j : Fin 12) (k : ℕ) (hk : k < UL.meshN - 1) :
    knotFn τ e j (k + 1) - knotFn τ e j k ≤ knotFn τ e j (k + 2) - knotFn τ e j (k + 1) := by
  have hk21 : k < 21 := by simp [UL.meshN] at hk; omega
  have hk1_21 : k + 1 < 21 := by simp [UL.meshN] at hk; omega
  have hk2_21 : k + 2 < 21 := by simp [UL.meshN] at hk; omega
  obtain ⟨_, _, _, _, hconv⟩ := row_props τ e j
  have hZ := hconv k hk2_21
  have hR : 2 * ((UL.paperCostRows.getD (j.val * 8 + τ.val * 2 + e.val) []).getD (k + 1) 0 : ℝ) ≤
      ((UL.paperCostRows.getD (j.val * 8 + τ.val * 2 + e.val) []).getD k 0 : ℝ) +
      ((UL.paperCostRows.getD (j.val * 8 + τ.val * 2 + e.val) []).getD (k + 2) 0 : ℝ) := by
    exact_mod_cast hZ
  have hden : (0 : ℝ) < (UL.paperCostDenom : ℝ) := by norm_num [UL.paperCostDenom]
  simp only [knotFn, hk21, hk1_21, hk2_21, ↓reduceDIte, UL.paperCostTable, UL.paperEntry,
    Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  rw [div_sub_div_same, div_sub_div_same]
  exact div_le_div_of_nonneg_right (by linarith) hden.le

end UL.Proof_clm_v1
