import Mathlib
import UL.Stmt.clm_e_trajectory

set_option autoImplicit false

namespace UL.Proof_clm_e_trajectory_Race2.P3

open ClmETrajectory

/-! ### Basic casts and rational control bounds -/

lemma evalRatControl_cast (z : Fin (meshN + 1) → ℚ) (r : ℚ) :
    (ClmETrajectory.evalRatControl z r : ℝ) = ClmETrajectory.evalRealControl z (r : ℝ) := by
  unfold ClmETrajectory.evalRatControl ClmETrajectory.evalRealControl meshInterp
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k < meshN + 1 <;> simp [hk, Rat.cast_max, Rat.cast_abs]

lemma ratVertexWeight_cast {n : ℕ} (a : ClmETrajectory.RatArrival n) (i : Option (Fin n)) :
    (ClmETrajectory.ratVertexWeight a i : ℝ) = vertexWeight a.toArrival i := by
  cases i <;> simp [ClmETrajectory.ratVertexWeight, vertexWeight,
    ClmETrajectory.RatArrival.toArrival]

private lemma ratVertexWeight_nonneg {n : ℕ} (a : RatArrival n) (i : Option (Fin n)) :
    0 ≤ ratVertexWeight a i := by
  cases i with
  | none => simp [ratVertexWeight]
  | some j => exact a.weight_nonneg j

private lemma meshN_pos_real : (0 : ℝ) < (meshN : ℝ) := by
  norm_num [meshN]

private lemma meshPoint_zero' : meshPoint 0 = 0 := by
  simp [meshPoint]

private lemma meshPoint_meshN' : meshPoint meshN = 1 := by
  simp [meshPoint, meshN]

private lemma meshPoint_lt' {j k : ℕ} (h : j < k) : meshPoint j < meshPoint k :=
  div_lt_div_of_pos_right (Nat.cast_lt.mpr h) meshN_pos_real

private lemma affine_slope_bounds {t x : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z)
    {k : ℕ} (hk : k < meshN) {c d : ℝ}
    (haff : ∀ r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)), Z r = c * r + d) :
    0 ≤ c ∧ c ≤ x + t := by
  have hlt : meshPoint k < meshPoint (k + 1) := meshPoint_lt' (Nat.lt_succ_self k)
  let m : ℝ := (meshPoint k + meshPoint (k + 1)) / 2
  have hm : m ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1)) := ⟨by dsimp [m]; linarith,
    by dsimp [m]; linarith⟩
  have hEv : Z =ᶠ[nhds m] fun r => c * r + d :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ioo (meshPoint k) (meshPoint (k + 1)), isOpen_Ioo.mem_nhds hm,
        fun r hr => haff r ⟨hr.1.le, hr.2.le⟩⟩
  have hd : HasDerivAt (fun r : ℝ => c * r + d) c m := by
    simpa using ((hasDerivAt_id m).const_mul c).add_const d
  have hdm : deriv Z m = c := (hd.congr_of_eventuallyEq hEv).deriv
  simpa [hdm] using hZ.2.2.2.1 k hk m hm

private lemma control_diff_bounds {t x : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    0 ≤ Z b - Z a ∧ Z b - Z a ≤ (x + t) * (b - a) := by
  let u : ℕ → ℝ := fun k => max a (min b (meshPoint k))
  have hu0 : u 0 = a := by
    dsimp [u]
    rw [meshPoint_zero', min_eq_right (ha.trans hab), max_eq_left ha]
  have huN : u meshN = b := by
    dsimp [u]
    rw [meshPoint_meshN', min_eq_left hb, max_eq_right hab]
  have hstep : ∀ k ∈ Finset.range meshN,
      0 ≤ Z (u (k + 1)) - Z (u k) ∧
        Z (u (k + 1)) - Z (u k) ≤ (x + t) * (u (k + 1) - u k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hpq : meshPoint k < meshPoint (k + 1) := meshPoint_lt' (Nat.lt_succ_self k)
    by_cases hqa : meshPoint (k + 1) ≤ a
    · have huk : u k = a := by
        dsimp [u]
        rw [min_eq_right (hpq.le.trans (hqa.trans hab)), max_eq_left (hpq.le.trans hqa)]
      have huk1 : u (k + 1) = a := by
        dsimp [u]
        rw [min_eq_right (hqa.trans hab), max_eq_left hqa]
      simp [huk, huk1]
    · by_cases hbp : b ≤ meshPoint k
      · have huk : u k = b := by
          dsimp [u]
          rw [min_eq_left hbp, max_eq_right hab]
        have huk1 : u (k + 1) = b := by
          dsimp [u]
          rw [min_eq_left (hbp.trans hpq.le), max_eq_right hab]
        simp [huk, huk1]
      · push_neg at hqa hbp
        have huk_eq : u k = max a (meshPoint k) := by
          dsimp [u]; rw [min_eq_right hbp.le]
        have huk1_eq : u (k + 1) = min b (meshPoint (k + 1)) := by
          dsimp [u]; rw [max_eq_right (le_min hab hqa.le)]
        have huk_mem : u k ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)) := by
          rw [huk_eq]
          exact ⟨le_max_right _ _, max_le hqa.le hpq.le⟩
        have huk1_mem : u (k + 1) ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)) := by
          rw [huk1_eq]
          exact ⟨le_min hbp.le hpq.le, min_le_right _ _⟩
        have hule : u k ≤ u (k + 1) := by
          rw [huk_eq, huk1_eq]
          exact max_le (le_min hab hqa.le) (le_min hbp.le hpq.le)
        rcases hZ.1.2 k hk with ⟨c, d, haff⟩
        rcases affine_slope_bounds hZ hk haff with ⟨hc0, hcy⟩
        rw [haff _ huk1_mem, haff _ huk_mem]
        constructor <;> nlinarith
  have hsumZ : ∑ k ∈ Finset.range meshN, (Z (u (k + 1)) - Z (u k)) = Z b - Z a := by
    rw [Finset.sum_range_sub (fun k => Z (u k)) meshN, huN, hu0]
  have hsumu : ∑ k ∈ Finset.range meshN, (u (k + 1) - u k) = b - a := by
    rw [Finset.sum_range_sub u meshN, huN, hu0]
  constructor
  · rw [← hsumZ]
    exact Finset.sum_nonneg fun k hk => (hstep k hk).1
  · rw [← hsumZ, ← hsumu, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => (hstep k hk).2

/-! ### Predecessor mass helpers -/

private def ratPredMass {n : ℕ} (act : RatAction n)
    (π : PermanentOrder (Option (Fin n))) (i : Option (Fin n)) : ℚ :=
  ∑ j : Option (Fin n), if π.rank j < π.rank i then act.d j else 0

private lemma ratPredMass_cast {n : ℕ} (act : RatAction n)
    (π : PermanentOrder (Option (Fin n))) (i : Option (Fin n)) :
    (ratPredMass act π i : ℝ) = alg1PredMass act.toSelectionAction.d π i := by
  unfold ratPredMass alg1PredMass RatAction.toSelectionAction
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : π.rank j < π.rank i <;> simp [h]

private lemma ratPredMass_nonneg {n : ℕ} (act : RatAction n)
    (π : PermanentOrder (Option (Fin n))) (i : Option (Fin n)) :
    0 ≤ ratPredMass act π i := by
  refine Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact act.d_nonneg j
  · exact le_rfl

private lemma le_ratPredMass {n : ℕ} (act : RatAction n)
    (π : PermanentOrder (Option (Fin n))) {j i : Option (Fin n)}
    (hji : π.rank j < π.rank i) :
    act.d j ≤ ratPredMass act π i := by
  have h := Finset.single_le_sum
    (f := fun k : Option (Fin n) => if π.rank k < π.rank i then act.d k else 0)
    (fun k _ => by dsimp only; split_ifs <;> [exact act.d_nonneg k; exact le_rfl])
    (Finset.mem_univ j)
  simpa [ratPredMass, hji] using h

private lemma ratPredMass_add_le_one {n : ℕ} (act : RatAction n)
    (π : PermanentOrder (Option (Fin n))) (i : Option (Fin n)) :
    ratPredMass act π i + act.d i ≤ 1 := by
  have hle : ∑ j : Option (Fin n),
      ((if π.rank j < π.rank i then act.d j else 0) +
        (if j = i then act.d j else 0)) ≤ ∑ j : Option (Fin n), act.d j := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hji : j = i
    · subst hji; simp
    · by_cases hlt : π.rank j < π.rank i <;> simp [hji, hlt, act.d_nonneg j]
  rw [Finset.sum_add_distrib] at hle
  simpa [ratPredMass, act.d_sum] using hle

private lemma ratPredMass_add_add_le_one {n : ℕ} (act : RatAction n)
    (π : PermanentOrder (Option (Fin n))) {i k : Option (Fin n)}
    (hik : π.rank i < π.rank k) :
    ratPredMass act π i + act.d i + act.d k ≤ 1 := by
  have hne : i ≠ k := fun h => by subst h; exact lt_irrefl _ hik
  have hle : ∑ j : Option (Fin n),
      ((if π.rank j < π.rank i then act.d j else 0) +
        (if j = i then act.d j else 0) +
        (if j = k then act.d j else 0)) ≤ ∑ j : Option (Fin n), act.d j := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hji : j = i
    · subst hji; simp [hne]
    · by_cases hjk : j = k
      · subst hjk; simp [Ne.symm hne, not_lt.mpr hik.le]
      · by_cases hlt : π.rank j < π.rank i <;> simp [hji, hjk, hlt, act.d_nonneg j]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hle
  simpa [ratPredMass, act.d_sum] using hle

/-! ### `insertSortedUnique`, `historyPosCuts`, and `splitBins` -/

private lemma mem_insertSortedUnique (w : ℚ) (l : List ℚ) (x : ℚ) :
    x ∈ insertSortedUnique w l ↔ x ∈ l ∨ (0 < w ∧ x = w) := by
  induction l with
  | nil =>
    simp only [insertSortedUnique, List.not_mem_nil, false_or]
    split_ifs with hw
    · simp [hw]
    · simp [hw]
  | cons u rest ih =>
    simp only [insertSortedUnique]
    split_ifs with h1 h2 h3
    · simp [not_lt.mpr h1]
    · have hw : 0 < w := lt_of_not_ge h1
      simp only [List.mem_cons, hw, true_and]
      tauto
    · have hw : 0 < w := lt_of_not_ge h1
      subst h3
      simp only [List.mem_cons, hw, true_and]
      tauto
    · simp only [List.mem_cons, ih]
      tauto

private lemma insertSortedUnique_pairwise_lt (w : ℚ) {l : List ℚ}
    (hl : l.Pairwise (· < ·)) :
    (insertSortedUnique w l).Pairwise (· < ·) := by
  induction l with
  | nil =>
    simp only [insertSortedUnique]
    split_ifs <;> simp
  | cons u rest ih =>
    rcases List.pairwise_cons.mp hl with ⟨hu, hrest⟩
    simp only [insertSortedUnique]
    split_ifs with h1 h2 h3
    · exact hl
    · refine List.pairwise_cons.mpr ⟨?_, hl⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact h2
      · exact lt_trans h2 (hu y hy')
    · exact hl
    · have huw : u < w := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h3)
      refine List.pairwise_cons.mpr ⟨?_, ih hrest⟩
      intro y hy
      rcases (mem_insertSortedUnique w rest y).mp hy with hy' | ⟨_, rfl⟩
      · exact hu y hy'
      · exact huw

private lemma insertSortedUnique_length_le (w : ℚ) (l : List ℚ) :
    (insertSortedUnique w l).length ≤ l.length + 1 := by
  induction l with
  | nil =>
    simp only [insertSortedUnique]
    split_ifs <;> simp
  | cons u rest ih =>
    simp only [insertSortedUnique]
    split_ifs
    · simp
    · simp
    · simp
    · simp; omega

lemma historyPosCuts_append_singleton {n : ℕ}
    (hist : List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n))
    (p : ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n)
    (i : Option (Fin n)) :
    ClmETrajectory.historyPosCuts (hist ++ [p]) i =
      ClmETrajectory.insertSortedUnique (ClmETrajectory.ratVertexWeight p.1 i)
        (ClmETrajectory.historyPosCuts hist i) := by
  simp [ClmETrajectory.historyPosCuts, List.foldl_append]

lemma mem_historyPosCuts_iff {n : ℕ}
    (hist : List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n))
    (i : Option (Fin n)) (u : ℚ) :
    u ∈ ClmETrajectory.historyPosCuts hist i ↔
      0 < u ∧ ∃ p ∈ hist, ClmETrajectory.ratVertexWeight p.1 i = u := by
  induction hist using List.reverseRecOn with
  | nil => simp [ClmETrajectory.historyPosCuts]
  | append_singleton xs p ih =>
    rw [historyPosCuts_append_singleton, mem_insertSortedUnique, ih]
    constructor
    · rintro (⟨hu, q, hq, hqw⟩ | ⟨hw, rfl⟩)
      · exact ⟨hu, q, List.mem_append_left _ hq, hqw⟩
      · exact ⟨hw, p, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
    · rintro ⟨hu, q, hq, hqw⟩
      rcases List.mem_append.mp hq with hq' | hq'
      · exact Or.inl ⟨hu, q, hq', hqw⟩
      · rw [List.mem_singleton.mp hq'] at hqw
        exact Or.inr ⟨hqw ▸ hu, hqw.symm⟩

lemma historyPosCuts_pos {n : ℕ}
    (hist : List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n))
    (i : Option (Fin n)) :
    ∀ u ∈ ClmETrajectory.historyPosCuts hist i, 0 < u :=
  fun u hu => ((mem_historyPosCuts_iff hist i u).mp hu).1

lemma historyPosCuts_pairwise_lt {n : ℕ}
    (hist : List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n))
    (i : Option (Fin n)) :
    (ClmETrajectory.historyPosCuts hist i).Pairwise (· < ·) := by
  induction hist using List.reverseRecOn with
  | nil => simp [ClmETrajectory.historyPosCuts]
  | append_singleton xs p ih =>
    rw [historyPosCuts_append_singleton]
    exact insertSortedUnique_pairwise_lt _ ih

private lemma historyPosCuts_length_le {n : ℕ}
    (hist : List (RatArrival n × RatAction n)) (i : Option (Fin n)) :
    (historyPosCuts hist i).length ≤ hist.length := by
  induction hist using List.reverseRecOn with
  | nil => simp [historyPosCuts]
  | append_singleton xs p ih =>
    rw [historyPosCuts_append_singleton, List.length_append, List.length_singleton]
    exact (insertSortedUnique_length_le _ _).trans (Nat.add_le_add_right ih 1)

private lemma splitBins_of_nonpos {w : ℚ} (hw : w ≤ 0) (bins : List LevelBin) :
    splitBins w bins = bins := by
  cases bins with
  | nil => simp [splitBins, not_lt.mpr hw]
  | cons b rest => simp [splitBins, hw]

private lemma splitBins_map_upper (w : ℚ) (bins : List LevelBin) :
    (splitBins w bins).map LevelBin.upper =
      insertSortedUnique w (bins.map LevelBin.upper) := by
  induction bins with
  | nil =>
    simp only [splitBins, List.map_nil, insertSortedUnique]
    split_ifs <;> simp
  | cons b rest ih =>
    simp only [splitBins, List.map_cons, insertSortedUnique]
    split_ifs <;> simp [ih]

private lemma mem_splitBins_data {w : ℚ} {bins : List LevelBin} {c : LevelBin}
    (hc : c ∈ splitBins w bins) :
    (c.v = 0 ∧ c.q = 0 ∧ c.X = 0) ∨
      ∃ b ∈ bins, c.v = b.v ∧ c.q = b.q ∧ c.X = b.X := by
  induction bins with
  | nil =>
    simp only [splitBins] at hc
    split_ifs at hc with hw
    · rcases List.mem_singleton.mp hc with rfl
      exact Or.inl ⟨rfl, rfl, rfl⟩
    · simp at hc
  | cons b rest ih =>
    simp only [splitBins] at hc
    split_ifs at hc with h1 h2 h3
    · exact Or.inr ⟨c, hc, rfl, rfl, rfl⟩
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact Or.inr ⟨b, List.mem_cons_self, rfl, rfl, rfl⟩
      · exact Or.inr ⟨c, hc', rfl, rfl, rfl⟩
    · exact Or.inr ⟨c, hc, rfl, rfl, rfl⟩
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact Or.inr ⟨c, List.mem_cons_self, rfl, rfl, rfl⟩
      · rcases ih hc' with h0 | ⟨d, hd, hdv, hdq, hdX⟩
        · exact Or.inl h0
        · exact Or.inr ⟨d, List.mem_cons_of_mem _ hd, hdv, hdq, hdX⟩

private lemma splitBins_v_pairwise (w : ℚ) {bins : List LevelBin}
    (hv : (bins.map LevelBin.v).Pairwise (· ≥ ·))
    (hnn : ∀ b ∈ bins, 0 ≤ b.v) :
    ((splitBins w bins).map LevelBin.v).Pairwise (· ≥ ·) := by
  induction bins with
  | nil =>
    simp only [splitBins]
    split_ifs <;> simp
  | cons b rest ih =>
    have hv' := List.pairwise_cons.mp (by simpa using hv :
      (b.v :: rest.map LevelBin.v).Pairwise (· ≥ ·))
    simp only [splitBins]
    split_ifs with h1 h2 h3
    · exact hv
    · simp only [List.map_cons]
      refine List.pairwise_cons.mpr ⟨?_, hv⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact le_rfl
      · exact hv'.1 y hy'
    · exact hv
    · simp only [List.map_cons]
      refine List.pairwise_cons.mpr ⟨?_, ih hv'.2 (fun c hc => hnn c (List.mem_cons_of_mem _ hc))⟩
      intro y hy
      rcases List.mem_map.mp hy with ⟨c, hc, rfl⟩
      rcases mem_splitBins_data hc with ⟨h0, _, _⟩ | ⟨d, hd, hdv, _, _⟩
      · rw [h0]; exact hnn b List.mem_cons_self
      · rw [hdv]; exact hv'.1 d.v (List.mem_map_of_mem hd)

lemma simUpdateState_bins_map_upper {n : ℕ}
    (st : ClmETrajectory.SimState n) (arr : ClmETrajectory.RatArrival n)
    (act : ClmETrajectory.RatAction n) (J : Option (Option (Fin n))) (i : Option (Fin n)) :
    ((ClmETrajectory.simUpdateState st arr act J).vertex i).bins.map
        ClmETrajectory.LevelBin.upper =
      ClmETrajectory.insertSortedUnique (ClmETrajectory.ratVertexWeight arr i)
        ((st.vertex i).bins.map ClmETrajectory.LevelBin.upper) := by
  simp only [simUpdateState, updateVertexSimState]
  by_cases hd : act.d i ≤ 0
  · simp only [hd, ↓reduceIte]
    exact splitBins_map_upper _ _
  · simp only [hd, ↓reduceIte, List.map_map]
    change (splitBins (ratVertexWeight arr i) (st.vertex i).bins).map LevelBin.upper = _
    exact splitBins_map_upper _ _

/-! ### `lookupBin` and `covOfBins` -/

private noncomputable def covOfBins (bins : List LevelBin) (w : ℝ) : ℚ :=
  if w ≤ 0 then 1
  else match lookupBin w bins with
    | some b => b.v
    | none => 0

private lemma simCoverage_eq_covOfBins {n : ℕ} (st : SimState n) (i : Option (Fin n)) (w : ℝ) :
    simCoverage st i w = covOfBins (st.vertex i).bins w := rfl

private lemma lookupBin_map_same_upper (f : LevelBin → LevelBin)
    (hf : ∀ b, (f b).upper = b.upper) (w : ℝ) (bins : List LevelBin) :
    lookupBin w (bins.map f) = (lookupBin w bins).map f := by
  induction bins with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.map_cons, lookupBin, hf b]
    split_ifs <;> simp [ih]

private lemma lookupBin_splitBins_data (w_i : ℚ) (w : ℝ) (bins : List LevelBin) :
    (match lookupBin w (splitBins w_i bins) with
      | some b => (b.v, b.q, b.X)
      | none => (0, 0, 0)) =
    (match lookupBin w bins with
      | some b => (b.v, b.q, b.X)
      | none => (0, 0, 0)) := by
  induction bins with
  | nil =>
    simp only [splitBins, lookupBin]
    split_ifs with hw
    · simp only [lookupBin]; split_ifs <;> rfl
    · rfl
  | cons b rest ih =>
    simp only [splitBins]
    split_ifs with h1 h2 h3
    · rfl
    · simp only [lookupBin]
      by_cases hwi : w ≤ (w_i : ℝ)
      · have hwb : w ≤ (b.upper : ℝ) := hwi.trans (by exact_mod_cast h2.le)
        simp [hwi, hwb]
      · simp [hwi]
    · rfl
    · simp only [lookupBin]
      split_ifs
      · rfl
      · exact ih

private lemma covOfBins_splitBins (w_i : ℚ) (bins : List LevelBin) (w : ℝ) :
    covOfBins (splitBins w_i bins) w = covOfBins bins w := by
  unfold covOfBins
  split_ifs
  · rfl
  · have h := congrArg Prod.fst (lookupBin_splitBins_data w_i w bins)
    cases h1 : lookupBin w (splitBins w_i bins) <;> cases h2 : lookupBin w bins <;>
      simp_all

private lemma lookupBin_some_le {w : ℝ} {bins : List LevelBin} {b : LevelBin}
    (h : lookupBin w bins = some b) : b ∈ bins ∧ w ≤ (b.upper : ℝ) := by
  induction bins with
  | nil => simp [lookupBin] at h
  | cons c rest ih =>
    simp only [lookupBin] at h
    split_ifs at h with hwc
    · cases h; exact ⟨List.mem_cons_self, hwc⟩
    · rcases ih h with ⟨hb, hwb⟩
      exact ⟨List.mem_cons_of_mem _ hb, hwb⟩

private lemma lookupBin_none_lt {w : ℝ} {bins : List LevelBin}
    (h : lookupBin w bins = none) : ∀ b ∈ bins, (b.upper : ℝ) < w := by
  induction bins with
  | nil => intro _ hb; simp at hb
  | cons c rest ih =>
    simp only [lookupBin] at h
    split_ifs at h with hwc
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact lt_of_not_ge hwc
    · exact ih h b hb'

private lemma lookupBin_some_upper_le_of_mem {w : ℝ} {w_i : ℚ} {bins : List LevelBin}
    {b : LevelBin} (hsort : (bins.map LevelBin.upper).Pairwise (· < ·))
    (hmem : w_i ∈ bins.map LevelBin.upper) (hww : w ≤ (w_i : ℝ))
    (hl : lookupBin w bins = some b) : b.upper ≤ w_i := by
  induction bins with
  | nil => simp at hmem
  | cons c rest ih =>
    have hsort' := List.pairwise_cons.mp (by simpa using hsort :
      (c.upper :: rest.map LevelBin.upper).Pairwise (· < ·))
    simp only [lookupBin] at hl
    rw [List.map_cons] at hmem
    split_ifs at hl with hwc
    · cases hl
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact le_rfl
      · exact (hsort'.1 w_i hmem').le
    · have hne : w_i ≠ c.upper := by
        intro heq
        subst heq
        exact hwc hww
      have hmem' : w_i ∈ rest.map LevelBin.upper := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h hne
        · exact h
      exact ih hsort'.2 hmem' hl

private lemma lookupBin_splitBins_upper_le_iff {w_i : ℚ} {w : ℝ} {bins : List LevelBin}
    {b : LevelBin} (hsort : (bins.map LevelBin.upper).Pairwise (· < ·))
    (hw : 0 < w) (hl : lookupBin w (splitBins w_i bins) = some b) :
    b.upper ≤ w_i ↔ w ≤ (w_i : ℝ) := by
  constructor
  · intro hle
    exact (lookupBin_some_le hl).2.trans (by exact_mod_cast hle)
  · intro hww
    have hwi_pos : 0 < w_i := by
      have : (0 : ℝ) < (w_i : ℝ) := lt_of_lt_of_le hw hww
      exact_mod_cast this
    have hsort_s : ((splitBins w_i bins).map LevelBin.upper).Pairwise (· < ·) := by
      rw [splitBins_map_upper]
      exact insertSortedUnique_pairwise_lt w_i hsort
    have hmem_s : w_i ∈ (splitBins w_i bins).map LevelBin.upper := by
      rw [splitBins_map_upper, mem_insertSortedUnique]
      exact Or.inr ⟨hwi_pos, rfl⟩
    exact lookupBin_some_upper_le_of_mem hsort_s hmem_s hww hl

private lemma lookupBin_splitBins_none_not_le {w_i : ℚ} {w : ℝ} {bins : List LevelBin}
    (hw : 0 < w) (hl : lookupBin w (splitBins w_i bins) = none) :
    ¬ w ≤ (w_i : ℝ) := by
  intro hww
  have hwi_pos : 0 < w_i := by
    have : (0 : ℝ) < (w_i : ℝ) := lt_of_lt_of_le hw hww
    exact_mod_cast this
  have hmem_s : w_i ∈ (splitBins w_i bins).map LevelBin.upper := by
    rw [splitBins_map_upper, mem_insertSortedUnique]
    exact Or.inr ⟨hwi_pos, rfl⟩
  rcases List.mem_map.mp hmem_s with ⟨c, hc, hcu⟩
  have hlt := lookupBin_none_lt hl c hc
  rw [hcu] at hlt
  exact not_lt.mpr hww hlt

/-! ### One-step `simUpdateState` coverage and statistics lemmas -/

lemma simUpdateState_coverage_step {n : ℕ}
    (st : ClmETrajectory.SimState n) (arr : ClmETrajectory.RatArrival n)
    (act : ClmETrajectory.RatAction n) (J : Option (Option (Fin n))) (i : Option (Fin n))
    (hpos : ∀ b ∈ (st.vertex i).bins, 0 < b.upper)
    (hsort : ((st.vertex i).bins.map ClmETrajectory.LevelBin.upper).Pairwise (· < ·))
    (w : ℝ) (hw : 0 < w) :
    let stNext := ClmETrajectory.simUpdateState st arr act J
    let π := ClmETrajectory.restrictOrder st.order
    let v := (ClmETrajectory.simCoverage st i w : ℝ)
    let r := 1 - v
    let t := (act.d i : ℝ)
    let x := alg1PredMass act.toSelectionAction.d π i
    let y := x + t
    let Z := ClmETrajectory.evalRealControl (act.Z i π)
    let σ := relevanceBit arr.toArrival i w
    (act.d i = 0 → (ClmETrajectory.simCoverage stNext i w : ℝ) = v) ∧
    (0 < act.d i →
      ((∃ j, J = some j ∧ π.precedes j i) →
        0 < x → (ClmETrajectory.simCoverage stNext i w : ℝ) = 1 - (y * r - Z r) / x) ∧
      ((∀ j, J = some j → ¬ π.precedes j i) →
        0 < 1 - x ∧
        (ClmETrajectory.simCoverage stNext i w : ℝ) =
          1 - ((1 - y) * r + (1 - σ) * Z r) / (1 - x))) := by
  let _ := hpos
  dsimp only
  set w_i := ratVertexWeight arr i
  set π := restrictOrder st.order
  set split := splitBins w_i (st.vertex i).bins
  have hwnle : ¬ w ≤ 0 := not_le.mpr hw
  have hcov_split : covOfBins split w = simCoverage st i w :=
    covOfBins_splitBins w_i (st.vertex i).bins w
  constructor
  · intro hd0
    have hbins : ((simUpdateState st arr act J).vertex i).bins = split := by
      simp [simUpdateState, updateVertexSimState, hd0, split, w_i]
    rw [simCoverage_eq_covOfBins, hbins, hcov_split]
  · intro hdpos
    have hdnle : ¬ act.d i ≤ 0 := not_le.mpr hdpos
    have hx_cast : (ratPredMass act π i : ℝ) = alg1PredMass act.toSelectionAction.d π i :=
      ratPredMass_cast act π i
    have hZ : IsControl (act.d i : ℝ) (alg1PredMass act.toSelectionAction.d π i)
        (evalRealControl (act.Z i π)) := act.isControl i π hdpos
    have hZ1 : evalRealControl (act.Z i π) 1 = (act.d i : ℝ) := hZ.2.2.1
    have h1mx : 0 < 1 - alg1PredMass act.toSelectionAction.d π i := by
      have hle : (ratPredMass act π i : ℝ) + (act.d i : ℝ) ≤ 1 := by
        exact_mod_cast ratPredMass_add_le_one act π i
      have htpos : (0 : ℝ) < (act.d i : ℝ) := by exact_mod_cast hdpos
      linarith [hx_cast]
    let earlierWon : Bool := match J with
      | none => false
      | some j => decide (π.rank j < π.rank i)
    let upd : LevelBin → LevelBin := fun b =>
      let σq : ℚ := if b.upper ≤ w_i then 1 else 0
      let rq : ℚ := 1 - b.v
      let zr : ℚ := evalRatControl (act.Z i π) rq
      let vNext : ℚ :=
        if earlierWon then
          if ratPredMass act π i = 0 then b.v
          else 1 - ((ratPredMass act π i + act.d i) * rq - zr) / ratPredMass act π i
        else
          1 - ((1 - (ratPredMass act π i + act.d i)) * rq + (1 - σq) * zr) /
            (1 - ratPredMass act π i)
      ⟨b.upper, vNext, min (7 / 2 : ℚ) (b.q + σq * act.d i), b.X + σq * act.d i * (1 - b.X)⟩
    have hbins : ((simUpdateState st arr act J).vertex i).bins = split.map upd := by
      simp only [simUpdateState, updateVertexSimState, hdnle, ↓reduceIte]
      rfl
    have hlookup : lookupBin w ((simUpdateState st arr act J).vertex i).bins =
        (lookupBin w split).map upd := by
      rw [hbins]
      exact lookupBin_map_same_upper upd (fun _ => rfl) w split
    have hrel_eq : ∀ b, lookupBin w split = some b →
        ((if b.upper ≤ w_i then (1 : ℚ) else 0 : ℚ) : ℝ) = relevanceBit arr.toArrival i w := by
      intro b hb
      have hiff := lookupBin_splitBins_upper_le_iff hsort hw hb
      unfold relevanceBit IsRelevantArrival
      rw [← ratVertexWeight_cast arr i]
      by_cases h : b.upper ≤ w_i
      · simp [h, hiff.mp h, w_i]
      · have h' : ¬ w ≤ (w_i : ℝ) := fun hc => h (hiff.mpr hc)
        simp [h, h', w_i]
    constructor
    · rintro ⟨j, rfl, hji⟩ hxpos
      have hew : earlierWon = true := by
        simp [earlierWon, PermanentOrder.precedes] at hji ⊢
        exact hji
      have hxq_ne : ratPredMass act π i ≠ 0 := by
        intro h0
        rw [← hx_cast, h0, Rat.cast_zero] at hxpos
        exact lt_irrefl 0 hxpos
      rw [← hcov_split]
      simp only [simCoverage, covOfBins, hwnle, ↓reduceIte, hlookup]
      cases hls : lookupBin w split with
      | none =>
        simp only [Option.map_none, Rat.cast_zero, sub_zero, mul_one, hZ1]
        have hxne : alg1PredMass act.toSelectionAction.d π i ≠ 0 := hxpos.ne'
        field_simp [hxne]
        ring
      | some b =>
        simp only [Option.map_some, upd, hew, ↓reduceIte, hxq_ne]
        push_cast
        rw [evalRatControl_cast, hx_cast]
        push_cast
        rfl
    · intro hnot
      refine ⟨h1mx, ?_⟩
      have hew : earlierWon = false := by
        cases J with
        | none => rfl
        | some j =>
          have hj : ¬ π.rank j < π.rank i := hnot j rfl
          simp [earlierWon, hj]
      rw [← hcov_split]
      simp only [simCoverage, covOfBins, hwnle, ↓reduceIte, hlookup]
      cases hls : lookupBin w split with
      | none =>
        have hσ0 : relevanceBit arr.toArrival i w = 0 := by
          unfold relevanceBit IsRelevantArrival
          rw [← ratVertexWeight_cast arr i]
          simp [lookupBin_splitBins_none_not_le hw hls, w_i]
        simp only [Option.map_none, Rat.cast_zero, sub_zero, mul_one, hσ0, one_mul, hZ1]
        have hne : 1 - alg1PredMass act.toSelectionAction.d π i ≠ 0 := h1mx.ne'
        field_simp [hne]
        ring
      | some b =>
        have hσ := hrel_eq b hls
        simp only [Option.map_some, upd, hew, Bool.false_eq_true, ↓reduceIte]
        push_cast at hσ ⊢
        rw [evalRatControl_cast, hx_cast, hσ]
        push_cast
        rfl

private lemma simUpdateState_stats_step {n : ℕ}
    (st : SimState n) (arr : RatArrival n) (act : RatAction n)
    (J : Option (Option (Fin n))) (i : Option (Fin n))
    (hsort : ((st.vertex i).bins.map LevelBin.upper).Pairwise (· < ·))
    (hqle : ∀ b ∈ (st.vertex i).bins, b.q ≤ 7 / 2)
    (w : ℝ) (hw : 0 < w) :
    (simExposure (simUpdateState st arr act J) i w : ℝ) =
      exposureUpdate (simExposure st i w : ℝ) (act.d i : ℝ)
        (relevanceBit arr.toArrival i w) ∧
    (simIndepCoverage (simUpdateState st arr act J) i w : ℝ) =
      indepCoverageUpdate (simIndepCoverage st i w : ℝ) (act.d i : ℝ)
        (relevanceBit arr.toArrival i w) := by
  set w_i := ratVertexWeight arr i
  set split := splitBins w_i (st.vertex i).bins
  have hwnle : ¬ w ≤ 0 := not_le.mpr hw
  have hdata := lookupBin_splitBins_data w_i w (st.vertex i).bins
  have hq_split : (match lookupBin w split with | some b => b.q | none => 0) =
      simExposure st i w := by
    simp only [simExposure, hwnle, ↓reduceIte]
    have h := congrArg (fun p => p.2.1) hdata
    change (match lookupBin w split with | some b => (b.v, b.q, b.X) | none => (0, 0, 0)).2.1 = _ at h
    cases h1 : lookupBin w split <;> cases h2 : lookupBin w (st.vertex i).bins <;>
      simp_all
  have hX_split : (match lookupBin w split with | some b => b.X | none => 0) =
      simIndepCoverage st i w := by
    simp only [simIndepCoverage, hwnle, ↓reduceIte]
    have h := congrArg (fun p => p.2.2) hdata
    change (match lookupBin w split with | some b => (b.v, b.q, b.X) | none => (0, 0, 0)).2.2 = _ at h
    cases h1 : lookupBin w split <;> cases h2 : lookupBin w (st.vertex i).bins <;>
      simp_all
  by_cases hd : act.d i ≤ 0
  · have hd0 : act.d i = 0 := le_antisymm hd (act.d_nonneg i)
    have hbins : ((simUpdateState st arr act J).vertex i).bins = split := by
      simp [simUpdateState, updateVertexSimState, hd0, split, w_i]
    have hq_cap : (simExposure st i w : ℝ) ≤ 7 / 2 := by
      simp only [simExposure, hwnle, ↓reduceIte]
      cases hl : lookupBin w (st.vertex i).bins with
      | none => norm_num
      | some b =>
        dsimp only
        have hb : (b.q : ℝ) ≤ ((7 / 2 : ℚ) : ℝ) :=
          Rat.cast_le.mpr (hqle b (lookupBin_some_le hl).1)
        exact hb.trans_eq (by norm_num)
    constructor
    · have hq_eq : simExposure (simUpdateState st arr act J) i w = simExposure st i w := by
        rw [← hq_split]
        simp only [simExposure, hwnle, ↓reduceIte, hbins]
        cases lookupBin w split <;> rfl
      rw [hq_eq, hd0]
      simp [exposureUpdate, exposureCap, hq_cap]
    · have hX_eq : simIndepCoverage (simUpdateState st arr act J) i w =
          simIndepCoverage st i w := by
        rw [← hX_split]
        simp only [simIndepCoverage, hwnle, ↓reduceIte, hbins]
        cases lookupBin w split <;> rfl
      rw [hX_eq, hd0]
      simp [indepCoverageUpdate]
  · set π := restrictOrder st.order
    let earlierWon : Bool := match J with
      | none => false
      | some j => decide (π.rank j < π.rank i)
    let upd : LevelBin → LevelBin := fun b =>
      let σq : ℚ := if b.upper ≤ w_i then 1 else 0
      let rq : ℚ := 1 - b.v
      let zr : ℚ := evalRatControl (act.Z i π) rq
      let vNext : ℚ :=
        if earlierWon then
          if ratPredMass act π i = 0 then b.v
          else 1 - ((ratPredMass act π i + act.d i) * rq - zr) / ratPredMass act π i
        else
          1 - ((1 - (ratPredMass act π i + act.d i)) * rq + (1 - σq) * zr) /
            (1 - ratPredMass act π i)
      ⟨b.upper, vNext, min (7 / 2 : ℚ) (b.q + σq * act.d i), b.X + σq * act.d i * (1 - b.X)⟩
    have hbins : ((simUpdateState st arr act J).vertex i).bins = split.map upd := by
      simp only [simUpdateState, updateVertexSimState, hd, ↓reduceIte]
      rfl
    have hlookup : lookupBin w ((simUpdateState st arr act J).vertex i).bins =
        (lookupBin w split).map upd := by
      rw [hbins]
      exact lookupBin_map_same_upper upd (fun _ => rfl) w split
    rw [← hq_split, ← hX_split]
    simp only [simExposure, simIndepCoverage, hwnle, ↓reduceIte, hlookup]
    cases hls : lookupBin w split with
    | none =>
      have hσ0 : relevanceBit arr.toArrival i w = 0 := by
        unfold relevanceBit IsRelevantArrival
        rw [← ratVertexWeight_cast arr i]
        simp [lookupBin_splitBins_none_not_le hw hls, w_i]
      simp [hσ0, exposureUpdate, exposureCap, indepCoverageUpdate]
      norm_num
    | some b =>
      have hiff := lookupBin_splitBins_upper_le_iff hsort hw hls
      have hσ : ((if b.upper ≤ w_i then (1 : ℚ) else 0 : ℚ) : ℝ) =
          relevanceBit arr.toArrival i w := by
        unfold relevanceBit IsRelevantArrival
        rw [← ratVertexWeight_cast arr i]
        by_cases h : b.upper ≤ w_i
        · simp [h, hiff.mp h, w_i]
        · have h' : ¬ w ≤ (w_i : ℝ) := fun hc => h (hiff.mpr hc)
          simp [h, h', w_i]
      simp only [Option.map_some, upd, exposureUpdate, exposureCap, indepCoverageUpdate]
      push_cast at hσ
      constructor
      · rw [Rat.cast_min]
        push_cast
        rw [hσ]
      · push_cast
        rw [hσ]

private lemma exposure_indepCoverage_append_singleton {n : ℕ}
    (hist : List (Arrival n × SelectionAction n))
    (a : Arrival n) (s : SelectionAction n) (i : Option (Fin n)) (w : ℝ) :
    exposure (hist ++ [(a, s)]) i w =
      exposureUpdate (exposure hist i w) (s.d i) (relevanceBit a i w) ∧
    indepCoverage (hist ++ [(a, s)]) i w =
      indepCoverageUpdate (indepCoverage hist i w) (s.d i) (relevanceBit a i w) := by
  have hdnn : 0 ≤ s.d i := s.d_mem_simplex.1 i
  unfold exposure exposureOfProbs indepCoverage indepCoverageOfProbs relevantSelectionProbs
    exposureUpdate indepCoverageUpdate relevanceBit
  rw [List.filterMap_append]
  by_cases hrel : IsRelevantArrival a i w
  · by_cases hdpos : 0 < s.d i
    · simp only [List.filterMap_cons, List.filterMap_nil, hrel, hdpos, and_self, ↓reduceIte,
        List.sum_append, List.sum_singleton, List.map_append, List.map_singleton,
        List.prod_append, List.prod_singleton, one_mul]
      constructor
      · simp only [min_def]; split_ifs <;> linarith
      · ring
    · have hd0 : s.d i = 0 := le_antisymm (not_lt.mp hdpos) hdnn
      simp [hrel, hd0]
  · simp [hrel]

/-! ### `atomsOfBins`, `quantileInterval`, and `simAtomProb` -/

private lemma atomsAux_map_fst (u t : ℚ) (bins : List LevelBin) :
    (atomsAux u t bins).map Prod.fst = u :: bins.map LevelBin.upper := by
  induction bins generalizing u t with
  | nil => rfl
  | cons b rest ih => simp [atomsAux, ih]

lemma atomsOfBins_map_fst (bins : List ClmETrajectory.LevelBin) :
    (ClmETrajectory.atomsOfBins bins).map Prod.fst =
      0 :: bins.map ClmETrajectory.LevelBin.upper :=
  atomsAux_map_fst 0 1 bins

private lemma atomsAux_snd_sum (u t : ℚ) (bins : List LevelBin) :
    ((atomsAux u t bins).map Prod.snd).sum = t := by
  induction bins generalizing u t with
  | nil => simp [atomsAux]
  | cons b rest ih => simp [atomsAux, ih]

private lemma atomsAux_snd_nonneg (u t : ℚ) (bins : List LevelBin)
    (ht : 0 ≤ t) (hb : ∀ b ∈ bins, 0 ≤ b.v ∧ b.v ≤ t)
    (hv : (bins.map LevelBin.v).Pairwise (· ≥ ·)) :
    ∀ ap ∈ atomsAux u t bins, 0 ≤ ap.2 := by
  induction bins generalizing u t with
  | nil =>
    intro ap hap
    rcases List.mem_singleton.mp hap with rfl
    exact ht
  | cons b rest ih =>
    have hv' := List.pairwise_cons.mp (by simpa using hv :
      (b.v :: rest.map LevelBin.v).Pairwise (· ≥ ·))
    have hb0 := hb b List.mem_cons_self
    intro ap hap
    simp only [atomsAux, List.mem_cons] at hap
    rcases hap with rfl | hap'
    · exact sub_nonneg.mpr hb0.2
    · refine ih b.upper b.v hb0.1 (fun c hc => ?_) hv'.2 ap hap'
      exact ⟨(hb c (List.mem_cons_of_mem _ hc)).1, hv'.1 c.v (List.mem_map_of_mem hc)⟩

private lemma atomsAux_filter_ge_sum (curUpper curTail u : ℚ) (bins : List LevelBin)
    (hsort : (curUpper :: bins.map LevelBin.upper).Pairwise (· < ·)) :
    (((atomsAux curUpper curTail bins).filter fun ap => decide (u ≤ ap.1)).map Prod.snd).sum =
      if u ≤ curUpper then curTail
      else match lookupBin (u : ℝ) bins with
        | some b => b.v
        | none => 0 := by
  induction bins generalizing curUpper curTail with
  | nil =>
    by_cases h : u ≤ curUpper <;> simp [atomsAux, lookupBin, h]
  | cons b rest ih =>
    by_cases h : u ≤ curUpper
    · have hall : ∀ ap ∈ atomsAux curUpper curTail (b :: rest), decide (u ≤ ap.1) = true := by
        intro ap hap
        have hmem : ap.1 ∈ curUpper :: (b :: rest).map LevelBin.upper := by
          rw [← atomsAux_map_fst curUpper curTail (b :: rest)]
          exact List.mem_map_of_mem hap
        have hle : curUpper ≤ ap.1 := by
          rcases List.mem_cons.mp hmem with heq | hmem'
          · exact heq.ge
          · exact ((List.pairwise_cons.mp hsort).1 ap.1 hmem').le
        exact decide_eq_true (h.trans hle)
      rw [List.filter_eq_self.mpr hall, atomsAux_snd_sum, if_pos h]
    · have hsort' : (b.upper :: rest.map LevelBin.upper).Pairwise (· < ·) :=
        (List.pairwise_cons.mp hsort).2
      simp only [atomsAux, List.filter_cons, h, decide_false, Bool.false_eq_true, ↓reduceIte,
        lookupBin]
      rw [ih b.upper b.v hsort']
      by_cases hub : u ≤ b.upper
      · have hubR : (u : ℝ) ≤ (b.upper : ℝ) := by exact_mod_cast hub
        simp [hub, hubR]
      · have hubR : ¬ (u : ℝ) ≤ (b.upper : ℝ) := by exact_mod_cast hub
        simp [hub, hubR]

private lemma zero_cons_pairwise_lt {bins : List LevelBin}
    (hpos : ∀ b ∈ bins, 0 < b.upper)
    (hsort : (bins.map LevelBin.upper).Pairwise (· < ·)) :
    ((0 : ℚ) :: bins.map LevelBin.upper).Pairwise (· < ·) := by
  refine List.pairwise_cons.mpr ⟨?_, hsort⟩
  intro u hu
  rcases List.mem_map.mp hu with ⟨b, hb, rfl⟩
  exact hpos b hb

private def nextUpper (val : ℚ) : List ℚ → Option ℚ
  | [] => none
  | u :: rest => if val < u then some u else nextUpper val rest

private lemma nextUpper_some_spec {val u : ℚ} {l : List ℚ}
    (h : nextUpper val l = some u) : u ∈ l ∧ val < u := by
  induction l with
  | nil => simp [nextUpper] at h
  | cons x rest ih =>
    simp only [nextUpper] at h
    split_ifs at h with hlt
    · cases h; exact ⟨List.mem_cons_self, hlt⟩
    · rcases ih h with ⟨hu, hvu⟩
      exact ⟨List.mem_cons_of_mem _ hu, hvu⟩

private lemma quantileIntervalAux_atomsAux_eq (curUpper curTail val : ℚ) (bins : List LevelBin)
    (hsort : (curUpper :: bins.map LevelBin.upper).Pairwise (· < ·))
    (hval : val ∈ curUpper :: bins.map LevelBin.upper) :
    (quantileIntervalAux (1 - curTail) val (atomsAux curUpper curTail bins)).1 =
      (if val = curUpper then 1 - curTail
       else 1 - match lookupBin (val : ℝ) bins with | some b => b.v | none => 0) ∧
    (quantileIntervalAux (1 - curTail) val (atomsAux curUpper curTail bins)).2 =
      match nextUpper val (bins.map LevelBin.upper) with
      | none => 1
      | some u => 1 - match lookupBin (u : ℝ) bins with | some b => b.v | none => 0 := by
  induction bins generalizing curUpper curTail with
  | nil =>
    rcases List.mem_singleton.mp hval with rfl
    simp [atomsAux, quantileIntervalAux, nextUpper]
  | cons b rest ih =>
    rcases List.pairwise_cons.mp hsort with ⟨hcu, hbrest⟩
    have hcb : curUpper < b.upper := hcu b.upper (by simp)
    simp only [atomsAux, quantileIntervalAux]
    by_cases hvc : val = curUpper
    · subst hvc
      constructor
      · simp
      · simp only [↓reduceIte, List.map_cons, nextUpper, hcb, lookupBin, le_refl]
        ring
    · simp only [hvc, ↓reduceIte]
      have hacc : 1 - curTail + (curTail - b.v) = 1 - b.v := by ring
      rw [hacc]
      have hbrest' : (b.upper :: rest.map LevelBin.upper).Pairwise (· < ·) := by
        simpa only [List.map_cons] using hbrest
      have hval' : val ∈ b.upper :: rest.map LevelBin.upper := by
        rcases List.mem_cons.mp hval with h | h
        · exact absurd h hvc
        · simpa only [List.map_cons] using h
      rcases ih b.upper b.v hbrest' hval' with ⟨ih1, ih2⟩
      have hbv : b.upper ≤ val := by
        rcases List.mem_cons.mp hval' with rfl | hmem
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hbrest').1 val hmem).le
      constructor
      · rw [ih1]
        by_cases hvb : val = b.upper
        · subst hvb; simp [lookupBin]
        · have hlt : b.upper < val := lt_of_le_of_ne hbv (Ne.symm hvb)
          have hnle : ¬ (val : ℝ) ≤ (b.upper : ℝ) := by exact_mod_cast not_le.mpr hlt
          simp [hvb, lookupBin, hnle]
      · rw [ih2]
        simp only [List.map_cons, nextUpper, not_lt.mpr hbv, ↓reduceIte]
        cases hnu : nextUpper val (rest.map LevelBin.upper) with
        | none => rfl
        | some u =>
          have hvu : val < u := (nextUpper_some_spec hnu).2
          have hbu : b.upper < u := lt_of_le_of_lt hbv hvu
          have hnle : ¬ (u : ℝ) ≤ (b.upper : ℝ) := by exact_mod_cast not_le.mpr hbu
          simp [lookupBin, hnle]

private lemma quantileInterval_eq_covOfBins {bins : List LevelBin}
    (hpos : ∀ b ∈ bins, 0 < b.upper)
    (hsort : (bins.map LevelBin.upper).Pairwise (· < ·))
    {val : ℚ} (hval : val ∈ (0 : ℚ) :: bins.map LevelBin.upper) :
    (quantileInterval bins val).1 = 1 - covOfBins bins (val : ℝ) ∧
    (quantileInterval bins val).2 =
      match nextUpper val (bins.map LevelBin.upper) with
      | none => 1
      | some u => 1 - covOfBins bins (u : ℝ) := by
  have h := quantileIntervalAux_atomsAux_eq 0 1 val bins (zero_cons_pairwise_lt hpos hsort) hval
  simp only [sub_self] at h
  change (quantileInterval bins val).1 = _ ∧ (quantileInterval bins val).2 = _ at h
  constructor
  · rw [h.1]
    by_cases hv0 : val = 0
    · subst hv0; simp [covOfBins]
    · have hvp : 0 < val := by
        rcases List.mem_cons.mp hval with heq | hmem
        · exact absurd heq hv0
        · rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩
          exact hpos b hb
      have hnle : ¬ (val : ℝ) ≤ 0 := by exact_mod_cast not_le.mpr hvp
      simp [hv0, covOfBins, hnle]
  · rw [h.2]
    cases hnu : nextUpper val (bins.map LevelBin.upper) with
    | none => rfl
    | some u =>
      have humem : u ∈ bins.map LevelBin.upper := (nextUpper_some_spec hnu).1
      rcases List.mem_map.mp humem with ⟨b, hb, hbu⟩
      have hup : 0 < u := hbu ▸ hpos b hb
      have hnle : ¬ (u : ℝ) ≤ 0 := by exact_mod_cast not_le.mpr hup
      simp [covOfBins, hnle]

private lemma quantileIntervalAux_atomsAux_splitBins {w_i : ℚ} (hw : 0 < w_i)
    (curUpper curTail acc val : ℚ) (bins : List LevelBin)
    (hsort : (curUpper :: bins.map LevelBin.upper).Pairwise (· < ·))
    (hval : val ∈ curUpper :: bins.map LevelBin.upper) :
    quantileIntervalAux acc val (atomsAux curUpper curTail (splitBins w_i bins)) =
      quantileIntervalAux acc val (atomsAux curUpper curTail bins) := by
  induction bins generalizing curUpper curTail acc with
  | nil =>
    rcases List.mem_singleton.mp hval with rfl
    simp [splitBins, hw, atomsAux, quantileIntervalAux]
  | cons b rest ih =>
    have hwnle : ¬ w_i ≤ 0 := not_le.mpr hw
    have hbrest : (b.upper :: rest.map LevelBin.upper).Pairwise (· < ·) :=
      (List.pairwise_cons.mp hsort).2
    simp only [splitBins, hwnle, ↓reduceIte]
    split_ifs with hlt heq
    · simp only [atomsAux, quantileIntervalAux]
      by_cases hvc : val = curUpper
      · simp [hvc]
      · have hval' : val ∈ b.upper :: rest.map LevelBin.upper := by
          rcases List.mem_cons.mp hval with h | h
          · exact absurd h hvc
          · simpa using h
        have hbv : b.upper ≤ val := by
          rcases List.mem_cons.mp hval' with rfl | hmem
          · exact le_rfl
          · exact ((List.pairwise_cons.mp hbrest).1 val hmem).le
        have hvw : val ≠ w_i := (lt_of_lt_of_le hlt hbv).ne'
        simp [hvc, hvw]
    · rfl
    · simp only [atomsAux, quantileIntervalAux]
      by_cases hvc : val = curUpper
      · simp [hvc]
      · have hval' : val ∈ b.upper :: rest.map LevelBin.upper := by
          rcases List.mem_cons.mp hval with h | h
          · exact absurd h hvc
          · simpa using h
        simp only [hvc, ↓reduceIte]
        exact ih b.upper b.v _ hbrest hval'

private lemma quantileInterval_splitBins (w_i : ℚ) {bins : List LevelBin}
    (hpos : ∀ b ∈ bins, 0 < b.upper)
    (hsort : (bins.map LevelBin.upper).Pairwise (· < ·))
    {val : ℚ} (hval : val ∈ (0 : ℚ) :: bins.map LevelBin.upper) :
    quantileInterval (splitBins w_i bins) val = quantileInterval bins val := by
  by_cases hw : 0 < w_i
  · exact quantileIntervalAux_atomsAux_splitBins hw 0 1 0 val bins
      (zero_cons_pairwise_lt hpos hsort) hval
  · rw [splitBins_of_nonpos (not_lt.mp hw)]

private lemma quantileIntervalAux_bounds_and_mem (acc val : ℚ) (atoms : List (ℚ × ℚ))
    (hnn : ∀ ap ∈ atoms, 0 ≤ ap.2) (hval : val ∈ atoms.map Prod.fst) :
    acc ≤ (quantileIntervalAux acc val atoms).1 ∧
    (quantileIntervalAux acc val atoms).1 ≤ (quantileIntervalAux acc val atoms).2 ∧
    (quantileIntervalAux acc val atoms).2 ≤ acc + (atoms.map Prod.snd).sum ∧
    (val, (quantileIntervalAux acc val atoms).2 - (quantileIntervalAux acc val atoms).1) ∈
      atoms := by
  induction atoms generalizing acc with
  | nil => simp at hval
  | cons ap rest ih =>
    rcases ap with ⟨u, p⟩
    have hp : 0 ≤ p := hnn (u, p) List.mem_cons_self
    have hnn' : ∀ q ∈ rest, 0 ≤ q.2 := fun q hq => hnn q (List.mem_cons_of_mem _ hq)
    simp only [quantileIntervalAux]
    by_cases hvu : val = u
    · subst hvu
      have hsum_nn : 0 ≤ (rest.map Prod.snd).sum := by
        refine List.sum_nonneg fun x hx => ?_
        rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
        exact hnn' q hq
      simp only [↓reduceIte, List.map_cons, List.sum_cons, add_sub_cancel_left]
      exact ⟨le_rfl, by linarith, by linarith, List.mem_cons_self⟩
    · simp only [hvu, ↓reduceIte]
      have hval' : val ∈ rest.map Prod.fst := by
        rw [List.map_cons] at hval
        rcases List.mem_cons.mp hval with h | h
        · exact absurd h hvu
        · exact h
      rcases ih (acc + p) hnn' hval' with ⟨h1, h2, h3, h4⟩
      simp only [List.map_cons, List.sum_cons]
      exact ⟨by linarith, h2, by linarith, List.mem_cons_of_mem _ h4⟩

private lemma quantileIntervalAux_snd_mono (acc u v : ℚ) (atoms : List (ℚ × ℚ))
    (hsort : (atoms.map Prod.fst).Pairwise (· < ·))
    (hnn : ∀ ap ∈ atoms, 0 ≤ ap.2)
    (hu : u ∈ atoms.map Prod.fst) (hv : v ∈ atoms.map Prod.fst) (huv : u ≤ v) :
    (quantileIntervalAux acc u atoms).2 ≤ (quantileIntervalAux acc v atoms).2 := by
  induction atoms generalizing acc with
  | nil => simp at hu
  | cons ap rest ih =>
    rcases ap with ⟨x, p⟩
    have hsort' := List.pairwise_cons.mp (by simpa using hsort :
      (x :: rest.map Prod.fst).Pairwise (· < ·))
    have hnn' : ∀ q ∈ rest, 0 ≤ q.2 := fun q hq => hnn q (List.mem_cons_of_mem _ hq)
    simp only [quantileIntervalAux]
    by_cases hux : u = x
    · subst hux
      simp only [↓reduceIte]
      by_cases hvx : v = u
      · simp [hvx]
      · simp only [hvx, ↓reduceIte]
        have hv' : v ∈ rest.map Prod.fst := by
          rw [List.map_cons] at hv
          rcases List.mem_cons.mp hv with h | h
          · exact absurd h hvx
          · exact h
        rcases quantileIntervalAux_bounds_and_mem (acc + p) v rest hnn' hv' with ⟨h1, h2, _, _⟩
        exact h1.trans h2
    · have hu' : u ∈ rest.map Prod.fst := by
        rw [List.map_cons] at hu
        rcases List.mem_cons.mp hu with h | h
        · exact absurd h hux
        · exact h
      have hxu : x < u := hsort'.1 u hu'
      have hvx : v ≠ x := (lt_of_lt_of_le hxu huv).ne'
      have hv' : v ∈ rest.map Prod.fst := by
        rw [List.map_cons] at hv
        rcases List.mem_cons.mp hv with h | h
        · exact absurd h hvx
        · exact h
      simp only [hux, hvx, ↓reduceIte]
      exact ih (acc + p) hsort'.2 hnn' hu' hv'

private lemma quantileIntervalAux_diff_eq_filter_sum (acc val : ℚ) (atoms : List (ℚ × ℚ))
    (hnodup : (atoms.map Prod.fst).Nodup) (hval : val ∈ atoms.map Prod.fst)
    (P : ℚ × ℚ → Bool) (hP : ∀ ap, P ap = true ↔ ap.1 = val) :
    (quantileIntervalAux acc val atoms).2 - (quantileIntervalAux acc val atoms).1 =
      ((atoms.filter P).map Prod.snd).sum := by
  induction atoms generalizing acc with
  | nil => simp at hval
  | cons ap rest ih =>
    rcases ap with ⟨x, p⟩
    have hnd := List.nodup_cons.mp (by simpa using hnodup : (x :: rest.map Prod.fst).Nodup)
    simp only [quantileIntervalAux, List.filter_cons]
    by_cases hvx : val = x
    · subst hvx
      have hPx : P (val, p) = true := (hP (val, p)).mpr rfl
      have hrest : rest.filter P = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq hPq
        exact hnd.1 ((hP q).mp hPq ▸ List.mem_map_of_mem hq)
      simp [hPx, hrest]
    · have hPx : P (x, p) = false := by
        rw [Bool.eq_false_iff]
        intro h
        exact hvx ((hP (x, p)).mp h).symm
      have hval' : val ∈ rest.map Prod.fst := by
        rw [List.map_cons] at hval
        rcases List.mem_cons.mp hval with h | h
        · exact absurd h hvx
        · exact h
      simp only [hvx, ↓reduceIte, hPx, Bool.false_eq_true]
      exact ih (acc + p) hnd.2 hval'

lemma quantileInterval_eq_simCoverage {n : ℕ}
    (st : ClmETrajectory.SimState n) (i : Option (Fin n))
    (hpos : ∀ b ∈ (st.vertex i).bins, 0 < b.upper)
    (hsort : ((st.vertex i).bins.map ClmETrajectory.LevelBin.upper).Pairwise (· < ·))
    {val : ℚ} (hval : val ∈ (0 : ℚ) :: (st.vertex i).bins.map ClmETrajectory.LevelBin.upper) :
    (ClmETrajectory.quantileInterval (st.vertex i).bins val).1 =
        1 - ClmETrajectory.simCoverage st i (val : ℝ) ∧
      (ClmETrajectory.quantileInterval (st.vertex i).bins val).2 -
          (ClmETrajectory.quantileInterval (st.vertex i).bins val).1 =
        ClmETrajectory.simAtomProb st i (val : ℝ) := by
  refine ⟨(quantileInterval_eq_covOfBins hpos hsort hval).1, ?_⟩
  have hnd : ((atomsOfBins (st.vertex i).bins).map Prod.fst).Nodup := by
    rw [atomsOfBins_map_fst]
    exact (zero_cons_pairwise_lt hpos hsort).nodup
  have hmem : val ∈ (atomsOfBins (st.vertex i).bins).map Prod.fst := by
    rwa [atomsOfBins_map_fst]
  unfold simAtomProb quantileInterval
  refine quantileIntervalAux_diff_eq_filter_sum 0 val (atomsOfBins (st.vertex i).bins)
    hnd hmem _ fun ap => ?_
  simp [Rat.cast_inj]

lemma simAtomProb_eq_zero_of_not_mem {n : ℕ}
    (st : ClmETrajectory.SimState n) (i : Option (Fin n)) {u : ℝ}
    (hu : ∀ q ∈ (0 : ℚ) :: (st.vertex i).bins.map ClmETrajectory.LevelBin.upper, (q : ℝ) ≠ u) :
    ClmETrajectory.simAtomProb st i u = 0 := by
  unfold simAtomProb
  have hnil : ∀ (P : ℚ × ℚ → Bool),
      (∀ ap, P ap = true → (ap.1 : ℝ) = u) →
      (atomsOfBins (st.vertex i).bins).filter P = [] := by
    intro P hP
    rw [List.filter_eq_nil_iff]
    intro ap hap hdec
    have hmem : ap.1 ∈ (0 : ℚ) :: (st.vertex i).bins.map LevelBin.upper := by
      rw [← atomsOfBins_map_fst]
      exact List.mem_map_of_mem hap
    exact hu ap.1 hmem (hP ap hdec)
  rw [hnil _ (fun ap h => by simpa using h)]
  simp

/-! ### `simEntryProb`, `bernoulliOfReal`, and `simSampleWinner` support -/

private lemma simEntryProb_eq_of_pos {n : ℕ} (st : SimState n) (act : RatAction n)
    (i : Option (Fin n)) (hd : 0 < act.d i)
    (hab : (quantileInterval (st.vertex i).bins (st.vertex i).value).1 <
      (quantileInterval (st.vertex i).bins (st.vertex i).value).2) :
    (simEntryProb st act i : ℝ) =
      let π := restrictOrder st.order
      let ab := quantileInterval (st.vertex i).bins (st.vertex i).value
      let y := alg1PredMass act.toSelectionAction.d π i + (act.d i : ℝ)
      (evalRealControl (act.Z i π) (ab.2 : ℝ) - evalRealControl (act.Z i π) (ab.1 : ℝ)) /
        (y * ((ab.2 : ℝ) - (ab.1 : ℝ))) := by
  have hdnle : ¬ act.d i ≤ 0 := not_le.mpr hd
  have habnle : ¬ (quantileInterval (st.vertex i).bins (st.vertex i).value).2 -
      (quantileInterval (st.vertex i).bins (st.vertex i).value).1 ≤ 0 :=
    not_le.mpr (sub_pos.mpr hab)
  dsimp only [simEntryProb]
  rw [if_neg hdnle, if_neg habnle]
  push_cast
  rw [evalRatControl_cast, evalRatControl_cast]
  have hx := ratPredMass_cast act (restrictOrder st.order) i
  unfold ratPredMass at hx
  push_cast at hx
  rw [hx]

private lemma simEntryProb_bounds {n : ℕ} (st : SimState n) (act : RatAction n)
    (i : Option (Fin n))
    (ha : 0 ≤ (quantileInterval (st.vertex i).bins (st.vertex i).value).1)
    (hab : (quantileInterval (st.vertex i).bins (st.vertex i).value).1 <
      (quantileInterval (st.vertex i).bins (st.vertex i).value).2)
    (hb : (quantileInterval (st.vertex i).bins (st.vertex i).value).2 ≤ 1) :
    0 ≤ simEntryProb st act i ∧ simEntryProb st act i ≤ 1 := by
  by_cases hd : act.d i ≤ 0
  · simp [simEntryProb, hd]
  · have hdpos : 0 < act.d i := lt_of_not_ge hd
    set π := restrictOrder st.order
    set ab := quantileInterval (st.vertex i).bins (st.vertex i).value
    have hZ : IsControl (act.d i : ℝ) (alg1PredMass act.toSelectionAction.d π i)
        (evalRealControl (act.Z i π)) := act.isControl i π hdpos
    have hdiff := control_diff_bounds hZ
      (show (0 : ℝ) ≤ (ab.1 : ℝ) by exact_mod_cast ha)
      (show (ab.1 : ℝ) ≤ (ab.2 : ℝ) by exact_mod_cast hab.le)
      (show (ab.2 : ℝ) ≤ 1 by exact_mod_cast hb)
    have hxnn : 0 ≤ alg1PredMass act.toSelectionAction.d π i := by
      rw [← ratPredMass_cast]; exact_mod_cast ratPredMass_nonneg act π i
    have htpos : (0 : ℝ) < (act.d i : ℝ) := by exact_mod_cast hdpos
    have hba : (0 : ℝ) < (ab.2 : ℝ) - (ab.1 : ℝ) := by exact_mod_cast sub_pos.mpr hab
    have hden : 0 < (alg1PredMass act.toSelectionAction.d π i + (act.d i : ℝ)) *
        ((ab.2 : ℝ) - (ab.1 : ℝ)) := mul_pos (by linarith) hba
    have heq := simEntryProb_eq_of_pos st act i hdpos hab
    constructor
    · have : (0 : ℝ) ≤ (simEntryProb st act i : ℝ) := by
        rw [heq]; exact div_nonneg hdiff.1 hden.le
      exact_mod_cast this
    · have : (simEntryProb st act i : ℝ) ≤ 1 := by
        rw [heq, div_le_one hden]; exact hdiff.2
      exact_mod_cast this

private lemma pos_of_true_mem_bernoulliOfReal {p : ℝ}
    (h : true ∈ (bernoulliOfReal p).support) : 0 < p := by
  rw [PMF.mem_support_iff, bernoulliOfReal, PMF.bernoulli_apply] at h
  simp only [cond_true, ne_eq, ENNReal.coe_eq_zero] at h
  have hpos : 0 < max 0 (min 1 p) := by
    refine lt_of_le_of_ne (le_max_left _ _) ?_
    intro h0
    exact h (Subtype.ext h0.symm)
  rcases lt_max_iff.mp hpos with h0 | h1
  · exact absurd h0 (lt_irrefl 0)
  · exact (lt_min_iff.mp h1).2

private lemma lt_one_of_false_mem_bernoulliOfReal {p : ℝ}
    (h : false ∈ (bernoulliOfReal p).support) : p < 1 := by
  rw [PMF.mem_support_iff, bernoulliOfReal, PMF.bernoulli_apply] at h
  simp only [cond_false, ne_eq, ENNReal.coe_eq_zero, tsub_eq_zero_iff_le, not_le] at h
  have hlt : max 0 (min 1 p) < 1 := h
  have hmin : min 1 p < 1 := (max_lt_iff.mp hlt).2
  rcases min_lt_iff.mp hmin with h1 | hp
  · exact absurd h1 (lt_irrefl 1)
  · exact hp

private lemma scan_foldl_support_none {V : Type*} (coin : V → PMF Bool) (l : List V)
    (h : none ∈ (l.foldl (fun m_cur i =>
      m_cur.bind fun cur => (coin i).map fun b => if b then some i else cur)
      (PMF.pure none)).support) :
    ∀ k ∈ l, false ∈ (coin k).support := by
  induction l using List.reverseRecOn with
  | nil => intro _ hk; simp at hk
  | append_singleton xs a ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, PMF.mem_support_bind_iff] at h
    rcases h with ⟨cur, hcur, hmap⟩
    rw [PMF.mem_support_map_iff] at hmap
    rcases hmap with ⟨b, hb, heq⟩
    cases b with
    | true => simp at heq
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at heq
      subst heq
      intro k hk
      rcases List.mem_append.mp hk with hk' | hk'
      · exact ih hcur k hk'
      · rcases List.mem_singleton.mp hk' with rfl; exact hb

private lemma scan_foldl_support_some {V : Type*} [Fintype V]
    (π : PermanentOrder V) (coin : V → PMF Bool) (l : List V)
    (hl : l.Pairwise (fun a b => π.rank a < π.rank b)) {j : V}
    (h : some j ∈ (l.foldl (fun m_cur i =>
      m_cur.bind fun cur => (coin i).map fun b => if b then some i else cur)
      (PMF.pure none)).support) :
    j ∈ l ∧ true ∈ (coin j).support ∧
      ∀ k ∈ l, π.rank j < π.rank k → false ∈ (coin k).support := by
  induction l using List.reverseRecOn with
  | nil =>
    simp [PMF.mem_support_pure_iff] at h
  | append_singleton xs a ih =>
    rcases List.pairwise_append.mp hl with ⟨hxs, _, hxa⟩
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, PMF.mem_support_bind_iff] at h
    rcases h with ⟨cur, hcur, hmap⟩
    rw [PMF.mem_support_map_iff] at hmap
    rcases hmap with ⟨b, hb, heq⟩
    cases b with
    | true =>
      simp only [↓reduceIte, Option.some.injEq] at heq
      subst heq
      refine ⟨List.mem_append_right _ (List.mem_singleton_self _), hb, fun k hk hjk => ?_⟩
      rcases List.mem_append.mp hk with hk' | hk'
      · exact absurd (hxa k hk' a (List.mem_singleton_self _)) (not_lt.mpr hjk.le)
      · rcases List.mem_singleton.mp hk' with rfl
        exact absurd hjk (lt_irrefl _)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at heq
      subst heq
      rcases ih hxs hcur with ⟨hj, htrue, hafter⟩
      refine ⟨List.mem_append_left _ hj, htrue, fun k hk hjk => ?_⟩
      rcases List.mem_append.mp hk with hk' | hk'
      · exact hafter k hk' hjk
      · rcases List.mem_singleton.mp hk' with rfl; exact hb

private lemma mem_scanOrder {V : Type*} [Fintype V] (π : PermanentOrder V) (v : V) :
    v ∈ π.scanOrder :=
  List.mem_ofFn.mpr ⟨π.rank v, π.rank.symm_apply_apply v⟩

private lemma scanOrder_pairwise {V : Type*} [Fintype V] (π : PermanentOrder V) :
    π.scanOrder.Pairwise (fun a b => π.rank a < π.rank b) :=
  List.pairwise_ofFn.mpr fun _ _ h => by simpa using h

private lemma simSampleWinner_support_some {n : ℕ} (st : SimState n) (act : RatAction n)
    {j : Option (Fin n)} (h : some j ∈ (simSampleWinner st act).support) :
    0 < simEntryProb st act j ∧ 0 < act.d j ∧
      ∀ k : Option (Fin n), (restrictOrder st.order).rank j < (restrictOrder st.order).rank k →
        simEntryProb st act k < 1 := by
  have hs := scan_foldl_support_some (restrictOrder st.order) (simEntryCoin st act)
    (restrictOrder st.order).scanOrder (scanOrder_pairwise _) h
  have hpos : 0 < simEntryProb st act j := by
    have : (0 : ℝ) < (simEntryProb st act j : ℝ) := pos_of_true_mem_bernoulliOfReal hs.2.1
    exact_mod_cast this
  have hdpos : 0 < act.d j := by
    by_contra hle
    simp [simEntryProb, not_lt.mp hle] at hpos
  refine ⟨hpos, hdpos, fun k hjk => ?_⟩
  have hf := hs.2.2 k (mem_scanOrder _ k) hjk
  have : (simEntryProb st act k : ℝ) < 1 := lt_one_of_false_mem_bernoulliOfReal hf
  exact_mod_cast this

private lemma simSampleWinner_none_not_mem {n : ℕ} (st : SimState n) (act : RatAction n)
    (hab : ∀ i : Option (Fin n),
      0 ≤ (quantileInterval (st.vertex i).bins (st.vertex i).value).1 ∧
      (quantileInterval (st.vertex i).bins (st.vertex i).value).1 <
        (quantileInterval (st.vertex i).bins (st.vertex i).value).2 ∧
      (quantileInterval (st.vertex i).bins (st.vertex i).value).2 ≤ 1) :
    none ∉ (simSampleWinner st act).support := by
  intro hnone
  set π := restrictOrder st.order
  have hall := scan_foldl_support_none (simEntryCoin st act) π.scanOrder hnone
  let S : Finset (Option (Fin n)) := Finset.univ.filter fun j => 0 < act.d j
  have hS : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : ∀ j : Option (Fin n), act.d j = 0 := by
      intro j
      have : j ∉ S := by simp [hemp]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
      exact le_antisymm this (act.d_nonneg j)
    have := act.d_sum
    simp [hzero] at this
  rcases Finset.exists_min_image S (fun j => π.rank j) hS with ⟨j₀, hj₀S, hmin⟩
  have hdj₀ : 0 < act.d j₀ := (Finset.mem_filter.mp hj₀S).2
  have hx0 : alg1PredMass act.toSelectionAction.d π j₀ = 0 := by
    rw [← ratPredMass_cast]
    have hq0 : ratPredMass act π j₀ = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hlt
      · have hjnot : j ∉ S := fun hjS => not_lt.mpr (hmin j hjS) hlt
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjnot
        exact le_antisymm hjnot (act.d_nonneg j)
      · rfl
    simp [hq0]
  have hZ : IsControl (act.d j₀ : ℝ) 0 (evalRealControl (act.Z j₀ π)) := by
    have hZ0 : IsControl (act.d j₀ : ℝ) (alg1PredMass act.toSelectionAction.d π j₀)
        (evalRealControl (act.Z j₀ π)) := act.isControl j₀ π hdj₀
    rwa [hx0] at hZ0
  have hZlin : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      evalRealControl (act.Z j₀ π) r = (act.d j₀ : ℝ) * r := by
    intro r hr0 hr1
    have hlo := hZ.2.2.2.2 r ⟨hr0, hr1⟩
    have hhi := (control_diff_bounds hZ le_rfl hr0 hr1).2
    rw [hZ.2.1, sub_zero, zero_add, sub_zero] at hhi
    linarith
  rcases hab j₀ with ⟨ha0, hlt, hb1⟩
  have heq := simEntryProb_eq_of_pos st act j₀ hdj₀ hlt
  set ab := quantileInterval (st.vertex j₀).bins (st.vertex j₀).value
  have hZa := hZlin (ab.1 : ℝ) (by exact_mod_cast ha0) (by exact_mod_cast hlt.le.trans hb1)
  have hZb := hZlin (ab.2 : ℝ) (by exact_mod_cast ha0.trans hlt.le) (by exact_mod_cast hb1)
  have htpos : (0 : ℝ) < (act.d j₀ : ℝ) := by exact_mod_cast hdj₀
  have hba : (0 : ℝ) < (ab.2 : ℝ) - (ab.1 : ℝ) := by exact_mod_cast sub_pos.mpr hlt
  have hprob1 : (simEntryProb st act j₀ : ℝ) = 1 := by
    rw [heq]
    dsimp only
    rw [hx0, zero_add, hZa, hZb, ← mul_sub, div_self (mul_pos htpos hba).ne']
  have hprob_lt : (simEntryProb st act j₀ : ℝ) < 1 :=
    lt_one_of_false_mem_bernoulliOfReal (hall j₀ (mem_scanOrder π j₀))
  linarith

/-! ### Unified uncovered-mass update for `Option ℚ` endpoints -/

private noncomputable def uncovOpt (bins : List LevelBin) : Option ℚ → ℝ
  | none => 1
  | some u => 1 - (covOfBins bins (u : ℝ) : ℝ)

private def sigmaOpt (w_i : ℚ) : Option ℚ → ℝ
  | none => 0
  | some u => if u ≤ w_i then 1 else 0

private lemma uncovOpt_splitBins (w_i : ℚ) (bins : List LevelBin) (o : Option ℚ) :
    uncovOpt (splitBins w_i bins) o = uncovOpt bins o := by
  cases o with
  | none => rfl
  | some u => simp [uncovOpt, covOfBins_splitBins]

private lemma quantileInterval_cast_eq_uncovOpt {bins : List LevelBin}
    (hpos : ∀ b ∈ bins, 0 < b.upper)
    (hsort : (bins.map LevelBin.upper).Pairwise (· < ·))
    {val : ℚ} (hval : val ∈ (0 : ℚ) :: bins.map LevelBin.upper) :
    ((quantileInterval bins val).1 : ℝ) = uncovOpt bins (some val) ∧
    ((quantileInterval bins val).2 : ℝ) =
      uncovOpt bins (nextUpper val (bins.map LevelBin.upper)) := by
  rcases quantileInterval_eq_covOfBins hpos hsort hval with ⟨h1, h2⟩
  constructor
  · rw [h1]; simp [uncovOpt]
  · rw [h2]; cases nextUpper val (bins.map LevelBin.upper) <;> simp [uncovOpt]

private lemma uncovOpt_step {n : ℕ}
    (st : SimState n) (arr : RatArrival n) (act : RatAction n)
    (J : Option (Option (Fin n))) (i : Option (Fin n))
    (hpos : ∀ b ∈ (st.vertex i).bins, 0 < b.upper)
    (hsort : ((st.vertex i).bins.map LevelBin.upper).Pairwise (· < ·))
    (hdpos : 0 < act.d i) (o : Option ℚ) (ho : ∀ u ∈ o, 0 ≤ u) :
    let stNext := simUpdateState st arr act J
    let π := restrictOrder st.order
    let r := uncovOpt (st.vertex i).bins o
    let t := (act.d i : ℝ)
    let x := alg1PredMass act.toSelectionAction.d π i
    let y := x + t
    let Z := evalRealControl (act.Z i π)
    let σ := sigmaOpt (ratVertexWeight arr i) o
    ((∃ j, J = some j ∧ π.precedes j i) → 0 < x →
      uncovOpt (stNext.vertex i).bins o = (y * r - Z r) / x) ∧
    ((∀ j, J = some j → ¬ π.precedes j i) →
      0 < 1 - x ∧
      uncovOpt (stNext.vertex i).bins o = ((1 - y) * r + (1 - σ) * Z r) / (1 - x)) := by
  dsimp only
  set π := restrictOrder st.order
  have hZ : IsControl (act.d i : ℝ) (alg1PredMass act.toSelectionAction.d π i)
      (evalRealControl (act.Z i π)) := act.isControl i π hdpos
  have h1mx : 0 < 1 - alg1PredMass act.toSelectionAction.d π i := by
    have hle : (ratPredMass act π i : ℝ) + (act.d i : ℝ) ≤ 1 := by
      exact_mod_cast ratPredMass_add_le_one act π i
    have htpos : (0 : ℝ) < (act.d i : ℝ) := by exact_mod_cast hdpos
    linarith [ratPredMass_cast act π i]
  cases o with
  | none =>
    simp only [uncovOpt, sigmaOpt, mul_one, sub_zero, one_mul, hZ.2.2.1]
    constructor
    · intro _ hxpos
      have hxne : alg1PredMass act.toSelectionAction.d π i ≠ 0 := hxpos.ne'
      field_simp [hxne]; ring
    · intro _
      refine ⟨h1mx, ?_⟩
      have hne : 1 - alg1PredMass act.toSelectionAction.d π i ≠ 0 := h1mx.ne'
      field_simp [hne]; ring
  | some u =>
    have hu0 : 0 ≤ u := ho u rfl
    rcases eq_or_lt_of_le hu0 with rfl | hupos
    · simp only [uncovOpt, Rat.cast_zero, covOfBins, le_refl, ↓reduceIte, Rat.cast_one,
        sub_self, mul_zero, hZ.2.1, zero_div, add_zero]
      exact ⟨fun _ _ => trivial, fun _ => ⟨h1mx, trivial⟩⟩
    · have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hupos
      have hstep := (simUpdateState_coverage_step st arr act J i hpos hsort (u : ℝ) huR).2 hdpos
      have hσ : relevanceBit arr.toArrival i (u : ℝ) = sigmaOpt (ratVertexWeight arr i) (some u) := by
        unfold relevanceBit IsRelevantArrival sigmaOpt
        rw [← ratVertexWeight_cast arr i]
        by_cases h : u ≤ ratVertexWeight arr i
        · have hR : (u : ℝ) ≤ (ratVertexWeight arr i : ℝ) := by exact_mod_cast h
          simp [h, hR]
        · have hR : ¬ (u : ℝ) ≤ (ratVertexWeight arr i : ℝ) := by exact_mod_cast h
          simp [h, hR]
      simp only [uncovOpt, ← simCoverage_eq_covOfBins]
      constructor
      · intro hex hxpos
        rw [hstep.1 hex hxpos]; ring
      · intro hnot
        refine ⟨h1mx, ?_⟩
        rw [(hstep.2 hnot).2, hσ]; ring

/-! ### Inductive trajectory invariant -/

private structure StateInv (n : ℕ) (history : List (RatArrival n × RatAction n))
    (st : SimState n) : Prop where
  map_upper : ∀ i, (st.vertex i).bins.map LevelBin.upper = historyPosCuts history i
  bins_bounds : ∀ i, ∀ b ∈ (st.vertex i).bins,
    0 ≤ b.v ∧ b.v ≤ 1 ∧ 0 ≤ b.q ∧ b.q ≤ 7 / 2 ∧ 0 ≤ b.X ∧ b.X ≤ 1
  v_anti : ∀ i, ((st.vertex i).bins.map LevelBin.v).Pairwise (· ≥ ·)
  val_mem : ∀ i, (st.vertex i).value ∈ (0 : ℚ) :: (st.vertex i).bins.map LevelBin.upper
  ab_lt : ∀ i,
    (quantileInterval (st.vertex i).bins (st.vertex i).value).1 <
      (quantileInterval (st.vertex i).bins (st.vertex i).value).2
  stats_eq : ∀ i (w : ℝ), 0 < w →
    (simExposure st i w : ℝ) = exposure (toRealHistory history) i w ∧
    (simIndepCoverage st i w : ℝ) = indepCoverage (toRealHistory history) i w

private lemma StateInv.bins_pos {n : ℕ} {hist : List (RatArrival n × RatAction n)}
    {st : SimState n} (h : StateInv n hist st) (i : Option (Fin n)) :
    ∀ b ∈ (st.vertex i).bins, 0 < b.upper := by
  intro b hb
  apply historyPosCuts_pos hist i b.upper
  rw [← h.map_upper i]
  exact List.mem_map_of_mem hb

private lemma StateInv.bins_sort {n : ℕ} {hist : List (RatArrival n × RatAction n)}
    {st : SimState n} (h : StateInv n hist st) (i : Option (Fin n)) :
    ((st.vertex i).bins.map LevelBin.upper).Pairwise (· < ·) := by
  rw [h.map_upper i]
  exact historyPosCuts_pairwise_lt hist i

private lemma StateInv.atoms_nonneg {n : ℕ} {hist : List (RatArrival n × RatAction n)}
    {st : SimState n} (h : StateInv n hist st) (i : Option (Fin n)) :
    ∀ ap ∈ atomsOfBins (st.vertex i).bins, 0 ≤ ap.2 :=
  atomsAux_snd_nonneg 0 1 (st.vertex i).bins zero_le_one
    (fun b hb => ⟨(h.bins_bounds i b hb).1, (h.bins_bounds i b hb).2.1⟩) (h.v_anti i)

private lemma StateInv.ab_bounds {n : ℕ} {hist : List (RatArrival n × RatAction n)}
    {st : SimState n} (h : StateInv n hist st) (i : Option (Fin n)) :
    let ab := quantileInterval (st.vertex i).bins (st.vertex i).value
    0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1 ∧
      ((st.vertex i).value, ab.2 - ab.1) ∈ atomsOfBins (st.vertex i).bins := by
  have hmem : (st.vertex i).value ∈ (atomsOfBins (st.vertex i).bins).map Prod.fst := by
    rw [atomsOfBins_map_fst]; exact h.val_mem i
  rcases quantileIntervalAux_bounds_and_mem 0 (st.vertex i).value
      (atomsOfBins (st.vertex i).bins) (h.atoms_nonneg i) hmem with ⟨h1, _, h3, h4⟩
  rw [atomsOfBins, atomsAux_snd_sum, zero_add] at h3
  exact ⟨h1, h.ab_lt i, h3, h4⟩

private lemma simRun_append_singleton (n : ℕ)
    (hist : List (RatArrival n × RatAction n)) (p : RatArrival n × RatAction n) :
    simRun n (hist ++ [p]) = (simRun n hist).bind fun st => simStep st p.1 p.2 := by
  simp [simRun, List.foldl_append]

private lemma stateInv_of_mem_simRun (n : ℕ)
    (history : List (RatArrival n × RatAction n)) :
    ∀ st ∈ (simRun n history).support, StateInv n history st := by
  induction history using List.reverseRecOn with
  | nil =>
    intro st hst
    simp only [simRun, List.foldl_nil, simInit, PMF.mem_support_map_iff] at hst
    rcases hst with ⟨π, _, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; rfl
    · intro i b hb; simp [simInitOfOrder] at hb
    · intro i; simp [simInitOfOrder]
    · intro i; simp [simInitOfOrder]
    · intro i; simp [simInitOfOrder, quantileInterval, atomsOfBins, atomsAux, quantileIntervalAux]
    · intro i w hw
      have hwnle : ¬ w ≤ 0 := not_le.mpr hw
      simp [simInitOfOrder, simExposure, simIndepCoverage, lookupBin, hwnle, toRealHistory,
        exposure, exposureOfProbs, exposureCap, indepCoverage, indepCoverageOfProbs,
        relevantSelectionProbs]
      norm_num
  | append_singleton hist p ih =>
    rcases p with ⟨arr, act⟩
    intro stNext hstNext
    rw [simRun_append_singleton, PMF.mem_support_bind_iff] at hstNext
    rcases hstNext with ⟨st, hst, hstep⟩
    rw [simStep, PMF.mem_support_map_iff] at hstep
    rcases hstep with ⟨J, hJ, rfl⟩
    have hinv : StateInv n hist st := ih st hst
    have hJne : J ≠ none := by
      intro h0
      subst h0
      exact simSampleWinner_none_not_mem st act
        (fun i => ⟨(hinv.ab_bounds i).1, (hinv.ab_bounds i).2.1, (hinv.ab_bounds i).2.2.1⟩) hJ
    obtain ⟨j, rfl⟩ : ∃ j, J = some j := Option.ne_none_iff_exists'.mp hJne
    rcases simSampleWinner_support_some st act hJ with ⟨hprobj_pos, hdj_pos, hafter⟩
    set π := restrictOrder st.order
    set stNext := simUpdateState st arr act (some j)
    have hmap_upper : ∀ i, (stNext.vertex i).bins.map LevelBin.upper =
        historyPosCuts (hist ++ [(arr, act)]) i := by
      intro i
      rw [simUpdateState_bins_map_upper, hinv.map_upper i, historyPosCuts_append_singleton]
    have hsplit_bounds : ∀ i, ∀ b ∈ splitBins (ratVertexWeight arr i) (st.vertex i).bins,
        0 ≤ b.v ∧ b.v ≤ 1 ∧ 0 ≤ b.q ∧ b.q ≤ 7 / 2 ∧ 0 ≤ b.X ∧ b.X ≤ 1 := by
      intro i b hb
      rcases mem_splitBins_data hb with ⟨hv, hq, hX⟩ | ⟨c, hc, hv, hq, hX⟩
      · rw [hv, hq, hX]; norm_num
      · rw [hv, hq, hX]; exact hinv.bins_bounds i c hc
    have hsplit_v_anti : ∀ i,
        ((splitBins (ratVertexWeight arr i) (st.vertex i).bins).map LevelBin.v).Pairwise (· ≥ ·) :=
      fun i => splitBins_v_pairwise _ (hinv.v_anti i) (fun b hb => (hinv.bins_bounds i b hb).1)
    have hsplit_pos : ∀ i, ∀ b ∈ splitBins (ratVertexWeight arr i) (st.vertex i).bins,
        0 < b.upper := by
      intro i b hb
      have hmem : b.upper ∈ historyPosCuts (hist ++ [(arr, act)]) i := by
        rw [historyPosCuts_append_singleton, ← hinv.map_upper i, ← splitBins_map_upper]
        exact List.mem_map_of_mem hb
      exact historyPosCuts_pos _ i _ hmem
    have hsplit_sort : ∀ i,
        ((splitBins (ratVertexWeight arr i) (st.vertex i).bins).map LevelBin.upper).Pairwise
          (· < ·) := by
      intro i
      rw [splitBins_map_upper]
      exact insertSortedUnique_pairwise_lt _ (hinv.bins_sort i)
    have hval_mem : ∀ i,
        (stNext.vertex i).value ∈ (0 : ℚ) :: (stNext.vertex i).bins.map LevelBin.upper := by
      intro i
      rw [simUpdateState_bins_map_upper]
      have hval_in : (st.vertex i).value ∈
          (0 : ℚ) :: insertSortedUnique (ratVertexWeight arr i)
            ((st.vertex i).bins.map LevelBin.upper) := by
        rcases List.mem_cons.mp (hinv.val_mem i) with h0 | hm
        · exact List.mem_cons.mpr (Or.inl h0)
        · exact List.mem_cons_of_mem _ ((mem_insertSortedUnique _ _ _).mpr (Or.inl hm))
      have hwi_in : ratVertexWeight arr i ∈
          (0 : ℚ) :: insertSortedUnique (ratVertexWeight arr i)
            ((st.vertex i).bins.map LevelBin.upper) := by
        rcases eq_or_lt_of_le (ratVertexWeight_nonneg arr i) with h0 | hp
        · exact List.mem_cons.mpr (Or.inl h0.symm)
        · exact List.mem_cons_of_mem _ ((mem_insertSortedUnique _ _ _).mpr (Or.inr ⟨hp, rfl⟩))
      simp only [stNext, simUpdateState, updateVertexSimState]
      split_ifs
      · rcases max_choice (st.vertex i).value (ratVertexWeight arr i) with h | h
        · rwa [h]
        · rwa [h]
      · exact hval_in
    refine ⟨hmap_upper, ?_, ?_, hval_mem, ?_, ?_⟩
    · -- bins_bounds
      intro i
      set w_i := ratVertexWeight arr i
      set split := splitBins w_i (st.vertex i).bins
      by_cases hd : act.d i ≤ 0
      · have hbins : (stNext.vertex i).bins = split := by
          simp [stNext, simUpdateState, updateVertexSimState, hd, split, w_i]
        rw [hbins]; exact hsplit_bounds i
      · have hdpos : 0 < act.d i := lt_of_not_ge hd
        have hxnn : 0 ≤ ratPredMass act π i := ratPredMass_nonneg act π i
        have hyle : ratPredMass act π i + act.d i ≤ 1 := ratPredMass_add_le_one act π i
        have htle : act.d i ≤ 1 := by linarith
        have hx_cast := ratPredMass_cast act π i
        have hZ : IsControl (act.d i : ℝ) (alg1PredMass act.toSelectionAction.d π i)
            (evalRealControl (act.Z i π)) := act.isControl i π hdpos
        intro b' hb'
        simp only [stNext, simUpdateState, updateVertexSimState, hd, ↓reduceIte,
          List.mem_map] at hb'
        rcases hb' with ⟨b, hb, rfl⟩
        rcases hsplit_bounds i b hb with ⟨hv0, hv1, hq0, hq1, hX0, hX1⟩
        set σq : ℚ := if b.upper ≤ w_i then 1 else 0
        have hσ0 : 0 ≤ σq := by dsimp [σq]; split_ifs <;> norm_num
        have hσ1 : σq ≤ 1 := by dsimp [σq]; split_ifs <;> norm_num
        have hσt0 : 0 ≤ σq * act.d i := mul_nonneg hσ0 hdpos.le
        have hσt1 : σq * act.d i ≤ 1 := by
          calc σq * act.d i ≤ 1 * 1 := mul_le_mul hσ1 htle hdpos.le zero_le_one
            _ = 1 := one_mul 1
        have hr0 : (0 : ℝ) ≤ 1 - (b.v : ℝ) := by
          linarith [show (b.v : ℝ) ≤ 1 by exact_mod_cast hv1]
        have hr1 : 1 - (b.v : ℝ) ≤ 1 := by
          linarith [show (0 : ℝ) ≤ (b.v : ℝ) by exact_mod_cast hv0]
        have hd_0r := control_diff_bounds hZ le_rfl hr0 hr1
        have hd_r1 := control_diff_bounds hZ hr0 hr1 le_rfl
        rw [hZ.2.1, sub_zero, sub_zero] at hd_0r
        rw [hZ.2.2.1] at hd_r1
        have hv_bounds :
            0 ≤ (if decide (π.rank j < π.rank i) = true then
                  if ratPredMass act π i = 0 then b.v
                  else 1 - ((ratPredMass act π i + act.d i) * (1 - b.v) -
                    evalRatControl (act.Z i π) (1 - b.v)) / ratPredMass act π i
                else
                  1 - ((1 - (ratPredMass act π i + act.d i)) * (1 - b.v) +
                    (1 - σq) * evalRatControl (act.Z i π) (1 - b.v)) /
                    (1 - ratPredMass act π i)) ∧
            (if decide (π.rank j < π.rank i) = true then
                  if ratPredMass act π i = 0 then b.v
                  else 1 - ((ratPredMass act π i + act.d i) * (1 - b.v) -
                    evalRatControl (act.Z i π) (1 - b.v)) / ratPredMass act π i
                else
                  1 - ((1 - (ratPredMass act π i + act.d i)) * (1 - b.v) +
                    (1 - σq) * evalRatControl (act.Z i π) (1 - b.v)) /
                    (1 - ratPredMass act π i)) ≤ 1 := by
          by_cases hew : decide (π.rank j < π.rank i) = true
          · simp only [hew, ↓reduceIte]
            by_cases hx0 : ratPredMass act π i = 0
            · simp only [hx0, ↓reduceIte]; exact ⟨hv0, hv1⟩
            · simp only [hx0, ↓reduceIte]
              have hxq_pos : 0 < ratPredMass act π i := lt_of_le_of_ne hxnn (Ne.symm hx0)
              have hnum_nn : (0 : ℝ) ≤
                  (((ratPredMass act π i + act.d i) * (1 - b.v) -
                    evalRatControl (act.Z i π) (1 - b.v) : ℚ) : ℝ) := by
                simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_one, hx_cast,
                  evalRatControl_cast]
                linarith only [hd_0r.2]
              have hnum_le :
                  (((ratPredMass act π i + act.d i) * (1 - b.v) -
                    evalRatControl (act.Z i π) (1 - b.v) : ℚ) : ℝ) ≤
                    (ratPredMass act π i : ℝ) := by
                simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_one, hx_cast,
                  evalRatControl_cast]
                linarith only [hd_r1.2]
              have hnum_nn_q : 0 ≤ (ratPredMass act π i + act.d i) * (1 - b.v) -
                  evalRatControl (act.Z i π) (1 - b.v) := by exact_mod_cast hnum_nn
              have hnum_le_q : (ratPredMass act π i + act.d i) * (1 - b.v) -
                  evalRatControl (act.Z i π) (1 - b.v) ≤ ratPredMass act π i := by
                exact_mod_cast hnum_le
              exact ⟨sub_nonneg.mpr ((div_le_one hxq_pos).mpr hnum_le_q),
                sub_le_self 1 (div_nonneg hnum_nn_q hxq_pos.le)⟩
          · rw [if_neg hew]
            have h1mx_q : 0 < 1 - ratPredMass act π i := by linarith only [hyle, hdpos]
            have hyleR : alg1PredMass act.toSelectionAction.d π i + (act.d i : ℝ) ≤ 1 := by
              rw [← hx_cast]; exact_mod_cast hyle
            have hσ0R : (0 : ℝ) ≤ (σq : ℝ) := by exact_mod_cast hσ0
            have hσ1R : (σq : ℝ) ≤ 1 := by exact_mod_cast hσ1
            have hnum_nn : (0 : ℝ) ≤
                (((1 - (ratPredMass act π i + act.d i)) * (1 - b.v) +
                  (1 - σq) * evalRatControl (act.Z i π) (1 - b.v) : ℚ) : ℝ) := by
              simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, hx_cast,
                evalRatControl_cast]
              exact add_nonneg (mul_nonneg (sub_nonneg.mpr hyleR) hr0)
                (mul_nonneg (sub_nonneg.mpr hσ1R) hd_0r.1)
            have hnum_le :
                (((1 - (ratPredMass act π i + act.d i)) * (1 - b.v) +
                  (1 - σq) * evalRatControl (act.Z i π) (1 - b.v) : ℚ) : ℝ) ≤
                  ((1 - ratPredMass act π i : ℚ) : ℝ) := by
              simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, hx_cast,
                evalRatControl_cast]
              have h1 : (1 - (alg1PredMass act.toSelectionAction.d π i + (act.d i : ℝ))) *
                  (1 - (b.v : ℝ)) ≤
                  (1 - (alg1PredMass act.toSelectionAction.d π i + (act.d i : ℝ))) * 1 :=
                mul_le_mul_of_nonneg_left hr1 (sub_nonneg.mpr hyleR)
              have h2 : (1 - (σq : ℝ)) * evalRealControl (act.Z i π) (1 - (b.v : ℝ)) ≤
                  1 * (act.d i : ℝ) :=
                mul_le_mul (by linarith only [hσ0R]) (by linarith only [hd_r1.1])
                  hd_0r.1 zero_le_one
              linarith only [h1, h2]
            have hnum_nn_q : 0 ≤ (1 - (ratPredMass act π i + act.d i)) * (1 - b.v) +
                (1 - σq) * evalRatControl (act.Z i π) (1 - b.v) := by exact_mod_cast hnum_nn
            have hnum_le_q : (1 - (ratPredMass act π i + act.d i)) * (1 - b.v) +
                (1 - σq) * evalRatControl (act.Z i π) (1 - b.v) ≤ 1 - ratPredMass act π i := by
              exact_mod_cast hnum_le
            exact ⟨sub_nonneg.mpr ((div_le_one h1mx_q).mpr hnum_le_q),
              sub_le_self 1 (div_nonneg hnum_nn_q h1mx_q.le)⟩
        refine ⟨hv_bounds.1, hv_bounds.2, ?_, min_le_left _ _, ?_, ?_⟩
        · change 0 ≤ min (7 / 2 : ℚ) (b.q + σq * act.d i)
          exact le_min (by norm_num) (add_nonneg hq0 hσt0)
        · change 0 ≤ b.X + σq * act.d i * (1 - b.X)
          exact add_nonneg hX0 (mul_nonneg hσt0 (sub_nonneg.mpr hX1))
        · change b.X + σq * act.d i * (1 - b.X) ≤ 1
          have : 0 ≤ (1 - σq * act.d i) * (1 - b.X) :=
            mul_nonneg (sub_nonneg.mpr hσt1) (sub_nonneg.mpr hX1)
          linarith only [this]
    · -- v_anti
      intro i
      set w_i := ratVertexWeight arr i
      set split := splitBins w_i (st.vertex i).bins
      by_cases hd : act.d i ≤ 0
      · have hbins : (stNext.vertex i).bins = split := by
          simp [stNext, simUpdateState, updateVertexSimState, hd, split, w_i]
        rw [hbins]; exact hsplit_v_anti i
      · have hdpos : 0 < act.d i := lt_of_not_ge hd
        have hxnn : 0 ≤ ratPredMass act π i := ratPredMass_nonneg act π i
        have hyle : ratPredMass act π i + act.d i ≤ 1 := ratPredMass_add_le_one act π i
        have hx_cast := ratPredMass_cast act π i
        have hZ : IsControl (act.d i : ℝ) (alg1PredMass act.toSelectionAction.d π i)
            (evalRealControl (act.Z i π)) := act.isControl i π hdpos
        have hpw_u : split.Pairwise (fun b1 b2 => b1.upper < b2.upper) :=
          List.pairwise_map.mp (hsplit_sort i)
        have hpw_v : split.Pairwise (fun b1 b2 => b1.v ≥ b2.v) :=
          List.pairwise_map.mp (hsplit_v_anti i)
        have hpw : split.Pairwise (fun b1 b2 => b1.upper < b2.upper ∧ b2.v ≤ b1.v) :=
          hpw_u.and hpw_v
        simp only [stNext, simUpdateState, updateVertexSimState, hd, ↓reduceIte,
          List.map_map, List.pairwise_map]
        refine hpw.imp_of_mem fun {b1 b2} hb1 hb2 ⟨hu12, hv12⟩ => ?_
        rcases hsplit_bounds i b1 hb1 with ⟨hv10, hv11, _⟩
        rcases hsplit_bounds i b2 hb2 with ⟨hv20, hv21, _⟩
        have hr10 : (0 : ℝ) ≤ ((1 - b1.v : ℚ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hv11
        have hr12 : ((1 - b1.v : ℚ) : ℝ) ≤ ((1 - b2.v : ℚ) : ℝ) := by
          exact_mod_cast sub_le_sub_left hv12 1
        have hr21 : ((1 - b2.v : ℚ) : ℝ) ≤ 1 := by
          push_cast; linarith [show (0 : ℝ) ≤ (b2.v : ℝ) by exact_mod_cast hv20]
        have hd12 := control_diff_bounds hZ hr10 hr12 hr21
        have hd01 := (control_diff_bounds hZ le_rfl hr10 (hr12.trans hr21)).1
        rw [hZ.2.1, sub_zero] at hd01
        dsimp only [Function.comp_apply, ge_iff_le]
        change (if decide (π.rank j < π.rank i) = true then
            if ratPredMass act π i = 0 then b2.v
            else 1 - ((ratPredMass act π i + act.d i) * (1 - b2.v) -
              evalRatControl (act.Z i π) (1 - b2.v)) / ratPredMass act π i
          else
            1 - ((1 - (ratPredMass act π i + act.d i)) * (1 - b2.v) +
              (1 - if b2.upper ≤ w_i then (1 : ℚ) else 0) *
                evalRatControl (act.Z i π) (1 - b2.v)) / (1 - ratPredMass act π i)) ≤
          (if decide (π.rank j < π.rank i) = true then
            if ratPredMass act π i = 0 then b1.v
            else 1 - ((ratPredMass act π i + act.d i) * (1 - b1.v) -
              evalRatControl (act.Z i π) (1 - b1.v)) / ratPredMass act π i
          else
            1 - ((1 - (ratPredMass act π i + act.d i)) * (1 - b1.v) +
              (1 - if b1.upper ≤ w_i then (1 : ℚ) else 0) *
                evalRatControl (act.Z i π) (1 - b1.v)) / (1 - ratPredMass act π i))
        by_cases hew : decide (π.rank j < π.rank i) = true
        · simp only [hew, ↓reduceIte]
          by_cases hx0 : ratPredMass act π i = 0
          · simp only [hx0, ↓reduceIte]; exact hv12
          · simp only [hx0, ↓reduceIte]
            have hxq_pos : 0 < ratPredMass act π i := lt_of_le_of_ne hxnn (Ne.symm hx0)
            refine sub_le_sub_left (div_le_div_of_nonneg_right ?_ hxq_pos.le) 1
            have hR : (((ratPredMass act π i + act.d i) * (1 - b1.v) -
                evalRatControl (act.Z i π) (1 - b1.v) : ℚ) : ℝ) ≤
                (((ratPredMass act π i + act.d i) * (1 - b2.v) -
                evalRatControl (act.Z i π) (1 - b2.v) : ℚ) : ℝ) := by
              simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_one, hx_cast,
                evalRatControl_cast]
              simp only [Rat.cast_sub, Rat.cast_one] at hd12
              linarith only [hd12.2]
            exact_mod_cast hR
        · rw [if_neg hew, if_neg hew]
          have h1mx_q : 0 < 1 - ratPredMass act π i := by linarith only [hyle, hdpos]
          refine sub_le_sub_left (div_le_div_of_nonneg_right ?_ h1mx_q.le) 1
          set σ1 : ℚ := if b1.upper ≤ w_i then 1 else 0
          set σ2 : ℚ := if b2.upper ≤ w_i then 1 else 0
          have hσ_le : σ2 ≤ σ1 := by
            dsimp [σ1, σ2]
            by_cases h2 : b2.upper ≤ w_i
            · simp [h2, hu12.le.trans h2]
            · simp only [h2, ↓reduceIte]; split_ifs <;> norm_num
          have hσ1_le : σ1 ≤ 1 := by dsimp [σ1]; split_ifs <;> norm_num
          have hσ_leR : (σ2 : ℝ) ≤ (σ1 : ℝ) := by exact_mod_cast hσ_le
          have hσ1_leR : (σ1 : ℝ) ≤ 1 := by exact_mod_cast hσ1_le
          have hyleR : alg1PredMass act.toSelectionAction.d π i + (act.d i : ℝ) ≤ 1 := by
            rw [← hx_cast]; exact_mod_cast hyle
          have hR : (((1 - (ratPredMass act π i + act.d i)) * (1 - b1.v) +
              (1 - σ1) * evalRatControl (act.Z i π) (1 - b1.v) : ℚ) : ℝ) ≤
              (((1 - (ratPredMass act π i + act.d i)) * (1 - b2.v) +
              (1 - σ2) * evalRatControl (act.Z i π) (1 - b2.v) : ℚ) : ℝ) := by
            simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, hx_cast,
              evalRatControl_cast]
            simp only [Rat.cast_sub, Rat.cast_one] at hr12 hd12 hd01
            exact add_le_add
              (mul_le_mul_of_nonneg_left hr12 (sub_nonneg.mpr hyleR))
              (mul_le_mul (sub_le_sub_left hσ_leR 1) (sub_nonneg.mp hd12.1)
                hd01 (by linarith only [hσ_leR, hσ1_leR]))
          exact_mod_cast hR
    · -- ab_lt
      intro i
      set w_i := ratVertexWeight arr i
      set bins := (st.vertex i).bins
      set split := splitBins w_i bins
      set val := (st.vertex i).value
      set valNext := (stNext.vertex i).value
      set ab := quantileInterval bins val
      rcases hinv.ab_bounds i with ⟨ha0, hab_lt, hb1, _⟩
      have hqi_split_val : quantileInterval split val = ab :=
        quantileInterval_splitBins w_i (hinv.bins_pos i) (hinv.bins_sort i) (hinv.val_mem i)
      by_cases hd : act.d i ≤ 0
      · have hji : j ≠ i := fun h => by subst h; exact not_lt.mpr hd hdj_pos
        have hbins : (stNext.vertex i).bins = split := by
          simp [stNext, simUpdateState, updateVertexSimState, hd, split, w_i, bins]
        have hval : valNext = val := by
          simp [valNext, stNext, simUpdateState, updateVertexSimState, hji, val]
        rw [hbins, hval, hqi_split_val]
        exact hab_lt
      · have hdpos : 0 < act.d i := lt_of_not_ge hd
        have hnext_upper : (stNext.vertex i).bins.map LevelBin.upper =
            split.map LevelBin.upper := by
          rw [simUpdateState_bins_map_upper, splitBins_map_upper]
        have hnext_pos : ∀ b ∈ (stNext.vertex i).bins, 0 < b.upper := by
          intro b hb
          apply historyPosCuts_pos (hist ++ [(arr, act)]) i b.upper
          rw [← hmap_upper i]
          exact List.mem_map_of_mem hb
        have hnext_sort : ((stNext.vertex i).bins.map LevelBin.upper).Pairwise (· < ·) := by
          rw [hnext_upper]; exact hsplit_sort i
        have hvalNext_split : valNext ∈ (0 : ℚ) :: split.map LevelBin.upper := by
          rw [← hnext_upper]; exact hval_mem i
        set o2 := nextUpper valNext (split.map LevelBin.upper)
        have hvalNext_nn : 0 ≤ valNext := by
          rcases List.mem_cons.mp hvalNext_split with h0 | hm
          · exact h0.ge
          · rcases List.mem_map.mp hm with ⟨b, hb, hbu⟩
            exact (hbu ▸ hsplit_pos i b hb).le
        have ho1 : ∀ u ∈ (some valNext : Option ℚ), 0 ≤ u := by
          intro u hu; cases hu; exact hvalNext_nn
        have ho2 : ∀ u ∈ o2, 0 ≤ u := by
          intro u hu
          exact hvalNext_nn.trans (nextUpper_some_spec hu).2.le
        have hqi_next_cov := quantileInterval_cast_eq_uncovOpt hnext_pos hnext_sort (hval_mem i)
        have hqi_split_cov := quantileInterval_cast_eq_uncovOpt (hsplit_pos i) (hsplit_sort i)
          hvalNext_split
        have hab'_1 : ((quantileInterval (stNext.vertex i).bins valNext).1 : ℝ) =
            uncovOpt (stNext.vertex i).bins (some valNext) := hqi_next_cov.1
        have hab'_2 : ((quantileInterval (stNext.vertex i).bins valNext).2 : ℝ) =
            uncovOpt (stNext.vertex i).bins o2 := by
          have h := hqi_next_cov.2
          rw [hnext_upper] at h
          exact h
        have hcd_1 : uncovOpt bins (some valNext) =
            ((quantileInterval split valNext).1 : ℝ) := by
          rw [← uncovOpt_splitBins w_i bins]
          exact hqi_split_cov.1.symm
        have hcd_2 : uncovOpt bins o2 =
            ((quantileInterval split valNext).2 : ℝ) := by
          rw [← uncovOpt_splitBins w_i bins]
          exact hqi_split_cov.2.symm
        have hs1 := uncovOpt_step st arr act (some j) i (hinv.bins_pos i) (hinv.bins_sort i)
          hdpos (some valNext) ho1
        have hs2 := uncovOpt_step st arr act (some j) i (hinv.bins_pos i) (hinv.bins_sort i)
          hdpos o2 ho2
        dsimp only at hs1 hs2
        set x := alg1PredMass act.toSelectionAction.d π i
        set t := (act.d i : ℝ)
        set y := x + t
        set Z := evalRealControl (act.Z i π)
        have hZ : IsControl t x Z := act.isControl i π hdpos
        have hxnn : 0 ≤ x := by
          rw [show x = (ratPredMass act π i : ℝ) from (ratPredMass_cast act π i).symm]
          exact_mod_cast ratPredMass_nonneg act π i
        have htpos : 0 < t := by dsimp [t]; exact_mod_cast hdpos
        have hyle : y ≤ 1 := by
          dsimp [y, x, t]
          rw [← ratPredMass_cast act π i]
          exact_mod_cast ratPredMass_add_le_one act π i
        have ha0R : (0 : ℝ) ≤ (ab.1 : ℝ) := by exact_mod_cast ha0
        have habR : (ab.1 : ℝ) < (ab.2 : ℝ) := by exact_mod_cast hab_lt
        have hb1R : (ab.2 : ℝ) ≤ 1 := by exact_mod_cast hb1
        have hden_pos : 0 < y * ((ab.2 : ℝ) - (ab.1 : ℝ)) := mul_pos (by linarith) (by linarith)
        have hltR : ((quantileInterval (stNext.vertex i).bins valNext).1 : ℝ) <
            ((quantileInterval (stNext.vertex i).bins valNext).2 : ℝ) := by
          rw [hab'_1, hab'_2]
          rcases lt_trichotomy (π.rank j) (π.rank i) with hlt | heq | hgt
          · -- j ≺ i
            have hji : j ≠ i := fun h => by subst h; exact lt_irrefl _ hlt
            have hval : valNext = val := by
              simp [valNext, stNext, simUpdateState, updateVertexSimState, hji, val]
            have hxpos : 0 < x := by
              have hle : act.d j ≤ ratPredMass act π i := le_ratPredMass act π hlt
              have : (0 : ℝ) < (ratPredMass act π i : ℝ) := by
                exact_mod_cast lt_of_lt_of_le hdj_pos hle
              rwa [ratPredMass_cast] at this
            have hex : ∃ k, (some j : Option (Option (Fin n))) = some k ∧ π.precedes k i :=
              ⟨j, rfl, hlt⟩
            rw [hs1.1 hex hxpos, hs2.1 hex hxpos]
            change (y * uncovOpt bins (some valNext) - Z (uncovOpt bins (some valNext))) / x <
              (y * uncovOpt bins o2 - Z (uncovOpt bins o2)) / x
            rw [hcd_1, hcd_2, hval, hqi_split_val]
            have hp_lt : (simEntryProb st act i : ℝ) < 1 := by exact_mod_cast hafter i hlt
            rw [simEntryProb_eq_of_pos st act i hdpos hab_lt] at hp_lt
            have hZlt : Z (ab.2 : ℝ) - Z (ab.1 : ℝ) < y * ((ab.2 : ℝ) - (ab.1 : ℝ)) :=
              (div_lt_one hden_pos).mp hp_lt
            exact div_lt_div_of_pos_right (by linarith) hxpos
          · -- j = i
            have hji : j = i := π.rank.injective heq
            subst hji
            have hnot : ∀ k, (some j : Option (Option (Fin n))) = some k → ¬ π.precedes k j := by
              intro k hk; cases hk; exact lt_irrefl _
            rcases hs1.2 hnot with ⟨h1mx, he1⟩
            rcases hs2.2 hnot with ⟨_, he2⟩
            rw [he1, he2]
            have hp_pos : (0 : ℝ) < (simEntryProb st act j : ℝ) := by exact_mod_cast hprobj_pos
            rw [simEntryProb_eq_of_pos st act j hdpos hab_lt] at hp_pos
            have hZpos : 0 < Z (ab.2 : ℝ) - Z (ab.1 : ℝ) := by
              change 0 < (Z (ab.2 : ℝ) - Z (ab.1 : ℝ)) / (y * ((ab.2 : ℝ) - (ab.1 : ℝ))) at hp_pos
              by_contra hle
              have := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hden_pos.le
              linarith only [hp_pos, this]
            have hval_eq : valNext = max val w_i := by
              simp [valNext, stNext, simUpdateState, updateVertexSimState, val, w_i]
            by_cases hwv : w_i < val
            · have hval : valNext = val := by rw [hval_eq, max_eq_left hwv.le]
              have hσ1 : sigmaOpt w_i (some valNext) = 0 := by
                simp [sigmaOpt, hval, not_le.mpr hwv]
              have hσ2 : sigmaOpt w_i o2 = 0 := by
                cases ho2eq : o2 with
                | none => rfl
                | some u =>
                  have hvu : valNext < u := (nextUpper_some_spec ho2eq).2
                  rw [hval] at hvu
                  simp [sigmaOpt, not_le.mpr (lt_trans hwv hvu)]
              change ((1 - y) * uncovOpt bins (some valNext) +
                  (1 - sigmaOpt w_i (some valNext)) * Z (uncovOpt bins (some valNext))) / (1 - x) <
                ((1 - y) * uncovOpt bins o2 +
                  (1 - sigmaOpt w_i o2) * Z (uncovOpt bins o2)) / (1 - x)
              rw [hσ1, hσ2, hcd_1, hcd_2, hval, hqi_split_val]
              have h1 : (1 - y) * (ab.1 : ℝ) ≤ (1 - y) * (ab.2 : ℝ) :=
                mul_le_mul_of_nonneg_left habR.le (sub_nonneg.mpr hyle)
              exact div_lt_div_of_pos_right (by linarith only [h1, hZpos]) h1mx
            · have hvw : val ≤ w_i := not_lt.mp hwv
              have hval : valNext = w_i := by rw [hval_eq, max_eq_right hvw]
              have hσ1 : sigmaOpt w_i (some valNext) = 1 := by
                simp [sigmaOpt, hval]
              have hσ2 : sigmaOpt w_i o2 = 0 := by
                cases ho2eq : o2 with
                | none => rfl
                | some u =>
                  have hwu : valNext < u := (nextUpper_some_spec ho2eq).2
                  rw [hval] at hwu
                  simp [sigmaOpt, not_le.mpr hwu]
              have hsplit_atoms_nn : ∀ ap ∈ atomsOfBins split, 0 ≤ ap.2 :=
                atomsAux_snd_nonneg 0 1 split zero_le_one
                  (fun b hb => ⟨(hsplit_bounds j b hb).1, (hsplit_bounds j b hb).2.1⟩)
                  (hsplit_v_anti j)
              have hsplit_atoms_sort : ((atomsOfBins split).map Prod.fst).Pairwise (· < ·) := by
                rw [atomsOfBins_map_fst]
                exact zero_cons_pairwise_lt (hsplit_pos j) (hsplit_sort j)
              have hval_split : val ∈ (atomsOfBins split).map Prod.fst := by
                rw [atomsOfBins_map_fst, splitBins_map_upper]
                rcases List.mem_cons.mp (hinv.val_mem j) with h0 | hm
                · exact List.mem_cons.mpr (Or.inl h0)
                · exact List.mem_cons_of_mem _ ((mem_insertSortedUnique _ _ _).mpr (Or.inl hm))
              have hwi_split : valNext ∈ (atomsOfBins split).map Prod.fst := by
                rwa [atomsOfBins_map_fst]
              rcases quantileIntervalAux_bounds_and_mem 0 valNext (atomsOfBins split)
                  hsplit_atoms_nn hwi_split with ⟨_, hcd, hd1, _⟩
              rw [atomsOfBins, atomsAux_snd_sum, zero_add] at hd1
              have hbd : ab.2 ≤ (quantileInterval split valNext).2 := by
                rw [← hqi_split_val]
                exact quantileIntervalAux_snd_mono 0 val valNext (atomsOfBins split)
                  hsplit_atoms_sort hsplit_atoms_nn hval_split hwi_split (hval ▸ hvw)
              have hcdR : ((quantileInterval split valNext).1 : ℝ) ≤
                  ((quantileInterval split valNext).2 : ℝ) := by exact_mod_cast hcd
              have hbdR : (ab.2 : ℝ) ≤ ((quantileInterval split valNext).2 : ℝ) := by
                exact_mod_cast hbd
              have hd1R : ((quantileInterval split valNext).2 : ℝ) ≤ 1 := by exact_mod_cast hd1
              have hZa_nn : 0 ≤ Z (ab.1 : ℝ) := by
                have := (control_diff_bounds hZ le_rfl ha0R (habR.le.trans hb1R)).1
                rwa [hZ.2.1, sub_zero] at this
              have hZbd : Z (ab.2 : ℝ) ≤ Z ((quantileInterval split valNext).2 : ℝ) :=
                sub_nonneg.mp (control_diff_bounds hZ (ha0R.trans habR.le) hbdR hd1R).1
              change ((1 - y) * uncovOpt bins (some valNext) +
                  (1 - sigmaOpt w_i (some valNext)) * Z (uncovOpt bins (some valNext))) / (1 - x) <
                ((1 - y) * uncovOpt bins o2 +
                  (1 - sigmaOpt w_i o2) * Z (uncovOpt bins o2)) / (1 - x)
              rw [hσ1, hσ2, hcd_1, hcd_2]
              have h1 : (1 - y) * ((quantileInterval split valNext).1 : ℝ) ≤
                  (1 - y) * ((quantileInterval split valNext).2 : ℝ) :=
                mul_le_mul_of_nonneg_left hcdR (sub_nonneg.mpr hyle)
              exact div_lt_div_of_pos_right (by linarith only [h1, hZa_nn, hZpos, hZbd]) h1mx
          · -- i ≺ j
            have hji : j ≠ i := fun h => by subst h; exact lt_irrefl _ hgt
            have hval : valNext = val := by
              simp [valNext, stNext, simUpdateState, updateVertexSimState, hji, val]
            have hnot : ∀ k, (some j : Option (Option (Fin n))) = some k → ¬ π.precedes k i := by
              intro k hk; cases hk; exact not_lt.mpr hgt.le
            rcases hs1.2 hnot with ⟨h1mx, he1⟩
            rcases hs2.2 hnot with ⟨_, he2⟩
            rw [he1, he2]
            have h1my : 0 < 1 - y := by
              have hle := ratPredMass_add_add_le_one act π hgt
              have hlt1 : ratPredMass act π i + act.d i < 1 := by linarith
              have hlt1R : (ratPredMass act π i : ℝ) + (act.d i : ℝ) < 1 := by exact_mod_cast hlt1
              dsimp [y, x, t]
              rw [← ratPredMass_cast act π i]
              linarith
            have hσ_le : sigmaOpt w_i o2 ≤ sigmaOpt w_i (some valNext) := by
              cases ho2eq : o2 with
              | none =>
                dsimp [sigmaOpt]; split_ifs <;> norm_num
              | some u =>
                have hvu : valNext < u := (nextUpper_some_spec ho2eq).2
                dsimp [sigmaOpt]
                by_cases hu : u ≤ w_i
                · simp [hu, hvu.le.trans hu]
                · simp only [hu, ↓reduceIte]; split_ifs <;> norm_num
            have hσ1_le : sigmaOpt w_i (some valNext) ≤ 1 := by
              dsimp [sigmaOpt]; split_ifs <;> norm_num
            have hZa_nn : 0 ≤ Z (ab.1 : ℝ) := by
              have := (control_diff_bounds hZ le_rfl ha0R (habR.le.trans hb1R)).1
              rwa [hZ.2.1, sub_zero] at this
            have hZab : Z (ab.1 : ℝ) ≤ Z (ab.2 : ℝ) :=
              sub_nonneg.mp (control_diff_bounds hZ ha0R habR.le hb1R).1
            change ((1 - y) * uncovOpt bins (some valNext) +
                (1 - sigmaOpt w_i (some valNext)) * Z (uncovOpt bins (some valNext))) / (1 - x) <
              ((1 - y) * uncovOpt bins o2 +
                (1 - sigmaOpt w_i o2) * Z (uncovOpt bins o2)) / (1 - x)
            rw [hcd_1, hcd_2, hval, hqi_split_val]
            rw [hval] at hσ_le hσ1_le
            have h1 : (1 - y) * (ab.1 : ℝ) < (1 - y) * (ab.2 : ℝ) :=
              mul_lt_mul_of_pos_left habR h1my
            have h2 : (1 - sigmaOpt w_i (some val)) * Z (ab.1 : ℝ) ≤
                (1 - sigmaOpt w_i o2) * Z (ab.2 : ℝ) :=
              mul_le_mul (sub_le_sub_left hσ_le 1) hZab hZa_nn
                (by linarith only [hσ_le, hσ1_le])
            exact div_lt_div_of_pos_right (add_lt_add_of_lt_of_le h1 h2) h1mx
        exact_mod_cast hltR
    · -- stats_eq
      intro i w hw
      have hs := simUpdateState_stats_step st arr act (some j) i (hinv.bins_sort i)
        (fun b hb => (hinv.bins_bounds i b hb).2.2.2.1) w hw
      have hih := hinv.stats_eq i w hw
      have hrh : toRealHistory (hist ++ [(arr, act)]) =
          toRealHistory hist ++ [(arr.toArrival, act.toSelectionAction)] := by
        simp [toRealHistory]
      have happ := exposure_indepCoverage_append_singleton (toRealHistory hist)
        arr.toArrival act.toSelectionAction i w
      dsimp only [stNext]
      rw [hrh, happ.1, happ.2, hs.1, hs.2, hih.1, hih.2]
      exact ⟨rfl, rfl⟩

/-! ### Main theorem: Conjunct 3 of `UL.S_clm_e_trajectory` -/

theorem part3 :
    ∀ (n : ℕ) (history : List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n))
        (st : ClmETrajectory.SimState n),
      st ∈ (ClmETrajectory.simRun n history).support →
      ∀ (i : Option (Fin n)),
        let vst := st.vertex i
        let atoms := ClmETrajectory.atomsOfBins vst.bins
        let ab := ClmETrajectory.quantileInterval vst.bins vst.value
        vst.bins.length ≤ history.length ∧
        atoms.length ≤ history.length + 1 ∧
        (vst.bins.map ClmETrajectory.LevelBin.upper = ClmETrajectory.historyPosCuts history i) ∧
        (∀ b ∈ vst.bins,
          0 < b.upper ∧ 0 ≤ b.v ∧ b.v ≤ 1 ∧ 0 ≤ b.q ∧ b.q ≤ 7 / 2 ∧ 0 ≤ b.X ∧ b.X ≤ 1) ∧
        (vst.bins.map ClmETrajectory.LevelBin.upper).Pairwise (· < ·) ∧
        (vst.bins.map ClmETrajectory.LevelBin.v).Pairwise (· ≥ ·) ∧
        (∀ ap ∈ atoms, 0 ≤ ap.2) ∧
        (atoms.map Prod.snd).sum = 1 ∧
        0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1 ∧
        (vst.value, ab.2 - ab.1) ∈ atoms ∧
        (∀ act : ClmETrajectory.RatAction n,
          0 ≤ ClmETrajectory.simEntryProb st act i ∧
          ClmETrajectory.simEntryProb st act i ≤ 1) ∧
        (∀ u : ℚ,
          ClmETrajectory.simCoverage st i (u : ℝ) =
            ((atoms.filter fun ap => u ≤ ap.1).map Prod.snd).sum) ∧
        (∀ w : ℝ, 0 < w →
          (ClmETrajectory.simExposure st i w : ℝ) =
            exposure (ClmETrajectory.toRealHistory history) i w ∧
          (ClmETrajectory.simIndepCoverage st i w : ℝ) =
            indepCoverage (ClmETrajectory.toRealHistory history) i w) ∧
        (∀ (arr : ClmETrajectory.RatArrival n) (act : ClmETrajectory.RatAction n)
            (J : Option (Option (Fin n))),
          J ∈ (ClmETrajectory.simSampleWinner st act).support →
          let stNext := ClmETrajectory.simUpdateState st arr act J
          let π := ClmETrajectory.restrictOrder st.order
          ∀ w : ℝ, 0 < w →
            let v := (ClmETrajectory.simCoverage st i w : ℝ)
            let r := 1 - v
            let q := (ClmETrajectory.simExposure st i w : ℝ)
            let X := (ClmETrajectory.simIndepCoverage st i w : ℝ)
            let t := (act.d i : ℝ)
            let x := alg1PredMass act.toSelectionAction.d π i
            let y := x + t
            let Z := ClmETrajectory.evalRealControl (act.Z i π)
            let σ := relevanceBit arr.toArrival i w
            (ClmETrajectory.simExposure stNext i w : ℝ) = exposureUpdate q t σ ∧
            (ClmETrajectory.simIndepCoverage stNext i w : ℝ) = indepCoverageUpdate X t σ ∧
            (act.d i = 0 → (ClmETrajectory.simCoverage stNext i w : ℝ) = v) ∧
            (0 < act.d i →
              ((∃ j, J = some j ∧ π.precedes j i) →
                0 < x ∧ (ClmETrajectory.simCoverage stNext i w : ℝ) = 1 - (y * r - Z r) / x) ∧
              ((∀ j, J = some j → ¬ π.precedes j i) →
                0 < 1 - x ∧
                (ClmETrajectory.simCoverage stNext i w : ℝ) =
                  1 - ((1 - y) * r + (1 - σ) * Z r) / (1 - x)))) := by
  intro n history st hst i
  have hinv := stateInv_of_mem_simRun n history st hst
  have hlen : (st.vertex i).bins.length ≤ history.length := by
    have h := congrArg List.length (hinv.map_upper i)
    rw [List.length_map] at h
    exact h ▸ historyPosCuts_length_le history i
  have halen : (atomsOfBins (st.vertex i).bins).length ≤ history.length + 1 := by
    have h := congrArg List.length (atomsOfBins_map_fst (st.vertex i).bins)
    simp only [List.length_map, List.length_cons] at h
    omega
  rcases hinv.ab_bounds i with ⟨ha0, hab, hb1, hvmem⟩
  refine ⟨hlen, halen, hinv.map_upper i, ?_, hinv.bins_sort i, hinv.v_anti i,
    hinv.atoms_nonneg i, atomsAux_snd_sum 0 1 _, ha0, hab, hb1, hvmem, ?_, ?_,
    hinv.stats_eq i, ?_⟩
  · intro b hb
    exact ⟨hinv.bins_pos i b hb, hinv.bins_bounds i b hb⟩
  · intro act
    exact simEntryProb_bounds st act i ha0 hab hb1
  · intro u
    have hf := atomsAux_filter_ge_sum 0 1 u (st.vertex i).bins
      (zero_cons_pairwise_lt (hinv.bins_pos i) (hinv.bins_sort i))
    change simCoverage st i (u : ℝ) =
      (((atomsAux 0 1 (st.vertex i).bins).filter fun ap => decide (u ≤ ap.1)).map Prod.snd).sum
    rw [hf]
    unfold simCoverage
    by_cases hu : u ≤ 0
    · have huR : (u : ℝ) ≤ 0 := by exact_mod_cast hu
      simp [hu, huR]
    · have huR : ¬ (u : ℝ) ≤ 0 := by exact_mod_cast hu
      simp only [hu, huR, ↓reduceIte]
      cases lookupBin (u : ℝ) (st.vertex i).bins <;> rfl
  · intro arr act J hJ
    dsimp only
    intro w hw
    have hstats := simUpdateState_stats_step st arr act J i (hinv.bins_sort i)
      (fun b hb => (hinv.bins_bounds i b hb).2.2.2.1) w hw
    have hcov := simUpdateState_coverage_step st arr act J i
      (hinv.bins_pos i) (hinv.bins_sort i) w hw
    dsimp only at hcov
    refine ⟨hstats.1, hstats.2, hcov.1, fun hdpos => ⟨?_, (hcov.2 hdpos).2⟩⟩
    rintro ⟨j, rfl, hji⟩
    have hdj := (simSampleWinner_support_some st act hJ).2.1
    have hxpos : 0 < alg1PredMass act.toSelectionAction.d (restrictOrder st.order) i := by
      rw [← ratPredMass_cast]
      exact Rat.cast_pos.mpr (lt_of_lt_of_le hdj (le_ratPredMass act (restrictOrder st.order) hji))
    exact ⟨hxpos, (hcov.2 hdpos).1 ⟨j, rfl, hji⟩ hxpos⟩

end UL.Proof_clm_e_trajectory_Race2.P3
