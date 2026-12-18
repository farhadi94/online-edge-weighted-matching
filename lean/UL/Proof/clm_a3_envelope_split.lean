import UL.Stmt.clm_a3_envelope_split
set_option autoImplicit false

namespace UL

section Helpers

open Finset Real Set

private lemma sum_two_points {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (hij : i ≠ j) (f : ι → ℝ) (hf : ∀ r, r ≠ i → r ≠ j → f r = 0) :
    ∑ r, f r = f i + f j := by
  have hsub : ({i, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_pair hij
  · intro r _ hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    exact hf r hr.1 hr.2

/-- Laws on `Fin (N + 1)` with mean `m`. -/
private def meshLawsWithMean {N : ℕ} (v : Fin (N + 1) → ℝ) (m : ℝ) : Set (Fin (N + 1) → ℝ) :=
  { p ∈ stdSimplex ℝ (Fin (N + 1)) | ∑ j, p j * v j = m }

/-- Lower convex envelope `g(m)` as the infimum of `E[Y]` over mesh laws with mean `m`. -/
private noncomputable def lowerEnv {N : ℕ} (v Y : Fin (N + 1) → ℝ) (m : ℝ) : ℝ :=
  sInf ((fun p => ∑ j, p j * Y j) '' meshLawsWithMean v m)

private lemma meshLawsWithMean_nonempty {N : ℕ} (hN : 0 < N) {v : Fin (N + 1) → ℝ}
    (hv0 : v 0 = 0) (hvN : v (Fin.last N) = 1) {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) :
    (meshLawsWithMean v m).Nonempty := by
  classical
  have hne : (0 : Fin (N + 1)) ≠ Fin.last N := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  let p : Fin (N + 1) → ℝ := fun j =>
    if j = 0 then 1 - m else if j = Fin.last N then m else 0
  refine ⟨p, ⟨fun j => ?_, ?_⟩, ?_⟩
  · dsimp [p]
    split_ifs <;> linarith [hm.1, hm.2]
  · rw [sum_two_points (0 : Fin (N + 1)) (Fin.last N) hne p
      (fun r hr0 hrN => by simp [p, hr0, hrN])]
    simp [p, hne.symm]
  · rw [sum_two_points (0 : Fin (N + 1)) (Fin.last N) hne (fun r => p r * v r)
      (fun r hr0 hrN => by simp [p, hr0, hrN])]
    simp [p, hne.symm, hv0, hvN]

private lemma meshLawsWithMean_isCompact {N : ℕ} (v : Fin (N + 1) → ℝ) (m : ℝ) :
    IsCompact (meshLawsWithMean v m) := by
  have hclosed : IsClosed { p : Fin (N + 1) → ℝ | ∑ j, p j * v j = m } := by
    refine isClosed_eq ?_ continuous_const
    exact continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const
  exact (isCompact_stdSimplex (Fin (N + 1))).inter_right hclosed

/-- `lowerEnv` is attained by a mesh law with mean `m` whenever `m ∈ [0, 1]`. -/
private lemma lowerEnv_attained {N : ℕ} (hN : 0 < N) {v Y : Fin (N + 1) → ℝ}
    (hv0 : v 0 = 0) (hvN : v (Fin.last N) = 1) {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) :
    ∃ p ∈ meshLawsWithMean v m, ∑ j, p j * Y j = lowerEnv v Y m := by
  have hcomp := meshLawsWithMean_isCompact v m
  have hne := meshLawsWithMean_nonempty hN hv0 hvN hm
  have hcont : Continuous (fun p : Fin (N + 1) → ℝ => ∑ j, p j * Y j) :=
    continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const
  obtain ⟨p, hp, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  refine ⟨p, hp, ?_⟩
  have hleast : IsLeast ((fun p => ∑ j, p j * Y j) '' meshLawsWithMean v m) (∑ j, p j * Y j) :=
    ⟨⟨p, hp, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact hmin hq⟩
  exact hleast.csInf_eq.symm

private lemma lowerEnv_bddBelow {N : ℕ} (v Y : Fin (N + 1) → ℝ) (m : ℝ) :
    BddBelow ((fun p => ∑ j, p j * Y j) '' meshLawsWithMean v m) := by
  obtain ⟨j0, _, hj0⟩ := Finset.univ.exists_min_image Y Finset.univ_nonempty
  refine ⟨Y j0, ?_⟩
  rintro _ ⟨q, ⟨⟨hq0, hq1⟩, _⟩, rfl⟩
  calc Y j0 = (∑ j, q j) * Y j0 := by rw [hq1, one_mul]
    _ = ∑ j, q j * Y j0 := by rw [Finset.sum_mul]
    _ ≤ ∑ j, q j * Y j := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hj0 j (Finset.mem_univ j)) (hq0 j)

/-- `lowerEnv` is convex on `[0, 1]`. -/
private lemma lowerEnv_convexOn {N : ℕ} (hN : 0 < N) {v Y : Fin (N + 1) → ℝ}
    (hv0 : v 0 = 0) (hvN : v (Fin.last N) = 1) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (lowerEnv v Y) := by
  refine ⟨convex_Icc 0 1, fun m1 hm1 m2 hm2 a b ha hb hab => ?_⟩
  obtain ⟨p1, hp1, hp1_eq⟩ := lowerEnv_attained hN hv0 hvN hm1
  obtain ⟨p2, hp2, hp2_eq⟩ := lowerEnv_attained hN hv0 hvN hm2
  let p : Fin (N + 1) → ℝ := a • p1 + b • p2
  have hp_simplex : p ∈ stdSimplex ℝ (Fin (N + 1)) :=
    convex_stdSimplex ℝ (Fin (N + 1)) hp1.1 hp2.1 ha hb hab
  have hp_mean : ∑ j, p j * v j = a * m1 + b * m2 := by
    simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum, hp1.2, hp2.2]
  have hp_mem : p ∈ meshLawsWithMean v (a * m1 + b * m2) := ⟨hp_simplex, hp_mean⟩
  have hle : lowerEnv v Y (a * m1 + b * m2) ≤ ∑ j, p j * Y j :=
    csInf_le (lowerEnv_bddBelow v Y _) ⟨p, hp_mem, rfl⟩
  have hsum : ∑ j, p j * Y j = a * (∑ j, p1 j * Y j) + b * (∑ j, p2 j * Y j) := by
    simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [smul_eq_mul]
  calc lowerEnv v Y (a * m1 + b * m2)
      ≤ ∑ j, p j * Y j := hle
    _ = a * (∑ j, p1 j * Y j) + b * (∑ j, p2 j * Y j) := hsum
    _ = a * lowerEnv v Y m1 + b * lowerEnv v Y m2 := by rw [hp1_eq, hp2_eq]

/-- `lowerEnv` is the greatest convex minorant of `Y` at `v`. -/
private lemma lowerEnv_greatest_convex {N : ℕ} (hN : 0 < N) {v Y : Fin (N + 1) → ℝ}
    (hv0 : v 0 = 0) (hvN : v (Fin.last N) = 1) (hvm : ∀ j, v j ∈ Icc (0 : ℝ) 1) :
    (∀ j, lowerEnv v Y (v j) ≤ Y j) ∧
      ∀ h : ℝ → ℝ, ConvexOn ℝ (Icc (0 : ℝ) 1) h → (∀ j, h (v j) ≤ Y j) →
        ∀ m ∈ Icc (0 : ℝ) 1, h m ≤ lowerEnv v Y m := by
  classical
  refine ⟨fun j => ?_, fun h hh hhY m hm => ?_⟩
  · have hsin : Pi.single j (1 : ℝ) ∈ meshLawsWithMean v (v j) := by
      refine ⟨single_mem_stdSimplex ℝ j, ?_⟩
      simp [Pi.single_apply]
    refine (csInf_le (lowerEnv_bddBelow v Y _) ⟨Pi.single j 1, hsin, rfl⟩).trans_eq ?_
    simp [Pi.single_apply]
  · obtain ⟨p, hp, hp_eq⟩ := lowerEnv_attained hN hv0 hvN hm
    rw [← hp_eq, ← hp.2]
    have hjensen := hh.map_sum_le (fun j _ => hp.1.1 j) hp.1.2 (fun j _ => hvm j)
    simp only [smul_eq_mul] at hjensen
    refine hjensen.trans ?_
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hhY j) (hp.1.1 j)

/-- Existence of a minimizing mesh point for `lowerEnv` on `[0, 1]`. -/
private lemma lowerEnv_exists_mesh_minimizer {N : ℕ} (hN : 0 < N) {v Y : Fin (N + 1) → ℝ}
    (hv0 : v 0 = 0) (hvN : v (Fin.last N) = 1) (hvm : ∀ j, v j ∈ Icc (0 : ℝ) 1) :
    ∃ jstar : Fin (N + 1), IsMinOn (lowerEnv v Y) (Icc (0 : ℝ) 1) (v jstar) := by
  classical
  obtain ⟨jstar, _, hjstar⟩ := Finset.univ.exists_min_image Y Finset.univ_nonempty
  refine ⟨jstar, fun m hm => ?_⟩
  obtain ⟨p, hp, hp_eq⟩ := lowerEnv_attained hN hv0 hvN hm
  have hle : Y jstar ≤ lowerEnv v Y m := by
    rw [← hp_eq]
    calc Y jstar = (∑ j, p j) * Y jstar := by rw [hp.1.2, one_mul]
      _ = ∑ j, p j * Y jstar := by rw [Finset.sum_mul]
      _ ≤ ∑ j, p j * Y j := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hjstar j (Finset.mem_univ j)) (hp.1.1 j)
  have hpt : lowerEnv v Y (v jstar) ≤ Y jstar :=
    (lowerEnv_greatest_convex hN hv0 hvN hvm).1 jstar
  exact hpt.trans hle

/-- Chord joining `(v i, Y i)` and `(v j, Y j)`. -/
private noncomputable def chord {N : ℕ} (v Y : Fin (N + 1) → ℝ) (i j : Fin (N + 1)) (m : ℝ) : ℝ :=
  ((v j - m) * Y i + (m - v i) * Y j) / (v j - v i)

private lemma chord_left {N : ℕ} {v Y : Fin (N + 1) → ℝ} {i j : Fin (N + 1)} (hij : v i ≠ v j) :
    chord v Y i j (v i) = Y i := by
  have hne : v j - v i ≠ 0 := sub_ne_zero.mpr hij.symm
  simp only [chord, sub_self, zero_mul, add_zero]
  field_simp [hne]

private lemma chord_right {N : ℕ} {v Y : Fin (N + 1) → ℝ} {i j : Fin (N + 1)} (hij : v i ≠ v j) :
    chord v Y i j (v j) = Y j := by
  have hne : v j - v i ≠ 0 := sub_ne_zero.mpr hij.symm
  simp only [chord, sub_self, zero_mul, zero_add]
  field_simp [hne]

private lemma chord_combo {N : ℕ} (v Y : Fin (N + 1) → ℝ) (i j : Fin (N + 1)) (x y a b : ℝ)
    (hab : a + b = 1) :
    chord v Y i j (a * x + b * y) = a * chord v Y i j x + b * chord v Y i j y := by
  simp only [chord]
  have hx : a * (v j - x) + b * (v j - y) = v j - (a * x + b * y) := by
    linear_combination v j * hab
  have hy : a * (x - v i) + b * (y - v i) = (a * x + b * y) - v i := by
    linear_combination -v i * hab
  rw [← hx, ← hy]
  ring

private lemma two_point_chord_decomp {N : ℕ} (v Y p : Fin (N + 1) → ℝ)
    (L E R : Finset (Fin (N + 1))) (m C : ℝ)
    (hL : ∀ i ∈ L, v i < m) (hR : ∀ j ∈ R, m < v j) (hCpos : 0 < C)
    (hC_L : ∑ i ∈ L, p i * (m - v i) = C)
    (hC_R : ∑ j ∈ R, p j * (v j - m) = C)
    (hpart : ∀ g : Fin (N + 1) → ℝ,
      ∑ r : Fin (N + 1), g r = (∑ r ∈ L, g r) + (∑ r ∈ E, g r) + (∑ r ∈ R, g r))
    (hp_sum : ∑ r, p r = 1)
    (k0 k1 : Fin (N + 1))
    (hE_eq : ∀ r ∈ E, Y r = chord v Y k0 k1 m) :
    (∑ r ∈ E, p r) + ∑ i ∈ L, ∑ j ∈ R, (p i * p j * (v j - v i) / C) = 1 ∧
    ∑ r, p r * Y r =
      (∑ r ∈ E, p r * chord v Y k0 k1 m) +
      ∑ i ∈ L, ∑ j ∈ R, (p i * p j * (v j - v i) / C) * chord v Y i j m := by
  have hL_tot : ∑ i ∈ L, ∑ j ∈ R, p i * p j * (v j - v i) / C =
      (∑ i ∈ L, p i) + (∑ j ∈ R, p j) := by
    have hinner : ∀ i ∈ L, ∑ j ∈ R, p i * p j * (v j - v i) / C =
        (p i * (∑ j ∈ R, p j * (v j - m)) + (∑ j ∈ R, p j) * (p i * (m - v i))) / C := by
      intro i _
      have h1 : ∀ j ∈ R, p i * p j * (v j - v i) / C =
          (p i * (p j * (v j - m)) + p j * (p i * (m - v i))) / C := fun j _ => by ring
      rw [Finset.sum_congr rfl h1, ← Finset.sum_div, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_div, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hC_L, hC_R]
    field_simp [hCpos.ne']
  refine ⟨?_, ?_⟩
  · rw [hL_tot]
    rw [hpart p] at hp_sum
    linarith
  · have hinner : ∀ i ∈ L, ∑ j ∈ R, (p i * p j * (v j - v i) / C) * chord v Y i j m =
        (p i * Y i * (∑ j ∈ R, p j * (v j - m)) +
          (∑ j ∈ R, p j * Y j) * (p i * (m - v i))) / C := by
      intro i hi
      have h1 : ∀ j ∈ R, (p i * p j * (v j - v i) / C) * chord v Y i j m =
          (p i * Y i * (p j * (v j - m)) + p j * Y j * (p i * (m - v i))) / C := by
        intro j hj
        have hvij : v j - v i ≠ 0 := sub_ne_zero.mpr ((hL i hi).trans (hR j hj)).ne'
        simp only [chord]
        field_simp [hvij, hCpos.ne']
      rw [Finset.sum_congr rfl h1, ← Finset.sum_div, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : ∑ i ∈ L, ∑ j ∈ R, (p i * p j * (v j - v i) / C) * chord v Y i j m =
        (∑ i ∈ L, p i * Y i) + (∑ j ∈ R, p j * Y j) := by
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_div, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, hC_L, hC_R]
      field_simp [hCpos.ne']
    have hE : ∑ r ∈ E, p r * Y r = ∑ r ∈ E, p r * chord v Y k0 k1 m :=
      Finset.sum_congr rfl fun r hr => by rw [hE_eq r hr]
    rw [h2, ← hE, hpart (fun r => p r * Y r)]
    ring

private def spanPairs (N k : ℕ) : Finset (Fin (N + 1) × Fin (N + 1)) :=
  Finset.univ.filter fun p => p.1.val ≤ k ∧ k < p.2.val

private lemma inf'_le_chord {N : ℕ} (v Y : Fin (N + 1) → ℝ)
    (S : Finset (Fin (N + 1) × Fin (N + 1))) (hS : S.Nonempty) (m : ℝ)
    {q : Fin (N + 1) × Fin (N + 1)} (hq : q ∈ S) :
    S.inf' hS (fun p => chord v Y p.1 p.2 m) ≤ chord v Y q.1 q.2 m :=
  Finset.inf'_le _ hq

private lemma lowerEnv_ge_minChord {N : ℕ} (hN : 0 < N) {v Y : Fin (N + 1) → ℝ}
    (hv_mono : StrictMono v) (hv0 : v 0 = 0) (hvN : v (Fin.last N) = 1)
    (k : ℕ) (hk : k < N) (hSk_ne : (spanPairs N k).Nonempty)
    {m : ℝ} (hm : m ∈ Icc (v ⟨k, by omega⟩) (v ⟨k + 1, by omega⟩)) :
    (spanPairs N k).inf' hSk_ne (fun p => chord v Y p.1 p.2 m) ≤ lowerEnv v Y m := by
  classical
  let k0 : Fin (N + 1) := ⟨k, by omega⟩
  let k1 : Fin (N + 1) := ⟨k + 1, by omega⟩
  have hk01 : k0 < k1 := by simp [Fin.lt_def, k0, k1]
  have hvk : v k0 < v k1 := hv_mono hk01
  have hk01_mem : (k0, k1) ∈ spanPairs N k := by simp [spanPairs, k0, k1]
  have hvm : ∀ j : Fin (N + 1), v j ∈ Icc (0 : ℝ) 1 := fun j =>
    ⟨hv0 ▸ hv_mono.monotone (Fin.zero_le j), hvN ▸ hv_mono.monotone (Fin.le_last j)⟩
  have hm01 : m ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc (hvm k0).1 (hvm k1).2 hm
  obtain ⟨p, hp, hp_eq⟩ := lowerEnv_attained hN hv0 hvN hm01
  rw [← hp_eq]
  let L : Finset (Fin (N + 1)) := Finset.univ.filter fun r => v r < m
  let E : Finset (Fin (N + 1)) := Finset.univ.filter fun r => v r = m
  let R : Finset (Fin (N + 1)) := Finset.univ.filter fun r => m < v r
  have hL_lt : ∀ i ∈ L, v i < m := fun i hi => (Finset.mem_filter.mp hi).2
  have hR_gt_m : ∀ j ∈ R, m < v j := fun j hj => (Finset.mem_filter.mp hj).2
  have hL_le : ∀ i ∈ L, i.val ≤ k := by
    intro i hi
    have hlt : v i < v k1 := (hL_lt i hi).trans_le hm.2
    have hi_lt : i < k1 := hv_mono.lt_iff_lt.mp hlt
    exact Nat.lt_succ_iff.mp hi_lt
  have hR_gt : ∀ j ∈ R, k < j.val := by
    intro j hj
    have hlt : v k0 < v j := hm.1.trans_lt (hR_gt_m j hj)
    exact hv_mono.lt_iff_lt.mp hlt
  have hE_eq : ∀ r ∈ E, Y r = chord v Y k0 k1 m := by
    intro r hr
    have hvr : v r = m := (Finset.mem_filter.mp hr).2
    have hle0 : k0 ≤ r := hv_mono.le_iff_le.mp (hm.1.trans_eq hvr.symm)
    have hle1 : r ≤ k1 := hv_mono.le_iff_le.mp (hvr.symm ▸ hm.2)
    rcases le_or_gt r.val k with h1 | h1
    · have hr0 : r = k0 := Fin.ext (le_antisymm h1 hle0)
      subst hr0; rw [← hvr, chord_left hvk.ne]
    · have hr1 : r = k1 := Fin.ext (le_antisymm hle1 h1)
      subst hr1; rw [← hvr, chord_right hvk.ne]
  have hpart : ∀ g : Fin (N + 1) → ℝ,
      ∑ r : Fin (N + 1), g r = (∑ r ∈ L, g r) + (∑ r ∈ E, g r) + (∑ r ∈ R, g r) := by
    intro g
    have hLE : Disjoint L E := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.ne h2
    have hLR : Disjoint L R := Finset.disjoint_filter.mpr fun _ _ h1 h2 => (h1.trans h2).false
    have hER : Disjoint E R := Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_irrefl m (h1 ▸ h2)
    have hunion : L ∪ E ∪ R = Finset.univ := by
      ext r
      simp only [Finset.mem_union, L, E, R, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => by rcases lt_trichotomy (v r) m with h | h | h <;> tauto⟩
    rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hLR, hER⟩),
      Finset.sum_union hLE]
  let C : ℝ := ∑ i ∈ L, p i * (m - v i)
  have hR_sum : ∑ j ∈ R, p j * (v j - m) = C := by
    have h0 : ∑ r : Fin (N + 1), p r * (v r - m) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.1.2, one_mul, hp.2, sub_self]
    rw [hpart (fun r => p r * (v r - m))] at h0
    have hE0 : ∑ r ∈ E, p r * (v r - m) = 0 :=
      Finset.sum_eq_zero fun r hr => by simp [(Finset.mem_filter.mp hr).2]
    have hLneg : ∑ r ∈ L, p r * (v r - m) = -C := by
      simp only [C, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hp.1.1 i) (sub_nonneg.mpr (hL_lt i hi).le)
  rcases eq_or_lt_of_le hC_nonneg with hC0 | hCpos
  · have hpL0 : ∀ i ∈ L, p i = 0 := by
      intro i hi
      have hterm : p i * (m - v i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j hj =>
          mul_nonneg (hp.1.1 j) (sub_nonneg.mpr (hL_lt j hj).le))).mp hC0.symm i hi
      exact (mul_eq_zero.mp hterm).resolve_right (sub_ne_zero.mpr (hL_lt i hi).ne')
    have hpR0 : ∀ j ∈ R, p j = 0 := by
      intro j hj
      have hterm : p j * (v j - m) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun r hr =>
          mul_nonneg (hp.1.1 r) (sub_nonneg.mpr (hR_gt_m r hr).le))).mp
          (hR_sum.trans hC0.symm) j hj
      exact (mul_eq_zero.mp hterm).resolve_right (sub_ne_zero.mpr (hR_gt_m j hj).ne')
    have hpE1 : ∑ r ∈ E, p r = 1 := by
      have h1 := hp.1.2
      rw [hpart p, Finset.sum_eq_zero (fun i hi => hpL0 i hi),
        Finset.sum_eq_zero (fun j hj => hpR0 j hj)] at h1
      linarith
    have hL_zero : ∑ i ∈ L, p i * Y i = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [hpL0 i hi]
    have hR_zero : ∑ j ∈ R, p j * Y j = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [hpR0 j hj]
    have hY_eq : ∑ r, p r * Y r = chord v Y k0 k1 m := by
      rw [hpart (fun r => p r * Y r), hL_zero, hR_zero, zero_add, add_zero]
      calc ∑ r ∈ E, p r * Y r = ∑ r ∈ E, p r * chord v Y k0 k1 m :=
            Finset.sum_congr rfl fun r hr => by rw [hE_eq r hr]
        _ = chord v Y k0 k1 m := by rw [← Finset.sum_mul, hpE1, one_mul]
    rw [hY_eq]
    exact inf'_le_chord v Y (spanPairs N k) hSk_ne m hk01_mem
  · obtain ⟨h_wtsum, h_ident⟩ :=
      two_point_chord_decomp v Y p L E R m C hL_lt hR_gt_m hCpos rfl hR_sum hpart hp.1.2
        k0 k1 hE_eq
    set M := (spanPairs N k).inf' hSk_ne (fun q => chord v Y q.1 q.2 m)
    have hle_terms :
        (∑ r ∈ E, p r * M) +
        ∑ i ∈ L, ∑ j ∈ R, (p i * p j * (v j - v i) / C) * M ≤ ∑ r, p r * Y r := by
      rw [h_ident]
      refine add_le_add
        (Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left (inf'_le_chord v Y (spanPairs N k) hSk_ne m hk01_mem) (hp.1.1 r))
        (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_)
      have hij_mem : (i, j) ∈ spanPairs N k :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL_le i hi, hR_gt j hj⟩
      have hwt_nonneg : 0 ≤ p i * p j * (v j - v i) / C :=
        div_nonneg (mul_nonneg (mul_nonneg (hp.1.1 i) (hp.1.1 j))
          (sub_pos.mpr ((hL_lt i hi).trans (hR_gt_m j hj))).le) hCpos.le
      exact mul_le_mul_of_nonneg_left (inf'_le_chord v Y (spanPairs N k) hSk_ne m hij_mem) hwt_nonneg
    calc M = ((∑ r ∈ E, p r) + ∑ i ∈ L, ∑ j ∈ R, (p i * p j * (v j - v i) / C)) * M := by
          rw [h_wtsum, one_mul]
      _ = (∑ r ∈ E, p r * M) +
            ∑ i ∈ L, ∑ j ∈ R, (p i * p j * (v j - v i) / C) * M := by
          simp_rw [add_mul, Finset.sum_mul]
      _ ≤ ∑ r, p r * Y r := hle_terms

/-- `lowerEnv` is affine on every interval `[v k, v (k + 1)]`. -/
private lemma lowerEnv_affine_on_interval {N : ℕ} (hN : 0 < N) {v Y : Fin (N + 1) → ℝ}
    (hv_mono : StrictMono v) (hv0 : v 0 = 0) (hvN : v (Fin.last N) = 1)
    (k : ℕ) (hk : k < N) :
    ∃ a b : ℝ, ∀ m ∈ Icc (v ⟨k, by omega⟩) (v ⟨k + 1, by omega⟩),
      lowerEnv v Y m = a * m + b := by
  classical
  let k0 : Fin (N + 1) := ⟨k, by omega⟩
  let k1 : Fin (N + 1) := ⟨k + 1, by omega⟩
  have hk01 : k0 < k1 := by simp [Fin.lt_def, k0, k1]
  have hvk : v k0 < v k1 := hv_mono hk01
  have hSk_ne : (spanPairs N k).Nonempty := ⟨(k0, k1), by simp [spanPairs, k0, k1]⟩
  let minChord : ℝ → ℝ := fun m => (spanPairs N k).inf' hSk_ne fun p => chord v Y p.1 p.2 m
  have hvm : ∀ j : Fin (N + 1), v j ∈ Icc (0 : ℝ) 1 := fun j =>
    ⟨hv0 ▸ hv_mono.monotone (Fin.zero_le j), hvN ▸ hv_mono.monotone (Fin.le_last j)⟩
  have hI_sub : Icc (v k0) (v k1) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (hvm k0).1 (hvm k1).2
  have heq : ∀ m ∈ Icc (v k0) (v k1), lowerEnv v Y m = minChord m := by
    intro m hm
    apply le_antisymm
    · obtain ⟨⟨i, j⟩, hij_mem, hij_eq⟩ :=
        Finset.exists_mem_eq_inf' hSk_ne (fun p => chord v Y p.1 p.2 m)
      dsimp only [minChord]
      rw [hij_eq]
      have hij_mem' := (Finset.mem_filter.mp hij_mem).2
      have hij_lt : i < j := Nat.lt_of_le_of_lt hij_mem'.1 hij_mem'.2
      have hvi_le : v i ≤ m :=
        (hv_mono.monotone (show i ≤ k0 from hij_mem'.1)).trans hm.1
      have hle_vj : m ≤ v j :=
        hm.2.trans (hv_mono.monotone (show k1 ≤ j from hij_mem'.2))
      have hvij : 0 < v j - v i := sub_pos.mpr (hv_mono hij_lt)
      let q : Fin (N + 1) → ℝ := fun r =>
        if r = i then (v j - m) / (v j - v i)
        else if r = j then (m - v i) / (v j - v i) else 0
      have hq_mem : q ∈ meshLawsWithMean v m := by
        refine ⟨⟨fun r => ?_, ?_⟩, ?_⟩
        · dsimp [q]
          split_ifs
          · exact div_nonneg (sub_nonneg.mpr hle_vj) hvij.le
          · exact div_nonneg (sub_nonneg.mpr hvi_le) hvij.le
          · exact le_rfl
        · rw [sum_two_points i j hij_lt.ne q (fun r hri hrj => by simp [q, hri, hrj])]
          simp only [q, hij_lt.ne.symm, ↓reduceIte]
          field_simp [hvij.ne']
          ring
        · rw [sum_two_points i j hij_lt.ne (fun r => q r * v r)
            (fun r hri hrj => by simp [q, hri, hrj])]
          simp only [q, hij_lt.ne.symm, ↓reduceIte]
          field_simp [hvij.ne']
          ring
      have hsum_eq : ∑ r, q r * Y r = chord v Y i j m := by
        rw [sum_two_points i j hij_lt.ne (fun r => q r * Y r)
          (fun r hri hrj => by simp [q, hri, hrj])]
        simp only [q, hij_lt.ne.symm, ↓reduceIte, chord]
        field_simp [hvij.ne']
      rw [← hsum_eq]
      exact csInf_le (lowerEnv_bddBelow v Y m) ⟨q, hq_mem, rfl⟩
    · exact lowerEnv_ge_minChord hN hv_mono hv0 hvN k hk hSk_ne hm
  have hconc_minChord : ConcaveOn ℝ (Icc (v k0) (v k1)) minChord := by
    refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => Finset.le_inf' hSk_ne _ fun p hp => ?_⟩
    have hpx : minChord x ≤ chord v Y p.1 p.2 x := Finset.inf'_le _ hp
    have hpy : minChord y ≤ chord v Y p.1 p.2 y := Finset.inf'_le _ hp
    calc a • minChord x + b • minChord y
        ≤ a • chord v Y p.1 p.2 x + b • chord v Y p.1 p.2 y := by
          simp only [smul_eq_mul]; gcongr
      _ = chord v Y p.1 p.2 (a • x + b • y) := by
          simp only [smul_eq_mul]; exact (chord_combo v Y p.1 p.2 x y a b hab).symm
  have hconv_I : ConvexOn ℝ (Icc (v k0) (v k1)) (lowerEnv v Y) :=
    (lowerEnv_convexOn hN hv0 hvN).subset hI_sub (convex_Icc _ _)
  have hconc_I : ConcaveOn ℝ (Icc (v k0) (v k1)) (lowerEnv v Y) :=
    hconc_minChord.congr (fun m hm => (heq m hm).symm)
  let g := lowerEnv v Y
  let a : ℝ := (g (v k1) - g (v k0)) / (v k1 - v k0)
  let b : ℝ := g (v k0) - a * v k0
  refine ⟨a, b, fun m hm => ?_⟩
  let t : ℝ := (m - v k0) / (v k1 - v k0)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hm.1) (sub_pos.mpr hvk).le
  have h1t0 : 0 ≤ 1 - t := by
    rw [sub_nonneg]
    exact (div_le_one (sub_pos.mpr hvk)).mpr (sub_le_sub_right hm.2 (v k0))
  have hsum : (1 - t) + t = 1 := by ring
  have hm_eq : (1 - t) • v k0 + t • v k1 = m := by
    simp only [smul_eq_mul, t]
    field_simp [(sub_pos.mpr hvk).ne']
    ring
  have hle : g m ≤ (1 - t) • g (v k0) + t • g (v k1) := by
    rw [← hm_eq]
    exact hconv_I.2 (left_mem_Icc.mpr hvk.le) (right_mem_Icc.mpr hvk.le) h1t0 ht0 hsum
  have hge : (1 - t) • g (v k0) + t • g (v k1) ≤ g m := by
    rw [← hm_eq]
    exact hconc_I.2 (left_mem_Icc.mpr hvk.le) (right_mem_Icc.mpr hvk.le) h1t0 ht0 hsum
  have hlin : (1 - t) • g (v k0) + t • g (v k1) = a * m + b := by
    simp only [smul_eq_mul, t, a, b]
    field_simp [(sub_pos.mpr hvk).ne']
    ring
  linarith

/-- Splitting identity and properties of the two parts for any convex function `g` on `[0, 1]`
minimized at `vstar ∈ [0, 1]`. -/
private lemma convex_min_split {g : ℝ → ℝ} (hg : ConvexOn ℝ (Icc (0 : ℝ) 1) g)
    {vstar : ℝ} (hvstar_mem : vstar ∈ Icc (0 : ℝ) 1) (hvstar_min : IsMinOn g (Icc (0 : ℝ) 1) vstar) :
    AntitoneOn g (Icc 0 vstar) ∧
    MonotoneOn g (Icc vstar 1) ∧
    (∀ ⦃X u : ℝ⦄, 0 ≤ X → X ≤ u → u ≤ 1 →
      IsLeast (g '' Icc X u) (g (max X vstar) + g (min u vstar) - g vstar)) ∧
    MonotoneOn (fun X => g (max X vstar)) (Icc 0 1) ∧
    ConvexOn ℝ (Icc 0 1) (fun X => g (max X vstar)) ∧
    AntitoneOn (fun u => g (min u vstar) - g vstar) (Icc 0 1) ∧
    ConvexOn ℝ (Icc 0 1) (fun u => g (min u vstar) - g vstar) := by
  have hanti : AntitoneOn g (Icc 0 vstar) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hy.2 with rfl | hyv
    · exact hvstar_min ⟨hx.1, hx.2.trans hvstar_mem.2⟩
    · exact hg.le_left_of_right_le'' ⟨hx.1, hx.2.trans hvstar_mem.2⟩ hvstar_mem hxy hyv
        (hvstar_min ⟨hy.1, hy.2.trans hvstar_mem.2⟩)
  have hmono : MonotoneOn g (Icc vstar 1) := by
    intro y hy z hz hyz
    rcases eq_or_lt_of_le hy.1 with rfl | hvy
    · exact hvstar_min ⟨hvstar_mem.1.trans hz.1, hz.2⟩
    · exact hg.le_right_of_left_le'' hvstar_mem ⟨hvstar_mem.1.trans hz.1, hz.2⟩ hvy hyz
        (hvstar_min ⟨hvstar_mem.1.trans hy.1, hy.2⟩)
  have hsplit : ∀ ⦃X u : ℝ⦄, 0 ≤ X → X ≤ u → u ≤ 1 →
      IsLeast (g '' Icc X u) (g (max X vstar) + g (min u vstar) - g vstar) := by
    intro X u hX0 hXu hu1
    rcases le_total vstar X with hvX | hXv
    · have hmax : max X vstar = X := max_eq_left hvX
      have hmin : min u vstar = vstar := min_eq_right (hvX.trans hXu)
      rw [hmax, hmin, add_sub_cancel_right]
      refine ⟨⟨X, ⟨le_rfl, hXu⟩, rfl⟩, ?_⟩
      rintro _ ⟨m, hm, rfl⟩
      exact hmono ⟨hvX, hXu.trans hu1⟩ ⟨hvX.trans hm.1, hm.2.trans hu1⟩ hm.1
    · rcases le_total u vstar with huv | hvu
      · have hmax : max X vstar = vstar := max_eq_right hXv
        have hmin : min u vstar = u := min_eq_left huv
        rw [hmax, hmin, add_sub_cancel_left]
        refine ⟨⟨u, ⟨hXu, le_rfl⟩, rfl⟩, ?_⟩
        rintro _ ⟨m, hm, rfl⟩
        exact hanti ⟨hX0.trans hm.1, hm.2.trans huv⟩ ⟨hX0.trans hXu, huv⟩ hm.2
      · have hmax : max X vstar = vstar := max_eq_right hXv
        have hmin : min u vstar = vstar := min_eq_right hvu
        rw [hmax, hmin, add_sub_cancel_right]
        refine ⟨⟨vstar, ⟨hXv, hvu⟩, rfl⟩, ?_⟩
        rintro _ ⟨m, hm, rfl⟩
        exact hvstar_min ⟨hX0.trans hm.1, hm.2.trans hu1⟩
  have hmaps_max : MapsTo (fun X => max X vstar) (Icc 0 1) (Icc vstar 1) := fun X hX =>
    ⟨le_max_right _ _, max_le hX.2 hvstar_mem.2⟩
  have himg_max : (fun X => max X vstar) '' Icc 0 1 = Icc vstar 1 :=
    Subset.antisymm hmaps_max.image_subset fun y hy =>
      ⟨y, ⟨hvstar_mem.1.trans hy.1, hy.2⟩, max_eq_left hy.1⟩
  have hmaps_min : MapsTo (fun u => min u vstar) (Icc 0 1) (Icc 0 vstar) := fun u hu =>
    ⟨le_min hu.1 hvstar_mem.1, min_le_right _ _⟩
  have himg_min : (fun u => min u vstar) '' Icc 0 1 = Icc 0 vstar :=
    Subset.antisymm hmaps_min.image_subset fun y hy =>
      ⟨y, ⟨hy.1, hy.2.trans hvstar_mem.2⟩, min_eq_left hy.2⟩
  have hmono_max : MonotoneOn (fun X => g (max X vstar)) (Icc 0 1) :=
    hmono.comp (fun _ _ _ _ h => max_le_max_right vstar h) hmaps_max
  have hconv_max_fun : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun X => max X vstar) :=
    (convexOn_id (convex_Icc 0 1)).sup (convexOn_const vstar (convex_Icc 0 1))
  have hconv_max : ConvexOn ℝ (Icc 0 1) (fun X => g (max X vstar)) :=
    ConvexOn.comp
      (by rw [himg_max]; exact hg.subset (Icc_subset_Icc hvstar_mem.1 le_rfl) (convex_Icc vstar 1))
      hconv_max_fun
      (by rw [himg_max]; exact hmono)
  have hanti_min0 : AntitoneOn (fun u => g (min u vstar)) (Icc 0 1) :=
    hanti.comp_MonotoneOn (fun _ _ _ _ h => min_le_min_right vstar h) hmaps_min
  have hanti_min : AntitoneOn (fun u => g (min u vstar) - g vstar) (Icc 0 1) :=
    fun x hx y hy hxy => sub_le_sub_right (hanti_min0 hx hy hxy) (g vstar)
  have hconc_min_fun : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun u => min u vstar) :=
    (concaveOn_id (convex_Icc 0 1)).inf (concaveOn_const vstar (convex_Icc 0 1))
  have hconv_min0 : ConvexOn ℝ (Icc 0 1) (fun u => g (min u vstar)) :=
    ConvexOn.comp_concaveOn
      (by rw [himg_min]; exact hg.subset (Icc_subset_Icc le_rfl hvstar_mem.2) (convex_Icc 0 vstar))
      hconc_min_fun
      (by rw [himg_min]; exact hanti)
  have hconv_min : ConvexOn ℝ (Icc 0 1) (fun u => g (min u vstar) - g vstar) := by
    simpa [sub_eq_add_neg] using hconv_min0.add_const (-g vstar)
  exact ⟨hanti, hmono, hsplit, hmono_max, hconv_max, hanti_min, hconv_min⟩

private lemma mesh_hN : 0 < meshN := by decide

private lemma mesh_strictMono : StrictMono (fun j : Fin (meshN + 1) => meshPoint j.val) := by
  intro a b hab
  simp only [meshPoint]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by norm_num [meshN])

private lemma mesh_v0 : meshPoint (0 : Fin (meshN + 1)).val = 0 := by
  simp [meshPoint]

private lemma mesh_vN : meshPoint (Fin.last meshN).val = 1 := by
  simp [meshPoint, meshN]

private lemma mesh_mem_Icc (j : Fin (meshN + 1)) : meshPoint j.val ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rw [← mesh_v0]; exact mesh_strictMono.monotone (Fin.zero_le j)
  · rw [← mesh_vN]; exact mesh_strictMono.monotone (Fin.le_last j)

end Helpers

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_a3_envelope_split : S_clm_a3_envelope_split := by
  unfold S_clm_a3_envelope_split
  intro Y g
  set v : Fin (meshN + 1) → ℝ := fun j => meshPoint j.val
  have hg_eqOn : Set.EqOn g (lowerEnv v Y) (Set.Icc (0 : ℝ) 1) := by
    intro m hm
    dsimp only [g]
    have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (lowerEnv v Y) :=
      lowerEnv_convexOn mesh_hN mesh_v0 mesh_vN
    have hgc := lowerEnv_greatest_convex mesh_hN mesh_v0 mesh_vN mesh_mem_Icc (Y := Y)
    refine IsGreatest.csSup_eq ⟨⟨lowerEnv v Y, hconv, hgc.1, rfl⟩, ?_⟩
    rintro y ⟨h, hh_conv, hh_le, rfl⟩
    exact hgc.2 h hh_conv hh_le m hm
  have hg_conv_le : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (lowerEnv v Y) :=
    lowerEnv_convexOn mesh_hN mesh_v0 mesh_vN
  have hg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g :=
    hg_conv_le.congr hg_eqOn.symm
  have h_aff_le : ∀ k < meshN, ∃ a b : ℝ,
      ∀ m ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)), lowerEnv v Y m = a * m + b :=
    fun k hk => lowerEnv_affine_on_interval mesh_hN mesh_strictMono mesh_v0 mesh_vN k hk
  have h_aff_g : ∀ k < meshN, ∃ a b : ℝ,
      ∀ r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)), g r = a * r + b := by
    intro k hk
    obtain ⟨a, b, hab⟩ := h_aff_le k hk
    refine ⟨a, b, fun r hr => ?_⟩
    have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := by
      have hk0 := mesh_mem_Icc ⟨k, by omega⟩
      have hk1 := mesh_mem_Icc ⟨k + 1, by omega⟩
      exact ⟨hk0.1.trans hr.1, hr.2.trans hk1.2⟩
    rw [hg_eqOn hr01]
    exact hab r hr
  have h_cont_g : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    have h_ind : ∀ m ≤ meshN, ContinuousOn g (Set.Icc (0 : ℝ) (meshPoint m)) := by
      intro m
      induction m with
      | zero =>
        intro _
        have h0 : meshPoint 0 = 0 := by simp [meshPoint]
        rw [h0, Set.Icc_self]
        exact continuousOn_singleton g 0
      | succ m ih =>
        intro hm
        have hm' : m < meshN := hm
        have h_prev := ih (Nat.le_of_lt hm')
        obtain ⟨a, b, hab⟩ := h_aff_g m hm'
        have h_seg : ContinuousOn g (Set.Icc (meshPoint m) (meshPoint (m + 1))) :=
          ((continuous_const.mul (continuous_id : Continuous (fun x : ℝ => x))).add
            continuous_const).continuousOn.congr (fun x hx => hab x hx)
        have hm0 : 0 ≤ meshPoint m := by simp [meshPoint]; positivity
        have hm1 : meshPoint m ≤ meshPoint (m + 1) := by
          simp [meshPoint]; gcongr; norm_cast; omega
        have hunion :
            Set.Icc (0 : ℝ) (meshPoint m) ∪ Set.Icc (meshPoint m) (meshPoint (m + 1)) =
              Set.Icc (0 : ℝ) (meshPoint (m + 1)) :=
          Set.Icc_union_Icc_eq_Icc hm0 hm1
        rw [← hunion]
        exact h_prev.union_of_isClosed h_seg isClosed_Icc isClosed_Icc
    have hN_pt : meshPoint meshN = 1 := by simp [meshPoint, meshN]
    simpa [hN_pt] using h_ind meshN le_rfl
  have hg_pwl : IsPiecewiseLinearOnMesh g := ⟨h_cont_g, h_aff_g⟩
  have hg_le : ∀ j : Fin (meshN + 1), g (meshPoint j.val) ≤ Y j := by
    intro j
    rw [hg_eqOn (mesh_mem_Icc j)]
    exact (lowerEnv_greatest_convex mesh_hN mesh_v0 mesh_vN mesh_mem_Icc).1 j
  have hg_least : ∀ m ∈ Set.Icc (0 : ℝ) 1,
      IsLeast { e : ℝ | ∃ p : Fin (meshN + 1) → ℝ,
        (∀ j : Fin (meshN + 1), 0 ≤ p j) ∧
        (∑ j : Fin (meshN + 1), p j = 1) ∧
        (∑ j : Fin (meshN + 1), p j * meshPoint j.val = m) ∧
        e = ∑ j : Fin (meshN + 1), p j * Y j } (g m) := by
    intro m hm
    rw [hg_eqOn hm]
    obtain ⟨p, hp, hp_eq⟩ := lowerEnv_attained mesh_hN (v := v) (Y := Y) mesh_v0 mesh_vN hm
    refine ⟨⟨p, hp.1.1, hp.1.2, hp.2, hp_eq.symm⟩, ?_⟩
    rintro e ⟨q, hq0, hq1, hqm, rfl⟩
    exact csInf_le (lowerEnv_bddBelow v Y m) ⟨q, ⟨⟨hq0, hq1⟩, hqm⟩, rfl⟩
  have hg_exists_min :
      ∃ jstar : Fin (meshN + 1), IsMinOn g (Set.Icc (0 : ℝ) 1) (meshPoint jstar.val) := by
    obtain ⟨jstar, hjstar⟩ :=
      lowerEnv_exists_mesh_minimizer mesh_hN mesh_v0 mesh_vN mesh_mem_Icc (Y := Y)
    refine ⟨jstar, fun m hm => ?_⟩
    dsimp only [Set.mem_setOf_eq]
    rw [hg_eqOn (mesh_mem_Icc jstar), hg_eqOn hm]
    exact hjstar hm
  refine ⟨hg_conv, hg_pwl, hg_le, hg_least, hg_exists_min, ?_⟩
  intro jstar vstar hvstar_min part1 part2
  have hvstar_mem : vstar ∈ Set.Icc (0 : ℝ) 1 := mesh_mem_Icc jstar
  obtain ⟨_, _, hsplit, hmono_max, hconv_max, hanti_min, hconv_min⟩ :=
    convex_min_split hg_conv hvstar_mem hvstar_min
  have h_maps_self : Set.MapsTo (fun x => max x vstar) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
    fun x hx => ⟨le_trans hx.1 (le_max_left _ _), max_le hx.2 hvstar_mem.2⟩
  have h_maps_self' : Set.MapsTo (fun u => min u vstar) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
    fun u hu => ⟨le_min hu.1 hvstar_mem.1, (min_le_left _ _).trans hu.2⟩
  have h_pw_max : IsPiecewiseLinearOnMesh part1 := by
    refine ⟨h_cont_g.comp ((continuous_id : Continuous (fun x : ℝ => x)).max
      continuous_const).continuousOn h_maps_self, fun k hk => ?_⟩
    rcases le_or_gt jstar.val k with hjk | hkj
    · have hv_le : vstar ≤ meshPoint k := by
        simpa [vstar, meshPoint] using
          div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hjk) (by positivity)
      obtain ⟨a, b, hab⟩ := h_aff_g k hk
      refine ⟨a, b, fun r hr => ?_⟩
      dsimp only [part1]
      rw [max_eq_left (hv_le.trans hr.1)]
      exact hab r hr
    · have hk1_le : meshPoint (k + 1) ≤ vstar := by
        simpa [vstar, meshPoint] using
          div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hkj) (by positivity)
      refine ⟨0, g vstar, fun r hr => ?_⟩
      dsimp only [part1]
      rw [max_eq_right (hr.2.trans hk1_le), zero_mul, zero_add]
  have h_pw_min : IsPiecewiseLinearOnMesh part2 := by
    refine ⟨(h_cont_g.comp ((continuous_id : Continuous (fun x : ℝ => x)).min
      continuous_const).continuousOn h_maps_self').sub continuousOn_const, fun k hk => ?_⟩
    rcases le_or_gt jstar.val k with hjk | hkj
    · have hv_le : vstar ≤ meshPoint k := by
        simpa [vstar, meshPoint] using
          div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hjk) (by positivity)
      refine ⟨0, 0, fun r hr => ?_⟩
      dsimp only [part2]
      rw [min_eq_right (hv_le.trans hr.1), sub_self, zero_mul, add_zero]
    · have hk1_le : meshPoint (k + 1) ≤ vstar := by
        simpa [vstar, meshPoint] using
          div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hkj) (by positivity)
      obtain ⟨a, b, hab⟩ := h_aff_g k hk
      refine ⟨a, b - g vstar, fun r hr => ?_⟩
      dsimp only [part2]
      rw [min_eq_left (hr.2.trans hk1_le), hab r hr]
      ring
  refine ⟨fun X u hX0 hXu hu1 => ?_, h_pw_max, hmono_max, hconv_max, h_pw_min, hanti_min, hconv_min⟩
  have h := hsplit hX0 hXu hu1
  dsimp only [part1, part2]
  rwa [← add_sub_assoc]

end UL
