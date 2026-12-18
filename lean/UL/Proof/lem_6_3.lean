import UL.Stmt.lem_6_3
import UL.Stmt.lem_4_2
import UL.Stmt.lem_6_2
import TraceSqrt.Trade.SionMinimax
set_option autoImplicit false

namespace UL

namespace Proof_lem_6_3_Race2

open MeasureTheory Set

/-! ### Section 1: Mesh geometry, `meshInterp`, and compact action parameterization -/

private lemma meshN_eq : meshN = 20 := rfl

private lemma meshN_pos_nat : 0 < meshN := by decide

private lemma meshN_pos : (0 : ℝ) < (meshN : ℝ) := by norm_num [meshN_eq]

private lemma meshPoint_zero : meshPoint 0 = 0 := by simp [meshPoint]

private lemma meshPoint_meshN : meshPoint meshN = 1 := by simp [meshPoint, meshN_eq]

private lemma meshPoint_mono {j k : ℕ} (h : j ≤ k) : meshPoint j ≤ meshPoint k :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) meshN_pos.le

private lemma meshPoint_lt {j k : ℕ} (h : j < k) : meshPoint j < meshPoint k :=
  div_lt_div_of_pos_right (Nat.cast_lt.mpr h) meshN_pos

private lemma meshPoint_mem_Icc {k : ℕ} (hk : k ≤ meshN) : meshPoint k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by simpa [meshPoint_zero] using meshPoint_mono (Nat.zero_le k),
   by simpa [meshPoint_meshN] using meshPoint_mono hk⟩

private lemma meshPoint_succ_sub (k : ℕ) :
    meshPoint (k + 1) - meshPoint k = 1 / (meshN : ℝ) := by
  unfold meshPoint; push_cast; ring

private lemma mesh_cover_aux :
    ∀ (m : ℕ) (r : ℝ), 0 ≤ r → r ≤ meshPoint m →
      (m = 0 ∧ r = 0) ∨ ∃ k < m, r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)) := by
  intro m
  induction m with
  | zero =>
    intro r hr0 hrm
    rw [meshPoint_zero] at hrm
    exact Or.inl ⟨rfl, le_antisymm hrm hr0⟩
  | succ m ih =>
    intro r hr0 hrm
    by_cases hle : r ≤ meshPoint m
    · rcases ih r hr0 hle with ⟨rfl, rfl⟩ | ⟨k, hk, hmem⟩
      · exact Or.inr ⟨0, Nat.succ_pos 0, by
          simpa [meshPoint_zero] using (meshPoint_lt (Nat.zero_lt_succ 0)).le⟩
      · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, hmem⟩
    · exact Or.inr ⟨m, Nat.lt_succ_self m, ⟨(lt_of_not_ge hle).le, hrm⟩⟩

private lemma mesh_cover {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k < meshN, r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)) := by
  rcases mesh_cover_aux meshN r hr.1 (by simpa [meshPoint_meshN] using hr.2) with ⟨h0, _⟩ | h
  · simp [meshN_eq] at h0
  · exact h

private lemma deriv_eq_of_eq_affine_on_Icc {Z : ℝ → ℝ} {k : ℕ} {a b : ℝ}
    (haff : ∀ r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)), Z r = a * r + b)
    {r : ℝ} (hr : r ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1))) :
    deriv Z r = a := by
  have hEv : Z =ᶠ[nhds r] fun s => a * s + b :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs => haff s ⟨hs.1.le, hs.2.le⟩
  have hd : HasDerivAt (fun s => a * s + b) a r := by
    simpa using ((hasDerivAt_id r).const_mul a).add_const b
  exact (hd.congr_of_eventuallyEq hEv).deriv

private lemma affine_slope_bounds_of_isControl {t x : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z)
    {k : ℕ} (hk : k < meshN) {a b : ℝ}
    (haff : ∀ r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)), Z r = a * r + b) :
    0 ≤ a ∧ a ≤ x + t := by
  have hlt : meshPoint k < meshPoint (k + 1) := meshPoint_lt (Nat.lt_succ_self k)
  let m : ℝ := (meshPoint k + meshPoint (k + 1)) / 2
  have hm : m ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1)) := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hdm : deriv Z m = a := deriv_eq_of_eq_affine_on_Icc haff hm
  simpa [hdm] using hZ.2.2.2.1 k hk m hm

private lemma meshInterp_eq_on_interval (f : ℕ → ℝ) {k : ℕ} (hk : k < meshN)
    {r : ℝ} (hr : r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1))) :
    meshInterp f r =
      f k * (1 + (k : ℝ) - (meshN : ℝ) * r) + f (k + 1) * ((meshN : ℝ) * r - (k : ℝ)) := by
  unfold meshInterp
  let g : ℕ → ℝ := fun j => f j * max 0 (1 - |((meshN : ℝ) * r - (j : ℝ))|)
  have hr_scaled : (k : ℝ) ≤ (meshN : ℝ) * r ∧ (meshN : ℝ) * r ≤ (k : ℝ) + 1 := by
    have h1 := hr.1
    have h2 := hr.2
    unfold meshPoint at h1 h2
    rw [div_le_iff₀ meshN_pos] at h1
    rw [le_div_iff₀ meshN_pos] at h2
    push_cast at h2
    exact ⟨by linarith, by linarith⟩
  have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (meshN + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_range]
    rcases hj with rfl | rfl <;> omega
  have hzero : ∀ j ∈ Finset.range (meshN + 1), j ∉ ({k, k + 1} : Finset ℕ) → g j = 0 := by
    intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    dsimp [g]
    have habs : 1 ≤ |((meshN : ℝ) * r - (j : ℝ))| := by
      rcases Nat.lt_or_gt_of_ne hj.1 with hjk | hkj
      · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjk
        exact (by linarith [hr_scaled.1] : (1 : ℝ) ≤ (meshN : ℝ) * r - j).trans (le_abs_self _)
      · have hkj1 : k + 1 < j := by omega
        have : (k : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hkj1
        exact (by linarith [hr_scaled.2] : (1 : ℝ) ≤ -((meshN : ℝ) * r - j)).trans (neg_le_abs _)
    rw [max_eq_left (sub_nonpos.mpr habs), mul_zero]
  change ∑ j ∈ Finset.range (meshN + 1), g j = _
  rw [← Finset.sum_subset hsub hzero, Finset.sum_pair (by omega)]
  dsimp [g]
  have hwk : max 0 (1 - |((meshN : ℝ) * r - (k : ℝ))|) = 1 + (k : ℝ) - (meshN : ℝ) * r := by
    rw [abs_of_nonneg (sub_nonneg.mpr hr_scaled.1), max_eq_right (by linarith [hr_scaled.2])]
    ring
  have hwk1 : max 0 (1 - |((meshN : ℝ) * r - ((k + 1 : ℕ) : ℝ))|) =
      (meshN : ℝ) * r - (k : ℝ) := by
    push_cast
    rw [abs_of_nonpos (by linarith [hr_scaled.2]), max_eq_right (by linarith [hr_scaled.1])]
    ring
  rw [hwk, hwk1]

private lemma meshInterp_affine_on_interval (f : ℕ → ℝ) {k : ℕ} (hk : k < meshN)
    {r : ℝ} (hr : r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1))) :
    meshInterp f r =
      ((meshN : ℝ) * (f (k + 1) - f k)) * r + ((k + 1 : ℝ) * f k - (k : ℝ) * f (k + 1)) := by
  rw [meshInterp_eq_on_interval f hk hr]; ring

private lemma meshInterp_meshPoint (f : ℕ → ℝ) {k : ℕ} (hk : k ≤ meshN) :
    meshInterp f (meshPoint k) = f k := by
  unfold meshInterp
  have hkmem : k ∈ Finset.range (meshN + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  rw [Finset.sum_eq_single k]
  · have hzero : (meshN : ℝ) * meshPoint k - (k : ℝ) = 0 := by
      unfold meshPoint; field_simp [meshN_pos.ne']; ring
    simp [hzero]
  · intro j _ hjk
    have harg : (meshN : ℝ) * meshPoint k - (j : ℝ) = (k : ℝ) - (j : ℝ) := by
      unfold meshPoint; field_simp [meshN_pos.ne']
    rw [harg]
    have habs : 1 ≤ |(k : ℝ) - (j : ℝ)| := by
      rcases Nat.lt_or_gt_of_ne hjk with hlt | hgt
      · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        exact (by linarith : (1 : ℝ) ≤ (k : ℝ) - j).trans (le_abs_self _)
      · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
        exact (by linarith : (1 : ℝ) ≤ -((k : ℝ) - j)).trans (neg_le_abs _)
    rw [max_eq_left (sub_nonpos.mpr habs), mul_zero]
  · intro hknot; exact absurd hkmem hknot

private lemma continuous_meshInterp (f : ℕ → ℝ) : Continuous (meshInterp f) := by
  unfold meshInterp; fun_prop

private lemma abs_meshInterp_le (f : ℕ → ℝ) (v : ℝ) :
    |meshInterp f v| ≤ ∑ k ∈ Finset.range (meshN + 1), |f k| := by
  unfold meshInterp
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  have h0 : 0 ≤ max (0 : ℝ) (1 - |(meshN : ℝ) * v - (k : ℝ)|) := le_max_left _ _
  have h1 : max (0 : ℝ) (1 - |(meshN : ℝ) * v - (k : ℝ)|) ≤ 1 :=
    max_le zero_le_one (sub_le_self 1 (abs_nonneg _))
  rw [abs_of_nonneg h0]
  exact mul_le_of_le_one_right (abs_nonneg _) h1

private lemma meshInterp_isPiecewiseLinear (f : ℕ → ℝ) :
    IsPiecewiseLinearOnMesh (meshInterp f) :=
  ⟨(continuous_meshInterp f).continuousOn, fun k hk =>
    ⟨(meshN : ℝ) * (f (k + 1) - f k), (k + 1 : ℝ) * f k - (k : ℝ) * f (k + 1),
      fun _ hr => meshInterp_affine_on_interval f hk hr⟩⟩

private lemma meshInterp_deriv (f : ℕ → ℝ) {k : ℕ} (hk : k < meshN)
    {r : ℝ} (hr : r ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1))) :
    deriv (meshInterp f) r = (meshN : ℝ) * (f (k + 1) - f k) :=
  deriv_eq_of_eq_affine_on_Icc (fun _ hs => meshInterp_affine_on_interval f hk hs) hr

private noncomputable def interpFin (z : Fin (meshN + 1) → ℝ) : ℝ → ℝ :=
  meshInterp (fun k => if hk : k < meshN + 1 then z ⟨k, hk⟩ else 0)

private lemma interpFin_meshPoint (z : Fin (meshN + 1) → ℝ) (k : Fin (meshN + 1)) :
    interpFin z (meshPoint k.val) = z k := by
  unfold interpFin
  rw [meshInterp_meshPoint _ (Nat.lt_succ_iff.mp k.isLt), dif_pos k.isLt]

private lemma interpFin_zero (r : ℝ) : interpFin (fun _ => 0) r = 0 := by
  simp [interpFin, meshInterp]

private lemma continuous_interpFin_apply (r : ℝ) :
    Continuous (fun z : Fin (meshN + 1) → ℝ => interpFin z r) := by
  unfold interpFin meshInterp
  refine continuous_finset_sum _ fun k _ => ?_
  by_cases hk : k < meshN + 1
  · simp only [dif_pos hk]
    exact (continuous_apply (⟨k, hk⟩ : Fin (meshN + 1))).mul continuous_const
  · simp only [dif_neg hk, zero_mul]
    exact continuous_const

private lemma eq_interpFin_of_isPiecewiseLinear {Z : ℝ → ℝ}
    (hZ : IsPiecewiseLinearOnMesh Z) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    interpFin (fun k => Z (meshPoint k.val)) r = Z r := by
  rcases mesh_cover hr with ⟨k, hk, hmem⟩
  rcases hZ.2 k hk with ⟨a, b, haff⟩
  have hk0 : k < meshN + 1 := Nat.lt_succ_of_lt hk
  have hk1 : k + 1 < meshN + 1 := Nat.succ_lt_succ hk
  unfold interpFin
  rw [meshInterp_eq_on_interval _ hk hmem, dif_pos hk0, dif_pos hk1]
  dsimp only
  rw [haff (meshPoint k) ⟨le_rfl, (meshPoint_lt (Nat.lt_succ_self k)).le⟩,
      haff (meshPoint (k + 1)) ⟨(meshPoint_lt (Nat.lt_succ_self k)).le, le_rfl⟩,
      haff r hmem]
  unfold meshPoint
  have hne : (meshN : ℝ) ≠ 0 := meshN_pos.ne'
  push_cast
  field_simp [hne]
  ring

private lemma alg1PredMass_nonneg {V : Type*} [Fintype V] {d : V → ℝ}
    (hd : d ∈ stdSimplex ℝ V) (π : PermanentOrder V) (i : V) :
    0 ≤ alg1PredMass d π i :=
  Finset.sum_nonneg fun j _ => by
    split_ifs
    · exact hd.1 j
    · exact le_rfl

private lemma alg1PredMass_add_le_one {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℝ}
    (hd : d ∈ stdSimplex ℝ V) (π : PermanentOrder V) (i : V) :
    alg1PredMass d π i + d i ≤ 1 := by
  have hdi : d i = ∑ j : V, if j = i then d j else 0 := by simp
  calc alg1PredMass d π i + d i
      = ∑ j : V, ((if π.rank j < π.rank i then d j else 0) + (if j = i then d j else 0)) := by
        rw [Finset.sum_add_distrib, ← hdi]; rfl
    _ ≤ ∑ j : V, d j := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hji : j = i
        · subst hji; simp
        · rw [if_neg hji, add_zero]
          split_ifs
          · exact le_rfl
          · exact hd.1 j
    _ = 1 := hd.2

private lemma continuous_alg1PredMass {V : Type*} [Fintype V]
    (π : PermanentOrder V) (i : V) :
    Continuous (fun d : V → ℝ => alg1PredMass d π i) := by
  unfold alg1PredMass
  refine continuous_finset_sum _ fun j _ => ?_
  by_cases h : π.rank j < π.rank i
  · simp only [if_pos h]; exact continuous_apply j
  · simp only [if_neg h]; exact continuous_const

private abbrev ActionParam (n : ℕ) : Type :=
  (Option (Fin n) → ℝ) ×
    (Option (Fin n) → PermanentOrder (Option (Fin n)) → Fin (meshN + 1) → ℝ)

private def actionSet (n : ℕ) : Set (ActionParam n) :=
  { ξ |
    ξ.1 ∈ stdSimplex ℝ (Option (Fin n)) ∧
    ∀ (i : Option (Fin n)) (π : PermanentOrder (Option (Fin n))),
      ξ.2 i π 0 = 0 ∧
      ξ.2 i π (Fin.last meshN) = ξ.1 i ∧
      (∀ k : Fin meshN,
        0 ≤ ξ.2 i π k.succ - ξ.2 i π k.castSucc ∧
        ξ.2 i π k.succ - ξ.2 i π k.castSucc ≤ (alg1PredMass ξ.1 π i + ξ.1 i) / (meshN : ℝ)) ∧
      (∀ k : Fin (meshN + 1), ξ.1 i * meshPoint k.val ≤ ξ.2 i π k) }

private lemma actionSet_z_mono {n : ℕ} {ξ : ActionParam n} (hξ : ξ ∈ actionSet n)
    (i : Option (Fin n)) (π : PermanentOrder (Option (Fin n))) :
    Monotone (ξ.2 i π) := by
  rintro ⟨ka, hka⟩ ⟨kb, hkb⟩ hab
  change ka ≤ kb at hab
  have hnat : ∀ m (hm : m < meshN + 1), ka ≤ m → ξ.2 i π ⟨ka, hka⟩ ≤ ξ.2 i π ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro _ hle
      obtain rfl : ka = 0 := Nat.le_zero.mp hle
      exact le_rfl
    | succ m ih =>
      intro hm hle
      rcases Nat.lt_or_eq_of_le hle with hlt | rfl
      · have hm' : m < meshN + 1 := Nat.lt_of_succ_lt hm
        have hstep := ((hξ.2 i π).2.2.1 ⟨m, Nat.lt_of_succ_lt_succ hm⟩).1
        have hprev := ih hm' (Nat.lt_succ_iff.mp hlt)
        change 0 ≤ ξ.2 i π ⟨m + 1, hm⟩ - ξ.2 i π ⟨m, hm'⟩ at hstep
        linarith
      · exact le_rfl
  exact hnat kb hkb hab

private lemma actionSet_z_eq_zero_of_d_eq_zero {n : ℕ} {ξ : ActionParam n} (hξ : ξ ∈ actionSet n)
    {i : Option (Fin n)} (hd : ξ.1 i = 0) (π : PermanentOrder (Option (Fin n)))
    (k : Fin (meshN + 1)) : ξ.2 i π k = 0 := by
  have hmono := actionSet_z_mono hξ i π
  have h0 : 0 ≤ ξ.2 i π k := by
    rw [← (hξ.2 i π).1]; exact hmono (Fin.zero_le k)
  have h1 : ξ.2 i π k ≤ 0 := by
    calc ξ.2 i π k ≤ ξ.2 i π (Fin.last meshN) := hmono (Fin.le_last k)
      _ = ξ.1 i := (hξ.2 i π).2.1
      _ = 0 := hd
  exact le_antisymm h1 h0

private lemma actionSet_nonempty_and_isCompact (n : ℕ) :
    (actionSet n).Nonempty ∧ IsCompact (actionSet n) := by
  let V := Option (Fin n)
  let O := PermanentOrder V
  let d₀ : V → ℝ := Pi.single none 1
  let z₀ : V → O → Fin (meshN + 1) → ℝ := fun i _ k => d₀ i * meshPoint k.val
  have hd₀ : d₀ ∈ stdSimplex ℝ V := single_mem_stdSimplex ℝ none
  refine ⟨⟨(d₀, z₀), hd₀, fun i π => ?_⟩, ?_⟩
  · have hx := alg1PredMass_nonneg hd₀ π i
    refine ⟨by simp [z₀, meshPoint_zero], by simp [z₀, meshPoint_meshN], fun k => ?_, fun _ => le_rfl⟩
    have hdiff : z₀ i π k.succ - z₀ i π k.castSucc = d₀ i / (meshN : ℝ) := by
      dsimp [z₀]
      rw [← mul_sub, meshPoint_succ_sub]
      ring
    rw [hdiff]
    refine ⟨div_nonneg (hd₀.1 i) meshN_pos.le, ?_⟩
    exact div_le_div_of_nonneg_right (by linarith) meshN_pos.le
  · let B : Set (ActionParam n) :=
      stdSimplex ℝ V ×ˢ
        Set.pi Set.univ (fun _ : V => Set.pi Set.univ (fun _ : O =>
          Set.pi Set.univ (fun _ : Fin (meshN + 1) => Set.Icc (0 : ℝ) 1)))
    have hB_cpt : IsCompact B :=
      (isCompact_stdSimplex V).prod
        (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
          isCompact_univ_pi fun _ => isCompact_Icc)
    have hsub : actionSet n ⊆ B := by
      intro ξ hξ
      refine ⟨hξ.1, fun i _ π _ k _ => ?_⟩
      have hmono := actionSet_z_mono hξ i π
      refine ⟨by rw [← (hξ.2 i π).1]; exact hmono (Fin.zero_le k), ?_⟩
      calc ξ.2 i π k ≤ ξ.2 i π (Fin.last meshN) := hmono (Fin.le_last k)
        _ = ξ.1 i := (hξ.2 i π).2.1
        _ ≤ 1 := (mem_Icc_of_mem_stdSimplex hξ.1 i).2
    have h_ev_d : ∀ i : V, Continuous (fun ξ : ActionParam n => ξ.1 i) := fun i =>
      (continuous_apply i).comp continuous_fst
    have h_ev_z : ∀ (i : V) (π : O) (k : Fin (meshN + 1)),
        Continuous (fun ξ : ActionParam n => ξ.2 i π k) := fun i π k =>
      (continuous_apply k).comp ((continuous_apply π).comp ((continuous_apply i).comp continuous_snd))
    have h_ev_y : ∀ (i : V) (π : O),
        Continuous (fun ξ : ActionParam n => alg1PredMass ξ.1 π i + ξ.1 i) := fun i π =>
      ((continuous_alg1PredMass π i).comp continuous_fst).add (h_ev_d i)
    have hclosed : IsClosed (actionSet n) := by
      have heq : actionSet n =
          {ξ : ActionParam n | ξ.1 ∈ stdSimplex ℝ V} ∩
          ⋂ i : V, ⋂ π : O,
            ({ξ | ξ.2 i π 0 = 0} ∩
             ({ξ | ξ.2 i π (Fin.last meshN) = ξ.1 i} ∩
              ((⋂ k : Fin meshN,
                {ξ | 0 ≤ ξ.2 i π k.succ - ξ.2 i π k.castSucc} ∩
                {ξ | ξ.2 i π k.succ - ξ.2 i π k.castSucc ≤
                  (alg1PredMass ξ.1 π i + ξ.1 i) / (meshN : ℝ)}) ∩
               (⋂ k : Fin (meshN + 1), {ξ | ξ.1 i * meshPoint k.val ≤ ξ.2 i π k})))) := by
        ext ξ; simp [actionSet, V, O]
      rw [heq]
      refine ((isCompact_stdSimplex V).isClosed.preimage continuous_fst).inter ?_
      refine isClosed_iInter fun i => isClosed_iInter fun π => ?_
      refine (isClosed_eq (h_ev_z i π 0) continuous_const).inter ?_
      refine (isClosed_eq (h_ev_z i π (Fin.last meshN)) (h_ev_d i)).inter ?_
      refine (isClosed_iInter fun k => ?_).inter (isClosed_iInter fun k => ?_)
      · exact (isClosed_le continuous_const ((h_ev_z i π k.succ).sub (h_ev_z i π k.castSucc))).inter
          (isClosed_le ((h_ev_z i π k.succ).sub (h_ev_z i π k.castSucc))
            ((h_ev_y i π).div_const _))
      · exact isClosed_le ((h_ev_d i).mul continuous_const) (h_ev_z i π k)
    exact IsCompact.of_isClosed_subset hB_cpt hclosed hsub

private noncomputable def encodeAction {n : ℕ} (act : SelectionAction n) : ActionParam n :=
  (act.d, fun i π k => if 0 < act.d i then act.Z i π (meshPoint k.val) else 0)

private lemma encodeAction_mem {n : ℕ} (act : SelectionAction n) :
    encodeAction act ∈ actionSet n := by
  refine ⟨act.d_mem_simplex, fun i π => ?_⟩
  by_cases hd : 0 < act.d i
  · have hZ := act.isControl i π hd
    simp only [encodeAction, if_pos hd]
    refine ⟨by simpa [meshPoint_zero] using hZ.2.1,
            by simpa [meshPoint_meshN] using hZ.2.2.1,
            fun k => ?_,
            fun k => hZ.2.2.2.2 (meshPoint k.val) (meshPoint_mem_Icc (Nat.lt_succ_iff.mp k.isLt))⟩
    rcases hZ.1.2 k.val k.isLt with ⟨a, b, haff⟩
    have ha := affine_slope_bounds_of_isControl hZ k.isLt haff
    have h1 := haff (meshPoint k.val) ⟨le_rfl, (meshPoint_lt (Nat.lt_succ_self _)).le⟩
    have h2 := haff (meshPoint (k.val + 1)) ⟨(meshPoint_lt (Nat.lt_succ_self _)).le, le_rfl⟩
    have hdiff : act.Z i π (meshPoint k.succ.val) - act.Z i π (meshPoint k.castSucc.val) =
        a / (meshN : ℝ) := by
      simp only [Fin.val_succ, Fin.val_castSucc, h1, h2]
      have hs := meshPoint_succ_sub k.val
      calc a * meshPoint (k.val + 1) + b - (a * meshPoint k.val + b)
          = a * (meshPoint (k.val + 1) - meshPoint k.val) := by ring
        _ = a * (1 / (meshN : ℝ)) := by rw [hs]
        _ = a / (meshN : ℝ) := by ring
    rw [hdiff]
    exact ⟨div_nonneg ha.1 meshN_pos.le, div_le_div_of_nonneg_right ha.2 meshN_pos.le⟩
  · have hd0 : act.d i = 0 := le_antisymm (not_lt.mp hd) (act.d_mem_simplex.1 i)
    have hx := alg1PredMass_nonneg act.d_mem_simplex π i
    simp [encodeAction, hd0, div_nonneg hx meshN_pos.le]

private noncomputable def decodeAction {n : ℕ} (ξ : ActionParam n) (hξ : ξ ∈ actionSet n) :
    SelectionAction n where
  d := ξ.1
  d_mem_simplex := hξ.1
  Z i π := interpFin (ξ.2 i π)
  isControl i π _ := by
    have hz := hξ.2 i π
    refine ⟨meshInterp_isPiecewiseLinear _, ?_, ?_, ?_, ?_⟩
    · simpa [meshPoint_zero] using (interpFin_meshPoint (ξ.2 i π) 0).trans hz.1
    · simpa [meshPoint_meshN] using (interpFin_meshPoint (ξ.2 i π) (Fin.last meshN)).trans hz.2.1
    · intro k hk r hr
      unfold interpFin
      rw [meshInterp_deriv _ hk hr, dif_pos (Nat.succ_lt_succ hk), dif_pos (Nat.lt_succ_of_lt hk)]
      have hs := hz.2.2.1 ⟨k, hk⟩
      change 0 ≤ ξ.2 i π ⟨k + 1, _⟩ - ξ.2 i π ⟨k, _⟩ ∧
        ξ.2 i π ⟨k + 1, _⟩ - ξ.2 i π ⟨k, _⟩ ≤ (alg1PredMass ξ.1 π i + ξ.1 i) / (meshN : ℝ) at hs
      refine ⟨mul_nonneg meshN_pos.le hs.1, ?_⟩
      have := (le_div_iff₀' meshN_pos).mp hs.2
      linarith
    · intro r hr
      rcases mesh_cover hr with ⟨k, hk, hmem⟩
      have hk0 : k < meshN + 1 := Nat.lt_succ_of_lt hk
      have hk1 : k + 1 < meshN + 1 := Nat.succ_lt_succ hk
      unfold interpFin
      rw [meshInterp_eq_on_interval _ hk hmem, dif_pos hk0, dif_pos hk1]
      set α : ℝ := (meshN : ℝ) * r - (k : ℝ)
      have hα0 : 0 ≤ α := by
        have h1 := hmem.1; unfold meshPoint at h1; rw [div_le_iff₀ meshN_pos] at h1
        dsimp [α]; linarith
      have hα1 : 0 ≤ 1 - α := by
        have h2 := hmem.2; unfold meshPoint at h2; rw [le_div_iff₀ meshN_pos] at h2
        push_cast at h2; dsimp [α]; linarith
      have hlb0 := hz.2.2.2 ⟨k, hk0⟩
      have hlb1 := hz.2.2.2 ⟨k + 1, hk1⟩
      dsimp only at hlb0 hlb1
      have hrew : 1 + (k : ℝ) - (meshN : ℝ) * r = 1 - α := by dsimp [α]; ring
      rw [hrew]
      have hcomb : ξ.1 i * r =
          (ξ.1 i * meshPoint k) * (1 - α) + (ξ.1 i * meshPoint (k + 1)) * α := by
        dsimp [α]; unfold meshPoint; push_cast; field_simp [meshN_pos.ne']; ring
      rw [hcomb]
      exact add_le_add (mul_le_mul_of_nonneg_right hlb0 hα1) (mul_le_mul_of_nonneg_right hlb1 hα0)

private lemma encode_decode {n : ℕ} (ξ : ActionParam n) (hξ : ξ ∈ actionSet n) :
    encodeAction (decodeAction ξ hξ) = ξ := by
  apply Prod.ext
  · rfl
  · funext i π k
    dsimp [encodeAction, decodeAction]
    split_ifs with hd
    · exact interpFin_meshPoint (ξ.2 i π) k
    · have hd0 : ξ.1 i = 0 := le_antisymm (not_lt.mp hd) (hξ.1.1 i)
      exact (actionSet_z_eq_zero_of_d_eq_zero hξ hd0 π k).symm

private lemma interpFin_encodeAction_of_pos {n : ℕ} (act : SelectionAction n)
    (i : Option (Fin n)) (π : PermanentOrder (Option (Fin n))) (hd : 0 < act.d i)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    interpFin ((encodeAction act).2 i π) r = act.Z i π r := by
  have heq : (encodeAction act).2 i π = fun k => act.Z i π (meshPoint k.val) := by
    funext k; simp [encodeAction, hd]
  rw [heq]
  exact eq_interpFin_of_isPiecewiseLinear (act.isControl i π hd).1 hr

private lemma interpFin_encodeAction_of_zero {n : ℕ} (act : SelectionAction n)
    (i : Option (Fin n)) (π : PermanentOrder (Option (Fin n))) (hd : act.d i = 0) (r : ℝ) :
    interpFin ((encodeAction act).2 i π) r = 0 := by
  have heq : (encodeAction act).2 i π = fun _ => 0 := by
    funext k; simp [encodeAction, hd]
  rw [heq, interpFin_zero]

/-! ### Section 2: `CostTable` continuity, global boundedness, and `paperCostTable` at `(0, 0)` -/

private lemma exposureKnotsQ_strictMono : StrictMono exposureKnotsQ := by
  rw [Fin.strictMono_iff_lt_succ]
  intro j
  fin_cases j <;> norm_num [exposureKnotsQ]

private lemma exposureKnot_strictMono : StrictMono exposureKnot := fun _ _ h =>
  Rat.cast_lt.mpr (exposureKnotsQ_strictMono h)

private noncomputable def exposureWeight (j : Fin 12) (q : ℝ) : ℝ :=
  if h0 : j.val = 0 then
    max 0 (min 1 ((exposureKnot 1 - q) / (exposureKnot 1 - exposureKnot 0)))
  else if h11 : j.val = 11 then
    max 0 (min 1 ((q - exposureKnot 10) / (exposureKnot 11 - exposureKnot 10)))
  else
    max 0 (min
      ((q - exposureKnot ⟨j.val - 1, by omega⟩) /
        (exposureKnot j - exposureKnot ⟨j.val - 1, by omega⟩))
      ((exposureKnot ⟨j.val + 1, by omega⟩ - q) /
        (exposureKnot ⟨j.val + 1, by omega⟩ - exposureKnot j)))

private lemma continuous_exposureWeight (j : Fin 12) : Continuous (exposureWeight j) := by
  unfold exposureWeight
  split_ifs <;> fun_prop

private lemma exposureWeight_mem_Icc (j : Fin 12) (q : ℝ) :
    0 ≤ exposureWeight j q ∧ exposureWeight j q ≤ 1 := by
  unfold exposureWeight
  split_ifs with h0 h11
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    by_cases hq : q ≤ exposureKnot j
    · refine (min_le_left _ _).trans ?_
      have hpos : 0 < exposureKnot j - exposureKnot ⟨j.val - 1, by omega⟩ :=
        sub_pos.mpr (exposureKnot_strictMono (show (⟨j.val - 1, by omega⟩ : Fin 12) < j by
          change j.val - 1 < j.val; omega))
      exact (div_le_one hpos).mpr (by linarith)
    · refine (min_le_right _ _).trans ?_
      have hpos : 0 < exposureKnot ⟨j.val + 1, by omega⟩ - exposureKnot j :=
        sub_pos.mpr (exposureKnot_strictMono (show j < (⟨j.val + 1, by omega⟩ : Fin 12) by
          change j.val < j.val + 1; omega))
      exact (div_le_one hpos).mpr (by linarith)

private lemma exists_exposureKnot_interval {q : ℝ}
    (hlo : exposureKnot 0 ≤ q) (hhi : q < exposureKnot 11) :
    ∃ m : Fin 11, exposureKnot m.castSucc ≤ q ∧ q < exposureKnot m.succ := by
  have haux : ∀ k (hk : k ≤ 11), q < exposureKnot ⟨k, by omega⟩ →
      ∃ m : Fin 11, exposureKnot m.castSucc ≤ q ∧ q < exposureKnot m.succ := by
    intro k
    induction k with
    | zero =>
      intro _ hlt
      exact absurd (lt_of_le_of_lt hlo hlt) (lt_irrefl _)
    | succ k ih =>
      intro hk hlt
      by_cases hprev : q < exposureKnot ⟨k, by omega⟩
      · exact ih (by omega) hprev
      · exact ⟨⟨k, by omega⟩, not_lt.mp hprev, hlt⟩
  exact haux 11 le_rfl hhi

private lemma exposureWeight_eq_zero_of_le_prev {j : Fin 12} (h0 : j.val ≠ 0) {q : ℝ}
    (hq : q ≤ exposureKnot ⟨j.val - 1, by omega⟩) : exposureWeight j q = 0 := by
  unfold exposureWeight
  rw [dif_neg h0]
  split_ifs with h11
  · have hj : (⟨j.val - 1, by omega⟩ : Fin 12) = 10 := by ext; simp [h11]
    rw [hj] at hq
    have hpos : 0 < exposureKnot 11 - exposureKnot 10 :=
      sub_pos.mpr (exposureKnot_strictMono (by decide))
    exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le))
  · have hpos : 0 < exposureKnot j - exposureKnot ⟨j.val - 1, by omega⟩ :=
      sub_pos.mpr (exposureKnot_strictMono (show (⟨j.val - 1, by omega⟩ : Fin 12) < j by
        change j.val - 1 < j.val; omega))
    exact max_eq_left ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le))

private lemma exposureWeight_eq_zero_of_next_le {j : Fin 12} (h11 : j.val ≠ 11) {q : ℝ}
    (hq : exposureKnot ⟨j.val + 1, by omega⟩ ≤ q) : exposureWeight j q = 0 := by
  unfold exposureWeight
  split_ifs with h0
  · have hj : (⟨j.val + 1, by omega⟩ : Fin 12) = 1 := by ext; simp [h0]
    rw [hj] at hq
    have hpos : 0 < exposureKnot 1 - exposureKnot 0 :=
      sub_pos.mpr (exposureKnot_strictMono (by decide))
    exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le))
  · have hpos : 0 < exposureKnot ⟨j.val + 1, by omega⟩ - exposureKnot j :=
      sub_pos.mpr (exposureKnot_strictMono (show j < (⟨j.val + 1, by omega⟩ : Fin 12) by
        change j.val < j.val + 1; omega))
    exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le))

private lemma exposureInterp_eq_sum (g : Fin 12 → ℝ) (q : ℝ) :
    exposureInterp g q = ∑ j : Fin 12, exposureWeight j q * g j := by
  unfold exposureInterp
  by_cases hle0 : q ≤ exposureKnot 0
  · rw [if_pos hle0, Finset.sum_eq_single (0 : Fin 12)]
    · have hpos : 0 < exposureKnot 1 - exposureKnot 0 :=
        sub_pos.mpr (exposureKnot_strictMono (by decide))
      have hge1 : 1 ≤ (exposureKnot 1 - q) / (exposureKnot 1 - exposureKnot 0) :=
        (one_le_div hpos).mpr (by linarith)
      simp [exposureWeight, min_eq_left hge1]
    · intro j _ hj0
      have hjv : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
      have hq : q ≤ exposureKnot ⟨j.val - 1, by omega⟩ :=
        hle0.trans (exposureKnot_strictMono.monotone (Fin.zero_le _))
      rw [exposureWeight_eq_zero_of_le_prev hjv hq, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hle0]
    by_cases hge11 : exposureKnot 11 ≤ q
    · rw [if_pos hge11, Finset.sum_eq_single (11 : Fin 12)]
      · have hpos : 0 < exposureKnot 11 - exposureKnot 10 :=
          sub_pos.mpr (exposureKnot_strictMono (by decide))
        have hge1 : 1 ≤ (q - exposureKnot 10) / (exposureKnot 11 - exposureKnot 10) :=
          (one_le_div hpos).mpr (by linarith)
        simp [exposureWeight, min_eq_left hge1]
      · intro j _ hj11
        have hjv : j.val ≠ 11 := fun h => hj11 (Fin.ext h)
        have hq : exposureKnot ⟨j.val + 1, by omega⟩ ≤ q :=
          (exposureKnot_strictMono.monotone (show (⟨j.val + 1, by omega⟩ : Fin 12) ≤ 11 by
            change j.val + 1 ≤ 11; omega)).trans hge11
        rw [exposureWeight_eq_zero_of_next_le hjv hq, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hge11]
      obtain ⟨m, hm1, hm2⟩ := exists_exposureKnot_interval (not_le.mp hle0).le (not_le.mp hge11)
      have hlhs : (∑ j : Fin 11,
          if exposureKnot j.castSucc ≤ q ∧ q < exposureKnot j.succ then
            (1 - (q - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc)) *
              g j.castSucc +
            (q - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc) *
              g j.succ
          else 0) =
          (1 - (q - exposureKnot m.castSucc) / (exposureKnot m.succ - exposureKnot m.castSucc)) *
            g m.castSucc +
          (q - exposureKnot m.castSucc) / (exposureKnot m.succ - exposureKnot m.castSucc) *
            g m.succ := by
        rw [Finset.sum_eq_single m]
        · rw [if_pos ⟨hm1, hm2⟩]
        · intro j _ hjm
          rw [if_neg]
          rintro ⟨hj1, hj2⟩
          rcases lt_or_gt_of_ne hjm with hlt | hgt
          · have : j.succ ≤ m.castSucc := by change j.val + 1 ≤ m.val; exact hlt
            exact not_lt_of_ge ((exposureKnot_strictMono.monotone this).trans hm1) hj2
          · have : m.succ ≤ j.castSucc := by change m.val + 1 ≤ j.val; exact hgt
            exact not_lt_of_ge ((exposureKnot_strictMono.monotone this).trans hj1) hm2
        · intro h; exact absurd (Finset.mem_univ _) h
      have hpos : 0 < exposureKnot m.succ - exposureKnot m.castSucc :=
        sub_pos.mpr (exposureKnot_strictMono Fin.castSucc_lt_succ)
      have hne_pair : m.castSucc ≠ m.succ := Fin.castSucc_lt_succ.ne
      have hrhs : ∑ j : Fin 12, exposureWeight j q * g j =
          exposureWeight m.castSucc q * g m.castSucc + exposureWeight m.succ q * g m.succ := by
        rw [← Finset.sum_subset (Finset.subset_univ ({m.castSucc, m.succ} : Finset (Fin 12))),
            Finset.sum_pair hne_pair]
        intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hne1 : j.val ≠ m.val := fun h => hj.1 (Fin.ext h)
        have hne2 : j.val ≠ m.val + 1 := fun h => hj.2 (Fin.ext h)
        by_cases hlt : j.val < m.val
        · have hj11 : j.val ≠ 11 := by omega
          have hq : exposureKnot ⟨j.val + 1, by omega⟩ ≤ q :=
            (exposureKnot_strictMono.monotone (show (⟨j.val + 1, by omega⟩ : Fin 12) ≤ m.castSucc by
              change j.val + 1 ≤ m.val; omega)).trans hm1
          rw [exposureWeight_eq_zero_of_next_le hj11 hq, zero_mul]
        · have hj0 : j.val ≠ 0 := by omega
          have hq : q ≤ exposureKnot ⟨j.val - 1, by omega⟩ :=
            hm2.le.trans (exposureKnot_strictMono.monotone
              (show m.succ ≤ (⟨j.val - 1, by omega⟩ : Fin 12) by
                change m.val + 1 ≤ j.val - 1; omega))
          rw [exposureWeight_eq_zero_of_le_prev hj0 hq, zero_mul]
      have hwm0 : exposureWeight m.castSucc q =
          1 - (q - exposureKnot m.castSucc) / (exposureKnot m.succ - exposureKnot m.castSucc) := by
        have hfrac : (exposureKnot m.succ - q) / (exposureKnot m.succ - exposureKnot m.castSucc) =
            1 - (q - exposureKnot m.castSucc) / (exposureKnot m.succ - exposureKnot m.castSucc) := by
          field_simp [hpos.ne']; ring
        have h0le : 0 ≤ (exposureKnot m.succ - q) / (exposureKnot m.succ - exposureKnot m.castSucc) :=
          div_nonneg (by linarith) hpos.le
        have hle1 : (exposureKnot m.succ - q) / (exposureKnot m.succ - exposureKnot m.castSucc) ≤ 1 :=
          (div_le_one hpos).mpr (by linarith)
        rw [← hfrac]
        unfold exposureWeight
        by_cases hm0 : m.castSucc.val = 0
        · rw [dif_pos hm0]
          have hc : m.castSucc = 0 := Fin.ext hm0
          have hs : m.succ = 1 := Fin.ext (by change m.val + 1 = 1; change m.val = 0 at hm0; omega)
          rw [hc, hs] at h0le hle1 ⊢
          rw [min_eq_right hle1, max_eq_right h0le]
        · have hm11 : m.castSucc.val ≠ 11 := by change m.val ≠ 11; omega
          rw [dif_neg hm0, dif_neg hm11]
          have hs : (⟨m.castSucc.val + 1, by omega⟩ : Fin 12) = m.succ := Fin.ext rfl
          have hposL : 0 < exposureKnot m.castSucc - exposureKnot ⟨m.castSucc.val - 1, by omega⟩ :=
            sub_pos.mpr (exposureKnot_strictMono
              (show (⟨m.castSucc.val - 1, by omega⟩ : Fin 12) < m.castSucc by
                change m.val - 1 < m.val; change m.val ≠ 0 at hm0; omega))
          have hgeL : 1 ≤ (q - exposureKnot ⟨m.castSucc.val - 1, by omega⟩) /
              (exposureKnot m.castSucc - exposureKnot ⟨m.castSucc.val - 1, by omega⟩) :=
            (one_le_div hposL).mpr (by linarith)
          rw [hs, min_eq_right (hle1.trans hgeL), max_eq_right h0le]
      have hwm1 : exposureWeight m.succ q =
          (q - exposureKnot m.castSucc) / (exposureKnot m.succ - exposureKnot m.castSucc) := by
        have h0le : 0 ≤ (q - exposureKnot m.castSucc) / (exposureKnot m.succ - exposureKnot m.castSucc) :=
          div_nonneg (by linarith) hpos.le
        have hle1 : (q - exposureKnot m.castSucc) / (exposureKnot m.succ - exposureKnot m.castSucc) ≤ 1 :=
          (div_le_one hpos).mpr (by linarith)
        unfold exposureWeight
        have hs0 : m.succ.val ≠ 0 := by simp
        rw [dif_neg hs0]
        by_cases hs11 : m.succ.val = 11
        · rw [dif_pos hs11]
          have hc : m.castSucc = 10 := Fin.ext (by change m.val = 10; change m.val + 1 = 11 at hs11; omega)
          have hs : m.succ = 11 := Fin.ext hs11
          rw [hc, hs] at h0le hle1 ⊢
          rw [min_eq_right hle1, max_eq_right h0le]
        · rw [dif_neg hs11]
          have hc : (⟨m.succ.val - 1, by omega⟩ : Fin 12) = m.castSucc :=
            Fin.ext (by simp)
          have hposR : 0 < exposureKnot ⟨m.succ.val + 1, by omega⟩ - exposureKnot m.succ :=
            sub_pos.mpr (exposureKnot_strictMono
              (show m.succ < (⟨m.succ.val + 1, by omega⟩ : Fin 12) by
                change m.val + 1 < m.val + 1 + 1; omega))
          have hgeR : 1 ≤ (exposureKnot ⟨m.succ.val + 1, by omega⟩ - q) /
              (exposureKnot ⟨m.succ.val + 1, by omega⟩ - exposureKnot m.succ) :=
            (one_le_div hposR).mpr (by linarith)
          rw [hc, min_eq_left (hle1.trans hgeR), max_eq_right h0le]
      dsimp only
      rw [hlhs, hrhs, hwm0, hwm1]

private lemma continuous_costTable_eval (T : CostTable) (τ : Fin 4) (e : Fin 2) :
    Continuous (fun p : ℝ × ℝ => T.eval τ e p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => T.eval τ e p.1 p.2) =
      fun p => ∑ j : Fin 12, exposureWeight j p.1 * T.evalAtKnot τ e j p.2 := by
    funext p; exact exposureInterp_eq_sum _ _
  rw [heq]
  refine continuous_finset_sum _ fun j _ => ?_
  exact ((continuous_exposureWeight j).comp continuous_fst).mul
    ((continuous_meshInterp _).comp continuous_snd)

private lemma continuous_costTable_evalBaseline (T : CostTable) :
    Continuous T.evalBaseline := by
  have heq : T.evalBaseline = fun q => ∑ j : Fin 12, exposureWeight j q * T.a j := by
    funext q; exact exposureInterp_eq_sum _ _
  rw [heq]
  exact continuous_finset_sum _ fun j _ => (continuous_exposureWeight j).mul continuous_const

private lemma costTable_eval_bdd (T : CostTable) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (τ : Fin 4) (e : Fin 2) (q v : ℝ), |T.eval τ e q v| ≤ M := by
  let M : ℝ := ∑ τ : Fin 4, ∑ e : Fin 2, ∑ j : Fin 12,
    ∑ k ∈ Finset.range (meshN + 1), |if hk : k < 21 then T.F τ e j ⟨k, hk⟩ else 0|
  refine ⟨M, ?_, fun τ e q v => ?_⟩
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  · have h1 : |T.eval τ e q v| ≤
        ∑ j : Fin 12, ∑ k ∈ Finset.range (meshN + 1),
          |if hk : k < 21 then T.F τ e j ⟨k, hk⟩ else 0| := by
      unfold CostTable.eval
      rw [exposureInterp_eq_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_of_nonneg (exposureWeight_mem_Icc j q).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (exposureWeight_mem_Icc j q).2).trans
        (abs_meshInterp_le _ v)
    refine h1.trans ?_
    have h2 : (∑ j : Fin 12, ∑ k ∈ Finset.range (meshN + 1),
          |if hk : k < 21 then T.F τ e j ⟨k, hk⟩ else 0|) ≤
        ∑ e' : Fin 2, ∑ j : Fin 12, ∑ k ∈ Finset.range (meshN + 1),
          |if hk : k < 21 then T.F τ e' j ⟨k, hk⟩ else 0| :=
      Finset.single_le_sum (f := fun e' : Fin 2 => ∑ j : Fin 12, ∑ k ∈ Finset.range (meshN + 1),
          |if hk : k < 21 then T.F τ e' j ⟨k, hk⟩ else 0|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ e)
    refine h2.trans ?_
    exact Finset.single_le_sum (f := fun τ' : Fin 4 => ∑ e' : Fin 2, ∑ j : Fin 12,
        ∑ k ∈ Finset.range (meshN + 1),
          |if hk : k < 21 then T.F τ' e' j ⟨k, hk⟩ else 0|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ τ)

private lemma paperCostRows_head_zero (r : Fin 8) :
    (paperCostRows.getD r.val []).getD 0 0 = 0 := by
  fin_cases r <;> rfl

private lemma paperCostTable_F_zero_zero (τ : Fin 4) (e : Fin 2) :
    paperCostTable.F τ e 0 0 = 0 := by
  have hr : (paperCostRows.getD (0 * 8 + τ.val * 2 + e.val) []).getD 0 0 = 0 :=
    paperCostRows_head_zero ⟨0 * 8 + τ.val * 2 + e.val, by omega⟩
  simp only [paperCostTable, paperEntry, Fin.val_zero, hr, Int.cast_zero, zero_div, Rat.cast_zero]

private lemma paperCostTable_eval_zero_zero (τ : Fin 4) (e : Fin 2) :
    paperCostTable.eval τ e 0 0 = 0 := by
  have h0 : exposureKnot 0 = 0 := by norm_num [exposureKnot, exposureKnotsQ]
  unfold CostTable.eval exposureInterp
  rw [if_pos (by linarith : (0 : ℝ) ≤ exposureKnot 0)]
  unfold CostTable.evalAtKnot
  dsimp only
  have hm := meshInterp_meshPoint
    (fun k => if hk : k < 21 then paperCostTable.F τ e 0 ⟨k, hk⟩ else 0) (Nat.zero_le meshN)
  rw [meshPoint_zero] at hm
  rw [hm]
  dsimp only
  rw [dif_pos (by norm_num)]
  exact paperCostTable_F_zero_zero τ e

/-! ### Section 3: Selection-layer invariants and conditional independence of keys -/

private local instance instFintypeStepRecord (n : ℕ) : Fintype (StepRecord n) :=
  Fintype.ofEquiv _ (StepRecord.equivProd n).symm

private local instance instCountableVertexRecord (n : ℕ) : Countable (VertexRecord n) :=
  Countable.of_equiv _ (VertexRecord.equivProd n).symm

private local instance instMeasurableSpaceOptionOptionFin (n : ℕ) :
    MeasurableSpace (Option (Option (Fin n))) := ⊤

private local instance instDiscreteMeasurableSpaceOptionOptionFin (n : ℕ) :
    DiscreteMeasurableSpace (Option (Option (Fin n))) := inferInstance

private lemma uniformUnitMeasure_isProbabilityMeasure :
    IsProbabilityMeasure uniformUnitMeasure :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])

private lemma keyMeasure_isProbabilityMeasure (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasure V) := by
  haveI := uniformUnitMeasure_isProbabilityMeasure
  dsimp [keyMeasure]
  infer_instance

private lemma condProb_mem_Icc {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H : Ω → α) (h : α) (E : Set Ω) :
    condProb μ H h E ∈ Set.Icc (0 : ℝ) 1 := by
  unfold condProb
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  by_cases h0 : μ {ω | H ω = h} = 0
  · simp [ProbabilityTheory.cond, h0]
  · haveI : IsProbabilityMeasure (ProbabilityTheory.cond μ {ω | H ω = h}) :=
      ProbabilityTheory.cond_isProbabilityMeasure h0
    have hle : ProbabilityTheory.cond μ {ω | H ω = h} E ≤ 1 := by
      simpa using measure_mono (μ := ProbabilityTheory.cond μ {ω | H ω = h}) (Set.subset_univ E)
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one

private lemma measurable_keyClassOfKey : Measurable keyClassOfKey := by
  unfold keyClassOfKey
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const

private lemma measurable_permanentOrderOfKeys {V : Type*} [Fintype V] :
    Measurable (permanentOrderOfKeys (V := V)) := by
  classical
  refine measurable_to_countable' fun π => ?_
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hchar : {θ : V → ℝ | permanentOrderOfKeys θ = π} =
      (⋂ i : V, {θ : V → ℝ | keyClassOfKey (θ i) = π.keyClass i}) ∩
      (⋂ j : V, ⋂ i : V,
        if π.rank j < π.rank i then
          {θ : V → ℝ | θ j < θ i ∨ (θ j = θ i ∧ e₀ j < e₀ i)}
        else Set.univ) := by
    ext θ
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    let f : V → Lex (ℝ × Fin (Fintype.card V)) := fun v => toLex (θ v, e₀ v)
    have h_inj : Function.Injective f := fun a b hab =>
      e₀.injective (Prod.ext_iff.mp (ofLex.injective hab)).2
    letI : LinearOrder V := LinearOrder.lift' f h_inj
    let iso : Fin (Fintype.card V) ≃o V := monoEquivOfFin V rfl
    constructor
    · intro h
      have hkc : keyClassOfKeys θ = π.keyClass := congrArg PermanentOrder.keyClass h
      have hrk : iso.toEquiv.symm = π.rank := congrArg PermanentOrder.rank h
      refine ⟨fun i => congrFun hkc i, fun j i => ?_⟩
      split_ifs with hij
      · have hlt : j < i := by
          have := iso.strictMono (by simpa [hrk] using hij : iso.toEquiv.symm j < iso.toEquiv.symm i)
          simpa using this
        exact Prod.Lex.lt_iff.mp hlt
      · trivial
    · rintro ⟨hkc, hord⟩
      have hmono : StrictMono (π.rank.symm : Fin (Fintype.card V) → V) := by
        intro a b hab
        have hlex := hord (π.rank.symm a) (π.rank.symm b)
        rw [if_pos (by simpa using hab)] at hlex
        exact Prod.Lex.lt_iff.mpr hlex
      let πiso : Fin (Fintype.card V) ≃o V :=
        { toEquiv := π.rank.symm, map_rel_iff' := fun {a b} => hmono.le_iff_le }
      have hiso_eq : πiso = iso := by
        have hlt_eq : ∀ k : ℕ, (hk : k < Fintype.card V) → πiso ⟨k, hk⟩ = iso ⟨k, hk⟩ := by
          intro k
          induction k using Nat.strong_induction_on with
          | h k ih =>
            intro hk
            rcases lt_trichotomy (πiso ⟨k, hk⟩) (iso ⟨k, hk⟩) with hlt | heq | hgt
            · set j := iso.symm (πiso ⟨k, hk⟩)
              have hj_lt : j.val < k := by
                have : j < ⟨k, hk⟩ := by simpa [j] using iso.symm.strictMono hlt
                exact this
              have hsame : πiso j = iso j := ih j.val hj_lt j.isLt
              have hcontra : j = ⟨k, hk⟩ := πiso.injective (hsame.trans (by simp [j]))
              exact absurd (congrArg Fin.val hcontra) (ne_of_lt hj_lt)
            · exact heq
            · set j := πiso.symm (iso ⟨k, hk⟩)
              have hj_lt : j.val < k := by
                have : j < ⟨k, hk⟩ := by simpa [j] using πiso.symm.strictMono hgt
                exact this
              have hsame : πiso j = iso j := ih j.val hj_lt j.isLt
              have hcontra : j = ⟨k, hk⟩ := iso.injective (hsame.symm.trans (by simp [j]))
              exact absurd (congrArg Fin.val hcontra) (ne_of_lt hj_lt)
        ext x; exact hlt_eq x.val x.isLt
      have hrk_eq : iso.toEquiv.symm = π.rank := by
        refine Equiv.ext fun v => ?_
        have h1 : iso.symm v = πiso.symm v := by rw [hiso_eq]
        change iso.symm v = π.rank v
        rw [h1]
        exact πiso.symm_apply_eq.mpr (by simp [πiso])
      have hkc_eq : keyClassOfKeys θ = π.keyClass := funext hkc
      cases π
      change ({ rank := iso.toEquiv.symm, keyClass := keyClassOfKeys θ, mono := _ } :
        PermanentOrder V) = _
      congr 1
  change MeasurableSet {θ : V → ℝ | permanentOrderOfKeys θ = π}
  rw [hchar]
  refine (MeasurableSet.iInter fun i =>
    (measurable_keyClassOfKey.comp (measurable_pi_apply i)) (MeasurableSet.singleton _)).inter ?_
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun i => ?_
  split_ifs
  · exact (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)).union
      ((measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)).inter
        (MeasurableSet.const _))
  · exact MeasurableSet.univ

private lemma measurable_condProb_discrete {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    (μ : Measure Ω) (H : Ω → α) (hH : Measurable H) (E : Set Ω) :
    Measurable (fun ω => condProb μ H (H ω) E) :=
  (measurable_of_countable (fun h => condProb μ H h E)).comp hH

private lemma measurable_condQuantile_step {n : ℕ} (st : SelectionState n)
    (i : Option (Fin n)) (S : Finset ℝ) (hS : ∀ ω, st.value ω i ∈ S)
    (hval : letI := st.instMeasurableSpace; Measurable (fun ω => st.value ω i))
    (hrec : letI := st.instMeasurableSpace; Measurable (fun ω => st.record ω i)) :
    letI := st.instMeasurableSpace
    Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
      st.condQuantile i q.1 (q.2.1 i)) := by
  letI := st.instMeasurableSpace
  let f : VertexRecord n × ℝ → ℝ := fun q =>
    condProb st.μ (fun ω' => st.record ω' i) q.1 {ω' | st.value ω' i < q.2}
  let g : VertexRecord n × ℝ → ℝ := fun q =>
    condProb st.μ (fun ω' => st.record ω' i) q.1 {ω' | st.value ω' i = q.2}
  have hf : Measurable (fun ω => f (st.record ω i, st.value ω i)) := by
    have : (fun ω => f (st.record ω i, st.value ω i)) =
        fun ω => ∑ r ∈ S, if st.value ω i = r then
          condProb st.μ (fun ω' => st.record ω' i) (st.record ω i) {ω' | st.value ω' i < r}
        else 0 := by
      ext ω; rw [Finset.sum_eq_single (st.value ω i)]
      · simp [f]
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (hS ω) h
    rw [this]
    exact Finset.measurable_sum S fun r _ =>
      Measurable.ite (measurableSet_eq_fun hval measurable_const)
        (measurable_condProb_discrete st.μ _ hrec _) measurable_const
  have hg : Measurable (fun ω => g (st.record ω i, st.value ω i)) := by
    have : (fun ω => g (st.record ω i, st.value ω i)) =
        fun ω => ∑ r ∈ S, if st.value ω i = r then
          condProb st.μ (fun ω' => st.record ω' i) (st.record ω i) {ω' | st.value ω' i = r}
        else 0 := by
      ext ω; rw [Finset.sum_eq_single (st.value ω i)]
      · simp [g]
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (hS ω) h
    rw [this]
    exact Finset.measurable_sum S fun r _ =>
      Measurable.ite (measurableSet_eq_fun hval measurable_const)
        (measurable_condProb_discrete st.μ _ hrec _) measurable_const
  have h1 : Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) => q.1) :=
    measurable_fst
  have h2 : Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) => q.2.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  exact (hf.comp h1).add (h2.mul (hg.comp h1))

private noncomputable def stepCondQuantile {n : ℕ} (st : SelectionState n)
    (v : Option (Fin n) → ℝ) (r : Option (Fin n) → VertexRecord n)
    (j : Option (Fin n)) (ξj : ℝ) : ℝ :=
  condProb st.μ (fun ω' => st.record ω' j) (r j) {ω' | st.value ω' j < v j} +
    ξj * condProb st.μ (fun ω' => st.record ω' j) (r j) {ω' | st.value ω' j = v j}

private noncomputable def stepEntryBit {n : ℕ} (st : SelectionState n) (act : SelectionAction n)
    (π : PermanentOrder (Option (Fin n)))
    (v : Option (Fin n) → ℝ) (r : Option (Fin n) → VertexRecord n)
    (ξ ζ : Option (Fin n) → ℝ) (j : Option (Fin n)) : Bool :=
  open Classical in
  if 0 < act.d j then
    let x := alg1PredMass act.d π j
    let y := x + act.d j
    let U := stepCondQuantile st v r j (ξ j)
    if ζ j < deriv (act.Z j π) U / y then true else false
  else false

private noncomputable def stepWinner {n : ℕ} (st : SelectionState n) (act : SelectionAction n)
    (π : PermanentOrder (Option (Fin n)))
    (v : Option (Fin n) → ℝ) (r : Option (Fin n) → VertexRecord n)
    (ξ ζ : Option (Fin n) → ℝ) : Option (Option (Fin n)) :=
  π.scanOrder.foldl (fun cur j => if stepEntryBit st act π v r ξ ζ j then some j else cur) none

private noncomputable def stepValue {n : ℕ} (st : SelectionState n) (a : Arrival n)
    (act : SelectionAction n) (π : PermanentOrder (Option (Fin n)))
    (v : Option (Fin n) → ℝ) (r : Option (Fin n) → VertexRecord n)
    (k : (Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) : Option (Fin n) → ℝ :=
  fun j => if stepWinner st act π v r k.1 k.2 = some j then max (v j) (vertexWeight a j) else v j

private noncomputable def stepRecord {n : ℕ} (st : SelectionState n)
    (act : SelectionAction n) (π : PermanentOrder (Option (Fin n)))
    (v : Option (Fin n) → ℝ) (r : Option (Fin n) → VertexRecord n)
    (k : (Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) : Option (Fin n) → VertexRecord n :=
  fun j => ⟨(r j).order,
    (r j).steps ++ [⟨alg1EntryBefore π (stepEntryBit st act π v r k.1 k.2) j,
      alg1EarlierWinner π (stepWinner st act π v r k.1 k.2) j⟩]⟩

private structure StateInv {n : ℕ} (st : SelectionState n)
    (history : List (Arrival n × SelectionAction n)) : Prop where
  measurable_keys :
    letI := st.instMeasurableSpace; Measurable st.keys
  measurable_order :
    letI := st.instMeasurableSpace; Measurable st.order
  measurable_value :
    letI := st.instMeasurableSpace; ∀ i, Measurable (fun ω => st.value ω i)
  measurable_record :
    letI := st.instMeasurableSpace; ∀ i, Measurable (fun ω => st.record ω i)
  record_order :
    ∀ i ω, (st.record ω i).order = st.order ω
  value_mem :
    ∀ i ω, st.value ω i = 0 ∨ ∃ p ∈ history, st.value ω i = vertexWeight p.1 i
  record_fin :
    ∃ Sr : Finset (VertexRecord n), ∀ i ω, st.record ω i ∈ Sr
  order_measure :
    ∀ π : PermanentOrder (Option (Fin n)),
      st.μ {ω | st.order ω = π} =
        keyMeasure (Option (Fin n)) {θ | permanentOrderOfKeys θ = π}
  keys_indep :
    ∀ (π : PermanentOrder (Option (Fin n)))
      (v : Option (Fin n) → ℝ) (r : Option (Fin n) → VertexRecord n)
      (E : Set (Option (Fin n) → ℝ)),
      MeasurableSet E →
      keyMeasure (Option (Fin n)) {θ | permanentOrderOfKeys θ = π} *
        st.μ {ω | st.order ω = π ∧ st.value ω = v ∧ st.record ω = r ∧ st.keys ω ∈ E} =
      keyMeasure (Option (Fin n)) ({θ | permanentOrderOfKeys θ = π} ∩ E) *
        st.μ {ω | st.order ω = π ∧ st.value ω = v ∧ st.record ω = r}

private lemma StateInv.value_fin {n : ℕ} {st : SelectionState n}
    {history : List (Arrival n × SelectionAction n)} (ih : StateInv st history)
    (i : Option (Fin n)) : ∃ S : Finset ℝ, ∀ ω, st.value ω i ∈ S := by
  classical
  refine ⟨insert 0 (history.toFinset.image (fun q => vertexWeight q.1 i)), fun ω => ?_⟩
  rcases ih.value_mem i ω with h0 | ⟨q, hq, hval⟩
  · exact Finset.mem_insert.mpr (Or.inl h0)
  · exact Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨q, List.mem_toFinset.mpr hq, hval.symm⟩)

private lemma StateInv.value_vec_fin {n : ℕ} {st : SelectionState n}
    {history : List (Arrival n × SelectionAction n)} (ih : StateInv st history) :
    ∃ Sv : Finset (Option (Fin n) → ℝ), ∀ ω, st.value ω ∈ Sv := by
  classical
  choose S hS using ih.value_fin
  exact ⟨Fintype.piFinset S, fun ω => Fintype.mem_piFinset.mpr fun i => hS i ω⟩

private lemma StateInv.record_vec_fin {n : ℕ} {st : SelectionState n}
    {history : List (Arrival n × SelectionAction n)} (ih : StateInv st history) :
    ∃ Sr : Finset (Option (Fin n) → VertexRecord n), ∀ ω, st.record ω ∈ Sr := by
  obtain ⟨Sr, hSr⟩ := ih.record_fin
  exact ⟨Fintype.piFinset (fun _ => Sr), fun ω => Fintype.mem_piFinset.mpr fun i => hSr i ω⟩

private lemma measurableSet_value_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → Option (Fin n) → ℝ} (hf : ∀ i, Measurable (fun ω => f ω i))
    (v : Option (Fin n) → ℝ) : MeasurableSet {ω | f ω = v} := by
  have : {ω | f ω = v} = ⋂ i, {ω | f ω i = v i} := by ext ω; simp [funext_iff]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun (hf i) measurable_const

private lemma measurableSet_record_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → Option (Fin n) → VertexRecord n} (hf : ∀ i, Measurable (fun ω => f ω i))
    (r : Option (Fin n) → VertexRecord n) : MeasurableSet {ω | f ω = r} := by
  have : {ω | f ω = r} = ⋂ i, {ω | f ω i = r i} := by ext ω; simp [funext_iff]
  rw [this]
  exact MeasurableSet.iInter fun i => (hf i) (MeasurableSet.singleton (r i))

private lemma measurable_alg1EntryBit {n : ℕ} {st : SelectionState n}
    {history : List (Arrival n × SelectionAction n)} (ih : StateInv st history)
    (act : SelectionAction n) (j : Option (Fin n)) :
    letI := st.instMeasurableSpace
    Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
      alg1EntryBit st act q.1 q.2.1 q.2.2 j) := by
  letI := st.instMeasurableSpace
  by_cases hd : 0 < act.d j
  · simp only [alg1EntryBit, hd, ite_true]
    obtain ⟨S, hSj⟩ := ih.value_fin j
    have hU := measurable_condQuantile_step st j S hSj
      (ih.measurable_value j) (ih.measurable_record j)
    have hderiv : Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
        deriv (act.Z j (st.order q.1)) (st.condQuantile j q.1 (q.2.1 j)) /
          (alg1PredMass act.d (st.order q.1) j + act.d j)) := by
      have hsum : (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
          deriv (act.Z j (st.order q.1)) (st.condQuantile j q.1 (q.2.1 j)) /
            (alg1PredMass act.d (st.order q.1) j + act.d j)) =
          fun q => ∑ π : PermanentOrder (Option (Fin n)),
            if st.order q.1 = π then
              deriv (act.Z j π) (st.condQuantile j q.1 (q.2.1 j)) /
                (alg1PredMass act.d π j + act.d j)
            else 0 := by
        ext q; rw [Finset.sum_eq_single (st.order q.1)]
        · simp
        · intro π _ hπ; simp [Ne.symm hπ]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      refine Finset.measurable_sum _ fun π _ => ?_
      exact Measurable.ite
        ((ih.measurable_order.comp measurable_fst) (MeasurableSet.singleton π))
        (((measurable_deriv _).comp hU).div_const _)
        measurable_const
    have hζ : Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
        q.2.2 j) := (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
    exact Measurable.ite (measurableSet_lt hζ hderiv) measurable_const measurable_const
  · simp only [alg1EntryBit, hd, ite_false]
    exact measurable_const

private lemma measurable_alg1Winner {n : ℕ} {st : SelectionState n}
    {history : List (Arrival n × SelectionAction n)} (ih : StateInv st history)
    (act : SelectionAction n) :
    letI := st.instMeasurableSpace
    Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
      alg1Winner st act q.1 q.2.1 q.2.2) := by
  letI := st.instMeasurableSpace
  have hχ_meas := measurable_alg1EntryBit ih act
  have hfold_meas : ∀ (L : List (Option (Fin n))) (acc : Option (Option (Fin n))),
      Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
        L.foldl (fun cur j =>
          if alg1EntryBit st act q.1 q.2.1 q.2.2 j then some j else cur) acc) := by
    intro L
    induction L with
    | nil => intro _; exact measurable_const
    | cons j L' ihL =>
      intro acc
      simp only [List.foldl_cons]
      have hset : MeasurableSet
          {q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) |
            alg1EntryBit st act q.1 q.2.1 q.2.2 j = true} :=
        (hχ_meas j) (MeasurableSet.singleton true)
      have heq : (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
          L'.foldl (fun cur k => if alg1EntryBit st act q.1 q.2.1 q.2.2 k then some k else cur)
            (if alg1EntryBit st act q.1 q.2.1 q.2.2 j then some j else acc)) =
          fun q => if alg1EntryBit st act q.1 q.2.1 q.2.2 j = true then
            L'.foldl (fun cur k => if alg1EntryBit st act q.1 q.2.1 q.2.2 k then some k else cur)
              (some j)
          else
            L'.foldl (fun cur k => if alg1EntryBit st act q.1 q.2.1 q.2.2 k then some k else cur)
              acc := by
        ext q; by_cases h : alg1EntryBit st act q.1 q.2.1 q.2.2 j = true <;> simp [h]
      rw [heq]
      exact Measurable.ite hset (ihL (some j)) (ihL acc)
  refine measurable_to_countable' fun c => ?_
  change MeasurableSet {q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) |
    alg1Winner st act q.1 q.2.1 q.2.2 = c}
  have heq : {q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) |
      alg1Winner st act q.1 q.2.1 q.2.2 = c} =
      ⋃ π : PermanentOrder (Option (Fin n)),
        {q | st.order q.1 = π} ∩
        {q | π.scanOrder.foldl
          (fun cur j => if alg1EntryBit st act q.1 q.2.1 q.2.2 j then some j else cur) none = c} := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, alg1Winner]
    exact ⟨fun h => ⟨st.order q.1, rfl, h⟩, fun ⟨π, hπ, h⟩ => hπ ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun π =>
    ((ih.measurable_order.comp measurable_fst) (MeasurableSet.singleton π)).inter
      ((hfold_meas π.scanOrder none) (MeasurableSet.singleton c))

private lemma alg1Step_inv {n : ℕ} (st : SelectionState n)
    (history : List (Arrival n × SelectionAction n))
    (p : Arrival n × SelectionAction n) (ih : StateInv st history) :
    StateInv (alg1Step st p.1 p.2) (history ++ [p]) := by
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  let V := Option (Fin n)
  let K := (V → ℝ) × (V → ℝ)
  let κ : Measure K := (keyMeasure V).prod (keyMeasure V)
  haveI : IsProbabilityMeasure (keyMeasure V) := keyMeasure_isProbabilityMeasure V
  haveI : IsProbabilityMeasure κ := inferInstance
  let a := p.1
  let act := p.2
  have hχ_meas := measurable_alg1EntryBit ih act
  have hJ_meas := measurable_alg1Winner ih act
  have hχvec_meas : Measurable (fun q : st.Ω × K => alg1EntryBit st act q.1 q.2.1 q.2.2) :=
    measurable_pi_lambda _ hχ_meas
  have hval' : ∀ i : V, Measurable (fun q : st.Ω × K => (alg1Step st a act).value q i) := fun i => by
    change Measurable (fun q : st.Ω × K =>
      if alg1Winner st act q.1 q.2.1 q.2.2 = some i then
        max (st.value q.1 i) (vertexWeight a i)
      else st.value q.1 i)
    exact Measurable.ite
      (hJ_meas (MeasurableSet.singleton (some i)))
      (((ih.measurable_value i).comp measurable_fst).max measurable_const)
      ((ih.measurable_value i).comp measurable_fst)
  have hrec' : ∀ i : V, Measurable (fun q : st.Ω × K => (alg1Step st a act).record q i) := fun i => by
    let upd : VertexRecord n × PermanentOrder (Option (Fin n)) ×
        (Option (Fin n) → Bool) × Option (Option (Fin n)) → VertexRecord n :=
      fun t => ⟨t.1.order,
        t.1.steps ++ [⟨alg1EntryBefore t.2.1 t.2.2.1 i, alg1EarlierWinner t.2.1 t.2.2.2 i⟩]⟩
    have htuple : Measurable (fun q : st.Ω × K =>
        (st.record q.1 i, st.order q.1, alg1EntryBit st act q.1 q.2.1 q.2.2,
          alg1Winner st act q.1 q.2.1 q.2.2)) :=
      ((ih.measurable_record i).comp measurable_fst).prodMk
        ((ih.measurable_order.comp measurable_fst).prodMk (hχvec_meas.prodMk hJ_meas))
    exact (measurable_of_countable upd).comp htuple
  refine
    { measurable_keys := ih.measurable_keys.comp measurable_fst
      measurable_order := ih.measurable_order.comp measurable_fst
      measurable_value := hval'
      measurable_record := hrec'
      record_order := fun i q => ih.record_order i q.1
      value_mem := fun i q => by
        have hveq : (alg1Step st p.1 p.2).value q i =
            if alg1Winner st act q.1 q.2.1 q.2.2 = some i then
              max (st.value q.1 i) (vertexWeight a i)
            else st.value q.1 i := rfl
        simp only [hveq]
        split_ifs
        · rcases max_choice (st.value q.1 i) (vertexWeight a i) with hm | hm
          · rw [hm]
            rcases ih.value_mem i q.1 with h0 | ⟨r, hr, hv⟩
            · exact Or.inl h0
            · exact Or.inr ⟨r, List.mem_append_left _ hr, hv⟩
          · rw [hm]
            exact Or.inr ⟨p, List.mem_append_right _ (List.mem_singleton_self p), rfl⟩
        · rcases ih.value_mem i q.1 with h0 | ⟨r, hr, hv⟩
          · exact Or.inl h0
          · exact Or.inr ⟨r, List.mem_append_left _ hr, hv⟩
      record_fin := by
        obtain ⟨Sr, hSr⟩ := ih.record_fin
        refine ⟨(Sr ×ˢ (Finset.univ : Finset (StepRecord n))).image
          (fun t => ⟨t.1.order, t.1.steps ++ [t.2]⟩), fun i q => ?_⟩
        exact Finset.mem_image.mpr
          ⟨(st.record q.1 i, _), Finset.mem_product.mpr ⟨hSr i q.1, Finset.mem_univ _⟩, rfl⟩
      order_measure := fun π => by
        have hset : {q : st.Ω × K | (alg1Step st p.1 p.2).order q = π} =
            {ω | st.order ω = π} ×ˢ Set.univ := by
          ext ⟨ω, k⟩; simp [alg1Step]
        change (st.μ.prod κ) {q : st.Ω × K | (alg1Step st p.1 p.2).order q = π} = _
        rw [hset, Measure.prod_prod, measure_univ, mul_one, ih.order_measure π]
      keys_indep := fun π v' r' E hE => by
        classical
        obtain ⟨Sv, hSv⟩ := ih.value_vec_fin
        obtain ⟨Sr, hSr⟩ := ih.record_vec_fin
        let A : (V → ℝ) × (V → VertexRecord n) → Set st.Ω := fun vr =>
          {ω | st.order ω = π ∧ st.value ω = vr.1 ∧ st.record ω = vr.2}
        let AE : (V → ℝ) × (V → VertexRecord n) → Set st.Ω := fun vr =>
          {ω | st.order ω = π ∧ st.value ω = vr.1 ∧ st.record ω = vr.2 ∧ st.keys ω ∈ E}
        let G : (V → ℝ) × (V → VertexRecord n) → Set K := fun vr =>
          {k | stepValue st a act π vr.1 vr.2 k = v' ∧ stepRecord st act π vr.1 vr.2 k = r'}
        let T' : Set (st.Ω × K) :=
          {q | (alg1Step st a act).value q = v' ∧ (alg1Step st a act).record q = r'}
        have hT'_meas : MeasurableSet T' :=
          (measurableSet_value_eq hval' v').inter (measurableSet_record_eq hrec' r')
        have hA_meas : ∀ vr, MeasurableSet (A vr) := fun vr =>
          (ih.measurable_order (MeasurableSet.singleton π)).inter
            ((measurableSet_value_eq ih.measurable_value vr.1).inter
              (measurableSet_record_eq ih.measurable_record vr.2))
        have hAE_meas : ∀ vr, MeasurableSet (AE vr) := fun vr =>
          (ih.measurable_order (MeasurableSet.singleton π)).inter
            ((measurableSet_value_eq ih.measurable_value vr.1).inter
              ((measurableSet_record_eq ih.measurable_record vr.2).inter
                (ih.measurable_keys hE)))
        have hAG_eq : ∀ vr, A vr ×ˢ G vr = (A vr ×ˢ Set.univ) ∩ T' := by
          intro vr; ext ⟨ω, k⟩
          simp only [Set.mem_prod, Set.mem_inter_iff, Set.mem_univ, and_true, A, G, T',
            Set.mem_setOf_eq]
          constructor
          · rintro ⟨⟨ho, hv, hr⟩, hgv, hgr⟩
            refine ⟨⟨ho, hv, hr⟩, ?_, ?_⟩
            · change stepValue st a act (st.order ω) (st.value ω) (st.record ω) k = v'
              rwa [ho, hv, hr]
            · change stepRecord st act (st.order ω) (st.value ω) (st.record ω) k = r'
              rwa [ho, hv, hr]
          · rintro ⟨⟨ho, hv, hr⟩, htv, htr⟩
            refine ⟨⟨ho, hv, hr⟩, ?_, ?_⟩
            · rw [← ho, ← hv, ← hr]; exact htv
            · rw [← ho, ← hv, ← hr]; exact htr
        have hAEG_eq : ∀ vr, AE vr ×ˢ G vr = (AE vr ×ˢ Set.univ) ∩ T' := by
          intro vr; ext ⟨ω, k⟩
          simp only [Set.mem_prod, Set.mem_inter_iff, Set.mem_univ, and_true, AE, G, T',
            Set.mem_setOf_eq]
          constructor
          · rintro ⟨⟨ho, hv, hr, hk⟩, hgv, hgr⟩
            refine ⟨⟨ho, hv, hr, hk⟩, ?_, ?_⟩
            · change stepValue st a act (st.order ω) (st.value ω) (st.record ω) k = v'
              rwa [ho, hv, hr]
            · change stepRecord st act (st.order ω) (st.value ω) (st.record ω) k = r'
              rwa [ho, hv, hr]
          · rintro ⟨⟨ho, hv, hr, hk⟩, htv, htr⟩
            refine ⟨⟨ho, hv, hr, hk⟩, ?_, ?_⟩
            · rw [← ho, ← hv, ← hr]; exact htv
            · rw [← ho, ← hv, ← hr]; exact htr
        have hpartE :
            {q : st.Ω × K | (alg1Step st a act).order q = π ∧
              (alg1Step st a act).value q = v' ∧ (alg1Step st a act).record q = r' ∧
              (alg1Step st a act).keys q ∈ E} =
            ⋃ vr ∈ Sv ×ˢ Sr, AE vr ×ˢ G vr := by
          ext ⟨ω, k⟩
          simp only [Set.mem_iUnion, hAEG_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
            and_true, Set.mem_setOf_eq, Finset.mem_product, AE, T']
          constructor
          · rintro ⟨ho, hv', hr', hk⟩
            exact ⟨(st.value ω, st.record ω), ⟨hSv ω, hSr ω⟩, ⟨ho, rfl, rfl, hk⟩, hv', hr'⟩
          · rintro ⟨vr, _, ⟨ho, _, _, hk⟩, hv', hr'⟩
            exact ⟨ho, hv', hr', hk⟩
        have hpart :
            {q : st.Ω × K | (alg1Step st a act).order q = π ∧
              (alg1Step st a act).value q = v' ∧ (alg1Step st a act).record q = r'} =
            ⋃ vr ∈ Sv ×ˢ Sr, A vr ×ˢ G vr := by
          ext ⟨ω, k⟩
          simp only [Set.mem_iUnion, hAG_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
            and_true, Set.mem_setOf_eq, Finset.mem_product, A, T']
          constructor
          · rintro ⟨ho, hv', hr'⟩
            exact ⟨(st.value ω, st.record ω), ⟨hSv ω, hSr ω⟩, ⟨ho, rfl, rfl⟩, hv', hr'⟩
          · rintro ⟨vr, _, ⟨ho, _, _⟩, hv', hr'⟩
            exact ⟨ho, hv', hr'⟩
        have hdisjE : ((Sv ×ˢ Sr : Finset _) : Set _).PairwiseDisjoint (fun vr => AE vr ×ˢ G vr) := by
          intro x _ y _ hxy
          refine Set.disjoint_left.mpr fun q hx hy => hxy ?_
          exact Prod.ext (hx.1.2.1.symm.trans hy.1.2.1) (hx.1.2.2.1.symm.trans hy.1.2.2.1)
        have hdisj : ((Sv ×ˢ Sr : Finset _) : Set _).PairwiseDisjoint (fun vr => A vr ×ˢ G vr) := by
          intro x _ y _ hxy
          refine Set.disjoint_left.mpr fun q hx hy => hxy ?_
          exact Prod.ext (hx.1.2.1.symm.trans hy.1.2.1) (hx.1.2.2.symm.trans hy.1.2.2)
        change keyMeasure V {θ | permanentOrderOfKeys θ = π} *
            (st.μ.prod κ) {q : st.Ω × K | (alg1Step st a act).order q = π ∧
              (alg1Step st a act).value q = v' ∧ (alg1Step st a act).record q = r' ∧
              (alg1Step st a act).keys q ∈ E} =
          keyMeasure V ({θ | permanentOrderOfKeys θ = π} ∩ E) *
            (st.μ.prod κ) {q : st.Ω × K | (alg1Step st a act).order q = π ∧
              (alg1Step st a act).value q = v' ∧ (alg1Step st a act).record q = r'}
        rw [hpartE, hpart,
          measure_biUnion_finset hdisjE (fun vr _ => by
            rw [hAEG_eq]; exact ((hAE_meas vr).prod MeasurableSet.univ).inter hT'_meas),
          measure_biUnion_finset hdisj (fun vr _ => by
            rw [hAG_eq]; exact ((hA_meas vr).prod MeasurableSet.univ).inter hT'_meas),
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun vr _ => ?_
        rw [Measure.prod_prod, Measure.prod_prod, ← mul_assoc, ← mul_assoc,
          ih.keys_indep π vr.1 vr.2 E hE] }

private lemma alg1Run_append_singleton {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (act : SelectionAction n) :
    alg1Run n (history ++ [(a, act)]) = alg1Step (alg1Run n history) a act := by
  simp [alg1Run, List.foldl_append]

private lemma alg1Inv_of_history {n : ℕ} (history : List (Arrival n × SelectionAction n)) :
    StateInv (alg1Run n history) history := by
  induction history using List.reverseRecOn with
  | nil =>
    refine
      { measurable_keys := measurable_id
        measurable_order := measurable_permanentOrderOfKeys
        measurable_value := fun _ => measurable_const
        measurable_record := fun _ =>
          (measurable_of_countable initRecord).comp measurable_permanentOrderOfKeys
        record_order := fun _ _ => rfl
        value_mem := fun _ _ => Or.inl rfl
        record_fin := ⟨Finset.univ.image initRecord, fun _ θ =>
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        order_measure := fun _ => rfl
        keys_indep := fun π v r E _ => by
          by_cases hvr : (fun _ : Option (Fin n) => (0 : ℝ)) = v ∧
              (fun _ : Option (Fin n) => initRecord π) = r
          · have h1 : {θ : Option (Fin n) → ℝ | permanentOrderOfKeys θ = π ∧
                (fun _ => (0 : ℝ)) = v ∧
                (fun _ => initRecord (permanentOrderOfKeys θ)) = r ∧ θ ∈ E} =
                {θ | permanentOrderOfKeys θ = π} ∩ E := by
              ext θ; simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
              constructor
              · rintro ⟨ho, _, _, hk⟩; exact ⟨ho, hk⟩
              · rintro ⟨ho, hk⟩; exact ⟨ho, hvr.1, by rw [ho]; exact hvr.2, hk⟩
            have h2 : {θ : Option (Fin n) → ℝ | permanentOrderOfKeys θ = π ∧
                (fun _ => (0 : ℝ)) = v ∧
                (fun _ => initRecord (permanentOrderOfKeys θ)) = r} =
                {θ | permanentOrderOfKeys θ = π} := by
              ext θ; simp only [Set.mem_setOf_eq]
              constructor
              · rintro ⟨ho, _, _⟩; exact ho
              · intro ho; exact ⟨ho, hvr.1, by rw [ho]; exact hvr.2⟩
            dsimp only [alg1Run, List.foldl_nil, alg1Init, id_eq]
            rw [h1, h2, mul_comm]
          · have h1 : {θ : Option (Fin n) → ℝ | permanentOrderOfKeys θ = π ∧
                (fun _ => (0 : ℝ)) = v ∧
                (fun _ => initRecord (permanentOrderOfKeys θ)) = r ∧ θ ∈ E} = ∅ := by
              ext θ; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨ho, hv, hr, _⟩; rw [ho] at hr; exact hvr ⟨hv, hr⟩
            have h2 : {θ : Option (Fin n) → ℝ | permanentOrderOfKeys θ = π ∧
                (fun _ => (0 : ℝ)) = v ∧
                (fun _ => initRecord (permanentOrderOfKeys θ)) = r} = ∅ := by
              ext θ; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨ho, hv, hr⟩; rw [ho] at hr; exact hvr ⟨hv, hr⟩
            dsimp only [alg1Run, List.foldl_nil, alg1Init, id_eq]
            rw [h1, h2, measure_empty, mul_zero, mul_zero] }
  | append_singleton history p ih =>
    rw [show alg1Run n (history ++ [p]) = alg1Step (alg1Run n history) p.1 p.2 by
      simp [alg1Run, List.foldl_append]]
    exact alg1Step_inv (alg1Run n history) history p ih

private lemma keys_indep_record_single {n : ℕ} {st : SelectionState n}
    {history : List (Arrival n × SelectionAction n)} (hinv : StateInv st history)
    (i : Option (Fin n)) (h : VertexRecord n)
    (E : Set (Option (Fin n) → ℝ)) (hE : MeasurableSet E) :
    keyMeasure (Option (Fin n)) {θ | permanentOrderOfKeys θ = h.order} *
      st.μ {ω | st.record ω i = h ∧ st.keys ω ∈ E} =
    keyMeasure (Option (Fin n)) ({θ | permanentOrderOfKeys θ = h.order} ∩ E) *
      st.μ {ω | st.record ω i = h} := by
  classical
  letI := st.instMeasurableSpace
  obtain ⟨Sv, hSv⟩ := hinv.value_vec_fin
  obtain ⟨Sr, hSr⟩ := hinv.record_vec_fin
  let Srh := Sr.filter (fun r => r i = h)
  let π := h.order
  have hpartE : {ω | st.record ω i = h ∧ st.keys ω ∈ E} =
      ⋃ vr ∈ Sv ×ˢ Srh,
        {ω | st.order ω = π ∧ st.value ω = vr.1 ∧ st.record ω = vr.2 ∧ st.keys ω ∈ E} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_product, Srh, Finset.mem_filter]
    constructor
    · rintro ⟨hr, hk⟩
      refine ⟨(st.value ω, st.record ω), ⟨hSv ω, hSr ω, hr⟩, ?_, rfl, rfl, hk⟩
      rw [← hinv.record_order i ω, hr]
    · rintro ⟨vr, ⟨_, _, hri⟩, _, _, hreq, hk⟩
      exact ⟨by rw [hreq, hri], hk⟩
  have hpart : {ω | st.record ω i = h} =
      ⋃ vr ∈ Sv ×ˢ Srh,
        {ω | st.order ω = π ∧ st.value ω = vr.1 ∧ st.record ω = vr.2} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_product, Srh, Finset.mem_filter]
    constructor
    · intro hr
      refine ⟨(st.value ω, st.record ω), ⟨hSv ω, hSr ω, hr⟩, ?_, rfl, rfl⟩
      rw [← hinv.record_order i ω, hr]
    · rintro ⟨vr, ⟨_, _, hri⟩, _, _, hreq⟩
      rw [hreq, hri]
  rw [hpartE, hpart, measure_biUnion_finset, measure_biUnion_finset,
    Finset.mul_sum, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun vr _ => hinv.keys_indep π vr.1 vr.2 E hE
  · intro x _ y _ hxy
    exact Set.disjoint_left.mpr fun ω hx hy =>
      hxy (Prod.ext (hx.2.1.symm.trans hy.2.1) (hx.2.2.symm.trans hy.2.2))
  · intro vr _
    exact (hinv.measurable_order (MeasurableSet.singleton π)).inter
      ((measurableSet_value_eq hinv.measurable_value vr.1).inter
        (measurableSet_record_eq hinv.measurable_record vr.2))
  · intro x _ y _ hxy
    exact Set.disjoint_left.mpr fun ω hx hy =>
      hxy (Prod.ext (hx.2.1.symm.trans hy.2.1) (hx.2.2.1.symm.trans hy.2.2.1))
  · intro vr _
    exact (hinv.measurable_order (MeasurableSet.singleton π)).inter
      ((measurableSet_value_eq hinv.measurable_value vr.1).inter
        ((measurableSet_record_eq hinv.measurable_record vr.2).inter
          (hinv.measurable_keys hE)))

private noncomputable def rivalBitOf {n : ℕ} (π : PermanentOrder (Option (Fin n)))
    (i : Option (Fin n)) (B : OfflineWithPhantom n) (θ : Option (Fin n) → ℝ) (θ_ph : ℝ) : Fin 2 :=
  open Classical in if rivalPrecedes π θ θ_ph B i then 1 else 0

private lemma measurable_rivalBitOf {n : ℕ} (π : PermanentOrder (Option (Fin n)))
    (i : Option (Fin n)) (B : OfflineWithPhantom n) :
    Measurable (fun q : (Option (Fin n) → ℝ) × ℝ => rivalBitOf π i B q.1 q.2) := by
  classical
  unfold rivalBitOf
  cases B with
  | base j =>
    exact Measurable.ite (MeasurableSet.const _) measurable_const measurable_const
  | phantom =>
    exact Measurable.ite
      (measurableSet_lt measurable_snd ((measurable_pi_apply i).comp measurable_fst))
      measurable_const measurable_const

private lemma measurable_rivalIndicator {n : ℕ} {st : SelectionState n}
    {history : List (Arrival n × SelectionAction n)} (hinv : StateInv st history)
    (i : Option (Fin n)) (B : OfflineWithPhantom n) :
    letI := st.instMeasurableSpace
    Measurable (st.rivalIndicator i B) := by
  classical
  letI := st.instMeasurableSpace
  unfold SelectionState.rivalIndicator
  cases B with
  | base j =>
    refine Measurable.ite ?_ measurable_const measurable_const
    have hpred : Measurable (fun π : PermanentOrder (Option (Fin n)) =>
        decide (π.rank j < π.rank i)) := measurable_of_countable _
    convert (hpred.comp (hinv.measurable_order.comp
      (measurable_fst : Measurable (Prod.fst : st.Ω × ℝ → st.Ω)))) (MeasurableSet.singleton true)
      using 1
    ext p; simp [rivalPrecedes, PermanentOrder.precedes]
  | phantom =>
    exact Measurable.ite
      (measurableSet_lt measurable_snd
        ((measurable_pi_apply i).comp (hinv.measurable_keys.comp measurable_fst)))
      measurable_const measurable_const

private noncomputable def rivalProb {n : ℕ} (π : PermanentOrder (Option (Fin n)))
    (i : Option (Fin n)) (B : OfflineWithPhantom n) (e : Fin 2) : ℝ :=
  (((keyMeasure (Option (Fin n))).prod uniformUnitMeasure)
    {q | permanentOrderOfKeys q.1 = π ∧ rivalBitOf π i B q.1 q.2 = e}).toReal /
  (keyMeasure (Option (Fin n)) {θ | permanentOrderOfKeys θ = π}).toReal

private lemma withPhantomMeasure_record_rival {n : ℕ} {st : SelectionState n}
    {history : List (Arrival n × SelectionAction n)} (hinv : StateInv st history)
    (i : Option (Fin n)) (B : OfflineWithPhantom n) (h : VertexRecord n) (e : Fin 2) :
    (st.withPhantomMeasure {q | st.record q.1 i = h ∧ st.rivalIndicator i B q = e}).toReal =
      rivalProb h.order i B e * (st.μ {ω | st.record ω i = h}).toReal := by
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  let V := Option (Fin n)
  haveI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbabilityMeasure
  haveI : IsProbabilityMeasure (keyMeasure V) := keyMeasure_isProbabilityMeasure V
  haveI : IsProbabilityMeasure st.withPhantomMeasure := by
    dsimp [SelectionState.withPhantomMeasure]; infer_instance
  let π := h.order
  let A : Set (V → ℝ) := {θ | permanentOrderOfKeys θ = π}
  let S : Set (st.Ω × ℝ) := {q | st.record q.1 i = h ∧ st.rivalIndicator i B q = e}
  let Q : Set ((V → ℝ) × ℝ) := {q | permanentOrderOfKeys q.1 = π ∧ rivalBitOf π i B q.1 q.2 = e}
  have hS_meas : MeasurableSet S :=
    ((hinv.measurable_record i).comp measurable_fst (MeasurableSet.singleton h)).inter
      ((measurable_rivalIndicator hinv i B) (MeasurableSet.singleton e))
  have hQ_meas : MeasurableSet Q :=
    ((measurable_permanentOrderOfKeys.comp measurable_fst) (MeasurableSet.singleton π)).inter
      ((measurable_rivalBitOf π i B) (MeasurableSet.singleton e))
  by_cases hP0 : keyMeasure V A = 0
  · have hord0 : st.μ {ω | st.order ω = π} = 0 := by rw [hinv.order_measure π]; exact hP0
    have hrec0 : st.μ {ω | st.record ω i = h} = 0 :=
      measure_mono_null (fun ω hω => by
        change st.order ω = h.order; rw [← hinv.record_order i ω, hω]) hord0
    have hS0 : st.withPhantomMeasure S = 0 := by
      refine measure_mono_null (t := {ω | st.record ω i = h} ×ˢ Set.univ)
        (fun q hq => ⟨hq.1, trivial⟩) ?_
      dsimp [SelectionState.withPhantomMeasure]
      rw [Measure.prod_prod, hrec0, zero_mul]
    simp [S, hS0, hrec0]
  · have hmul_enn :
        keyMeasure V A * st.withPhantomMeasure S =
          ((keyMeasure V).prod uniformUnitMeasure) Q * st.μ {ω | st.record ω i = h} := by
      dsimp [SelectionState.withPhantomMeasure]
      rw [Measure.prod_apply_symm hS_meas, Measure.prod_apply_symm hQ_meas,
        ← lintegral_const_mul' _ _ (measure_ne_top (keyMeasure V) A),
        ← lintegral_mul_const' _ _ (measure_ne_top st.μ _)]
      refine lintegral_congr fun θ_ph => ?_
      let E : Set (V → ℝ) := {θ | rivalBitOf π i B θ θ_ph = e}
      have hE : MeasurableSet E :=
        ((measurable_rivalBitOf π i B).comp measurable_prodMk_right) (MeasurableSet.singleton e)
      have hsliceS : (fun ω => (ω, θ_ph)) ⁻¹' S = {ω | st.record ω i = h ∧ st.keys ω ∈ E} := by
        ext ω
        have hind : st.rivalIndicator i B (ω, θ_ph) =
            rivalBitOf (st.order ω) i B (st.keys ω) θ_ph := by
          by_cases hp : rivalPrecedes (st.order ω) (st.keys ω) θ_ph B i <;>
            simp [SelectionState.rivalIndicator, rivalBitOf, hp]
        change (st.record ω i = h ∧ st.rivalIndicator i B (ω, θ_ph) = e) ↔
          (st.record ω i = h ∧ rivalBitOf π i B (st.keys ω) θ_ph = e)
        rw [hind]
        refine and_congr_right fun hr => ?_
        have ho : st.order ω = π := by rw [← hinv.record_order i ω, hr]
        rw [ho]
      have hsliceQ : (fun θ => (θ, θ_ph)) ⁻¹' Q = A ∩ E := rfl
      rw [hsliceS, hsliceQ]
      exact keys_indep_record_single hinv i h E hE
    have hmul_real :
        (keyMeasure V A).toReal * (st.withPhantomMeasure S).toReal =
          (((keyMeasure V).prod uniformUnitMeasure) Q).toReal *
            (st.μ {ω | st.record ω i = h}).toReal := by
      simpa [ENNReal.toReal_mul] using congrArg ENNReal.toReal hmul_enn
    have hPne : (keyMeasure V A).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hP0, measure_ne_top _ _⟩
    unfold rivalProb
    change (st.withPhantomMeasure S).toReal =
      (((keyMeasure V).prod uniformUnitMeasure) Q).toReal / (keyMeasure V A).toReal *
        (st.μ {ω | st.record ω i = h}).toReal
    rw [div_mul_eq_mul_div, eq_div_iff hPne]
    linarith

private lemma measurable_condCoverage {n : ℕ} {st : SelectionState n}
    {history : List (Arrival n × SelectionAction n)} (hinv : StateInv st history)
    (i : Option (Fin n)) (w : ℝ) :
    letI := st.instMeasurableSpace
    Measurable (st.condCoverage i w) := by
  letI := st.instMeasurableSpace
  exact measurable_condProb_discrete st.μ (fun ω' => st.record ω' i) (hinv.measurable_record i) _

private lemma measurable_eval_comp {Ω : Type*} [MeasurableSpace Ω]
    (T : CostTable) (q : ℝ)
    {τ : Ω → Fin 4} (hτ : Measurable τ)
    {e : Ω → Fin 2} (he : Measurable e)
    {v : Ω → ℝ} (hv : Measurable v) :
    Measurable (fun ω => T.eval (τ ω) (e ω) q (v ω)) := by
  have heq : (fun ω => T.eval (τ ω) (e ω) q (v ω)) =
      fun ω => ∑ τ₀ : Fin 4, ∑ e₀ : Fin 2,
        if τ ω = τ₀ ∧ e ω = e₀ then T.eval τ₀ e₀ q (v ω) else 0 := by
    ext ω
    rw [Finset.sum_eq_single (τ ω)]
    · rw [Finset.sum_eq_single (e ω)]
      · simp
      · intro e₀ _ h; simp [Ne.symm h]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro τ₀ _ h; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm h]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq]
  refine Finset.measurable_sum _ fun τ₀ _ => Finset.measurable_sum _ fun e₀ _ => ?_
  have hc : Continuous (fun u : ℝ => T.eval τ₀ e₀ q u) :=
    (continuous_costTable_eval T τ₀ e₀).comp (continuous_const.prodMk continuous_id)
  exact Measurable.ite
    ((hτ (MeasurableSet.singleton τ₀)).inter (he (MeasurableSet.singleton e₀)))
    (hc.measurable.comp hv) measurable_const

private lemma rivalExpectedCost_eq_sum_integral {n : ℕ} (T : CostTable)
    {st : SelectionState n} {history : List (Arrival n × SelectionAction n)}
    (hinv : StateInv st history) (q : ℝ) (i : Option (Fin n)) (w : ℝ)
    (B : OfflineWithPhantom n) :
    letI := st.instMeasurableSpace
    rivalExpectedCost T st q i w B =
      ∑ e : Fin 2, ∫ ω : st.Ω,
        rivalProb (st.order ω) i B e *
          T.eval ((st.order ω).keyClass i) e q (st.condCoverage i w ω) ∂st.μ := by
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  haveI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbabilityMeasure
  haveI : IsProbabilityMeasure st.withPhantomMeasure := by
    dsimp [SelectionState.withPhantomMeasure]; infer_instance
  obtain ⟨Sr, hSr⟩ := hinv.record_fin
  obtain ⟨M, _, hM⟩ := costTable_eval_bdd T
  let vOf : VertexRecord n → ℝ := fun h =>
    condProb st.μ (fun ω' => st.record ω' i) h {ω' | w ≤ st.value ω' i}
  let F : st.Ω × ℝ → ℝ := fun p =>
    T.eval ((st.order p.1).keyClass i) (st.rivalIndicator i B p) q (st.condCoverage i w p.1)
  have hkey : Measurable (fun ω : st.Ω => (st.order ω).keyClass i) :=
    (measurable_of_countable (fun π : PermanentOrder (Option (Fin n)) => π.keyClass i)).comp
      hinv.measurable_order
  have hF_meas : Measurable F :=
    measurable_eval_comp T q (hkey.comp measurable_fst) (measurable_rivalIndicator hinv i B)
      ((measurable_condCoverage hinv i w).comp measurable_fst)
  have hF_int : Integrable F st.withPhantomMeasure :=
    Integrable.of_bound hF_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hM _ _ _ _)
  let cell : VertexRecord n × Fin 2 → Set (st.Ω × ℝ) := fun he =>
    {p | st.record p.1 i = he.1 ∧ st.rivalIndicator i B p = he.2}
  have hcell_meas : ∀ he, MeasurableSet (cell he) := fun he =>
    (((hinv.measurable_record i).comp measurable_fst) (MeasurableSet.singleton he.1)).inter
      ((measurable_rivalIndicator hinv i B) (MeasurableSet.singleton he.2))
  have huniv1 : (Set.univ : Set (st.Ω × ℝ)) = ⋃ he ∈ Sr ×ˢ (Finset.univ : Finset (Fin 2)), cell he := by
    ext p; simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_product, Finset.mem_univ, and_true,
      cell, Set.mem_setOf_eq, true_iff]
    exact ⟨(st.record p.1 i, st.rivalIndicator i B p), hSr i p.1, rfl, rfl⟩
  have hlhs : rivalExpectedCost T st q i w B =
      ∑ e : Fin 2, ∑ h ∈ Sr,
        rivalProb h.order i B e * (st.μ {ω | st.record ω i = h}).toReal *
          T.eval (h.order.keyClass i) e q (vOf h) := by
    change ∫ p, F p ∂st.withPhantomMeasure = _
    rw [← setIntegral_univ, huniv1, integral_biUnion_finset]
    · rw [Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun h _ => ?_
      have hcongr : Set.EqOn F (fun _ => T.eval (h.order.keyClass i) e q (vOf h)) (cell (h, e)) := by
        intro p hp
        dsimp [F, vOf, SelectionState.condCoverage, UL.condCoverage]
        have ho : st.order p.1 = h.order := by rw [← hinv.record_order i p.1, hp.1]
        rw [ho, hp.1, hp.2]
      rw [setIntegral_congr_fun (hcell_meas (h, e)) hcongr, setIntegral_const, smul_eq_mul,
        Measure.real, withPhantomMeasure_record_rival hinv i B h e]
    · exact fun he _ => hcell_meas he
    · intro x _ y _ hxy
      exact Set.disjoint_left.mpr fun p hx hy =>
        hxy (Prod.ext (hx.1.symm.trans hy.1) (hx.2.symm.trans hy.2))
    · exact fun _ _ => hF_int.integrableOn
  rw [hlhs]
  refine Finset.sum_congr rfl fun e _ => ?_
  let Ge : st.Ω → ℝ := fun ω =>
    rivalProb (st.order ω) i B e * T.eval ((st.order ω).keyClass i) e q (st.condCoverage i w ω)
  have huniv2 : (Set.univ : Set st.Ω) = ⋃ h ∈ Sr, {ω | st.record ω i = h} := by
    ext ω; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_setOf_eq, true_iff]
    exact ⟨st.record ω i, hSr i ω, rfl⟩
  have hrec_meas : ∀ h, MeasurableSet {ω : st.Ω | st.record ω i = h} := fun h =>
    (hinv.measurable_record i) (MeasurableSet.singleton h)
  have hcongr_e : ∀ h, Set.EqOn Ge
      (fun _ => rivalProb h.order i B e * T.eval (h.order.keyClass i) e q (vOf h))
      {ω | st.record ω i = h} := by
    intro h ω hω
    dsimp [Ge, vOf, SelectionState.condCoverage, UL.condCoverage]
    have ho : st.order ω = h.order := by rw [← hinv.record_order i ω, hω]
    rw [ho, hω]
  symm
  change ∫ ω, Ge ω ∂st.μ = _
  rw [← setIntegral_univ, huniv2, integral_biUnion_finset]
  · refine Finset.sum_congr rfl fun h _ => ?_
    rw [setIntegral_congr_fun (hrec_meas h) (hcongr_e h), setIntegral_const, smul_eq_mul,
      Measure.real]
    ring
  · exact fun h _ => hrec_meas h
  · intro x _ y _ hxy
    exact Set.disjoint_left.mpr fun ω hx hy => hxy (hx.symm.trans hy)
  · intro h _
    exact (integrableOn_const (hs := measure_ne_top _ _)).congr_fun
      (hcongr_e h).symm (hrec_meas h)

/-! ### Section 4: Finite weight-level grid -/

private noncomputable def weightGrid {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (i : Option (Fin n)) :
    Finset ℝ :=
  open Classical in
  insert 0 (insert (vertexWeight a i) (history.toFinset.image (fun p => vertexWeight p.1 i)))

private lemma zero_mem_weightGrid {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (i : Option (Fin n)) :
    (0 : ℝ) ∈ weightGrid history a i := by
  classical
  simp [weightGrid]

private lemma vertexWeight_nonneg {n : ℕ} (a : Arrival n) (i : Option (Fin n)) :
    0 ≤ vertexWeight a i := by
  cases i with
  | none => exact le_rfl
  | some j => exact a.weight_nonneg j

private lemma weightGrid_nonneg {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (i : Option (Fin n))
    {y : ℝ} (hy : y ∈ weightGrid history a i) : 0 ≤ y := by
  classical
  simp only [weightGrid, Finset.mem_insert, Finset.mem_image, List.mem_toFinset] at hy
  rcases hy with rfl | rfl | ⟨p, _, rfl⟩
  · exact le_rfl
  · exact vertexWeight_nonneg a i
  · exact vertexWeight_nonneg p.1 i

private lemma vertexWeight_mem_weightGrid_cur {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (i : Option (Fin n)) :
    vertexWeight a i ∈ weightGrid history a i := by
  classical
  simp [weightGrid]

private lemma vertexWeight_mem_weightGrid_hist {n : ℕ}
    {history : List (Arrival n × SelectionAction n)} (a : Arrival n) (i : Option (Fin n))
    {p : Arrival n × SelectionAction n} (hp : p ∈ history) :
    vertexWeight p.1 i ∈ weightGrid history a i := by
  classical
  simp only [weightGrid, Finset.mem_insert, Finset.mem_image, List.mem_toFinset]
  exact Or.inr (Or.inr ⟨p, hp, rfl⟩)

private lemma grid_zero_eq {W : Finset ℝ} {m : ℕ} (hm : W.card = m + 1)
    (h0 : (0 : ℝ) ∈ W) (hnn : ∀ y ∈ W, 0 ≤ y) :
    W.orderEmbOfFin hm 0 = 0 := by
  have hmem : W.orderEmbOfFin hm 0 ∈ W := W.orderEmbOfFin_mem hm 0
  have h0_range : (0 : ℝ) ∈ Set.range (W.orderEmbOfFin hm) := by
    rw [W.range_orderEmbOfFin hm]; exact h0
  obtain ⟨j, hj⟩ := h0_range
  exact le_antisymm (hj ▸ (W.orderEmbOfFin hm).monotone (Fin.zero_le j)) (hnn _ hmem)

private lemma eq_sum_grid_indicator {m : ℕ} (u : Fin (m + 1) → ℝ)
    (hu : StrictMono u) (hu0 : u 0 = 0) (j : Fin (m + 1)) :
    u j = ∑ k : Fin m, (u k.succ - u k.castSucc) * (if u k.succ ≤ u j then (1 : ℝ) else 0) := by
  let g : ℕ → ℝ := fun t => if ht : t < m + 1 then u ⟨t, ht⟩ else 0
  have hsum : (∑ k : Fin m, (u k.succ - u k.castSucc) * (if u k.succ ≤ u j then (1 : ℝ) else 0)) =
      ∑ t ∈ Finset.range m, if t < j.val then g (t + 1) - g t else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun t => if t < j.val then g (t + 1) - g t else 0) m]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hiff : u k.succ ≤ u j ↔ k.val < j.val := by
      rw [hu.le_iff_le]
      change k.val + 1 ≤ j.val ↔ k.val < j.val
      omega
    have hg0 : g k.val = u k.castSucc := dif_pos (Nat.lt_succ_of_lt k.isLt)
    have hg1 : g (k.val + 1) = u k.succ := dif_pos (Nat.succ_lt_succ k.isLt)
    rw [hg0, hg1]
    by_cases h : k.val < j.val
    · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
    · rw [if_neg (fun hx => h (hiff.mp hx)), if_neg h, mul_zero]
  rw [hsum, ← Finset.sum_filter]
  have hfilt : (Finset.range m).filter (fun t => t < j.val) = Finset.range j.val := by
    ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt, Finset.sum_range_sub g j.val]
  have hgj : g j.val = u j := dif_pos j.isLt
  have hg0 : g 0 = u 0 := dif_pos (Nat.succ_pos m)
  rw [hgj, hg0, hu0, sub_zero]

private lemma iUnion_Ioc_grid : ∀ (m : ℕ) (u : Fin (m + 1) → ℝ), StrictMono u →
    (⋃ k : Fin m, Set.Ioc (u k.castSucc) (u k.succ)) = Set.Ioc (u 0) (u (Fin.last m)) := by
  intro m
  induction m with
  | zero =>
    intro u _
    simp
  | succ m ih =>
    intro u hu
    have hu' : StrictMono (fun k : Fin (m + 1) => u k.castSucc) :=
      fun _ _ h => hu (Fin.castSucc_lt_castSucc_iff.mpr h)
    have hsplit : (⋃ k : Fin (m + 1), Set.Ioc (u k.castSucc) (u k.succ)) =
        (⋃ k : Fin m, Set.Ioc (u k.castSucc.castSucc) (u k.succ.castSucc)) ∪
          Set.Ioc (u (Fin.last m).castSucc) (u (Fin.last m).succ) := by
      ext w
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨k, hk⟩
        refine Fin.lastCases ?_ ?_ k hk
        · intro h; exact Or.inr h
        · intro j h
          exact Or.inl ⟨j, by rwa [← Fin.succ_castSucc]⟩
      · rintro (⟨j, hj⟩ | h)
        · exact ⟨j.castSucc, by rwa [Fin.succ_castSucc]⟩
        · exact ⟨Fin.last m, h⟩
    rw [hsplit, ih (fun k => u k.castSucc) hu']
    have h1 : u (0 : Fin (m + 1)).castSucc ≤ u (Fin.last m).castSucc :=
      hu.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.zero_le _))
    have h2 : u (Fin.last m).castSucc ≤ u (Fin.last m).succ :=
      hu.monotone (Fin.castSucc_le_succ _)
    simpa [Fin.succ_last] using Set.Ioc_union_Ioc_eq_Ioc h1 h2

private lemma setIntegral_Ioi_of_grid {m : ℕ} (u : Fin (m + 1) → ℝ)
    (hu : StrictMono u) (hu0 : u 0 = 0) (f : ℝ → ℝ)
    (hconst : ∀ k : Fin m, ∀ w ∈ Set.Ioc (u k.castSucc) (u k.succ), f w = f (u k.succ))
    (hzero : ∀ w ∈ Set.Ioi (u (Fin.last m)), f w = 0) :
    ∫ w in Set.Ioi (0 : ℝ), f w =
      ∑ k : Fin m, (u k.succ - u k.castSucc) * f (u k.succ) := by
  have hIoc_int : ∀ k : Fin m, IntegrableOn f (Set.Ioc (u k.castSucc) (u k.succ)) volume := fun k =>
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun
      (fun w hw => (hconst k w hw).symm) measurableSet_Ioc
  have hU_eq : (⋃ k ∈ (Finset.univ : Finset (Fin m)), Set.Ioc (u k.castSucc) (u k.succ)) =
      Set.Ioc (u 0) (u (Fin.last m)) := by
    simpa using iUnion_Ioc_grid m u hu
  have hU_int : IntegrableOn f (Set.Ioc (u 0) (u (Fin.last m))) volume := by
    rw [← hU_eq]
    exact (Finset.univ : Finset (Fin m)).induction_on (by simp) fun a s _ ihs => by
      simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
      exact (hIoc_int a).union ihs
  have htail_int : IntegrableOn f (Set.Ioi (u (Fin.last m))) volume :=
    (integrableOn_zero).congr_fun (fun w hw => (hzero w hw).symm) measurableSet_Ioi
  have h0le : u 0 ≤ u (Fin.last m) := hu.monotone (Fin.zero_le _)
  have hIoi : Set.Ioi (0 : ℝ) = Set.Ioc (u 0) (u (Fin.last m)) ∪ Set.Ioi (u (Fin.last m)) := by
    rw [← hu0, Set.Ioc_union_Ioi_eq_Ioi h0le]
  have hdisj_tail : Disjoint (Set.Ioc (u 0) (u (Fin.last m))) (Set.Ioi (u (Fin.last m))) :=
    Set.disjoint_left.mpr fun w h1 h2 => not_lt_of_ge h1.2 h2
  rw [hIoi, setIntegral_union hdisj_tail measurableSet_Ioi hU_int htail_int,
      setIntegral_eq_zero_of_forall_eq_zero hzero, add_zero, ← hU_eq, integral_biUnion_finset]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [setIntegral_congr_fun measurableSet_Ioc (hconst k), setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hu Fin.castSucc_lt_succ).le)]
  · exact fun _ _ => measurableSet_Ioc
  · intro j _ k _ hjk
    refine Set.disjoint_left.mpr fun w hj hk => ?_
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have : j.succ ≤ k.castSucc := by change j.val + 1 ≤ k.val; exact hlt
      exact not_lt_of_ge (hj.2.trans (hu.monotone this)) hk.1
    · have : k.succ ≤ j.castSucc := by change k.val + 1 ≤ j.val; exact hgt
      exact not_lt_of_ge (hk.2.trans (hu.monotone this)) hj.1
  · exact fun k _ => hIoc_int k

private lemma grid_le_iff {W : Finset ℝ} {m : ℕ} (hm : W.card = m + 1)
    (k : Fin m) {w : ℝ}
    (hw : w ∈ Set.Ioc (W.orderEmbOfFin hm k.castSucc) (W.orderEmbOfFin hm k.succ))
    {y : ℝ} (hy : y ∈ W) :
    w ≤ y ↔ W.orderEmbOfFin hm k.succ ≤ y := by
  have hyr : y ∈ Set.range (W.orderEmbOfFin hm) := by
    rw [W.range_orderEmbOfFin hm]; exact hy
  obtain ⟨j, rfl⟩ := hyr
  have hu := (W.orderEmbOfFin hm).strictMono
  by_cases hjk : j ≤ k.castSucc
  · have hle : W.orderEmbOfFin hm j ≤ W.orderEmbOfFin hm k.castSucc := hu.monotone hjk
    exact ⟨fun h => absurd (lt_of_lt_of_le hw.1 h) (not_lt_of_ge hle),
           fun h => absurd (lt_of_lt_of_le (lt_of_lt_of_le hw.1 hw.2) h) (not_lt_of_ge hle)⟩
  · have hge : k.succ ≤ j := by
      have : k.val < j.val := lt_of_not_ge hjk
      change k.val + 1 ≤ j.val; omega
    have hle : W.orderEmbOfFin hm k.succ ≤ W.orderEmbOfFin hm j := hu.monotone hge
    exact ⟨fun _ => hle, fun _ => hw.2.trans hle⟩

private lemma grid_lt_of_gt_last {W : Finset ℝ} {m : ℕ} (hm : W.card = m + 1)
    {w : ℝ} (hw : w ∈ Set.Ioi (W.orderEmbOfFin hm (Fin.last m)))
    {y : ℝ} (hy : y ∈ W) : y < w := by
  have hyr : y ∈ Set.range (W.orderEmbOfFin hm) := by
    rw [W.range_orderEmbOfFin hm]; exact hy
  obtain ⟨j, rfl⟩ := hyr
  exact lt_of_le_of_lt ((W.orderEmbOfFin hm).monotone (Fin.le_last j)) hw

/-! ### Section 5: Exposure updates, explicit formulas via Lemma 4.2, and continuity -/

private lemma exposure_append_singleton {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (act : SelectionAction n)
    (i : Option (Fin n)) (w : ℝ) :
    exposure (history ++ [(a, act)]) i w =
      exposureUpdate (exposure history i w) (act.d i)
        (if w ≤ vertexWeight a i then 1 else 0) := by
  have hd0 : 0 ≤ act.d i := act.d_mem_simplex.1 i
  unfold exposure exposureOfProbs exposureUpdate relevantSelectionProbs
  rw [List.filterMap_append]
  by_cases hw : w ≤ vertexWeight a i
  · have hrel : IsRelevantArrival a i w := hw
    rw [if_pos hw, one_mul]
    by_cases hpos : 0 < act.d i
    · simp only [List.filterMap_cons, List.filterMap_nil, hrel, hpos, and_self, ite_true,
        List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      have hmin : ∀ s : ℝ,
          min exposureCap (s + act.d i) = min exposureCap (min exposureCap s + act.d i) := by
        intro s
        rcases le_total exposureCap s with h | h
        · rw [min_eq_left h, min_eq_left (by linarith), min_eq_left (by linarith)]
        · rw [min_eq_right h]
      exact hmin _
    · have hzero : act.d i = 0 := le_antisymm (not_lt.mp hpos) hd0
      simp [hrel, hzero]
  · have hrel : ¬ IsRelevantArrival a i w := hw
    rw [if_neg hw, zero_mul, add_zero]
    simp [hrel]

private lemma indepCoverage_append_singleton {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (act : SelectionAction n)
    (i : Option (Fin n)) (w : ℝ) :
    indepCoverage (history ++ [(a, act)]) i w =
      indepCoverageUpdate (indepCoverage history i w) (act.d i)
        (if w ≤ vertexWeight a i then 1 else 0) := by
  have hd0 : 0 ≤ act.d i := act.d_mem_simplex.1 i
  unfold indepCoverage indepCoverageOfProbs indepCoverageUpdate relevantSelectionProbs
  rw [List.filterMap_append]
  by_cases hw : w ≤ vertexWeight a i
  · have hrel : IsRelevantArrival a i w := hw
    rw [if_pos hw]
    by_cases hpos : 0 < act.d i
    · simp only [List.filterMap_cons, List.filterMap_nil, hrel, hpos, and_self, ite_true,
        List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
        List.prod_nil, mul_one]
      ring
    · have hzero : act.d i = 0 := le_antisymm (not_lt.mp hpos) hd0
      simp [hrel, hzero]
  · have hrel : ¬ IsRelevantArrival a i w := hw
    rw [if_neg hw]
    simp [hrel]

private lemma potentialLevel_congr_of_grid {n : ℕ} (T : CostTable)
    (hist : List (Arrival n × SelectionAction n)) (hinv : StateInv (alg1Run n hist) hist)
    (i : Option (Fin n)) {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hiff : ∀ p ∈ hist, w₁ ≤ vertexWeight p.1 i ↔ w₂ ≤ vertexWeight p.1 i) :
    potentialLevel T hist i w₁ = potentialLevel T hist i w₂ := by
  have hrel : relevantSelectionProbs hist i w₁ = relevantSelectionProbs hist i w₂ := by
    unfold relevantSelectionProbs
    refine List.filterMap_congr fun p hp => ?_
    change (if w₁ ≤ vertexWeight p.1 i ∧ _ then _ else _) =
      (if w₂ ≤ vertexWeight p.1 i ∧ _ then _ else _)
    simp [hiff p hp]
  have hcov : ∀ ω : (alg1Run n hist).Ω,
      (alg1Run n hist).condCoverage i w₁ ω = (alg1Run n hist).condCoverage i w₂ ω := by
    intro ω
    unfold SelectionState.condCoverage UL.condCoverage
    congr 1; ext ω'
    rcases hinv.value_mem i ω' with h0 | ⟨p, hp, hv⟩
    · simp [h0, not_le_of_gt hw₁, not_le_of_gt hw₂]
    · simp [hv, hiff p hp]
  unfold potentialLevel stateLevelPotential exposure indepCoverage
  rw [hrel]
  congr 1
  refine Finset.sup'_congr _ rfl fun B _ => ?_
  unfold rivalExpectedCost
  congr 1; ext p; rw [hcov p.1]

private lemma potentialLevel_paper_eq_zero_above {n : ℕ}
    (hist : List (Arrival n × SelectionAction n)) (hinv : StateInv (alg1Run n hist) hist)
    (i : Option (Fin n)) {w : ℝ} (hw : 0 < w)
    (hall : ∀ p ∈ hist, vertexWeight p.1 i < w) :
    potentialLevel paperCostTable hist i w = 0 := by
  have hrel : relevantSelectionProbs hist i w = [] := by
    unfold relevantSelectionProbs
    rw [List.filterMap_eq_nil_iff]
    intro p hp
    simp [IsRelevantArrival, not_le_of_gt (hall p hp)]
  have hq0 : exposure hist i w = 0 := by
    simp [exposure, exposureOfProbs, hrel, exposureCap]; norm_num
  have hX0 : indepCoverage hist i w = 0 := by
    simp [indepCoverage, indepCoverageOfProbs, hrel]
  have hv0 : ∀ ω : (alg1Run n hist).Ω, (alg1Run n hist).condCoverage i w ω = 0 := by
    intro ω
    have hempty : {ω' : (alg1Run n hist).Ω | w ≤ (alg1Run n hist).value ω' i} = ∅ := by
      ext ω'; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rcases hinv.value_mem i ω' with h0 | ⟨p, hp, hv⟩
      · linarith
      · exact hv ▸ hall p hp
    simp [SelectionState.condCoverage, UL.condCoverage, condProb, hempty]
  unfold potentialLevel stateLevelPotential
  rw [hq0, hX0, mul_zero, sub_zero]
  have hcost0 : ∀ B : OfflineWithPhantom n,
      rivalExpectedCost paperCostTable (alg1Run n hist) 0 i w B = 0 := fun B => by
    unfold rivalExpectedCost
    simp [hv0, paperCostTable_eval_zero_zero]
  have hne : (rivalsOf i).Nonempty :=
    ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
  exact le_antisymm
    (Finset.sup'_le hne _ fun B _ => (hcost0 B).le)
    ((hcost0 hne.choose).symm.le.trans (Finset.le_sup' _ hne.choose_spec))

private lemma alg1Winner_ne_some_of_d_eq_zero {n : ℕ} (st : SelectionState n)
    (act : SelectionAction n) (ω : st.Ω) (ξ ζ : Option (Fin n) → ℝ)
    {i : Option (Fin n)} (hd : act.d i = 0) :
    alg1Winner st act ω ξ ζ ≠ some i := by
  have hbit : alg1EntryBit st act ω ξ ζ i = false := by
    simp [alg1EntryBit, hd]
  have hfold : ∀ (L : List (Option (Fin n))) (acc : Option (Option (Fin n))),
      acc ≠ some i →
      L.foldl (fun cur j => if alg1EntryBit st act ω ξ ζ j then some j else cur) acc ≠ some i := by
    intro L
    induction L with
    | nil => intro acc hacc; exact hacc
    | cons j L' ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      refine ih _ ?_
      by_cases hji : j = i
      · subst hji; simp [hbit, hacc]
      · split_ifs
        · exact fun h => hji (Option.some.inj h)
        · exact hacc
  exact hfold _ none (by simp)

private lemma exists_mem_of_ae_of_measure_ne_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {A : Set Ω} {P : Ω → Prop} (hA : μ A ≠ 0) (hP : ∀ᵐ x ∂μ, P x) :
    ∃ x ∈ A, P x := by
  by_contra! h
  exact hA (measure_mono_null h hP)

private lemma measure_inter_toReal_eq_mul_condProb {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] (H : Ω → α) (h : α) (E : Set Ω)
    (hA : MeasurableSet {x | H x = h}) :
    (μ ({x | H x = h} ∩ E)).toReal = (μ {x | H x = h}).toReal * condProb μ H h E := by
  by_cases h0 : μ {x | H x = h} = 0
  · have hi : μ ({x | H x = h} ∩ E) = 0 := measure_mono_null Set.inter_subset_left h0
    simp [h0, hi]
  · unfold condProb
    rw [ProbabilityTheory.cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv]
    have hne : (μ {x | H x = h}).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨h0, measure_ne_top _ _⟩
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

private lemma setIntegral_eq_mul_integral_cond {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] {A : Set Ω} (f : Ω → ℝ) :
    ∫ x in A, f x ∂μ = (μ A).toReal * ∫ x, f x ∂(ProbabilityTheory.cond μ A) := by
  by_cases h0 : μ A = 0
  · simp [h0, setIntegral_measure_zero _ h0]
  · have hne : (μ A).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨h0, measure_ne_top _ _⟩
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

private lemma alg1Step_record_pre_measure {n : ℕ} (st : SelectionState n)
    (a : Arrival n) (act : SelectionAction n) (i : Option (Fin n)) (h : VertexRecord n) :
    (alg1Step st a act).μ {p | st.record p.1 i = h} = st.μ {ω | st.record ω i = h} := by
  letI := st.instMeasurableSpace
  haveI : IsProbabilityMeasure (keyMeasure (Option (Fin n))) := keyMeasure_isProbabilityMeasure _
  have hset :
      {p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) | st.record p.1 i = h} =
        {ω | st.record ω i = h} ×ˢ Set.univ := by
    ext ⟨ω, k⟩; simp
  change (st.μ.prod ((keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n)))))
    {p | st.record p.1 i = h} = _
  rw [hset, Measure.prod_prod, measure_univ, mul_one]

private noncomputable def preCov {n : ℕ} (st : SelectionState n)
    (i : Option (Fin n)) (w : ℝ) (h : VertexRecord n) : ℝ :=
  condProb st.μ (fun ω' => st.record ω' i) h {ω' | w ≤ st.value ω' i}

private lemma preCov_mem_Icc {n : ℕ} (st : SelectionState n)
    (i : Option (Fin n)) (w : ℝ) (h : VertexRecord n) :
    preCov st i w h ∈ Set.Icc (0 : ℝ) 1 := by
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  exact condProb_mem_Icc st.μ _ h _

private noncomputable def branchCost (g : ℝ → ℝ) (t x zval σ r : ℝ) : ℝ :=
  (if x = 0 then 0 else x * g (1 - ((x + t) * r - zval) / x)) +
  (if 1 - x = 0 then 0 else (1 - x) * g (1 - ((1 - (x + t)) * r + (1 - σ) * zval) / (1 - x)))

private lemma branchCost_zero (g : ℝ → ℝ) (x σ r : ℝ) :
    branchCost g 0 x 0 σ r = g (1 - r) := by
  unfold branchCost
  have h1 : (if x = 0 then 0 else x * g (1 - ((x + 0) * r - 0) / x)) = x * g (1 - r) := by
    split_ifs with hx
    · simp [hx]
    · simp [mul_div_cancel_left₀ r hx]
  have h2 : (if 1 - x = 0 then 0 else
      (1 - x) * g (1 - ((1 - (x + 0)) * r + (1 - σ) * 0) / (1 - x))) = (1 - x) * g (1 - r) := by
    split_ifs with hx
    · simp [hx]
    · simp [mul_div_cancel_left₀ r hx]
  rw [h1, h2]; ring

private lemma setIntegral_post_cov_eq_branchCost (h_lem_4_2 : S_lem_4_2)
    {n : ℕ} (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (act : SelectionAction n)
    (i : Option (Fin n)) {w : ℝ} (hw : 0 < w) (h : VertexRecord n)
    (g : ℝ → ℝ) (hg_cont : Continuous g) {M : ℝ} (hg_bdd : ∀ u, |g u| ≤ M) :
    let st := alg1Run n history
    let st' := alg1Step st a act
    letI := st'.instMeasurableSpace
    let σ : ℝ := if w ≤ vertexWeight a i then 1 else 0
    let r : ℝ := 1 - preCov st i w h
    ∫ p in {p : st'.Ω | st.record p.1 i = h}, g (st'.condCoverage i w p) ∂st'.μ =
      (st.μ {ω | st.record ω i = h}).toReal *
        branchCost g (act.d i) (alg1PredMass act.d h.order i)
          (interpFin ((encodeAction act).2 i h.order) r) σ r := by
  intro st st'
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  letI := st'.instMeasurableSpace
  letI := st'.isProbabilityMeasure
  intro σ r
  have hinv := alg1Inv_of_history history
  have hinv' : StateInv st' (history ++ [(a, act)]) := alg1Step_inv st history (a, act) hinv
  let A : Set st'.Ω := {p | st.record p.1 i = h}
  have hA_meas : MeasurableSet A :=
    ((hinv.measurable_record i).comp measurable_fst) (MeasurableSet.singleton h)
  have hA_mu : st'.μ A = st.μ {ω | st.record ω i = h} :=
    alg1Step_record_pre_measure st a act i h
  have hlem := (h_lem_4_2 n history a act).2 i w hw
  by_cases hA0 : st'.μ A = 0
  · rw [setIntegral_measure_zero _ hA0, ← hA_mu, hA0, ENNReal.toReal_zero, zero_mul]
  · by_cases ht : 0 < act.d i
    · have hae := hlem.1 ht
      obtain ⟨p₀, hp₀A, hp₀⟩ := exists_mem_of_ae_of_measure_ne_zero hA0 hae
      have hp₀_rec : st.record p₀.1 i = h := hp₀A
      have hp₀_ord : st.order p₀.1 = h.order := by rw [← hinv.record_order i p₀.1, hp₀_rec]
      set x : ℝ := alg1PredMass act.d h.order i
      set t : ℝ := act.d i
      set zval : ℝ := interpFin ((encodeAction act).2 i h.order) r
      have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := by
        have hv := preCov_mem_Icc st i w h
        exact ⟨sub_nonneg.mpr hv.2, sub_le_self 1 hv.1⟩
      have hzval : zval = act.Z i h.order r := interpFin_encodeAction_of_pos act i h.order ht hr_mem
      have hx_nn : 0 ≤ x := alg1PredMass_nonneg act.d_mem_simplex h.order i
      have hxt_le : x + t ≤ 1 := alg1PredMass_add_le_one act.d_mem_simplex h.order i
      have h1x_ne : 1 - x ≠ 0 := by linarith
      let Ki : st'.Ω → Option (Option (Fin n)) :=
        fun p => alg1EarlierWinner (st.order p.1) (alg1Winner st act p.1 p.2.1 p.2.2) i
      have hKi_meas : Measurable Ki :=
        (measurable_of_countable (fun q : PermanentOrder (Option (Fin n)) × Option (Option (Fin n)) =>
          alg1EarlierWinner q.1 q.2 i)).comp
          ((hinv.measurable_order.comp measurable_fst).prodMk (measurable_alg1Winner hinv act))
      let E1 : Set st'.Ω := {p | Ki p ≠ none}
      let E0 : Set st'.Ω := {p | Ki p = none}
      have hE0_meas : MeasurableSet E0 := hKi_meas (MeasurableSet.singleton none)
      have hE1_meas : MeasurableSet E1 := hE0_meas.compl
      have hcond1 : condProb st'.μ (fun p => st.record p.1 i) h E1 = x := by
        have := hp₀.2.2.2.1
        dsimp only at this
        rwa [hp₀_rec, hp₀_ord] at this
      have hcond0 : condProb st'.μ (fun p => st.record p.1 i) h E0 = 1 - x := by
        have := hp₀.2.2.2.2.1
        dsimp only at this
        rwa [hp₀_rec, hp₀_ord] at this
      have hmu1 : (st'.μ (A ∩ E1)).toReal = (st'.μ A).toReal * x := by
        rw [measure_inter_toReal_eq_mul_condProb st'.μ _ h E1 hA_meas, hcond1]
      have hmu0 : (st'.μ (A ∩ E0)).toReal = (st'.μ A).toReal * (1 - x) := by
        rw [measure_inter_toReal_eq_mul_condProb st'.μ _ h E0 hA_meas, hcond0]
      have hg_int : Integrable (fun p => g (st'.condCoverage i w p)) st'.μ :=
        Integrable.of_bound
          (hg_cont.measurable.comp (measurable_condCoverage hinv' i w)).aestronglyMeasurable M
          (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hg_bdd _)
      have hA_split : A = (A ∩ E1) ∪ (A ∩ E0) := by
        ext p; simp only [Set.mem_union, Set.mem_inter_iff, E1, E0, Set.mem_setOf_eq]
        by_cases hk : Ki p = none <;> simp [hk]
      have hdisj : Disjoint (A ∩ E1) (A ∩ E0) :=
        Set.disjoint_left.mpr fun p h1 h2 => h1.2 h2.2
      have hint1 : ∫ p in A ∩ E1, g (st'.condCoverage i w p) ∂st'.μ =
          (st'.μ A).toReal * (if x = 0 then 0 else x * g (1 - ((x + t) * r - zval) / x)) := by
        by_cases hx0 : x = 0
        · rw [if_pos hx0, mul_zero]
          have h0 : st'.μ (A ∩ E1) = 0 := by
            have : (st'.μ (A ∩ E1)).toReal = 0 := by rw [hmu1, hx0, mul_zero]
            exact (ENNReal.toReal_eq_zero_iff _).mp this |>.resolve_right (measure_ne_top _ _)
          exact setIntegral_measure_zero _ h0
        · rw [if_neg hx0]
          have hxpos : 0 < x := lt_of_le_of_ne hx_nn (Ne.symm hx0)
          have hcongr : ∀ᵐ p ∂st'.μ, p ∈ A ∩ E1 →
              g (st'.condCoverage i w p) = g (1 - ((x + t) * r - zval) / x) := by
            filter_upwards [hae] with p hp ⟨hpA, hpE1⟩
            have hrec : st.record p.1 i = h := hpA
            have hord : st.order p.1 = h.order := by rw [← hinv.record_order i p.1, hrec]
            have hunc : st.condUncovered i w p.1 = r := by
              simp [SelectionState.condUncovered, SelectionState.condCoverage, UL.condCoverage,
                r, preCov, hrec]
            have hv' := hp.2.2.2.2.2.1 (by rwa [hord]) hpE1
            rw [hord, hunc] at hv'
            rw [hv', hzval]
          rw [setIntegral_congr_ae (hA_meas.inter hE1_meas) hcongr, setIntegral_const,
            smul_eq_mul, Measure.real, hmu1, mul_assoc]
      have hint0 : ∫ p in A ∩ E0, g (st'.condCoverage i w p) ∂st'.μ =
          (st'.μ A).toReal * (if 1 - x = 0 then 0 else
            (1 - x) * g (1 - ((1 - (x + t)) * r + (1 - σ) * zval) / (1 - x))) := by
        rw [if_neg h1x_ne]
        have hcongr : ∀ᵐ p ∂st'.μ, p ∈ A ∩ E0 →
            g (st'.condCoverage i w p) =
              g (1 - ((1 - (x + t)) * r + (1 - σ) * zval) / (1 - x)) := by
          filter_upwards [hae] with p hp ⟨hpA, hpE0⟩
          have hrec : st.record p.1 i = h := hpA
          have hord : st.order p.1 = h.order := by rw [← hinv.record_order i p.1, hrec]
          have hunc : st.condUncovered i w p.1 = r := by
            simp [SelectionState.condUncovered, SelectionState.condCoverage, UL.condCoverage,
              r, preCov, hrec]
          have hv' := hp.2.2.2.2.2.2 hpE0
          rw [hord, hunc] at hv'
          rw [hv', hzval]
        rw [setIntegral_congr_ae (hA_meas.inter hE0_meas) hcongr, setIntegral_const,
          smul_eq_mul, Measure.real, hmu0, mul_assoc]
      change ∫ p in A, g (st'.condCoverage i w p) ∂st'.μ = _
      rw [hA_split, setIntegral_union hdisj (hA_meas.inter hE0_meas)
        hg_int.integrableOn hg_int.integrableOn, hint1, hint0, ← hA_mu]
      unfold branchCost
      ring
    · have ht0 : act.d i = 0 := le_antisymm (not_lt.mp ht) (act.d_mem_simplex.1 i)
      have hae := hlem.2 ht0
      have hz0 : interpFin ((encodeAction act).2 i h.order) r = 0 :=
        interpFin_encodeAction_of_zero act i h.order ht0 r
      have hcongr : ∀ᵐ p ∂st'.μ, p ∈ A → g (st'.condCoverage i w p) = g (1 - r) := by
        filter_upwards [hae] with p hp hpA
        have hrec : st.record p.1 i = h := hpA
        rw [hp]
        have hv : st.condCoverage i w p.1 = 1 - r := by
          simp [SelectionState.condCoverage, UL.condCoverage, r, preCov, hrec]
        rw [hv]
      change ∫ p in A, g (st'.condCoverage i w p) ∂st'.μ = _
      rw [setIntegral_congr_ae hA_meas hcongr, setIntegral_const, smul_eq_mul, Measure.real,
        hA_mu, ht0, hz0, branchCost_zero]

private lemma integral_level_gain_eq (h_lem_4_2 : S_lem_4_2)
    {n : ℕ} (history : List (Arrival n × SelectionAction n))
    (Sr : Finset (VertexRecord n))
    (hSr : ∀ i ω, (alg1Run n history).record ω i ∈ Sr)
    (a : Arrival n) (act : SelectionAction n)
    (i : Option (Fin n)) {w : ℝ} (hw : 0 < w) :
    let st := alg1Run n history
    let st' := alg1Step st a act
    letI := st'.instMeasurableSpace
    let σ : ℝ := if w ≤ vertexWeight a i then 1 else 0
    ∫ p : st'.Ω,
        ((if w ≤ st'.value p i then (1 : ℝ) else 0) -
          (if w ≤ st.value p.1 i then (1 : ℝ) else 0)) ∂st'.μ =
      ∑ h ∈ Sr, (st.μ {ω | st.record ω i = h}).toReal *
        (σ * interpFin ((encodeAction act).2 i h.order) (1 - preCov st i w h)) := by
  intro st st'
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  letI := st'.instMeasurableSpace
  letI := st'.isProbabilityMeasure
  intro σ
  have hinv := alg1Inv_of_history history
  have hinv' : StateInv st' (history ++ [(a, act)]) := alg1Step_inv st history (a, act) hinv
  by_cases ht : 0 < act.d i
  · let Δ : st'.Ω → ℝ := fun p =>
      (if w ≤ st'.value p i then (1 : ℝ) else 0) - (if w ≤ st.value p.1 i then (1 : ℝ) else 0)
    have hΔ_meas : Measurable Δ :=
      (Measurable.ite (measurableSet_le measurable_const (hinv'.measurable_value i))
        measurable_const measurable_const).sub
      (Measurable.ite (measurableSet_le measurable_const
        ((hinv.measurable_value i).comp measurable_fst)) measurable_const measurable_const)
    have hΔ_int : Integrable Δ st'.μ :=
      Integrable.of_bound hΔ_meas.aestronglyMeasurable 2
        (Filter.Eventually.of_forall fun p => by
          dsimp [Δ]; split_ifs <;> norm_num)
    have huniv : (Set.univ : Set st'.Ω) = ⋃ h ∈ Sr, {p : st'.Ω | st.record p.1 i = h} := by
      ext p; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_setOf_eq, true_iff]
      exact ⟨st.record p.1 i, hSr i p.1, rfl⟩
    have hae := ((h_lem_4_2 n history a act).2 i w hw).1 ht
    change ∫ p, Δ p ∂st'.μ = _
    rw [← setIntegral_univ, huniv, integral_biUnion_finset]
    · refine Finset.sum_congr rfl fun h _ => ?_
      let A : Set st'.Ω := {p | st.record p.1 i = h}
      have hA_mu : st'.μ A = st.μ {ω | st.record ω i = h} :=
        alg1Step_record_pre_measure st a act i h
      by_cases hA0 : st'.μ A = 0
      · rw [setIntegral_measure_zero _ hA0, ← hA_mu, hA0, ENNReal.toReal_zero, zero_mul]
      · obtain ⟨p₀, hp₀A, hp₀⟩ := exists_mem_of_ae_of_measure_ne_zero hA0 hae
        have hrec : st.record p₀.1 i = h := hp₀A
        have hord : st.order p₀.1 = h.order := by rw [← hinv.record_order i p₀.1, hrec]
        have hunc : st.condUncovered i w p₀.1 = 1 - preCov st i w h := by
          simp [SelectionState.condUncovered, SelectionState.condCoverage, UL.condCoverage,
            preCov, hrec]
        have hr_mem : 1 - preCov st i w h ∈ Set.Icc (0 : ℝ) 1 := by
          have hv := preCov_mem_Icc st i w h
          exact ⟨sub_nonneg.mpr hv.2, sub_le_self 1 hv.1⟩
        have hcond := hp₀.2.2.1
        dsimp only at hcond
        rw [hrec, hord, hunc] at hcond
        rw [setIntegral_eq_mul_integral_cond st'.μ Δ, hcond, hA_mu,
          interpFin_encodeAction_of_pos act i h.order ht hr_mem]
    · exact fun h _ => ((hinv.measurable_record i).comp measurable_fst) (MeasurableSet.singleton h)
    · intro x _ y _ hxy
      exact Set.disjoint_left.mpr fun p hx hy => hxy (hx.symm.trans hy)
    · exact fun _ _ => hΔ_int.integrableOn
  · have ht0 : act.d i = 0 := le_antisymm (not_lt.mp ht) (act.d_mem_simplex.1 i)
    have hlhs : ∀ p : st'.Ω, st'.value p i = st.value p.1 i := fun p => by
      change (if alg1Winner st act p.1 p.2.1 p.2.2 = some i then _ else _) = _
      rw [if_neg (alg1Winner_ne_some_of_d_eq_zero st act p.1 p.2.1 p.2.2 ht0)]
    simp [hlhs, interpFin_encodeAction_of_zero act i _ ht0]

private noncomputable def levelGainFormula {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (Sr : Finset (VertexRecord n))
    (a : Arrival n) (i : Option (Fin n)) (w : ℝ) (ξ : ActionParam n) : ℝ :=
  let st := alg1Run n history
  let σ : ℝ := if w ≤ vertexWeight a i then 1 else 0
  ∑ h ∈ Sr, (st.μ {ω | st.record ω i = h}).toReal *
    (σ * interpFin (ξ.2 i h.order) (1 - preCov st i w h))

private noncomputable def gridSum {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (i : Option (Fin n))
    (f : ℝ → ℝ) : ℝ :=
  let W := weightGrid history a i
  have hpos : 0 < W.card := Finset.card_pos.mpr ⟨0, zero_mem_weightGrid history a i⟩
  let m := W.card - 1
  have hm : W.card = m + 1 := (Nat.sub_add_cancel hpos).symm
  let u := W.orderEmbOfFin hm
  ∑ k : Fin m, (u k.succ - u k.castSucc) * f (u k.succ)

private noncomputable def gainFormula {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (Sr : Finset (VertexRecord n))
    (a : Arrival n) (ξ : ActionParam n) : ℝ :=
  ∑ i : Fin n, gridSum history a (some i) (fun w => levelGainFormula history Sr a (some i) w ξ)

private noncomputable def rivalCostFormula {n : ℕ} (T : CostTable)
    (history : List (Arrival n × SelectionAction n)) (Sr : Finset (VertexRecord n))
    (a : Arrival n) (i : Option (Fin n)) (w : ℝ) (B : OfflineWithPhantom n)
    (ξ : ActionParam n) : ℝ :=
  let st := alg1Run n history
  let σ : ℝ := if w ≤ vertexWeight a i then 1 else 0
  let q' : ℝ := exposureUpdate (exposure history i w) (ξ.1 i) σ
  ∑ e : Fin 2, ∑ h ∈ Sr,
    rivalProb h.order i B e *
      ((st.μ {ω | st.record ω i = h}).toReal *
        branchCost (fun u => T.eval (h.order.keyClass i) e q' u)
          (ξ.1 i) (alg1PredMass ξ.1 h.order i)
          (interpFin (ξ.2 i h.order) (1 - preCov st i w h)) σ (1 - preCov st i w h))

private noncomputable def potLevelFormula {n : ℕ} (T : CostTable)
    (history : List (Arrival n × SelectionAction n)) (Sr : Finset (VertexRecord n))
    (a : Arrival n) (i : Option (Fin n)) (w : ℝ) (ξ : ActionParam n) : ℝ :=
  let σ : ℝ := if w ≤ vertexWeight a i then 1 else 0
  let q' : ℝ := exposureUpdate (exposure history i w) (ξ.1 i) σ
  let X' : ℝ := indepCoverageUpdate (indepCoverage history i w) (ξ.1 i) σ
  (rivalsOf i).sup'
    ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
    (fun B => rivalCostFormula T history Sr a i w B ξ) - T.evalBaseline q' * X'

private noncomputable def newPotFormula {n : ℕ} (T : CostTable)
    (history : List (Arrival n × SelectionAction n)) (Sr : Finset (VertexRecord n))
    (a : Arrival n) (i : Fin n) (ξ : ActionParam n) : ℝ :=
  gridSum history a (some i) (fun w => potLevelFormula T history Sr a (some i) w ξ)

private lemma rowGameGain_eq_gainFormula (h_lem_4_2 : S_lem_4_2)
    {n : ℕ} (history : List (Arrival n × SelectionAction n))
    (Sr : Finset (VertexRecord n))
    (hSr : ∀ i ω, (alg1Run n history).record ω i ∈ Sr)
    (a : Arrival n) (act : SelectionAction n) :
    rowGameGain history a act = gainFormula history Sr a (encodeAction act) := by
  let st := alg1Run n history
  let st' := alg1Step st a act
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  letI := st'.instMeasurableSpace
  letI := st'.isProbabilityMeasure
  have hinv := alg1Inv_of_history history
  have hinv' : StateInv st' (history ++ [(a, act)]) := alg1Step_inv st history (a, act) hinv
  have hdiff_int : ∀ i : Fin n,
      Integrable (fun p : st'.Ω => st'.value p (some i) - st.value p.1 (some i)) st'.μ := by
    intro i
    let W := weightGrid history a (some i)
    let C : ℝ := ∑ y ∈ W, y
    have hmem_le : ∀ y ∈ W, 0 ≤ y ∧ y ≤ C := fun y hy =>
      ⟨weightGrid_nonneg history a (some i) hy,
       Finset.single_le_sum (fun z hz => weightGrid_nonneg history a (some i) hz) hy⟩
    have hmeas : Measurable (fun p : st'.Ω => st'.value p (some i) - st.value p.1 (some i)) :=
      (hinv'.measurable_value (some i)).sub ((hinv.measurable_value (some i)).comp measurable_fst)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (C + C)
      (Filter.Eventually.of_forall fun p => ?_)
    have hv : st.value p.1 (some i) ∈ W := by
      rcases hinv.value_mem (some i) p.1 with h0 | ⟨q, hq, hval⟩
      · exact h0 ▸ zero_mem_weightGrid _ _ _
      · exact hval ▸ vertexWeight_mem_weightGrid_hist a (some i) hq
    have hv' : st'.value p (some i) ∈ W := by
      rcases hinv'.value_mem (some i) p with h0 | ⟨q, hq, hval⟩
      · exact h0 ▸ zero_mem_weightGrid _ _ _
      · rcases List.mem_append.mp hq with hqh | hqa
        · exact hval ▸ vertexWeight_mem_weightGrid_hist a (some i) hqh
        · rw [List.mem_singleton.mp hqa] at hval
          exact hval ▸ vertexWeight_mem_weightGrid_cur history a (some i)
    have ⟨h1, h2⟩ := hmem_le _ hv
    have ⟨h3, h4⟩ := hmem_le _ hv'
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  unfold rowGameGain gainFormula
  have hsub : (fun p : st'.Ω =>
      (∑ i : Fin n, st'.value p (some i)) - (∑ i : Fin n, st.value p.1 (some i))) =
      fun p => ∑ i : Fin n, (st'.value p (some i) - st.value p.1 (some i)) := by
    ext p; rw [Finset.sum_sub_distrib]
  change ∫ p : st'.Ω, ((∑ i : Fin n, st'.value p (some i)) -
    (∑ i : Fin n, st.value p.1 (some i))) ∂st'.μ = _
  rw [hsub, integral_finset_sum _ (fun i _ => hdiff_int i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold gridSum
  dsimp only
  set W := weightGrid history a (some i)
  have hpos : 0 < W.card := Finset.card_pos.mpr ⟨0, zero_mem_weightGrid history a (some i)⟩
  set m := W.card - 1
  have hm : W.card = m + 1 := (Nat.sub_add_cancel hpos).symm
  set u := W.orderEmbOfFin hm
  have hu0 : u 0 = 0 := grid_zero_eq hm (zero_mem_weightGrid _ _ _) (fun _ => weightGrid_nonneg _ _ _)
  have hval_eq : ∀ y ∈ W,
      y = ∑ k : Fin m, (u k.succ - u k.castSucc) * (if u k.succ ≤ y then (1 : ℝ) else 0) := by
    intro y hy
    have hyr : y ∈ Set.range u := by rw [W.range_orderEmbOfFin hm]; exact hy
    obtain ⟨j, rfl⟩ := hyr
    exact eq_sum_grid_indicator u u.strictMono hu0 j
  have hpw : (fun p : st'.Ω => st'.value p (some i) - st.value p.1 (some i)) =
      fun p => ∑ k : Fin m, (u k.succ - u k.castSucc) *
        ((if u k.succ ≤ st'.value p (some i) then (1 : ℝ) else 0) -
          (if u k.succ ≤ st.value p.1 (some i) then (1 : ℝ) else 0)) := by
    ext p
    have hv : st.value p.1 (some i) ∈ W := by
      rcases hinv.value_mem (some i) p.1 with h0 | ⟨q, hq, hval⟩
      · exact h0 ▸ zero_mem_weightGrid _ _ _
      · exact hval ▸ vertexWeight_mem_weightGrid_hist a (some i) hq
    have hv' : st'.value p (some i) ∈ W := by
      rcases hinv'.value_mem (some i) p with h0 | ⟨q, hq, hval⟩
      · exact h0 ▸ zero_mem_weightGrid _ _ _
      · rcases List.mem_append.mp hq with hqh | hqa
        · exact hval ▸ vertexWeight_mem_weightGrid_hist a (some i) hqh
        · rw [List.mem_singleton.mp hqa] at hval
          exact hval ▸ vertexWeight_mem_weightGrid_cur history a (some i)
    conv_lhs => rw [hval_eq _ hv', hval_eq _ hv, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => (mul_sub _ _ _).symm
  rw [hpw, integral_finset_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
    have huk_pos : 0 < u k.succ := by
      rw [← hu0]; exact u.strictMono (Fin.succ_pos k)
    congr 1
    exact integral_level_gain_eq h_lem_4_2 history Sr hSr a act (some i) huk_pos
  · intro k _
    refine Integrable.const_mul ?_ _
    have hm_k : Measurable (fun p : st'.Ω =>
        (if u k.succ ≤ st'.value p (some i) then (1 : ℝ) else 0) -
          (if u k.succ ≤ st.value p.1 (some i) then (1 : ℝ) else 0)) :=
      (Measurable.ite (measurableSet_le measurable_const (hinv'.measurable_value (some i)))
        measurable_const measurable_const).sub
      (Measurable.ite (measurableSet_le measurable_const
        ((hinv.measurable_value (some i)).comp measurable_fst)) measurable_const measurable_const)
    exact Integrable.of_bound hm_k.aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)

private lemma continuous_costTable_eval_snd (T : CostTable) (τ : Fin 4) (e : Fin 2) (q : ℝ) :
    Continuous (fun u : ℝ => T.eval τ e q u) :=
  (continuous_costTable_eval T τ e).comp (continuous_const.prodMk continuous_id)

set_option maxHeartbeats 800000 in
private lemma rivalExpectedCost_eq_rivalCostFormula (h_lem_4_2 : S_lem_4_2)
    {n : ℕ} (T : CostTable) (history : List (Arrival n × SelectionAction n))
    (Sr : Finset (VertexRecord n))
    (hSr : ∀ i ω, (alg1Run n history).record ω i ∈ Sr)
    (a : Arrival n) (act : SelectionAction n)
    (i : Option (Fin n)) {w : ℝ} (hw : 0 < w) (B : OfflineWithPhantom n) :
    rivalExpectedCost T (alg1Step (alg1Run n history) a act)
        (exposureUpdate (exposure history i w) (act.d i) (if w ≤ vertexWeight a i then 1 else 0))
        i w B =
      rivalCostFormula T history Sr a i w B (encodeAction act) := by
  let st := alg1Run n history
  let st' := alg1Step st a act
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  letI := st'.instMeasurableSpace
  letI := st'.isProbabilityMeasure
  have hinv := alg1Inv_of_history history
  have hinv' : StateInv st' (history ++ [(a, act)]) := alg1Step_inv st history (a, act) hinv
  obtain ⟨M, _, hM⟩ := costTable_eval_bdd T
  unfold rivalCostFormula
  dsimp only
  rw [show (encodeAction act).1 = act.d from rfl]
  set σ : ℝ := if w ≤ vertexWeight a i then 1 else 0
  set q' : ℝ := exposureUpdate (exposure history i w) (act.d i) σ
  change rivalExpectedCost T st' q' i w B = _
  rw [rivalExpectedCost_eq_sum_integral T hinv' q' i w B]
  refine Finset.sum_congr rfl fun e _ => ?_
  have huniv : (Set.univ : Set st'.Ω) = ⋃ h ∈ Sr, {p : st'.Ω | st.record p.1 i = h} := by
    ext p; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_setOf_eq, true_iff]
    exact ⟨st.record p.1 i, hSr i p.1, rfl⟩
  have hA_meas : ∀ h, MeasurableSet {p : st'.Ω | st.record p.1 i = h} := fun h =>
    ((hinv.measurable_record i).comp measurable_fst) (MeasurableSet.singleton h)
  have hcongr : ∀ h, Set.EqOn
      (fun p : st'.Ω => rivalProb (st'.order p) i B e *
        T.eval ((st'.order p).keyClass i) e q' (st'.condCoverage i w p))
      (fun p : st'.Ω => rivalProb h.order i B e *
        T.eval (h.order.keyClass i) e q' (st'.condCoverage i w p))
      {p : st'.Ω | st.record p.1 i = h} := by
    intro h p hp
    have ho : st'.order p = h.order := by
      change st.order p.1 = h.order; rw [← hinv.record_order i p.1, hp]
    dsimp only
    rw [ho]
  rw [← setIntegral_univ, huniv, integral_biUnion_finset]
  · refine Finset.sum_congr rfl fun h _ => ?_
    rw [setIntegral_congr_fun (hA_meas h) (hcongr h), integral_const_mul]
    refine congrArg (rivalProb h.order i B e * ·) ?_
    exact setIntegral_post_cov_eq_branchCost h_lem_4_2 history a act i hw h
      (fun u => T.eval (h.order.keyClass i) e q' u)
      (continuous_costTable_eval_snd T (h.order.keyClass i) e q')
      (fun u => hM _ _ _ u)
  · exact fun h _ => hA_meas h
  · intro x _ y _ hxy
    exact Set.disjoint_left.mpr fun p hx hy => hxy (hx.symm.trans hy)
  · intro h _
    have hg_cont := continuous_costTable_eval_snd T (h.order.keyClass i) e q'
    have hg_int : Integrable (fun p : st'.Ω =>
        T.eval (h.order.keyClass i) e q' (st'.condCoverage i w p)) st'.μ :=
      Integrable.of_bound
        (hg_cont.measurable.comp (measurable_condCoverage hinv' i w)).aestronglyMeasurable M
        (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hM _ _ _ _)
    exact ((hg_int.const_mul (rivalProb h.order i B e)).integrableOn).congr_fun
      (hcongr h).symm (hA_meas h)

private lemma potentialLevel_eq_potLevelFormula (h_lem_4_2 : S_lem_4_2)
    {n : ℕ} (T : CostTable) (history : List (Arrival n × SelectionAction n))
    (Sr : Finset (VertexRecord n))
    (hSr : ∀ i ω, (alg1Run n history).record ω i ∈ Sr)
    (a : Arrival n) (act : SelectionAction n)
    (i : Option (Fin n)) {w : ℝ} (hw : 0 < w) :
    potentialLevel T (history ++ [(a, act)]) i w =
      potLevelFormula T history Sr a i w (encodeAction act) := by
  unfold potentialLevel stateLevelPotential potLevelFormula
  dsimp only
  rw [alg1Run_append_singleton, exposure_append_singleton, indepCoverage_append_singleton,
    show (encodeAction act).1 = act.d from rfl]
  refine congrArg (· - _) (Finset.sup'_congr _ rfl fun B _ => ?_)
  exact rivalExpectedCost_eq_rivalCostFormula h_lem_4_2 T history Sr hSr a act i hw B

private lemma rowGameNewPotential_eq_newPotFormula (h_lem_4_2 : S_lem_4_2)
    {n : ℕ} (history : List (Arrival n × SelectionAction n))
    (Sr : Finset (VertexRecord n))
    (hSr : ∀ i ω, (alg1Run n history).record ω i ∈ Sr)
    (a : Arrival n) (act : SelectionAction n) (i : Fin n) :
    rowGameNewPotential paperCostTable history a act i =
      newPotFormula paperCostTable history Sr a i (encodeAction act) := by
  let hist' := history ++ [(a, act)]
  have hinv' := alg1Inv_of_history hist'
  unfold rowGameNewPotential potential newPotFormula gridSum
  dsimp only
  set W := weightGrid history a (some i)
  have hpos : 0 < W.card := Finset.card_pos.mpr ⟨0, zero_mem_weightGrid history a (some i)⟩
  set m := W.card - 1
  have hm : W.card = m + 1 := (Nat.sub_add_cancel hpos).symm
  set u := W.orderEmbOfFin hm
  have hu0 : u 0 = 0 := grid_zero_eq hm (zero_mem_weightGrid _ _ _) (fun _ => weightGrid_nonneg _ _ _)
  have hmem_W : ∀ p ∈ hist', vertexWeight p.1 (some i) ∈ W := fun p hp => by
    rcases List.mem_append.mp hp with hph | hpa
    · exact vertexWeight_mem_weightGrid_hist a (some i) hph
    · rw [List.mem_singleton.mp hpa]; exact vertexWeight_mem_weightGrid_cur history a (some i)
  rw [setIntegral_Ioi_of_grid u u.strictMono hu0]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have huk_pos : 0 < u k.succ := by rw [← hu0]; exact u.strictMono (Fin.succ_pos k)
    rw [potentialLevel_eq_potLevelFormula h_lem_4_2 paperCostTable history Sr hSr a act (some i)
      huk_pos]
  · intro k w hw
    have hw_pos : 0 < w :=
      lt_of_le_of_lt (hu0 ▸ u.monotone (Fin.zero_le k.castSucc)) hw.1
    have huk_pos : 0 < u k.succ := lt_of_lt_of_le hw_pos hw.2
    exact potentialLevel_congr_of_grid paperCostTable hist' hinv' (some i) hw_pos huk_pos
      fun p hp => grid_le_iff hm k hw (hmem_W p hp)
  · intro w hw
    have hw_pos : 0 < w :=
      lt_of_le_of_lt (hu0 ▸ u.monotone (Fin.zero_le (Fin.last m))) hw
    exact potentialLevel_paper_eq_zero_above hist' hinv' (some i) hw_pos
      fun p hp => grid_lt_of_gt_last hm hw (hmem_W p hp)

private lemma continuousOn_weighted_perspective
    {X α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    {S : Set X} {g : α → ℝ → ℝ} {q : X → α} {z num : X → ℝ}
    (hg_cont : Continuous (fun p : α × ℝ => g p.1 p.2))
    {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ a u, |g a u| ≤ M)
    (hq : ContinuousOn q S) (hz : ContinuousOn z S) (hnum : ContinuousOn num S)
    (hz_nonneg : ∀ p ∈ S, 0 ≤ z p) :
    ContinuousOn (fun p => if z p = 0 then 0 else z p * g (q p) (1 - num p / z p)) S := by
  intro p₀ hp₀
  by_cases hz0 : z p₀ = 0
  · rw [ContinuousWithinAt, if_pos hz0, tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (g := fun p => M * z p)
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with p hp
      dsimp only [Function.comp_def]
      split_ifs with hzp
      · simp [mul_nonneg hM (hz_nonneg p hp)]
      · rw [abs_mul, abs_of_nonneg (hz_nonneg p hp), mul_comm]
        exact mul_le_mul_of_nonneg_right (hg_bdd _ _) (hz_nonneg p hp)
    · simpa [hz0] using (tendsto_const_nhds (x := M)).mul (hz p₀ hp₀)
  · have h_ev : ∀ᶠ p in nhdsWithin p₀ S, z p ≠ 0 := (hz p₀ hp₀).eventually_ne hz0
    have h_cont_main : ContinuousWithinAt (fun p => z p * g (q p) (1 - num p / z p)) S p₀ :=
      (hz p₀ hp₀).mul (hg_cont.continuousAt.comp_continuousWithinAt
        ((hq p₀ hp₀).prodMk (tendsto_const_nhds.sub ((hnum p₀ hp₀).div (hz p₀ hp₀) hz0))))
    refine ContinuousWithinAt.congr_of_eventuallyEq h_cont_main ?_ (if_neg hz0)
    filter_upwards [h_ev] with p hp
    exact if_neg hp

private lemma continuousOn_finset_sup' {X ι : Type*} [TopologicalSpace X] [DecidableEq ι]
    {S : Set X} (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ)
    (hf : ∀ b ∈ s, ContinuousOn (f b) S) :
    ContinuousOn (fun x => s.sup' hs (fun b => f b x)) S := by
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert b t hbt ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x => (insert b t).sup' hs (fun c => f c x)) =
          fun x => max (f b x) (t.sup' ht (fun c => f c x)) := by
        ext x; simp [Finset.sup'_insert ht]
      rw [heq]
      have hmax_cont : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := by fun_prop
      have hpair : ContinuousOn (fun x => (f b x, t.sup' ht (fun c => f c x))) S := fun x hx =>
        ContinuousWithinAt.prodMk (hf b (Finset.mem_insert_self b t) x hx)
          (ih ht (fun c hc => hf c (Finset.mem_insert_of_mem hc)) x hx)
      exact hmax_cont.comp_continuousOn hpair
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa using hf b (Finset.mem_singleton_self b)

private lemma continuousOn_gainFormula {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (Sr : Finset (VertexRecord n))
    (a : Arrival n) :
    ContinuousOn (gainFormula history Sr a) (actionSet n) := by
  refine Continuous.continuousOn ?_
  unfold gainFormula gridSum levelGainFormula
  refine continuous_finset_sum _ fun i _ => ?_
  dsimp only
  refine continuous_finset_sum _ fun k _ => continuous_const.mul ?_
  refine continuous_finset_sum _ fun h _ => continuous_const.mul (continuous_const.mul ?_)
  exact (continuous_interpFin_apply _).comp
    ((continuous_apply h.order).comp ((continuous_apply (some i)).comp continuous_snd))

private lemma continuousOn_potLevelFormula {n : ℕ} (T : CostTable)
    (history : List (Arrival n × SelectionAction n)) (Sr : Finset (VertexRecord n))
    (a : Arrival n) (i : Fin n) (w : ℝ) :
    ContinuousOn (potLevelFormula T history Sr a (some i) w) (actionSet n) := by
  obtain ⟨M, hM0, hM⟩ := costTable_eval_bdd T
  unfold potLevelFormula
  dsimp only
  set σ : ℝ := if w ≤ vertexWeight a (some i) then 1 else 0
  have ht_cont : ContinuousOn (fun ξ : ActionParam n => ξ.1 (some i)) (actionSet n) :=
    ((continuous_apply (some i)).comp continuous_fst).continuousOn
  have hq_cont : ContinuousOn
      (fun ξ : ActionParam n => exposureUpdate (exposure history (some i) w) (ξ.1 (some i)) σ)
      (actionSet n) := by
    have hupd : Continuous (fun t : ℝ => exposureUpdate (exposure history (some i) w) t σ) := by
      unfold exposureUpdate; fun_prop
    exact hupd.comp_continuousOn ht_cont
  have hX_cont : ContinuousOn
      (fun ξ : ActionParam n =>
        indepCoverageUpdate (indepCoverage history (some i) w) (ξ.1 (some i)) σ)
      (actionSet n) := by
    unfold indepCoverageUpdate
    exact continuousOn_const.add ((continuousOn_const.mul ht_cont).mul continuousOn_const)
  refine ContinuousOn.sub ?_
    (((continuous_costTable_evalBaseline T).comp_continuousOn hq_cont).mul hX_cont)
  refine continuousOn_finset_sup' (rivalsOf (some i)) _
    (fun B ξ => rivalCostFormula T history Sr a (some i) w B ξ) fun B _ => ?_
  unfold rivalCostFormula
  dsimp only
  refine continuousOn_finset_sum _ fun e _ => continuousOn_finset_sum _ fun h _ => ?_
  refine continuousOn_const.mul (continuousOn_const.mul ?_)
  set r : ℝ := 1 - preCov (alg1Run n history) (some i) w h
  have hx_cont : ContinuousOn (fun ξ : ActionParam n => alg1PredMass ξ.1 h.order (some i))
      (actionSet n) :=
    ((continuous_alg1PredMass h.order (some i)).comp continuous_fst).continuousOn
  have hz_cont : ContinuousOn (fun ξ : ActionParam n => interpFin (ξ.2 (some i) h.order) r)
      (actionSet n) :=
    ((continuous_interpFin_apply r).comp
      ((continuous_apply h.order).comp ((continuous_apply (some i)).comp continuous_snd))).continuousOn
  unfold branchCost
  refine ContinuousOn.add ?_ ?_
  · exact continuousOn_weighted_perspective
      (g := fun q u => T.eval (h.order.keyClass (some i)) e q u)
      (continuous_costTable_eval T _ e) hM0 (fun q u => hM _ _ q u)
      hq_cont hx_cont (((hx_cont.add ht_cont).mul continuousOn_const).sub hz_cont)
      (fun ξ hξ => alg1PredMass_nonneg hξ.1 h.order (some i))
  · exact continuousOn_weighted_perspective
      (g := fun q u => T.eval (h.order.keyClass (some i)) e q u)
      (continuous_costTable_eval T _ e) hM0 (fun q u => hM _ _ q u)
      hq_cont (continuousOn_const.sub hx_cont)
      (((continuousOn_const.sub (hx_cont.add ht_cont)).mul continuousOn_const).add
        (continuousOn_const.mul hz_cont))
      (fun ξ hξ => by
        have h1 := alg1PredMass_add_le_one hξ.1 h.order (some i)
        have h2 := hξ.1.1 (some i)
        linarith)

private lemma continuousOn_newPotFormula {n : ℕ} (T : CostTable)
    (history : List (Arrival n × SelectionAction n)) (Sr : Finset (VertexRecord n))
    (a : Arrival n) (i : Fin n) :
    ContinuousOn (newPotFormula T history Sr a i) (actionSet n) := by
  unfold newPotFormula gridSum
  dsimp only
  exact continuousOn_finset_sum _ fun k _ =>
    continuousOn_const.mul (continuousOn_potLevelFormula T history Sr a i _)

/-! ### Section 6: Carathéodory compactness, domain properties, and Sion's minimax -/

private lemma isCompact_convexHull_of_isCompact_fin {d : ℕ} {U : Set (Fin d → ℝ)}
    (hU_comp : IsCompact U) : IsCompact (convexHull ℝ U) := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp
  letI : CompactSpace U := isCompact_iff_compactSpace.mp hU_comp
  let f : stdSimplex ℝ (Fin (d + 1)) × (Fin (d + 1) → U) → (Fin d → ℝ) :=
    fun p => ∑ i : Fin (d + 1), (p.1.1 i) • (p.2 i : Fin d → ℝ)
  have hf_cont : Continuous f :=
    continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
  have hrange : convexHull ℝ U = Set.range f := by
    refine Subset.antisymm ?_ ?_
    · intro x hx
      obtain ⟨ι, hfin, z, w, hzU, hz_aff, hw_pos, hw_sum, hzx⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ d + 1 :=
        hz_aff.card_le_finrank_succ.trans
          (Nat.succ_le_succ ((Submodule.finrank_le _).trans (by simp)))
      let e : ι ↪ Fin (d + 1) :=
        (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard)
      let w' : Fin (d + 1) → ℝ := fun j =>
        if h : ∃ i : ι, e i = j then w h.choose else 0
      let z' : Fin (d + 1) → U := fun j =>
        if h : ∃ i : ι, e i = j then ⟨z h.choose, hzU (Set.mem_range_self _)⟩ else ⟨u₀, hu₀⟩
      have hw'_nn : ∀ j, 0 ≤ w' j := fun j => by
        dsimp only [w']; split_ifs with h
        · exact (hw_pos h.choose).le
        · exact le_rfl
      have hw'_sum : ∑ j : Fin (d + 1), w' j = 1 := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)),
            Finset.sum_image (fun a _ b _ hab => e.injective hab)]
        · rw [← hw_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hex : ∃ i' : ι, e i' = e i := ⟨i, rfl⟩
          dsimp only [w']; rw [dif_pos hex, e.injective hex.choose_spec]
        · intro j _ hnj
          dsimp only [w']; rw [dif_neg]
          rintro ⟨i, rfl⟩; exact hnj (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      refine ⟨(⟨w', hw'_nn, hw'_sum⟩, z'), ?_⟩
      dsimp only [f]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)),
          Finset.sum_image (fun a _ b _ hab => e.injective hab)]
      · rw [← hzx]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hex : ∃ i' : ι, e i' = e i := ⟨i, rfl⟩
        dsimp only [w', z']; rw [dif_pos hex, dif_pos hex, e.injective hex.choose_spec]
      · intro j _ hnj
        dsimp only [w']; rw [dif_neg, zero_smul]
        rintro ⟨i, rfl⟩; exact hnj (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · rintro _ ⟨⟨⟨w, hw0, hw1⟩, z⟩, rfl⟩
      have hcm := (Finset.univ : Finset (Fin (d + 1))).centerMass_mem_convexHull
        (fun j _ => hw0 j) (hw1.symm ▸ zero_lt_one) (fun j _ => (z j).2)
      rwa [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
  rw [hrange]
  exact isCompact_range hf_cont

private lemma rowGameDomain_props (n : ℕ) :
    (rowGameDomain n).Nonempty ∧ Convex ℝ (rowGameDomain n) ∧ IsCompact (rowGameDomain n) := by
  refine ⟨⟨(0, 0), by simp [rowGameDomain]⟩, ?_, ?_⟩
  · rintro ⟨p₁, s₁⟩ h₁ ⟨p₂, s₂⟩ h₂ a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (h₁.1 i)) (mul_nonneg hb (h₂.1 i)),
      fun i => add_nonneg (mul_nonneg ha (h₁.2.1 i)) (mul_nonneg hb (h₂.2.1 i)), ?_, ?_⟩
    · calc ∑ i, (a * p₁ i + b * p₂ i)
          = a * ∑ i, p₁ i + b * ∑ i, p₂ i := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ a * 1 + b * 1 := by gcongr; exact h₁.2.2.1; exact h₂.2.2.1
        _ = 1 := by linarith
    · intro i
      have hp1 := h₁.2.2.2 i
      have hp2 := h₂.2.2.2 i
      dsimp; nlinarith
  · have hsub : rowGameDomain n ⊆ (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) ×ˢ
        (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) := by
      rintro ⟨p, s⟩ ⟨hp0, hs0, _, hps⟩
      exact ⟨fun i _ => ⟨hp0 i, by linarith [hs0 i, hps i]⟩,
             fun i _ => ⟨hs0 i, by linarith [hp0 i, hps i]⟩⟩
    have hbox : IsCompact ((Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) ×ˢ
        (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1)) :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
    have hclosed : IsClosed (rowGameDomain n) := by
      have heq : rowGameDomain n =
          (⋂ i : Fin n, {ps : (Fin n → ℝ) × (Fin n → ℝ) | 0 ≤ ps.1 i}) ∩
          ((⋂ i : Fin n, {ps : (Fin n → ℝ) × (Fin n → ℝ) | 0 ≤ ps.2 i}) ∩
          ({ps : (Fin n → ℝ) × (Fin n → ℝ) | ∑ i, ps.1 i ≤ 1} ∩
          (⋂ i : Fin n, {ps : (Fin n → ℝ) × (Fin n → ℝ) | ps.1 i + ps.2 i ≤ 1}))) := by
        ext ps; simp [rowGameDomain]
      rw [heq]
      have hp : ∀ i : Fin n, Continuous (fun ps : (Fin n → ℝ) × (Fin n → ℝ) => ps.1 i) :=
        fun i => (continuous_apply i).comp continuous_fst
      have hs : ∀ i : Fin n, Continuous (fun ps : (Fin n → ℝ) × (Fin n → ℝ) => ps.2 i) :=
        fun i => (continuous_apply i).comp continuous_snd
      exact (isClosed_iInter fun i => isClosed_le continuous_const (hp i)).inter
        ((isClosed_iInter fun i => isClosed_le continuous_const (hs i)).inter
        ((isClosed_le (continuous_finset_sum _ fun i _ => hp i) continuous_const).inter
        (isClosed_iInter fun i => isClosed_le ((hp i).add (hs i)) continuous_const)))
    exact IsCompact.of_isClosed_subset hbox hclosed hsub

private lemma minimax_finite_mixture
    {n : ℕ} {Action : Type*} [TopologicalSpace Action]
    (Ξ : Set Action) (hΞ_ne : Ξ.Nonempty) (hΞ_cpt : IsCompact Ξ)
    (c : Action → (Fin (n + 1) → ℝ)) (hc_cont : ContinuousOn c Ξ)
    (w Φ : Fin n → ℝ) (γ : ℝ)
    (D : Set ((Fin n → ℝ) × (Fin n → ℝ)))
    (hD_ne : D.Nonempty) (hD_conv : Convex ℝ D) (hD_cpt : IsCompact D)
    (hfeas : ∀ ps ∈ D, ∃ ξ ∈ Ξ,
      0 ≤ c ξ 0 + ∑ i : Fin n, (ps.1 i * (Φ i - γ * w i) + ps.2 i * c ξ i.succ)) :
    ∃ (K : ℕ) (ξ : Fin K → Action) (lam : Fin K → ℝ),
      (∀ k, ξ k ∈ Ξ) ∧ (∀ k, 0 ≤ lam k) ∧ (∑ k, lam k = 1) ∧
      ∀ ps ∈ D, 0 ≤ ∑ k, lam k *
        (c (ξ k) 0 + ∑ i : Fin n, (ps.1 i * (Φ i - γ * w i) + ps.2 i * c (ξ k) i.succ)) := by
  let S : Set (Fin (n + 1) → ℝ) := c '' Ξ
  let Kset : Set (Fin (n + 1) → ℝ) := convexHull ℝ S
  have hS_ne : S.Nonempty := hΞ_ne.image c
  have hS_cpt : IsCompact S := hΞ_cpt.image_of_continuousOn hc_cont
  have hK_ne : Kset.Nonempty := hS_ne.convexHull
  have hK_conv : Convex ℝ Kset := convex_convexHull ℝ S
  have hK_cpt : IsCompact Kset := isCompact_convexHull_of_isCompact_fin hS_cpt
  let Pext : (Fin (n + 1) → ℝ) → ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ :=
    fun v ps => v 0 + ∑ i : Fin n, (ps.1 i * (Φ i - γ * w i) + ps.2 i * v i.succ)
  let F : Kset → D → ℝ := fun v ps => Pext v.1 ps.1
  have hP_cont : Continuous (fun p : (Fin (n + 1) → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
      Pext p.1 p.2) := by
    refine ((continuous_apply 0).comp continuous_fst).add ?_
    refine continuous_finset_sum _ fun i _ => ?_
    exact (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).mul
      continuous_const).add
      (((continuous_apply i).comp (continuous_snd.comp continuous_snd)).mul
        ((continuous_apply i.succ).comp continuous_fst))
  have hF_usc : ∀ ps : D, UpperSemicontinuous (fun v : Kset => F v ps) := fun ps =>
    (hP_cont.comp (continuous_subtype_val.prodMk continuous_const)).upperSemicontinuous
  have hF_lsc : ∀ v : Kset, LowerSemicontinuous (fun ps : D => F v ps) := fun v =>
    (hP_cont.comp (continuous_const.prodMk continuous_subtype_val)).lowerSemicontinuous
  have hF_qconc : ∀ (ps : D) (r : ℝ), Convex ℝ (Subtype.val '' {v : Kset | r ≤ F v ps}) := by
    rintro ps r _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ a b ha hb hab
    refine ⟨⟨a • v₁.1 + b • v₂.1, hK_conv v₁.2 v₂.2 ha hb hab⟩, ?_, rfl⟩
    change r ≤ Pext (a • v₁.1 + b • v₂.1) ps.1
    have haff : Pext (a • v₁.1 + b • v₂.1) ps.1 = a * Pext v₁.1 ps.1 + b * Pext v₂.1 ps.1 := by
      have h_lin : ∀ i : Fin n,
          ps.1.1 i * (Φ i - γ * w i) + ps.1.2 i * (a • v₁.1 + b • v₂.1) i.succ =
          a * (ps.1.1 i * (Φ i - γ * w i) + ps.1.2 i * v₁.1 i.succ) +
          b * (ps.1.1 i * (Φ i - γ * w i) + ps.1.2 i * v₂.1 i.succ) := fun i => by
        change ps.1.1 i * (Φ i - γ * w i) + ps.1.2 i * (a * v₁.1 i.succ + b * v₂.1 i.succ) = _
        have hc : (a + b) * (ps.1.1 i * (Φ i - γ * w i)) = ps.1.1 i * (Φ i - γ * w i) := by
          rw [hab, one_mul]
        linarith
      dsimp only [Pext]
      simp_rw [h_lin]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      change (a * v₁.1 0 + b * v₂.1 0) + _ = _
      ring
    rw [haff]
    have h1 : r ≤ Pext v₁.1 ps.1 := hv₁
    have h2 : r ≤ Pext v₂.1 ps.1 := hv₂
    calc r = a * r + b * r := by rw [← add_mul, hab, one_mul]
      _ ≤ a * Pext v₁.1 ps.1 + b * Pext v₂.1 ps.1 := by gcongr
  have hF_qconv : ∀ (v : Kset) (r : ℝ), Convex ℝ (Subtype.val '' {ps : D | F v ps ≤ r}) := by
    rintro v r _ ⟨ps₁, hps₁, rfl⟩ _ ⟨ps₂, hps₂, rfl⟩ a b ha hb hab
    refine ⟨⟨a • ps₁.1 + b • ps₂.1, hD_conv ps₁.2 ps₂.2 ha hb hab⟩, ?_, rfl⟩
    change Pext v.1 (a • ps₁.1 + b • ps₂.1) ≤ r
    have haff : Pext v.1 (a • ps₁.1 + b • ps₂.1) = a * Pext v.1 ps₁.1 + b * Pext v.1 ps₂.1 := by
      have h_lin : ∀ i : Fin n,
          (a • ps₁.1 + b • ps₂.1).1 i * (Φ i - γ * w i) +
            (a • ps₁.1 + b • ps₂.1).2 i * v.1 i.succ =
          a * (ps₁.1.1 i * (Φ i - γ * w i) + ps₁.1.2 i * v.1 i.succ) +
          b * (ps₂.1.1 i * (Φ i - γ * w i) + ps₂.1.2 i * v.1 i.succ) := fun i => by
        change (a * ps₁.1.1 i + b * ps₂.1.1 i) * _ + (a * ps₁.1.2 i + b * ps₂.1.2 i) * _ = _
        ring
      dsimp only [Pext]
      simp_rw [h_lin]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hv0 : v.1 0 = (a + b) * v.1 0 := by rw [hab, one_mul]
      linarith
    rw [haff]
    have h1 : Pext v.1 ps₁.1 ≤ r := hps₁
    have h2 : Pext v.1 ps₂.1 ≤ r := hps₂
    calc a * Pext v.1 ps₁.1 + b * Pext v.1 ps₂.1 ≤ a * r + b * r := by gcongr
      _ = r := by rw [← add_mul, hab, one_mul]
  have h_sion := TraceSqrt.thm_sion_minimax Kset D hK_ne hD_ne hK_conv hD_conv (Or.inl hK_cpt)
    F hF_usc hF_qconc hF_lsc hF_qconv
  haveI : Nonempty Kset := hK_ne.to_subtype
  haveI : Nonempty D := hD_ne.to_subtype
  obtain ⟨m₀, hm₀⟩ := (hK_cpt.prod hD_cpt).bddBelow_image hP_cont.continuousOn
  have hm₀' : ∀ v : Kset, ∀ ps : D, m₀ ≤ F v ps := fun v ps => hm₀ ⟨(v.1, ps.1), ⟨v.2, ps.2⟩, rfl⟩
  have h_minimax_nonneg : (0 : EReal) ≤ (⨆ v : Kset, ⨅ ps : D, (F v ps : EReal)) := by
    rw [h_sion]
    refine le_iInf fun ps => ?_
    obtain ⟨ξ, hξ, hle⟩ := hfeas ps.1 ps.2
    let v : Kset := ⟨c ξ, subset_convexHull ℝ S ⟨ξ, hξ, rfl⟩⟩
    exact le_trans (EReal.coe_le_coe_iff.mpr hle) (le_iSup (fun v : Kset => (F v ps : EReal)) v)
  let φ : Kset → ℝ := fun v => sInf (Set.range fun ps : D => F v ps)
  have hφ_usc : UpperSemicontinuous φ := by
    intro v₀ b hb
    have hlt : ∃ ps₀ : D, F v₀ ps₀ < b := by
      by_contra! h_ge
      exact not_lt_of_ge
        (le_csInf (Set.range_nonempty _) (by rintro _ ⟨ps, rfl⟩; exact h_ge ps)) hb
    obtain ⟨ps₀, hps₀⟩ := hlt
    filter_upwards [hF_usc ps₀ v₀ b hps₀] with v hv
    exact lt_of_le_of_lt (csInf_le ⟨m₀, by rintro _ ⟨ps, rfl⟩; exact hm₀' v ps⟩ ⟨ps₀, rfl⟩) hv
  haveI : CompactSpace Kset := isCompact_iff_compactSpace.mp hK_cpt
  obtain ⟨v_star, -, hv_star_max⟩ :=
    (hφ_usc.upperSemicontinuousOn Set.univ).exists_isMaxOn Set.univ_nonempty isCompact_univ
  have hv_star_nonneg : ∀ ps : D, 0 ≤ F v_star ps := by
    have h_ge_zero : 0 ≤ φ v_star := by
      rw [← EReal.coe_le_coe_iff]
      change (0 : EReal) ≤ (φ v_star : EReal)
      refine h_minimax_nonneg.trans (iSup_le fun v => ?_)
      have h_inf_le : (⨅ ps : D, (F v ps : EReal)) ≤ (φ v : EReal) := by
        rw [← not_lt]
        intro hlt
        obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hlt
        have hr_le : ∀ ps : D, r ≤ F v ps := fun ps =>
          EReal.coe_le_coe_iff.mp (hr2.le.trans (iInf_le (fun p : D => (F v p : EReal)) ps))
        exact not_lt_of_ge
          (le_csInf (Set.range_nonempty _) (by rintro _ ⟨ps, rfl⟩; exact hr_le ps))
          (EReal.coe_lt_coe_iff.mp hr1)
      exact h_inf_le.trans (EReal.coe_le_coe_iff.mpr (hv_star_max (Set.mem_univ v)))
    intro ps
    exact h_ge_zero.trans (csInf_le ⟨m₀, by rintro _ ⟨p, rfl⟩; exact hm₀' v_star p⟩ ⟨ps, rfl⟩)
  obtain ⟨ι, hfin, y, w_lam, hyS, -, hw_pos, hw_sum, hy_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull v_star.2
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have h_ex : ∀ k : Fin (Fintype.card ι), ∃ ξ ∈ Ξ, c ξ = y (e k) := fun k =>
    hyS (Set.mem_range_self (e k))
  let ξs : Fin (Fintype.card ι) → Action := fun k => (h_ex k).choose
  let lams : Fin (Fintype.card ι) → ℝ := fun k => w_lam (e k)
  have hlam_sum : ∑ k : Fin (Fintype.card ι), lams k = 1 := by
    simpa [lams] using e.sum_comp w_lam ▸ hw_sum
  refine ⟨Fintype.card ι, ξs, lams, fun k => (h_ex k).choose_spec.1,
    fun k => (hw_pos (e k)).le, hlam_sum, fun ps hps => ?_⟩
  have hv_eq : v_star.1 = ∑ k : Fin (Fintype.card ι), lams k • c (ξs k) := by
    have h1 : ∀ k, c (ξs k) = y (e k) := fun k => (h_ex k).choose_spec.2
    simp_rw [h1]
    rw [← hy_eq]
    exact (e.sum_comp (fun i => w_lam i • y i)).symm
  have hP_aff : Pext v_star.1 ps = ∑ k : Fin (Fintype.card ι), lams k * Pext (c (ξs k)) ps := by
    calc Pext v_star.1 ps
        = (∑ k, lams k * c (ξs k) 0) +
            ∑ i : Fin n, (ps.1 i * (Φ i - γ * w i) +
              ps.2 i * ∑ k, lams k * c (ξs k) i.succ) := by
          rw [hv_eq]; dsimp [Pext]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      _ = (∑ k, lams k * c (ξs k) 0) +
            ((∑ k, lams k * ∑ i : Fin n, ps.1 i * (Φ i - γ * w i)) +
             ∑ k, lams k * ∑ i : Fin n, ps.2 i * c (ξs k) i.succ) := by
          congr 1; rw [Finset.sum_add_distrib]; congr 1
          · rw [← Finset.sum_mul, hlam_sum, one_mul]
          · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ k : Fin (Fintype.card ι), lams k * Pext (c (ξs k)) ps := by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [Pext]; rw [Finset.sum_add_distrib]; ring
  rw [← hP_aff]
  exact hv_star_nonneg ⟨ps, hps⟩

end Proof_lem_6_3_Race2

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_lem_6_3 (h_lem_4_2 : S_lem_4_2) (h_lem_6_2 : S_lem_6_2) : S_lem_6_3 := by
  open Proof_lem_6_3_Race2 in
  intro n history a
  obtain ⟨Sr, hSr⟩ := (Proof_lem_6_3_Race2.alg1Inv_of_history history).record_fin
  obtain ⟨hΞ_ne, hΞ_cpt⟩ := Proof_lem_6_3_Race2.actionSet_nonempty_and_isCompact n
  obtain ⟨hD_ne, hD_conv, hD_cpt⟩ := Proof_lem_6_3_Race2.rowGameDomain_props n
  let Φ : Fin n → ℝ := fun i => potential paperCostTable history (some i)
  let c : Proof_lem_6_3_Race2.ActionParam n → (Fin (n + 1) → ℝ) := fun ξ =>
    Fin.cons (Proof_lem_6_3_Race2.gainFormula history Sr a ξ)
      (fun i => Φ i - Proof_lem_6_3_Race2.newPotFormula paperCostTable history Sr a i ξ)
  have hc_cont : ContinuousOn c (Proof_lem_6_3_Race2.actionSet n) := by
    rw [continuousOn_pi]
    intro j
    refine Fin.cases ?_ ?_ j
    · simpa [c] using Proof_lem_6_3_Race2.continuousOn_gainFormula history Sr a
    · intro i
      simpa [c] using continuousOn_const.sub
        (Proof_lem_6_3_Race2.continuousOn_newPotFormula paperCostTable history Sr a i)
  have hpayoff_eq : ∀ (act : SelectionAction n) (p s : Fin n → ℝ),
      rowGamePayoff history a act p s =
        c (Proof_lem_6_3_Race2.encodeAction act) 0 +
          ∑ i : Fin n, (p i * (Φ i - rowGameGamma * a.weight i) +
            s i * c (Proof_lem_6_3_Race2.encodeAction act) i.succ) := by
    intro act p s
    simp only [c, Fin.cons_zero, Fin.cons_succ, Φ, rowGamePayoff, rowGamePayoffWith,
      ← Proof_lem_6_3_Race2.rowGameGain_eq_gainFormula h_lem_4_2 history Sr hSr a act,
      ← Proof_lem_6_3_Race2.rowGameNewPotential_eq_newPotFormula h_lem_4_2 history Sr hSr a act]
  have hfeas : ∀ ps ∈ rowGameDomain n,
      ∃ ξ ∈ Proof_lem_6_3_Race2.actionSet n,
        0 ≤ c ξ 0 + ∑ i : Fin n, (ps.1 i * (Φ i - rowGameGamma * a.weight i) +
          ps.2 i * c ξ i.succ) := by
    rintro ⟨p, s⟩ hps
    obtain ⟨act, hact⟩ := h_lem_6_2 n history a p s hps
    exact ⟨Proof_lem_6_3_Race2.encodeAction act, Proof_lem_6_3_Race2.encodeAction_mem act,
      by rwa [← hpayoff_eq act p s]⟩
  obtain ⟨K, ξs, lams, hξs, hlam_nn, hlam_sum, hwin⟩ :=
    Proof_lem_6_3_Race2.minimax_finite_mixture
      (Proof_lem_6_3_Race2.actionSet n) hΞ_ne hΞ_cpt c hc_cont
      a.weight Φ rowGameGamma (rowGameDomain n) hD_ne hD_conv hD_cpt hfeas
  refine ⟨K, fun k => Proof_lem_6_3_Race2.decodeAction (ξs k) (hξs k), lams,
    hlam_nn, hlam_sum, fun p s hps => ?_⟩
  have h := hwin (p, s) hps
  refine h.trans_eq (Finset.sum_congr rfl fun k _ => ?_)
  rw [hpayoff_eq, Proof_lem_6_3_Race2.encode_decode (ξs k) (hξs k)]

end UL
