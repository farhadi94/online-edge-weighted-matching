import UL.Stmt.clm_terminal_comparison
import UL.Stmt.clm_e1
set_option autoImplicit false

namespace UL

namespace Proof_clm_terminal_comparison_Race1

open MeasureTheory

/-! ### Section 1: Mesh geometry, `meshInterp`, and `CostTable` interpolation -/

private lemma meshN_eq : meshN = 20 := rfl

private lemma meshN_pos : (0 : ℝ) < (meshN : ℝ) := by norm_num [meshN_eq]

private lemma meshPoint_zero : meshPoint 0 = 0 := by simp [meshPoint]

private lemma meshPoint_meshN : meshPoint meshN = 1 := by simp [meshPoint, meshN_eq]

private lemma meshPoint_strictMono : StrictMono meshPoint := fun _ _ h =>
  div_lt_div_of_pos_right (Nat.cast_lt.mpr h) meshN_pos

private lemma meshPoint_mem_Icc {k : ℕ} (hk : k ≤ meshN) :
    meshPoint k ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · simpa [meshPoint_zero] using meshPoint_strictMono.monotone (Nat.zero_le k)
  · simpa [meshPoint_meshN] using meshPoint_strictMono.monotone hk

private lemma meshPoint_mem_meshPoints {k : ℕ} (hk : k ≤ meshN) :
    meshPoint k ∈ meshPoints :=
  ⟨k, hk, rfl⟩

private lemma mem_meshPoints_mem_Icc {v : ℝ} (hv : v ∈ meshPoints) :
    v ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hv with ⟨k, hk, rfl⟩
  exact meshPoint_mem_Icc hk

private lemma one_sub_meshPoint {k : ℕ} (hk : k ≤ meshN) :
    1 - meshPoint k = meshPoint (meshN - k) := by
  unfold meshPoint
  have hcast : ((meshN - k : ℕ) : ℝ) = (meshN : ℝ) - (k : ℝ) := Nat.cast_sub hk
  rw [hcast]
  have hn : (meshN : ℝ) ≠ 0 := meshN_pos.ne'
  field_simp [hn]

private lemma one_sub_mem_meshPoints {v : ℝ} (hv : v ∈ meshPoints) :
    1 - v ∈ meshPoints := by
  rcases hv with ⟨k, hk, rfl⟩
  exact ⟨meshN - k, Nat.sub_le _ _, one_sub_meshPoint hk⟩

private lemma mesh_cover_aux :
    ∀ (n : ℕ) (r : ℝ), 0 ≤ r → r ≤ meshPoint n →
      (n = 0 ∧ r = 0) ∨ ∃ k < n, r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1))
  | 0, r, hr0, hrn => by
    rw [meshPoint_zero] at hrn
    exact Or.inl ⟨rfl, le_antisymm hrn hr0⟩
  | n + 1, r, hr0, hrn => by
    by_cases hle : r ≤ meshPoint n
    · rcases mesh_cover_aux n r hr0 hle with ⟨rfl, rfl⟩ | ⟨k, hk, hmem⟩
      · exact Or.inr ⟨0, Nat.succ_pos 0, by
          simpa [meshPoint_zero] using (meshPoint_strictMono (Nat.zero_lt_succ 0)).le⟩
      · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, hmem⟩
    · exact Or.inr ⟨n, Nat.lt_succ_self n, (lt_of_not_ge hle).le, hrn⟩

private lemma mesh_cover {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k < meshN, r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)) := by
  rcases mesh_cover_aux meshN r hr.1 (by simpa [meshPoint_meshN] using hr.2) with ⟨h0, _⟩ | h
  · simp [meshN_eq] at h0
  · exact h

private lemma meshInterp_eq_on_interval (f : ℕ → ℝ) {k : ℕ} (hk : k < meshN)
    {r : ℝ} (hr : r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1))) :
    meshInterp f r =
      (1 - ((meshN : ℝ) * r - (k : ℝ))) * f k + ((meshN : ℝ) * r - (k : ℝ)) * f (k + 1) := by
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
        exact (show 1 ≤ (meshN : ℝ) * r - (j : ℝ) by linarith).trans (le_abs_self _)
      · have : (k : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast (show k + 1 < j by omega)
        exact (show 1 ≤ -((meshN : ℝ) * r - (j : ℝ)) by linarith).trans (neg_le_abs _)
    rw [max_eq_left (sub_nonpos.mpr habs), mul_zero]
  change ∑ j ∈ Finset.range (meshN + 1), g j = _
  rw [← Finset.sum_subset hsub hzero, Finset.sum_pair (by omega)]
  dsimp [g]
  have hwk : max 0 (1 - |((meshN : ℝ) * r - (k : ℝ))|) = 1 - ((meshN : ℝ) * r - (k : ℝ)) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hr_scaled.1), max_eq_right (by linarith)]
  have hwk1 : max 0 (1 - |((meshN : ℝ) * r - ((k + 1 : ℕ) : ℝ))|) =
      (meshN : ℝ) * r - (k : ℝ) := by
    push_cast
    rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    ring
  rw [hwk, hwk1]
  ring

private lemma meshInterp_meshPoint (f : ℕ → ℝ) {k : ℕ} (hk : k ≤ meshN) :
    meshInterp f (meshPoint k) = f k := by
  unfold meshInterp
  have hkmem : k ∈ Finset.range (meshN + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hval : (meshN : ℝ) * meshPoint k = (k : ℝ) := by
    unfold meshPoint
    field_simp [meshN_pos.ne']
  rw [Finset.sum_eq_single k]
  · simp [hval]
  · intro j _ hjk
    have habs : 1 ≤ |((k : ℝ) - (j : ℝ))| := by
      rcases Nat.lt_or_gt_of_ne hjk with hlt | hgt
      · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        exact (show 1 ≤ (k : ℝ) - (j : ℝ) by linarith).trans (le_abs_self _)
      · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
        exact (show 1 ≤ -((k : ℝ) - (j : ℝ)) by linarith).trans (neg_le_abs _)
    rw [hval, max_eq_left (sub_nonpos.mpr habs), mul_zero]
  · intro hnot
    exact absurd hkmem hnot

private lemma meshInterp_isPiecewiseLinear (f : ℕ → ℝ) : IsPiecewiseLinearOnMesh (meshInterp f) := by
  refine ⟨?_, ?_⟩
  · refine (continuous_finset_sum _ fun k _ => ?_).continuousOn
    exact continuous_const.mul (continuous_const.max
      (continuous_const.sub ((continuous_const.mul continuous_id).sub continuous_const).abs))
  · intro k hk
    refine ⟨(meshN : ℝ) * (f (k + 1) - f k), ((k : ℝ) + 1) * f k - (k : ℝ) * f (k + 1),
      fun r hr => ?_⟩
    rw [meshInterp_eq_on_interval f hk hr]
    ring

private lemma deriv_eq_of_eq_affine_on_Icc {Z : ℝ → ℝ} {k : ℕ} {a b : ℝ}
    (haff : ∀ r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)), Z r = a * r + b)
    {r : ℝ} (hr : r ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1))) :
    deriv Z r = a := by
  have hEv : Z =ᶠ[nhds r] fun s => a * s + b :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs => haff s ⟨hs.1.le, hs.2.le⟩
  exact ((by simpa using ((hasDerivAt_id r).const_mul a).add_const b :
    HasDerivAt (fun s => a * s + b) a r).congr_of_eventuallyEq hEv).deriv

private lemma exposureInterp_affine_combine (g : Fin 12 → ℝ → ℝ) (q a b u α : ℝ)
    (h : ∀ j : Fin 12, g j u = (1 - α) * g j a + α * g j b) :
    exposureInterp (fun j => g j u) q =
      (1 - α) * exposureInterp (fun j => g j a) q + α * exposureInterp (fun j => g j b) q := by
  unfold exposureInterp
  split_ifs
  · exact h 0
  · exact h 11
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · dsimp only
      rw [h j.castSucc, h j.succ]
      ring
    · ring

private lemma costTable_eval_eq_on_interval (T : CostTable) (τ : Fin 4) (e : Fin 2) (q : ℝ)
    {k : ℕ} (hk : k < meshN) {u : ℝ} (hu : u ∈ Set.Icc (meshPoint k) (meshPoint (k + 1))) :
    let α : ℝ := (meshN : ℝ) * u - (k : ℝ)
    T.eval τ e q u =
      (1 - α) * T.eval τ e q (meshPoint k) + α * T.eval τ e q (meshPoint (k + 1)) := by
  intro α
  unfold CostTable.eval CostTable.evalAtKnot
  refine exposureInterp_affine_combine _ q (meshPoint k) (meshPoint (k + 1)) u α fun j => ?_
  rw [meshInterp_eq_on_interval _ hk hu,
    meshInterp_meshPoint _ hk.le, meshInterp_meshPoint _ hk]

private lemma exposureCap_eq_maxExposure : exposureCap = maxExposure := by
  norm_num [exposureCap, maxExposure, maxExposureQ, exposureKnotsQ]

/-! ### Section 2: Smoothed controls, basic controls, chords, and convex combinations -/

private lemma smoothedControlBreakpoint_zero_eq (t x r : ℝ) :
    smoothedControlBreakpoint t x 0 (1 - r) = min t ((t + x) * r) := by
  unfold smoothedControlBreakpoint
  simp only [sub_sub_cancel, ↓reduceIte, ← min_add_add_left]
  congr 1 <;> ring

private lemma smoothedControlBreakpoint_ne_zero_eq {t x η : ℝ} (hη : η ≠ 0) (r : ℝ) :
    smoothedControlBreakpoint t x η (1 - r) =
      min t (min ((t + x) * r) (t * r + x * (1 - r) / η)) := by
  unfold smoothedControlBreakpoint
  simp only [sub_sub_cancel, hη, ↓reduceIte, ← min_add_add_left]
  congr 1
  · ring
  · congr 1
    ring

private lemma min_step_bounds {a a' b b' d : ℝ}
    (ha0 : 0 ≤ a' - a) (had : a' - a ≤ d) (hb0 : 0 ≤ b' - b) (hbd : b' - b ≤ d) :
    0 ≤ min a' b' - min a b ∧ min a' b' - min a b ≤ d := by
  refine ⟨sub_nonneg.mpr (min_le_min (by linarith) (by linarith)), ?_⟩
  have h1 : min a' b' ≤ a + d := (min_le_left _ _).trans (by linarith)
  have h2 : min a' b' ≤ b + d := (min_le_right _ _).trans (by linarith)
  have h3 : min a' b' ≤ min a b + d := by
    rw [← min_add_add_right]
    exact le_min h1 h2
  linarith

private lemma smoothedControl_isControl {t x η : ℝ}
    (ht : 0 < t) (hx : 0 ≤ x) (hη : ValidSmoothingParam t η) :
    IsControl t x (smoothedControl t x η) := by
  let f : ℕ → ℝ := fun k => smoothedControlBreakpoint t x η (1 - meshPoint k)
  change IsControl t x (meshInterp f)
  have hf_ge : ∀ k ≤ meshN, t * meshPoint k ≤ f k := by
    intro k hk
    have hrm := meshPoint_mem_Icc hk
    dsimp [f]
    by_cases hη0 : η = 0
    · rw [hη0, smoothedControlBreakpoint_zero_eq]
      exact le_min (by nlinarith [hrm.1, hrm.2]) (by nlinarith [hrm.1, hrm.2])
    · rw [smoothedControlBreakpoint_ne_zero_eq hη0]
      have hηp : 0 < η := lt_of_le_of_ne hη.1 (Ne.symm hη0)
      refine le_min (by nlinarith [hrm.1, hrm.2]) (le_min (by nlinarith [hrm.1, hrm.2]) ?_)
      have h0 : 0 ≤ x * (1 - meshPoint k) / η :=
        div_nonneg (mul_nonneg hx (by linarith [hrm.2])) hηp.le
      linarith
  have hf_step : ∀ k < meshN, 0 ≤ f (k + 1) - f k ∧ f (k + 1) - f k ≤ (x + t) / (meshN : ℝ) := by
    intro k hk
    set r0 := meshPoint k
    set r1 := meshPoint (k + 1)
    have hr_diff : r1 - r0 = 1 / (meshN : ℝ) := by
      dsimp [r0, r1, meshPoint]
      push_cast
      ring
    have hr0_mem := meshPoint_mem_Icc hk.le
    have hr1_mem := meshPoint_mem_Icc hk
    have hd : (t + x) * r1 - (t + x) * r0 = (x + t) / (meshN : ℝ) := by
      calc (t + x) * r1 - (t + x) * r0 = (t + x) * (r1 - r0) := by ring
        _ = (x + t) / (meshN : ℝ) := by rw [hr_diff]; ring
    have hd_nn : 0 ≤ (x + t) / (meshN : ℝ) := div_nonneg (by linarith) meshN_pos.le
    have h1 : 0 ≤ t - t ∧ t - t ≤ (x + t) / (meshN : ℝ) := ⟨by linarith, by linarith⟩
    have h2 : 0 ≤ (t + x) * r1 - (t + x) * r0 ∧
        (t + x) * r1 - (t + x) * r0 ≤ (x + t) / (meshN : ℝ) := ⟨by linarith, by linarith⟩
    change 0 ≤ smoothedControlBreakpoint t x η (1 - r1) -
        smoothedControlBreakpoint t x η (1 - r0) ∧
      smoothedControlBreakpoint t x η (1 - r1) -
        smoothedControlBreakpoint t x η (1 - r0) ≤ (x + t) / (meshN : ℝ)
    by_cases hη0 : η = 0
    · rw [hη0, smoothedControlBreakpoint_zero_eq, smoothedControlBreakpoint_zero_eq]
      exact min_step_bounds h1.1 h1.2 h2.1 h2.2
    · have hηp : 0 < η := lt_of_le_of_ne hη.1 (Ne.symm hη0)
      rw [smoothedControlBreakpoint_ne_zero_eq hη0, smoothedControlBreakpoint_ne_zero_eq hη0]
      by_cases hcmp : η * t ≤ x
      · have hle : ∀ r ∈ Set.Icc (0 : ℝ) 1,
            min t (min ((t + x) * r) (t * r + x * (1 - r) / η)) = min t ((t + x) * r) := by
          intro r hr
          have htx : t ≤ x / η := (le_div_iff₀ hηp).mpr (by linarith)
          have h3 : t ≤ t * r + x * (1 - r) / η := by
            rw [show x * (1 - r) / η = (x / η) * (1 - r) by ring]
            nlinarith [hr.2]
          rw [← min_assoc, min_right_comm, min_eq_left h3]
        rw [hle r1 hr1_mem, hle r0 hr0_mem]
        exact min_step_bounds h1.1 h1.2 h2.1 h2.2
      · have hlt : x / η < t := (div_lt_iff₀ hηp).mpr (by linarith)
        have hxη_nn : 0 ≤ x / η := div_nonneg hx hηp.le
        have h3_diff : (t * r1 + x * (1 - r1) / η) - (t * r0 + x * (1 - r0) / η) =
            (t - x / η) * (r1 - r0) := by ring
        have h3_0 : 0 ≤ (t * r1 + x * (1 - r1) / η) - (t * r0 + x * (1 - r0) / η) := by
          rw [h3_diff, hr_diff]
          exact mul_nonneg (by linarith) (div_nonneg zero_le_one meshN_pos.le)
        have h3_d : (t * r1 + x * (1 - r1) / η) - (t * r0 + x * (1 - r0) / η) ≤
            (x + t) / (meshN : ℝ) := by
          rw [h3_diff, hr_diff, show (t - x / η) * (1 / (meshN : ℝ)) = (t - x / η) / (meshN : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by linarith) meshN_pos.le
        have h23 := min_step_bounds h2.1 h2.2 h3_0 h3_d
        exact min_step_bounds h1.1 h1.2 h23.1 h23.2
  refine ⟨meshInterp_isPiecewiseLinear f, ?_, ?_, ?_, ?_⟩
  · rw [← meshPoint_zero, meshInterp_meshPoint f (Nat.zero_le _)]
    dsimp [f]
    rw [meshPoint_zero]
    by_cases hη0 : η = 0
    · rw [hη0, smoothedControlBreakpoint_zero_eq, mul_zero]
      exact min_eq_right ht.le
    · rw [smoothedControlBreakpoint_ne_zero_eq hη0]
      have hηp : 0 < η := lt_of_le_of_ne hη.1 (Ne.symm hη0)
      have h0 : 0 ≤ x / η := div_nonneg hx hηp.le
      simp only [mul_zero, sub_zero, mul_one, zero_add]
      rw [min_eq_left h0, min_eq_right ht.le]
  · rw [← meshPoint_meshN, meshInterp_meshPoint f le_rfl]
    dsimp [f]
    rw [meshPoint_meshN]
    by_cases hη0 : η = 0
    · rw [hη0, smoothedControlBreakpoint_zero_eq, mul_one]
      exact min_eq_left (by linarith)
    · rw [smoothedControlBreakpoint_ne_zero_eq hη0]
      simp [min_eq_right (show t ≤ t + x by linarith)]
  · intro k hk r hr
    have haff : ∀ u ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)),
        meshInterp f u =
          ((meshN : ℝ) * (f (k + 1) - f k)) * u + (((k : ℝ) + 1) * f k - (k : ℝ) * f (k + 1)) := by
      intro u hu
      rw [meshInterp_eq_on_interval f hk hu]
      ring
    rw [deriv_eq_of_eq_affine_on_Icc haff hr]
    rcases hf_step k hk with ⟨hs0, hsd⟩
    refine ⟨mul_nonneg meshN_pos.le hs0, ?_⟩
    exact (mul_le_mul_of_nonneg_left hsd meshN_pos.le).trans_eq (mul_div_cancel₀ _ meshN_pos.ne')
  · intro r hr
    rcases mesh_cover hr with ⟨k, hk, hmem⟩
    rw [meshInterp_eq_on_interval f hk hmem]
    set α := (meshN : ℝ) * r - (k : ℝ)
    have hα0 : 0 ≤ α := by
      have h1 := hmem.1
      unfold meshPoint at h1
      rw [div_le_iff₀ meshN_pos] at h1
      dsimp [α]; linarith
    have hα1 : α ≤ 1 := by
      have h2 := hmem.2
      unfold meshPoint at h2
      rw [le_div_iff₀ meshN_pos] at h2
      push_cast at h2
      dsimp [α]; linarith
    have hr_eq : r = (1 - α) * meshPoint k + α * meshPoint (k + 1) := by
      dsimp [α, meshPoint]
      push_cast
      field_simp [meshN_pos.ne']
      ring
    calc t * r = (1 - α) * (t * meshPoint k) + α * (t * meshPoint (k + 1)) := by
          rw [hr_eq]; ring
      _ ≤ (1 - α) * f k + α * f (k + 1) := add_le_add
          (mul_le_mul_of_nonneg_left (hf_ge k hk.le) (by linarith))
          (mul_le_mul_of_nonneg_left (hf_ge (k + 1) hk) hα0)

private lemma basicControl_zero_apply_nonneg {t r : ℝ} (ht : 0 ≤ t) (hr : r ∈ meshPoints) :
    basicControl t 0 r = t * r := by
  rcases hr with ⟨k, hk, rfl⟩
  unfold basicControl smoothedControl
  rw [meshInterp_meshPoint _ hk, smoothedControlBreakpoint_zero_eq, add_zero]
  have hrm := meshPoint_mem_Icc hk
  exact min_eq_right (by nlinarith [hrm.2])

private lemma basicControl_compl_apply {t r : ℝ} (hr : r ∈ meshPoints) :
    basicControl t (1 - t) r = min t r := by
  rcases hr with ⟨k, hk, rfl⟩
  unfold basicControl smoothedControl
  rw [meshInterp_meshPoint _ hk, smoothedControlBreakpoint_zero_eq]
  ring_nf

private lemma smoothedControl_ge_chord {t x η r : ℝ}
    (ht : 0 ≤ t) (hW : 0 < 1 - t) (hx0 : 0 ≤ x) (hxW : x ≤ 1 - t)
    (hη : ValidSmoothingParam t η) (hr : r ∈ meshPoints) :
    (1 - x / (1 - t)) * basicControl t 0 r + (x / (1 - t)) * basicControl t (1 - t) r ≤
      smoothedControl t x η r := by
  set W := 1 - t
  rw [basicControl_zero_apply_nonneg ht hr, basicControl_compl_apply hr]
  rcases hr with ⟨k, hk, rfl⟩
  set u := meshPoint k
  have hu := meshPoint_mem_Icc hk
  have hu0 : 0 ≤ u := hu.1
  have hu1 : u ≤ 1 := hu.2
  have hq0 : 0 ≤ x / W := div_nonneg hx0 hW.le
  have hq1 : x / W ≤ 1 := (div_le_one hW).mpr hxW
  have hL1 : (1 - x / W) * (t * u) + (x / W) * min t u ≤ t := by
    calc (1 - x / W) * (t * u) + (x / W) * min t u
        ≤ (1 - x / W) * t + (x / W) * t := add_le_add
          (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith))
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hq0)
      _ = t := by ring
  have hL2 : (1 - x / W) * (t * u) + (x / W) * min t u ≤ (t + x) * u := by
    calc (1 - x / W) * (t * u) + (x / W) * min t u
        ≤ (1 - x / W) * (t * u) + (x / W) * u := add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hq0)
      _ = t * u + (x / W) * (1 - t) * u := by ring
      _ = t * u + x * u := by rw [show (1 - t) = W from rfl, div_mul_cancel₀ x hW.ne']
      _ = (t + x) * u := by ring
  unfold smoothedControl
  rw [meshInterp_meshPoint _ hk]
  by_cases hη0 : η = 0
  · rw [hη0, smoothedControlBreakpoint_zero_eq]
    exact le_min hL1 hL2
  · have hηp : 0 < η := lt_of_le_of_ne hη.1 (Ne.symm hη0)
    have hηt : η * t ≤ W := hη.2 hηp
    rw [smoothedControlBreakpoint_ne_zero_eq hη0]
    refine le_min hL1 (le_min hL2 ?_)
    have hdiv : t / W ≤ 1 / η := by
      rw [div_le_div_iff₀ hW hηp]
      linarith
    calc (1 - x / W) * (t * u) + (x / W) * min t u
        ≤ (1 - x / W) * (t * u) + (x / W) * t := add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hq0)
      _ = t * u + (t / W) * (x * (1 - u)) := by ring
      _ ≤ t * u + (1 / η) * (x * (1 - u)) := add_le_add le_rfl
          (mul_le_mul_of_nonneg_right hdiv (mul_nonneg hx0 (by linarith)))
      _ = t * u + x * (1 - u) / η := by ring

private lemma convex_combo_isControl_var {t : ℝ} {ι : Type*} (s : Finset ι)
    (w xMap : ι → ℝ) (Z : ι → ℝ → ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (hw1 : ∑ k ∈ s, w k = 1)
    (hZ : ∀ k ∈ s, IsControl t (xMap k) (Z k)) :
    IsControl t (∑ k ∈ s, w k * xMap k) (fun r => ∑ k ∈ s, w k * Z k r) := by
  have hmid_aff : ∀ j < meshN,
      ∀ u ∈ Set.Icc (meshPoint j) (meshPoint (j + 1)),
        ∑ k ∈ s, w k * Z k u =
          (∑ k ∈ s, w k * deriv (Z k) ((meshPoint j + meshPoint (j + 1)) / 2)) * u +
            ∑ k ∈ s, w k * (Z k (meshPoint j) -
              deriv (Z k) ((meshPoint j + meshPoint (j + 1)) / 2) * meshPoint j) := by
    intro j hj u hu
    set m := (meshPoint j + meshPoint (j + 1)) / 2
    have hlt : meshPoint j < meshPoint (j + 1) := meshPoint_strictMono (Nat.lt_succ_self j)
    have hm : m ∈ Set.Ioo (meshPoint j) (meshPoint (j + 1)) := by
      dsimp [m]; exact ⟨by linarith, by linarith⟩
    have hterm : ∀ k ∈ s, w k * Z k u =
        w k * deriv (Z k) m * u + w k * (Z k (meshPoint j) - deriv (Z k) m * meshPoint j) := by
      intro k hk
      rcases (hZ k hk).1.2 j hj with ⟨a, b, haff⟩
      have ha : deriv (Z k) m = a := deriv_eq_of_eq_affine_on_Icc haff hm
      rw [haff u hu, haff (meshPoint j) ⟨le_rfl, hlt.le⟩, ha]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  refine ⟨⟨?_, fun j hj => ⟨_, _, hmid_aff j hj⟩⟩, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_finset_sum s fun k hk => continuousOn_const.mul (hZ k hk).1.1
  · calc ∑ k ∈ s, w k * Z k 0 = ∑ k ∈ s, w k * 0 :=
          Finset.sum_congr rfl fun k hk => by rw [(hZ k hk).2.1]
      _ = 0 := by simp
  · calc ∑ k ∈ s, w k * Z k 1 = ∑ k ∈ s, w k * t :=
          Finset.sum_congr rfl fun k hk => by rw [(hZ k hk).2.2.1]
      _ = (∑ k ∈ s, w k) * t := (Finset.sum_mul _ _ _).symm
      _ = t := by rw [hw1, one_mul]
  · intro j hj r hr
    set m := (meshPoint j + meshPoint (j + 1)) / 2
    have hlt : meshPoint j < meshPoint (j + 1) := meshPoint_strictMono (Nat.lt_succ_self j)
    have hm : m ∈ Set.Ioo (meshPoint j) (meshPoint (j + 1)) := by
      dsimp [m]; exact ⟨by linarith, by linarith⟩
    rw [deriv_eq_of_eq_affine_on_Icc (hmid_aff j hj) hr]
    refine ⟨Finset.sum_nonneg fun k hk =>
      mul_nonneg (hw k hk) ((hZ k hk).2.2.2.1 j hj m hm).1, ?_⟩
    calc ∑ k ∈ s, w k * deriv (Z k) m
        ≤ ∑ k ∈ s, w k * (xMap k + t) := Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left ((hZ k hk).2.2.2.1 j hj m hm).2 (hw k hk)
      _ = (∑ k ∈ s, w k * xMap k) + (∑ k ∈ s, w k) * t := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      _ = (∑ k ∈ s, w k * xMap k) + t := by rw [hw1, one_mul]
  · intro r hr
    calc t * r = (∑ k ∈ s, w k) * (t * r) := by rw [hw1, one_mul]
      _ = ∑ k ∈ s, w k * (t * r) := Finset.sum_mul _ _ _
      _ ≤ ∑ k ∈ s, w k * Z k r := Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left ((hZ k hk).2.2.2.2 r hr) (hw k hk)

private lemma sum_erase_eq_compl {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℝ} {i : V} {t : ℝ} (hd : d ∈ stdSimplex ℝ V) (hdi : d i = t) :
    ∑ j ∈ (Finset.univ : Finset V).erase i, d j = 1 - t := by
  have h := Finset.add_sum_erase (s := (Finset.univ : Finset V)) (f := d) (Finset.mem_univ i)
  linarith [hd.2]

private lemma predecessorMass_mem_Icc {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℝ} {i : V} {t : ℝ} (hd : d ∈ stdSimplex ℝ V) (hdi : d i = t)
    (prec : V → V → Prop) :
    0 ≤ predecessorMass d prec i ∧ predecessorMass d prec i ≤ 1 - t := by
  classical
  unfold predecessorMass
  refine ⟨Finset.sum_nonneg fun j _ => ?_, ?_⟩
  · split_ifs
    · exact hd.1 j
    · exact le_rfl
  · calc ∑ j ∈ Finset.univ.erase i, (if prec j i then d j else 0)
        ≤ ∑ j ∈ Finset.univ.erase i, d j := Finset.sum_le_sum fun j _ => by
          split_ifs
          · exact le_rfl
          · exact hd.1 j
      _ = 1 - t := sum_erase_eq_compl hd hdi

private lemma sec7M_pos : 0 < sec7M := by norm_num [sec7M, sec7MQ]

private lemma sec7M_le_one : sec7M ≤ 1 := by norm_num [sec7M, sec7MQ]

private lemma chord_scale_bounds {t b r : ℝ}
    (ht : 0 < t) (hb0 : 0 < b) (hb : b ≤ min 1 (t / sec7M)) (hr : r ∈ meshPoints) :
    basicControl sec7M 0 r ≤ (1 / b) * basicControl t 0 r ∧
      basicControl sec7M (1 - sec7M) r ≤ (1 / b) * basicControl t (1 - t) r := by
  have hb1 : b ≤ 1 := hb.trans (min_le_left _ _)
  have hbM : b ≤ t / sec7M := hb.trans (min_le_right _ _)
  have hMt : sec7M * b ≤ t := by
    have := (le_div_iff₀ sec7M_pos).mp hbM
    linarith
  have hrm := mem_meshPoints_mem_Icc hr
  rw [basicControl_zero_apply_nonneg sec7M_pos.le hr,
    basicControl_zero_apply_nonneg ht.le hr,
    basicControl_compl_apply hr, basicControl_compl_apply hr]
  have h1 : sec7M * r ≤ (1 / b) * (t * r) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hb0]
    nlinarith [hrm.1]
  have h2 : min sec7M r ≤ (1 / b) * min t r := by
    rw [one_div_mul_eq_div, le_div_iff₀ hb0]
    refine le_min ?_ ?_
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hb0.le).trans hMt
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hb0.le).trans (by nlinarith [hrm.1])
  exact ⟨h1, h2⟩

/-! ### Section 3: Mesh laws, integration formulas, and `mkMeshLaw` -/

private lemma ae_eq_mesh_indicator_sum {μ : Measure ℝ} (hμ : IsMeshLaw μ) (f : ℝ → ℝ) :
    f =ᵐ[μ] fun v =>
      ∑ k ∈ Finset.range (meshN + 1), Set.indicator {meshPoint k} (fun _ => f (meshPoint k)) v := by
  filter_upwards [hμ.2] with v hv
  rcases hv with ⟨k, hk, rfl⟩
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have hne : meshPoint k ≠ meshPoint j := fun h => hjk (meshPoint_strictMono.injective h).symm
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot

private lemma integral_eq_sum_of_isMeshLaw {μ : Measure ℝ} (hμ : IsMeshLaw μ) (f : ℝ → ℝ) :
    ∫ v, f v ∂μ = ∑ k ∈ Finset.range (meshN + 1), μ.real {meshPoint k} * f (meshPoint k) := by
  haveI : IsProbabilityMeasure μ := hμ.1
  have hint : ∀ k ∈ Finset.range (meshN + 1),
      Integrable (Set.indicator {meshPoint k} (fun _ => f (meshPoint k))) μ := fun k _ =>
    (integrable_const _).indicator (measurableSet_singleton _)
  rw [integral_congr_ae (ae_eq_mesh_indicator_sum hμ f), integral_finset_sum _ hint]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul]

private lemma sum_weights_of_isMeshLaw {μ : Measure ℝ} (hμ : IsMeshLaw μ) :
    ∑ k ∈ Finset.range (meshN + 1), μ.real {meshPoint k} = 1 := by
  haveI : IsProbabilityMeasure μ := hμ.1
  simpa using (integral_eq_sum_of_isMeshLaw hμ (fun _ => (1 : ℝ))).symm

private lemma integrable_of_isMeshLaw {μ : Measure ℝ} (hμ : IsMeshLaw μ) (f : ℝ → ℝ) :
    Integrable f μ := by
  haveI : IsProbabilityMeasure μ := hμ.1
  refine (integrable_finset_sum _ fun k _ =>
    (integrable_const _).indicator (measurableSet_singleton _)).congr
    (ae_eq_mesh_indicator_sum hμ f).symm

private noncomputable def mkMeshLaw (w : ℕ → ℝ) : Measure ℝ :=
  ∑ k ∈ Finset.range (meshN + 1), ENNReal.ofReal (w k) • Measure.dirac (meshPoint k)

private lemma isMeshLaw_mkMeshLaw {w : ℕ → ℝ}
    (hw0 : ∀ k ∈ Finset.range (meshN + 1), 0 ≤ w k)
    (hw1 : ∑ k ∈ Finset.range (meshN + 1), w k = 1) :
    IsMeshLaw (mkMeshLaw w) := by
  refine ⟨⟨?_⟩, ?_⟩
  · unfold mkMeshLaw
    rw [Measure.finset_sum_apply]
    simp_rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg hw0, hw1, ENNReal.ofReal_one]
  · have hfin : meshPoints.Finite :=
      ((Finset.range (meshN + 1)).finite_toSet.image meshPoint).subset fun v hv => by
        rcases hv with ⟨k, hk, rfl⟩
        exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
    have hm : MeasurableSet meshPointsᶜ := hfin.measurableSet.compl
    rw [ae_iff]
    change (mkMeshLaw w) meshPointsᶜ = 0
    unfold mkMeshLaw
    rw [Measure.finset_sum_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hm,
      Set.indicator_of_notMem (by
        simp [meshPoint_mem_meshPoints (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]),
      mul_zero]

private lemma mkMeshLaw_real_singleton {w : ℕ → ℝ}
    (hw0 : ∀ k ∈ Finset.range (meshN + 1), 0 ≤ w k)
    {k : ℕ} (hk : k ∈ Finset.range (meshN + 1)) :
    (mkMeshLaw w).real {meshPoint k} = w k := by
  unfold Measure.real mkMeshLaw
  rw [Measure.finset_sum_apply, Finset.sum_eq_single k]
  · rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one,
      ENNReal.toReal_ofReal (hw0 k hk)]
  · intro j _ hjk
    have hne : meshPoint j ≠ meshPoint k := fun h => hjk (meshPoint_strictMono.injective h)
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (by simp [hne] : meshPoint j ∉ ({meshPoint k} : Set ℝ)), mul_zero]
  · intro hnot
    exact absurd hk hnot

private lemma integral_mkMeshLaw {w : ℕ → ℝ}
    (hw0 : ∀ k ∈ Finset.range (meshN + 1), 0 ≤ w k)
    (hw1 : ∑ k ∈ Finset.range (meshN + 1), w k = 1) (f : ℝ → ℝ) :
    ∫ v, f v ∂(mkMeshLaw w) = ∑ k ∈ Finset.range (meshN + 1), w k * f (meshPoint k) := by
  rw [integral_eq_sum_of_isMeshLaw (isMeshLaw_mkMeshLaw hw0 hw1) f]
  exact Finset.sum_congr rfl fun k hk => by rw [mkMeshLaw_real_singleton hw0 hk]

/-! ### Section 4: Key measures, `PermanentOrder` measurability, and measure preservation -/

private lemma isProb_uniformUnitMeasure : IsProbabilityMeasure uniformUnitMeasure := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_ <;>
    simp [Real.volume_Icc]

private lemma noAtoms_uniformUnitMeasure : NoAtoms uniformUnitMeasure := by
  refine ⟨fun a => ?_⟩
  unfold uniformUnitMeasure ProbabilityTheory.cond
  rw [Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton a)]
  have h0 : volume ({a} ∩ Set.Icc (0 : ℝ) 1) = 0 :=
    measure_mono_null Set.inter_subset_left (measure_singleton a)
  simp [h0]

private lemma isProb_keyMeasure (V : Type*) [Fintype V] : IsProbabilityMeasure (keyMeasure V) := by
  haveI := isProb_uniformUnitMeasure
  unfold keyMeasure
  infer_instance

private lemma isProb_keyMeasureWithPhantom (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasureWithPhantom V) := by
  haveI := isProb_uniformUnitMeasure
  haveI := isProb_keyMeasure V
  unfold keyMeasureWithPhantom
  infer_instance

private lemma strictMono_fin_id_le {m : ℕ} {g : Fin m → Fin m} (hg : StrictMono g) :
    ∀ k : Fin m, k ≤ g k := by
  rintro ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk)) (hg (Nat.lt_succ_self k)))

private lemma equiv_fin_eq_of_lt_iff {V : Type*} {m : ℕ} (r₁ r₂ : V ≃ Fin m)
    (h : ∀ j i : V, r₁ j < r₁ i → r₂ j < r₂ i) : r₁ = r₂ := by
  let g : Fin m ≃ Fin m := r₁.symm.trans r₂
  have hg : StrictMono g := fun a b hab =>
    h (r₁.symm a) (r₁.symm b) (by simpa using hab)
  have hgs : StrictMono g.symm := fun a b hab => by
    by_contra hle
    exact not_lt_of_ge (by simpa using hg.monotone (le_of_not_gt hle)) hab
  ext v
  have h1 := strictMono_fin_id_le hg (r₁ v)
  have h2 := strictMono_fin_id_le hgs (g (r₁ v))
  simp only [Equiv.symm_apply_apply] at h2
  simpa [g] using congrArg Fin.val (le_antisymm h1 h2)

private lemma permanentOrderOfKeys_rank_lt_iff {V : Type*} [Fintype V]
    (θ : V → ℝ) (j i : V) :
    (permanentOrderOfKeys θ).rank j < (permanentOrderOfKeys θ).rank i ↔
      θ j < θ i ∨ (θ j = θ i ∧ Fintype.equivFin V j < Fintype.equivFin V i) := by
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let f : V → Lex (ℝ × Fin (Fintype.card V)) := fun v => toLex (θ v, e₀ v)
  let h_inj : Function.Injective f := fun a b hab =>
    e₀.injective (Prod.ext_iff.mp (ofLex.injective hab)).2
  letI : LinearOrder V := LinearOrder.lift' f h_inj
  let iso : Fin (Fintype.card V) ≃o V := monoEquivOfFin V rfl
  change iso.symm j < iso.symm i ↔ _
  rw [iso.symm.lt_iff_lt]
  exact Prod.Lex.lt_iff

private lemma permanentOrderOfKeys_precedes_iff_of_ne {V : Type*} [Fintype V]
    {θ : V → ℝ} {j i : V} (hne : θ j ≠ θ i) :
    (permanentOrderOfKeys θ).precedes j i ↔ θ j < θ i := by
  unfold PermanentOrder.precedes
  rw [permanentOrderOfKeys_rank_lt_iff]
  simp [hne]

private lemma measurable_keyClassOfKey : Measurable keyClassOfKey := by
  unfold keyClassOfKey
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const

private lemma measurable_permanentOrderOfKeys {V : Type*} [Fintype V] :
    Measurable (permanentOrderOfKeys (V := V)) := by
  refine measurable_to_countable' fun π => ?_
  have hset : permanentOrderOfKeys ⁻¹' {π} =
      (⋂ i : V, {θ : V → ℝ | keyClassOfKey (θ i) = π.keyClass i}) ∩
      (⋂ j : V, ⋂ i : V,
        if π.rank j < π.rank i then
          {θ : V → ℝ | θ j < θ i ∨
            (θ j = θ i ∧ Fintype.equivFin V j < Fintype.equivFin V i)}
        else Set.univ) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_setOf_eq]
    constructor
    · intro h
      refine ⟨fun i => by rw [← h]; rfl, fun j i => ?_⟩
      split_ifs with hji
      · exact (permanentOrderOfKeys_rank_lt_iff θ j i).mp (by rwa [h])
      · trivial
    · rintro ⟨hkc, hord⟩
      have hrk : (permanentOrderOfKeys θ).rank = π.rank := by
        symm
        refine equiv_fin_eq_of_lt_iff π.rank (permanentOrderOfKeys θ).rank fun j i hji => ?_
        have := hord j i
        rw [if_pos hji] at this
        exact (permanentOrderOfKeys_rank_lt_iff θ j i).mpr this
      exact (PermanentOrder.equivSubtype V).injective (Subtype.ext (Prod.ext hrk (funext hkc)))
  rw [hset]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i =>
      (measurable_keyClassOfKey.comp (measurable_pi_apply i)) (MeasurableSet.singleton _))
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun i => ?_)
  split_ifs
  · refine MeasurableSet.union (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)) ?_
    change MeasurableSet {θ : V → ℝ | θ j = θ i ∧ Fintype.equivFin V j < Fintype.equivFin V i}
    by_cases hlt : Fintype.equivFin V j < Fintype.equivFin V i
    · have heq : {θ : V → ℝ | θ j = θ i ∧ Fintype.equivFin V j < Fintype.equivFin V i} =
          {θ : V → ℝ | θ j = θ i} := by ext θ; simp [hlt]
      rw [heq]
      exact measurableSet_eq_fun (f := fun θ : V → ℝ => θ j) (g := fun θ : V → ℝ => θ i)
        (measurable_pi_apply j) (measurable_pi_apply i)
    · have heq : {θ : V → ℝ | θ j = θ i ∧ Fintype.equivFin V j < Fintype.equivFin V i} = ∅ := by
        ext θ; simp [hlt]
      rw [heq]
      exact MeasurableSet.empty
  · exact MeasurableSet.univ

private lemma measurable_extendKeysWithPhantom {V : Type*} :
    Measurable (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) := by
  refine measurable_pi_lambda _ fun x => ?_
  cases x with
  | base v => exact (measurable_pi_apply v).comp measurable_fst
  | phantom => exact measurable_snd

private lemma measurable_extendedPermanentOrder {V : Type*} [Fintype V] :
    Measurable (fun p : (V → ℝ) × ℝ => extendedPermanentOrder p.1 p.2) :=
  measurable_permanentOrderOfKeys.comp measurable_extendKeysWithPhantom

private lemma measurePreserving_extendKeysWithPhantom (V : Type*) [Fintype V] :
    MeasurePreserving (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2)
      (keyMeasureWithPhantom V) (keyMeasure (WithPhantom V)) := by
  haveI := isProb_uniformUnitMeasure
  haveI := isProb_keyMeasure V
  refine ⟨measurable_extendKeysWithPhantom, ?_⟩
  unfold keyMeasure
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply measurable_extendKeysWithPhantom (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun v : V => s (.base v)) ×ˢ s .phantom := by
    ext ⟨θ, θ_ph⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      exact ⟨fun v => h (.base v), h .phantom⟩
    · rintro ⟨h1, h2⟩ x
      cases x with
      | base v => exact h1 v
      | phantom => exact h2
  rw [hpre]
  unfold keyMeasureWithPhantom keyMeasure
  rw [Measure.prod_prod, Measure.pi_pi]
  let e : WithPhantom V ≃ Option V := WithPhantom.equivOption V
  rw [← Fintype.prod_equiv e.symm
      (fun o => uniformUnitMeasure (s (e.symm o)))
      (fun x => uniformUnitMeasure (s x)) (fun _ => rfl),
    Fintype.prod_option, mul_comm]
  rfl

private lemma measurePreserving_pi_precomp_inj {A B : Type*} [Fintype A] [Fintype B]
    {f : A → B} (hf : Function.Injective f) :
    MeasurePreserving (fun θ : B → ℝ => θ ∘ f) (keyMeasure B) (keyMeasure A) := by
  classical
  haveI := isProb_uniformUnitMeasure
  have hm : Measurable (fun θ : B → ℝ => θ ∘ f) :=
    measurable_pi_lambda _ fun a => measurable_pi_apply (f a)
  refine ⟨hm, ?_⟩
  unfold keyMeasure
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let t : B → Set ℝ := fun b => if h : ∃ a : A, f a = b then s h.choose else Set.univ
  have ht_apply : ∀ a : A, t (f a) = s a := by
    intro a
    dsimp [t]
    have hex : ∃ a' : A, f a' = f a := ⟨a, rfl⟩
    rw [dif_pos hex]
    exact congrArg s (hf hex.choose_spec)
  have hpre : (fun θ : B → ℝ => θ ∘ f) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
    constructor
    · intro h b
      dsimp [t]
      split_ifs with hb
      · have h1 := h hb.choose
        have h2 : θ (f hb.choose) = θ b := congrArg θ hb.choose_spec
        exact h2 ▸ h1
      · trivial
    · intro h a
      simpa [ht_apply a] using h (f a)
  rw [hpre, Measure.pi_pi]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.prod_image (fun a₁ _ a₂ _ h => hf h)]
    exact Finset.prod_congr rfl fun a _ => by rw [ht_apply a]
  · intro b _ hb
    dsimp [t]
    have hnot : ¬ ∃ a : A, f a = b :=
      fun ⟨a, ha⟩ => hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
    rw [dif_neg hnot, measure_univ]

private lemma measurePreserving_bool_to_prod :
    MeasurePreserving (fun z : Bool → ℝ => (z false, z true))
      (keyMeasure Bool) (uniformUnitMeasure.prod uniformUnitMeasure) := by
  haveI := isProb_uniformUnitMeasure
  have hm : Measurable (fun z : Bool → ℝ => (z false, z true)) :=
    (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  refine ⟨hm, ?_⟩
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply hm (hs.prod ht)]
  let u : Bool → Set ℝ := fun b => if b then t else s
  have hpre : (fun z : Bool → ℝ => (z false, z true)) ⁻¹' (s ×ˢ t) = Set.univ.pi u := by
    ext z
    simp [u]
  rw [hpre]
  unfold keyMeasure
  rw [Measure.pi_pi]
  simp [u, mul_comm]

private lemma mp_integral_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : StronglyMeasurable g) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← integral_map_of_stronglyMeasurable hf.measurable hg, hf.map_eq]

private lemma ae_injective_extendKeysWithPhantom (V : Type*) [Fintype V] :
    ∀ᵐ p ∂(keyMeasureWithPhantom V), Function.Injective (extendKeysWithPhantom p.1 p.2) := by
  haveI := isProb_uniformUnitMeasure
  haveI := noAtoms_uniformUnitMeasure
  have hpair_zero :
      (uniformUnitMeasure.prod uniformUnitMeasure) {q : ℝ × ℝ | q.1 = q.2} = 0 := by
    have hm : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [Measure.prod_apply hm]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hm)).mpr ?_
    refine Filter.Eventually.of_forall fun x => ?_
    have hsec : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {x} := by
      ext y; simp [eq_comm]
    dsimp only
    rw [hsec, measure_singleton]
    rfl
  have hne : ∀ a b : WithPhantom V, a ≠ b →
      ∀ᵐ p ∂(keyMeasureWithPhantom V),
        extendKeysWithPhantom p.1 p.2 a ≠ extendKeysWithPhantom p.1 p.2 b := by
    intro a b hab
    let idx : Bool → WithPhantom V := fun c => if c then b else a
    have hidx : Function.Injective idx := by
      intro c₁ c₂ hc
      cases c₁ <;> cases c₂ <;> simp [idx, hab, hab.symm] at hc ⊢
    have hmp := measurePreserving_bool_to_prod.comp
      ((measurePreserving_pi_precomp_inj hidx).comp (measurePreserving_extendKeysWithPhantom V))
    rw [ae_iff]
    have hset : {p : (V → ℝ) × ℝ |
          ¬ extendKeysWithPhantom p.1 p.2 a ≠ extendKeysWithPhantom p.1 p.2 b} =
        ((fun z : Bool → ℝ => (z false, z true)) ∘ (fun θ => θ ∘ idx) ∘
          (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2)) ⁻¹'
          {q : ℝ × ℝ | q.1 = q.2} := by
      ext p; simp [idx]
    rw [hset]
    have hm : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [hmp.measure_preimage hm.nullMeasurableSet, hpair_zero]
  have h1 : ∀ᵐ p ∂(keyMeasureWithPhantom V),
      ∀ a : WithPhantom V, ∀ b : WithPhantom V,
        a ≠ b → extendKeysWithPhantom p.1 p.2 a ≠ extendKeysWithPhantom p.1 p.2 b :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => by
      by_cases hab : a = b
      · exact Filter.Eventually.of_forall fun _ h => absurd hab h
      · filter_upwards [hne a b hab] with p hp _ using hp
  filter_upwards [h1] with p hp a b hab
  by_contra hne_ab
  exact hp a b hne_ab hab

private lemma eq_finset_indicator_sum {Ω α : Type*} [Fintype α] [DecidableEq α]
    (f : Ω → α) (h : α → ℝ) :
    (fun x => h (f x)) = fun x => ∑ a : α, Set.indicator (f ⁻¹' {a}) (fun _ => h a) x := by
  ext x
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro a _ hax
    simp [Set.indicator_of_notMem, hax.symm]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private lemma integral_comp_finite {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype α] [DecidableEq α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → α} (hf : Measurable f) (h : α → ℝ) :
    ∫ x, h (f x) ∂μ = ∑ a : α, μ.real (f ⁻¹' {a}) * h a := by
  have hint : ∀ a ∈ (Finset.univ : Finset α),
      Integrable (Set.indicator (f ⁻¹' {a}) (fun _ => h a)) μ := fun a _ =>
    (integrable_const _).indicator (hf (measurableSet_singleton a))
  rw [eq_finset_indicator_sum f h, integral_finset_sum _ hint]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_indicator_const _ (hf (measurableSet_singleton a)), smul_eq_mul]

private lemma integrable_comp_finite {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype α] [DecidableEq α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → α} (hf : Measurable f) (h : α → ℝ) :
    Integrable (fun x => h (f x)) μ := by
  rw [eq_finset_indicator_sum f h]
  exact integrable_finset_sum _ fun a _ =>
    (integrable_const _).indicator (hf (measurableSet_singleton a))

/-! ### Section 5: Core reduction helpers -/

private noncomputable def dM : Option Unit → ℝ
  | none => sec7M
  | some () => 1 - sec7M

private noncomputable def ZM : PermanentOrder (Option Unit) → ℝ → ℝ :=
  fun pi => basicControl sec7M (predecessorMass dM pi.precedes none)

private lemma predecessorMass_dM_eq (πM : PermanentOrder (Option Unit)) :
    predecessorMass dM πM.precedes none =
      open Classical in if πM.precedes (some ()) none then 1 - sec7M else 0 := by
  classical
  unfold predecessorMass
  have herase : (Finset.univ : Finset (Option Unit)).erase none = {some ()} := by
    ext o
    cases o with
    | none => simp
    | some u => cases u; simp
  rw [herase, Finset.sum_singleton]
  rfl

private lemma terminal_lawTestValue_eq {V : Type*} [Fintype V] [DecidableEq V]
    (T : CostTable) (i : V) (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ)
    (q X b : ℝ) (ν : PermanentOrder (WithPhantom V) → Measure ℝ) (B : WithPhantom V) :
    lawTestValue T i d Z q X ν b 0 1 B =
      lawExpectedGain Z ν - targetGamma * b +
        b * ((rivalsOf i).sup'
          ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
          (fun A => lawRivalExpectedCost T q i ν A) - T.evalBaseline q * X) := by
  unfold lawTestValue lawTestValueWithGamma testValueFromExpWithGamma
  ring

private lemma scale_terminal_ineq {b G γ S aX : ℝ} (hb : 0 < b)
    (h : (0 : ℝ) ≤ (1 / b) * G - γ + (S - aX)) :
    (0 : ℝ) ≤ G - γ * b + b * (S - aX) := by
  have hmul := mul_nonneg hb.le h
  have heq : b * ((1 / b) * G - γ + (S - aX)) = G - γ * b + b * (S - aX) := by
    field_simp [hb.ne']
  linarith only [hmul, heq]

private lemma base_test_ineq {T : CostTable}
    (hM : meshTestPasses T none dM ZM 1 0 1)
    {q X : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) exposureCap)
    (hX : X ∈ Set.Icc (exposureLower q) (exposureUpper q))
    (νM : PermanentOrder (WithPhantom (Option Unit)) → Measure ℝ)
    (hνM : ∀ πExtM, IsMeshLawFor q X (νM πExtM)) :
    (0 : ℝ) ≤ lawExpectedGain ZM νM - targetGamma +
      ((rivalsOf (none : Option Unit)).sup'
        ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
        (fun A => lawRivalExpectedCost T q none νM A) - T.evalBaseline q * X) := by
  have hph : (.phantom : WithPhantom (Option Unit)) ∈ rivalsOf (none : Option Unit) :=
    Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩
  have h := hM q hq X hX νM hνM .phantom hph
  change 0 ≤ lawTestValue T none dM ZM q X νM 1 0 1 .phantom at h
  rw [terminal_lawTestValue_eq] at h
  simpa using h

private lemma core_b_zero {t : ℝ} (ht0 : 0 < t)
    {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℝ} {i : V} {Z : PermanentOrder V → ℝ → ℝ}
    (hZc : ∀ pi : PermanentOrder V, IsControl t (predecessorMass d pi.precedes i) (Z pi))
    {q X : ℝ} (ν : PermanentOrder (WithPhantom V) → Measure ℝ)
    (hν : ∀ πExt, IsMeshLawFor q X (ν πExt)) :
    0 ≤ lawExpectedGain Z ν := by
  unfold lawExpectedGain
  refine integral_nonneg fun p => ?_
  dsimp only
  refine integral_nonneg_of_ae ?_
  filter_upwards [(hν _).1.2] with v hv
  have hr_mem : 1 - v ∈ Set.Icc (0 : ℝ) 1 := mem_meshPoints_mem_Icc (one_sub_mem_meshPoints hv)
  have hge := (hZc (permanentOrderOfKeys p.1)).2.2.2.2 (1 - v) hr_mem
  simp only [Pi.zero_apply]
  linarith [mul_nonneg ht0.le hr_mem.1]

private lemma rivalCost_const_law_eq {V : Type*} [Fintype V]
    (T : CostTable) (q : ℝ) (i : V) (A : WithPhantom V) (hAi : A ≠ .base i)
    (μ : Measure ℝ) :
    lawRivalExpectedCost T q i (fun _ => μ) A =
      ∫ z : Bool → ℝ,
        (∫ v : ℝ, T.eval (keyClassOfKey (z false)) (if z true < z false then 1 else 0) q v ∂μ)
        ∂(keyMeasure Bool) := by
  let idx : Bool → WithPhantom V := fun c => if c then A else .base i
  have hidx : Function.Injective idx := by
    intro c₁ c₂ hc
    cases c₁ <;> cases c₂ <;> simp [idx, hAi, hAi.symm] at hc ⊢
  let φ : (V → ℝ) × ℝ → (Bool → ℝ) := (fun θ => θ ∘ idx) ∘
    (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2)
  have hmp : MeasurePreserving φ (keyMeasureWithPhantom V) (keyMeasure Bool) :=
    (measurePreserving_pi_precomp_inj hidx).comp (measurePreserving_extendKeysWithPhantom V)
  let H : KeyClass × Fin 2 → ℝ := fun p => ∫ v : ℝ, T.eval p.1 p.2 q v ∂μ
  let cls : (Bool → ℝ) → KeyClass × Fin 2 := fun z =>
    (keyClassOfKey (z false), if z true < z false then 1 else 0)
  have hcls : Measurable cls :=
    (measurable_keyClassOfKey.comp (measurable_pi_apply false)).prodMk
      (Measurable.ite (measurableSet_lt (measurable_pi_apply true) (measurable_pi_apply false))
        measurable_const measurable_const)
  have hH_meas : StronglyMeasurable (fun z => H (cls z)) :=
    ((measurable_of_countable H).comp hcls).stronglyMeasurable
  have hae : (fun p : (V → ℝ) × ℝ =>
        let π := permanentOrderOfKeys p.1
        ∫ v : ℝ, T.eval (π.keyClass i) (rivalIndicatorWithPhantom π p.1 p.2 A i) q v ∂μ) =ᵐ[
        keyMeasureWithPhantom V]
      fun p => H (cls (φ p)) := by
    filter_upwards [ae_injective_extendKeysWithPhantom V] with p hp
    have hri : rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 A i =
        if extendKeysWithPhantom p.1 p.2 A < p.1 i then 1 else 0 := by
      classical
      unfold rivalIndicatorWithPhantom rivalPrecedes
      cases A with
      | phantom => rfl
      | base j =>
        have hji : j ≠ i := fun h => hAi (congrArg WithPhantom.base h)
        have hne : p.1 j ≠ p.1 i := fun h => by
          have := hp (show extendKeysWithPhantom p.1 p.2 (.base j) =
            extendKeysWithPhantom p.1 p.2 (.base i) from h)
          cases this
          exact hji rfl
        simp [permanentOrderOfKeys_precedes_iff_of_ne hne, extendKeysWithPhantom]
    change ∫ v : ℝ, T.eval (keyClassOfKey (p.1 i))
        (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 A i) q v ∂μ =
      ∫ v : ℝ, T.eval (keyClassOfKey (p.1 i))
        (if extendKeysWithPhantom p.1 p.2 A < p.1 i then 1 else 0) q v ∂μ
    rw [hri]
  unfold lawRivalExpectedCost
  rw [integral_congr_ae hae]
  exact mp_integral_comp hmp hH_meas

private lemma core_t_one {T : CostTable} (hT : T.Valid)
    (hM : meshTestPasses T none dM ZM 1 0 1)
    {b : ℝ} (hbpos : 0 < b) (hb1 : b ≤ 1)
    {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℝ} {i : V} {Z : PermanentOrder V → ℝ → ℝ}
    (hZc : ∀ pi : PermanentOrder V, IsControl 1 (predecessorMass d pi.precedes i) (Z pi))
    {q X : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) exposureCap)
    (hX : X ∈ Set.Icc (exposureLower q) (exposureUpper q))
    (ν : PermanentOrder (WithPhantom V) → Measure ℝ)
    (hν : ∀ πExt, IsMeshLawFor q X (ν πExt)) :
    (0 : ℝ) ≤ lawExpectedGain Z ν - targetGamma * b +
      b * ((rivalsOf i).sup'
        ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
        (fun A => lawRivalExpectedCost T q i ν A) - T.evalBaseline q * X) := by
  haveI := isProb_keyMeasureWithPhantom V
  haveI := isProb_keyMeasureWithPhantom (Option Unit)
  have hph_i : (.phantom : WithPhantom V) ∈ rivalsOf i :=
    Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩
  have hph_none : (.phantom : WithPhantom (Option Unit)) ∈ rivalsOf (none : Option Unit) :=
    Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩
  have hqM : q ∈ Set.Icc (0 : ℝ) maxExposure := by rwa [← exposureCap_eq_maxExposure]
  set u := exposureUpper q
  have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min zero_le_one hq.1, min_le_left _ _⟩
  rcases mesh_cover hu_mem with ⟨k0, hk0, hu_k0⟩
  set α := (meshN : ℝ) * u - (k0 : ℝ)
  have hα0 : 0 ≤ α := by
    have h1 := hu_k0.1
    unfold meshPoint at h1
    rw [div_le_iff₀ meshN_pos] at h1
    dsimp [α]; linarith
  have hα1 : α ≤ 1 := by
    have h2 := hu_k0.2
    unfold meshPoint at h2
    rw [le_div_iff₀ meshN_pos] at h2
    push_cast at h2
    dsimp [α]; linarith
  have hu_eq : u = (1 - α) * meshPoint k0 + α * meshPoint (k0 + 1) := by
    dsimp [α, meshPoint]
    push_cast
    field_simp [meshN_pos.ne']
    ring
  let wu : ℕ → ℝ := fun m => if m = k0 then 1 - α else if m = k0 + 1 then α else 0
  have hwu0 : ∀ m ∈ Finset.range (meshN + 1), 0 ≤ wu m := fun m _ => by
    dsimp [wu]; split_ifs <;> linarith
  have hwu_sum : ∀ g : ℝ → ℝ,
      ∑ m ∈ Finset.range (meshN + 1), wu m * g (meshPoint m) =
        (1 - α) * g (meshPoint k0) + α * g (meshPoint (k0 + 1)) := by
    intro g
    have hsub : ({k0, k0 + 1} : Finset ℕ) ⊆ Finset.range (meshN + 1) := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rw [Finset.mem_range]
      rcases hm with rfl | rfl <;> omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by omega)]
      simp [wu]
    · intro m _ hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [wu, hm.1, hm.2]
  have hwu1 : ∑ m ∈ Finset.range (meshN + 1), wu m = 1 := by
    have h := hwu_sum (fun _ => (1 : ℝ))
    simp only [mul_one] at h
    linarith
  let μu : Measure ℝ := mkMeshLaw wu
  have hμu_law : IsMeshLaw μu := isMeshLaw_mkMeshLaw hwu0 hwu1
  have hμu_mean : ∫ v : ℝ, v ∂μu = u := by
    dsimp [μu]
    rw [integral_mkMeshLaw hwu0 hwu1]
    have h := hwu_sum id
    simp only [id_eq] at h
    exact h.trans hu_eq.symm
  have hμu_for : IsMeshLawFor q X μu := ⟨hμu_law, by rw [hμu_mean]; exact ⟨hX.2, le_rfl⟩⟩
  have hgainM : lawExpectedGain ZM (fun _ => μu) ≤ 1 - u := by
    have h1 : ∀ πM : PermanentOrder (Option Unit), ∫ v : ℝ, ZM πM (1 - v) ∂μu ≤ 1 - u := by
      intro πM
      have hle : ∫ v : ℝ, ZM πM (1 - v) ∂μu ≤ ∫ v : ℝ, (1 - v) ∂μu := by
        refine integral_mono_ae (integrable_of_isMeshLaw hμu_law _)
          (integrable_of_isMeshLaw hμu_law _) ?_
        filter_upwards [hμu_law.2] with v hv
        have hr := one_sub_mem_meshPoints hv
        have hrm := mem_meshPoints_mem_Icc hr
        dsimp only [ZM]
        rw [predecessorMass_dM_eq πM]
        by_cases hp : πM.precedes (some ()) none
        · rw [if_pos hp, basicControl_compl_apply hr]
          exact min_le_right _ _
        · rw [if_neg hp, basicControl_zero_apply_nonneg sec7M_pos.le hr]
          nlinarith [sec7M_le_one, hrm.1]
      have heq : ∫ v : ℝ, (1 - v) ∂μu = 1 - u := by
        haveI := hμu_law.1
        rw [integral_sub (integrable_const _) (integrable_of_isMeshLaw hμu_law _),
          integral_const, smul_eq_mul, hμu_mean]
        simp
      linarith
    unfold lawExpectedGain
    calc ∫ p : (Option Unit → ℝ) × ℝ, ∫ v : ℝ, ZM (permanentOrderOfKeys p.1) (1 - v) ∂μu
            ∂(keyMeasureWithPhantom (Option Unit))
        ≤ ∫ _ : (Option Unit → ℝ) × ℝ, (1 - u) ∂(keyMeasureWithPhantom (Option Unit)) := by
          refine integral_mono ?_ (integrable_const _) (fun p => h1 (permanentOrderOfKeys p.1))
          exact integrable_comp_finite
            (measurable_permanentOrderOfKeys.comp measurable_fst)
            (fun πM => ∫ v : ℝ, ZM πM (1 - v) ∂μu)
      _ = 1 - u := by simp
  have hμu_eval : ∀ (τ : Fin 4) (e : Fin 2), ∫ v : ℝ, T.eval τ e q v ∂μu = T.eval τ e q u := by
    intro τ e
    dsimp [μu]
    rw [integral_mkMeshLaw hwu0 hwu1, hwu_sum (fun v => T.eval τ e q v)]
    exact (costTable_eval_eq_on_interval T τ e q hk0 hu_k0).symm
  have hsupM : (rivalsOf (none : Option Unit)).sup' ⟨.phantom, hph_none⟩
        (fun A => lawRivalExpectedCost T q none (fun _ => μu) A) =
      lawRivalExpectedCost T q i (fun _ => μu) .phantom := by
    have heq_each : ∀ A ∈ rivalsOf (none : Option Unit),
        lawRivalExpectedCost T q none (fun _ => μu) A =
          lawRivalExpectedCost T q i (fun _ => μu) .phantom := fun A hA => by
      rw [rivalCost_const_law_eq T q none A (Finset.ne_of_mem_erase hA) μu,
        rivalCost_const_law_eq T q i .phantom (fun h => nomatch h) μu]
    exact le_antisymm
      (Finset.sup'_le _ _ fun A hA => (heq_each A hA).le)
      ((heq_each .phantom hph_none).symm.trans_le (Finset.le_sup' _ hph_none))
  have hpt : ∀ (p : (V → ℝ) × ℝ),
      (1 - u) + ∫ v : ℝ, T.eval ((permanentOrderOfKeys p.1).keyClass i)
          (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 .phantom i) q v ∂μu ≤
      (1 / b) * (∫ v : ℝ, Z (permanentOrderOfKeys p.1) (1 - v)
          ∂(ν (extendedPermanentOrder p.1 p.2))) +
        ∫ v : ℝ, T.eval ((permanentOrderOfKeys p.1).keyClass i)
          (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 .phantom i) q v
          ∂(ν (extendedPermanentOrder p.1 p.2)) := by
    intro p
    set π := permanentOrderOfKeys p.1
    set πExt := extendedPermanentOrder p.1 p.2
    set τ := π.keyClass i
    set e := rivalIndicatorWithPhantom π p.1 p.2 .phantom i
    have hμ := hν πExt
    set m := ∫ v : ℝ, v ∂(ν πExt)
    have hm_nn : 0 ≤ m := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hμ.1.2] with v hv
      exact (mem_meshPoints_mem_Icc hv).1
    have hconv := (hT.2.2 τ e q hqM).2.1
    have hlip := (hT.2.2 τ e q hqM).2.2 m u hm_nn hμ.2.2 hu_mem.2
    have hjensen : T.eval τ e q m ≤ ∫ v : ℝ, T.eval τ e q v ∂(ν πExt) := by
      rw [integral_eq_sum_of_isMeshLaw hμ.1]
      have hm_sum : m = ∑ k ∈ Finset.range (meshN + 1), (ν πExt).real {meshPoint k} * meshPoint k :=
        integral_eq_sum_of_isMeshLaw hμ.1 id
      have hcm := hconv.map_sum_le
        (fun k _ => measureReal_nonneg)
        (sum_weights_of_isMeshLaw hμ.1)
        (fun k hk => meshPoint_mem_Icc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      simpa only [smul_eq_mul, ← hm_sum] using hcm
    have hZ_lb : 1 - m ≤ (1 / b) * ∫ v : ℝ, Z π (1 - v) ∂(ν πExt) := by
      have h1 : 1 - m = ∫ v : ℝ, (1 - v) ∂(ν πExt) := by
        haveI := hμ.1.1
        rw [integral_sub (integrable_const _) (integrable_of_isMeshLaw hμ.1 _),
          integral_const, smul_eq_mul, measureReal_univ_eq_one, one_mul]
      rw [h1, ← integral_const_mul]
      refine integral_mono_ae (integrable_of_isMeshLaw hμ.1 _)
        ((integrable_of_isMeshLaw hμ.1 _).const_mul _) ?_
      filter_upwards [hμ.1.2] with v hv
      have hrm := mem_meshPoints_mem_Icc (one_sub_mem_meshPoints hv)
      have hZv := (hZc π).2.2.2.2 (1 - v) hrm
      rw [one_div_mul_eq_div, le_div_iff₀ hbpos]
      nlinarith [hrm.1]
    rw [hμu_eval τ e]
    linarith [hlip.2]
  have hint_L1 : Integrable (fun _ : (V → ℝ) × ℝ => 1 - u) (keyMeasureWithPhantom V) :=
    integrable_const _
  have hint_L2 : Integrable (fun p : (V → ℝ) × ℝ =>
      ∫ v : ℝ, T.eval ((permanentOrderOfKeys p.1).keyClass i)
        (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 .phantom i) q v ∂μu)
      (keyMeasureWithPhantom V) := by
    let f : (V → ℝ) × ℝ → KeyClass × Fin 2 := fun p =>
      ((permanentOrderOfKeys p.1).keyClass i, if p.2 < p.1 i then 1 else 0)
    have hf : Measurable f :=
      (measurable_keyClassOfKey.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
        (Measurable.ite (measurableSet_lt measurable_snd
          ((measurable_pi_apply i).comp measurable_fst)) measurable_const measurable_const)
    refine (integrable_comp_finite hf fun c => ∫ v : ℝ, T.eval c.1 c.2 q v ∂μu).congr
      (Filter.Eventually.of_forall fun p => ?_)
    classical
    simp [f, rivalIndicatorWithPhantom, rivalPrecedes]
  have hint_R1 : Integrable (fun p : (V → ℝ) × ℝ =>
      ∫ v : ℝ, Z (permanentOrderOfKeys p.1) (1 - v) ∂(ν (extendedPermanentOrder p.1 p.2)))
      (keyMeasureWithPhantom V) :=
    integrable_comp_finite
      ((measurable_permanentOrderOfKeys.comp measurable_fst).prodMk measurable_extendedPermanentOrder)
      (fun c => ∫ v : ℝ, Z c.1 (1 - v) ∂(ν c.2))
  have hint_R2 : Integrable (fun p : (V → ℝ) × ℝ =>
      ∫ v : ℝ, T.eval ((permanentOrderOfKeys p.1).keyClass i)
        (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 .phantom i) q v
        ∂(ν (extendedPermanentOrder p.1 p.2)))
      (keyMeasureWithPhantom V) := by
    let f : (V → ℝ) × ℝ → (KeyClass × Fin 2) × PermanentOrder (WithPhantom V) := fun p =>
      (((permanentOrderOfKeys p.1).keyClass i, if p.2 < p.1 i then 1 else 0),
        extendedPermanentOrder p.1 p.2)
    have hf : Measurable f :=
      ((measurable_keyClassOfKey.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
        (Measurable.ite (measurableSet_lt measurable_snd
          ((measurable_pi_apply i).comp measurable_fst)) measurable_const measurable_const)).prodMk
        measurable_extendedPermanentOrder
    refine (integrable_comp_finite hf fun c => ∫ v : ℝ, T.eval c.1.1 c.1.2 q v ∂(ν c.2)).congr
      (Filter.Eventually.of_forall fun p => ?_)
    classical
    simp [f, rivalIndicatorWithPhantom, rivalPrecedes]
  have hint_ineq := integral_mono (hint_L1.add hint_L2) ((hint_R1.const_mul (1 / b)).add hint_R2) hpt
  dsimp only [Pi.add_apply] at hint_ineq
  rw [integral_add hint_L1 hint_L2, integral_add (hint_R1.const_mul (1 / b)) hint_R2,
    integral_const, smul_eq_mul, measureReal_univ_eq_one, one_mul, integral_const_mul] at hint_ineq
  change (1 - u) + lawRivalExpectedCost T q i (fun _ => μu) .phantom ≤
    (1 / b) * lawExpectedGain Z ν + lawRivalExpectedCost T q i ν .phantom at hint_ineq
  have hbase := base_test_ineq hM hq hX (fun _ => μu) (fun _ => hμu_for)
  rw [hsupM] at hbase
  have hsupV : lawRivalExpectedCost T q i ν .phantom ≤
      (rivalsOf i).sup' ⟨.phantom, hph_i⟩ (fun A => lawRivalExpectedCost T q i ν A) :=
    Finset.le_sup' _ hph_i
  have hscaled : (0 : ℝ) ≤ (1 / b) * lawExpectedGain Z ν - targetGamma +
      ((rivalsOf i).sup' ⟨.phantom, hph_i⟩ (fun A => lawRivalExpectedCost T q i ν A) -
        T.evalBaseline q * X) := by
    linarith only [hbase, hgainM, hint_ineq, hsupV]
  exact scale_terminal_ineq hbpos hscaled

private def pairIdx {V : Type*} (i j : V) : Option Unit → V
  | none => i
  | some () => j

private def restrictPair {V : Type*} (i j : V) :
    (V → ℝ) × ℝ → (Option Unit → ℝ) × ℝ :=
  Prod.map (fun θ : V → ℝ => θ ∘ pairIdx i j) id

private lemma measurePreserving_restrictPair {V : Type*} [Fintype V] {i j : V} (hji : j ≠ i) :
    MeasurePreserving (restrictPair i j)
      (keyMeasureWithPhantom V) (keyMeasureWithPhantom (Option Unit)) := by
  haveI := isProb_uniformUnitMeasure
  haveI := isProb_keyMeasure V
  haveI := isProb_keyMeasure (Option Unit)
  have hι : Function.Injective (pairIdx i j) := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some u => cases u; exact absurd hab.symm hji
    | some u =>
      cases u
      cases b with
      | none => exact absurd hab hji
      | some u' => cases u'; rfl
  exact (measurePreserving_pi_precomp_inj hι).prod (MeasurePreserving.id _)

private lemma sum_joint_prob_eq {V : Type*} [Fintype V] [DecidableEq V]
    {i j : V} (hji : j ≠ i) (σ : PermanentOrder (WithPhantom (Option Unit))) :
    ∑ τ : PermanentOrder (WithPhantom V),
      (keyMeasureWithPhantom V).real
        ((fun p : (V → ℝ) × ℝ =>
          (extendedPermanentOrder p.1 p.2,
           extendedPermanentOrder (restrictPair i j p).1 (restrictPair i j p).2)) ⁻¹' {(τ, σ)}) =
      (keyMeasureWithPhantom (Option Unit)).real
        ((fun y : (Option Unit → ℝ) × ℝ => extendedPermanentOrder y.1 y.2) ⁻¹' {σ}) := by
  haveI := isProb_keyMeasureWithPhantom V
  haveI := isProb_keyMeasureWithPhantom (Option Unit)
  let extV : (V → ℝ) × ℝ → PermanentOrder (WithPhantom V) :=
    fun p => extendedPermanentOrder p.1 p.2
  let extM : (Option Unit → ℝ) × ℝ → PermanentOrder (WithPhantom (Option Unit)) :=
    fun y => extendedPermanentOrder y.1 y.2
  have hextV : Measurable extV := measurable_extendedPermanentOrder
  have hextM : Measurable extM := measurable_extendedPermanentOrder
  have hmp := measurePreserving_restrictPair hji
  let f : (V → ℝ) × ℝ → PermanentOrder (WithPhantom V) ×
      PermanentOrder (WithPhantom (Option Unit)) :=
    fun p => (extV p, extM (restrictPair i j p))
  have hf : Measurable f := hextV.prodMk (hextM.comp hmp.measurable)
  have h1 : ∑ τ : PermanentOrder (WithPhantom V),
        (keyMeasureWithPhantom V).real (f ⁻¹' {(τ, σ)}) =
      ∫ p, (if extM (restrictPair i j p) = σ then (1 : ℝ) else 0)
        ∂(keyMeasureWithPhantom V) := by
    have hLHS := integral_comp_finite (μ := keyMeasureWithPhantom V) hf
      (fun c => if c.2 = σ then (1 : ℝ) else 0)
    rw [Fintype.sum_prod_type] at hLHS
    change _ = ∫ p, (fun c => if c.2 = σ then (1 : ℝ) else 0) (f p) ∂(keyMeasureWithPhantom V)
    rw [hLHS]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_eq_single σ]
    · simp
    · intro σ' _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have h2 : ∫ p, (if extM (restrictPair i j p) = σ then (1 : ℝ) else 0)
        ∂(keyMeasureWithPhantom V) =
      ∫ y, (if extM y = σ then (1 : ℝ) else 0)
        ∂(keyMeasureWithPhantom (Option Unit)) := by
    have hsm : StronglyMeasurable (fun y => if extM y = σ then (1 : ℝ) else 0) :=
      (Measurable.ite (hextM (measurableSet_singleton σ))
        measurable_const measurable_const).stronglyMeasurable
    exact mp_integral_comp hmp hsm
  have h3 : ∫ y, (if extM y = σ then (1 : ℝ) else 0)
        ∂(keyMeasureWithPhantom (Option Unit)) =
      (keyMeasureWithPhantom (Option Unit)).real (extM ⁻¹' {σ}) := by
    have heq : (fun y => if extM y = σ then (1 : ℝ) else 0) =
        Set.indicator (extM ⁻¹' {σ}) (fun _ => (1 : ℝ)) := by
      ext y; simp [Set.indicator]
    rw [heq, integral_indicator_const _ (hextM (measurableSet_singleton σ)), smul_eq_mul, mul_one]
  exact h1.trans (h2.trans h3)

private lemma exists_pullback_law {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℝ} {i : V} {t q X : ℝ}
    (hd : d ∈ stdSimplex ℝ V) (hdi : d i = t) (hWpos : 0 < 1 - t)
    (ν : PermanentOrder (WithPhantom V) → Measure ℝ)
    (hν : ∀ τ, IsMeshLawFor q X (ν τ)) :
    ∃ νM : PermanentOrder (WithPhantom (Option Unit)) → Measure ℝ,
      (∀ σ, IsMeshLawFor q X (νM σ)) ∧
      (∀ g : PermanentOrder (WithPhantom (Option Unit)) → ℝ → ℝ,
        ∫ y, (∫ v, g (extendedPermanentOrder y.1 y.2) v ∂(νM (extendedPermanentOrder y.1 y.2)))
          ∂(keyMeasureWithPhantom (Option Unit)) =
        ∑ j ∈ (Finset.univ : Finset V).erase i, (d j / (1 - t)) *
          ∫ p, (∫ v, g (extendedPermanentOrder (restrictPair i j p).1 (restrictPair i j p).2) v
            ∂(ν (extendedPermanentOrder p.1 p.2)))
            ∂(keyMeasureWithPhantom V)) := by
  haveI := isProb_keyMeasureWithPhantom V
  haveI := isProb_keyMeasureWithPhantom (Option Unit)
  set W := 1 - t
  set R : Finset V := Finset.univ.erase i
  have hR_sum : ∑ j ∈ R, d j / W = 1 := by
    rw [← Finset.sum_div, sum_erase_eq_compl hd hdi, div_self hWpos.ne']
  let extV : (V → ℝ) × ℝ → PermanentOrder (WithPhantom V) :=
    fun p => extendedPermanentOrder p.1 p.2
  let extM : (Option Unit → ℝ) × ℝ → PermanentOrder (WithPhantom (Option Unit)) :=
    fun y => extendedPermanentOrder y.1 y.2
  let PM : PermanentOrder (WithPhantom (Option Unit)) → ℝ :=
    fun σ => (keyMeasureWithPhantom (Option Unit)).real (extM ⁻¹' {σ})
  let pw : V → PermanentOrder (WithPhantom V) →
      PermanentOrder (WithPhantom (Option Unit)) → ℝ :=
    fun j τ σ => (keyMeasureWithPhantom V).real
      ((fun p => (extV p, extM (restrictPair i j p))) ⁻¹' {(τ, σ)})
  have hpw_sum : ∀ j ∈ R, ∀ σ, ∑ τ : PermanentOrder (WithPhantom V), pw j τ σ = PM σ :=
    fun j hj σ => sum_joint_prob_eq (Finset.ne_of_mem_erase hj) σ
  have hpw_le_PM : ∀ j ∈ R, ∀ τ σ, pw j τ σ ≤ PM σ := fun j hj τ σ => by
    rw [← hpw_sum j hj σ]
    exact Finset.single_le_sum (f := fun τ' => pw j τ' σ) (fun _ _ => measureReal_nonneg)
      (Finset.mem_univ τ)
  let τ0 : PermanentOrder (WithPhantom V) := Classical.arbitrary _
  let wM : PermanentOrder (WithPhantom (Option Unit)) → ℕ → ℝ := fun σ m =>
    ∑ j ∈ R, (d j / W) *
      ∑ τ : PermanentOrder (WithPhantom V), (pw j τ σ / PM σ) * (ν τ).real {meshPoint m}
  have hwM0 : ∀ σ, 0 < PM σ → ∀ m ∈ Finset.range (meshN + 1), 0 ≤ wM σ m := fun σ hPM m _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (div_nonneg (hd.1 j) hWpos.le)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (div_nonneg measureReal_nonneg hPM.le)
        measureReal_nonneg)
  have hwM_eval : ∀ σ (g : ℝ → ℝ),
      ∑ m ∈ Finset.range (meshN + 1), wM σ m * g (meshPoint m) =
        ∑ j ∈ R, (d j / W) *
          ∑ τ : PermanentOrder (WithPhantom V), (pw j τ σ / PM σ) * ∫ v, g v ∂(ν τ) := by
    intro σ g
    dsimp [wM]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [integral_eq_sum_of_isMeshLaw (hν τ).1 g, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by simp only [mul_assoc]
  have hcoef_sum : ∀ σ, 0 < PM σ →
      ∑ j ∈ R, (d j / W) * ∑ τ : PermanentOrder (WithPhantom V), pw j τ σ / PM σ = 1 := by
    intro σ hPM
    calc ∑ j ∈ R, (d j / W) * ∑ τ, pw j τ σ / PM σ
        = ∑ j ∈ R, (d j / W) * 1 := Finset.sum_congr rfl fun j hj => by
          rw [← Finset.sum_div, hpw_sum j hj σ, div_self hPM.ne']
      _ = 1 := by simpa using hR_sum
  have hwM1 : ∀ σ, 0 < PM σ → ∑ m ∈ Finset.range (meshN + 1), wM σ m = 1 := by
    intro σ hPM
    have h := hwM_eval σ (fun _ => (1 : ℝ))
    have h1 : ∀ τ, ∫ _ : ℝ, (1 : ℝ) ∂(ν τ) = 1 := fun τ => by
      haveI := (hν τ).1.1; simp
    simp only [h1, mul_one] at h
    exact h.trans (hcoef_sum σ hPM)
  let νM : PermanentOrder (WithPhantom (Option Unit)) → Measure ℝ := fun σ =>
    if 0 < PM σ then mkMeshLaw (wM σ) else ν τ0
  refine ⟨νM, ?_, ?_⟩
  · intro σ
    dsimp [νM]
    split_ifs with hPM
    · refine ⟨isMeshLaw_mkMeshLaw (hwM0 σ hPM) (hwM1 σ hPM), ?_⟩
      have hmean : ∫ v : ℝ, v ∂(mkMeshLaw (wM σ)) =
          ∑ j ∈ R, (d j / W) * ∑ τ, (pw j τ σ / PM σ) * ∫ v : ℝ, v ∂(ν τ) := by
        rw [integral_mkMeshLaw (hwM0 σ hPM) (hwM1 σ hPM)]
        simpa only [id_eq] using hwM_eval σ id
      rw [hmean]
      have hcs := hcoef_sum σ hPM
      have hconst : ∀ c : ℝ,
          ∑ j ∈ R, (d j / W) * ∑ τ : PermanentOrder (WithPhantom V), (pw j τ σ / PM σ) * c = c := by
        intro c
        calc ∑ j ∈ R, (d j / W) * ∑ τ : PermanentOrder (WithPhantom V), (pw j τ σ / PM σ) * c
            = ∑ j ∈ R, (d j / W) * ((∑ τ, pw j τ σ / PM σ) * c) :=
              Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul]
          _ = ∑ j ∈ R, ((d j / W) * ∑ τ, pw j τ σ / PM σ) * c :=
              Finset.sum_congr rfl fun j _ => by rw [← mul_assoc]
          _ = (∑ j ∈ R, (d j / W) * ∑ τ, pw j τ σ / PM σ) * c := (Finset.sum_mul _ _ _).symm
          _ = c := by rw [hcs, one_mul]
      refine ⟨?_, ?_⟩
      · calc X = _ := (hconst X).symm
          _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hν τ).2.1
                (div_nonneg measureReal_nonneg hPM.le))
              (div_nonneg (hd.1 j) hWpos.le)
      · calc _ ≤ ∑ j ∈ R, (d j / W) *
              ∑ τ, (pw j τ σ / PM σ) * exposureUpper q :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hν τ).2.2
                  (div_nonneg measureReal_nonneg hPM.le))
                (div_nonneg (hd.1 j) hWpos.le)
          _ = exposureUpper q := hconst _
    · exact hν τ0
  · intro g
    have hL := integral_comp_finite (μ := keyMeasureWithPhantom (Option Unit))
      measurable_extendedPermanentOrder (fun σ => ∫ v, g σ v ∂(νM σ))
    have hterm : ∀ σ, PM σ * ∫ v, g σ v ∂(νM σ) =
        ∑ j ∈ R, (d j / W) * ∑ τ : PermanentOrder (WithPhantom V), pw j τ σ * ∫ v, g σ v ∂(ν τ) := by
      intro σ
      rcases eq_or_lt_of_le (measureReal_nonneg (μ := keyMeasureWithPhantom (Option Unit))
          (s := extM ⁻¹' {σ})) with hPM0 | hPM
      · have hPM0' : PM σ = 0 := hPM0.symm
        rw [hPM0', zero_mul]
        symm
        refine Finset.sum_eq_zero fun j hj => ?_
        have hz : ∑ τ : PermanentOrder (WithPhantom V), pw j τ σ * ∫ v, g σ v ∂(ν τ) = 0 :=
          Finset.sum_eq_zero fun τ _ => by
            have h0 : pw j τ σ = 0 :=
              le_antisymm ((hpw_le_PM j hj τ σ).trans hPM0'.le) measureReal_nonneg
            rw [h0, zero_mul]
        rw [hz, mul_zero]
      · dsimp [νM]
        rw [if_pos hPM, integral_mkMeshLaw (hwM0 σ hPM) (hwM1 σ hPM), hwM_eval σ (g σ),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, mul_comm (PM σ), mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [← mul_assoc, mul_div_cancel₀ _ hPM.ne']
    rw [hL]
    calc ∑ σ, PM σ * ∫ v, g σ v ∂(νM σ)
        = ∑ σ, ∑ j ∈ R, (d j / W) * ∑ τ, pw j τ σ * ∫ v, g σ v ∂(ν τ) :=
          Finset.sum_congr rfl fun σ _ => hterm σ
      _ = ∑ j ∈ R, ∑ σ, (d j / W) * ∑ τ, pw j τ σ * ∫ v, g σ v ∂(ν τ) := Finset.sum_comm
      _ = ∑ j ∈ R, (d j / W) *
            ∫ p, (∫ v, g (extM (restrictPair i j p)) v ∂(ν (extV p)))
              ∂(keyMeasureWithPhantom V) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [← Finset.mul_sum]
          congr 1
          have hf : Measurable (fun p => (extV p, extM (restrictPair i j p))) :=
            measurable_extendedPermanentOrder.prodMk
              (measurable_extendedPermanentOrder.comp
                (measurePreserving_restrictPair (Finset.ne_of_mem_erase hj)).measurable)
          have hR := integral_comp_finite (μ := keyMeasureWithPhantom V) hf
            (fun c => ∫ v, g c.2 v ∂(ν c.1))
          rw [Fintype.sum_prod_type, Finset.sum_comm] at hR
          exact hR.symm

private lemma extOrder_precedes_some_iff_M (y : (Option Unit → ℝ) × ℝ)
    (hy : Function.Injective (extendKeysWithPhantom y.1 y.2)) :
    (permanentOrderOfKeys y.1).precedes (some ()) none ↔
      (extendedPermanentOrder y.1 y.2).precedes (.base (some ())) (.base none) := by
  have hne : extendKeysWithPhantom y.1 y.2 (.base (some ())) ≠
      extendKeysWithPhantom y.1 y.2 (.base none) := fun h => by
    have := hy h; cases this
  have hne' : y.1 (some ()) ≠ y.1 none := hne
  rw [permanentOrderOfKeys_precedes_iff_of_ne hne']
  unfold extendedPermanentOrder
  exact (permanentOrderOfKeys_precedes_iff_of_ne hne).symm

private lemma extOrder_precedes_phantom_iff_M (y : (Option Unit → ℝ) × ℝ)
    (hy : Function.Injective (extendKeysWithPhantom y.1 y.2)) :
    y.2 < y.1 none ↔
      (extendedPermanentOrder y.1 y.2).precedes .phantom (.base none) := by
  have hne : extendKeysWithPhantom y.1 y.2 .phantom ≠
      extendKeysWithPhantom y.1 y.2 (.base none) := fun h => by
    have := hy h; cases this
  unfold extendedPermanentOrder
  exact (permanentOrderOfKeys_precedes_iff_of_ne hne).symm

private lemma extOrder_restrict_iffs {V : Type*} [Fintype V] {i j : V} (hji : j ≠ i)
    (p : (V → ℝ) × ℝ) (hp : Function.Injective (extendKeysWithPhantom p.1 p.2)) :
    ((extendedPermanentOrder (restrictPair i j p).1 (restrictPair i j p).2).precedes
        (.base (some ())) (.base none) ↔ (permanentOrderOfKeys p.1).precedes j i) ∧
    ((extendedPermanentOrder (restrictPair i j p).1 (restrictPair i j p).2).precedes
        .phantom (.base none) ↔ p.2 < p.1 i) := by
  have hne_ji : p.1 j ≠ p.1 i := fun h => by
    have := hp (show extendKeysWithPhantom p.1 p.2 (.base j) =
      extendKeysWithPhantom p.1 p.2 (.base i) from h)
    cases this; exact hji rfl
  have hne_ph : p.2 ≠ p.1 i := fun h => by
    have := hp (show extendKeysWithPhantom p.1 p.2 .phantom =
      extendKeysWithPhantom p.1 p.2 (.base i) from h)
    cases this
  unfold extendedPermanentOrder
  refine ⟨?_, ?_⟩
  · have hne' : extendKeysWithPhantom (restrictPair i j p).1 (restrictPair i j p).2 (.base (some ())) ≠
        extendKeysWithPhantom (restrictPair i j p).1 (restrictPair i j p).2 (.base none) := hne_ji
    rw [permanentOrderOfKeys_precedes_iff_of_ne hne', permanentOrderOfKeys_precedes_iff_of_ne hne_ji]
    rfl
  · have hne' : extendKeysWithPhantom (restrictPair i j p).1 (restrictPair i j p).2 .phantom ≠
        extendKeysWithPhantom (restrictPair i j p).1 (restrictPair i j p).2 (.base none) := hne_ph
    exact permanentOrderOfKeys_precedes_iff_of_ne hne'

private lemma core_t_lt_one {T : CostTable}
    (hM : meshTestPasses T none dM ZM 1 0 1)
    {t b : ℝ} (ht0 : 0 < t) (ht_lt : t < 1) (hbpos : 0 < b) (hb : b ≤ min 1 (t / sec7M))
    {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℝ} {i : V} (hd : d ∈ stdSimplex ℝ V) (hdi : d i = t)
    {Z : PermanentOrder V → ℝ → ℝ}
    (hZchord : 0 < 1 - t → ∀ pi : PermanentOrder V, ∀ r ∈ meshPoints,
      let W : ℝ := 1 - t
      let x : ℝ := predecessorMass d pi.precedes i
      (1 - x / W) * basicControl t 0 r + (x / W) * basicControl t W r ≤ Z pi r)
    {q X : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) exposureCap)
    (hX : X ∈ Set.Icc (exposureLower q) (exposureUpper q))
    (ν : PermanentOrder (WithPhantom V) → Measure ℝ)
    (hν : ∀ πExt, IsMeshLawFor q X (ν πExt)) :
    (0 : ℝ) ≤ lawExpectedGain Z ν - targetGamma * b +
      b * ((rivalsOf i).sup'
        ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
        (fun A => lawRivalExpectedCost T q i ν A) - T.evalBaseline q * X) := by
  classical
  haveI := isProb_keyMeasureWithPhantom V
  set W := 1 - t
  have hWpos : 0 < W := sub_pos.mpr ht_lt
  set R : Finset V := Finset.univ.erase i
  have hR_sum : ∑ j ∈ R, d j / W = 1 := by
    rw [← Finset.sum_div, sum_erase_eq_compl hd hdi, div_self hWpos.ne']
  have hph_i : (.phantom : WithPhantom V) ∈ rivalsOf i :=
    Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩
  have hph_none : (.phantom : WithPhantom (Option Unit)) ∈ rivalsOf (none : Option Unit) :=
    Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩
  rcases exists_pullback_law hd hdi hWpos ν hν with ⟨νM, hνM_for, hmaster⟩
  -- Bound 1: Expected gain
  have hgain : lawExpectedGain ZM νM ≤ (1 / b) * lawExpectedGain Z ν := by
    let g₁ : PermanentOrder (WithPhantom (Option Unit)) → ℝ → ℝ := fun σ v =>
      if σ.precedes (.base (some ())) (.base none) then
        basicControl sec7M (1 - sec7M) (1 - v)
      else
        basicControl sec7M 0 (1 - v)
    have hLHS : lawExpectedGain ZM νM =
        ∫ y, (∫ v, g₁ (extendedPermanentOrder y.1 y.2) v ∂(νM (extendedPermanentOrder y.1 y.2)))
          ∂(keyMeasureWithPhantom (Option Unit)) := by
      unfold lawExpectedGain
      refine integral_congr_ae ?_
      filter_upwards [ae_injective_extendKeysWithPhantom (Option Unit)] with y hy
      dsimp only [ZM, g₁]
      rw [predecessorMass_dM_eq, extOrder_precedes_some_iff_M y hy]
      by_cases h : (extendedPermanentOrder y.1 y.2).precedes (.base (some ())) (.base none)
      · simp only [if_pos h]
      · simp only [if_neg h]
    rw [hLHS, hmaster g₁]
    have hint_j : ∀ j ∈ R, Integrable
        (fun p => (d j / W) *
          ∫ v, g₁ (extendedPermanentOrder (restrictPair i j p).1 (restrictPair i j p).2) v
            ∂(ν (extendedPermanentOrder p.1 p.2)))
        (keyMeasureWithPhantom V) := fun j hj =>
      (integrable_comp_finite
        (measurable_extendedPermanentOrder.prodMk
          (measurable_extendedPermanentOrder.comp
            (measurePreserving_restrictPair (Finset.ne_of_mem_erase hj)).measurable))
        (fun c => ∫ v, g₁ c.2 v ∂(ν c.1))).const_mul _
    have hint_Z : Integrable
        (fun p => (1 / b) *
          ∫ v, Z (permanentOrderOfKeys p.1) (1 - v) ∂(ν (extendedPermanentOrder p.1 p.2)))
        (keyMeasureWithPhantom V) :=
      (integrable_comp_finite
        ((measurable_permanentOrderOfKeys.comp measurable_fst).prodMk
          measurable_extendedPermanentOrder)
        (fun c => ∫ v, Z c.1 (1 - v) ∂(ν c.2))).const_mul _
    unfold lawExpectedGain
    change ∑ j ∈ R, (d j / W) * ∫ p,
        (∫ v, g₁ (extendedPermanentOrder (restrictPair i j p).1 (restrictPair i j p).2) v
          ∂(ν (extendedPermanentOrder p.1 p.2))) ∂(keyMeasureWithPhantom V) ≤
      (1 / b) * ∫ p, (∫ v, Z (permanentOrderOfKeys p.1) (1 - v)
        ∂(ν (extendedPermanentOrder p.1 p.2))) ∂(keyMeasureWithPhantom V)
    have hL_pull : ∑ j ∈ R, (d j / W) * ∫ p,
        (∫ v, g₁ (extendedPermanentOrder (restrictPair i j p).1 (restrictPair i j p).2) v
          ∂(ν (extendedPermanentOrder p.1 p.2))) ∂(keyMeasureWithPhantom V) =
      ∑ j ∈ R, ∫ p, (d j / W) *
        (∫ v, g₁ (extendedPermanentOrder (restrictPair i j p).1 (restrictPair i j p).2) v
          ∂(ν (extendedPermanentOrder p.1 p.2))) ∂(keyMeasureWithPhantom V) :=
      Finset.sum_congr rfl fun j _ => (integral_const_mul (d j / W) _).symm
    rw [hL_pull, ← integral_const_mul (1 / b), ← integral_finset_sum R hint_j]
    refine integral_mono_ae (integrable_finset_sum R hint_j) hint_Z ?_
    filter_upwards [ae_injective_extendKeysWithPhantom V] with p hp
    set π := permanentOrderOfKeys p.1
    have hμ := (hν (extendedPermanentOrder p.1 p.2)).1
    have hL_pull2 : ∑ j ∈ R, (d j / W) * ∫ v,
        g₁ (extendedPermanentOrder (restrictPair i j p).1 (restrictPair i j p).2) v
          ∂(ν (extendedPermanentOrder p.1 p.2)) =
      ∑ j ∈ R, ∫ v, (d j / W) *
        g₁ (extendedPermanentOrder (restrictPair i j p).1 (restrictPair i j p).2) v
          ∂(ν (extendedPermanentOrder p.1 p.2)) :=
      Finset.sum_congr rfl fun j _ => (integral_const_mul (d j / W) _).symm
    rw [hL_pull2, ← integral_const_mul (1 / b),
      ← integral_finset_sum R fun j _ => (integrable_of_isMeshLaw hμ _).const_mul _]
    refine integral_mono_ae
      (integrable_finset_sum R fun j _ => (integrable_of_isMeshLaw hμ _).const_mul _)
      ((integrable_of_isMeshLaw hμ _).const_mul _) ?_
    filter_upwards [hμ.2] with v hv
    have hr := one_sub_mem_meshPoints hv
    set x := predecessorMass d π.precedes i
    have hx_mem := predecessorMass_mem_Icc hd hdi π.precedes
    have hxq0 : 0 ≤ x / W := div_nonneg hx_mem.1 hWpos.le
    have hxq1 : x / W ≤ 1 := (div_le_one hWpos).mpr hx_mem.2
    have hcongr : ∀ j ∈ R,
        (d j / W) * g₁ (extendedPermanentOrder (restrictPair i j p).1 (restrictPair i j p).2) v =
        (d j / W) * basicControl sec7M 0 (1 - v) +
          (if π.precedes j i then d j / W else 0) *
            (basicControl sec7M (1 - sec7M) (1 - v) - basicControl sec7M 0 (1 - v)) := by
      intro j hj
      dsimp only [g₁]
      have hiff := (extOrder_restrict_iffs (Finset.ne_of_mem_erase hj) p hp).1
      by_cases hji : π.precedes j i
      · rw [if_pos (hiff.mpr hji), if_pos hji]; ring
      · rw [if_neg (fun h0 => hji (hiff.mp h0)), if_neg hji]; ring
    have hx_eq : ∑ j ∈ R, (if π.precedes j i then d j / W else 0) = x / W := by
      dsimp only [x, predecessorMass]
      change _ = (∑ j ∈ R, _) / W
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : π.precedes j i
      · simp only [if_pos hji]
      · simp only [if_neg hji, zero_div]
    have hsc := chord_scale_bounds ht0 hbpos hb hr
    have hch := hZchord hWpos π (1 - v) hr
    dsimp only at hch
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, hR_sum, hx_eq]
    calc 1 * basicControl sec7M 0 (1 - v) +
            (x / W) * (basicControl sec7M (1 - sec7M) (1 - v) - basicControl sec7M 0 (1 - v))
        = (1 - x / W) * basicControl sec7M 0 (1 - v) +
            (x / W) * basicControl sec7M (1 - sec7M) (1 - v) := by ring
      _ ≤ (1 - x / W) * ((1 / b) * basicControl t 0 (1 - v)) +
            (x / W) * ((1 / b) * basicControl t W (1 - v)) := add_le_add
          (mul_le_mul_of_nonneg_left hsc.1 (by linarith))
          (mul_le_mul_of_nonneg_left hsc.2 hxq0)
      _ = (1 / b) * ((1 - x / W) * basicControl t 0 (1 - v) +
            (x / W) * basicControl t W (1 - v)) := by ring
      _ ≤ (1 / b) * Z π (1 - v) :=
          mul_le_mul_of_nonneg_left hch (div_nonneg zero_le_one hbpos.le)
  -- Bound 2: Rival `.base (some ())`
  have hcost_some : lawRivalExpectedCost T q none νM (.base (some ())) ≤
      (rivalsOf i).sup' ⟨.phantom, hph_i⟩ (fun A => lawRivalExpectedCost T q i ν A) := by
    let g₂ : PermanentOrder (WithPhantom (Option Unit)) → ℝ → ℝ := fun σ v =>
      T.eval (σ.keyClass (.base none))
        (if σ.precedes (.base (some ())) (.base none) then 1 else 0) q v
    have hLHS : lawRivalExpectedCost T q none νM (.base (some ())) =
        ∫ y, (∫ v, g₂ (extendedPermanentOrder y.1 y.2) v ∂(νM (extendedPermanentOrder y.1 y.2)))
          ∂(keyMeasureWithPhantom (Option Unit)) := by
      unfold lawRivalExpectedCost
      refine integral_congr_ae ?_
      filter_upwards [ae_injective_extendKeysWithPhantom (Option Unit)] with y hy
      dsimp only [g₂]
      unfold rivalIndicatorWithPhantom rivalPrecedes
      by_cases h : (permanentOrderOfKeys y.1).precedes (some ()) none
      · have h' := (extOrder_precedes_some_iff_M y hy).mp h
        simp [h, h']; rfl
      · have h' : ¬ (extendedPermanentOrder y.1 y.2).precedes (.base (some ())) (.base none) :=
          fun h0 => h ((extOrder_precedes_some_iff_M y hy).mpr h0)
        simp [h, h']; rfl
    have hRHS_j : ∀ j ∈ R,
        ∫ p, (∫ v, g₂ (extendedPermanentOrder (restrictPair i j p).1 (restrictPair i j p).2) v
          ∂(ν (extendedPermanentOrder p.1 p.2))) ∂(keyMeasureWithPhantom V) =
          lawRivalExpectedCost T q i ν (.base j) := by
      intro j hj
      unfold lawRivalExpectedCost
      refine integral_congr_ae ?_
      filter_upwards [ae_injective_extendKeysWithPhantom V] with p hp
      dsimp only [g₂]
      unfold rivalIndicatorWithPhantom rivalPrecedes
      have hiff := (extOrder_restrict_iffs (Finset.ne_of_mem_erase hj) p hp).1
      by_cases h : (permanentOrderOfKeys p.1).precedes j i
      · rw [if_pos (hiff.mpr h), if_pos h]; rfl
      · rw [if_neg (fun h0 => h (hiff.mp h0)), if_neg h]; rfl
    rw [hLHS, hmaster g₂]
    calc _ = ∑ j ∈ R, (d j / W) * lawRivalExpectedCost T q i ν (.base j) :=
          Finset.sum_congr rfl fun j hj => by rw [hRHS_j j hj]
      _ ≤ ∑ j ∈ R, (d j / W) * (rivalsOf i).sup' ⟨.phantom, hph_i⟩
            (fun A => lawRivalExpectedCost T q i ν A) :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
            (Finset.le_sup' _ (Finset.mem_erase.mpr
              ⟨fun h => by cases h; exact Finset.ne_of_mem_erase hj rfl, Finset.mem_univ _⟩))
            (div_nonneg (hd.1 j) hWpos.le)
      _ = _ := by rw [← Finset.sum_mul, hR_sum, one_mul]
  -- Bound 3: Rival `.phantom`
  have hcost_ph : lawRivalExpectedCost T q none νM .phantom ≤
      (rivalsOf i).sup' ⟨.phantom, hph_i⟩ (fun A => lawRivalExpectedCost T q i ν A) := by
    let g₃ : PermanentOrder (WithPhantom (Option Unit)) → ℝ → ℝ := fun σ v =>
      T.eval (σ.keyClass (.base none))
        (if σ.precedes .phantom (.base none) then 1 else 0) q v
    have hLHS : lawRivalExpectedCost T q none νM .phantom =
        ∫ y, (∫ v, g₃ (extendedPermanentOrder y.1 y.2) v ∂(νM (extendedPermanentOrder y.1 y.2)))
          ∂(keyMeasureWithPhantom (Option Unit)) := by
      unfold lawRivalExpectedCost
      refine integral_congr_ae ?_
      filter_upwards [ae_injective_extendKeysWithPhantom (Option Unit)] with y hy
      dsimp only [g₃]
      unfold rivalIndicatorWithPhantom rivalPrecedes
      by_cases h : y.2 < y.1 none
      · rw [if_pos h, if_pos ((extOrder_precedes_phantom_iff_M y hy).mp h)]; rfl
      · rw [if_neg h, if_neg (fun h0 => h ((extOrder_precedes_phantom_iff_M y hy).mpr h0))]; rfl
    have hRHS_j : ∀ j ∈ R,
        ∫ p, (∫ v, g₃ (extendedPermanentOrder (restrictPair i j p).1 (restrictPair i j p).2) v
          ∂(ν (extendedPermanentOrder p.1 p.2))) ∂(keyMeasureWithPhantom V) =
          lawRivalExpectedCost T q i ν .phantom := by
      intro j hj
      unfold lawRivalExpectedCost
      refine integral_congr_ae ?_
      filter_upwards [ae_injective_extendKeysWithPhantom V] with p hp
      dsimp only [g₃]
      unfold rivalIndicatorWithPhantom rivalPrecedes
      have hiff := (extOrder_restrict_iffs (Finset.ne_of_mem_erase hj) p hp).2
      by_cases h : p.2 < p.1 i
      · rw [if_pos (hiff.mpr h), if_pos h]; rfl
      · rw [if_neg (fun h0 => h (hiff.mp h0)), if_neg h]; rfl
    rw [hLHS, hmaster g₃]
    calc _ = ∑ j ∈ R, (d j / W) * lawRivalExpectedCost T q i ν .phantom :=
          Finset.sum_congr rfl fun j hj => by rw [hRHS_j j hj]
      _ = lawRivalExpectedCost T q i ν .phantom := by rw [← Finset.sum_mul, hR_sum, one_mul]
      _ ≤ _ := Finset.le_sup' _ hph_i
  have hsup : (rivalsOf (none : Option Unit)).sup' ⟨.phantom, hph_none⟩
        (fun A => lawRivalExpectedCost T q none νM A) ≤
      (rivalsOf i).sup' ⟨.phantom, hph_i⟩ (fun A => lawRivalExpectedCost T q i ν A) := by
    refine Finset.sup'_le _ _ fun A hA => ?_
    cases A with
    | phantom => exact hcost_ph
    | base o =>
      cases o with
      | none => exact absurd rfl (Finset.ne_of_mem_erase hA)
      | some u => cases u; exact hcost_some
  have hbase := base_test_ineq hM hq hX νM hνM_for
  have hscaled : (0 : ℝ) ≤ (1 / b) * lawExpectedGain Z ν - targetGamma +
      ((rivalsOf i).sup' ⟨.phantom, hph_i⟩ (fun A => lawRivalExpectedCost T q i ν A) -
        T.evalBaseline q * X) := by
    linarith only [hbase, hgain, hsup]
  exact scale_terminal_ineq hbpos hscaled

private lemma core_terminal_reduction
    {T : CostTable} (hT : T.Valid)
    (hM : meshTestPasses T none dM ZM 1 0 1)
    {t b : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ min 1 (t / sec7M))
    {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℝ} {i : V} (hd : d ∈ stdSimplex ℝ V) (hdi : d i = t)
    {Z : PermanentOrder V → ℝ → ℝ}
    (hZc : ∀ pi : PermanentOrder V, IsControl t (predecessorMass d pi.precedes i) (Z pi))
    (hZchord : 0 < 1 - t → ∀ pi : PermanentOrder V, ∀ r ∈ meshPoints,
      let W : ℝ := 1 - t
      let x : ℝ := predecessorMass d pi.precedes i
      (1 - x / W) * basicControl t 0 r + (x / W) * basicControl t W r ≤ Z pi r) :
    meshTestPasses T i d Z b 0 1 := by
  intro q hq X hX ν hν B _
  change 0 ≤ lawTestValue T i d Z q X ν b 0 1 B
  rw [terminal_lawTestValue_eq]
  rcases eq_or_lt_of_le hb0 with rfl | hbpos
  · simp only [mul_zero, sub_zero, zero_mul, add_zero]
    exact core_b_zero ht0 hZc ν hν
  · rcases eq_or_lt_of_le ht1 with rfl | ht_lt
    · exact core_t_one hT hM hbpos (hb.trans (min_le_left _ _)) hZc hq hX ν hν
    · exact core_t_lt_one hM ht0 ht_lt hbpos hb hd hdi hZchord hq hX ν hν

end Proof_clm_terminal_comparison_Race1

open Proof_clm_terminal_comparison_Race1 in
-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_terminal_comparison (h_clm_e1 : S_clm_e1) : S_clm_terminal_comparison := by
  have _ := h_clm_e1
  intro T hT hM t b ht0 ht1 hb0 hb V _ _ d i hd hdi
  refine ⟨?_, ?_, ?_⟩
  · intro Z hZc hZchord
    exact core_terminal_reduction hT hM ht0 ht1 hb0 hb hd hdi hZc hZchord
  · intro eta heta
    have hZc : ∀ pi : PermanentOrder V,
        IsControl t (predecessorMass d pi.precedes i)
          (smoothedControl t (predecessorMass d pi.precedes i) eta) := fun pi =>
      smoothedControl_isControl ht0 (predecessorMass_mem_Icc hd hdi pi.precedes).1 heta
    have hZchord : 0 < 1 - t → ∀ pi : PermanentOrder V, ∀ r ∈ meshPoints,
        (1 - predecessorMass d pi.precedes i / (1 - t)) * basicControl t 0 r +
          (predecessorMass d pi.precedes i / (1 - t)) * basicControl t (1 - t) r ≤
        smoothedControl t (predecessorMass d pi.precedes i) eta r := by
      intro hW pi r hr
      have hx := predecessorMass_mem_Icc hd hdi pi.precedes
      exact smoothedControl_ge_chord ht0.le hW hx.1 hx.2 heta hr
    exact ⟨hZc, hZchord, core_terminal_reduction hT hM ht0 ht1 hb0 hb hd hdi hZc hZchord⟩
  · intro ι s w xMap hw hw1 hx hxsum
    have hZc : ∀ pi : PermanentOrder V,
        IsControl t (predecessorMass d pi.precedes i)
          (fun r => ∑ k ∈ s, w pi k * basicControl t (xMap pi k) r) := by
      intro pi
      rw [← hxsum pi]
      exact convex_combo_isControl_var s (w pi) (xMap pi) (fun k => basicControl t (xMap pi k))
        (hw pi) (hw1 pi) fun k hk =>
          smoothedControl_isControl ht0 (hx pi k hk).1 ⟨le_rfl, fun h => absurd h (lt_irrefl 0)⟩
    have hZchord : 0 < 1 - t → ∀ pi : PermanentOrder V, ∀ r ∈ meshPoints,
        (1 - predecessorMass d pi.precedes i / (1 - t)) * basicControl t 0 r +
          (predecessorMass d pi.precedes i / (1 - t)) * basicControl t (1 - t) r ≤
        ∑ k ∈ s, w pi k * basicControl t (xMap pi k) r := by
      intro hW pi r hr
      set W := 1 - t
      calc (1 - predecessorMass d pi.precedes i / W) * basicControl t 0 r +
              (predecessorMass d pi.precedes i / W) * basicControl t W r
          = ∑ k ∈ s, w pi k * ((1 - xMap pi k / W) * basicControl t 0 r +
              (xMap pi k / W) * basicControl t W r) := by
            have h1 : ∀ k ∈ s,
                w pi k * ((1 - xMap pi k / W) * basicControl t 0 r +
                  (xMap pi k / W) * basicControl t W r) =
                w pi k * basicControl t 0 r +
                  (w pi k * xMap pi k) * ((basicControl t W r - basicControl t 0 r) / W) := by
              intro k _; ring
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul,
              ← Finset.sum_mul, hw1 pi, hxsum pi]
            ring
        _ ≤ ∑ k ∈ s, w pi k * basicControl t (xMap pi k) r :=
            Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
              (smoothedControl_ge_chord ht0.le hW (hx pi k hk).1 (hx pi k hk).2
                ⟨le_rfl, fun h => absurd h (lt_irrefl 0)⟩ hr)
              (hw pi k hk)
    exact ⟨hZc, hZchord, core_terminal_reduction hT hM ht0 ht1 hb0 hb hd hdi hZc hZchord⟩

end UL
