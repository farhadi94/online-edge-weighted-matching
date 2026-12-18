import UL.Stmt.clm_4_1
set_option autoImplicit false

namespace UL

namespace Proof_clm_4_1_Race2

/-! ### Mesh geometry -/

lemma meshN_eq : meshN = 20 := rfl

lemma meshN_pos_nat : 0 < meshN := by decide

lemma meshN_pos : (0 : ℝ) < (meshN : ℝ) := by norm_num [meshN_eq]

lemma meshPoint_zero : meshPoint 0 = 0 := by simp [meshPoint]

lemma meshPoint_meshN : meshPoint meshN = 1 := by
  simp [meshPoint, meshN_eq]

lemma meshPoint_mono {j k : ℕ} (h : j ≤ k) : meshPoint j ≤ meshPoint k := by
  unfold meshPoint
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) meshN_pos.le

lemma meshPoint_lt {j k : ℕ} (h : j < k) : meshPoint j < meshPoint k := by
  unfold meshPoint
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr h) meshN_pos

lemma meshPoint_mem_Icc {k : ℕ} (hk : k ≤ meshN) : meshPoint k ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · simpa [meshPoint_zero] using meshPoint_mono (Nat.zero_le k)
  · simpa [meshPoint_meshN] using meshPoint_mono hk

lemma one_sub_meshPoint_mem_Icc {k : ℕ} (hk : k ≤ meshN) :
    1 - meshPoint k ∈ Set.Icc (0 : ℝ) 1 := by
  have h := meshPoint_mem_Icc hk
  exact ⟨sub_nonneg.mpr h.2, sub_le_self 1 h.1⟩

lemma meshPoint_succ_sub (k : ℕ) :
    meshPoint (k + 1) - meshPoint k = 1 / (meshN : ℝ) := by
  unfold meshPoint
  push_cast
  ring

private lemma mesh_cover_aux :
    ∀ (n : ℕ) (r : ℝ), 0 ≤ r → r ≤ meshPoint n →
      (n = 0 ∧ r = 0) ∨ ∃ k < n, r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)) := by
  intro n
  induction n with
  | zero =>
    intro r hr0 hrn
    rw [meshPoint_zero] at hrn
    exact Or.inl ⟨rfl, le_antisymm hrn hr0⟩
  | succ n ih =>
    intro r hr0 hrn
    by_cases hle : r ≤ meshPoint n
    · rcases ih r hr0 hle with ⟨rfl, rfl⟩ | ⟨k, hk, hmem⟩
      · exact Or.inr ⟨0, Nat.succ_pos 0, by
          simpa [meshPoint_zero] using (meshPoint_lt (Nat.zero_lt_succ 0)).le⟩
      · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, hmem⟩
    · refine Or.inr ⟨n, Nat.lt_succ_self n, ⟨(lt_of_not_ge hle).le, hrn⟩⟩

lemma mesh_cover {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k < meshN, r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)) := by
  have h := mesh_cover_aux meshN r hr.1 (by simpa [meshPoint_meshN] using hr.2)
  rcases h with ⟨h0, _⟩ | h
  · simp [meshN_eq] at h0
  · exact h

/-! ### Derivatives of affine pieces on open mesh intervals -/

lemma deriv_eq_of_eq_affine_on_Icc {Z : ℝ → ℝ} {k : ℕ} {a b : ℝ}
    (haff : ∀ r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)), Z r = a * r + b)
    {r : ℝ} (hr : r ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1))) :
    deriv Z r = a := by
  have hEv : Z =ᶠ[nhds r] fun s => a * s + b := by
    refine Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr) ?_
    intro s hs
    exact haff s ⟨hs.1.le, hs.2.le⟩
  have hd : HasDerivAt (fun s => a * s + b) a r := by
    simpa using ((hasDerivAt_id r).const_mul a).add_const b
  exact (hd.congr_of_eventuallyEq hEv).deriv

lemma affine_slope_bounds_of_isControl {t x : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z)
    {k : ℕ} (hk : k < meshN) {a b : ℝ}
    (haff : ∀ r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)), Z r = a * r + b) :
    0 ≤ a ∧ a ≤ x + t := by
  have hlt : meshPoint k < meshPoint (k + 1) := meshPoint_lt (Nat.lt_succ_self k)
  let m : ℝ := (meshPoint k + meshPoint (k + 1)) / 2
  have hm : m ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1)) := by
    dsimp [m]
    exact ⟨by linarith, by linarith⟩
  have hdm : deriv Z m = a := deriv_eq_of_eq_affine_on_Icc haff hm
  simpa [hdm] using hZ.2.2.2.1 k hk m hm

/-! ### Control envelope and convex combinations -/

lemma control_envelope {t x : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    t * r ≤ Z r ∧ Z r ≤ min t ((x + t) * r) := by
  refine ⟨hZ.2.2.2.2 r hr, le_min ?_ ?_⟩
  · have hmono_step : ∀ k < meshN, Z (meshPoint k) ≤ Z (meshPoint (k + 1)) := by
      intro k hk
      rcases hZ.1.2 k hk with ⟨a, b, haff⟩
      have ha := (affine_slope_bounds_of_isControl hZ hk haff).1
      rw [haff (meshPoint k) ⟨le_rfl, (meshPoint_lt (Nat.lt_succ_self k)).le⟩,
        haff (meshPoint (k + 1)) ⟨(meshPoint_lt (Nat.lt_succ_self k)).le, le_rfl⟩]
      nlinarith [meshPoint_lt (Nat.lt_succ_self k)]
    have hmono : ∀ j k : ℕ, j ≤ k → k ≤ meshN → Z (meshPoint j) ≤ Z (meshPoint k) := by
      intro j k hjk hk
      induction k with
      | zero =>
        obtain rfl : j = 0 := Nat.le_zero.mp hjk
        exact le_rfl
      | succ k ih =>
        rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
        · exact le_rfl
        · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hk)).trans (hmono_step k hk)
    rcases mesh_cover hr with ⟨k, hk, hmem⟩
    rcases hZ.1.2 k hk with ⟨a, b, haff⟩
    have ha := (affine_slope_bounds_of_isControl hZ hk haff).1
    have hZr : Z r ≤ Z (meshPoint (k + 1)) := by
      rw [haff r hmem,
        haff (meshPoint (k + 1)) ⟨(meshPoint_lt (Nat.lt_succ_self k)).le, le_rfl⟩]
      nlinarith [hmem.2]
    have hZtop : Z (meshPoint (k + 1)) ≤ t := by
      simpa [meshPoint_meshN, hZ.2.2.1] using hmono (k + 1) meshN hk le_rfl
    exact hZr.trans hZtop
  · have hnode : ∀ k : ℕ, k ≤ meshN → Z (meshPoint k) ≤ (x + t) * meshPoint k := by
      intro k hk
      induction k with
      | zero => simp [meshPoint_zero, hZ.2.1]
      | succ k ih =>
        have hklt : k < meshN := hk
        rcases hZ.1.2 k hklt with ⟨a, b, haff⟩
        have ha := (affine_slope_bounds_of_isControl hZ hklt haff).2
        have h1 := haff (meshPoint k) ⟨le_rfl, (meshPoint_lt (Nat.lt_succ_self k)).le⟩
        have h2 := haff (meshPoint (k + 1)) ⟨(meshPoint_lt (Nat.lt_succ_self k)).le, le_rfl⟩
        have ihk := ih (Nat.le_of_lt hklt)
        have hstep : meshPoint k ≤ meshPoint (k + 1) := (meshPoint_lt (Nat.lt_succ_self k)).le
        nlinarith
    rcases mesh_cover hr with ⟨k, hk, hmem⟩
    rcases hZ.1.2 k hk with ⟨a, b, haff⟩
    have ha := (affine_slope_bounds_of_isControl hZ hk haff).2
    have h1 := haff (meshPoint k) ⟨le_rfl, (meshPoint_lt (Nat.lt_succ_self k)).le⟩
    have h2 := haff r hmem
    have hnk := hnode k hk.le
    nlinarith [hmem.1]

lemma convex_combo_isControl {t x : ℝ} {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (Z : ι → ℝ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hZ : ∀ i ∈ s, IsControl t x (Z i)) :
    IsControl t x (fun r => ∑ i ∈ s, w i * Z i r) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine continuousOn_finset_sum s (fun i hi => ?_)
    exact continuousOn_const.mul (hZ i hi).1.1
  · intro k hk
    let m : ℝ := (meshPoint k + meshPoint (k + 1)) / 2
    let a : ι → ℝ := fun i => deriv (Z i) m
    let b : ι → ℝ := fun i => Z i (meshPoint k) - a i * meshPoint k
    refine ⟨∑ i ∈ s, w i * a i, ∑ i ∈ s, w i * b i, fun r hr => ?_⟩
    have hmem_m : m ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1)) := by
      have hlt := meshPoint_lt (Nat.lt_succ_self k)
      dsimp [m]
      exact ⟨by linarith, by linarith⟩
    have hsum_eq : ∀ i ∈ s, Z i r = a i * r + b i := by
      intro i hi
      rcases (hZ i hi).1.2 k hk with ⟨ai, bi, haff⟩
      have hai : a i = ai := deriv_eq_of_eq_affine_on_Icc haff hmem_m
      have hbi : b i = bi := by
        have hk_mem : meshPoint k ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)) :=
          ⟨le_rfl, (meshPoint_lt (Nat.lt_succ_self k)).le⟩
        dsimp [b]
        rw [haff (meshPoint k) hk_mem, hai]
        ring
      rw [hai, hbi]
      exact haff r hr
    calc
      ∑ i ∈ s, w i * Z i r = ∑ i ∈ s, w i * (a i * r + b i) := by
        refine Finset.sum_congr rfl (fun i hi => by rw [hsum_eq i hi])
      _ = ∑ i ∈ s, (w i * a i * r + w i * b i) := by
        refine Finset.sum_congr rfl (fun i _ => by ring)
      _ = (∑ i ∈ s, w i * a i) * r + ∑ i ∈ s, w i * b i := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
  · calc
      ∑ i ∈ s, w i * Z i 0 = ∑ i ∈ s, w i * 0 :=
        Finset.sum_congr rfl (fun i hi => by rw [(hZ i hi).2.1])
      _ = 0 := by simp
  · calc
      ∑ i ∈ s, w i * Z i 1 = ∑ i ∈ s, w i * t :=
        Finset.sum_congr rfl (fun i hi => by rw [(hZ i hi).2.2.1])
      _ = (∑ i ∈ s, w i) * t := (Finset.sum_mul s w t).symm
      _ = t := by rw [hw1, one_mul]
  · intro k hk r hr
    let m : ℝ := (meshPoint k + meshPoint (k + 1)) / 2
    let a : ι → ℝ := fun i => deriv (Z i) m
    let b : ι → ℝ := fun i => Z i (meshPoint k) - a i * meshPoint k
    have hmem_m : m ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1)) := by
      have hlt := meshPoint_lt (Nat.lt_succ_self k)
      dsimp [m]
      exact ⟨by linarith, by linarith⟩
    have hsum_aff : ∀ u ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)),
        (∑ i ∈ s, w i * Z i u) = (∑ i ∈ s, w i * a i) * u + ∑ i ∈ s, w i * b i := by
      intro u hu
      have hsum_eq : ∀ i ∈ s, Z i u = a i * u + b i := by
        intro i hi
        rcases (hZ i hi).1.2 k hk with ⟨ai, bi, haff⟩
        have hai : a i = ai := deriv_eq_of_eq_affine_on_Icc haff hmem_m
        have hbi : b i = bi := by
          have hk_mem : meshPoint k ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)) :=
            ⟨le_rfl, (meshPoint_lt (Nat.lt_succ_self k)).le⟩
          dsimp [b]
          rw [haff (meshPoint k) hk_mem, hai]
          ring
        rw [hai, hbi]
        exact haff u hu
      calc
        ∑ i ∈ s, w i * Z i u = ∑ i ∈ s, w i * (a i * u + b i) :=
          Finset.sum_congr rfl (fun i hi => by rw [hsum_eq i hi])
        _ = (∑ i ∈ s, w i * a i) * u + ∑ i ∈ s, w i * b i := by
          simp_rw [mul_add, ← mul_assoc]
          rw [Finset.sum_add_distrib, Finset.sum_mul]
    have hderiv : deriv (fun u => ∑ i ∈ s, w i * Z i u) r = ∑ i ∈ s, w i * a i :=
      deriv_eq_of_eq_affine_on_Icc hsum_aff hr
    rw [hderiv]
    refine ⟨Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) ((hZ i hi).2.2.2.1 k hk m hmem_m).1), ?_⟩
    calc
      ∑ i ∈ s, w i * a i ≤ ∑ i ∈ s, w i * (x + t) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        exact mul_le_mul_of_nonneg_left ((hZ i hi).2.2.2.1 k hk m hmem_m).2 (hw i hi)
      _ = (∑ i ∈ s, w i) * (x + t) := (Finset.sum_mul s w (x + t)).symm
      _ = x + t := by rw [hw1, one_mul]
  · intro r hr
    calc
      t * r = (∑ i ∈ s, w i) * (t * r) := by rw [hw1, one_mul]
      _ = ∑ i ∈ s, w i * (t * r) := Finset.sum_mul s w (t * r)
      _ ≤ ∑ i ∈ s, w i * Z i r := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        exact mul_le_mul_of_nonneg_left ((hZ i hi).2.2.2.2 r hr) (hw i hi)

/-! ### Properties of `meshInterp` -/

lemma meshInterp_eq_on_interval (f : ℕ → ℝ) {k : ℕ} (hk : k < meshN)
    {r : ℝ} (hr : r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1))) :
    meshInterp f r =
      f k * (1 + (k : ℝ) - (meshN : ℝ) * r) + f (k + 1) * ((meshN : ℝ) * r - (k : ℝ)) := by
  unfold meshInterp
  let g : ℕ → ℝ := fun j => f j * max 0 (1 - |((meshN : ℝ) * r - (j : ℝ))|)
  have hr_scaled : (k : ℝ) ≤ (meshN : ℝ) * r ∧ (meshN : ℝ) * r ≤ (k : ℝ) + 1 := by
    have h1 := hr.1
    have h2 := hr.2
    unfold meshPoint at h1 h2
    have hm := meshN_pos
    rw [div_le_iff₀ hm] at h1
    rw [le_div_iff₀ hm] at h2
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
        have : 1 ≤ (meshN : ℝ) * r - (j : ℝ) := by linarith [hr_scaled.1]
        exact this.trans (le_abs_self _)
      · have hkj1 : k + 1 < j := by omega
        have : (k : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hkj1
        have : 1 ≤ -((meshN : ℝ) * r - (j : ℝ)) := by linarith [hr_scaled.2]
        exact this.trans (neg_le_abs _)
    have hmax : max 0 (1 - |((meshN : ℝ) * r - (j : ℝ))|) = 0 :=
      max_eq_left (sub_nonpos.mpr habs)
    rw [hmax, mul_zero]
  have hsum : ∑ j ∈ Finset.range (meshN + 1), g j = ∑ j ∈ ({k, k + 1} : Finset ℕ), g j :=
    (Finset.sum_subset hsub hzero).symm
  change ∑ j ∈ Finset.range (meshN + 1), g j = _
  rw [hsum, Finset.sum_pair (by omega)]
  dsimp [g]
  have hwk : max 0 (1 - |((meshN : ℝ) * r - (k : ℝ))|) = 1 + (k : ℝ) - (meshN : ℝ) * r := by
    have h1 : 0 ≤ (meshN : ℝ) * r - (k : ℝ) := sub_nonneg.mpr hr_scaled.1
    rw [abs_of_nonneg h1]
    have h2 : 0 ≤ 1 - ((meshN : ℝ) * r - (k : ℝ)) := by linarith [hr_scaled.2]
    rw [max_eq_right h2]
    ring
  have hwk1 : max 0 (1 - |((meshN : ℝ) * r - ((k + 1 : ℕ) : ℝ))|) =
      (meshN : ℝ) * r - (k : ℝ) := by
    push_cast
    have h1 : (meshN : ℝ) * r - ((k : ℝ) + 1) ≤ 0 := by linarith [hr_scaled.2]
    rw [abs_of_nonpos h1]
    have h2 : 0 ≤ 1 - -((meshN : ℝ) * r - ((k : ℝ) + 1)) := by linarith [hr_scaled.1]
    rw [max_eq_right h2]
    ring
  rw [hwk, hwk1]

lemma meshInterp_affine_on_interval (f : ℕ → ℝ) {k : ℕ} (hk : k < meshN)
    {r : ℝ} (hr : r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1))) :
    meshInterp f r =
      ((meshN : ℝ) * (f (k + 1) - f k)) * r + ((k + 1 : ℝ) * f k - (k : ℝ) * f (k + 1)) := by
  rw [meshInterp_eq_on_interval f hk hr]
  ring

lemma meshInterp_meshPoint (f : ℕ → ℝ) {k : ℕ} (hk : k ≤ meshN) :
    meshInterp f (meshPoint k) = f k := by
  unfold meshInterp
  have hkmem : k ∈ Finset.range (meshN + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  rw [Finset.sum_eq_single k]
  · unfold meshPoint
    have hne : (meshN : ℝ) ≠ 0 := meshN_pos.ne'
    have hzero : (meshN : ℝ) * ((k : ℝ) / (meshN : ℝ)) - (k : ℝ) = 0 := by
      field_simp [hne]
      ring
    simp [hzero]
  · intro j _ hjk
    have hne : (meshN : ℝ) ≠ 0 := meshN_pos.ne'
    have harg : (meshN : ℝ) * meshPoint k - (j : ℝ) = (k : ℝ) - (j : ℝ) := by
      unfold meshPoint
      field_simp [hne]
    rw [harg]
    have habs : 1 ≤ |(k : ℝ) - (j : ℝ)| := by
      rcases Nat.lt_or_gt_of_ne hjk with hlt | hgt
      · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        exact (by linarith : (1 : ℝ) ≤ (k : ℝ) - (j : ℝ)).trans (le_abs_self _)
      · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
        exact (by linarith : (1 : ℝ) ≤ -((k : ℝ) - (j : ℝ))).trans (neg_le_abs _)
    rw [max_eq_left (sub_nonpos.mpr habs), mul_zero]
  · intro hknot
    exact absurd hkmem hknot

lemma meshInterp_isPiecewiseLinear (f : ℕ → ℝ) :
    IsPiecewiseLinearOnMesh (meshInterp f) := by
  refine ⟨?_, ?_⟩
  · refine Continuous.continuousOn ?_
    refine continuous_finset_sum (Finset.range (meshN + 1)) (fun k _ => ?_)
    refine continuous_const.mul ?_
    refine continuous_const.max ?_
    refine continuous_const.sub ?_
    exact continuous_abs.comp ((continuous_const.mul continuous_id).sub continuous_const)
  · intro k hk
    exact ⟨(meshN : ℝ) * (f (k + 1) - f k), (k + 1 : ℝ) * f k - (k : ℝ) * f (k + 1),
      fun r hr => meshInterp_affine_on_interval f hk hr⟩

lemma meshInterp_deriv (f : ℕ → ℝ) {k : ℕ} (hk : k < meshN)
    {r : ℝ} (hr : r ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1))) :
    deriv (meshInterp f) r = (meshN : ℝ) * (f (k + 1) - f k) :=
  deriv_eq_of_eq_affine_on_Icc (fun _ hs => meshInterp_affine_on_interval f hk hs) hr

lemma meshInterp_congr {f g : ℕ → ℝ} (h : ∀ k ≤ meshN, f k = g k) :
    meshInterp f = meshInterp g := by
  funext r
  unfold meshInterp
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  rw [h k hk]

lemma meshInterp_linear_combo (a b : ℝ) (f g : ℕ → ℝ) (r : ℝ) :
    meshInterp (fun k => a * f k + b * g k) r =
      a * meshInterp f r + b * meshInterp g r := by
  unfold meshInterp
  simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

/-! ### Algebraic helpers for `smoothedControl` -/

lemma secant_bounds_of_min3 {a b y c1 m1 c2 m2 c3 m3 : ℝ} (hab : a < b)
    (hm1 : 0 ≤ m1 ∧ m1 ≤ y) (hm2 : 0 ≤ m2 ∧ m2 ≤ y) (hm3 : 0 ≤ m3 ∧ m3 ≤ y) :
    let f := fun r : ℝ => min (c1 + m1 * r) (min (c2 + m2 * r) (c3 + m3 * r))
    0 ≤ (f b - f a) / (b - a) ∧ (f b - f a) / (b - a) ≤ y := by
  intro f
  have hba : 0 < b - a := sub_pos.2 hab
  have hmono : f a ≤ f b := by
    apply le_min
    · exact le_trans (min_le_left _ _) (by nlinarith [hm1.1, hab])
    · apply le_min
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by nlinarith [hm2.1, hab]))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by nlinarith [hm3.1, hab]))
  have hlip : f b - f a ≤ y * (b - a) := by
    have hb1 : f b ≤ c1 + m1 * b := min_le_left _ _
    have hb2 : f b ≤ c2 + m2 * b := le_trans (min_le_right _ _) (min_le_left _ _)
    have hb3 : f b ≤ c3 + m3 * b := le_trans (min_le_right _ _) (min_le_right _ _)
    rcases le_total (c1 + m1 * a) (min (c2 + m2 * a) (c3 + m3 * a)) with hfa1 | hfa23
    · have hfa : f a = c1 + m1 * a := min_eq_left hfa1
      linarith [mul_le_mul_of_nonneg_right hm1.2 hba.le]
    · rcases le_total (c2 + m2 * a) (c3 + m3 * a) with hfa2 | hfa3
      · have hfa : f a = c2 + m2 * a := by simp [f, min_eq_right hfa23, min_eq_left hfa2]
        linarith [mul_le_mul_of_nonneg_right hm2.2 hba.le]
      · have hfa : f a = c3 + m3 * a := by simp [f, min_eq_right hfa23, min_eq_right hfa3]
        linarith [mul_le_mul_of_nonneg_right hm3.2 hba.le]
  exact ⟨div_nonneg (sub_nonneg.2 hmono) hba.le, (div_le_iff₀ hba).2 hlip⟩

lemma smoothedControlBreakpoint_eq_min3_pos {t x η r : ℝ} (hη : η ≠ 0) :
    smoothedControlBreakpoint t x η (1 - r) =
      min t (min ((x + t) * r) (x / η + (t - x / η) * r)) := by
  unfold smoothedControlBreakpoint
  simp only [hη, ↓reduceIte, sub_sub_cancel]
  have h1 : t * r + t * (1 - r) = t := by ring
  have h2 : t * r + x * r = (x + t) * r := by ring
  have h3 : t * r + x * (1 - r) / η = x / η + (t - x / η) * r := by
    field_simp [hη]
    ring
  simp only [add_min, h1, h2, h3]

lemma smoothedControlBreakpoint_eq_min3_zero {t x r : ℝ} :
    smoothedControlBreakpoint t x 0 (1 - r) =
      min t (min ((x + t) * r) ((x + t) * r)) := by
  unfold smoothedControlBreakpoint
  simp only [↓reduceIte, sub_sub_cancel, min_self]
  have h1 : t * r + t * (1 - r) = t := by ring
  have h2 : t * r + x * r = (x + t) * r := by ring
  simp only [add_min, h1, h2]

lemma smoothedControl_isControl {t x η : ℝ} (ht0 : 0 < t) (hx0 : 0 ≤ x)
    (hη : ValidSmoothingParam t η) :
    IsControl t x (smoothedControl t x η) := by
  let f : ℕ → ℝ := fun k => smoothedControlBreakpoint t x η (1 - meshPoint k)
  change IsControl t x (meshInterp f)
  refine ⟨meshInterp_isPiecewiseLinear f, ?_, ?_, ?_, ?_⟩
  · rw [← meshPoint_zero, meshInterp_meshPoint f (Nat.zero_le meshN)]
    dsimp [f]
    rw [meshPoint_zero, sub_zero]
    unfold smoothedControlBreakpoint
    by_cases h0 : η = 0
    · simp [h0, ht0.le]
    · have hηpos : 0 < η := lt_of_le_of_ne hη.1 (Ne.symm h0)
      have hdiv : 0 ≤ x / η := div_nonneg hx0 hηpos.le
      simp [h0, min_eq_left hdiv, ht0.le]
  · rw [← meshPoint_meshN, meshInterp_meshPoint f le_rfl]
    dsimp [f]
    rw [meshPoint_meshN, sub_self]
    unfold smoothedControlBreakpoint
    by_cases h0 : η = 0
    · simp [h0, hx0]
    · simp [h0, hx0]
  · intro k hk r hr
    rw [meshInterp_deriv f hk hr]
    have hsub : meshPoint (k + 1) - meshPoint k = 1 / (meshN : ℝ) := meshPoint_succ_sub k
    have hlt : meshPoint k < meshPoint (k + 1) := meshPoint_lt (Nat.lt_succ_self k)
    have hsec : (meshN : ℝ) * (f (k + 1) - f k) =
        (f (k + 1) - f k) / (meshPoint (k + 1) - meshPoint k) := by
      rw [hsub, one_div, div_inv_eq_mul]
      ring
    rw [hsec]
    by_cases hcase : η = 0 ∨ η * t ≤ x
    · have hfk : ∀ j ≤ meshN, f j = min t (min ((x + t) * meshPoint j) ((x + t) * meshPoint j)) := by
        intro j hj
        dsimp [f]
        rcases hcase with rfl | hle
        · exact smoothedControlBreakpoint_eq_min3_zero
        · by_cases h0 : η = 0
          · subst h0; exact smoothedControlBreakpoint_eq_min3_zero
          · have hηpos : 0 < η := lt_of_le_of_ne hη.1 (Ne.symm h0)
            have hv := one_sub_meshPoint_mem_Icc hj
            have htv : t * (1 - meshPoint j) ≤ x * (1 - meshPoint j) / η := by
              rw [le_div_iff₀ hηpos]
              nlinarith [hv.1, hle]
            have hbp : smoothedControlBreakpoint t x η (1 - meshPoint j) =
                smoothedControlBreakpoint t x 0 (1 - meshPoint j) := by
              unfold smoothedControlBreakpoint
              simp only [h0, ↓reduceIte]
              rw [min_left_comm, min_eq_left htv, min_comm]
            rw [hbp]
            exact smoothedControlBreakpoint_eq_min3_zero
      rw [hfk k hk.le, hfk (k + 1) (Nat.succ_le_of_lt hk)]
      have hy0 : 0 ≤ x + t := by linarith
      simpa using secant_bounds_of_min3 (a := meshPoint k) (b := meshPoint (k + 1)) (y := x + t)
        (c1 := t) (m1 := 0) (c2 := 0) (m2 := x + t) (c3 := 0) (m3 := x + t)
        hlt ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ ⟨hy0, le_rfl⟩
    · push_neg at hcase
      have h0 : η ≠ 0 := hcase.1
      have hηpos : 0 < η := lt_of_le_of_ne hη.1 (Ne.symm h0)
      have hfk : ∀ j, f j = min t (min ((x + t) * meshPoint j) (x / η + (t - x / η) * meshPoint j)) := by
        intro j
        exact smoothedControlBreakpoint_eq_min3_pos h0
      rw [hfk k, hfk (k + 1)]
      have hy0 : 0 ≤ x + t := by linarith
      have hm3_0 : 0 ≤ t - x / η := by
        rw [sub_nonneg, div_le_iff₀ hηpos]
        linarith [hcase.2]
      have hm3_y : t - x / η ≤ x + t := by
        have hdiv : 0 ≤ x / η := div_nonneg hx0 hηpos.le
        linarith
      simpa using secant_bounds_of_min3 (a := meshPoint k) (b := meshPoint (k + 1)) (y := x + t)
        (c1 := t) (m1 := 0) (c2 := 0) (m2 := x + t) (c3 := x / η) (m3 := t - x / η)
        hlt ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ ⟨hm3_0, hm3_y⟩
  · intro r hr
    have hbp : ∀ k ≤ meshN, t * meshPoint k ≤ f k := by
      intro k hk
      dsimp [f]
      unfold smoothedControlBreakpoint
      have hv := one_sub_meshPoint_mem_Icc hk
      have h1 : 1 - (1 - meshPoint k) = meshPoint k := by ring
      rw [h1]
      have htv : 0 ≤ t * (1 - meshPoint k) := mul_nonneg ht0.le hv.1
      have hxv : 0 ≤ x * meshPoint k := mul_nonneg hx0 (meshPoint_mem_Icc hk).1
      by_cases h0 : η = 0
      · simp only [h0, ↓reduceIte, le_add_iff_nonneg_right]
        exact le_min htv hxv
      · have hηpos : 0 < η := lt_of_le_of_ne hη.1 (Ne.symm h0)
        have hdiv : 0 ≤ x * (1 - meshPoint k) / η :=
          div_nonneg (mul_nonneg hx0 hv.1) hηpos.le
        simp only [h0, ↓reduceIte, le_add_iff_nonneg_right]
        exact le_min htv (le_min hxv hdiv)
    rcases mesh_cover hr with ⟨k, hk, hmem⟩
    rw [meshInterp_eq_on_interval f hk hmem]
    have hlam0 : 0 ≤ (meshN : ℝ) * r - (k : ℝ) := by
      have h1 := hmem.1
      unfold meshPoint at h1
      rw [div_le_iff₀ meshN_pos] at h1
      linarith
    have hlam1 : 0 ≤ 1 + (k : ℝ) - (meshN : ℝ) * r := by
      have h2 := hmem.2
      unfold meshPoint at h2
      rw [le_div_iff₀ meshN_pos] at h2
      push_cast at h2
      linarith
    have hmul := add_le_add
      (mul_le_mul_of_nonneg_right (hbp k hk.le) hlam1)
      (mul_le_mul_of_nonneg_right (hbp (k + 1) hk) hlam0)
    have hr_id : t * meshPoint k * (1 + (k : ℝ) - (meshN : ℝ) * r) +
        t * meshPoint (k + 1) * ((meshN : ℝ) * r - (k : ℝ)) = t * r := by
      unfold meshPoint
      push_cast
      have hne : (meshN : ℝ) ≠ 0 := meshN_pos.ne'
      field_simp [hne]
      ring
    linarith

/-! ### Concavity helpers -/

lemma concaveOn_smoothedControlBreakpoint_x (t v η : ℝ) :
    ConcaveOn ℝ Set.univ (fun x : ℝ => smoothedControlBreakpoint t x η v) := by
  unfold smoothedControlBreakpoint
  have hc : ConcaveOn ℝ Set.univ (fun _ : ℝ => t * (1 - v)) :=
    concaveOn_const _ convex_univ
  have hv : ConcaveOn ℝ Set.univ (fun _ : ℝ => t * v) :=
    concaveOn_const _ convex_univ
  have hx1 : ConcaveOn ℝ Set.univ (fun x : ℝ => x * (1 - v)) := by
    have hfun : (fun x : ℝ => x * (1 - v)) = ⇑((1 - v) • LinearMap.id (R := ℝ) (M := ℝ)) := by
      ext x; simp [mul_comm]
    rw [hfun]
    exact ((1 - v) • LinearMap.id (R := ℝ) (M := ℝ)).concaveOn convex_univ
  have hx2 : ConcaveOn ℝ Set.univ (fun x : ℝ => x * v / η) := by
    have hfun : (fun x : ℝ => x * v / η) = ⇑((v / η) • LinearMap.id (R := ℝ) (M := ℝ)) := by
      ext x; simp; ring
    rw [hfun]
    exact ((v / η) • LinearMap.id (R := ℝ) (M := ℝ)).concaveOn convex_univ
  by_cases h0 : η = 0
  · simp only [h0, ↓reduceIte]
    exact hc.add (hv.inf hx1)
  · simp only [h0, ↓reduceIte]
    exact hc.add (hv.inf (hx1.inf hx2))

lemma concaveOn_smoothedControlBreakpoint_xt (v η : ℝ) :
    ConcaveOn ℝ Set.univ (fun p : ℝ × ℝ => smoothedControlBreakpoint p.2 p.1 η v) := by
  unfold smoothedControlBreakpoint
  let L1 : ℝ × ℝ →ₗ[ℝ] ℝ := (1 - v) • LinearMap.snd ℝ ℝ ℝ
  let L2 : ℝ × ℝ →ₗ[ℝ] ℝ := v • LinearMap.snd ℝ ℝ ℝ
  let L3 : ℝ × ℝ →ₗ[ℝ] ℝ := (1 - v) • LinearMap.fst ℝ ℝ ℝ
  let L4 : ℝ × ℝ →ₗ[ℝ] ℝ := (v / η) • LinearMap.fst ℝ ℝ ℝ
  have h1 : ConcaveOn ℝ Set.univ L1 := L1.concaveOn convex_univ
  have h2 : ConcaveOn ℝ Set.univ L2 := L2.concaveOn convex_univ
  have h3 : ConcaveOn ℝ Set.univ L3 := L3.concaveOn convex_univ
  have h4 : ConcaveOn ℝ Set.univ L4 := L4.concaveOn convex_univ
  by_cases h0 : η = 0
  · simp only [h0, ↓reduceIte]
    have hsum : (fun p : ℝ × ℝ => p.2 * (1 - v) + min (p.2 * v) (p.1 * (1 - v))) =
        (⇑L1) + ((⇑L2) ⊓ (⇑L3)) := by
      ext p; simp [L1, L2, L3, mul_comm]
    rw [hsum]
    exact h1.add (h2.inf h3)
  · simp only [h0, ↓reduceIte]
    have hsum : (fun p : ℝ × ℝ =>
        p.2 * (1 - v) + min (p.2 * v) (min (p.1 * (1 - v)) (p.1 * v / η))) =
        (⇑L1) + ((⇑L2) ⊓ ((⇑L3) ⊓ (⇑L4))) := by
      ext p; simp [L1, L2, L3, L4]; ring
    rw [hsum]
    exact h1.add (h2.inf (h3.inf h4))

lemma convex_jointDomain (η : ℝ) :
    Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 < p.2 ∧ p.1 + p.2 ≤ 1 ∧ ValidSmoothingParam p.2 η} := by
  intro p hp q hq a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1)
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hq.2.1
    · have h1 : 0 < a * p.2 := mul_pos ha_pos hp.2.1
      have h2 : 0 ≤ b * q.2 := mul_nonneg hb hq.2.1.le
      change 0 < a * p.2 + b * q.2
      linarith
  · change a * p.1 + b * q.1 + (a * p.2 + b * q.2) ≤ 1
    nlinarith [hp.2.2.1, hq.2.2.1]
  · refine ⟨hp.2.2.2.1, fun hηpos => ?_⟩
    have hpv := hp.2.2.2.2 hηpos
    have hqv := hq.2.2.2.2 hηpos
    change η * (a * p.2 + b * q.2) ≤ 1 - (a * p.2 + b * q.2)
    nlinarith

end Proof_clm_4_1_Race2

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_4_1 : S_clm_4_1 := by
  unfold S_clm_4_1
  intro t x η ht0 ht1 hx0 hxy hη
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Control envelope
    intro Z hZ r hr
    exact Proof_clm_4_1_Race2.control_envelope hZ hr
  · -- 2. Convex combinations of controls
    intro ι s w Z hw hw1 hZ
    exact Proof_clm_4_1_Race2.convex_combo_isControl s w Z hw hw1 hZ
  · -- 3. Inactive third term when η * t ≤ x
    intro hle
    have hbound : 0 < η → ∀ v ∈ Set.Icc (0 : ℝ) 1, t * v ≤ x * v / η := by
      intro hηpos v hv
      rw [le_div_iff₀ hηpos]
      nlinarith [hv.1, hle]
    refine ⟨hbound, ?_⟩
    unfold basicControl smoothedControl
    refine Proof_clm_4_1_Race2.meshInterp_congr (fun k hk => ?_)
    by_cases h0 : η = 0
    · simp [h0]
    · have hηpos : 0 < η := lt_of_le_of_ne hη.1 (Ne.symm h0)
      have htv := hbound hηpos (1 - meshPoint k) (Proof_clm_4_1_Race2.one_sub_meshPoint_mem_Icc hk)
      unfold smoothedControlBreakpoint
      simp only [h0, ↓reduceIte]
      rw [min_left_comm, min_eq_left htv, min_comm]
  · -- 4. Linear interpolation when x ≤ η * t
    intro hle α hα hx_eq r
    unfold basicControl smoothedControl
    rw [← Proof_clm_4_1_Race2.meshInterp_linear_combo]
    exact congrFun (Proof_clm_4_1_Race2.meshInterp_congr (fun k hk => by
      let v : ℝ := 1 - meshPoint k
      have hv : v ∈ Set.Icc (0 : ℝ) 1 := Proof_clm_4_1_Race2.one_sub_meshPoint_mem_Icc hk
      change smoothedControlBreakpoint t x η v =
        (1 - α) * smoothedControlBreakpoint t 0 0 v +
          α * smoothedControlBreakpoint t (η * t) 0 v
      by_cases h0 : η = 0
      · have hx0' : x = 0 := by
          rw [h0, zero_mul] at hle
          exact le_antisymm hle hx0
        simp [h0, hx0']
        ring
      · have hηpos : 0 < η := lt_of_le_of_ne hη.1 (Ne.symm h0)
        have hxv : x * v / η = α * (t * v) := by
          rw [hx_eq]
          field_simp [h0]
        have hle_tv : α * (t * v) ≤ t * v :=
          mul_le_of_le_one_left (mul_nonneg ht0.le hv.1) hα.2
        have hmin1 : min (x * (1 - v)) (x * v / η) =
            α * min (t * v) ((η * t) * (1 - v)) := by
          rw [hxv, hx_eq, mul_assoc α (η * t) (1 - v),
            min_comm (α * (η * t * (1 - v))) (α * (t * v)),
            ← mul_min_of_nonneg _ _ hα.1]
        have hbp0 : smoothedControlBreakpoint t 0 0 v = t * (1 - v) := by
          unfold smoothedControlBreakpoint
          simp [mul_nonneg ht0.le hv.1]
        have hbp1 : smoothedControlBreakpoint t (η * t) 0 v =
            t * (1 - v) + min (t * v) ((η * t) * (1 - v)) := by
          unfold smoothedControlBreakpoint
          simp
        rw [hbp0, hbp1]
        unfold smoothedControlBreakpoint
        simp only [h0, ↓reduceIte]
        rw [min_eq_right (le_trans (min_le_right _ _) (by rw [hxv]; exact hle_tv)), hmin1]
        ring)) r
  · -- 5. Z_η is a control
    exact Proof_clm_4_1_Race2.smoothedControl_isControl ht0 hx0 hη
  · -- 6. Concavity in x' at each breakpoint
    intro r hr
    rcases hr with ⟨k, hk, rfl⟩
    have hfun : (fun x' : ℝ => smoothedControl t x' η (meshPoint k)) =
        fun x' : ℝ => smoothedControlBreakpoint t x' η (1 - meshPoint k) := by
      funext x'
      exact Proof_clm_4_1_Race2.meshInterp_meshPoint _ hk
    rw [hfun]
    exact (Proof_clm_4_1_Race2.concaveOn_smoothedControlBreakpoint_x t (1 - meshPoint k) η).subset
      (Set.subset_univ _) (convex_Icc 0 (1 - t))
  · -- 7. Joint concavity in (x', t') at each breakpoint
    intro r hr
    rcases hr with ⟨k, hk, rfl⟩
    have hfun : (fun p : ℝ × ℝ => smoothedControl p.2 p.1 η (meshPoint k)) =
        fun p : ℝ × ℝ => smoothedControlBreakpoint p.2 p.1 η (1 - meshPoint k) := by
      funext p
      exact Proof_clm_4_1_Race2.meshInterp_meshPoint _ hk
    rw [hfun]
    exact (Proof_clm_4_1_Race2.concaveOn_smoothedControlBreakpoint_xt (1 - meshPoint k) η).subset
      (Set.subset_univ _) (Proof_clm_4_1_Race2.convex_jointDomain η)

end UL
