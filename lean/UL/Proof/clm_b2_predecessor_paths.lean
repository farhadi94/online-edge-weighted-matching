import UL.Stmt.clm_b2_predecessor_paths
import UL.Stmt.lem_4_2
import UL.Stmt.lem_7_1
import UL.Stmt.clm_b2_score_reduction
import UL.Stmt.clm_b2_tail_bounds
set_option autoImplicit false

namespace UL

namespace Proof_clm_b2_predecessor_paths

open MeasureTheory ClmB2PredecessorPaths

/-! ### Section A: Mesh and `smoothedControl` helpers -/

private lemma meshN_pos_real : (0 : ℝ) < (meshN : ℝ) := by
  norm_num [meshN]

private lemma meshPoint_nonneg (k : ℕ) : 0 ≤ meshPoint k := by
  unfold meshPoint
  exact div_nonneg (Nat.cast_nonneg k) meshN_pos_real.le

private lemma meshPoint_le_one {k : ℕ} (hk : k ≤ meshN) : meshPoint k ≤ 1 := by
  unfold meshPoint
  exact (div_le_one meshN_pos_real).mpr (Nat.cast_le.mpr hk)

private lemma meshPoint_pos {k : ℕ} (hk : 0 < k) : 0 < meshPoint k := by
  unfold meshPoint
  exact div_pos (Nat.cast_pos.mpr hk) meshN_pos_real

private lemma meshPoint_lt_one {k : ℕ} (hk : k < meshN) : meshPoint k < 1 := by
  unfold meshPoint
  exact (div_lt_one meshN_pos_real).mpr (Nat.cast_lt.mpr hk)

private lemma meshPoint_zero : meshPoint 0 = 0 := by
  simp [meshPoint]

private lemma meshPoint_meshN : meshPoint meshN = 1 := by
  unfold meshPoint
  exact div_self meshN_pos_real.ne'

private lemma one_sub_meshPoint {k : ℕ} (hk : k ≤ meshN) :
    1 - meshPoint k = meshPoint (meshN - k) := by
  unfold meshPoint
  rw [Nat.cast_sub hk]
  field_simp [meshN_pos_real.ne']

private lemma meshInterp_on_cell (f : ℕ → ℝ) {k₀ : ℕ} (hk₀ : k₀ < meshN) {r : ℝ}
    (hr0 : meshPoint k₀ ≤ r) (hr1 : r ≤ meshPoint (k₀ + 1)) :
    meshInterp f r =
      f k₀ * ((k₀ : ℝ) + 1 - (meshN : ℝ) * r) +
        f (k₀ + 1) * ((meshN : ℝ) * r - (k₀ : ℝ)) := by
  have hN : (0 : ℝ) < (meshN : ℝ) := meshN_pos_real
  have hs0 : (k₀ : ℝ) ≤ (meshN : ℝ) * r := by
    have := (div_le_iff₀ hN).mp hr0
    linarith
  have hs1 : (meshN : ℝ) * r ≤ (k₀ : ℝ) + 1 := by
    have := (le_div_iff₀ hN).mp hr1
    push_cast at this
    linarith
  unfold meshInterp
  have hsub : ({k₀, k₀ + 1} : Finset ℕ) ⊆ Finset.range (meshN + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by omega : k₀ ≠ k₀ + 1)]
    have habs0 : |(meshN : ℝ) * r - (k₀ : ℝ)| = (meshN : ℝ) * r - (k₀ : ℝ) :=
      abs_of_nonneg (by linarith)
    have habs1 : |(meshN : ℝ) * r - ((k₀ + 1 : ℕ) : ℝ)| = (k₀ : ℝ) + 1 - (meshN : ℝ) * r := by
      push_cast
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [habs0, habs1]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hge : 1 ≤ |(meshN : ℝ) * r - (k : ℝ)| := by
      rcases lt_or_gt_of_ne hk.1 with hlt | hgt
      · have hk' : (k : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hgt' : k₀ + 2 ≤ k := by omega
        have hk' : (k₀ : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hgt'
        rw [abs_of_nonpos (by linarith)]
        linarith
    rw [max_eq_left (by linarith), mul_zero]

private lemma exists_mesh_cell {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k₀ < meshN, meshPoint k₀ ≤ r ∧ r ≤ meshPoint (k₀ + 1) := by
  have hN : (0 : ℝ) < (meshN : ℝ) := meshN_pos_real
  rcases eq_or_lt_of_le hr.2 with rfl | hr1
  · refine ⟨meshN - 1, by norm_num [meshN], meshPoint_le_one (Nat.sub_le _ _), ?_⟩
    have h : meshN - 1 + 1 = meshN := by norm_num [meshN]
    rw [h, meshPoint_meshN]
  · refine ⟨⌊(meshN : ℝ) * r⌋₊, ?_, ?_, ?_⟩
    · have hlt : (meshN : ℝ) * r < (meshN : ℝ) := by nlinarith
      exact (Nat.floor_lt (mul_nonneg hN.le hr.1)).mpr hlt
    · unfold meshPoint
      rw [div_le_iff₀ hN]
      have := Nat.floor_le (mul_nonneg hN.le hr.1)
      linarith
    · unfold meshPoint
      rw [le_div_iff₀ hN]
      push_cast
      have := (Nat.lt_floor_add_one ((meshN : ℝ) * r)).le
      linarith

private lemma smoothedControlBreakpoint_bounds {t x η u : ℝ}
    (ht : 0 ≤ t) (hx : 0 ≤ x) (hη : 0 ≤ η) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    t * (1 - u) ≤ smoothedControlBreakpoint t x η u ∧
      smoothedControlBreakpoint t x η u ≤ t ∧
      smoothedControlBreakpoint t x η u ≤ (x + t) * (1 - u) := by
  unfold smoothedControlBreakpoint
  have htu : 0 ≤ t * u := mul_nonneg ht hu0
  have hxu : 0 ≤ x * (1 - u) := mul_nonneg hx (sub_nonneg.mpr hu1)
  split_ifs with hη0
  · refine ⟨?_, ?_, ?_⟩
    · linarith [le_min htu hxu]
    · linarith [min_le_left (t * u) (x * (1 - u))]
    · linarith [min_le_right (t * u) (x * (1 - u))]
  · have hxd : 0 ≤ x * u / η := div_nonneg (mul_nonneg hx hu0) hη
    refine ⟨?_, ?_, ?_⟩
    · linarith [le_min htu (le_min hxu hxd)]
    · linarith [min_le_left (t * u) (min (x * (1 - u)) (x * u / η))]
    · have hm : min (t * u) (min (x * (1 - u)) (x * u / η)) ≤ x * (1 - u) :=
        (min_le_right _ _).trans (min_le_left _ _)
      linarith

private lemma smoothedControl_bounds {t x η r : ℝ}
    (ht : 0 ≤ t) (hx : 0 ≤ x) (hη : 0 ≤ η) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    t * r ≤ smoothedControl t x η r ∧
      smoothedControl t x η r ≤ min t ((x + t) * r) := by
  obtain ⟨k₀, hk₀, hr0, hr1⟩ := exists_mesh_cell hr
  unfold smoothedControl
  rw [meshInterp_on_cell _ hk₀ hr0 hr1]
  have hN : (0 : ℝ) < (meshN : ℝ) := meshN_pos_real
  set w₀ : ℝ := (k₀ : ℝ) + 1 - (meshN : ℝ) * r
  set w₁ : ℝ := (meshN : ℝ) * r - (k₀ : ℝ)
  have hw₀ : 0 ≤ w₀ := by
    have := (le_div_iff₀ hN).mp hr1
    push_cast at this
    dsimp [w₀]; linarith
  have hw₁ : 0 ≤ w₁ := by
    have := (div_le_iff₀ hN).mp hr0
    dsimp [w₁]; linarith
  have hwsum : w₀ + w₁ = 1 := by dsimp [w₀, w₁]; ring
  have hwr : meshPoint k₀ * w₀ + meshPoint (k₀ + 1) * w₁ = r := by
    dsimp [w₀, w₁, meshPoint]
    push_cast
    field_simp [hN.ne']
    ring
  have hb0 := smoothedControlBreakpoint_bounds ht hx hη
    (sub_nonneg.mpr (meshPoint_le_one hk₀.le)) (sub_le_self 1 (meshPoint_nonneg k₀))
  have hb1 := smoothedControlBreakpoint_bounds ht hx hη
    (sub_nonneg.mpr (meshPoint_le_one hk₀)) (sub_le_self 1 (meshPoint_nonneg (k₀ + 1)))
  simp only [sub_sub_cancel] at hb0 hb1
  refine ⟨?_, le_min ?_ ?_⟩
  · nlinarith [hb0.1, hb1.1]
  · nlinarith [hb0.2.1, hb1.2.1]
  · nlinarith [hb0.2.2, hb1.2.2]

private lemma smoothedControlBreakpoint_eq_basic_of_zero_or_ge {t x η v : ℝ}
    (ht : 0 ≤ t) (hη : 0 ≤ η) (hv0 : 0 ≤ v)
    (hcase : x = 0 ∨ η * t ≤ x) :
    smoothedControlBreakpoint t x η v = smoothedControlBreakpoint t x 0 v := by
  unfold smoothedControlBreakpoint
  by_cases hη0 : η = 0
  · simp [hη0]
  have hηpos : 0 < η := lt_of_le_of_ne hη (Ne.symm hη0)
  rw [if_neg hη0, if_pos rfl]
  rcases hcase with rfl | hge
  · simp only [zero_mul, zero_div]
    have h1 : 0 ≤ t * v := mul_nonneg ht hv0
    simp [min_eq_right h1]
  · have htv_le : t * v ≤ x * v / η := by
      rw [le_div_iff₀ hηpos]
      calc t * v * η = (η * t) * v := by ring
        _ ≤ x * v := mul_le_mul_of_nonneg_right hge hv0
    have hmin_eq : min (t * v) (min (x * (1 - v)) (x * v / η)) = min (t * v) (x * (1 - v)) := by
      apply le_antisymm
      · exact le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
      · exact le_min (min_le_left _ _) (le_min (min_le_right _ _) ((min_le_left _ _).trans htv_le))
    rw [hmin_eq]

private lemma smoothedControl_eq_basic_of_zero_or_ge {t x η r : ℝ}
    (ht : 0 ≤ t) (hη : 0 ≤ η) (hcase : x = 0 ∨ η * t ≤ x) :
    smoothedControl t x η r = basicControl t x r := by
  unfold basicControl smoothedControl meshInterp
  refine Finset.sum_congr rfl fun k hk => ?_
  dsimp only
  have hk' : k ≤ meshN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [smoothedControlBreakpoint_eq_basic_of_zero_or_ge ht hη
    (sub_nonneg.mpr (meshPoint_le_one hk')) hcase]

private lemma exists_affine_sum {ι : Type*} (s : Finset ι) (S : Set ℝ)
    (f : ι → ℝ → ℝ) (w : ι → ℝ)
    (hf : ∀ i ∈ s, ∃ a b : ℝ, ∀ y ∈ S, f i y = a * y + b) :
    ∃ a b : ℝ, ∀ y ∈ S, ∑ i ∈ s, f i y * w i = a * y + b := by
  classical
  have hf' : ∀ i : ι, ∃ p : ℝ × ℝ, i ∈ s → ∀ y ∈ S, f i y = p.1 * y + p.2 := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨a, b, hab⟩ := hf i hi
      exact ⟨(a, b), fun _ => hab⟩
    · exact ⟨(0, 0), fun h => (hi h).elim⟩
  choose p hp using hf'
  refine ⟨∑ i ∈ s, (p i).1 * w i, ∑ i ∈ s, (p i).2 * w i, fun y hy => ?_⟩
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hp i hi y hy]
  ring

private lemma measurable_smoothedControl_comp {Ω : Type*} [MeasurableSpace Ω]
    (t η : ℝ) {x v : Ω → ℝ} (hx : Measurable x) (hv : Measurable v) :
    Measurable (fun ω => smoothedControl t (x ω) η (1 - v ω)) := by
  unfold smoothedControl meshInterp smoothedControlBreakpoint
  dsimp only
  refine Finset.measurable_sum (Finset.range (meshN + 1)) fun k _ => ?_
  refine Measurable.mul ?_ ?_
  · refine measurable_const.add ?_
    by_cases hη0 : η = 0
    · simp only [if_pos hη0]
      exact measurable_const.min (hx.mul_const _)
    · simp only [if_neg hη0]
      exact measurable_const.min ((hx.mul_const _).min ((hx.mul_const _).div_const η))
  · have hlin : Measurable (fun ω => (meshN : ℝ) * (1 - v ω) - (k : ℝ)) :=
      (measurable_const.mul (measurable_const.sub hv)).sub measurable_const
    have habs_fn : Measurable (abs : ℝ → ℝ) := continuous_abs.measurable
    exact measurable_const.max (measurable_const.sub (habs_fn.comp hlin))

/-! ### Section B: Perspective, `unmarkedPosteriorOp`, and convexity/concavity -/

private def affine1 (α β : ℝ) : ℝ →ᵃ[ℝ] ℝ where
  toFun t := α * t + β
  linear := α • LinearMap.id
  map_vadd' p v := by simp [smul_eq_mul]; ring

@[simp] private lemma affine1_apply (α β t : ℝ) : affine1 α β t = α * t + β := rfl

private noncomputable def persp (J : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 then p.1 * J (p.2 / p.1) else 0

private lemma perspective_convexOn {J : ℝ → ℝ} (hJ : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) J) :
    ConvexOn ℝ {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1} (persp J) := by
  unfold persp
  refine ⟨?_, ?_⟩
  · rintro ⟨s₁, u₁⟩ ⟨hu₁0, hu₁s⟩ ⟨s₂, u₂⟩ ⟨hu₂0, hu₂s⟩ a b ha hb _
    refine ⟨add_nonneg (mul_nonneg ha hu₁0) (mul_nonneg hb hu₂0), ?_⟩
    change a * u₁ + b * u₂ ≤ a * s₁ + b * s₂
    nlinarith
  · rintro ⟨s₁, u₁⟩ ⟨hu₁0, hu₁s⟩ ⟨s₂, u₂⟩ ⟨hu₂0, hu₂s⟩ a b ha hb _
    have hs₁ : 0 ≤ s₁ := hu₁0.trans hu₁s
    have hs₂ : 0 ≤ s₂ := hu₂0.trans hu₂s
    have hcomb_s : 0 ≤ a * s₁ + b * s₂ := add_nonneg (mul_nonneg ha hs₁) (mul_nonneg hb hs₂)
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    rcases eq_or_lt_of_le hcomb_s with hs0 | hs_pos
    · have has1 : a * s₁ = 0 := by nlinarith [mul_nonneg ha hs₁, mul_nonneg hb hs₂]
      have hbs2 : b * s₂ = 0 := by nlinarith [mul_nonneg ha hs₁, mul_nonneg hb hs₂]
      rw [if_neg (by linarith)]
      have h1 : a * (if 0 < s₁ then s₁ * J (u₁ / s₁) else 0) = 0 := by
        split_ifs with h
        · simp [(mul_eq_zero.mp has1).resolve_right h.ne']
        · ring
      have h2 : b * (if 0 < s₂ then s₂ * J (u₂ / s₂) else 0) = 0 := by
        split_ifs with h
        · simp [(mul_eq_zero.mp hbs2).resolve_right h.ne']
        · ring
      linarith
    · rw [if_pos hs_pos]
      rcases eq_or_lt_of_le (mul_nonneg ha hs₁) with has1 | has1_pos
      · have has1' : a * s₁ = 0 := has1.symm
        have hau1' : a * u₁ = 0 := by
          rcases mul_eq_zero.mp has1' with ha0 | hs10
          · simp [ha0]
          · have : u₁ = 0 := by linarith
            simp [this]
        have hbs2_pos : 0 < b * s₂ := by linarith
        have hb_pos : 0 < b := pos_of_mul_pos_left hbs2_pos hs₂
        have hs2_pos : 0 < s₂ := pos_of_mul_pos_right hbs2_pos hb
        have h1 : a * (if 0 < s₁ then s₁ * J (u₁ / s₁) else 0) = 0 := by
          split_ifs with h
          · simp [(mul_eq_zero.mp has1').resolve_right h.ne']
          · ring
        rw [if_pos hs2_pos, h1, zero_add, has1', hau1', zero_add, zero_add,
          mul_div_mul_left u₂ s₂ hb_pos.ne']
        linarith
      · rcases eq_or_lt_of_le (mul_nonneg hb hs₂) with hbs2 | hbs2_pos
        · have hbs2' : b * s₂ = 0 := hbs2.symm
          have hbu2' : b * u₂ = 0 := by
            rcases mul_eq_zero.mp hbs2' with hb0 | hs20
            · simp [hb0]
            · have : u₂ = 0 := by linarith
              simp [this]
          have ha_pos : 0 < a := pos_of_mul_pos_left has1_pos hs₁
          have hs1_pos : 0 < s₁ := pos_of_mul_pos_right has1_pos ha
          have h2 : b * (if 0 < s₂ then s₂ * J (u₂ / s₂) else 0) = 0 := by
            split_ifs with h
            · simp [(mul_eq_zero.mp hbs2').resolve_right h.ne']
            · ring
          rw [if_pos hs1_pos, h2, add_zero, hbs2', hbu2', add_zero, add_zero,
            mul_div_mul_left u₁ s₁ ha_pos.ne']
          linarith
        · have hs1_pos : 0 < s₁ := pos_of_mul_pos_right has1_pos ha
          have hs2_pos : 0 < s₂ := pos_of_mul_pos_right hbs2_pos hb
          rw [if_pos hs1_pos, if_pos hs2_pos]
          set S := a * s₁ + b * s₂
          let w₁ := (a * s₁) / S
          let w₂ := (b * s₂) / S
          have hw1 : 0 ≤ w₁ := div_nonneg has1_pos.le hs_pos.le
          have hw2 : 0 ≤ w₂ := div_nonneg hbs2_pos.le hs_pos.le
          have hsum : w₁ + w₂ = 1 := by
            dsimp [w₁, w₂, S]; field_simp [hs_pos.ne']
          have hm1 : u₁ / s₁ ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg hu₁0 hs₁, (div_le_one hs1_pos).mpr hu₁s⟩
          have hm2 : u₂ / s₂ ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg hu₂0 hs₂, (div_le_one hs2_pos).mpr hu₂s⟩
          have harg : (a * u₁ + b * u₂) / S = w₁ * (u₁ / s₁) + w₂ * (u₂ / s₂) := by
            dsimp [w₁, w₂, S]; field_simp [hs_pos.ne', hs1_pos.ne', hs2_pos.ne']
          have hconv := hJ.2 hm1 hm2 hw1 hw2 hsum
          simp only [smul_eq_mul] at hconv
          calc S * J ((a * u₁ + b * u₂) / S)
              = S * J (w₁ * (u₁ / s₁) + w₂ * (u₂ / s₂)) := by rw [harg]
            _ ≤ S * (w₁ * J (u₁ / s₁) + w₂ * J (u₂ / s₂)) :=
                mul_le_mul_of_nonneg_left hconv hs_pos.le
            _ = a * (s₁ * J (u₁ / s₁)) + b * (s₂ * J (u₂ / s₂)) := by
                dsimp [w₁, w₂, S]; field_simp [hs_pos.ne']

private lemma affine1_concaveOn (α β : ℝ) {S : Set ℝ} (hS : Convex ℝ S) :
    ConcaveOn ℝ S (fun t => α * t + β) := by
  refine ⟨hS, fun x _ y _ a b _ _ hab => ?_⟩
  simp only [smul_eq_mul]
  have : a * (α * x + β) + b * (α * y + β) = α * (a * x + b * y) + (a + b) * β := by ring
  rw [this, hab, one_mul]

private lemma posterior_cone_bounds {t x Z v : ℝ}
    (ht : 0 ≤ t) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 - t) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hZ0 : t * (1 - v) ≤ Z) (hZ1 : Z ≤ min t ((x + t) * (1 - v))) :
    (0 ≤ x * v + (Z - t * (1 - v)) ∧ x * v + (Z - t * (1 - v)) ≤ x) ∧
      (0 ≤ (1 - x) * v - (Z - t * (1 - v)) ∧ (1 - x) * v - (Z - t * (1 - v)) ≤ 1 - x) := by
  rcases le_min_iff.mp hZ1 with ⟨hZt, hZxt⟩
  rcases hv with ⟨hv0, hv1⟩
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

private lemma unmarkedPosteriorOp_eq_persp (J : ℝ → ℝ) {t x Z v : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    unmarkedPosteriorOp J t x Z v =
      persp J (x, x * v + (Z - t * (1 - v))) +
        persp J (1 - x, (1 - x) * v - (Z - t * (1 - v))) := by
  unfold unmarkedPosteriorOp persp
  dsimp only
  by_cases h0 : x = 0
  · subst h0; simp
  · by_cases h1 : x = 1
    · subst h1; simp
    · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
      have h1xpos : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne hx1 h1)
      rw [if_neg h0, if_neg h1, if_pos hxpos, if_pos h1xpos]
      have he1 : (x * v + (Z - t * (1 - v))) / x = v + (Z - t * (1 - v)) / x := by
        field_simp [hxpos.ne']
      have he0 : ((1 - x) * v - (Z - t * (1 - v))) / (1 - x) =
          v - (Z - t * (1 - v)) / (1 - x) := by
        field_simp [h1xpos.ne']
      rw [he1, he0]

private lemma unmarkedPosteriorOp_ge {J : ℝ → ℝ} (hJ : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) J)
    {t x Z v : ℝ} (ht : 0 ≤ t) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 - t) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hZ0 : t * (1 - v) ≤ Z) (hZ1 : Z ≤ min t ((x + t) * (1 - v))) :
    J v ≤ unmarkedPosteriorOp J t x Z v := by
  have ⟨⟨hu10, hu1s⟩, ⟨hu00, hu0s⟩⟩ := posterior_cone_bounds ht hx0 hx1 hv hZ0 hZ1
  rw [unmarkedPosteriorOp_eq_persp J hx0 (by linarith)]
  unfold persp
  dsimp only
  by_cases h0 : x = 0
  · subst h0
    have hδ : Z - t * (1 - v) = 0 := by linarith
    simp [hδ]
  · by_cases h1 : x = 1
    · subst h1
      have hδ : Z - t * (1 - v) = 0 := by linarith
      simp [hδ]
    · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
      have h1xpos : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne (by linarith) h1)
      rw [if_pos hxpos, if_pos h1xpos]
      have hm1 : (x * v + (Z - t * (1 - v))) / x ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hu10 hxpos.le, (div_le_one hxpos).mpr hu1s⟩
      have hm0 : ((1 - x) * v - (Z - t * (1 - v))) / (1 - x) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hu00 h1xpos.le, (div_le_one h1xpos).mpr hu0s⟩
      have hconv := hJ.2 hm1 hm0 hxpos.le h1xpos.le (by ring)
      simp only [smul_eq_mul] at hconv
      have harg : x * ((x * v + (Z - t * (1 - v))) / x) +
          (1 - x) * (((1 - x) * v - (Z - t * (1 - v))) / (1 - x)) = v := by
        field_simp [hxpos.ne', h1xpos.ne']
        ring
      rwa [harg] at hconv

private lemma unmarkedPosteriorOp_congr_Icc {J₁ J₂ : ℝ → ℝ}
    (h : ∀ u ∈ Set.Icc (0 : ℝ) 1, J₁ u = J₂ u)
    {t x Z v : ℝ} (ht : 0 ≤ t) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 - t) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hZ0 : t * (1 - v) ≤ Z) (hZ1 : Z ≤ min t ((x + t) * (1 - v))) :
    unmarkedPosteriorOp J₁ t x Z v = unmarkedPosteriorOp J₂ t x Z v := by
  have ⟨⟨hu10, hu1s⟩, ⟨hu00, hu0s⟩⟩ := posterior_cone_bounds ht hx0 hx1 hv hZ0 hZ1
  rw [unmarkedPosteriorOp_eq_persp J₁ hx0 (by linarith),
    unmarkedPosteriorOp_eq_persp J₂ hx0 (by linarith)]
  have hp : ∀ s u : ℝ, 0 ≤ u → u ≤ s → persp J₁ (s, u) = persp J₂ (s, u) := by
    intro s u hu0 hus
    unfold persp
    dsimp only
    split_ifs with hs
    · rw [h (u / s) ⟨div_nonneg hu0 hs.le, (div_le_one hs).mpr hus⟩]
    · rfl
  rw [hp _ _ hu10 hu1s, hp _ _ hu00 hu0s]

private lemma norm_unmarkedPosteriorOp_le {J : ℝ → ℝ} {C : ℝ}
    (hC : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖J u‖ ≤ C)
    {t x Z v : ℝ} (ht : 0 ≤ t) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 - t) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hZ0 : t * (1 - v) ≤ Z) (hZ1 : Z ≤ min t ((x + t) * (1 - v))) :
    ‖unmarkedPosteriorOp J t x Z v‖ ≤ C := by
  have ⟨⟨hu10, hu1s⟩, ⟨hu00, hu0s⟩⟩ := posterior_cone_bounds ht hx0 hx1 hv hZ0 hZ1
  rw [unmarkedPosteriorOp_eq_persp J hx0 (by linarith)]
  have hp : ∀ s u : ℝ, 0 ≤ u → u ≤ s → ‖persp J (s, u)‖ ≤ s * C := by
    intro s u hu0 hus
    unfold persp
    dsimp only
    split_ifs with hs
    · rw [norm_mul, Real.norm_of_nonneg hs.le]
      exact mul_le_mul_of_nonneg_left
        (hC _ ⟨div_nonneg hu0 hs.le, (div_le_one hs).mpr hus⟩) hs.le
    · have hs0 : s = 0 := by linarith
      simp [hs0]
  calc ‖persp J (x, x * v + (Z - t * (1 - v))) +
          persp J (1 - x, (1 - x) * v - (Z - t * (1 - v)))‖
      ≤ ‖persp J (x, x * v + (Z - t * (1 - v)))‖ +
          ‖persp J (1 - x, (1 - x) * v - (Z - t * (1 - v)))‖ := norm_add_le _ _
    _ ≤ x * C + (1 - x) * C := add_le_add (hp _ _ hu10 hu1s) (hp _ _ hu00 hu0s)
    _ = C := by ring

private lemma unmarkedPosteriorOp_convexOn_affine {J : ℝ → ℝ}
    (hJ : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) J) {a b v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (at_ bt ax bx aZ bZ : ℝ)
    (ht : ∀ s ∈ Set.Icc a b, 0 ≤ at_ * s + bt)
    (hx : ∀ s ∈ Set.Icc a b, 0 ≤ ax * s + bx ∧ ax * s + bx ≤ 1 - (at_ * s + bt))
    (hZ : ∀ s ∈ Set.Icc a b,
      (at_ * s + bt) * (1 - v) ≤ aZ * s + bZ ∧
        aZ * s + bZ ≤ min (at_ * s + bt) ((ax * s + bx + (at_ * s + bt)) * (1 - v))) :
    ConvexOn ℝ (Set.Icc a b)
      (fun s => unmarkedPosteriorOp J (at_ * s + bt) (ax * s + bx) (aZ * s + bZ) v) := by
  let s₁ := affine1 ax bx
  let u₁ := affine1 (ax * v + aZ - at_ * (1 - v)) (bx * v + bZ - bt * (1 - v))
  let s₀ := affine1 (-ax) (1 - bx)
  let u₀ := affine1 (-ax * v - aZ + at_ * (1 - v)) ((1 - bx) * v - bZ + bt * (1 - v))
  have hP := perspective_convexOn hJ
  have hu1_eq : ∀ s, u₁ s = (ax * s + bx) * v + ((aZ * s + bZ) - (at_ * s + bt) * (1 - v)) := by
    intro s; simp [u₁]; ring
  have hs0_eq : ∀ s, s₀ s = 1 - (ax * s + bx) := by
    intro s; simp [s₀]; ring
  have hu0_eq : ∀ s,
      u₀ s = (1 - (ax * s + bx)) * v - ((aZ * s + bZ) - (at_ * s + bt) * (1 - v)) := by
    intro s; simp [u₀]; ring
  have h1 : ConvexOn ℝ (Set.Icc a b) (fun s => persp J (s₁ s, u₁ s)) := by
    refine (hP.comp_affineMap (AffineMap.prod s₁ u₁)).subset (fun s hs => ?_) (convex_Icc a b)
    have hb := (posterior_cone_bounds (ht s hs) (hx s hs).1 (hx s hs).2 hv
      (hZ s hs).1 (hZ s hs).2).1
    change 0 ≤ u₁ s ∧ u₁ s ≤ s₁ s
    rw [hu1_eq]
    simpa [s₁] using hb
  have h0 : ConvexOn ℝ (Set.Icc a b) (fun s => persp J (s₀ s, u₀ s)) := by
    refine (hP.comp_affineMap (AffineMap.prod s₀ u₀)).subset (fun s hs => ?_) (convex_Icc a b)
    have hb := (posterior_cone_bounds (ht s hs) (hx s hs).1 (hx s hs).2 hv
      (hZ s hs).1 (hZ s hs).2).2
    change 0 ≤ u₀ s ∧ u₀ s ≤ s₀ s
    rw [hu0_eq, hs0_eq]
    exact hb
  refine (h1.add h0).congr fun s hs => ?_
  dsimp only [Pi.add_apply]
  rw [unmarkedPosteriorOp_eq_persp J (hx s hs).1 (by linarith [(hx s hs).2, ht s hs])]
  rw [hu1_eq, hs0_eq, hu0_eq]
  rfl

/-! ### Section C: Measure-theory helpers for Part (1) -/

private noncomputable def unifIcc : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private lemma isProbabilityMeasure_unifIcc : IsProbabilityMeasure unifIcc :=
  ⟨by simp [unifIcc, Real.volume_Icc]⟩

private lemma unifIcc_decide_lt {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (r : Bool) :
    unifIcc {y : ℝ | decide (y < θ) = r} = ENNReal.ofReal (if r then θ else 1 - θ) := by
  cases r
  · have hset : {y : ℝ | decide (y < θ) = false} = Set.Ici θ := by
      ext y; simp [not_lt]
    rw [hset, unifIcc, Measure.restrict_apply measurableSet_Ici]
    have hinter : Set.Ici θ ∩ Set.Icc (0 : ℝ) 1 = Set.Icc θ 1 := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, hθ0.trans h1, h2⟩⟩
    rw [hinter, Real.volume_Icc]
    simp
  · have hset : {y : ℝ | decide (y < θ) = true} = Set.Iio θ := by
      ext y; simp
    rw [hset, unifIcc, Measure.restrict_apply measurableSet_Iio]
    have hinter : Set.Iio θ ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 θ := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.le.trans hθ1⟩⟩
    rw [hinter, Real.volume_Ico, sub_zero]
    simp

private noncomputable def condCoordMeasure {m : ℕ} (B : Option (Fin m)) (θ : ℝ) (e : Bool)
    (j : Fin m) : Measure Bool :=
  if B = some j then Measure.dirac e
  else ENNReal.ofReal θ • Measure.dirac true + ENNReal.ofReal (1 - θ) • Measure.dirac false

private lemma isProbabilityMeasure_condCoord {m : ℕ} (B : Option (Fin m)) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (e : Bool) (j : Fin m) :
    IsProbabilityMeasure (condCoordMeasure B θ e j) := by
  refine ⟨?_⟩
  unfold condCoordMeasure
  split_ifs
  · simp
  · simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hθ0 (sub_nonneg.mpr hθ1)]
    norm_num

private lemma bern_singleton {θ : ℝ} (r : Bool) :
    (ENNReal.ofReal θ • Measure.dirac true +
      ENNReal.ofReal (1 - θ) • Measure.dirac false) {r} =
      ENNReal.ofReal (if r then θ else 1 - θ) := by
  cases r <;> simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

private lemma pi_decide_fiber_eq {m : ℕ} (B : Option (Fin m)) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (e : Bool) (b : Fin m → Bool) :
    Measure.pi (fun _ : Option (Fin m) => unifIcc)
        {u : Option (Fin m) → ℝ |
          decide (u B < θ) = e ∧ ∀ j : Fin m, decide (u (some j) < θ) = b j} =
      ENNReal.ofReal (if e then θ else 1 - θ) *
        Measure.pi (condCoordMeasure B θ e) {b} := by
  haveI : IsProbabilityMeasure unifIcc := isProbabilityMeasure_unifIcc
  haveI : ∀ j : Fin m, IsProbabilityMeasure (condCoordMeasure B θ e j) :=
    isProbabilityMeasure_condCoord B hθ0 hθ1 e
  have hsing : ({b} : Set (Fin m → Bool)) = Set.univ.pi (fun j : Fin m => ({b j} : Set Bool)) := by
    ext b'; simp [funext_iff]
  rw [hsing, Measure.pi_pi]
  cases B with
  | none =>
    let A : Option (Fin m) → Set ℝ := fun k =>
      match k with
      | none => {y : ℝ | decide (y < θ) = e}
      | some j => {y : ℝ | decide (y < θ) = b j}
    have hset :
        {u : Option (Fin m) → ℝ |
          decide (u none < θ) = e ∧ ∀ j : Fin m, decide (u (some j) < θ) = b j} =
        Set.univ.pi A := by
      ext u
      simp only [Set.mem_setOf_eq, Set.mem_univ_pi]
      constructor
      · rintro ⟨h0, hs⟩ k
        cases k with
        | none => exact h0
        | some j => exact hs j
      · intro h
        exact ⟨h none, fun j => h (some j)⟩
    rw [hset, Measure.pi_pi, Fintype.prod_option]
    dsimp [A]
    rw [unifIcc_decide_lt hθ0 hθ1 e]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [unifIcc_decide_lt hθ0 hθ1 (b j)]
    simp [condCoordMeasure, bern_singleton]
  | some j₀ =>
    by_cases hbj : b j₀ = e
    · let A : Option (Fin m) → Set ℝ := fun k =>
        match k with
        | none => Set.univ
        | some j => {y : ℝ | decide (y < θ) = b j}
      have hset :
          {u : Option (Fin m) → ℝ |
            decide (u (some j₀) < θ) = e ∧ ∀ j : Fin m, decide (u (some j) < θ) = b j} =
          Set.univ.pi A := by
        ext u
        simp only [Set.mem_setOf_eq, Set.mem_univ_pi]
        constructor
        · rintro ⟨_, hs⟩ k
          cases k with
          | none => trivial
          | some j => exact hs j
        · intro h
          refine ⟨?_, fun j => h (some j)⟩
          have hj := h (some j₀)
          dsimp [A] at hj
          rwa [hbj] at hj
      rw [hset, Measure.pi_pi, Fintype.prod_option]
      dsimp [A]
      rw [measure_univ, one_mul]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j : Fin m => condCoordMeasure (some j₀) θ e j {b j}) (Finset.mem_univ j₀)]
      have hj0_rhs : condCoordMeasure (some j₀) θ e j₀ {b j₀} = 1 := by
        simp [condCoordMeasure, hbj]
      rw [hj0_rhs, one_mul, unifIcc_decide_lt hθ0 hθ1 (b j₀), hbj]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      rw [unifIcc_decide_lt hθ0 hθ1 (b j)]
      have hne' : (some j₀ : Option (Fin m)) ≠ some j := by simp [hne.symm]
      simp [condCoordMeasure, hne', bern_singleton]
    · have hset :
          {u : Option (Fin m) → ℝ |
            decide (u (some j₀) < θ) = e ∧ ∀ j : Fin m, decide (u (some j) < θ) = b j} = ∅ := by
        ext u
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        exact hbj ((h2 j₀).symm.trans h1)
      rw [hset, measure_empty]
      have hzero : ∏ j : Fin m, condCoordMeasure (some j₀) θ e j {b j} = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        simp [condCoordMeasure, Measure.dirac_apply' _ (measurableSet_singleton _),
          Ne.symm hbj]
      rw [hzero, mul_zero]

private lemma measurableSet_decide_lt_eq {α : Type*} [MeasurableSpace α]
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) (r : Bool) :
    MeasurableSet {a : α | decide (f a < g a) = r} := by
  cases r
  · have : {a : α | decide (f a < g a) = false} = {a : α | f a < g a}ᶜ := by
      ext a; simp
    rw [this]
    exact (measurableSet_lt hf hg).compl
  · have : {a : α | decide (f a < g a) = true} = {a : α | f a < g a} := by
      ext a; simp
    rw [this]
    exact measurableSet_lt hf hg

private lemma measurable_decide_lt {α : Type*} [MeasurableSpace α]
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a : α => decide (f a < g a)) := by
  have h : (fun a : α => decide (f a < g a)) =
      fun a => if f a < g a then true else false := by
    ext a; by_cases hp : f a < g a <;> simp [hp]
  rw [h]
  exact Measurable.ite (measurableSet_lt hf hg) measurable_const measurable_const

private lemma integral_pi_cond_eq {m : ℕ} (B : Option (Fin m)) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (e : Bool) (h : (Fin m → Bool) → ℝ) :
    ∫ u, (if decide (u B < θ) = e then h (fun j => decide (u (some j) < θ)) else 0)
        ∂(Measure.pi (fun _ : Option (Fin m) => unifIcc)) =
      (if e then θ else 1 - θ) * ∫ b, h b ∂(Measure.pi (condCoordMeasure B θ e)) := by
  haveI : IsProbabilityMeasure unifIcc := isProbabilityMeasure_unifIcc
  haveI : ∀ j : Fin m, IsProbabilityMeasure (condCoordMeasure B θ e j) :=
    isProbabilityMeasure_condCoord B hθ0 hθ1 e
  let Q : Measure (Option (Fin m) → ℝ) := Measure.pi (fun _ => unifIcc)
  let P : Measure (Fin m → Bool) := Measure.pi (condCoordMeasure B θ e)
  haveI : IsProbabilityMeasure Q := inferInstance
  haveI : IsProbabilityMeasure P := inferInstance
  let F : (Fin m → Bool) → Set (Option (Fin m) → ℝ) := fun b =>
    {u | decide (u B < θ) = e ∧ ∀ j : Fin m, decide (u (some j) < θ) = b j}
  have hF_meas : ∀ b, MeasurableSet (F b) := fun b => by
    have hFeq : F b = {u : Option (Fin m) → ℝ | decide (u B < θ) = e} ∩
        ⋂ j : Fin m, {u : Option (Fin m) → ℝ | decide (u (some j) < θ) = b j} := by
      ext u; simp [F]
    rw [hFeq]
    exact (measurableSet_decide_lt_eq (measurable_pi_apply B) measurable_const e).inter
      (MeasurableSet.iInter fun j =>
        measurableSet_decide_lt_eq (measurable_pi_apply (some j)) measurable_const (b j))
  have hfun :
      (fun u : Option (Fin m) → ℝ =>
        if decide (u B < θ) = e then h (fun j => decide (u (some j) < θ)) else 0) =
      fun u => ∑ b : Fin m → Bool, (F b).indicator (fun _ => h b) u := by
    ext u
    rw [Finset.sum_eq_single (fun j => decide (u (some j) < θ))]
    · by_cases he : decide (u B < θ) = e
      · have hm : u ∈ F (fun j => decide (u (some j) < θ)) := ⟨he, fun _ => rfl⟩
        rw [if_pos he, Set.indicator_of_mem hm]
      · have hm : u ∉ F (fun j => decide (u (some j) < θ)) := fun h' => he h'.1
        rw [if_neg he, Set.indicator_of_notMem hm]
    · intro b _ hb
      refine Set.indicator_of_notMem (fun hm => hb ?_) _
      ext j; exact (hm.2 j).symm
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  change ∫ u, _ ∂Q = (if e then θ else 1 - θ) * ∫ b, h b ∂P
  rw [hfun, integral_finset_sum]
  · have hpe : 0 ≤ (if e then θ else 1 - θ) := by
      cases e <;> simp [hθ0, sub_nonneg.mpr hθ1]
    have hhP : Integrable h P := Integrable.of_finite
    rw [integral_fintype h hhP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_indicator_const (h b) (hF_meas b)]
    simp only [smul_eq_mul, measureReal_def]
    rw [show Q (F b) = ENNReal.ofReal (if e then θ else 1 - θ) * P {b} from
      pi_decide_fiber_eq B hθ0 hθ1 e b]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpe, mul_assoc]
  · intro b _
    exact (integrable_const (h b)).indicator (hF_meas b)

private lemma measurable_keyClassOfKey : Measurable ClmB2PredecessorPaths.keyClassOfKey := by
  unfold ClmB2PredecessorPaths.keyClassOfKey
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const))

private lemma setIntegral_tail_le {m : ℕ} {Ω_aux : Type*} [MeasurableSpace Ω_aux]
    (P_aux : Measure Ω_aux) [IsProbabilityMeasure P_aux]
    (B : Option (Fin m)) (c : Fin 4) (e : Bool)
    (h : (Fin m → Bool) → ℝ) (bnd : ℝ → ℝ)
    (hbnd_cont : Continuous bnd)
    (hle : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ∫ b, h b ∂(Measure.pi (condCoordMeasure B θ e)) ≤ bnd θ) :
    let P_base : Measure (ℝ × (Option (Fin m) → ℝ) × Ω_aux) :=
      unifIcc.prod ((Measure.pi (fun _ : Option (Fin m) => unifIcc)).prod P_aux)
    let S : Set (ℝ × (Option (Fin m) → ℝ) × Ω_aux) :=
      {ω | ClmB2PredecessorPaths.keyClassOfKey ω.1 = c ∧ decide (ω.2.1 B < ω.1) = e}
    ∫ ω in S, h (fun j => decide (ω.2.1 (some j) < ω.1)) ∂P_base ≤
      ∫ ω in S, bnd ω.1 ∂P_base := by
  haveI : IsProbabilityMeasure unifIcc := isProbabilityMeasure_unifIcc
  intro P_base S
  let Q : Measure (Option (Fin m) → ℝ) := Measure.pi (fun _ => unifIcc)
  have hS_meas : MeasurableSet S :=
    ((measurable_keyClassOfKey.comp measurable_fst) (measurableSet_singleton c)).inter
      (measurableSet_decide_lt_eq
        ((measurable_pi_apply B).comp (measurable_fst.comp measurable_snd))
        measurable_fst e)
  have hind_meas : Measurable (fun ω : ℝ × (Option (Fin m) → ℝ) × Ω_aux =>
      fun j : Fin m => decide (ω.2.1 (some j) < ω.1)) :=
    measurable_pi_lambda _ fun j =>
      measurable_decide_lt
        ((measurable_pi_apply (some j)).comp (measurable_fst.comp measurable_snd))
        measurable_fst
  have hh_meas : Measurable (fun ω : ℝ × (Option (Fin m) → ℝ) × Ω_aux =>
      h (fun j => decide (ω.2.1 (some j) < ω.1))) :=
    (measurable_of_finite h).comp hind_meas
  let Ch : ℝ := ∑ b : Fin m → Bool, ‖h b‖
  have hh_bd : ∀ b : Fin m → Bool, ‖h b‖ ≤ Ch := fun b =>
    Finset.single_le_sum (fun b' _ => norm_nonneg (h b')) (Finset.mem_univ b)
  have hh_int : Integrable (fun ω : ℝ × (Option (Fin m) → ℝ) × Ω_aux =>
      h (fun j => decide (ω.2.1 (some j) < ω.1))) P_base :=
    Integrable.of_bound hh_meas.aestronglyMeasurable Ch
      (Filter.Eventually.of_forall fun ω => hh_bd _)
  obtain ⟨Cb, hCb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hbnd_cont.continuousOn (s := Set.Icc (0 : ℝ) 1))
  have hae_fst : ∀ᵐ ω ∂P_base, ω.1 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    have hset : {ω : ℝ × (Option (Fin m) → ℝ) × Ω_aux | ω.1 ∉ Set.Icc (0 : ℝ) 1} =
        (Set.Icc (0 : ℝ) 1)ᶜ ×ˢ Set.univ := by
      ext ω; simp
    rw [hset]
    change (unifIcc.prod (Q.prod P_aux)) ((Set.Icc (0 : ℝ) 1)ᶜ ×ˢ Set.univ) = 0
    rw [Measure.prod_prod, unifIcc, Measure.restrict_apply measurableSet_Icc.compl,
      Set.compl_inter_self, measure_empty, zero_mul]
  have hbnd_int : Integrable (fun ω : ℝ × (Option (Fin m) → ℝ) × Ω_aux => bnd ω.1) P_base :=
    Integrable.of_bound (hbnd_cont.measurable.comp measurable_fst).aestronglyMeasurable Cb
      (hae_fst.mono fun ω hω => hCb ω.1 hω)
  let F₁ : ℝ × (Option (Fin m) → ℝ) × Ω_aux → ℝ :=
    S.indicator (fun ω => h (fun j => decide (ω.2.1 (some j) < ω.1)))
  let F₂ : ℝ × (Option (Fin m) → ℝ) × Ω_aux → ℝ :=
    S.indicator (fun ω => bnd ω.1)
  have hF₁ : Integrable F₁ P_base := hh_int.indicator hS_meas
  have hF₂ : Integrable F₂ P_base := hbnd_int.indicator hS_meas
  rw [← integral_indicator hS_meas, ← integral_indicator hS_meas]
  change ∫ ω, F₁ ω ∂(unifIcc.prod (Q.prod P_aux)) ≤ ∫ ω, F₂ ω ∂(unifIcc.prod (Q.prod P_aux))
  rw [integral_prod F₁ hF₁, integral_prod F₂ hF₂]
  refine integral_mono_ae hF₁.integral_prod_left hF₂.integral_prod_left ?_
  have hae_θ : ∀ᵐ θ ∂unifIcc, θ ∈ Set.Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  refine hae_θ.mono fun θ hθ => ?_
  dsimp only
  change ∫ p : (Option (Fin m) → ℝ) × Ω_aux, F₁ (θ, p) ∂(Q.prod P_aux) ≤
    ∫ p : (Option (Fin m) → ℝ) × Ω_aux, F₂ (θ, p) ∂(Q.prod P_aux)
  have hdrop : ∀ φ : (Option (Fin m) → ℝ) → ℝ,
      Measurable φ → (∃ C, ∀ u, ‖φ u‖ ≤ C) →
      ∫ p : (Option (Fin m) → ℝ) × Ω_aux, φ p.1 ∂(Q.prod P_aux) = ∫ u, φ u ∂Q := by
    intro φ hφ ⟨C, hC⟩
    have hint : Integrable (fun p : (Option (Fin m) → ℝ) × Ω_aux => φ p.1) (Q.prod P_aux) :=
      Integrable.of_bound (hφ.comp measurable_fst).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun p => hC p.1)
    rw [integral_prod _ hint]
    simp [integral_const, measureReal_def, measure_univ]
  by_cases hc : ClmB2PredecessorPaths.keyClassOfKey θ = c
  · let φ₁ : (Option (Fin m) → ℝ) → ℝ := fun u =>
      if decide (u B < θ) = e then h (fun j => decide (u (some j) < θ)) else 0
    let φ₂ : (Option (Fin m) → ℝ) → ℝ := fun u =>
      if decide (u B < θ) = e then bnd θ else 0
    have hF₁_eq : (fun p : (Option (Fin m) → ℝ) × Ω_aux => F₁ (θ, p)) = fun p => φ₁ p.1 := by
      ext ⟨u, a⟩
      by_cases he : decide (u B < θ) = e <;> simp [F₁, S, φ₁, hc, he]
    have hF₂_eq : (fun p : (Option (Fin m) → ℝ) × Ω_aux => F₂ (θ, p)) = fun p => φ₂ p.1 := by
      ext ⟨u, a⟩
      by_cases he : decide (u B < θ) = e <;> simp [F₂, S, φ₂, hc, he]
    have hφ₁_meas : Measurable φ₁ := by
      dsimp only [φ₁]
      refine Measurable.ite
        (measurableSet_decide_lt_eq (measurable_pi_apply B) measurable_const e) ?_ measurable_const
      exact (measurable_of_finite h).comp (measurable_pi_lambda _ fun j =>
        measurable_decide_lt (measurable_pi_apply (some j)) measurable_const)
    have hφ₁_bd : ∃ C, ∀ u : Option (Fin m) → ℝ, ‖φ₁ u‖ ≤ C := by
      refine ⟨Ch, fun u => ?_⟩
      dsimp only [φ₁]
      split_ifs
      · exact hh_bd _
      · rw [norm_zero]
        exact (norm_nonneg (h (fun _ => false))).trans (hh_bd _)
    have hφ₂_meas : Measurable φ₂ :=
      Measurable.ite
        (measurableSet_decide_lt_eq (measurable_pi_apply B) measurable_const e)
        measurable_const measurable_const
    have hφ₂_bd : ∃ C, ∀ u : Option (Fin m) → ℝ, ‖φ₂ u‖ ≤ C := by
      refine ⟨‖bnd θ‖, fun u => ?_⟩
      dsimp only [φ₂]
      split_ifs <;> simp
    rw [hF₁_eq, hF₂_eq, hdrop φ₁ hφ₁_meas hφ₁_bd, hdrop φ₂ hφ₂_meas hφ₂_bd]
    dsimp only [φ₁, φ₂, Q]
    have hconst := integral_pi_cond_eq B hθ.1 hθ.2 e (fun _ => bnd θ)
    rw [integral_pi_cond_eq B hθ.1 hθ.2 e h, hconst]
    haveI : ∀ j : Fin m, IsProbabilityMeasure (condCoordMeasure B θ e j) :=
      isProbabilityMeasure_condCoord B hθ.1 hθ.2 e
    have hc_int : ∫ _ : Fin m → Bool, bnd θ ∂(Measure.pi (condCoordMeasure B θ e)) = bnd θ := by
      rw [integral_const, probReal_univ, one_smul]
    rw [hc_int]
    have hpe : 0 ≤ (if e then θ else 1 - θ) := by
      cases e <;> simp [hθ.1, sub_nonneg.mpr hθ.2]
    exact mul_le_mul_of_nonneg_left (hle θ hθ) hpe
  · have h1 : (fun p : (Option (Fin m) → ℝ) × Ω_aux => F₁ (θ, p)) = fun _ => 0 := by
      ext ⟨u, a⟩; simp [F₁, S, hc]
    have h2 : (fun p : (Option (Fin m) → ℝ) × Ω_aux => F₂ (θ, p)) = fun _ => 0 := by
      ext ⟨u, a⟩; simp [F₂, S, hc]
    exact le_of_eq (by rw [h1, h2])

/-! ### Section D: Shared parameter & Part (3)/(4) helpers -/

private lemma eta_mul_le_width {t t_hi η a_hat : ℝ}
    (ht : t ≤ t_hi) (ht_hi : t_hi < 1) (hη0 : 0 ≤ η) (ha0 : 0 ≤ a_hat)
    (hη_lt : 0 < η → η * t_hi < a_hat * (1 - t_hi)) :
    η * t ≤ a_hat * (1 - t) := by
  rcases eq_or_lt_of_le hη0 with rfl | hηpos
  · simp only [zero_mul]
    exact mul_nonneg ha0 (by linarith)
  · have h := hη_lt hηpos
    nlinarith

private lemma mesh_le_one_sub_iff {t : ℝ} {j : ℕ} (hj : j < meshN) :
    t * meshPoint j / (1 - meshPoint j) ≤ 1 - t ↔ t ≤ 1 - meshPoint j := by
  have h1 : 0 < 1 - meshPoint j := sub_pos.mpr (meshPoint_lt_one hj)
  rw [div_le_iff₀ h1]
  constructor <;> intro h <;> nlinarith

private lemma mesh_vs_const_mul_one_sub {t₀ t₁ a_hat c₀ : ℝ} {j : ℕ}
    (hdisj : Disjoint (Set.Ioo t₀ t₁) (tCuts a_hat))
    (hj0 : 0 < j) (hjN : j < meshN) (hc₀ : 0 ≤ c₀)
    (hcut : c₀ * (1 - meshPoint j) / (meshPoint j + c₀ * (1 - meshPoint j)) ∈ tCuts a_hat) :
    (∀ t ∈ Set.Icc t₀ t₁, t * meshPoint j / (1 - meshPoint j) ≤ c₀ * (1 - t)) ∨
      (∀ t ∈ Set.Icc t₀ t₁, c₀ * (1 - t) ≤ t * meshPoint j / (1 - meshPoint j)) := by
  set vj := meshPoint j
  have hvj0 : 0 < vj := meshPoint_pos hj0
  have hvj1 : 0 < 1 - vj := sub_pos.mpr (meshPoint_lt_one hjN)
  have hden : 0 < vj + c₀ * (1 - vj) := by nlinarith
  set c := c₀ * (1 - vj) / (vj + c₀ * (1 - vj))
  have hnot : c ∉ Set.Ioo t₀ t₁ := Set.disjoint_right.mp hdisj hcut
  have hside : c ≤ t₀ ∨ t₁ ≤ c := by
    by_contra h
    push_neg at h
    exact hnot h
  rcases hside with hc_le | hle_c
  · right
    intro t ht
    have hct : c ≤ t := hc_le.trans ht.1
    have hmul : c₀ * (1 - vj) ≤ t * (vj + c₀ * (1 - vj)) := (div_le_iff₀ hden).mp hct
    rw [le_div_iff₀ hvj1]
    nlinarith
  · left
    intro t ht
    have htc : t ≤ c := ht.2.trans hle_c
    have hmul : t * (vj + c₀ * (1 - vj)) ≤ c₀ * (1 - vj) := (le_div_iff₀ hden).mp htc
    rw [div_le_iff₀ hvj1]
    nlinarith

private lemma one_sub_meshPoint_mem_tCuts (a_hat : ℝ) {j : ℕ} (hj0 : 0 < j) (hjN : j < meshN) :
    1 - meshPoint j ∈ tCuts a_hat := by
  refine ⟨meshN - j, by omega, by omega, Or.inl ?_⟩
  exact one_sub_meshPoint hjN.le

private lemma jensen_gap_div_le_right_of_zero {t₁ : ℝ} (ht₁ : 0 < t₁) {Δ : ℝ → ℝ}
    (hΔ : ConvexOn ℝ (Set.Icc (0 : ℝ) t₁) Δ) (hΔ0 : Δ 0 = 0) :
    ∀ t ∈ Set.Ioc (0 : ℝ) t₁, Δ t / t ≤ Δ t₁ / t₁ := by
  intro t ht
  have hsec := hΔ.secant_mono
    (Set.left_mem_Icc.mpr ht₁.le) ⟨ht.1.le, ht.2⟩ (Set.right_mem_Icc.mpr ht₁.le)
    ht.1.ne' ht₁.ne' ht.2
  simpa [hΔ0] using hsec

private lemma jensen_gap_div_le_endpoints {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht_lt : t₀ < t₁) {Δ : ℝ → ℝ}
    (hΔ : ConvexOn ℝ (Set.Icc t₀ t₁) Δ) :
    ∀ t ∈ Set.Icc t₀ t₁, Δ t / t ≤ max (Δ t₀ / t₀) (Δ t₁ / t₁) := by
  intro t ht
  have ht_pos : 0 < t := ht₀.trans_le ht.1
  let lam := (t - t₀) / (t₁ - t₀)
  have hden : 0 < t₁ - t₀ := sub_pos.mpr ht_lt
  have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr ht.1) hden.le
  have h1lam0 : 0 ≤ 1 - lam := sub_nonneg.mpr ((div_le_one hden).mpr (by linarith [ht.2]))
  have hcomb : (1 - lam) * t₀ + lam * t₁ = t := by
    dsimp [lam]; field_simp [hden.ne']; ring
  have hle := hΔ.2 (Set.left_mem_Icc.mpr ht_lt.le) (Set.right_mem_Icc.mpr ht_lt.le)
    h1lam0 hlam0 (by ring)
  simp only [smul_eq_mul] at hle
  rw [hcomb] at hle
  set K := max (Δ t₀ / t₀) (Δ t₁ / t₁)
  have hK0 : Δ t₀ ≤ K * t₀ := (div_le_iff₀ ht₀).mp (le_max_left _ _)
  have hK1 : Δ t₁ ≤ K * t₁ := (div_le_iff₀ (ht₀.trans ht_lt)).mp (le_max_right _ _)
  have hΔt : Δ t ≤ K * t := by
    calc Δ t ≤ (1 - lam) * Δ t₀ + lam * Δ t₁ := hle
      _ ≤ (1 - lam) * (K * t₀) + lam * (K * t₁) := by gcongr
      _ = K * ((1 - lam) * t₀ + lam * t₁) := by ring
      _ = K * t := by rw [hcomb]
  exact (div_le_iff₀ ht_pos).mpr hΔt

private lemma linear_fractional_mono_or_anti (α β t₀ t₁ : ℝ) (ht₁ : t₁ < 1) :
    MonotoneOn (fun t => (α * t + β) / (1 - t)) (Set.Icc t₀ t₁) ∨
      AntitoneOn (fun t => (α * t + β) / (1 - t)) (Set.Icc t₀ t₁) := by
  have heq : ∀ t : ℝ, t < 1 → (α * t + β) / (1 - t) = -α + (α + β) / (1 - t) := by
    intro t ht
    field_simp [(sub_pos.mpr ht).ne']
    ring
  rcases le_total 0 (α + β) with h | h
  · left
    intro a ha b hb hab
    have hb1 : 0 < 1 - b := sub_pos.mpr (hb.2.trans_lt ht₁)
    dsimp only
    rw [heq a (ha.2.trans_lt ht₁), heq b (hb.2.trans_lt ht₁)]
    linarith [div_le_div_of_nonneg_left h hb1 (sub_le_sub_left hab 1)]
  · right
    intro a ha b hb hab
    have hb1 : 0 < 1 - b := sub_pos.mpr (hb.2.trans_lt ht₁)
    dsimp only
    rw [heq a (ha.2.trans_lt ht₁), heq b (hb.2.trans_lt ht₁)]
    have hdiv := div_le_div_of_nonneg_left (neg_nonneg.mpr h) hb1 (sub_le_sub_left hab 1)
    rw [neg_div, neg_div] at hdiv
    linarith

private lemma outward_round_right_le_grid {hi c₀ : ℝ}
    (hgrid : ∃ n : ℤ, c₀ = (n : ℝ) / (10 : ℝ) ^ 10) (hhi : hi ≤ c₀) :
    roundOutwardRight hi ≤ c₀ := by
  rcases hgrid with ⟨n, rfl⟩
  have hU : (0 : ℝ) < (10 : ℝ) ^ 10 := by positivity
  unfold roundOutwardRight
  rw [div_le_div_iff_of_pos_right hU, Int.cast_le, Int.ceil_le]
  exact (le_div_iff₀ hU).mp hhi

private lemma grid_le_outward_round_left {lo c₀ : ℝ}
    (hgrid : ∃ n : ℤ, c₀ = (n : ℝ) / (10 : ℝ) ^ 10) (hlo : c₀ ≤ lo) :
    c₀ ≤ roundOutwardLeft lo := by
  rcases hgrid with ⟨n, rfl⟩
  have hU : (0 : ℝ) < (10 : ℝ) ^ 10 := by positivity
  unfold roundOutwardLeft
  rw [div_le_div_iff_of_pos_right hU, Int.cast_le, Int.le_floor]
  exact (div_le_iff₀ hU).mp hlo

private lemma pathFn_affine (η a_hat : ℝ) (pk : PathKind) :
    ∃ a b : ℝ, ∀ t : ℝ, pathFn η a_hat pk t = a * t + b := by
  cases pk with
  | zero => exact ⟨0, 0, fun t => by simp [pathFn]⟩
  | whole => exact ⟨-1, 1, fun t => by simp [pathFn]; ring⟩
  | eta => exact ⟨η, 0, fun t => by simp [pathFn]⟩
  | width => exact ⟨-a_hat, a_hat, fun t => by simp [pathFn]; ring⟩
  | oneSubWidth => exact ⟨-(1 - a_hat), 1 - a_hat, fun t => by simp [pathFn]; ring⟩
  | mesh j =>
    exact ⟨meshPoint j / (1 - meshPoint j), 0, fun t => by simp [pathFn]; ring⟩


/-! ### Section E: Modular proofs of Parts (1)–(4) -/

private lemma integrable_score34 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    {κ η t : ℝ} (ht_pos : 0 < t) (hη0 : 0 ≤ η)
    {J : ℝ → ℝ} (hJ_cont : ContinuousOn J (Set.Icc (0 : ℝ) 1))
    {x v : Ω → ℝ} (hx_meas : Measurable x) (hv_meas : Measurable v)
    (hx_bounds : ∀ ω, 0 ≤ x ω ∧ x ω ≤ 1 - t)
    (hv_mem : ∀ ω, v ω ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω => score34 κ η J t (x ω) (v ω)) P := by
  let Jc : ℝ → ℝ := fun u => J (max 0 (min 1 u))
  have hJc_cont : Continuous Jc :=
    hJ_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      (fun u => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
  have hJc_eq : ∀ u ∈ Set.Icc (0 : ℝ) 1, J u = Jc u := by
    intro u hu
    dsimp only [Jc]
    rw [min_eq_right hu.2, max_eq_right hu.1]
  obtain ⟨CJ, hCJ⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ_cont
  have hZ_meas : Measurable (fun ω => smoothedControl t (x ω) η (1 - v ω)) :=
    measurable_smoothedControl_comp t η hx_meas hv_meas
  have hs34_eq : (fun ω => score34 κ η J t (x ω) (v ω)) =
      fun ω => score34 κ η Jc t (x ω) (v ω) := by
    ext ω
    dsimp only [score34]
    have hxb := hx_bounds ω
    have hvω := hv_mem ω
    have hZb := smoothedControl_bounds ht_pos.le hxb.1 hη0
      ⟨sub_nonneg.mpr hvω.2, sub_le_self 1 hvω.1⟩
    rw [hJc_eq (v ω) hvω,
      unmarkedPosteriorOp_congr_Icc hJc_eq ht_pos.le hxb.1 hxb.2 hvω hZb.1 hZb.2]
  have hs34_meas : Measurable (fun ω => score34 κ η J t (x ω) (v ω)) := by
    rw [hs34_eq]
    let δ : Ω → ℝ := fun ω => smoothedControl t (x ω) η (1 - v ω) - t * (1 - v ω)
    have hδ_meas : Measurable δ :=
      hZ_meas.sub (measurable_const.mul (measurable_const.sub hv_meas))
    have hJcm : Measurable Jc := hJc_cont.measurable
    have hx0_meas : MeasurableSet {ω : Ω | x ω = 0} := hx_meas (measurableSet_singleton 0)
    have hx1_meas : MeasurableSet {ω : Ω | x ω = 1} := hx_meas (measurableSet_singleton 1)
    have hop_meas : Measurable (fun ω =>
        unmarkedPosteriorOp Jc t (x ω) (smoothedControl t (x ω) η (1 - v ω)) (v ω)) := by
      unfold unmarkedPosteriorOp
      change Measurable (fun ω =>
        if x ω = 0 then Jc (v ω - δ ω)
        else if x ω = 1 then Jc (v ω + δ ω)
        else x ω * Jc (v ω + δ ω / x ω) + (1 - x ω) * Jc (v ω - δ ω / (1 - x ω)))
      refine Measurable.ite hx0_meas (hJcm.comp (hv_meas.sub hδ_meas)) ?_
      refine Measurable.ite hx1_meas (hJcm.comp (hv_meas.add hδ_meas)) ?_
      exact (hx_meas.mul (hJcm.comp (hv_meas.add (hδ_meas.div hx_meas)))).add
        ((measurable_const.sub hx_meas).mul
          (hJcm.comp (hv_meas.sub (hδ_meas.div (measurable_const.sub hx_meas)))))
    unfold score34
    dsimp only
    exact (measurable_const.mul (hJcm.comp hv_meas)).sub
      (measurable_const.mul ((hop_meas.sub (hJcm.comp hv_meas)).div_const t))
  refine Integrable.of_bound hs34_meas.aestronglyMeasurable
    (‖κ‖ * CJ + ‖1 - κ * t‖ * ((CJ + CJ) / t)) (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only [score34]
  have hxb := hx_bounds ω
  have hvω := hv_mem ω
  have hZb := smoothedControl_bounds ht_pos.le hxb.1 hη0
    ⟨sub_nonneg.mpr hvω.2, sub_le_self 1 hvω.1⟩
  have hop := norm_unmarkedPosteriorOp_le hCJ ht_pos.le hxb.1 hxb.2 hvω hZb.1 hZb.2
  have hJv := hCJ (v ω) hvω
  calc ‖κ * J (v ω) - (1 - κ * t) *
          ((unmarkedPosteriorOp J t (x ω) (smoothedControl t (x ω) η (1 - v ω)) (v ω) -
            J (v ω)) / t)‖
      ≤ ‖κ * J (v ω)‖ + ‖(1 - κ * t) *
          ((unmarkedPosteriorOp J t (x ω) (smoothedControl t (x ω) η (1 - v ω)) (v ω) -
            J (v ω)) / t)‖ := norm_sub_le _ _
    _ = ‖κ‖ * ‖J (v ω)‖ + ‖1 - κ * t‖ *
          (‖unmarkedPosteriorOp J t (x ω) (smoothedControl t (x ω) η (1 - v ω)) (v ω) -
            J (v ω)‖ / t) := by
        rw [norm_mul, norm_mul, norm_div, Real.norm_of_nonneg ht_pos.le]
    _ ≤ ‖κ‖ * CJ + ‖1 - κ * t‖ * ((CJ + CJ) / t) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hJv (norm_nonneg _))
          (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hop hJv)) ht_pos.le)
            (norm_nonneg _))

private lemma match_bit_eq {m : ℕ} (B : Option (Fin m)) (u : Option (Fin m) → ℝ) (θ : ℝ) :
    (match B with
      | some j => decide (u (some j) < θ)
      | none => decide (u none < θ)) = decide (u B < θ) := by
  cases B <;> rfl

private lemma part1
    (h_clm_b2_tail_bounds : S_clm_b2_tail_bounds)
    {t_lo t_hi η a_hat : ℝ} (κ : ℝ)
    (ht_hi_lt : t_hi < 1) (hη0 : 0 ≤ η) (ha0 : 0 ≤ a_hat) (ha_half : a_hat ≤ 1 / 2)
    (ha_upper : 0 < a_hat → a_hat ≤ 1 - ClmB2PredecessorPaths.M / (1 - t_hi))
    {t : ℝ} (ht_mem : t ∈ Set.Icc t_lo t_hi) (ht_pos : 0 < t)
    {m : ℕ} {d : Fin m → ℝ}
    (hd_nonneg : ∀ j : Fin m, 0 ≤ d j)
    (hd_le : ∀ j : Fin m, d j ≤ ClmB2PredecessorPaths.M)
    (hd_sum : ∑ j : Fin m, d j = 1 - t)
    (B : Option (Fin m))
    {J : ℝ → ℝ} (hJ_cont : ContinuousOn J (Set.Icc (0 : ℝ) 1))
    {Ω_aux : Type*} [MeasurableSpace Ω_aux]
    (P_aux : Measure Ω_aux) [IsProbabilityMeasure P_aux]
    {v : (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → ℝ}
    (hv_meas : Measurable v) (hv_mem : ∀ ω, v ω ∈ Set.Icc (0 : ℝ) 1) :
    let W : ℝ := 1 - t
    let d_B : ℝ := match B with | some j => d j | none => 0
    let μ : ℝ := d_B / W
    let P_base : Measure (ℝ × (Option (Fin m) → ℝ) × Ω_aux) :=
      (volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        ((Measure.pi (fun _ : Option (Fin m) =>
          volume.restrict (Set.Icc (0 : ℝ) 1))).prod P_aux)
    let x : (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → ℝ := fun ω =>
      ∑ j : Fin m, if ω.2.1 (some j) < ω.1 then d j else 0
    let z : (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → ℝ := fun ω => x ω / W
    let bit : (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → Bool := fun ω =>
      match B with
      | some j => decide (ω.2.1 (some j) < ω.1)
      | none => decide (ω.2.1 none < ω.1)
    let τ : (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → Fin 4 := fun ω =>
      ClmB2PredecessorPaths.keyClassOfKey ω.1
    let s34 := fun ω => score34 κ η J t (x ω) (v ω)
    (∀ (α β : Fin 4 → Bool → ℝ),
      (∀ c e, 0 ≤ α c e ∧ 0 ≤ β c e) →
      ∀ (c : Fin 4) (e : Bool),
        let P_ce := ProbabilityTheory.cond P_base {ω | τ ω = c ∧ bit ω = e}
        (∫ ω, (s34 ω + α c e * tailL a_hat (z ω) + β c e * tailD a_hat (z ω)) ∂P_ce) -
          (α c e * ∫ ω, tailBoundL a_hat μ ω.1 e ∂P_ce +
           β c e * ∫ ω, tailBoundD a_hat μ ω.1 e ∂P_ce) ≤
          ∫ ω, s34 ω ∂P_ce) ∧
    (∀ (q : ℝ) (hq : 0 ≤ q) (c_L c_D : Fin 4 → Bool → ℕ),
      let α : Fin 4 → Bool → ℝ := fun c e =>
        if a_hat = 0 then 0 else (c_L c e : ℝ) * (10 : ℝ)⁻¹ ^ 4 * min q (18 / 100)
      let β : Fin 4 → Bool → ℝ := fun c e =>
        if a_hat = 0 then 0 else (c_D c e : ℝ) * (10 : ℝ)⁻¹ ^ 4 * min q (18 / 100)
      (∀ c e, 0 ≤ α c e ∧ 0 ≤ β c e) ∧
      (a_hat = 0 → ∀ c e, α c e = 0 ∧ β c e = 0) ∧
      ∀ (c : Fin 4) (e : Bool),
        let P_ce := ProbabilityTheory.cond P_base {ω | τ ω = c ∧ bit ω = e}
        (∫ ω, (s34 ω + α c e * tailL a_hat (z ω) + β c e * tailD a_hat (z ω)) ∂P_ce) -
          (α c e * ∫ ω, tailBoundL a_hat μ ω.1 e ∂P_ce +
           β c e * ∫ ω, tailBoundD a_hat μ ω.1 e ∂P_ce) ≤
          ∫ ω, s34 ω ∂P_ce) := by
  intro W d_B μ P_base x z bit τ s34
  have ht_lt1 : t < 1 := ht_mem.2.trans_lt ht_hi_lt
  have hW_pos : 0 < W := sub_pos.mpr ht_lt1
  haveI : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_unifIcc
  haveI : IsProbabilityMeasure P_base := by
    dsimp only [P_base]; infer_instance
  have hx_bounds : ∀ ω, 0 ≤ x ω ∧ x ω ≤ 1 - t := by
    intro ω
    refine ⟨Finset.sum_nonneg fun j _ => ?_, ?_⟩
    · split_ifs
      · exact hd_nonneg j
      · exact le_rfl
    · calc x ω ≤ ∑ j : Fin m, d j := Finset.sum_le_sum fun j _ => by
            split_ifs
            · exact le_rfl
            · exact hd_nonneg j
        _ = 1 - t := hd_sum
  have hx_meas : Measurable x := by
    dsimp only [x]
    refine Finset.measurable_sum Finset.univ fun j _ => ?_
    exact Measurable.ite
      (measurableSet_lt
        ((measurable_pi_apply (some j)).comp (measurable_fst.comp measurable_snd))
        measurable_fst)
      measurable_const measurable_const
  have hz_meas : Measurable z := hx_meas.div_const W
  have hs34_int : Integrable s34 P_base :=
    integrable_score34 P_base ht_pos hη0 hJ_cont hx_meas hv_meas hx_bounds hv_mem
  have hL_int : Integrable (fun ω => tailL a_hat (z ω)) P_base := by
    have hm : Measurable (fun ω => tailL a_hat (z ω)) := by
      dsimp only [tailL]
      exact (measurable_const.sub hz_meas).max measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
    have hz0 : 0 ≤ z ω := div_nonneg (hx_bounds ω).1 hW_pos.le
    dsimp only [tailL]
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith only [hz0, ha_half]) zero_le_one
  have hD_int : Integrable (fun ω => tailD a_hat (z ω)) P_base := by
    have hm : Measurable (fun ω => tailD a_hat (z ω)) := by
      dsimp only [tailD]
      exact ((hz_meas.sub measurable_const).add measurable_const).max measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
    have hz1 : z ω ≤ 1 := (div_le_one hW_pos).mpr (hx_bounds ω).2
    dsimp only [tailD]
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith only [hz1, ha_half]) zero_le_one
  have hM_nonneg : 0 ≤ ClmB2PredecessorPaths.M := by norm_num [ClmB2PredecessorPaths.M]
  have ha_pos_t : 0 < a_hat → a_hat ≤ 1 - ClmB2PredecessorPaths.M / (1 - t) ∧ a_hat ≤ 1 / 2 := by
    intro ha_pos
    refine ⟨?_, ha_half⟩
    have h1 := ha_upper ha_pos
    have hdiv : ClmB2PredecessorPaths.M / (1 - t) ≤ ClmB2PredecessorPaths.M / (1 - t_hi) :=
      div_le_div_of_nonneg_left hM_nonneg (sub_pos.mpr ht_hi_lt) (sub_le_sub_left ht_mem.2 1)
    linarith only [h1, hdiv]
  have hmain : ∀ (α β : Fin 4 → Bool → ℝ),
      (∀ c e, 0 ≤ α c e ∧ 0 ≤ β c e) →
      ∀ (c : Fin 4) (e : Bool),
        let P_ce := ProbabilityTheory.cond P_base {ω | τ ω = c ∧ bit ω = e}
        (∫ ω, (s34 ω + α c e * tailL a_hat (z ω) + β c e * tailD a_hat (z ω)) ∂P_ce) -
          (α c e * ∫ ω, tailBoundL a_hat μ ω.1 e ∂P_ce +
           β c e * ∫ ω, tailBoundD a_hat μ ω.1 e ∂P_ce) ≤
          ∫ ω, s34 ω ∂P_ce := by
    intro α β hαβ c e P_ce
    let S : Set (ℝ × (Option (Fin m) → ℝ) × Ω_aux) := {ω | τ ω = c ∧ bit ω = e}
    have hPce_def : P_ce = ProbabilityTheory.cond P_base S := rfl
    have hS_eq : S =
        {ω | ClmB2PredecessorPaths.keyClassOfKey ω.1 = c ∧ decide (ω.2.1 B < ω.1) = e} := by
      ext ω
      have hb : bit ω = decide (ω.2.1 B < ω.1) := match_bit_eq B ω.2.1 ω.1
      simp only [S, τ, Set.mem_setOf_eq, hb]
    by_cases hS0 : P_base S = 0
    · have hP0 : P_ce = 0 := by
        rw [hPce_def, ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr hS0, smul_zero]
      simp [hP0]
    · have hinv_ne : (P_base S)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hS0
      have hint_cond : ∀ {f : ℝ × (Option (Fin m) → ℝ) × Ω_aux → ℝ},
          Integrable f P_base → Integrable f P_ce := fun hf => by
        rw [hPce_def, ProbabilityTheory.cond]
        exact hf.restrict.smul_measure hinv_ne
      have hs34_c := hint_cond hs34_int
      have hL_c := hint_cond hL_int
      have hD_c := hint_cond hD_int
      have hαL_c : Integrable (fun ω => α c e * tailL a_hat (z ω)) P_ce :=
        hL_c.const_mul (α c e)
      have hβD_c : Integrable (fun ω => β c e * tailD a_hat (z ω)) P_ce :=
        hD_c.const_mul (β c e)
      have hs34L_c : Integrable (fun ω => s34 ω + α c e * tailL a_hat (z ω)) P_ce :=
        hs34_c.add hαL_c
      rw [integral_add hs34L_c hβD_c, integral_add hs34_c hαL_c,
        integral_const_mul (α c e), integral_const_mul (β c e)]
      have hz_of_bool : ∀ ω : ℝ × (Option (Fin m) → ℝ) × Ω_aux,
          z ω = (∑ j : Fin m, if decide (ω.2.1 (some j) < ω.1) then d j else 0) / W := by
        intro ω
        dsimp only [z, x]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : ω.2.1 (some j) < ω.1 <;> simp [hj]
      have hL_set : ∫ ω in S, tailL a_hat (z ω) ∂P_base ≤
          ∫ ω in S, tailBoundL a_hat μ ω.1 e ∂P_base := by
        have hle := setIntegral_tail_le P_aux B c e
          (fun b => tailL a_hat ((∑ j : Fin m, if b j then d j else 0) / W))
          (fun θ => tailBoundL a_hat μ θ e)
          (by
            unfold tailBoundL
            try dsimp only
            exact (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).add
              (continuous_const.mul (continuous_const.sub continuous_id)))
          (fun θ hθ => by
            have htb := (h_clm_b2_tail_bounds ClmB2PredecessorPaths.M t a_hat m d B θ e
              ht_pos.le ht_lt1 hd_nonneg hd_le hd_sum ha0 ha_pos_t hθ.1 hθ.2).2.1
            try dsimp only at htb
            refine le_trans (le_of_eq ?_) (htb.trans_eq ?_)
            · rfl
            · try dsimp only [tailBoundL, μ, d_B, W]
              have heb : ∀ b : Bool, (1 : ℝ) - (if b then 1 else 0) = if b then 0 else 1 :=
                fun b => by cases b <;> norm_num
              rw [heb e]
              rfl)
        try dsimp only [unifIcc] at hle
        rw [hS_eq]
        have hfun : (fun ω : ℝ × (Option (Fin m) → ℝ) × Ω_aux => tailL a_hat (z ω)) =
            fun ω => tailL a_hat
              ((∑ j : Fin m, if decide (ω.2.1 (some j) < ω.1) then d j else 0) / W) := by
          ext ω; rw [hz_of_bool]
        rw [hfun]
        try dsimp only [P_base]
        exact hle
      have hD_set : ∫ ω in S, tailD a_hat (z ω) ∂P_base ≤
          ∫ ω in S, tailBoundD a_hat μ ω.1 e ∂P_base := by
        have hle := setIntegral_tail_le P_aux B c e
          (fun b => tailD a_hat ((∑ j : Fin m, if b j then d j else 0) / W))
          (fun θ => tailBoundD a_hat μ θ e)
          (by
            unfold tailBoundD
            try dsimp only
            exact (continuous_const.mul (continuous_id.pow 2)).add
              (continuous_const.mul continuous_id))
          (fun θ hθ => by
            have htb := (h_clm_b2_tail_bounds ClmB2PredecessorPaths.M t a_hat m d B θ e
              ht_pos.le ht_lt1 hd_nonneg hd_le hd_sum ha0 ha_pos_t hθ.1 hθ.2).2.2
            try dsimp only at htb
            refine le_trans (le_of_eq ?_) (htb.trans_eq ?_)
            · rfl
            · rfl)
        try dsimp only [unifIcc] at hle
        rw [hS_eq]
        have hfun : (fun ω : ℝ × (Option (Fin m) → ℝ) × Ω_aux => tailD a_hat (z ω)) =
            fun ω => tailD a_hat
              ((∑ j : Fin m, if decide (ω.2.1 (some j) < ω.1) then d j else 0) / W) := by
          ext ω; rw [hz_of_bool]
        rw [hfun]
        try dsimp only [P_base]
        exact hle
      have hL_cond : ∫ ω, tailL a_hat (z ω) ∂P_ce ≤
          ∫ ω, tailBoundL a_hat μ ω.1 e ∂P_ce := by
        rw [hPce_def, ProbabilityTheory.cond, integral_smul_measure, integral_smul_measure,
          smul_eq_mul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left hL_set ENNReal.toReal_nonneg
      have hD_cond : ∫ ω, tailD a_hat (z ω) ∂P_ce ≤
          ∫ ω, tailBoundD a_hat μ ω.1 e ∂P_ce := by
        rw [hPce_def, ProbabilityTheory.cond, integral_smul_measure, integral_smul_measure,
          smul_eq_mul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left hD_set ENNReal.toReal_nonneg
      have ⟨hα0, hβ0⟩ := hαβ c e
      have h1 := mul_le_mul_of_nonneg_left hL_cond hα0
      have h2 := mul_le_mul_of_nonneg_left hD_cond hβ0
      linarith only [h1, h2]
  refine ⟨hmain, fun q hq c_L c_D => ?_⟩
  intro α β
  have hnn : ∀ c e, 0 ≤ α c e ∧ 0 ≤ β c e := by
    intro c e
    have hmin : 0 ≤ min q (18 / 100 : ℝ) := le_min hq (by norm_num)
    have h10 : (0 : ℝ) ≤ (10 : ℝ)⁻¹ ^ 4 := by positivity
    dsimp only [α, β]
    split_ifs
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h10) hmin,
             mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h10) hmin⟩
  exact ⟨hnn, fun ha0' c e => by dsimp only [α, β]; simp [ha0'], hmain α β hnn⟩

private lemma part2
    {t_lo t_hi κ η a_hat : ℝ}
    (ht_hi_lt : t_hi < 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hη0 : 0 ≤ η) (ha0 : 0 ≤ a_hat) (ha_half : a_hat ≤ 1 / 2)
    (hη_lt : 0 < η → η * t_hi < a_hat * (1 - t_hi)) :
    ∀ (t : ℝ), t ∈ Set.Icc t_lo t_hi → 0 < t →
      let W : ℝ := 1 - t
      let pos := candPos t η a_hat
      (∀ x ∈ pos, x ∈ Set.Icc (0 : ℝ) W) ∧
      (∀ x_a x_b : ℝ, x_a ∈ pos → x_b ∈ pos → x_a < x_b →
        (∀ p ∈ pos, p ≤ x_a ∨ x_b ≤ p) →
        (∀ v ∈ Set.Icc (0 : ℝ) 1,
          ∃ c₀ c₁ : ℝ, ∀ x ∈ Set.Icc x_a x_b,
            smoothedControl t x η (1 - v) = c₀ * x + c₁) ∧
        (∃ aL bL : ℝ, ∀ x ∈ Set.Icc x_a x_b,
          tailL a_hat (x / W) = aL * x + bL) ∧
        (∃ aD bD : ℝ, ∀ x ∈ Set.Icc x_a x_b,
          tailD a_hat (x / W) = aD * x + bD) ∧
        (∀ (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1)
          (J : ℝ → ℝ) (hJ : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) J)
          (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β),
          ConcaveOn ℝ (Set.Icc x_a x_b) (fun x =>
            score34 κ η J t x v +
              α * tailL a_hat (x / W) +
              β * tailD a_hat (x / W)))) ∧
      (∀ x ∈ pos, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        smoothedControl t x η r = basicControl t x r) := by
  intro t ht_mem ht_pos W pos
  have ht_lt1 : t < 1 := ht_mem.2.trans_lt ht_hi_lt
  have hW_pos : 0 < W := sub_pos.mpr ht_lt1
  have hηt_le_aW : η * t ≤ a_hat * W :=
    eta_mul_le_width ht_mem.2 ht_hi_lt hη0 ha0 hη_lt
  have haW_le_1aW : a_hat * W ≤ (1 - a_hat) * W := by nlinarith only [ha_half, hW_pos]
  have h1aW_le_W : (1 - a_hat) * W ≤ W := by nlinarith only [ha0, hW_pos]
  have hηt_nn : 0 ≤ η * t := mul_nonneg hη0 ht_pos.le
  have hpos_mem : ∀ x ∈ pos, x ∈ Set.Icc (0 : ℝ) W := by
    intro x hx
    rcases hx with hx | ⟨j, _, _, _, hgt, hle⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact ⟨le_rfl, hW_pos.le⟩
      · exact ⟨hW_pos.le, le_rfl⟩
      · exact ⟨hηt_nn, hηt_le_aW.trans (haW_le_1aW.trans h1aW_le_W)⟩
      · exact ⟨hηt_nn.trans hηt_le_aW, haW_le_1aW.trans h1aW_le_W⟩
      · exact ⟨hηt_nn.trans (hηt_le_aW.trans haW_le_1aW), h1aW_le_W⟩
    · exact ⟨hηt_nn.trans hgt.le, hle⟩
  have hpos_zero_or_ge : ∀ x ∈ pos, x = 0 ∨ η * t ≤ x := by
    intro x hx
    rcases hx with hx | ⟨j, _, _, _, hgt, _⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (hηt_le_aW.trans (haW_le_1aW.trans h1aW_le_W))
      · exact Or.inr le_rfl
      · exact Or.inr hηt_le_aW
      · exact Or.inr (hηt_le_aW.trans haW_le_1aW)
    · exact Or.inr hgt.le
  refine ⟨hpos_mem, ?_, ?_⟩
  · intro x_a x_b hxa hxb hxab hgap
    have hxa0 : 0 ≤ x_a := (hpos_mem x_a hxa).1
    have hxbW : x_b ≤ W := (hpos_mem x_b hxb).2
    have hZ_aff : ∀ v ∈ Set.Icc (0 : ℝ) 1,
        ∃ c₀ c₁ : ℝ, ∀ x ∈ Set.Icc x_a x_b,
          smoothedControl t x η (1 - v) = c₀ * x + c₁ := by
      intro v _hv
      unfold smoothedControl meshInterp
      dsimp only
      refine exists_affine_sum (Finset.range (meshN + 1)) (Set.Icc x_a x_b)
        (fun k x => smoothedControlBreakpoint t x η (1 - meshPoint k))
        (fun k => max 0 (1 - |(meshN : ℝ) * (1 - v) - (k : ℝ)|)) fun k hk => ?_
      dsimp only
      have hkN : k ≤ meshN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      set j : ℕ := meshN - k
      have hu_eq : 1 - meshPoint k = meshPoint j := one_sub_meshPoint hkN
      rw [hu_eq]
      by_cases hj0 : j = 0
      · rw [hj0, meshPoint_zero]
        refine ⟨0, t, fun x hx => ?_⟩
        have hx0 : 0 ≤ x := hxa0.trans hx.1
        simp only [smoothedControlBreakpoint, sub_zero, mul_one, mul_zero,
          zero_div, zero_mul, zero_add]
        split_ifs
        · rw [min_eq_left hx0, add_zero]
        · rw [min_eq_right hx0, min_self, add_zero]
      · by_cases hjN : j = meshN
        · rw [hjN, meshPoint_meshN]
          refine ⟨0, 0, fun x hx => ?_⟩
          have hx0 : 0 ≤ x := hxa0.trans hx.1
          simp only [smoothedControlBreakpoint, sub_self, mul_zero, mul_one, zero_add, zero_mul]
          split_ifs
          · exact min_eq_right ht_pos.le
          · rw [min_eq_left (div_nonneg hx0 hη0), min_eq_right ht_pos.le]
        · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
          have hj_lt : j < meshN := lt_of_le_of_ne (Nat.sub_le _ _) hjN
          set u := meshPoint j
          have hu0 : 0 < u := meshPoint_pos hj_pos
          have hu1 : 0 < 1 - u := sub_pos.mpr (meshPoint_lt_one hj_lt)
          have hη_in : η * t ∈ pos := Or.inl (by simp)
          rcases hgap (η * t) hη_in with hη_le | hle_η
          · set pj := t * u / (1 - u)
            have hside : pj ≤ x_a ∨ x_b ≤ pj := by
              by_cases h1 : pj ≤ η * t
              · exact Or.inl (h1.trans hη_le)
              · by_cases h2 : pj ≤ W
                · exact hgap pj (Or.inr ⟨j, hj_pos, hj_lt, rfl, lt_of_not_ge h1, h2⟩)
                · exact Or.inr (hxbW.trans (lt_of_not_ge h2).le)
            rcases hside with hpj_le | hle_pj
            · refine ⟨0, t, fun x hx => ?_⟩
              rw [smoothedControlBreakpoint_eq_basic_of_zero_or_ge ht_pos.le hη0 hu0.le
                (Or.inr (hη_le.trans hx.1))]
              unfold smoothedControlBreakpoint
              have htu : t * u ≤ x * (1 - u) := (div_le_iff₀ hu1).mp (hpj_le.trans hx.1)
              rw [if_pos rfl, min_eq_left htu]; ring
            · refine ⟨1 - u, t * (1 - u), fun x hx => ?_⟩
              rw [smoothedControlBreakpoint_eq_basic_of_zero_or_ge ht_pos.le hη0 hu0.le
                (Or.inr (hη_le.trans hx.1))]
              unfold smoothedControlBreakpoint
              have hxu : x * (1 - u) ≤ t * u := (le_div_iff₀ hu1).mp (hx.2.trans hle_pj)
              rw [if_pos rfl, min_eq_right hxu]; ring
          · have hηt_pos : 0 < η * t := lt_of_le_of_lt hxa0 (hxab.trans_le hle_η)
            have hη_pos : 0 < η := pos_of_mul_pos_left hηt_pos ht_pos.le
            refine ⟨min (1 - u) (u / η), t * (1 - u), fun x hx => ?_⟩
            have hx0 : 0 ≤ x := hxa0.trans hx.1
            have hxη : x ≤ η * t := hx.2.trans hle_η
            unfold smoothedControlBreakpoint
            rw [if_neg hη_pos.ne']
            have hxd : x * u / η ≤ t * u := by
              rw [div_le_iff₀ hη_pos]
              calc x * u ≤ (η * t) * u := mul_le_mul_of_nonneg_right hxη hu0.le
                _ = t * u * η := by ring
            have hm1 : min (x * (1 - u)) (x * u / η) ≤ t * u :=
              (min_le_right _ _).trans hxd
            rw [min_eq_right hm1, mul_div_assoc, ← mul_min_of_nonneg _ _ hx0]
            ring
    have hL_aff : ∃ aL bL : ℝ, ∀ x ∈ Set.Icc x_a x_b,
        tailL a_hat (x / W) = aL * x + bL := by
      have hmem : a_hat * W ∈ pos := Or.inl (by simp [W])
      rcases hgap (a_hat * W) hmem with hle | hge
      · refine ⟨0, 0, fun x hx => ?_⟩
        have : a_hat ≤ x / W := (le_div_iff₀ hW_pos).mpr (hle.trans hx.1)
        rw [tailL, max_eq_right (sub_nonpos.mpr this)]; ring
      · refine ⟨-(1 / W), a_hat, fun x hx => ?_⟩
        have : x / W ≤ a_hat := (div_le_iff₀ hW_pos).mpr (hx.2.trans hge)
        rw [tailL, max_eq_left (sub_nonneg.mpr this)]; ring
    have hD_aff : ∃ aD bD : ℝ, ∀ x ∈ Set.Icc x_a x_b,
        tailD a_hat (x / W) = aD * x + bD := by
      have hmem : (1 - a_hat) * W ∈ pos := Or.inl (by simp [W])
      rcases hgap ((1 - a_hat) * W) hmem with hle | hge
      · refine ⟨1 / W, a_hat - 1, fun x hx => ?_⟩
        have : 1 - a_hat ≤ x / W := (le_div_iff₀ hW_pos).mpr (hle.trans hx.1)
        rw [tailD, max_eq_left (by linarith only [this])]; ring
      · refine ⟨0, 0, fun x hx => ?_⟩
        have : x / W ≤ 1 - a_hat := (div_le_iff₀ hW_pos).mpr (hx.2.trans hge)
        rw [tailD, max_eq_right (by linarith only [this])]; ring
    refine ⟨hZ_aff, hL_aff, hD_aff, fun v hv J hJ α β _hα _hβ => ?_⟩
    obtain ⟨c₀, c₁, hc⟩ := hZ_aff v hv
    obtain ⟨aL, bL, hL⟩ := hL_aff
    obtain ⟨aD, bD, hD⟩ := hD_aff
    have hop_conv := unmarkedPosteriorOp_convexOn_affine hJ hv 0 t 1 0 c₀ c₁
      (a := x_a) (b := x_b)
      (fun x _ => by simp [ht_pos.le])
      (fun x hx => by
        simp only [one_mul, add_zero, zero_mul, zero_add]
        exact ⟨hxa0.trans hx.1, hx.2.trans hxbW⟩)
      (fun x hx => by
        simp only [zero_mul, zero_add, one_mul, add_zero]
        rw [← hc x hx]
        exact smoothedControl_bounds ht_pos.le (hxa0.trans hx.1) hη0
          ⟨sub_nonneg.mpr hv.2, sub_le_self 1 hv.1⟩)
    have hcg : 0 ≤ (1 - κ * t) / t :=
      div_nonneg (by nlinarith only [hκ0, hκ1, ht_pos, ht_lt1]) ht_pos.le
    have haff := affine1_concaveOn (α * aL + β * aD)
      (κ * J v + (1 - κ * t) / t * J v + α * bL + β * bD) (convex_Icc x_a x_b)
    refine (haff.sub (hop_conv.smul hcg)).congr fun x hx => ?_
    simp only [Pi.sub_apply, smul_eq_mul, zero_mul, zero_add, one_mul, add_zero]
    rw [score34]
    rw [hc x hx, hL x hx, hD x hx]
    field_simp [ht_pos.ne'] <;> ring
  · intro x hx r _hr
    exact smoothedControl_eq_basic_of_zero_or_ge ht_pos.le hη0 (hpos_zero_or_ge x hx)

private lemma part3
    {t_lo t_hi η a_hat : ℝ}
    (ht_lo : 0 ≤ t_lo) (ht_hi_lt : t_hi < 1)
    (hη0 : 0 ≤ η) (ha0 : 0 ≤ a_hat) (ha_half : a_hat ≤ 1 / 2)
    (hη_lt : 0 < η → η * t_hi < a_hat * (1 - t_hi)) :
    ∀ (t₀ t₁ : ℝ), t_lo ≤ t₀ → t₀ < t₁ → t₁ ≤ t_hi →
      Disjoint (Set.Ioo t₀ t₁) (tCuts a_hat) →
      (∀ t ∈ Set.Ioc t₀ t₁, ∀ j : ℕ, 0 < j → j < meshN →
        ((η * t < t * meshPoint j / (1 - meshPoint j) ∧
            t * meshPoint j / (1 - meshPoint j) ≤ 1 - t) ↔
          (η * t₁ < t₁ * meshPoint j / (1 - meshPoint j) ∧
            t₁ * meshPoint j / (1 - meshPoint j) ≤ 1 - t₁))) ∧
      (∀ pk₁ pk₂ : PathKind,
        isActivePath t₁ η pk₁ →
        isActivePath t₁ η pk₂ →
        (∀ t ∈ Set.Icc t₀ t₁, pathFn η a_hat pk₁ t ≤ pathFn η a_hat pk₂ t) ∨
        (∀ t ∈ Set.Icc t₀ t₁, pathFn η a_hat pk₂ t ≤ pathFn η a_hat pk₁ t)) ∧
      (∀ pk : PathKind,
        isActivePath t₁ η pk →
        let p := pathFn η a_hat pk
        (∀ v ∈ Set.Icc (0 : ℝ) 1, ∃ a₀ b₀ : ℝ, ∀ t ∈ Set.Icc t₀ t₁,
          smoothedControl t (p t) η (1 - v) = a₀ * t + b₀) ∧
        ((∀ t ∈ Set.Icc t₀ t₁, p t / (1 - t) ≤ a_hat) ∨
          (∀ t ∈ Set.Icc t₀ t₁, a_hat ≤ p t / (1 - t))) ∧
        ((∀ t ∈ Set.Icc t₀ t₁, p t / (1 - t) ≤ 1 - a_hat) ∨
          (∀ t ∈ Set.Icc t₀ t₁, 1 - a_hat ≤ p t / (1 - t)))) := by
  intro t₀ t₁ ht₀_ge ht₀₁ ht₁_le hdisj
  have ht₀_nn : 0 ≤ t₀ := ht_lo.trans ht₀_ge
  have ht₁_pos : 0 < t₁ := lt_of_le_of_lt ht₀_nn ht₀₁
  have ht₁_lt1 : t₁ < 1 := ht₁_le.trans_lt ht_hi_lt
  have hchain : ∀ t ∈ Set.Icc t₀ t₁,
      0 ≤ η * t ∧ η * t ≤ a_hat * (1 - t) ∧
        a_hat * (1 - t) ≤ (1 - a_hat) * (1 - t) ∧ (1 - a_hat) * (1 - t) ≤ 1 - t := by
    intro t ht
    have ht0 : 0 ≤ t := ht₀_nn.trans ht.1
    have ht_hi' : t ≤ t_hi := ht.2.trans ht₁_le
    have h1t : 0 < 1 - t := sub_pos.mpr (ht_hi'.trans_lt ht_hi_lt)
    exact ⟨mul_nonneg hη0 ht0,
      eta_mul_le_width ht_hi' ht_hi_lt hη0 ha0 hη_lt,
      by nlinarith only [ha_half, h1t],
      by nlinarith only [ha0, h1t]⟩
  have hmesh_vs_a : ∀ j, 0 < j → j < meshN →
      (∀ t ∈ Set.Icc t₀ t₁, t * meshPoint j / (1 - meshPoint j) ≤ a_hat * (1 - t)) ∨
      (∀ t ∈ Set.Icc t₀ t₁, a_hat * (1 - t) ≤ t * meshPoint j / (1 - meshPoint j)) :=
    fun j hj0 hjN => mesh_vs_const_mul_one_sub hdisj hj0 hjN ha0
      ⟨j, hj0, hjN, Or.inr (Or.inl rfl)⟩
  have hmesh_vs_1a : ∀ j, 0 < j → j < meshN →
      (∀ t ∈ Set.Icc t₀ t₁, t * meshPoint j / (1 - meshPoint j) ≤ (1 - a_hat) * (1 - t)) ∨
      (∀ t ∈ Set.Icc t₀ t₁, (1 - a_hat) * (1 - t) ≤ t * meshPoint j / (1 - meshPoint j)) :=
    fun j hj0 hjN => mesh_vs_const_mul_one_sub hdisj hj0 hjN (by linarith only [ha_half])
      ⟨j, hj0, hjN, Or.inr (Or.inr rfl)⟩
  have hmesh_vs_1 : ∀ j, 0 < j → j < meshN →
      (∀ t ∈ Set.Icc t₀ t₁, t * meshPoint j / (1 - meshPoint j) ≤ 1 - t) ∨
      (∀ t ∈ Set.Icc t₀ t₁, 1 - t ≤ t * meshPoint j / (1 - meshPoint j)) := by
    intro j hj0 hjN
    have hcut : (1 : ℝ) * (1 - meshPoint j) / (meshPoint j + 1 * (1 - meshPoint j)) ∈
        tCuts a_hat := by
      rw [one_mul, add_sub_cancel, div_one]
      exact one_sub_meshPoint_mem_tCuts a_hat hj0 hjN
    simpa only [one_mul] using mesh_vs_const_mul_one_sub hdisj hj0 hjN zero_le_one hcut
  have h3a : ∀ t ∈ Set.Ioc t₀ t₁, ∀ j : ℕ, 0 < j → j < meshN →
      ((η * t < t * meshPoint j / (1 - meshPoint j) ∧
          t * meshPoint j / (1 - meshPoint j) ≤ 1 - t) ↔
        (η * t₁ < t₁ * meshPoint j / (1 - meshPoint j) ∧
          t₁ * meshPoint j / (1 - meshPoint j) ≤ 1 - t₁)) := by
    intro t ht j hj0 hjN
    have ht_pos : 0 < t := lt_of_le_of_lt ht₀_nn ht.1
    have h1 : η * t < t * meshPoint j / (1 - meshPoint j) ↔
        η * t₁ < t₁ * meshPoint j / (1 - meshPoint j) := by
      rw [mul_div_assoc, mul_div_assoc, mul_comm η t, mul_comm η t₁,
        mul_lt_mul_iff_right₀ ht_pos, mul_lt_mul_iff_right₀ ht₁_pos]
    have h2 : t * meshPoint j / (1 - meshPoint j) ≤ 1 - t ↔
        t₁ * meshPoint j / (1 - meshPoint j) ≤ 1 - t₁ := by
      rw [mesh_le_one_sub_iff hjN, mesh_le_one_sub_iff hjN]
      have hnot : 1 - meshPoint j ∉ Set.Ioo t₀ t₁ :=
        Set.disjoint_right.mp hdisj (one_sub_meshPoint_mem_tCuts a_hat hj0 hjN)
      have hside : 1 - meshPoint j ≤ t₀ ∨ t₁ ≤ 1 - meshPoint j := by
        by_contra h; push_neg at h; exact hnot h
      rcases hside with hle | hge
      · exact ⟨fun h => by linarith only [h, hle, ht.1],
               fun h => by linarith only [h, hle, ht₀₁]⟩
      · exact ⟨fun _ => hge, fun _ => ht.2.trans hge⟩
    exact and_congr h1 h2
  have hmesh_vs_any : ∀ j, 0 < j → j < meshN → ∀ pk : PathKind,
      (∀ t ∈ Set.Icc t₀ t₁,
        t * meshPoint j / (1 - meshPoint j) ≤ pathFn η a_hat pk t) ∨
      (∀ t ∈ Set.Icc t₀ t₁,
        pathFn η a_hat pk t ≤ t * meshPoint j / (1 - meshPoint j)) := by
    intro j hj0 hjN pk
    have hrj_nn : 0 ≤ meshPoint j / (1 - meshPoint j) :=
      div_nonneg (meshPoint_pos hj0).le (sub_pos.mpr (meshPoint_lt_one hjN)).le
    cases pk with
    | zero =>
      right; intro t ht
      simp only [pathFn, mul_div_assoc]
      exact mul_nonneg (ht₀_nn.trans ht.1) hrj_nn
    | whole => exact hmesh_vs_1 j hj0 hjN
    | eta =>
      rcases le_total (meshPoint j / (1 - meshPoint j)) η with h | h
      · left; intro t ht
        simp only [pathFn, mul_div_assoc]
        rw [mul_comm η t]
        exact mul_le_mul_of_nonneg_left h (ht₀_nn.trans ht.1)
      · right; intro t ht
        simp only [pathFn, mul_div_assoc]
        rw [mul_comm η t]
        exact mul_le_mul_of_nonneg_left h (ht₀_nn.trans ht.1)
    | width => exact hmesh_vs_a j hj0 hjN
    | oneSubWidth => exact hmesh_vs_1a j hj0 hjN
    | mesh i =>
      rcases le_total (meshPoint j / (1 - meshPoint j))
          (meshPoint i / (1 - meshPoint i)) with h | h
      · left; intro t ht
        simp only [pathFn, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left h (ht₀_nn.trans ht.1)
      · right; intro t ht
        simp only [pathFn, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left h (ht₀_nn.trans ht.1)
  have h3b : ∀ pk₁ pk₂ : PathKind,
      isActivePath t₁ η pk₁ → isActivePath t₁ η pk₂ →
      (∀ t ∈ Set.Icc t₀ t₁, pathFn η a_hat pk₁ t ≤ pathFn η a_hat pk₂ t) ∨
      (∀ t ∈ Set.Icc t₀ t₁, pathFn η a_hat pk₂ t ≤ pathFn η a_hat pk₁ t) := by
    intro pk₁ pk₂ h1 h2
    cases pk₁ with
    | mesh j => exact hmesh_vs_any j h1.1 h1.2.1 pk₂
    | zero =>
      cases pk₂ with
      | mesh j => exact (hmesh_vs_any j h2.1 h2.2.1 .zero).symm
      | _ =>
        left; intro t ht; rcases hchain t ht with ⟨c1, c2, c3, c4⟩
        simp only [pathFn]; linarith only [c1, c2, c3, c4]
    | eta =>
      cases pk₂ with
      | mesh j => exact (hmesh_vs_any j h2.1 h2.2.1 .eta).symm
      | zero =>
        right; intro t ht; rcases hchain t ht with ⟨c1, c2, c3, c4⟩
        simp only [pathFn]; linarith only [c1, c2, c3, c4]
      | _ =>
        left; intro t ht; rcases hchain t ht with ⟨c1, c2, c3, c4⟩
        simp only [pathFn]; linarith only [c1, c2, c3, c4]
    | width =>
      cases pk₂ with
      | mesh j => exact (hmesh_vs_any j h2.1 h2.2.1 .width).symm
      | zero | eta =>
        right; intro t ht; rcases hchain t ht with ⟨c1, c2, c3, c4⟩
        simp only [pathFn]; linarith only [c1, c2, c3, c4]
      | _ =>
        left; intro t ht; rcases hchain t ht with ⟨c1, c2, c3, c4⟩
        simp only [pathFn]; linarith only [c1, c2, c3, c4]
    | oneSubWidth =>
      cases pk₂ with
      | mesh j => exact (hmesh_vs_any j h2.1 h2.2.1 .oneSubWidth).symm
      | oneSubWidth | whole =>
        left; intro t ht; rcases hchain t ht with ⟨c1, c2, c3, c4⟩
        simp only [pathFn]; linarith only [c1, c2, c3, c4]
      | _ =>
        right; intro t ht; rcases hchain t ht with ⟨c1, c2, c3, c4⟩
        simp only [pathFn]; linarith only [c1, c2, c3, c4]
    | whole =>
      cases pk₂ with
      | mesh j => exact (hmesh_vs_any j h2.1 h2.2.1 .whole).symm
      | _ =>
        right; intro t ht; rcases hchain t ht with ⟨c1, c2, c3, c4⟩
        simp only [pathFn]; linarith only [c1, c2, c3, c4]
  refine ⟨h3a, h3b, fun pk hpk => ?_⟩
  intro p
  have hp_zge : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ p t ∧ (p t = 0 ∨ η * t ≤ p t) := by
    intro t ht
    rcases hchain t ht with ⟨c1, c2, c3, c4⟩
    dsimp only [p]
    cases pk with
    | zero => exact ⟨le_rfl, Or.inl rfl⟩
    | eta => exact ⟨c1, Or.inr le_rfl⟩
    | width => exact ⟨c1.trans c2, Or.inr c2⟩
    | oneSubWidth => exact ⟨c1.trans (c2.trans c3), Or.inr (c2.trans c3)⟩
    | whole => exact ⟨c1.trans (c2.trans (c3.trans c4)), Or.inr (c2.trans (c3.trans c4))⟩
    | mesh j =>
      have hlt : η * t₁ < t₁ * (meshPoint j / (1 - meshPoint j)) := by
        simpa only [mul_div_assoc] using hpk.2.2.1
      have hηr : η < meshPoint j / (1 - meshPoint j) := by
        rw [mul_comm η t₁] at hlt
        exact (mul_lt_mul_iff_right₀ ht₁_pos).mp hlt
      have hge : η * t ≤ pathFn η a_hat (.mesh j) t := by
        simp only [pathFn, mul_div_assoc]
        rw [mul_comm η t]
        exact mul_le_mul_of_nonneg_left hηr.le (ht₀_nn.trans ht.1)
      exact ⟨c1.trans hge, Or.inr hge⟩
  obtain ⟨ap, bp, hap⟩ := pathFn_affine η a_hat pk
  refine ⟨?_, ?_, ?_⟩
  · intro v _hv
    unfold smoothedControl meshInterp
    dsimp only
    refine exists_affine_sum (Finset.range (meshN + 1)) (Set.Icc t₀ t₁)
      (fun k t => smoothedControlBreakpoint t (p t) η (1 - meshPoint k))
      (fun k => max 0 (1 - |(meshN : ℝ) * (1 - v) - (k : ℝ)|)) fun k hk => ?_
    dsimp only
    have hkN : k ≤ meshN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    set j : ℕ := meshN - k
    have hu_eq : 1 - meshPoint k = meshPoint j := one_sub_meshPoint hkN
    rw [hu_eq]
    by_cases hj0 : j = 0
    · rw [hj0, meshPoint_zero]
      refine ⟨1, 0, fun t ht => ?_⟩
      have ⟨hp0, hpz⟩ := hp_zge t ht
      rw [smoothedControlBreakpoint_eq_basic_of_zero_or_ge (ht₀_nn.trans ht.1) hη0 le_rfl hpz]
      rw [smoothedControlBreakpoint, if_pos rfl]
      simp only [sub_zero, mul_one, mul_zero, one_mul, add_zero]
      rw [min_eq_left hp0, add_zero]
    · by_cases hjN : j = meshN
      · rw [hjN, meshPoint_meshN]
        refine ⟨0, 0, fun t ht => ?_⟩
        have ht0 : 0 ≤ t := ht₀_nn.trans ht.1
        rw [smoothedControlBreakpoint_eq_basic_of_zero_or_ge ht0 hη0 zero_le_one (hp_zge t ht).2]
        rw [smoothedControlBreakpoint, if_pos rfl]
        simp only [sub_self, mul_zero, mul_one, zero_add, zero_mul]
        exact min_eq_right ht0
      · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
        have hj_lt : j < meshN := lt_of_le_of_ne (Nat.sub_le _ _) hjN
        set u := meshPoint j
        have hu0 : 0 < u := meshPoint_pos hj_pos
        have hu1 : 0 < 1 - u := sub_pos.mpr (meshPoint_lt_one hj_lt)
        rcases hmesh_vs_any j hj_pos hj_lt pk with hle | hge
        · refine ⟨1, 0, fun t ht => ?_⟩
          rw [smoothedControlBreakpoint_eq_basic_of_zero_or_ge
            (ht₀_nn.trans ht.1) hη0 hu0.le (hp_zge t ht).2]
          unfold smoothedControlBreakpoint
          have htu : t * u ≤ p t * (1 - u) := (div_le_iff₀ hu1).mp (hle t ht)
          rw [if_pos rfl, min_eq_left htu]
          ring
        · refine ⟨(1 - u) * (1 + ap), (1 - u) * bp, fun t ht => ?_⟩
          rw [smoothedControlBreakpoint_eq_basic_of_zero_or_ge
            (ht₀_nn.trans ht.1) hη0 hu0.le (hp_zge t ht).2]
          unfold smoothedControlBreakpoint
          have hpu : p t * (1 - u) ≤ t * u := (le_div_iff₀ hu1).mp (hge t ht)
          rw [if_pos rfl, min_eq_right hpu]
          dsimp only [p]
          rw [hap t]
          ring
  · rcases h3b pk .width hpk trivial with h | h
    · exact Or.inl fun t ht =>
        (div_le_iff₀ (sub_pos.mpr (ht.2.trans_lt ht₁_lt1))).mpr (h t ht)
    · exact Or.inr fun t ht =>
        (le_div_iff₀ (sub_pos.mpr (ht.2.trans_lt ht₁_lt1))).mpr (h t ht)
  · rcases h3b pk .oneSubWidth hpk trivial with h | h
    · exact Or.inl fun t ht =>
        (div_le_iff₀ (sub_pos.mpr (ht.2.trans_lt ht₁_lt1))).mpr (h t ht)
    · exact Or.inr fun t ht =>
        (le_div_iff₀ (sub_pos.mpr (ht.2.trans_lt ht₁_lt1))).mpr (h t ht)

private lemma part4
    {t_lo t_hi κ a_hat : ℝ}
    (ht_lo : 0 ≤ t_lo) (ht_hi_lt : t_hi < 1) (hκ0 : 0 ≤ κ)
    (ha_grid : ∃ n : ℤ, a_hat = (n : ℝ) / (10 : ℝ) ^ 10) :
    ∀ (t₀ t₁ : ℝ), t_lo ≤ t₀ → t₀ < t₁ → t₁ ≤ t_hi →
      ∀ (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1)
        (J : ℝ → ℝ) (hJ : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) J)
        (x Z : ℝ → ℝ)
        (hx_aff : ∃ aₓ bₓ : ℝ, ∀ t ∈ Set.Icc t₀ t₁, x t = aₓ * t + bₓ)
        (hZ_aff : ∃ a_Z b_Z : ℝ, ∀ t ∈ Set.Icc t₀ t₁, Z t = a_Z * t + b_Z)
        (h_x_bounds : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ x t ∧ x t ≤ 1 - t)
        (h_Z_bounds : ∀ t ∈ Set.Icc t₀ t₁,
          t * (1 - v) ≤ Z t ∧ Z t ≤ min t ((x t + t) * (1 - v))),
        let gap : ℝ → ℝ := fun t => unmarkedPosteriorOp J t (x t) (Z t) v - J v
        let z : ℝ → ℝ := fun t => x t / (1 - t)
        let zMin : ℝ := min (z t₀) (z t₁)
        let zMax : ℝ := max (z t₀) (z t₁)
        let zL : ℝ := roundOutwardLeft zMin
        let zR : ℝ := roundOutwardRight zMax
        ConvexOn ℝ (Set.Icc t₀ t₁) gap ∧
        (∀ t ∈ Set.Icc t₀ t₁, 0 ≤ gap t) ∧
        (t₀ = 0 → gap 0 = 0 ∧ ∀ t ∈ Set.Ioc t₀ t₁, gap t / t ≤ gap t₁ / t₁) ∧
        (0 < t₀ → ∀ t ∈ Set.Icc t₀ t₁, gap t / t ≤ max (gap t₀ / t₀) (gap t₁ / t₁)) ∧
        (∀ t ∈ Set.Icc t₀ t₁, 1 - κ * t ≤ 1 - κ * t₀) ∧
        (MonotoneOn z (Set.Icc t₀ t₁) ∨ AntitoneOn z (Set.Icc t₀ t₁)) ∧
        (∀ t ∈ Set.Icc t₀ t₁, zMin ≤ z t ∧ z t ≤ zMax) ∧
        zL ≤ zMin ∧ zMax ≤ zR ∧
        (∀ bp ∈ ({a_hat, 1 - a_hat} : Set ℝ),
          ((∀ t ∈ Set.Icc t₀ t₁, z t ≤ bp) → zR ≤ bp) ∧
          ((∀ t ∈ Set.Icc t₀ t₁, bp ≤ z t) → bp ≤ zL)) := by
  intro t₀ t₁ ht₀_ge ht₀₁ ht₁_le v hv J hJ x Z ⟨ax, bx, hx_aff⟩ ⟨aZ, bZ, hZ_aff⟩
    h_x_bounds h_Z_bounds gap z zMin zMax zL zR
  have ht₀_nn : 0 ≤ t₀ := ht_lo.trans ht₀_ge
  have ht₁_lt1 : t₁ < 1 := ht₁_le.trans_lt ht_hi_lt
  have hgap_conv : ConvexOn ℝ (Set.Icc t₀ t₁) gap := by
    have hop := unmarkedPosteriorOp_convexOn_affine hJ hv 1 0 ax bx aZ bZ
      (a := t₀) (b := t₁)
      (fun t ht => by simp [ht₀_nn.trans ht.1])
      (fun t ht => by
        simp only [one_mul, add_zero]
        rw [← hx_aff t ht]
        exact h_x_bounds t ht)
      (fun t ht => by
        simp only [one_mul, add_zero]
        rw [← hx_aff t ht, ← hZ_aff t ht]
        exact h_Z_bounds t ht)
    refine (hop.sub (concaveOn_const (J v) (convex_Icc t₀ t₁))).congr fun t ht => ?_
    simp only [Pi.sub_apply, one_mul, add_zero, gap, ← hx_aff t ht, ← hZ_aff t ht]
  have hgap_nn : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ gap t := fun t ht =>
    sub_nonneg.mpr (unmarkedPosteriorOp_ge hJ (ht₀_nn.trans ht.1)
      (h_x_bounds t ht).1 (h_x_bounds t ht).2 hv (h_Z_bounds t ht).1 (h_Z_bounds t ht).2)
  have hgap_zero : t₀ = 0 → gap 0 = 0 ∧ ∀ t ∈ Set.Ioc t₀ t₁, gap t / t ≤ gap t₁ / t₁ := by
    intro ht₀0
    subst ht₀0
    have hZ0 := h_Z_bounds 0 (Set.left_mem_Icc.mpr ht₀₁.le)
    have hZ0_eq : Z 0 = 0 := le_antisymm (hZ0.2.trans (min_le_left _ _)) (by simpa using hZ0.1)
    have hg0 : gap 0 = 0 := by
      dsimp only [gap, unmarkedPosteriorOp]
      rw [hZ0_eq]
      split_ifs <;> (simp only [zero_mul, sub_zero, add_zero, zero_div]; ring)
    exact ⟨hg0, jensen_gap_div_le_right_of_zero ht₀₁ hgap_conv hg0⟩
  have hgap_pos : 0 < t₀ → ∀ t ∈ Set.Icc t₀ t₁,
      gap t / t ≤ max (gap t₀ / t₀) (gap t₁ / t₁) :=
    fun ht₀_pos => jensen_gap_div_le_endpoints ht₀_pos ht₀₁ hgap_conv
  have hκ_bd : ∀ t ∈ Set.Icc t₀ t₁, 1 - κ * t ≤ 1 - κ * t₀ := fun t ht => by
    linarith only [mul_le_mul_of_nonneg_left ht.1 hκ0]
  have hz_eq : Set.EqOn (fun t => (ax * t + bx) / (1 - t)) z (Set.Icc t₀ t₁) :=
    fun t ht => by dsimp only [z]; rw [hx_aff t ht]
  have hz_mono : MonotoneOn z (Set.Icc t₀ t₁) ∨ AntitoneOn z (Set.Icc t₀ t₁) := by
    rcases linear_fractional_mono_or_anti ax bx t₀ t₁ ht₁_lt1 with hm | ha
    · exact Or.inl (hm.congr hz_eq)
    · exact Or.inr (ha.congr hz_eq)
  have hz_ext : ∀ t ∈ Set.Icc t₀ t₁, zMin ≤ z t ∧ z t ≤ zMax := by
    intro t ht
    dsimp only [zMin, zMax]
    rcases hz_mono with hm | ha
    · exact ⟨(min_le_left _ _).trans (hm (Set.left_mem_Icc.mpr ht₀₁.le) ht ht.1),
        (hm ht (Set.right_mem_Icc.mpr ht₀₁.le) ht.2).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (ha ht (Set.right_mem_Icc.mpr ht₀₁.le) ht.2),
        (ha (Set.left_mem_Icc.mpr ht₀₁.le) ht ht.1).trans (le_max_left _ _)⟩
  have hU : (0 : ℝ) < (10 : ℝ) ^ 10 := by positivity
  have hzL : zL ≤ zMin := by
    dsimp only [zL, roundOutwardLeft]
    exact (div_le_iff₀ hU).mpr (Int.floor_le _)
  have hzR : zMax ≤ zR := by
    dsimp only [zR, roundOutwardRight]
    exact (le_div_iff₀ hU).mpr (Int.le_ceil _)
  have hbp : ∀ bp ∈ ({a_hat, 1 - a_hat} : Set ℝ),
      ((∀ t ∈ Set.Icc t₀ t₁, z t ≤ bp) → zR ≤ bp) ∧
      ((∀ t ∈ Set.Icc t₀ t₁, bp ≤ z t) → bp ≤ zL) := by
    intro bp hbp_mem
    have hgrid : ∃ n : ℤ, bp = (n : ℝ) / (10 : ℝ) ^ 10 := by
      rcases ha_grid with ⟨n, hn⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hbp_mem
      rcases hbp_mem with rfl | rfl
      · exact ⟨n, hn⟩
      · refine ⟨(10 : ℤ) ^ 10 - n, ?_⟩
        rw [hn]; push_cast; rw [sub_div]
        have h1 : (10000000000 : ℝ) / (10 : ℝ) ^ 10 = 1 := by norm_num
        rw [h1]
    refine ⟨fun hle => outward_round_right_le_grid hgrid
        (max_le (hle t₀ (Set.left_mem_Icc.mpr ht₀₁.le)) (hle t₁ (Set.right_mem_Icc.mpr ht₀₁.le))),
      fun hge => grid_le_outward_round_left hgrid
        (le_min (hge t₀ (Set.left_mem_Icc.mpr ht₀₁.le)) (hge t₁ (Set.right_mem_Icc.mpr ht₀₁.le)))⟩
  exact ⟨hgap_conv, hgap_nn, hgap_zero, hgap_pos, hκ_bd, hz_mono, hz_ext, hzL, hzR, hbp⟩

end Proof_clm_b2_predecessor_paths

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_b2_predecessor_paths (h_lem_4_2 : S_lem_4_2) (h_lem_7_1 : S_lem_7_1) (h_clm_b2_score_reduction : S_clm_b2_score_reduction) (h_clm_b2_tail_bounds : S_clm_b2_tail_bounds) : S_clm_b2_predecessor_paths := by
  intro t_lo t_hi κ η a_hat ht_lo _ht_lt ht_hi hκ0 hκ1 hη0 ha0 ha_half hη_lt ha_upper ha_grid
  have ht_hi_lt : t_hi < 1 := ht_hi.trans_lt (by norm_num [ClmB2PredecessorPaths.M])
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht_mem ht_pos m d hd_nonneg hd_le hd_sum B J _hJ_conv hJ_cont
      Ω_aux _instMS P_aux _instProb v hv_meas hv_mem
    exact Proof_clm_b2_predecessor_paths.part1 h_clm_b2_tail_bounds κ ht_hi_lt hη0 ha0 ha_half
      ha_upper ht_mem ht_pos hd_nonneg hd_le hd_sum B hJ_cont P_aux hv_meas hv_mem
  · exact Proof_clm_b2_predecessor_paths.part2 ht_hi_lt hκ0 hκ1 hη0 ha0 ha_half hη_lt
  · exact Proof_clm_b2_predecessor_paths.part3 ht_lo ht_hi_lt hη0 ha0 ha_half hη_lt
  · exact Proof_clm_b2_predecessor_paths.part4 ht_lo ht_hi_lt hκ0 ha_grid

end UL
