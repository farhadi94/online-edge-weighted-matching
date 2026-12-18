import UL.Stmt.clm_c_marked_branches
import UL.Stmt.lem_4_2
set_option autoImplicit false

namespace UL

private lemma meshN_pos : (0 : ℝ) < (meshN : ℝ) := by
  norm_num [meshN]

private lemma meshPoint_meshN : meshPoint meshN = 1 := by
  simp [meshPoint, meshN]

private lemma one_sub_meshPoint {j : ℕ} (hj : j ≤ meshN) :
    1 - meshPoint j = meshPoint (meshN - j) := by
  unfold meshPoint
  have hN : (meshN : ℝ) ≠ 0 := meshN_pos.ne'
  rw [Nat.cast_sub hj]
  field_simp [hN]

private lemma one_sub_meshPoint_sub {j : ℕ} (hj : j ≤ meshN) :
    1 - meshPoint (meshN - j) = meshPoint j := by
  rw [← one_sub_meshPoint hj]
  ring

private lemma min_div_right_of_nonneg {a b d : ℝ} (hd : 0 ≤ d) :
    min (a / d) (b / d) = min a b / d := by
  simp only [div_eq_mul_inv, mul_comm _ d⁻¹]
  exact (mul_min_of_nonneg a b (inv_nonneg.mpr hd)).symm

private lemma meshInterp_meshPoint (f : ℕ → ℝ) {k : ℕ} (hk : k ≤ meshN) :
    meshInterp f (meshPoint k) = f k := by
  unfold meshInterp
  have hkmem : k ∈ Finset.range (meshN + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  rw [Finset.sum_eq_single k]
  · unfold meshPoint
    have hne : (meshN : ℝ) ≠ 0 := meshN_pos.ne'
    have hzero : (meshN : ℝ) * ((k : ℝ) / (meshN : ℝ)) - (k : ℝ) = 0 := by
      field_simp [hne] <;> ring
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

private lemma smoothedControl_one_sub_meshPoint (t x η : ℝ) {j : ℕ} (hj : j ≤ meshN) :
    smoothedControl t x η (1 - meshPoint j) = smoothedControlBreakpoint t x η (meshPoint j) := by
  unfold smoothedControl
  rw [one_sub_meshPoint hj, meshInterp_meshPoint _ (Nat.sub_le _ _), one_sub_meshPoint_sub hj]

private lemma branch_linear_eval {G : ℝ → ℝ} (hG : IsPiecewiseLinearOnMesh G)
    {m r i k : ℕ} (hm : 0 < m) (hr_le : r ≤ m * meshN) (hr_eq : r = m * i + k) (hk_lt : k < m) :
    (m : ℝ) * G ((r : ℝ) / ((meshN : ℝ) * (m : ℝ))) =
      ((m : ℝ) - (k : ℝ)) * G (meshPoint i) + (k : ℝ) * G (meshPoint (i + 1)) := by
  rcases eq_or_lt_of_le hr_le with rfl | hr_lt
  · have hi : i = meshN := by
      rcases lt_trichotomy i meshN with h1 | rfl | h2
      · have : m * i + m ≤ m * meshN := by
          have : i + 1 ≤ meshN := h1
          calc m * i + m = m * (i + 1) := by ring
            _ ≤ m * meshN := Nat.mul_le_mul_left m this
        omega
      · rfl
      · have : m * meshN + m ≤ m * i := by
          have : meshN + 1 ≤ i := h2
          calc m * meshN + m = m * (meshN + 1) := by ring
            _ ≤ m * i := Nat.mul_le_mul_left m this
        omega
    have hk0 : k = 0 := by
      rw [hi] at hr_eq
      omega
    subst hi
    subst hk0
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hN_ne : (meshN : ℝ) ≠ 0 := meshN_pos.ne'
    have harg : ((m * meshN : ℕ) : ℝ) / ((meshN : ℝ) * (m : ℝ)) = 1 := by
      push_cast
      field_simp [hm_ne, hN_ne]
    rw [harg, meshPoint_meshN]
    simp
  · have hi_lt : i < meshN := by
      by_contra h
      push_neg at h
      have : m * meshN ≤ m * i := Nat.mul_le_mul_left m h
      omega
    rcases hG.2 i hi_lt with ⟨a, b, haff⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hN_pos : (0 : ℝ) < (meshN : ℝ) := meshN_pos
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hN_ne : (meshN : ℝ) ≠ 0 := hN_pos.ne'
    have hstep : meshPoint i ≤ meshPoint (i + 1) := by
      unfold meshPoint
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hN_pos.le
    have hi_mem : meshPoint i ∈ Set.Icc (meshPoint i) (meshPoint (i + 1)) := ⟨le_rfl, hstep⟩
    have hi1_mem : meshPoint (i + 1) ∈ Set.Icc (meshPoint i) (meshPoint (i + 1)) := ⟨hstep, le_rfl⟩
    have hr_real : (r : ℝ) = (m : ℝ) * (i : ℝ) + (k : ℝ) := by exact_mod_cast hr_eq
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk_le : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_lt.le
    have hr_mem : (r : ℝ) / ((meshN : ℝ) * (m : ℝ)) ∈
        Set.Icc (meshPoint i) (meshPoint (i + 1)) := by
      unfold meshPoint
      rw [Set.mem_Icc, div_le_div_iff₀ hN_pos (mul_pos hN_pos hm_pos),
        div_le_div_iff₀ (mul_pos hN_pos hm_pos) hN_pos]
      push_cast
      constructor <;> nlinarith
    rw [haff _ hr_mem, haff _ hi_mem, haff _ hi1_mem]
    unfold meshPoint
    push_cast
    rw [hr_real]
    field_simp [hm_ne, hN_ne] <;> ring

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_c_marked_branches (h_lem_4_2 : S_lem_4_2) : S_clm_c_marked_branches := by
  intro K x t η j hK hx0 ht0 hxt hx_grid ht_grid hη0 hη_div hj
  dsimp only
  set S : ℕ := encE * K
  have hS_pos_nat : 0 < S := Nat.mul_pos (by decide) hK
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos_nat
  have hS_ne : (S : ℝ) ≠ 0 := hS_pos.ne'
  have hN_pos : (0 : ℝ) < (meshN : ℝ) := meshN_pos
  have hN_ne : (meshN : ℝ) ≠ 0 := hN_pos.ne'
  rcases hx_grid with ⟨zx, hzx⟩
  rcases ht_grid with ⟨zt, hzt⟩
  have hzx_eq : (S : ℝ) * x = (zx : ℝ) := by
    rw [hzx]
    change (S : ℝ) * ((zx : ℝ) / (S : ℝ)) = (zx : ℝ)
    exact mul_div_cancel₀ _ hS_ne
  have hzt_eq : (S : ℝ) * t = (zt : ℝ) := by
    rw [hzt]
    change (S : ℝ) * ((zt : ℝ) / (S : ℝ)) = (zt : ℝ)
    exact mul_div_cancel₀ _ hS_ne
  have hzx_nonneg : 0 ≤ zx := by
    have : (0 : ℝ) ≤ (zx : ℝ) := by rw [← hzx_eq]; exact mul_nonneg hS_pos.le hx0
    exact_mod_cast this
  have hzt_nonneg : 0 ≤ zt := by
    have : (0 : ℝ) ≤ (zt : ℝ) := by rw [← hzt_eq]; exact mul_nonneg hS_pos.le ht0
    exact_mod_cast this
  let nx : ℕ := zx.toNat
  let nt : ℕ := zt.toNat
  have hnx_int : (nx : ℤ) = zx := Int.toNat_of_nonneg hzx_nonneg
  have hnt_int : (nt : ℤ) = zt := Int.toNat_of_nonneg hzt_nonneg
  have hxHat : (S : ℝ) * x = (nx : ℝ) := by rw [hzx_eq, ← hnx_int]; norm_cast
  have htHat : (S : ℝ) * t = (nt : ℝ) := by rw [hzt_eq, ← hnt_int]; norm_cast
  have hnxt_le : nx + nt ≤ S := by
    have hreal : ((nx + nt : ℕ) : ℝ) ≤ (S : ℝ) := by
      push_cast
      rw [← hxHat, ← htHat]
      nlinarith
    exact_mod_cast hreal
  have hnx_le_S : nx ≤ S := by omega
  have hnt_le : nt ≤ S - nx := by omega
  have hx_eq : x = (nx : ℝ) / (S : ℝ) := by rw [← hxHat]; field_simp [hS_ne]
  have ht_eq : t = (nt : ℝ) / (S : ℝ) := by rw [← htHat]; field_simp [hS_ne]
  let A : ℝ :=
    if η = 0 then min (((S : ℝ) * t) * (j : ℝ)) (((S : ℝ) * x) * ((meshN : ℝ) - (j : ℝ)))
    else min (((S : ℝ) * t) * (j : ℝ))
      (min (((S : ℝ) * x) * ((meshN : ℝ) - (j : ℝ))) (((S : ℝ) * x) * (j : ℝ) / η))
  have ha9_ex : ∃ a9 : ℕ,
      (a9 : ℝ) = 9 * A ∧ a9 ≤ 9 * nt * j ∧ a9 ≤ 9 * nx * (meshN - j) := by
    by_cases hη : η = 0
    · refine ⟨min (9 * nt * j) (9 * nx * (meshN - j)), ?_, min_le_left _ _, min_le_right _ _⟩
      dsimp [A]
      rw [if_pos hη, hxHat, htHat, mul_min_of_nonneg _ _ (by norm_num)]
      rw [Nat.cast_min]
      push_cast
      rw [Nat.cast_sub hj]
      congr 1 <;> ring
    · have hη_pos : 0 < η := lt_of_le_of_ne hη0 (Ne.symm hη)
      rcases hη_div hη_pos with ⟨qη, _, hqη_eq⟩
      refine ⟨min (9 * nt * j) (min (9 * nx * (meshN - j)) (qη * nx * j)),
        ?_, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _)⟩
      dsimp [A]
      rw [if_neg hη, hxHat, htHat, mul_min_of_nonneg _ _ (by norm_num),
        mul_min_of_nonneg _ _ (by norm_num)]
      rw [Nat.cast_min, Nat.cast_min]
      push_cast
      rw [Nat.cast_sub hj]
      have h1 : (9 : ℝ) * ((nt : ℝ) * (j : ℝ)) = 9 * (nt : ℝ) * (j : ℝ) := by ring
      have h2 : (9 : ℝ) * ((nx : ℝ) * ((meshN : ℝ) - (j : ℝ))) =
          9 * (nx : ℝ) * ((meshN : ℝ) - (j : ℝ)) := by ring
      have h9div : (qη : ℝ) * (nx : ℝ) * (j : ℝ) = 9 * ((nx : ℝ) * (j : ℝ) / η) := by
        rw [← hqη_eq]
        field_simp [hη] <;> ring
      rw [← h1, ← h2, h9div]
  rcases ha9_ex with ⟨a9, ha9_eq, _, ha9_le_x⟩
  have hZ : smoothedControl t x η (1 - meshPoint j) =
      (((S : ℝ) * t) * ((meshN : ℝ) - (j : ℝ)) + A) / ((meshN : ℝ) * (S : ℝ)) := by
    rw [smoothedControl_one_sub_meshPoint t x η hj]
    unfold smoothedControlBreakpoint
    rw [one_sub_meshPoint hj]
    unfold meshPoint
    have hNS_pos : (0 : ℝ) < (meshN : ℝ) * (S : ℝ) := mul_pos hN_pos hS_pos
    have ht1 : t * (((meshN - j : ℕ) : ℝ) / (meshN : ℝ)) =
        ((S : ℝ) * t) * ((meshN : ℝ) - (j : ℝ)) / ((meshN : ℝ) * (S : ℝ)) := by
      rw [Nat.cast_sub hj]
      field_simp [hN_ne, hS_ne]
    have htv : t * ((j : ℝ) / (meshN : ℝ)) =
        (((S : ℝ) * t) * (j : ℝ)) / ((meshN : ℝ) * (S : ℝ)) := by
      field_simp [hN_ne, hS_ne]
    have hxv1 : x * (((meshN - j : ℕ) : ℝ) / (meshN : ℝ)) =
        (((S : ℝ) * x) * ((meshN : ℝ) - (j : ℝ))) / ((meshN : ℝ) * (S : ℝ)) := by
      rw [Nat.cast_sub hj]
      field_simp [hN_ne, hS_ne]
    have hxv2 : x * ((j : ℝ) / (meshN : ℝ)) / η =
        (((S : ℝ) * x) * (j : ℝ) / η) / ((meshN : ℝ) * (S : ℝ)) := by
      by_cases hη : η = 0
      · simp [hη]
      · field_simp [hN_ne, hS_ne, hη]
    rw [ht1, htv, hxv1, hxv2, add_div]
    congr 1
    by_cases hη : η = 0
    · simp only [hη, ↓reduceIte, A]
      exact min_div_right_of_nonneg hNS_pos.le
    · simp only [hη, ↓reduceIte, A]
      rw [min_div_right_of_nonneg hNS_pos.le, min_div_right_of_nonneg hNS_pos.le]
  refine ⟨⟨(a9 : ℤ), ?_⟩, hZ, ?_⟩
  · change 9 * A = ((a9 : ℤ) : ℝ)
    rw [Int.cast_natCast]
    exact ha9_eq.symm
  let m₁ : ℕ := 9 * nx
  let m₀ : ℕ := 9 * (S - nx)
  let r₁ : ℕ := 9 * nx * j + a9
  let r₀ : ℕ := 9 * (S - nx) * j + 9 * nt * (meshN - j)
  have hr₁_le : r₁ ≤ m₁ * meshN := by
    calc 9 * nx * j + a9 ≤ 9 * nx * j + 9 * nx * (meshN - j) := Nat.add_le_add_left ha9_le_x _
      _ = 9 * nx * (j + (meshN - j)) := by ring
      _ = m₁ * meshN := by rw [Nat.add_sub_of_le hj]
  have hr₀_le : r₀ ≤ m₀ * meshN := by
    calc 9 * (S - nx) * j + 9 * nt * (meshN - j)
        ≤ 9 * (S - nx) * j + 9 * (S - nx) * (meshN - j) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 hnt_le)) _
      _ = 9 * (S - nx) * (j + (meshN - j)) := by ring
      _ = m₀ * meshN := by rw [Nat.add_sub_of_le hj]
  have hx_m₁ : x = (m₁ : ℝ) / (9 * (S : ℝ)) := by
    dsimp [m₁]
    push_cast
    rw [hx_eq]
    field_simp [hS_ne] <;> ring
  have h1x_m₀ : 1 - x = (m₀ : ℝ) / (9 * (S : ℝ)) := by
    dsimp [m₀]
    push_cast
    rw [Nat.cast_sub hnx_le_S, hx_eq]
    field_simp [hS_ne] <;> ring
  have hm₁_pos_of_hx : 0 < x → 0 < m₁ := by
    intro hx_pos
    by_contra h
    have hm1_0 : m₁ = 0 := by omega
    rw [hm1_0, Nat.cast_zero, zero_div] at hx_m₁
    linarith
  have hm₀_pos_of_hx : x < 1 → 0 < m₀ := by
    intro hx_lt
    by_contra h
    have hm0_0 : m₀ = 0 := by omega
    rw [hm0_0, Nat.cast_zero, zero_div] at h1x_m₀
    linarith
  have hv₁_eq : ∀ hx_pos : 0 < x,
      1 - ((x + t) * (1 - meshPoint j) - smoothedControl t x η (1 - meshPoint j)) / x =
        (r₁ : ℝ) / ((meshN : ℝ) * (m₁ : ℝ)) := by
    intro hx_pos
    have hm₁_pos : 0 < m₁ := hm₁_pos_of_hx hx_pos
    have hnx_pos : 0 < nx := by dsimp [m₁] at hm₁_pos; omega
    have hnx_ne : (nx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnx_pos.ne'
    rw [hZ, one_sub_meshPoint hj]
    unfold meshPoint
    rw [Nat.cast_sub hj]
    dsimp [m₁, r₁]
    push_cast
    rw [hx_eq, ht_eq, ha9_eq]
    have hx_ne : ((nx : ℝ) / (S : ℝ)) ≠ 0 := div_ne_zero hnx_ne hS_ne
    field_simp [hS_ne, hN_ne, hnx_ne, hx_ne] <;> ring
  have hv₀_eq : ∀ hx_lt : x < 1,
      1 - ((1 - (x + t)) * (1 - meshPoint j)) / (1 - x) =
        (r₀ : ℝ) / ((meshN : ℝ) * (m₀ : ℝ)) := by
    intro hx_lt
    have hm₀_pos : 0 < m₀ := hm₀_pos_of_hx hx_lt
    have hSnx_pos : 0 < S - nx := by dsimp [m₀] at hm₀_pos; omega
    have hSnx_ne : ((S - nx : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSnx_pos.ne'
    have hSnx_sub_ne : (S : ℝ) - (nx : ℝ) ≠ 0 := by
      rw [← Nat.cast_sub hnx_le_S]
      exact hSnx_ne
    rw [one_sub_meshPoint hj]
    unfold meshPoint
    dsimp [m₀, r₀]
    push_cast
    rw [Nat.cast_sub hnx_le_S, Nat.cast_sub hj, hx_eq, ht_eq]
    have h1x_ne : 1 - (nx : ℝ) / (S : ℝ) ≠ 0 := by
      rw [← hx_eq]
      exact (sub_pos.mpr hx_lt).ne'
    field_simp [hS_ne, hN_ne, hSnx_sub_ne, h1x_ne] <;> ring
  refine ⟨m₁, m₀, r₁, r₀, ?_, ?_, ?_, ?_, hr₁_le, hr₀_le, hx_m₁, h1x_m₀, ?_, ?_, ?_⟩
  · dsimp [m₁]; push_cast; rw [hxHat]
  · dsimp [m₀]; push_cast; rw [Nat.cast_sub hnx_le_S, hxHat]
  · change (r₁ : ℝ) = 9 * (((S : ℝ) * x) * (j : ℝ) + A)
    dsimp [r₁]
    push_cast
    rw [hxHat, ha9_eq]
    ring
  · dsimp [r₀]; push_cast; rw [Nat.cast_sub hnx_le_S, Nat.cast_sub hj, hxHat, htHat]; ring
  · intro hx_pos
    have hm₁_pos : 0 < m₁ := hm₁_pos_of_hx hx_pos
    have hv1 := hv₁_eq hx_pos
    refine ⟨hv1, ?_⟩
    rw [hv1]
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (mul_pos hN_pos (Nat.cast_pos.mpr hm₁_pos))]
    have h_le : r₁ ≤ meshN * m₁ := by simpa [Nat.mul_comm] using hr₁_le
    exact_mod_cast h_le
  · intro hx_lt
    have hm₀_pos : 0 < m₀ := hm₀_pos_of_hx hx_lt
    have hv0 := hv₀_eq hx_lt
    refine ⟨hv0, ?_⟩
    rw [hv0]
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (mul_pos hN_pos (Nat.cast_pos.mpr hm₀_pos))]
    have h_le : r₀ ≤ meshN * m₀ := by simpa [Nat.mul_comm] using hr₀_le
    exact_mod_cast h_le
  · intro G hG
    refine ⟨fun _ => by simp, ?_, ?_⟩
    · intro m r i k hm hr_le hr_eq hk_lt
      rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]
      exact branch_linear_eval hG hm hr_le hr_eq hk_lt
    · have h9S_pos : (0 : ℝ) < 9 * (S : ℝ) := by positivity
      have hterm1 : (9 * (S : ℝ)) *
          (if 0 < x then x * G (1 - ((x + t) * (1 - meshPoint j) -
            smoothedControl t x η (1 - meshPoint j)) / x) else 0) =
          if m₁ = 0 then 0
          else ((m₁ : ℝ) - ((r₁ % m₁ : ℕ) : ℝ)) * G (meshPoint (r₁ / m₁)) +
            ((r₁ % m₁ : ℕ) : ℝ) * G (meshPoint (r₁ / m₁ + 1)) := by
        by_cases hx_pos : 0 < x
        · have hm₁_pos : 0 < m₁ := hm₁_pos_of_hx hx_pos
          have hm₁_ne : m₁ ≠ 0 := hm₁_pos.ne'
          rw [if_pos hx_pos, if_neg hm₁_ne, hv₁_eq hx_pos, hx_m₁,
            ← mul_assoc, mul_div_cancel₀ _ h9S_pos.ne']
          exact branch_linear_eval hG hm₁_pos hr₁_le
            (Nat.div_add_mod r₁ m₁).symm (Nat.mod_lt r₁ hm₁_pos)
        · have hx_zero : x = 0 := le_antisymm (not_lt.mp hx_pos) hx0
          have hm₁_zero : m₁ = 0 := by
            have : (m₁ : ℝ) = 0 := by
              rw [← mul_div_cancel₀ (m₁ : ℝ) h9S_pos.ne', ← hx_m₁, hx_zero, mul_zero]
            exact_mod_cast this
          rw [if_neg hx_pos, if_pos hm₁_zero, mul_zero]
      have hterm2 : (9 * (S : ℝ)) *
          (if x < 1 then (1 - x) * G (1 - ((1 - (x + t)) * (1 - meshPoint j)) / (1 - x))
            else 0) =
          if m₀ = 0 then 0
          else ((m₀ : ℝ) - ((r₀ % m₀ : ℕ) : ℝ)) * G (meshPoint (r₀ / m₀)) +
            ((r₀ % m₀ : ℕ) : ℝ) * G (meshPoint (r₀ / m₀ + 1)) := by
        by_cases hx_lt : x < 1
        · have hm₀_pos : 0 < m₀ := hm₀_pos_of_hx hx_lt
          have hm₀_ne : m₀ ≠ 0 := hm₀_pos.ne'
          rw [if_pos hx_lt, if_neg hm₀_ne, hv₀_eq hx_lt, h1x_m₀,
            ← mul_assoc, mul_div_cancel₀ _ h9S_pos.ne']
          exact branch_linear_eval hG hm₀_pos hr₀_le
            (Nat.div_add_mod r₀ m₀).symm (Nat.mod_lt r₀ hm₀_pos)
        · have hx_one : x = 1 := le_antisymm (by linarith) (not_lt.mp hx_lt)
          have hm₀_zero : m₀ = 0 := by
            have : (m₀ : ℝ) = 0 := by
              have h1x : 1 - x = 0 := by linarith
              rw [← mul_div_cancel₀ (m₀ : ℝ) h9S_pos.ne', ← h1x_m₀, h1x, mul_zero]
            exact_mod_cast this
          rw [if_neg hx_lt, if_pos hm₀_zero, mul_zero]
      rw [eq_div_iff h9S_pos.ne', mul_comm _ (9 * (S : ℝ)), mul_add, hterm1, hterm2]

end UL
