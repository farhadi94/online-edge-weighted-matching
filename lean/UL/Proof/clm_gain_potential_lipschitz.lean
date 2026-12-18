import UL.Stmt.clm_gain_potential_lipschitz
import UL.Stmt.lem_4_2
set_option autoImplicit false

namespace UL

namespace Proof_clm_gain_potential_lipschitz

private lemma meshN_pos : (0 : ℝ) < (meshN : ℝ) := by
  norm_num [meshN]

private lemma meshPoint_mem_Icc {k : ℕ} (hk : k ≤ meshN) :
    0 ≤ meshPoint k ∧ meshPoint k ≤ 1 := by
  unfold meshPoint
  refine ⟨div_nonneg (Nat.cast_nonneg k) meshN_pos.le, ?_⟩
  exact div_le_one_of_le₀ (Nat.cast_le.mpr hk) meshN_pos.le

private lemma meshInterp_meshPoint (f : ℕ → ℝ) {k : ℕ} (hk : k ≤ meshN) :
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

private lemma smoothedControl_one_sub_meshPoint {t x η : ℝ} {k : ℕ} (hk : k ≤ meshN) :
    smoothedControl t x η (1 - meshPoint k) =
      smoothedControlBreakpoint t x η (meshPoint k) := by
  let k' : ℕ := meshN - k
  have hk' : k' ≤ meshN := Nat.sub_le meshN k
  have hne : (meshN : ℝ) ≠ 0 := meshN_pos.ne'
  have hmk' : meshPoint k' = 1 - meshPoint k := by
    unfold meshPoint
    dsimp [k']
    rw [Nat.cast_sub hk]
    field_simp [hne]
  have h1mk' : 1 - meshPoint k' = meshPoint k := by
    rw [hmk']
    ring
  unfold smoothedControl
  rw [← hmk', meshInterp_meshPoint _ hk', h1mk']

/-- Effective slope coefficient `c(η, v)` in `A_x = min (t * v) (x * c)`. -/
private noncomputable def cSlope (η v : ℝ) : ℝ :=
  if η = 0 then 1 - v else min (1 - v) (v / η)

private lemma cSlope_nonneg {η v : ℝ} (hη : 0 ≤ η) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ cSlope η v := by
  unfold cSlope
  split_ifs with h0
  · linarith
  · exact le_min (by linarith) (div_nonneg hv0 hη)

private lemma cSlope_le_h0 {η v : ℝ} : cSlope η v ≤ 1 - v := by
  unfold cSlope
  split_ifs with h0
  · exact le_rfl
  · exact min_le_left _ _

private lemma smoothedControlBreakpoint_eq_min_cSlope {t x η v : ℝ} (hx : 0 ≤ x) :
    smoothedControlBreakpoint t x η v = t * (1 - v) + min (t * v) (x * cSlope η v) := by
  unfold smoothedControlBreakpoint cSlope
  split_ifs with h0
  · rfl
  · congr 2
    rw [mul_div_assoc, mul_min_of_nonneg _ _ hx]

/-- First bound of (28): `0 ≤ Z(x1) - Z(x) ≤ (1 - v) * (x1 - x)` for `0 ≤ x ≤ x1`. -/
private lemma gain_lipschitz {t x x1 η v : ℝ}
    (hη : 0 ≤ η) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hx : 0 ≤ x) (hxx1 : x ≤ x1) :
    0 ≤ smoothedControlBreakpoint t x1 η v - smoothedControlBreakpoint t x η v ∧
      smoothedControlBreakpoint t x1 η v - smoothedControlBreakpoint t x η v ≤
        (1 - v) * (x1 - x) := by
  have hx1 : 0 ≤ x1 := hx.trans hxx1
  rw [smoothedControlBreakpoint_eq_min_cSlope hx, smoothedControlBreakpoint_eq_min_cSlope hx1]
  have hc0 : 0 ≤ cSlope η v := cSlope_nonneg hη hv0 hv1
  have hch : cSlope η v ≤ 1 - v := cSlope_le_h0
  have hcx : x * cSlope η v ≤ x1 * cSlope η v := mul_le_mul_of_nonneg_right hxx1 hc0
  have hmono : min (t * v) (x * cSlope η v) ≤ min (t * v) (x1 * cSlope η v) :=
    min_le_min_left _ hcx
  have hsub : min (t * v) (x1 * cSlope η v) - min (t * v) (x * cSlope η v) ≤
      (1 - v) * (x1 - x) := by
    by_cases hcase : t * v ≤ x * cSlope η v
    · have h1 : min (t * v) (x * cSlope η v) = t * v := min_eq_left hcase
      have h2 : min (t * v) (x1 * cSlope η v) = t * v := min_eq_left (hcase.trans hcx)
      rw [h1, h2, sub_self]
      exact mul_nonneg (by linarith) (sub_nonneg.mpr hxx1)
    · push_neg at hcase
      have h1 : min (t * v) (x * cSlope η v) = x * cSlope η v := min_eq_right hcase.le
      have h2 : min (t * v) (x1 * cSlope η v) ≤ x1 * cSlope η v := min_le_right _ _
      calc
        min (t * v) (x1 * cSlope η v) - min (t * v) (x * cSlope η v)
            ≤ x1 * cSlope η v - x * cSlope η v := by linarith
        _ = cSlope η v * (x1 - x) := by ring
        _ ≤ (1 - v) * (x1 - x) := mul_le_mul_of_nonneg_right hch (sub_nonneg.mpr hxx1)
  refine ⟨by linarith, by linarith⟩

/-- New-potential term `P(x)` in terms of `smoothedControlBreakpoint`. -/
private noncomputable def P1 (G : ℝ → ℝ) (t x η v : ℝ) : ℝ :=
  let v₁ : ℝ := 1 - ((x + t) * (1 - v) - smoothedControlBreakpoint t x η v) / x
  let v₀ : ℝ := 1 - ((1 - (x + t)) * (1 - v)) / (1 - x)
  x * G v₁ + (1 - x) * G v₀

private lemma P1_eq_ux_zx (G : ℝ → ℝ) {t x η v : ℝ} (hx1 : x ≠ 1) :
    let A := smoothedControlBreakpoint t x η v - t * (1 - v)
    let u := v + A / x
    let z := v + t * (1 - v) / (1 - x)
    P1 G t x η v = x * G u + (1 - x) * G z := by
  intro A u z
  unfold P1
  dsimp only
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hv0 : 1 - ((1 - (x + t)) * (1 - v)) / (1 - x) = z := by
    dsimp [z]
    field_simp [h1x]
    ring
  rw [hv0]
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hv1 : 1 - ((x + t) * (1 - v) - smoothedControlBreakpoint t x η v) / x = u := by
      dsimp [u, A]
      field_simp [hx0]
      ring
    rw [hv1]

private lemma bracket_le_one_sub_v {G : ℝ → ℝ} {v u z : ℝ}
    (hG_mono : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → G a ≤ G b)
    (hG_slope : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → G b - G a ≤ b - a)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    G u - G z + z - v ≤ 1 - v := by
  by_cases huz : u ≤ z
  · have hGu : G u ≤ G z := hG_mono u z hu0 huz hz1
    linarith
  · push_neg at huz
    have hGz : G u - G z ≤ u - z := hG_slope z u hz0 huz.le hu1
    linarith

/-- Second bound of (28): `|P(x1) - P(x)| ≤ (1 - v) * (x1 - x)` for `0 ≤ x ≤ x1 ≤ 1 - t`. -/
private lemma potential_lipschitz {G : ℝ → ℝ} {t x x1 η v : ℝ}
    (ht0 : 0 < t) (hη : 0 ≤ η) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hx0 : 0 ≤ x) (hxx1 : x ≤ x1) (hx1t : x1 ≤ 1 - t)
    (hG_mono : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → G a ≤ G b)
    (hG_slope : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → G b - G a ≤ b - a) :
    |P1 G t x1 η v - P1 G t x η v| ≤ (1 - v) * (x1 - x) := by
  have hx1_ne1 : x1 ≠ 1 := by linarith
  have hx_ne1 : x ≠ 1 := by linarith
  rw [P1_eq_ux_zx G hx1_ne1, P1_eq_ux_zx G hx_ne1]
  set A := smoothedControlBreakpoint t x η v - t * (1 - v)
  set A1 := smoothedControlBreakpoint t x1 η v - t * (1 - v)
  set u := v + A / x
  set u1 := v + A1 / x1
  set z := v + t * (1 - v) / (1 - x)
  set z1 := v + t * (1 - v) / (1 - x1)
  have h1x_pos : 0 < 1 - x := by linarith
  have h1x1_pos : 0 < 1 - x1 := by linarith
  have hx1_nonneg : 0 ≤ x1 := hx0.trans hxx1
  have hA_eq : A = min (t * v) (x * cSlope η v) := by
    dsimp [A]
    rw [smoothedControlBreakpoint_eq_min_cSlope hx0]
    ring
  have hA1_eq : A1 = min (t * v) (x1 * cSlope η v) := by
    dsimp [A1]
    rw [smoothedControlBreakpoint_eq_min_cSlope hx1_nonneg]
    ring
  have hc0 : 0 ≤ cSlope η v := cSlope_nonneg hη hv0 hv1
  have hch : cSlope η v ≤ 1 - v := cSlope_le_h0
  have hA0 : 0 ≤ A := by
    rw [hA_eq]
    exact le_min (mul_nonneg ht0.le hv0) (mul_nonneg hx0 hc0)
  have hA10 : 0 ≤ A1 := by
    rw [hA1_eq]
    exact le_min (mul_nonneg ht0.le hv0) (mul_nonneg hx1_nonneg hc0)
  have hAA1 : A ≤ A1 := by
    have hgain := (gain_lipschitz (t := t) hη hv0 hv1 hx0 hxx1).1
    dsimp [A, A1]
    linarith
  have hA_le_xh : A ≤ x * (1 - v) := by
    rw [hA_eq]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hch hx0)
  have hA1_le_x1h : A1 ≤ x1 * (1 - v) := by
    rw [hA1_eq]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hch hx1_nonneg)
  have hz_ge_v : v ≤ z := by
    dsimp [z]
    linarith [div_nonneg (mul_nonneg ht0.le (sub_nonneg.mpr hv1)) h1x_pos.le]
  have hz1_ge_v : v ≤ z1 := by
    dsimp [z1]
    linarith [div_nonneg (mul_nonneg ht0.le (sub_nonneg.mpr hv1)) h1x1_pos.le]
  have hz_le_z1 : z ≤ z1 := by
    dsimp [z, z1]
    have : t * (1 - v) / (1 - x) ≤ t * (1 - v) / (1 - x1) :=
      div_le_div_of_nonneg_left (mul_nonneg ht0.le (sub_nonneg.mpr hv1)) h1x1_pos (by linarith)
    linarith
  have hz1_le_1 : z1 ≤ 1 := by
    dsimp [z1]
    have hdiv : t * (1 - v) / (1 - x1) ≤ 1 - v := by
      rw [div_le_iff₀ h1x1_pos]
      nlinarith [sub_nonneg.mpr hv1]
    linarith
  have hz0 : 0 ≤ z := hv0.trans hz_ge_v
  have hz_le_1 : z ≤ 1 := hz_le_z1.trans hz1_le_1
  have hGz_mono : G z ≤ G z1 := hG_mono z z1 hz0 hz_le_z1 hz1_le_1
  have hGz_slope : G z1 - G z ≤ z1 - z := hG_slope z z1 hz0 hz_le_z1 hz1_le_1
  have hz_id : (1 - x1) * (z1 - z) = (x1 - x) * (z - v) := by
    dsimp [z, z1]
    field_simp [h1x_pos.ne', h1x1_pos.ne']
    ring
  have h_z_term : (1 - x1) * (G z1 - G z) ≤ (x1 - x) * (z - v) := by
    calc
      (1 - x1) * (G z1 - G z) ≤ (1 - x1) * (z1 - z) :=
        mul_le_mul_of_nonneg_left hGz_slope h1x1_pos.le
      _ = (x1 - x) * (z - v) := hz_id
  by_cases hx_pos : 0 < x
  · have hx1_pos : 0 < x1 := hx_pos.trans_le hxx1
    have hu_ge_v : v ≤ u := by
      dsimp [u]
      linarith [div_nonneg hA0 hx_pos.le]
    have hu1_ge_v : v ≤ u1 := by
      dsimp [u1]
      linarith [div_nonneg hA10 hx1_pos.le]
    have hu_le_1 : u ≤ 1 := by
      dsimp [u]
      have : A / x ≤ 1 - v := (div_le_iff₀ hx_pos).2 (by linarith)
      linarith
    have hu1_le_1 : u1 ≤ 1 := by
      dsimp [u1]
      have : A1 / x1 ≤ 1 - v := (div_le_iff₀ hx1_pos).2 (by linarith)
      linarith
    have hu1_le_u : u1 ≤ u := by
      dsimp [u, u1]
      rw [hA_eq, hA1_eq]
      have h1 : min (t * v) (x1 * cSlope η v) / x1 = min (t * v / x1) (cSlope η v) := by
        rw [div_eq_mul_inv, min_mul_of_nonneg _ _ (inv_nonneg.mpr hx1_pos.le)]
        congr 1
        field_simp [hx1_pos.ne']
      have h2 : min (t * v) (x * cSlope η v) / x = min (t * v / x) (cSlope η v) := by
        rw [div_eq_mul_inv, min_mul_of_nonneg _ _ (inv_nonneg.mpr hx_pos.le)]
        congr 1
        field_simp [hx_pos.ne']
      rw [h1, h2]
      have hdiv : t * v / x1 ≤ t * v / x :=
        div_le_div_of_nonneg_left (mul_nonneg ht0.le hv0) hx_pos hxx1
      linarith [min_le_min_right (cSlope η v) hdiv]
    have hu1_0 : 0 ≤ u1 := hv0.trans hu1_ge_v
    have hGu_mono : G u1 ≤ G u := hG_mono u1 u hu1_0 hu1_le_u hu_le_1
    have hGu_slope : G u - G u1 ≤ u - u1 := hG_slope u1 u hu1_0 hu1_le_u hu_le_1
    have hu_bound : x * (u - u1) ≤ (x1 - x) * (u1 - v) := by
      dsimp [u, u1]
      have hmul : x * (v + A / x - (v + A1 / x1)) = A - x * (A1 / x1) := by
        field_simp [hx_pos.ne']
        ring
      have hmul2 : (x1 - x) * (v + A1 / x1 - v) = A1 - x * (A1 / x1) := by
        field_simp [hx1_pos.ne']
        ring
      linarith
    have h_u_term : x * (G u - G u1) ≤ (x1 - x) * (u1 - v) :=
      (mul_le_mul_of_nonneg_left hGu_slope hx0).trans hu_bound
    have h_br1 : G u1 - G z + z - v ≤ 1 - v :=
      bracket_le_one_sub_v hG_mono hG_slope hu1_0 hu1_le_1 hz0 hz_le_1
    have h_br2 : G z - G u1 + u1 - v ≤ 1 - v :=
      bracket_le_one_sub_v hG_mono hG_slope hz0 hz_le_1 hu1_0 hu1_le_1
    have hid : (x1 * G u1 + (1 - x1) * G z1) - (x * G u + (1 - x) * G z) =
        (x1 - x) * (G u1 - G z) - x * (G u - G u1) + (1 - x1) * (G z1 - G z) := by ring
    rw [abs_le]
    constructor
    · have h1 : (x * G u + (1 - x) * G z) - (x1 * G u1 + (1 - x1) * G z1) =
          (x1 - x) * (G z - G u1) + x * (G u - G u1) - (1 - x1) * (G z1 - G z) := by ring
      have hnonneg1 : 0 ≤ (1 - x1) * (G z1 - G z) := mul_nonneg h1x1_pos.le (sub_nonneg.mpr hGz_mono)
      have hbr_mul : (x1 - x) * (G z - G u1 + u1 - v) ≤ (x1 - x) * (1 - v) :=
        mul_le_mul_of_nonneg_left h_br2 (sub_nonneg.mpr hxx1)
      linarith
    · have hnonneg2 : 0 ≤ x * (G u - G u1) := mul_nonneg hx0 (sub_nonneg.mpr hGu_mono)
      have hbr_mul : (x1 - x) * (G u1 - G z + z - v) ≤ (x1 - x) * (1 - v) :=
        mul_le_mul_of_nonneg_left h_br1 (sub_nonneg.mpr hxx1)
      linarith
  · have hx_zero : x = 0 := le_antisymm (not_lt.mp hx_pos) hx0
    subst hx_zero
    simp only [zero_mul, zero_add, sub_zero, one_mul]
    by_cases hx1_pos : 0 < x1
    · have hu1_ge_v : v ≤ u1 := by
        dsimp [u1]
        linarith [div_nonneg hA10 hx1_pos.le]
      have hu1_le_1 : u1 ≤ 1 := by
        dsimp [u1]
        have : A1 / x1 ≤ 1 - v := (div_le_iff₀ hx1_pos).2 (by linarith)
        linarith
      have hu1_0 : 0 ≤ u1 := hv0.trans hu1_ge_v
      have h_br1 : G u1 - G z + z - v ≤ 1 - v :=
        bracket_le_one_sub_v hG_mono hG_slope hu1_0 hu1_le_1 hz0 hz_le_1
      have h_br2 : G z - G u1 + u1 - v ≤ 1 - v :=
        bracket_le_one_sub_v hG_mono hG_slope hz0 hz_le_1 hu1_0 hu1_le_1
      have h_z_term0 : (1 - x1) * (G z1 - G z) ≤ x1 * (z - v) := by simpa using h_z_term
      have hnonneg1 : 0 ≤ (1 - x1) * (G z1 - G z) := mul_nonneg h1x1_pos.le (sub_nonneg.mpr hGz_mono)
      have hbr1_mul : x1 * (G u1 - G z + z - v) ≤ x1 * (1 - v) :=
        mul_le_mul_of_nonneg_left h_br1 hx1_nonneg
      have hbr2_mul : x1 * (G z - G u1 + u1 - v) ≤ x1 * (1 - v) :=
        mul_le_mul_of_nonneg_left h_br2 hx1_nonneg
      have hu1_sub_v : 0 ≤ x1 * (u1 - v) := mul_nonneg hx1_nonneg (sub_nonneg.mpr hu1_ge_v)
      rw [abs_le]
      constructor <;> linarith
    · have hx1_zero : x1 = 0 := le_antisymm (not_lt.mp hx1_pos) hx1_nonneg
      subst hx1_zero
      simp [z, z1]

end Proof_clm_gain_potential_lipschitz

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_gain_potential_lipschitz (h_lem_4_2 : S_lem_4_2) : S_clm_gain_potential_lipschitz := by
  clear h_lem_4_2
  intro t η ht0 _ht1 hη v hv T hT τ e q hq x x1 hx0 hxx1 hx1t
  rcases hv with ⟨k, hk, rfl⟩
  obtain ⟨hv0, hv1⟩ := Proof_clm_gain_potential_lipschitz.meshPoint_mem_Icc hk
  have hZ : ∀ x₀ : ℝ,
      smoothedControl t x₀ η (1 - meshPoint k) =
        smoothedControlBreakpoint t x₀ η (meshPoint k) :=
    fun x₀ => Proof_clm_gain_potential_lipschitz.smoothedControl_one_sub_meshPoint hk
  have hgain := Proof_clm_gain_potential_lipschitz.gain_lipschitz
    (t := t) hη.1 hv0 hv1 hx0 hxx1.le
  have hTq := hT.2.2 τ e q hq
  have hG_mono : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → T.eval τ e q a ≤ T.eval τ e q b := by
    intro a b ha hab hb
    linarith [(hTq.2.2 a b ha hab hb).1]
  have hG_slope : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
      T.eval τ e q b - T.eval τ e q a ≤ b - a :=
    fun a b ha hab hb => (hTq.2.2 a b ha hab hb).2
  have hpot := Proof_clm_gain_potential_lipschitz.potential_lipschitz
    ht0 hη.1 hv0 hv1 hx0 hxx1.le hx1t hG_mono hG_slope
  dsimp only
  simp only [hZ]
  refine ⟨hgain.1, hgain.2, ?_⟩
  simpa [Proof_clm_gain_potential_lipschitz.P1] using hpot

end UL
