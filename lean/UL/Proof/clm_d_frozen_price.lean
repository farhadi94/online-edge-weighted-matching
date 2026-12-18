import UL.Stmt.clm_d_frozen_price
import UL.Stmt.lem_7_1
import UL.Stmt.lem_8_1
import UL.Stmt.lem_8_2
set_option autoImplicit false

namespace UL

namespace Proof_clm_d_frozen_price_Race2

open ClmDFrozenPrice

/-! ### Grid box elementary bounds -/

lemma frozenGridSpacing_cast :
    (frozenGridSpacing : ℝ) = (1 : ℝ) / 10 ^ 9 := by
  unfold frozenGridSpacing
  norm_num

lemma frozenGridSpacing_pos : (0 : ℝ) < (frozenGridSpacing : ℝ) := by
  rw [frozenGridSpacing_cast]
  norm_num

lemma frozenMinH_cast : (frozenMinH : ℝ) = (9 : ℝ) / 100 := by
  unfold frozenMinH
  norm_num

lemma frozenMinH_pos : (0 : ℝ) < (frozenMinH : ℝ) := by
  rw [frozenMinH_cast]
  norm_num

lemma frozenDelta_cast : (frozenDelta : ℝ) = (49 : ℝ) / 100 := by
  unfold frozenDelta
  norm_num

lemma frozenDelta_pos : (0 : ℝ) < (frozenDelta : ℝ) := by
  rw [frozenDelta_cast]
  norm_num

lemma box_H0_lower (b : FrozenGridBox) : (frozenMinH : ℝ) ≤ (b.H0 : ℝ) := by
  have h : frozenMinH ≤ b.H0 := by
    unfold FrozenGridBox.H0 frozenGridSpacing
    have h0 : (0 : ℚ) ≤ (b.hIdx.val : ℚ) := Nat.cast_nonneg _
    nlinarith
  exact_mod_cast h

lemma box_H0_nonneg_q (b : FrozenGridBox) : (0 : ℚ) ≤ b.H0 := by
  unfold FrozenGridBox.H0 frozenMinH frozenGridSpacing
  have h0 : (0 : ℚ) ≤ (b.hIdx.val : ℚ) := Nat.cast_nonneg _
  nlinarith

lemma box_H0_nonneg (b : FrozenGridBox) : (0 : ℝ) ≤ (b.H0 : ℝ) := by
  exact_mod_cast box_H0_nonneg_q b

lemma box_H1_eq (b : FrozenGridBox) :
    (b.H1 : ℝ) = (b.H0 : ℝ) + (frozenGridSpacing : ℝ) := by
  unfold FrozenGridBox.H1
  push_cast
  ring

lemma box_H1_le_one (b : FrozenGridBox) : (b.H1 : ℝ) ≤ 1 := by
  have hlt : b.hIdx.val + 1 ≤ 910000000 := b.hIdx.isLt
  have hq : b.H1 ≤ 1 := by
    unfold FrozenGridBox.H1 FrozenGridBox.H0 frozenMinH frozenGridSpacing
    have hnat : ((b.hIdx.val : ℚ) + 1) ≤ (910000000 : ℚ) := by exact_mod_cast hlt
    linarith
  exact_mod_cast hq

lemma box_H0_le_one (b : FrozenGridBox) : (b.H0 : ℝ) ≤ 1 := by
  have h1 := box_H1_le_one b
  rw [box_H1_eq] at h1
  linarith [frozenGridSpacing_pos]

lemma box_U0_nonneg (b : FrozenGridBox) : (0 : ℝ) ≤ (b.U0 : ℝ) := by
  unfold FrozenGridBox.U0
  push_cast
  exact mul_nonneg (Nat.cast_nonneg _) frozenGridSpacing_pos.le

lemma box_U1_eq (b : FrozenGridBox) :
    (b.U1 : ℝ) = (b.U0 : ℝ) + (frozenGridSpacing : ℝ) := by
  unfold FrozenGridBox.U1
  push_cast
  ring

lemma box_U1_le_one (b : FrozenGridBox) : (b.U1 : ℝ) ≤ 1 := by
  have hlt : b.uIdx.val + 1 ≤ 1000000000 := b.uIdx.isLt
  have hq : b.U1 ≤ 1 := by
    unfold FrozenGridBox.U1 FrozenGridBox.U0 frozenGridSpacing
    have hnat : ((b.uIdx.val : ℚ) + 1) ≤ (1000000000 : ℚ) := by exact_mod_cast hlt
    linarith
  exact_mod_cast hq

lemma box_U0_le_one (b : FrozenGridBox) : (b.U0 : ℝ) ≤ 1 := by
  have h1 := box_U1_le_one b
  rw [box_U1_eq] at h1
  linarith [frozenGridSpacing_pos]

/-! ### Part 1: Sum of frozen price curve over any profile in a box is ≥ 1 -/

lemma part1 {ι : Type*} [Fintype ι] (tr : FrozenLayerTriple) (b : FrozenGridBox)
    (L : ℝ × ℝ → ℝ × ℝ) (d : ι → ℝ) (H U V : ℝ)
    (hg : 0 ≤ tr.g) (hν : 0 ≤ tr.ν)
    (hd : d ∈ stdSimplex ℝ ι)
    (hU : U = excess d ((tr.g : ℝ) * H))
    (hV : V = excess d H)
    (hVU : V = (tr.wbar : ℝ) - (tr.ν : ℝ) * U)
    (hmem : b.mem H U) :
    1 ≤ ∑ j : ι, frozenPriceCurve tr b L (d j) := by
  have hsum_d : ∑ j : ι, d j = 1 := hd.2
  have hgR : (0 : ℝ) ≤ (tr.g : ℝ) := by exact_mod_cast hg
  have hνR : (0 : ℝ) ≤ (tr.ν : ℝ) := by exact_mod_cast hν
  rcases hmem with ⟨hH0, _hH1, hU0, hU1⟩
  set l1 : ℝ := max (L ((b.H0 : ℝ), (b.U0 : ℝ))).1 0
  set l2 : ℝ := max (L ((b.H0 : ℝ), (b.U0 : ℝ))).2 0
  have hl1 : 0 ≤ l1 := le_max_right _ _
  have hl2 : 0 ≤ l2 := le_max_right _ _
  have hterm : ∀ j : ι,
      d j + (l1 * (max (d j - (tr.g : ℝ) * (b.H0 : ℝ)) 0 - d j * (b.U0 : ℝ)) +
        l2 * (max (d j - (b.H0 : ℝ)) 0 - d j * ((tr.wbar : ℝ) - (tr.ν : ℝ) * (b.U1 : ℝ)))) ≤
      frozenPriceCurve tr b L (d j) := fun j => by
    unfold frozenPriceCurve movingPriceEval frozenLPlus frozenD movingPriceD
    exact le_max_right _ _
  have hsum_le : ∑ j : ι,
      (d j + (l1 * (max (d j - (tr.g : ℝ) * (b.H0 : ℝ)) 0 - d j * (b.U0 : ℝ)) +
        l2 * (max (d j - (b.H0 : ℝ)) 0 - d j * ((tr.wbar : ℝ) - (tr.ν : ℝ) * (b.U1 : ℝ))))) ≤
      ∑ j : ι, frozenPriceCurve tr b L (d j) :=
    Finset.sum_le_sum (fun j _ => hterm j)
  have hsum_eq : ∑ j : ι,
      (d j + (l1 * (max (d j - (tr.g : ℝ) * (b.H0 : ℝ)) 0 - d j * (b.U0 : ℝ)) +
        l2 * (max (d j - (b.H0 : ℝ)) 0 - d j * ((tr.wbar : ℝ) - (tr.ν : ℝ) * (b.U1 : ℝ))))) =
      1 + l1 * (excess d ((tr.g : ℝ) * (b.H0 : ℝ)) - (b.U0 : ℝ)) +
        l2 * (excess d (b.H0 : ℝ) - ((tr.wbar : ℝ) - (tr.ν : ℝ) * (b.U1 : ℝ))) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hsum_d, one_mul, excess]
    ring
  have h1 : (b.U0 : ℝ) ≤ excess d ((tr.g : ℝ) * (b.H0 : ℝ)) := by
    calc (b.U0 : ℝ) ≤ U := hU0
      _ = ∑ j : ι, max (d j - (tr.g : ℝ) * H) 0 := hU
      _ ≤ ∑ j : ι, max (d j - (tr.g : ℝ) * (b.H0 : ℝ)) 0 := by
          apply Finset.sum_le_sum
          intro j _
          exact max_le_max_right 0 (by nlinarith)
  have h2 : (tr.wbar : ℝ) - (tr.ν : ℝ) * (b.U1 : ℝ) ≤ excess d (b.H0 : ℝ) := by
    calc (tr.wbar : ℝ) - (tr.ν : ℝ) * (b.U1 : ℝ)
        ≤ (tr.wbar : ℝ) - (tr.ν : ℝ) * U := by nlinarith
      _ = V := hVU.symm
      _ = ∑ j : ι, max (d j - H) 0 := hV
      _ ≤ ∑ j : ι, max (d j - (b.H0 : ℝ)) 0 := by
          apply Finset.sum_le_sum
          intro j _
          exact max_le_max_right 0 (by linarith)
  have hp1 : 0 ≤ l1 * (excess d ((tr.g : ℝ) * (b.H0 : ℝ)) - (b.U0 : ℝ)) :=
    mul_nonneg hl1 (sub_nonneg.mpr h1)
  have hp2 : 0 ≤ l2 * (excess d (b.H0 : ℝ) - ((tr.wbar : ℝ) - (tr.ν : ℝ) * (b.U1 : ℝ))) :=
    mul_nonneg hl2 (sub_nonneg.mpr h2)
  linarith

/-! ### Part 2: Numerical bound -/

lemma part2 :
    40 * (2 + 1 / (frozenMinH : ℝ)) * (frozenGridSpacing : ℝ) < (1 : ℝ) / 10 ^ 6 := by
  rw [frozenMinH_cast, frozenGridSpacing_cast]
  norm_num

/-! ### Part 3: Approximation, averaging, and interval bounds -/

lemma abs_max_zero_sub_nonneg {a b : ℝ} (hb : 0 ≤ b) :
    |max a 0 - b| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left ha]

lemma normalized_hinge_diff {c H0 H t ζ : ℝ}
    (hc : 0 ≤ c) (hH0_pos : 0 < H0) (hH0_le : H0 ≤ H) (hH_diff : H - H0 ≤ ζ)
    (ht : 0 < t) :
    |max (t - c * H0) 0 / t - max (t - c * H) 0 / t| ≤ ζ / H0 := by
  have hmono : max (t - c * H) 0 ≤ max (t - c * H0) 0 :=
    max_le_max_right 0 (by nlinarith)
  have hnonneg : 0 ≤ max (t - c * H0) 0 / t - max (t - c * H) 0 / t :=
    sub_nonneg.mpr (div_le_div_of_nonneg_right hmono ht.le)
  rw [abs_of_nonneg hnonneg, ← sub_div]
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hζ : 0 ≤ ζ := by linarith
    simp [div_nonneg hζ hH0_pos.le]
  · rcases le_or_gt t (c * H0) with hle | hlt
    · have h1 : max (t - c * H0) 0 = 0 := max_eq_right (by linarith)
      have h2 : max (t - c * H) 0 = 0 := max_eq_right (by nlinarith)
      rw [h1, h2, sub_self, zero_div]
      exact div_nonneg (by linarith) hH0_pos.le
    · have hdiff : max (t - c * H0) 0 - max (t - c * H) 0 ≤ c * (H - H0) := by
        rw [max_eq_left (by linarith)]
        have : t - c * H ≤ max (t - c * H) 0 := le_max_left _ _
        linarith
      have h1 : (max (t - c * H0) 0 - max (t - c * H) 0) / t ≤ (c * ζ) / t := by
        apply div_le_div_of_nonneg_right _ ht.le
        calc max (t - c * H0) 0 - max (t - c * H) 0
            ≤ c * (H - H0) := hdiff
          _ ≤ c * ζ := by nlinarith
      have hζ : 0 ≤ ζ := by linarith
      have hcH0 : 0 < c * H0 := mul_pos hc_pos hH0_pos
      have h2 : (c * ζ) / t ≤ (c * ζ) / (c * H0) := by
        rw [div_le_div_iff₀ ht hcH0]
        exact mul_le_mul_of_nonneg_left hlt.le (mul_nonneg hc_pos.le hζ)
      have h3 : (c * ζ) / (c * H0) = ζ / H0 := by
        field_simp [hc_pos.ne']
      linarith

lemma abs_max_left_sub_le (a x y : ℝ) : |max a x - max a y| ≤ |x - y| := by
  rcases le_total a x with hx | hx <;> rcases le_total a y with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_right hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]
    exact abs_nonneg _

lemma approx_dot_bound (tr : FrozenLayerTriple) (b : FrozenGridBox) (L : FrozenAffineL ℝ)
    (H U : ℝ)
    (hg : 0 ≤ tr.g) (hν0 : 0 ≤ tr.ν) (hν1 : tr.ν ≤ 1)
    (hνw : tr.ν ≤ tr.wbar) (hw1 : tr.wbar ≤ 1)
    (hmem : b.mem H U) (hLnorm : L.l1Norm ≤ 40)
    (hL1 : 0 ≤ (L.eval (H, U)).1) (hL2 : 0 ≤ (L.eval (H, U)).2)
    (t : ℝ) (ht : 0 < t) :
    |(t + dot (frozenLPlus L.eval b) (frozenD tr b t)) / t -
      (t + dot (L.eval (H, U)) (unfrozenD tr H U t)) / t| ≤
      40 * (2 + 1 / (frozenMinH : ℝ)) * (frozenGridSpacing : ℝ) := by
  rcases hmem with ⟨hH0_le, hH_le1, hU0_le, hU_le1⟩
  set ζ : ℝ := (frozenGridSpacing : ℝ)
  set H0 : ℝ := (b.H0 : ℝ)
  set U0 : ℝ := (b.U0 : ℝ)
  set U1 : ℝ := (b.U1 : ℝ)
  have hζ_pos : 0 < ζ := frozenGridSpacing_pos
  have hH_diff : H - H0 ≤ ζ := by
    have := box_H1_eq b
    linarith
  have hU_diff0 : U - U0 ≤ ζ := by
    have := box_U1_eq b
    linarith
  have hU_diff1 : U1 - U ≤ ζ := by
    have := box_U1_eq b
    linarith
  have hH0_min : (frozenMinH : ℝ) ≤ H0 := box_H0_lower b
  have hH0_pos : 0 < H0 := lt_of_lt_of_le frozenMinH_pos hH0_min
  have hH0_nonneg : 0 ≤ H0 := hH0_pos.le
  have hH0_le_one : H0 ≤ 1 := box_H0_le_one b
  have hU0_nonneg : 0 ≤ U0 := box_U0_nonneg b
  have hU0_le_one : U0 ≤ 1 := box_U0_le_one b
  have hU_nonneg : 0 ≤ U := le_trans hU0_nonneg hU0_le
  have hU_le_one : U ≤ 1 := le_trans hU_le1 (box_U1_le_one b)
  have hH_nonneg : 0 ≤ H := le_trans hH0_nonneg hH0_le
  have hgR : (0 : ℝ) ≤ (tr.g : ℝ) := by exact_mod_cast hg
  have hν0R : (0 : ℝ) ≤ (tr.ν : ℝ) := by exact_mod_cast hν0
  have hν1R : (tr.ν : ℝ) ≤ 1 := by exact_mod_cast hν1
  have hνwR : (tr.ν : ℝ) ≤ (tr.wbar : ℝ) := by exact_mod_cast hνw
  have hw1R : (tr.wbar : ℝ) ≤ 1 := by exact_mod_cast hw1
  set l := L.eval (H, U)
  set l0 := L.eval (H0, U0)
  set lt := frozenLPlus L.eval b
  set D := unfrozenD tr H U t
  set Dt := frozenD tr b t
  -- Bound |lt.1| + |lt.2| ≤ 40
  have hlt1_le : |lt.1| ≤ |L.α₀| + |L.αH| + |L.αU| := by
    have hlt1_nn : 0 ≤ lt.1 := le_max_right _ _
    rw [abs_of_nonneg hlt1_nn]
    calc lt.1 = max l0.1 0 := rfl
      _ ≤ |l0.1| := by
          rcases le_total l0.1 0 with h | h
          · rw [max_eq_right h]; exact abs_nonneg _
          · rw [max_eq_left h]; exact le_abs_self _
      _ = |L.α₀ + L.αH * H0 + L.αU * U0| := rfl
      _ ≤ |L.α₀ + L.αH * H0| + |L.αU * U0| := abs_add_le _ _
      _ ≤ (|L.α₀| + |L.αH * H0|) + |L.αU * U0| := by linarith [abs_add_le L.α₀ (L.αH * H0)]
      _ = |L.α₀| + |L.αH| * |H0| + |L.αU| * |U0| := by rw [abs_mul, abs_mul]
      _ ≤ |L.α₀| + |L.αH| * 1 + |L.αU| * 1 := by
          rw [abs_of_nonneg hH0_nonneg, abs_of_nonneg hU0_nonneg]
          gcongr
      _ = |L.α₀| + |L.αH| + |L.αU| := by ring
  have hlt2_le : |lt.2| ≤ |L.β₀| + |L.βH| + |L.βU| := by
    have hlt2_nn : 0 ≤ lt.2 := le_max_right _ _
    rw [abs_of_nonneg hlt2_nn]
    calc lt.2 = max l0.2 0 := rfl
      _ ≤ |l0.2| := by
          rcases le_total l0.2 0 with h | h
          · rw [max_eq_right h]; exact abs_nonneg _
          · rw [max_eq_left h]; exact le_abs_self _
      _ = |L.β₀ + L.βH * H0 + L.βU * U0| := rfl
      _ ≤ |L.β₀ + L.βH * H0| + |L.βU * U0| := abs_add_le _ _
      _ ≤ (|L.β₀| + |L.βH * H0|) + |L.βU * U0| := by linarith [abs_add_le L.β₀ (L.βH * H0)]
      _ = |L.β₀| + |L.βH| * |H0| + |L.βU| * |U0| := by rw [abs_mul, abs_mul]
      _ ≤ |L.β₀| + |L.βH| * 1 + |L.βU| * 1 := by
          rw [abs_of_nonneg hH0_nonneg, abs_of_nonneg hU0_nonneg]
          gcongr
      _ = |L.β₀| + |L.βH| + |L.βU| := by ring
  have hlt_sum : |lt.1| + |lt.2| ≤ 40 := by
    have hnorm : |L.α₀| + |L.αH| + |L.αU| + |L.β₀| + |L.βH| + |L.βU| ≤ 40 := hLnorm
    linarith
  -- Bound |lt.1 - l.1| + |lt.2 - l.2| ≤ 40 * ζ
  have hdl1 : |lt.1 - l.1| ≤ (|L.αH| + |L.αU|) * ζ := by
    have hstep := abs_max_zero_sub_nonneg (a := l0.1) (b := l.1) hL1
    have heq : l0.1 - l.1 = L.αH * (H0 - H) + L.αU * (U0 - U) := by
      simp only [l0, l, FrozenAffineL.eval]; ring
    calc |lt.1 - l.1| ≤ |l0.1 - l.1| := hstep
      _ = |L.αH * (H0 - H) + L.αU * (U0 - U)| := by rw [heq]
      _ ≤ |L.αH * (H0 - H)| + |L.αU * (U0 - U)| := abs_add_le _ _
      _ = |L.αH| * |H0 - H| + |L.αU| * |U0 - U| := by rw [abs_mul, abs_mul]
      _ ≤ |L.αH| * ζ + |L.αU| * ζ := by
          have h1 : |H0 - H| ≤ ζ := by rw [abs_of_nonpos (by linarith)]; linarith
          have h2 : |U0 - U| ≤ ζ := by rw [abs_of_nonpos (by linarith)]; linarith
          gcongr
      _ = (|L.αH| + |L.αU|) * ζ := by ring
  have hdl2 : |lt.2 - l.2| ≤ (|L.βH| + |L.βU|) * ζ := by
    have hstep := abs_max_zero_sub_nonneg (a := l0.2) (b := l.2) hL2
    have heq : l0.2 - l.2 = L.βH * (H0 - H) + L.βU * (U0 - U) := by
      simp only [l0, l, FrozenAffineL.eval]; ring
    calc |lt.2 - l.2| ≤ |l0.2 - l.2| := hstep
      _ = |L.βH * (H0 - H) + L.βU * (U0 - U)| := by rw [heq]
      _ ≤ |L.βH * (H0 - H)| + |L.βU * (U0 - U)| := abs_add_le _ _
      _ = |L.βH| * |H0 - H| + |L.βU| * |U0 - U| := by rw [abs_mul, abs_mul]
      _ ≤ |L.βH| * ζ + |L.βU| * ζ := by
          have h1 : |H0 - H| ≤ ζ := by rw [abs_of_nonpos (by linarith)]; linarith
          have h2 : |U0 - U| ≤ ζ := by rw [abs_of_nonpos (by linarith)]; linarith
          gcongr
      _ = (|L.βH| + |L.βU|) * ζ := by ring
  have hdl_sum : |lt.1 - l.1| + |lt.2 - l.2| ≤ 40 * ζ := by
    have h1 : |L.αH| + |L.αU| + |L.βH| + |L.βU| ≤ L.l1Norm := by
      unfold FrozenAffineL.l1Norm
      linarith only [abs_nonneg L.α₀, abs_nonneg L.β₀]
    calc |lt.1 - l.1| + |lt.2 - l.2|
        ≤ (|L.αH| + |L.αU|) * ζ + (|L.βH| + |L.βU|) * ζ := add_le_add hdl1 hdl2
      _ = (|L.αH| + |L.αU| + |L.βH| + |L.βU|) * ζ := by ring
      _ ≤ 40 * ζ := mul_le_mul_of_nonneg_right (le_trans h1 hLnorm) hζ_pos.le
  -- Bound |D.1 / t| ≤ 1 and |D.2 / t| ≤ 1
  have hD1_bound : |D.1 / t| ≤ 1 := by
    have heq : D.1 / t = max (t - (tr.g : ℝ) * H) 0 / t - U := by
      simp only [D, unfrozenD, movingPriceD]
      field_simp [ht.ne']
    have hq_nn : 0 ≤ max (t - (tr.g : ℝ) * H) 0 / t :=
      div_nonneg (le_max_right _ _) ht.le
    have hq_le : max (t - (tr.g : ℝ) * H) 0 / t ≤ 1 := by
      rw [div_le_one ht]
      exact max_le (sub_le_self t (mul_nonneg hgR hH_nonneg)) ht.le
    rw [heq, abs_le]
    constructor <;> linarith only [hq_nn, hq_le, hU_nonneg, hU_le_one]
  have hD2_bound : |D.2 / t| ≤ 1 := by
    have heq : D.2 / t = max (t - H) 0 / t - ((tr.wbar : ℝ) - (tr.ν : ℝ) * U) := by
      simp only [D, unfrozenD, movingPriceD]
      field_simp [ht.ne']
    have hq_nn : 0 ≤ max (t - H) 0 / t :=
      div_nonneg (le_max_right _ _) ht.le
    have hq_le : max (t - H) 0 / t ≤ 1 := by
      rw [div_le_one ht]
      exact max_le (sub_le_self t hH_nonneg) ht.le
    have hV_nn : 0 ≤ (tr.wbar : ℝ) - (tr.ν : ℝ) * U := by
      have hmul : (tr.ν : ℝ) * U ≤ (tr.ν : ℝ) * 1 := mul_le_mul_of_nonneg_left hU_le_one hν0R
      linarith only [hmul, hνwR]
    have hV_le : (tr.wbar : ℝ) - (tr.ν : ℝ) * U ≤ 1 := by
      have hmul : 0 ≤ (tr.ν : ℝ) * U := mul_nonneg hν0R hU_nonneg
      linarith only [hmul, hw1R]
    rw [heq, abs_le]
    constructor <;> linarith only [hq_nn, hq_le, hV_nn, hV_le]
  -- Bound |Dt.1 / t - D.1 / t| and |Dt.2 / t - D.2 / t|
  have hinv_le : ζ / H0 ≤ (1 / (frozenMinH : ℝ)) * ζ := by
    have hrew : (1 / (frozenMinH : ℝ)) * ζ = ζ / (frozenMinH : ℝ) := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_left hζ_pos.le frozenMinH_pos hH0_min
  have hDt1 : |Dt.1 / t - D.1 / t| ≤ (1 + 1 / (frozenMinH : ℝ)) * ζ := by
    have heq : Dt.1 / t - D.1 / t =
        (max (t - (tr.g : ℝ) * H0) 0 / t - max (t - (tr.g : ℝ) * H) 0 / t) + (U - U0) := by
      simp only [Dt, D, frozenD, unfrozenD, movingPriceD]
      field_simp [ht.ne']
      ring
    rw [heq]
    have hh := normalized_hinge_diff hgR hH0_pos hH0_le hH_diff ht
    have hu : |U - U0| ≤ ζ := by rw [abs_of_nonneg (sub_nonneg.mpr hU0_le)]; exact hU_diff0
    calc |max (t - (tr.g : ℝ) * H0) 0 / t - max (t - (tr.g : ℝ) * H) 0 / t + (U - U0)|
        ≤ |max (t - (tr.g : ℝ) * H0) 0 / t - max (t - (tr.g : ℝ) * H) 0 / t| + |U - U0| :=
          abs_add_le _ _
      _ ≤ ζ / H0 + ζ := add_le_add hh hu
      _ ≤ (1 / (frozenMinH : ℝ)) * ζ + ζ := add_le_add hinv_le le_rfl
      _ = (1 + 1 / (frozenMinH : ℝ)) * ζ := by ring
  have hDt2 : |Dt.2 / t - D.2 / t| ≤ (1 + 1 / (frozenMinH : ℝ)) * ζ := by
    have heq : Dt.2 / t - D.2 / t =
        (max (t - 1 * H0) 0 / t - max (t - 1 * H) 0 / t) + (tr.ν : ℝ) * (U1 - U) := by
      simp only [Dt, D, frozenD, unfrozenD, movingPriceD, one_mul]
      field_simp [ht.ne']
      ring
    rw [heq]
    have hh := normalized_hinge_diff (c := 1) (by norm_num) hH0_pos hH0_le hH_diff ht
    have hu : |(tr.ν : ℝ) * (U1 - U)| ≤ ζ := by
      have hdiff_nn : 0 ≤ U1 - U := sub_nonneg.mpr hU_le1
      rw [abs_of_nonneg (mul_nonneg hν0R hdiff_nn)]
      calc (tr.ν : ℝ) * (U1 - U) ≤ 1 * (U1 - U) := mul_le_mul_of_nonneg_right hν1R hdiff_nn
        _ = U1 - U := one_mul _
        _ ≤ ζ := hU_diff1
    calc |max (t - 1 * H0) 0 / t - max (t - 1 * H) 0 / t + (tr.ν : ℝ) * (U1 - U)|
        ≤ |max (t - 1 * H0) 0 / t - max (t - 1 * H) 0 / t| + |(tr.ν : ℝ) * (U1 - U)| :=
          abs_add_le _ _
      _ ≤ ζ / H0 + ζ := add_le_add hh hu
      _ ≤ (1 / (frozenMinH : ℝ)) * ζ + ζ := add_le_add hinv_le le_rfl
      _ = (1 + 1 / (frozenMinH : ℝ)) * ζ := by ring
  -- Combine via telescoping identity
  have hid : (t + dot lt Dt) / t - (t + dot l D) / t =
      lt.1 * (Dt.1 / t - D.1 / t) + lt.2 * (Dt.2 / t - D.2 / t) +
      (lt.1 - l.1) * (D.1 / t) + (lt.2 - l.2) * (D.2 / t) := by
    unfold dot
    field_simp [ht.ne']
    ring
  rw [hid]
  have htri : |lt.1 * (Dt.1 / t - D.1 / t) + lt.2 * (Dt.2 / t - D.2 / t) +
      (lt.1 - l.1) * (D.1 / t) + (lt.2 - l.2) * (D.2 / t)| ≤
      |lt.1| * |Dt.1 / t - D.1 / t| + |lt.2| * |Dt.2 / t - D.2 / t| +
      |lt.1 - l.1| * |D.1 / t| + |lt.2 - l.2| * |D.2 / t| := by
    calc |lt.1 * (Dt.1 / t - D.1 / t) + lt.2 * (Dt.2 / t - D.2 / t) +
            (lt.1 - l.1) * (D.1 / t) + (lt.2 - l.2) * (D.2 / t)|
        ≤ |lt.1 * (Dt.1 / t - D.1 / t) + lt.2 * (Dt.2 / t - D.2 / t) +
            (lt.1 - l.1) * (D.1 / t)| + |(lt.2 - l.2) * (D.2 / t)| := abs_add_le _ _
      _ ≤ (|lt.1 * (Dt.1 / t - D.1 / t) + lt.2 * (Dt.2 / t - D.2 / t)| +
            |(lt.1 - l.1) * (D.1 / t)|) + |(lt.2 - l.2) * (D.2 / t)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ (|lt.1 * (Dt.1 / t - D.1 / t)| + |lt.2 * (Dt.2 / t - D.2 / t)|) +
            |(lt.1 - l.1) * (D.1 / t)| + |(lt.2 - l.2) * (D.2 / t)| := by
          gcongr; exact abs_add_le _ _
      _ = _ := by simp only [abs_mul]
  have hm1 : |lt.1| * |Dt.1 / t - D.1 / t| ≤ |lt.1| * ((1 + 1 / (frozenMinH : ℝ)) * ζ) :=
    mul_le_mul_of_nonneg_left hDt1 (abs_nonneg _)
  have hm2 : |lt.2| * |Dt.2 / t - D.2 / t| ≤ |lt.2| * ((1 + 1 / (frozenMinH : ℝ)) * ζ) :=
    mul_le_mul_of_nonneg_left hDt2 (abs_nonneg _)
  have hm3 : |lt.1 - l.1| * |D.1 / t| ≤ |lt.1 - l.1| * 1 :=
    mul_le_mul_of_nonneg_left hD1_bound (abs_nonneg _)
  have hm4 : |lt.2 - l.2| * |D.2 / t| ≤ |lt.2 - l.2| * 1 :=
    mul_le_mul_of_nonneg_left hD2_bound (abs_nonneg _)
  have hcoef_nn : 0 ≤ (1 + 1 / (frozenMinH : ℝ)) * ζ :=
    mul_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_one frozenMinH_pos.le)) hζ_pos.le
  calc |lt.1 * (Dt.1 / t - D.1 / t) + lt.2 * (Dt.2 / t - D.2 / t) +
          (lt.1 - l.1) * (D.1 / t) + (lt.2 - l.2) * (D.2 / t)|
      ≤ |lt.1| * |Dt.1 / t - D.1 / t| + |lt.2| * |Dt.2 / t - D.2 / t| +
        |lt.1 - l.1| * |D.1 / t| + |lt.2 - l.2| * |D.2 / t| := htri
    _ ≤ (|lt.1| + |lt.2|) * ((1 + 1 / (frozenMinH : ℝ)) * ζ) +
        (|lt.1 - l.1| + |lt.2 - l.2|) := by
        have ha : |lt.1| * |Dt.1 / t - D.1 / t| + |lt.2| * |Dt.2 / t - D.2 / t| ≤
            (|lt.1| + |lt.2|) * ((1 + 1 / (frozenMinH : ℝ)) * ζ) := by
          calc _ ≤ |lt.1| * ((1 + 1 / (frozenMinH : ℝ)) * ζ) +
                   |lt.2| * ((1 + 1 / (frozenMinH : ℝ)) * ζ) := add_le_add hm1 hm2
            _ = _ := by ring
        have hb : |lt.1 - l.1| * |D.1 / t| + |lt.2 - l.2| * |D.2 / t| ≤
            |lt.1 - l.1| + |lt.2 - l.2| := by
          calc _ ≤ |lt.1 - l.1| * 1 + |lt.2 - l.2| * 1 := add_le_add hm3 hm4
            _ = _ := by ring
        linarith only [ha, hb]
    _ ≤ 40 * ((1 + 1 / (frozenMinH : ℝ)) * ζ) + 40 * ζ :=
        add_le_add (mul_le_mul_of_nonneg_right hlt_sum hcoef_nn) hdl_sum
    _ = 40 * (2 + 1 / (frozenMinH : ℝ)) * ζ := by ring

lemma double_sum_dot_eq {K : Type*} (s : Finset K) (lam : K → ℝ)
    (L : FrozenAffineL ℝ) (z Dk : K → ℝ × ℝ) (H U : ℝ) (D : ℝ × ℝ)
    (hlam_sum : ∑ k ∈ s, lam k = 1)
    (hz1 : ∑ k ∈ s, lam k * (z k).1 = H)
    (hz2 : ∑ k ∈ s, lam k * (z k).2 = U)
    (hD1 : ∑ k ∈ s, lam k * (Dk k).1 = D.1)
    (hD2 : ∑ k ∈ s, lam k * (Dk k).2 = D.2) :
    ∑ i ∈ s, ∑ k ∈ s, (lam i * lam k) * dot (L.eval (z i)) (Dk k) =
      dot (L.eval (H, U)) D := by
  have hL1 : ∑ i ∈ s, lam i * (L.eval (z i)).1 = (L.eval (H, U)).1 := by
    simp only [FrozenAffineL.eval]
    have : ∀ i, lam i * (L.α₀ + L.αH * (z i).1 + L.αU * (z i).2) =
        L.α₀ * lam i + L.αH * (lam i * (z i).1) + L.αU * (lam i * (z i).2) := fun i => by ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hlam_sum, hz1, hz2]
    ring
  have hL2 : ∑ i ∈ s, lam i * (L.eval (z i)).2 = (L.eval (H, U)).2 := by
    simp only [FrozenAffineL.eval]
    have : ∀ i, lam i * (L.β₀ + L.βH * (z i).1 + L.βU * (z i).2) =
        L.β₀ * lam i + L.βH * (lam i * (z i).1) + L.βU * (lam i * (z i).2) := fun i => by ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hlam_sum, hz1, hz2]
    ring
  have hrew : ∀ i k, (lam i * lam k) * dot (L.eval (z i)) (Dk k) =
      (lam i * (L.eval (z i)).1) * (lam k * (Dk k).1) +
      (lam i * (L.eval (z i)).2) * (lam k * (Dk k).2) := fun i k => by
    unfold dot; ring
  simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hL1, hL2, hD1, hD2]
  rfl

lemma part3 (tr : FrozenLayerTriple) (b : FrozenGridBox) (L : FrozenAffineL ℝ) (H U : ℝ)
    (hg : 0 ≤ tr.g) (hν0 : 0 ≤ tr.ν) (hν1 : tr.ν ≤ 1)
    (hνw : tr.ν ≤ tr.wbar) (hw1 : tr.wbar ≤ 1)
    (hmem : b.mem H U) (hLnorm : L.l1Norm ≤ 40)
    (hL1 : 0 ≤ (L.eval (H, U)).1) (hL2 : 0 ≤ (L.eval (H, U)).2)
    (t : ℝ) (ht : 0 < t) :
    let B := fun x => unfrozenPriceCurve tr L.eval H U x
    let Btilde := fun x => frozenPriceCurve tr b L.eval x
    let Ltilde := frozenLPlus L.eval b
    let D := unfrozenD tr H U t
    let Dtilde := frozenD tr b t
    |Btilde t / t - B t / t| ≤ 40 * (2 + 1 / (frozenMinH : ℝ)) * (frozenGridSpacing : ℝ) ∧
    |(t + dot Ltilde Dtilde) / t - (t + dot (L.eval (H, U)) D) / t| ≤
      40 * (2 + 1 / (frozenMinH : ℝ)) * (frozenGridSpacing : ℝ) ∧
    (∀ {K : Type*} (s : Finset K) (lam : K → ℝ) (z : K → ℝ × ℝ) (Dk : K → ℝ × ℝ) (p : K → ℝ),
      (∀ k ∈ s, 0 ≤ lam k) →
      ∑ k ∈ s, lam k = 1 →
      (∑ k ∈ s, lam k * (z k).1 = H) →
      (∑ k ∈ s, lam k * (z k).2 = U) →
      (∑ k ∈ s, lam k * (Dk k).1 = D.1) →
      (∑ k ∈ s, lam k * (Dk k).2 = D.2) →
      (∀ k ∈ s, p k ≤ t / capM) →
      (∀ i ∈ s, ∀ k ∈ s,
        2 * t + dot (L.eval (z i)) (Dk k) + dot (L.eval (z k)) (Dk i) ≤
        p i + p k - (2 : ℝ) / 10 ^ 6 * t) →
      let pbar := ∑ k ∈ s, lam k * p k
      t + dot (L.eval (H, U)) D + (1 : ℝ) / 10 ^ 6 * t ≤ pbar ∧
      pbar ≤ t / capM ∧
      t + dot Ltilde Dtilde < pbar ∧
      (frozenDelta : ℝ) * t ≤ Btilde t ∧
      Btilde t ≤ t / capM ∧
      ((frozenDelta : ℝ) * t < Btilde t → Btilde t ≤ pbar) ∧
      (∀ pStar κ : ℝ, pbar ≤ pStar → (frozenDelta : ℝ) ≤ κ →
        ∀ b' ∈ Set.Icc ((frozenDelta : ℝ) * t) (Btilde t),
          b' ∈ Set.Icc ((frozenDelta : ℝ) * t) (κ * t) ∨ b' ∈ Set.Icc (κ * t) pStar)) := by
  intro B Btilde Ltilde D Dtilde
  have hdot_bound :
      |(t + dot Ltilde Dtilde) / t - (t + dot (L.eval (H, U)) D) / t| ≤
        40 * (2 + 1 / (frozenMinH : ℝ)) * (frozenGridSpacing : ℝ) :=
    approx_dot_bound tr b L H U hg hν0 hν1 hνw hw1 hmem hLnorm hL1 hL2 t ht
  have hmax_div : ∀ a c : ℝ, max a c / t = max (a / t) (c / t) := fun a c => by
    rcases le_total a c with h | h
    · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h ht.le)]
    · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h ht.le)]
  have hB_bound :
      |Btilde t / t - B t / t| ≤ 40 * (2 + 1 / (frozenMinH : ℝ)) * (frozenGridSpacing : ℝ) := by
    have hBt : Btilde t / t = max (frozenDelta : ℝ) ((t + dot Ltilde Dtilde) / t) := by
      simp only [Btilde, frozenPriceCurve, movingPriceEval, Ltilde, Dtilde, dot]
      rw [hmax_div, mul_div_cancel_right₀ _ ht.ne']
    have hBu : B t / t = max (frozenDelta : ℝ) ((t + dot (L.eval (H, U)) D) / t) := by
      simp only [B, unfrozenPriceCurve, movingPriceEval, D, dot]
      rw [hmax_div, mul_div_cancel_right₀ _ ht.ne']
    rw [hBt, hBu]
    exact le_trans (abs_max_left_sub_le _ _ _) hdot_bound
  refine ⟨hB_bound, hdot_bound, ?_⟩
  intro K s lam z Dk p hlam_nn hlam_sum hz1 hz2 hD1 hD2 hp_le hpair pbar
  have havg_ineq : t + dot (L.eval (H, U)) D + (1 : ℝ) / 10 ^ 6 * t ≤ pbar := by
    have hds : ∑ i ∈ s, ∑ k ∈ s, (lam i * lam k) *
        (2 * t + dot (L.eval (z i)) (Dk k) + dot (L.eval (z k)) (Dk i)) ≤
        ∑ i ∈ s, ∑ k ∈ s, (lam i * lam k) * (p i + p k - (2 : ℝ) / 10 ^ 6 * t) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (hpair i hi k hk)
        (mul_nonneg (hlam_nn i hi) (hlam_nn k hk))
    have hconst : ∀ c : ℝ, ∑ i ∈ s, ∑ k ∈ s, (lam i * lam k) * c = c := fun c => by
      calc ∑ i ∈ s, ∑ k ∈ s, (lam i * lam k) * c
          = ∑ i ∈ s, lam i * ((∑ k ∈ s, lam k) * c) := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro k _; ring
        _ = ∑ i ∈ s, lam i * c := by
            apply Finset.sum_congr rfl; intro i _
            rw [hlam_sum, one_mul]
        _ = (∑ i ∈ s, lam i) * c := (Finset.sum_mul s lam c).symm
        _ = c := by rw [hlam_sum, one_mul]
    have h1 : ∑ i ∈ s, ∑ k ∈ s, (lam i * lam k) * dot (L.eval (z i)) (Dk k) =
        dot (L.eval (H, U)) D :=
      double_sum_dot_eq s lam L z Dk H U D hlam_sum hz1 hz2 hD1 hD2
    have h2 : ∑ i ∈ s, ∑ k ∈ s, (lam i * lam k) * dot (L.eval (z k)) (Dk i) =
        dot (L.eval (H, U)) D := by
      rw [Finset.sum_comm]
      have : ∀ k i, (lam i * lam k) * dot (L.eval (z k)) (Dk i) =
          (lam k * lam i) * dot (L.eval (z k)) (Dk i) := fun k i => by ring
      simp_rw [this]
      exact double_sum_dot_eq s lam L z Dk H U D hlam_sum hz1 hz2 hD1 hD2
    have hlhs : ∑ i ∈ s, ∑ k ∈ s, (lam i * lam k) *
        (2 * t + dot (L.eval (z i)) (Dk k) + dot (L.eval (z k)) (Dk i)) =
        2 * t + 2 * dot (L.eval (H, U)) D := by
      have : ∀ i k, (lam i * lam k) *
          (2 * t + dot (L.eval (z i)) (Dk k) + dot (L.eval (z k)) (Dk i)) =
          (lam i * lam k) * (2 * t) + (lam i * lam k) * dot (L.eval (z i)) (Dk k) +
          (lam i * lam k) * dot (L.eval (z k)) (Dk i) := fun i k => by ring
      simp_rw [this, Finset.sum_add_distrib, hconst, h1, h2]
      ring
    have hpi : ∑ i ∈ s, ∑ k ∈ s, (lam i * lam k) * p i = pbar := by
      calc ∑ i ∈ s, ∑ k ∈ s, (lam i * lam k) * p i
          = ∑ i ∈ s, (lam i * p i) * (∑ k ∈ s, lam k) := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
        _ = pbar := by simp only [hlam_sum, mul_one, pbar]
    have hpk : ∑ i ∈ s, ∑ k ∈ s, (lam i * lam k) * p k = pbar := by
      rw [Finset.sum_comm]
      calc ∑ k ∈ s, ∑ i ∈ s, (lam i * lam k) * p k
          = ∑ k ∈ s, (lam k * p k) * (∑ i ∈ s, lam i) := by
            apply Finset.sum_congr rfl; intro k _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        _ = pbar := by simp only [hlam_sum, mul_one, pbar]
    have hrhs : ∑ i ∈ s, ∑ k ∈ s, (lam i * lam k) * (p i + p k - (2 : ℝ) / 10 ^ 6 * t) =
        2 * pbar - (2 : ℝ) / 10 ^ 6 * t := by
      have : ∀ i k, (lam i * lam k) * (p i + p k - (2 : ℝ) / 10 ^ 6 * t) =
          (lam i * lam k) * p i + (lam i * lam k) * p k -
          (lam i * lam k) * ((2 : ℝ) / 10 ^ 6 * t) := fun i k => by ring
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, hpi, hpk, hconst]
      ring
    rw [hlhs, hrhs] at hds
    linarith
  have hpbar_le : pbar ≤ t / capM := by
    calc pbar = ∑ k ∈ s, lam k * p k := rfl
      _ ≤ ∑ k ∈ s, lam k * (t / capM) :=
          Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (hp_le k hk) (hlam_nn k hk))
      _ = (∑ k ∈ s, lam k) * (t / capM) := (Finset.sum_mul s lam (t / capM)).symm
      _ = t / capM := by rw [hlam_sum, one_mul]
  have hlt_pbar : t + dot Ltilde Dtilde < pbar := by
    have h1 : (t + dot Ltilde Dtilde) / t - (t + dot (L.eval (H, U)) D) / t < (1 : ℝ) / 10 ^ 6 :=
      lt_of_le_of_lt ((le_abs_self _).trans hdot_bound) part2
    have h2 : (t + dot Ltilde Dtilde) - (t + dot (L.eval (H, U)) D) < (1 : ℝ) / 10 ^ 6 * t := by
      have hmul := mul_lt_mul_of_pos_right h1 ht
      have hrew : ((t + dot Ltilde Dtilde) / t - (t + dot (L.eval (H, U)) D) / t) * t =
          (t + dot Ltilde Dtilde) - (t + dot (L.eval (H, U)) D) := by
        field_simp [ht.ne']
      linarith
    linarith
  have hdelta_le_B : (frozenDelta : ℝ) * t ≤ Btilde t := by
    unfold Btilde frozenPriceCurve movingPriceEval
    exact le_max_left _ _
  have hB_le_cap : Btilde t ≤ t / capM := by
    show max ((frozenDelta : ℝ) * t) (t + dot Ltilde Dtilde) ≤ t / capM
    apply max_le
    · rw [frozenDelta_cast]
      unfold capM
      rw [le_div_iff₀ (by norm_num)]
      linarith only [ht]
    · linarith
  have hB_gt_le : (frozenDelta : ℝ) * t < Btilde t → Btilde t ≤ pbar := by
    intro hlt
    change max ((frozenDelta : ℝ) * t) (t + dot Ltilde Dtilde) ≤ pbar
    change (frozenDelta : ℝ) * t < max ((frozenDelta : ℝ) * t) (t + dot Ltilde Dtilde) at hlt
    rcases le_or_gt (t + dot Ltilde Dtilde) ((frozenDelta : ℝ) * t) with h | h
    · rw [max_eq_left h] at hlt
      exact absurd hlt (lt_irrefl _)
    · rw [max_eq_right h.le]
      exact hlt_pbar.le
  refine ⟨havg_ineq, hpbar_le, hlt_pbar, hdelta_le_B, hB_le_cap, hB_gt_le, ?_⟩
  intro pStar κ hpStar hκ b' hb'
  rcases hb' with ⟨hb_lo, hb_hi⟩
  rcases le_or_gt b' (κ * t) with hle | hlt
  · exact Or.inl ⟨hb_lo, hle⟩
  · right
    refine ⟨hlt.le, ?_⟩
    have hlt_B : (frozenDelta : ℝ) * t < Btilde t := by
      have h1 : (frozenDelta : ℝ) * t ≤ κ * t := mul_le_mul_of_nonneg_right hκ ht.le
      linarith
    have hB_le_pbar := hB_gt_le hlt_B
    linarith

/-! ### Part 4: Finite collection and unified piecewise linear convex curves -/

noncomputable def ratHingeCurve (c l₁ l₂ h₁ h₂ : ℚ) (t : ℝ) : ℝ :=
  max ((frozenDelta : ℝ) * t)
    ((c : ℝ) * t + (l₁ : ℝ) * max (t - (h₁ : ℝ)) 0 + (l₂ : ℝ) * max (t - (h₂ : ℝ)) 0)

lemma ratHingeCurve_zero {c l₁ l₂ h₁ h₂ : ℚ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) :
    ratHingeCurve c l₁ l₂ h₁ h₂ 0 = 0 := by
  have hh₁R : (0 : ℝ) ≤ (h₁ : ℝ) := by exact_mod_cast hh₁
  have hh₂R : (0 : ℝ) ≤ (h₂ : ℝ) := by exact_mod_cast hh₂
  unfold ratHingeCurve
  rw [mul_zero, mul_zero, zero_sub, zero_sub,
    max_eq_right (neg_nonpos.mpr hh₁R), max_eq_right (neg_nonpos.mpr hh₂R)]
  simp

lemma ratHingeCurve_ge_delta {c l₁ l₂ h₁ h₂ : ℚ} (t : ℝ) :
    (frozenDelta : ℝ) * t ≤ ratHingeCurve c l₁ l₂ h₁ h₂ t :=
  le_max_left _ _

lemma ratHingeCurve_continuous (c l₁ l₂ h₁ h₂ : ℚ) :
    Continuous (ratHingeCurve c l₁ l₂ h₁ h₂) := by
  unfold ratHingeCurve
  exact (continuous_const.mul continuous_id).max
    (((continuous_const.mul continuous_id).add
      (continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const))).add
      (continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)))

lemma ratHingeCurve_convexOn {c l₁ l₂ h₁ h₂ : ℚ} (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) :
    ConvexOn ℝ (Set.Ici 0) (ratHingeCurve c l₁ l₂ h₁ h₂) := by
  have hl₁R : (0 : ℝ) ≤ (l₁ : ℝ) := by exact_mod_cast hl₁
  have hl₂R : (0 : ℝ) ≤ (l₂ : ℝ) := by exact_mod_cast hl₂
  refine ⟨convex_Ici 0, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul, ratHingeCurve]
  have hhinge : ∀ h : ℝ, max (a * x + b * y - h) 0 ≤
      a * max (x - h) 0 + b * max (y - h) 0 := fun h => by
    apply max_le
    · have hx : x - h ≤ max (x - h) 0 := le_max_left _ _
      have hy : y - h ≤ max (y - h) 0 := le_max_left _ _
      have heq : a * x + b * y - h = a * (x - h) + b * (y - h) := by
        calc a * x + b * y - h = a * x + b * y - (a + b) * h := by rw [hab, one_mul]
          _ = a * (x - h) + b * (y - h) := by ring
      rw [heq]
      exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
  apply max_le
  · have h1 : (frozenDelta : ℝ) * x ≤ max ((frozenDelta : ℝ) * x)
        ((c : ℝ) * x + (l₁ : ℝ) * max (x - (h₁ : ℝ)) 0 + (l₂ : ℝ) * max (x - (h₂ : ℝ)) 0) :=
      le_max_left _ _
    have h2 : (frozenDelta : ℝ) * y ≤ max ((frozenDelta : ℝ) * y)
        ((c : ℝ) * y + (l₁ : ℝ) * max (y - (h₁ : ℝ)) 0 + (l₂ : ℝ) * max (y - (h₂ : ℝ)) 0) :=
      le_max_left _ _
    have : (frozenDelta : ℝ) * (a * x + b * y) =
        a * ((frozenDelta : ℝ) * x) + b * ((frozenDelta : ℝ) * y) := by ring
    rw [this]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  · have hm1 := hhinge (h₁ : ℝ)
    have hm2 := hhinge (h₂ : ℝ)
    have hg1 : (c : ℝ) * x + (l₁ : ℝ) * max (x - (h₁ : ℝ)) 0 + (l₂ : ℝ) * max (x - (h₂ : ℝ)) 0 ≤
        max ((frozenDelta : ℝ) * x)
          ((c : ℝ) * x + (l₁ : ℝ) * max (x - (h₁ : ℝ)) 0 + (l₂ : ℝ) * max (x - (h₂ : ℝ)) 0) :=
      le_max_right _ _
    have hg2 : (c : ℝ) * y + (l₁ : ℝ) * max (y - (h₁ : ℝ)) 0 + (l₂ : ℝ) * max (y - (h₂ : ℝ)) 0 ≤
        max ((frozenDelta : ℝ) * y)
          ((c : ℝ) * y + (l₁ : ℝ) * max (y - (h₁ : ℝ)) 0 + (l₂ : ℝ) * max (y - (h₂ : ℝ)) 0) :=
      le_max_right _ _
    have hstep : (c : ℝ) * (a * x + b * y) + (l₁ : ℝ) * max (a * x + b * y - (h₁ : ℝ)) 0 +
        (l₂ : ℝ) * max (a * x + b * y - (h₂ : ℝ)) 0 ≤
        a * ((c : ℝ) * x + (l₁ : ℝ) * max (x - (h₁ : ℝ)) 0 + (l₂ : ℝ) * max (x - (h₂ : ℝ)) 0) +
        b * ((c : ℝ) * y + (l₁ : ℝ) * max (y - (h₁ : ℝ)) 0 + (l₂ : ℝ) * max (y - (h₂ : ℝ)) 0) := by
      calc (c : ℝ) * (a * x + b * y) + (l₁ : ℝ) * max (a * x + b * y - (h₁ : ℝ)) 0 +
            (l₂ : ℝ) * max (a * x + b * y - (h₂ : ℝ)) 0
          ≤ (c : ℝ) * (a * x + b * y) +
            (l₁ : ℝ) * (a * max (x - (h₁ : ℝ)) 0 + b * max (y - (h₁ : ℝ)) 0) +
            (l₂ : ℝ) * (a * max (x - (h₂ : ℝ)) 0 + b * max (y - (h₂ : ℝ)) 0) :=
            add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm1 hl₁R))
              (mul_le_mul_of_nonneg_left hm2 hl₂R)
        _ = _ := by ring
    exact le_trans hstep
      (add_le_add (mul_le_mul_of_nonneg_left hg1 ha) (mul_le_mul_of_nonneg_left hg2 hb))

lemma slope_ge_delta_of_convex {B : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ici 0) B)
    (h0 : B 0 = 0)
    (hge : ∀ t : ℝ, 0 ≤ t → (frozenDelta : ℝ) * t ≤ B t)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hlt : t₁ < t₂) :
    (frozenDelta : ℝ) ≤ (B t₂ - B t₁) / (t₂ - t₁) := by
  have hdiff_pos : 0 < t₂ - t₁ := sub_pos.mpr hlt
  rw [le_div_iff₀ hdiff_pos]
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · rw [h0, sub_zero, sub_zero]
    exact hge t₂ hlt.le
  · have ht₂_pos : 0 < t₂ := lt_trans ht₁_pos hlt
    have ha : 0 ≤ (t₂ - t₁) / t₂ := div_nonneg hdiff_pos.le ht₂_pos.le
    have hb : 0 ≤ t₁ / t₂ := div_nonneg ht₁_pos.le ht₂_pos.le
    have hab : (t₂ - t₁) / t₂ + t₁ / t₂ = 1 := by
      field_simp [ht₂_pos.ne']
      ring
    have hpt : (t₂ - t₁) / t₂ * 0 + t₁ / t₂ * t₂ = t₁ := by
      rw [mul_zero, zero_add, div_mul_cancel₀ _ ht₂_pos.ne']
    have hineq := hconv.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht₂_pos.le) ha hb hab
    simp only [smul_eq_mul] at hineq
    rw [hpt, h0, mul_zero, zero_add] at hineq
    have hmul : t₂ * B t₁ ≤ t₁ * B t₂ := by
      have := mul_le_mul_of_nonneg_left hineq ht₂_pos.le
      have hr : t₂ * (t₁ / t₂ * B t₂) = t₁ * B t₂ := by field_simp [ht₂_pos.ne']
      linarith
    have hge1 : (frozenDelta : ℝ) * t₁ ≤ B t₁ := hge t₁ ht₁
    have hmul2 : t₁ * ((frozenDelta : ℝ) * (t₂ - t₁)) ≤ t₁ * (B t₂ - B t₁) := by
      calc t₁ * ((frozenDelta : ℝ) * (t₂ - t₁))
          = (t₂ - t₁) * ((frozenDelta : ℝ) * t₁) := by ring
        _ ≤ (t₂ - t₁) * B t₁ := mul_le_mul_of_nonneg_left hge1 hdiff_pos.le
        _ = t₂ * B t₁ - t₁ * B t₁ := by ring
        _ ≤ t₁ * B t₂ - t₁ * B t₁ := sub_le_sub_right hmul _
        _ = t₁ * (B t₂ - B t₁) := by ring
    exact le_of_mul_le_mul_left hmul2 ht₁_pos

lemma strictMonoOn_of_slope_ge_delta {B : ℝ → ℝ}
    (hslope : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ → (frozenDelta : ℝ) ≤ (B t₂ - B t₁) / (t₂ - t₁)) :
    StrictMonoOn B (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hdiff_pos : 0 < t₂ - t₁ := sub_pos.mpr hlt
  have hs := hslope t₁ t₂ ht₁ hlt
  rw [le_div_iff₀ hdiff_pos] at hs
  have hpos : 0 < (frozenDelta : ℝ) * (t₂ - t₁) := mul_pos frozenDelta_pos hdiff_pos
  linarith

private def hingeSlope (c l₁ l₂ : ℚ) (b₁ b₂ : Bool) : ℚ :=
  c + (if b₁ then l₁ else 0) + (if b₂ then l₂ else 0)

private def hingeIntercept (l₁ l₂ h₁ h₂ : ℚ) (b₁ b₂ : Bool) : ℚ :=
  -(if b₁ then l₁ * h₁ else 0) - (if b₂ then l₂ * h₂ else 0)

private def hingeRoot (c l₁ l₂ h₁ h₂ : ℚ) (b₁ b₂ : Bool) : ℚ :=
  if hingeSlope c l₁ l₂ b₁ b₂ = frozenDelta then 0
  else max 0 (-hingeIntercept l₁ l₂ h₁ h₂ b₁ b₂ / (hingeSlope c l₁ l₂ b₁ b₂ - frozenDelta))

private lemma hingeRoot_nonneg (c l₁ l₂ h₁ h₂ : ℚ) (b₁ b₂ : Bool) :
    0 ≤ hingeRoot c l₁ l₂ h₁ h₂ b₁ b₂ := by
  unfold hingeRoot
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

lemma max_delta_affine_on_Icc (s k a b : ℚ) (ha0 : 0 ≤ a)
    (hroot : (if s = frozenDelta then (0 : ℚ) else max 0 (-k / (s - frozenDelta))) ≤ a ∨
      b ≤ (if s = frozenDelta then (0 : ℚ) else max 0 (-k / (s - frozenDelta)))) :
    ∃ s' k' : ℚ, ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ),
      max ((frozenDelta : ℝ) * t) ((s : ℝ) * t + (k : ℝ)) = (s' : ℝ) * t + (k' : ℝ) := by
  by_cases hs : s = frozenDelta
  · rcases le_or_gt k 0 with hk | hk
    · refine ⟨frozenDelta, 0, fun t _ => ?_⟩
      rw [hs]
      have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      rw [max_eq_left (by linarith)]
      push_cast; ring
    · refine ⟨s, k, fun t _ => ?_⟩
      rw [hs]
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      rw [max_eq_right (by linarith)]
  · set r : ℚ := -k / (s - frozenDelta)
    have hfactor : ∀ t : ℝ, (s : ℝ) * t + (k : ℝ) - (frozenDelta : ℝ) * t =
        ((s : ℝ) - (frozenDelta : ℝ)) * (t - (r : ℝ)) := fun t => by
      have hsd : (s : ℝ) - (frozenDelta : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hs
      have hr_cast : (r : ℝ) = -(k : ℝ) / ((s : ℝ) - (frozenDelta : ℝ)) := by
        simp only [r]; push_cast; ring
      rw [hr_cast]; field_simp [hsd]; ring
    have hr_side : r ≤ a ∨ b ≤ r := by
      rcases le_or_gt r 0 with hr0 | hr0
      · exact Or.inl (le_trans hr0 ha0)
      · have hrew : (if s = frozenDelta then (0 : ℚ) else max 0 (-k / (s - frozenDelta))) = r := by
          rw [if_neg hs, max_eq_right hr0.le]
        rwa [hrew] at hroot
    rcases hr_side with hle | hge <;> rcases lt_or_gt_of_ne hs with hlt | hgt
    · refine ⟨frozenDelta, 0, fun t ht => ?_⟩
      have hf := hfactor t
      have hsd : (s : ℝ) - (frozenDelta : ℝ) < 0 := by exact_mod_cast sub_lt_zero.mpr hlt
      have htr : 0 ≤ t - (r : ℝ) := sub_nonneg.mpr (le_trans (by exact_mod_cast hle) ht.1)
      have hp : ((s : ℝ) - (frozenDelta : ℝ)) * (t - (r : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hsd.le htr
      rw [max_eq_left (by linarith only [hf, hp])]; push_cast; ring
    · refine ⟨s, k, fun t ht => ?_⟩
      have hf := hfactor t
      have hsd : 0 < (s : ℝ) - (frozenDelta : ℝ) := by exact_mod_cast sub_pos.mpr hgt
      have htr : 0 ≤ t - (r : ℝ) := sub_nonneg.mpr (le_trans (by exact_mod_cast hle) ht.1)
      have hp : 0 ≤ ((s : ℝ) - (frozenDelta : ℝ)) * (t - (r : ℝ)) := mul_nonneg hsd.le htr
      rw [max_eq_right (by linarith only [hf, hp])]
    · refine ⟨s, k, fun t ht => ?_⟩
      have hf := hfactor t
      have hsd : (s : ℝ) - (frozenDelta : ℝ) < 0 := by exact_mod_cast sub_lt_zero.mpr hlt
      have htr : t - (r : ℝ) ≤ 0 := sub_nonpos.mpr (le_trans ht.2 (by exact_mod_cast hge))
      have hp : 0 ≤ ((s : ℝ) - (frozenDelta : ℝ)) * (t - (r : ℝ)) :=
        mul_nonneg_of_nonpos_of_nonpos hsd.le htr
      rw [max_eq_right (by linarith only [hf, hp])]
    · refine ⟨frozenDelta, 0, fun t ht => ?_⟩
      have hf := hfactor t
      have hsd : 0 < (s : ℝ) - (frozenDelta : ℝ) := by exact_mod_cast sub_pos.mpr hgt
      have htr : t - (r : ℝ) ≤ 0 := sub_nonpos.mpr (le_trans ht.2 (by exact_mod_cast hge))
      have hp : ((s : ℝ) - (frozenDelta : ℝ)) * (t - (r : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hsd.le htr
      rw [max_eq_left (by linarith only [hf, hp])]; push_cast; ring

lemma ratHingeCurve_affine_on_Icc (c l₁ l₂ h₁ h₂ a b : ℚ)
    (ha0 : 0 ≤ a)
    (hno1 : h₁ ≤ a ∨ b ≤ h₁) (hno2 : h₂ ≤ a ∨ b ≤ h₂)
    (hnoR : ∀ b₁ b₂ : Bool,
      hingeRoot c l₁ l₂ h₁ h₂ b₁ b₂ ≤ a ∨ b ≤ hingeRoot c l₁ l₂ h₁ h₂ b₁ b₂) :
    ∃ s k : ℚ, ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ),
      ratHingeCurve c l₁ l₂ h₁ h₂ t = (s : ℝ) * t + (k : ℝ) := by
  have step : ∀ (b₁ b₂ : Bool),
      (∀ t ∈ Set.Icc (a : ℝ) (b : ℝ),
        (c : ℝ) * t + (l₁ : ℝ) * max (t - (h₁ : ℝ)) 0 + (l₂ : ℝ) * max (t - (h₂ : ℝ)) 0 =
        (hingeSlope c l₁ l₂ b₁ b₂ : ℝ) * t + (hingeIntercept l₁ l₂ h₁ h₂ b₁ b₂ : ℝ)) →
      ∃ s' k' : ℚ, ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ),
        ratHingeCurve c l₁ l₂ h₁ h₂ t = (s' : ℝ) * t + (k' : ℝ) := by
    intro b₁ b₂ hlin
    obtain ⟨s', k', hsk⟩ := max_delta_affine_on_Icc
      (hingeSlope c l₁ l₂ b₁ b₂) (hingeIntercept l₁ l₂ h₁ h₂ b₁ b₂) a b ha0 (hnoR b₁ b₂)
    refine ⟨s', k', fun t ht => ?_⟩
    unfold ratHingeCurve
    rw [hlin t ht]
    exact hsk t ht
  rcases hno1 with h1 | h1 <;> rcases hno2 with h2 | h2
  · refine step true true (fun t ht => ?_)
    rw [max_eq_left (sub_nonneg.mpr (le_trans (by exact_mod_cast h1) ht.1)),
      max_eq_left (sub_nonneg.mpr (le_trans (by exact_mod_cast h2) ht.1))]
    simp only [hingeSlope, hingeIntercept, ↓reduceIte]; push_cast; ring
  · refine step true false (fun t ht => ?_)
    rw [max_eq_left (sub_nonneg.mpr (le_trans (by exact_mod_cast h1) ht.1)),
      max_eq_right (sub_nonpos.mpr (le_trans ht.2 (by exact_mod_cast h2)))]
    simp only [hingeSlope, hingeIntercept, ↓reduceIte, Bool.false_eq_true]; push_cast; ring
  · refine step false true (fun t ht => ?_)
    rw [max_eq_right (sub_nonpos.mpr (le_trans ht.2 (by exact_mod_cast h1))),
      max_eq_left (sub_nonneg.mpr (le_trans (by exact_mod_cast h2) ht.1))]
    simp only [hingeSlope, hingeIntercept, ↓reduceIte, Bool.false_eq_true]; push_cast; ring
  · refine step false false (fun t ht => ?_)
    rw [max_eq_right (sub_nonpos.mpr (le_trans ht.2 (by exact_mod_cast h1))),
      max_eq_right (sub_nonpos.mpr (le_trans ht.2 (by exact_mod_cast h2)))]
    simp only [hingeSlope, hingeIntercept, ↓reduceIte, Bool.false_eq_true]; push_cast; ring

lemma ratHingeCurve_affine_on_Ici (c l₁ l₂ h₁ h₂ a : ℚ)
    (ha0 : 0 ≤ a) (h1 : h₁ ≤ a) (h2 : h₂ ≤ a)
    (hr : hingeRoot c l₁ l₂ h₁ h₂ true true ≤ a) :
    ∃ s k : ℚ, ∀ t ∈ Set.Ici (a : ℝ),
      ratHingeCurve c l₁ l₂ h₁ h₂ t = (s : ℝ) * t + (k : ℝ) := by
  set s := hingeSlope c l₁ l₂ true true
  set k := hingeIntercept l₁ l₂ h₁ h₂ true true
  have hlin : ∀ t ∈ Set.Ici (a : ℝ),
      (c : ℝ) * t + (l₁ : ℝ) * max (t - (h₁ : ℝ)) 0 + (l₂ : ℝ) * max (t - (h₂ : ℝ)) 0 =
      (s : ℝ) * t + (k : ℝ) := fun t ht => by
    rw [max_eq_left (sub_nonneg.mpr (le_trans (by exact_mod_cast h1) ht)),
      max_eq_left (sub_nonneg.mpr (le_trans (by exact_mod_cast h2) ht))]
    simp only [s, k, hingeSlope, hingeIntercept, ↓reduceIte]
    push_cast; ring
  by_cases hs : s = frozenDelta
  · rcases le_or_gt k 0 with hk | hk
    · refine ⟨frozenDelta, 0, fun t ht => ?_⟩
      unfold ratHingeCurve; rw [hlin t ht, hs]
      have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      rw [max_eq_left (by linarith)]; push_cast; ring
    · refine ⟨s, k, fun t ht => ?_⟩
      unfold ratHingeCurve; rw [hlin t ht, hs]
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      rw [max_eq_right (by linarith)]
  · set r : ℚ := -k / (s - frozenDelta)
    have hr_le : r ≤ a := by
      rcases le_or_gt r 0 with hr0 | hr0
      · exact le_trans hr0 ha0
      · have hrew : hingeRoot c l₁ l₂ h₁ h₂ true true = r := by
          change (if s = frozenDelta then (0 : ℚ) else max 0 (-k / (s - frozenDelta))) = r
          rw [if_neg hs, max_eq_right hr0.le]
        rwa [hrew] at hr
    have hfactor : ∀ t : ℝ, (s : ℝ) * t + (k : ℝ) - (frozenDelta : ℝ) * t =
        ((s : ℝ) - (frozenDelta : ℝ)) * (t - (r : ℝ)) := fun t => by
      have hsd : (s : ℝ) - (frozenDelta : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hs
      have hr_cast : (r : ℝ) = -(k : ℝ) / ((s : ℝ) - (frozenDelta : ℝ)) := by
        simp only [r]; push_cast; ring
      rw [hr_cast]; field_simp [hsd]; ring
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · refine ⟨frozenDelta, 0, fun t ht => ?_⟩
      unfold ratHingeCurve; rw [hlin t ht]
      have hf := hfactor t
      have hsd : (s : ℝ) - (frozenDelta : ℝ) < 0 := by exact_mod_cast sub_lt_zero.mpr hlt
      have htr : 0 ≤ t - (r : ℝ) := sub_nonneg.mpr (le_trans (by exact_mod_cast hr_le) ht)
      have hp : ((s : ℝ) - (frozenDelta : ℝ)) * (t - (r : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hsd.le htr
      rw [max_eq_left (by linarith only [hf, hp])]; push_cast; ring
    · refine ⟨s, k, fun t ht => ?_⟩
      unfold ratHingeCurve; rw [hlin t ht]
      have hf := hfactor t
      have hsd : 0 < (s : ℝ) - (frozenDelta : ℝ) := by exact_mod_cast sub_pos.mpr hgt
      have htr : 0 ≤ t - (r : ℝ) := sub_nonneg.mpr (le_trans (by exact_mod_cast hr_le) ht)
      have hp : 0 ≤ ((s : ℝ) - (frozenDelta : ℝ)) * (t - (r : ℝ)) := mul_nonneg hsd.le htr
      rw [max_eq_right (by linarith only [hf, hp])]

lemma ratHingeCurve_piecewiseLinear {c l₁ l₂ h₁ h₂ : ℚ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) :
    IsRatPiecewiseLinearOnIci (ratHingeCurve c l₁ l₂ h₁ h₂) := by
  refine ⟨(ratHingeCurve_continuous c l₁ l₂ h₁ h₂).continuousOn, ?_⟩
  let P : Finset ℚ :=
    {0, h₁, h₂,
      hingeRoot c l₁ l₂ h₁ h₂ false false,
      hingeRoot c l₁ l₂ h₁ h₂ false true,
      hingeRoot c l₁ l₂ h₁ h₂ true false,
      hingeRoot c l₁ l₂ h₁ h₂ true true}
  have h0P : (0 : ℚ) ∈ P := by simp [P]
  have h1P : h₁ ∈ P := by simp [P]
  have h2P : h₂ ∈ P := by simp [P]
  have hrP : ∀ b₁ b₂ : Bool, hingeRoot c l₁ l₂ h₁ h₂ b₁ b₂ ∈ P := by
    intro b₁ b₂; cases b₁ <;> cases b₂ <;> simp [P]
  have hP_nonneg : ∀ x ∈ P, 0 ≤ x := by
    intro x hx
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact le_rfl
    · exact hh₁
    · exact hh₂
    · exact hingeRoot_nonneg _ _ _ _ _ _ _
    · exact hingeRoot_nonneg _ _ _ _ _ _ _
    · exact hingeRoot_nonneg _ _ _ _ _ _ _
    · exact hingeRoot_nonneg _ _ _ _ _ _ _
  have hcard_pos : 0 < P.card := Finset.card_pos.mpr ⟨0, h0P⟩
  let m : ℕ := P.card - 1
  have hm : P.card = m + 1 := (Nat.sub_add_cancel hcard_pos).symm
  let ptsEmb := P.orderEmbOfFin hm
  let pts : Fin (m + 1) → ℚ := ptsEmb
  have hmono : StrictMono pts := ptsEmb.strictMono
  have hmem : ∀ i : Fin (m + 1), pts i ∈ P := fun i => Finset.orderEmbOfFin_mem P hm i
  have hsurj : ∀ x ∈ P, ∃ i : Fin (m + 1), pts i = x := by
    intro x hx
    have hrange : x ∈ Set.range ptsEmb := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    exact hrange
  have hpts0 : pts 0 = 0 := by
    obtain ⟨i, hi⟩ := hsurj 0 h0P
    have hle : pts 0 ≤ pts i := hmono.monotone (Fin.zero_le i)
    have hge : 0 ≤ pts 0 := hP_nonneg (pts 0) (hmem 0)
    linarith
  have hgap : ∀ (k : Fin m) (x : ℚ), x ∈ P → x ≤ pts k.castSucc ∨ pts k.succ ≤ x := by
    intro k x hx
    obtain ⟨j, rfl⟩ := hsurj x hx
    rcases le_or_gt j k.castSucc with hle | hlt
    · exact Or.inl (hmono.monotone hle)
    · right
      apply hmono.monotone
      change k.val + 1 ≤ j.val
      change k.val < j.val at hlt
      omega
  have hlast : ∀ x ∈ P, x ≤ pts (Fin.last m) := by
    intro x hx
    obtain ⟨j, rfl⟩ := hsurj x hx
    exact hmono.monotone (Fin.le_last j)
  have hex_icc : ∀ k : Fin m, ∃ sk : ℚ × ℚ,
      ∀ t ∈ Set.Icc (pts k.castSucc : ℝ) (pts k.succ : ℝ),
        ratHingeCurve c l₁ l₂ h₁ h₂ t = (sk.1 : ℝ) * t + (sk.2 : ℝ) := fun k => by
    obtain ⟨s, q, hsq⟩ := ratHingeCurve_affine_on_Icc c l₁ l₂ h₁ h₂ (pts k.castSucc) (pts k.succ)
      (hP_nonneg _ (hmem _)) (hgap k h₁ h1P) (hgap k h₂ h2P) (fun b₁ b₂ => hgap k _ (hrP b₁ b₂))
    exact ⟨(s, q), hsq⟩
  have hex_ici : ∃ sk : ℚ × ℚ,
      ∀ t ∈ Set.Ici (pts (Fin.last m) : ℝ),
        ratHingeCurve c l₁ l₂ h₁ h₂ t = (sk.1 : ℝ) * t + (sk.2 : ℝ) := by
    obtain ⟨s, q, hsq⟩ := ratHingeCurve_affine_on_Ici c l₁ l₂ h₁ h₂ (pts (Fin.last m))
      (hP_nonneg _ (hmem _)) (hlast h₁ h1P) (hlast h₂ h2P) (hlast _ (hrP true true))
    exact ⟨(s, q), hsq⟩
  classical
  let slopes : Fin (m + 1) → ℚ := fun i =>
    if h : i.val < m then (Classical.choose (hex_icc ⟨i.val, h⟩)).1
    else (Classical.choose hex_ici).1
  let intercepts : Fin (m + 1) → ℚ := fun i =>
    if h : i.val < m then (Classical.choose (hex_icc ⟨i.val, h⟩)).2
    else (Classical.choose hex_ici).2
  refine ⟨m, pts, slopes, intercepts, hpts0, hmono, ?_, ?_⟩
  · intro k t ht
    have hlt : k.castSucc.val < m := k.isLt
    have hsk := Classical.choose_spec (hex_icc k) t ht
    have heq : (⟨k.castSucc.val, hlt⟩ : Fin m) = k := Fin.ext rfl
    simp only [slopes, intercepts, dif_pos hlt, heq]
    exact hsk
  · intro t ht
    have hnot : ¬ (Fin.last m).val < m := by simp
    simp only [slopes, intercepts, dif_neg hnot]
    exact Classical.choose_spec hex_ici t ht

lemma ratHingeCurve_props {c l₁ l₂ h₁ h₂ : ℚ}
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) :
    let B := ratHingeCurve c l₁ l₂ h₁ h₂
    IsRatPiecewiseLinearOnIci B ∧
    ConvexOn ℝ (Set.Ici 0) B ∧
    B 0 = 0 ∧
    (∀ t : ℝ, 0 ≤ t → (frozenDelta : ℝ) * t ≤ B t) ∧
    StrictMonoOn B (Set.Ici 0) ∧
    (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ → (frozenDelta : ℝ) ≤ (B t₂ - B t₁) / (t₂ - t₁)) := by
  intro B
  have hpl : IsRatPiecewiseLinearOnIci B := ratHingeCurve_piecewiseLinear hh₁ hh₂
  have hconv : ConvexOn ℝ (Set.Ici 0) B := ratHingeCurve_convexOn hl₁ hl₂
  have h0 : B 0 = 0 := ratHingeCurve_zero hh₁ hh₂
  have hge : ∀ t : ℝ, 0 ≤ t → (frozenDelta : ℝ) * t ≤ B t := fun t _ => ratHingeCurve_ge_delta t
  have hslope : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ →
      (frozenDelta : ℝ) ≤ (B t₂ - B t₁) / (t₂ - t₁) :=
    fun t₁ t₂ ht₁ hlt => slope_ge_delta_of_convex hconv h0 hge ht₁ hlt
  have hsm : StrictMonoOn B (Set.Ici 0) := strictMonoOn_of_slope_ge_delta hslope
  exact ⟨hpl, hconv, h0, hge, hsm, hslope⟩

lemma frozenGridBox_finite : Finite FrozenGridBox :=
  Finite.of_equiv (Fin 910000000 × Fin 1000000000)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun b => (b.hIdx, b.uIdx)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma frozenFamily_g_nonneg (fam : FrozenFamily) : 0 ≤ fam.triple.g := by
  cases fam <;> simp [FrozenFamily.triple] <;> norm_num

lemma frozenPriceCurve_eq_ratHinge (fam : FrozenFamily) (b : FrozenGridBox)
    (L : FrozenAffineL ℚ) :
    (fun t => frozenPriceCurve fam.triple b L.toReal.eval t) =
      ratHingeCurve
        (1 - max (L.eval (b.H0, b.U0)).1 0 * b.U0 -
          max (L.eval (b.H0, b.U0)).2 0 * (fam.triple.wbar - fam.triple.ν * b.U1))
        (max (L.eval (b.H0, b.U0)).1 0)
        (max (L.eval (b.H0, b.U0)).2 0)
        (fam.triple.g * b.H0)
        b.H0 := by
  funext t
  unfold frozenPriceCurve movingPriceEval frozenLPlus frozenD movingPriceD ratHingeCurve
  have h1 : (L.toReal.eval ((b.H0 : ℝ), (b.U0 : ℝ))).1 = ((L.eval (b.H0, b.U0)).1 : ℝ) := by
    simp only [FrozenAffineL.toReal, FrozenAffineL.eval]
    push_cast; ring
  have h2 : (L.toReal.eval ((b.H0 : ℝ), (b.U0 : ℝ))).2 = ((L.eval (b.H0, b.U0)).2 : ℝ) := by
    simp only [FrozenAffineL.toReal, FrozenAffineL.eval]
    push_cast; ring
  dsimp only
  rw [h1, h2]
  have rat_cast_max_zero : ∀ q : ℚ, max (q : ℝ) 0 = ((max q 0 : ℚ) : ℝ) := fun q => by
    rcases le_total q 0 with h | h
    · rw [max_eq_right h, max_eq_right (by exact_mod_cast h), Rat.cast_zero]
    · rw [max_eq_left h, max_eq_left (by exact_mod_cast h)]
  rw [rat_cast_max_zero, rat_cast_max_zero]
  congr 1
  push_cast
  ring

lemma fixedBoxCurve_eq_ratHinge (fb : FixedBoxCurveSpec) :
    fb.eval =
      ratHingeCurve (1 - fb.α * fb.l - fb.β * fb.m) fb.α fb.β fb.h fb.H_minus := by
  funext t
  unfold FixedBoxCurveSpec.eval movingPriceEval movingPriceD ratHingeCurve
  congr 1
  push_cast
  ring

lemma part4 (regionSpecs : Finset (FrozenFamily × FrozenAffineL ℚ))
    (fixedSpecs : Finset FixedBoxCurveSpec)
    (hvalid : ∀ fb ∈ fixedSpecs, fb.Valid) :
    let frozenCurves : Set (ℝ → ℝ) :=
      { B | ∃ fam L b, (fam, L) ∈ regionSpecs ∧
        B = fun t => frozenPriceCurve fam.triple b L.toReal.eval t }
    let fixedCurves : Set (ℝ → ℝ) :=
      { B | ∃ fb ∈ fixedSpecs, B = fb.eval }
    let allCurves : Set (ℝ → ℝ) := frozenCurves ∪ fixedCurves
    allCurves.Finite ∧
    ∀ B ∈ allCurves,
      IsRatPiecewiseLinearOnIci B ∧
      ConvexOn ℝ (Set.Ici 0) B ∧
      B 0 = 0 ∧
      (∀ t : ℝ, 0 ≤ t → (frozenDelta : ℝ) * t ≤ B t) ∧
      StrictMonoOn B (Set.Ici 0) ∧
      (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ →
        (frozenDelta : ℝ) ≤ (B t₂ - B t₁) / (t₂ - t₁)) := by
  intro frozenCurves fixedCurves allCurves
  have hbox_fin : (Set.univ : Set FrozenGridBox).Finite :=
    @Set.finite_univ _ frozenGridBox_finite
  have hfr_fin : frozenCurves.Finite := by
    have hdom : ((regionSpecs : Set (FrozenFamily × FrozenAffineL ℚ)) ×ˢ
        (Set.univ : Set FrozenGridBox)).Finite :=
      regionSpecs.finite_toSet.prod hbox_fin
    have hsub : frozenCurves ⊆
        (fun p : (FrozenFamily × FrozenAffineL ℚ) × FrozenGridBox =>
          fun t => frozenPriceCurve p.1.1.triple p.2 p.1.2.toReal.eval t) ''
          ((regionSpecs : Set (FrozenFamily × FrozenAffineL ℚ)) ×ˢ
            (Set.univ : Set FrozenGridBox)) := by
      intro B hB
      rcases hB with ⟨fam, L, b, hmem, rfl⟩
      exact ⟨((fam, L), b), ⟨hmem, Set.mem_univ b⟩, rfl⟩
    exact (hdom.image _).subset hsub
  have hfx_fin : fixedCurves.Finite := by
    have hsub : fixedCurves ⊆ FixedBoxCurveSpec.eval '' (fixedSpecs : Set FixedBoxCurveSpec) := by
      intro B hB
      rcases hB with ⟨fb, hmem, rfl⟩
      exact ⟨fb, hmem, rfl⟩
    exact (fixedSpecs.finite_toSet.image _).subset hsub
  refine ⟨hfr_fin.union hfx_fin, ?_⟩
  intro B hB
  rcases hB with hB_fr | hB_fx
  · rcases hB_fr with ⟨fam, L, b, _, rfl⟩
    rw [frozenPriceCurve_eq_ratHinge fam b L]
    exact ratHingeCurve_props (le_max_right _ _) (le_max_right _ _)
      (mul_nonneg (frozenFamily_g_nonneg fam) (box_H0_nonneg_q b)) (box_H0_nonneg_q b)
  · rcases hB_fx with ⟨fb, hmem, rfl⟩
    rcases hvalid fb hmem with ⟨hh, hH, hα, hβ⟩
    rw [fixedBoxCurve_eq_ratHinge fb]
    exact ratHingeCurve_props hα hβ hh hH

end Proof_clm_d_frozen_price_Race2

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_d_frozen_price (h_lem_7_1 : S_lem_7_1) (h_lem_8_1 : S_lem_8_1) (h_lem_8_2 : S_lem_8_2) : S_clm_d_frozen_price := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι _ tr b L d H U V hg hν hd hU hV hVU hmem
    exact Proof_clm_d_frozen_price_Race2.part1 tr b L d H U V hg hν hd hU hV hVU hmem
  · exact Proof_clm_d_frozen_price_Race2.part2
  · intro tr b L H U hg hν0 hν1 hνw hw1 hmem hLnorm hL1 hL2 t ht
    exact Proof_clm_d_frozen_price_Race2.part3 tr b L H U hg hν0 hν1 hνw hw1 hmem hLnorm hL1 hL2 t ht
  · intro regionSpecs fixedSpecs hvalid
    exact Proof_clm_d_frozen_price_Race2.part4 regionSpecs fixedSpecs hvalid

end UL
