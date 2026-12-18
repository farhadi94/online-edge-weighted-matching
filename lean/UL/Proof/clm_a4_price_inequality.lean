import UL.Stmt.clm_a4_price_inequality
import UL.Stmt.lem_8_1
import UL.Stmt.lem_8_2
set_option autoImplicit false

namespace UL

open Polynomial
open ClmA4PriceInequality

private lemma affine_eq_linear (f : ℝ → ℝ)
    (hf : ∀ t₀ t₁ lam : ℝ, f ((1 - lam) * t₀ + lam * t₁) = (1 - lam) * f t₀ + lam * f t₁)
    (t : ℝ) :
    f t = f 0 + (f 1 - f 0) * t := by
  have h := hf 0 1 t
  simp only [mul_zero, zero_add, mul_one] at h
  linarith

private lemma natDegree_affine_le (a b : ℝ) : (C a + C b * X).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp
  · refine natDegree_mul_le.trans ?_
    simp

private lemma natDegree_slack_term_le (L₀ L₁ J₀ J₁ U₀ U₁ : ℝ) :
    ((C L₀ + C L₁ * X) * ((C J₀ + C J₁ * X) - X * (C U₀ + C U₁ * X))).natDegree ≤ 3 := by
  refine natDegree_mul_le.trans ?_
  have hL : (C L₀ + C L₁ * X).natDegree ≤ 1 := natDegree_affine_le L₀ L₁
  have hD : ((C J₀ + C J₁ * X) - X * (C U₀ + C U₁ * X)).natDegree ≤ 2 := by
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_affine_le J₀ J₁).trans (by norm_num)) ?_)
    refine natDegree_mul_le.trans ?_
    have hU := natDegree_affine_le U₀ U₁
    have hX : (X : ℝ[X]).natDegree ≤ 1 := natDegree_X_le
    omega
  omega

private lemma thresholdH_affine (g ν wbar : ℝ) (c : Fin 4) (m₀ m₁ t₀ t₁ lam : ℝ) :
    thresholdH g ν wbar c m₀ m₁ ((1 - lam) * t₀ + lam * t₁) =
      (1 - lam) * thresholdH g ν wbar c m₀ m₁ t₀ + lam * thresholdH g ν wbar c m₀ m₁ t₁ := by
  fin_cases c <;> simp only [thresholdH, Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, ↓reduceIte, Fin.reduceEq] <;> ring

private lemma hinge0_affine (g ν wbar : ℝ) (c : Fin 4) (m₀ m₁ t₀ t₁ lam : ℝ) :
    hinge0 g ν wbar c m₀ m₁ ((1 - lam) * t₀ + lam * t₁) =
      (1 - lam) * hinge0 g ν wbar c m₀ m₁ t₀ + lam * hinge0 g ν wbar c m₀ m₁ t₁ := by
  unfold hinge0
  split_ifs
  · rw [thresholdH_affine]; ring
  · ring

private lemma hinge1_affine (g ν wbar : ℝ) (c : Fin 4) (m₀ m₁ t₀ t₁ lam : ℝ) :
    hinge1 g ν wbar c m₀ m₁ ((1 - lam) * t₀ + lam * t₁) =
      (1 - lam) * hinge1 g ν wbar c m₀ m₁ t₀ + lam * hinge1 g ν wbar c m₀ m₁ t₁ := by
  unfold hinge1
  split_ifs
  · rw [thresholdH_affine]; ring
  · ring

private lemma excessU_affine (g ν wbar : ℝ) (c : Fin 4) (m₀ m₁ t₀ t₁ lam : ℝ) :
    excessU g ν wbar c m₀ m₁ ((1 - lam) * t₀ + lam * t₁) =
      (1 - lam) * excessU g ν wbar c m₀ m₁ t₀ + lam * excessU g ν wbar c m₀ m₁ t₁ := by
  unfold excessU
  rw [thresholdH_affine, hinge0_affine]
  ring

private lemma excessV_affine (g ν wbar : ℝ) (c : Fin 4) (m₀ m₁ t₀ t₁ lam : ℝ) :
    excessV g ν wbar c m₀ m₁ ((1 - lam) * t₀ + lam * t₁) =
      (1 - lam) * excessV g ν wbar c m₀ m₁ t₀ + lam * excessV g ν wbar c m₀ m₁ t₁ := by
  unfold excessV
  rw [excessU_affine]
  ring

private lemma affineMap_real_affine (p : ℝ →ᵃ[ℝ] ℝ) (t₀ t₁ lam : ℝ) :
    p ((1 - lam) * t₀ + lam * t₁) = (1 - lam) * p t₀ + lam * p t₁ := by
  have h1 : (1 - lam) * t₀ + lam * t₁ = AffineMap.lineMap t₀ t₁ lam := by
    simp [AffineMap.lineMap_apply_module]
  rw [h1, AffineMap.apply_lineMap]
  simp [AffineMap.lineMap_apply_module]

private lemma zVec_lineMap (g ν wbar : ℝ) (c : Fin 4) (m₀ m₁ t₀ t₁ lam : ℝ) :
    zVec g ν wbar c m₀ m₁ ((1 - lam) * t₀ + lam * t₁) =
      AffineMap.lineMap (zVec g ν wbar c m₀ m₁ t₀) (zVec g ν wbar c m₀ m₁ t₁) lam := by
  apply Prod.ext
  · simp [zVec, AffineMap.lineMap_apply_module, thresholdH_affine]
  · simp [zVec, AffineMap.lineMap_apply_module, excessU_affine]

private lemma L_zVec_fst_affine (L : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ))
    (g ν wbar : ℝ) (c : Fin 4) (m₀ m₁ t₀ t₁ lam : ℝ) :
    (L (zVec g ν wbar c m₀ m₁ ((1 - lam) * t₀ + lam * t₁))).1 =
      (1 - lam) * (L (zVec g ν wbar c m₀ m₁ t₀)).1 +
        lam * (L (zVec g ν wbar c m₀ m₁ t₁)).1 := by
  rw [zVec_lineMap, AffineMap.apply_lineMap]
  simp [AffineMap.lineMap_apply_module]

private lemma L_zVec_snd_affine (L : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ))
    (g ν wbar : ℝ) (c : Fin 4) (m₀ m₁ t₀ t₁ lam : ℝ) :
    (L (zVec g ν wbar c m₀ m₁ ((1 - lam) * t₀ + lam * t₁))).2 =
      (1 - lam) * (L (zVec g ν wbar c m₀ m₁ t₀)).2 +
        lam * (L (zVec g ν wbar c m₀ m₁ t₁)).2 := by
  rw [zVec_lineMap, AffineMap.apply_lineMap]
  simp [AffineMap.lineMap_apply_module]

private lemma sum_cubic_bernstein_eq_one (lam : ℝ) :
    (∑ k' : Fin 4, (Nat.choose 3 k'.val : ℝ) * lam ^ k'.val * (1 - lam) ^ (3 - k'.val)) = 1 := by
  have h := congrArg (Polynomial.eval lam) (bernsteinPolynomial.sum ℝ 3)
  simpa [bernsteinPolynomial, Fin.sum_univ_four, Finset.sum_range_succ, Nat.choose] using h

private lemma choose_three_le (k' : Fin 4) : Nat.choose 3 k'.val ≤ 3 := by
  fin_cases k' <;> decide

private lemma sum_cubic_bernstein_pos_idx (lam : ℝ) :
    (∑ k' : Fin 4, if k'.val = 0 then (0 : ℝ) else
      (Nat.choose 3 k'.val : ℝ) * lam ^ k'.val * (1 - lam) ^ (3 - k'.val)) =
      1 - (1 - lam) ^ 3 := by
  simp [Fin.sum_univ_four, Nat.choose]
  ring

private lemma le_one_sub_one_sub_cube {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    lam ≤ 1 - (1 - lam) ^ 3 := by
  have h : 0 ≤ lam * (1 - lam) * (2 - lam) :=
    mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (by linarith)
  linarith

private lemma bernstein_margin_bound
    (t₀ t₁ lam : ℝ)
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (C : Fin 4 → ℝ)
    (hC_pos : 0 < t₀ → ∀ k' : Fin 4, (6 / 10 ^ 6 : ℝ) * t₁ ≤ C k')
    (hC_zero : t₀ = 0 → C 0 = 0 ∧ ∀ k' : Fin 4, k' ≠ 0 → (6 / 10 ^ 6 : ℝ) * t₁ ≤ C k') :
    (2 / 10 ^ 6 : ℝ) * ((1 - lam) * t₀ + lam * t₁) ≤
      ∑ k' : Fin 4, C k' * lam ^ k'.val * (1 - lam) ^ (3 - k'.val) := by
  have ht₁ : 0 ≤ t₁ := ht₀.trans ht₀₁
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
  · obtain ⟨hC0, hCpos⟩ := hC_zero rfl
    have hterm : ∀ k' : Fin 4,
        (if k'.val = 0 then (0 : ℝ) else
          (2 / 10 ^ 6 : ℝ) * t₁ * (Nat.choose 3 k'.val : ℝ)) *
          (lam ^ k'.val * (1 - lam) ^ (3 - k'.val)) ≤
        C k' * (lam ^ k'.val * (1 - lam) ^ (3 - k'.val)) := by
      intro k'
      have hw : 0 ≤ lam ^ k'.val * (1 - lam) ^ (3 - k'.val) :=
        mul_nonneg (pow_nonneg hlam0 _) (pow_nonneg h1lam _)
      refine mul_le_mul_of_nonneg_right ?_ hw
      by_cases hk : k' = 0
      · subst hk; simp [hC0]
      · have hkval : k'.val ≠ 0 := by intro h; apply hk; exact Fin.ext h
        simp only [hkval, ↓reduceIte]
        have hch : (Nat.choose 3 k'.val : ℝ) ≤ 3 := by exact_mod_cast choose_three_le k'
        have h6 := hCpos k' hk
        linarith [mul_le_mul_of_nonneg_left hch (show (0 : ℝ) ≤ (2 / 10 ^ 6 : ℝ) * t₁ by positivity)]
    calc
      (2 / 10 ^ 6 : ℝ) * ((1 - lam) * 0 + lam * t₁)
        = (2 / 10 ^ 6 : ℝ) * t₁ * lam := by ring
      _ ≤ (2 / 10 ^ 6 : ℝ) * t₁ * (1 - (1 - lam) ^ 3) :=
          mul_le_mul_of_nonneg_left (le_one_sub_one_sub_cube hlam0 hlam1) (by positivity)
      _ = ∑ k' : Fin 4,
            (if k'.val = 0 then (0 : ℝ) else
              (2 / 10 ^ 6 : ℝ) * t₁ * (Nat.choose 3 k'.val : ℝ)) *
              (lam ^ k'.val * (1 - lam) ^ (3 - k'.val)) := by
          rw [← sum_cubic_bernstein_pos_idx lam, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k' _ => ?_
          split_ifs <;> ring
      _ ≤ ∑ k' : Fin 4, C k' * (lam ^ k'.val * (1 - lam) ^ (3 - k'.val)) :=
          Finset.sum_le_sum fun k' _ => hterm k'
      _ = ∑ k' : Fin 4, C k' * lam ^ k'.val * (1 - lam) ^ (3 - k'.val) :=
          Finset.sum_congr rfl fun k' _ => by ring
  · have hC := hC_pos ht₀_pos
    have hterm : ∀ k' : Fin 4,
        (2 / 10 ^ 6 : ℝ) * t₁ * (Nat.choose 3 k'.val : ℝ) *
          (lam ^ k'.val * (1 - lam) ^ (3 - k'.val)) ≤
        C k' * (lam ^ k'.val * (1 - lam) ^ (3 - k'.val)) := by
      intro k'
      have hw : 0 ≤ lam ^ k'.val * (1 - lam) ^ (3 - k'.val) :=
        mul_nonneg (pow_nonneg hlam0 _) (pow_nonneg h1lam _)
      refine mul_le_mul_of_nonneg_right ?_ hw
      have hch : (Nat.choose 3 k'.val : ℝ) ≤ 3 := by exact_mod_cast choose_three_le k'
      have h6 := hC k'
      linarith [mul_le_mul_of_nonneg_left hch (show (0 : ℝ) ≤ (2 / 10 ^ 6 : ℝ) * t₁ by positivity)]
    have ht_le : (1 - lam) * t₀ + lam * t₁ ≤ t₁ := by nlinarith
    calc
      (2 / 10 ^ 6 : ℝ) * ((1 - lam) * t₀ + lam * t₁)
        ≤ (2 / 10 ^ 6 : ℝ) * t₁ :=
          mul_le_mul_of_nonneg_left ht_le (by positivity)
      _ = (2 / 10 ^ 6 : ℝ) * t₁ *
            (∑ k' : Fin 4, (Nat.choose 3 k'.val : ℝ) * lam ^ k'.val * (1 - lam) ^ (3 - k'.val)) := by
          rw [sum_cubic_bernstein_eq_one, mul_one]
      _ = ∑ k' : Fin 4,
            (2 / 10 ^ 6 : ℝ) * t₁ * (Nat.choose 3 k'.val : ℝ) *
              (lam ^ k'.val * (1 - lam) ^ (3 - k'.val)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k' _ => by ring
      _ ≤ ∑ k' : Fin 4, C k' * (lam ^ k'.val * (1 - lam) ^ (3 - k'.val)) :=
          Finset.sum_le_sum fun k' _ => hterm k'
      _ = ∑ k' : Fin 4, C k' * lam ^ k'.val * (1 - lam) ^ (3 - k'.val) :=
          Finset.sum_congr rfl fun k' _ => by ring

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_a4_price_inequality (h_lem_8_1 : S_lem_8_1) (h_lem_8_2 : S_lem_8_2) : S_clm_a4_price_inequality := by
  intro g ν wbar c i₀ i₁ k₀ k₁ t₀ t₁ L pᵢ pₖ
    _hg0 _hg1 _hν0 _hνw _hw1 _hi₀ _hi₁ _hk₀ _hk₁ ht₀ ht₀₁ hzero
  dsimp only
  have hpi := affineMap_real_affine pᵢ
  have hpk := affineMap_real_affine pₖ
  have hLi0 := L_zVec_fst_affine L g ν wbar c i₀ i₁
  have hLi1 := L_zVec_snd_affine L g ν wbar c i₀ i₁
  have hLk0 := L_zVec_fst_affine L g ν wbar c k₀ k₁
  have hLk1 := L_zVec_snd_affine L g ν wbar c k₀ k₁
  have hJi0 := hinge0_affine g ν wbar c i₀ i₁
  have hJi1 := hinge1_affine g ν wbar c i₀ i₁
  have hUi := excessU_affine g ν wbar c i₀ i₁
  have hVi := excessV_affine g ν wbar c i₀ i₁
  have hJk0 := hinge0_affine g ν wbar c k₀ k₁
  have hJk1 := hinge1_affine g ν wbar c k₀ k₁
  have hUk := excessU_affine g ν wbar c k₀ k₁
  have hVk := excessV_affine g ν wbar c k₀ k₁
  have hbern : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      pᵢ ((1 - lam) * t₀ + lam * t₁) + pₖ ((1 - lam) * t₀ + lam * t₁) -
        (2 * ((1 - lam) * t₀ + lam * t₁) +
          dot (L (zVec g ν wbar c i₀ i₁ ((1 - lam) * t₀ + lam * t₁)))
            (dCross g ν wbar c k₀ k₁ ((1 - lam) * t₀ + lam * t₁) ((1 - lam) * t₀ + lam * t₁)) +
          dot (L (zVec g ν wbar c k₀ k₁ ((1 - lam) * t₀ + lam * t₁)))
            (dCross g ν wbar c i₀ i₁ ((1 - lam) * t₀ + lam * t₁) ((1 - lam) * t₀ + lam * t₁))) =
      ∑ k' : Fin 4,
        bernsteinCoeff g ν wbar c i₀ i₁ k₀ k₁ t₀ t₁ L pᵢ pₖ k' *
          lam ^ (k' : ℕ) * (1 - lam) ^ (3 - (k' : ℕ)) := by
    intro lam _hlam
    simp only [bernsteinCoeff, dot, dCross, endpt]
    rw [hpi, hpk, hLi0, hLi1, hLk0, hLk1, hJi0, hJi1, hUi, hVi, hJk0, hJk1, hUk, hVk]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    norm_num
    ring
  have hC0 : t₀ = 0 → bernsteinCoeff g ν wbar c i₀ i₁ k₀ k₁ t₀ t₁ L pᵢ pₖ 0 = 0 := by
    intro ht0
    obtain ⟨hc0, hpᵢ0, hpₖ0⟩ := hzero ht0
    subst ht0 hc0
    simp only [bernsteinCoeff, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, endpt, dCross, hinge0, hinge1, dot]
    norm_num [hpᵢ0, hpₖ0]
  refine ⟨?_, hbern, hC0, ?_⟩
  · -- Part 1: slack is represented by a polynomial of degree ≤ 3.
    let fpi := fun t => pᵢ t
    let fpk := fun t => pₖ t
    let fLi0 := fun t => (L (zVec g ν wbar c i₀ i₁ t)).1
    let fLi1 := fun t => (L (zVec g ν wbar c i₀ i₁ t)).2
    let fLk0 := fun t => (L (zVec g ν wbar c k₀ k₁ t)).1
    let fLk1 := fun t => (L (zVec g ν wbar c k₀ k₁ t)).2
    let fJi0 := fun t => hinge0 g ν wbar c i₀ i₁ t
    let fJi1 := fun t => hinge1 g ν wbar c i₀ i₁ t
    let fUi := fun t => excessU g ν wbar c i₀ i₁ t
    let fVi := fun t => excessV g ν wbar c i₀ i₁ t
    let fJk0 := fun t => hinge0 g ν wbar c k₀ k₁ t
    let fJk1 := fun t => hinge1 g ν wbar c k₀ k₁ t
    let fUk := fun t => excessU g ν wbar c k₀ k₁ t
    let fVk := fun t => excessV g ν wbar c k₀ k₁ t
    let aff := fun (f : ℝ → ℝ) => C (f 0) + C (f 1 - f 0) * X
    let P : ℝ[X] :=
      aff fpi + aff fpk - C 2 * X -
        aff fLi0 * (aff fJk0 - X * aff fUk) -
        aff fLi1 * (aff fJk1 - X * aff fVk) -
        aff fLk0 * (aff fJi0 - X * aff fUi) -
        aff fLk1 * (aff fJi1 - X * aff fVi)
    refine ⟨P, ?_, ?_⟩
    · have h1 : (aff fpi + aff fpk - C 2 * X).natDegree ≤ 3 := by
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
          · exact (natDegree_affine_le _ _).trans (by norm_num)
          · exact (natDegree_affine_le _ _).trans (by norm_num)
        · refine natDegree_mul_le.trans ?_
          have hX : (X : ℝ[X]).natDegree ≤ 1 := natDegree_X_le
          have h2 : (C (2 : ℝ)).natDegree = 0 := natDegree_C 2
          omega
      have ht1 : (aff fLi0 * (aff fJk0 - X * aff fUk)).natDegree ≤ 3 := natDegree_slack_term_le _ _ _ _ _ _
      have ht2 : (aff fLi1 * (aff fJk1 - X * aff fVk)).natDegree ≤ 3 := natDegree_slack_term_le _ _ _ _ _ _
      have ht3 : (aff fLk0 * (aff fJi0 - X * aff fUi)).natDegree ≤ 3 := natDegree_slack_term_le _ _ _ _ _ _
      have ht4 : (aff fLk1 * (aff fJi1 - X * aff fVi)).natDegree ≤ 3 := natDegree_slack_term_le _ _ _ _ _ _
      refine (natDegree_sub_le _ _).trans (max_le ?_ ht4)
      refine (natDegree_sub_le _ _).trans (max_le ?_ ht3)
      refine (natDegree_sub_le _ _).trans (max_le ?_ ht2)
      exact (natDegree_sub_le _ _).trans (max_le h1 ht1)
    · intro t
      simp only [P, aff, eval_sub, eval_add, eval_mul, eval_C, eval_X, dot, dCross]
      rw [← affine_eq_linear fpi hpi t,
          ← affine_eq_linear fpk hpk t,
          ← affine_eq_linear fLi0 hLi0 t,
          ← affine_eq_linear fLi1 hLi1 t,
          ← affine_eq_linear fLk0 hLk0 t,
          ← affine_eq_linear fLk1 hLk1 t,
          ← affine_eq_linear fJi0 hJi0 t,
          ← affine_eq_linear fJi1 hJi1 t,
          ← affine_eq_linear fUi hUi t,
          ← affine_eq_linear fVi hVi t,
          ← affine_eq_linear fJk0 hJk0 t,
          ← affine_eq_linear fJk1 hJk1 t,
          ← affine_eq_linear fUk hUk t,
          ← affine_eq_linear fVk hVk t]
      dsimp only [fpi, fpk, fLi0, fLi1, fLk0, fLk1, fJi0, fJi1, fUi, fVi, fJk0, fJk1, fUk, fVk]
      ring
  · -- Part 4: margin lower bound on [t₀, t₁].
    rintro ⟨hC_pos, hC_rest⟩ t ⟨ht_lo, ht_hi⟩
    have hdiff : 0 < t₁ - t₀ := sub_pos.mpr ht₀₁
    let lam : ℝ := (t - t₀) / (t₁ - t₀)
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr ht_lo) hdiff.le
    have hlam1 : lam ≤ 1 := (div_le_one hdiff).mpr (by linarith)
    have hparam : (1 - lam) * t₀ + lam * t₁ = t := by
      dsimp only [lam]
      field_simp [hdiff.ne']
      ring
    have hbound := bernstein_margin_bound t₀ t₁ lam ht₀ ht₀₁.le hlam0 hlam1
      (bernsteinCoeff g ν wbar c i₀ i₁ k₀ k₁ t₀ t₁ L pᵢ pₖ)
      (fun ht0p k' => by
        by_cases hk : k' = 0
        · subst hk; exact hC_pos ht0p
        · exact hC_rest k' hk)
      (fun ht0 => ⟨hC0 ht0, hC_rest⟩)
    have hval := hbern lam ⟨hlam0, hlam1⟩
    rw [hparam] at hbound hval
    linarith

end UL
