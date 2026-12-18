import UL.Stmt.clm_c_ell_bound
import UL.Stmt.lem_5_1
set_option autoImplicit false

namespace UL

namespace Proof_clm_c_ell_bound

private noncomputable def stepR (D : ℤ) (q : ℝ) (x : ℝ) (j : ℕ) : ℝ :=
  (D : ℝ) + x * q / (j : ℝ)

private lemma foldl_stepZ_bounds (D : ℤ) (hD : 0 ≤ D) (q : ℝ) (hq : 0 ≤ q)
    (L : List ℕ) :
    ∀ (v₀ : ℤ) (x₀ : ℝ), D ≤ v₀ → (v₀ : ℝ) ≤ x₀ →
      D ≤ (L.foldl (fun (v : ℤ) (j : ℕ) => D + ⌊(v : ℝ) * q / (j : ℝ)⌋) v₀ : ℤ) ∧
      ((L.foldl (fun (v : ℤ) (j : ℕ) => D + ⌊(v : ℝ) * q / (j : ℝ)⌋) v₀ : ℤ) : ℝ) ≤
        L.foldl (stepR D q) x₀ := by
  induction L with
  | nil =>
    intro v₀ x₀ hv hvx
    exact ⟨hv, hvx⟩
  | cons j js ih =>
    intro v₀ x₀ hv hvx
    simp only [List.foldl_cons]
    apply ih
    · have hv0 : (0 : ℝ) ≤ (v₀ : ℝ) := by exact_mod_cast le_trans hD hv
      have hterm : 0 ≤ (v₀ : ℝ) * q / (j : ℝ) := by positivity
      have hfl : 0 ≤ ⌊(v₀ : ℝ) * q / (j : ℝ)⌋ := Int.floor_nonneg.mpr hterm
      omega
    · dsimp [stepR]
      push_cast
      have hfl : (⌊(v₀ : ℝ) * q / (j : ℝ)⌋ : ℝ) ≤ (v₀ : ℝ) * q / (j : ℝ) :=
        Int.floor_le _
      have hmono : (v₀ : ℝ) * q / (j : ℝ) ≤ x₀ * q / (j : ℝ) := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg j)
        exact mul_le_mul_of_nonneg_right hvx hq
      linarith

private lemma foldl_range'_reverse_stepR (D : ℤ) (q : ℝ) (k : ℕ) :
    ∀ (a : ℕ),
      (List.range' (a + 1) k).reverse.foldl (stepR D q) (D : ℝ) =
        (D : ℝ) * ∑ i ∈ Finset.range (k + 1),
          q ^ i * ((Nat.factorial a : ℝ) / (Nat.factorial (a + i) : ℝ)) := by
  induction k with
  | zero =>
    intro a
    have hfa : (Nat.factorial a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    simp [List.range', hfa]
  | succ k ih =>
    intro a
    rw [List.range'_succ, List.reverse_cons, List.foldl_concat]
    rw [ih (a + 1)]
    dsimp [stepR]
    have ha1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfactor :
        (D : ℝ) + (D : ℝ) * (∑ i ∈ Finset.range (k + 1),
          q ^ i * ((Nat.factorial (a + 1) : ℝ) / (Nat.factorial (a + 1 + i) : ℝ))) *
            q / ((a + 1 : ℕ) : ℝ) =
        (D : ℝ) * (1 + (∑ i ∈ Finset.range (k + 1),
          q ^ i * ((Nat.factorial (a + 1) : ℝ) / (Nat.factorial (a + 1 + i) : ℝ))) *
            q / ((a + 1 : ℕ) : ℝ)) := by ring
    rw [hfactor]
    congr 1
    rw [Finset.sum_mul, Finset.sum_div]
    have hsum :
        (∑ i ∈ Finset.range (k + 1),
          q ^ i * ((Nat.factorial (a + 1) : ℝ) /
            (Nat.factorial (a + 1 + i) : ℝ)) * q / ((a + 1 : ℕ) : ℝ)) =
        ∑ i ∈ Finset.range (k + 1),
          q ^ (i + 1) * ((Nat.factorial a : ℝ) /
            (Nat.factorial (a + (i + 1)) : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfac : (Nat.factorial (a + 1) : ℝ) = ((a + 1 : ℕ) : ℝ) * (Nat.factorial a : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hidx : a + 1 + i = a + (i + 1) := by omega
      rw [hfac, hidx, pow_succ]
      field_simp [ha1]
    rw [hsum]
    rw [Finset.sum_range_succ' (fun i =>
      q ^ i * ((Nat.factorial a : ℝ) / (Nat.factorial (a + i) : ℝ))) (k + 1)]
    have h0 : q ^ 0 * ((Nat.factorial a : ℝ) / (Nat.factorial (a + 0) : ℝ)) = 1 := by
      have hfa : (Nat.factorial a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      simp [hfa]
    rw [h0, add_comm]

private lemma exp_ceil_bound_of_bounds (D v : ℤ) (hD_pos : 0 < D) (n : ℕ) (q : ℝ) (hq : 0 ≤ q)
    (hv_ge : D ≤ v)
    (hv_le_sum : (v : ℝ) ≤ (D : ℝ) * ∑ i ∈ Finset.range (n + 1), q ^ i / (Nat.factorial i : ℝ)) :
    1 - Real.exp (-q) ≥ 1 - (⌈(D : ℝ) ^ 2 / (v : ℝ)⌉ : ℝ) / (D : ℝ) := by
  have hDR_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hv_pos : (0 : ℝ) < (v : ℝ) := by
    have : (0 : ℤ) < v := lt_of_lt_of_le hD_pos hv_ge
    exact_mod_cast this
  have hv_le_exp : (v : ℝ) ≤ (D : ℝ) * Real.exp q :=
    le_trans hv_le_sum
      (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hq (n + 1)) (le_of_lt hDR_pos))
  have hexp_neg_le : Real.exp (-q) ≤ (D : ℝ) / (v : ℝ) := by
    rw [Real.exp_neg, le_div_iff₀ hv_pos, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos q)]
    linarith [hv_le_exp]
  have hdiv_le_ceil : (D : ℝ) / (v : ℝ) ≤ (⌈(D : ℝ) ^ 2 / (v : ℝ)⌉ : ℝ) / (D : ℝ) := by
    have hsq : (D : ℝ) / (v : ℝ) = ((D : ℝ) ^ 2 / (v : ℝ)) / (D : ℝ) := by
      field_simp [ne_of_gt hDR_pos]
    rw [hsq]
    exact div_le_div_of_nonneg_right (Int.le_ceil _) (le_of_lt hDR_pos)
  linarith

private lemma foldl_cast_list (L : List ℕ) (f : ℤ → ℝ → ℤ) :
    ∀ v₀ : ℤ, List.foldl f v₀ (do let a ← L; pure (a : ℝ)) =
      L.foldl (fun v (a : ℕ) => f v (a : ℝ)) v₀ := by
  induction L with
  | nil => intro v₀; rfl
  | cons a as ih =>
    intro v₀
    change List.foldl f v₀ ((a : ℝ) :: (do let b ← as; pure (b : ℝ))) = _
    simp only [List.foldl_cons]
    exact ih (f v₀ (a : ℝ))

lemma clm_c_ell_bound_aux (D : ℤ) (hD_pos : 0 < D) (n : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    let v : ℤ := (List.range' 1 n).reverse.foldl (fun v j => D + ⌊(v : ℝ) * q / (j : ℝ)⌋) D
    1 - Real.exp (-q) ≥ 1 - (⌈(D : ℝ) ^ 2 / (v : ℝ)⌉ : ℝ) / (D : ℝ) := by
  have hcast := foldl_cast_list (List.range' 1 n).reverse
    (fun (v : ℤ) (j : ℝ) => D + ⌊(v : ℝ) * q / j⌋) D
  have hbounds :=
    foldl_stepZ_bounds D (le_of_lt hD_pos) q hq (List.range' 1 n).reverse D (D : ℝ) le_rfl le_rfl
  have hR_eq : (List.range' 1 n).reverse.foldl (stepR D q) (D : ℝ) =
      (D : ℝ) * ∑ i ∈ Finset.range (n + 1), q ^ i / (Nat.factorial i : ℝ) := by
    have h := foldl_range'_reverse_stepR D q n 0
    simpa using h
  refine exp_ceil_bound_of_bounds D _ hD_pos n q hq ?_ ?_
  · rw [hcast]
    exact hbounds.1
  · rw [hcast]
    exact hR_eq ▸ hbounds.2

end Proof_clm_c_ell_bound

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_c_ell_bound (h_lem_5_1 : S_lem_5_1) : S_clm_c_ell_bound := by
  clear h_lem_5_1
  exact fun q hq => Proof_clm_c_ell_bound.clm_c_ell_bound_aux (2 ^ 44) (by norm_num) 28 q hq

end UL
