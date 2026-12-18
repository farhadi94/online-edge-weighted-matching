import UL.Stmt.clm_price_averaging
import UL.Stmt.lem_8_1
set_option autoImplicit false

namespace UL

private lemma pairDot_sum_smul_left {K : Type*} (s : Finset K) (w : K → ℝ)
    (u : K → ℝ × ℝ) (v : ℝ × ℝ) :
    pairDot (∑ i ∈ s, w i • u i) v = ∑ i ∈ s, w i * pairDot (u i) v := by
  simp only [pairDot, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma pairDot_sum_smul_right {K : Type*} (s : Finset K) (w : K → ℝ)
    (u : ℝ × ℝ) (v : K → ℝ × ℝ) :
    pairDot u (∑ i ∈ s, w i • v i) = ∑ i ∈ s, w i * pairDot u (v i) := by
  simp only [pairDot, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_price_averaging (h_lem_8_1 : S_lem_8_1) : S_clm_price_averaging := by
  clear h_lem_8_1
  intro K s L lam p zVec DVec z D t hlam_nonneg hlam_sum hz_sum hD_sum hp_le hprice
  dsimp only [avgPrice]
  have hL_sum : ∑ i ∈ s, lam i • L (zVec i) = L z := by
    have hmap := s.map_affineCombination zVec lam hlam_sum L
    rw [Finset.affineCombination_eq_linear_combination s zVec lam hlam_sum, hz_sum,
      Finset.affineCombination_eq_linear_combination s (L ∘ zVec) lam hlam_sum] at hmap
    exact hmap.symm
  have hsum_ineq :
      ∑ i ∈ s, ∑ k ∈ s,
        (lam i * lam k) *
          (2 * t + pairDot (L (zVec i)) (DVec k) + pairDot (L (zVec k)) (DVec i)) ≤
      ∑ i ∈ s, ∑ k ∈ s, (lam i * lam k) * (p i + p k) := by
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk => ?_
    rcases lt_or_eq_of_le (hlam_nonneg i hi) with hi_pos | hi_zero
    · rcases lt_or_eq_of_le (hlam_nonneg k hk) with hk_pos | hk_zero
      · exact mul_le_mul_of_nonneg_left
          (hprice i hi k hk hi_pos hk_pos) (mul_nonneg hi_pos.le hk_pos.le)
      · simp [← hk_zero]
    · simp [← hi_zero]
  have hLHS :
      (∑ i ∈ s, ∑ k ∈ s,
        (lam i * lam k) *
          (2 * t + pairDot (L (zVec i)) (DVec k) + pairDot (L (zVec k)) (DVec i))) =
      2 * (t + pairDot (L z) D) := by
    have h1 : (∑ i ∈ s, ∑ k ∈ s, (lam i * lam k) * (2 * t)) = 2 * t := by
      simp_rw [← Finset.sum_mul]
      rw [← Finset.sum_mul_sum, hlam_sum, mul_one, one_mul]
    have h2 :
        (∑ i ∈ s, ∑ k ∈ s, (lam i * lam k) * pairDot (L (zVec i)) (DVec k)) =
        pairDot (L z) D := by
      rw [← hL_sum, ← hD_sum, pairDot_sum_smul_left]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pairDot_sum_smul_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have h3 :
        (∑ i ∈ s, ∑ k ∈ s, (lam i * lam k) * pairDot (L (zVec k)) (DVec i)) =
        pairDot (L z) D := by
      rw [Finset.sum_comm, ← hL_sum, ← hD_sum, pairDot_sum_smul_left]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pairDot_sum_smul_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hsplit :
        (∑ i ∈ s, ∑ k ∈ s,
          (lam i * lam k) *
            (2 * t + pairDot (L (zVec i)) (DVec k) + pairDot (L (zVec k)) (DVec i))) =
        (∑ i ∈ s, ∑ k ∈ s, (lam i * lam k) * (2 * t)) +
        (∑ i ∈ s, ∑ k ∈ s, (lam i * lam k) * pairDot (L (zVec i)) (DVec k)) +
        (∑ i ∈ s, ∑ k ∈ s, (lam i * lam k) * pairDot (L (zVec k)) (DVec i)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit, h1, h2, h3]
    ring
  have hRHS :
      (∑ i ∈ s, ∑ k ∈ s, (lam i * lam k) * (p i + p k)) =
      2 * (∑ k ∈ s, lam k * p k) := by
    have hsplit :
        (∑ i ∈ s, ∑ k ∈ s, (lam i * lam k) * (p i + p k)) =
        (∑ i ∈ s, ∑ k ∈ s, (lam i * p i) * lam k) +
        (∑ i ∈ s, ∑ k ∈ s, lam i * (lam k * p k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit, ← Finset.sum_mul_sum, ← Finset.sum_mul_sum, hlam_sum, mul_one, one_mul]
    ring
  constructor
  · rw [hLHS, hRHS] at hsum_ineq
    linarith
  · calc
      ∑ k ∈ s, lam k * p k ≤ ∑ k ∈ s, lam k * (t / sec7M) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rcases lt_or_eq_of_le (hlam_nonneg k hk) with hk_pos | hk_zero
        · exact mul_le_mul_of_nonneg_left (hp_le k hk hk_pos) hk_pos.le
        · simp [← hk_zero]
      _ = (∑ k ∈ s, lam k) * (t / sec7M) := (Finset.sum_mul s lam (t / sec7M)).symm
      _ = t / sec7M := by rw [hlam_sum, one_mul]

end UL
