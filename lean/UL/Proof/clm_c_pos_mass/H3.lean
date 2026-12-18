import UL.Stmt.clm_c_pos_mass

set_option autoImplicit false

namespace UL.Proof_clm_c_pos_mass

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Pointwise upper bound on the rounded Bernoulli convolution weights in terms of exact binomial
probabilities scaled by `W0`. -/
lemma bernoulliConv_le_binomial (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ m r : ℕ,
      (bernoulliConv p m r : ℝ) ≤
        (W0 : ℝ) * ((m.choose r : ℝ) * p ^ r * (1 - p) ^ (m - r))
  | 0, 0 => by
    simp [bernoulliConv]
  | 0, r + 1 => by
    simp [bernoulliConv]
  | m + 1, 0 => by
    have hih := bernoulliConv_le_binomial p hp0 hp1 m 0
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have harg : 0 ≤ (1 - p) * (bernoulliConv p m 0 : ℝ) := mul_nonneg h1p (Nat.cast_nonneg _)
    have hfl : (bernoulliConv p (m + 1) 0 : ℝ) ≤ (1 - p) * (bernoulliConv p m 0 : ℝ) := by
      simpa [bernoulliConv, bernoulliConvStep] using Nat.floor_le harg
    have hmul : (1 - p) * (bernoulliConv p m 0 : ℝ) ≤
        (1 - p) * ((W0 : ℝ) * ((m.choose 0 : ℝ) * p ^ 0 * (1 - p) ^ (m - 0))) :=
      mul_le_mul_of_nonneg_left hih h1p
    refine hfl.trans (hmul.trans_eq ?_)
    simp [pow_succ']
    ring
  | m + 1, r + 1 => by
    have hih1 := bernoulliConv_le_binomial p hp0 hp1 m (r + 1)
    have hih0 := bernoulliConv_le_binomial p hp0 hp1 m r
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have harg :
        0 ≤ (1 - p) * (bernoulliConv p m (r + 1) : ℝ) + p * (bernoulliConv p m r : ℝ) :=
      add_nonneg (mul_nonneg h1p (Nat.cast_nonneg _)) (mul_nonneg hp0 (Nat.cast_nonneg _))
    have hfl :
        (bernoulliConv p (m + 1) (r + 1) : ℝ) ≤
          (1 - p) * (bernoulliConv p m (r + 1) : ℝ) + p * (bernoulliConv p m r : ℝ) := by
      simpa [bernoulliConv, bernoulliConvStep] using Nat.floor_le harg
    have hsum :
        (1 - p) * (bernoulliConv p m (r + 1) : ℝ) + p * (bernoulliConv p m r : ℝ) ≤
          (1 - p) * ((W0 : ℝ) * ((m.choose (r + 1) : ℝ) * p ^ (r + 1) * (1 - p) ^ (m - (r + 1)))) +
            p * ((W0 : ℝ) * ((m.choose r : ℝ) * p ^ r * (1 - p) ^ (m - r))) :=
      add_le_add (mul_le_mul_of_nonneg_left hih1 h1p) (mul_le_mul_of_nonneg_left hih0 hp0)
    refine hfl.trans (hsum.trans_eq ?_)
    rw [Nat.choose_succ_succ]
    push_cast
    by_cases hrm : r + 1 ≤ m
    · have h2 : m - r = (m - (r + 1)) + 1 := by omega
      rw [h2, pow_succ', pow_succ]
      ring
    · have hm : m < r + 1 := Nat.lt_of_not_ge hrm
      have hch : m.choose (r + 1) = 0 := Nat.choose_eq_zero_of_lt hm
      simp [hch, pow_succ']
      ring

/-- Rounded Bernoulli convolution tail sum is at most `W0` times the corresponding `PMF.binomial`
upper tail probability. -/
lemma binomTailLowerNum_le_mul_binomialTail (n k : ℕ) (pNN : ℝ≥0) (hp : pNN ≤ 1) :
    (binomTailLowerNum n (pNN : ℝ) k : ℝ) ≤
      (W0 : ℝ) * (PMF.binomial pNN hp n).toMeasure.real {r : Fin (n + 1) | k ≤ (r : ℕ)} := by
  have hp0 : (0 : ℝ) ≤ (pNN : ℝ) := pNN.coe_nonneg
  have hp1 : (pNN : ℝ) ≤ 1 := hp
  have hconv :
      (binomTailLowerNum n (pNN : ℝ) k : ℝ) ≤
        (W0 : ℝ) * ∑ r ∈ Finset.Icc k n,
          ((n.choose r : ℝ) * (pNN : ℝ) ^ r * (1 - (pNN : ℝ)) ^ (n - r)) := by
    unfold binomTailLowerNum
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => bernoulliConv_le_binomial (pNN : ℝ) hp0 hp1 n r
  refine hconv.trans_eq ?_
  congr 1
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun r : Fin (n + 1) => k ≤ (r : ℕ)
  have hset : {r : Fin (n + 1) | k ≤ (r : ℕ)} = (S : Set (Fin (n + 1))) := by
    ext r
    simp [S]
  rw [hset, measureReal_def, PMF.toMeasure_apply_finset]
  have hsum_nnreal :
      (∑ r ∈ S, PMF.binomial pNN hp n r).toReal =
        ∑ r ∈ S, (PMF.binomial pNN hp n r).toReal := by
    refine ENNReal.toReal_sum fun r _ => ?_
    exact PMF.apply_ne_top _ _
  rw [hsum_nnreal]
  symm
  refine Finset.sum_bij (fun r _ => (r : ℕ))
    (fun r hr => by
      rw [Finset.mem_filter] at hr
      exact Finset.mem_Icc.mpr ⟨hr.2, Nat.lt_succ_iff.mp r.isLt⟩)
    (fun r₁ _ r₂ _ h => Fin.ext h)
    (fun r hr => by
      have hr' := Finset.mem_Icc.mp hr
      refine ⟨⟨r, Nat.lt_succ_of_le hr'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'.1⟩, rfl⟩)
    (fun r _ => ?_)
  dsimp only
  rw [PMF.binomial_apply, Fin.val_last, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.coe_toReal,
    ENNReal.toReal_sub_of_le (ENNReal.coe_le_one_iff.mpr hp) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.coe_toReal]
  ring

/-- Rounded `posMass` lower-bounds the joint rank-and-class probability. -/
theorem posMass_le_of_eq (nRivals j : ℕ) (hj : j ≤ nRivals)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {jointProb : ℝ} (hnonneg : 0 ≤ jointProb)
    (hjoint : jointProb =
      ((PMF.binomial ⟨b, le_trans ha hab⟩ hb (nRivals + 1)).toMeasure.real
          {r : Fin (nRivals + 2) | j + 1 ≤ (r : ℕ)} +
        (PMF.binomial ⟨1 - a, sub_nonneg.mpr (le_trans hab hb)⟩ (sub_le_self 1 ha)
          (nRivals + 1)).toMeasure.real
          {r : Fin (nRivals + 2) | nRivals + 1 - j ≤ (r : ℕ)} - 1) /
        ((nRivals : ℝ) + 1)) :
    posMass nRivals j a b ≤ jointProb := by
  unfold posMass posMassNum
  rw [if_pos hj]
  set bNN : ℝ≥0 := ⟨b, le_trans ha hab⟩
  set oneSubANN : ℝ≥0 := ⟨1 - a, sub_nonneg.mpr (le_trans hab hb)⟩
  set tailB : ℕ := binomTailLowerNum (nRivals + 1) b (j + 1)
  set tailA : ℕ := binomTailLowerNum (nRivals + 1) (1 - a) (nRivals + 1 - j)
  set diffZ : ℤ := (tailB : ℤ) + (tailA : ℤ) - (W0 : ℤ)
  have hW0_pos : (0 : ℝ) < (W0 : ℝ) := by unfold W0; positivity
  have hn_pos : (0 : ℝ) < (nRivals : ℝ) + 1 := by positivity
  change ((diffZ.toNat / (nRivals + 1) : ℕ) : ℝ) / (W0 : ℝ) ≤ jointProb
  by_cases hdiff : diffZ < 0
  · have htoNat : diffZ.toNat = 0 := Int.toNat_of_nonpos hdiff.le
    rw [htoNat, Nat.zero_div]
    simpa using hnonneg
  · have hdiff_nonneg : 0 ≤ diffZ := not_lt.mp hdiff
    have hdiv_nat :
        ((diffZ.toNat / (nRivals + 1) : ℕ) : ℝ) ≤ (diffZ.toNat : ℝ) / ((nRivals : ℝ) + 1) := by
      rw [le_div_iff₀ hn_pos]
      have hnat : diffZ.toNat / (nRivals + 1) * (nRivals + 1) ≤ diffZ.toNat :=
        Nat.div_mul_le_self diffZ.toNat (nRivals + 1)
      exact_mod_cast hnat
    have htoNat_real : (diffZ.toNat : ℝ) = (tailB : ℝ) + (tailA : ℝ) - (W0 : ℝ) := by
      have hz : ((diffZ.toNat : ℤ) : ℝ) = (diffZ : ℝ) := by
        rw [Int.toNat_of_nonneg hdiff_nonneg]
      push_cast [diffZ] at hz
      exact hz
    have hB :
        (tailB : ℝ) ≤
          (W0 : ℝ) *
            (PMF.binomial bNN hb (nRivals + 1)).toMeasure.real
              {r : Fin (nRivals + 2) | j + 1 ≤ (r : ℕ)} :=
      binomTailLowerNum_le_mul_binomialTail (nRivals + 1) (j + 1) bNN hb
    have hA :
        (tailA : ℝ) ≤
          (W0 : ℝ) *
            (PMF.binomial oneSubANN (sub_le_self 1 ha) (nRivals + 1)).toMeasure.real
              {r : Fin (nRivals + 2) | nRivals + 1 - j ≤ (r : ℕ)} :=
      binomTailLowerNum_le_mul_binomialTail (nRivals + 1) (nRivals + 1 - j)
        oneSubANN (sub_le_self 1 ha)
    have hnum_le :
        (diffZ.toNat : ℝ) ≤
          (W0 : ℝ) *
            ((PMF.binomial bNN hb (nRivals + 1)).toMeasure.real
                {r : Fin (nRivals + 2) | j + 1 ≤ (r : ℕ)} +
              (PMF.binomial oneSubANN (sub_le_self 1 ha) (nRivals + 1)).toMeasure.real
                {r : Fin (nRivals + 2) | nRivals + 1 - j ≤ (r : ℕ)} - 1) := by
      rw [htoNat_real]
      linarith
    calc
      ((diffZ.toNat / (nRivals + 1) : ℕ) : ℝ) / (W0 : ℝ)
          ≤ ((diffZ.toNat : ℝ) / ((nRivals : ℝ) + 1)) / (W0 : ℝ) :=
            div_le_div_of_nonneg_right hdiv_nat hW0_pos.le
      _ ≤ (((W0 : ℝ) *
              ((PMF.binomial bNN hb (nRivals + 1)).toMeasure.real
                  {r : Fin (nRivals + 2) | j + 1 ≤ (r : ℕ)} +
                (PMF.binomial oneSubANN (sub_le_self 1 ha) (nRivals + 1)).toMeasure.real
                  {r : Fin (nRivals + 2) | nRivals + 1 - j ≤ (r : ℕ)} - 1)) /
            ((nRivals : ℝ) + 1)) / (W0 : ℝ) := by
            gcongr
      _ = ((PMF.binomial bNN hb (nRivals + 1)).toMeasure.real
              {r : Fin (nRivals + 2) | j + 1 ≤ (r : ℕ)} +
            (PMF.binomial oneSubANN (sub_le_self 1 ha) (nRivals + 1)).toMeasure.real
              {r : Fin (nRivals + 2) | nRivals + 1 - j ≤ (r : ℕ)} - 1) /
          ((nRivals : ℝ) + 1) := by
            field_simp [hW0_pos.ne']
      _ = jointProb := hjoint.symm

end UL.Proof_clm_c_pos_mass
