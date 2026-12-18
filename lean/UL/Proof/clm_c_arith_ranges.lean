import UL.Stmt.clm_c_arith_ranges
import UL.Stmt.clm_c_marked_branches
set_option autoImplicit false

section Helpers

open UL (encE encP W0 S_clm_c_arith_ranges)
open UL.ClmCArithRanges

private lemma fitsInt64_of_nat_le {n : ℕ} (hn : n ≤ 2 ^ 63 - 1) : fitsInt64 (n : ℤ) := by
  refine ⟨le_trans (by norm_num) (Int.natCast_nonneg n), ?_⟩
  have h1 : (n : ℤ) ≤ ((2 ^ 63 - 1 : ℕ) : ℤ) := Int.ofNat_le.mpr hn
  have h2 : ((2 ^ 63 - 1 : ℕ) : ℤ) = 2 ^ 63 - 1 := by norm_num
  linarith

private lemma fitsInt128_of_nat_le {n : ℕ} (hn : n ≤ 2 ^ 127 - 1) : fitsInt128 (n : ℤ) := by
  refine ⟨le_trans (by norm_num) (Int.natCast_nonneg n), ?_⟩
  have h1 : (n : ℤ) ≤ ((2 ^ 127 - 1 : ℕ) : ℤ) := Int.ofNat_le.mpr hn
  have h2 : ((2 ^ 127 - 1 : ℕ) : ℤ) = 2 ^ 127 - 1 := by norm_num
  linarith

private lemma fitsInt64_of_abs_le {M z : ℤ} (hM : M ≤ 30720 * scoreD) (hz : |z| ≤ M) :
    fitsInt64 z := by
  have h1 := abs_le.mp (hz.trans hM)
  have hnum : 30720 * scoreD ≤ 2 ^ 63 - 1 := by norm_num [scoreD]
  exact ⟨by linarith, by linarith⟩

private lemma fixedBoxPriceB_nonneg (t h Hlo l m al be : ℕ) :
    0 ≤ fixedBoxPriceB t h Hlo l m al be := by
  unfold fixedBoxPriceB
  exact le_trans (by positivity) (le_max_right _ _)

private lemma abs_ediv_le_of_abs_le {a b M : ℤ} (hb : 1 ≤ b) (hM : 0 ≤ M) (ha : |a| ≤ M) :
    |a / b| ≤ M := by
  rw [abs_le] at ha ⊢
  constructor
  · apply Int.le_ediv_of_mul_le (by omega)
    nlinarith
  · apply Int.ediv_le_of_le_mul (by omega)
    nlinarith

private lemma abs_supportStepInc_le {v : Fin (meshN + 1) → ℤ}
    (hv : ∀ k, |v k| ≤ 32 * scoreD) (s : SupportStep v) :
    |(supportStepInc s).1| ≤ 1280 * scoreD ∧
    |(supportStepInc s).2.1| ≤ 1280 * scoreD ∧
    |(supportStepInc s).2.2| ≤ 1280 * scoreD := by
  have hD : 0 ≤ scoreD := by norm_num [scoreD]
  cases s with
  | interior m =>
    have hm := abs_le.mp (hv m)
    simp only [supportStepInc, abs_zero]
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by positivity, by positivity⟩
  | segment right i p hi hp =>
    have hvi := abs_le.mp (hv ⟨i, by omega⟩)
    have hvp := abs_le.mp (hv ⟨p, by omega⟩)
    have hden : (1 : ℤ) ≤ (p : ℤ) - (i : ℤ) := by omega
    have hmesh : (meshN : ℤ) = 20 := rfl
    have hpz : (0 : ℤ) ≤ p ∧ (p : ℤ) ≤ 20 := by
      simp only [meshN] at hp; omega
    have hiz : (0 : ℤ) ≤ i ∧ (i : ℤ) ≤ 20 := by
      simp only [meshN] at hp; omega
    have hnum1 : |(p : ℤ) * v ⟨i, by omega⟩ - (i : ℤ) * v ⟨p, by omega⟩| ≤ 1280 * scoreD := by
      rw [abs_le]; constructor <;> nlinarith
    have hnum2 : |(meshN : ℤ) * (v ⟨p, by omega⟩ - v ⟨i, by omega⟩)| ≤ 1280 * scoreD := by
      rw [abs_le, hmesh]; constructor <;> linarith
    have h1 := abs_ediv_le_of_abs_le hden (by linarith) hnum1
    have h2 := abs_ediv_le_of_abs_le hden (by linarith) hnum2
    cases right <;> simp only [supportStepInc, Bool.false_eq_true, ↓reduceIte, abs_zero]
    · exact ⟨h1, by linarith, h2⟩
    · exact ⟨h1, h2, by linarith⟩

private lemma prove_clm_c_arith_ranges : S_clm_c_arith_ranges := by
  intro K n' hK hn'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Bit-flip probability rounding numerator
    intro tilt T mass htilt hT hmass
    have h4T : 4 * (T * (encE - T)) ≤ encE ^ 2 := by
      zify [hT]
      nlinarith [sq_nonneg ((2 : ℤ) * T - encE)]
    have hdiv : 400 * 2 ^ 44 * K * encE ^ 2 / 4 = 100 * 2 ^ 44 * K * encE ^ 2 := by
      have hmul : 400 * 2 ^ 44 * K * encE ^ 2 = (100 * 2 ^ 44 * K * encE ^ 2) * 4 := by ring
      rw [hmul, Nat.mul_div_cancel _ (by decide)]
    have h1 : flipProbNumerator tilt T mass ≤ 400 * 2 ^ 44 * K * encE ^ 2 / 4 := by
      unfold flipProbNumerator
      rw [hdiv]
      calc
        tilt * 2 ^ 44 * T * mass
            ≤ 400 * 2 ^ 44 * T * (K * (encE - T)) := by gcongr
        _ = (100 * 2 ^ 44 * K) * (4 * (T * (encE - T))) := by ring
        _ ≤ (100 * 2 ^ 44 * K) * encE ^ 2 := by gcongr
        _ = 100 * 2 ^ 44 * K * encE ^ 2 := by ring
    have hK_bound : 400 * 2 ^ 44 * K * encE ^ 2 / 4 ≤ 400 * 2 ^ 44 * (6 * 10 ^ 6) * encE ^ 2 / 4 := by
      gcongr
    have h2 : ((400 * 2 ^ 44 * K * encE ^ 2 / 4 : ℕ) : ℝ) < (106 / 100 : ℝ) * (10 : ℝ) ^ 38 := by
      have hcast : ((400 * 2 ^ 44 * K * encE ^ 2 / 4 : ℕ) : ℝ) ≤
          ((400 * 2 ^ 44 * (6 * 10 ^ 6) * encE ^ 2 / 4 : ℕ) : ℝ) := by
        exact_mod_cast hK_bound
      have hnum : ((400 * 2 ^ 44 * (6 * 10 ^ 6) * encE ^ 2 / 4 : ℕ) : ℝ) < (106 / 100 : ℝ) * (10 : ℝ) ^ 38 := by
        norm_num [encE]
      exact lt_of_le_of_lt hcast hnum
    have h3 : ((106 / 100 : ℝ) * (10 : ℝ) ^ 38) < ((2 ^ 127 - 1 : ℕ) : ℝ) := by
      norm_num
    have h4 : fitsInt128 (flipProbNumerator tilt T mass : ℤ) := by
      have hnum : 400 * 2 ^ 44 * (6 * 10 ^ 6) * encE ^ 2 / 4 ≤ 2 ^ 127 - 1 := by
        norm_num [encE]
      exact fitsInt128_of_nat_le ((h1.trans hK_bound).trans hnum)
    exact ⟨h1, h2, h3, h4⟩
  · -- (2) Fixed-box price numerator
    intro t h Hlo l m al be ht _hl _hm _hal _hbe b hb
    have hb_nonneg : 0 ≤ b := fixedBoxPriceB_nonneg t h Hlo l m al be
    clear_value b
    have hb_le : b ≤ (encE : ℤ) ^ 3 := by
      have htZ : (t : ℤ) ≤ (scaledM : ℤ) := Int.ofNat_le.mpr ht
      have hE3 : (0 : ℤ) ≤ (encE : ℤ) ^ 3 := pow_nonneg (Int.natCast_nonneg encE) 3
      have h1 : b * (scaledM : ℤ) ≤ (encE : ℤ) ^ 3 * (scaledM : ℤ) := by
        calc
          b * (scaledM : ℤ) ≤ (t : ℤ) * (encE : ℤ) ^ 3 := hb
          _ ≤ (scaledM : ℤ) * (encE : ℤ) ^ 3 := mul_le_mul_of_nonneg_right htZ hE3
          _ = (encE : ℤ) ^ 3 * (scaledM : ℤ) := by ring
      exact le_of_mul_le_mul_right h1 (by norm_num [scaledM])
    have h0 : 0 ≤ b * (encP : ℤ) := mul_nonneg hb_nonneg (Int.natCast_nonneg encP)
    have h1 : b * (encP : ℤ) ≤ (encP : ℤ) * (encE : ℤ) ^ 3 := by
      calc
        b * (encP : ℤ) ≤ (encE : ℤ) ^ 3 * (encP : ℤ) :=
          mul_le_mul_of_nonneg_right hb_le (Int.natCast_nonneg encP)
        _ = (encP : ℤ) * (encE : ℤ) ^ 3 := by ring
    have h2 : (encP : ℤ) * (encE : ℤ) ^ 3 = 10 ^ 36 := by
      norm_num [encP, encE]
    have h3 : fitsInt128 (b * (encP : ℤ)) := by
      have hnum : (10 ^ 36 : ℤ) ≤ 2 ^ 127 - 1 := by norm_num
      exact ⟨le_trans (by norm_num) h0, h1.trans (h2 ▸ hnum)⟩
    exact ⟨h0, h1, h2, h3⟩
  · -- (3) Weighted marked branch indices
    intro xHat tHat j eta9 hx hj
    have hidx1 : markedBranchIndex1 xHat tHat j eta9 ≤ 9 * meshN * encE * K := by
      unfold markedBranchIndex1
      dsimp only
      have ha9 : (if eta9 = 0 then 9 * min (tHat * j) (xHat * (meshN - j))
          else min (9 * min (tHat * j) (xHat * (meshN - j))) (eta9 * xHat * j))
          ≤ 9 * min (tHat * j) (xHat * (meshN - j)) := by
        split_ifs
        · exact le_rfl
        · exact min_le_left _ _
      have hmin : 9 * min (tHat * j) (xHat * (meshN - j)) ≤ 9 * (tHat * j) := by
        gcongr; exact min_le_left _ _
      calc
        9 * xHat * j + _ ≤ 9 * xHat * j + 9 * (tHat * j) := by omega
        _ = 9 * (xHat + tHat) * j := by ring
        _ ≤ 9 * (encE * K) * meshN := by gcongr
        _ = 9 * meshN * encE * K := by ring
    have hidx0 : markedBranchIndex0 K xHat tHat j ≤ 9 * meshN * encE * K := by
      unfold markedBranchIndex0
      have h1 : encE * K - xHat ≤ encE * K := Nat.sub_le _ _
      have h2 : tHat ≤ encE * K := by omega
      calc
        9 * ((encE * K - xHat) * j + tHat * (meshN - j))
            ≤ 9 * ((encE * K) * j + (encE * K) * (meshN - j)) := by gcongr
        _ = 9 * (encE * K) * (j + (meshN - j)) := by ring
        _ = 9 * (encE * K) * meshN := by rw [Nat.add_sub_of_le hj]
        _ = 9 * meshN * encE * K := by ring
    have hreal : ((9 * meshN * encE * K : ℕ) : ℝ) ≤ (108 / 100 : ℝ) * (10 : ℝ) ^ 17 := by
      have hle : 9 * meshN * encE * K ≤ 9 * meshN * encE * (6 * 10 ^ 6) := by gcongr
      have hcast : ((9 * meshN * encE * K : ℕ) : ℝ) ≤ ((9 * meshN * encE * (6 * 10 ^ 6) : ℕ) : ℝ) := by
        exact_mod_cast hle
      have hnum : ((9 * meshN * encE * (6 * 10 ^ 6) : ℕ) : ℝ) ≤ (108 / 100 : ℝ) * (10 : ℝ) ^ 17 := by
        norm_num [meshN, encE]
      exact hcast.trans hnum
    have hbound : 9 * meshN * encE * K ≤ 2 ^ 63 - 1 := by
      have hle : 9 * meshN * encE * K ≤ 9 * meshN * encE * (6 * 10 ^ 6) := by gcongr
      have hnum : 9 * meshN * encE * (6 * 10 ^ 6) ≤ 2 ^ 63 - 1 := by norm_num [meshN, encE]
      exact hle.trans hnum
    have hfit1 : fitsInt64 (markedBranchIndex1 xHat tHat j eta9 : ℤ) :=
      fitsInt64_of_nat_le (hidx1.trans hbound)
    have hfit0 : fitsInt64 (markedBranchIndex0 K xHat tHat j : ℤ) :=
      fitsInt64_of_nat_le (hidx0.trans hbound)
    exact ⟨hidx1, hidx0, hreal, hfit1, hfit0⟩
  · -- (4) Probability products, exposure interpolation products, and order-weighted sums
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p₁ p₂ hp₁ hp₂
      have hm : p₁ * p₂ ≤ W0 ^ 2 := by
        calc p₁ * p₂ ≤ W0 * W0 := Nat.mul_le_mul hp₁ hp₂
        _ = W0 ^ 2 := by ring
      have hnum : W0 ^ 2 ≤ 2 ^ 127 - 1 := by norm_num [W0]
      exact ⟨hm, fitsInt128_of_nat_le (hm.trans hnum)⟩
    · intro p₁ j hp₁ hj
      have hjW : j ≤ W0 := by
        have : n' + 1 ≤ 370 := by omega
        have h370 : 370 ≤ W0 := by norm_num [W0]
        omega
      calc p₁ * j ≤ W0 * W0 := Nat.mul_le_mul hp₁ hjW
      _ = W0 ^ 2 := by ring
    · intro x y r s hx hy hr hs
      have hm : (x * r + y * s) * 2 ^ 44 ≤ 2 * 10 ^ 34 := by
        calc
          (x * r + y * s) * 2 ^ 44
              ≤ (10 ^ 9 * (5 * 1024 * encE) + 10 ^ 9 * (5 * 1024 * encE)) * 2 ^ 44 := by gcongr
          _ ≤ 2 * 10 ^ 34 := by norm_num [encE]
      have hnum : 2 * 10 ^ 34 ≤ 2 ^ 127 - 1 := by norm_num
      exact ⟨hm, fitsInt128_of_nat_le (hm.trans hnum)⟩
    · intro m wt val hwt hval
      have habs : |∑ a : Fin m, (wt a : ℤ) * val a| ≤ 100 * scoreD * (W0 : ℤ) := by
        calc
          |∑ a : Fin m, (wt a : ℤ) * val a|
              ≤ ∑ a : Fin m, |(wt a : ℤ) * val a| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ a : Fin m, (wt a : ℤ) * |val a| := by
                refine Finset.sum_congr rfl (fun a _ => ?_)
                rw [abs_mul, abs_of_nonneg (by positivity)]
          _ ≤ ∑ a : Fin m, (wt a : ℤ) * (32 * scoreD) := by
                refine Finset.sum_le_sum (fun a _ => ?_)
                exact mul_le_mul_of_nonneg_left (hval a) (by positivity)
          _ = (∑ a : Fin m, (wt a : ℤ)) * (32 * scoreD) := (Finset.sum_mul _ _ _).symm
          _ ≤ (W0 : ℤ) * (32 * scoreD) := by
                have hwtZ : ∑ a : Fin m, (wt a : ℤ) ≤ (W0 : ℤ) := by
                  rw [← Nat.cast_sum]
                  exact Int.ofNat_le.mpr hwt
                exact mul_le_mul_of_nonneg_right hwtZ (by norm_num [scoreD])
          _ ≤ 100 * scoreD * (W0 : ℤ) := by
                have hW : (0 : ℤ) ≤ W0 := by positivity
                have hD : (0 : ℤ) ≤ scoreD := by norm_num [scoreD]
                nlinarith
      have hfit : fitsInt128 (∑ a : Fin m, (wt a : ℤ) * val a) := by
        have hnum : 100 * scoreD * (W0 : ℤ) ≤ 2 ^ 127 - 1 := by norm_num [scoreD, W0]
        have habs' := abs_le.mp (habs.trans hnum)
        exact ⟨by linarith, habs'.2⟩
      exact ⟨habs, hfit⟩
  · -- (5) Score-unit bounds and 64-bit signed integer fit for hull operations
    have hD : 0 ≤ scoreD := by norm_num [scoreD]
    refine ⟨?_, ?_, ?_⟩
    · intro Z₁ Z₂ Z₃ old₁ old₂ old₃ new₁ new₂ new₃
        hz1l hz1u hz2l hz2u hz3l hz3u ho1l ho1u ho2l ho2u ho3l ho3u hn1l hn1u hn2l hn2u hn3l hn3u
      rw [abs_le]
      constructor <;> linarith
    · intro s₁ s₂ s₃ t₁ t₂ t₃ tax₁ tax₂ tax₃ fee₁ fee₂ fee₃ F₁ F₂ F₃
        hs1l hs1u hs2l hs2u hs3l hs3u ht1l ht1u ht2l ht2u ht3l ht3u
        htx1l htx1u htx2l htx2u htx3l htx3u hf1l hf1u hf2l hf2u hf3l hf3u
        hF1l hF1u hF2l hF2u hF3l hF3u
      have hq : ∀ s t : ℤ, 0 ≤ s → s ≤ scoreD → 0 ≤ t → t ≤ (encE : ℤ) →
          0 ≤ (s * t) / (encE : ℤ) ∧ (s * t) / (encE : ℤ) ≤ scoreD := by
        intro s t hsl hsu htl htu
        refine ⟨Int.ediv_nonneg (mul_nonneg hsl htl) (by norm_num [encE]),
          Int.ediv_le_of_le_mul (by norm_num [encE]) ?_⟩
        exact mul_le_mul hsu htu htl hD
      have q1 := hq s₁ t₁ hs1l hs1u ht1l ht1u
      have q2 := hq s₂ t₂ hs2l hs2u ht2l ht2u
      have q3 := hq s₃ t₃ hs3l hs3u ht3l ht3u
      constructor <;> rw [abs_le] <;> constructor <;> linarith
    · intro hh gg hhh hgg
      have hmesh : (meshN : ℤ) = 20 := rfl
      refine ⟨?_, ?_, ?_⟩
      · intro i p k hi hp hk
        have hvp := abs_le.mp (hhh ⟨p, by omega⟩)
        have hvi := abs_le.mp (hhh ⟨i, by omega⟩)
        have hvk := abs_le.mp (hhh ⟨k, by omega⟩)
        have h1 : |(hh ⟨p, by omega⟩ - hh ⟨i, by omega⟩) * ((k : ℤ) - (p : ℤ))| ≤ 1280 * scoreD := by
          rw [abs_le]
          have hkp : (1 : ℤ) ≤ (k : ℤ) - (p : ℤ) ∧ (k : ℤ) - (p : ℤ) ≤ 20 := by
            simp only [meshN] at hk; omega
          constructor <;> nlinarith
        have h2 : |(hh ⟨k, by omega⟩ - hh ⟨p, by omega⟩) * ((p : ℤ) - (i : ℤ))| ≤ 1280 * scoreD := by
          rw [abs_le]
          have hpi : (1 : ℤ) ≤ (p : ℤ) - (i : ℤ) ∧ (p : ℤ) - (i : ℤ) ≤ 20 := by
            simp only [meshN] at hk; omega
          constructor <;> nlinarith
        exact ⟨fitsInt64_of_abs_le (by linarith) h1, fitsInt64_of_abs_le (by linarith) h2⟩
      · intro i p hi hp
        have hvp := abs_le.mp (hhh ⟨p, by omega⟩)
        have hvi := abs_le.mp (hhh ⟨i, by omega⟩)
        have h1 : |(p : ℤ) * hh ⟨i, by omega⟩ - (i : ℤ) * hh ⟨p, by omega⟩| ≤ 1280 * scoreD := by
          rw [abs_le]
          have hpz : (0 : ℤ) ≤ p ∧ (p : ℤ) ≤ 20 := by simp only [meshN] at hp; omega
          have hiz : (0 : ℤ) ≤ i ∧ (i : ℤ) ≤ 20 := by simp only [meshN] at hp; omega
          constructor <;> nlinarith
        have h2 : |(meshN : ℤ) * (hh ⟨p, by omega⟩ - hh ⟨i, by omega⟩)| ≤ 1280 * scoreD := by
          rw [abs_le, hmesh]; constructor <;> linarith
        exact ⟨fitsInt64_of_abs_le (by linarith) h1, fitsInt64_of_abs_le (by linarith) h2⟩
      · intro sh sg l u hl hu
        dsimp only
        let dualFn : Fin 4 → ℤ × ℤ × ℤ := fun m =>
          let d1 := supportStepInc (sh m)
          let d2 := supportStepInc (sg m)
          (d1.1 + d2.1, d1.2.1 + d2.2.1, d1.2.2 + d2.2.2)
        have hdual : ∀ m : Fin 4,
            |(dualFn m).1| ≤ 2560 * scoreD ∧
            |(dualFn m).2.1| ≤ 2560 * scoreD ∧
            |(dualFn m).2.2| ≤ 2560 * scoreD ∧
            |dualEval (dualFn m) (l m) (u m)| ≤ 7680 * scoreD := by
          intro m
          have b1 := abs_supportStepInc_le hhh (sh m)
          have b2 := abs_supportStepInc_le hgg (sg m)
          have h0 : |(dualFn m).1| ≤ 2560 * scoreD := by
            have := abs_le.mp b1.1; have := abs_le.mp b2.1
            rw [abs_le]; constructor <;> linarith
          have h1 : |(dualFn m).2.1| ≤ 2560 * scoreD := by
            have := abs_le.mp b1.2.1; have := abs_le.mp b2.2.1
            rw [abs_le]; constructor <;> linarith
          have h2 : |(dualFn m).2.2| ≤ 2560 * scoreD := by
            have := abs_le.mp b1.2.2; have := abs_le.mp b2.2.2
            rw [abs_le]; constructor <;> linarith
          have hm_l := hl m
          have hm_u := hu m
          have hdiv_bound : ∀ c x : ℤ, |c| ≤ 2560 * scoreD → 0 ≤ x → x ≤ scoreD →
              |(c * x) / scoreD| ≤ 2560 * scoreD := by
            intro c x hc hx0 hxD
            have hc' := abs_le.mp hc
            rw [abs_le]
            constructor
            · apply Int.le_ediv_of_mul_le (by norm_num [scoreD])
              nlinarith
            · apply Int.ediv_le_of_le_mul (by norm_num [scoreD])
              nlinarith
          have hb := hdiv_bound (dualFn m).2.1 (l m) h1 hm_l.1 hm_l.2
          have hc := hdiv_bound (dualFn m).2.2 (u m) h2 hm_u.1 hm_u.2
          have heval : |dualEval (dualFn m) (l m) (u m)| ≤ 7680 * scoreD := by
            unfold dualEval
            have := abs_le.mp h0; have := abs_le.mp hb; have := abs_le.mp hc
            rw [abs_le]; constructor <;> linarith
          exact ⟨h0, h1, h2, heval⟩
        refine ⟨fun m => ?_, ?_⟩
        · have hm := hdual m
          exact ⟨fitsInt64_of_abs_le (by linarith) hm.1,
                 fitsInt64_of_abs_le (by linarith) hm.2.1,
                 fitsInt64_of_abs_le (by linarith) hm.2.2.1,
                 fitsInt64_of_abs_le (by linarith) hm.2.2.2⟩
        · have hsum : |∑ m : Fin 4, dualEval (dualFn m) (l m) (u m)| ≤ 30720 * scoreD := by
            calc
              |∑ m : Fin 4, dualEval (dualFn m) (l m) (u m)|
                  ≤ ∑ m : Fin 4, |dualEval (dualFn m) (l m) (u m)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _m : Fin 4, (7680 * scoreD) := Finset.sum_le_sum (fun m _ => (hdual m).2.2.2)
              _ = 30720 * scoreD := by rw [Fin.sum_univ_four]; ring
          exact fitsInt64_of_abs_le le_rfl hsum

end Helpers

namespace UL

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_c_arith_ranges (h_clm_c_marked_branches : S_clm_c_marked_branches) : S_clm_c_arith_ranges :=
  prove_clm_c_arith_ranges

end UL
