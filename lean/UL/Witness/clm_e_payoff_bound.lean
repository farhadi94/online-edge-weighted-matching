import Mathlib
import UL.Stmt.clm_e_payoff_bound
set_option autoImplicit false

namespace UL

open MeasureTheory

/-- Non-vacuity witness for `S_clm_e_payoff_bound`. -/
theorem W_clm_e_payoff_bound :
    ∃ n : ℕ,
    ∃ history : List (Arrival n × SelectionAction n),
    ∃ a : Arrival n,
    ∃ ε : ℝ,
    ∃ actionOf : (Option (Fin n) → ℚ) → SelectionAction n,
    ∃ p : Option (Fin n) → ℝ,
    ∃ s : Fin n → ℝ,
      0 < ε ∧
      (∀ y : Option (Fin n) → ℚ,
        (∀ v : Option (Fin n), 0 ≤ y v) →
        (∑ v : Option (Fin n), y v = 1) →
        ∀ i : Fin n,
          ((actionOf y).d (some i) = 0 → y (some i) = 0) ∧
          (0 < (actionOf y).d (some i) →
            ∀ w : ℝ, 0 < w → ∀ sb : ℝ, (sb = 0 ∨ sb = 1 - (y (some i) : ℝ)) →
              stateTestPassesWithGamma appEGamma paperCostTable (alg1Run n history)
                (exposure history (some i) w) (indepCoverage history (some i) w)
                (some i) w (actionOf y).d ((actionOf y).Z (some i))
                (y (some i) : ℝ) sb (relevanceBit a (some i) w))) ∧
      p ∈ stdSimplex ℝ (Option (Fin n)) ∧
      ((fun i => p (some i)), s) ∈ rowGameDomain n := by
  let d0 : Option (Fin 1) → ℝ := fun v => if v = some 0 then 1 else 0
  let ξ : SelectionAction 1 :=
    { d := d0
      d_mem_simplex := by
        refine ⟨fun v => by dsimp [d0]; split_ifs <;> norm_num, ?_⟩
        simp [d0]
      Z := fun _ _ r => r
      isControl := by
        intro v π hv
        have hvs : v = some 0 := by
          by_contra hne
          simp [d0, hne] at hv
        subst hvs
        have hx : alg1PredMass d0 π (some 0) = 0 := by
          dsimp [alg1PredMass, d0]
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hlt heq
          · subst heq
            exact absurd hlt (lt_irrefl _)
          · rfl
          · rfl
        rw [hx]
        dsimp [IsControl, d0]
        refine ⟨⟨continuous_id.continuousOn, fun k _ => ⟨1, 0, fun r _ => by simp⟩⟩,
          by simp, by simp, ?_, fun r _ => by simp⟩
        intro k _ r _
        have hderiv : deriv (fun x : ℝ => x) r = 1 := by simpa using (deriv_id'' (𝕜 := ℝ) r)
        simp [hderiv] }
  let a0 : Arrival 1 := ⟨fun _ => 0, fun _ => le_rfl⟩
  let p0 : Option (Fin 1) → ℝ := fun v => if v = some 0 then 1 else 0
  refine ⟨1, [], a0, 1, fun _ => ξ, p0, fun _ => 0, zero_lt_one, ?_, ?_, ?_⟩
  · intro y _ _ i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    refine ⟨fun h => by simp [ξ, d0] at h, fun _ w hw sb _ => ?_⟩
    have hexp : exposure ([] : List (Arrival 1 × SelectionAction 1)) (some 0) w = 0 := by
      norm_num [exposure, exposureOfProbs, relevantSelectionProbs, exposureCap]
    have hindep : indepCoverage ([] : List (Arrival 1 × SelectionAction 1)) (some 0) w = 0 := by
      simp [indepCoverage, indepCoverageOfProbs, relevantSelectionProbs]
    have hrel : relevanceBit a0 (some 0) w = 0 := by
      simp [relevanceBit, IsRelevantArrival, vertexWeight, a0, not_le_of_gt hw]
    have hcond : ∀ ω : (alg1Run 1 []).Ω, (alg1Run 1 []).condCoverage (some 0) w ω = 0 := by
      intro ω
      have hempty : {ω' : (alg1Run 1 []).Ω | w ≤ (alg1Run 1 []).value ω' (some 0)} = ∅ := by
        ext ω'
        simp [alg1Run, alg1Init, not_le_of_gt hw]
      simp [SelectionState.condCoverage, UL.condCoverage, condProb, hempty]
    have hF0 : ∀ (τ : Fin 4) (e : Fin 2), paperCostTable.eval τ e 0 0 = 0 := by
      intro τ e
      have hknot : exposureKnot 0 = 0 := by simp [exposureKnot, exposureKnotsQ]
      have hmesh : paperCostTable.evalAtKnot τ e 0 0 = 0 := by
        dsimp [CostTable.evalAtKnot, meshInterp]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' : k ≤ meshN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hk0 : k = 0
        · subst hk0
          have hrow : paperEntry τ e 0 0 = 0 := by
            dsimp [paperEntry]
            have hnum : (paperCostRows.getD (0 + τ.val * 2 + e.val) []).getD 0 0 = 0 := by
              fin_cases τ <;> fin_cases e <;> rfl
            rw [hnum]
            simp
          dsimp [paperCostTable]
          rw [hrow, Rat.cast_zero, zero_mul]
        · have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk0)
          have hmax : max (0 : ℝ) (1 - |(meshN : ℝ) * 0 - (k : ℝ)|) = 0 := by
            rw [mul_zero, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
            exact max_eq_left (by linarith)
          rw [hmax, mul_zero]
      simp [CostTable.eval, exposureInterp, hknot, hmesh]
    intro B hB
    have hOld : ∀ A : OfflineWithPhantom 1,
        rivalExpectedCost paperCostTable (alg1Run 1 []) 0 (some 0) w A = 0 := by
      intro A
      simp [rivalExpectedCost, hcond, hF0]
    have hqnew : exposureUpdate 0 (ξ.d (some 0)) 0 = 0 := by
      norm_num [exposureUpdate, exposureCap]
    have hNew :
        statePosteriorExpectedCost paperCostTable (alg1Run 1 []) 0 (some 0) w ξ.d (ξ.Z (some 0)) 0 B =
          0 := by
      have hpost : ∀ q : (alg1Run 1 []).Ω × ℝ,
          posteriorOp (alg1PredMass ξ.d ((alg1Run 1 []).order q.1) (some 0))
            (ξ.d (some 0)) (ξ.Z (some 0) ((alg1Run 1 []).order q.1)) 0
            (fun u => paperCostTable.eval (((alg1Run 1 []).order q.1).keyClass (some 0))
              ((alg1Run 1 []).rivalIndicator (some 0) B q) (exposureUpdate 0 (ξ.d (some 0)) 0) u)
            ((alg1Run 1 []).condCoverage (some 0) w q.1) = 0 := by
        intro q
        have hx : alg1PredMass ξ.d ((alg1Run 1 []).order q.1) (some 0) = 0 := by
          dsimp [alg1PredMass, ξ, d0]
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hlt heq
          · subst heq
            exact absurd hlt (lt_irrefl _)
          · rfl
          · rfl
        have hbc0 : branchCoverage0 0 1 (fun r => r) 0 0 = 0 := by
          norm_num [branchCoverage0]
        rw [hx, hqnew, hcond q.1]
        have hd : ξ.d (some 0) = 1 := rfl
        have hZ : ξ.Z (some 0) ((alg1Run 1 []).order q.1) = fun r => r := rfl
        rw [hd, hZ]
        simp [posteriorOp, hbc0, hF0]
      simp [statePosteriorExpectedCost, hpost]
    rw [hexp, hindep, hrel]
    simp [stateTestValueWithGamma, testValueFromExpWithGamma, hOld, hNew, hqnew,
      indepCoverageUpdate]
  · refine ⟨fun v => by dsimp [p0]; split_ifs <;> norm_num, ?_⟩
    simp [p0]
  · refine ⟨fun i => by dsimp [p0]; split_ifs <;> norm_num, fun _ => le_rfl, ?_, fun i => ?_⟩
    · simp [p0]
    · have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp [p0]

end UL
