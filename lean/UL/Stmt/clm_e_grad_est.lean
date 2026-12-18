import Mathlib
import UL.Def.def_e_grad_est
import UL.Def.def_5_2
set_option autoImplicit false

namespace UL

open MeasureTheory

/-- Claim E.3 (paper p.43). Exactly the paper's statement, as a Prop. -/
def S_clm_e_grad_est : Prop :=
  ∀ (T : CostTable) (hT : T.Valid)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (n : ℕ) (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n)
    (hV : 0 < maxOfferedWeight history a),
    -- 1. `|g_i| ≤ 1` and `g_0 = 0` at the dummy (`none`).
    ((∀ i : Option (Fin n), |exactGrad T γ history a ξ i| ≤ 1) ∧
      exactGrad T γ history a ξ none = 0) ∧
    -- 2. Conditional on the level `w`: Hoeffding's inequality and a union bound give the tail
    --    bound `min(1, 4(n + 1) exp(-2 r u^2))` and the second-moment bound `H / r`.
    (letI := replayStepMeasurableSpace history
     ∀ (w : ℝ) (r : ℕ), 0 < r → ∀ (i : Option (Fin n)),
       (∀ u : ℝ, 0 ≤ u →
         (replaySeqMeasure history).real
           {reps | |empGradLevelIntegrand T γ history a ξ r reps i w -
             gradLevelIntegrand T γ history a ξ i w| > u} ≤
           min 1 (4 * ((n : ℝ) + 1) * Real.exp (-2 * (r : ℝ) * u ^ 2))) ∧
       (∫ reps : ℕ → ReplayStepOmega history,
           (empGradLevelIntegrand T γ history a ξ r reps i w -
             gradLevelIntegrand T γ history a ξ i w) ^ 2
           ∂(replaySeqMeasure history) ≤
         (gradEstH n : ℝ) / (r : ℝ))) ∧
    -- 3. Conditionally on all earlier trials and the current action (`(w, K, reps)` drawn from
    --    `gradEstMeasure history a B`), eq. (36) and the expected replay count `1 + L/2` hold.
    (∀ (B : ℕ), 1 ≤ B →
      let H : ℕ := gradEstH n
      let L : ℕ := gradEstL n B
      let C : ℝ := 16 * (H : ℝ) * ((L : ℝ) + 1)
      letI := gradEstMeasurableSpace history B
      (∀ i : Option (Fin n),
        |∫ sample : GradEstOmega history B,
            gradEstimator T γ history a ξ B sample i ∂(gradEstMeasure history a B) -
          exactGrad T γ history a ξ i| ≤ 1 / (B : ℝ) ∧
        (∫ sample : GradEstOmega history B,
            (gradEstimator T γ history a ξ B sample i) ^ 2 ∂(gradEstMeasure history a B) ≤
          8 + 12 * (H : ℝ) * (L : ℝ) ∧
        8 + 12 * (H : ℝ) * (L : ℝ) ≤ C)) ∧
      (∫ sample : GradEstOmega history B,
          ((2 ^ sample.2.1.val : ℕ) : ℝ) ∂(gradEstMeasure history a B) =
        1 + (L : ℝ) / 2))

end UL
