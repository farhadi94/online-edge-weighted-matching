import Mathlib
import UL.Def.def_5_4
import UL.Def.def_6_1
import UL.Def.def_e_mw_alg
set_option autoImplicit false

namespace UL

open MeasureTheory

/-- Claim E.5 (paper p.44). Exactly the paper's statement, as a Prop. -/
def S_clm_e_payoff_bound : Prop :=
  ∀ (n : ℕ) (history : List (Arrival n × SelectionAction n)) (a : Arrival n)
    (ε : ℝ) (hε : 0 < ε)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n),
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
              (y (some i) : ℝ) sb (relevanceBit a (some i) w))) →
    ∀ (p : Option (Fin n) → ℝ),
      p ∈ stdSimplex ℝ (Option (Fin n)) →
      ∀ (s : Fin n → ℝ),
        ((fun i => p (some i)), s) ∈ rowGameDomain n →
        let B : ℕ := mwArrivalB history ε
        letI := mwSampleMeasurableSpace history B
        let μ := mwArrivalSampleMeasure history a ε hε
        let xi : MWSampleOmega history B → SelectionAction n :=
          mwArrivalChosenAction paperCostTable appEGamma history a ε actionOf
        let expP : ℝ :=
          ∫ sample,
            rowGamePayoffWith paperCostTable appEGamma history a (xi sample)
              (fun i => p (some i)) s
            ∂μ
        let expQ : ℝ :=
          ∫ sample,
            appEQGamePayoff paperCostTable history a (xi sample) p
            ∂μ
        expP ≥ expQ ∧ expQ ≥ -6 * maxOfferedWeight history a / (B : ℝ)

end UL
