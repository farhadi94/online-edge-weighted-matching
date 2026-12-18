import Mathlib
import UL.Def.def_2_problem
import UL.Def.def_cost_model
set_option autoImplicit false

namespace UL

open scoped ENNReal

/-- Expected polynomial-time 0.6-competitive algorithm (Section 10, "A remark on running time",
paper p.30). For rational weights and every fixed rational `ε > 0` there is a randomized
algorithm with polynomial expected bit complexity and `𝔼[ALG] ≥ (0.60001 - ε) OPT`; taking
`ε = 10⁻⁵` gives a `0.6`-competitive algorithm with expected polynomial running time.
Programs and costs are those of the cost language of `UL.Def.def_cost_model`; ratios are those of
the induced `RandomizedOnlineAlgorithm` of `UL.Def.def_2_problem`, on rational inputs. -/
def S_clm_sec10_polytime : Prop :=
  (∀ (ε : ℚ), 0 < ε →
    ∃ (P : CostModel.OnlineProg) (C k : ℕ),
      (∀ (n : ℕ) (input : List (CostModel.RatArrival n)),
        P.expectedCost n input ≤ ((C * (CostModel.inputBitSize n input) ^ k : ℕ) : ℝ≥0∞)) ∧
      (∀ (n : ℕ) (input : List (CostModel.RatArrival n)),
        expectedAlgValue (P.toAlg n) (input.map CostModel.RatArrival.toArrival) ≥
          ((60001 / 100000 : ℝ) - (ε : ℝ)) *
            optValue (input.map CostModel.RatArrival.toArrival))) ∧
  (∃ (P : CostModel.OnlineProg) (C k : ℕ),
    (∀ (n : ℕ) (input : List (CostModel.RatArrival n)),
      P.expectedCost n input ≤ ((C * (CostModel.inputBitSize n input) ^ k : ℕ) : ℝ≥0∞)) ∧
    (∀ (n : ℕ) (input : List (CostModel.RatArrival n)),
      expectedAlgValue (P.toAlg n) (input.map CostModel.RatArrival.toArrival) ≥
        (6 / 10 : ℝ) * optValue (input.map CostModel.RatArrival.toArrival)))

end UL
