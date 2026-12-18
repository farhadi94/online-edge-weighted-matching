import Mathlib
import UL.Def.def_2_problem
import UL.Def.def_e_q_game
import UL.Def.def_cost_model
set_option autoImplicit false

namespace UL

open scoped ENNReal

/-- Claim E.6 (paper p.42-44, Appendix E: "for every fixed rational `ε > 0` there is an algorithm
with `𝔼[ALG] ≥ (γ - ε) OPT` on rational inputs whose expected bit complexity is polynomial in the
input size and `1/ε`", with `γ = 0.60001`). Programs and their bit-complexity costs are those of
the cost language of `UL.Def.def_cost_model` (rational arithmetic charged by bit length, fair
randomness, polynomial-time certified external subroutines); the competitive ratio is that of the
induced `RandomizedOnlineAlgorithm` of `UL.Def.def_2_problem`, on rational inputs. The constants
`C, k` of the polynomial bound do not depend on `ε`. -/
def S_clm_e_poly_time : Prop :=
  ∃ C k : ℕ, ∀ (ε : ℚ), 0 < ε →
    ∃ P : CostModel.OnlineProg,
      (∀ (n : ℕ) (input : List (CostModel.RatArrival n)),
        P.expectedCost n input ≤
          ((C * (CostModel.inputBitSize n input + Nat.ceil (1 / ε)) ^ k : ℕ) : ℝ≥0∞)) ∧
      (∀ (n : ℕ) (input : List (CostModel.RatArrival n)),
        expectedAlgValue (P.toAlg n) (input.map CostModel.RatArrival.toArrival) ≥
          (appEGamma - (ε : ℝ)) * optValue (input.map CostModel.RatArrival.toArrival))

end UL
