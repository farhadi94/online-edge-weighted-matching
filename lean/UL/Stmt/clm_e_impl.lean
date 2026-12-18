import Mathlib
import UL.Def.def_cost_model
import UL.Def.def_e_poly_alg
import UL.Stmt.clm_d_appE
set_option autoImplicit false

namespace UL

open scoped ENNReal

/-- Appendix E, "A single trajectory" and the running-time half of "Proof of the running time and
ratio" (paper p.42-44): the Appendix E algorithm (`appEMeasAlg`, Algorithm 1 driven by the
multiplicative-weights planner of Definition E.3), with best responses computed by any
polynomial-cost Appendix D oracle, can be implemented exactly in expected polynomial bit
complexity. For every such oracle there are constants `C, k` such that for every
accuracy `ε = 1/m` (`m ≥ 1`) some program of the cost language (`UL.Def.def_cost_model`) has expected total cost at
most `C · (input bit size + m)^k` on every rational input, and on every rational input its
induced randomized online algorithm has the same expected value as the Appendix E algorithm.
Only accuracies `1/m` are used: for a general rational `ε` the algorithm would have to read `ε`
itself, whose bit length is not bounded in terms of `⌈1/ε⌉`; `S_clm_e_poly_time` follows for every
rational `ε` by taking `m = ⌈1/ε⌉`. The constants `C, k` do not depend on `m`.
(The ratio half, `𝔼[ALG] ≥ (γ - ε) OPT` for the Appendix E algorithm, is proved separately from
Claim E.5.) -/
def S_clm_e_impl : Prop :=
  ∀ (sel : CostModel.Prog ClmDAppE.selInTy (.list .rat))
    (ctrl : CostModel.Prog ClmDAppE.ctrlInTy (.list .rat))
    (selFn : ClmDAppE.selInTy.denote → List ℚ) (ctrlFn : ClmDAppE.ctrlInTy.denote → List ℚ)
    (Cd kd : ℕ),
    sel.Computes selFn (fun s => Cd * (s + 1) ^ kd) →
    ctrl.Computes ctrlFn (fun s => Cd * (s + 1) ^ kd) →
    ClmDAppE.OracleSpec selFn ctrlFn →
    ∃ C k : ℕ, ∀ (m : ℕ) (hm : 0 < m),
      ∃ P : CostModel.OnlineProg,
        (∀ (n : ℕ) (input : List (CostModel.RatArrival n)),
          P.expectedCost n input ≤
            ((C * (CostModel.inputBitSize n input + m) ^ k : ℕ) : ℝ≥0∞)) ∧
        (∀ (n : ℕ) (input : List (CostModel.RatArrival n)),
          expectedAlgValue (P.toAlg n) (input.map CostModel.RatArrival.toArrival) =
            expectedAlgValue
              (appEMeasAlg (1 / (m : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr hm)) n
                (ClmDAppE.oracleAction selFn ctrlFn))
              (input.map CostModel.RatArrival.toArrival))

end UL
