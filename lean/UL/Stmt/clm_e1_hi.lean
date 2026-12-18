import Mathlib
import UL.Def.def_e_q_game
import UL.Def.def_4_1
import UL.Def.def_5_2
import UL.Def.def_5_4
import UL.Def.def_5_7
import UL.Def.def_rival_list
import UL.Def.def_sec7_constants
import UL.Def.def_special_lists
set_option autoImplicit false

namespace UL

/-- (E1) at `γ = appEGamma = 0.60001` (Appendix E works at `0.60001`, the value
for which the paper's verifier certifies all tests). This is `S_clm_e1` with every mesh test taken at
`appEGamma` instead of `targetGamma = 0.6`. -/
def S_clm_e1_hi : Prop :=
  (∀ (t : ℝ), 0 < t → t ≤ 1 →
    let W : ℝ := 1 - t
    let b : ℝ := sec7Delta * t
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℝ) (i : V),
      d ∈ stdSimplex ℝ V →
      d i = t →
      (open Classical in
        (rivalList d i).filter (· ≠ 0) = (singleRivalMultiset W).filter (· ≠ 0)) →
      ∀ s ∈ ({0, 1 - b} : Set ℝ), ∀ σ ∈ ({0, 1} : Set ℝ),
        meshTestPassesWithGamma appEGamma paperCostTable i d
          (fun π => basicControl t (predecessorMass d π.precedes i))
          b s σ) ∧
  (∀ {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℝ) (i : V),
    d ∈ stdSimplex ℝ V →
    d i = sec7M →
    (open Classical in
      (rivalList d i).filter (· ≠ 0) =
        (singleRivalMultiset (1 - sec7M)).filter (· ≠ 0)) →
    meshTestPassesWithGamma appEGamma paperCostTable i d
      (fun π => basicControl sec7M (predecessorMass d π.precedes i))
      1 0 1)

end UL
