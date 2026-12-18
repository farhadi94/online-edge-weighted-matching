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

/-- (E2) at `γ = appEGamma = 0.60001` (Appendix E works at `0.60001`, the value
for which the paper's verifier certifies all tests). This is `S_clm_e2` with every mesh test taken at
`appEGamma` instead of `targetGamma = 0.6`. -/
def S_clm_e2_hi : Prop :=
  ∀ (t : ℝ), 0 < t → t ≤ sec7M →
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℝ) (i : V),
      d ∈ stdSimplex ℝ V →
      d i = t →
      (open Classical in
        (rivalList d i).filter (· ≠ 0) = (rZeroMultiset (1 - t)).filter (· ≠ 0)) →
      let Z : PermanentOrder V → ℝ → ℝ :=
        fun π => basicControl t (predecessorMass d π.precedes i)
      meshTestPassesWithGamma appEGamma paperCostTable i d Z (sec7Delta * t) (1 - sec7Delta * t) 0 ∧
      (∀ j : Fin 8, sec7BandClosed j t →
        let κ : ℝ := ((sec7Table j).kappa : ℝ)
        meshTestPassesWithGamma appEGamma paperCostTable i d Z (κ * t) (1 - κ * t) 1)

end UL
