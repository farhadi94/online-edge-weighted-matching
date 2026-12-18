import Mathlib
import UL.Def.def_e_q_game
import UL.Def.def_4_1
import UL.Def.def_5_2
import UL.Def.def_5_4
import UL.Def.def_5_7
import UL.Def.def_rival_list
import UL.Def.def_sec7_constants
set_option autoImplicit false

namespace UL

/-- (E3) at `γ = appEGamma = 0.60001` (Appendix E works at `0.60001`, the value
for which the paper's verifier certifies all tests). This is `S_clm_e3` with every mesh test taken at
`appEGamma` instead of `targetGamma = 0.6`. -/
def S_clm_e3_hi : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (hd : d ∈ stdSimplex ℝ V) (hdM : ∀ j : V, d j ≤ sec7M)
    (i : V) (hi : 0 < d i),
    let t : ℝ := d i
    let b : ℝ := sec7Kappa t * t
    meshTestPassesWithGamma appEGamma paperCostTable i d
      (fun π => sec7Control t (predecessorMass d π.precedes i))
      b (1 - b) 0

end UL
