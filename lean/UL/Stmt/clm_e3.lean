import Mathlib
import UL.Def.def_4_1
import UL.Def.def_5_2
import UL.Def.def_5_4
import UL.Def.def_5_7
import UL.Def.def_rival_list
import UL.Def.def_sec7_constants
set_option autoImplicit false

namespace UL

/-- (E3) (paper p.21). Exactly the paper's statement, as a Prop. -/
def S_clm_e3 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (hd : d ∈ stdSimplex ℝ V) (hdM : ∀ j : V, d j ≤ sec7M)
    (i : V) (hi : 0 < d i),
    let t : ℝ := d i
    let b : ℝ := sec7Kappa t * t
    meshTestPasses paperCostTable i d
      (fun π => sec7Control t (predecessorMass d π.precedes i))
      b (1 - b) 0

end UL
