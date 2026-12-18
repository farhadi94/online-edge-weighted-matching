import Mathlib
import UL.Def.def_fixed_box
set_option autoImplicit false

namespace UL

/-- Fixed box properties (paper p.23). Exactly the paper's statement, as a Prop. -/
def S_clm_fixed_box_props : Prop :=
  ∀ (box : FixedBox), box.Valid →
    (∀ {ι : Type*} [Fintype ι] (d : ι → ℝ), d ∈ box.region ι →
      1 ≤ ∑ j : ι, box.priceCurve (d j) ∧
      ∀ j : ι, d j ≤ min sec7M (min (box.h + box.U) (box.H + box.V))) ∧
    MonotoneOn (fun t : ℝ => box.priceCurve t / t) (Set.Ioi 0)

end UL
