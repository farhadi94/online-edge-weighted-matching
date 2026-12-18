import Mathlib
import UL.Def.def_excess_ac
set_option autoImplicit false

namespace UL

/-- Properties of total excess A_c (paper p.23). Exactly the paper's statement, as a Prop. -/
def S_clm_excess_ac_props : Prop :=
  ∀ {ι : Type*} [Fintype ι] (d : ι → ℝ) (c : ℝ),
    d ∈ stdSimplex ℝ ι →
    0 ≤ c →
    ContinuousOn (fun c' => totalExcess d c') (Set.Ici 0) ∧
    ConvexOn ℝ (Set.Ici 0) (fun c' => totalExcess d c') ∧
    AntitoneOn (fun c' => totalExcess d c') (Set.Ici 0) ∧
    totalExcess d 0 = 1 ∧
    ContinuousOn (fun d' => totalExcess d' c) (stdSimplex ℝ ι) ∧
    (0 < totalExcess d c → ∃ j : ι, c < d j) ∧
    ((∃ j : ι, c < d j) → ∀ h : ℝ, 0 ≤ h → h ≤ c →
      totalExcess d h ≥ totalExcess d c + c - h) ∧
    (∀ h : ℝ, 0 ≤ h → h ≤ c → 0 < c →
      1 - totalExcess d h ≥ (h / c) * (1 - totalExcess d c))

end UL
