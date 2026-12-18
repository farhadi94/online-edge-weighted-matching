import Mathlib
set_option autoImplicit false

/-! Total excess A_c (paper p.22). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

/-- Total excess `A_c` of a profile `d : ι → ℝ` above a threshold `c : ℝ`,
defined as `A_c = ∑ j, max (d j - c) 0`.
Here the dummy vertex `0` is treated as an ordinary vertex, so the finite index
type `ι` represents `L ∪ {0}` (and in Section 8, `d ∈ stdSimplex ℝ ι` and `c ≥ 0`). -/
noncomputable def totalExcess {ι : Type*} [Fintype ι] (d : ι → ℝ) (c : ℝ) : ℝ :=
  ∑ j : ι, max (d j - c) 0

end UL
