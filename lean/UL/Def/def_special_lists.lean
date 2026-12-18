import Mathlib
import UL.Def.def_rival_list
import UL.Def.def_sec7_constants
set_option autoImplicit false

/-! Special majorizing rival lists [W] and r^0 (paper p.21). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

/-- The single-rival list `[W]` of total `W` (Section 7.2, p. 21). -/
def singleRivalList (W : ℝ) : List ℝ :=
  [W]

/-- The single-rival list `[W]` as a multiset `{W}` (Section 7.2, p. 21), matching the
multiset representation of rival lists in `UL.Def.def_rival_list`. -/
def singleRivalMultiset (W : ℝ) : Multiset ℝ :=
  (singleRivalList W : Multiset ℝ)

/-- The two-rival list `r⁰ = (min(M, W), (W - M)_+)` with `M = sec7M = 0.66`
(Section 7.2, p. 21). -/
noncomputable def rZeroList (W : ℝ) : List ℝ :=
  [min sec7M W, max (W - sec7M) 0]

/-- The two-rival list `r⁰ = (min(M, W), (W - M)_+)` as a multiset
`{min M W, max (W - M) 0}` with `M = sec7M = 0.66` (Section 7.2, p. 21), matching
`UL.Def.def_rival_list`. -/
noncomputable def rZeroMultiset (W : ℝ) : Multiset ℝ :=
  (rZeroList W : Multiset ℝ)

end UL
