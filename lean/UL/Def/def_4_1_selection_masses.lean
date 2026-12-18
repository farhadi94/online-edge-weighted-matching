import Mathlib
import UL.Def.def_4_1_order
set_option autoImplicit false

/-! Selection masses (paper p.12). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

/-- Selection probability `t = d i` of vertex `i` under selection vector `d : V → ℝ`
(Section 4.1, p. 12). In the paper `V = L ∪ {0}` and `d ∈ Δ`. -/
def selectionProb {V : Type*} (d : V → ℝ) (i : V) : ℝ :=
  d i

/-- Predecessor mass `x = ∑_{j ≺ i} d j` of vertex `i` under a permanent order
`π : PermanentOrder V` (Section 4.1, p. 12), where `j ≺ i` is `π.precedes j i`. -/
noncomputable def orderPredecessorMass {V : Type*} [Fintype V]
    (π : PermanentOrder V) (d : V → ℝ) (i : V) : ℝ :=
  open Classical in
  ∑ j : V, if π.precedes j i then d j else 0

/-- Cumulative (inclusive) scan mass `y = x + t` of vertex `i` under a permanent order
`π : PermanentOrder V` (Section 4.1, p. 12). -/
noncomputable def orderCumulativeMass {V : Type*} [Fintype V]
    (π : PermanentOrder V) (d : V → ℝ) (i : V) : ℝ :=
  orderPredecessorMass π d i + selectionProb d i

/-- Predecessor mass `x = ∑_{j ≺ i} d j` of vertex `i` induced directly by keys `θ : V → ℝ`
(Section 4.1, p. 12), where `j ≺ i` is `keyPrecedes θ j i` (`θ j < θ i`). -/
noncomputable def keyPredecessorMass {V : Type*} [Fintype V]
    (θ : V → ℝ) (d : V → ℝ) (i : V) : ℝ :=
  open Classical in
  ∑ j : V, if keyPrecedes θ j i then d j else 0

/-- Cumulative (inclusive) scan mass `y = x + t` of vertex `i` induced directly by keys `θ : V → ℝ`
(Section 4.1, p. 12). -/
noncomputable def keyCumulativeMass {V : Type*} [Fintype V]
    (θ : V → ℝ) (d : V → ℝ) (i : V) : ℝ :=
  keyPredecessorMass θ d i + selectionProb d i

end UL
