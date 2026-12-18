import Mathlib
import UL.Def.def_sec7_constants
import UL.Def.def_excess_ac
import UL.Def.def_price_curve
set_option autoImplicit false

/-! Fixed box (Section 8.2) (paper p.23). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

/-- Parameters `(h, H_-, H, l, m, U, V, α, β)` defining a fixed box (Section 8.2, p. 23). -/
structure FixedBox where
  h : ℝ
  H_minus : ℝ
  H : ℝ
  l : ℝ
  m : ℝ
  U : ℝ
  V : ℝ
  α : ℝ
  β : ℝ

/-- Validity conditions on the numbers defining a fixed box (Section 8.2, p. 23):
`0 ≤ h ≤ H_- ≤ H` and `α, β ≥ 0`. -/
def FixedBox.Valid (box : FixedBox) : Prop :=
  0 ≤ box.h ∧ box.h ≤ box.H_minus ∧ box.H_minus ≤ box.H ∧ 0 ≤ box.α ∧ 0 ≤ box.β

/-- The region of a fixed box `box` on a finite vertex set `ι` (eq. (15), Section 8.2, p. 23):
the set of profiles `d ∈ stdSimplex ℝ ι` (with all `d_j ≤ M = 0.66`) satisfying
`l ≤ A_h ≤ U`, `A_H ≤ V`, and `A_{H_-} ≥ m` if `β > 0`. -/
def FixedBox.region (box : FixedBox) (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {d : ι → ℝ |
    d ∈ stdSimplex ℝ ι ∧
    (∀ j, d j ≤ sec7M) ∧
    box.l ≤ totalExcess d box.h ∧
    totalExcess d box.h ≤ box.U ∧
    totalExcess d box.H ≤ box.V ∧
    (0 < box.β → box.m ≤ totalExcess d box.H_minus)}

/-- The price curve `B(t) = max { δ * t, t + α * [(t - h)₊ - l * t] + β * [(t - H_-)₊ - m * t] }`
of a fixed box (eq. (16), Section 8.2, p. 23), where `δ = sec7Delta = 0.49`. -/
noncomputable def FixedBox.priceCurve (box : FixedBox) (t : ℝ) : ℝ :=
  max (sec7Delta * t)
    (t + box.α * (max (t - box.h) 0 - box.l * t) +
      box.β * (max (t - box.H_minus) 0 - box.m * t))

end UL
