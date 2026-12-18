import Mathlib
import UL.Def.def_excess_ac
set_option autoImplicit false

/-! Concentration function Psi (paper p.24). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

/-- Concentration function `Ψ(H) = A_H + 0.23 A_{0.23 H}` for a profile `d : ι → ℝ`
and threshold `H : ℝ` (Section 8.2, Transition, paper p. 24).
In the paper `d ∈ stdSimplex ℝ ι` and `H ≥ 0`. -/
noncomputable def psi {ι : Type*} [Fintype ι] (d : ι → ℝ) (H : ℝ) : ℝ :=
  totalExcess d H + (23 / 100 : ℝ) * totalExcess d ((23 / 100 : ℝ) * H)

end UL
