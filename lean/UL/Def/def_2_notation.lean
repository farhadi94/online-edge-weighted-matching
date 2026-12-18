import Mathlib
import UL.Def.def_2_problem
set_option autoImplicit false

/-! Section 2 (Notation) (paper p.6). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it.
Mathlib already provides `(z)_+ = max z 0` (`max z 0` / `z⁺` via `PosPart`), indicators
(`Set.indicator`), and the standard probability simplex (`stdSimplex`). -/

namespace UL

/-- The offline vertex set `L ∪ {0}` with `L = Fin n`: real offline vertices `i ∈ L` are
`some i` and the dummy offline vertex `0 ∉ L` is `none`. Because `RandomizedOnlineAlgorithm.assign`
and `updateValues` in `UL.Def.def_2_problem` use `none` to mean discarding the arrival,
assigning an arrival to the dummy vertex coincides with discarding it. -/
abbrev OfflineWithDummy (n : ℕ) : Type :=
  Option (Fin n)

/-- The dummy offline vertex `0 ∉ L` (`none : Option (Fin n)`). -/
abbrev dummyVertex {n : ℕ} : OfflineWithDummy n :=
  none

/-- Weight offered by an arrival `a : Arrival n` to each vertex in `L ∪ {0}`: each real
offline vertex `some i` is offered `a.weight i`, and the dummy vertex `none` is offered `0`. -/
def weightWithDummy {n : ℕ} (a : Arrival n) : OfflineWithDummy n → ℝ
  | none => 0
  | some i => a.weight i

/-- The probability simplex `Δ` on `L ∪ {0}`, given by Mathlib's `stdSimplex ℝ (OfflineWithDummy n)`.
For a vector `d ∈ probSimplex n`, the entry `d v` is the probability that the current arrival
is assigned to `v` (discarded when `v = dummyVertex`). -/
abbrev probSimplex (n : ℕ) : Set (OfflineWithDummy n → ℝ) :=
  stdSimplex ℝ (OfflineWithDummy n)

end UL
