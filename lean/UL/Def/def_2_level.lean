import Mathlib
import UL.Def.def_2_problem
set_option autoImplicit false

/-! Section 2 (Level decomposition) (paper p.6). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

/-- Offline vertex `i : Fin n` is covered at level `w` given current values `R : Fin n → ℝ`
if `R i ≥ w`. -/
def IsCoveredAt {n : ℕ} (R : Fin n → ℝ) (i : Fin n) (w : ℝ) : Prop :=
  w ≤ R i

/-- An arrival `a : Arrival n` offering weight `a.weight i` to offline vertex `i : Fin n` is
relevant for `i` at level `w` if `w ≤ a.weight i` (so assigning `a` to `i` covers `i` at
level `w`). -/
def IsRelevantAt {n : ℕ} (a : Arrival n) (i : Fin n) (w : ℝ) : Prop :=
  w ≤ a.weight i

/-- An arrival `a : Arrival n` offering weight `a.weight i` to offline vertex `i : Fin n` is
irrelevant for `i` at level `w` if `w > a.weight i` (strictly above the offered weight
`a.weight i`). -/
def IsIrrelevantAt {n : ℕ} (a : Arrival n) (i : Fin n) (w : ℝ) : Prop :=
  a.weight i < w

end UL
