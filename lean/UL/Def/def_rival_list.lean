import Mathlib
set_option autoImplicit false

/-! Rival list (paper p.19). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

/-- The rival list of a vertex `i` under test for a selection vector `d : V → ℝ`
(where the finite type `V` represents `L ∪ {0}`, including the dummy vertex): the multiset
`{d j : j ≠ i}` of the other vertices' selection probabilities. When `d ∈ stdSimplex ℝ V`,
every entry is nonnegative and the total sum is `W = 1 - d i`. -/
def rivalList {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℝ) (i : V) : Multiset ℝ :=
  ((Finset.univ : Finset V).erase i).val.map d

/-- Predicate expressing that `r : Multiset ℝ` is a rival list of total `W`:
all entries are nonnegative and their sum equals `W`. -/
def IsRivalList (W : ℝ) (r : Multiset ℝ) : Prop :=
  (∀ x ∈ r, 0 ≤ x) ∧ r.sum = W

/-- For a fixed precedence order `prec` on `V` (where `prec j i` denotes `j ≺ i`, e.g.
`θ j < θ i` in the permanent key order), the predecessor mass `x` of vertex `i` is the sum
of the rival selection probabilities `d j` (`j ≠ i`) that precede `i`. -/
noncomputable def predecessorMass {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (prec : V → V → Prop) (i : V) : ℝ :=
  open Classical in
  ∑ j ∈ (Finset.univ : Finset V).erase i, if prec j i then d j else 0

/-- The rival bit `I_B = 1[B ≺ i]` of a rival `B` relative to the vertex `i` under test
for a fixed precedence order `prec` (`1` if `B ≺ i` and `0` otherwise). -/
noncomputable def rivalBit {V : Type*} (prec : V → V → Prop) (B i : V) : ℝ :=
  open Classical in
  if prec B i then 1 else 0

end UL
