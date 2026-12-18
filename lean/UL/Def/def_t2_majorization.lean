import Mathlib
set_option autoImplicit false

/-! Majorization (paper p.7). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

/-- Extend a finite real vector `v : Fin m → ℝ` to length `k` by padding with zeros on the right
(truncating if `k < m`). -/
def padZeros (k : ℕ) {m : ℕ} (v : Fin m → ℝ) : Fin k → ℝ :=
  fun j => if h : (j : ℕ) < m then v ⟨j, h⟩ else 0

/-- Sort a finite real vector `v : Fin k → ℝ` in nonincreasing (decreasing) order. -/
noncomputable def sortDesc {k : ℕ} (v : Fin k → ℝ) : Fin k → ℝ :=
  v ∘ Tuple.sort (OrderDual.toDual ∘ v)

/-- Prefix sum of the first `m` entries of `v : Fin k → ℝ`. -/
def prefixSum {k : ℕ} (v : Fin k → ℝ) (m : ℕ) : ℝ :=
  ∑ j : Fin k, if (j : ℕ) < m then v j else 0

/-- `b` majorizes `a` (paper p.7, (T2)): for nonnegative vectors `a` and `b` with equal sums,
after padding both with zeros to equal length `k = max m n` and sorting both in decreasing
(nonincreasing) order, every prefix sum of `a` is at most the corresponding prefix sum of `b`. -/
def Majorizes {n m : ℕ} (b : Fin n → ℝ) (a : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧
  (∀ j, 0 ≤ b j) ∧
  (∑ i, a i = ∑ j, b j) ∧
  let k := max m n
  let a' := sortDesc (padZeros k a)
  let b' := sortDesc (padZeros k b)
  ∀ p : ℕ, 1 ≤ p → p ≤ k → prefixSum a' p ≤ prefixSum b' p

end UL
