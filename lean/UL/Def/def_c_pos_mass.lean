import Mathlib
set_option autoImplicit false

/-! Definition C.2 (paper p.39). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

/-- Scale denominator `W0 = 2 ^ 54` used for position-mass computations. -/
def W0 : ℕ := 2 ^ 54

/-- One step of Bernoulli(`p`) convolution on a weight vector in integer units of `1 / W0`,
rounding each output weight down to a multiple of `1 / W0`. -/
noncomputable def bernoulliConvStep (p : ℝ) (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => Nat.floor ((1 - p) * (w 0 : ℝ))
  | r + 1 => Nat.floor ((1 - p) * (w (r + 1) : ℝ) + p * (w r : ℝ))

/-- `bernoulliConv p m r` is the rounded-down weight at `r` successes after `m` steps of
Bernoulli(`p`) convolution starting from point mass `W0` at `0`, in integer units of `1 / W0`. -/
noncomputable def bernoulliConv (p : ℝ) : ℕ → ℕ → ℕ
  | 0, 0 => W0
  | 0, _ + 1 => 0
  | m + 1, r => bernoulliConvStep p (bernoulliConv p m) r

/-- Lower bound on `ℙ(Bin(n, p) ≥ k)` in integer units of `1 / W0`, obtained by summing the
Bernoulli convolution weights `bernoulliConv p n r` over `k ≤ r ≤ n`. -/
noncomputable def binomTailLowerNum (n : ℕ) (p : ℝ) (k : ℕ) : ℕ :=
  ∑ r ∈ Finset.Icc k n, bernoulliConv p n r

/-- Lower bound on `ℙ(Bin(n, p) ≥ k)` computed by Bernoulli convolution rounded down in units of
`1 / W0`. -/
noncomputable def binomTailLower (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (binomTailLowerNum n p k : ℝ) / (W0 : ℝ)

/-- Joint rank and class probability `P_{n', j}` in integer units of `1 / W0` for `n'` listed
rivals (including any width vanishing at only one endpoint), rank `j ∈ {0, ..., n'}`, and class
interval `[a, b] ⊆ [0, 1]`: adds the Bernoulli-convolution lower bounds on
`ℙ(Bin(n' + 1, b) ≥ j + 1)` and `ℙ(Bin(n' + 1, 1 - a) ≥ n' + 1 - j)`, subtracts `1` (`W0` units),
clips below at `0`, and divides by `n' + 1` rounding down. -/
noncomputable def posMassNum (n' j : ℕ) (a b : ℝ) : ℕ :=
  if j ≤ n' then
    let tailB := binomTailLowerNum (n' + 1) b (j + 1)
    let tailA := binomTailLowerNum (n' + 1) (1 - a) (n' + 1 - j)
    ((tailB : ℤ) + (tailA : ℤ) - (W0 : ℤ)).toNat / (n' + 1)
  else 0

/-- Resulting joint rank and class probability `P_{n', j}` for `n'` listed rivals, rank
`j ∈ {0, ..., n'}`, and class interval `[a, b] ⊆ [0, 1]`. -/
noncomputable def posMass (n' j : ℕ) (a b : ℝ) : ℝ :=
  (posMassNum n' j a b : ℝ) / (W0 : ℝ)

/-- The five key-class cut points `0, 0.09, 0.24, 0.50, 1` from Section 4.1. -/
noncomputable def classCuts : Fin 5 → ℝ
  | 0 => 0
  | 1 => 9 / 100
  | 2 => 24 / 100
  | 3 => 50 / 100
  | 4 => 1

/-- The four key-class intervals `[0, 0.09]`, `[0.09, 0.24]`, `[0.24, 0.50]`, `[0.50, 1]`
from Section 4.1. -/
noncomputable def classInterval (c : Fin 4) : ℝ × ℝ :=
  (classCuts c.castSucc, classCuts c.succ)

/-- The joint rank and class probability `P_{n', j}` for the `c`-th Section 4.1 class
interval `[a_c, b_c]`. -/
noncomputable def classPosMass (n' j : ℕ) (c : Fin 4) : ℝ :=
  posMass n' j (classInterval c).1 (classInterval c).2

end UL
