import Mathlib
set_option autoImplicit false

/-! Definition C.1 (paper p.39): integer width encoding scales and formulas.
Definitions only: no theorems, no notation, no axioms. -/

namespace UL

/-- Spend/selection-probability encoding denominator $E = 10^8$. -/
def encE : ℕ := 10 ^ 8

/-- Comparator-price encoding denominator $P = 10^{12}$. -/
def encP : ℕ := 10 ^ 12

/-- The two count-region families in the concentrated regime (`bank` and `small`). -/
inductive WidthFamily
  | bank
  | small
  deriving DecidableEq, Repr

/-- Integer percentage parameter $e = 100 g$ (`23` for `bank` where $g = 0.23$,
`30` for `small` where $g = 0.30$). -/
def WidthFamily.e : WidthFamily → ℕ
  | .bank => 23
  | .small => 30

/-- Integer scaling denominator $K$ for family `fam`, case `j ∈ {0, 1, 2, 3}`,
and scaled counts `i = 32 * k₀`, `k = 32 * k₁`.
Cases `j = 0, 1, 2` index `(0, 529, 10529)` for `bank` and `(0, 0, 10000)` for `small`
from zero; case `j = 3` is `e * i + (100 - e) * k` with `e = fam.e`. -/
def intWidthK (fam : WidthFamily) (j : Fin 4) (i k : ℕ) : ℕ :=
  match fam, j with
  | .bank, 0 => 2829 * i + 7700 * k + 32 * 0
  | .bank, 1 => 2829 * i + 7700 * k + 32 * 529
  | .bank, 2 => 2829 * i + 7700 * k + 32 * 10529
  | .small, 0 => 3000 * i + 7000 * k + 32 * 0
  | .small, 1 => 3000 * i + 7000 * k + 32 * 0
  | .small, 2 => 3000 * i + 7000 * k + 32 * 10000
  | _, 3 => fam.e * i + (100 - fam.e) * k

/-- Scaled numerator $D_0$ for family `fam`, case `j ∈ {0, 1, 2, 3}`, and scaled
selection probability `T = E * t`.
Cases `j = 0, 1, 2` index `(123, 100, 0)` for `bank` and `(100, 100, 0)` for `small`
from zero; case `j = 3` is `E - T`. -/
def intWidthD0 (fam : WidthFamily) (j : Fin 4) (T : ℝ) : ℝ :=
  match fam, j with
  | .bank, 0 => 95 * (encE : ℝ) - 123 * T
  | .bank, 1 => 95 * (encE : ℝ) - 100 * T
  | .bank, 2 => 95 * (encE : ℝ) - 0 * T
  | .small, 0 => 87 * (encE : ℝ) - 100 * T
  | .small, 1 => 87 * (encE : ℝ) - 100 * T
  | .small, 2 => 87 * (encE : ℝ) - 0 * T
  | _, 3 => (encE : ℝ) - T

/-- Rounded threshold $H_k = 3200 D_0 / (E K)$ for family `fam`, case `j ∈ {0, 1, 2, 3}`,
scaled counts `i = 32 * k₀`, `k = 32 * k₁`, and scaled selection probability `T = E * t`. -/
noncomputable def intWidthHk (fam : WidthFamily) (j : Fin 4) (i k : ℕ) (T : ℝ) : ℝ :=
  3200 * intWidthD0 fam j T / ((encE : ℝ) * (intWidthK fam j i k : ℝ))

/-- Fixed-box denominator $K = 1$. -/
def fixedBoxK : ℕ := 1

end UL
