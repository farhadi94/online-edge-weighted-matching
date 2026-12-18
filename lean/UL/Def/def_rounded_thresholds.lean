import Mathlib
set_option autoImplicit false

/-! Rounded thresholds and auxiliary lists (paper p.26). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

/-- The four threshold cases determined by the original position of `t` (Section 8.4, p. 26). -/
inductive RoundedCase : Type
  | case0 : RoundedCase
  | case1 : RoundedCase
  | case2 : RoundedCase
  | case3 : RoundedCase
  deriving DecidableEq

/-- Applicability condition for each of the four cases given `(g, H, n₁, t)` and the proposition
`secondLeH` that the second largest selection probability is at most `H` (Section 8.4, p. 26).
On the boundary `n₁ = 2`, case 2 applies when `t > H`, and case 3 is also permitted when
`secondLeH` holds (for rectangles starting below `n₁ = 2`). -/
def roundedCaseCond (g H n₁ t : ℝ) (secondLeH : Prop) : RoundedCase → Prop
  | .case0 => 0 < t ∧ t ≤ g * H
  | .case1 => g * H < t ∧ t ≤ H
  | .case2 => H < t ∧ 2 ≤ n₁
  | .case3 => H < t ∧ (n₁ < 2 ∨ (n₁ = 2 ∧ secondLeH))

/-- `D_* = 1 + ν - wbar` (Section 8.4, p. 26). -/
def roundedDStar (ν wbar : ℝ) : ℝ :=
  1 + ν - wbar

/-- `u_k = (1 + ν) * g * k₀ + (1 - g) * k₁` for a rounded pair `k = (k₀, k₁)` (Section 8.4, p. 26). -/
def roundedUk (g ν : ℝ) (k : ℝ × ℝ) : ℝ :=
  (1 + ν) * g * k.1 + (1 - g) * k.2

/-- Rounded threshold `H_k` for triple `(g, ν, wbar)`, fixed case `c`, rounded pair `k = (k₀, k₁)`,
and selection probability `t` (Section 8.4, p. 26). -/
noncomputable def roundedH (g ν wbar : ℝ) (c : RoundedCase) (k : ℝ × ℝ) (t : ℝ) : ℝ :=
  match c with
  | .case0 => (roundedDStar ν wbar - (1 + ν) * t) / roundedUk g ν k
  | .case1 => (roundedDStar ν wbar - t) / (roundedUk g ν k + ν * g)
  | .case2 => roundedDStar ν wbar / (roundedUk g ν k + 1 + ν * g)
  | .case3 => (1 - t) / (g * k.1 + (1 - g) * k.2)

/-- `J_{k0} = 1[case ≥ 1] * (t - g * H_k)` (Section 8.4, p. 26). -/
noncomputable def roundedJ0 (g ν wbar : ℝ) (c : RoundedCase) (k : ℝ × ℝ) (t : ℝ) : ℝ :=
  match c with
  | .case0 => 0
  | .case1 | .case2 | .case3 => t - g * roundedH g ν wbar c k t

/-- `J_{k1} = 1[case ≥ 2] * (t - H_k)` (Section 8.4, p. 26). -/
noncomputable def roundedJ1 (g ν wbar : ℝ) (c : RoundedCase) (k : ℝ × ℝ) (t : ℝ) : ℝ :=
  match c with
  | .case0 | .case1 => 0
  | .case2 | .case3 => t - roundedH g ν wbar c k t

/-- `U_k = 1 - g * H_k * k₀ - t + J_{k0}` (Section 8.4, p. 26). -/
noncomputable def roundedU (g ν wbar : ℝ) (c : RoundedCase) (k : ℝ × ℝ) (t : ℝ) : ℝ :=
  1 - g * roundedH g ν wbar c k t * k.1 - t + roundedJ0 g ν wbar c k t

/-- `V_k = wbar - ν * U_k` (Section 8.4, p. 26). -/
noncomputable def roundedV (g ν wbar : ℝ) (c : RoundedCase) (k : ℝ × ℝ) (t : ℝ) : ℝ :=
  wbar - ν * roundedU g ν wbar c k t

/-- `z_k = (H_k, U_k)` (Section 8.4, p. 26). -/
noncomputable def roundedZ (g ν wbar : ℝ) (c : RoundedCase) (k : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (roundedH g ν wbar c k t, roundedU g ν wbar c k t)

/-- `D_k = (J_{k0} - t * U_k, J_{k1} - t * V_k)` (Section 8.4, p. 26). -/
noncomputable def roundedD (g ν wbar : ℝ) (c : RoundedCase) (k : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (roundedJ0 g ν wbar c k t - t * roundedU g ν wbar c k t,
   roundedJ1 g ν wbar c k t - t * roundedV g ν wbar c k t)

/-- Leading excess `E_k` of the auxiliary list `r^k`: `V_k - J_{k1}` in cases 0–2,
and `0` in case 3 (Section 8.4, p. 26). -/
noncomputable def roundedExcess (g ν wbar : ℝ) (c : RoundedCase) (k : ℝ × ℝ) (t : ℝ) : ℝ :=
  match c with
  | .case0 | .case1 | .case2 => roundedV g ν wbar c k t - roundedJ1 g ν wbar c k t
  | .case3 => 0

/-- Layer-slot occupancy function `φ_l(y) = min(1, (y - l + 1)_+)` for `l ≥ 1`, and `0` for `l = 0`
(eq. (22), Section 8.4, pp. 25–26). -/
noncomputable def roundedPhi (l : ℕ) (y : ℝ) : ℝ :=
  if l = 0 then 0 else min 1 (max (y - (l : ℝ) + 1) 0)

/-- The `l`-th entry (`l ≥ 1`, and `0` for `l = 0`) of the auxiliary list `r^k`:
`r^k_l = 1[l = 1] * E_k + H_k * (g * φ_l(k₀) + (1 - g) * φ_l(k₁))`
(Section 8.4, eq. (22) and p. 26). -/
noncomputable def roundedREntry (g ν wbar : ℝ) (c : RoundedCase) (k : ℝ × ℝ) (t : ℝ)
    (l : ℕ) : ℝ :=
  if l = 0 then 0
  else
    (if l = 1 then roundedExcess g ν wbar c k t else 0) +
      roundedH g ν wbar c k t * (g * roundedPhi l k.1 + (1 - g) * roundedPhi l k.2)

/-- The auxiliary list `r^k` as a finite list `[r^k_1, ..., r^k_N]` with `N = max 1 (max ⌈k₀⌉ ⌈k₁⌉)`,
keeping the leading entry first even if negative prior to verification (Section 8.4, p. 26). -/
noncomputable def roundedRList (g ν wbar : ℝ) (c : RoundedCase) (k : ℝ × ℝ) (t : ℝ) : List ℝ :=
  (List.range (max 1 (max (Nat.ceil k.1) (Nat.ceil k.2)))).map fun idx =>
    roundedREntry g ν wbar c k t (idx + 1)

end UL
