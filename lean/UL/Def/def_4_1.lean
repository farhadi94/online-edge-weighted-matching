import Mathlib
set_option autoImplicit false

/-! Definition 4.1 (paper p.13). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

/-- Mesh size `N = 20` (Definition 4.1, p. 13). -/
def meshN : ℕ := 20

/-- Mesh point `v_k = k / N` for `0 ≤ k ≤ N` (Definition 4.1, p. 13). -/
noncomputable def meshPoint (k : ℕ) : ℝ := (k : ℝ) / (meshN : ℝ)

/-- The set of mesh points `{v_k | 0 ≤ k ≤ N}` on `[0, 1]` (which coincides with
`{1 - v_k | 0 ≤ k ≤ N}`). -/
def meshPoints : Set ℝ := {v : ℝ | ∃ k ≤ meshN, v = meshPoint k}

/-- A function `Z : ℝ → ℝ` is continuous and piecewise linear on `[0, 1]` with breakpoints
contained in `{1 - v_k | 0 ≤ k ≤ N}` (equivalently `{v_k | 0 ≤ k ≤ N}`). -/
def IsPiecewiseLinearOnMesh (Z : ℝ → ℝ) : Prop :=
  ContinuousOn Z (Set.Icc (0 : ℝ) 1) ∧
    ∀ k < meshN, ∃ a b : ℝ, ∀ r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)), Z r = a * r + b

/-- A control `Z : ℝ → ℝ` for parameters `(t, x)` with `y = x + t` (Definition 4.1, eq. (3),
p. 13): continuous piecewise linear on `[0, 1]` with breakpoints in `{1 - v_k}` such that
`Z(0) = 0`, `Z(1) = t`, `0 ≤ Z' ≤ y` on every open mesh interval, and `Z(r) ≥ t * r` on `[0, 1]`. -/
def IsControl (t x : ℝ) (Z : ℝ → ℝ) : Prop :=
  IsPiecewiseLinearOnMesh Z ∧
    Z 0 = 0 ∧
    Z 1 = t ∧
    (∀ k < meshN, ∀ r ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1)),
      0 ≤ deriv Z r ∧ deriv Z r ≤ x + t) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) 1, t * r ≤ Z r)

/-- Continuous piecewise linear interpolation on `[0, 1]` from mesh values `f 0, ..., f meshN`
at the mesh points `v_k = k / N`. -/
noncomputable def meshInterp (f : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (meshN + 1), f k * max 0 (1 - |((meshN : ℝ) * r - (k : ℝ))|)

/-- Breakpoint value `Z_η(1 - v)` in Definition 4.1, eq. (4) (p. 13), omitting the term
`x * v / η` when `η = 0`. -/
noncomputable def smoothedControlBreakpoint (t x η v : ℝ) : ℝ :=
  t * (1 - v) +
    if η = 0 then min (t * v) (x * (1 - v))
    else min (t * v) (min (x * (1 - v)) (x * v / η))

/-- Admissibility condition on `(t, η)` for `Z_η` (Definition 4.1, p. 13):
`η ≥ 0`, and when `η > 0` we require `η * t ≤ 1 - t`. -/
def ValidSmoothingParam (t η : ℝ) : Prop :=
  0 ≤ η ∧ (0 < η → η * t ≤ 1 - t)

/-- The smoothed control `Z_η` (Definition 4.1, eq. (4), p. 13), defined by its values at
the breakpoints `{1 - v_k}` and linear interpolation between adjacent breakpoints. -/
noncomputable def smoothedControl (t x η : ℝ) : ℝ → ℝ :=
  meshInterp (fun k => smoothedControlBreakpoint t x η (1 - meshPoint k))

/-- The basic control `Z_0` (Definition 4.1, p. 13), obtained at `η = 0`. -/
noncomputable def basicControl (t x : ℝ) : ℝ → ℝ :=
  smoothedControl t x 0

end UL
