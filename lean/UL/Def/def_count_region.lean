import Mathlib
import UL.Def.def_sec7_constants
import UL.Def.def_adaptive_layer
set_option autoImplicit false

/-! Count region and price curve (Section 8.3) (paper p.25). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

/-- A count region: a closed rectangle `[n0Lo, n0Hi] × [n1Lo, n1Hi]` in the `(n₀, n₁)`-plane
together with two affine functions `α, β : (ℝ × ℝ) →ᵃ[ℝ] ℝ` of `z = (H, U)`
(Section 8.3, p. 25). Nonemptiness, positive-denominator, and nonnegativity conditions are
specified by `CountRegion.Valid`. -/
structure CountRegion where
  n0Lo : ℝ
  n0Hi : ℝ
  n1Lo : ℝ
  n1Hi : ℝ
  alpha : (ℝ × ℝ) →ᵃ[ℝ] ℝ
  beta : (ℝ × ℝ) →ᵃ[ℝ] ℝ

/-- The closed rectangle `[n0Lo, n0Hi] × [n1Lo, n1Hi]` in the `(n₀, n₁)`-plane
(Section 8.3, p. 25). -/
def CountRegion.rect (reg : CountRegion) : Set (ℝ × ℝ) :=
  Set.Icc reg.n0Lo reg.n0Hi ×ˢ Set.Icc reg.n1Lo reg.n1Hi

/-- Denominator `(1 + ν) * g * n₀ + (1 - g) * n₁` in equation (20) (Section 8.3, p. 24). -/
def countRegionDenom (tr : LayerTriple) (n₀ n₁ : ℝ) : ℝ :=
  (1 + tr.ν) * tr.g * n₀ + (1 - tr.g) * n₁

/-- Upper threshold `H = (1 + ν - w̄) / ((1 + ν) * g * n₀ + (1 - g) * n₁)` as a function of
counts `(n₀, n₁)` from equation (20) (Section 8.3, p. 24). -/
noncomputable def countRegionH (tr : LayerTriple) (n₀ n₁ : ℝ) : ℝ :=
  (1 + tr.ν - tr.wbar) / countRegionDenom tr n₀ n₁

/-- Lower excess `U = 1 - g * H * n₀` as a function of counts `(n₀, n₁)` from equation (20)
(Section 8.3, p. 24). -/
noncomputable def countRegionU (tr : LayerTriple) (n₀ n₁ : ℝ) : ℝ :=
  1 - tr.g * countRegionH tr n₀ n₁ * n₀

/-- Parameter pair `z = (H, U)` as a function of counts `(n₀, n₁)` from equation (20)
(Section 8.3, pp. 24–25). -/
noncomputable def countRegionZ (tr : LayerTriple) (n₀ n₁ : ℝ) : ℝ × ℝ :=
  (countRegionH tr n₀ n₁, countRegionU tr n₀ n₁)

/-- Upper excess `V = w̄ - ν * U` as a function of `U` (Section 8.3, pp. 24–25). -/
def countRegionV (tr : LayerTriple) (U : ℝ) : ℝ :=
  tr.wbar - tr.ν * U

/-- Positive-denominator condition `(1 + ν) * g * n₀ + (1 - g) * n₁ > 0` on a count region's
rectangle (Section 8.3, eq. (20) and p. 25). -/
def CountRegion.PosDenom (reg : CountRegion) (tr : LayerTriple) : Prop :=
  ∀ p ∈ reg.rect, 0 < countRegionDenom tr p.1 p.2

/-- Nonnegativity of `α(z)` and `β(z)` on the count region's rectangle, where `z = (H, U)` is
given as a function of `(n₀, n₁)` by equation (20) (Section 8.3, p. 25). -/
def CountRegion.Nonneg (reg : CountRegion) (tr : LayerTriple) : Prop :=
  ∀ p ∈ reg.rect,
    0 ≤ reg.alpha (countRegionZ tr p.1 p.2) ∧ 0 ≤ reg.beta (countRegionZ tr p.1 p.2)

/-- Validity of a count region `reg` for triple `tr`: nonempty closed rectangle
(`n0Lo ≤ n0Hi`, `n1Lo ≤ n1Hi`), positive denominator on the rectangle, and nonnegativity of
`α(z), β(z)` on the rectangle (Section 8.3, p. 25). -/
def CountRegion.Valid (reg : CountRegion) (tr : LayerTriple) : Prop :=
  reg.n0Lo ≤ reg.n0Hi ∧ reg.n1Lo ≤ reg.n1Hi ∧ reg.PosDenom tr ∧ reg.Nonneg tr

/-- Coefficient vector `L(z) = (α(z), β(z))` of a count region `reg` at `z = (H, U)`
(Section 8.3, eq. (21), p. 25). -/
def CountRegion.L (reg : CountRegion) (z : ℝ × ℝ) : ℝ × ℝ :=
  (reg.alpha z, reg.beta z)

/-- Demand vector `D(t, z) = ((t - g * H)_+ - t * U, (t - H)_+ - t * V)` for triple `tr`,
selection probability `t`, and `z = (H, U)` with `V = w̄ - ν * U`
(Section 8.3, eq. (21), p. 25). -/
def countRegionD (tr : LayerTriple) (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (max (t - tr.g * z.1) 0 - t * z.2,
   max (t - z.1) 0 - t * countRegionV tr z.2)

/-- Price curve `B(t) = max { δ * t, t + L(z) · D(t, z) }` of a count region `reg` at
`z = (H, U)` for triple `tr` and selection probability `t`, where `δ = sec7Delta` (`0.49`)
(Section 8.3, eq. (21), p. 25). -/
noncomputable def CountRegion.priceCurve (reg : CountRegion) (tr : LayerTriple)
    (z : ℝ × ℝ) (t : ℝ) : ℝ :=
  max (sec7Delta * t)
    (t + ((reg.L z).1 * (countRegionD tr t z).1 + (reg.L z).2 * (countRegionD tr t z).2))

end UL
