import Mathlib
set_option autoImplicit false

/-! Definition D.1 (paper p.41). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

/-- Grid spacing `ζ = 10⁻⁹` for freezing moving-threshold price curves (Appendix D, p.41). -/
def frozenGridSpacing : ℚ := 1 / 10 ^ 9

/-- Lower `H`-endpoint `0.09` of the grid domain `[0.09, 1] × [0, 1]`. -/
def frozenMinH : ℚ := 9 / 100

/-- Floor slope `δ = 0.49` in the price curve (Section 7.1, Appendix D). -/
def frozenDelta : ℚ := 49 / 100

/-- Parameter triple `(g, ν, w̄)` for a moving-threshold family (Section 8.3 / Appendix D). -/
structure FrozenLayerTriple where
  /-- Ratio `g` defining the lower threshold `h = g * H`. -/
  g : ℚ
  /-- Multiplier `ν` in `V = w̄ - ν * U`. -/
  ν : ℚ
  /-- Target total `w̄ = A_H + ν * A_{gH}`. -/
  wbar : ℚ

/-- The two moving-threshold parameter families (`bank` and `small`) from Section 8.3 (p.25). -/
inductive FrozenFamily
  | bank
  | small

/-- The rational parameter triple `(g, ν, w̄)` of each moving-threshold family. -/
def FrozenFamily.triple : FrozenFamily → FrozenLayerTriple
  | .bank => ⟨23 / 100, 23 / 100, 28 / 100⟩
  | .small => ⟨30 / 100, 0, 13 / 100⟩

/-- A closed grid box in the subdivision of `[0.09, 1] × [0, 1]` by spacing `ζ = 10⁻⁹`. -/
structure FrozenGridBox where
  /-- Grid index along `H ∈ [0.09, 1]` (`910,000,000` subintervals of width `10⁻⁹`). -/
  hIdx : Fin 910000000
  /-- Grid index along `U ∈ [0, 1]` (`1,000,000,000` subintervals of width `10⁻⁹`). -/
  uIdx : Fin 1000000000

/-- Lower `H`-coordinate `H₀` of a grid box. -/
def FrozenGridBox.H0 (b : FrozenGridBox) : ℚ :=
  frozenMinH + (b.hIdx.val : ℚ) * frozenGridSpacing

/-- Upper `H`-coordinate `H₁ = H₀ + ζ` of a grid box. -/
def FrozenGridBox.H1 (b : FrozenGridBox) : ℚ :=
  b.H0 + frozenGridSpacing

/-- Lower `U`-coordinate `U₀` of a grid box. -/
def FrozenGridBox.U0 (b : FrozenGridBox) : ℚ :=
  (b.uIdx.val : ℚ) * frozenGridSpacing

/-- Upper `U`-coordinate `U₁ = U₀ + ζ` of a grid box. -/
def FrozenGridBox.U1 (b : FrozenGridBox) : ℚ :=
  b.U0 + frozenGridSpacing

/-- Closed-box membership `(H, U) ∈ [H₀, H₁] × [U₀, U₁]` (boundaries belong to all adjacent boxes). -/
def FrozenGridBox.mem (b : FrozenGridBox) (H U : ℝ) : Prop :=
  (b.H0 : ℝ) ≤ H ∧ H ≤ (b.H1 : ℝ) ∧ (b.U0 : ℝ) ≤ U ∧ U ≤ (b.U1 : ℝ)

/-- Six affine coefficients specifying `L(H, U) = (α(H, U), β(H, U))`, where
`α(H, U) = α₀ + αH * H + αU * U` and `β(H, U) = β₀ + βH * H + βU * U`. -/
structure FrozenAffineL (K : Type*) where
  /-- Constant coefficient of `α`. -/
  α₀ : K
  /-- `H`-coefficient of `α`. -/
  αH : K
  /-- `U`-coefficient of `α`. -/
  αU : K
  /-- Constant coefficient of `β`. -/
  β₀ : K
  /-- `H`-coefficient of `β`. -/
  βH : K
  /-- `U`-coefficient of `β`. -/
  βU : K

/-- Evaluate the affine coefficient pair `L(H, U) = (α(H, U), β(H, U))`. -/
def FrozenAffineL.eval {K : Type*} [Add K] [Mul K] (L : FrozenAffineL K) (z : K × K) : K × K :=
  (L.α₀ + L.αH * z.1 + L.αU * z.2, L.β₀ + L.βH * z.1 + L.βU * z.2)

/-- Sum of absolute values of the six affine coefficients of `L`. -/
def FrozenAffineL.l1Norm {K : Type*} [AddGroup K] [LinearOrder K] (L : FrozenAffineL K) : K :=
  |L.α₀| + |L.αH| + |L.αU| + |L.β₀| + |L.βH| + |L.βU|

/-- Lift a rational affine coefficient pair to `ℝ`. -/
def FrozenAffineL.toReal (L : FrozenAffineL ℚ) : FrozenAffineL ℝ :=
  ⟨(L.α₀ : ℝ), (L.αH : ℝ), (L.αU : ℝ), (L.β₀ : ℝ), (L.βH : ℝ), (L.βU : ℝ)⟩

/-- Shared two-threshold difference vector `((t - hLo)₊ - t * uSub, (t - hHi)₊ - t * vSub)`. -/
def movingPriceD {K : Type*} [Field K] [LinearOrder K]
    (hLo hHi uSub vSub t : K) : K × K :=
  (max (t - hLo) 0 - t * uSub, max (t - hHi) 0 - t * vSub)

/-- Shared price curve evaluation `max { δ * t, t + l · d }`. -/
def movingPriceEval {K : Type*} [Field K] [LinearOrder K]
    (l d : K × K) (t : K) : K :=
  max ((frozenDelta : K) * t) (t + (l.1 * d.1 + l.2 * d.2))

/-- Coordinatewise positive part of `L(H₀, U₀)` at the lower corner `(H₀, U₀)` of box `b`. -/
def frozenLPlus {K : Type*} [Field K] [LinearOrder K]
    (L : K × K → K × K) (b : FrozenGridBox) : K × K :=
  let v := L ((b.H0 : K), (b.U0 : K))
  (max v.1 0, max v.2 0)

/-- Modified difference vector `D̃(t) = ((t - g * H₀)₊ - t * U₀, (t - H₀)₊ - t * (w̄ - ν * U₁))`. -/
def frozenD {K : Type*} [Field K] [LinearOrder K]
    (tr : FrozenLayerTriple) (b : FrozenGridBox) (t : K) : K × K :=
  movingPriceD ((tr.g : K) * (b.H0 : K)) (b.H0 : K) (b.U0 : K)
    ((tr.wbar : K) - (tr.ν : K) * (b.U1 : K)) t

/-- Frozen price curve `B̃(t) = max { δ * t, t + L̃ · D̃(t) }` for triple `tr`, grid box `b`,
and coefficient function `L`. -/
def frozenPriceCurve {K : Type*} [Field K] [LinearOrder K]
    (tr : FrozenLayerTriple) (b : FrozenGridBox) (L : K × K → K × K) (t : K) : K :=
  movingPriceEval (frozenLPlus L b) (frozenD tr b t) t

/-- Unfrozen difference vector `D(t, (H, U)) = ((t - g * H)₊ - t * U, (t - H)₊ - t * (w̄ - ν * U))`
from equation (21) (Section 8.3, p.25). -/
def unfrozenD {K : Type*} [Field K] [LinearOrder K]
    (tr : FrozenLayerTriple) (H U t : K) : K × K :=
  movingPriceD ((tr.g : K) * H) H U ((tr.wbar : K) - (tr.ν : K) * U) t

/-- Unfrozen moving-threshold price curve `B(t) = max { δ * t, t + L(H, U) · D(t, (H, U)) }`
from equation (21) (Section 8.3, p.25). -/
def unfrozenPriceCurve {K : Type*} [Field K] [LinearOrder K]
    (tr : FrozenLayerTriple) (L : K × K → K × K) (H U t : K) : K :=
  movingPriceEval (L (H, U)) (unfrozenD tr H U t) t

end UL
