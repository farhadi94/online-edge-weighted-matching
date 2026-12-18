import Mathlib
import UL.Def.def_4_1
import UL.Def.def_5_1_exposure
import UL.Def.def_5_2_rivals
import UL.Def.def_5_2
import UL.Def.def_5_4
set_option autoImplicit false

/-! Definition 5.7 (paper p.18). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

open MeasureTheory

/-- A measure `μ : Measure ℝ` is a mesh law if it is a probability measure supported on the mesh
`{v_0, ..., v_N} = {k / 20 : 0 ≤ k ≤ 20}` (`meshPoints`, Definition 4.1), i.e., `μ`-almost every
point lies in `meshPoints`. -/
def IsMeshLaw (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ᵐ v ∂μ, v ∈ meshPoints

/-- A measure `μ : Measure ℝ` is a valid mesh coverage law for exposure `q` and lower bound
`X` (Definition 5.7, p. 18) if it is a probability measure supported on `meshPoints` whose mean
`∫ v, v ∂μ` lies in `[X, u(q)]`, where `u(q) = exposureUpper q = min 1 q`. -/
def IsMeshLawFor (q X : ℝ) (μ : Measure ℝ) : Prop :=
  IsMeshLaw μ ∧ (∫ v : ℝ, v ∂μ) ∈ Set.Icc X (exposureUpper q)

/-- Passing on the mesh with target ratio `γ` (Definition 5.7, p. 18): for cost table `T`,
vertex `i : V`, selection vector `d : V → ℝ` (standing context `d ∈ Δ`, `t = d i > 0`),
control family `Z : PermanentOrder V → ℝ → ℝ` (standing context `IsControl t x (Z π)` for
`x = ∑_{j ≺ i} d_j`), and test `(b, s, σ)` (standing context `b ∈ [0, 1]`, `s ∈ [0, 1 - b]`,
`σ ∈ {0, 1}`), the law test `lawTestPassesWithGamma` (`T_B(b, s) ≥ 0` for every rival
`B ∈ rivalsOf i`, with `q', X'` computed via (8)) passes for every exposure
`q ∈ [0, Q]` (`Q = exposureCap = 3.5`), every `X ∈ [ℓ(q), u(q)]`, and every `π_ext`-indexed
family `ν : PermanentOrder (WithPhantom V) → Measure ℝ` of mesh-supported probability laws whose
means lie in `[X, u(q)]`. -/
def meshTestPassesWithGamma {V : Type*} [Fintype V] [DecidableEq V]
    (γ : ℝ) (T : CostTable) (i : V) (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ)
    (b s σ : ℝ) : Prop :=
  ∀ q ∈ Set.Icc (0 : ℝ) exposureCap,
    ∀ X ∈ Set.Icc (exposureLower q) (exposureUpper q),
      ∀ ν : PermanentOrder (WithPhantom V) → Measure ℝ,
        (∀ πExt : PermanentOrder (WithPhantom V), IsMeshLawFor q X (ν πExt)) →
        lawTestPassesWithGamma γ T i d Z q X ν b s σ

/-- Passing on the mesh at the paper's competitive target `γ = 0.6` (`targetGamma`)
(Definition 5.7, p. 18). -/
def meshTestPasses {V : Type*} [Fintype V] [DecidableEq V]
    (T : CostTable) (i : V) (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ)
    (b s σ : ℝ) : Prop :=
  meshTestPassesWithGamma targetGamma T i d Z b s σ

end UL
