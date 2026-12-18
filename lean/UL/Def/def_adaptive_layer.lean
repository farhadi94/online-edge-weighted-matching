import Mathlib
import UL.Def.def_excess_ac
set_option autoImplicit false

/-! Moving-threshold layer parameters (Section 8.3) (paper p.24). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

/-- A moving-threshold parameter triple `(g, ν, w̄)` (Section 8.3, paper p. 24). -/
structure LayerTriple where
  /-- Lower-to-upper threshold ratio `g` (`h = g * H`). -/
  g : ℝ
  /-- Multiplier `ν` on the lower excess `A_{gH}` in `A_H + ν * A_{gH} = w̄`. -/
  ν : ℝ
  /-- Target weighted excess `w̄`. -/
  wbar : ℝ

/-- Validity conditions on a moving-threshold triple `(g, ν, w̄)` (Section 8.3, paper p. 24):
`g ∈ (0, 1)`, `ν ≥ 0`, and `ν < w̄ < 1 + ν`. -/
def LayerTriple.Valid (tr : LayerTriple) : Prop :=
  0 < tr.g ∧ tr.g < 1 ∧ 0 ≤ tr.ν ∧ tr.ν < tr.wbar ∧ tr.wbar < 1 + tr.ν

/-- Equation (18) defining the upper moving threshold `H > 0` for a triple `tr` and
profile `d : ι → ℝ`: `A_H + ν * A_{gH} = w̄` (Section 8.3, paper p. 24). -/
def IsLayerThreshold {ι : Type*} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ) (H : ℝ) : Prop :=
  0 < H ∧ totalExcess d H + tr.ν * totalExcess d (tr.g * H) = tr.wbar

/-- The moving upper threshold `H > 0` defined by `A_H + ν * A_{gH} = w̄` (eq. (18),
Section 8.3, paper p. 24) for triple `tr` and profile `d` (taking value `0` when no positive
solution exists). -/
noncomputable def layerH {ι : Type*} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ) : ℝ :=
  open Classical in
  if h : ∃ H : ℝ, IsLayerThreshold tr d H then Classical.choose h else 0

/-- The moving lower threshold `h = g * H` (eq. (19), Section 8.3, paper p. 24). -/
noncomputable def layerLowerH {ι : Type*} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ) : ℝ :=
  tr.g * layerH tr d

/-- The lower-threshold excess `U = A_h` at `h = g * H` (eq. (19), Section 8.3, paper p. 24). -/
noncomputable def layerU {ι : Type*} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ) : ℝ :=
  totalExcess d (layerLowerH tr d)

/-- The upper-threshold excess `V = A_H` (which equals `w̄ - ν * U` when `H` satisfies (18))
(eq. (19), Section 8.3, paper p. 24). -/
noncomputable def layerV {ι : Type*} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ) : ℝ :=
  totalExcess d (layerH tr d)

/-- The bottom-layer count `n₀ = (1 - U) / (g * H)` (eq. (19), Section 8.3, paper p. 24). -/
noncomputable def layerN0 {ι : Type*} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ) : ℝ :=
  (1 - layerU tr d) / (tr.g * layerH tr d)

/-- The middle-layer count `n₁ = (U - V) / ((1 - g) * H)` (eq. (19), Section 8.3, paper p. 24). -/
noncomputable def layerN1 {ι : Type*} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ) : ℝ :=
  (layerU tr d - layerV tr d) / ((1 - tr.g) * layerH tr d)

/-- Contribution `Δ₀(t) = min(1, t / h)` of a selection probability `t` to `n₀`
(Section 8.3, paper p. 24). -/
noncomputable def layerDelta0 (h t : ℝ) : ℝ :=
  min 1 (t / h)

/-- Contribution `Δ₁(t) = min(1, (t - h)_+ / (H - h))` of a selection probability `t` to `n₁`
(Section 8.3, paper p. 24). -/
noncomputable def layerDelta1 (h H t : ℝ) : ℝ :=
  min 1 (max (t - h) 0 / (H - h))

/-- The `bank` triple `(g, ν, w̄) = (0.23, 0.23, 0.28)` (Section 8.3, paper p. 25). -/
noncomputable def bankTriple : LayerTriple :=
  ⟨(23 / 100 : ℝ), (23 / 100 : ℝ), (28 / 100 : ℝ)⟩

/-- The `small` triple `(g, ν, w̄) = (0.30, 0, 0.13)` (Section 8.3, paper p. 25). -/
noncomputable def smallTriple : LayerTriple :=
  ⟨(30 / 100 : ℝ), 0, (13 / 100 : ℝ)⟩

end UL
