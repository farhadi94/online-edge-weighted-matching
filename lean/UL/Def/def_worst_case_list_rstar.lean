import Mathlib
import UL.Def.def_adaptive_layer
set_option autoImplicit false

/-! Worst-case rival list r* (Section 8.4) (paper p.25). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

/-- Rival bottom-layer count `y₀ = n₀ - Δ₀(t)` for lower threshold `h = g * H`,
bottom-layer count `n₀`, and selection probability `t` of the vertex under test
(Section 8.4, paper p. 25). -/
noncomputable def rstarY0 (h n₀ t : ℝ) : ℝ :=
  n₀ - layerDelta0 h t

/-- Rival middle-layer count `y₁ = n₁ - Δ₁(t)` for lower threshold `h = g * H`,
upper threshold `H`, middle-layer count `n₁`, and selection probability `t` of the vertex under test
(Section 8.4, paper p. 25). -/
noncomputable def rstarY1 (h H n₁ t : ℝ) : ℝ :=
  n₁ - layerDelta1 h H t

/-- Rival excess above `H`, `E_* = V - (t - H)_+`, for upper threshold `H`, upper excess `V`,
and selection probability `t` of the vertex under test (Section 8.4, paper p. 25). -/
noncomputable def rstarExcess (H V t : ℝ) : ℝ :=
  V - max (t - H) 0

/-- Layer-slot occupancy function `φ_l(y) = min(1, (y - l + 1)_+)` for `l ≥ 1`,
returning `0` at the sentinel index `l = 0` (eq. (22), Section 8.4, paper p. 25). -/
noncomputable def rstarPhi (l : ℕ) (y : ℝ) : ℝ :=
  if l = 0 then 0 else min 1 (max (y - (l : ℝ) + 1) 0)

/-- The `l`-th entry `r_l^*` (`l ≥ 1`, and `0` at the sentinel index `l = 0`) of the
worst-case rival list `r^*` with excess `E_*`, upper threshold `H`, ratio `g`, and rival counts
`y₀, y₁`: `r_l^* = 1[l = 1] * E_* + H * (g * φ_l(y₀) + (1 - g) * φ_l(y₁))`
(eq. (22), Section 8.4, paper p. 25). -/
noncomputable def rstarEntry (E_star H g y₀ y₁ : ℝ) (l : ℕ) : ℝ :=
  if l = 0 then 0
  else
    (if l = 1 then E_star else 0) +
      H * (g * rstarPhi l y₀ + (1 - g) * rstarPhi l y₁)

/-- The worst-case rival list `r^*` as a finite list `[r_1^*, ..., r_N^*]` with
`N = max 1 (max ⌈y₀⌉₊ ⌈y₁⌉₊)` (where `Nat.ceil` clamps nonpositive values to `0`, and
`r_l^* = 0` for every `l > N`) (eq. (22), Section 8.4, paper p. 25). -/
noncomputable def rstarList (E_star H g y₀ y₁ : ℝ) : List ℝ :=
  (List.range (max 1 (max (Nat.ceil y₀) (Nat.ceil y₁)))).map fun idx =>
    rstarEntry E_star H g y₀ y₁ (idx + 1)

/-- Rival bottom-layer count `y₀ = n₀ - Δ₀(t)` for a moving-threshold triple `tr`,
profile `d`, and tested selection probability `t` (Section 8.4, paper p. 25). -/
noncomputable def layerRivalY0 {ι : Type*} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ)
    (t : ℝ) : ℝ :=
  rstarY0 (layerLowerH tr d) (layerN0 tr d) t

/-- Rival middle-layer count `y₁ = n₁ - Δ₁(t)` for a moving-threshold triple `tr`,
profile `d`, and tested selection probability `t` (Section 8.4, paper p. 25). -/
noncomputable def layerRivalY1 {ι : Type*} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ)
    (t : ℝ) : ℝ :=
  rstarY1 (layerLowerH tr d) (layerH tr d) (layerN1 tr d) t

/-- Rival excess `E_* = V - (t - H)_+` for a moving-threshold triple `tr`,
profile `d`, and tested selection probability `t` (Section 8.4, paper p. 25). -/
noncomputable def layerRivalExcess {ι : Type*} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ)
    (t : ℝ) : ℝ :=
  rstarExcess (layerH tr d) (layerV tr d) t

/-- The `l`-th entry `r_l^*` (`l ≥ 1`, and `0` at `l = 0`) of the worst-case rival list `r^*`
for a moving-threshold triple `tr`, profile `d`, and tested selection probability `t`
(eq. (22), Section 8.4, paper p. 25). -/
noncomputable def layerRStarEntry {ι : Type*} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ)
    (t : ℝ) (l : ℕ) : ℝ :=
  rstarEntry (layerRivalExcess tr d t) (layerH tr d) tr.g
    (layerRivalY0 tr d t) (layerRivalY1 tr d t) l

/-- The worst-case rival list `r^*` as a finite list `[r_1^*, ..., r_N^*]` for a
moving-threshold triple `tr`, profile `d`, and tested selection probability `t`
(eq. (22), Section 8.4, paper p. 25). -/
noncomputable def layerRStarList {ι : Type*} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ)
    (t : ℝ) : List ℝ :=
  rstarList (layerRivalExcess tr d t) (layerH tr d) tr.g
    (layerRivalY0 tr d t) (layerRivalY1 tr d t)

end UL
