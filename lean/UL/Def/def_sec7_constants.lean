import Mathlib
import UL.Def.def_4_1
set_option autoImplicit false

/-! Section 7.1 constants (paper p.20). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

/-- Rational upper cap `M = 0.66` on selection probabilities (Section 7.1, p. 20). -/
def sec7MQ : ℚ := 66 / 100

/-- Upper cap `M = 0.66` on selection probabilities (Section 7.1, p. 20). -/
noncomputable def sec7M : ℝ := (sec7MQ : ℝ)

/-- Rational lower benchmark ratio `δ = 0.49` (Section 7.1, p. 20). -/
def sec7DeltaQ : ℚ := 49 / 100

/-- Lower benchmark ratio `δ = 0.49` (Section 7.1, p. 20). -/
noncomputable def sec7Delta : ℝ := (sec7DeltaQ : ℝ)

/-- One row of the Section 7.1 parameter table: range `(lo, hi]` of `t`, bridge ratio `κ`,
smoothing parameter `η`, and unmarked verification width `â`. -/
structure Sec7Band where
  lo : ℚ
  hi : ℚ
  kappa : ℚ
  eta : ℚ
  width : ℚ

/-- The eight parameter ranges of Section 7.1 (paper p. 20):
`(0, 0.02], (0.02, 0.05], (0.05, 0.08], (0.08, 0.11], (0.11, 0.15], (0.15, 0.20], (0.20, 0.245], (0.245, 0.66]`. -/
def sec7Table : Fin 8 → Sec7Band
  | 0 => ⟨0, 2 / 100, 630 / 1000, 60 / 100, 32 / 100⟩
  | 1 => ⟨2 / 100, 5 / 100, 670 / 1000, 45 / 100, 30 / 100⟩
  | 2 => ⟨5 / 100, 8 / 100, 700 / 1000, 30 / 100, 28 / 100⟩
  | 3 => ⟨8 / 100, 11 / 100, 735 / 1000, 0, 25 / 100⟩
  | 4 => ⟨11 / 100, 15 / 100, 755 / 1000, 0, 21 / 100⟩
  | 5 => ⟨15 / 100, 20 / 100, 770 / 1000, 0, 17 / 100⟩
  | 6 => ⟨20 / 100, 245 / 1000, 790 / 1000, 0, 12 / 100⟩
  | 7 => ⟨245 / 1000, 66 / 100, 800 / 1000, 0, 0⟩

/-- Index of the range in `sec7Table` containing `t ∈ (0, M]` (clamped to `0` for `t ≤ 0.02`
and `7` for `t > 0.245`). -/
noncomputable def sec7BandOf (t : ℝ) : Fin 8 :=
  if t ≤ (sec7Table 0).hi then 0
  else if t ≤ (sec7Table 1).hi then 1
  else if t ≤ (sec7Table 2).hi then 2
  else if t ≤ (sec7Table 3).hi then 3
  else if t ≤ (sec7Table 4).hi then 4
  else if t ≤ (sec7Table 5).hi then 5
  else if t ≤ (sec7Table 6).hi then 6
  else 7

/-- Half-open range `(lo, hi]` of band `j` in Section 7.1. -/
def sec7BandHalfOpen (j : Fin 8) (t : ℝ) : Prop :=
  ((sec7Table j).lo : ℝ) < t ∧ t ≤ ((sec7Table j).hi : ℝ)

/-- Closed range `[lo, hi]` of band `j` in Section 7.1 (both endpoints checked in Appendix B). -/
def sec7BandClosed (j : Fin 8) (t : ℝ) : Prop :=
  ((sec7Table j).lo : ℝ) ≤ t ∧ t ≤ ((sec7Table j).hi : ℝ)

/-- Tabulated bridge ratio `κ(t)` for `t ∈ (0, M]` (Section 7.1, p. 20). -/
noncomputable def sec7Kappa (t : ℝ) : ℝ :=
  ((sec7Table (sec7BandOf t)).kappa : ℝ)

/-- Tabulated smoothing parameter `η(t)` for `t ∈ (0, M]` (Section 7.1, p. 20). -/
noncomputable def sec7Eta (t : ℝ) : ℝ :=
  ((sec7Table (sec7BandOf t)).eta : ℝ)

/-- Tabulated unmarked-verification width `â(t)` for `t ∈ (0, M]` (Section 7.1, p. 20). -/
noncomputable def sec7Width (t : ℝ) : ℝ :=
  ((sec7Table (sec7BandOf t)).width : ℝ)

/-- Smoothed control `Z_{η(t)}` using the tabulated smoothing parameter `η(t)` of Section 7.1. -/
noncomputable def sec7Control (t x : ℝ) : ℝ → ℝ :=
  smoothedControl t x (sec7Eta t)

end UL
