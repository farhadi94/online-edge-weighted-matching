import Mathlib
import UL.Def.def_sec7_constants
set_option autoImplicit false

/-! Price curve (Section 8.1) (paper p.23). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

/-- Admissibility condition for Section 8.1 price-curve parameters indexed by `κ`:
nonnegative coefficients `α k ≥ 0` and nonnegative thresholds `c k ≥ 0`
(Section 8.1, p. 23). -/
def ValidPriceCurve {κ : Type*} (α c : κ → ℝ) : Prop :=
  (∀ k, 0 ≤ α k) ∧ (∀ k, 0 ≤ c k)

/-- The price curve `B(t) = max { δ * t, t + ∑ k, α k * ((t - c k)₊ - l k * t) }`
for coefficients `α`, thresholds `c`, and offsets `l` indexed by a finite type `κ`,
where `δ = sec7Delta` (`0.49`) is the lower benchmark ratio from Section 7.1
(Section 8.1, p. 23). In Section 8, upper offers on a profile `d` take the form `B (d i)`. -/
noncomputable def priceCurve {κ : Type*} [Fintype κ]
    (α c l : κ → ℝ) (t : ℝ) : ℝ :=
  max (sec7Delta * t) (t + ∑ k : κ, α k * (max (t - c k) 0 - l k * t))

end UL
