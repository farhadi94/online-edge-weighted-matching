import Mathlib
set_option autoImplicit false

namespace UL

/-- Lower benchmark ratio `δ = 0.49` from Section 7.1. -/
noncomputable def deltaConst : ℝ := 49 / 100

/-- Upper selection probability cap `M = 0.66` from Section 7.1. -/
noncomputable def capM : ℝ := 66 / 100

/-- Bridge ratio `κ(t)` for `t ∈ (0, M]` from the Section 7.1 table. -/
noncomputable def bridgeRatio (t : ℝ) : ℝ :=
  if t ≤ 2 / 100 then 630 / 1000
  else if t ≤ 5 / 100 then 670 / 1000
  else if t ≤ 8 / 100 then 700 / 1000
  else if t ≤ 11 / 100 then 735 / 1000
  else if t ≤ 15 / 100 then 755 / 1000
  else if t ≤ 20 / 100 then 770 / 1000
  else if t ≤ 245 / 1000 then 790 / 1000
  else 800 / 1000

/-- Smoothing parameter `η(t)` for `t ∈ (0, M]` from the Section 7.1 table. -/
noncomputable def smoothingEta (t : ℝ) : ℝ :=
  if t ≤ 2 / 100 then 60 / 100
  else if t ≤ 5 / 100 then 45 / 100
  else if t ≤ 8 / 100 then 30 / 100
  else 0

/-- Breakpoints `{0.02, 0.05, 0.08}` of the smoothing rule `η` from Section 7.1. -/
def smoothingBreakpoints : Set ℝ :=
  {2 / 100, 5 / 100, 8 / 100}

/-- A segment `[t₀, t₁]` respects the breakpoints of the smoothing rule if no breakpoint in
`{0.02, 0.05, 0.08}` lies in the open interval `(t₀, t₁)`. -/
def respectsSmoothingBreakpoints (t₀ t₁ : ℝ) : Prop :=
  ∀ e ∈ smoothingBreakpoints, e ≤ t₀ ∨ t₁ ≤ e

/-- Fixed-box price curve `B(t)` of eq. (16) from Section 8.2. -/
noncomputable def fixedBoxPrice (h H_minus l m α β t : ℝ) : ℝ :=
  max (deltaConst * t)
    (t + α * (max (t - h) 0 - l * t) + β * (max (t - H_minus) 0 - m * t))

/-- Rounding `x` up to a multiple of `10⁻¹²`. -/
noncomputable def roundUp12 (x : ℝ) : ℝ :=
  ((Int.ceil ((10 : ℝ) ^ 12 * x) : ℤ) : ℝ) / (10 : ℝ) ^ 12

/-- Chord (affine interpolant) between `(t₀, y₀)` and `(t₁, y₁)` evaluated at `t`. -/
noncomputable def chordValue (t₀ t₁ y₀ y₁ t : ℝ) : ℝ :=
  ((t₁ - t) / (t₁ - t₀)) * y₀ + ((t - t₀) / (t₁ - t₀)) * y₁

/-- Marked local test value `T_B(b, s)` (`σ = 1`, `γ = 0.6`) of Definition 5.4 for fixed
control, exposure state `(q, X)`, laws of `v`, and new rival `B`, where
`gain = 𝔼[Z(1 - v)]`, `oldPot = max_A 𝔼[F_A(v)] - a_q X`, and
`newPot = 𝔼[P_1 G_B(v)] - a_{q'} X'` do not depend on `(b, s)`. -/
noncomputable def markedTestValue (gain oldPot newPot b s : ℝ) : ℝ :=
  (gain - (6 / 10 : ℝ) * b) + (b + s) * oldPot - s * newPot

/-- Claim A.1.2 (paper p.34). Exactly the paper's statement, as a Prop. -/
def S_clm_a1_chord_price : Prop :=
  ∀ (h H_minus H l m U V α β : ℝ),
    0 ≤ h → h ≤ H_minus → H_minus ≤ H →
    0 ≤ l → 0 ≤ m → 0 ≤ U → 0 ≤ V → 0 ≤ α → 0 ≤ β →
    let B : ℝ → ℝ := fixedBoxPrice h H_minus l m α β
    ConvexOn ℝ Set.univ B ∧
    (∀ t₀ t₁ : ℝ, 0 ≤ t₀ → t₀ < t₁ → t₁ ≤ capM →
      let p₀ : ℝ := roundUp12 (B t₀)
      let p₁ : ℝ := roundUp12 (B t₁)
      let b : ℝ → ℝ := chordValue t₀ t₁ p₀ p₁
      (B t₀ ≤ p₀ ∧ B t₁ ≤ p₁) ∧
      (∀ t ∈ Set.Icc t₀ t₁, B t ≤ b t) ∧
      (respectsSmoothingBreakpoints t₀ t₁ →
        (∀ t ∈ Set.Ioc t₀ t₁, smoothingEta t = smoothingEta t₁) ∧
        (∀ t ∈ Set.Icc t₀ t₁, 0 < t →
          B t₀ ≤ t₀ / capM → B t₁ ≤ t₁ / capM →
          bridgeRatio t * t < B t →
          ∀ {ι : Type*} (gain oldPot newPot : ι → ℝ),
            (∀ k : ι, 0 ≤ markedTestValue (gain k) (oldPot k) (newPot k)
              (bridgeRatio t * t) (1 - bridgeRatio t * t)) →
            (∀ k : ι, 0 ≤ markedTestValue (gain k) (oldPot k) (newPot k)
              (b t) (1 - b t)) →
            ∀ b' ∈ Set.Icc (bridgeRatio t * t) (B t),
              ∀ k : ι, 0 ≤ markedTestValue (gain k) (oldPot k) (newPot k) b' (1 - b'))))

end UL
