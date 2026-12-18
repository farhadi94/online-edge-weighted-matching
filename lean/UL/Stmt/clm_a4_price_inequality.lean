import Mathlib
set_option autoImplicit false

namespace UL

namespace ClmA4PriceInequality

/-- Rounded threshold `H_m(t)` in case `c ∈ {0, 1, 2, 3}` for pair `(m₀, m₁)` (Section 8.4, p. 26). -/
noncomputable def thresholdH (g ν wbar : ℝ) (c : Fin 4) (m₀ m₁ t : ℝ) : ℝ :=
  let Dstar := 1 + ν - wbar
  let u := (1 + ν) * g * m₀ + (1 - g) * m₁
  if c = 0 then (Dstar - (1 + ν) * t) / u
  else if c = 1 then (Dstar - t) / (u + ν * g)
  else if c = 2 then Dstar / (u + 1 + ν * g)
  else (1 - t) / (g * m₀ + (1 - g) * m₁)

/-- First hinge `J_{m0}(t) = 1[case ≥ 1] (t - g H_m(t))` (Section 8.4, p. 26). -/
noncomputable def hinge0 (g ν wbar : ℝ) (c : Fin 4) (m₀ m₁ t : ℝ) : ℝ :=
  if (1 : ℕ) ≤ c.val then t - g * thresholdH g ν wbar c m₀ m₁ t else 0

/-- Second hinge `J_{m1}(t) = 1[case ≥ 2] (t - H_m(t))` (Section 8.4, p. 26). -/
noncomputable def hinge1 (g ν wbar : ℝ) (c : Fin 4) (m₀ m₁ t : ℝ) : ℝ :=
  if (2 : ℕ) ≤ c.val then t - thresholdH g ν wbar c m₀ m₁ t else 0

/-- First excess `U_m(t) = 1 - g H_m(t) m₀ - t + J_{m0}(t)` (Section 8.4, p. 26). -/
noncomputable def excessU (g ν wbar : ℝ) (c : Fin 4) (m₀ m₁ t : ℝ) : ℝ :=
  1 - g * thresholdH g ν wbar c m₀ m₁ t * m₀ - t + hinge0 g ν wbar c m₀ m₁ t

/-- Second excess `V_m(t) = wbar - ν U_m(t)` (Section 8.4, p. 26). -/
noncomputable def excessV (g ν wbar : ℝ) (c : Fin 4) (m₀ m₁ t : ℝ) : ℝ :=
  wbar - ν * excessU g ν wbar c m₀ m₁ t

/-- Threshold-excess pair `z_m(t) = (H_m(t), U_m(t))` (Section 8.4, p. 26). -/
noncomputable def zVec (g ν wbar : ℝ) (c : Fin 4) (m₀ m₁ t : ℝ) : ℝ × ℝ :=
  (thresholdH g ν wbar c m₀ m₁ t, excessU g ν wbar c m₀ m₁ t)

/-- Decoupled excess-demand vector `(J_{m0}(t_HE) - t_exp U_m(t_HE), J_{m1}(t_HE) - t_exp V_m(t_HE))`
using endpoint `t_exp` for the explicit `t` factor and `t_HE` for hinges and excesses (Appendix A.4, p. 36). -/
noncomputable def dCross (g ν wbar : ℝ) (c : Fin 4) (m₀ m₁ tExp tHE : ℝ) : ℝ × ℝ :=
  (hinge0 g ν wbar c m₀ m₁ tHE - tExp * excessU g ν wbar c m₀ m₁ tHE,
   hinge1 g ν wbar c m₀ m₁ tHE - tExp * excessV g ν wbar c m₀ m₁ tHE)

/-- Euclidean inner product on `ℝ × ℝ`. -/
def dot (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2 * v.2

/-- Segment endpoint selector: `0 ↦ t₀`, `1 ↦ t₁`. -/
def endpt (t₀ t₁ : ℝ) (idx : Fin 2) : ℝ :=
  if idx = 0 then t₀ else t₁

/-- Bernstein coefficient `C_{k'}` (before integer scaling) obtained by summing over endpoint
index triples `(a, b, j) ∈ {0, 1}³` with `a + b + j = k'` (Appendix A.4, p. 36). -/
noncomputable def bernsteinCoeff (g ν wbar : ℝ) (c : Fin 4) (i₀ i₁ k₀ k₁ t₀ t₁ : ℝ)
    (L : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) (pᵢ pₖ : ℝ →ᵃ[ℝ] ℝ) (k' : Fin 4) : ℝ :=
  ∑ a : Fin 2, ∑ b : Fin 2, ∑ j : Fin 2,
    if (a : ℕ) + (b : ℕ) + (j : ℕ) = (k' : ℕ) then
      let tₐ := endpt t₀ t₁ a
      let tb := endpt t₀ t₁ b
      let tj := endpt t₀ t₁ j
      pᵢ tₐ + pₖ tₐ - 2 * tₐ -
        dot (L (zVec g ν wbar c i₀ i₁ tb)) (dCross g ν wbar c k₀ k₁ tₐ tj) -
        dot (L (zVec g ν wbar c k₀ k₁ tb)) (dCross g ν wbar c i₀ i₁ tₐ tj)
    else 0

end ClmA4PriceInequality

/-- Claim A.4.4 (paper p.36). Exactly the paper's statement, as a Prop. -/
def S_clm_a4_price_inequality : Prop :=
  ∀ (g ν wbar : ℝ) (c : Fin 4) (i₀ i₁ k₀ k₁ t₀ t₁ : ℝ)
    (L : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) (pᵢ pₖ : ℝ →ᵃ[ℝ] ℝ),
    0 < g → g < 1 → 0 ≤ ν → ν < wbar → wbar < 1 + ν →
    1 ≤ i₀ → 0 ≤ i₁ → 1 ≤ k₀ → 0 ≤ k₁ →
    0 ≤ t₀ → t₀ < t₁ →
    (t₀ = 0 → c = 0 ∧ pᵢ 0 = 0 ∧ pₖ 0 = 0) →
    let zᵢ := ClmA4PriceInequality.zVec g ν wbar c i₀ i₁
    let zₖ := ClmA4PriceInequality.zVec g ν wbar c k₀ k₁
    let Dᵢ := fun t => ClmA4PriceInequality.dCross g ν wbar c i₀ i₁ t t
    let Dₖ := fun t => ClmA4PriceInequality.dCross g ν wbar c k₀ k₁ t t
    let slack := fun t =>
      pᵢ t + pₖ t -
        (2 * t + ClmA4PriceInequality.dot (L (zᵢ t)) (Dₖ t) +
          ClmA4PriceInequality.dot (L (zₖ t)) (Dᵢ t))
    let C := ClmA4PriceInequality.bernsteinCoeff g ν wbar c i₀ i₁ k₀ k₁ t₀ t₁ L pᵢ pₖ
    (∃ P : Polynomial ℝ, P.natDegree ≤ 3 ∧ ∀ t : ℝ, slack t = P.eval t) ∧
    (∀ lam ∈ Set.Icc (0 : ℝ) 1,
      slack ((1 - lam) * t₀ + lam * t₁) =
        ∑ k' : Fin 4, C k' * lam ^ (k' : ℕ) * (1 - lam) ^ (3 - (k' : ℕ))) ∧
    (t₀ = 0 → C 0 = 0) ∧
    (((0 < t₀ → (6 : ℝ) / 10 ^ 6 * t₁ ≤ C 0) ∧
      (∀ k' : Fin 4, k' ≠ 0 → (6 : ℝ) / 10 ^ 6 * t₁ ≤ C k')) →
      ∀ t ∈ Set.Icc t₀ t₁,
        2 * t + ClmA4PriceInequality.dot (L (zᵢ t)) (Dₖ t) +
          ClmA4PriceInequality.dot (L (zₖ t)) (Dᵢ t) ≤
            pᵢ t + pₖ t - (2 : ℝ) / 10 ^ 6 * t)

end UL
