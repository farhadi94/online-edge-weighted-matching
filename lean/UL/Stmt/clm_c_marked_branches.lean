import Mathlib
import UL.Def.def_c_int_widths
import UL.Def.def_4_1
set_option autoImplicit false

namespace UL

/-- Claim C.8 (paper p.40). Exactly the paper's statement, as a Prop. -/
def S_clm_c_marked_branches : Prop :=
  ∀ (K : ℕ) (x t η : ℝ) (j : ℕ)
    (hK : 0 < K)
    (hx0 : 0 ≤ x) (ht0 : 0 ≤ t) (hxt : x + t ≤ 1)
    (hx_grid : ∃ n : ℤ, x = (n : ℝ) / ((encE * K : ℕ) : ℝ))
    (ht_grid : ∃ n : ℤ, t = (n : ℝ) / ((encE * K : ℕ) : ℝ))
    (hη0 : 0 ≤ η)
    (hη_div : 0 < η → ∃ qη : ℕ, 0 < qη ∧ (qη : ℝ) * η = 9)
    (hj : j ≤ meshN),
    let S : ℕ := encE * K
    let xHat : ℝ := (S : ℝ) * x
    let tHat : ℝ := (S : ℝ) * t
    let v : ℝ := meshPoint j
    let Z : ℝ := smoothedControl t x η (1 - v)
    let A : ℝ :=
      if η = 0 then min (tHat * (j : ℝ)) (xHat * ((meshN : ℝ) - (j : ℝ)))
      else min (tHat * (j : ℝ)) (min (xHat * ((meshN : ℝ) - (j : ℝ))) (xHat * (j : ℝ) / η))
    (∃ A9 : ℤ, 9 * A = (A9 : ℝ)) ∧
    Z = (tHat * ((meshN : ℝ) - (j : ℝ)) + A) / ((meshN : ℝ) * (S : ℝ)) ∧
    (∃ m₁ m₀ r₁ r₀ : ℕ,
      (m₁ : ℝ) = 9 * xHat ∧
      (m₀ : ℝ) = 9 * ((S : ℝ) - xHat) ∧
      (r₁ : ℝ) = 9 * (xHat * (j : ℝ) + A) ∧
      (r₀ : ℝ) = 9 * (((S : ℝ) - xHat) * (j : ℝ) + tHat * ((meshN : ℝ) - (j : ℝ))) ∧
      r₁ ≤ m₁ * meshN ∧
      r₀ ≤ m₀ * meshN ∧
      x = (m₁ : ℝ) / (9 * (S : ℝ)) ∧
      1 - x = (m₀ : ℝ) / (9 * (S : ℝ)) ∧
      (0 < x →
        let v₁ : ℝ := 1 - ((x + t) * (1 - v) - Z) / x
        v₁ = (r₁ : ℝ) / ((meshN : ℝ) * (m₁ : ℝ)) ∧ v₁ ∈ Set.Icc (0 : ℝ) 1) ∧
      (x < 1 →
        let v₀ : ℝ := 1 - ((1 - (x + t)) * (1 - v)) / (1 - x)
        v₀ = (r₀ : ℝ) / ((meshN : ℝ) * (m₀ : ℝ)) ∧ v₀ ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ (G : ℝ → ℝ), IsPiecewiseLinearOnMesh G →
        (∀ r : ℕ, ((0 : ℝ) / (9 * (S : ℝ))) * G ((r : ℝ) / ((meshN : ℝ) * (0 : ℝ))) = 0) ∧
        (∀ (m r i k : ℕ), 0 < m → r ≤ m * meshN → r = m * i + k → k < m →
          (9 * (S : ℝ)) * (((m : ℝ) / (9 * (S : ℝ))) * G ((r : ℝ) / ((meshN : ℝ) * (m : ℝ)))) =
            ((m : ℝ) - (k : ℝ)) * G (meshPoint i) + (k : ℝ) * G (meshPoint (i + 1))) ∧
        ((if 0 < x then x * G (1 - ((x + t) * (1 - v) - Z) / x) else 0) +
          (if x < 1 then (1 - x) * G (1 - ((1 - (x + t)) * (1 - v)) / (1 - x)) else 0) =
          ((if m₁ = 0 then 0
            else ((m₁ : ℝ) - ((r₁ % m₁ : ℕ) : ℝ)) * G (meshPoint (r₁ / m₁)) +
              ((r₁ % m₁ : ℕ) : ℝ) * G (meshPoint (r₁ / m₁ + 1))) +
           (if m₀ = 0 then 0
            else ((m₀ : ℝ) - ((r₀ % m₀ : ℕ) : ℝ)) * G (meshPoint (r₀ / m₀)) +
              ((r₀ % m₀ : ℕ) : ℝ) * G (meshPoint (r₀ / m₀ + 1)))) / (9 * (S : ℝ)))))

end UL
