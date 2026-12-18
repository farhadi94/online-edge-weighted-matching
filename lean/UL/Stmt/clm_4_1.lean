import Mathlib
import UL.Def.def_4_1
set_option autoImplicit false

namespace UL

/-- Section 4.1 (Control properties) (paper p.13). Exactly the paper's statement, as a Prop. -/
def S_clm_4_1 : Prop :=
  ∀ (t x η : ℝ),
    0 < t →
    t ≤ 1 →
    0 ≤ x →
    x + t ≤ 1 →
    ValidSmoothingParam t η →
    (∀ Z : ℝ → ℝ, IsControl t x Z →
      ∀ r ∈ Set.Icc (0 : ℝ) 1, t * r ≤ Z r ∧ Z r ≤ min t ((x + t) * r)) ∧
    (∀ {ι : Type*} (s : Finset ι) (w : ι → ℝ) (Z : ι → ℝ → ℝ),
      (∀ i ∈ s, 0 ≤ w i) →
      ∑ i ∈ s, w i = 1 →
      (∀ i ∈ s, IsControl t x (Z i)) →
      IsControl t x (fun r => ∑ i ∈ s, w i * Z i r)) ∧
    (η * t ≤ x →
      (0 < η → ∀ v ∈ Set.Icc (0 : ℝ) 1, t * v ≤ x * v / η) ∧
      smoothedControl t x η = basicControl t x) ∧
    (x ≤ η * t →
      ∀ α ∈ Set.Icc (0 : ℝ) 1, x = α * (η * t) →
        ∀ r : ℝ,
          smoothedControl t x η r =
            (1 - α) * basicControl t 0 r + α * basicControl t (η * t) r) ∧
    IsControl t x (smoothedControl t x η) ∧
    (∀ r ∈ meshPoints,
      ConcaveOn ℝ (Set.Icc (0 : ℝ) (1 - t)) (fun x' => smoothedControl t x' η r)) ∧
    (∀ r ∈ meshPoints,
      ConcaveOn ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 < p.2 ∧ p.1 + p.2 ≤ 1 ∧ ValidSmoothingParam p.2 η}
        (fun p => smoothedControl p.2 p.1 η r))

end UL
