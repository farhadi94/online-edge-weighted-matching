import Mathlib
set_option autoImplicit false

namespace UL

/-- Carathéodory's theorem (paper p.19). Exactly the paper's statement, as a Prop. -/
def S_cit_caratheodory : Prop :=
  ∀ (n : ℕ) (S : Set (Fin (n + 1) → ℝ)) (x : Fin (n + 1) → ℝ),
    x ∈ convexHull ℝ S →
    ∃ (T : Finset (Fin (n + 1) → ℝ)) (w : (Fin (n + 1) → ℝ) → ℝ),
      (↑T : Set (Fin (n + 1) → ℝ)) ⊆ S ∧
      T.card ≤ n + 2 ∧
      AffineIndependent ℝ ((↑) : T → Fin (n + 1) → ℝ) ∧
      (∀ y ∈ T, 0 ≤ w y) ∧
      (∑ y ∈ T, w y = 1) ∧
      (∑ y ∈ T, w y • y = x)

end UL
