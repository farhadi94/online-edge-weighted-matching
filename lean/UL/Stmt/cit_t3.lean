import Mathlib
set_option autoImplicit false

namespace UL

/-- (T3) (paper p.7). Exactly the paper's statement, as a Prop. -/
def S_cit_t3 : Prop :=
  ∀ (k : ℕ) (K : Set (Fin k → ℝ)),
    K.Nonempty → IsCompact K → Convex ℝ K →
    ∀ (Γ : (Fin k → ℝ) → Set (Fin k → ℝ)),
      (∀ x ∈ K, (Γ x).Nonempty ∧ Convex ℝ (Γ x) ∧ Γ x ⊆ K) →
      IsClosed {p : K × K | (p.2 : Fin k → ℝ) ∈ Γ (p.1 : Fin k → ℝ)} →
      ∃ x ∈ K, x ∈ Γ x

end UL
