import Mathlib
set_option autoImplicit false

namespace UL

/-- (T4) (paper p.7). Exactly the paper's statement, as a Prop. -/
def S_cit_t4 : Prop :=
  ∀ {m n : ℕ} (X : Set (EuclideanSpace ℝ (Fin m))) (Y : Set (EuclideanSpace ℝ (Fin n)))
    (P : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ),
    X.Nonempty → IsCompact X → Convex ℝ X →
    Y.Nonempty → IsCompact Y → Convex ℝ Y →
    ContinuousOn (fun p => P p.1 p.2) (X ×ˢ Y) →
    (∀ ζ ∈ Y, ConcaveOn ℝ X (fun ξ => P ξ ζ)) →
    (∀ ξ ∈ X, ConvexOn ℝ Y (fun ζ => P ξ ζ)) →
    sSup ((fun ξ => sInf ((fun ζ => P ξ ζ) '' Y)) '' X) =
      sInf ((fun ζ => sSup ((fun ξ => P ξ ζ) '' X)) '' Y)

end UL
