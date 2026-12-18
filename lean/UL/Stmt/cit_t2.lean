import Mathlib
import UL.Def.def_t2_majorization
set_option autoImplicit false

namespace UL

/-- (T2) (paper p.7). Exactly the paper's statement, as a Prop. -/
def S_cit_t2 : Prop :=
  ∀ {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ),
    (∀ i, 0 ≤ a i) →
    (∀ j, 0 ≤ b j) →
    (∑ i, a i = ∑ j, b j) →
    (Majorizes b a ↔
      let k := max m n
      padZeros k a ∈
        convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin k) => padZeros k b ∘ σ))

end UL
