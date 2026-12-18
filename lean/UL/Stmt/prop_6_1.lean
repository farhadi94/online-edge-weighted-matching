import Mathlib
import UL.Def.alg_1
import UL.Def.def_5_2
import UL.Def.def_5_7
set_option autoImplicit false

namespace UL

/-- Proposition 6.1 (paper p.18). Exactly the paper's statement, as a Prop. -/
def S_prop_6_1 : Prop :=
  ∀ (n : ℕ) (p : Option (Fin n) → ℝ),
    p ∈ stdSimplex ℝ (Option (Fin n)) →
    ∃ act : SelectionAction n,
      ∀ i : Fin n,
        (act.d (some i) = 0 → p (some i) = 0) ∧
        (0 < act.d (some i) →
          ∀ s ∈ ({0, 1 - p (some i)} : Set ℝ), ∀ σ ∈ ({0, 1} : Set ℝ),
            meshTestPasses paperCostTable (some i) act.d (act.Z (some i))
              (p (some i)) s σ)

end UL
