import Mathlib
import UL.Def.def_2_problem
import UL.Def.alg_1
import UL.Def.def_6_1
set_option autoImplicit false

namespace UL

/-- Lemma 6.2 (paper p.18). Exactly the paper's statement, as a Prop. -/
def S_lem_6_2 : Prop :=
  ∀ (n : ℕ) (history : List (Arrival n × SelectionAction n)) (a : Arrival n)
    (p s : Fin n → ℝ), (p, s) ∈ rowGameDomain n →
      ∃ ξ : SelectionAction n, 0 ≤ rowGamePayoff history a ξ p s

end UL
