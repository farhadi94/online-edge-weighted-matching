import Mathlib
import UL.Def.def_2_problem
import UL.Def.alg_1
import UL.Def.def_6_1
set_option autoImplicit false

namespace UL

/-- Lemma 6.3 (paper p.18). Exactly the paper's statement, as a Prop. -/
def S_lem_6_3 : Prop :=
  ∀ (n : ℕ) (history : List (Arrival n × SelectionAction n)) (a : Arrival n),
    ∃ (K : ℕ) (ξ : Fin K → SelectionAction n) (lam : Fin K → ℝ),
      (∀ k : Fin K, 0 ≤ lam k) ∧
      (∑ k : Fin K, lam k = 1) ∧
      ∀ (p s : Fin n → ℝ), (p, s) ∈ rowGameDomain n →
        0 ≤ ∑ k : Fin K, lam k * rowGamePayoff history a (ξ k) p s

end UL
