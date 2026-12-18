import Mathlib
import UL.Def.def_2_problem
set_option autoImplicit false

namespace UL

/-- Theorem 1.1 (paper p.3). Exactly the paper's statement, as a Prop. -/
def S_thm_1_1 : Prop :=
  ∀ n : ℕ, ∃ alg : RandomizedOnlineAlgorithm n, IsCompetitive alg 0.6

end UL
