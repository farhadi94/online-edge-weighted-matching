import Mathlib
import UL.Stmt.lem_5_1
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_lem_5_1`. -/
theorem W_lem_5_1 :
    ∃ n : ℕ, ∃ history : List (Arrival n × SelectionAction n),
      ∃ i : Option (Fin n), ∃ w : ℝ, 0 < w :=
  ⟨0, [], none, 1, by norm_num⟩

end UL
