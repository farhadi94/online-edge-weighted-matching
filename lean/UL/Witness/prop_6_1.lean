import Mathlib
import UL.Stmt.prop_6_1
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_prop_6_1`. -/
theorem W_prop_6_1 :
    ∃ n : ℕ, ∃ p : Option (Fin n) → ℝ, p ∈ stdSimplex ℝ (Option (Fin n)) :=
  ⟨1, fun _ => 1 / 2, ⟨fun _ => by norm_num, by simp⟩⟩

end UL
