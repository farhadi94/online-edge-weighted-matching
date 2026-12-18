import Mathlib
import UL.Stmt.cit_caratheodory
set_option autoImplicit false

namespace UL

theorem W_cit_caratheodory :
    ∃ n : ℕ, ∃ S : Set (Fin (n + 1) → ℝ), ∃ x : Fin (n + 1) → ℝ, (x ∈ (convexHull ℝ) S) :=
  ⟨0, {0}, 0, subset_convexHull ℝ {0} (Set.mem_singleton 0)⟩

end UL
