import Mathlib
import UL.Stmt.lem_6_2
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_lem_6_2`. -/
theorem W_lem_6_2 :
    ∃ n : ℕ, ∃ history : List (Arrival n × SelectionAction n), ∃ a : Arrival n,
    ∃ p : Fin n → ℝ, ∃ s : Fin n → ℝ,
      (p, s) ∈ rowGameDomain n := by
  refine ⟨1, [], ⟨fun _ => 1, fun _ => zero_le_one⟩, fun _ => 1, fun _ => 0, ?_⟩
  refine ⟨fun _ => zero_le_one, fun _ => le_rfl, ?_, ?_⟩
  · simp
  · intro i
    norm_num

end UL
