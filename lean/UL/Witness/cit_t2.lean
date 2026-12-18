import UL.Stmt.cit_t2
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_cit_t2`. -/
theorem W_cit_t2 :
    ∃ m : ℕ, ∃ n : ℕ, ∃ a : Fin m → ℝ, ∃ b : Fin n → ℝ,
      (∀ i : Fin m, 0 ≤ a i) ∧ (∀ j : Fin n, 0 ≤ b j) ∧ (∑ i : Fin m, a i = ∑ j : Fin n, b j) :=
  ⟨2, 1, fun _ => 1 / 2, fun _ => 1,
    fun _ => by norm_num, fun _ => by norm_num, by norm_num⟩

end UL
