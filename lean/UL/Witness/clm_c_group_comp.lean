import Mathlib
import UL.Stmt.clm_c_group_comp
set_option autoImplicit false

namespace UL

theorem W_clm_c_group_comp.{u_1} :
    ∃ ι : Type u_1, ∃ _ : Fintype ι, ∃ _ : DecidableEq ι,
      ∃ m : ι → ℕ, ∃ k : ι → ℕ, ∀ l : ι, k l ≤ m l := by
  refine ⟨ULift.{u_1} (Fin 2), inferInstance, inferInstance,
    fun l => if l.down = 0 then 2 else 3,
    fun l => if l.down = 0 then 1 else 2, ?_⟩
  intro l
  dsimp only
  split_ifs <;> omega

end UL
