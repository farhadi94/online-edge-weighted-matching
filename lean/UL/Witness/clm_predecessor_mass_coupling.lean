import Mathlib
import UL.Stmt.clm_predecessor_mass_coupling
set_option autoImplicit false

namespace UL

theorem W_clm_predecessor_mass_coupling.{u_1, u_2} :
    ∃ K : Type u_1, ∃ V : Type u_2, ∃ _ : Fintype V, ∃ _ : DecidableEq V,
      ∃ _v₀ : V, ∃ m : ℕ, ∃ assign : Fin m → V, ∃ t : ℝ, ∃ r : K → Fin m → ℝ,
      ∃ _i : K, ∃ _k : K,
      Function.Injective assign ∧
      (∀ l : Fin m, assign l ≠ _v₀) ∧
      0 ≤ t ∧
      t ≤ 1 ∧
      (∀ (k : K) (l : Fin m), 0 ≤ r k l) ∧
      (∀ k : K, ∑ l : Fin m, r k l = 1 - t) := by
  refine ⟨ULift.{u_1} Bool, ULift.{u_2} (Fin 3), inferInstance, inferInstance,
    ULift.up 0, 2, fun l => ULift.up l.succ, (1 : ℝ) / 2,
    fun b l => if b.down then (if l = 0 then (1 : ℝ) / 2 else 0) else (1 : ℝ) / 4,
    ULift.up true, ULift.up false, ?_, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · intro a b hab
    have h := ULift.up.inj hab
    exact Fin.succ_injective _ h
  · intro l h
    have h' := ULift.up.inj h
    exact Fin.succ_ne_zero l h'
  · intro b l
    dsimp only
    split_ifs <;> norm_num
  · intro b
    rcases b with ⟨_ | _⟩ <;> simp [Fin.sum_univ_two] <;> norm_num

end UL
