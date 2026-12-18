import Mathlib
import UL.Stmt.clm_transition_cover
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_clm_transition_cover`. -/
theorem W_clm_transition_cover.{u_1} :
    ∃ ι : Type u_1, ∃ _ : Fintype ι, ∃ d : ι → ℝ,
      (d ∈ stdSimplex ℝ ι) ∧
      (∀ (j : ι), d j ≤ UL.sec7M) ∧
      (145 / 1000 ≤ UL.totalExcess d (9 / 100)) ∧
      (UL.psi d (9 / 100) ≤ 28 / 100) := by
  let d0 : Option (Fin 40) → ℝ := fun
    | none => (1 / 4 : ℝ)
    | some _ => (3 / 160 : ℝ)
  refine ⟨ULift.{u_1} (Option (Fin 40)), inferInstance, fun x => d0 x.down, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun x => ?_, ?_⟩
    · rcases x with ⟨_ | _⟩ <;> dsimp [d0] <;> norm_num
    · rw [Fintype.sum_equiv Equiv.ulift (fun x : ULift.{u_1} (Option (Fin 40)) => d0 x.down) d0
        (fun _ => rfl), Fintype.sum_option]
      simp only [d0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
  · intro j
    unfold sec7M sec7MQ
    rcases j with ⟨_ | _⟩ <;> dsimp [d0] <;> norm_num
  · unfold totalExcess
    rw [Fintype.sum_equiv Equiv.ulift
      (fun x : ULift.{u_1} (Option (Fin 40)) => max (d0 x.down - (9 / 100 : ℝ)) 0)
      (fun x : Option (Fin 40) => max (d0 x - (9 / 100 : ℝ)) 0) (fun _ => rfl),
      Fintype.sum_option]
    simp only [d0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · unfold psi totalExcess
    rw [Fintype.sum_equiv Equiv.ulift
      (fun x : ULift.{u_1} (Option (Fin 40)) => max (d0 x.down - (9 / 100 : ℝ)) 0)
      (fun x : Option (Fin 40) => max (d0 x - (9 / 100 : ℝ)) 0) (fun _ => rfl),
      Fintype.sum_option]
    rw [Fintype.sum_equiv Equiv.ulift
      (fun x : ULift.{u_1} (Option (Fin 40)) =>
        max (d0 x.down - (23 / 100 : ℝ) * (9 / 100 : ℝ)) 0)
      (fun x : Option (Fin 40) =>
        max (d0 x - (23 / 100 : ℝ) * (9 / 100 : ℝ)) 0) (fun _ => rfl),
      Fintype.sum_option]
    simp only [d0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

end UL
