import UL.Stmt.clm_rounded_count_properties
set_option autoImplicit false

namespace UL

theorem W_clm_rounded_count_properties.{u_1} :
    ∃ ι : Type u_1, ∃ _ : Fintype ι, ∃ _ : DecidableEq ι,
      ∃ d : ι → ℝ, ∃ i : ι, ∃ g : ℝ, ∃ ν : ℝ, ∃ wbar : ℝ, ∃ H : ℝ,
      ∃ c : RoundedCase, ∃ m : ℕ, ∃ ϑ : ℝ,
        (∀ j : ι, 0 ≤ d j) ∧
        (∑ j, d j = 1) ∧
        (∀ j : ι, d j ≤ 66 / 100) ∧
        (0 < d i) ∧
        (0 < g) ∧
        (g < 1) ∧
        (0 ≤ ν) ∧
        (ν < wbar) ∧
        (0 < H) ∧
        (∑ j, max (d j - H) 0 + ν * ∑ j, max (d j - g * H) 0 = wbar) ∧
        (g * H < 34 / 100) ∧
        roundedCaseCond g H
          ((∑ j, max (d j - g * H) 0 - ∑ j, max (d j - H) 0) / ((1 - g) * H))
          (d i) (∀ j, j ≠ i → d j ≤ H) c ∧
        (0 ≤ ϑ) ∧
        (ϑ < 1) := by
  let f : Fin 3 → ℝ := fun j =>
    match j with
    | 0 => 1 / 2
    | 1 => 1 / 4
    | 2 => 1 / 4
  let d : ULift.{u_1, 0} (Fin 3) → ℝ := fun x => f x.down
  refine ⟨ULift.{u_1, 0} (Fin 3), inferInstance, inferInstance, d, ULift.up 0,
    1 / 4, 0, 1 / 4, 1 / 4, .case2, 0, 0, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨j⟩
    fin_cases j <;> norm_num [d, f]
  · rw [Fintype.sum_equiv Equiv.ulift d f (fun _ => rfl), Fin.sum_univ_three]
    norm_num [f]
  · rintro ⟨j⟩
    fin_cases j <;> norm_num [d, f]
  · norm_num [d, f]
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · rw [Fintype.sum_equiv Equiv.ulift (fun j => max (d j - 1 / 4) 0)
      (fun j => max (f j - 1 / 4) 0) (fun _ => rfl), Fin.sum_univ_three]
    norm_num [f]
  · norm_num
  · dsimp only [roundedCaseCond]
    rw [Fintype.sum_equiv Equiv.ulift (fun j => max (d j - 1 / 4 * (1 / 4)) 0)
        (fun j => max (f j - 1 / 4 * (1 / 4)) 0) (fun _ => rfl),
      Fintype.sum_equiv Equiv.ulift (fun j => max (d j - 1 / 4) 0)
        (fun j => max (f j - 1 / 4) 0) (fun _ => rfl),
      Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [d, f]
  · norm_num
  · norm_num

end UL
