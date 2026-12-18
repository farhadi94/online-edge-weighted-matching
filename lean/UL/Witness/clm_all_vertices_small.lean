import UL.Stmt.clm_all_vertices_small
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_clm_all_vertices_small`. -/
theorem W_clm_all_vertices_small.{u_1} :
    ∃ V : Type u_1, ∃ _ : Fintype V, ∃ _ : DecidableEq V,
      ∃ d : V → ℝ,
        d ∈ stdSimplex ℝ V ∧ ∀ j : V, d j ≤ sec7M := by
  refine ⟨ULift.{u_1, 0} (Fin 2), inferInstance, inferInstance, fun _ => 1 / 2, ?_, ?_⟩
  · refine ⟨fun _ => by norm_num, ?_⟩
    rw [Fintype.sum_equiv Equiv.ulift (fun _ : ULift (Fin 2) => (1 / 2 : ℝ))
      (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ => rfl), Fin.sum_univ_two]
    norm_num
  · intro _
    unfold sec7M sec7MQ
    norm_num

end UL
