import UL.Stmt.clm_e3
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_clm_e3`. -/
theorem W_clm_e3.{u_1} :
    ∃ (V : Type u_1) (_ : Fintype V) (_ : DecidableEq V) (d : V → ℝ) (i : V),
      d ∈ stdSimplex ℝ V ∧ (∀ j : V, d j ≤ sec7M) ∧ 0 < d i := by
  refine ⟨ULift.{u_1, 0} (Fin 2), inferInstance, inferInstance,
    fun _ => (1 / 2 : ℝ), ULift.up 0, ?_⟩
  refine ⟨⟨fun _ => by norm_num, ?_⟩, ?_, by norm_num⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_ulift, Fintype.card_fin]
    norm_num
  · intro _
    norm_num [sec7M, sec7MQ]

end UL
