import UL.Stmt.clm_dominant_vertex
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_clm_dominant_vertex`. -/
theorem W_clm_dominant_vertex.{u_1} :
    ∃ (V : Type u_1) (_ : Fintype V) (_ : DecidableEq V) (d : V → ℝ) (i : V),
      d ∈ stdSimplex ℝ V ∧ sec7M ≤ d i := by
  refine ⟨ULift.{u_1, 0} (Fin 2), inferInstance, inferInstance,
    fun x => if x.down = 0 then 7 / 10 else 3 / 10, ULift.up 0, ?_, ?_⟩
  · refine ⟨fun x => by dsimp only; split_ifs <;> norm_num, ?_⟩
    refine (Fintype.sum_equiv Equiv.ulift
      (fun x : ULift.{u_1, 0} (Fin 2) => if x.down = 0 then (7 / 10 : ℝ) else 3 / 10)
      (fun x : Fin 2 => if x = 0 then (7 / 10 : ℝ) else 3 / 10)
      (fun _ => rfl)).trans ?_
    rw [Fin.sum_univ_two]
    change (if (0 : Fin 2) = 0 then (7 / 10 : ℝ) else 3 / 10) +
      (if (1 : Fin 2) = 0 then (7 / 10 : ℝ) else 3 / 10) = 1
    rw [if_pos (rfl : (0 : Fin 2) = 0), if_neg (by decide : (1 : Fin 2) ≠ 0)]
    norm_num
  · unfold sec7M sec7MQ
    norm_num

end UL
