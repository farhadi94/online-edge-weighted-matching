import UL.Stmt.lem_7_2
set_option autoImplicit false

namespace UL

theorem W_lem_7_2.{u_1} :
    ∃ (ι : Type u_1) (_ : Fintype ι) (δ M : ℝ)
      (u : (ι → ℝ) → ι → ℝ) (p : ι → ℝ),
      Nonempty ι ∧
      0 ≤ δ ∧
      δ ≤ 1 ∧
      0 < M ∧
      (∀ d ∈ stdSimplex ℝ ι, ∀ i, δ * d i ≤ u d i) ∧
      (∀ d ∈ stdSimplex ℝ ι, ∀ i, M * u d i ≤ d i) ∧
      (∀ d ∈ stdSimplex ℝ ι, 1 ≤ ∑ i, u d i) ∧
      IsClosed {r : stdSimplex ℝ ι × stdSimplex ℝ ι |
        ∀ i, δ * (r.1 : ι → ℝ) i ≤ (r.2 : ι → ℝ) i ∧
          (r.2 : ι → ℝ) i ≤ u (r.1 : ι → ℝ) i} ∧
      p ∈ stdSimplex ℝ ι := by
  refine ⟨ULift.{u_1, 0} (Fin 2), inferInstance, 49 / 100, 66 / 100,
    fun d => d, fun _ => 1 / 2, ?_⟩
  refine ⟨⟨ULift.up 0⟩, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd i
    linarith [hd.1 i]
  · intro d hd i
    linarith [hd.1 i]
  · intro d hd
    rw [hd.2]
  · have hset :
        {r : stdSimplex ℝ (ULift.{u_1, 0} (Fin 2)) × stdSimplex ℝ (ULift.{u_1, 0} (Fin 2)) |
          ∀ i, (49 / 100 : ℝ) * (r.1 : ULift.{u_1, 0} (Fin 2) → ℝ) i ≤
              (r.2 : ULift.{u_1, 0} (Fin 2) → ℝ) i ∧
            (r.2 : ULift.{u_1, 0} (Fin 2) → ℝ) i ≤
              (r.1 : ULift.{u_1, 0} (Fin 2) → ℝ) i} =
        ⋂ i : ULift.{u_1, 0} (Fin 2),
          ({r : stdSimplex ℝ (ULift.{u_1, 0} (Fin 2)) × stdSimplex ℝ (ULift.{u_1, 0} (Fin 2)) |
              (49 / 100 : ℝ) * (r.1 : ULift.{u_1, 0} (Fin 2) → ℝ) i ≤
                (r.2 : ULift.{u_1, 0} (Fin 2) → ℝ) i} ∩
            {r : stdSimplex ℝ (ULift.{u_1, 0} (Fin 2)) × stdSimplex ℝ (ULift.{u_1, 0} (Fin 2)) |
              (r.2 : ULift.{u_1, 0} (Fin 2) → ℝ) i ≤
                (r.1 : ULift.{u_1, 0} (Fin 2) → ℝ) i}) := by
      ext r
      simp
    rw [hset]
    refine isClosed_iInter fun i => IsClosed.inter ?_ ?_
    · exact isClosed_le
        (continuous_const.mul ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)))
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
    · exact isClosed_le
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
  · refine ⟨fun _ => by norm_num, ?_⟩
    rw [Fintype.sum_equiv Equiv.ulift _ (fun _ => (1 / 2 : ℝ)) (fun _ => rfl), Fin.sum_univ_two]
    norm_num

end UL
