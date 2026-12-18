import UL.Stmt.clm_a2_lower_poly
set_option autoImplicit false

namespace UL

theorem W_clm_a2_lower_poly :
    ∃ T : CostTable, ∃ γ : ℝ, ∃ f : ℝ, ∃ η : ℝ, ∃ t : Fin 2 → ℝ,
      ∃ b : Fin 2 → ℝ, ∃ X : ℝ, ∃ lam : ℝ,
      T.Valid ∧ 0 ≤ f ∧ 0 ≤ η ∧ (∀ i : Fin 2, 0 ≤ t i) ∧
        t 0 ≤ t 1 ∧ t 1 ≤ 1 ∧ (∀ i : Fin 2, b i ∈ Set.Icc (0 : ℝ) 1) ∧
        lam ∈ Set.Icc (0 : ℝ) 1 := by
  let T0 : CostTable := ⟨fun _ _ _ _ => 0, fun _ => 0⟩
  have hBase : ∀ q : ℝ, T0.evalBaseline q = 0 := by
    intro q
    simp [T0, CostTable.evalBaseline, exposureInterp]
  have hEval : ∀ (τ : Fin 4) (e : Fin 2) (q v : ℝ), T0.eval τ e q v = 0 := by
    intro τ e q v
    simp [T0, CostTable.eval, CostTable.evalAtKnot, exposureInterp, meshInterp]
  refine ⟨T0, 6 / 10, 0, 45 / 100, (fun i => if i = 0 then 1 / 100 else 2 / 100),
    (fun _ => 1 / 2), 1 / 2, 1 / 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ => rfl, fun q _ => ?_, fun τ e q _ => ?_⟩
    · simp [hBase]
    · refine ⟨fun v _ => ?_, ?_, fun v v' _ hle _ => ?_⟩
      · simp [hBase, hEval]
      · simpa only [hEval] using convexOn_const (0 : ℝ) (convex_Icc (0 : ℝ) 1)
      · simp [hEval]
        linarith
  · norm_num
  · norm_num
  · intro i; fin_cases i <;> norm_num
  · norm_num
  · norm_num
  · intro _; norm_num
  · norm_num

end UL
