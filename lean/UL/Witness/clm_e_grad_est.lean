import Mathlib
import UL.Stmt.clm_e_grad_est
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_clm_e_grad_est`. -/
theorem W_clm_e_grad_est :
    ∃ T : CostTable, ∃ γ : ℝ, ∃ n : ℕ,
      ∃ history : List (Arrival n × SelectionAction n),
      ∃ a : Arrival n, ∃ ξ : SelectionAction n,
      T.Valid ∧ 0 ≤ γ ∧ γ ≤ 1 ∧ 0 < maxOfferedWeight history a := by
  let T : CostTable := ⟨fun _ _ _ _ => 0, fun _ => 0⟩
  let a : Arrival 1 := ⟨fun _ => 1, fun _ => zero_le_one⟩
  refine ⟨T, appEGamma, 1, [], a, allDummyAction, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ => rfl, fun q _ => ?_, fun τ e q _ => ?_⟩
    · have hb : T.evalBaseline q = 0 := by
        simp [T, CostTable.evalBaseline, exposureInterp]
      rw [hb]
      norm_num
    · have hev : ∀ u : ℝ, T.eval τ e q u = 0 := by
        intro u
        have hk : ∀ j : Fin 12, T.evalAtKnot τ e j u = 0 := by
          intro j
          simp [T, CostTable.evalAtKnot, meshInterp]
        simp [CostTable.eval, exposureInterp, hk]
      have hb : T.evalBaseline q = 0 := by
        simp [T, CostTable.evalBaseline, exposureInterp]
      refine ⟨fun u _ => ?_, ?_, fun u u' _ _ _ => ?_⟩
      · rw [hb, hev u]
        norm_num
      · simpa [hev] using (convexOn_const (0 : ℝ) (convex_Icc (0 : ℝ) 1))
      · rw [hev u, hev u']
        exact ⟨by norm_num, by linarith⟩
  · norm_num [appEGamma, appEGammaQ]
  · norm_num [appEGamma, appEGammaQ]
  · have h1 : (1 : ℝ) ∈ offeredWeightsFinset [] a := by
      rw [offeredWeightsFinset, Finset.mem_insert]
      right
      rw [Finset.mem_biUnion]
      refine ⟨a, ?_, ?_⟩
      · simp
      · rw [Finset.mem_image]
        exact ⟨some 0, Finset.mem_univ _, rfl⟩
    exact lt_of_lt_of_le zero_lt_one (Finset.le_max' _ _ h1)

end UL
