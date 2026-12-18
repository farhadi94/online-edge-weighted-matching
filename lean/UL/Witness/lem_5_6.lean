import Mathlib
import UL.Stmt.lem_5_6
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_lem_5_6`. -/
theorem W_lem_5_6 :
    ∃ T : CostTable, ∃ n : ℕ, ∃ history : List (Arrival n × SelectionAction n),
    ∃ a : Arrival n, ∃ act : SelectionAction n, ∃ i : Option (Fin n),
    ∃ p_i : ℝ, ∃ s_i : ℝ,
      T.Valid ∧
      ValidBenchmarkCoeffs p_i s_i ∧
      ((0 < act.d i ∧
        ∀ w : ℝ, 0 < w →
          stateTestPasses T (alg1Run n history) (exposure history i w)
            (indepCoverage history i w) i w act.d (act.Z i) p_i s_i
            (relevanceBit a i w)) ∨
       (act.d i = 0 ∧ p_i = 0)) := by
  let T : CostTable := ⟨fun _ _ _ _ => 0, fun _ => 0⟩
  let a : Arrival 0 := ⟨Fin.elim0, fun j => Fin.elim0 j⟩
  let act : SelectionAction 0 :=
    { d := fun _ => 1
      d_mem_simplex := ⟨fun _ => zero_le_one, by simp⟩
      Z := fun _ _ r => r
      isControl := fun j π _ => by
        have hpred : alg1PredMass (fun _ : Option (Fin 0) => (1 : ℝ)) π j = 0 := by
          cases j with
          | none =>
            rw [alg1PredMass, Fintype.sum_option]
            simp
          | some k => exact Fin.elim0 k
        rw [hpred]
        refine ⟨⟨continuousOn_id, fun k _ => ⟨1, 0, fun r _ => by ring⟩⟩,
          rfl, rfl, fun k _ r _ => ?_, fun r _ => by linarith⟩
        simp }
  refine ⟨T, 0, [], a, act, none, 0, 0, ?_, ?_, ?_⟩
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
  · exact ⟨le_rfl, zero_le_one, le_rfl, by norm_num⟩
  · refine Or.inl ⟨by norm_num [act], fun w hw B _ => ?_⟩
    have hrel : relevanceBit a none w = 0 := by
      simp [relevanceBit, IsRelevantArrival, vertexWeight, hw.not_ge]
    simp [stateTestPassesWithGamma, stateTestValueWithGamma,
      testValueFromExpWithGamma, hrel]

end UL
