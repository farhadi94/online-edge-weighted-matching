import Mathlib
import UL.Stmt.clm_5_3_potential
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_clm_5_3_potential`. -/
theorem W_clm_5_3_potential :
    ∃ T : CostTable, ∃ n : ℕ, ∃ i : Option (Fin n), T.Valid := by
  let T : CostTable := ⟨fun _ _ _ _ => 0, fun _ => 0⟩
  refine ⟨T, 0, none, fun _ _ => rfl, fun q _ => ?_, fun τ e q _ => ?_⟩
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

end UL
