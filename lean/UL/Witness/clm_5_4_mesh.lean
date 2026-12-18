import Mathlib
import UL.Stmt.clm_5_4_mesh
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_clm_5_4_mesh`. -/
theorem W_clm_5_4_mesh : ∃ T : CostTable, T.Valid := by
  let T : CostTable := ⟨fun _ _ _ _ => 0, fun _ => 0⟩
  refine ⟨T, fun _ _ => rfl, fun q _ => ?_, fun τ e q _ => ?_⟩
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
    refine ⟨fun u _ => ?_, ?_, fun u0 u1 _ hle _ => ?_⟩
    · rw [hb, hev u]
      norm_num
    · simpa [hev] using (convexOn_const (0 : ℝ) (convex_Icc (0 : ℝ) 1))
    · rw [hev u0, hev u1]
      exact ⟨by norm_num, by linarith⟩

end UL
