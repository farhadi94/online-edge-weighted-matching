import Mathlib
import UL.Stmt.clm_gain_potential_lipschitz
set_option autoImplicit false

namespace UL

theorem W_clm_gain_potential_lipschitz :
    ∃ t : ℝ, ∃ η : ℝ, ∃ v : ℝ, ∃ T : CostTable, ∃ τ : Fin 4, ∃ e : Fin 2,
      ∃ q : ℝ, ∃ x : ℝ, ∃ x1 : ℝ,
      0 < t ∧ t < 1 ∧ ValidSmoothingParam t η ∧ v ∈ meshPoints ∧ T.Valid ∧
      q ∈ Set.Icc (0 : ℝ) maxExposure ∧ 0 ≤ x ∧ x < x1 ∧ x1 ≤ 1 - t := by
  let T : CostTable := ⟨fun _ _ _ _ => 0, fun _ => 0⟩
  refine ⟨1 / 2, 0, 0, T, 0, 0, 0, 0, 1 / 4, ?_⟩
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, le_rfl, by norm_num, by norm_num⟩
  · norm_num [ValidSmoothingParam]
  · exact ⟨0, by decide, by norm_num [meshPoint]⟩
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
      refine ⟨fun u _ => ?_, ?_, fun u u' _ huu' _ => ?_⟩
      · rw [hb, hev u]
        norm_num
      · simpa [hev] using (convexOn_const (0 : ℝ) (convex_Icc (0 : ℝ) 1))
      · rw [hev u, hev u']
        exact ⟨by norm_num, by linarith⟩
  · exact ⟨le_rfl, by norm_num [maxExposure, maxExposureQ, exposureKnotsQ]⟩

end UL
