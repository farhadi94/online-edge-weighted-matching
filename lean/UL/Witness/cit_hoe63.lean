import UL.Stmt.cit_hoe63
set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace UL

theorem W_cit_hoe63 :
    ∃ (Ω : Type*) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (r : ℕ) (X : Fin r → Ω → ℝ) (u : ℝ),
      @IsProbabilityMeasure Ω mΩ P ∧
      0 < r ∧
      (∀ k, @AEMeasurable Ω ℝ _ mΩ (X k) P) ∧
      @iIndepFun Ω (Fin r) mΩ (fun _ => ℝ) (fun _ => inferInstance) X P ∧
      (∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) ∧
      0 < u := by
  refine ⟨PUnit, ⊤, @Measure.dirac PUnit ⊤ PUnit.unit, 1, (fun _ _ => 0), 1, ?_⟩
  letI : MeasurableSpace PUnit := ⊤
  refine ⟨Measure.dirac.isProbabilityMeasure, Nat.zero_lt_one, ?_, ?_, ?_, zero_lt_one⟩
  · intro _; exact aemeasurable_const
  · exact iIndepFun.of_subsingleton
  · intro _; exact Filter.Eventually.of_forall fun _ => ⟨le_rfl, zero_le_one⟩

end UL
