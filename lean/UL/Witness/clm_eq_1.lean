import UL.Stmt.clm_eq_1
set_option autoImplicit false

namespace UL

theorem W_clm_eq_1.{u_1} :
    ∃ Ω : Type u_1, ∃ _ : MeasurableSpace Ω, ∃ P : MeasureTheory.Measure Ω, ∃ R : Ω → ℝ,
      MeasureTheory.IsProbabilityMeasure P ∧ Measurable R ∧ (∀ ω : Ω, 0 ≤ R ω) := by
  letI : MeasurableSpace (PUnit.{u_1 + 1}) := ⊤
  refine ⟨PUnit.{u_1 + 1}, inferInstance, MeasureTheory.Measure.dirac PUnit.unit,
    fun _ => 1, ?_, measurable_const, fun _ => zero_le_one⟩
  infer_instance

end UL
