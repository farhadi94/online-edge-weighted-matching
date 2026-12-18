import Mathlib
import UL.Stmt.clm_c_pos_mass
set_option autoImplicit false

namespace UL

theorem W_clm_c_pos_mass.{u_1} :
    ∃ n' : ℕ, ∃ j : ℕ, ∃ a : ℝ, ∃ b : ℝ, ∃ Ω : Type u_1, ∃ _ : MeasurableSpace Ω,
      ∃ P : MeasureTheory.Measure Ω, ∃ θ : Fin (n' + 1) → Ω → ℝ,
        (j ≤ n') ∧ (0 ≤ a) ∧ (a ≤ b) ∧ (b ≤ 1) ∧
        MeasureTheory.IsProbabilityMeasure P ∧
        (∀ k : Fin (n' + 1), Measurable (θ k)) ∧
        ProbabilityTheory.iIndepFun θ P ∧
        (∀ k : Fin (n' + 1),
          MeasureTheory.pdf.IsUniform (θ k) (Set.Icc (0 : ℝ) 1) P MeasureTheory.volume) := by
  letI mΩ : MeasurableSpace (ULift.{u_1} ℝ) := MeasurableSpace.comap ULift.down inferInstance
  let μ₀ : MeasureTheory.Measure ℝ :=
    ProbabilityTheory.cond MeasureTheory.volume (Set.Icc (0 : ℝ) 1)
  have hvol : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) = 1 := by simp
  haveI : MeasureTheory.IsProbabilityMeasure μ₀ :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite
      (by rw [hvol]; exact one_ne_zero)
      (by rw [hvol]; exact ENNReal.one_ne_top)
  have hdown : Measurable (ULift.down : ULift.{u_1} ℝ → ℝ) :=
    measurable_iff_comap_le.mpr (le_refl mΩ)
  have hup : Measurable (ULift.up : ℝ → ULift.{u_1} ℝ) := by
    intro s hs
    rcases hs with ⟨t, ht, rfl⟩
    exact ht
  let P : MeasureTheory.Measure (ULift.{u_1} ℝ) := MeasureTheory.Measure.map ULift.up μ₀
  have hP : MeasureTheory.IsProbabilityMeasure P :=
    MeasureTheory.Measure.isProbabilityMeasure_map hup.aemeasurable
  haveI : Subsingleton (Fin (0 + 1)) := ⟨fun x y => Fin.ext (by omega)⟩
  refine ⟨0, 0, 0, 1, ULift.{u_1} ℝ, mΩ, P, fun _ x => x.down,
    le_rfl, le_rfl, zero_le_one, le_rfl, hP, ?_, ?_, ?_⟩
  · intro _
    exact hdown
  · exact ProbabilityTheory.iIndepFun.of_subsingleton
  · intro _
    change MeasureTheory.Measure.map (fun x : ULift.{u_1} ℝ => x.down) P = μ₀
    rw [MeasureTheory.Measure.map_map hdown hup]
    have hcomp : (fun x : ULift.{u_1} ℝ => x.down) ∘ ULift.up = id := rfl
    rw [hcomp, MeasureTheory.Measure.map_id]

end UL
