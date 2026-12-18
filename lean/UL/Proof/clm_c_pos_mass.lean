import UL.Stmt.clm_c_pos_mass
import UL.Proof.clm_c_pos_mass.H1
import UL.Proof.clm_c_pos_mass.H2
import UL.Proof.clm_c_pos_mass.H3

set_option autoImplicit false

namespace UL

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory ENNReal

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_c_pos_mass : S_clm_c_pos_mass := by
  intro nRivals j hj a b ha hab hb Ω _ P _ θ hmeas hind hunif
  intro predEvent jIdx orderStat bNN hbNN oneSubANN honeSubANN tailProbB tailProbA
  have h1 : Measure.map (θ 0) (P[|predEvent]) = Measure.map orderStat P :=
    UL.Proof_clm_c_pos_mass.map_cond_predEvent_eq_map_orderStat hj P θ hmeas hind hunif
  have h3 : P.real {ω | orderStat ω ∈ Set.Icc a b} = tailProbB + tailProbA - 1 :=
    UL.Proof_clm_c_pos_mass.prob_orderStat_Icc nRivals j hj a b ha hab hb P θ hmeas hind hunif
  have h4 : P.real predEvent = 1 / ((nRivals : ℝ) + 1) :=
    UL.Proof_clm_c_pos_mass.prob_predEvent hj P θ hmeas hind hunif
  have hord_meas : Measurable orderStat :=
    UL.Proof_clm_c_pos_mass.measurable_orderStat θ hmeas jIdx
  have h2 : (P[|predEvent]).real {ω | θ 0 ω ∈ Set.Icc a b} = tailProbB + tailProbA - 1 := by
    have hpre0 : {ω | θ 0 ω ∈ Set.Icc a b} = θ 0 ⁻¹' Set.Icc a b := rfl
    have hpreOrd : {ω | orderStat ω ∈ Set.Icc a b} = orderStat ⁻¹' Set.Icc a b := rfl
    rw [hpre0, measureReal_def, ← Measure.map_apply (hmeas 0) measurableSet_Icc, h1,
      Measure.map_apply hord_meas measurableSet_Icc, ← measureReal_def, ← hpreOrd]
    exact h3
  have hpred_meas : MeasurableSet predEvent :=
    UL.Proof_clm_c_pos_mass.measurableSet_predEvent θ hmeas
  have hjoint :
      P.real (predEvent ∩ {ω | θ 0 ω ∈ Set.Icc a b}) =
        (tailProbB + tailProbA - 1) / ((nRivals : ℝ) + 1) := by
    have hcond := ProbabilityTheory.cond_apply hpred_meas P {ω | θ 0 ω ∈ Set.Icc a b}
    have hcond_real := congrArg ENNReal.toReal hcond
    have hmul : P.real (predEvent ∩ {ω | θ 0 ω ∈ Set.Icc a b}) =
        P.real predEvent * (P[|predEvent]).real {ω | θ 0 ω ∈ Set.Icc a b} := by
      rw [measureReal_def, measureReal_def, measureReal_def, hcond_real,
        ENNReal.toReal_mul, ENNReal.toReal_inv]
      have hne0 : (P predEvent).toReal ≠ 0 := by
        rw [← measureReal_def, h4]
        positivity
      field_simp [hne0]
    rw [hmul, h4, h2]
    ring
  have h5 : posMass nRivals j a b ≤ P.real (predEvent ∩ {ω | θ 0 ω ∈ Set.Icc a b}) :=
    UL.Proof_clm_c_pos_mass.posMass_le_of_eq nRivals j hj a b ha hab hb
      measureReal_nonneg hjoint
  exact ⟨h1, h2, h3, h4, h5⟩

end UL
