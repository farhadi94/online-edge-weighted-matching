import UL.Stmt.clm_eq_1
set_option autoImplicit false

namespace UL

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_eq_1 : S_clm_eq_1 := by
  intro Ω _ P _ R hmeas hnn
  constructor
  · intro ω
    change R ω = ∫ w in Set.Ioi (0 : ℝ), (Set.Iic (R ω)).indicator (fun _ => (1 : ℝ)) w
    rw [MeasureTheory.setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
      MeasureTheory.setIntegral_one_eq_measureReal, Real.volume_real_Ioc_of_le (hnn ω), sub_zero]
  · exact MeasureTheory.lintegral_eq_lintegral_meas_le P
      (Filter.Eventually.of_forall hnn) hmeas.aemeasurable

end UL
