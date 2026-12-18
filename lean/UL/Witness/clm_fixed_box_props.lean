import UL.Stmt.clm_fixed_box_props
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_clm_fixed_box_props`. -/
theorem W_clm_fixed_box_props : ∃ box : FixedBox, box.Valid := by
  refine ⟨⟨1 / 100, 5 / 100, 9 / 100, 0, 0, 1, 1, 1 / 10, 1 / 10⟩, ?_⟩
  norm_num [FixedBox.Valid]

end UL
