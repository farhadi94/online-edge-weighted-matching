import UL.Stmt.clm_c_int_widths
set_option autoImplicit false

namespace UL

theorem W_clm_c_int_widths :
    ∃ fam : WidthFamily, ∃ j : Fin 4, ∃ i : ℕ, ∃ k : ℕ, ∃ t : ℝ,
      0 < intWidthK fam j i k :=
  ⟨.bank, 0, 32, 32, 0, by decide⟩

end UL
