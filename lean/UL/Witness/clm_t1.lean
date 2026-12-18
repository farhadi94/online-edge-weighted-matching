import UL.Stmt.clm_t1
set_option autoImplicit false

namespace UL

theorem W_clm_t1 : ∃ I : Set ℝ, ∃ f : ℝ → ℝ, ConvexOn ℝ I f :=
  ⟨Set.univ, fun _ => 0, convexOn_const (0 : ℝ) convex_univ⟩

end UL
