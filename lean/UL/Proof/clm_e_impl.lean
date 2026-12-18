import UL.Stmt.clm_e_impl
import UL.Stmt.lem_4_2
import UL.Proof.clm_e_impl.Replay
import UL.Proof.clm_e_impl.PlannerLaw
import UL.Proof.clm_e_impl.ProgramStep
set_option autoImplicit false

namespace UL

/-! Implementation of the Appendix E algorithm by a program of the cost language.

* `plannerLaw`: the planner's output distribution is that of a discrete kernel;
* `selectionValue`: the simulated selection layer has the value of the real one;
* `programStep`: a program realizes the discrete kernels exactly, at polynomial cost. -/

-- [UL:SIGNATURE]
theorem P_clm_e_impl (h_lem_4_2 : S_lem_4_2) : S_clm_e_impl :=
  Proof_clm_e_impl.impl_of_interface (Proof_clm_e_impl.plannerLaw h_lem_4_2)
    (Proof_clm_e_impl.selectionValue h_lem_4_2) Proof_clm_e_impl.programStep

end UL
