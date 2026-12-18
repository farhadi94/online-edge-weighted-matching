import UL.Stmt.clm_d_controls
import UL.Stmt.lem_7_1
import UL.Proof.clm_d_controls.RaceP.RawDefs
import UL.Proof.clm_d_controls.RaceP.MeshTransfer
import UL.Proof.clm_d_controls.RaceP.R0Solver
import UL.Proof.clm_d_controls.RaceP.RawSpec
import UL.Proof.clm_d_controls.RaceP.PolyBridge
set_option autoImplicit false

namespace UL

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_d_controls (h_lem_7_1 : S_lem_7_1) : S_clm_d_controls := by
  let _ := h_lem_7_1
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨
      Proof_clm_d_controls.RaceP.tm2_singleRivalWeights_of_eq
        Proof_clm_d_controls.RaceP.singleRivalWeightsRaw_eq,
      Proof_clm_d_controls.RaceP.tm2_avgSingleRival_of_eq
        Proof_clm_d_controls.RaceP.avgSingleRivalRaw_eq,
      Proof_clm_d_controls.RaceP.singleRivalWeights_spec,
      Proof_clm_d_controls.RaceP.singleRival_controls_and_tests⟩
  · exact ⟨
      Proof_clm_d_controls.RaceP.lpSolve,
      Proof_clm_d_controls.RaceP.r0CtrlEval,
      Proof_clm_d_controls.RaceP.tm2_lpSolve,
      Proof_clm_d_controls.RaceP.tm2_r0CtrlEval_of_eq
        Proof_clm_d_controls.RaceP.r0CtrlEvalRaw_eq,
      Proof_clm_d_controls.RaceP.lpSolve_feasible,
      fun _ => rfl,
      Proof_clm_d_controls.RaceP.r0_controls_and_tests⟩
  · exact Proof_clm_d_controls.RaceP.zero_W_spec
  · exact ⟨
      Proof_clm_d_controls.RaceP.tm2_zEta_of_eq
        Proof_clm_d_controls.RaceP.zEtaRaw_eq,
      Proof_clm_d_controls.RaceP.zEta_spec⟩

end UL
