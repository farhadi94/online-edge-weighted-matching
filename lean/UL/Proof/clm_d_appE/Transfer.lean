import UL.Def.def_e_q_game
import UL.Proof.clm_d_appE.GammaTransfer
import UL.Proof.lem_7_1
import UL.Proof.lem_8_2
import UL.Proof.clm_terminal_comparison
import UL.Proof.clm_dominant_vertex
import UL.Proof.clm_d_main.H5_V4V5Bridge
import UL.Proof.clm_d_main.H6_Regions
import UL.Proof.clm_d_main.H7_ControlsCorrect
set_option autoImplicit false

/-! # The `γ`-independent part of the development at `γ = 0.60001`

Lemmas 7.1, 8.2, the terminal comparison, the dominant-vertex argument and the Appendix D
correctness proof never use the numerical value of `γ`.  Their proofs are replayed here with
`targetGamma = 0.6` replaced by `appEGamma = 0.60001`; every declaration created by
`gamma_transfer` is checked by the kernel like any other.  The results `UL.AppE.P_*` are restated
with hand-written statements in `UL/Proof/*_hi.lean`. -/

gamma_override UL.targetGamma => UL.appEGamma
gamma_override UL.targetGammaQ => UL.appEGammaQ

gamma_transfer UL.P_lem_7_1
gamma_transfer UL.P_lem_8_2
gamma_transfer UL.P_clm_terminal_comparison
gamma_transfer UL.P_clm_dominant_vertex
gamma_transfer UL.Proof_clm_d_main.meshTestPasses_congr_Z
gamma_transfer UL.Proof_clm_d_main.meshTestPasses_segment_cont
gamma_transfer UL.Proof_clm_d_main.lem71_marked_down
gamma_transfer UL.Proof_clm_d_main.v5_fixedBoxPassesPos
gamma_transfer UL.Proof_clm_d_main.v5_auxSegsPass
gamma_transfer UL.Proof_clm_d_main.paperRules_marked_cont
gamma_transfer UL.Proof_clm_d_main.basicControlValid_of_term
gamma_transfer UL.Proof_clm_d_main.selFnOf_ctrlFnOf_on
