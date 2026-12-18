import UL.Final
import UL.Proof.clm_d_appE.Closed
import UL.Proof.clm_v5.SoundBridgeMain
import UL.Proof.clm_v5.CheckerAll
import UL.Proof.clm_v2
import UL.Proof.clm_d_frozen_price
import UL.Proof.clm_d_sorting
import UL.Proof.clm_d_finite_lp
import UL.Proof.clm_d_controls
import UL.Proof.clm_d_main
import UL.Proof.clm_e_q_bounds
import UL.Proof.cit_hoe63
import UL.Proof.clm_e_grad_est
import UL.Proof.clm_e_log_ineq
import UL.Proof.cit_ahk12
import UL.Proof.clm_e_payoff_bound
import UL.Proof.clm_e_impl
import UL.Proof.clm_e_poly_time
import UL.Proof.clm_sec10_polytime
set_option autoImplicit false

/-! Assembles the polynomial-time claim (Section 10, Appendices D and E).
`T_v5Cert` is the (V5) certificate at `γ = 0.60001` supplied by the checker run. -/

open UL

theorem UL.T_v5Cert : UL.Proof_clm_v5.V5Cert :=
  UL.Proof_clm_v5.checkV5_sound UL.ClmV5Check.checkV5_ok

assemble UL.T_clm_d_appE : UL.S_clm_d_appE := UL.AppEClosed.T_clm_d_appE UL.T_v5Cert
assemble UL.T_clm_v2 : UL.S_clm_v2 := UL.P_clm_v2 UL.T_clm_v1 UL.T_clm_e1 UL.T_clm_e2 UL.T_clm_e3
assemble UL.T_clm_d_frozen_price : UL.S_clm_d_frozen_price := UL.P_clm_d_frozen_price UL.T_lem_7_1 UL.T_lem_8_1 UL.T_lem_8_2
assemble UL.T_clm_d_sorting : UL.S_clm_d_sorting := UL.P_clm_d_sorting UL.T_clm_d_frozen_price UL.T_lem_7_2
assemble UL.T_clm_d_finite_lp : UL.S_clm_d_finite_lp := UL.P_clm_d_finite_lp UL.T_clm_d_frozen_price UL.T_clm_d_sorting UL.T_lem_7_2
assemble UL.T_clm_d_controls : UL.S_clm_d_controls := UL.P_clm_d_controls UL.T_lem_7_1
assemble UL.T_clm_d_main : UL.S_clm_d_main := UL.P_clm_d_main UL.T_prop_6_1 UL.T_lem_7_2 UL.T_clm_d_frozen_price UL.T_clm_d_sorting UL.T_clm_d_finite_lp UL.T_clm_d_controls UL.T_clm_v1 UL.T_clm_v3 UL.T_clm_v4 UL.T_clm_e1 UL.T_clm_e2 UL.T_clm_e3 UL.T_clm_dominant_vertex UL.T_clm_terminal_comparison UL.T_clm_5_3_automatic UL.T_clm_fixed_box_props UL.T_clm_bank_small_ranges UL.T_clm_adaptive_layer_props UL.T_clm_rstar_majorizes UL.T_clm_z_eta_coincides_z0 UL.T_clm_special_lists_majorize UL.T_lem_8_1 UL.T_lem_8_2 UL.T_lem_7_1 UL.T_clm_v5
assemble UL.T_clm_e_q_bounds : UL.S_clm_e_q_bounds := UL.P_clm_e_q_bounds UL.T_lem_5_6 UL.T_clm_d_main
assemble UL.T_cit_hoe63 : UL.S_cit_hoe63 := UL.P_cit_hoe63
assemble UL.T_clm_e_grad_est : UL.S_clm_e_grad_est := UL.P_clm_e_grad_est UL.T_cit_hoe63 UL.T_lem_5_1
assemble UL.T_clm_e_log_ineq : UL.S_clm_e_log_ineq := UL.P_clm_e_log_ineq
assemble UL.T_cit_ahk12 : UL.S_cit_ahk12 := UL.P_cit_ahk12
assemble UL.T_clm_e_payoff_bound : UL.S_clm_e_payoff_bound := UL.P_clm_e_payoff_bound UL.T_clm_e_q_bounds UL.T_clm_e_grad_est UL.T_clm_e_log_ineq UL.T_cit_ahk12 UL.T_clm_v1
assemble UL.T_clm_e_impl : UL.S_clm_e_impl := UL.P_clm_e_impl UL.T_lem_4_2
assemble UL.T_clm_e_poly_time : UL.S_clm_e_poly_time := UL.P_clm_e_poly_time UL.T_clm_v1 UL.T_clm_5_4_mesh UL.T_clm_e_payoff_bound UL.T_clm_d_appE UL.T_clm_e_impl
assemble UL.T_clm_sec10_polytime : UL.S_clm_sec10_polytime := UL.P_clm_sec10_polytime UL.T_clm_v1 UL.T_clm_v2 UL.T_clm_v3 UL.T_clm_v4 UL.T_clm_v5 UL.T_clm_price_averaging UL.T_lem_4_2 UL.T_lem_5_6 UL.T_lem_7_1 UL.T_lem_7_2 UL.T_clm_e_poly_time

#print axioms UL.T_clm_e_poly_time
#print axioms UL.T_clm_sec10_polytime
