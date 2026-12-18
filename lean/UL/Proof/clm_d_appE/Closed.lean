import UL.Proof.clm_d_appE
import UL.Proof.clm_e1_hi
import UL.Proof.clm_e2_hi
import UL.Proof.clm_e3_hi
import UL.Proof.clm_v5_hi
import UL.Proof.lem_7_1_hi
import UL.Proof.lem_8_2_hi
import UL.Proof.clm_terminal_comparison_hi
import UL.Proof.clm_dominant_vertex_hi
import UL.Proof.clm_4_1
import UL.Proof.lem_4_2
import UL.Proof.rem_4_3
import UL.Proof.rem_5_5
import UL.Proof.lem_5_1
import UL.Proof.clm_5_3_automatic
import UL.Proof.clm_t1
import UL.Proof.cit_t2
import UL.Proof.cit_t3
import UL.Proof.lem_7_1
import UL.Proof.lem_7_2
import UL.Proof.clm_rounded_count_properties
import UL.Proof.lem_8_1
import UL.Proof.clm_predecessor_mass_coupling
import UL.Proof.clm_gain_potential_lipschitz
import UL.Proof.lem_8_2
import UL.Proof.clm_v1
import UL.Proof.clm_v3
import UL.Proof.clm_a4_count_plane_cover
import UL.Proof.clm_v4
import UL.Proof.clm_special_lists_majorize
import UL.Proof.clm_z_eta_coincides_z0
import UL.Proof.clm_e2
import UL.Proof.clm_e3
import UL.Proof.clm_price_curve_sum
import UL.Proof.clm_excess_ac_props
import UL.Proof.clm_fixed_box_props
import UL.Proof.clm_adaptive_layer_props
import UL.Proof.clm_bank_small_ranges
import UL.Proof.clm_rstar_majorizes
import UL.Proof.clm_d_frozen_price
import UL.Proof.clm_d_sorting
import UL.Proof.clm_d_finite_lp
import UL.Proof.clm_d_controls
import Lean
set_option autoImplicit false

/-! `S_clm_d_appE` from the (V5) certificate alone: every other hypothesis of `P_clm_d_appE` is
discharged by its proof.  `close_at_zero` sets undetermined universe levels to `0`, like
`assemble` in `UL/Final.lean`. -/

open Lean Elab Command Term Meta

elab "close_at_zero " n:ident " : " ty:term " := " v:term : command => do
  liftTermElabM do
    let tyE ← elabType ty
    let vE ← elabTermEnsuringType v tyE
    synthesizeSyntheticMVarsNoPostponing
    let tyE ← instantiateMVars tyE
    let vE ← instantiateMVars vE
    for m in (collectLevelMVars (collectLevelMVars {} tyE) vE).result do
      assignLevelMVar m levelZero
    let tyE ← instantiateMVars tyE
    let vE ← instantiateMVars vE
    if tyE.hasMVar || vE.hasMVar then throwError "unassigned metavariables remain"
    addDecl <| Declaration.thmDecl
      { name := n.getId, levelParams := [], type := tyE, value := vE }

open UL

close_at_zero UL.AppEClosed.T_clm_t1 : UL.S_clm_t1 := UL.P_clm_t1 
close_at_zero UL.AppEClosed.T_cit_t2 : UL.S_cit_t2 := UL.P_cit_t2 
close_at_zero UL.AppEClosed.T_clm_4_1 : UL.S_clm_4_1 := UL.P_clm_4_1 
close_at_zero UL.AppEClosed.T_lem_4_2 : UL.S_lem_4_2 := UL.P_lem_4_2 AppEClosed.T_clm_4_1
close_at_zero UL.AppEClosed.T_lem_7_1 : UL.S_lem_7_1 := UL.P_lem_7_1 AppEClosed.T_clm_t1 AppEClosed.T_cit_t2 AppEClosed.T_lem_4_2
close_at_zero UL.AppEClosed.T_clm_rounded_count_properties : UL.S_clm_rounded_count_properties := UL.P_clm_rounded_count_properties 
close_at_zero UL.AppEClosed.T_lem_8_1 : UL.S_lem_8_1 := UL.P_lem_8_1 AppEClosed.T_clm_rounded_count_properties
close_at_zero UL.AppEClosed.T_clm_predecessor_mass_coupling : UL.S_clm_predecessor_mass_coupling := UL.P_clm_predecessor_mass_coupling 
close_at_zero UL.AppEClosed.T_clm_gain_potential_lipschitz : UL.S_clm_gain_potential_lipschitz := UL.P_clm_gain_potential_lipschitz AppEClosed.T_lem_4_2
close_at_zero UL.AppEClosed.T_lem_5_1 : UL.S_lem_5_1 := UL.P_lem_5_1 AppEClosed.T_clm_4_1 AppEClosed.T_lem_4_2
close_at_zero UL.AppEClosed.T_lem_8_2 : UL.S_lem_8_2 := UL.P_lem_8_2 AppEClosed.T_lem_8_1 AppEClosed.T_clm_predecessor_mass_coupling AppEClosed.T_clm_gain_potential_lipschitz AppEClosed.T_lem_7_1 AppEClosed.T_lem_5_1
close_at_zero UL.AppEClosed.T_clm_d_frozen_price : UL.S_clm_d_frozen_price := UL.P_clm_d_frozen_price AppEClosed.T_lem_7_1 AppEClosed.T_lem_8_1 AppEClosed.T_lem_8_2
close_at_zero UL.AppEClosed.T_cit_t3 : UL.S_cit_t3 := UL.P_cit_t3 
close_at_zero UL.AppEClosed.T_lem_7_2 : UL.S_lem_7_2 := UL.P_lem_7_2 AppEClosed.T_cit_t3
close_at_zero UL.AppEClosed.T_clm_d_sorting : UL.S_clm_d_sorting := UL.P_clm_d_sorting AppEClosed.T_clm_d_frozen_price AppEClosed.T_lem_7_2
close_at_zero UL.AppEClosed.T_clm_d_finite_lp : UL.S_clm_d_finite_lp := UL.P_clm_d_finite_lp AppEClosed.T_clm_d_frozen_price AppEClosed.T_clm_d_sorting AppEClosed.T_lem_7_2
close_at_zero UL.AppEClosed.T_clm_d_controls : UL.S_clm_d_controls := UL.P_clm_d_controls AppEClosed.T_lem_7_1
close_at_zero UL.AppEClosed.T_clm_v1 : UL.S_clm_v1 := UL.P_clm_v1 
close_at_zero UL.AppEClosed.T_clm_v3 : UL.S_clm_v3 := UL.P_clm_v3 
close_at_zero UL.AppEClosed.T_clm_a4_count_plane_cover : UL.S_clm_a4_count_plane_cover := UL.P_clm_a4_count_plane_cover 
close_at_zero UL.AppEClosed.T_clm_v4 : UL.S_clm_v4 := UL.P_clm_v4 AppEClosed.T_clm_a4_count_plane_cover
close_at_zero UL.AppEClosed.T_clm_e1_hi : UL.S_clm_e1_hi := UL.P_clm_e1_hi 
close_at_zero UL.AppEClosed.T_clm_e2 : UL.S_clm_e2 := UL.P_clm_e2 
close_at_zero UL.AppEClosed.T_clm_e2_hi : UL.S_clm_e2_hi := UL.P_clm_e2_hi AppEClosed.T_clm_e2
close_at_zero UL.AppEClosed.T_clm_e3 : UL.S_clm_e3 := UL.P_clm_e3 
close_at_zero UL.AppEClosed.T_clm_e3_hi : UL.S_clm_e3_hi := UL.P_clm_e3_hi AppEClosed.T_clm_e3
close_at_zero UL.AppEClosed.T_rem_4_3 : UL.S_rem_4_3 := UL.P_rem_4_3 AppEClosed.T_lem_4_2
close_at_zero UL.AppEClosed.T_rem_5_5 : UL.S_rem_5_5 := UL.P_rem_5_5 
close_at_zero UL.AppEClosed.T_lem_7_1_hi : UL.S_lem_7_1_hi := UL.P_lem_7_1_hi AppEClosed.T_clm_t1 AppEClosed.T_cit_t2 AppEClosed.T_lem_4_2
close_at_zero UL.AppEClosed.T_clm_special_lists_majorize : UL.S_clm_special_lists_majorize := UL.P_clm_special_lists_majorize AppEClosed.T_cit_t2
close_at_zero UL.AppEClosed.T_clm_terminal_comparison_hi : UL.S_clm_terminal_comparison_hi := UL.P_clm_terminal_comparison_hi AppEClosed.T_clm_e1_hi
close_at_zero UL.AppEClosed.T_clm_dominant_vertex_hi : UL.S_clm_dominant_vertex_hi := UL.P_clm_dominant_vertex_hi AppEClosed.T_rem_4_3 AppEClosed.T_lem_5_1 AppEClosed.T_rem_5_5 AppEClosed.T_lem_7_1_hi AppEClosed.T_clm_special_lists_majorize AppEClosed.T_clm_e1_hi AppEClosed.T_clm_terminal_comparison_hi
close_at_zero UL.AppEClosed.T_clm_5_3_automatic : UL.S_clm_5_3_automatic := UL.P_clm_5_3_automatic AppEClosed.T_lem_4_2 AppEClosed.T_lem_5_1 AppEClosed.T_rem_5_5
close_at_zero UL.AppEClosed.T_clm_price_curve_sum : UL.S_clm_price_curve_sum := UL.P_clm_price_curve_sum 
close_at_zero UL.AppEClosed.T_clm_excess_ac_props : UL.S_clm_excess_ac_props := UL.P_clm_excess_ac_props 
close_at_zero UL.AppEClosed.T_clm_fixed_box_props : UL.S_clm_fixed_box_props := UL.P_clm_fixed_box_props AppEClosed.T_clm_price_curve_sum AppEClosed.T_clm_excess_ac_props
close_at_zero UL.AppEClosed.T_clm_adaptive_layer_props : UL.S_clm_adaptive_layer_props := UL.P_clm_adaptive_layer_props AppEClosed.T_clm_excess_ac_props
close_at_zero UL.AppEClosed.T_clm_bank_small_ranges : UL.S_clm_bank_small_ranges := UL.P_clm_bank_small_ranges AppEClosed.T_clm_adaptive_layer_props AppEClosed.T_clm_excess_ac_props
close_at_zero UL.AppEClosed.T_clm_rstar_majorizes : UL.S_clm_rstar_majorizes := UL.P_clm_rstar_majorizes AppEClosed.T_cit_t2 AppEClosed.T_clm_adaptive_layer_props
close_at_zero UL.AppEClosed.T_clm_z_eta_coincides_z0 : UL.S_clm_z_eta_coincides_z0 := UL.P_clm_z_eta_coincides_z0 
close_at_zero UL.AppEClosed.T_lem_8_2_hi : UL.S_lem_8_2_hi := UL.P_lem_8_2_hi AppEClosed.T_lem_8_1 AppEClosed.T_clm_predecessor_mass_coupling AppEClosed.T_clm_gain_potential_lipschitz AppEClosed.T_lem_7_1_hi AppEClosed.T_lem_5_1
close_at_zero UL.AppEClosed.T_clm_v5_hi : UL.Proof_clm_v5.V5Cert → UL.S_clm_v5_hi :=
  fun h => UL.P_clm_v5_hi AppEClosed.T_clm_v1 AppEClosed.T_clm_v3 AppEClosed.T_clm_e1_hi AppEClosed.T_lem_7_1_hi AppEClosed.T_clm_z_eta_coincides_z0 AppEClosed.T_clm_special_lists_majorize h
close_at_zero UL.AppEClosed.T_clm_d_appE : UL.Proof_clm_v5.V5Cert → UL.S_clm_d_appE :=
  fun h => UL.P_clm_d_appE AppEClosed.T_clm_d_frozen_price AppEClosed.T_clm_d_finite_lp AppEClosed.T_clm_d_controls AppEClosed.T_clm_v1 AppEClosed.T_clm_v3 AppEClosed.T_clm_v4 AppEClosed.T_clm_e1_hi AppEClosed.T_clm_e2_hi AppEClosed.T_clm_e3_hi AppEClosed.T_clm_dominant_vertex_hi AppEClosed.T_clm_terminal_comparison_hi AppEClosed.T_clm_5_3_automatic AppEClosed.T_clm_fixed_box_props AppEClosed.T_clm_bank_small_ranges AppEClosed.T_clm_adaptive_layer_props AppEClosed.T_clm_rstar_majorizes AppEClosed.T_clm_z_eta_coincides_z0 AppEClosed.T_clm_special_lists_majorize AppEClosed.T_lem_8_1 AppEClosed.T_lem_8_2_hi AppEClosed.T_lem_7_1_hi (AppEClosed.T_clm_v5_hi h)

#print axioms UL.AppEClosed.T_clm_d_appE
#print axioms UL.P_clm_d_appE
