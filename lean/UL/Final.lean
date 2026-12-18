import UL.Proof.clm_4_1
import UL.Proof.lem_4_2
import UL.Proof.rem_4_3
import UL.Proof.rem_5_5
import UL.Proof.lem_5_1
import UL.Proof.clm_5_3_automatic
import UL.Proof.clm_t1
import UL.Proof.cit_t2
import UL.Proof.lem_7_1
import UL.Proof.cit_t3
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
import UL.Proof.clm_e1
import UL.Proof.clm_terminal_comparison
import UL.Proof.clm_dominant_vertex
import UL.Proof.clm_e2
import UL.Proof.clm_e3
import UL.Proof.clm_z_eta_coincides_z0
import UL.Proof.clm_all_vertices_small
import UL.Proof.clm_finite_rules_closed_graph
import UL.Proof.clm_price_curve_sum
import UL.Proof.clm_excess_ac_props
import UL.Proof.clm_fixed_box_props
import UL.Proof.clm_adaptive_layer_props
import UL.Proof.clm_bank_small_ranges
import UL.Proof.clm_count_region_props
import UL.Proof.clm_rstar_majorizes
import UL.Proof.clm_price_averaging
import UL.Proof.clm_v5
import UL.Proof.prop_6_1
import UL.Proof.clm_5_4_mesh
import UL.Proof.clm_5_3_potential
import UL.Proof.lem_5_6
import UL.Proof.lem_6_2
import UL.Proof.lem_6_3
import UL.Proof.thm_1_1
import Lean
set_option autoImplicit false

/-! Assembles the main theorem and everything it depends on from the proofs `P_<id>` alone, in dependency order.
Main theorem: `UL.T_thm_1_1 : UL.S_thm_1_1`.

Some statements quantify over `Type u`; the dependencies used inside a proof may then have
universe levels that nothing determines. `assemble` elaborates `P_<id> T_<dep> ...` and sets
every such undetermined level to `0`. -/

open Lean Elab Command Term Meta

elab "assemble " n:ident " : " ty:term " := " v:term : command => do
  liftTermElabM do
    let tyE ← elabType ty
    let vE ← elabTermEnsuringType v tyE
    synthesizeSyntheticMVarsNoPostponing
    let tyE ← instantiateMVars tyE
    let vE ← instantiateMVars vE
    let ms := (collectLevelMVars (collectLevelMVars {} tyE) vE).result
    for m in ms do assignLevelMVar m levelZero
    let tyE ← instantiateMVars tyE
    let vE ← instantiateMVars vE
    if tyE.hasMVar || vE.hasMVar then throwError "unassigned metavariables remain"
    addDecl <| Declaration.thmDecl
      { name := n.getId, levelParams := [], type := tyE, value := vE }

open UL

assemble UL.T_clm_4_1 : UL.S_clm_4_1 := UL.P_clm_4_1
assemble UL.T_lem_4_2 : UL.S_lem_4_2 := UL.P_lem_4_2 UL.T_clm_4_1
assemble UL.T_rem_4_3 : UL.S_rem_4_3 := UL.P_rem_4_3 UL.T_lem_4_2
assemble UL.T_rem_5_5 : UL.S_rem_5_5 := UL.P_rem_5_5
assemble UL.T_lem_5_1 : UL.S_lem_5_1 := UL.P_lem_5_1 UL.T_clm_4_1 UL.T_lem_4_2
assemble UL.T_clm_5_3_automatic : UL.S_clm_5_3_automatic := UL.P_clm_5_3_automatic UL.T_lem_4_2 UL.T_lem_5_1 UL.T_rem_5_5
assemble UL.T_clm_t1 : UL.S_clm_t1 := UL.P_clm_t1
assemble UL.T_cit_t2 : UL.S_cit_t2 := UL.P_cit_t2
assemble UL.T_lem_7_1 : UL.S_lem_7_1 := UL.P_lem_7_1 UL.T_clm_t1 UL.T_cit_t2 UL.T_lem_4_2
assemble UL.T_cit_t3 : UL.S_cit_t3 := UL.P_cit_t3
assemble UL.T_lem_7_2 : UL.S_lem_7_2 := UL.P_lem_7_2 UL.T_cit_t3
assemble UL.T_clm_rounded_count_properties : UL.S_clm_rounded_count_properties := UL.P_clm_rounded_count_properties
assemble UL.T_lem_8_1 : UL.S_lem_8_1 := UL.P_lem_8_1 UL.T_clm_rounded_count_properties
assemble UL.T_clm_predecessor_mass_coupling : UL.S_clm_predecessor_mass_coupling := UL.P_clm_predecessor_mass_coupling
assemble UL.T_clm_gain_potential_lipschitz : UL.S_clm_gain_potential_lipschitz := UL.P_clm_gain_potential_lipschitz UL.T_lem_4_2
assemble UL.T_lem_8_2 : UL.S_lem_8_2 := UL.P_lem_8_2 UL.T_lem_8_1 UL.T_clm_predecessor_mass_coupling UL.T_clm_gain_potential_lipschitz UL.T_lem_7_1 UL.T_lem_5_1
assemble UL.T_clm_v1 : UL.S_clm_v1 := UL.P_clm_v1
assemble UL.T_clm_v3 : UL.S_clm_v3 := UL.P_clm_v3
assemble UL.T_clm_a4_count_plane_cover : UL.S_clm_a4_count_plane_cover := UL.P_clm_a4_count_plane_cover
assemble UL.T_clm_v4 : UL.S_clm_v4 := UL.P_clm_v4 UL.T_clm_a4_count_plane_cover
assemble UL.T_clm_special_lists_majorize : UL.S_clm_special_lists_majorize := UL.P_clm_special_lists_majorize UL.T_cit_t2
assemble UL.T_clm_e1 : UL.S_clm_e1 := UL.P_clm_e1
assemble UL.T_clm_terminal_comparison : UL.S_clm_terminal_comparison := UL.P_clm_terminal_comparison UL.T_clm_e1
assemble UL.T_clm_dominant_vertex : UL.S_clm_dominant_vertex := UL.P_clm_dominant_vertex UL.T_rem_4_3 UL.T_lem_5_1 UL.T_rem_5_5 UL.T_lem_7_1 UL.T_clm_special_lists_majorize UL.T_clm_e1 UL.T_clm_terminal_comparison
assemble UL.T_clm_e2 : UL.S_clm_e2 := UL.P_clm_e2
assemble UL.T_clm_e3 : UL.S_clm_e3 := UL.P_clm_e3
assemble UL.T_clm_z_eta_coincides_z0 : UL.S_clm_z_eta_coincides_z0 := UL.P_clm_z_eta_coincides_z0
assemble UL.T_clm_all_vertices_small : UL.S_clm_all_vertices_small := UL.P_clm_all_vertices_small UL.T_rem_4_3 UL.T_lem_5_1 UL.T_rem_5_5 UL.T_lem_7_1 UL.T_clm_special_lists_majorize UL.T_clm_e1 UL.T_clm_e2 UL.T_clm_e3 UL.T_clm_z_eta_coincides_z0 UL.T_clm_terminal_comparison
assemble UL.T_clm_finite_rules_closed_graph : UL.S_clm_finite_rules_closed_graph := UL.P_clm_finite_rules_closed_graph UL.T_rem_4_3 UL.T_lem_7_2
assemble UL.T_clm_price_curve_sum : UL.S_clm_price_curve_sum := UL.P_clm_price_curve_sum
assemble UL.T_clm_excess_ac_props : UL.S_clm_excess_ac_props := UL.P_clm_excess_ac_props
assemble UL.T_clm_fixed_box_props : UL.S_clm_fixed_box_props := UL.P_clm_fixed_box_props UL.T_clm_price_curve_sum UL.T_clm_excess_ac_props
assemble UL.T_clm_adaptive_layer_props : UL.S_clm_adaptive_layer_props := UL.P_clm_adaptive_layer_props UL.T_clm_excess_ac_props
assemble UL.T_clm_bank_small_ranges : UL.S_clm_bank_small_ranges := UL.P_clm_bank_small_ranges UL.T_clm_adaptive_layer_props UL.T_clm_excess_ac_props
assemble UL.T_clm_count_region_props : UL.S_clm_count_region_props := UL.P_clm_count_region_props UL.T_clm_adaptive_layer_props
assemble UL.T_clm_rstar_majorizes : UL.S_clm_rstar_majorizes := UL.P_clm_rstar_majorizes UL.T_cit_t2 UL.T_clm_adaptive_layer_props
assemble UL.T_clm_price_averaging : UL.S_clm_price_averaging := UL.P_clm_price_averaging UL.T_lem_8_1
assemble UL.T_clm_v5 : UL.S_clm_v5 := UL.P_clm_v5 UL.T_clm_v1 UL.T_clm_v3 UL.T_clm_v4 UL.T_lem_5_1
assemble UL.T_prop_6_1 : UL.S_prop_6_1 := UL.P_prop_6_1 UL.T_rem_4_3 UL.T_rem_5_5 UL.T_clm_5_3_automatic UL.T_lem_7_1 UL.T_lem_7_2 UL.T_lem_8_1 UL.T_lem_8_2 UL.T_clm_v1 UL.T_clm_v3 UL.T_clm_v4 UL.T_clm_dominant_vertex UL.T_clm_all_vertices_small UL.T_clm_finite_rules_closed_graph UL.T_clm_fixed_box_props UL.T_clm_adaptive_layer_props UL.T_clm_bank_small_ranges UL.T_clm_count_region_props UL.T_clm_rstar_majorizes UL.T_clm_price_averaging UL.T_clm_v5
assemble UL.T_clm_5_4_mesh : UL.S_clm_5_4_mesh := UL.P_clm_5_4_mesh UL.T_lem_4_2 UL.T_lem_5_1
assemble UL.T_clm_5_3_potential : UL.S_clm_5_3_potential := UL.P_clm_5_3_potential UL.T_lem_5_1
assemble UL.T_lem_5_6 : UL.S_lem_5_6 := UL.P_lem_5_6 UL.T_lem_4_2 UL.T_clm_5_3_potential
assemble UL.T_lem_6_2 : UL.S_lem_6_2 := UL.P_lem_6_2 UL.T_prop_6_1 UL.T_rem_5_5 UL.T_clm_5_4_mesh UL.T_lem_5_6 UL.T_clm_v1
assemble UL.T_lem_6_3 : UL.S_lem_6_3 := UL.P_lem_6_3 UL.T_lem_4_2 UL.T_lem_6_2
assemble UL.T_thm_1_1 : UL.S_thm_1_1 := UL.P_thm_1_1 UL.T_lem_6_3

#print axioms UL.T_thm_1_1
