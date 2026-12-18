import UL.Stmt.clm_v5
import UL.Stmt.lem_7_1
import UL.Stmt.lem_8_2
import UL.Stmt.lem_8_1
import UL.Stmt.clm_special_lists_majorize
import UL.Stmt.clm_z_eta_coincides_z0
import UL.Stmt.clm_rstar_majorizes
import UL.Stmt.clm_adaptive_layer_props
import UL.Stmt.clm_bank_small_ranges
import UL.Stmt.clm_fixed_box_props
import UL.Stmt.clm_5_3_automatic
import UL.Stmt.clm_terminal_comparison
import UL.Stmt.clm_dominant_vertex
import UL.Stmt.clm_e3
import UL.Stmt.clm_e2
import UL.Stmt.clm_e1
import UL.Stmt.clm_v4
import UL.Stmt.clm_v3
import UL.Stmt.clm_v1
import UL.Stmt.clm_d_main
import UL.Stmt.prop_6_1
import UL.Stmt.lem_7_2
import UL.Stmt.clm_d_frozen_price
import UL.Stmt.clm_d_sorting
import UL.Stmt.clm_d_finite_lp
import UL.Stmt.clm_d_controls
import UL.Proof.clm_d_main.H3_AlgoSpec
import UL.Proof.clm_d_main.H4a_TM2IO
import UL.Proof.clm_d_main.H4b_TM2Glue
import UL.Proof.clm_d_main.H4c_TM2Sort
import UL.Proof.clm_d_main.H4d_TM2Prep
import UL.Proof.clm_d_main.H5_V4V5Bridge
import UL.Proof.clm_d_main.H6_Regions
import UL.Proof.clm_d_main.H7_ControlsCorrect
set_option autoImplicit false

namespace UL

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_d_main (h_prop_6_1 : S_prop_6_1) (h_lem_7_2 : S_lem_7_2) (h_clm_d_frozen_price : S_clm_d_frozen_price) (h_clm_d_sorting : S_clm_d_sorting) (h_clm_d_finite_lp : S_clm_d_finite_lp) (h_clm_d_controls : S_clm_d_controls) (h_clm_v1 : S_clm_v1) (h_clm_v3 : S_clm_v3) (h_clm_v4 : S_clm_v4) (h_clm_e1 : S_clm_e1) (h_clm_e2 : S_clm_e2) (h_clm_e3 : S_clm_e3) (h_clm_dominant_vertex : S_clm_dominant_vertex) (h_clm_terminal_comparison : S_clm_terminal_comparison) (h_clm_5_3_automatic : S_clm_5_3_automatic) (h_clm_fixed_box_props : S_clm_fixed_box_props) (h_clm_bank_small_ranges : S_clm_bank_small_ranges) (h_clm_adaptive_layer_props : S_clm_adaptive_layer_props) (h_clm_rstar_majorizes : S_clm_rstar_majorizes) (h_clm_z_eta_coincides_z0 : S_clm_z_eta_coincides_z0) (h_clm_special_lists_majorize : S_clm_special_lists_majorize) (h_lem_8_1 : S_lem_8_1) (h_lem_8_2 : S_lem_8_2) (h_lem_7_1 : S_lem_7_1) (h_clm_v5 : S_clm_v5) : S_clm_d_main := by
  have _ := @h_prop_6_1
  have _ := @h_lem_7_2
  have _ := @h_clm_d_sorting
  have hrules_valid : ClmDFiniteLP.ValidRegionCollection Proof_clm_d_main.paperRules :=
    Proof_clm_d_main.paperRules_valid
      h_clm_d_frozen_price h_clm_v3 h_clm_v4 h_clm_fixed_box_props
      h_clm_adaptive_layer_props h_clm_bank_small_ranges h_lem_8_1
  have hrules_marked :
      ∀ {n : ℕ} {d : Fin (n + 1) → ℝ}, d ∈ stdSimplex ℝ (Fin (n + 1)) →
      ∀ {r : ClmDFiniteLP.RegionRule}, r ∈ Proof_clm_d_main.paperRules → r.applies d →
      ∀ i : Fin (n + 1), 0 < d i → sec7Kappa (d i) * d i < r.curve (d i) →
        ∃ bUpper ∈ Set.Icc (r.curve (d i)) 1,
          meshTestPasses paperCostTable i d
            (fun π => sec7Control (d i) (predecessorMass d π.precedes i))
            bUpper (1 - bUpper) 1 :=
    fun {_ _} hd {_} hr happ i hi hκ =>
      Proof_clm_d_main.paperRules_marked_cont
        h_clm_d_frozen_price h_clm_v1 h_clm_v3 h_clm_v4 h_clm_fixed_box_props
        h_clm_adaptive_layer_props h_clm_rstar_majorizes
        (Proof_clm_d_main.lem71_marked_down h_lem_7_1)
        h_lem_8_1 h_lem_8_2
        (Proof_clm_d_main.v5_fixedBoxPassesPos h_clm_v5)
        (Proof_clm_d_main.v5_auxSegsPass h_clm_v5)
        hd hr happ i hi hκ
  obtain ⟨solveFn, _, hsolve_tm, hsolve_spec⟩ :=
    (h_clm_d_finite_lp Proof_clm_d_main.paperRules hrules_valid).2.2.2
  have hsolve_len : ∀ s : ClmDFiniteLP.SortedSimplexInput, (solveFn s).length = s.n + 1 :=
    fun s => (hsolve_spec s).1
  have hsolve_simp : ∀ s : ClmDFiniteLP.SortedSimplexInput,
      (fun k : Fin (s.n + 1) => (solveFn s).getD k.1 0) ∈ stdSimplex ℚ (Fin (s.n + 1)) :=
    fun s => (hsolve_spec s).2.1
  have hsolve_bounds : ∀ s : ClmDFiniteLP.SortedSimplexInput,
      ∀ k : Fin (s.n + 1),
        ClmDFiniteLP.delta * ((solveFn s).getD k.1 0 : ℝ) ≤ (s.p k : ℝ) ∧
        (s.p k : ℝ) ≤ ClmDFiniteLP.upperEnd Proof_clm_d_main.paperRules
          (fun j => ((solveFn s).getD j.1 0 : ℝ)) k :=
    fun s => (hsolve_spec s).2.2.2.2.1
  obtain ⟨lpSolve, r0CtrlEval, _, hr0_tm, hlp_feas, hr0_eq, hr0_sound⟩ := h_clm_d_controls.2.1
  have hbc : Proof_clm_d_main.BasicControlValid :=
    Proof_clm_d_main.basicControlValid_of_term h_clm_v1 h_clm_e1 h_clm_terminal_comparison
  have hsel_tm := Proof_clm_d_main.selFnOf_polyTime solveFn hsolve_len hsolve_tm
    Proof_clm_d_main.sortSimplex_polyTime Proof_clm_d_main.unsortVec_polyTime
  have heval_tm := Proof_clm_d_main.evalCtrlDispatch_polyTime r0CtrlEval
    h_clm_d_controls.1.2.1 hr0_tm h_clm_d_controls.2.2.2.1
  have hctrl_tm := Proof_clm_d_main.ctrlFnOf_polyTime hbc solveFn hsolve_simp r0CtrlEval
    hsel_tm Proof_clm_d_main.projSimplex_polyTime
    (Proof_clm_d_main.prepareCtrl_polyTime hbc) heval_tm Proof_clm_d_main.stripBra_polyTime
  refine ⟨Proof_clm_d_main.selFnOf solveFn,
    Proof_clm_d_main.ctrlFnOf hbc solveFn hsolve_simp r0CtrlEval,
    hsel_tm, hctrl_tm, ?_⟩
  exact Proof_clm_d_main.selFnOf_ctrlFnOf_correct
    Proof_clm_d_main.paperRules hrules_valid hrules_marked
    h_clm_v1 h_clm_e1 h_clm_e2 h_clm_e3 h_clm_dominant_vertex
    h_clm_terminal_comparison h_clm_5_3_automatic h_clm_z_eta_coincides_z0
    h_clm_special_lists_majorize h_lem_7_1 h_clm_d_controls hbc
    solveFn hsolve_simp hsolve_bounds lpSolve r0CtrlEval hlp_feas hr0_eq hr0_sound

end UL
