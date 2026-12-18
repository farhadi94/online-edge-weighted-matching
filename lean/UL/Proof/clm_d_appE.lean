import UL.Stmt.clm_d_appE
import UL.Stmt.clm_d_frozen_price
import UL.Stmt.clm_d_finite_lp
import UL.Stmt.clm_d_controls
import UL.Stmt.clm_v1
import UL.Stmt.clm_v3
import UL.Stmt.clm_v4
import UL.Stmt.clm_5_3_automatic
import UL.Stmt.clm_fixed_box_props
import UL.Stmt.clm_bank_small_ranges
import UL.Stmt.clm_adaptive_layer_props
import UL.Stmt.clm_rstar_majorizes
import UL.Stmt.clm_z_eta_coincides_z0
import UL.Stmt.clm_special_lists_majorize
import UL.Stmt.lem_8_1
import UL.Stmt.clm_e1_hi
import UL.Stmt.clm_e2_hi
import UL.Stmt.clm_e3_hi
import UL.Stmt.clm_dominant_vertex_hi
import UL.Stmt.clm_terminal_comparison_hi
import UL.Stmt.lem_7_1_hi
import UL.Stmt.lem_8_2_hi
import UL.Stmt.clm_v5_hi
import UL.Proof.clm_d_main.H3_AlgoSpec
import UL.Proof.clm_d_main.H4a_TM2IO
import UL.Proof.clm_d_main.H4b_TM2Glue
import UL.Proof.clm_d_main.H4c_TM2Sort
import UL.Proof.clm_d_main.H4d_TM2Prep
import UL.Proof.clm_d_main.H5_V4V5Bridge
import UL.Proof.clm_d_main.H6_Regions
import UL.Proof.clm_d_main.H7_ControlsCorrect
import UL.Proof.clm_d_appE.Transfer
import UL.Proof.clm_d_appE.ControlValid
import UL.Proof.clm_d_appE.Inputs
set_option autoImplicit false

namespace UL

/-- **Appendix D at `γ = 0.60001`.**  Same algorithm and same proof as `P_clm_d_main`, with every
mesh test taken at `0.60001`; the Turing machines are turned into programs of the cost language
by `UL/Proof/clm_d_appE/Inputs.lean`. -/
theorem P_clm_d_appE (h_clm_d_frozen_price : S_clm_d_frozen_price)
    (h_clm_d_finite_lp : S_clm_d_finite_lp) (h_clm_d_controls : S_clm_d_controls)
    (h_clm_v1 : S_clm_v1) (h_clm_v3 : S_clm_v3) (h_clm_v4 : S_clm_v4)
    (h_clm_e1_hi : S_clm_e1_hi) (h_clm_e2_hi : S_clm_e2_hi) (h_clm_e3_hi : S_clm_e3_hi)
    (h_clm_dominant_vertex_hi : S_clm_dominant_vertex_hi)
    (h_clm_terminal_comparison_hi : S_clm_terminal_comparison_hi)
    (h_clm_5_3_automatic : S_clm_5_3_automatic)
    (h_clm_fixed_box_props : S_clm_fixed_box_props)
    (h_clm_bank_small_ranges : S_clm_bank_small_ranges)
    (h_clm_adaptive_layer_props : S_clm_adaptive_layer_props)
    (h_clm_rstar_majorizes : S_clm_rstar_majorizes)
    (h_clm_z_eta_coincides_z0 : S_clm_z_eta_coincides_z0)
    (h_clm_special_lists_majorize : S_clm_special_lists_majorize)
    (h_lem_8_1 : S_lem_8_1) (h_lem_8_2_hi : S_lem_8_2_hi) (h_lem_7_1_hi : S_lem_7_1_hi)
    (h_clm_v5_hi : S_clm_v5_hi) : S_clm_d_appE := by
  have hrules_valid : ClmDFiniteLP.ValidRegionCollection Proof_clm_d_main.paperRules :=
    Proof_clm_d_main.paperRules_valid
      h_clm_d_frozen_price h_clm_v3 h_clm_v4 h_clm_fixed_box_props
      h_clm_adaptive_layer_props h_clm_bank_small_ranges h_lem_8_1
  have hrules_marked :
      ∀ {n : ℕ} {d : Fin (n + 1) → ℝ}, d ∈ stdSimplex ℝ (Fin (n + 1)) →
      ∀ {r : ClmDFiniteLP.RegionRule}, r ∈ Proof_clm_d_main.paperRules → r.applies d →
      ∀ i : Fin (n + 1), 0 < d i → sec7Kappa (d i) * d i < r.curve (d i) →
        ∃ bUpper ∈ Set.Icc (r.curve (d i)) 1,
          meshTestPassesWithGamma appEGamma paperCostTable i d
            (fun π => sec7Control (d i) (predecessorMass d π.precedes i))
            bUpper (1 - bUpper) 1 :=
    fun {_ _} hd {_} hr happ i hi hκ =>
      AppE.Proof_clm_d_main.paperRules_marked_cont
        h_clm_d_frozen_price h_clm_v1 h_clm_v3 h_clm_v4 h_clm_fixed_box_props
        h_clm_adaptive_layer_props h_clm_rstar_majorizes
        (AppE.Proof_clm_d_main.lem71_marked_down h_lem_7_1_hi)
        h_lem_8_1 h_lem_8_2_hi
        (AppE.Proof_clm_d_main.v5_fixedBoxPassesPos h_clm_v5_hi)
        (AppE.Proof_clm_d_main.v5_auxSegsPass h_clm_v5_hi)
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
    AppE.Proof_clm_d_main.basicControlValid_of_term h_clm_v1 h_clm_e1_hi
      h_clm_terminal_comparison_hi
  have hsel_tm := Proof_clm_d_main.selFnOf_polyTime solveFn hsolve_len hsolve_tm
    Proof_clm_d_main.sortSimplex_polyTime Proof_clm_d_main.unsortVec_polyTime
  have heval_tm := Proof_clm_d_main.evalCtrlDispatch_polyTime r0CtrlEval
    h_clm_d_controls.1.2.1 hr0_tm h_clm_d_controls.2.2.2.1
  have hctrl_tm := Proof_clm_d_main.ctrlFnOf_polyTime hbc solveFn hsolve_simp r0CtrlEval
    hsel_tm Proof_clm_d_main.projSimplex_polyTime
    (Proof_clm_d_main.prepareCtrl_polyTime hbc) heval_tm Proof_clm_d_main.stripBra_polyTime
  -- the two oracles as programs
  obtain ⟨sel, selFn, C₁, k₁, hsel, hselFn⟩ := Proof_clm_d_appE.sel_program _ hsel_tm
  obtain ⟨ctrl, ctrlFn, C₂, k₂, hctrl, hctrlFn⟩ := Proof_clm_d_appE.ctrl_program _ hctrl_tm
  have hmono : ∀ {C C' k k' : ℕ} (s : ℕ), C ≤ C' → k ≤ k' →
      C * (s + 1) ^ k ≤ C' * (s + 1) ^ k' := fun s hC hk =>
    Nat.mul_le_mul hC (Nat.pow_le_pow_right (by omega) hk)
  refine ⟨sel, ctrl, selFn, ctrlFn, max C₁ C₂, max k₁ k₂, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨c, h1, h2, h3⟩ := hsel x
    exact ⟨c, h1, h2.trans (hmono _ (le_max_left _ _) (le_max_left _ _)),
      h3.trans (hmono _ (le_max_left _ _) (le_max_left _ _))⟩
  · intro x
    obtain ⟨c, h1, h2, h3⟩ := hctrl x
    exact ⟨c, h1, h2.trans (hmono _ (le_max_right _ _) (le_max_right _ _)),
      h3.trans (hmono _ (le_max_right _ _) (le_max_right _ _))⟩
  intro n p hnn hsum
  set inp : ClmDMain.SimplexInput := ⟨n, p, hnn, hsum⟩ with hinp
  have hspec := AppE.Proof_clm_d_main.selFnOf_ctrlFnOf_on
    Proof_clm_d_main.paperRules hrules_valid hrules_marked
    h_clm_v1 h_clm_e1_hi h_clm_e2_hi h_clm_e3_hi h_clm_dominant_vertex_hi
    h_clm_terminal_comparison_hi h_clm_5_3_automatic h_clm_z_eta_coincides_z0
    h_clm_special_lists_majorize h_lem_7_1_hi h_clm_d_controls hbc
    solveFn hsolve_simp hsolve_bounds lpSolve r0CtrlEval hlp_feas hr0_eq hr0_sound n p hnn hsum
  dsimp only at hspec
  obtain ⟨hlen, hdnn, hdsum, hctl, htests⟩ := hspec
  set dL := Proof_clm_d_main.selFnOf solveFn ⟨n, p, hnn, hsum⟩ with hdL
  set cF := Proof_clm_d_main.ctrlFnOf hbc solveFn hsolve_simp r0CtrlEval with hcF
  have hsel_eq : selFn (n, ClmDAppE.vecToList p) = dL := hselFn inp
  have hne : dL ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen
  have hD : ClmDAppE.oracleD selFn p = fun v => (ClmDMain.vecOfList n dL v : ℝ) := by
    funext v
    simp only [ClmDAppE.oracleD, hsel_eq, Proof_clm_d_appE.listToVec_eq n dL hne]
  have hZ : ∀ v π, ClmDAppE.oracleZ ctrlFn p v π = ClmDMain.evalRationalControl
      (ClmDMain.ctrlOfList (cF ⟨inp, v, Proof_clm_d_main.ofULOrder π⟩)) := by
    intro v π
    have h := hctrlFn ⟨inp, v, Proof_clm_d_main.ofULOrder π⟩
    funext r
    exact congrArg (fun l => ClmDMain.evalRationalControl (ClmDMain.ctrlOfList l) r) h
  refine ⟨?_, ?_, ?_⟩
  · rw [hD]
    refine ⟨fun v => ?_, ?_⟩
    · show (0 : ℝ) ≤ (ClmDMain.vecOfList n dL v : ℝ)
      exact_mod_cast hdnn v
    · show ∑ v, (ClmDMain.vecOfList n dL v : ℝ) = 1
      exact_mod_cast hdsum
  · intro v π hv
    rw [hD] at hv ⊢
    have hv' : 0 < ClmDMain.vecOfList n dL v := by
      have hv1 : (0 : ℝ) < (ClmDMain.vecOfList n dL v : ℝ) := hv
      exact_mod_cast hv1
    have h := Proof_clm_d_appE.isControl_of_isRationalControl
      ((hctl v (Proof_clm_d_main.ofULOrder π)).2 hv')
    rw [hZ]
    have hx : ((ClmDMain.predecessorMassRat (ClmDMain.vecOfList n dL)
        (Proof_clm_d_main.ofULOrder π) v : ℚ) : ℝ) =
        alg1PredMass (fun v => (ClmDMain.vecOfList n dL v : ℝ)) π v := by
      unfold ClmDMain.predecessorMassRat alg1PredMass
      push_cast
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [Proof_clm_d_main.ofULOrder]
      split_ifs <;> simp
    rw [hx] at h
    exact h
  · intro i
    rw [hD]
    refine ⟨fun h0 => ?_, fun hpos s hs σ hσ => ?_⟩
    · have h0' : ClmDMain.vecOfList n dL (some i) = 0 := by
        have h1 : (ClmDMain.vecOfList n dL (some i) : ℝ) = 0 := h0
        exact_mod_cast h1
      have := (htests i).1 h0'
      simp only [this, Rat.cast_zero]
    · have hpos' : 0 < ClmDMain.vecOfList n dL (some i) := by
        have h1 : (0 : ℝ) < (ClmDMain.vecOfList n dL (some i) : ℝ) := hpos
        exact_mod_cast h1
      have hs' : s = 0 ∨ s = 1 - (p (some i) : ℝ) := by simpa using hs
      have key : ∀ σb : Bool, meshTestPassesWithGamma appEGamma paperCostTable (some i)
          (fun v => (ClmDMain.vecOfList n dL v : ℝ)) (ClmDAppE.oracleZ ctrlFn p (some i))
          (p (some i) : ℝ) s (if σb then 1 else 0) := by
        intro σb
        have h := Proof_clm_d_main.meshTestPasses_of_passesMeshTestsOn _ _ _ _ _ _ _
          ((htests i).2 hpos' s hs' σb)
        refine (AppE.Proof_clm_d_main.meshTestPasses_congr_Z (fun π r hr => ?_)).mp h
        rw [hZ]
        exact (Proof_clm_d_main.evalRationalControl_eq _ hr.1 hr.2).symm
      have hσ' : σ = 0 ∨ σ = 1 := by simpa using hσ
      rcases hσ' with rfl | rfl
      · simpa using key false
      · simpa using key true

end UL
