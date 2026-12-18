import UL.Proof.clm_e_impl.WeightsData
set_option autoImplicit false

/-! The multiplicative-weights loop and the planner as polynomial-cost kernels, and their laws. -/

namespace UL.Proof_clm_e_impl

open UL.CostModel hiding RatArrival
open UL.ClmETrajectory (SimState RatArrival ratVertexWeight simRun simStep)
open UL.Proof_clm_d_finite_lp.Race4

/-- Planner input: `(((n, history), weights), (B, unary bound))`. -/
abbrev tPl : Ty := .prod (.prod tRun tL) (.prod .nat tU)

/-- Trial arrival from a benchmark vector and the oracle's answer. -/
def mkTrial (x : tPl.denote) (y ds : List ℚ) : tG.denote :=
  ((x.1.1, (x.1.2, (y, dVec x.1.1.1.length ds))), x.2)

/-- Benchmark vector of the current weights. -/
def yCur (x : tPl.denote) (Wt : List ℚ) : List ℚ := yLst (x.1.1.1.length * x.2.1) Wt

section
variable (selFn : SelFn) (ctrlFn : CtrlFn)

/-- One round: best response, gradient estimate, update. -/
noncomputable def roundD (x : tPl.denote) (Wt : List ℚ) : PMF (List ℚ) :=
  (estD ctrlFn (mkTrial x (yCur x Wt) (selFn (x.1.1.1.length, yCur x Wt)))).map fun g =>
    updN x.1.1.1.length x.2.1 Wt g

/-- Number of rounds. -/
def TN (x : tPl.denote) : ℕ := HN x.1.1.1.length * CN x.1.1.1.length x.2.1 * (x.2.1 * x.2.1)

/-- The planner's benchmark vector. -/
noncomputable def planD (x : tPl.denote) : PMF (List ℚ) :=
  (CostModel.uniformNat (TN x)).bind fun t =>
    (foldK (fun Wt (_ : Unit) => roundD selFn ctrlFn x Wt)
      ((List.range (x.1.1.1.length + 1)).map fun _ => 1) (unary x.2.2 t)).map (yCur x)

variable {n : ℕ}

/-- Encoded planner input. -/
noncomputable def encPl (h : CHist n) (a : RatArrival n) (B : ℕ) (W : List Unit) : tPl.denote :=
  (((units n, encH selFn ctrlFn h), wsL a), (B, W))

/-- Planner inputs met along a run. -/
def PlDom (x : tPl.denote) : Prop :=
  ∃ (n : ℕ) (h : CHist n) (a : RatArrival n) (B : ℕ) (W : List Unit), ValidHist h ∧ 0 < B ∧
    0 < VQ h a ∧ 2 ^ gradEstL n B ≤ W.length ∧ mwSteps n B ≤ W.length ∧
    x = encPl selFn ctrlFn h a B W

lemma mkTrial_eq (hspec : ClmDAppE.OracleSpec selFn ctrlFn) (h : CHist n) (a : RatArrival n)
    {B : ℕ} (hB : 0 < B) (W : List Unit) {Wt : Option (Fin n) → ℚ} (hWt : ∀ v, 0 < Wt v) :
    yCur (encPl selFn ctrlFn h a B W) (gL Wt) = gL (yOf B Wt) ∧
    mkTrial (encPl selFn ctrlFn h a B W) (gL (yOf B Wt)) (selFn (n, gL (yOf B Wt))) =
      encG selFn ctrlFn h a (some (yOf B Wt)) B W := by
  have e4 : List.length (α := Unit) (encPl selFn ctrlFn h a B W).1.1.1 = n := List.length_replicate
  constructor
  · unfold yCur; rw [e4]; exact yLst_eq hWt
  · have hd : dVec n (selFn (n, gL (yOf B Wt))) = dL selFn ctrlFn (some (yOf B Wt)) := by
      have h1 : dL selFn ctrlFn (some (yOf B Wt)) =
          gL (ratOracle selFn ctrlFn (yOf B Wt)).d := rfl
      rw [dVec_eq, h1, (ratOracle_Z selFn ctrlFn hspec (yOf_valid hB hWt)).2, vecToList_eq]
    have hy : gL (yOf B Wt) = yL (some (yOf B Wt)) := (vecToList_eq _).symm
    unfold mkTrial
    rw [e4, hd, hy]; rfl

lemma roundD_law (hspec : ClmDAppE.OracleSpec selFn ctrlFn) {h : CHist n} (hv : ValidHist h)
    (a : RatArrival n) (hV : 0 < VQ h a) {B : ℕ} (hB : 0 < B) {W : List Unit}
    (hW : 2 ^ gradEstL n B ≤ W.length) {Wt : Option (Fin n) → ℚ} (hWt : ∀ v, 0 < Wt v) :
    roundD selFn ctrlFn (encPl selFn ctrlFn h a B W) (gL Wt) =
      ((ghatPMF selFn ctrlFn h a B (some (yOf B Wt))).map (updQ B Wt)).map gL := by
  have e4 : List.length (α := Unit) (encPl selFn ctrlFn h a B W).1.1.1 = n := List.length_replicate
  obtain ⟨h1, h2⟩ := mkTrial_eq selFn ctrlFn hspec h a hB W hWt
  unfold roundD
  rw [h1, e4, h2, estD_law ctrlFn selFn hspec hv a (yOf_valid hB hWt) hV hB hW, PMF.map_comp,
    PMF.map_comp]
  congr 1; funext g
  simp only [Function.comp]
  change updN n B (gL Wt) (gL g) = _
  rw [updN_eq n hB, updLst_eq]

lemma weights_pos (h : CHist n) (a : RatArrival n) (B : ℕ) : ∀ t,
    ∀ Wt ∈ (weightsPMF selFn ctrlFn h a B t).support, ∀ v, 0 < Wt v
  | 0, Wt, hWt, v => by
      simp only [weightsPMF, PMF.support_pure, Set.mem_singleton_iff] at hWt; subst hWt; norm_num
  | t + 1, Wt, hWt, v => by
      simp only [weightsPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hWt
      obtain ⟨Wt0, h0, g, -, rfl⟩ := hWt
      exact updQ_pos (weights_pos h a B t Wt0 h0) g v

lemma weightsD_law (hspec : ClmDAppE.OracleSpec selFn ctrlFn) {h : CHist n} (hv : ValidHist h)
    (a : RatArrival n) (hV : 0 < VQ h a) {B : ℕ} (hB : 0 < B) {W : List Unit}
    (hW : 2 ^ gradEstL n B ≤ W.length) : ∀ t,
    foldK (fun Wt (_ : Unit) => roundD selFn ctrlFn (encPl selFn ctrlFn h a B W) Wt)
      ((List.range (n + 1)).map fun _ => 1) (units t) =
      (weightsPMF selFn ctrlFn h a B t).map gL
  | 0 => by
      simp only [units, List.replicate_zero, foldK, weightsPMF, PMF.pure_map]
      rw [range_verts, List.map_map]; rfl
  | t + 1 => by
      rw [units, List.replicate_succ', foldK_append, ← units, weightsD_law hspec hv a hV hB hW t,
        PMF.bind_map, weightsPMF, PMF.map_bind]
      refine PMF.ext fun z => ?_
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun Wt => ?_
      by_cases hWt : Wt ∈ (weightsPMF selFn ctrlFn h a B t).support
      · congr 1
        exact congrFun (congrArg DFunLike.coe (roundD_law selFn ctrlFn hspec hv a hV hB hW
          (weights_pos selFn ctrlFn h a B t Wt hWt))) z
      · rw [(PMF.apply_eq_zero_iff _ _).2 hWt, zero_mul, zero_mul]

theorem planD_law (hspec : ClmDAppE.OracleSpec selFn ctrlFn) {h : CHist n} (hv : ValidHist h)
    (a : RatArrival n) (hV : 0 < VQ h a) {B : ℕ} (hB : 0 < B) {W : List Unit}
    (hW : 2 ^ gradEstL n B ≤ W.length) (hT : mwSteps n B ≤ W.length) :
    planD selFn ctrlFn (encPl selFn ctrlFn h a B W) =
      (CostModel.uniformNat (mwSteps n B)).bind fun t =>
        (weightsPMF selFn ctrlFn h a B t).map fun Wt => gL (yOf B Wt) := by
  have e4 : List.length (α := Unit) (encPl selFn ctrlFn h a B W).1.1.1 = n := List.length_replicate
  have hTN : TN (encPl selFn ctrlFn h a B W) = mwSteps n B := by
    unfold TN; rw [e4]
    change HN n * CN n B * (B * B) = _
    unfold mwSteps; rw [HN_eq, CN_eq n hB, pow_two]
  unfold planD
  rw [hTN, e4]
  refine PMF.ext fun z => ?_
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun t => ?_
  by_cases ht : t < mwSteps n B
  swap
  · rw [uniformNat_apply (Proof_clm_e_poly_time.PayoffInfra.mwSteps_pos n B hB), if_neg ht, zero_mul, zero_mul]
  congr 1
  have hu : unary (encPl selFn ctrlFn h a B W).2.2 t = units t := unary_eq (ht.le.trans hT)
  rw [hu, weightsD_law selFn ctrlFn hspec hv a hV hB hW t, PMF.map_comp, PMF.map_apply,
    PMF.map_apply]
  refine tsum_congr fun Wt => ?_
  by_cases hWt : Wt ∈ (weightsPMF selFn ctrlFn h a B t).support
  · have h1 := (mkTrial_eq selFn ctrlFn hspec h a hB W (weights_pos selFn ctrlFn h a B t Wt hWt)).1
    simp only [Function.comp, h1]
    congr
  · rw [(PMF.apply_eq_zero_iff _ _).2 hWt]; simp

end

end UL.Proof_clm_e_impl
