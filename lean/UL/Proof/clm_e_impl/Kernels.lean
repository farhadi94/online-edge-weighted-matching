import UL.Stmt.clm_e_impl
import UL.Stmt.clm_e_trajectory
import UL.Proof.clm_d_main.H2_MeshBridge
set_option autoImplicit false

/-! Discrete (rational, finitely supported) kernels of the Appendix E algorithm: the oracle's
rational action, the replay pairs, the gradient estimator, the multiplicative-weights planner and
the online chain. These are mathematical definitions; `Interface.lean` states how they relate to
`appEMeasAlg` on one side and to a cost-language program on the other. -/

namespace UL.Proof_clm_e_impl

open UL.ClmETrajectory

/-! ### Rational actions of the oracle -/

/-- `IsControl` only depends on the values on `[0, 1]`. -/
lemma isControl_congr {t x : ℝ} {Z Z' : ℝ → ℝ} (h : ∀ r ∈ Set.Icc (0 : ℝ) 1, Z r = Z' r)
    (hZ : IsControl t x Z) : IsControl t x Z' := by
  obtain ⟨⟨hc, hpl⟩, h0, h1, hd, hlb⟩ := hZ
  have hmesh : ∀ k : ℕ, k ≤ meshN → 0 ≤ meshPoint k ∧ meshPoint k ≤ 1 := by
    intro k hk
    have hk' : (k : ℝ) ≤ 20 := by exact_mod_cast hk
    unfold meshPoint meshN
    constructor
    · positivity
    · push_cast; rw [div_le_one (by norm_num)]; exact hk'
  refine ⟨⟨hc.congr fun r hr => (h r hr).symm, fun k hk => ?_⟩, ?_, ?_, fun k hk r hr => ?_,
    fun r hr => ?_⟩
  · obtain ⟨a, b, hab⟩ := hpl k hk
    refine ⟨a, b, fun r hr => ?_⟩
    rw [← h r ⟨(hmesh k hk.le).1.trans hr.1, hr.2.trans (hmesh (k + 1) hk).2⟩]
    exact hab r hr
  · rw [← h 0 (by simp)]; exact h0
  · rw [← h 1 (by simp)]; exact h1
  · have heq : Z =ᶠ[nhds r] Z' := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with u hu
      exact h u ⟨(hmesh k hk.le).1.trans hu.1.le, hu.2.le.trans (hmesh (k + 1) hk).2⟩
    rw [← heq.deriv_eq]; exact hd k hk r hr
  · rw [← h r hr]; exact hlb r hr

lemma evalRealControl_eq_evalRationalControl (z : Fin 21 → ℚ) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ClmDMain.evalRationalControl z r = evalRealControl z r :=
  Proof_clm_d_main.interpMesh_eq_meshInterp (fun k => (z k : ℝ)) hr.1 hr.2

lemma evalRealControl_id {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    evalRealControl (fun k => ((k.val : ℚ) / 20)) r = r := by
  rw [← evalRealControl_eq_evalRationalControl _ hr]
  unfold ClmDMain.evalRationalControl ClmDMain.interpMesh
  obtain ⟨h0, h1⟩ := hr
  split_ifs with h2 h3
  · have : r = 0 := le_antisymm h2 h0
    simp [this]
  · have : r = 1 := le_antisymm h1 h3
    simp [this]
  · push_cast; ring

/-- The rational all-dummy action (identity control at the dummy). -/
noncomputable def dummyRat (n : ℕ) : RatAction n where
  d i := if i = none then 1 else 0
  d_nonneg i := by split_ifs <;> norm_num
  d_sum := by simp
  Z i _ k := if i = none then (k.val : ℚ) / 20 else 0
  isControl i π hi := by
    have hi' : i = none := by by_contra h; simp [h] at hi
    subst hi'
    have h := (allDummyAction (n := n)).isControl none π (by simp [allDummyAction])
    have hd : (fun j : Option (Fin n) => (((if j = none then 1 else 0 : ℚ)) : ℝ)) =
        (allDummyAction (n := n)).d := by
      funext j; by_cases hj : j = none <;> simp [allDummyAction, hj]
    have h2 : (((if (none : Option (Fin n)) = none then 1 else 0 : ℚ)) : ℝ) =
        (allDummyAction (n := n)).d none := by simp [allDummyAction]
    rw [h2, hd]
    refine isControl_congr (fun r hr => ?_) h
    simp only [allDummyAction, if_true]
    exact (evalRealControl_id hr).symm

/-- What the planner chose at an arrival: `none` for the all-dummy action, `some y` for the
oracle's action at the rounded benchmark vector `y`. -/
abbrev Choice (n : ℕ) : Type := Option (Option (Fin n) → ℚ)

section Oracle

variable (selFn : ClmDAppE.selInTy.denote → List ℚ) (ctrlFn : ClmDAppE.ctrlInTy.denote → List ℚ)

/-- Rational action of the oracle at `y` (the dummy action if the specification fails). -/
noncomputable def ratOracle {n : ℕ} (y : Option (Fin n) → ℚ) : RatAction n :=
  open Classical in
  if h : ClmDAppE.AppDSpec (fun v => (y v : ℝ)) (ClmDAppE.oracleD selFn y)
      (ClmDAppE.oracleZ ctrlFn y) then
    { d := ClmDAppE.listToVec n (selFn (n, ClmDAppE.vecToList y))
      d_nonneg := fun i => by
        have := h.1.1 i; unfold ClmDAppE.oracleD at this; exact_mod_cast this
      d_sum := by
        have := h.1.2; unfold ClmDAppE.oracleD at this; exact_mod_cast this
      Z := fun v π => ClmDMain.ctrlOfList
        (ctrlFn ((n, ClmDAppE.vecToList y), (ClmDAppE.vertexIndex v, ClmDAppE.orderToList π)))
      isControl := fun v π hv => by
        refine isControl_congr (fun r hr => ?_) (h.2.1 v π (by
          unfold ClmDAppE.oracleD; exact_mod_cast hv))
        exact evalRealControl_eq_evalRationalControl _ hr }
  else dummyRat n

/-- Rational action of a choice. -/
noncomputable def ratAct {n : ℕ} : Choice n → RatAction n
  | none => dummyRat n
  | some y => ratOracle selFn ctrlFn y

/-- Selection-layer action of a choice, as used by `appEMeasAlg`. -/
noncomputable def selAct {n : ℕ} : Choice n → SelectionAction n
  | none => allDummyAction
  | some y => ClmDAppE.oracleAction selFn ctrlFn y

/-- Histories recorded by the planner: arrivals with choices. -/
abbrev CHist (n : ℕ) : Type := List (RatArrival n × Choice n)

noncomputable def ratH {n : ℕ} (h : CHist n) : List (RatArrival n × RatAction n) :=
  h.map fun p => (p.1, ratAct selFn ctrlFn p.2)

noncomputable def selH {n : ℕ} (h : CHist n) : List (Arrival n × SelectionAction n) :=
  h.map fun p => (p.1.toArrival, selAct selFn ctrlFn p.2)

/-! ### Rational cost table -/

/-- Rational version of `exposureInterp`. -/
def expoInterpQ (g : Fin 12 → ℚ) (q : ℚ) : ℚ :=
  if q ≤ exposureKnotsQ 0 then g 0
  else if exposureKnotsQ 11 ≤ q then g 11
  else
    ∑ j : Fin 11,
      if exposureKnotsQ j.castSucc ≤ q ∧ q < exposureKnotsQ j.succ then
        (1 - (q - exposureKnotsQ j.castSucc) /
            (exposureKnotsQ j.succ - exposureKnotsQ j.castSucc)) * g j.castSucc +
          (q - exposureKnotsQ j.castSucc) /
            (exposureKnotsQ j.succ - exposureKnotsQ j.castSucc) * g j.succ
      else 0

/-- `F_{τ, e, q}(v)` at rational arguments. -/
def tabQ (τ : Fin 4) (e : Fin 2) (q v : ℚ) : ℚ :=
  expoInterpQ (fun j => evalRatControl (paperEntry τ e j) v) q

/-- `a_q` at a rational argument. -/
def baseQ (q : ℚ) : ℚ := expoInterpQ paperBaseline q

/-! ### The discrete gradient estimator -/

/-- All weights offered so far. -/
def offers {n : ℕ} (h : CHist n) (a : RatArrival n) : List ℚ :=
  (h.map Prod.fst ++ [a]).flatMap fun b => List.ofFn b.weight

/-- Largest offered weight. -/
def VQ {n : ℕ} (h : CHist n) (a : RatArrival n) : ℚ := (offers h a).foldr max 0

/-- A common denominator of the offered weights. -/
def offerDen {n : ℕ} (h : CHist n) (a : RatArrival n) : ℕ := ((offers h a).map Rat.den).prod

/-- Right endpoint of the offer interval containing the point `r / D`. -/
def levelOf {n : ℕ} (h : CHist n) (a : RatArrival n) (r : ℕ) : ℚ :=
  ((offers h a).filter fun u => decide ((r : ℚ) < offerDen h a * u)).foldr min (VQ h a)

/-- Discrete level: an offer interval with probability proportional to its length, represented by
its right endpoint. -/
noncomputable def levelPMF {n : ℕ} (h : CHist n) (a : RatArrival n) : PMF ℚ :=
  (CostModel.uniformNat ((offerDen h a : ℚ) * VQ h a).num.toNat).map (levelOf h a)

/-- One replay of the past followed by the trial action: the states before and after it. -/
noncomputable def replayPMF {n : ℕ} (h : CHist n) (a : RatArrival n) (c : Choice n) :
    PMF (SimState n × SimState n) :=
  (simRun n (ratH selFn ctrlFn h)).bind fun s =>
    (simStep s a (ratAct selFn ctrlFn c)).map fun s' => (s, s')

/-- `r` independent samples. -/
noncomputable def iidList {α : Type} (p : PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | r + 1 => (iidList p r).bind fun l => p.map fun x => l ++ [x]

/-- Mean of a list (`0` if empty). -/
def meanQ (l : List ℚ) : ℚ := l.sum / l.length

/-- Empirical level-`w` potential of vertex `i` over sampled states. -/
noncomputable def potQ {n : ℕ} (l : List (SimState n)) (i : Option (Fin n)) (w : ℚ) : ℚ :=
  match i with
  | none => 0
  | some _ =>
    (rivalsOf i).sup'
      ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
      (fun B => meanQ (l.map fun s =>
        tabQ (s.order.keyClass (.base i)) (rivalIndicator s.order.precedes B (.base i))
          (simExposure s i w) (simCoverage s i w))) -
      meanQ (l.map fun s => baseQ (simExposure s i w) * simIndepCoverage s i w)

/-- Empirical gradient integrand over the sampled replays. -/
noncomputable def YQ {n : ℕ} (h : CHist n) (a : RatArrival n) (w : ℚ)
    (l : List (SimState n × SimState n)) (i : Option (Fin n)) : ℚ :=
  max (potQ (l.map Prod.fst) i w) (potQ (l.map Prod.snd) i w) -
    appEGammaQ * ratVertexWeight a i / VQ h a

/-- The multilevel estimator from its samples. -/
noncomputable def ghatQ {n : ℕ} (h : CHist n) (a : RatArrival n) (L : ℕ) (k : Fin (L + 1))
    (w : ℚ) (l : List (SimState n × SimState n)) (i : Option (Fin n)) : ℚ :=
  if k.val = 0 then YQ h a w (l.take 1) i / gradEstKProbQ L k
  else (YQ h a w (l.take (2 ^ k.val)) i - YQ h a w (l.take (2 ^ (k.val - 1))) i) /
    gradEstKProbQ L k

/-- Discrete law of the gradient estimator for trial choice `c`. -/
noncomputable def ghatPMF {n : ℕ} (h : CHist n) (a : RatArrival n) (B : ℕ) (c : Choice n) :
    PMF (Option (Fin n) → ℚ) :=
  (levelPMF h a).bind fun w => (gradEstKPMF (gradEstL n B)).bind fun k =>
    (iidList (replayPMF selFn ctrlFn h a c) (2 ^ k.val)).map fun l =>
      ghatQ h a (gradEstL n B) k w l

/-! ### The discrete planner -/

/-- Rounded benchmark vector of rational multiplicative weights. -/
noncomputable def yOf {n : ℕ} (B : ℕ) (W : Option (Fin n) → ℚ) : Option (Fin n) → ℚ :=
  mwRoundVecQ n B (mwNormalize fun i => (W i : ℝ))

/-- Rational multiplicative-weights update. -/
def updQ {n : ℕ} (B : ℕ) (W g : Option (Fin n) → ℚ) : Option (Fin n) → ℚ :=
  fun i => W i * (1 - mwEtaQ n B * g i + mwEtaQ n B ^ 2 * g i ^ 2)

/-- Law of the multiplicative weights after `h` steps. -/
noncomputable def weightsPMF {n : ℕ} (hist : CHist n) (a : RatArrival n) (B : ℕ) :
    ℕ → PMF (Option (Fin n) → ℚ)
  | 0 => PMF.pure fun _ => 1
  | t + 1 => (weightsPMF hist a B t).bind fun W =>
      (ghatPMF selFn ctrlFn hist a B (some (yOf B W))).map (updQ B W)

/-- The parameter `B` at accuracy `1/m`. -/
def Bm (m j : ℕ) : ℕ := 12 * j * (1 + Nat.log 2 j) ^ 2 * m

/-- Law of the planner's choice at arrival `a` after `hist`, at accuracy `1/m`. -/
noncomputable def planPMF {n : ℕ} (m : ℕ) (hist : CHist n) (a : RatArrival n) : PMF (Choice n) :=
  if 0 < VQ hist a then
    (CostModel.uniformNat (mwSteps n (Bm m (hist.length + 1)))).bind fun t =>
      (weightsPMF selFn ctrlFn hist a (Bm m (hist.length + 1)) t).map fun W =>
        some (yOf (Bm m (hist.length + 1)) W)
  else PMF.pure none

/-! ### The online chain -/

/-- Configuration between arrivals: the planner's history and the real simulated state. -/
abbrev Cfg (n : ℕ) : Type := CHist n × SimState n

/-- One arrival: plan, then run the selection layer; returns the winner and new configuration. -/
noncomputable def stepPMF {n : ℕ} (m : ℕ) (x : Cfg n) (a : RatArrival n) :
    PMF (Option (Option (Fin n)) × Cfg n) :=
  (planPMF selFn ctrlFn m x.1 a).bind fun c =>
    (simSampleWinner x.2 (ratAct selFn ctrlFn c)).map fun J =>
      (J, (x.1 ++ [(a, c)], simUpdateState x.2 a (ratAct selFn ctrlFn c) J))

/-- Law of the configuration after the arrivals `as` from configuration `x`. -/
noncomputable def chainFrom {n : ℕ} (m : ℕ) : Cfg n → List (RatArrival n) → PMF (Cfg n)
  | x, [] => PMF.pure x
  | x, a :: as => (stepPMF selFn ctrlFn m x a).bind fun r => chainFrom m r.2 as

/-- Initial configuration. -/
noncomputable def initPMF (n : ℕ) : PMF (Cfg n) := (simInit n).map fun s => ([], s)

/-- Law of the configuration after the arrivals `as`. -/
noncomputable def chain {n : ℕ} (m : ℕ) (as : List (RatArrival n)) : PMF (Cfg n) :=
  (initPMF n).bind fun x => chainFrom selFn ctrlFn m x as

/-- Total value held by a simulated state. -/
def simValue {n : ℕ} (s : SimState n) : ℝ := ∑ i : Fin n, ((s.vertex (some i)).value : ℝ)

end Oracle

/-- Conversion of the cost model's rational arrivals. -/
def toT {n : ℕ} (a : CostModel.RatArrival n) : RatArrival n := ⟨a.weight, a.weight_nonneg⟩

end UL.Proof_clm_e_impl
