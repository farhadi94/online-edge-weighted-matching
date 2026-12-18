import UL.Proof.clm_e_impl.Kernels
import UL.Proof.clm_e_impl.Expect
import UL.Proof.clm_e_impl.Law
import UL.Proof.clm_e_impl.CostCalculus
import UL.Proof.clm_e_poly_time.Telescope
set_option autoImplicit false

/-! Interface of the proof of `S_clm_e_impl`: three statements and the proof that they imply it.

* `PlannerLaw` (lemmas 1-3): the discrete planner has the law of the planner of Definition E.3;
* `SelectionValue` (lemma 4): expected retained value of the selection layer after a history;
* `ProgramStep` (lemmas 5-7): a cost-language program realizes one step of the discrete chain with
  polynomial cost. -/

namespace UL.Proof_clm_e_impl

open MeasureTheory UL.ClmETrajectory
open UL.Proof_clm_e_poly_time.Telescope
open scoped ENNReal

abbrev SelFn : Type := ClmDAppE.selInTy.denote → List ℚ
abbrev CtrlFn : Type := ClmDAppE.ctrlInTy.denote → List ℚ

/-- The discrete planner realizes the mixture of `appEPick` at accuracy `1/m`. -/
def PlannerLaw : Prop :=
  ∀ (selFn : SelFn) (ctrlFn : CtrlFn), ClmDAppE.OracleSpec selFn ctrlFn →
    ∀ (m : ℕ) (hm : 0 < m) (n : ℕ) (h : CHist n) (a : RatArrival n) (F : SelectionAction n → ℝ),
      FinSupp (planPMF selFn ctrlFn m h a) ∧
      (let mix := appEPick (1 / (m : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr hm))
          (ClmDAppE.oracleAction selFn ctrlFn) (selH selFn ctrlFn h) a.toArrival
       ∑ k : Fin mix.K, mix.weights k * F (mix.actions k) =
        E (planPMF selFn ctrlFn m h a) fun c => F (selAct selFn ctrlFn c))

/-- Expected value of the selection layer after a history, via the discrete simulation. -/
def SelectionValue : Prop :=
  ∀ (selFn : SelFn) (ctrlFn : CtrlFn) (n : ℕ) (h : CHist n),
    histVal (selH selFn ctrlFn h) = E (simRun n (ratH selFn ctrlFn h)) simValue

/-- A program of the cost language realizes the discrete chain, with cost polynomial in the input
size and `m`, uniformly in `m`. `enc` encodes configurations as memories, `encJ` winners as
decisions. The step is only specified on configurations reachable along the given input. -/
def ProgramStep : Prop :=
  ∀ (sel : CostModel.Prog ClmDAppE.selInTy (.list .rat))
    (ctrl : CostModel.Prog ClmDAppE.ctrlInTy (.list .rat)) (selFn : SelFn) (ctrlFn : CtrlFn)
    (Cd kd : ℕ),
    sel.Computes selFn (fun s => Cd * (s + 1) ^ kd) →
    ctrl.Computes ctrlFn (fun s => Cd * (s + 1) ^ kd) →
    ClmDAppE.OracleSpec selFn ctrlFn →
    ∃ C k : ℕ, ∀ m : ℕ, 0 < m → ∃ P : CostModel.OnlineProg, ∀ n : ℕ,
      ∃ (enc : Cfg n → P.Mem.denote)
        (encJ : Option (Option (Fin n)) → CostModel.decisionTy.denote),
        (∀ J, CostModel.decodeDecision n (encJ J) = J.join) ∧
        (P.init.run n).law = (initPMF n).map enc ∧
        ∀ input : List (CostModel.RatArrival n),
          Bnd (P.init.run n) (C * (CostModel.inputBitSize n input + m) ^ k) (fun _ => True) ∧
          ∀ (pre : List (CostModel.RatArrival n)) (a : CostModel.RatArrival n)
            (post : List (CostModel.RatArrival n)), input = pre ++ a :: post →
            ∀ x ∈ (chain selFn ctrlFn m (pre.map toT)).support,
              (P.step.run (enc x, a.weights)).law =
                (stepPMF selFn ctrlFn m x (toT a)).map (fun r => (encJ r.1, enc r.2)) ∧
              Bnd (P.step.run (enc x, a.weights)) (C * (CostModel.inputBitSize n input + m) ^ k)
                (fun _ => True)

/-! ### Value of the Appendix E algorithm as an expectation over the chain -/

section Chain

variable (selFn : SelFn) (ctrlFn : CtrlFn)

lemma chainFrom_append {n : ℕ} (m : ℕ) (as bs : List (RatArrival n)) :
    ∀ x : Cfg n, chainFrom selFn ctrlFn m x (as ++ bs) =
      (chainFrom selFn ctrlFn m x as).bind fun y => chainFrom selFn ctrlFn m y bs := by
  induction as with
  | nil => intro x; simp [chainFrom]
  | cons a as ih =>
    intro x
    simp only [List.cons_append, chainFrom, PMF.bind_bind]
    congr 1; funext r; exact ih r.2

lemma chain_append_singleton {n : ℕ} (m : ℕ) (as : List (RatArrival n)) (a : RatArrival n) :
    chain selFn ctrlFn m (as ++ [a]) =
      (chain selFn ctrlFn m as).bind fun y => (stepPMF selFn ctrlFn m y a).map Prod.snd := by
  unfold chain
  rw [PMF.bind_bind]
  congr 1; funext x
  rw [chainFrom_append]
  congr 1

/-- Law of the planner's history alone. -/
noncomputable def histPMF {n : ℕ} (m : ℕ) (as : List (RatArrival n)) : PMF (CHist n) :=
  as.foldl (fun p a => p.bind fun h => (planPMF selFn ctrlFn m h a).map fun c => h ++ [(a, c)])
    (PMF.pure [])

lemma histPMF_append_singleton {n : ℕ} (m : ℕ) (as : List (RatArrival n)) (a : RatArrival n) :
    histPMF selFn ctrlFn m (as ++ [a]) = (histPMF selFn ctrlFn m as).bind fun h =>
      (planPMF selFn ctrlFn m h a).map fun c => h ++ [(a, c)] := by
  simp [histPMF]

lemma ratH_append {n : ℕ} (h : CHist n) (a : RatArrival n) (c : Choice n) :
    ratH selFn ctrlFn (h ++ [(a, c)]) = ratH selFn ctrlFn h ++ [(a, ratAct selFn ctrlFn c)] := by
  simp [ratH]

lemma selH_append {n : ℕ} (h : CHist n) (a : RatArrival n) (c : Choice n) :
    selH selFn ctrlFn (h ++ [(a, c)]) =
      selH selFn ctrlFn h ++ [(a.toArrival, selAct selFn ctrlFn c)] := by
  simp [selH]

lemma simRun_append {n : ℕ} (h : List (RatArrival n × RatAction n)) (p : RatArrival n × RatAction n) :
    simRun n (h ++ [p]) = (simRun n h).bind fun s => simStep s p.1 p.2 := by
  simp [simRun]

/-- Given the planner's history, the simulated state has the law of `simRun`: the planner is
independent of the selection layer. -/
lemma chain_eq {n : ℕ} (m : ℕ) (as : List (RatArrival n)) :
    chain selFn ctrlFn m as = (histPMF selFn ctrlFn m as).bind fun h =>
      (simRun n (ratH selFn ctrlFn h)).map fun s => (h, s) := by
  induction as using List.reverseRecOn with
  | nil =>
    simp [chain, chainFrom, histPMF, ratH, simRun, initPMF]
  | append_singleton as a ih =>
    rw [chain_append_singleton, ih, histPMF_append_singleton, PMF.bind_bind, PMF.bind_bind]
    congr 1; funext h
    rw [PMF.bind_map, PMF.bind_map]
    simp only [Function.comp_def, stepPMF, PMF.map_bind, PMF.map_comp, ratH_append, simRun_append,
      simStep]
    rw [PMF.bind_comm]

lemma finSupp_simSampleWinner {n : ℕ} (s : SimState n) (c : RatAction n) :
    FinSupp (simSampleWinner s c) := FinSupp.of_finite _

lemma finSupp_simRun {n : ℕ} (h : List (RatArrival n × RatAction n)) : FinSupp (simRun n h) := by
  induction h using List.reverseRecOn with
  | nil => exact (FinSupp.of_finite _).map _
  | append_singleton h p ih =>
    rw [simRun_append]
    exact ih.bind fun s _ => (finSupp_simSampleWinner s p.2).map _

lemma expectedValue_appE (hA : PlannerLaw) (hB : SelectionValue)
    (hspec : ClmDAppE.OracleSpec selFn ctrlFn) (m : ℕ) (hm : 0 < m) (n : ℕ)
    (as : List (RatArrival n)) :
    expectedAlgValue (appEMeasAlg (1 / (m : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr hm)) n
      (ClmDAppE.oracleAction selFn ctrlFn)) (as.map RatArrival.toArrival) =
      E (chain selFn ctrlFn m as) (fun x => simValue x.2) ∧ FinSupp (chain selFn ctrlFn m as) := by
  have hfin : FinSupp (histPMF selFn ctrlFn m as) := by
    induction as using List.reverseRecOn with
    | nil => exact FinSupp.pure _
    | append_singleton as a ih =>
      rw [histPMF_append_singleton]
      exact ih.bind fun h _ => ((hA selFn ctrlFn hspec m hm n h a fun _ => 0).1).map _
  set pick : List (Arrival n × SelectionAction n) → Arrival n → Alg2ActionMixture n :=
    appEPick (1 / (m : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr hm))
      (ClmDAppE.oracleAction selFn ctrlFn) with hpickdef
  have hplan : ∀ (as : List (RatArrival n)) (G : List (Arrival n × SelectionAction n) → ℝ),
      (∫ ω_p, G (alg2PlannerHistory pick ω_p (as.map RatArrival.toArrival)) ∂alg2PlannerMeasure =
        E (histPMF selFn ctrlFn m as) (fun h => G (selH selFn ctrlFn h))) ∧
      FinSupp (histPMF selFn ctrlFn m as) := by
    intro as
    induction as using List.reverseRecOn with
    | nil =>
      intro G
      haveI := isProb_alg2Planner
      exact ⟨by simp [alg2PlannerHistory, histPMF, selH], FinSupp.pure _⟩
    | append_singleton as a ih =>
      intro G
      have hf := (ih fun _ => 0).2
      refine ⟨?_, ?_⟩
      · rw [List.map_append, List.map_singleton, integral_plannerHistory_step, histPMF_append_singleton,
          E_bind hf fun h _ => ((hA selFn ctrlFn hspec m hm n h a fun _ => 0).1).map _]
        have h0 := (ih fun H => ∑ k : Fin (pick H a.toArrival).K,
          (pick H a.toArrival).weights k *
            G (H ++ [(a.toArrival, (pick H a.toArrival).actions k)])).1
        refine h0.trans ?_
        refine E_congr fun h _ => ?_
        obtain ⟨h1, h2⟩ := hA selFn ctrlFn hspec m hm n h a
          fun ξ => G (selH selFn ctrlFn h ++ [(a.toArrival, ξ)])
        rw [E_map h1]
        simp only [selH_append]
        exact h2
      · rw [histPMF_append_singleton]
        exact hf.bind fun h _ => ((hA selFn ctrlFn hspec m hm n h a fun _ => 0).1).map _
  constructor
  · unfold appEMeasAlg
    rw [expectedAlgValue_alg2WithPicker, (hplan as histVal).1, chain_eq,
      E_bind hfin fun h _ => (finSupp_simRun _).map _]
    refine E_congr fun h _ => ?_
    rw [hB, E_map (finSupp_simRun _)]
  · rw [chain_eq]; exact hfin.bind fun h _ => (finSupp_simRun _).map _

/-! ### Decisions of the chain and their value -/

/-- The chain together with its decisions. -/
noncomputable def chainD {n : ℕ} (m : ℕ) :
    Cfg n → List (RatArrival n) → PMF (List (Option (Fin n)) × Cfg n)
  | x, [] => PMF.pure ([], x)
  | x, a :: as => (stepPMF selFn ctrlFn m x a).bind fun r =>
      (chainD m r.2 as).map fun q => (r.1.join :: q.1, q.2)

lemma chainD_snd {n : ℕ} (m : ℕ) : ∀ (as : List (RatArrival n)) (x : Cfg n),
    (chainD selFn ctrlFn m x as).map Prod.snd = chainFrom selFn ctrlFn m x as
  | [], x => by simp [chainD, chainFrom, PMF.pure_map]
  | a :: as, x => by
      simp only [chainD, chainFrom, PMF.map_bind, PMF.map_comp]
      congr 1; funext r; exact chainD_snd m as r.2

/-- Real vertex values of a simulated state. -/
def vals {n : ℕ} (s : SimState n) : Fin n → ℝ := fun i => ((s.vertex (some i)).value : ℝ)

lemma vals_step {n : ℕ} (s : SimState n) (a : CostModel.RatArrival n) (act : RatAction n)
    (J : Option (Option (Fin n))) :
    vals (simUpdateState s (toT a) act J) = updateValues (vals s) a.toArrival J.join := by
  funext i
  have hJ : (J.join = some i) ↔ J = some (some i) := by
    cases J with
    | none => simp
    | some j => simp
  simp only [vals, simUpdateState, updateVertexSimState, updateValues, hJ]
  split_ifs
  · rw [Rat.cast_max]; rfl
  · rfl

lemma chainD_value {n : ℕ} (m : ℕ) : ∀ (as : List (CostModel.RatArrival n)) (x : Cfg n)
    (q : List (Option (Fin n)) × Cfg n), q ∈ (chainD selFn ctrlFn m x (as.map toT)).support →
    replayValues (vals x.2) as q.1 = vals q.2.2
  | [], x, q, hq => by
      simp only [List.map_nil, chainD, PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq; rfl
  | a :: as, x, q, hq => by
      simp only [List.map_cons, chainD, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hq
      obtain ⟨r, hr, q', hq', rfl⟩ := hq
      simp only [stepPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
      obtain ⟨c, -, J, -, rfl⟩ := hr
      simp only [replayValues]
      rw [← vals_step x.2 a (ratAct selFn ctrlFn c) J]
      exact chainD_value m as _ q' hq'

end Chain

/-! ### The three statements imply `S_clm_e_impl` -/

theorem impl_of_interface (hA : PlannerLaw) (hB : SelectionValue) (hD : ProgramStep) :
    S_clm_e_impl := by
  intro sel ctrl selFn ctrlFn Cd kd hsel hctrl hspec
  obtain ⟨C, k, hP⟩ := hD sel ctrl selFn ctrlFn Cd kd hsel hctrl hspec
  refine ⟨2 * C + 2, k + 1, fun m hm => ?_⟩
  obtain ⟨P, hP⟩ := hP m hm
  refine ⟨P, fun n input => ?_, fun n input => ?_⟩
  · -- cost
    obtain ⟨enc, encJ, hJ, hinit, hP⟩ := hP n
    obtain ⟨hB0, hstep⟩ := hP input
    set S := CostModel.inputBitSize n input + m with hS
    have hlen : input.length + 1 ≤ S := by
      rw [hS]; unfold CostModel.inputBitSize; omega
    have hsupp : ∀ x ∈ (P.init.run n).support, ∃ y ∈ (initPMF n).support, x.1 = enc y := by
      intro x hx
      have : x.1 ∈ (P.init.run n).law.support := by
        unfold CostModel.CostDist.law
        exact (PMF.mem_support_map_iff _ _ _).2 ⟨x, hx, rfl⟩
      rw [hinit, PMF.mem_support_map_iff] at this
      obtain ⟨y, hy, he⟩ := this; exact ⟨y, hy, he.symm⟩
    refine (expectedCost_le P n input (C * S ^ k) (C * S ^ k)
      (fun rest mem => ∃ pre, input = pre ++ rest ∧
        ∃ x ∈ (chain selFn ctrlFn m (pre.map toT)).support, mem = enc x) ?_ ?_).trans ?_
    · intro x hx
      obtain ⟨y, hy, he⟩ := hsupp x hx
      refine ⟨(hB0 x hx).1, [], rfl, y, ?_, he⟩
      simp only [List.map_nil, chain, chainFrom, PMF.bind_pure]; exact hy
    · rintro a rest mem ⟨pre, hpre, x, hx, rfl⟩ out hout
      obtain ⟨hlaw, hb⟩ := hstep pre a rest hpre x hx
      refine ⟨(hb out hout).1, pre ++ [a], by simp [hpre], ?_⟩
      have hmem : out.1 ∈ (P.step.run (enc x, a.weights)).law.support := by
        unfold CostModel.CostDist.law
        exact (PMF.mem_support_map_iff _ _ _).2 ⟨out, hout, rfl⟩
      rw [hlaw, PMF.mem_support_map_iff] at hmem
      obtain ⟨r, hr, he⟩ := hmem
      refine ⟨r.2, ?_, by rw [← he]⟩
      rw [List.map_append, List.map_singleton, chain_append_singleton, PMF.mem_support_bind_iff]
      exact ⟨x, hx, (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩⟩
    · have h1 : 1 ≤ S ^ k := Nat.one_le_pow _ _ (by omega)
      have h2 : C * S ^ k + (input.length * (C * S ^ k + 1) + 1) ≤ (2 * C + 2) * S ^ (k + 1) := by
        have e1 : (2 * C + 2) * S ^ (k + 1) = 2 * (S * (C * S ^ k)) + 2 * (S * S ^ k) := by ring
        rw [e1]
        have a1 : C * S ^ k ≤ S * (C * S ^ k) := Nat.le_mul_of_pos_left _ (by omega)
        have a2 : input.length * (C * S ^ k) ≤ S * (C * S ^ k) := Nat.mul_le_mul_right _ (by omega)
        have a3 : S * 1 ≤ S * S ^ k := Nat.mul_le_mul_left _ h1
        have a4 : input.length * (C * S ^ k + 1) = input.length * (C * S ^ k) + input.length := by
          ring
        omega
      exact_mod_cast h2
  · -- value
    obtain ⟨enc, encJ, hJ, hinit, hP⟩ := hP n
    obtain ⟨-, hstep⟩ := hP input
    have hval := expectedValue_appE selFn ctrlFn hA hB hspec m hm n (input.map toT)
    have hmap : (input.map toT).map RatArrival.toArrival =
        input.map CostModel.RatArrival.toArrival := by
      rw [List.map_map]; rfl
    rw [hmap] at hval
    obtain ⟨hval, hfin⟩ := hval
    rw [hval, expectedAlgValue_toAlg]
    change E (P.runInput n input).law (decisionsValue input) = _
    -- the program's decisions are those of the chain
    have hpath : ∀ (rest pre : List (CostModel.RatArrival n)), input = pre ++ rest →
        ∀ x ∈ (chain selFn ctrlFn m (pre.map toT)).support,
          (pathLaw P (enc x) rest).map
              (fun os => os.map fun o => CostModel.decodeDecision n o.1) =
            (chainD selFn ctrlFn m x (rest.map toT)).map Prod.fst := by
      intro rest
      induction rest with
      | nil => intro pre _ x _; simp [pathLaw, chainD, PMF.pure_map]
      | cons a rest ih =>
        intro pre hpre x hx
        rw [pathLaw, (hstep pre a rest hpre x hx).1, PMF.bind_map, PMF.map_bind, List.map_cons,
          chainD, PMF.map_bind]
        refine PMF.ext fun ds => ?_
        rw [PMF.bind_apply, PMF.bind_apply]
        refine tsum_congr fun r => ?_
        by_cases hr : r ∈ (stepPMF selFn ctrlFn m x (toT a)).support
        · congr 1
          have hx' : r.2 ∈ (chain selFn ctrlFn m ((pre ++ [a]).map toT)).support := by
            rw [List.map_append, List.map_singleton, chain_append_singleton,
              PMF.mem_support_bind_iff]
            exact ⟨x, hx, (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩⟩
          have h3 := ih (pre ++ [a]) (by simp [hpre]) r.2 hx'
          have h4 : ((pathLaw P (enc r.2) rest).map fun os => (encJ r.1, enc r.2) :: os).map
              (fun os => os.map fun o => CostModel.decodeDecision n o.1) =
              ((pathLaw P (enc r.2) rest).map
                (fun os => os.map fun o => CostModel.decodeDecision n o.1)).map
                  fun l => r.1.join :: l := by
            rw [PMF.map_comp, PMF.map_comp]
            congr 1; funext os; simp [hJ]
          have h5 : ((chainD selFn ctrlFn m r.2 (rest.map toT)).map
              fun q => (r.1.join :: q.1, q.2)).map Prod.fst =
              ((chainD selFn ctrlFn m r.2 (rest.map toT)).map Prod.fst).map
                fun l => r.1.join :: l := by
            rw [PMF.map_comp, PMF.map_comp]; rfl
          exact congrFun (congrArg DFunLike.coe (by rw [h5, ← h3, ← h4]; rfl)) ds
        · rw [(PMF.apply_eq_zero_iff _ _).2 hr, zero_mul, zero_mul]
    -- rewrite the run as the chain with decisions
    set Q : PMF (List (Option (Fin n)) × Cfg n) :=
      (initPMF n).bind fun x => chainD selFn ctrlFn m x (input.map toT) with hQ
    have hlaw : (P.runInput n input).law = Q.map Prod.fst := by
      rw [runInput_law, hinit, PMF.bind_map, hQ, PMF.map_bind]
      refine PMF.ext fun ds => ?_
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun x => ?_
      by_cases hx : x ∈ (initPMF n).support
      · congr 1
        have hx' : x ∈ (chain selFn ctrlFn m (([] : List (CostModel.RatArrival n)).map toT)).support := by
          simp only [List.map_nil, chain, chainFrom, PMF.bind_pure]; exact hx
        exact congrFun (congrArg DFunLike.coe (hpath input [] rfl x hx')) ds
      · rw [(PMF.apply_eq_zero_iff _ _).2 hx, zero_mul, zero_mul]
    have hsnd : Q.map Prod.snd = chain selFn ctrlFn m (input.map toT) := by
      rw [hQ, PMF.map_bind]; unfold chain
      congr 1; funext x; exact chainD_snd selFn ctrlFn m _ x
    have hvalQ : ∀ q ∈ Q.support, decisionsValue input q.1 = simValue q.2.2 := by
      intro q hq
      rw [hQ, PMF.mem_support_bind_iff] at hq
      obtain ⟨x, hx, hq⟩ := hq
      have h1 := chainD_value selFn ctrlFn m input x q hq
      have h0 : vals x.2 = fun _ => 0 := by
        simp only [initPMF, simInit, PMF.map_comp, PMF.mem_support_map_iff] at hx
        obtain ⟨π, -, rfl⟩ := hx
        funext i; simp [vals, simInitOfOrder]
      rw [h0] at h1
      unfold decisionsValue simValue
      rw [h1]; rfl
    -- expectations (no finiteness of `Q` needed beyond summability on fibers)
    rw [hlaw, ← hsnd]
    have hQfin : FinSupp Q := by
      rw [hQ]
      refine ((FinSupp.of_finite _).map _ |>.map _ : FinSupp (initPMF n)).bind fun x _ => ?_
      have : ∀ (as : List (RatArrival n)) (x : Cfg n), FinSupp (chainD selFn ctrlFn m x as) := by
        intro as
        induction as with
        | nil => intro x; exact FinSupp.pure _
        | cons a as ih =>
          intro x
          refine FinSupp.bind ?_ fun r _ => (ih r.2).map _
          exact ((hA selFn ctrlFn hspec m hm n x.1 a fun _ => 0).1).bind
            fun c _ => (finSupp_simSampleWinner _ _).map _
      exact this _ x
    rw [E_map hQfin, E_map hQfin]
    exact E_congr hvalQ

end UL.Proof_clm_e_impl
