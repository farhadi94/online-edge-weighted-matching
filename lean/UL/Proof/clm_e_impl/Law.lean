import UL.Def.def_cost_model
set_option autoImplicit false

/-! The randomized online algorithm induced by an online program has exactly the law of the
sequential run of the program: the fresh per-step samples of `OnlineProg.toAlg`, indexed by the
current memory and arrival, reproduce the correlation carried by the memory across arrivals. -/

namespace UL.Proof_clm_e_impl

open MeasureTheory UL.CostModel
open scoped ENNReal

variable (P : OnlineProg)

/-- One step outcome: a decision and the next memory. -/
abbrev Out : Type := decisionTy.denote × P.Mem.denote

/-- Samples of all steps. -/
abbrev Samples : Type := ℕ → (P.Mem.denote × List ℚ) → Discrete (Out P)

noncomputable def samplesMeasure : Measure (Samples P) :=
  Measure.infinitePi fun _ : ℕ =>
    Measure.infinitePi fun key : P.Mem.denote × List ℚ => (P.stepLaw key).toMeasure

instance : IsProbabilityMeasure (samplesMeasure P) := by
  unfold samplesMeasure; infer_instance

instance : Countable P.Mem.denote := @Encodable.countable _ P.Mem.encodable
instance : Countable (Out P) := @Encodable.countable _ (Ty.prod decisionTy P.Mem).encodable

/-- Outcomes along the arrivals `as`, from arrival index `t` and memory `m`. -/
def path {n : ℕ} (g : Samples P) : ℕ → P.Mem.denote → List (RatArrival n) → List (Out P)
  | _, _, [] => []
  | t, m, a :: as => g t (m, a.weights) :: path g (t + 1) (g t (m, a.weights)).2 as

/-- The law of the outcomes of the sequential run. -/
noncomputable def pathLaw {n : ℕ} : P.Mem.denote → List (RatArrival n) → PMF (List (Out P))
  | _, [] => PMF.pure []
  | m, a :: as => PMF.bind (P.step.run (m, a.weights)).law fun o =>
      PMF.map (fun os => o :: os) (pathLaw o.2 as)

lemma pathLaw_cons_cons {n : ℕ} (m : P.Mem.denote) (a : RatArrival n) (as : List (RatArrival n))
    (o : Out P) (os : List (Out P)) :
    pathLaw P m (a :: as) (o :: os) =
      (P.step.run (m, a.weights)).law o * pathLaw P o.2 as os := by
  classical
  rw [pathLaw, PMF.bind_apply, tsum_eq_single o]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single os]
    · simp
    · intro os' h; rw [if_neg]; intro he; exact h (List.cons.inj he).2.symm
  · intro o' ho
    rw [PMF.map_apply, ENNReal.tsum_eq_zero.2, mul_zero]
    intro os'; rw [if_neg]; intro he; exact ho (List.cons.inj he).1.symm

lemma pathLaw_cons_nil {n : ℕ} (m : P.Mem.denote) (a : RatArrival n)
    (as : List (RatArrival n)) : pathLaw P m (a :: as) [] = 0 := by
  classical
  rw [pathLaw, PMF.bind_apply, ENNReal.tsum_eq_zero.2]
  intro o
  rw [PMF.map_apply, ENNReal.tsum_eq_zero.2, mul_zero]
  intro os'; simp

/-- A path event is a box in the sample space, of probability `pathLaw`. -/
lemma path_event_box {n : ℕ} :
    ∀ (as : List (RatArrival n)) (os : List (Out P)) (t : ℕ) (m : P.Mem.denote),
      as.length = os.length →
      ∃ S : ℕ → Set ((P.Mem.denote × List ℚ) → Discrete (Out P)),
        (∀ i, MeasurableSet (S i)) ∧
        {g : Samples P | path P g t m as = os} =
          Set.pi (↑(Finset.Ico t (t + as.length)) : Set ℕ) S ∧
        ∏ i ∈ Finset.Ico t (t + as.length),
          (Measure.infinitePi fun key : P.Mem.denote × List ℚ => (P.stepLaw key).toMeasure) (S i) =
            pathLaw P m as os
  | [], [], t, m, _ => ⟨fun _ => Set.univ, fun _ => .univ, by simp [path], by simp [pathLaw]⟩
  | a :: as, o :: os, t, m, h => by
      obtain ⟨S, hS, hev, hprod⟩ := path_event_box as os (t + 1) o.2 (by simpa using h)
      let key := (m, a.weights)
      let A : Set ((P.Mem.denote × List ℚ) → Discrete (Out P)) := {f | f key = o}
      have hA : MeasurableSet A := by
        have hm : Measurable fun f : (P.Mem.denote × List ℚ) → Discrete (Out P) => f key :=
          measurable_pi_apply key
        exact hm (measurableSet_singleton (α := Discrete (Out P)) o)
      have hIco : Finset.Ico t (t + (a :: as).length) =
          insert t (Finset.Ico (t + 1) (t + 1 + as.length)) := by
        ext i; simp only [List.length_cons, Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : t ∉ Finset.Ico (t + 1) (t + 1 + as.length) := by simp
      refine ⟨Function.update S t A, fun i => ?_, ?_, ?_⟩
      · by_cases hi : i = t
        · subst hi; simpa using hA
        · simpa [Function.update_of_ne hi] using hS i
      · ext g
        have h1 : path P g (t + 1) o.2 as = os ↔
            g ∈ Set.pi (↑(Finset.Ico (t + 1) (t + 1 + as.length)) : Set ℕ) S := by
          rw [← hev]; rfl
        rw [hIco]
        simp only [Finset.coe_insert, Set.mem_setOf_eq, path, List.cons.injEq, Set.insert_pi,
          Set.mem_inter_iff, Set.mem_preimage, Function.update_self]
        have h2 : g ∈ Set.pi (↑(Finset.Ico (t + 1) (t + 1 + as.length)) : Set ℕ)
              (Function.update S t A) ↔
            g ∈ Set.pi (↑(Finset.Ico (t + 1) (t + 1 + as.length)) : Set ℕ) S := by
          refine forall₂_congr fun i hi => ?_
          rw [Function.update_of_ne]
          rintro rfl; exact hnot hi
        constructor
        · rintro ⟨ho, hp⟩
          refine ⟨ho, h2.2 (h1.1 ?_)⟩
          rw [← ho]; exact hp
        · rintro ⟨ho, hp⟩
          have ho' : g t (m, a.weights) = o := ho
          refine ⟨ho', ?_⟩
          rw [ho']; exact h1.2 (h2.1 hp)
      · rw [hIco, Finset.prod_insert hnot, Function.update_self, pathLaw_cons_cons, ← hprod]
        congr 1
        · have hmap := Measure.infinitePi_map_eval
            (fun key : P.Mem.denote × List ℚ => (P.stepLaw key).toMeasure) key
          have : (Measure.infinitePi fun key : P.Mem.denote × List ℚ =>
              (P.stepLaw key).toMeasure) A = (P.stepLaw key).toMeasure {o} := by
            rw [← hmap, Measure.map_apply (measurable_pi_apply key) (measurableSet_singleton _)]
            rfl
          rw [this]
          exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)
        · refine Finset.prod_congr rfl fun i hi => ?_
          rw [Function.update_of_ne]
          rintro rfl; exact hnot hi

lemma path_length {n : ℕ} (g : Samples P) :
    ∀ (as : List (RatArrival n)) (t : ℕ) (m : P.Mem.denote),
      (path P g t m as).length = as.length
  | [], _, _ => rfl
  | a :: as, t, m => by simp [path, path_length g as]

lemma pathLaw_eq_zero {n : ℕ} :
    ∀ (as : List (RatArrival n)) (os : List (Out P)) (m : P.Mem.denote),
      as.length ≠ os.length → pathLaw P m as os = 0
  | [], [], _, h => absurd rfl h
  | [], o :: os, m, _ => by simp [pathLaw]
  | a :: as, [], m, _ => pathLaw_cons_nil P m a as
  | a :: as, o :: os, m, h => by
      rw [pathLaw_cons_cons, pathLaw_eq_zero as os o.2 (by simpa using h), mul_zero]

theorem samplesMeasure_path {n : ℕ} (as : List (RatArrival n)) (os : List (Out P)) (t : ℕ)
    (m : P.Mem.denote) :
    MeasurableSet {g : Samples P | path P g t m as = os} ∧
      samplesMeasure P {g | path P g t m as = os} = pathLaw P m as os := by
  by_cases h : as.length = os.length
  · obtain ⟨S, hS, hev, hprod⟩ := path_event_box P as os t m h
    rw [hev, ← hprod]
    exact ⟨MeasurableSet.pi (Finset.countable_toSet _) fun i _ => hS i,
      Measure.infinitePi_pi _ fun i _ => hS i⟩
  · have hemp : {g : Samples P | path P g t m as = os} = ∅ := by
      ext g
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro rfl; exact h (path_length P g as t m).symm
    rw [hemp, pathLaw_eq_zero P as os m h]
    exact ⟨.empty, measure_empty⟩

/-! ### The run of the program in terms of `pathLaw` -/

lemma law_bind {α β : Type} (p : CostDist α) (f : α → CostDist β) :
    (CostDist.bind p f).law = PMF.bind p.law fun a => (f a).law := by
  unfold CostDist.law CostDist.bind
  rw [PMF.map_bind, PMF.bind_map]
  congr 1; funext x
  rw [PMF.map_comp]; rfl

lemma law_charge {α β : Type} (c : ℕ) (p : CostDist α) (g : α → β) :
    (CostDist.charge c p g).law = PMF.map g p.law := by
  unfold CostDist.law CostDist.charge
  rw [PMF.map_comp, PMF.map_comp]; rfl

lemma law_ret {α : Type} (a : α) (c : ℕ) : (CostDist.ret a c).law = PMF.pure a := by
  unfold CostDist.law CostDist.ret; rw [PMF.pure_map]

/-- The decisions returned by the sequential run have the law of the path decisions. -/
theorem runInput_law (n : ℕ) (input : List (RatArrival n)) :
    (P.runInput n input).law =
      PMF.bind (P.init.run n).law fun m0 =>
        PMF.map (fun os => os.map fun o => decodeDecision n o.1) (pathLaw P m0 input) := by
  have hfold : ∀ (as : List (RatArrival n)) (m : P.Mem.denote) (ds : List (Option (Fin n))),
      PMF.map Prod.snd (runFoldl (s := P.Mem.denote × List (Option (Fin n))) (e := RatArrival n)
        (fun x => CostDist.bind (P.step.run (x.1.1, x.2.weights)) fun out =>
          CostDist.ret (out.2, x.1.2 ++ [decodeDecision n out.1]) 0) (m, ds) as).law =
      PMF.map (fun os => ds ++ os.map fun o => decodeDecision n o.1) (pathLaw P m as) := by
    intro as
    induction as with
    | nil => intro m ds; simp [runFoldl, law_ret, pathLaw, PMF.pure_map]
    | cons a as ih =>
      intro m ds
      rw [runFoldl, law_bind, law_bind, pathLaw, PMF.bind_bind, PMF.map_bind, PMF.map_bind]
      congr 1; funext o
      rw [law_ret, PMF.pure_bind, law_charge, PMF.map_id, ih, PMF.map_comp]
      congr 1; funext os; simp
  unfold OnlineProg.runInput
  rw [law_bind]
  congr 1; funext m0
  rw [law_charge, hfold]
  simp

/-! ### The induced algorithm follows the path -/

lemma ratArrivalOfArrival?_toArrival {n : ℕ} (a : RatArrival n) :
    ratArrivalOfArrival? a.toArrival = some a := by
  have h : ∀ i : Fin n, ∃ q : ℚ, (q : ℝ) = a.toArrival.weight i := fun i => ⟨a.weight i, rfl⟩
  unfold ratArrivalOfArrival?
  rw [dif_pos h]
  congr 1
  ext i
  have h1 : ((Classical.choose (h i) : ℚ) : ℝ) = (a.weight i : ℝ) := Classical.choose_spec (h i)
  exact_mod_cast h1

lemma ratHistoryOfList?_map {n : ℕ} :
    ∀ l : List (RatArrival n), ratHistoryOfList? (l.map RatArrival.toArrival) = some l
  | [] => rfl
  | a :: l => by
      simp [ratHistoryOfList?, ratArrivalOfArrival?_toArrival, ratHistoryOfList?_map l]

lemma memAfter_append {n : ℕ} (ω : P.Omega) (a : RatArrival n) :
    ∀ (pre : List (RatArrival n)) (t : ℕ) (m : P.Mem.denote),
      P.memAfter ω t m (pre ++ [a]) =
        (ω.2 (t + pre.length) (P.memAfter ω t m pre, a.weights)).2
  | [], t, m => by simp [OnlineProg.memAfter]
  | b :: pre, t, m => by
      simp only [List.cons_append, OnlineProg.memAfter, memAfter_append ω a pre, List.length_cons]
      rw [show t + 1 + pre.length = t + (pre.length + 1) by omega]

/-- Final values after applying a list of decisions to the arrivals. -/
def replayValues {n : ℕ} : (Fin n → ℝ) → List (RatArrival n) → List (Option (Fin n)) → Fin n → ℝ
  | R, a :: as, d :: ds => replayValues (updateValues R a.toArrival d) as ds
  | R, _, _ => R

/-- Total value retained by a list of decisions on a rational input. -/
def decisionsValue {n : ℕ} (input : List (RatArrival n)) (ds : List (Option (Fin n))) : ℝ :=
  ∑ i : Fin n, replayValues (fun _ => 0) input ds i

lemma currentValues_eq_replay {n : ℕ} (ω : P.Omega) (input : List (RatArrival n)) :
    ∀ (as pre : List (RatArrival n)), input = pre ++ as →
      currentValues (P.toAlg n) ω (input.map RatArrival.toArrival) input.length =
        replayValues
          (currentValues (P.toAlg n) ω (input.map RatArrival.toArrival) pre.length) as
          ((path P ω.2 pre.length (P.memAfter ω 0 ω.1 pre) as).map fun o =>
            decodeDecision n o.1)
  | [], pre, h => by
      have : input.length = pre.length := by rw [h]; simp
      rw [this]; rfl
  | a :: as, pre, h => by
      have ih := currentValues_eq_replay ω input as (pre ++ [a]) (by simp [h])
      have hlt : pre.length < (input.map RatArrival.toArrival).length := by rw [h]; simp
      have htake : (input.map RatArrival.toArrival).take pre.length =
          pre.map RatArrival.toArrival := by
        rw [h, List.map_append, ← List.length_map (f := RatArrival.toArrival) (as := pre),
          List.take_left]
      have hget : (input.map RatArrival.toArrival)[pre.length] = a.toArrival := by
        simp only [h, List.getElem_map]
        rw [List.getElem_append_right le_rfl]; simp
      have hassign : (P.toAlg n).assign ω (pre.map RatArrival.toArrival) a.toArrival =
          decodeDecision n (ω.2 pre.length (P.memAfter ω 0 ω.1 pre, a.weights)).1 := by
        change P.assign ω _ _ = _
        unfold OnlineProg.assign
        rw [ratHistoryOfList?_map, ratArrivalOfArrival?_toArrival]
        rfl
      have hstep : currentValues (P.toAlg n) ω (input.map RatArrival.toArrival)
          (pre ++ [a]).length =
          updateValues
            (currentValues (P.toAlg n) ω (input.map RatArrival.toArrival) pre.length) a.toArrival
            (decodeDecision n (ω.2 pre.length (P.memAfter ω 0 ω.1 pre, a.weights)).1) := by
        rw [List.length_append, List.length_singleton, currentValues]
        simp only [dif_pos hlt]
        rw [htake, hget, hassign]
      rw [ih, hstep, memAfter_append, zero_add, List.length_append, List.length_singleton]
      rfl

/-- Decisions of the induced algorithm along a rational input. -/
def decisionsOf {n : ℕ} (input : List (RatArrival n)) (ω : P.Omega) :
    Discrete (List (Option (Fin n))) :=
  (path P ω.2 0 ω.1 input).map fun o => decodeDecision n o.1

/-- The decisions of the induced algorithm have exactly the law of the sequential run. -/
theorem measure_decisions (n : ℕ) (input : List (RatArrival n)) (ds : List (Option (Fin n))) :
    MeasurableSet {ω : P.Omega | decisionsOf P input ω = ds} ∧
      P.measure n {ω | decisionsOf P input ω = ds} = (P.runInput n input).law ds := by
  classical
  let B : P.Mem.denote × List (Out P) → Set P.Omega := fun q =>
    if ds = q.2.map (fun o => decodeDecision n o.1) then
      ({q.1} : Set (Discrete P.Mem.denote)) ×ˢ {g : Samples P | path P g 0 q.1 input = q.2}
    else ∅
  have hB : ∀ q, MeasurableSet (B q) := by
    intro q; dsimp only [B]; split_ifs
    · exact (measurableSet_singleton _).prod (samplesMeasure_path P input q.2 0 q.1).1
    · exact .empty
  have hset : {ω : P.Omega | decisionsOf P input ω = ds} = ⋃ q, B q := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, B]
    constructor
    · intro h
      refine ⟨(ω.1, path P ω.2 0 ω.1 input), ?_⟩
      have h' : ds = (path P ω.2 0 ω.1 input).map (fun o => decodeDecision n o.1) := h.symm
      rw [if_pos h']; exact ⟨rfl, rfl⟩
    · rintro ⟨⟨m0, os⟩, h⟩
      split_ifs at h with hd
      · obtain ⟨h1, h2⟩ := h
        have h1' : ω.1 = m0 := h1
        have h2' : path P ω.2 0 m0 input = os := h2
        unfold decisionsOf; rw [h1', h2']; exact hd.symm
      · exact h.elim
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    rintro ⟨m0, os⟩ ⟨m1, os'⟩ hne
    refine Set.disjoint_left.2 fun ω h h' => hne ?_
    dsimp only [B] at h h'
    split_ifs at h h' <;> try exact h.elim
    all_goals try exact h'.elim
    have e1 : ω.1 = m0 := h.1
    have e2 : ω.1 = m1 := h'.1
    have e3 : path P ω.2 0 m0 input = os := h.2
    have e4 : path P ω.2 0 m1 input = os' := h'.2
    have e5 : m0 = m1 := e1.symm.trans e2
    subst e5
    rw [← e3, ← e4]
  refine ⟨hset ▸ MeasurableSet.iUnion hB, ?_⟩
  rw [hset, measure_iUnion hdisj hB, ENNReal.tsum_prod', runInput_law, PMF.bind_apply]
  refine tsum_congr fun m0 => ?_
  rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun os => ?_
  dsimp only [B]
  split_ifs with h
  · have hprod : P.measure n (({m0} : Set (Discrete P.Mem.denote)) ×ˢ
        {g : Samples P | path P g 0 m0 input = os}) =
        ((P.init.run n).law.map id : PMF (Discrete P.Mem.denote)).toMeasure {m0} *
          samplesMeasure P {g | path P g 0 m0 input = os} := Measure.prod_prod _ _
    rw [hprod, (samplesMeasure_path P input os 0 m0).2,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_id]
    rfl
  · simp

/-- The expected value of the induced randomized online algorithm on a rational input is the
expected value of the decisions of the sequential run of the program. -/
theorem expectedAlgValue_toAlg (n : ℕ) (input : List (RatArrival n)) :
    expectedAlgValue (P.toAlg n) (input.map RatArrival.toArrival) =
      ∑' ds : List (Option (Fin n)),
        ((P.runInput n input).law ds).toReal * decisionsValue input ds := by
  haveI : IsProbabilityMeasure (P.measure n) := (P.toAlg n).isProbabilityMeasure
  have hval : ∀ ω : P.Omega, algValue (P.toAlg n) ω (input.map RatArrival.toArrival) =
      decisionsValue input (decisionsOf P input ω) := by
    intro ω
    have h := currentValues_eq_replay P ω input input [] rfl
    unfold algValue decisionsValue
    rw [List.length_map, h]
    rfl
  have hX : Measurable (decisionsOf P input) := by
    haveI : Countable (Discrete (List (Option (Fin n)))) :=
      inferInstanceAs (Countable (List (Option (Fin n))))
    exact measurable_to_countable' fun ds => (measure_decisions P n input ds).1
  let F : Discrete (List (Option (Fin n))) → ℝ := fun ds => decisionsValue input ds
  have hF : Measurable F := fun _ _ => trivial
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ ω, ‖F (decisionsOf P input ω)‖ ≤ M := by
    have hfin := (List.finite_length_eq (Option (Fin n)) input.length).image
      fun ds => ‖decisionsValue input ds‖
    obtain ⟨M, hM⟩ := hfin.bddAbove
    refine ⟨M, fun ω => hM ⟨decisionsOf P input ω, ?_, rfl⟩⟩
    change ((path P ω.2 0 ω.1 input).map _).length = _
    rw [List.length_map, path_length]
  have hint : Integrable F ((P.measure n).map (decisionsOf P input)) := by
    rw [integrable_map_measure hF.aestronglyMeasurable hX.aemeasurable]
    exact Integrable.of_bound (hF.comp hX).aestronglyMeasurable M (Filter.Eventually.of_forall hM)
  haveI : Countable (Discrete (List (Option (Fin n)))) :=
    inferInstanceAs (Countable (List (Option (Fin n))))
  unfold expectedAlgValue
  calc ∫ ω, algValue (P.toAlg n) ω (input.map RatArrival.toArrival) ∂(P.toAlg n).μ
      = ∫ ω, F (decisionsOf P input ω) ∂(P.measure n) := integral_congr_ae
        (Filter.Eventually.of_forall hval)
    _ = ∫ ds, F ds ∂((P.measure n).map (decisionsOf P input)) :=
        (integral_map hX.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∑' ds, ((P.measure n).map (decisionsOf P input)).real {ds} • F ds :=
        integral_countable' hint
    _ = _ := by
        refine tsum_congr fun ds => ?_
        rw [Measure.real, Measure.map_apply hX (measurableSet_singleton _), smul_eq_mul]
        congr 2
        exact (measure_decisions P n input ds).2

end UL.Proof_clm_e_impl
