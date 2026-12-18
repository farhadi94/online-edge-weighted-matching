import Mathlib
import UL.Def.alg_1
import UL.Def.def_5_3
set_option autoImplicit false

/-! Algorithm 2 (paper p.19). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

open MeasureTheory

/-- Competitive ratio target `γ = 0.6 = 3 / 5` used in the row-game payoff (Section 6.1, eq. (12),
p. 18). -/
noncomputable def alg2Gamma : ℝ :=
  3 / 5

/-- Benchmark domain `𝒟 = {(p, s) ∈ ℝ_{≥ 0}^{2n} : ∑_i p_i ≤ 1, p_i + s_i ≤ 1 ∀ i}` for real
vertices `i : Fin n` in the row game (Section 6.1, p. 18). -/
def alg2RowDomain (n : ℕ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {ps | (∀ i : Fin n, 0 ≤ ps.1 i) ∧ (∀ i : Fin n, 0 ≤ ps.2 i) ∧
    (∑ i : Fin n, ps.1 i ≤ 1) ∧ (∀ i : Fin n, ps.1 i + ps.2 i ≤ 1)}

/-- Pre-arrival potential `Φ_i` of real vertex `i : Fin n` for fixed past `(arrival, action)` pairs
`history`, evaluated using `paperCostTable` (Definition 5.3, eq. (10), p. 16). -/
noncomputable def alg2Potential {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (i : Fin n) : ℝ :=
  potential paperCostTable history (some i)

/-- Expected increase `G^ξ` of `∑_{i ∈ L} R_i` on arrival `a` under selection-layer action `act`,
computed over the selection layer after fixed past `(arrival, action)` pairs `history` followed by
`act` (Section 6.1, p. 18). -/
noncomputable def alg2ExpectedGain {n : ℕ}
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (act : SelectionAction n) : ℝ :=
  let st := alg1Run n history
  let st' := alg1Step st a act
  letI := st'.instMeasurableSpace
  ∫ p : st'.Ω, (∑ i : Fin n, st'.value p (some i) - ∑ i : Fin n, st.value p.1 (some i)) ∂st'.μ

/-- Post-arrival potential `Φ_i^ξ` of real vertex `i : Fin n` after fixed past `(arrival, action)`
pairs `history` followed by arrival `a` and action `act`, using `paperCostTable`
(Section 6.1, p. 18). -/
noncomputable def alg2PostPotential {n : ℕ}
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (act : SelectionAction n) (i : Fin n) : ℝ :=
  potential paperCostTable (history ++ [(a, act)]) (some i)

/-- Row-game payoff `P(ξ, p, s) = G^ξ + ∑_{i ∈ L} [p_i (Φ_i - γ w_i) + s_i (Φ_i - Φ_i^ξ)]`
of action `act` against benchmark `(p, s)` for fixed past `history` and current arrival `a`
(Section 6.1, eq. (12), p. 18). -/
noncomputable def alg2Payoff {n : ℕ}
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (act : SelectionAction n)
    (p s : Fin n → ℝ) : ℝ :=
  alg2ExpectedGain history a act +
    ∑ i : Fin n,
      (p i * (alg2Potential history i - alg2Gamma * a.weight i) +
        s i * (alg2Potential history i - alg2PostPotential history a act i))

/-- A finite probability distribution `∑ k, weights k • δ_{actions k}` over `K` selection-layer
actions `actions : Fin K → SelectionAction n` (used by the planner in Algorithm 2, line 3). -/
structure Alg2ActionMixture (n : ℕ) where
  K : ℕ
  weights : Fin K → ℝ
  actions : Fin K → SelectionAction n
  weights_nonneg : ∀ k : Fin K, 0 ≤ weights k
  weights_sum : ∑ k : Fin K, weights k = 1

/-- Predicate expressing that `m : Alg2ActionMixture n` is a minimax-valid finite mixture as
guaranteed by Lemma 6.3 for fixed past `history` and current arrival `a`:
`∑_k λ_k P(ξ_k, p, s) ≥ 0` for every `(p, s) ∈ 𝒟` (Lemma 6.3, p. 18; Algorithm 2, line 3,
p. 19). -/
def Alg2ActionMixture.IsMinimaxFor {n : ℕ} (m : Alg2ActionMixture n)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) : Prop :=
  ∀ p s : Fin n → ℝ, (p, s) ∈ alg2RowDomain n →
    0 ≤ ∑ k : Fin m.K, m.weights k * alg2Payoff history a (m.actions k) p s

/-- Canonical dummy-only action (`d_0 = 1`, `d_i = 0` for `i ∈ L`, linear control `r ↦ d_i r`),
used only as an inhabited fallback outside the minimax domain. -/
noncomputable def alg2TrivialAction (n : ℕ) : SelectionAction n where
  d i := if i = none then 1 else 0
  d_mem_simplex := by
    refine ⟨fun i => by dsimp; split_ifs <;> norm_num, ?_⟩
    simp
  Z i _ r := (if i = none then (1 : ℝ) else 0) * r
  isControl i π hi := by
    have hinone : i = none := by
      by_contra hne
      simp [hne] at hi
    subst hinone
    have hx : alg1PredMass (fun j : Option (Fin n) => if j = none then (1 : ℝ) else 0) π none = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j = none
      · subst hj; simp
      · simp [hj]
    rw [hx]
    refine ⟨⟨(continuous_const.mul continuous_id).continuousOn,
      fun k _ => ⟨(if (none : Option (Fin n)) = none then (1 : ℝ) else 0), 0, fun r _ => by simp⟩⟩,
      by simp, by simp, ?_, fun r _ => by simp⟩
    intro k _ r _
    have hfun : (fun s : ℝ => (if (none : Option (Fin n)) = none then (1 : ℝ) else 0) * s) =
        (fun s : ℝ => (1 : ℝ) * s) := by ext s; simp
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ => (1 : ℝ) * s) 1 r := by
      simpa using (hasDerivAt_id r).const_mul (1 : ℝ)
    rw [hd.deriv]
    norm_num

/-- Trivial deterministic one-action mixture placing weight `1` on `alg2TrivialAction n`. -/
noncomputable def alg2TrivialMixture (n : ℕ) : Alg2ActionMixture n where
  K := 1
  weights _ := 1
  actions _ := alg2TrivialAction n
  weights_nonneg _ := by norm_num
  weights_sum := by simp

/-- Minimax action mixture chosen by the planner in line 3 of Algorithm 2 given past
`(arrival, action)` pairs `history` and current arrival `a`: selects a finite mixture satisfying
`IsMinimaxFor history a` (which always exists by Lemma 6.3, and depends only on `history` and `a`,
never on the selection layer's randomness). -/
noncomputable def alg2Mixture (n : ℕ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) :
    Alg2ActionMixture n :=
  open Classical in
  if h : ∃ m : Alg2ActionMixture n, m.IsMinimaxFor history a then
    Classical.choose h
  else
    alg2TrivialMixture n

/-- Cumulative probability prefix `∑_{j < k} m.weights j` for sampling from `m`. -/
noncomputable def alg2CumWeight {n : ℕ} (m : Alg2ActionMixture n) (k : ℕ) : ℝ :=
  ∑ j : Fin m.K, if j.val < k then m.weights j else 0

/-- Index `k : Fin m.K` selected from mixture `m` by a draw `u ∈ ℝ` (picking the unique interval
`[∑_{j < k} λ_j, ∑_{j ≤ k} λ_j)` containing `u` when `u ∈ [0, 1)`, and `0` otherwise). -/
noncomputable def alg2SampleIndex {n : ℕ} (m : Alg2ActionMixture n) (u : ℝ) : Fin m.K :=
  open Classical in
  if h : ∃ k : Fin m.K, alg2CumWeight m k.val ≤ u ∧ u < alg2CumWeight m (k.val + 1) then
    Classical.choose h
  else
    ⟨0, Nat.pos_of_ne_zero fun h0 => by
      have he : IsEmpty (Fin m.K) := ⟨fun k => by have := k.isLt; omega⟩
      have hs := m.weights_sum
      rw [Fintype.sum_empty] at hs
      norm_num at hs⟩

/-- Action `m.actions (alg2SampleIndex m u)` sampled from mixture `m` using uniform draw `u`. -/
noncomputable def alg2SampleMixture {n : ℕ} (m : Alg2ActionMixture n) (u : ℝ) :
    SelectionAction n :=
  m.actions (alg2SampleIndex m u)

/-- Sample space `ℕ → ℝ` of the planner's independent per-arrival `Uniform([0, 1])` random draws
(Algorithm 2, line 3, p. 19). -/
abbrev Alg2PlannerSpace : Type := ℕ → ℝ

/-- Infinite product of i.i.d. `Uniform([0, 1])` measures for the planner's per-arrival randomness. -/
noncomputable def alg2PlannerMeasure : Measure Alg2PlannerSpace :=
  letI : IsProbabilityMeasure uniformUnitMeasure :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite
      (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])
  Measure.infinitePi (fun _ : ℕ => uniformUnitMeasure)

/-- Sample space of the selection layer: initial draw `((θ, θ_ph))` of permanent keys
`θ : Option (Fin n) → ℝ` on `L ∪ {0}` and phantom key `θ_ph : ℝ` (Algorithm 2, line 1), together
with an infinite tape `ℕ → (Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)` of per-arrival
quantile tie-breakers `ξ_t` and entry coins `ζ_t` for Algorithm 1 (Algorithm 2, line 4). -/
abbrev Alg2SelectionSpace (n : ℕ) : Type :=
  ((Option (Fin n) → ℝ) × ℝ) × (ℕ → (Option (Fin n) → ℝ) × (Option (Fin n) → ℝ))

/-- Probability measure on `Alg2SelectionSpace n`: `keyMeasureWithPhantom (Option (Fin n))` for
the initial permanent keys `(θ, θ_ph)` paired with i.i.d. per-arrival Algorithm-1 coin draws. -/
noncomputable def alg2SelectionMeasure (n : ℕ) : Measure (Alg2SelectionSpace n) :=
  letI : IsProbabilityMeasure uniformUnitMeasure :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite
      (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])
  letI : IsProbabilityMeasure (keyMeasure (Option (Fin n))) := by
    dsimp [keyMeasure]; infer_instance
  letI : IsProbabilityMeasure (keyMeasureWithPhantom (Option (Fin n))) := by
    dsimp [keyMeasureWithPhantom]; infer_instance
  (keyMeasureWithPhantom (Option (Fin n))).prod
    (Measure.infinitePi (fun _ : ℕ =>
      (keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n)))))

/-- Joint probability space `Alg2PlannerSpace × Alg2SelectionSpace n` of Algorithm 2, making the
planner's randomness (`ω.1`) and the selection layer's randomness (`ω.2`) independent and fixed in
advance of all arrivals. -/
abbrev Alg2Space (n : ℕ) : Type :=
  Alg2PlannerSpace × Alg2SelectionSpace n

/-- Product probability measure `alg2PlannerMeasure.prod (alg2SelectionMeasure n)` on
`Alg2Space n`. -/
noncomputable def alg2Measure (n : ℕ) : Measure (Alg2Space n) :=
  alg2PlannerMeasure.prod (alg2SelectionMeasure n)

/-- Single-arrival step of the planner along a sequence of arrivals given a mixture rule `pick` and
planner tape `ω_planner`: computes `pick acc a` from past `(arrival, action)` pairs `acc` and
current arrival `a`, samples an action using `ω_planner acc.length`, and appends `(a, act)`. -/
noncomputable def alg2PlannerStep {n : ℕ}
    (pick : List (Arrival n × SelectionAction n) → Arrival n → Alg2ActionMixture n)
    (ω_planner : Alg2PlannerSpace)
    (acc : List (Arrival n × SelectionAction n)) (a : Arrival n) :
    List (Arrival n × SelectionAction n) :=
  acc ++ [(a, alg2SampleMixture (pick acc a) (ω_planner acc.length))]

/-- Chronological list of past `(arrival, action)` pairs produced by the planner on `history` under
planner sample `ω_planner` and mixture rule `pick` (independent of selection-layer randomness). -/
noncomputable def alg2PlannerHistory {n : ℕ}
    (pick : List (Arrival n × SelectionAction n) → Arrival n → Alg2ActionMixture n)
    (ω_planner : Alg2PlannerSpace) (history : List (Arrival n)) :
    List (Arrival n × SelectionAction n) :=
  history.foldl (alg2PlannerStep pick ω_planner) []

/-- One-step state-and-projection update mapping `Alg2SelectionSpace n` into the Algorithm-1
product sample space along a fixed `(arrival, action)` pair. -/
noncomputable def alg2SelProjStep (n : ℕ)
    (cur : ℕ × (Σ st : SelectionState n, Alg2SelectionSpace n → st.Ω))
    (p : Arrival n × SelectionAction n) :
    ℕ × (Σ st : SelectionState n, Alg2SelectionSpace n → st.Ω) :=
  (cur.1 + 1, ⟨alg1Step cur.2.1 p.1 p.2, fun ω_sel => (cur.2.2 ω_sel, ω_sel.2 cur.1)⟩)

/-- Selection-layer state `alg1Run n hist` paired with the coordinate projection extracting the
corresponding Algorithm-1 sample point from `Alg2SelectionSpace n`. -/
noncomputable def alg2SelProj {n : ℕ}
    (hist : List (Arrival n × SelectionAction n)) :
    Σ st : SelectionState n, Alg2SelectionSpace n → st.Ω :=
  (hist.foldl (alg2SelProjStep n) (0, ⟨alg1Init n, fun ω_sel => ω_sel.1.1⟩)).2

/-- Online assignment rule of Algorithm 2 (with mixture rule `pick`): given prior arrivals
`history` and current arrival `a`, the planner reconstructs its action history `plannerHist` using
only `history` and `ω.1`, samples the current action `act` using `ω.1 history.length`, and the
selection layer runs Algorithm 1 (`alg1Winner`) on `ω.2`, assigning `a` to `some i` when real
vertex `i` wins and discarding (`none`) when the dummy vertex `0` wins. -/
noncomputable def alg2AssignWithPicker {n : ℕ}
    (pick : List (Arrival n × SelectionAction n) → Arrival n → Alg2ActionMixture n)
    (ω : Alg2Space n) (history : List (Arrival n)) (a : Arrival n) : Option (Fin n) :=
  let plannerHist := alg2PlannerHistory pick ω.1 history
  let act := alg2SampleMixture (pick plannerHist a) (ω.1 history.length)
  let sel := alg2SelProj plannerHist
  let coins := ω.2.2 history.length
  Option.join (alg1Winner sel.1 act (sel.2 ω.2) coins.1 coins.2)

/-- The two-layer online algorithm parameterized by an arbitrary planner mixture rule `pick`,
packaged as a `RandomizedOnlineAlgorithm n`. -/
noncomputable def alg2WithPicker {n : ℕ}
    (pick : List (Arrival n × SelectionAction n) → Arrival n → Alg2ActionMixture n) :
    RandomizedOnlineAlgorithm n where
  Ω := Alg2Space n
  μ := alg2Measure n
  isProbabilityMeasure := by
    haveI : IsProbabilityMeasure uniformUnitMeasure :=
      ProbabilityTheory.cond_isProbabilityMeasure_of_finite
        (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])
    haveI : IsProbabilityMeasure (keyMeasure (Option (Fin n))) := by
      dsimp [keyMeasure]; infer_instance
    haveI : IsProbabilityMeasure (keyMeasureWithPhantom (Option (Fin n))) := by
      dsimp [keyMeasureWithPhantom]; infer_instance
    haveI : IsProbabilityMeasure alg2PlannerMeasure := by
      dsimp [alg2PlannerMeasure]; infer_instance
    haveI : IsProbabilityMeasure (alg2SelectionMeasure n) := by
      dsimp [alg2SelectionMeasure]; infer_instance
    dsimp [alg2Measure]
    infer_instance
  assign := alg2AssignWithPicker pick
  measurable_assign := by
    intro history w c
    have hSampleMeas : ∀ (m : Alg2ActionMixture n) (k : Fin m.K),
        MeasurableSet {u : ℝ | alg2SampleIndex m u = k} := by
      intro m k
      have huniq : ∀ u (k₁ k₂ : Fin m.K),
          alg2CumWeight m k₁.val ≤ u → u < alg2CumWeight m (k₁.val + 1) →
          alg2CumWeight m k₂.val ≤ u → u < alg2CumWeight m (k₂.val + 1) →
          k₁ = k₂ := by
        intro u k₁ k₂ h1l h1u h2l h2u
        have hmono : ∀ a b : ℕ, a ≤ b → alg2CumWeight m a ≤ alg2CumWeight m b := by
          intro a b hab
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with hja hjb
          · exact le_rfl
          · exact False.elim (hjb (lt_of_lt_of_le hja hab))
          · exact m.weights_nonneg j
          · exact le_rfl
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have := hmono (k₁.val + 1) k₂.val hlt
          linarith
        · have := hmono (k₂.val + 1) k₁.val hlt
          linarith
      have hpos : 0 < m.K := Nat.pos_of_ne_zero fun h0 => by
        have he : IsEmpty (Fin m.K) := ⟨fun k => by have := k.isLt; omega⟩
        have hs := m.weights_sum
        rw [Fintype.sum_empty] at hs
        norm_num at hs
      let k0 : Fin m.K := ⟨0, hpos⟩
      by_cases hk0 : k = k0
      · subst hk0
        have heq : {u : ℝ | alg2SampleIndex m u = k0} =
            Set.Ico (alg2CumWeight m 0) (alg2CumWeight m 1) ∪
            (⋃ j : Fin m.K, Set.Ico (alg2CumWeight m j.val) (alg2CumWeight m (j.val + 1)))ᶜ := by
          ext u
          simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ico, Set.mem_compl_iff,
            Set.mem_iUnion, not_exists, not_and, not_lt]
          dsimp [alg2SampleIndex]
          split_ifs with h
          · constructor
            · intro hchoose
              left
              have hspec := Classical.choose_spec h
              rw [hchoose] at hspec
              exact hspec
            · rintro (⟨h0, h1⟩ | hnone)
              · exact huniq u (Classical.choose h) k0
                  (Classical.choose_spec h).1 (Classical.choose_spec h).2 h0 h1
              · obtain ⟨j, hj1, hj2⟩ := h
                exact False.elim ((lt_self_iff_false u).mp (lt_of_lt_of_le hj2 (hnone j hj1)))
          · constructor
            · intro _
              right
              intro j hj1
              by_contra hlt
              exact h ⟨j, hj1, not_le.mp hlt⟩
            · intro _
              rfl
        rw [heq]
        exact measurableSet_Ico.union
          (MeasurableSet.compl (MeasurableSet.iUnion fun _ => measurableSet_Ico))
      · have heq : {u : ℝ | alg2SampleIndex m u = k} =
            Set.Ico (alg2CumWeight m k.val) (alg2CumWeight m (k.val + 1)) := by
          ext u
          simp only [Set.mem_setOf_eq, Set.mem_Ico]
          dsimp [alg2SampleIndex]
          split_ifs with h
          · constructor
            · intro hchoose
              have hspec := Classical.choose_spec h
              rw [hchoose] at hspec
              exact hspec
            · rintro ⟨hl, hu⟩
              exact huniq u (Classical.choose h) k
                (Classical.choose_spec h).1 (Classical.choose_spec h).2 hl hu
          · constructor
            · intro h0
              exact False.elim (hk0 h0.symm)
            · rintro ⟨hl, hu⟩
              exact False.elim (h ⟨k, hl, hu⟩)
        rw [heq]
        exact measurableSet_Ico
    have hPlanHist : ∀ (l : List (Arrival n)),
        ∃ S : Set (List (Arrival n × SelectionAction n)),
          S.Finite ∧ (∀ ω_p, alg2PlannerHistory pick ω_p l ∈ S) ∧
          (∀ h ∈ S, MeasurableSet {ω_p : Alg2PlannerSpace | alg2PlannerHistory pick ω_p l = h}) := by
      intro l
      refine List.reverseRecOn l ?_ ?_
      · refine ⟨{[]}, Set.finite_singleton [], fun _ => Set.mem_singleton [], ?_⟩
        intro h hh
        rw [Set.mem_singleton_iff.mp hh]
        simp [alg2PlannerHistory]
      · intro pref a ih
        rcases ih with ⟨S, hSfin, hSmem, hSmeas⟩
        have hstep_len : ∀ ω_p, (alg2PlannerHistory pick ω_p pref).length = pref.length := by
          intro ω_p
          have hgen : ∀ (xs : List (Arrival n)) (acc : List (Arrival n × SelectionAction n)),
              (xs.foldl (alg2PlannerStep pick ω_p) acc).length = acc.length + xs.length := by
            intro xs
            induction xs with
            | nil => intro acc; simp
            | cons x xs ihx =>
              intro acc
              simp only [List.foldl_cons, List.length_cons]
              rw [ihx]
              simp only [alg2PlannerStep, List.length_append, List.length_singleton]
              omega
          simpa [alg2PlannerHistory] using hgen pref []
        have hfold_app : ∀ ω_p,
            alg2PlannerHistory pick ω_p (pref ++ [a]) =
              alg2PlannerHistory pick ω_p pref ++
                [(a, alg2SampleMixture (pick (alg2PlannerHistory pick ω_p pref) a)
                  (ω_p pref.length))] := by
          intro ω_p
          simp only [alg2PlannerHistory, List.foldl_append, List.foldl_cons, List.foldl_nil]
          simp only [alg2PlannerStep]
          rw [show (pref.foldl (alg2PlannerStep pick ω_p) []).length = pref.length from hstep_len ω_p]
        let f : (Σ h : S, Fin (pick h.1 a).K) → List (Arrival n × SelectionAction n) :=
          fun ⟨h, k⟩ => h.1 ++ [(a, (pick h.1 a).actions k)]
        haveI : Finite S := hSfin.to_subtype
        let S' : Set (List (Arrival n × SelectionAction n)) := Set.range f
        refine ⟨S', Set.finite_range f, ?_, ?_⟩
        · intro ω_p
          rw [hfold_app ω_p]
          let h : S := ⟨alg2PlannerHistory pick ω_p pref, hSmem ω_p⟩
          let k : Fin (pick h.1 a).K := alg2SampleIndex (pick h.1 a) (ω_p pref.length)
          exact ⟨⟨h, k⟩, rfl⟩
        · intro h' _
          have heq : {ω_p : Alg2PlannerSpace | alg2PlannerHistory pick ω_p (pref ++ [a]) = h'} =
              ⋃ (p : {p : Σ h : S, Fin (pick h.1 a).K // f p = h'}),
                ({ω_p | alg2PlannerHistory pick ω_p pref = p.1.1.1} ∩
                 {ω_p | alg2SampleIndex (pick p.1.1.1 a) (ω_p pref.length) = p.1.2}) := by
            ext ω_p
            simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Subtype.exists]
            constructor
            · intro hω
              rw [hfold_app] at hω
              refine ⟨⟨⟨alg2PlannerHistory pick ω_p pref, hSmem ω_p⟩,
                alg2SampleIndex (pick (alg2PlannerHistory pick ω_p pref) a) (ω_p pref.length)⟩,
                hω, rfl, rfl⟩
            · rintro ⟨⟨⟨h, hhS⟩, k⟩, hfk, h1, h2⟩
              rw [hfold_app, h1]
              dsimp [alg2SampleMixture]
              rw [h2]
              exact hfk
          rw [heq]
          refine MeasurableSet.iUnion fun p => ?_
          refine (hSmeas p.1.1.1 p.1.1.2).inter ?_
          exact (hSampleMeas (pick p.1.1.1 a) p.1.2).preimage (measurable_pi_apply pref.length)
    have hKeyClassMeas : Measurable (keyClassOfKey : ℝ → KeyClass) := by
      refine Measurable.ite measurableSet_Iio measurable_const ?_
      refine Measurable.ite measurableSet_Iio measurable_const ?_
      exact Measurable.ite measurableSet_Iio measurable_const measurable_const
    have hOrdMeas : Measurable (permanentOrderOfKeys : (Option (Fin n) → ℝ) → PermanentOrder (Option (Fin n))) := by
      intro s _
      haveI : Finite (PermanentOrder (Option (Fin n))) := inferInstance
      let S := {π : PermanentOrder (Option (Fin n)) | π ∈ s}
      have hSfin : S.Finite := Set.toFinite S
      rw [show (permanentOrderOfKeys : (Option (Fin n) → ℝ) → PermanentOrder (Option (Fin n))) ⁻¹' s =
          ⋃ π ∈ S, {θ | permanentOrderOfKeys θ = π} by ext θ; simp [S]]
      refine MeasurableSet.biUnion hSfin.countable fun π _ => ?_
      let e₀ := Fintype.equivFin (Option (Fin n))
      let rel : (Option (Fin n) → ℝ) → Option (Fin n) → Option (Fin n) → Prop :=
        fun θ i j => θ i < θ j ∨ (θ i = θ j ∧ e₀ i < e₀ j)
      have hrel_iff : ∀ θ i j,
          (permanentOrderOfKeys θ).rank i < (permanentOrderOfKeys θ).rank j ↔ rel θ i j := by
        intro θ i j
        dsimp [permanentOrderOfKeys]
        let f : Option (Fin n) → Lex (ℝ × Fin (Fintype.card (Option (Fin n)))) :=
          fun v => toLex (θ v, e₀ v)
        have h_inj : Function.Injective f := fun a b hab => by
          have h1 : (θ a, e₀ a) = (θ b, e₀ b) := ofLex.injective hab
          exact e₀.injective (Prod.ext_iff.mp h1).2
        let lo : LinearOrder (Option (Fin n)) := LinearOrder.lift' f h_inj
        let iso := @monoEquivOfFin (Option (Fin n)) _ lo (Fintype.card (Option (Fin n))) rfl
        have h1 : iso.toEquiv.symm i < iso.toEquiv.symm j ↔ lo.lt i j := by
          constructor
          · intro hlt
            have hle : lo.le (iso (iso.toEquiv.symm i)) (iso (iso.toEquiv.symm j)) :=
              iso.monotone hlt.le
            change lo.le (iso.toEquiv (iso.toEquiv.symm i)) (iso.toEquiv (iso.toEquiv.symm j)) at hle
            rw [iso.toEquiv.apply_symm_apply, iso.toEquiv.apply_symm_apply] at hle
            exact @lt_of_le_of_ne _ lo.toPartialOrder _ _ hle (fun heq =>
              hlt.ne (congrArg iso.toEquiv.symm heq))
          · intro hlt
            by_contra hnot
            rw [not_lt] at hnot
            have hle : lo.le (iso (iso.toEquiv.symm j)) (iso (iso.toEquiv.symm i)) :=
              iso.monotone hnot
            change lo.le (iso.toEquiv (iso.toEquiv.symm j)) (iso.toEquiv (iso.toEquiv.symm i)) at hle
            rw [iso.toEquiv.apply_symm_apply, iso.toEquiv.apply_symm_apply] at hle
            exact (@not_le_of_gt _ lo.toPartialOrder.toPreorder _ _ hlt) hle
        change iso.toEquiv.symm i < iso.toEquiv.symm j ↔ rel θ i j
        rw [h1]
        exact @Prod.Lex.lt_iff ℝ (Fin (Fintype.card (Option (Fin n)))) _ _ _ _
      have heq : {θ : Option (Fin n) → ℝ | permanentOrderOfKeys θ = π} =
          (⋂ i : Option (Fin n), {θ | keyClassOfKey (θ i) = π.keyClass i}) ∩
            (⋂ i : Option (Fin n), ⋂ j : Option (Fin n), {θ | rel θ i j ↔ π.rank i < π.rank j}) := by
        ext θ
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
        constructor
        · rintro rfl
          exact ⟨fun _ => rfl, fun i j => (hrel_iff θ i j).symm⟩
        · rintro ⟨hkc, hrk⟩
          have hrank_eq : (permanentOrderOfKeys θ).rank = π.rank := by
            ext i
            have hcard : ∀ (r : Option (Fin n) ≃ Fin (Fintype.card (Option (Fin n)))),
                (r i).val = (Finset.univ.filter (fun j => r j < r i)).card := by
              intro r
              have hb : (Finset.univ.filter (fun j => r j < r i)).card =
                  (Finset.univ.filter (fun k : Fin (Fintype.card (Option (Fin n))) => k < r i)).card := by
                refine Finset.card_bij (fun j _ => r j) ?_ ?_ ?_
                · intro j hj
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                  exact hj
                · intro j₁ _ j₂ _ h; exact r.injective h
                · intro k hk
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                  exact ⟨r.symm k, by simpa using hk, by simp⟩
              rw [hb]
              have hf : Finset.univ.filter (fun k : Fin (Fintype.card (Option (Fin n))) => k < r i) =
                  Finset.Iio (r i) := by
                ext k; simp
              rw [hf, Fin.card_Iio]
            rw [hcard (permanentOrderOfKeys θ).rank, hcard π.rank]
            congr 1
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hrel_iff θ j i, hrk j i]
          cases hpo : permanentOrderOfKeys θ with
          | mk rk kc mono =>
            have hrk' : rk = π.rank := by
              have hr := hrank_eq
              rw [hpo] at hr
              exact hr
            have hkc' : kc = π.keyClass := funext fun i => by
              have hki := hkc i
              change (permanentOrderOfKeys θ).keyClass i = π.keyClass i at hki
              rw [hpo] at hki
              exact hki
            cases π with
            | mk rk₂ kc₂ mono₂ =>
              simp only at hrk' hkc'
              subst hrk' hkc'
              rfl
      rw [heq]
      refine MeasurableSet.inter ?_ ?_
      · refine MeasurableSet.iInter fun i => ?_
        exact (measurableSet_singleton (π.keyClass i)).preimage
          (hKeyClassMeas.comp (measurable_pi_apply i))
      · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
        have hrel_meas : MeasurableSet {θ : Option (Fin n) → ℝ | rel θ i j} := by
          by_cases he : e₀ i < e₀ j
          · rw [show {θ : Option (Fin n) → ℝ | rel θ i j} =
                {θ | θ i < θ j} ∪ {θ | θ i = θ j} by ext θ; simp [rel, he]]
            exact (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)).union
              (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j))
          · rw [show {θ : Option (Fin n) → ℝ | rel θ i j} =
                {θ | θ i < θ j} by ext θ; simp [rel, he]]
            exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
        by_cases hp : π.rank i < π.rank j
        · rw [show {θ : Option (Fin n) → ℝ | rel θ i j ↔ π.rank i < π.rank j} =
              {θ | rel θ i j} by ext θ; simp [hp]]
          exact hrel_meas
        · rw [show {θ : Option (Fin n) → ℝ | rel θ i j ↔ π.rank i < π.rank j} =
              {θ | rel θ i j}ᶜ by ext θ; simp [hp]]
          exact hrel_meas.compl
    have hBitAndWinner : ∀ (st : SelectionState n) (act : SelectionAction n),
        @Measurable st.Ω (PermanentOrder (Option (Fin n))) st.instMeasurableSpace _ st.order →
        (∀ i, @Measurable st.Ω (VertexRecord n) st.instMeasurableSpace _ (fun ω => st.record ω i)) →
        (∀ i, @Measurable st.Ω ℝ st.instMeasurableSpace _ (fun ω => st.value ω i)) →
        (∀ i, (Set.range (fun ω => st.value ω i)).Finite) →
        (∀ (i : Option (Fin n)) (b : Bool),
          @MeasurableSet (st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)))
            (@Prod.instMeasurableSpace _ _ st.instMeasurableSpace _)
            {q | alg1EntryBit st act q.1 q.2.1 q.2.2 i = b}) ∧
        (∀ J : Option (Option (Fin n)),
          @MeasurableSet (st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)))
            (@Prod.instMeasurableSpace _ _ st.instMeasurableSpace _)
            {q | alg1Winner st act q.1 q.2.1 q.2.2 = J}) := by
      intro st act hOrd hRec hVal hValFin
      letI := st.instMeasurableSpace
      have hCQ : ∀ i, Measurable (fun q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
          st.condQuantile i q.1 (q.2.1 i)) := by
        intro i
        have hfn : ∀ (g : VertexRecord n → ℝ → ℝ),
            Measurable (fun ω : st.Ω => g (st.record ω i) (st.value ω i)) := by
          intro g s hs
          have heq : (fun ω : st.Ω => g (st.record ω i) (st.value ω i)) ⁻¹' s =
              ⋃ r ∈ Set.range (fun ω => st.value ω i),
                ({ω | st.value ω i = r} ∩ {ω | g (st.record ω i) r ∈ s}) := by
            ext ω
            simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq,
              Set.mem_range, exists_prop]
            constructor
            · intro hmem
              exact ⟨st.value ω i, ⟨ω, rfl⟩, rfl, hmem⟩
            · rintro ⟨r, _, hr, hmem⟩
              rw [hr]
              exact hmem
          rw [heq]
          refine MeasurableSet.biUnion (hValFin i).countable fun r _ => ?_
          refine ((measurableSet_singleton r).preimage (hVal i)).inter ?_
          have htop : Measurable (fun h : VertexRecord n => g h r) :=
            fun t _ => (MeasurableSpace.measurableSet_top : MeasurableSet _)
          exact hs.preimage (htop.comp (hRec i))
        have h1 : Measurable (fun ω : st.Ω =>
            condProb st.μ (fun ω' => st.record ω' i) (st.record ω i) {ω' | st.value ω' i < st.value ω i}) :=
          hfn (fun h r => condProb st.μ (fun ω' => st.record ω' i) h {ω' | st.value ω' i < r})
        have h2 : Measurable (fun ω : st.Ω =>
            condProb st.μ (fun ω' => st.record ω' i) (st.record ω i) {ω' | st.value ω' i = st.value ω i}) :=
          hfn (fun h r => condProb st.μ (fun ω' => st.record ω' i) h {ω' | st.value ω' i = r})
        refine (h1.comp measurable_fst).add ?_
        exact ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).mul (h2.comp measurable_fst)
      have hBit : ∀ (i : Option (Fin n)) (b : Bool),
          MeasurableSet {q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) |
            alg1EntryBit st act q.1 q.2.1 q.2.2 i = b} := by
        intro i b
        have heq : {q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) |
            alg1EntryBit st act q.1 q.2.1 q.2.2 i = b} =
            ⋃ π : PermanentOrder (Option (Fin n)),
              ({q | st.order q.1 = π} ∩
                {q | (if 0 < act.d i then
                  if q.2.2 i < deriv (act.Z i π) (st.condQuantile i q.1 (q.2.1 i)) /
                      (alg1PredMass act.d π i + act.d i) then true else false
                  else false) = b}) := by
          ext q
          simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
          constructor
          · intro hq
            refine ⟨st.order q.1, rfl, ?_⟩
            simpa [alg1EntryBit] using hq
          · rintro ⟨π, hπ, hq⟩
            simpa [alg1EntryBit, hπ] using hq
        rw [heq]
        refine MeasurableSet.iUnion fun π => ?_
        refine ((measurableSet_singleton π).preimage (hOrd.comp measurable_fst)).inter ?_
        by_cases hd : 0 < act.d i
        · simp only [hd, ↓reduceIte]
          have hlt : MeasurableSet {q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) |
              q.2.2 i < deriv (act.Z i π) (st.condQuantile i q.1 (q.2.1 i)) /
                  (alg1PredMass act.d π i + act.d i)} :=
            measurableSet_lt
              ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
              (((measurable_deriv (act.Z i π)).comp (hCQ i)).div_const _)
          cases b
          · have heq2 : {q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) |
                (if q.2.2 i < deriv (act.Z i π) (st.condQuantile i q.1 (q.2.1 i)) /
                    (alg1PredMass act.d π i + act.d i) then true else false) = false} =
                {q | q.2.2 i < deriv (act.Z i π) (st.condQuantile i q.1 (q.2.1 i)) /
                    (alg1PredMass act.d π i + act.d i)}ᶜ := by
              ext q; simp
            rw [heq2]; exact hlt.compl
          · have heq2 : {q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) |
                (if q.2.2 i < deriv (act.Z i π) (st.condQuantile i q.1 (q.2.1 i)) /
                    (alg1PredMass act.d π i + act.d i) then true else false) = true} =
                {q | q.2.2 i < deriv (act.Z i π) (st.condQuantile i q.1 (q.2.1 i)) /
                    (alg1PredMass act.d π i + act.d i)} := by
              ext q; simp
            rw [heq2]; exact hlt
        · simp only [hd, ↓reduceIte]
          cases b <;> simp
      refine ⟨hBit, ?_⟩
      intro J
      have heq : {q : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) |
          alg1Winner st act q.1 q.2.1 q.2.2 = J} =
          ⋃ π : PermanentOrder (Option (Fin n)),
            ({q | st.order q.1 = π} ∩
              {q | π.scanOrder.foldl
                (fun cur i => if alg1EntryBit st act q.1 q.2.1 q.2.2 i then some i else cur)
                none = J}) := by
        ext q
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
        constructor
        · intro hq
          refine ⟨st.order q.1, rfl, ?_⟩
          simpa [alg1Winner] using hq
        · rintro ⟨π, hπ, hq⟩
          simpa [alg1Winner, hπ] using hq
      rw [heq]
      refine MeasurableSet.iUnion fun π => ?_
      refine ((measurableSet_singleton π).preimage (hOrd.comp measurable_fst)).inter ?_
      have hfold : ∀ (l : List (Option (Fin n)))
          (cur : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) → Option (Option (Fin n))),
          (∀ x, MeasurableSet {q | cur q = x}) →
          ∀ x, MeasurableSet {q | l.foldl
            (fun c i => if alg1EntryBit st act q.1 q.2.1 q.2.2 i then some i else c) (cur q) = x} := by
        intro l
        induction l with
        | nil => intro cur hc x; simpa using hc x
        | cons a xs ih =>
          intro cur hc
          simp only [List.foldl_cons]
          refine ih (fun q => if alg1EntryBit st act q.1 q.2.1 q.2.2 a then some a else cur q) ?_
          intro x
          by_cases hx : x = some a
          · subst hx
            have heqx : {q | (if alg1EntryBit st act q.1 q.2.1 q.2.2 a then some a else cur q) = some a} =
                {q | alg1EntryBit st act q.1 q.2.1 q.2.2 a = true} ∪
                ({q | alg1EntryBit st act q.1 q.2.1 q.2.2 a = false} ∩ {q | cur q = some a}) := by
              ext q; cases h : alg1EntryBit st act q.1 q.2.1 q.2.2 a <;> simp [h]
            rw [heqx]
            exact (hBit a true).union ((hBit a false).inter (hc (some a)))
          · have heqx : {q | (if alg1EntryBit st act q.1 q.2.1 q.2.2 a then some a else cur q) = x} =
                {q | alg1EntryBit st act q.1 q.2.1 q.2.2 a = false} ∩ {q | cur q = x} := by
              ext q; cases h : alg1EntryBit st act q.1 q.2.1 q.2.2 a <;> simp [h, Ne.symm hx]
            rw [heqx]
            exact (hBit a false).inter (hc x)
      exact hfold π.scanOrder (fun _ => none) (fun x => by
        by_cases hx : none = x <;> simp [hx]) J
    have hSelMeas : ∀ (hist : List (Arrival n × SelectionAction n)),
        let sel := alg2SelProj hist
        letI := sel.1.instMeasurableSpace
        Measurable sel.2 ∧
        Measurable sel.1.order ∧
        (∀ i, Measurable (fun q => sel.1.record q i)) ∧
        (∀ i, Measurable (fun q => sel.1.value q i)) ∧
        (∀ i, (Set.range (fun q => sel.1.value q i)).Finite) := by
      intro hist
      refine List.reverseRecOn hist ?_ ?_
      · dsimp [alg2SelProj, alg1Init]
        refine ⟨measurable_fst.comp measurable_fst, hOrdMeas, ?_, ?_, ?_⟩
        · intro i
          have htop : Measurable (fun π : PermanentOrder (Option (Fin n)) => initRecord π) :=
            fun t _ => (MeasurableSpace.measurableSet_top : MeasurableSet _)
          exact htop.comp hOrdMeas
        · intro i
          exact measurable_const
        · intro i
          exact (Set.finite_singleton 0).subset (by rintro y ⟨θ, rfl⟩; simp)
      · intro pref p ih
        let cur := pref.foldl (alg2SelProjStep n) (0, ⟨alg1Init n, fun ω_sel => ω_sel.1.1⟩)
        have ih' : letI := cur.2.1.instMeasurableSpace
            Measurable cur.2.2 ∧ Measurable cur.2.1.order ∧
            (∀ i, Measurable (fun q => cur.2.1.record q i)) ∧
            (∀ i, Measurable (fun q => cur.2.1.value q i)) ∧
            (∀ i, (Set.range (fun q => cur.2.1.value q i)).Finite) := ih
        rcases ih' with ⟨hProj, hOrd, hRec, hVal, hValFin⟩
        have hbw := hBitAndWinner cur.2.1 p.2 hOrd hRec hVal hValFin
        have hstep_eq : alg2SelProj (pref ++ [p]) = (alg2SelProjStep n cur p).2 := by
          simp only [alg2SelProj, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rfl
        letI := cur.2.1.instMeasurableSpace
        rw [hstep_eq]
        dsimp [alg2SelProjStep, alg1Step]
        refine ⟨hProj.prodMk ((measurable_pi_apply cur.1).comp measurable_snd),
          hOrd.comp measurable_fst, ?_, ?_, ?_⟩
        · intro i s _
          have heq : (fun q : cur.2.1.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
              ({ order := (cur.2.1.record q.1 i).order
                 steps := (cur.2.1.record q.1 i).steps ++
                   [⟨alg1EntryBefore (cur.2.1.order q.1) (alg1EntryBit cur.2.1 p.2 q.1 q.2.1 q.2.2) i,
                     alg1EarlierWinner (cur.2.1.order q.1) (alg1Winner cur.2.1 p.2 q.1 q.2.1 q.2.2) i⟩] } :
                VertexRecord n)) ⁻¹' s =
              ⋃ (π : PermanentOrder (Option (Fin n))) (χ : Option (Fin n) → Bool)
                (J : Option (Option (Fin n))),
                ({q | cur.2.1.order q.1 = π} ∩
                 (⋂ j : Option (Fin n), {q | alg1EntryBit cur.2.1 p.2 q.1 q.2.1 q.2.2 j = χ j}) ∩
                 {q | alg1Winner cur.2.1 p.2 q.1 q.2.1 q.2.2 = J} ∩
                 {q | ({ order := (cur.2.1.record q.1 i).order
                         steps := (cur.2.1.record q.1 i).steps ++
                           [⟨alg1EntryBefore π χ i, alg1EarlierWinner π J i⟩] } : VertexRecord n) ∈ s}) := by
            ext q
            simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
            change _ ∈ s ↔ _
            constructor
            · intro hq
              exact ⟨cur.2.1.order q.1, alg1EntryBit cur.2.1 p.2 q.1 q.2.1 q.2.2,
                alg1Winner cur.2.1 p.2 q.1 q.2.1 q.2.2, ⟨⟨rfl, fun _ => rfl⟩, rfl⟩, hq⟩
            · rintro ⟨π, χ, J, ⟨⟨h1, h2⟩, h3⟩, h4⟩
              have hχ : alg1EntryBit cur.2.1 p.2 q.1 q.2.1 q.2.2 = χ := funext h2
              change ({ order := _, steps := _ } : VertexRecord n) ∈ s at h4
              change ({ order := _, steps := _ } : VertexRecord n) ∈ s
              rw [h1, hχ, h3]
              exact h4
          rw [heq]
          refine MeasurableSet.iUnion fun π => MeasurableSet.iUnion fun χ => MeasurableSet.iUnion fun J => ?_
          refine (((((measurableSet_singleton π).preimage (hOrd.comp measurable_fst)).inter
            (MeasurableSet.iInter fun j => hbw.1 j (χ j))).inter
            (hbw.2 J)).inter ?_)
          have htop : Measurable (fun r : VertexRecord n =>
              ({ order := r.order
                 steps := r.steps ++ [⟨alg1EntryBefore π χ i, alg1EarlierWinner π J i⟩] } :
                VertexRecord n)) :=
            fun t _ => (MeasurableSpace.measurableSet_top : MeasurableSet _)
          exact (MeasurableSpace.measurableSet_top : MeasurableSet s).preimage
            (htop.comp ((hRec i).comp measurable_fst))
        · intro i
          refine Measurable.ite (hbw.2 (some i)) ?_ ?_
          · exact ((hVal i).comp measurable_fst).max measurable_const
          · exact (hVal i).comp measurable_fst
        · intro i
          have hsub : Set.range (fun q : cur.2.1.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) =>
              if alg1Winner cur.2.1 p.2 q.1 q.2.1 q.2.2 = some i then
                max (cur.2.1.value q.1 i) (vertexWeight p.1 i)
              else cur.2.1.value q.1 i) ⊆
              Set.range (fun ω => cur.2.1.value ω i) ∪
                ((fun v => max v (vertexWeight p.1 i)) '' Set.range (fun ω => cur.2.1.value ω i)) := by
            rintro y ⟨q, rfl⟩
            dsimp only
            by_cases hw : alg1Winner cur.2.1 p.2 q.1 q.2.1 q.2.2 = some i
            · rw [if_pos hw]; right; exact ⟨cur.2.1.value q.1 i, ⟨q.1, rfl⟩, rfl⟩
            · rw [if_neg hw]; left; exact ⟨q.1, rfl⟩
          exact ((hValFin i).union ((hValFin i).image _)).subset hsub
    rcases hPlanHist history with ⟨S, hSfin, hSmem, hSmeas⟩
    have heq : {ω : Alg2Space n | alg2AssignWithPicker pick ω history w = c} =
        ⋃ (h : S) (k : Fin (pick h.1 w).K),
          ({ω : Alg2Space n | alg2PlannerHistory pick ω.1 history = h.1} ∩
           {ω : Alg2Space n | alg2SampleIndex (pick h.1 w) (ω.1 history.length) = k} ∩
           {ω : Alg2Space n | Option.join (alg1Winner (alg2SelProj h.1).1 ((pick h.1 w).actions k)
             ((alg2SelProj h.1).2 ω.2) (ω.2.2 history.length).1 (ω.2.2 history.length).2) = c}) := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hω
        let h : S := ⟨alg2PlannerHistory pick ω.1 history, hSmem ω.1⟩
        let k : Fin (pick h.1 w).K := alg2SampleIndex (pick h.1 w) (ω.1 history.length)
        refine ⟨h, k, ⟨rfl, rfl⟩, ?_⟩
        simpa [alg2AssignWithPicker, alg2SampleMixture, h, k] using hω
      · rintro ⟨h, k, ⟨h1, h2⟩, h3⟩
        dsimp [alg2AssignWithPicker, alg2SampleMixture]
        rw [h1, h2]
        exact h3
    rw [heq]
    haveI : Finite S := hSfin.to_subtype
    refine MeasurableSet.iUnion fun h => MeasurableSet.iUnion fun k => ?_
    refine (((hSmeas h.1 h.2).preimage measurable_fst).inter ?_).inter ?_
    · exact (hSampleMeas (pick h.1 w) k).preimage ((measurable_pi_apply history.length).comp measurable_fst)
    · have hsm := hSelMeas h.1
      let sel := alg2SelProj h.1
      letI := sel.1.instMeasurableSpace
      have hbw := hBitAndWinner sel.1 ((pick h.1 w).actions k) hsm.2.1 hsm.2.2.1 hsm.2.2.2.1 hsm.2.2.2.2
      have harg : Measurable (fun ω : Alg2Space n =>
          (sel.2 ω.2, ((ω.2.2 history.length).1, (ω.2.2 history.length).2))) :=
        (hsm.1.comp measurable_snd).prodMk
          ((measurable_fst.comp ((measurable_pi_apply history.length).comp
              (measurable_snd.comp measurable_snd))).prodMk
           (measurable_snd.comp ((measurable_pi_apply history.length).comp
              (measurable_snd.comp measurable_snd))))
      have heqJ : {ω : Alg2Space n | Option.join (alg1Winner sel.1 ((pick h.1 w).actions k)
          (sel.2 ω.2) (ω.2.2 history.length).1 (ω.2.2 history.length).2) = c} =
          ⋃ J ∈ {J : Option (Option (Fin n)) | Option.join J = c},
            {ω : Alg2Space n | alg1Winner sel.1 ((pick h.1 w).actions k)
              (sel.2 ω.2) (ω.2.2 history.length).1 (ω.2.2 history.length).2 = J} := by
        ext ω; simp
      rw [heqJ]
      refine MeasurableSet.biUnion (Set.toFinite _).countable fun J _ => ?_
      exact (hbw.2 J).preimage harg

/-- Algorithm 2 (existential version, p. 19): before arrivals begin, the selection layer draws
independent `Uniform([0, 1])` permanent keys `θ_i` for `i ∈ L ∪ {0}` and the phantom key; at each
arrival `a`, the planner computes potentials `Φ_i` and `(G^ξ, Φ_i^ξ)` from past planner actions,
selects a minimax mixture guaranteed by Lemma 6.3 (`alg2Mixture`), samples an action `ξ = (d, Z)`
using its own independent randomness, and runs Algorithm 1 (`alg1Winner`) on the selection layer. -/
noncomputable def alg2 (n : ℕ) : RandomizedOnlineAlgorithm n :=
  alg2WithPicker (alg2Mixture n)

end UL
