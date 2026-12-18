import Mathlib
import UL.Def.def_e_q_game
set_option autoImplicit false

/-! Definition E.2 (paper p.43). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

open MeasureTheory

/-- The all-dummy action taken at arrival `j` when the largest weight offered so far is `V = 0`
(Definition E.2, p. 43): places all selection mass on the dummy vertex `none` with the identity
control `fun r => r`. -/
noncomputable def allDummyAction {n : ℕ} : SelectionAction n where
  d i := if i = none then 1 else 0
  d_mem_simplex := by
    refine ⟨fun i => by dsimp; split_ifs <;> norm_num, ?_⟩
    simp
  Z i _ r := if i = none then r else 0
  isControl i π hi := by
    have hinone : i = none := by
      by_contra hne
      simp [hne] at hi
    subst hinone
    have hx : alg1PredMass (fun j : Option (Fin n) => if j = none then (1 : ℝ) else 0) π none = 0 := by
      dsimp [alg1PredMass]
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hlt hnone
      · subst hnone
        exact absurd hlt (lt_irrefl _)
      · rfl
      · rfl
    rw [hx]
    dsimp [IsControl]
    refine ⟨⟨continuous_id.continuousOn, fun k _ => ⟨1, 0, fun r _ => by simp⟩⟩,
      by simp, by simp, ?_, fun r _ => by simp⟩
    intro k _ r _
    have hderiv : deriv (fun x : ℝ => x) r = 1 := by simpa using (deriv_id'' (𝕜 := ℝ) r)
    simp [hderiv]

/-- The finite set of all weights offered across past arrivals `history` and the current arrival
`a`, together with `0`. -/
noncomputable def offeredWeightsFinset {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) : Finset ℝ :=
  open Classical in
  insert 0
    (((history.map Prod.fst ++ [a]).toFinset).biUnion fun arr =>
      (Finset.univ : Finset (Option (Fin n))).image (vertexWeight arr))

/-- The largest weight `V` offered so far across all past arrivals `history` and the current
arrival `a` (`0` if all offered weights are `0` or `n = 0`; Definition E.2, p. 43). -/
noncomputable def maxOfferedWeight {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) : ℝ :=
  (offeredWeightsFinset history a).max' (Finset.insert_nonempty _ _)

/-- Strictly increasing enumeration `0 = u_0 < u_1 < ... < u_m = V` of the distinct offered
weights in `offeredWeightsFinset history a`, splitting `[0, V]` at all past and present offers
(Definition E.2, p. 43). -/
noncomputable def offerCuts {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) :
    Fin (offeredWeightsFinset history a).card ↪o ℝ :=
  (offeredWeightsFinset history a).orderEmbOfFin rfl

/-- Discrete interval distribution over the `m = card - 1` subintervals `[u_k, u_{k+1}]` of
`[0, V]` induced by `offerCuts history a`, sampling interval `k` with probability
`(u_{k+1} - u_k) / V` when `V > 0` (Definition E.2, p. 43). -/
noncomputable def levelIntervalPMF {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n)
    (hV : 0 < maxOfferedWeight history a) :
    PMF (Fin ((offeredWeightsFinset history a).card - 1)) :=
  let S := offeredWeightsFinset history a
  let V := maxOfferedWeight history a
  let m := S.card - 1
  have hmem0 : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
  have hmemV : V ∈ S := Finset.max'_mem S (Finset.insert_nonempty _ _)
  have hcard : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨0, hmem0, V, hmemV, hV.ne⟩
  have hm : m + 1 = S.card := Nat.sub_add_cancel (by omega)
  let u : Fin (m + 1) → ℝ := fun idx => offerCuts history a (idx.cast hm)
  have hu_mono : Monotone u := by
    intro i j hij
    exact (offerCuts history a).monotone (show i.cast hm ≤ j.cast hm from hij)
  have hu_nonneg : ∀ x ∈ S, (0 : ℝ) ≤ x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rfl
    · rw [Finset.mem_biUnion] at hx'
      rcases hx' with ⟨arr, _, hxi⟩
      rw [Finset.mem_image] at hxi
      rcases hxi with ⟨i, _, rfl⟩
      cases i with
      | none => exact le_rfl
      | some j => exact arr.weight_nonneg j
  have hrange : Set.range (offerCuts history a) = (S : Set ℝ) :=
    Finset.range_orderEmbOfFin S rfl
  have hu0 : u 0 = 0 := by
    have h0_mem_u : u 0 ∈ S := Finset.orderEmbOfFin_mem S rfl _
    have h0_range : (0 : ℝ) ∈ Set.range (offerCuts history a) := hrange.symm ▸ hmem0
    rcases h0_range with ⟨j0, hj0⟩
    have hle0 : u 0 ≤ 0 := by
      calc u 0 ≤ u (j0.cast hm.symm) := hu_mono (Fin.zero_le _)
        _ = offerCuts history a j0 := by simp [u]
        _ = 0 := hj0
    exact le_antisymm hle0 (hu_nonneg _ h0_mem_u)
  have hu_last : u (Fin.last m) = V := by
    have hlast_mem : u (Fin.last m) ∈ S := Finset.orderEmbOfFin_mem S rfl _
    have hleV : u (Fin.last m) ≤ V := Finset.le_max' S _ hlast_mem
    have hV_range : V ∈ Set.range (offerCuts history a) := hrange.symm ▸ hmemV
    rcases hV_range with ⟨jV, hjV⟩
    have hVle : V ≤ u (Fin.last m) := by
      calc V = offerCuts history a jV := hjV.symm
        _ = u (jV.cast hm.symm) := by simp [u]
        _ ≤ u (Fin.last m) := hu_mono (Fin.le_last _)
    exact le_antisymm hleV hVle
  PMF.ofFintype
    (fun k : Fin m => ENNReal.ofReal ((u k.succ - u k.castSucc) / V))
    (by
      have hnonneg : ∀ k : Fin m, 0 ≤ (u k.succ - u k.castSucc) / V := fun k =>
        div_nonneg (sub_nonneg.mpr (hu_mono k.castSucc_le_succ)) hV.le
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hnonneg k)]
      have hsum_num : ∑ k : Fin m, (u k.succ - u k.castSucc) = V := by
        let f : ℕ → ℝ := fun k => if hk : k ≤ m then u ⟨k, by omega⟩ else 0
        have hsum_range :
            ∑ k : Fin m, (u k.succ - u k.castSucc) = ∑ k ∈ Finset.range m, (f (k + 1) - f k) := by
          rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => f (k + 1) - f k)]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hkm : k.val < m := k.isLt
          simp only [f, hkm.le, Nat.succ_le_of_lt hkm, ↓reduceDIte]
          congr 2 <;> ext <;> simp [Fin.succ, Fin.castSucc]
        rw [hsum_range, Finset.sum_range_sub f m]
        have hfm : f m = u (Fin.last m) := by simp [f, Fin.last]
        have hf0 : f 0 = u 0 := by simp [f]
        rw [hfm, hf0, hu_last, hu0, sub_zero]
      have hsum : ∑ k : Fin m, (u k.succ - u k.castSucc) / V = 1 := by
        rw [← Finset.sum_div, hsum_num, div_self hV.ne']
      rw [hsum, ENNReal.ofReal_one])

/-- Level sampling distribution on `[0, V]` (Definition E.2, p. 43): when `V > 0`, split `[0, V]`
at all past and present offers, sample one interval `[u_k, u_{k+1}]` with probability proportional
to its length `(u_{k+1} - u_k) / V`, and draw `w` uniformly inside `[u_k, u_{k+1}]`; when `V = 0`,
defaults to `Measure.dirac 0`. -/
noncomputable def levelMeasure {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) : Measure ℝ :=
  open Classical in
  if hV : 0 < maxOfferedWeight history a then
    let S := offeredWeightsFinset history a
    let m := S.card - 1
    have hmem0 : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
    have hmemV : maxOfferedWeight history a ∈ S := Finset.max'_mem S (Finset.insert_nonempty _ _)
    have hcard : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨0, hmem0, _, hmemV, hV.ne⟩
    have hm : m + 1 = S.card := Nat.sub_add_cancel (by omega)
    let u : Fin (m + 1) → ℝ := fun idx => offerCuts history a (idx.cast hm)
    Measure.map
      (fun p : Fin m × ℝ => u p.1.castSucc + p.2 * (u p.1.succ - u p.1.castSucc))
      ((levelIntervalPMF history a hV).toMeasure.prod uniformUnitMeasure)
  else
    Measure.dirac 0

/-- Exact normalized payoff gradient coordinate `g_i = (D_i^ξ - γ w_i) / V` of `Q(ξ, p) / V`
in `p` at arrival `j` with `V = maxOfferedWeight history a` (Definition E.2, p. 43). -/
noncomputable def exactGrad {n : ℕ} (T : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n) (i : Option (Fin n)) : ℝ :=
  (dominatedPotential T history a ξ i - γ * vertexWeight a i) / maxOfferedWeight history a

/-- Level-`w` unbiased gradient integrand `Y_i(w) = max{c_i(w), c_i^ξ(w)} - γ w_i / V`
satisfying `𝔼_w[Y_i] = g_i` when `V > 0` (Definition E.2, p. 43). -/
noncomputable def gradLevelIntegrand {n : ℕ} (T : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n) (i : Option (Fin n)) (w : ℝ) : ℝ :=
  max (levelPotentialIntegrand T history i w)
    (postLevelPotentialIntegrand T history a ξ i w) -
    γ * vertexWeight a i / maxOfferedWeight history a

/-- Sample space of a single independent replay of the actual past action list `history` followed
by a trial action `ξ` and an independent phantom key `θ_ph` (Definition E.2, p. 43). Since
`(alg1Step (alg1Run n history) a ξ).Ω` depends only on `history` and not on `a` or `ξ`, this
type is independent of the trial action `ξ`. -/
abbrev ReplayStepOmega {n : ℕ} (history : List (Arrival n × SelectionAction n)) : Type :=
  ((alg1Run n history).Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ))) × ℝ

/-- Measurable space structure on `ReplayStepOmega history`, matching
`Prod.instMeasurableSpace` for `(alg1Step (alg1Run n history) a ξ).Ω × ℝ`. -/
noncomputable def replayStepMeasurableSpace {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) :
    MeasurableSpace (ReplayStepOmega history) :=
  letI := (alg1Run n history).instMeasurableSpace
  inferInstance

/-- Single-replay probability measure on `ReplayStepOmega history`, coinciding with
`(alg1Step (alg1Run n history) a ξ).withPhantomMeasure` for every arrival `a` and trial action
`ξ`. -/
noncomputable def replayStepMeasure {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) :
    @Measure (ReplayStepOmega history) (replayStepMeasurableSpace history) :=
  let st := alg1Run n history
  letI := st.instMeasurableSpace
  (st.μ.prod ((keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n))))).prod
    uniformUnitMeasure

/-- Infinite i.i.d. product probability measure over replay streams `ℕ → ReplayStepOmega history`,
so any prefix `0, ..., r - 1` provides `r` independent replays (and `0, ..., 2^{k-1} - 1` reuses
the first half of `0, ..., 2^k - 1` at the same level). -/
noncomputable def replaySeqMeasure {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) :
    @Measure (ℕ → ReplayStepOmega history)
      (@MeasurableSpace.pi _ _ fun _ => replayStepMeasurableSpace history) :=
  let st := alg1Run n history
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  haveI : IsProbabilityMeasure uniformUnitMeasure := by
    refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
    · simp [Real.volume_Icc]
    · simp [Real.volume_Icc]
  haveI : IsProbabilityMeasure (keyMeasure (Option (Fin n))) := by
    dsimp [keyMeasure]
    infer_instance
  letI : MeasurableSpace (ReplayStepOmega history) := replayStepMeasurableSpace history
  haveI : IsProbabilityMeasure (replayStepMeasure history) := by
    dsimp [replayStepMeasure]
    infer_instance
  Measure.infinitePi (fun _ : ℕ => replayStepMeasure history)

/-- Empirical pre-arrival rival expected cost `(1/r) ∑_{m < r} F_{τ(i), I_B, q}(v)` over the
first `r` replays in `reps`, using the pre-arrival portion `(reps m).1.1 : (alg1Run n history).Ω`
and the phantom key `(reps m).2` (Definition E.2, p. 43). -/
noncomputable def empPreRivalCost {n : ℕ} (T : CostTable)
    (history : List (Arrival n × SelectionAction n))
    (i : Option (Fin n)) (w : ℝ) (B : OfflineWithPhantom n)
    (r : ℕ) (reps : ℕ → ReplayStepOmega history) : ℝ :=
  let st := alg1Run n history
  let q := exposure history i w
  (∑ m ∈ Finset.range r,
    T.eval ((st.order (reps m).1.1).keyClass i)
      (st.rivalIndicator i B ((reps m).1.1, (reps m).2))
      q
      (st.condCoverage i w (reps m).1.1)) / (r : ℝ)

/-- Empirical pre-arrival level-`w` potential `c_i^{[r]}(w)`, taking the supremum over rivals
`B ∈ rivalsOf i` after forming the `r`-replay empirical means and subtracting the deterministic
baseline `a_q X`, with value `0` at the dummy vertex `none` (Definition E.2, p. 43). -/
noncomputable def empPrePotentialLevel {n : ℕ} (T : CostTable)
    (history : List (Arrival n × SelectionAction n))
    (i : Option (Fin n)) (w : ℝ)
    (r : ℕ) (reps : ℕ → ReplayStepOmega history) : ℝ :=
  match i with
  | none => 0
  | some _ =>
    (rivalsOf i).sup'
      ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
      (fun B => empPreRivalCost T history i w B r reps) -
      T.evalBaseline (exposure history i w) * indepCoverage history i w

/-- Empirical post-arrival rival expected cost `(1/r) ∑_{m < r} F_{τ(i), I_B, q'}(v')` over the
same first `r` replays in `reps` after appending `(a, ξ)` (Definition E.2, p. 43). -/
noncomputable def empPostRivalCost {n : ℕ} (T : CostTable)
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n)
    (i : Option (Fin n)) (w : ℝ) (B : OfflineWithPhantom n)
    (r : ℕ) (reps : ℕ → ReplayStepOmega history) : ℝ :=
  let st' := alg1Step (alg1Run n history) a ξ
  let q' := exposure (history ++ [(a, ξ)]) i w
  (∑ m ∈ Finset.range r,
    T.eval ((st'.order (reps m).1).keyClass i)
      (st'.rivalIndicator i B (reps m))
      q'
      (st'.condCoverage i w (reps m).1)) / (r : ℝ)

/-- Empirical post-arrival level-`w` potential `(c_i^ξ)^{[r]}(w)`, taking the supremum over
rivals `B ∈ rivalsOf i` after forming the `r`-replay empirical means and subtracting the
deterministic baseline `a_{q'} X'`, with value `0` at the dummy vertex `none`
(Definition E.2, p. 43). -/
noncomputable def empPostPotentialLevel {n : ℕ} (T : CostTable)
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n)
    (i : Option (Fin n)) (w : ℝ)
    (r : ℕ) (reps : ℕ → ReplayStepOmega history) : ℝ :=
  match i with
  | none => 0
  | some _ =>
    (rivalsOf i).sup'
      ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
      (fun B => empPostRivalCost T history a ξ i w B r reps) -
      T.evalBaseline (exposure (history ++ [(a, ξ)]) i w) *
        indepCoverage (history ++ [(a, ξ)]) i w

/-- Empirical level-`w` gradient integrand `Y_i^{[r]}` over the first `r` replays in `reps`,
obtained by replacing every expectation in `Y_i` by its empirical mean and taking the maximum
`max {c_i^{[r]}(w), (c_i^ξ)^{[r]}(w)}` after forming the means, using the same replays for all
vertices, rivals, and both times (Definition E.2, p. 43). -/
noncomputable def empGradLevelIntegrand {n : ℕ} (T : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n)
    (r : ℕ) (reps : ℕ → ReplayStepOmega history)
    (i : Option (Fin n)) (w : ℝ) : ℝ :=
  max (empPrePotentialLevel T history i w r reps)
    (empPostPotentialLevel T history a ξ i w r reps) -
    γ * vertexWeight a i / maxOfferedWeight history a

/-- Parameter `H = 1 + ⌈log₂(4(n + 1))⌉` (Definition E.2, p. 43), encoded via `Nat.clog 2`
(which coincides with `⌈log₂ m⌉` on positive integers `m ≥ 1`). -/
def gradEstH (n : ℕ) : ℕ :=
  1 + Nat.clog 2 (4 * (n + 1))

/-- Parameter `L = ⌈log₂(H * B²)⌉` for an integer `B ≥ 1` (Definition E.2, p. 43), encoded via
`Nat.clog 2`. -/
def gradEstL (n B : ℕ) : ℕ :=
  Nat.clog 2 (gradEstH n * B ^ 2)

/-- Exact rational truncation probabilities `q_k = 2^{-k-1}` for `k < L` and `q_L = 2^{-L}` on
`k ∈ {0, ..., L}` (Definition E.2, p. 43). -/
def gradEstKProbQ (L : ℕ) (k : Fin (L + 1)) : ℚ :=
  if k.val < L then (1 / 2 : ℚ) ^ (k.val + 1) else (1 / 2 : ℚ) ^ L

/-- Real truncation probabilities `q_k = 2^{-k-1}` for `k < L` and `q_L = 2^{-L}` on
`k ∈ {0, ..., L}` (Definition E.2, p. 43). -/
noncomputable def gradEstKProb (L : ℕ) (k : Fin (L + 1)) : ℝ :=
  (gradEstKProbQ L k : ℝ)

/-- Discrete distribution of `K ∈ {0, ..., L}` with `ℙ(K = k) = q_k` (`2^{-k-1}` for `k < L`,
`2^{-L}` for `k = L`; Definition E.2, p. 43). -/
noncomputable def gradEstKPMF (L : ℕ) : PMF (Fin (L + 1)) :=
  PMF.ofFintype (fun k => ENNReal.ofReal (gradEstKProb L k)) (by
    have hnonneg : ∀ k : Fin (L + 1), 0 ≤ gradEstKProb L k := fun k => by
      dsimp [gradEstKProb, gradEstKProbQ]
      split_ifs <;> positivity
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hnonneg k)]
    have hsumQ : ∀ N : ℕ, ∑ k : Fin (N + 1), gradEstKProbQ N k = 1 := by
      intro N
      induction N with
      | zero => simp [gradEstKProbQ]
      | succ N ih =>
        rw [Fin.sum_univ_castSucc]
        have hcast :
            (∑ k : Fin (N + 1), gradEstKProbQ (N + 1) k.castSucc) =
              (∑ k : Fin N, gradEstKProbQ N k.castSucc) + (1 / 2 : ℚ) ^ (N + 1) := by
          rw [Fin.sum_univ_castSucc]
          have hpre :
              (∑ k : Fin N, gradEstKProbQ (N + 1) k.castSucc.castSucc) =
                ∑ k : Fin N, gradEstKProbQ N k.castSucc := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [gradEstKProbQ, Nat.lt_succ_of_lt k.isLt]
          have hlastN : gradEstKProbQ (N + 1) (Fin.last N).castSucc = (1 / 2 : ℚ) ^ (N + 1) := by
            simp [gradEstKProbQ]
          rw [hpre, hlastN]
        have hlast : gradEstKProbQ (N + 1) (Fin.last (N + 1)) = (1 / 2 : ℚ) ^ (N + 1) := by
          simp [gradEstKProbQ]
        have ih' :
            (∑ k : Fin N, gradEstKProbQ N k.castSucc) + (1 / 2 : ℚ) ^ N = 1 := by
          have hlastN' : gradEstKProbQ N (Fin.last N) = (1 / 2 : ℚ) ^ N := by
            simp [gradEstKProbQ]
          simpa [Fin.sum_univ_castSucc, hlastN'] using ih
        rw [hcast, hlast]
        linarith [show (1 / 2 : ℚ) ^ (N + 1) + (1 / 2 : ℚ) ^ (N + 1) = (1 / 2 : ℚ) ^ N by ring]
    have hsumR : ∑ k : Fin (L + 1), gradEstKProb L k = 1 := by
      have h := congrArg (Rat.cast : ℚ → ℝ) (hsumQ L)
      simpa [gradEstKProb, Rat.cast_sum] using h
    rw [hsumR, ENNReal.ofReal_one])

/-- Sample space `(w, K, reps)` for one call to the randomized multilevel gradient estimator at
past history `history` and parameter `B` (Definition E.2, p. 43). -/
abbrev GradEstOmega {n : ℕ} (history : List (Arrival n × SelectionAction n)) (B : ℕ) : Type :=
  ℝ × (Fin (gradEstL n B + 1) × (ℕ → ReplayStepOmega history))

/-- Measurable space structure on `GradEstOmega history B`. -/
noncomputable def gradEstMeasurableSpace {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (B : ℕ) :
    MeasurableSpace (GradEstOmega history B) :=
  letI := replayStepMeasurableSpace history
  inferInstance

/-- Joint probability measure of `(w, K, reps)` for one call to the gradient estimator
(Definition E.2, p. 43): independent draw of level `w ~ levelMeasure history a`, truncation
level `K ~ gradEstKPMF L`, and i.i.d. replay stream `reps ~ replaySeqMeasure history`. -/
noncomputable def gradEstMeasure {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ) :
    @Measure (GradEstOmega history B) (gradEstMeasurableSpace history B) :=
  letI := replayStepMeasurableSpace history
  (levelMeasure history a).prod ((gradEstKPMF (gradEstL n B)).toMeasure.prod (replaySeqMeasure history))

/-- Multilevel gradient estimator `g_hat` (Definition E.2, p. 43): equals `Y^{[1]} / q_0` when
`K = 0`, and `(Y^{[2^K]} - Y^{[2^{K-1}]}) / q_K` when `K > 0`, reusing the first `2^{K-1}`
replays of `reps` at the same level `w`. -/
noncomputable def gradEstimator {n : ℕ} (T : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n) (B : ℕ)
    (sample : GradEstOmega history B) (i : Option (Fin n)) : ℝ :=
  let L := gradEstL n B
  let w := sample.1
  let k := sample.2.1
  let reps := sample.2.2
  let qk := gradEstKProb L k
  if k.val = 0 then
    empGradLevelIntegrand T γ history a ξ 1 reps i w / qk
  else
    (empGradLevelIntegrand T γ history a ξ (2 ^ k.val) reps i w -
      empGradLevelIntegrand T γ history a ξ (2 ^ (k.val - 1)) reps i w) / qk

end UL
