import Mathlib
import UL.Def.def_e_grad_est
set_option autoImplicit false

/-! Definition E.3 (paper p.44). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

open MeasureTheory

/-- Constant `C = 16 * H * (L + 1)` from Claim E.3 (eq. (36), p. 43), where `H = gradEstH n`
and `L = gradEstL n B` (Definition E.2, p. 43). -/
def gradEstC (n B : ℕ) : ℕ :=
  16 * gradEstH n * (gradEstL n B + 1)

/-- Sample parameter `B = ⌈12 * j * (1 + ⌊log₂ j⌋)^2 / ε⌉` at arrival `j ≥ 1` for target
accuracy `ε > 0` (Definition E.3, p. 44), using `Nat.log 2 j` (which equals `⌊log₂ j⌋` for
`j ≥ 1`). -/
noncomputable def mwParamB (j : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (12 * (j : ℝ) * (1 + (Nat.log 2 j : ℝ)) ^ 2 / ε)

/-- Rational multiplicative-weights step size `η_mw = 1 / (C * B)` (Definition E.3, p. 44). -/
def mwEtaQ (n B : ℕ) : ℚ :=
  1 / ((gradEstC n B : ℚ) * (B : ℚ))

/-- Multiplicative-weights step size `η_mw = 1 / (C * B)` (Definition E.3, p. 44). -/
noncomputable def mwEta (n B : ℕ) : ℝ :=
  (mwEtaQ n B : ℝ)

/-- Number of multiplicative-weights iterations `T = H * C * B^2` (Definition E.3, p. 44). -/
def mwSteps (n B : ℕ) : ℕ :=
  gradEstH n * gradEstC n B * B ^ 2

/-- Initial multiplicative weights `a_i = 1` for all `n + 1` vertices `i ∈ L ∪ {0}`
(`Option (Fin n)`, Definition E.3, p. 44). -/
def mwInitWeights (n : ℕ) : Option (Fin n) → ℝ :=
  fun _ => 1

/-- Normalize a weight vector `w : Option (Fin n) → ℝ` to a probability vector
`p_i = w_i / ∑_k w_k` (Definition E.3, p. 44). -/
noncomputable def mwNormalize {n : ℕ} (w : Option (Fin n) → ℝ) : Option (Fin n) → ℝ :=
  fun i => w i / ∑ k : Option (Fin n), w k

/-- Round each real coordinate `i : Fin n` of `p : Option (Fin n) → ℝ` down to a multiple of
`1 / (n * B)`, giving all remaining mass `1 - ∑ i, y (some i)` to the dummy vertex `none` to
obtain the rational benchmark vector `y_h` (Definition E.3, p. 44). -/
noncomputable def mwRoundVecQ (n B : ℕ) (p : Option (Fin n) → ℝ) : Option (Fin n) → ℚ
  | some i => (Nat.floor (((n : ℝ) * (B : ℝ)) * p (some i)) : ℚ) / ((n : ℚ) * (B : ℚ))
  | none => 1 - ∑ i : Fin n,
      (Nat.floor (((n : ℝ) * (B : ℝ)) * p (some i)) : ℚ) / ((n : ℚ) * (B : ℚ))

/-- Real-valued view of the rounded benchmark vector `y_h` (Definition E.3, p. 44). -/
noncomputable def mwRoundVec (n B : ℕ) (p : Option (Fin n) → ℝ) : Option (Fin n) → ℝ :=
  fun v => (mwRoundVecQ n B p v : ℝ)

/-- Single quadratic-stabilized multiplicative-weights update step (Definition E.3, p. 44):
`a_i ↦ a_i * (1 - η_mw * g_hat_i + η_mw^2 * g_hat_i^2)`. -/
def mwUpdateWeights {n : ℕ} (eta_mw : ℝ) (w g_hat : Option (Fin n) → ℝ) :
    Option (Fin n) → ℝ :=
  fun i => w i * (1 - eta_mw * g_hat i + eta_mw ^ 2 * g_hat i ^ 2)

/-- Sample space `(samples, idx)` for one run of Definition E.3 at past history `history` and
parameter `B`, consisting of `T = mwSteps n B` gradient-estimator samples in `GradEstOmega history B`
and a uniform choice index `idx : Fin (mwSteps n B)`. -/
abbrev MWSampleOmega {n : ℕ} (history : List (Arrival n × SelectionAction n)) (B : ℕ) : Type :=
  (Fin (mwSteps n B) → GradEstOmega history B) × Fin (mwSteps n B)

/-- Measurable space structure on `MWSampleOmega history B`. -/
noncomputable def mwSampleMeasurableSpace {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (B : ℕ) :
    MeasurableSpace (MWSampleOmega history B) :=
  letI := gradEstMeasurableSpace history B
  inferInstance

/-- Uniform distribution over the `T = mwSteps n B` iteration indices `Fin (mwSteps n B)` when
`B > 0` (Definition E.3, p. 44). -/
noncomputable def mwIndexPMF (n B : ℕ) (hB : 0 < B) : PMF (Fin (mwSteps n B)) :=
  have hT : 0 < mwSteps n B := by
    have hH : 0 < gradEstH n := by simp [gradEstH]
    have hC : 0 < gradEstC n B := by
      dsimp [gradEstC]
      exact Nat.mul_pos (Nat.mul_pos (by omega) hH) (Nat.succ_pos _)
    exact Nat.mul_pos (Nat.mul_pos hH hC) (pow_pos hB 2)
  letI : Nonempty (Fin (mwSteps n B)) := ⟨⟨0, hT⟩⟩
  PMF.uniformOfFintype (Fin (mwSteps n B))

/-- Joint probability measure over `(samples, idx)` for one run of Definition E.3 at past history
`history`, current arrival `a`, and parameter `B > 0`: `T = mwSteps n B` i.i.d. fresh draws from
`gradEstMeasure history a B` together with an independent uniform index `I` from
`mwIndexPMF n B hB`. -/
noncomputable def mwSampleMeasure {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ)
    (hB : 0 < B) :
    @Measure (MWSampleOmega history B) (mwSampleMeasurableSpace history B) :=
  letI := gradEstMeasurableSpace history B
  letI := replayStepMeasurableSpace history
  haveI : IsProbabilityMeasure uniformUnitMeasure := by
    refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
    · simp [Real.volume_Icc]
    · simp [Real.volume_Icc]
  haveI : IsProbabilityMeasure (keyMeasure (Option (Fin n))) := by
    dsimp [keyMeasure]
    infer_instance
  haveI : IsProbabilityMeasure (alg1Run n history).μ := (alg1Run n history).isProbabilityMeasure
  haveI : IsProbabilityMeasure (replayStepMeasure history) := by
    letI := (alg1Run n history).instMeasurableSpace
    dsimp [replayStepMeasure]
    infer_instance
  haveI : IsProbabilityMeasure (replaySeqMeasure history) := by
    dsimp [replaySeqMeasure]
    infer_instance
  haveI : IsProbabilityMeasure (levelMeasure history a) := by
    dsimp [levelMeasure]
    split_ifs with hV
    · refine Measure.isProbabilityMeasure_map ?_
      refine (measurable_from_prod_countable_right fun k => ?_).aemeasurable
      exact Continuous.measurable (by continuity)
    · infer_instance
  haveI : IsProbabilityMeasure (gradEstMeasure history a B) := by
    dsimp [gradEstMeasure]
    infer_instance
  (Measure.pi (fun _ : Fin (mwSteps n B) => gradEstMeasure history a B)).prod
    (mwIndexPMF n B hB).toMeasure

/-- Multiplicative weights `a_h` before step `h` (`0 ≤ h ≤ mwSteps n B`), starting from `1` at
`h = 0` and updating by `mwUpdateWeights` at each step `k < mwSteps n B` using the Appendix D
action oracle `actionOf` and fresh gradient estimate `gradEstimator` on `samples k`
(Definition E.3, p. 44). -/
noncomputable def mwWeightsAt {n : ℕ} (tbl : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (samples : Fin (mwSteps n B) → GradEstOmega history B) :
    ℕ → Option (Fin n) → ℝ
  | 0 => mwInitWeights n
  | k + 1 =>
    if hk : k < mwSteps n B then
      let w := mwWeightsAt tbl γ history a B actionOf samples k
      let p := mwNormalize w
      let y := mwRoundVecQ n B p
      let xi := actionOf y
      let ghat := gradEstimator tbl γ history a xi B (samples ⟨k, hk⟩)
      mwUpdateWeights (mwEta n B) w ghat
    else
      mwWeightsAt tbl γ history a B actionOf samples k

/-- Normalized probability vector `p_h` at step `h` of Definition E.3 (p. 44). -/
noncomputable def mwStepProb {n : ℕ} (tbl : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (samples : Fin (mwSteps n B) → GradEstOmega history B)
    (h : Fin (mwSteps n B)) : Option (Fin n) → ℝ :=
  mwNormalize (mwWeightsAt tbl γ history a B actionOf samples h.val)

/-- Rational rounded vector `y_h` at step `h` of Definition E.3 (p. 44). -/
noncomputable def mwStepRoundedQ {n : ℕ} (tbl : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (samples : Fin (mwSteps n B) → GradEstOmega history B)
    (h : Fin (mwSteps n B)) : Option (Fin n) → ℚ :=
  mwRoundVecQ n B (mwStepProb tbl γ history a B actionOf samples h)

/-- Real-valued rounded vector `y_h` at step `h` of Definition E.3 (p. 44). -/
noncomputable def mwStepRounded {n : ℕ} (tbl : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (samples : Fin (mwSteps n B) → GradEstOmega history B)
    (h : Fin (mwSteps n B)) : Option (Fin n) → ℝ :=
  fun v => (mwStepRoundedQ tbl γ history a B actionOf samples h v : ℝ)

/-- Action `ξ_h` computed for `y_h` by the Appendix D oracle `actionOf` at step `h`
(Definition E.3, p. 44). -/
noncomputable def mwStepAction {n : ℕ} (tbl : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (samples : Fin (mwSteps n B) → GradEstOmega history B)
    (h : Fin (mwSteps n B)) : SelectionAction n :=
  actionOf (mwStepRoundedQ tbl γ history a B actionOf samples h)

/-- Fresh gradient estimate `g_hat_h` drawn for `ξ_h` at step `h` of Definition E.3 (p. 44). -/
noncomputable def mwStepGradEst {n : ℕ} (tbl : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (samples : Fin (mwSteps n B) → GradEstOmega history B)
    (h : Fin (mwSteps n B)) : Option (Fin n) → ℝ :=
  gradEstimator tbl γ history a (mwStepAction tbl γ history a B actionOf samples h) B (samples h)

/-- The action chosen for arrival `a` after past `history` and parameter `B` by Definition E.3
(p. 44): returns `ξ_I = mwStepAction ... sample.1 sample.2` when `V = maxOfferedWeight history a > 0`,
and `allDummyAction` when `V = 0`. -/
noncomputable def mwChosenAction {n : ℕ} (tbl : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (sample : MWSampleOmega history B) : SelectionAction n :=
  open Classical in
  if 0 < maxOfferedWeight history a then
    mwStepAction tbl γ history a B actionOf sample.1 sample.2
  else
    allDummyAction

/-- Updated `(arrival, action)` history obtained by appending `(a, mwChosenAction ...)` to
`history` (Definition E.3, p. 44). -/
noncomputable def mwAppendAction {n : ℕ} (tbl : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (sample : MWSampleOmega history B) : List (Arrival n × SelectionAction n) :=
  history ++ [(a, mwChosenAction tbl γ history a B actionOf sample)]

/-- Post-arrival selection-layer state obtained by running Algorithm 1 (`alg1Step`) on
`alg1Run n history` with arrival `a` and the chosen action `mwChosenAction ...`
(Definition E.3, p. 44). -/
noncomputable def mwSelectionStep {n : ℕ} (tbl : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (B : ℕ)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (sample : MWSampleOmega history B) : SelectionState n :=
  alg1Step (alg1Run n history) a (mwChosenAction tbl γ history a B actionOf sample)

/-- Parameter `B` at the current arrival `j = history.length + 1` for target accuracy `ε > 0`
(Definition E.3, p. 44). -/
noncomputable def mwArrivalB {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (ε : ℝ) : ℕ :=
  mwParamB (history.length + 1) ε

/-- Sample measure of Definition E.3 at the current arrival `j = history.length + 1` for target
accuracy `ε > 0`. -/
noncomputable def mwArrivalSampleMeasure {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (ε : ℝ)
    (hε : 0 < ε) :
    @Measure (MWSampleOmega history (mwArrivalB history ε))
      (mwSampleMeasurableSpace history (mwArrivalB history ε)) :=
  have hB : 0 < mwArrivalB history ε := by
    dsimp [mwArrivalB, mwParamB]
    refine Nat.ceil_pos.mpr ?_
    have hj : (0 : ℝ) < ((history.length + 1 : ℕ) : ℝ) := by positivity
    have hlog : (0 : ℝ) < (1 + (Nat.log 2 (history.length + 1) : ℝ)) ^ 2 := by positivity
    positivity
  mwSampleMeasure history a (mwArrivalB history ε) hB

/-- Action chosen by Definition E.3 at arrival `j = history.length + 1` for target accuracy
`ε > 0`. -/
noncomputable def mwArrivalChosenAction {n : ℕ} (tbl : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (ε : ℝ)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (sample : MWSampleOmega history (mwArrivalB history ε)) : SelectionAction n :=
  mwChosenAction tbl γ history a (mwArrivalB history ε) actionOf sample

/-- Updated `(arrival, action)` history after appending `(a, mwArrivalChosenAction ...)` at
arrival `j = history.length + 1` for target accuracy `ε > 0`. -/
noncomputable def mwArrivalAppendAction {n : ℕ} (tbl : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (ε : ℝ)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (sample : MWSampleOmega history (mwArrivalB history ε)) :
    List (Arrival n × SelectionAction n) :=
  mwAppendAction tbl γ history a (mwArrivalB history ε) actionOf sample

/-- Post-arrival selection-layer state after running Definition E.3 at arrival
`j = history.length + 1` for target accuracy `ε > 0`. -/
noncomputable def mwArrivalSelectionStep {n : ℕ} (tbl : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) (ε : ℝ)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (sample : MWSampleOmega history (mwArrivalB history ε)) : SelectionState n :=
  mwSelectionStep tbl γ history a (mwArrivalB history ε) actionOf sample

end UL
