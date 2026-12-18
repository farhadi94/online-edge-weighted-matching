import Mathlib
import UL.Def.alg_1
set_option autoImplicit false

/-! Section 5.1 (paper p.15). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

/-- Exposure cap `Q = 3.5` (Section 5.1, eq. (7), p. 15). -/
noncomputable def exposureCap : ℝ :=
  7 / 2

/-- An arrival `a` is relevant for vertex `i ∈ L ∪ {0}` at level `w` if `w ≤ w_i`,
where `w_i = vertexWeight a i` (`0` for the dummy vertex `none`). -/
def IsRelevantArrival {n : ℕ} (a : Arrival n) (i : Option (Fin n)) (w : ℝ) : Prop :=
  w ≤ vertexWeight a i

section
open Classical

/-- The relevance bit `σ = 1[w ≤ w_i] ∈ {0, 1}` of arrival `a` for vertex `i` at level `w`. -/
noncomputable def relevanceBit {n : ℕ} (a : Arrival n) (i : Option (Fin n)) (w : ℝ) : ℝ :=
  if IsRelevantArrival a i w then 1 else 0

/-- The finite sequence `t_1, t_2, ...` of positive selection probabilities `d_i > 0`
received by vertex `i` on past relevant arrivals at level `w`. -/
noncomputable def relevantSelectionProbs {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (i : Option (Fin n)) (w : ℝ) : List ℝ :=
  history.filterMap fun p =>
    if IsRelevantArrival p.1 i w ∧ 0 < p.2.d i then some (p.2.d i) else none

end

/-- Exposure `q = min {Q, ∑_k t_k}` computed from a finite list `ts` of positive selection
probabilities on relevant arrivals (Section 5.1, eq. (7), p. 15). -/
noncomputable def exposureOfProbs (ts : List ℝ) : ℝ :=
  min exposureCap ts.sum

/-- Coverage probability `X = 1 - ∏_k (1 - t_k)` that independent selection would have achieved
from a finite list `ts` of positive selection probabilities (Section 5.1, eq. (7), p. 15). -/
def indepCoverageOfProbs (ts : List ℝ) : ℝ :=
  1 - (ts.map (fun t => 1 - t)).prod

/-- The exposure `q` of vertex `i` at level `w` after past arrivals and planner actions
`history` (Section 5.1, eq. (7), p. 15). -/
noncomputable def exposure {n : ℕ} (history : List (Arrival n × SelectionAction n))
    (i : Option (Fin n)) (w : ℝ) : ℝ :=
  exposureOfProbs (relevantSelectionProbs history i w)

/-- The coverage probability `X` that independent selection would have achieved for vertex `i`
at level `w` after `history` (Section 5.1, eq. (7), p. 15). -/
noncomputable def indepCoverage {n : ℕ} (history : List (Arrival n × SelectionAction n))
    (i : Option (Fin n)) (w : ℝ) : ℝ :=
  indepCoverageOfProbs (relevantSelectionProbs history i w)

/-- One-arrival update `q' = min (Q, q + σ * t)` of exposure for selection probability `t = d_i`
and relevance bit `σ` (Section 5.1, eq. (8), p. 15). -/
noncomputable def exposureUpdate (q t σ : ℝ) : ℝ :=
  min exposureCap (q + σ * t)

/-- One-arrival update `X' = X + σ * t * (1 - X)` of independent-selection coverage for
selection probability `t = d_i` and relevance bit `σ` (Section 5.1, eq. (8), p. 15). -/
def indepCoverageUpdate (X t σ : ℝ) : ℝ :=
  X + σ * t * (1 - X)

/-- Lower exposure bound `ℓ(q) = 1 - e^{-q}` (Lemma 5.1, eq. (9), p. 15). -/
noncomputable def exposureLower (q : ℝ) : ℝ :=
  1 - Real.exp (-q)

/-- Upper exposure bound `u(q) = min (1, q)` (Lemma 5.1, eq. (9), p. 15). -/
noncomputable def exposureUpper (q : ℝ) : ℝ :=
  min 1 q

end UL
