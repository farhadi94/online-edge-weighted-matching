import Mathlib
import UL.Def.def_e_mw_alg
import UL.Def.def_alg2
set_option autoImplicit false

/-! The Appendix E online algorithm as a randomized online algorithm (paper p.42-44).
Definitions only: no theorems, no notation, no axioms.

The planner of Definition E.3 chooses, at each arrival, the action `ξ_I = actionOf y_I` of the
best-response oracle `actionOf` (Appendix D) at a rounded benchmark vector `y_I`. Every rounded
vector lies on the finite grid of vectors whose real coordinates are multiples of `1/(nB)`, so the
law of the chosen action is a finite mixture of the actions `actionOf y` over grid points `y`, with
weight the probability (under the sample measure of Definition E.3) that `y_I = y`. Running the
selection layer (Algorithm 1) with actions drawn from these mixtures, independently of the
selection layer, is the Appendix E algorithm (`appEMeasAlg`), packaged with
`alg2WithPicker` of `UL.Def.def_alg2`. -/

namespace UL

open MeasureTheory

/-- Grid index for rounded benchmark vectors: numerators `κ i ∈ {0, …, nB}` of the real
coordinates (Definition E.3, p. 44). -/
abbrev mwGridIndex (n B : ℕ) : Type := Fin n → Fin (n * B + 1)

/-- Grid vector with real coordinates `κ i / (nB)` and the remaining mass on the dummy. -/
def mwGridVec (n B : ℕ) (κ : mwGridIndex n B) : Option (Fin n) → ℚ
  | some i => ((κ i : ℕ) : ℚ) / ((n : ℚ) * (B : ℚ))
  | none => 1 - ∑ i : Fin n, ((κ i : ℕ) : ℚ) / ((n : ℚ) * (B : ℚ))

/-- Probability, under the sample measure of Definition E.3 at arrival `j = history.length + 1`,
that the selected rounded benchmark vector `y_I` equals the grid vector of `κ`. -/
noncomputable def mwGridRawWeight {n : ℕ} (ε : ℝ) (hε : 0 < ε)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n)
    (κ : mwGridIndex n (mwArrivalB history ε)) : ℝ :=
  letI := mwSampleMeasurableSpace history (mwArrivalB history ε)
  (mwArrivalSampleMeasure history a ε hε).real
    {sample | mwStepRoundedQ paperCostTable appEGamma history a (mwArrivalB history ε) actionOf
      sample.1 sample.2 = mwGridVec n (mwArrivalB history ε) κ}

/-- Finite mixture of grid actions, weights normalized (normalization is the identity, since the
grid events partition the sample space; it only avoids a proof obligation here). -/
noncomputable def mwGridMixture {n : ℕ} (ε : ℝ) (hε : 0 < ε)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) : Alg2ActionMixture n :=
  let B := mwArrivalB history ε
  let e := Fintype.equivFin (mwGridIndex n B)
  let raw : Fin (Fintype.card (mwGridIndex n B)) → ℝ :=
    fun k => mwGridRawWeight ε hε actionOf history a (e.symm k)
  let S : ℝ := ∑ k, raw k
  have hK : 0 < Fintype.card (mwGridIndex n B) := Fintype.card_pos
  { K := Fintype.card (mwGridIndex n B)
    weights := fun k => if 0 < S then raw k / S else 1 / (Fintype.card (mwGridIndex n B) : ℝ)
    actions := fun k => actionOf (mwGridVec n B (e.symm k))
    weights_nonneg := fun k => by
      split_ifs with hS
      · exact div_nonneg measureReal_nonneg hS.le
      · positivity
    weights_sum := by
      split_ifs with hS
      · rw [← Finset.sum_div]
        exact div_self hS.ne'
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp }

/-- Point mass on the all-dummy action (used when the largest offered weight is `V = 0`). -/
noncomputable def allDummyMixture (n : ℕ) : Alg2ActionMixture n where
  K := 1
  weights := fun _ => 1
  actions := fun _ => allDummyAction
  weights_nonneg := fun _ => zero_le_one
  weights_sum := by simp

/-- Mixture rule of the Appendix E planner (Definition E.3) with best-response oracle
`actionOf`, at target accuracy `ε`, `γ = 0.60001` and the paper's cost table. -/
noncomputable def appEPick {n : ℕ} (ε : ℝ) (hε : 0 < ε)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n)
    (history : List (Arrival n × SelectionAction n)) (a : Arrival n) : Alg2ActionMixture n :=
  open Classical in
  if 0 < maxOfferedWeight history a then mwGridMixture ε hε actionOf history a
  else allDummyMixture n

/-- The Appendix E algorithm (p. 44): the selection layer of Algorithm 1 driven by the
multiplicative-weights planner of Definition E.3 with best-response oracle `actionOf`, whose
randomness is independent of the selection layer. -/
noncomputable def appEMeasAlg (ε : ℝ) (hε : 0 < ε) (n : ℕ)
    (actionOf : (Option (Fin n) → ℚ) → SelectionAction n) : RandomizedOnlineAlgorithm n :=
  alg2WithPicker (appEPick ε hε actionOf)

end UL
