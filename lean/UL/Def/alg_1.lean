import Mathlib
import UL.Def.def_2_problem
import UL.Def.def_4_1_order
import UL.Def.def_4_1
set_option autoImplicit false

/-! Algorithm 1 (paper p.13). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

open MeasureTheory

/-- Predecessor mass `x = ∑_{j ≺ i} d_j` of vertex `i` under permanent order `π`. -/
def alg1PredMass {V : Type*} [Fintype V] (d : V → ℝ) (π : PermanentOrder V) (i : V) : ℝ :=
  ∑ j : V, if π.rank j < π.rank i then d j else 0

/-- Weight offered by arrival `a` to vertex `i ∈ L ∪ {0}` (`w_0 = 0` at the dummy `none`). -/
def vertexWeight {n : ℕ} (a : Arrival n) : Option (Fin n) → ℝ
  | none => 0
  | some i => a.weight i

/-- An action `(d, Z)` of the planner for Algorithm 1 on offline vertices `L ∪ {0}`
(`Option (Fin n)`): a probability vector `d ∈ Δ` and, for every vertex `i` with `d i > 0`
and every permanent order/class assignment `π`, a control `Z i π` satisfying Definition 4.1
for `(t, x) = (d i, ∑_{j ≺ i} d_j)`. -/
structure SelectionAction (n : ℕ) where
  d : Option (Fin n) → ℝ
  d_mem_simplex : d ∈ stdSimplex ℝ (Option (Fin n))
  Z : Option (Fin n) → PermanentOrder (Option (Fin n)) → ℝ → ℝ
  isControl : ∀ (i : Option (Fin n)) (π : PermanentOrder (Option (Fin n))),
    0 < d i → IsControl (d i) (alg1PredMass d π i) (Z i π)

/-- Single-arrival entry appended to vertex `i`'s record in step 10 of Algorithm 1:
`entryBefore j` records `some (χ j)` if `j ≺ i` and `none` otherwise, and `earlierWinner`
is `K_i` (`some J` if `J ≺ i`, and `none` for `⊥` otherwise). -/
structure StepRecord (n : ℕ) where
  entryBefore : Option (Fin n) → Option Bool
  earlierWinner : Option (Option (Fin n))

/-- Equivalence between `StepRecord n` and a product type for `DecidableEq`. -/
def StepRecord.equivProd (n : ℕ) :
    StepRecord n ≃ (Option (Fin n) → Option Bool) × Option (Option (Fin n)) where
  toFun r := (r.entryBefore, r.earlierWinner)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n : ℕ) : DecidableEq (StepRecord n) :=
  fun a b => decidable_of_iff
    (StepRecord.equivProd n a = StepRecord.equivProd n b)
    (StepRecord.equivProd n).injective.eq_iff

/-- Record `ℋ_i` of vertex `i` before/after arrivals: the permanent order/classes `π`
together with the chronological list of single-arrival records `((χ_j)_{j ≺ i}, K_i)`. -/
structure VertexRecord (n : ℕ) where
  order : PermanentOrder (Option (Fin n))
  steps : List (StepRecord n)

/-- Equivalence between `VertexRecord n` and a product type for `DecidableEq`. -/
def VertexRecord.equivProd (n : ℕ) :
    VertexRecord n ≃ PermanentOrder (Option (Fin n)) × List (StepRecord n) where
  toFun r := (r.order, r.steps)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n : ℕ) : DecidableEq (VertexRecord n) :=
  fun a b => decidable_of_iff
    (VertexRecord.equivProd n a = VertexRecord.equivProd n b)
    (VertexRecord.equivProd n).injective.eq_iff

instance (n : ℕ) : MeasurableSpace (VertexRecord n) := ⊤

instance (n : ℕ) : DiscreteMeasurableSpace (VertexRecord n) := inferInstance

/-- Initial record `ℋ_i = π` before the first arrival. -/
def initRecord {n : ℕ} (π : PermanentOrder (Option (Fin n))) : VertexRecord n :=
  ⟨π, []⟩

/-- Conditional probability `ℙ(E ∣ H = h)` for a discrete/general map `H : Ω → α` on `(Ω, μ)`. -/
noncomputable def condProb {Ω α : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (H : Ω → α) (h : α) (E : Set Ω) : ℝ :=
  (ProbabilityTheory.cond μ {ω | H ω = h} E).toReal

/-- Conditional quantile `U_i = F_{R|H}(R^-) + ξ · ℙ(R = R(ω) ∣ H = H(ω))` resolving atoms
by an independent draw `ξ ∈ [0, 1]`. -/
noncomputable def condQuantile {Ω α : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (H : Ω → α) (R : Ω → ℝ) (ω : Ω) (ξ : ℝ) : ℝ :=
  condProb μ H (H ω) {ω' | R ω' < R ω} + ξ * condProb μ H (H ω) {ω' | R ω' = R ω}

/-- Conditional coverage `v = ℙ(R ≥ w ∣ H)` at level `w` (eq. (5), p. 13). -/
noncomputable def condCoverage {Ω α : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (H : Ω → α) (R : Ω → ℝ) (w : ℝ) (ω : Ω) : ℝ :=
  condProb μ H (H ω) {ω' | w ≤ R ω'}

/-- Uncovered conditional mass `r = 1 - v` at level `w` (eq. (5), p. 13). -/
noncomputable def condUncovered {Ω α : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (H : Ω → α) (R : Ω → ℝ) (w : ℝ) (ω : Ω) : ℝ :=
  1 - condCoverage μ H R w ω

/-- State of the selection layer before an arrival: probability space `(Ω, μ)`, permanent keys `θ`,
permanent order/classes `π`, current vertex values `R_i`, and current records `ℋ_i`. -/
structure SelectionState (n : ℕ) where
  Ω : Type
  [instMeasurableSpace : MeasurableSpace Ω]
  μ : Measure Ω
  [isProbabilityMeasure : IsProbabilityMeasure μ]
  keys : Ω → Option (Fin n) → ℝ
  order : Ω → PermanentOrder (Option (Fin n))
  value : Ω → Option (Fin n) → ℝ
  record : Ω → Option (Fin n) → VertexRecord n

/-- Conditional quantile `U_i` of vertex `i`'s current value `R_i` given `ℋ_i`, resolved with
uniform draw `ξ`. -/
noncomputable def SelectionState.condQuantile {n : ℕ} (st : SelectionState n)
    (i : Option (Fin n)) (ω : st.Ω) (ξ : ℝ) : ℝ :=
  UL.condQuantile st.μ (fun ω' => st.record ω' i) (fun ω' => st.value ω' i) ω ξ

/-- Conditional coverage `v = ℙ(R_i ≥ w ∣ ℋ_i)` of vertex `i` at level `w` (eq. (5)). -/
noncomputable def SelectionState.condCoverage {n : ℕ} (st : SelectionState n)
    (i : Option (Fin n)) (w : ℝ) (ω : st.Ω) : ℝ :=
  UL.condCoverage st.μ (fun ω' => st.record ω' i) (fun ω' => st.value ω' i) w ω

/-- Uncovered conditional mass `r = 1 - v` of vertex `i` at level `w` (eq. (5)). -/
noncomputable def SelectionState.condUncovered {n : ℕ} (st : SelectionState n)
    (i : Option (Fin n)) (w : ℝ) (ω : st.Ω) : ℝ :=
  1 - st.condCoverage i w ω

/-- Initial selection-layer state before the first arrival: i.i.d. `Uniform([0, 1])` keys `θ`,
induced permanent order `π`, initial values `R_i = 0`, and initial records `ℋ_i = π`. -/
noncomputable def alg1Init (n : ℕ) : SelectionState n where
  Ω := Option (Fin n) → ℝ
  μ := keyMeasure (Option (Fin n))
  isProbabilityMeasure := by
    haveI : IsProbabilityMeasure uniformUnitMeasure := by
      refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
      · simp [Real.volume_Icc]
      · simp [Real.volume_Icc]
    dsimp [keyMeasure]
    infer_instance
  keys := id
  order := permanentOrderOfKeys
  value _ _ := 0
  record θ _ := initRecord (permanentOrderOfKeys θ)

/-- Entry indicator `χ_i` in lines 3–8 of Algorithm 1 given prior sample `ω`, quantile
tie-breakers `ξ`, and fresh entry coins `ζ`. -/
noncomputable def alg1EntryBit {n : ℕ} (st : SelectionState n) (act : SelectionAction n)
    (ω : st.Ω) (ξ ζ : Option (Fin n) → ℝ) (i : Option (Fin n)) : Bool :=
  open Classical in
  if 0 < act.d i then
    let x := alg1PredMass act.d (st.order ω) i
    let y := x + act.d i
    let U := st.condQuantile i ω (ξ i)
    if ζ i < deriv (act.Z i (st.order ω)) U / y then true else false
  else false

/-- Tentative winner `J` after scanning `L ∪ {0}` in increasing order of `θ_i` (lines 1–8 of
Algorithm 1); `none` represents `⊥`. -/
noncomputable def alg1Winner {n : ℕ} (st : SelectionState n) (act : SelectionAction n)
    (ω : st.Ω) (ξ ζ : Option (Fin n) → ℝ) : Option (Option (Fin n)) :=
  (st.order ω).scanOrder.foldl
    (fun cur i => if alg1EntryBit st act ω ξ ζ i then some i else cur) none

/-- Winner indicator `K_i` in line 10 of Algorithm 1: `some J` if `J ≺ i` and `none` (`⊥`)
otherwise. -/
def alg1EarlierWinner {n : ℕ} (π : PermanentOrder (Option (Fin n)))
    (J : Option (Option (Fin n))) (i : Option (Fin n)) : Option (Option (Fin n)) :=
  match J with
  | none => none
  | some j => if π.rank j < π.rank i then some j else none

/-- Entry bits `(χ_j)_{j ≺ i}` visible to vertex `i` in line 10 of Algorithm 1. -/
def alg1EntryBefore {n : ℕ} (π : PermanentOrder (Option (Fin n)))
    (χ : Option (Fin n) → Bool) (i : Option (Fin n)) : Option (Fin n) → Option Bool :=
  fun j => if π.rank j < π.rank i then some (χ j) else none

/-- One-arrival transition of Algorithm 1 (Selection layer) for arrival `a` and action `act`,
extending the probability space by independent uniform tie-breakers `ξ` and entry coins `ζ`. -/
noncomputable def alg1Step {n : ℕ} (st : SelectionState n) (a : Arrival n)
    (act : SelectionAction n) : SelectionState n :=
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  { Ω := st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ))
    μ := st.μ.prod ((keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n))))
    isProbabilityMeasure := by
      haveI : IsProbabilityMeasure uniformUnitMeasure := by
        refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
        · simp [Real.volume_Icc]
        · simp [Real.volume_Icc]
      haveI : IsProbabilityMeasure (keyMeasure (Option (Fin n))) := by
        dsimp [keyMeasure]
        infer_instance
      infer_instance
    keys := fun p => st.keys p.1
    order := fun p => st.order p.1
    value := fun p i =>
      let J := alg1Winner st act p.1 p.2.1 p.2.2
      if J = some i then max (st.value p.1 i) (vertexWeight a i) else st.value p.1 i
    record := fun p i =>
      let π := st.order p.1
      let χ := alg1EntryBit st act p.1 p.2.1 p.2.2
      let J := alg1Winner st act p.1 p.2.1 p.2.2
      ⟨(st.record p.1 i).order,
        (st.record p.1 i).steps ++ [⟨alg1EntryBefore π χ i, alg1EarlierWinner π J i⟩]⟩ }

/-- Selection-layer state after running Algorithm 1 across a finite history of arrivals and
planner actions. -/
noncomputable def alg1Run (n : ℕ) (history : List (Arrival n × SelectionAction n)) :
    SelectionState n :=
  history.foldl (fun st p => alg1Step st p.1 p.2) (alg1Init n)

end UL
