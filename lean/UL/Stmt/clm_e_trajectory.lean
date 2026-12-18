import Mathlib
import UL.Def.def_4_1
import UL.Def.def_5_3
set_option autoImplicit false

namespace UL

open MeasureTheory

namespace ClmETrajectory

/-- A rational online arrival offering nonnegative rational weights `weight i ≥ 0` to each
offline vertex `i : Fin n` (Appendix E standing assumption, p. 42). -/
@[ext]
structure RatArrival (n : ℕ) where
  weight : Fin n → ℚ
  weight_nonneg : ∀ i, 0 ≤ weight i

instance (n : ℕ) : Countable (RatArrival n) :=
  Countable.of_equiv
    { w : Fin n → ℚ // ∀ i, 0 ≤ w i }
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => ⟨a.weight, a.weight_nonneg⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance (n : ℕ) : MeasurableSpace (RatArrival n) := ⊤

instance (n : ℕ) : DiscreteMeasurableSpace (RatArrival n) := inferInstance

/-- Embed a rational arrival as a real-valued `Arrival n`. -/
def RatArrival.toArrival {n : ℕ} (a : RatArrival n) : Arrival n where
  weight i := (a.weight i : ℝ)
  weight_nonneg i := Rat.cast_nonneg.mpr (a.weight_nonneg i)

/-- Rational weight offered by `a : RatArrival n` to vertex `i ∈ L ∪ {0}` (`0` at dummy `none`). -/
def ratVertexWeight {n : ℕ} (a : RatArrival n) : Option (Fin n) → ℚ
  | none => 0
  | some i => a.weight i

/-- Exact rational evaluation of a piecewise linear mesh control given by breakpoint values
`z : Fin (meshN + 1) → ℚ` at `0, 1/N, ..., 1` (Definition 4.1 / Appendix D). -/
def evalRatControl (z : Fin (meshN + 1) → ℚ) (r : ℚ) : ℚ :=
  ∑ k ∈ Finset.range (meshN + 1),
    (if hk : k < meshN + 1 then z ⟨k, hk⟩ else 0) *
      max 0 (1 - |((meshN : ℚ) * r - (k : ℚ))|)

/-- Real-valued extension of rational breakpoint values `z : Fin (meshN + 1) → ℚ` via
`UL.meshInterp`. -/
noncomputable def evalRealControl (z : Fin (meshN + 1) → ℚ) (r : ℝ) : ℝ :=
  meshInterp (fun k => if hk : k < meshN + 1 then (z ⟨k, hk⟩ : ℝ) else 0) r

/-- A rational action `(d, Z)` of the planner for Algorithm 1 (Appendix D / Appendix E standing
assumption): a rational simplex vector `d` and rational mesh-breakpoint controls `Z i π` satisfying
Definition 4.1 (`IsControl`) whenever `d i > 0`. -/
@[ext]
structure RatAction (n : ℕ) where
  d : Option (Fin n) → ℚ
  d_nonneg : ∀ i, 0 ≤ d i
  d_sum : ∑ i, d i = 1
  Z : Option (Fin n) → PermanentOrder (Option (Fin n)) → Fin (meshN + 1) → ℚ
  isControl : ∀ (i : Option (Fin n)) (π : PermanentOrder (Option (Fin n))),
    0 < d i → IsControl (d i : ℝ) (alg1PredMass (fun j => (d j : ℝ)) π i)
      (evalRealControl (Z i π))

instance (n : ℕ) : Countable (RatAction n) :=
  Countable.of_equiv
    { p : (Option (Fin n) → ℚ) ×
        (Option (Fin n) → PermanentOrder (Option (Fin n)) → Fin (meshN + 1) → ℚ) //
      (∀ i, 0 ≤ p.1 i) ∧ (∑ i, p.1 i = 1) ∧
        ∀ i π, 0 < p.1 i → IsControl (p.1 i : ℝ) (alg1PredMass (fun j => (p.1 j : ℝ)) π i)
          (evalRealControl (p.2 i π)) }
    { toFun := fun x => ⟨x.1.1, x.2.1, x.2.2.1, x.1.2, x.2.2.2⟩
      invFun := fun act => ⟨(act.d, act.Z), act.d_nonneg, act.d_sum, act.isControl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance (n : ℕ) : MeasurableSpace (RatAction n) := ⊤

instance (n : ℕ) : DiscreteMeasurableSpace (RatAction n) := inferInstance

/-- Embed a rational action as a `SelectionAction n`. -/
noncomputable def RatAction.toSelectionAction {n : ℕ} (act : RatAction n) :
    SelectionAction n where
  d i := (act.d i : ℝ)
  d_mem_simplex := ⟨fun i => Rat.cast_nonneg.mpr (act.d_nonneg i), by
    simpa [← Rat.cast_sum] using congrArg (Rat.cast : ℚ → ℝ) act.d_sum⟩
  Z i π := evalRealControl (act.Z i π)
  isControl i π hi := act.isControl i π (by exact_mod_cast hi)

/-- Convert a rational arrival-action history into a `SelectionAction` history for `alg1Run`. -/
noncomputable def toRealHistory {n : ℕ} (history : List (RatArrival n × RatAction n)) :
    List (Arrival n × SelectionAction n) :=
  history.map fun p => (p.1.toArrival, p.2.toSelectionAction)

/-- Restrict a permanent order on `WithPhantom V` (e.g. `L ∪ {0, phantom}`) to `V` (`L ∪ {0}`). -/
noncomputable def restrictOrder {V : Type*} [Fintype V] [DecidableEq V]
    (π : PermanentOrder (WithPhantom V)) : PermanentOrder V :=
  let r : V → Fin (Fintype.card V) := fun v =>
    ⟨(Finset.univ.filter fun u : V => π.rank (.base u) < π.rank (.base v)).card, by
      have hsub : (Finset.univ.filter fun u : V => π.rank (.base u) < π.rank (.base v)) ⊂
          Finset.univ := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨v, Finset.mem_univ v, by simp⟩
      exact Finset.card_lt_card hsub⟩
  have hr_lt : ∀ {u v : V}, π.rank (.base u) < π.rank (.base v) → r u < r v := by
    intro u v huv
    change (Finset.univ.filter fun w : V => π.rank (.base w) < π.rank (.base u)).card <
      (Finset.univ.filter fun w : V => π.rank (.base w) < π.rank (.base v)).card
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv⟩, by simp⟩
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, lt_trans hw.2 huv⟩
  have hr_inj : Function.Injective r := by
    intro u v huv
    by_contra hne
    have hbase : (WithPhantom.base u : WithPhantom V) ≠ .base v := fun h => hne (by cases h; rfl)
    have hrank_ne : π.rank (.base u) ≠ π.rank (.base v) := fun h => hbase (π.rank.injective h)
    rcases lt_or_gt_of_ne hrank_ne with hlt | hgt
    · exact (hr_lt hlt).ne huv
    · exact (hr_lt hgt).ne huv.symm
  let rk : V ≃ Fin (Fintype.card V) :=
    Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨hr_inj, by simp⟩)
  { rank := rk
    keyClass := fun v => π.keyClass (.base v)
    mono := by
      intro j i hji
      have hr_j_i : r j < r i := hji
      by_contra hnot
      have hne : j ≠ i := fun h => by subst h; exact lt_irrefl _ hr_j_i
      have hrank_ne : π.rank (.base j) ≠ π.rank (.base i) := fun h =>
        hne (by cases π.rank.injective h; rfl)
      rcases lt_or_gt_of_ne hrank_ne with hlt | hgt
      · exact hnot (π.mono hlt)
      · exact absurd (hr_lt hgt) (not_lt_of_ge hr_j_i.le) }

/-- Level-interval data for one vertex above `0`: on `(u_prev, upper]`, conditional coverage `v`,
exposure `q`, and independent-selection coverage `X` are constant. -/
@[ext]
structure LevelBin where
  upper : ℚ
  v : ℚ
  q : ℚ
  X : ℚ

instance : Countable LevelBin :=
  Countable.of_equiv (ℚ × ℚ × ℚ × ℚ)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun b => (b.upper, b.v, b.q, b.X)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Simulation state stored per vertex `i ∈ L ∪ {0}`: realized current value `value` together with
level-interval tail probabilities and exposure statistics `bins`. -/
@[ext]
structure VertexSimState where
  value : ℚ
  bins : List LevelBin

instance : Countable VertexSimState :=
  Countable.of_equiv (ℚ × List LevelBin)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun s => (s.value, s.bins)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Single-trajectory simulation state: sampled permanent order and key classes on `L ∪ {0, phantom}`
together with per-vertex simulation states. -/
@[ext]
structure SimState (n : ℕ) where
  order : PermanentOrder (OfflineWithPhantom n)
  vertex : Option (Fin n) → VertexSimState

instance (n : ℕ) : Countable (SimState n) :=
  Countable.of_equiv
    (PermanentOrder (OfflineWithPhantom n) × (Option (Fin n) → VertexSimState))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun s => (s.order, s.vertex)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance (n : ℕ) : MeasurableSpace (SimState n) := ⊤

instance (n : ℕ) : DiscreteMeasurableSpace (SimState n) := inferInstance

/-- Helper recovering conditional `(value, atomProb)` pairs by taking successive differences of tail
probabilities `curTail - b.v` across `bins`. -/
def atomsAux (curUpper curTail : ℚ) : List LevelBin → List (ℚ × ℚ)
  | [] => [(curUpper, curTail)]
  | b :: rest => (curUpper, curTail - b.v) :: atomsAux b.upper b.v rest

/-- Recover the list of conditional `(value, atomProb)` pairs of a vertex from its level-interval
tail probabilities `bins` (`p_0 = 1 - v_1`, `p_k = v_k - v_{k+1}`, `p_m = v_m`). -/
def atomsOfBins (bins : List LevelBin) : List (ℚ × ℚ) :=
  atomsAux 0 1 bins

/-- Helper computing the quantile interval `[a, b]` of `val` from an atom list. -/
def quantileIntervalAux (acc val : ℚ) : List (ℚ × ℚ) → ℚ × ℚ
  | [] => (acc, acc)
  | (u, p) :: rest =>
    if val = u then (acc, acc + p)
    else quantileIntervalAux (acc + p) val rest

/-- The conditional quantile interval `[a, b]` of a vertex value `val` given its conditional atom
list `atomsOfBins bins` (`a = ∑_{u < val} p(u)`, `b = ∑_{u ≤ val} p(u)`). -/
def quantileInterval (bins : List LevelBin) (val : ℚ) : ℚ × ℚ :=
  quantileIntervalAux 0 val (atomsOfBins bins)

/-- Split `bins` at a new offered weight `w > 0` (if not already present), duplicating the
parent interval's `(v, q, X)` (or `(0, 0, 0)` above all previous offers). -/
def splitBins (w : ℚ) : List LevelBin → List LevelBin
  | [] => if 0 < w then [⟨w, 0, 0, 0⟩] else []
  | b :: rest =>
    if w ≤ 0 then b :: rest
    else if w < b.upper then ⟨w, b.v, b.q, b.X⟩ :: b :: rest
    else if w = b.upper then b :: rest
    else b :: splitBins w rest

/-- Sorted deduplicated list of strictly positive offered weights `w > 0` for vertex `i` along
`history`. -/
def insertSortedUnique (w : ℚ) : List ℚ → List ℚ
  | [] => if 0 < w then [w] else []
  | u :: rest =>
    if w ≤ 0 then u :: rest
    else if w < u then w :: u :: rest
    else if w = u then u :: rest
    else u :: insertSortedUnique w rest

/-- Sorted strictly positive cut points `u_1 < ... < u_m` separating the level intervals for vertex
`i` along `history`. -/
def historyPosCuts {n : ℕ} (history : List (RatArrival n × RatAction n))
    (i : Option (Fin n)) : List ℚ :=
  history.foldl (fun acc p => insertSortedUnique (ratVertexWeight p.1 i) acc) []

/-- Look up the first bin in `bins` with `w ≤ b.upper`. -/
noncomputable def lookupBin (w : ℝ) : List LevelBin → Option LevelBin
  | [] => none
  | b :: rest => if w ≤ (b.upper : ℝ) then some b else lookupBin w rest

/-- Conditional coverage `v(w)` stored in `st` for vertex `i` at level `w`. -/
noncomputable def simCoverage {n : ℕ} (st : SimState n) (i : Option (Fin n)) (w : ℝ) : ℚ :=
  if w ≤ 0 then 1
  else match lookupBin w (st.vertex i).bins with
    | some b => b.v
    | none => 0

/-- Exposure `q(w)` stored in `st` for vertex `i` at level `w > 0`. -/
noncomputable def simExposure {n : ℕ} (st : SimState n) (i : Option (Fin n)) (w : ℝ) : ℚ :=
  if w ≤ 0 then 0
  else match lookupBin w (st.vertex i).bins with
    | some b => b.q
    | none => 0

/-- Independent-selection coverage `X(w)` stored in `st` for vertex `i` at level `w > 0`. -/
noncomputable def simIndepCoverage {n : ℕ} (st : SimState n) (i : Option (Fin n)) (w : ℝ) : ℚ :=
  if w ≤ 0 then 0
  else match lookupBin w (st.vertex i).bins with
    | some b => b.X
    | none => 0

/-- Conditional atom probability stored in `st` for vertex `i` at real value `u`. -/
noncomputable def simAtomProb {n : ℕ} (st : SimState n) (i : Option (Fin n)) (u : ℝ) : ℚ :=
  open Classical in
  ((atomsOfBins (st.vertex i).bins).filter fun ap => (ap.1 : ℝ) = u).map Prod.snd |>.sum

/-- Exact rational entry probability `(Z(b) - Z(a)) / (y * (b - a))` on a realized atom `[a, b]`
for vertex `i` in `st` under `act` (Claim E.1, p. 42). -/
noncomputable def simEntryProb {n : ℕ} (st : SimState n) (act : RatAction n)
    (i : Option (Fin n)) : ℚ :=
  if act.d i ≤ 0 then 0
  else
    let π := restrictOrder st.order
    let x := ∑ j : Option (Fin n), if π.rank j < π.rank i then act.d j else 0
    let y := x + act.d i
    let ab := quantileInterval (st.vertex i).bins (st.vertex i).value
    if ab.2 - ab.1 ≤ 0 then 0
    else
      let z := act.Z i π
      (evalRatControl z ab.2 - evalRatControl z ab.1) / (y * (ab.2 - ab.1))

/-- Update one vertex's simulation state once the arrival winner `J` is known: update `value` if
`J = some i`, split level intervals at `w_i`, apply the realized branch of (6) on each interval, and
update `(q, X)` by (8). -/
noncomputable def updateVertexSimState {n : ℕ} (act : RatAction n)
    (π : PermanentOrder (Option (Fin n))) (J : Option (Option (Fin n)))
    (i : Option (Fin n)) (w_i : ℚ) (vst : VertexSimState) : VertexSimState :=
  let valNext := if J = some i then max vst.value w_i else vst.value
  let split := splitBins w_i vst.bins
  let binsNext :=
    if act.d i ≤ 0 then split
    else
      let t := act.d i
      let x := ∑ j : Option (Fin n), if π.rank j < π.rank i then act.d j else 0
      let y := x + t
      let z := act.Z i π
      let earlierWon : Bool := match J with
        | none => false
        | some j => decide (π.rank j < π.rank i)
      split.map fun b =>
        let σ : ℚ := if b.upper ≤ w_i then 1 else 0
        let r : ℚ := 1 - b.v
        let zr : ℚ := evalRatControl z r
        let vNext : ℚ :=
          if earlierWon then
            if x = 0 then b.v else 1 - (y * r - zr) / x
          else
            1 - ((1 - y) * r + (1 - σ) * zr) / (1 - x)
        let qNext : ℚ := min (7 / 2 : ℚ) (b.q + σ * t)
        let XNext : ℚ := b.X + σ * t * (1 - b.X)
        ⟨b.upper, vNext, qNext, XNext⟩
  ⟨valNext, binsNext⟩

/-- Deterministic post-winner update of the full `SimState n`. -/
noncomputable def simUpdateState {n : ℕ} (st : SimState n) (arr : RatArrival n) (act : RatAction n)
    (J : Option (Option (Fin n))) : SimState n :=
  let π := restrictOrder st.order
  { order := st.order
    vertex := fun i => updateVertexSimState act π J i (ratVertexWeight arr i) (st.vertex i) }

/-- Bernoulli PMF for real probability `p` clamped to `[0, 1]`. -/
noncomputable def bernoulliOfReal (p : ℝ) : PMF Bool :=
  PMF.bernoulli ⟨max 0 (min 1 p), le_max_left _ _⟩
    (Subtype.mk_le_mk.mpr (max_le zero_le_one (min_le_left _ _)))

/-- Entry coin PMF for vertex `i` in `st` under `act` using `simEntryProb`. -/
noncomputable def simEntryCoin {n : ℕ} (st : SimState n) (act : RatAction n)
    (i : Option (Fin n)) : PMF Bool :=
  bernoulliOfReal (simEntryProb st act i : ℝ)

/-- Scan vertices in `π.scanOrder` to sample the arrival winner `J` using entry probabilities
`(Z(b) - Z(a)) / (y * (b - a))`. -/
noncomputable def simSampleWinner {n : ℕ} (st : SimState n) (act : RatAction n) :
    PMF (Option (Option (Fin n))) :=
  let π := restrictOrder st.order
  π.scanOrder.foldl
    (fun m_cur i =>
      m_cur.bind fun cur =>
        (simEntryCoin st act i).map fun b => if b then some i else cur)
    (PMF.pure none)

/-- One-arrival transition PMF of the trajectory simulation. -/
noncomputable def simStep {n : ℕ} (st : SimState n) (arr : RatArrival n) (act : RatAction n) :
    PMF (SimState n) :=
  (simSampleWinner st act).map fun J => simUpdateState st arr act J

/-- Initial simulation state with value `0` and empty positive-cut list `[]` at every vertex. -/
def simInitOfOrder {n : ℕ} (π : PermanentOrder (OfflineWithPhantom n)) : SimState n :=
  { order := π, vertex := fun _ => ⟨0, []⟩ }

/-- Initial trajectory PMF: sample permanent order and key classes from `permanentOrderPMF` on
`L ∪ {0, phantom}`. -/
noncomputable def simInit (n : ℕ) : PMF (SimState n) :=
  (permanentOrderPMF (OfflineWithPhantom n)).map simInitOfOrder

/-- Trajectory simulation PMF after running a finite rational `(arrival, action)` history. -/
noncomputable def simRun (n : ℕ) (history : List (RatArrival n × RatAction n)) :
    PMF (SimState n) :=
  history.foldl (fun m p => m.bind fun st => simStep st p.1 p.2) (simInit n)

/-- Level-`w` potential (eq. (10)) evaluated from the trajectory simulation `simRun n history`. -/
noncomputable def simLevelPotential {n : ℕ} (T : CostTable)
    (history : List (RatArrival n × RatAction n))
    (i : Option (Fin n)) (w : ℝ) : ℝ :=
  (rivalsOf i).sup'
    ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
    (fun B =>
      ∫ st : SimState n,
        T.eval (st.order.keyClass (.base i))
          (rivalIndicator st.order.precedes B (.base i))
          (simExposure st i w : ℝ)
          (simCoverage st i w : ℝ)
        ∂(simRun n history).toMeasure) -
  ∫ st : SimState n,
    T.evalBaseline (simExposure st i w : ℝ) * (simIndepCoverage st i w : ℝ)
    ∂(simRun n history).toMeasure

/-- Potential `Φ_i = ∫_0^∞ Φ_i(w) dw` (eq. (10)) evaluated from the trajectory simulation. -/
noncomputable def simPotential {n : ℕ} (T : CostTable)
    (history : List (RatArrival n × RatAction n))
    (i : Option (Fin n)) : ℝ :=
  ∫ w in Set.Ioi (0 : ℝ), simLevelPotential T history i w

/-- Finite sum helper over level intervals `(prev, u]` bounded by `cuts`. -/
noncomputable def intervalSumAux (f : ℝ → ℝ) (prev : ℚ) : List ℚ → ℝ
  | [] => 0
  | u :: rest => ((u : ℝ) - (prev : ℝ)) * f (u : ℝ) + intervalSumAux f u rest

/-- Exact finite-sum evaluation of `Φ_i` over the level intervals of `history` at vertex `i`. -/
noncomputable def simPotentialSum {n : ℕ} (T : CostTable)
    (history : List (RatArrival n × RatAction n))
    (i : Option (Fin n)) : ℝ :=
  intervalSumAux (simLevelPotential T history i) 0 (historyPosCuts history i)

/-- Sample space of a coin-driven trajectory simulation: an extended permanent order and an infinite
sequence of per-arrival entry coin tapes in `Option (Fin n) → ℝ`. -/
abbrev SelOmega (n : ℕ) : Type :=
  PermanentOrder (OfflineWithPhantom n) × (ℕ → Option (Fin n) → ℝ)

/-- Probability measure for the real trajectory simulation (and for each independent replay). -/
noncomputable def selMeasure (n : ℕ) : Measure (SelOmega n) :=
  (permanentOrderPMF (OfflineWithPhantom n)).toMeasure.prod
    (Measure.infinitePi (fun _ : ℕ => keyMeasure (Option (Fin n))))

/-- `uniformUnitMeasure` is a probability measure. -/
private lemma isProbabilityMeasure_uniformUnitMeasure :
    IsProbabilityMeasure uniformUnitMeasure := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · simp [Real.volume_Icc]
  · simp [Real.volume_Icc]

/-- `keyMeasure` is a probability measure. -/
private lemma isProbabilityMeasure_keyMeasure (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasure V) := by
  haveI := isProbabilityMeasure_uniformUnitMeasure
  dsimp [keyMeasure]
  infer_instance

/-- `selMeasure n` is a probability measure. -/
private lemma isProbabilityMeasure_selMeasure (n : ℕ) :
    IsProbabilityMeasure (selMeasure n) := by
  haveI := isProbabilityMeasure_keyMeasure (Option (Fin n))
  dsimp [selMeasure]
  infer_instance

/-- Probability space of per-step independent replay tapes `(step, replayIdx) ↦ SelOmega n`. -/
abbrev ReplayOmega (n : ℕ) : Type :=
  ℕ → ℕ → SelOmega n

/-- Product probability measure providing i.i.d. selection-layer replay tapes at every step and
replay index. -/
noncomputable def replayMeasure (n : ℕ) : Measure (ReplayOmega n) :=
  Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : ℕ => selMeasure n))

/-- `replayMeasure n` is a probability measure. -/
private lemma isProbabilityMeasure_replayMeasure (n : ℕ) :
    IsProbabilityMeasure (replayMeasure n) := by
  haveI := isProbabilityMeasure_selMeasure n
  dsimp [replayMeasure]
  infer_instance

/-- Scan winner using explicit uniform entry coins `ζ : Option (Fin n) → ℝ`. -/
noncomputable def simWinnerCoins {n : ℕ} (st : SimState n) (act : RatAction n)
    (ζ : Option (Fin n) → ℝ) : Option (Option (Fin n)) :=
  open Classical in
  (restrictOrder st.order).scanOrder.foldl
    (fun cur i => if ζ i < (simEntryProb st act i : ℝ) then some i else cur) none

/-- Deterministic one-arrival simulation step driven by entry coins `ζ`. -/
noncomputable def simStepCoins {n : ℕ} (st : SimState n) (arr : RatArrival n) (act : RatAction n)
    (ζ : Option (Fin n) → ℝ) : SimState n :=
  simUpdateState st arr act (simWinnerCoins st act ζ)

/-- Helper running `simStepCoins` across `history` starting from step index `k`. -/
noncomputable def simRunCoinsAux {n : ℕ} (ω : SelOmega n) :
    ℕ → SimState n → List (RatArrival n × RatAction n) → SimState n
  | _, st, [] => st
  | k, st, (arr, act) :: rest =>
    simRunCoinsAux ω (k + 1) (simStepCoins st arr act (ω.2 k)) rest

/-- Coin-driven trajectory simulation along `history` using selection-layer randomness `ω`. -/
noncomputable def simRunCoins (n : ℕ) (ω : SelOmega n)
    (history : List (RatArrival n × RatAction n)) : SimState n :=
  simRunCoinsAux ω 0 (simInitOfOrder ω.1) history

private lemma measurable_simWinnerCoins_foldl {n : ℕ} (st : SimState n) (act : RatAction n)
    (l : List (Option (Fin n))) (init : (Option (Fin n) → ℝ) → Option (Option (Fin n)))
    (hinit : @Measurable (Option (Fin n) → ℝ) (Option (Option (Fin n))) inferInstance ⊤ init) :
    @Measurable (Option (Fin n) → ℝ) (Option (Option (Fin n))) inferInstance ⊤
      (fun ζ : Option (Fin n) → ℝ =>
        l.foldl (fun cur i => if ζ i < (simEntryProb st act i : ℝ) then some i else cur)
          (init ζ)) := by
  letI : MeasurableSpace (Option (Option (Fin n))) := ⊤
  induction l generalizing init with
  | nil => simpa using hinit
  | cons i rest ih =>
    apply ih
    refine Measurable.ite ?_ measurable_const hinit
    exact measurableSet_lt (measurable_pi_apply i) measurable_const

private lemma measurable_simStepCoins {n : ℕ} (st : SimState n)
    (arr : RatArrival n) (act : RatAction n) :
    Measurable (simStepCoins st arr act) := by
  letI : MeasurableSpace (Option (Option (Fin n))) := ⊤
  refine (Measurable.of_discrete (f := simUpdateState st arr act)).comp ?_
  exact measurable_simWinnerCoins_foldl st act (restrictOrder st.order).scanOrder
    (fun _ => none) measurable_const

private lemma measurable_simRunCoinsAux {n : ℕ} (k : ℕ)
    (f : SelOmega n → SimState n) (hf : Measurable f)
    (history : List (RatArrival n × RatAction n)) :
    Measurable (fun ω : SelOmega n => simRunCoinsAux ω k (f ω) history) := by
  induction history generalizing k f with
  | nil => simpa [simRunCoinsAux] using hf
  | cons p rest ih =>
    apply ih (k + 1) (fun ω => simStepCoins (f ω) p.1 p.2 (ω.2 k))
    intro s _
    change MeasurableSet {ω : SelOmega n | simStepCoins (f ω) p.1 p.2 (ω.2 k) ∈ s}
    have h_eq : {ω : SelOmega n | simStepCoins (f ω) p.1 p.2 (ω.2 k) ∈ s} =
        ⋃ st : SimState n, {ω | f ω = st} ∩ {ω | simStepCoins st p.1 p.2 (ω.2 k) ∈ s} := by
      ext ω
      simp
    rw [h_eq]
    refine MeasurableSet.iUnion fun st => MeasurableSet.inter (hf (measurableSet_singleton st)) ?_
    exact ((measurable_simStepCoins st p.1 p.2).comp
      ((measurable_pi_apply k).comp measurable_snd)) trivial

private lemma measurable_simRunCoins {n : ℕ} (history : List (RatArrival n × RatAction n)) :
    Measurable (fun ω : SelOmega n => simRunCoins n ω history) :=
  measurable_simRunCoinsAux 0 (fun ω => simInitOfOrder ω.1)
    ((Measurable.of_discrete (f := simInitOfOrder)).comp measurable_fst) history

/-- A planner operating on rational arrivals and rational actions using its own probability space
`(Ω, μ)`, without access to the selection layer's trajectory randomness `SelOmega n`. -/
structure RatPlanner (n : ℕ) where
  Ω : Type
  [instMeasurableSpace : MeasurableSpace Ω]
  μ : Measure Ω
  [isProbabilityMeasure : IsProbabilityMeasure μ]
  choose : Ω → List (RatArrival n × RatAction n) → RatArrival n → RatAction n
  measurable_choose : ∀ (hist : List (RatArrival n × RatAction n)) (arr : RatArrival n),
    Measurable (fun ω => choose ω hist arr)

/-- Action-history trace generated by planner `P` at sample `ω` on arrival sequence `arrs`. -/
def RatPlanner.history {n : ℕ} (P : RatPlanner n) (ω : P.Ω)
    (arrs : List (RatArrival n)) : List (RatArrival n × RatAction n) :=
  arrs.foldl (fun hist a => hist ++ [(a, P.choose ω hist a)]) []

/-- Construct a `RatPlanner n` that at each arrival (with past history `hist` of length `k`)
chooses its action solely from independent replays `(fun r => simRunCoins n (ω_rep k r) hist)` of
`hist` together with auxiliary planner randomness `ω_aux`. -/
noncomputable def replayPlanner {n : ℕ} (Ω_aux : Type) [MeasurableSpace Ω_aux]
    (μ_aux : Measure Ω_aux) [IsProbabilityMeasure μ_aux]
    (chooseFromReplays : (ℕ → SimState n) → Ω_aux →
      List (RatArrival n × RatAction n) → RatArrival n → RatAction n)
    (hmeas : ∀ (hist : List (RatArrival n × RatAction n)) (arr : RatArrival n),
      Measurable (fun p : (ℕ → SimState n) × Ω_aux => chooseFromReplays p.1 p.2 hist arr)) :
    RatPlanner n where
  Ω := ReplayOmega n × Ω_aux
  μ := (replayMeasure n).prod μ_aux
  isProbabilityMeasure := by
    haveI := isProbabilityMeasure_replayMeasure n
    infer_instance
  choose p hist arr :=
    chooseFromReplays (fun r => simRunCoins n (p.1 hist.length r) hist) p.2 hist arr
  measurable_choose hist arr := by
    have h1 : Measurable (fun p : ReplayOmega n × Ω_aux => p.1 hist.length) :=
      (measurable_pi_apply hist.length).comp measurable_fst
    have h2 : ∀ r : ℕ, Measurable (fun p : ReplayOmega n × Ω_aux => p.1 hist.length r) :=
      fun r => (measurable_pi_apply r).comp h1
    exact (hmeas hist arr).comp
      (Measurable.prodMk
        (measurable_pi_lambda _ fun r => (measurable_simRunCoins hist).comp (h2 r))
        measurable_snd)

end ClmETrajectory

/-- Claim E.1 (paper p.42). Exactly the paper's statement, as a Prop. -/
def S_clm_e_trajectory : Prop :=
  -- 1. Entry probability `(Z(b) - Z(a)) / (y * (b - a))` lies in `[0, 1]` and integrates the
  --    uniform tie-breaking draw on `[a, b]` exactly.
  (∀ (t x : ℝ) (Z : ℝ → ℝ) (a b : ℝ),
    0 < t → 0 ≤ x → x + t ≤ 1 →
    IsControl t x Z →
    0 ≤ a → a < b → b ≤ 1 →
    let y := x + t
    0 ≤ (Z b - Z a) / (y * (b - a)) ∧
    (Z b - Z a) / (y * (b - a)) ≤ 1 ∧
    (∫ ξ in (0 : ℝ)..1, deriv Z (a + ξ * (b - a)) / y) = (Z b - Z a) / (y * (b - a)) ∧
    (1 / (b - a)) * (∫ u in a..b, deriv Z u / y) = (Z b - Z a) / (y * (b - a))) ∧
  -- 2. In Algorithm 1, conditional on record `h`, realized value `val` with quantile interval
  --    `[a, b]`, and any earlier-vertex entry bits, `i` enters with exact probability
  --    `(Z(b) - Z(a)) / (y * (b - a))`.
  (∀ (n : ℕ) (history : List (Arrival n × SelectionAction n))
      (arr : Arrival n) (act : SelectionAction n)
      (i : Option (Fin n)) (h : VertexRecord n) (val : ℝ),
    let st := alg1Run n history
    let stNext := alg1Step st arr act
    letI := stNext.instMeasurableSpace
    0 < act.d i →
    0 < st.μ {ω | st.record ω i = h} →
    0 < condProb st.μ (fun ω => st.record ω i) h {ω | st.value ω i = val} →
    let a := condProb st.μ (fun ω => st.record ω i) h {ω | st.value ω i < val}
    let b := condProb st.μ (fun ω => st.record ω i) h {ω | st.value ω i ≤ val}
    let y := alg1PredMass act.d h.order i + act.d i
    let Z := act.Z i h.order
    0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
    b - a = condProb st.μ (fun ω => st.record ω i) h {ω | st.value ω i = val} ∧
    (ProbabilityTheory.cond stNext.μ {p | st.record p.1 i = h ∧ st.value p.1 i = val}
        {p | alg1EntryBit st act p.1 p.2.1 p.2.2 i = true}).toReal =
      (Z b - Z a) / (y * (b - a)) ∧
    ∀ (bits : Option (Fin n) → Option Bool),
      0 < stNext.μ {p | st.record p.1 i = h ∧ st.value p.1 i = val ∧
        alg1EntryBefore h.order (alg1EntryBit st act p.1 p.2.1 p.2.2) i = bits} →
      (ProbabilityTheory.cond stNext.μ
          {p | st.record p.1 i = h ∧ st.value p.1 i = val ∧
            alg1EntryBefore h.order (alg1EntryBit st act p.1 p.2.1 p.2.2) i = bits}
          {p | alg1EntryBit st act p.1 p.2.1 p.2.2 i = true}).toReal =
        (Z b - Z a) / (y * (b - a))) ∧
  -- 3. On rational inputs and rational actions, the trajectory simulation preserves rational finite
  --    atom lists (at most `j + 1` atoms per vertex after `j` arrivals), positive realized quantile
  --    intervals `[a, b]`, rational entry probabilities in `[0, 1]`, successive-difference atom
  --    recovery, and the level-interval branch (6) and statistics (8) updates.
  (∀ (n : ℕ) (history : List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n))
      (st : ClmETrajectory.SimState n),
    st ∈ (ClmETrajectory.simRun n history).support →
    ∀ (i : Option (Fin n)),
      let vst := st.vertex i
      let atoms := ClmETrajectory.atomsOfBins vst.bins
      let ab := ClmETrajectory.quantileInterval vst.bins vst.value
      vst.bins.length ≤ history.length ∧
      atoms.length ≤ history.length + 1 ∧
      (vst.bins.map ClmETrajectory.LevelBin.upper = ClmETrajectory.historyPosCuts history i) ∧
      (∀ b ∈ vst.bins,
        0 < b.upper ∧ 0 ≤ b.v ∧ b.v ≤ 1 ∧ 0 ≤ b.q ∧ b.q ≤ 7 / 2 ∧ 0 ≤ b.X ∧ b.X ≤ 1) ∧
      (vst.bins.map ClmETrajectory.LevelBin.upper).Pairwise (· < ·) ∧
      (vst.bins.map ClmETrajectory.LevelBin.v).Pairwise (· ≥ ·) ∧
      (∀ ap ∈ atoms, 0 ≤ ap.2) ∧
      (atoms.map Prod.snd).sum = 1 ∧
      0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1 ∧
      (vst.value, ab.2 - ab.1) ∈ atoms ∧
      (∀ act : ClmETrajectory.RatAction n,
        0 ≤ ClmETrajectory.simEntryProb st act i ∧
        ClmETrajectory.simEntryProb st act i ≤ 1) ∧
      (∀ u : ℚ,
        ClmETrajectory.simCoverage st i (u : ℝ) =
          ((atoms.filter fun ap => u ≤ ap.1).map Prod.snd).sum) ∧
      (∀ w : ℝ, 0 < w →
        (ClmETrajectory.simExposure st i w : ℝ) =
          exposure (ClmETrajectory.toRealHistory history) i w ∧
        (ClmETrajectory.simIndepCoverage st i w : ℝ) =
          indepCoverage (ClmETrajectory.toRealHistory history) i w) ∧
      (∀ (arr : ClmETrajectory.RatArrival n) (act : ClmETrajectory.RatAction n)
          (J : Option (Option (Fin n))),
        J ∈ (ClmETrajectory.simSampleWinner st act).support →
        let stNext := ClmETrajectory.simUpdateState st arr act J
        let π := ClmETrajectory.restrictOrder st.order
        ∀ w : ℝ, 0 < w →
          let v := (ClmETrajectory.simCoverage st i w : ℝ)
          let r := 1 - v
          let q := (ClmETrajectory.simExposure st i w : ℝ)
          let X := (ClmETrajectory.simIndepCoverage st i w : ℝ)
          let t := (act.d i : ℝ)
          let x := alg1PredMass act.toSelectionAction.d π i
          let y := x + t
          let Z := ClmETrajectory.evalRealControl (act.Z i π)
          let σ := relevanceBit arr.toArrival i w
          (ClmETrajectory.simExposure stNext i w : ℝ) = exposureUpdate q t σ ∧
          (ClmETrajectory.simIndepCoverage stNext i w : ℝ) = indepCoverageUpdate X t σ ∧
          (act.d i = 0 → (ClmETrajectory.simCoverage stNext i w : ℝ) = v) ∧
          (0 < act.d i →
            ((∃ j, J = some j ∧ π.precedes j i) →
              0 < x ∧ (ClmETrajectory.simCoverage stNext i w : ℝ) = 1 - (y * r - Z r) / x) ∧
            ((∀ j, J = some j → ¬ π.precedes j i) →
              0 < 1 - x ∧
              (ClmETrajectory.simCoverage stNext i w : ℝ) =
                1 - ((1 - y) * r + (1 - σ) * Z r) / (1 - x))))) ∧
  -- 4. Distributional equivalence with Algorithm 1 (with phantom) and exact evaluation of (10).
  (∀ (n : ℕ) (history : List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n)),
    let realHist := ClmETrajectory.toRealHistory history
    let stAlg := alg1Run n realHist
    letI := stAlg.instMeasurableSpace
    let obsAlg : stAlg.Ω × ℝ →
        PermanentOrder (Option (Fin n)) ×
          (Option (Fin n) → OfflineWithPhantom n → Fin 2) ×
          (Option (Fin n) → ℝ) ×
          (Option (Fin n) → ℝ → ℝ) ×
          (Option (Fin n) → ℝ → ℝ) :=
      fun p =>
        (stAlg.order p.1,
         fun i B => stAlg.rivalIndicator i B p,
         stAlg.value p.1,
         fun i w => stAlg.condCoverage i w p.1,
         fun i u => condProb stAlg.μ (fun ω1 => stAlg.record ω1 i) (stAlg.record p.1 i)
           {ω1 | stAlg.value ω1 i = u})
    let obsSim : ClmETrajectory.SimState n →
        PermanentOrder (Option (Fin n)) ×
          (Option (Fin n) → OfflineWithPhantom n → Fin 2) ×
          (Option (Fin n) → ℝ) ×
          (Option (Fin n) → ℝ → ℝ) ×
          (Option (Fin n) → ℝ → ℝ) :=
      fun st =>
        (ClmETrajectory.restrictOrder st.order,
         fun i B => rivalIndicator st.order.precedes B (.base i),
         fun i => ((st.vertex i).value : ℝ),
         fun i w => (ClmETrajectory.simCoverage st i w : ℝ),
         fun i u => (ClmETrajectory.simAtomProb st i u : ℝ))
    Measure.map obsAlg stAlg.withPhantomMeasure =
      Measure.map obsSim (ClmETrajectory.simRun n history).toMeasure) ∧
  (∀ (n : ℕ) (T : CostTable)
      (history : List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n))
      (i : Option (Fin n)),
    (∀ w : ℝ, 0 < w →
      ClmETrajectory.simLevelPotential T history i w =
        potentialLevel T (ClmETrajectory.toRealHistory history) i w) ∧
    (T.Valid →
      ClmETrajectory.simPotential T history i =
        potential T (ClmETrajectory.toRealHistory history) i ∧
      potential T (ClmETrajectory.toRealHistory history) i =
        ClmETrajectory.simPotentialSum T history i)) ∧
  -- 5. Running the coin-driven simulation on the real trajectory matches `simRun`, and running a
  --    selection-oblivious / replay-based planner preserves independence between planner and
  --    selection layer (and Section 6 conditional laws).
  (∀ (n : ℕ) (history : List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n)),
    Measure.map (fun ω => ClmETrajectory.simRunCoins n ω history) (ClmETrajectory.selMeasure n) =
      (ClmETrajectory.simRun n history).toMeasure) ∧
  (∀ (n : ℕ) (P : ClmETrajectory.RatPlanner n) (arrs : List (ClmETrajectory.RatArrival n)),
    letI := P.instMeasurableSpace
    letI := P.isProbabilityMeasure
    letI : MeasurableSpace (List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n)) := ⊤
    let μ_joint := (ClmETrajectory.selMeasure n).prod P.μ
    let Ξ : P.Ω → List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n) :=
      fun ω_plan => P.history ω_plan arrs
    ProbabilityTheory.IndepFun
      (fun p : ClmETrajectory.SelOmega n × P.Ω => p.1)
      (fun p : ClmETrajectory.SelOmega n × P.Ω => Ξ p.2)
      μ_joint ∧
    (∀ a : ClmETrajectory.RatArrival n,
      ProbabilityTheory.IndepFun
        (fun p : ClmETrajectory.SelOmega n × P.Ω => p.1)
        (fun p : ClmETrajectory.SelOmega n × P.Ω => (Ξ p.2, P.choose p.2 (Ξ p.2) a))
        μ_joint) ∧
    (∀ hist : List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n),
      0 < P.μ {ω_plan | Ξ ω_plan = hist} →
      Measure.map (fun p : ClmETrajectory.SelOmega n × P.Ω =>
          ClmETrajectory.simRunCoins n p.1 (Ξ p.2))
        (ProbabilityTheory.cond μ_joint {p | Ξ p.2 = hist}) =
        (ClmETrajectory.simRun n hist).toMeasure)) ∧
  (∀ (n : ℕ) (Ω_aux : Type) [MeasurableSpace Ω_aux] (μ_aux : Measure Ω_aux)
      [IsProbabilityMeasure μ_aux]
      (chooseFromReplays : (ℕ → ClmETrajectory.SimState n) → Ω_aux →
        List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n) →
        ClmETrajectory.RatArrival n → ClmETrajectory.RatAction n)
      (hmeas : ∀ hist arr,
        Measurable (fun p : (ℕ → ClmETrajectory.SimState n) × Ω_aux =>
          chooseFromReplays p.1 p.2 hist arr)),
    let P := ClmETrajectory.replayPlanner Ω_aux μ_aux chooseFromReplays hmeas
    letI : IsProbabilityMeasure ((ClmETrajectory.replayMeasure n).prod μ_aux) :=
      P.isProbabilityMeasure
    letI : MeasurableSpace (List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n)) := ⊤
    let μ_joint : Measure (ClmETrajectory.SelOmega n × (ClmETrajectory.ReplayOmega n × Ω_aux)) :=
      (ClmETrajectory.selMeasure n).prod P.μ
    (∀ arrs : List (ClmETrajectory.RatArrival n),
      ProbabilityTheory.IndepFun
        (fun p : ClmETrajectory.SelOmega n × (ClmETrajectory.ReplayOmega n × Ω_aux) => p.1)
        (fun p : ClmETrajectory.SelOmega n × (ClmETrajectory.ReplayOmega n × Ω_aux) =>
          P.history p.2 arrs)
        μ_joint) ∧
    (∀ (k : ℕ) (hist : List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n)),
      ProbabilityTheory.iIndepFun
        (fun r (p : ClmETrajectory.SelOmega n × (ClmETrajectory.ReplayOmega n × Ω_aux)) =>
          ClmETrajectory.simRunCoins n (p.2.1 k r) hist)
        μ_joint ∧
      (∀ r : ℕ,
        Measure.map (fun p : ClmETrajectory.SelOmega n × (ClmETrajectory.ReplayOmega n × Ω_aux) =>
            ClmETrajectory.simRunCoins n (p.2.1 k r) hist) μ_joint =
          (ClmETrajectory.simRun n hist).toMeasure) ∧
      ProbabilityTheory.IndepFun
        (fun p : ClmETrajectory.SelOmega n × (ClmETrajectory.ReplayOmega n × Ω_aux) =>
          (p.1, (fun m : {m : ℕ // m < k} => p.2.1 m.1), p.2.2))
        (fun p : ClmETrajectory.SelOmega n × (ClmETrajectory.ReplayOmega n × Ω_aux) =>
          fun r : ℕ => ClmETrajectory.simRunCoins n (p.2.1 k r) hist)
        μ_joint))

end UL
