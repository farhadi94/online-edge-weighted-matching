import Mathlib
import UL.Def.def_2_problem
import UL.Def.def_2_notation
import UL.Def.def_4_1_order
import UL.Def.def_4_1_selection_masses
import UL.Def.def_4_1
set_option autoImplicit false

/-! Actions (paper p.12). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

open MeasureTheory

/-- An action `(d, Z)` for offline vertex set `L = Fin n` with dummy `0 = none`
(`OfflineWithDummy n`, Section 4.1, p. 12): a selection vector `d ∈ Δ` (`probSimplex n`) and,
for every vertex `i` with `d i > 0` and every realization `π` of the permanent order and key
classes, a control function `Z i π : ℝ → ℝ` satisfying Definition 4.1 (`IsControl`) with
parameters `t = selectionProb d i = d i` and `x = orderPredecessorMass π d i = ∑_{j ≺ i} d j`
(hence `y = x + t = orderCumulativeMass π d i`). -/
structure Action (n : ℕ) where
  d : OfflineWithDummy n → ℝ
  d_mem_simplex : d ∈ probSimplex n
  Z : OfflineWithDummy n → PermanentOrder (OfflineWithDummy n) → ℝ → ℝ
  isControl : ∀ (i : OfflineWithDummy n) (π : PermanentOrder (OfflineWithDummy n)),
    0 < d i → IsControl (selectionProb d i) (orderPredecessorMass π d i) (Z i π)

/-- A deterministic planner (allocation layer) for offline vertex set `Fin n`
(Section 4 and Section 4.1, p. 12): at each arrival `a`, it chooses an `Action n` based solely
on the chronological list `history` of prior `(arrival, action)` pairs and the current arrival
`a` (never future arrivals, total input length, or the selection layer's internal randomness). -/
abbrev DeterministicPlanner (n : ℕ) : Type :=
  List (Arrival n × Action n) → Arrival n → Action n

/-- Executes a raw planner choice function `choose` chronologically on `input` at sample `ω`,
producing the list of `(arrival, action)` pairs. -/
def runPlannerFn {n : ℕ} {Ω : Type}
    (choose : Ω → List (Arrival n × Action n) → Arrival n → Action n)
    (ω : Ω) (input : List (Arrival n)) : List (Arrival n × Action n) :=
  input.foldl (fun hist a => hist ++ [(a, choose ω hist a)]) []

/-- A (possibly randomized) planner (allocation layer) for offline vertex set `Fin n`
(Section 4 and Section 4.1, p. 12). Equipped with its own internal probability space `(Ω, μ)`
(independent of the selection layer's permanent keys/order `θ`, `π`, quantile tie-breakers, and
entry coins), at each arrival `a` it chooses an `Action n` based on its sample `ω : Ω`, the
chronological list `history` of prior `(arrival, action)` pairs, and the current arrival `a`.
Both each single-step choice (for fixed `history` and `a`) and the realized action sequence
along any finite arrival sequence `input` are required to be measurable in `d` and in the
mesh-point values of active controls `Z` (`0 < d i`), matching the piecewise-linear data that
completely determines an action. -/
structure Planner (n : ℕ) where
  Ω : Type
  [instMeasurableSpace : MeasurableSpace Ω]
  μ : Measure Ω
  [isProbabilityMeasure : IsProbabilityMeasure μ]
  choose : Ω → List (Arrival n × Action n) → Arrival n → Action n
  measurable_choose_d : ∀ (hist : List (Arrival n × Action n)) (a : Arrival n)
    (i : OfflineWithDummy n),
    Measurable (fun ω => (choose ω hist a).d i)
  measurable_choose_Z : ∀ (hist : List (Arrival n × Action n)) (a : Arrival n)
    (i : OfflineWithDummy n) (π : PermanentOrder (OfflineWithDummy n)) (m : Fin (meshN + 1)),
    Measurable (fun ω =>
      let act := choose ω hist a
      if 0 < act.d i then act.Z i π (meshPoint m) else 0)
  measurable_d : ∀ (input : List (Arrival n)) (k : ℕ) (i : OfflineWithDummy n),
    Measurable (fun ω => ((runPlannerFn choose ω input)[k]?).elim 0 (fun p => p.2.d i))
  measurable_Z : ∀ (input : List (Arrival n)) (k : ℕ) (i : OfflineWithDummy n)
    (π : PermanentOrder (OfflineWithDummy n)) (m : Fin (meshN + 1)),
    Measurable (fun ω =>
      ((runPlannerFn choose ω input)[k]?).elim 0
        (fun p => if 0 < p.2.d i then p.2.Z i π (meshPoint m) else 0))

/-- Embeds a deterministic planner into `Planner n` using the trivial one-point probability
space on `PUnit`. -/
noncomputable def Planner.ofDeterministic {n : ℕ} (f : DeterministicPlanner n) : Planner n where
  Ω := PUnit
  μ := Measure.dirac PUnit.unit
  choose _ hist a := f hist a
  measurable_choose_d _ _ _ := measurable_const
  measurable_choose_Z _ _ _ _ _ := measurable_const
  measurable_d _ _ _ := by dsimp [runPlannerFn]; exact measurable_const
  measurable_Z _ _ _ _ _ := by dsimp [runPlannerFn]; exact measurable_const

/-- The chronological sequence of `(arrival, action)` pairs produced by planner `P` at sample
`ω : P.Ω` on a finite arrival sequence `input : List (Arrival n)`. At each arrival, `P` sees
only the prefix of prior `(arrival, action)` pairs and the current arrival. -/
def Planner.run {n : ℕ} (P : Planner n) (ω : P.Ω) (input : List (Arrival n)) :
    List (Arrival n × Action n) :=
  runPlannerFn P.choose ω input

end UL
