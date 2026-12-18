import Mathlib
import UL.Def.alg_1
import UL.Def.def_5_1_exposure
import UL.Def.def_5_2_rivals
import UL.Def.def_5_2
set_option autoImplicit false

/-! Definition 5.3 (paper p.16). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

open MeasureTheory

/-- Expected cost `𝔼[F_B(v)] = 𝔼[F_{τ(i), I_B, q}(v)]` over the selection layer extended
by an independent `Uniform([0, 1])` phantom key (Definition 5.3, eq. (10), p. 16), for cost
table `T`, selection-layer state `st`, exposure `q`, vertex `i ∈ L ∪ {0}`, level `w`, and
rival `B ∈ L ∪ {0, phantom}`. -/
noncomputable def rivalExpectedCost {n : ℕ} (T : CostTable) (st : SelectionState n)
    (q : ℝ) (i : Option (Fin n)) (w : ℝ) (B : OfflineWithPhantom n) : ℝ :=
  letI := st.instMeasurableSpace
  ∫ p : st.Ω × ℝ,
    T.eval ((st.order p.1).keyClass i) (st.rivalIndicator i B p) q (st.condCoverage i w p.1)
    ∂st.withPhantomMeasure

/-- Level-`w` potential `Φ_i(w) = max_{B ≠ i} 𝔼[F_B(v)] - a_q * X` for a given selection-layer
state `st` and exposure statistics `(q, X)` (Definition 5.3, eq. (10), p. 16). The rival `B`
ranges over `rivalsOf i`, i.e., all other offline vertices `L \ {i}`, the dummy `0` (if `i ≠ 0`),
and the phantom vertex. -/
noncomputable def stateLevelPotential {n : ℕ} (T : CostTable) (st : SelectionState n)
    (q X : ℝ) (i : Option (Fin n)) (w : ℝ) : ℝ :=
  (rivalsOf i).sup'
    ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
    (fun B => rivalExpectedCost T st q i w B) - T.evalBaseline q * X

/-- Level-`w` potential `Φ_i(w)` of vertex `i ∈ L ∪ {0}` at level `w > 0` for fixed past
arrivals and planner actions `history`, using cost table `T` (Definition 5.3, eq. (10), p. 16).
Here `q, X` are the exposure statistics of `i` at level `w` from (7), `v = ℙ(R_i ≥ w ∣ ℋ_i)`,
and expectations are over the selection layer after `history` extended by the phantom key. -/
noncomputable def potentialLevel {n : ℕ} (T : CostTable)
    (history : List (Arrival n × SelectionAction n))
    (i : Option (Fin n)) (w : ℝ) : ℝ :=
  stateLevelPotential T (alg1Run n history) (exposure history i w)
    (indepCoverage history i w) i w

/-- Potential `Φ_i = ∫_0^∞ Φ_i(w) dw` of vertex `i ∈ L ∪ {0}` for fixed past arrivals and
planner actions `history`, using cost table `T` (Definition 5.3, eq. (10), p. 16). -/
noncomputable def potential {n : ℕ} (T : CostTable)
    (history : List (Arrival n × SelectionAction n)) (i : Option (Fin n)) : ℝ :=
  ∫ w in Set.Ioi (0 : ℝ), potentialLevel T history i w

end UL
