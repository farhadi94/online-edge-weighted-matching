import Mathlib
import UL.Def.def_c_pos_mass
set_option autoImplicit false

namespace UL

section

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

/-- Claim C.3 (paper p.39). Exactly the paper's statement, as a Prop. -/
def S_clm_c_pos_mass : Prop :=
  ∀ (nRivals j : ℕ) (hj : j ≤ nRivals)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Fin (nRivals + 1) → Ω → ℝ)
    (hmeas : ∀ k : Fin (nRivals + 1), Measurable (θ k))
    (hind : iIndepFun θ P)
    (hunif : ∀ k : Fin (nRivals + 1), pdf.IsUniform (θ k) (Set.Icc (0 : ℝ) 1) P),
    let predEvent : Set Ω :=
      {ω | (Finset.univ.filter fun i : Fin nRivals => θ (Fin.succ i) ω < θ 0 ω).card = j}
    let jIdx : Fin (nRivals + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    let orderStat : Ω → ℝ := fun ω => (fun k => θ k ω) (Tuple.sort (fun k => θ k ω) jIdx)
    let bNN : ℝ≥0 := ⟨b, le_trans ha hab⟩
    let hbNN : bNN ≤ 1 := hb
    let oneSubANN : ℝ≥0 := ⟨1 - a, sub_nonneg.mpr (le_trans hab hb)⟩
    let honeSubANN : oneSubANN ≤ 1 := sub_le_self 1 ha
    let tailProbB : ℝ :=
      (PMF.binomial bNN hbNN (nRivals + 1)).toMeasure.real {r : Fin (nRivals + 2) | j + 1 ≤ (r : ℕ)}
    let tailProbA : ℝ :=
      (PMF.binomial oneSubANN honeSubANN (nRivals + 1)).toMeasure.real
        {r : Fin (nRivals + 2) | nRivals + 1 - j ≤ (r : ℕ)}
    Measure.map (θ 0) (P[|predEvent]) = Measure.map orderStat P ∧
    (P[|predEvent]).real {ω | θ 0 ω ∈ Set.Icc a b} = tailProbB + tailProbA - 1 ∧
    P.real {ω | orderStat ω ∈ Set.Icc a b} = tailProbB + tailProbA - 1 ∧
    P.real predEvent = 1 / ((nRivals : ℝ) + 1) ∧
    posMass nRivals j a b ≤ P.real (predEvent ∩ {ω | θ 0 ω ∈ Set.Icc a b})

end

end UL
