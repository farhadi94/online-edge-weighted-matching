import Mathlib
import UL.Def.alg_1
import UL.Def.def_5_1_exposure
set_option autoImplicit false

namespace UL

/-- Lemma 5.1 (paper p.15). Exactly the paper's statement, as a Prop. -/
def S_lem_5_1 : Prop :=
  ∀ (n : ℕ) (history : List (Arrival n × SelectionAction n))
    (i : Option (Fin n)) (w : ℝ), 0 < w →
    let st := alg1Run n history
    letI := st.instMeasurableSpace
    let q : ℝ := exposure history i w
    let X : ℝ := indepCoverage history i w
    let v : st.Ω → ℝ := st.condCoverage i w
    exposureLower q ≤ X ∧
      ∀ π : PermanentOrder (Option (Fin n)),
        let m_π : ℝ := ∫ ω, v ω ∂(ProbabilityTheory.cond st.μ {ω | st.order ω = π})
        X ≤ m_π ∧ m_π ≤ exposureUpper q

end UL
