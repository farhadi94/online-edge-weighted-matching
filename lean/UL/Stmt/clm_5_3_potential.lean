import Mathlib
import UL.Def.alg_1
import UL.Def.def_5_1_exposure
import UL.Def.def_5_2_rivals
import UL.Def.def_5_2
import UL.Def.def_5_3
set_option autoImplicit false

namespace UL

/-- Potential properties (paper p.16). Exactly the paper's statement, as a Prop. -/
def S_clm_5_3_potential : Prop :=
  ∀ (T : CostTable), T.Valid →
  ∀ (n : ℕ) (i : Option (Fin n)),
    (∀ (history : List (Arrival n × SelectionAction n)),
      let st := alg1Run n history
      letI := st.instMeasurableSpace
      (∃ B_star : ℝ → OfflineWithPhantom n,
        ∀ w : ℝ, 0 < w →
          B_star w ∈ rivalsOf i ∧
          (∀ B ∈ rivalsOf i,
            rivalExpectedCost T st (exposure history i w) i w B ≤
              rivalExpectedCost T st (exposure history i w) i w (B_star w)) ∧
          potentialLevel T history i w =
            rivalExpectedCost T st (exposure history i w) i w (B_star w) -
              T.evalBaseline (exposure history i w) * indepCoverage history i w) ∧
      (∀ w : ℝ, 0 < w →
        let q : ℝ := exposure history i w
        let X : ℝ := indepCoverage history i w
        let v : st.Ω → ℝ := st.condCoverage i w
        (∀ B ∈ rivalsOf i,
          T.evalBaseline q * (∫ ω, v ω ∂st.μ) ≤ rivalExpectedCost T st q i w B) ∧
        T.evalBaseline q * X ≤ T.evalBaseline q * (∫ ω, v ω ∂st.μ) ∧
        0 ≤ potentialLevel T history i w) ∧
      (∀ w₁ w₂ : ℝ, 0 < w₁ → w₁ ≤ w₂ →
        (∀ p ∈ history, vertexWeight p.1 i < w₁ ∨ w₂ ≤ vertexWeight p.1 i) →
        potentialLevel T history i w₁ = potentialLevel T history i w₂) ∧
      (∀ w : ℝ, 0 < w → (∀ p ∈ history, vertexWeight p.1 i < w) →
        exposure history i w = 0 ∧
        indepCoverage history i w = 0 ∧
        (∀ ω : st.Ω, st.condCoverage i w ω = 0) ∧
        potentialLevel T history i w = 0)) ∧
    ((∀ w : ℝ, 0 < w →
        potentialLevel T ([] : List (Arrival n × SelectionAction n)) i w = 0) ∧
      potential T ([] : List (Arrival n × SelectionAction n)) i = 0)

end UL
