import Mathlib
import UL.Def.def_4_1
import UL.Def.alg_1
set_option autoImplicit false

namespace UL

open MeasureTheory

/-- Lemma 4.2 (paper p.14). Exactly the paper's statement, as a Prop. -/
def S_lem_4_2 : Prop :=
  ∀ (n : ℕ) (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (act : SelectionAction n),
    let st := alg1Run n history
    let st' := alg1Step st a act
    letI := st'.instMeasurableSpace
    letI := st'.isProbabilityMeasure
    (∀ i j : Option (Fin n),
      (∃ f : VertexRecord n → VertexRecord n,
        ∀ p : st'.Ω, (st'.order p).precedes j i → st'.record p j = f (st'.record p i)) ∧
      (∃ g : VertexRecord n → ℝ,
        ∀ p : st'.Ω, (st'.order p).precedes j i → st'.value p j = g (st'.record p i))) ∧
    (∀ (i : Option (Fin n)) (w : ℝ), 0 < w →
      let t : ℝ := act.d i
      let σ : ℝ := if w ≤ vertexWeight a i then 1 else 0
      let H_i : st'.Ω → VertexRecord n := fun p => st.record p.1 i
      let R_i : st'.Ω → ℝ := fun p => st.value p.1 i
      let R'_i : st'.Ω → ℝ := fun p => st'.value p i
      let x : st'.Ω → ℝ := fun p => alg1PredMass act.d (st.order p.1) i
      let y : st'.Ω → ℝ := fun p => x p + t
      let Z : st'.Ω → ℝ → ℝ := fun p => act.Z i (st.order p.1)
      let v : st'.Ω → ℝ := fun p => st.condCoverage i w p.1
      let r : st'.Ω → ℝ := fun p => st.condUncovered i w p.1
      let v' : st'.Ω → ℝ := fun p => st'.condCoverage i w p
      let J : st'.Ω → Option (Option (Fin n)) := fun p => alg1Winner st act p.1 p.2.1 p.2.2
      let K_i : st'.Ω → Option (Option (Fin n)) :=
        fun p => alg1EarlierWinner (st.order p.1) (J p) i
      (0 < t →
        ∀ᵐ p ∂st'.μ,
          condProb st'.μ H_i (H_i p) {p' | J p' = some i} = t ∧
          condProb st'.μ H_i (H_i p) {p' | J p' = some i ∧ R_i p' < w} = Z p (r p) ∧
          (∫ p', ((if w ≤ R'_i p' then (1 : ℝ) else 0) - (if w ≤ R_i p' then (1 : ℝ) else 0))
            ∂(ProbabilityTheory.cond st'.μ {p' | H_i p' = H_i p})) = σ * Z p (r p) ∧
          condProb st'.μ H_i (H_i p) {p' | K_i p' ≠ none} = x p ∧
          condProb st'.μ H_i (H_i p) {p' | K_i p' = none} = 1 - x p ∧
          (0 < x p → K_i p ≠ none →
            v' p = 1 - (y p * r p - Z p (r p)) / x p) ∧
          (K_i p = none →
            v' p = 1 - ((1 - y p) * r p + (1 - σ) * Z p (r p)) / (1 - x p))) ∧
      (t = 0 →
        ∀ᵐ p ∂st'.μ, v' p = v p))

end UL
