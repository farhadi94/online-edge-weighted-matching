import Mathlib
import UL.Def.def_4_1
import UL.Def.alg_1
set_option autoImplicit false

namespace UL

/-- Remark 4.3 (paper p.15). Exactly the paper's statement, as a Prop. -/
def S_rem_4_3 : Prop :=
  -- (1) The branch formulas (6) for vertex `i` involve only `x`, `t`, and `i`'s own control:
  -- in Algorithm 1 after any history, for any vertex `i` with `d i = t > 0` and level `w > 0`,
  -- conditional on a positive-probability record `h` (with order `π = h.order`), the two-branch
  -- probabilities (`x`, `1 - x`) and posterior conditional coverages (`v₁`, `v₀`) in (6) are
  -- given by formulas depending on `act` solely through `x = alg1PredMass act.d π i`, `t = act.d i`,
  -- and `i`'s own control `act.Z i π`, and hence agree across any two actions sharing `(t, x, Z i π)`.
  (∀ (n : ℕ) (history : List (Arrival n × SelectionAction n))
      (a : Arrival n) (i : Option (Fin n)) (w : ℝ), 0 < w →
      ∀ (h : VertexRecord n),
        let st := alg1Run n history
        0 < st.μ {ω | st.record ω i = h} →
        let π := h.order
        let v := condProb st.μ (fun ω => st.record ω i) h {ω | w ≤ st.value ω i}
        let r := 1 - v
        let σ : ℝ := if w ≤ vertexWeight a i then 1 else 0
        (∀ (act : SelectionAction n), 0 < act.d i →
          let t := act.d i
          let x := alg1PredMass act.d π i
          let y := x + t
          let Z := act.Z i π
          let v₁ := 1 - (y * r - Z r) / x
          let v₀ := 1 - ((1 - y) * r + (1 - σ) * Z r) / (1 - x)
          let st' := alg1Step st a act
          letI := st'.instMeasurableSpace
          let P_h := ProbabilityTheory.cond st'.μ {p | st.record p.1 i = h}
          let K_i : st'.Ω → Option (Option (Fin n)) := fun p =>
            alg1EarlierWinner (st.order p.1) (alg1Winner st act p.1 p.2.1 p.2.2) i
          (P_h {p | K_i p ≠ none}).toReal = x ∧
          (P_h {p | K_i p = none}).toReal = 1 - x ∧
          (0 < x → ∀ᵐ p ∂P_h, K_i p ≠ none → st'.condCoverage i w p = v₁) ∧
          (∀ᵐ p ∂P_h, K_i p = none → st'.condCoverage i w p = v₀) ∧
          MeasureTheory.Measure.map (st'.condCoverage i w) P_h =
            ENNReal.ofReal x • MeasureTheory.Measure.dirac v₁ +
              ENNReal.ofReal (1 - x) • MeasureTheory.Measure.dirac v₀) ∧
        (∀ (act₁ act₂ : SelectionAction n),
          0 < act₁.d i →
          act₁.d i = act₂.d i →
          alg1PredMass act₁.d π i = alg1PredMass act₂.d π i →
          act₁.Z i π = act₂.Z i π →
          let st₁' := alg1Step st a act₁
          let st₂' := alg1Step st a act₂
          letI := st₁'.instMeasurableSpace
          letI := st₂'.instMeasurableSpace
          let P_h₁ := ProbabilityTheory.cond st₁'.μ {p | st.record p.1 i = h}
          let P_h₂ := ProbabilityTheory.cond st₂'.μ {p | st.record p.1 i = h}
          let K₁ : st₁'.Ω → Option (Option (Fin n)) := fun p =>
            alg1EarlierWinner (st.order p.1) (alg1Winner st act₁ p.1 p.2.1 p.2.2) i
          let K₂ : st₂'.Ω → Option (Option (Fin n)) := fun p =>
            alg1EarlierWinner (st.order p.1) (alg1Winner st act₂ p.1 p.2.1 p.2.2) i
          (P_h₁ {p | K₁ p ≠ none}).toReal = (P_h₂ {p | K₂ p ≠ none}).toReal ∧
          (P_h₁ {p | K₁ p = none}).toReal = (P_h₂ {p | K₂ p = none}).toReal ∧
          MeasureTheory.Measure.map (st₁'.condCoverage i w) P_h₁ =
            MeasureTheory.Measure.map (st₂'.condCoverage i w) P_h₂)) ∧
  -- (2) In particular, the controls of different vertices can be chosen independently of each other:
  -- for any `d ∈ Δ` and any family of vertex-wise requirements `P i` satisfied independently for
  -- each active vertex `i` (`0 < d i`) by some valid control `Z_i`, there exists a single valid
  -- action `act : SelectionAction n` with `act.d = d` satisfying `P i (act.Z i)` for all active
  -- vertices simultaneously (and hence realizing (6) with `act.Z i` for each active vertex via (1)).
  (∀ (n : ℕ) (d : Option (Fin n) → ℝ), d ∈ stdSimplex ℝ (Option (Fin n)) →
    ∀ (P : Option (Fin n) → (PermanentOrder (Option (Fin n)) → ℝ → ℝ) → Prop),
      (∀ i : Option (Fin n), 0 < d i →
        ∃ Z_i : PermanentOrder (Option (Fin n)) → ℝ → ℝ,
          (∀ π : PermanentOrder (Option (Fin n)), IsControl (d i) (alg1PredMass d π i) (Z_i π)) ∧
          P i Z_i) →
      ∃ act : SelectionAction n,
        act.d = d ∧ (∀ i : Option (Fin n), 0 < d i → P i (act.Z i)))

end UL
