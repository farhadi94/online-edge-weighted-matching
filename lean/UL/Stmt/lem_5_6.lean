import Mathlib
import UL.Def.alg_1
import UL.Def.def_5_1_exposure
import UL.Def.def_5_2
import UL.Def.def_5_3
import UL.Def.def_5_4
set_option autoImplicit false

namespace UL

/-- Lemma 5.6 (paper p.17), as a Prop. The first conjunct is exactly the paper's statement
(`γ = 0.6`, constant future coefficient `s_i`). The second conjunct is the form in which the
paper's proof is reused in Appendix E (Claim E.2, p. 43): the target `γ` is arbitrary (Appendix E
uses `γ = 0.60001`) and the future coefficient `s_i(w) ∈ [0, 1 - p_i]` may vary with the level
`w > 0`; the term `s_i (Φ_i - Φ_i^new)` then becomes `∫_0^∞ s_i(w) (c_i(w) - c_i^new(w)) dw`.
The paper's proof (integrate the passing test at each level) gives both verbatim. -/
def S_lem_5_6 : Prop :=
  (∀ (T : CostTable), T.Valid →
  ∀ (n : ℕ) (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (act : SelectionAction n)
    (i : Option (Fin n)) (p_i s_i : ℝ),
    ValidBenchmarkCoeffs p_i s_i →
    ((0 < act.d i ∧
      ∀ w : ℝ, 0 < w →
        stateTestPasses T (alg1Run n history) (exposure history i w)
          (indepCoverage history i w) i w act.d (act.Z i) p_i s_i
          (relevanceBit a i w)) ∨
     (act.d i = 0 ∧ p_i = 0)) →
    let st := alg1Run n history
    let st' := alg1Step st a act
    letI := st'.instMeasurableSpace
    let gain_i : ℝ := ∫ p : st'.Ω, (st'.value p i - st.value p.1 i) ∂st'.μ
    let Phi_i : ℝ := potential T history i
    let Phi_i_new : ℝ := potential T (history ++ [(a, act)]) i
    0 ≤ gain_i + p_i * (Phi_i - targetGamma * vertexWeight a i) +
      s_i * (Phi_i - Phi_i_new)) ∧
  (∀ (T : CostTable), T.Valid →
  ∀ (γ : ℝ) (n : ℕ) (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (act : SelectionAction n)
    (i : Option (Fin n)) (p_i : ℝ) (s_i : ℝ → ℝ),
    MeasureTheory.AEStronglyMeasurable s_i
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) →
    (∀ w : ℝ, 0 < w → ValidBenchmarkCoeffs p_i (s_i w)) →
    ((0 < act.d i ∧
      ∀ w : ℝ, 0 < w →
        stateTestPassesWithGamma γ T (alg1Run n history) (exposure history i w)
          (indepCoverage history i w) i w act.d (act.Z i) p_i (s_i w)
          (relevanceBit a i w)) ∨
     (act.d i = 0 ∧ p_i = 0)) →
    let st := alg1Run n history
    let st' := alg1Step st a act
    letI := st'.instMeasurableSpace
    let gain_i : ℝ := ∫ p : st'.Ω, (st'.value p i - st.value p.1 i) ∂st'.μ
    let Phi_i : ℝ := potential T history i
    0 ≤ gain_i + p_i * (Phi_i - γ * vertexWeight a i) +
      ∫ w in Set.Ioi (0 : ℝ),
        s_i w * (potentialLevel T history i w - potentialLevel T (history ++ [(a, act)]) i w))

end UL
