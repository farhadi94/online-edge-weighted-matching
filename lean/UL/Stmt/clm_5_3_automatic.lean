import Mathlib
import UL.Def.def_4_1
import UL.Def.def_4_1_order
import UL.Def.alg_1
import UL.Def.def_5_1_exposure
import UL.Def.def_5_2_rivals
import UL.Def.def_5_2
import UL.Def.def_5_4
import UL.Def.def_5_7
set_option autoImplicit false

namespace UL

open MeasureTheory

/-- Automatic tests (paper p.17). Exactly the paper's statement, as a Prop. -/
def S_clm_5_3_automatic : Prop :=
  ∀ (T : CostTable), T.Valid →
  ∀ (γ : ℝ),
    -- (1) Reduction to `s = 0` and `s = 1 - b` (Remark 5.5), and unmarked reduction to `s = 1 - b`,
    -- for actual tests at level `w > 0`.
    (∀ (n : ℕ) (st : SelectionState n) (q X : ℝ) (i : Option (Fin n)) (w : ℝ)
      (d : Option (Fin n) → ℝ) (Z : PermanentOrder (Option (Fin n)) → ℝ → ℝ)
      (b s σ : ℝ),
      ValidBenchmarkCoeffs b s →
      stateTestPassesWithGamma γ T st q X i w d Z b 0 σ →
      stateTestPassesWithGamma γ T st q X i w d Z b (1 - b) σ →
      stateTestPassesWithGamma γ T st q X i w d Z b s σ) ∧
    (∀ (n : ℕ) (history : List (Arrival n × SelectionAction n))
      (i : Option (Fin n)) (w : ℝ), 0 < w →
      ∀ (d : Option (Fin n) → ℝ) (Z : PermanentOrder (Option (Fin n)) → ℝ → ℝ)
        (b s : ℝ),
        ValidBenchmarkCoeffs b s →
        stateTestPassesWithGamma γ T (alg1Run n history) (exposure history i w)
          (indepCoverage history i w) i w d Z b (1 - b) 0 →
        stateTestPassesWithGamma γ T (alg1Run n history) (exposure history i w)
          (indepCoverage history i w) i w d Z b s 0) ∧
    -- (2) Unmarked terminal test `T_B(b, 0) = b * (max_A E[F_A(v)] - a * X) ≥ 0` at level `w > 0`.
    (∀ (n : ℕ) (history : List (Arrival n × SelectionAction n))
      (i : Option (Fin n)) (w : ℝ), 0 < w →
      ∀ (d : Option (Fin n) → ℝ) (Z : PermanentOrder (Option (Fin n)) → ℝ → ℝ)
        (b : ℝ),
        let st := alg1Run n history
        let q : ℝ := exposure history i w
        let X : ℝ := indepCoverage history i w
        (∀ B : OfflineWithPhantom n,
          stateTestValueWithGamma γ T st q X i w d Z b 0 0 B =
            b * ((rivalsOf i).sup'
              ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
              (fun A => rivalExpectedCost T st q i w A) -
              T.evalBaseline q * X)) ∧
        (0 ≤ b → stateTestPassesWithGamma γ T st q X i w d Z b 0 0)) ∧
    -- (3) Unmarked update identities and pointwise mean preservation / lower bound for `P_0`
    -- (including `x = 0`, where `Z(r) = t * r` and `v_0 = v`).
    (∀ (q t X : ℝ), (q ≤ exposureCap → exposureUpdate q t 0 = q) ∧ indepCoverageUpdate X t 0 = X) ∧
    (∀ (t x : ℝ), 0 < t → 0 ≤ x → x + t ≤ 1 →
      ∀ (Z : ℝ → ℝ), IsControl t x Z →
        (x = 0 → ∀ r ∈ Set.Icc (0 : ℝ) 1, Z r = t * r) ∧
        (∀ v ∈ Set.Icc (0 : ℝ) 1,
          (x = 0 → branchCoverage0 x t Z 0 v = v) ∧
          (0 < x → branchCoverage1 x t Z v ∈ Set.Icc (0 : ℝ) 1) ∧
          branchCoverage0 x t Z 0 v ∈ Set.Icc (0 : ℝ) 1 ∧
          posteriorOp x t Z 0 id v = v ∧
          (∀ (G : ℝ → ℝ) (aNew : ℝ), (∀ u ∈ Set.Icc (0 : ℝ) 1, aNew * u ≤ G u) →
            aNew * v ≤ posteriorOp x t Z 0 G v) ∧
          (∀ (τ : Fin 4) (eB : Fin 2) (qNew : ℝ), qNew ∈ Set.Icc (0 : ℝ) maxExposure →
            T.evalBaseline qNew * v ≤ posteriorOp x t Z 0 (T.eval τ eB qNew) v))) ∧
    -- (4) Unmarked continuation derivative `E[P_0 G_B(v)] - a' * X' ≥ 0` and monotonicity in `b`,
    -- and certification with old rival `A = B`, for actual tests at level `w > 0`.
    (∀ (n : ℕ) (history : List (Arrival n × SelectionAction n))
      (i : Option (Fin n)) (w : ℝ), 0 < w →
      ∀ (d : Option (Fin n) → ℝ), d ∈ stdSimplex ℝ (Option (Fin n)) → 0 < d i →
      ∀ (Z : PermanentOrder (Option (Fin n)) → ℝ → ℝ),
        (∀ π : PermanentOrder (Option (Fin n)), IsControl (d i) (alg1PredMass d π i) (Z π)) →
        let st := alg1Run n history
        letI := st.instMeasurableSpace
        let q : ℝ := exposure history i w
        let X : ℝ := indepCoverage history i w
        let qNew : ℝ := exposureUpdate q (d i) 0
        let XNew : ℝ := indepCoverageUpdate X (d i) 0
        qNew = q ∧ XNew = X ∧
        (∀ B : OfflineWithPhantom n,
          (∀ b : ℝ,
            HasDerivAt
              (fun bVal => stateTestValueWithGamma γ T st q X i w d Z bVal (1 - bVal) 0 B)
              (statePosteriorExpectedCost T st q i w d Z 0 B - T.evalBaseline qNew * XNew) b ∧
            deriv
              (fun bVal => stateTestValueWithGamma γ T st q X i w d Z bVal (1 - bVal) 0 B) b =
              statePosteriorExpectedCost T st q i w d Z 0 B - T.evalBaseline qNew * XNew) ∧
          T.evalBaseline qNew * (∫ ω : st.Ω, st.condCoverage i w ω ∂st.μ) ≤
            statePosteriorExpectedCost T st q i w d Z 0 B ∧
          T.evalBaseline qNew * XNew ≤
            T.evalBaseline qNew * (∫ ω : st.Ω, st.condCoverage i w ω ∂st.μ) ∧
          0 ≤ statePosteriorExpectedCost T st q i w d Z 0 B - T.evalBaseline qNew * XNew ∧
          Monotone (fun b => stateTestValueWithGamma γ T st q X i w d Z b (1 - b) 0 B)) ∧
        (∀ b0 b1 : ℝ, b0 ≤ b1 →
          stateTestPassesWithGamma γ T st q X i w d Z b0 (1 - b0) 0 →
          stateTestPassesWithGamma γ T st q X i w d Z b1 (1 - b1) 0) ∧
        (∀ (b s : ℝ), 0 ≤ b + s →
          (∀ B ∈ rivalsOf i,
            stateExpectedLocalScoreWithGamma γ T st q X i w d Z b s 0 B B ≤
              stateTestValueWithGamma γ T st q X i w d Z b s 0 B) ∧
          ((∀ B ∈ rivalsOf i, 0 ≤ stateExpectedLocalScoreWithGamma γ T st q X i w d Z b s 0 B B) →
            stateTestPassesWithGamma γ T st q X i w d Z b s 0))) ∧
    -- (5) Law and mesh test versions (Definition 5.4 and Definition 5.7): reduction to `s = 0` and
    -- `s = 1 - b`, automatic unmarked terminal test, unmarked continuation derivative and
    -- monotonicity in `b`, and certification with old rival `A = B`.
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
      (i : V) (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ),
      (∀ (q X : ℝ) (ν : PermanentOrder (WithPhantom V) → Measure ℝ) (b s σ : ℝ),
        ValidBenchmarkCoeffs b s →
        lawTestPassesWithGamma γ T i d Z q X ν b 0 σ →
        lawTestPassesWithGamma γ T i d Z q X ν b (1 - b) σ →
        lawTestPassesWithGamma γ T i d Z q X ν b s σ) ∧
      (∀ (b s σ : ℝ),
        ValidBenchmarkCoeffs b s →
        meshTestPassesWithGamma γ T i d Z b 0 σ →
        meshTestPassesWithGamma γ T i d Z b (1 - b) σ →
        meshTestPassesWithGamma γ T i d Z b s σ) ∧
      (∀ (b s : ℝ),
        ValidBenchmarkCoeffs b s →
        meshTestPassesWithGamma γ T i d Z b (1 - b) 0 →
        meshTestPassesWithGamma γ T i d Z b s 0) ∧
      (∀ q ∈ Set.Icc (0 : ℝ) exposureCap,
        ∀ (X : ℝ) (ν : PermanentOrder (WithPhantom V) → Measure ℝ),
          (∀ πExt : PermanentOrder (WithPhantom V),
            IsProbabilityMeasure (ν πExt) ∧
            (∀ᵐ v ∂(ν πExt), v ∈ Set.Icc (0 : ℝ) 1) ∧
            X ≤ ∫ v : ℝ, v ∂(ν πExt)) →
          ∀ b : ℝ,
            (∀ B : WithPhantom V,
              lawTestValueWithGamma γ T i d Z q X ν b 0 0 B =
                b * ((rivalsOf i).sup'
                  ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
                  (fun A => lawRivalExpectedCost T q i ν A) -
                  T.evalBaseline q * X)) ∧
            (0 ≤ b → lawTestPassesWithGamma γ T i d Z q X ν b 0 0)) ∧
      (∀ b : ℝ, 0 ≤ b → meshTestPassesWithGamma γ T i d Z b 0 0) ∧
      (d ∈ stdSimplex ℝ V → 0 < d i →
        (∀ π : PermanentOrder V, IsControl (d i) (alg1PredMass d π i) (Z π)) →
        (∀ q ∈ Set.Icc (0 : ℝ) exposureCap,
          ∀ (X : ℝ) (ν : PermanentOrder (WithPhantom V) → Measure ℝ),
            (∀ πExt : PermanentOrder (WithPhantom V),
              IsProbabilityMeasure (ν πExt) ∧
              (∀ᵐ v ∂(ν πExt), v ∈ Set.Icc (0 : ℝ) 1) ∧
              X ≤ ∫ v : ℝ, v ∂(ν πExt)) →
            let qNew : ℝ := exposureUpdate q (d i) 0
            let XNew : ℝ := indepCoverageUpdate X (d i) 0
            qNew = q ∧ XNew = X ∧
            (∀ B : WithPhantom V,
              (∀ b : ℝ,
                HasDerivAt
                  (fun bVal => lawTestValueWithGamma γ T i d Z q X ν bVal (1 - bVal) 0 B)
                  (lawPosteriorExpectedCost T q i d Z ν 0 B - T.evalBaseline qNew * XNew) b ∧
                deriv
                  (fun bVal => lawTestValueWithGamma γ T i d Z q X ν bVal (1 - bVal) 0 B) b =
                  lawPosteriorExpectedCost T q i d Z ν 0 B - T.evalBaseline qNew * XNew) ∧
              0 ≤ lawPosteriorExpectedCost T q i d Z ν 0 B - T.evalBaseline qNew * XNew ∧
              Monotone (fun b => lawTestValueWithGamma γ T i d Z q X ν b (1 - b) 0 B)) ∧
            (∀ b0 b1 : ℝ, b0 ≤ b1 →
              lawTestPassesWithGamma γ T i d Z q X ν b0 (1 - b0) 0 →
              lawTestPassesWithGamma γ T i d Z q X ν b1 (1 - b1) 0)) ∧
        (∀ b0 b1 : ℝ, b0 ≤ b1 →
          meshTestPassesWithGamma γ T i d Z b0 (1 - b0) 0 →
          meshTestPassesWithGamma γ T i d Z b1 (1 - b1) 0) ∧
        (∀ (b s : ℝ), 0 ≤ b + s →
          (∀ q ∈ Set.Icc (0 : ℝ) exposureCap,
            ∀ (X : ℝ) (ν : PermanentOrder (WithPhantom V) → Measure ℝ),
              (∀ πExt : PermanentOrder (WithPhantom V),
                IsProbabilityMeasure (ν πExt) ∧
                (∀ᵐ v ∂(ν πExt), v ∈ Set.Icc (0 : ℝ) 1)) →
              (∀ B ∈ rivalsOf i,
                lawExpectedLocalScoreWithGamma γ T i d Z q X ν b s 0 B B ≤
                  lawTestValueWithGamma γ T i d Z q X ν b s 0 B) ∧
              ((∀ B ∈ rivalsOf i, 0 ≤ lawExpectedLocalScoreWithGamma γ T i d Z q X ν b s 0 B B) →
                lawTestPassesWithGamma γ T i d Z q X ν b s 0)) ∧
          ((∀ q ∈ Set.Icc (0 : ℝ) exposureCap,
            ∀ X ∈ Set.Icc (exposureLower q) (exposureUpper q),
            ∀ ν : PermanentOrder (WithPhantom V) → Measure ℝ,
              (∀ πExt : PermanentOrder (WithPhantom V), IsMeshLawFor q X (ν πExt)) →
              ∀ B ∈ rivalsOf i, 0 ≤ lawExpectedLocalScoreWithGamma γ T i d Z q X ν b s 0 B B) →
            meshTestPassesWithGamma γ T i d Z b s 0))))

end UL
