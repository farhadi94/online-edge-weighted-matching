import Mathlib
import UL.Def.def_5_2
import UL.Def.def_5_4
import UL.Def.def_5_7
set_option autoImplicit false

namespace UL

/-- Claim B.2.1 (paper p.37). Exactly the paper's statement, as a Prop. -/
def S_clm_b2_score_reduction : Prop :=
  ∀ (T : CostTable), T.Valid →
    -- (1) At an unmarked level (`σ = 0`), `q' = q`, `X' = X`, `a' = a`, `G_B = F_B`,
    -- and `J(v) = F_B(v) - a * v` is convex and nonnegative on `[0, 1]`.
    (∀ q ∈ Set.Icc (0 : ℝ) exposureCap,
      (∀ t X : ℝ,
        exposureUpdate q t 0 = q ∧
        indepCoverageUpdate X t 0 = X ∧
        T.evalBaseline (exposureUpdate q t 0) = T.evalBaseline q ∧
        ∀ (τ : Fin 4) (e : Fin 2) (v : ℝ),
          T.eval τ e (exposureUpdate q t 0) v = T.eval τ e q v) ∧
      (∀ (τ : Fin 4) (e : Fin 2),
        let J : ℝ → ℝ := fun v => T.eval τ e q v - T.evalBaseline q * v
        ConvexOn ℝ (Set.Icc (0 : ℝ) 1) J ∧
        ∀ v ∈ Set.Icc (0 : ℝ) 1, 0 ≤ J v)) ∧
    -- (2) Pointwise posterior mean preservation (`P_0 id v = v`), Jensen's inequality
    -- (`P_0 J(v) - J(v) ≥ 0`), and score reduction identity at `σ = 0`, `A = B`, `b = κ * t`,
    -- `s = 1 - κ * t` for `t > 0`.
    (∀ (x t : ℝ), 0 ≤ x → 0 < t → x + t ≤ 1 →
      ∀ (Z : ℝ → ℝ) (v : ℝ), v ∈ Set.Icc (0 : ℝ) 1 →
        t * (1 - v) ≤ Z (1 - v) → Z (1 - v) ≤ min t ((x + t) * (1 - v)) →
        branchCoverage0 x t Z 0 v ∈ Set.Icc (0 : ℝ) 1 ∧
        (0 < x → branchCoverage1 x t Z v ∈ Set.Icc (0 : ℝ) 1) ∧
        posteriorOp x t Z 0 id v = v ∧
        (∀ f : ℝ → ℝ, ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f →
          0 ≤ posteriorOp x t Z 0 f v - f v) ∧
        (∀ q ∈ Set.Icc (0 : ℝ) exposureCap, ∀ (τ : Fin 4) (e : Fin 2),
          let J : ℝ → ℝ := fun u => T.eval τ e q u - T.evalBaseline q * u
          (posteriorOp x t Z 0 J v - J v =
            posteriorOp x t Z 0 (fun u => T.eval τ e q u) v - T.eval τ e q v) ∧
          0 ≤ posteriorOp x t Z 0 J v - J v ∧
          ∀ (γ κ X : ℝ),
            localScoreWithGamma γ T τ e e x t Z q X (κ * t) (1 - κ * t) 0 v / t =
              κ * J v - (1 - κ * t) * ((posteriorOp x t Z 0 J v - J v) / t) +
                κ * T.evalBaseline q * (v - X))) ∧
    -- (3) Conditional and total expectation lower bounds (eq. (34)) in `def_5_4` / `def_5_7`
    -- when `𝔼[v | π] ≥ X`, and reduction of the unmarked continuation mesh test (E3).
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
      (γ κ : ℝ), 0 ≤ κ →
      ∀ (i : V) (d : V → ℝ), d ∈ stdSimplex ℝ V → 0 < d i →
      ∀ (Z : PermanentOrder V → ℝ → ℝ),
        (∀ π : PermanentOrder V, IsControl (d i) (alg1PredMass d π i) (Z π)) →
        let t : ℝ := d i
        (∀ (q : ℝ), q ∈ Set.Icc (0 : ℝ) exposureCap → ∀ (X : ℝ)
          (ν : PermanentOrder (WithPhantom V) → MeasureTheory.Measure ℝ),
          (∀ πExt : PermanentOrder (WithPhantom V), MeasureTheory.IsProbabilityMeasure (ν πExt)) →
          (∀ πExt : PermanentOrder (WithPhantom V), ∀ᵐ v ∂(ν πExt), v ∈ Set.Icc (0 : ℝ) 1) →
          (∀ πExt : PermanentOrder (WithPhantom V), X ≤ ∫ v : ℝ, v ∂(ν πExt)) →
          let J_of : PermanentOrder V → Fin 2 → ℝ → ℝ :=
            fun π eB u => T.eval (π.keyClass i) eB q u - T.evalBaseline q * u
          let eq34 : PermanentOrder V → Fin 2 → ℝ → ℝ :=
            fun π eB v =>
              κ * J_of π eB v -
                (1 - κ * t) *
                  ((posteriorOp (alg1PredMass d π i) t (Z π) 0 (J_of π eB) v - J_of π eB v) / t)
          (∀ (B : WithPhantom V) (p : (V → ℝ) × ℝ),
            let π := permanentOrderOfKeys p.1
            let πExt := extendedPermanentOrder p.1 p.2
            let eB := rivalIndicatorWithPhantom π p.1 p.2 B i
            let x := alg1PredMass d π i
            (∀ᵐ v ∂(ν πExt), 0 ≤ posteriorOp x t (Z π) 0 (J_of π eB) v - J_of π eB v) ∧
            (0 ≤ ∫ v : ℝ, posteriorOp x t (Z π) 0 (J_of π eB) v - J_of π eB v ∂(ν πExt)) ∧
            (∫ v : ℝ, eq34 π eB v ∂(ν πExt)) ≤
              (∫ v : ℝ,
                localScoreWithGamma γ T (π.keyClass i) eB eB x t (Z π) q X
                  (κ * t) (1 - κ * t) 0 v
                ∂(ν πExt)) / t) ∧
          (∀ (B : WithPhantom V),
            (∫ p : (V → ℝ) × ℝ,
              (let π := permanentOrderOfKeys p.1
               let πExt := extendedPermanentOrder p.1 p.2
               let eB := rivalIndicatorWithPhantom π p.1 p.2 B i
               ∫ v : ℝ, eq34 π eB v ∂(ν πExt))
              ∂(keyMeasureWithPhantom V)) ≤
              lawExpectedLocalScoreWithGamma γ T i d Z q X ν (κ * t) (1 - κ * t) 0 B B / t) ∧
          (∀ B ∈ rivalsOf i,
            lawExpectedLocalScoreWithGamma γ T i d Z q X ν (κ * t) (1 - κ * t) 0 B B / t ≤
              lawTestValueWithGamma γ T i d Z q X ν (κ * t) (1 - κ * t) 0 B / t)) ∧
        ((∀ q ∈ Set.Icc (0 : ℝ) exposureCap,
            ∀ X ∈ Set.Icc (exposureLower q) (exposureUpper q),
            ∀ ν : PermanentOrder (WithPhantom V) → MeasureTheory.Measure ℝ,
              (∀ πExt : PermanentOrder (WithPhantom V), IsMeshLawFor q X (ν πExt)) →
              ∀ B ∈ rivalsOf i,
                0 ≤ ∫ p : (V → ℝ) × ℝ,
                  (let π := permanentOrderOfKeys p.1
                   let πExt := extendedPermanentOrder p.1 p.2
                   let eB := rivalIndicatorWithPhantom π p.1 p.2 B i
                   let J := fun u => T.eval (π.keyClass i) eB q u - T.evalBaseline q * u
                   ∫ v : ℝ,
                     κ * J v -
                       (1 - κ * t) *
                         ((posteriorOp (alg1PredMass d π i) t (Z π) 0 J v - J v) / t)
                     ∂(ν πExt))
                  ∂(keyMeasureWithPhantom V)) →
          meshTestPassesWithGamma γ T i d Z (κ * t) (1 - κ * t) 0))

end UL
