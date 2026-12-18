import Mathlib
import UL.Def.def_4_1
import UL.Def.alg_1
import UL.Def.def_5_1_exposure
import UL.Def.def_5_2_rivals
import UL.Def.def_5_2
import UL.Def.def_5_4
import UL.Def.def_5_7
set_option autoImplicit false

namespace UL

namespace Clm54Mesh

/-- Weight placed on mesh point `meshPoint j` when replacing `v ∈ [0, 1]` by the
mean-preserving two-point lottery on its neighboring mesh points: on `[v_k, v_{k+1}]`,
this equals `(v_{k+1} - v) / (v_{k+1} - v_k)` at `j = k`, `(v - v_k) / (v_{k+1} - v_k)`
at `j = k + 1`, and `0` elsewhere. -/
noncomputable def meshLotteryWeight (j : ℕ) (v : ℝ) : ℝ :=
  max 0 (1 - |((meshN : ℝ) * v - (j : ℝ))|)

/-- Mesh-supported distribution obtained from a probability law `μ` on `[0, 1]` by replacing
each `v` with the mean-preserving lottery on its two neighboring mesh points. -/
noncomputable def meshLotteryMeasure (μ : MeasureTheory.Measure ℝ) : MeasureTheory.Measure ℝ :=
  ∑ j ∈ Finset.range (meshN + 1),
    ENNReal.ofReal (∫ v : ℝ, meshLotteryWeight j v ∂μ) • MeasureTheory.Measure.dirac (meshPoint j)

end Clm54Mesh

/-- Section 5.4 (paper p.18). Exactly the paper's statement, as a Prop. -/
def S_clm_5_4_mesh : Prop :=
  ∀ (T : CostTable), T.Valid →
    -- (1) On each mesh interval `[v_k, v_{k+1}]`, old table rows `F_A`, `Z(1 - v)`, and
    -- branch values `v_0, v_1` are affine in `v`, `P_σ G_B` is convex, `S_σ` is concave, and
    -- the mean-preserving two-point lottery on `{v_k, v_{k+1}}` preserves `F_A` and cannot
    -- increase `S_σ`.
    ((∀ (τ : Fin 4) (eA : Fin 2) (q : ℝ), q ∈ Set.Icc (0 : ℝ) exposureCap →
        ∀ k : ℕ, k < meshN →
          ∃ aF cF : ℝ, ∀ v ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)),
            T.eval τ eA q v = aF * v + cF) ∧
     (∀ (x t : ℝ), 0 ≤ x → 0 < t → x + t ≤ 1 →
        ∀ (Z : ℝ → ℝ), IsControl t x Z →
          ∀ (σ : ℝ), IsRelevanceBit σ →
            ∀ k : ℕ, k < meshN →
              (∃ aZ cZ : ℝ, ∀ v ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)),
                Z (1 - v) = aZ * v + cZ) ∧
              (∃ a0 c0 : ℝ, ∀ v ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)),
                branchCoverage0 x t Z σ v = a0 * v + c0) ∧
              (0 < x → ∃ a1 c1 : ℝ, ∀ v ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)),
                branchCoverage1 x t Z v = a1 * v + c1) ∧
              (∀ (τ : Fin 4) (eB : Fin 2) (q : ℝ), q ∈ Set.Icc (0 : ℝ) exposureCap →
                ConvexOn ℝ (Set.Icc (meshPoint k) (meshPoint (k + 1)))
                  (fun v => posteriorOp x t Z σ
                    (fun u => T.eval τ eB (exposureUpdate q t σ) u) v))) ∧
     (∀ (γ : ℝ) (τ : Fin 4) (eA eB : Fin 2) (q : ℝ), q ∈ Set.Icc (0 : ℝ) exposureCap →
        ∀ (x t : ℝ), 0 ≤ x → 0 < t → x + t ≤ 1 →
          ∀ (Z : ℝ → ℝ), IsControl t x Z →
            ∀ (X b s σ : ℝ), ValidBenchmarkCoeffs b s → IsRelevanceBit σ →
              ∀ k : ℕ, k < meshN →
                ConcaveOn ℝ (Set.Icc (meshPoint k) (meshPoint (k + 1)))
                  (fun v => localScoreWithGamma γ T τ eA eB x t Z q X b s σ v) ∧
                ∀ v ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)),
                  let w0 : ℝ := (meshPoint (k + 1) - v) / (meshPoint (k + 1) - meshPoint k)
                  let w1 : ℝ := (v - meshPoint k) / (meshPoint (k + 1) - meshPoint k)
                  0 ≤ w0 ∧ 0 ≤ w1 ∧ w0 + w1 = 1 ∧
                  w0 * meshPoint k + w1 * meshPoint (k + 1) = v ∧
                  w0 * T.eval τ eA q (meshPoint k) + w1 * T.eval τ eA q (meshPoint (k + 1)) =
                    T.eval τ eA q v ∧
                  w0 * localScoreWithGamma γ T τ eA eB x t Z q X b s σ (meshPoint k) +
                      w1 * localScoreWithGamma γ T τ eA eB x t Z q X b s σ (meshPoint (k + 1)) ≤
                    localScoreWithGamma γ T τ eA eB x t Z q X b s σ v)) ∧
    -- (2) Replacing `v` by the mean-preserving lottery on the neighboring mesh points
    -- preserves the mean and every old expected cost `𝔼[F_A(v)]`, and can only decrease `𝔼[S_σ]`.
    ((∀ (γ : ℝ) (τ : Fin 4) (eA eB : Fin 2) (q : ℝ), q ∈ Set.Icc (0 : ℝ) exposureCap →
        ∀ (x t : ℝ), 0 ≤ x → 0 < t → x + t ≤ 1 →
          ∀ (Z : ℝ → ℝ), IsControl t x Z →
            ∀ (X b s σ : ℝ), ValidBenchmarkCoeffs b s → IsRelevanceBit σ →
              ∀ (μ : MeasureTheory.Measure ℝ),
                MeasureTheory.IsProbabilityMeasure μ →
                (∀ᵐ v ∂μ, v ∈ Set.Icc (0 : ℝ) 1) →
                let μ_mesh : MeasureTheory.Measure ℝ := Clm54Mesh.meshLotteryMeasure μ
                IsMeshLaw μ_mesh ∧
                (∫ v : ℝ, v ∂μ_mesh) = (∫ v : ℝ, v ∂μ) ∧
                (∫ v : ℝ, T.eval τ eA q v ∂μ_mesh) = (∫ v : ℝ, T.eval τ eA q v ∂μ) ∧
                (∫ v : ℝ, localScoreWithGamma γ T τ eA eB x t Z q X b s σ v ∂μ_mesh) ≤
                  ∫ v : ℝ, localScoreWithGamma γ T τ eA eB x t Z q X b s σ v ∂μ) ∧
     (∀ {V : Type} [Fintype V] [DecidableEq V] (γ : ℝ) (i : V)
        (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ),
        d ∈ stdSimplex ℝ V →
        0 < d i →
        (∀ π : PermanentOrder V, IsControl (d i) (alg1PredMass d π i) (Z π)) →
        ∀ (q X b s σ : ℝ), q ∈ Set.Icc (0 : ℝ) exposureCap →
          ValidBenchmarkCoeffs b s → IsRelevanceBit σ →
          ∀ (ν : PermanentOrder (WithPhantom V) → MeasureTheory.Measure ℝ),
            (∀ πExt : PermanentOrder (WithPhantom V),
              MeasureTheory.IsProbabilityMeasure (ν πExt) ∧
              ∀ᵐ v ∂(ν πExt), v ∈ Set.Icc (0 : ℝ) 1) →
            let ν_mesh : PermanentOrder (WithPhantom V) → MeasureTheory.Measure ℝ :=
              fun πExt => Clm54Mesh.meshLotteryMeasure (ν πExt)
            (∀ πExt : PermanentOrder (WithPhantom V),
              IsMeshLaw (ν_mesh πExt) ∧
              (∫ v : ℝ, v ∂(ν_mesh πExt)) = (∫ v : ℝ, v ∂(ν πExt))) ∧
            (∀ A : WithPhantom V,
              lawRivalExpectedCost T q i ν_mesh A = lawRivalExpectedCost T q i ν A) ∧
            (∀ A B : WithPhantom V,
              lawExpectedLocalScoreWithGamma γ T i d Z q X ν_mesh b s σ A B ≤
                lawExpectedLocalScoreWithGamma γ T i d Z q X ν b s σ A B) ∧
            (∀ B : WithPhantom V,
              lawTestValueWithGamma γ T i d Z q X ν_mesh b s σ B ≤
                lawTestValueWithGamma γ T i d Z q X ν b s σ B) ∧
            (X ∈ Set.Icc (exposureLower q) (exposureUpper q) →
              (∀ πExt : PermanentOrder (WithPhantom V),
                (∫ v : ℝ, v ∂(ν πExt)) ∈ Set.Icc X (exposureUpper q)) →
              meshTestPassesWithGamma γ T i d Z b s σ →
              lawTestPassesWithGamma γ T i d Z q X ν b s σ))) ∧
    -- (3) By Lemma 5.1 and the concavity argument above, a mesh test implies the actual test
    -- at every level `w > 0`.
    (∀ (n : ℕ) (history : List (Arrival n × SelectionAction n))
        (i : Option (Fin n)) (w : ℝ), 0 < w →
      ∀ (d : Option (Fin n) → ℝ) (Z : PermanentOrder (Option (Fin n)) → ℝ → ℝ),
        d ∈ stdSimplex ℝ (Option (Fin n)) →
        0 < d i →
        (∀ π : PermanentOrder (Option (Fin n)), IsControl (d i) (alg1PredMass d π i) (Z π)) →
        ∀ (γ b s σ : ℝ),
          ValidBenchmarkCoeffs b s →
          IsRelevanceBit σ →
          meshTestPassesWithGamma γ T i d Z b s σ →
          stateTestPassesWithGamma γ T (alg1Run n history) (exposure history i w)
            (indepCoverage history i w) i w d Z b s σ)

end UL
