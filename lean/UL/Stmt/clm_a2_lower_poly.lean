import Mathlib
import UL.Def.def_4_1
import UL.Def.def_5_2
import UL.Def.def_5_4
set_option autoImplicit false

namespace UL

namespace ClmA2LowerPoly

/-- Unnormalized Bernstein basis factor `ψ_{m,k}(λ) = λ^k (1 - λ)^{m - k}`
(Appendix A.2, p. 35). -/
noncomputable def psi (m k : ℕ) (lam : ℝ) : ℝ :=
  lam ^ k * (1 - lam) ^ (m - k)

/-- An exposure edge `q : Fin 2 → ℝ` along a selection-probability segment `t : Fin 2 → ℝ`:
both endpoint values `q 0, q 1` lie in a single exposure-knot interval `[κ_m, κ_{m+1}]`,
both updated values `q'_j = min(Q, q_j + t_j)` lie in a single exposure-knot interval
`[κ_{mNew}, κ_{mNew+1}]`, and `q_j + t_j` stays on a single side of the cap `Q`
(including the saturated edge/strip where `q'_j = Q`). -/
def IsExposureEdge (t q : Fin 2 → ℝ) : Prop :=
  (∃ m : Fin 11, ∀ j : Fin 2, q j ∈ Set.Icc (exposureKnot m.castSucc) (exposureKnot m.succ)) ∧
  (∃ mNew : Fin 11, ∀ j : Fin 2,
    exposureUpdate (q j) (t j) 1 ∈ Set.Icc (exposureKnot mNew.castSucc) (exposureKnot mNew.succ)) ∧
  ((∀ j : Fin 2, q j + t j ≤ maxExposure) ∨ (∀ j : Fin 2, maxExposure ≤ q j + t j))

/-- A pair of exposure edges `q₀, q₁ : Fin 2 → ℝ` bounding a single exposure strip along a
segment `t : Fin 2 → ℝ`: all four corners share one old knot interval, all four updated
corners share one new knot interval, and all four sums `q_e(j) + t_j` lie on the same side
of `Q`. -/
def IsExposureStrip (t q₀ q₁ : Fin 2 → ℝ) : Prop :=
  (∃ m : Fin 11,
    (∀ j : Fin 2, q₀ j ∈ Set.Icc (exposureKnot m.castSucc) (exposureKnot m.succ)) ∧
    (∀ j : Fin 2, q₁ j ∈ Set.Icc (exposureKnot m.castSucc) (exposureKnot m.succ))) ∧
  (∃ mNew : Fin 11,
    (∀ j : Fin 2,
      exposureUpdate (q₀ j) (t j) 1 ∈ Set.Icc (exposureKnot mNew.castSucc) (exposureKnot mNew.succ)) ∧
    (∀ j : Fin 2,
      exposureUpdate (q₁ j) (t j) 1 ∈ Set.Icc (exposureKnot mNew.castSucc) (exposureKnot mNew.succ))) ∧
  (((∀ j : Fin 2, q₀ j + t j ≤ maxExposure) ∧ (∀ j : Fin 2, q₁ j + t j ≤ maxExposure)) ∨
   ((∀ j : Fin 2, maxExposure ≤ q₀ j + t j) ∧ (∀ j : Fin 2, maxExposure ≤ q₁ j + t j)))

/-- A probability distribution `w` supported on a finite set of rivals `rivals`. -/
def IsRivalDist {Rival : Type*} (rivals : Finset Rival) (w : Rival → ℝ) : Prop :=
  (∀ R ∈ rivals, 0 ≤ w R) ∧ (∑ R ∈ rivals, w R = 1)

/-- The summand `Y_{ijr}(v) = Z_i(1 - v) + 𝔼_{A_i}[F_{A_i, j}(v)] - s_r P_i G_{B, j}(v)`
from eq. (30) (Appendix A.2, p. 34), where `Z_i = smoothedControl (t i) (x i) η`,
`P_i = posteriorOp (x i) (t i) Z_i 1`, `s_r = 1 - b r`, and `qNew_j = exposureUpdate (q j) (t j) 1`. -/
noncomputable def Y_ijr (T : CostTable) (η : ℝ) (τ : Fin 4) (eB : Fin 2)
    {Rival : Type*} (rivals : Finset Rival) (eA : Rival → Fin 2) (wA : Fin 2 → Rival → ℝ)
    (t x b q : Fin 2 → ℝ) (i j r : Fin 2) (v : ℝ) : ℝ :=
  let Z_i : ℝ → ℝ := smoothedControl (t i) (x i) η
  let qNew_j : ℝ := exposureUpdate (q j) (t j) 1
  let s_r : ℝ := 1 - b r
  Z_i (1 - v) +
    (∑ R ∈ rivals, wA i R * T.eval τ (eA R) (q j) v) -
    s_r * posteriorOp (x i) (t i) Z_i 1 (fun u => T.eval τ eB qNew_j u) v

/-- The summand `A_{ijr}(X) = -γ b_r - a_j X + s_r a'_j (t_i + (1 - t_i) X) - f t_i (1 - X)`
from eq. (30) (Appendix A.2, p. 34), where `s_r = 1 - b r`, `a_j = T.evalBaseline (q j)`,
and `aNew_j = T.evalBaseline (exposureUpdate (q j) (t j) 1)`. -/
noncomputable def A_ijr (γ f : ℝ) (T : CostTable) (t b q : Fin 2 → ℝ)
    (i j r : Fin 2) (X : ℝ) : ℝ :=
  let s_r : ℝ := 1 - b r
  let a_j : ℝ := T.evalBaseline (q j)
  let aNew_j : ℝ := T.evalBaseline (exposureUpdate (q j) (t j) 1)
  (-γ) * b r - a_j * X + s_r * aNew_j * (t i + (1 - t i) * X) - f * t i * (1 - X)

/-- The grouped sum `Y_k(v) = ∑_{i+j+r=k} Y_{ijr}(v)` for `k ∈ {0, 1, 2, 3}` (eq. (30), pp. 34–35). -/
noncomputable def Y_k (T : CostTable) (η : ℝ) (τ : Fin 4) (eB : Fin 2)
    {Rival : Type*} (rivals : Finset Rival) (eA : Rival → Fin 2) (wA : Fin 2 → Rival → ℝ)
    (t x b q : Fin 2 → ℝ) (k : Fin 4) (v : ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2,
    if (i : ℕ) + (j : ℕ) + (r : ℕ) = (k : ℕ) then
      Y_ijr T η τ eB rivals eA wA t x b q i j r v
    else 0

/-- The grouped sum `A_k(X) = ∑_{i+j+r=k} A_{ijr}(X)` for `k ∈ {0, 1, 2, 3}` (eq. (30), pp. 34–35). -/
noncomputable def A_k (γ f : ℝ) (T : CostTable) (t b q : Fin 2 → ℝ)
    (k : Fin 4) (X : ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2,
    if (i : ℕ) + (j : ℕ) + (r : ℕ) = (k : ℕ) then
      A_ijr γ f T t b q i j r X
    else 0

/-- Expected value `𝔼[Y_k(v)]` over i.i.d. `Uniform([0, 1])` keys extended by an independent
phantom key (`keyMeasureWithPhantom V`) and conditional coverage laws `v ~ ν πExt`. -/
noncomputable def expY_k {V : Type*} [Fintype V] [DecidableEq V]
    (T : CostTable) (η : ℝ) (i_self : V) (d : Fin 2 → V → ℝ)
    (B : WithPhantom V) (wA : Fin 2 → WithPhantom V → ℝ)
    (t b q : Fin 2 → ℝ) (ν : PermanentOrder (WithPhantom V) → MeasureTheory.Measure ℝ)
    (k : Fin 4) : ℝ :=
  ∫ p : (V → ℝ) × ℝ,
    (let π := permanentOrderOfKeys p.1
     let πExt := extendedPermanentOrder p.1 p.2
     let x : Fin 2 → ℝ := fun i => alg1PredMass (d i) π i_self
     let eB : Fin 2 := rivalIndicatorWithPhantom π p.1 p.2 B i_self
     let eA : WithPhantom V → Fin 2 := fun R => rivalIndicatorWithPhantom π p.1 p.2 R i_self
     ∫ v : ℝ, Y_k T η (π.keyClass i_self) eB (rivalsOf i_self) eA wA t x b q k v ∂(ν πExt))
    ∂(keyMeasureWithPhantom V)

end ClmA2LowerPoly

/-- Claim A.2.2 (paper p.34). Exactly the paper's statement, as a Prop. -/
def S_clm_a2_lower_poly : Prop :=
  ∀ (T : CostTable), T.Valid →
  ∀ (γ f η : ℝ), 0 ≤ f → 0 ≤ η →
  ∀ (t : Fin 2 → ℝ), (∀ i, 0 ≤ t i) → t 0 ≤ t 1 → t 1 ≤ 1 →
  ∀ (b : Fin 2 → ℝ), (∀ i, b i ∈ Set.Icc (0 : ℝ) 1) →
  ∀ (X : ℝ) (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 →
    let t_lam : ℝ := (1 - lam) * t 0 + lam * t 1
    let b_lam : ℝ := (1 - lam) * b 0 + lam * b 1
    let s_lam : ℝ := 1 - b_lam
    -- (1) Pointwise lower bound at fixed order, class, predecessor mass, and coverage `v ∈ [0, 1]`
    (∀ (q : Fin 2 → ℝ), ClmA2LowerPoly.IsExposureEdge t q →
      ∀ (τ : Fin 4) (eB : Fin 2) (x : Fin 2 → ℝ),
        (∀ i, 0 ≤ x i ∧ x i + t i ≤ 1) →
        ∀ {Rival : Type*} (rivals : Finset Rival), rivals.Nonempty →
          ∀ (eA : Rival → Fin 2) (wA : Fin 2 → Rival → ℝ),
            (∀ i, ClmA2LowerPoly.IsRivalDist rivals (wA i)) →
            ∀ v ∈ Set.Icc (0 : ℝ) 1,
              let x_lam : ℝ := (1 - lam) * x 0 + lam * x 1
              let q_lam : ℝ := (1 - lam) * q 0 + lam * q 1
              let wA_lam : Rival → ℝ := fun R => (1 - lam) * wA 0 R + lam * wA 1 R
              (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
                (ClmA2LowerPoly.Y_k T η τ eB rivals eA wA t x b q k v +
                 ClmA2LowerPoly.A_k γ f T t b q k X)) ≤
              (∑ R ∈ rivals, wA_lam R *
                localScoreWithGamma γ T τ (eA R) eB x_lam t_lam
                  (smoothedControl t_lam x_lam η) q_lam X b_lam s_lam 1 v) -
                f * t_lam * (1 - X)) ∧
    -- (2) Expected (law-level) lower bound on `lawTestValueWithGamma` minus allowance
    (∀ (q : Fin 2 → ℝ), ClmA2LowerPoly.IsExposureEdge t q →
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (i_self : V)
        (d : Fin 2 → V → ℝ),
        (∀ i, d i ∈ stdSimplex ℝ V) →
        (∀ i, d i i_self = t i) →
        ∀ (B : WithPhantom V), B ∈ rivalsOf i_self →
        ∀ (wA : Fin 2 → WithPhantom V → ℝ),
          (∀ i, ClmA2LowerPoly.IsRivalDist (rivalsOf i_self) (wA i)) →
          ∀ (ν : PermanentOrder (WithPhantom V) → MeasureTheory.Measure ℝ),
            (∀ πExt, MeasureTheory.IsProbabilityMeasure (ν πExt)) →
            (∀ πExt, ∀ᵐ v ∂(ν πExt), v ∈ Set.Icc (0 : ℝ) 1) →
            let d_lam : V → ℝ := fun u => (1 - lam) * d 0 u + lam * d 1 u
            let q_lam : ℝ := (1 - lam) * q 0 + lam * q 1
            let Z_lam : PermanentOrder V → ℝ → ℝ :=
              fun π => smoothedControl t_lam (alg1PredMass d_lam π i_self) η
            (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
              (ClmA2LowerPoly.expY_k T η i_self d B wA t b q ν k +
               ClmA2LowerPoly.A_k γ f T t b q k X)) ≤
            lawTestValueWithGamma γ T i_self d_lam Z_lam q_lam X ν b_lam s_lam 1 B -
              f * t_lam * (1 - X)) ∧
    -- (3) Affineness across exposure edges of a strip at fixed `λ`
    (∀ (q₀ q₁ : Fin 2 → ℝ), ClmA2LowerPoly.IsExposureStrip t q₀ q₁ →
      ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
        let q_xi : Fin 2 → ℝ := fun j => (1 - ξ) * q₀ j + ξ * q₁ j
        ClmA2LowerPoly.IsExposureEdge t q_xi ∧
        (∀ (τ : Fin 4) (eB : Fin 2) (x : Fin 2 → ℝ)
          {Rival : Type*} (rivals : Finset Rival) (eA : Rival → Fin 2) (wA : Fin 2 → Rival → ℝ)
          (v : ℝ),
          (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
            (ClmA2LowerPoly.Y_k T η τ eB rivals eA wA t x b q_xi k v +
             ClmA2LowerPoly.A_k γ f T t b q_xi k X)) =
          (1 - ξ) * (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
            (ClmA2LowerPoly.Y_k T η τ eB rivals eA wA t x b q₀ k v +
             ClmA2LowerPoly.A_k γ f T t b q₀ k X)) +
          ξ * (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
            (ClmA2LowerPoly.Y_k T η τ eB rivals eA wA t x b q₁ k v +
             ClmA2LowerPoly.A_k γ f T t b q₁ k X))) ∧
        (∀ {V : Type*} [Fintype V] [DecidableEq V] (i_self : V)
          (d : Fin 2 → V → ℝ) (B : WithPhantom V) (wA : Fin 2 → WithPhantom V → ℝ)
          (ν : PermanentOrder (WithPhantom V) → MeasureTheory.Measure ℝ),
          (∀ πExt, MeasureTheory.IsProbabilityMeasure (ν πExt)) →
          (∀ πExt, ∀ᵐ v ∂(ν πExt), v ∈ Set.Icc (0 : ℝ) 1) →
          (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
            (ClmA2LowerPoly.expY_k T η i_self d B wA t b q_xi ν k +
             ClmA2LowerPoly.A_k γ f T t b q_xi k X)) =
          (1 - ξ) * (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
            (ClmA2LowerPoly.expY_k T η i_self d B wA t b q₀ ν k +
             ClmA2LowerPoly.A_k γ f T t b q₀ k X)) +
          ξ * (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
            (ClmA2LowerPoly.expY_k T η i_self d B wA t b q₁ ν k +
             ClmA2LowerPoly.A_k γ f T t b q₁ k X))))

end UL
