import Mathlib
import UL.Def.def_4_1
import UL.Def.def_4_1_order
import UL.Def.alg_1
import UL.Def.def_5_1_exposure
import UL.Def.def_5_2
import UL.Def.def_5_2_rivals
import UL.Def.def_5_4
import UL.Def.def_5_7
set_option autoImplicit false

namespace UL

open MeasureTheory

namespace ClmA3BernsteinCell

/-- Unnormalized Bernstein basis polynomial `ψ_{m,k}(t) = t^k (1 - t)^(m - k)`
(Appendix A.2, p. 35). -/
def psi (m k : ℕ) (t : ℝ) : ℝ :=
  t ^ k * (1 - t) ^ (m - k)

/-- Segment endpoint selector: `0 ↦ a₀`, `1 ↦ a₁`. -/
def endpt {α : Type*} (a₀ a₁ : α) (i : Fin 2) : α :=
  if i = 0 then a₀ else a₁

/-- Linear interpolation `(1 - lam) * a₀ + lam * a₁` along the segment. -/
def segInterp (a₀ a₁ lam : ℝ) : ℝ :=
  (1 - lam) * a₀ + lam * a₁

/-- Bilinear interpolation on `[0, 1]²` from four corner values indexed by
segment corner `i : Fin 2` and exposure corner `r : Fin 2`. -/
def cellInterp (corner : Fin 2 → Fin 2 → ℝ) (lam xi : ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ r : Fin 2, psi 1 i.val lam * psi 1 r.val xi * corner i r

/-- Base permanent order on `V` extracted by restricting an extended permanent order
`πExt : PermanentOrder (WithPhantom V)` to `.base` vertices. -/
noncomputable def baseOrderOfExt {V : Type*} [Fintype V]
    (πExt : PermanentOrder (WithPhantom V)) : PermanentOrder V :=
  let f : V → Fin (Fintype.card (WithPhantom V)) := fun v => πExt.rank (.base v)
  let hInj : Function.Injective f := fun _ _ hab => by
    have := πExt.rank.injective hab
    cases this
    rfl
  letI : LinearOrder V := LinearOrder.lift' f hInj
  let iso : Fin (Fintype.card V) ≃o V := monoEquivOfFin V rfl
  { rank := iso.toEquiv.symm
    keyClass := fun v => πExt.keyClass (.base v)
    mono := by
      intro j i hji
      have hjile : j ≤ i := by
        simpa using iso.monotone hji.le
      have hlt : f j < f i := lt_of_le_of_ne hjile fun heq => by
        have hij : j = i := hInj heq
        subst hij
        exact lt_irrefl _ hji
      exact πExt.mono hlt }

/-- Probability of phantom-extended permanent order `πExt : PermanentOrder (WithPhantom V)`
under `keyMeasureWithPhantom V`. -/
noncomputable def extOrderProb {V : Type*} [Fintype V]
    (πExt : PermanentOrder (WithPhantom V)) : ℝ :=
  (keyMeasureWithPhantom V).real {p : (V → ℝ) × ℝ | extendedPermanentOrder p.1 p.2 = πExt}

/-- Rival bit `I_A = 1[A ≺ vtx] ∈ Fin 2` under extended permanent order `πExt`. -/
noncomputable def extRivalBit {V : Type*} [Fintype V] (vtx : V)
    (πExt : PermanentOrder (WithPhantom V)) (A : WithPhantom V) : Fin 2 :=
  open Classical in
  if πExt.precedes A (.base vtx) then 1 else 0

/-- Corner post-exposure `q'_{i, j} = min(Q, q_{i, j} + t_i)` (eq. (8) with `σ = 1`). -/
noncomputable def qPostCorner {V : Type*} (vtx : V) (d₀ d₁ : V → ℝ)
    (qCorner : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  exposureUpdate (qCorner i j) (endpt (d₀ vtx) (d₁ vtx) i) 1

/-- Triple term `Y_{i, sEnd, r}(v)` of eq. (30) at fixed exposure edge `j : Fin 2` and extended
order `πExt : PermanentOrder (WithPhantom V)`. Here `i` indexes `(Z_i, P_i, A_i)`, `sEnd` indexes
the table data along exposure edge `j`, and `r` indexes the price `s_r = 1 - b_r`. -/
noncomputable def polyTermY {V : Type*} [Fintype V] [DecidableEq V]
    (T : CostTable) (vtx : V) (η : ℝ) (d₀ d₁ : V → ℝ) (b₀ b₁ : ℝ)
    (qCorner : Fin 2 → Fin 2 → ℝ) (B : WithPhantom V)
    (wOld : Fin 2 → WithPhantom V → ℝ)
    (j : Fin 2) (πExt : PermanentOrder (WithPhantom V)) (i sEnd r : Fin 2) (v : ℝ) : ℝ :=
  let dᵢ := endpt d₀ d₁ i
  let tᵢ := dᵢ vtx
  let πBase := baseOrderOfExt πExt
  let xᵢ := alg1PredMass dᵢ πBase vtx
  let Zᵢ := smoothedControl tᵢ xᵢ η
  let qᵢ := qCorner sEnd j
  let qPostᵢ := qPostCorner vtx d₀ d₁ qCorner sEnd j
  let τ := πExt.keyClass (.base vtx)
  let oldExp := ∑ A ∈ rivalsOf vtx,
    wOld i A * T.eval τ (extRivalBit vtx πExt A) qᵢ v
  let postB := posteriorOp xᵢ tᵢ Zᵢ 1
    (fun u => T.eval τ (extRivalBit vtx πExt B) qPostᵢ u) v
  let sᵣ := 1 - endpt b₀ b₁ r
  Zᵢ (1 - v) + oldExp - sᵣ * postB

/-- Summed coefficient `Y_{k, j, πExt}(v)` of eq. (30) over `i + sEnd + r = k` at exposure edge `j`. -/
noncomputable def polyY {V : Type*} [Fintype V] [DecidableEq V]
    (T : CostTable) (vtx : V) (η : ℝ) (d₀ d₁ : V → ℝ) (b₀ b₁ : ℝ)
    (qCorner : Fin 2 → Fin 2 → ℝ) (B : WithPhantom V)
    (wOld : Fin 2 → WithPhantom V → ℝ)
    (k : Fin 4) (j : Fin 2) (πExt : PermanentOrder (WithPhantom V)) (v : ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ sEnd : Fin 2, ∑ r : Fin 2,
    if i.val + sEnd.val + r.val = k.val then
      polyTermY T vtx η d₀ d₁ b₀ b₁ qCorner B wOld j πExt i sEnd r v
    else 0

/-- Triple affine term `A_{i, sEnd, r}(X)` of eq. (30) at fixed exposure edge `j : Fin 2`,
with target ratio `γ` and allowance rate `f`. -/
noncomputable def polyTermA {V : Type*}
    (γ f : ℝ) (T : CostTable) (vtx : V) (d₀ d₁ : V → ℝ) (b₀ b₁ : ℝ)
    (qCorner : Fin 2 → Fin 2 → ℝ)
    (j : Fin 2) (i sEnd r : Fin 2) (X : ℝ) : ℝ :=
  let tᵢ := endpt (d₀ vtx) (d₁ vtx) i
  let bᵣ := endpt b₀ b₁ r
  let sᵣ := 1 - bᵣ
  let aᵢ := T.evalBaseline (qCorner sEnd j)
  let aPostᵢ := T.evalBaseline (qPostCorner vtx d₀ d₁ qCorner sEnd j)
  (-γ) * bᵣ - aᵢ * X + sᵣ * aPostᵢ * (tᵢ + (1 - tᵢ) * X) - f * tᵢ * (1 - X)

/-- Summed affine part `A_{k, j}(X)` of eq. (30) over `i + sEnd + r = k` at exposure edge `j`. -/
noncomputable def polyA {V : Type*}
    (γ f : ℝ) (T : CostTable) (vtx : V) (d₀ d₁ : V → ℝ) (b₀ b₁ : ℝ)
    (qCorner : Fin 2 → Fin 2 → ℝ)
    (k : Fin 4) (j : Fin 2) (X : ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ sEnd : Fin 2, ∑ r : Fin 2,
    if i.val + sEnd.val + r.val = k.val then
      polyTermA γ f T vtx d₀ d₁ b₀ b₁ qCorner j i sEnd r X
    else 0

/-- Lower convex envelope on `[0, 1]` of mesh values `Y : Fin (meshN + 1) → ℝ`
(Appendix A.3, p. 35). -/
noncomputable def lowerEnvOnMesh (Y : Fin (meshN + 1) → ℝ) (m : ℝ) : ℝ :=
  sSup { y : ℝ | ∃ h : ℝ → ℝ,
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) h ∧
    (∀ idx : Fin (meshN + 1), h (meshPoint idx.val) ≤ Y idx) ∧
    h m = y }

/-- The first split function `Γ₁(X) = ∑_π p_π g_π(max(X, v_*)) + A_k(X)` at `(k, j)`
(Appendix A.3, p. 35). -/
noncomputable def gamma1 {V : Type*} [Fintype V] [DecidableEq V]
    (γ f : ℝ) (T : CostTable) (vtx : V) (η : ℝ) (d₀ d₁ : V → ℝ) (b₀ b₁ : ℝ)
    (qCorner : Fin 2 → Fin 2 → ℝ) (B : WithPhantom V)
    (wOld : Fin 2 → WithPhantom V → ℝ)
    (jstar : Fin 4 → Fin 2 → PermanentOrder (WithPhantom V) → Fin (meshN + 1))
    (k : Fin 4) (j : Fin 2) (X : ℝ) : ℝ :=
  (∑ πExt : PermanentOrder (WithPhantom V),
    extOrderProb πExt *
      lowerEnvOnMesh
        (fun idx => polyY T vtx η d₀ d₁ b₀ b₁ qCorner B wOld k j πExt (meshPoint idx.val))
        (max X (meshPoint (jstar k j πExt).val))) +
    polyA γ f T vtx d₀ d₁ b₀ b₁ qCorner k j X

/-- The second split function `Γ₂(u) = ∑_π p_π (g_π(min(u, v_*)) - g_π(v_*))` at `(k, j)`
(Appendix A.3, p. 35). -/
noncomputable def gamma2 {V : Type*} [Fintype V] [DecidableEq V]
    (T : CostTable) (vtx : V) (η : ℝ) (d₀ d₁ : V → ℝ) (b₀ b₁ : ℝ)
    (qCorner : Fin 2 → Fin 2 → ℝ) (B : WithPhantom V)
    (wOld : Fin 2 → WithPhantom V → ℝ)
    (jstar : Fin 4 → Fin 2 → PermanentOrder (WithPhantom V) → Fin (meshN + 1))
    (k : Fin 4) (j : Fin 2) (u : ℝ) : ℝ :=
  ∑ πExt : PermanentOrder (WithPhantom V),
    extOrderProb πExt *
      (lowerEnvOnMesh
        (fun idx => polyY T vtx η d₀ d₁ b₀ b₁ qCorner B wOld k j πExt (meshPoint idx.val))
        (min u (meshPoint (jstar k j πExt).val)) -
       lowerEnvOnMesh
        (fun idx => polyY T vtx η d₀ d₁ b₀ b₁ qCorner B wOld k j πExt (meshPoint idx.val))
        (meshPoint (jstar k j πExt).val))

/-- Coefficients `(a, b, c)` of `D(l, u) = a + b * l + c * u` constructed from affine lower
bounds `L₁(x) = α₁ + β₁ x ≤ Γ₁(x)` and `L₂(u) = α₂ + β₂ u ≤ Γ₂(u)` (eq. (32), p. 35):
evaluate `L₁` at `l` if `0 ≤ β₁` and at `u` otherwise; evaluate `L₂` at `u` if `β₂ ≤ 0` and at
`l` otherwise (the latter handles rounded lower hulls of `Γ₂` with positive slope). -/
noncomputable def dualCoeffsOfSupport (α₁ β₁ α₂ β₂ : ℝ) : ℝ × ℝ × ℝ :=
  (α₁ + α₂,
   (if 0 ≤ β₁ then β₁ else 0) + (if 0 < β₂ then β₂ else 0),
   (if 0 ≤ β₁ then 0 else β₁) + (if 0 < β₂ then 0 else β₂))

/-- Degree-`(4, 2)` tensor-product Bernstein coefficient sum at `(kSum, jSum)` of eq. (33)
(Appendix A.3, p. 35). -/
def cellBernsteinSum (D : Fin 4 → Fin 2 → ℝ → ℝ → ℝ)
    (lCorner uCorner : Fin 2 → Fin 2 → ℝ) (kSum : Fin 5) (jSum : Fin 3) : ℝ :=
  ∑ k : Fin 4, ∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2,
    if k.val + i.val = kSum.val ∧ j.val + r.val = jSum.val then
      D k j (lCorner i r) (uCorner i r)
    else 0

end ClmA3BernsteinCell

/-- Claim A.3.2 (paper p.35). Exactly the paper's statement, as a Prop. -/
def S_clm_a3_bernstein_cell : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (vtx : V)
    (T : CostTable) (γ f η : ℝ)
    (d₀ d₁ : V → ℝ) (b₀ b₁ : ℝ)
    (qCorner : Fin 2 → Fin 2 → ℝ)
    (B : WithPhantom V)
    (wOld : Fin 2 → WithPhantom V → ℝ),
    T.Valid →
    0 ≤ η →
    d₀ ∈ stdSimplex ℝ V →
    d₁ ∈ stdSimplex ℝ V →
    b₀ ∈ Set.Icc (0 : ℝ) 1 →
    b₁ ∈ Set.Icc (0 : ℝ) 1 →
    (∃ m₀ : Fin 11, ∀ i r : Fin 2,
      qCorner i r ∈ Set.Icc (exposureKnot m₀.castSucc) (exposureKnot m₀.succ)) →
    (∃ m₁ : Fin 11, ∀ i r : Fin 2,
      ClmA3BernsteinCell.qPostCorner vtx d₀ d₁ qCorner i r ∈
        Set.Icc (exposureKnot m₁.castSucc) (exposureKnot m₁.succ)) →
    ((∀ i r : Fin 2,
        qCorner i r + ClmA3BernsteinCell.endpt (d₀ vtx) (d₁ vtx) i ≤ maxExposure) ∨
      (∀ i r : Fin 2,
        maxExposure ≤ qCorner i r + ClmA3BernsteinCell.endpt (d₀ vtx) (d₁ vtx) i)) →
    B ∈ rivalsOf vtx →
    (∀ i : Fin 2, (∀ A ∈ rivalsOf vtx, 0 ≤ wOld i A) ∧ ∑ A ∈ rivalsOf vtx, wOld i A = 1) →
    let gEnv := fun (k : Fin 4) (j : Fin 2) (πExt : PermanentOrder (WithPhantom V)) =>
      ClmA3BernsteinCell.lowerEnvOnMesh
        (fun idx => ClmA3BernsteinCell.polyY T vtx η d₀ d₁ b₀ b₁ qCorner B wOld k j πExt
          (meshPoint idx.val))
    (∀ k j πExt, ∃ jmin : Fin (meshN + 1),
      IsMinOn (gEnv k j πExt) (Set.Icc (0 : ℝ) 1) (meshPoint jmin.val)) ∧
    (∀ jstar : Fin 4 → Fin 2 → PermanentOrder (WithPhantom V) → Fin (meshN + 1),
      (∀ k j πExt,
        IsMinOn (gEnv k j πExt) (Set.Icc (0 : ℝ) 1) (meshPoint (jstar k j πExt).val)) →
      let Gamma1 := ClmA3BernsteinCell.gamma1 γ f T vtx η d₀ d₁ b₀ b₁ qCorner B wOld jstar
      let Gamma2 := ClmA3BernsteinCell.gamma2 T vtx η d₀ d₁ b₀ b₁ qCorner B wOld jstar
      -- (1) Properties of `Γ₁`, `Γ₂`, and summing over orders before minimizing over common `X`
      (∀ k : Fin 4, ∀ j : Fin 2,
        ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (Gamma1 k j) ∧
        IsPiecewiseLinearOnMesh (Gamma1 k j) ∧
        ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (Gamma2 k j) ∧
        AntitoneOn (Gamma2 k j) (Set.Icc (0 : ℝ) 1) ∧
        IsPiecewiseLinearOnMesh (Gamma2 k j) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1,
          ClmA3BernsteinCell.lowerEnvOnMesh
            (fun idx => Gamma1 k j (meshPoint idx.val)) x = Gamma1 k j x) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1,
          ClmA3BernsteinCell.lowerEnvOnMesh
            (fun idx => Gamma2 k j (meshPoint idx.val)) u = Gamma2 k j u) ∧
        (∀ X u : ℝ, 0 ≤ X → X ≤ u → u ≤ 1 →
          IsLeast
            { e : ℝ | ∃ ν : PermanentOrder (WithPhantom V) → Measure ℝ,
              (∀ πExt : PermanentOrder (WithPhantom V),
                IsMeshLaw (ν πExt) ∧ (∫ v : ℝ, v ∂(ν πExt)) ∈ Set.Icc X u) ∧
              e = (∑ πExt : PermanentOrder (WithPhantom V),
                ClmA3BernsteinCell.extOrderProb πExt *
                  ∫ v : ℝ,
                    ClmA3BernsteinCell.polyY T vtx η d₀ d₁ b₀ b₁ qCorner B wOld k j πExt v
                    ∂(ν πExt)) +
                ClmA3BernsteinCell.polyA γ f T vtx d₀ d₁ b₀ b₁ qCorner k j X }
            (Gamma1 k j X + Gamma2 k j u))) ∧
      -- (2) Support lines of exact and rounded lower hulls of `Γ₁, Γ₂` and eq. (32) bound `D_{kj}`
      (∀ k : Fin 4, ∀ j : Fin 2,
        (∀ x₀ ∈ Set.Icc (0 : ℝ) 1, ∃ α₁ β₁ : ℝ,
          α₁ + β₁ * x₀ = Gamma1 k j x₀ ∧
          ∀ x ∈ Set.Icc (0 : ℝ) 1, α₁ + β₁ * x ≤ Gamma1 k j x) ∧
        (∀ u₀ ∈ Set.Icc (0 : ℝ) 1, ∃ α₂ β₂ : ℝ,
          α₂ + β₂ * u₀ = Gamma2 k j u₀ ∧
          β₂ ≤ 0 ∧
          ∀ u ∈ Set.Icc (0 : ℝ) 1, α₂ + β₂ * u ≤ Gamma2 k j u) ∧
        (∀ y₁ y₂ : Fin (meshN + 1) → ℝ,
          (∀ idx : Fin (meshN + 1), y₁ idx ≤ Gamma1 k j (meshPoint idx.val)) →
          (∀ idx : Fin (meshN + 1), y₂ idx ≤ Gamma2 k j (meshPoint idx.val)) →
          let h₁ := ClmA3BernsteinCell.lowerEnvOnMesh y₁
          let h₂ := ClmA3BernsteinCell.lowerEnvOnMesh y₂
          (∀ x ∈ Set.Icc (0 : ℝ) 1, h₁ x ≤ Gamma1 k j x) ∧
          (∀ u ∈ Set.Icc (0 : ℝ) 1, h₂ u ≤ Gamma2 k j u) ∧
          (∀ x₀ ∈ Set.Icc (0 : ℝ) 1, ∃ α₁ β₁ : ℝ,
            α₁ + β₁ * x₀ = h₁ x₀ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, α₁ + β₁ * x ≤ h₁ x) ∧
          (∀ u₀ ∈ Set.Icc (0 : ℝ) 1, ∃ α₂ β₂ : ℝ,
            α₂ + β₂ * u₀ = h₂ u₀ ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, α₂ + β₂ * u ≤ h₂ u)) ∧
        (∀ α₁ β₁ α₂ β₂ : ℝ,
          (∀ x ∈ Set.Icc (0 : ℝ) 1, α₁ + β₁ * x ≤ Gamma1 k j x) →
          (∀ u ∈ Set.Icc (0 : ℝ) 1, α₂ + β₂ * u ≤ Gamma2 k j u) →
          let coeffs := ClmA3BernsteinCell.dualCoeffsOfSupport α₁ β₁ α₂ β₂
          let aD := coeffs.1
          let bD := coeffs.2.1
          let cD := coeffs.2.2
          0 ≤ bD ∧ cD ≤ 0 ∧
          (∀ X uq : ℝ, 0 ≤ X → X ≤ uq → uq ≤ 1 →
            aD + bD * X + cD * uq ≤ Gamma1 k j X + Gamma2 k j uq) ∧
          (∀ l q X u : ℝ, 0 ≤ q →
            l ≤ exposureLower q → exposureLower q ≤ X →
            X ≤ exposureUpper q → exposureUpper q ≤ u →
            aD + bD * l + cD * u ≤ Gamma1 k j X + Gamma2 k j (exposureUpper q)))) ∧
      -- (3) Outward corner bounds and eq. (33) Bernstein cell certificate
      (∀ lCorner uCorner : Fin 2 → Fin 2 → ℝ,
        (∀ i r : Fin 2,
          lCorner i r ≤ exposureLower (qCorner i r) ∧
          exposureUpper (qCorner i r) ≤ uCorner i r) →
        (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
          ClmA3BernsteinCell.cellInterp lCorner lam xi ≤
            exposureLower (ClmA3BernsteinCell.cellInterp qCorner lam xi) ∧
          exposureUpper (ClmA3BernsteinCell.cellInterp qCorner lam xi) ≤
            ClmA3BernsteinCell.cellInterp uCorner lam xi) ∧
        (∀ aD bD cD : Fin 4 → Fin 2 → ℝ,
          (∀ k : Fin 4, ∀ j : Fin 2,
            0 ≤ bD k j ∧ cD k j ≤ 0 ∧
            ∀ X uq : ℝ, 0 ≤ X → X ≤ uq → uq ≤ 1 →
              aD k j + bD k j * X + cD k j * uq ≤ Gamma1 k j X + Gamma2 k j uq) →
          (∀ kSum : Fin 5, ∀ jSum : Fin 3,
            0 ≤ ClmA3BernsteinCell.cellBernsteinSum
              (fun k j l u => aD k j + bD k j * l + cD k j * u)
              lCorner uCorner kSum jSum) →
          ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
            let qCellVal := ClmA3BernsteinCell.cellInterp qCorner lam xi
            let dLam : V → ℝ := fun v => ClmA3BernsteinCell.segInterp (d₀ v) (d₁ v) lam
            let tLam : ℝ := dLam vtx
            let bLam : ℝ := ClmA3BernsteinCell.segInterp b₀ b₁ lam
            let ZLam : PermanentOrder V → ℝ → ℝ :=
              fun π => smoothedControl tLam (alg1PredMass dLam π vtx) η
            qCellVal ∈ Set.Icc (0 : ℝ) exposureCap ∧
            (∀ X ∈ Set.Icc (exposureLower qCellVal) (exposureUpper qCellVal),
              ∀ ν : PermanentOrder (WithPhantom V) → Measure ℝ,
                (∀ πExt : PermanentOrder (WithPhantom V), IsMeshLawFor qCellVal X (ν πExt)) →
                f * tLam * (1 - X) ≤
                  lawTestValueWithGamma γ T vtx dLam ZLam qCellVal X ν
                    bLam (1 - bLam) 1 B))))

end UL
