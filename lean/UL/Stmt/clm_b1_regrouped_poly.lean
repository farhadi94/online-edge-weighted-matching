import Mathlib
import UL.Def.def_4_1
import UL.Def.def_4_1_order
import UL.Def.def_5_1_exposure
import UL.Def.def_5_2
import UL.Def.def_5_4
import UL.Def.def_sec7_constants
set_option autoImplicit false

namespace UL

namespace ClmB1RegroupedPoly

/-- The three interval-test regimes verified in Appendix B.1 (p. 37). -/
inductive TestMode where
  | markedCont
  | unmarkedCont
  | terminal
  deriving DecidableEq

/-- Relevance bit `σ ∈ {0, 1}` of each test regime (`1` for marked, `0` for unmarked). -/
def TestMode.sigma : TestMode → ℝ
  | .markedCont => 1
  | .unmarkedCont => 0
  | .terminal => 1

/-- Tilting constant `c` of (29) in each test regime (`c = 3.3` in marked continuation,
`0` in unmarked continuation and terminal tests). -/
noncomputable def TestMode.tiltC : TestMode → ℝ
  | .markedCont => 33 / 10
  | .unmarkedCont => 0
  | .terminal => 0

/-- Endpoint selector `0 ↦ a`, `1 ↦ b`. -/
def endpt (a b : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then a else b

/-- Degree-1 Bernstein weight `ψ_{1,0}(x) = 1 - x`, `ψ_{1,1}(x) = x`. -/
def psi1 (i : Fin 2) (x : ℝ) : ℝ :=
  if i = 0 then 1 - x else x

/-- Unnormalized Bernstein factor `ψ_{m,k}(x) = x^k (1 - x)^{m - k}` (Appendix A.2, p. 35). -/
def psi (m k : ℕ) (x : ℝ) : ℝ :=
  x ^ k * (1 - x) ^ (m - k)

/-- Bivariate polynomial degree bound at most `(d₁, d₂)` in `(λ, ξ)` on `[0, 1]²`, where
variable `0` is `λ` and variable `1` is `ξ`. -/
def BivariateDegLe (d₁ d₂ : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℝ,
    P.degreeOf 0 ≤ d₁ ∧
    P.degreeOf 1 ≤ d₂ ∧
    ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
      MvPolynomial.eval ![lam, xi] P = f lam xi

/-- Linear interpolation `(1 - λ) a + λ b`. -/
def interp1 (a b lam : ℝ) : ℝ :=
  (1 - lam) * a + lam * b

/-- Exposure `q_i(ξ)` at segment endpoint `i ∈ {0, 1}` from corner exposures `qCorner i r`. -/
def qEnd (qCorner : Fin 2 → Fin 2 → ℝ) (i : Fin 2) (xi : ℝ) : ℝ :=
  (1 - xi) * qCorner i 0 + xi * qCorner i 1

/-- Bilinear exposure `q(λ, ξ)` on `[0, 1]²` from the four corner exposures `qCorner i r`. -/
def qCell (qCorner : Fin 2 → Fin 2 → ℝ) (lam xi : ℝ) : ℝ :=
  (1 - lam) * qEnd qCorner 0 xi + lam * qEnd qCorner 1 xi

/-- Corner post-exposures `q'_{i, r}`: `min(Q, q_{i, r} + t_i)` in marked continuation, and
`q_{i, r}` in unmarked continuation and terminal tests. -/
noncomputable def qPrimeCorner (mode : TestMode) (t₀ t₁ : ℝ)
    (qCorner : Fin 2 → Fin 2 → ℝ) (i r : Fin 2) : ℝ :=
  match mode with
  | .markedCont => exposureUpdate (qCorner i r) (endpt t₀ t₁ i) 1
  | .unmarkedCont => qCorner i r
  | .terminal => qCorner i r

/-- Post-exposure `q'_i(ξ)` at segment endpoint `i ∈ {0, 1}`. -/
noncomputable def qPrimeEnd (mode : TestMode) (t₀ t₁ : ℝ)
    (qCorner : Fin 2 → Fin 2 → ℝ) (i : Fin 2) (xi : ℝ) : ℝ :=
  qEnd (qPrimeCorner mode t₀ t₁ qCorner) i xi

/-- Bilinear post-exposure `q'(λ, ξ)` on `[0, 1]²`. -/
noncomputable def qPrimeCell (mode : TestMode) (t₀ t₁ : ℝ)
    (qCorner : Fin 2 → Fin 2 → ℝ) (lam xi : ℝ) : ℝ :=
  qCell (qPrimeCorner mode t₀ t₁ qCorner) lam xi

/-- Mode-specific cell assumptions (Appendix B.1, p. 37):
- marked continuation: `q'` stays in a single exposure knot interval and does not cross `Q`
- unmarked continuation: gains `Z_0(t(λ), x(λ))(1 - v)` are affine in `λ` on the cell
- terminal: single point `(t, b) = (M, 1)`, `d₀ = d₁`, and the listed rival is the new rival. -/
def ModeCond (mode : TestMode) {m : ℕ} (t₀ t₁ b₀ b₁ : ℝ) (d₀ d₁ : Fin m → ℝ)
    (B : Option (Fin m)) (qCorner : Fin 2 → Fin 2 → ℝ) : Prop :=
  match mode with
  | .markedCont =>
    ∃ m₁ : Fin 11,
      (∀ i r : Fin 2,
        qPrimeCorner .markedCont t₀ t₁ qCorner i r ∈
          Set.Icc (exposureKnot m₁.castSucc) (exposureKnot m₁.succ)) ∧
      ((∀ i r : Fin 2, qCorner i r + endpt t₀ t₁ i ≤ maxExposure) ∨
        (∀ i r : Fin 2, maxExposure ≤ qCorner i r + endpt t₀ t₁ i))
  | .unmarkedCont =>
    ∀ S : Finset (Fin m), ∀ v ∈ Set.Icc (0 : ℝ) 1,
      ∃ α β : ℝ, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        basicControl (interp1 t₀ t₁ lam)
          (interp1 (∑ r ∈ S, d₀ r) (∑ r ∈ S, d₁ r) lam) (1 - v) = α * lam + β
  | .terminal =>
    t₀ = sec7M ∧ t₁ = sec7M ∧ b₀ = 1 ∧ b₁ = 1 ∧ d₀ = d₁ ∧ ∃ r₀ : Fin m, B = some r₀

/-- Exact integral `∫_a^b θ^k (1 - θ)^n dθ` via binomial expansion (Appendix B.1, p. 37). -/
noncomputable def classPolyIntegral (a b : ℝ) (k n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ j * (n.choose j : ℝ) * (b ^ (k + j + 1) - a ^ (k + j + 1)) /
      ((k + j + 1 : ℕ) : ℝ)

/-- Finite outcome space `(τ, S, e_B)` for key class `τ : Fin 4`, preceding subset
`S : Finset (Fin m)`, and new-rival bit `e_B : Bool`. -/
abbrev Atom (m : ℕ) : Type := Fin 4 × Finset (Fin m) × Bool

/-- Joint probability weight of outcome `π` for `m` listed rivals and new rival `B`
(`B = some r₀` fixes `e_B = decide (r₀ ∈ S)`; `B = none` integrates an extra independent
`Bernoulli(θ)` bit). -/
noncomputable def atomWeight (m : ℕ) (B : Option (Fin m)) (π : Atom m) : ℝ :=
  let a := keyCutPoint π.1.castSucc
  let b := keyCutPoint π.1.succ
  match B with
  | some r₀ =>
    if π.2.2 = decide (r₀ ∈ π.2.1) then
      classPolyIntegral a b π.2.1.card (m - π.2.1.card)
    else 0
  | none =>
    classPolyIntegral a b
      (π.2.1.card + if π.2.2 then 1 else 0)
      (m - π.2.1.card + if π.2.2 then 0 else 1)

/-- New-rival bit `I_B = 1[B ≺ i] ∈ Fin 2` in outcome `π`. -/
def atomBit {m : ℕ} (π : Atom m) : Fin 2 :=
  if π.2.2 then 1 else 0

/-- Predecessor mass `x = ∑_{r ∈ S} d_r` in outcome `π`. -/
def atomPredMass {m : ℕ} (d : Fin m → ℝ) (π : Atom m) : ℝ :=
  ∑ r ∈ π.2.1, d r

/-- Rival bit `I_A ∈ Fin 2` for an old rival `A : Unit ⊕ Fin m`, where `Sum.inl ()` denotes `B`
and `Sum.inr r` denotes listed rival `r`. -/
def oldRivalBit {m : ℕ} (A : Unit ⊕ Fin m) (π : Atom m) : Fin 2 :=
  match A with
  | Sum.inl () => atomBit π
  | Sum.inr r => if r ∈ π.2.1 then 1 else 0

/-- Endpoint old-rival probability distribution `A_i` from (29) with tilting constant `c`:
draws listed rival `r` with probability `c t_i d_{i, r}` and sets `A_i = B` with remaining
probability `1 - c t_i (1 - t_i)`. -/
noncomputable def endpointOldRivalWeights (mode : TestMode) {m : ℕ}
    (t₀ t₁ : ℝ) (d₀ d₁ : Fin m → ℝ) (i : Fin 2) : (Unit ⊕ Fin m) → ℝ
  | Sum.inl () =>
    let tᵢ := endpt t₀ t₁ i
    1 - mode.tiltC * tᵢ * (1 - tᵢ)
  | Sum.inr r =>
    let tᵢ := endpt t₀ t₁ i
    let dᵢ := if i = 0 then d₀ else d₁
    mode.tiltC * tᵢ * dᵢ r

/-- Interpolated old-rival distribution `Ā(λ) = (1 - λ) A_0 + λ A_1`. -/
noncomputable def interpOldRivalWeights (mode : TestMode) {m : ℕ}
    (t₀ t₁ : ℝ) (d₀ d₁ : Fin m → ℝ) (lam : ℝ) (A : Unit ⊕ Fin m) : ℝ :=
  (1 - lam) * endpointOldRivalWeights mode t₀ t₁ d₀ d₁ 0 A +
    lam * endpointOldRivalWeights mode t₀ t₁ d₀ d₁ 1 A

/-- The regrouped polynomial `T_i(v, X)` at segment endpoint `i ∈ {0, 1}` (Appendix B.1, p. 37):
`σ(Z_i(1 - v) - γ b_i) + b_i F(v) - s[G_i(v) - F_i(v) + (P_i - I)G(v)] - b_i a X`
`+ s[(a'_i - a_i) X + σ t_i a'(1 - X)] + E_{A_i}[F_{A_i}(v)] - F(v)`. -/
noncomputable def regroupedTi (T : CostTable) (γ : ℝ) (mode : TestMode)
    {m : ℕ} (t₀ t₁ b₀ b₁ : ℝ) (d₀ d₁ : Fin m → ℝ) (qCorner : Fin 2 → Fin 2 → ℝ)
    (i : Fin 2) (π : Atom m) (v X lam xi : ℝ) : ℝ :=
  let σ := mode.sigma
  let tᵢ := endpt t₀ t₁ i
  let bᵢ := endpt b₀ b₁ i
  let dᵢ := if i = 0 then d₀ else d₁
  let xᵢ := atomPredMass dᵢ π
  let Zᵢ := basicControl tᵢ xᵢ
  let q := qCell qCorner lam xi
  let q' := qPrimeCell mode t₀ t₁ qCorner lam xi
  let qᵢ := qEnd qCorner i xi
  let q'ᵢ := qPrimeEnd mode t₀ t₁ qCorner i xi
  let F := T.eval π.1 (atomBit π) q v
  let Fᵢ := T.eval π.1 (atomBit π) qᵢ v
  let G := T.eval π.1 (atomBit π) q' v
  let Gᵢ := T.eval π.1 (atomBit π) q'ᵢ v
  let a := T.evalBaseline q
  let aᵢ := T.evalBaseline qᵢ
  let a' := T.evalBaseline q'
  let a'ᵢ := T.evalBaseline q'ᵢ
  let s := 1 - interp1 b₀ b₁ lam
  let PᵢG := posteriorOp xᵢ tᵢ Zᵢ σ (fun u => T.eval π.1 (atomBit π) q' u) v
  let tiltDiff :=
    mode.tiltC * tᵢ * (xᵢ - (1 - tᵢ) * (if atomBit π = 1 then (1 : ℝ) else 0)) *
      (T.eval π.1 1 q v - T.eval π.1 0 q v)
  σ * (Zᵢ (1 - v) - γ * bᵢ) +
    bᵢ * F -
    s * (Gᵢ - Fᵢ + (PᵢG - G)) -
    bᵢ * a * X +
    s * ((a'ᵢ - aᵢ) * X + σ * tᵢ * a' * (1 - X)) +
    tiltDiff

/-- The `v`-dependent part `Y_{i, k, π}(v; ξ)` of the `k`-th ordinary `λ`-Bernstein coefficient
of `T_i`, formed by averaging products over pairs `(a, c) ∈ {0, 1}²` with `a + c = k`. -/
noncomputable def bernsteinVPart (T : CostTable) (γ : ℝ) (mode : TestMode)
    {m : ℕ} (t₀ t₁ b₀ b₁ : ℝ) (d₀ d₁ : Fin m → ℝ) (qCorner : Fin 2 → Fin 2 → ℝ)
    (i : Fin 2) (k : Fin 3) (π : Atom m) (v xi : ℝ) : ℝ :=
  let σ := mode.sigma
  let tᵢ := endpt t₀ t₁ i
  let bᵢ := endpt b₀ b₁ i
  let dᵢ := if i = 0 then d₀ else d₁
  let xᵢ := atomPredMass dᵢ π
  let Zᵢ := basicControl tᵢ xᵢ
  let qᵢ := qEnd qCorner i xi
  let q'ᵢ := qPrimeEnd mode t₀ t₁ qCorner i xi
  let Fᵢ := T.eval π.1 (atomBit π) qᵢ v
  let Gᵢ := T.eval π.1 (atomBit π) q'ᵢ v
  let sumPairs :=
    ∑ aIdx : Fin 2, ∑ cIdx : Fin 2,
      if aIdx.val + cIdx.val = k.val then
        let qₐ := qEnd qCorner aIdx xi
        let q'ₐ := qPrimeEnd mode t₀ t₁ qCorner aIdx xi
        let Fₐ := T.eval π.1 (atomBit π) qₐ v
        let Gₐ := T.eval π.1 (atomBit π) q'ₐ v
        let s_c := 1 - endpt b₀ b₁ cIdx
        let PᵢGₐ := posteriorOp xᵢ tᵢ Zᵢ σ (fun u => T.eval π.1 (atomBit π) q'ₐ u) v
        let tiltₐ :=
          mode.tiltC * tᵢ * (xᵢ - (1 - tᵢ) * (if atomBit π = 1 then (1 : ℝ) else 0)) *
            (T.eval π.1 1 qₐ v - T.eval π.1 0 qₐ v)
        σ * (Zᵢ (1 - v) - γ * bᵢ) +
          bᵢ * Fₐ -
          s_c * (Gᵢ - Fᵢ + (PᵢGₐ - Gₐ)) +
          tiltₐ
      else 0
  sumPairs / ((Nat.choose 2 k.val : ℕ) : ℝ)

/-- The `X`-dependent part `A_{i, k}(X; ξ)` of the `k`-th ordinary `λ`-Bernstein coefficient
of `T_i`, formed by averaging products over pairs `(a, c) ∈ {0, 1}²` with `a + c = k`. -/
noncomputable def bernsteinXPart (T : CostTable) (mode : TestMode)
    (t₀ t₁ b₀ b₁ : ℝ) (qCorner : Fin 2 → Fin 2 → ℝ)
    (i : Fin 2) (k : Fin 3) (X xi : ℝ) : ℝ :=
  let σ := mode.sigma
  let tᵢ := endpt t₀ t₁ i
  let bᵢ := endpt b₀ b₁ i
  let aᵢ := T.evalBaseline (qEnd qCorner i xi)
  let a'ᵢ := T.evalBaseline (qPrimeEnd mode t₀ t₁ qCorner i xi)
  let sumPairs :=
    ∑ aIdx : Fin 2, ∑ cIdx : Fin 2,
      if aIdx.val + cIdx.val = k.val then
        let aₐ := T.evalBaseline (qEnd qCorner aIdx xi)
        let a'ₐ := T.evalBaseline (qPrimeEnd mode t₀ t₁ qCorner aIdx xi)
        let s_c := 1 - endpt b₀ b₁ cIdx
        (-bᵢ * aₐ * X + s_c * ((a'ᵢ - aᵢ) * X + σ * tᵢ * a'ₐ * (1 - X)))
      else 0
  sumPairs / ((Nat.choose 2 k.val : ℕ) : ℝ)

/-- Lower convex envelope on `[0, 1]` of mesh values `Y : Fin (meshN + 1) → ℝ`
(Appendix A.3, p. 35). -/
noncomputable def lowerEnvOnMesh (Y : Fin (meshN + 1) → ℝ) (r : ℝ) : ℝ :=
  sSup { y : ℝ | ∃ h : ℝ → ℝ,
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) h ∧
    (∀ j : Fin (meshN + 1), h (meshPoint j.val) ≤ Y j) ∧
    h r = y }

/-- Admissibility predicate for a family of mesh laws `ν` supported on `{v_0, ..., v_N}` whose
means all lie in `[X, u]`. -/
def ValidMeshLaws {m : ℕ} (X u : ℝ) (ν : Atom m → Fin (meshN + 1) → ℝ) : Prop :=
  (∀ π mv, 0 ≤ ν π mv) ∧
  (∀ π, ∑ mv : Fin (meshN + 1), ν π mv = 1) ∧
  (∀ π, ∑ mv : Fin (meshN + 1), ν π mv * meshPoint mv.val ∈ Set.Icc X u)

end ClmB1RegroupedPoly

/-- Claim B.1.2 (paper p.37). Exactly the paper's statement, as a Prop. -/
def S_clm_b1_regrouped_poly : Prop :=
  ∀ (T : CostTable) (γ : ℝ) (mode : ClmB1RegroupedPoly.TestMode)
    (m : ℕ) (t₀ t₁ b₀ b₁ : ℝ) (d₀ d₁ : Fin m → ℝ) (B : Option (Fin m))
    (qCorner : Fin 2 → Fin 2 → ℝ) (m₀ : Fin 11),
    T.Valid →
    0 ≤ t₀ → t₀ ≤ t₁ → t₁ ≤ 1 →
    b₀ ∈ Set.Icc (0 : ℝ) 1 → b₁ ∈ Set.Icc (0 : ℝ) 1 →
    (∀ r : Fin m, 0 ≤ d₀ r) → (∀ r : Fin m, 0 ≤ d₁ r) →
    (∑ r : Fin m, d₀ r = 1 - t₀) → (∑ r : Fin m, d₁ r = 1 - t₁) →
    (∀ i r : Fin 2,
      qCorner i r ∈ Set.Icc (exposureKnot m₀.castSucc) (exposureKnot m₀.succ)) →
    ClmB1RegroupedPoly.ModeCond mode t₀ t₁ b₀ b₁ d₀ d₁ B qCorner →
    let T_i := ClmB1RegroupedPoly.regroupedTi T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner
    let t := ClmB1RegroupedPoly.interp1 t₀ t₁
    let b := ClmB1RegroupedPoly.interp1 b₀ b₁
    let d_lam := fun lam r => ClmB1RegroupedPoly.interp1 (d₀ r) (d₁ r) lam
    let q := ClmB1RegroupedPoly.qCell qCorner
    let q' := ClmB1RegroupedPoly.qPrimeCell mode t₀ t₁ qCorner
    let w_end := ClmB1RegroupedPoly.endpointOldRivalWeights mode t₀ t₁ d₀ d₁
    let w_interp := ClmB1RegroupedPoly.interpOldRivalWeights mode t₀ t₁ d₀ d₁
    let wt := ClmB1RegroupedPoly.atomWeight m B
    let C_V := ClmB1RegroupedPoly.bernsteinVPart T γ mode t₀ t₁ b₀ b₁ d₀ d₁ qCorner
    let C_X := ClmB1RegroupedPoly.bernsteinXPart T mode t₀ t₁ b₀ b₁ qCorner
    -- (1) Tilting distribution validity and identity for the last difference (29) (vanishing outside marked continuation)
    (∀ i : Fin 2, ∀ A : Unit ⊕ Fin m, 0 ≤ w_end i A) ∧
    (∀ i : Fin 2, ∑ A : Unit ⊕ Fin m, w_end i A = 1) ∧
    (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ A : Unit ⊕ Fin m, 0 ≤ w_interp lam A) ∧
    (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∑ A : Unit ⊕ Fin m, w_interp lam A = 1) ∧
    (∀ (i : Fin 2) (π : ClmB1RegroupedPoly.Atom m) (v lam xi : ℝ),
      let q_val := q lam xi
      let dᵢ := if i = 0 then d₀ else d₁
      let xᵢ := ClmB1RegroupedPoly.atomPredMass dᵢ π
      let tᵢ := ClmB1RegroupedPoly.endpt t₀ t₁ i
      let eB := ClmB1RegroupedPoly.atomBit π
      (∑ A : Unit ⊕ Fin m,
          w_end i A * T.eval π.1 (ClmB1RegroupedPoly.oldRivalBit A π) q_val v) -
        T.eval π.1 eB q_val v =
        mode.tiltC * tᵢ * (xᵢ - (1 - tᵢ) * (if eB = 1 then (1 : ℝ) else 0)) *
          (T.eval π.1 1 q_val v - T.eval π.1 0 q_val v)) ∧
    -- (2) Algebraic regrouping identity and lower bound `(1 - λ) T_0 + λ T_1 ≤ score`
    (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
      ∀ (π : ClmB1RegroupedPoly.Atom m) (v X : ℝ),
        let Z_end := fun i =>
          basicControl (ClmB1RegroupedPoly.endpt t₀ t₁ i)
            (ClmB1RegroupedPoly.atomPredMass (if i = 0 then d₀ else d₁) π)
        let Z_bar := (1 - lam) * Z_end 0 (1 - v) + lam * Z_end 1 (1 - v)
        let P_bar := (1 - lam) *
          posteriorOp (ClmB1RegroupedPoly.atomPredMass d₀ π) t₀ (Z_end 0) mode.sigma
            (fun u => T.eval π.1 (ClmB1RegroupedPoly.atomBit π) (q' lam xi) u) v +
          lam *
          posteriorOp (ClmB1RegroupedPoly.atomPredMass d₁ π) t₁ (Z_end 1) mode.sigma
            (fun u => T.eval π.1 (ClmB1RegroupedPoly.atomBit π) (q' lam xi) u) v
        let old_bar := ∑ A : Unit ⊕ Fin m,
          w_interp lam A * T.eval π.1 (ClmB1RegroupedPoly.oldRivalBit A π) (q lam xi) v
        (1 - lam) * T_i 0 π v X lam xi + lam * T_i 1 π v X lam xi =
          mode.sigma * (Z_bar - γ * b lam) +
            old_bar - T.evalBaseline (q lam xi) * X -
            (1 - b lam) *
              (P_bar - T.evalBaseline (q' lam xi) *
                indepCoverageUpdate X (t lam) mode.sigma)) ∧
    (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
      ∀ (π : ClmB1RegroupedPoly.Atom m) (v : ℝ), v ∈ Set.Icc (0 : ℝ) 1 → ∀ X : ℝ,
        let x_lam := ClmB1RegroupedPoly.atomPredMass (d_lam lam) π
        (1 - lam) * T_i 0 π v X lam xi + lam * T_i 1 π v X lam xi ≤
          ∑ A : Unit ⊕ Fin m, w_interp lam A *
            localScoreWithGamma γ T π.1
              (ClmB1RegroupedPoly.oldRivalBit A π) (ClmB1RegroupedPoly.atomBit π)
              x_lam (t lam) (basicControl (t lam) x_lam)
              (q lam xi) X (b lam) (1 - b lam) mode.sigma v) ∧
    (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
      ∀ X ∈ Set.Icc (exposureLower (q lam xi)) (exposureUpper (q lam xi)),
      ∀ ν : ClmB1RegroupedPoly.Atom m → Fin (meshN + 1) → ℝ,
        ClmB1RegroupedPoly.ValidMeshLaws X (exposureUpper (q lam xi)) ν →
        let expGain := ∑ π : ClmB1RegroupedPoly.Atom m, wt π *
          ∑ mv : Fin (meshN + 1), ν π mv *
            basicControl (t lam) (ClmB1RegroupedPoly.atomPredMass (d_lam lam) π)
              (1 - meshPoint mv.val)
        let expOld := fun A : Unit ⊕ Fin m =>
          ∑ π : ClmB1RegroupedPoly.Atom m, wt π *
            ∑ mv : Fin (meshN + 1), ν π mv *
              T.eval π.1 (ClmB1RegroupedPoly.oldRivalBit A π) (q lam xi) (meshPoint mv.val)
        let expNew := fun B' : Unit ⊕ Fin m =>
          ∑ π : ClmB1RegroupedPoly.Atom m, wt π *
            ∑ mv : Fin (meshN + 1), ν π mv *
              posteriorOp (ClmB1RegroupedPoly.atomPredMass (d_lam lam) π) (t lam)
                (basicControl (t lam) (ClmB1RegroupedPoly.atomPredMass (d_lam lam) π))
                mode.sigma
                (fun u => T.eval π.1 (ClmB1RegroupedPoly.oldRivalBit B' π)
                  (exposureUpdate (q lam xi) (t lam) mode.sigma) u)
                (meshPoint mv.val)
        ∑ π : ClmB1RegroupedPoly.Atom m, wt π *
          ∑ mv : Fin (meshN + 1), ν π mv *
            ((1 - lam) * T_i 0 π (meshPoint mv.val) X lam xi +
              lam * T_i 1 π (meshPoint mv.val) X lam xi) ≤
          testValueFromExpWithGamma γ T (Finset.univ : Finset (Unit ⊕ Fin m))
            Finset.univ_nonempty (q lam xi) X (t lam) (b lam) (1 - b lam) mode.sigma
            expGain expOld expNew (Sum.inl ())) ∧
    -- (3) Degree bound `(2, 1)` for each `T_i`, ordinary Bernstein coefficients of degree `(0, 1)`,
    -- and (31)–(33) giving degrees at most `(4, 2)`
    (∀ (i : Fin 2) (π : ClmB1RegroupedPoly.Atom m) (v X : ℝ),
      ClmB1RegroupedPoly.BivariateDegLe 2 1 (fun lam xi => T_i i π v X lam xi) ∧
      (∀ k : Fin 3,
        ClmB1RegroupedPoly.BivariateDegLe 0 1 (fun _ xi => C_V i k π v xi + C_X i k X xi)) ∧
      (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
        T_i i π v X lam xi =
          ∑ k : Fin 3, ((Nat.choose 2 k.val : ℕ) : ℝ) *
            ClmB1RegroupedPoly.psi 2 k.val lam * (C_V i k π v xi + C_X i k X xi))) ∧
    (let gEnv := fun (i : Fin 2) (k : Fin 3) (j : Fin 2) (π : ClmB1RegroupedPoly.Atom m) =>
      ClmB1RegroupedPoly.lowerEnvOnMesh
        (fun mv => C_V i k π (meshPoint mv.val) (j.val : ℝ))
     (∀ i k j π, ∃ m_min : Fin (meshN + 1),
       IsMinOn (gEnv i k j π) (Set.Icc (0 : ℝ) 1) (meshPoint m_min.val)) ∧
     (∀ mstar : Fin 2 → Fin 3 → Fin 2 → ClmB1RegroupedPoly.Atom m → Fin (meshN + 1),
       (∀ i k j π, IsMinOn (gEnv i k j π) (Set.Icc (0 : ℝ) 1) (meshPoint (mstar i k j π).val)) →
       let Gamma1 := fun (i : Fin 2) (k : Fin 3) (j : Fin 2) (X : ℝ) =>
         ∑ π : ClmB1RegroupedPoly.Atom m,
           wt π * gEnv i k j π (max X (meshPoint (mstar i k j π).val)) +
         C_X i k X (j.val : ℝ)
       let Gamma2 := fun (i : Fin 2) (k : Fin 3) (j : Fin 2) (u : ℝ) =>
         ∑ π : ClmB1RegroupedPoly.Atom m,
           wt π * (gEnv i k j π (min u (meshPoint (mstar i k j π).val)) -
             gEnv i k j π (meshPoint (mstar i k j π).val))
       -- (31) Envelope split and expectation lower bound at each `(i, k, j)`
       (∀ i k j,
         ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (Gamma1 i k j) ∧
         ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (Gamma2 i k j) ∧
         AntitoneOn (Gamma2 i k j) (Set.Icc (0 : ℝ) 1) ∧
         (∀ X u : ℝ, 0 ≤ X → X ≤ u → u ≤ 1 →
           ∀ ν : ClmB1RegroupedPoly.Atom m → Fin (meshN + 1) → ℝ,
             ClmB1RegroupedPoly.ValidMeshLaws X u ν →
             Gamma1 i k j X + Gamma2 i k j u ≤
               ∑ π : ClmB1RegroupedPoly.Atom m, wt π *
                 ∑ mv : Fin (meshN + 1), ν π mv *
                   (C_V i k π (meshPoint mv.val) (j.val : ℝ) + C_X i k X (j.val : ℝ)))) ∧
       -- (32) Existence of affine lower bounds `a + b l + c u` (`b ≥ 0`, `c ≤ 0`) from supporting lines
       (∀ i k j,
         (∀ X₀ ∈ Set.Icc (0 : ℝ) 1, ∃ L₁ : ℝ →ᵃ[ℝ] ℝ,
           (∀ X ∈ Set.Icc (0 : ℝ) 1, L₁ X ≤ Gamma1 i k j X) ∧ L₁ X₀ = Gamma1 i k j X₀) ∧
         (∀ u₀ ∈ Set.Icc (0 : ℝ) 1, ∃ L₂ : ℝ →ᵃ[ℝ] ℝ,
           (∀ u ∈ Set.Icc (0 : ℝ) 1, L₂ u ≤ Gamma2 i k j u) ∧
           L₂ u₀ = Gamma2 i k j u₀ ∧ L₂ 1 - L₂ 0 ≤ 0) ∧
         (∃ aD bD cD : ℝ, 0 ≤ bD ∧ cD ≤ 0 ∧
           ∀ X u_q : ℝ, 0 ≤ X → X ≤ u_q → u_q ≤ 1 →
             aD + bD * X + cD * u_q ≤ Gamma1 i k j X + Gamma2 i k j u_q)) ∧
       -- (33) Multiplying by bilinear mean weights and `1 - λ` / `λ` gives degree `(4, 2)`
       (∀ aD bD cD : Fin 2 → Fin 3 → Fin 2 → ℝ,
         (∀ i k j, 0 ≤ bD i k j ∧ cD i k j ≤ 0 ∧
           ∀ X u_q : ℝ, 0 ≤ X → X ≤ u_q → u_q ≤ 1 →
             aD i k j + bD i k j * X + cD i k j * u_q ≤ Gamma1 i k j X + Gamma2 i k j u_q) →
         ∀ lCorner uCorner : Fin 2 → Fin 2 → ℝ,
           (∀ e r : Fin 2,
             lCorner e r ≤ exposureLower (qCorner e r) ∧
             exposureUpper (qCorner e r) ≤ uCorner e r) →
           let lBound := fun lam xi =>
             ∑ e : Fin 2, ∑ r : Fin 2,
               ClmB1RegroupedPoly.psi1 e lam * ClmB1RegroupedPoly.psi1 r xi * lCorner e r
           let uBound := fun lam xi =>
             ∑ e : Fin 2, ∑ r : Fin 2,
               ClmB1RegroupedPoly.psi1 e lam * ClmB1RegroupedPoly.psi1 r xi * uCorner e r
           let D := fun (i : Fin 2) (k : Fin 3) (j : Fin 2) (l u : ℝ) =>
             aD i k j + bD i k j * l + cD i k j * u
           let lowerI := fun (i : Fin 2) (lam xi : ℝ) =>
             ∑ k : Fin 3, ((Nat.choose 2 k.val : ℕ) : ℝ) * ClmB1RegroupedPoly.psi 2 k.val lam *
               ((1 - xi) * D i k 0 (lBound lam xi) (uBound lam xi) +
                 xi * D i k 1 (lBound lam xi) (uBound lam xi))
           let lowerPoly := fun lam xi =>
             (1 - lam) * lowerI 0 lam xi + lam * lowerI 1 lam xi
           let coeff33 := fun (k' : Fin 5) (j' : Fin 3) =>
             ∑ i : Fin 2, ∑ e : Fin 2, ∑ k : Fin 3, ∑ j : Fin 2, ∑ r : Fin 2,
               if i.val + k.val + e.val = k'.val ∧ j.val + r.val = j'.val then
                 ((Nat.choose 2 k.val : ℕ) : ℝ) * D i k j (lCorner e r) (uCorner e r)
               else 0
           (∀ i : Fin 2, ClmB1RegroupedPoly.BivariateDegLe 3 2 (lowerI i)) ∧
           (∀ i : Fin 2, ClmB1RegroupedPoly.BivariateDegLe 4 2
             (fun lam xi => ClmB1RegroupedPoly.psi1 i lam * lowerI i lam xi)) ∧
           ClmB1RegroupedPoly.BivariateDegLe 4 2 lowerPoly ∧
           (∀ lam xi : ℝ,
             lowerPoly lam xi =
               ∑ k' : Fin 5, ∑ j' : Fin 3,
                 ClmB1RegroupedPoly.psi 4 k'.val lam *
                   ClmB1RegroupedPoly.psi 2 j'.val xi * coeff33 k' j') ∧
           (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
             ∀ X ∈ Set.Icc (exposureLower (q lam xi)) (exposureUpper (q lam xi)),
             ∀ ν : ClmB1RegroupedPoly.Atom m → Fin (meshN + 1) → ℝ,
               ClmB1RegroupedPoly.ValidMeshLaws X (exposureUpper (q lam xi)) ν →
               (∀ i : Fin 2,
                 lowerI i lam xi ≤
                   ∑ π : ClmB1RegroupedPoly.Atom m, wt π *
                     ∑ mv : Fin (meshN + 1), ν π mv *
                       T_i i π (meshPoint mv.val) X lam xi) ∧
               lowerPoly lam xi ≤
                 ∑ π : ClmB1RegroupedPoly.Atom m, wt π *
                   ∑ mv : Fin (meshN + 1), ν π mv *
                     ((1 - lam) * T_i 0 π (meshPoint mv.val) X lam xi +
                       lam * T_i 1 π (meshPoint mv.val) X lam xi)) ∧
           ((∀ k' : Fin 5, ∀ j' : Fin 3, 0 ≤ coeff33 k' j') →
             ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
               ∀ X ∈ Set.Icc (exposureLower (q lam xi)) (exposureUpper (q lam xi)),
               ∀ ν : ClmB1RegroupedPoly.Atom m → Fin (meshN + 1) → ℝ,
                 ClmB1RegroupedPoly.ValidMeshLaws X (exposureUpper (q lam xi)) ν →
                 0 ≤ lowerPoly lam xi ∧
                 0 ≤ testValueFromExpWithGamma γ T (Finset.univ : Finset (Unit ⊕ Fin m))
                   Finset.univ_nonempty (q lam xi) X (t lam) (b lam) (1 - b lam) mode.sigma
                   (∑ π : ClmB1RegroupedPoly.Atom m, wt π *
                     ∑ mv : Fin (meshN + 1), ν π mv *
                       basicControl (t lam) (ClmB1RegroupedPoly.atomPredMass (d_lam lam) π)
                         (1 - meshPoint mv.val))
                   (fun A : Unit ⊕ Fin m =>
                     ∑ π : ClmB1RegroupedPoly.Atom m, wt π *
                       ∑ mv : Fin (meshN + 1), ν π mv *
                         T.eval π.1 (ClmB1RegroupedPoly.oldRivalBit A π) (q lam xi)
                           (meshPoint mv.val))
                   (fun B' : Unit ⊕ Fin m =>
                     ∑ π : ClmB1RegroupedPoly.Atom m, wt π *
                       ∑ mv : Fin (meshN + 1), ν π mv *
                         posteriorOp (ClmB1RegroupedPoly.atomPredMass (d_lam lam) π) (t lam)
                           (basicControl (t lam) (ClmB1RegroupedPoly.atomPredMass (d_lam lam) π))
                           mode.sigma
                           (fun u => T.eval π.1 (ClmB1RegroupedPoly.oldRivalBit B' π)
                             (exposureUpdate (q lam xi) (t lam) mode.sigma) u)
                           (meshPoint mv.val))
                   (Sum.inl ())))))

end UL
