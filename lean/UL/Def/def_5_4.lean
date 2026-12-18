import Mathlib
import UL.Def.def_4_1
import UL.Def.alg_1
import UL.Def.def_5_1_exposure
import UL.Def.def_5_2_rivals
import UL.Def.def_5_2
import UL.Def.def_5_3
set_option autoImplicit false

/-! Definition 5.4 (paper p.16). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

open MeasureTheory

/-- Rational competitive target `γ = 0.6` (Definition 5.4, p. 16). -/
def targetGammaQ : ℚ := 6 / 10

/-- Competitive target `γ = 0.6` (Definition 5.4, p. 16). -/
noncomputable def targetGamma : ℝ := (targetGammaQ : ℝ)

/-- Earlier-winner branch conditional coverage `v₁ = 1 - (y * r - Z r) / x` from (6), where
`r = 1 - v` and `y = x + t` (Lemma 4.2, p. 14; Definition 5.4, p. 16). When `x = 0`, the term
`x * G v₁` in `posteriorOp` vanishes by the perspective convention `0 * G (·) = 0`. -/
noncomputable def branchCoverage1 (x t : ℝ) (Z : ℝ → ℝ) (v : ℝ) : ℝ :=
  let r := 1 - v
  let y := x + t
  1 - (y * r - Z r) / x

/-- Non-earlier-winner branch conditional coverage
`v₀ = 1 - ((1 - y) * r + (1 - σ) * Z r) / (1 - x)` from (6), where `r = 1 - v` and `y = x + t`
(Lemma 4.2, p. 14; Definition 5.4, p. 16). -/
noncomputable def branchCoverage0 (x t : ℝ) (Z : ℝ → ℝ) (σ v : ℝ) : ℝ :=
  let r := 1 - v
  let y := x + t
  1 - ((1 - y) * r + (1 - σ) * Z r) / (1 - x)

/-- Posterior expectation operator `P_σ G v = x * G v₁ + (1 - x) * G v₀` with `v₁, v₀` from (6)
(Definition 5.4, p. 16). When `x = 0`, `0 * G v₁ = 0` holds identically in `ℝ`, matching the
perspective convention `0 * G (·) = 0`. -/
noncomputable def posteriorOp (x t : ℝ) (Z : ℝ → ℝ) (σ : ℝ) (G : ℝ → ℝ) (v : ℝ) : ℝ :=
  x * G (branchCoverage1 x t Z v) + (1 - x) * G (branchCoverage0 x t Z σ v)

/-- Pointwise local score `S_σ` with target ratio `γ` (eq. (11), Definition 5.4, p. 16) for key
class `τ : Fin 4`, old rival bit `eA : Fin 2`, new rival bit `eB : Fin 2`, predecessor mass `x`,
selection probability `t`, control `Z`, old exposure `q`, old independent coverage `X`, benchmark
probability `b`, future coefficient `s`, relevance bit `σ`, and conditional coverage `v`.
Here `q' = min Q (q + σ t)`, `X' = X + σ t (1 - X)`, `a = a_q`, `a' = a_{q'}`, `F_A = F_{τ, eA, q}`,
and `G_B = F_{τ, eB, q'}`. -/
noncomputable def localScoreWithGamma (γ : ℝ) (T : CostTable) (τ : Fin 4)
    (eA eB : Fin 2) (x t : ℝ) (Z : ℝ → ℝ) (q X b s σ v : ℝ) : ℝ :=
  let qNew := exposureUpdate q t σ
  let xNew := indepCoverageUpdate X t σ
  let a := T.evalBaseline q
  let aNew := T.evalBaseline qNew
  σ * (Z (1 - v) - γ * b) +
    (b + s) * (T.eval τ eA q v - a * X) -
    s * (posteriorOp x t Z σ (T.eval τ eB qNew) v - aNew * xNew)

/-- Pointwise local score `S_σ` at `γ = 0.6` (`targetGamma`) (eq. (11), Definition 5.4, p. 16). -/
noncomputable def localScore (T : CostTable) (τ : Fin 4)
    (eA eB : Fin 2) (x t : ℝ) (Z : ℝ → ℝ) (q X b s σ v : ℝ) : ℝ :=
  localScoreWithGamma targetGamma T τ eA eB x t Z q X b s σ v

/-- Rival bit `I_B = 1[B ≺ i] ∈ Fin 2` of rival `B : WithPhantom V` relative to vertex `i : V`
under base permanent order `π`, base keys `θ`, and phantom key `θ_ph` (Section 5.2, p. 16). -/
noncomputable def rivalIndicatorWithPhantom {V : Type*} [Fintype V]
    (π : PermanentOrder V) (θ : V → ℝ) (θ_ph : ℝ) (B : WithPhantom V) (i : V) : Fin 2 :=
  open Classical in
  if rivalPrecedes π θ θ_ph B i then 1 else 0

/-- Test value `T_B(b, s)` with target ratio `γ` computed from expected gain `expGain = 𝔼[Z(1 - v)]`,
old rival expected costs `expOldCost A = 𝔼[F_A(v)]`, and new rival expected posterior costs
`expNewCost B = 𝔼[P_σ G_B(v)]` (Definition 5.4, p. 16). -/
noncomputable def testValueFromExpWithGamma (γ : ℝ) (T : CostTable) {Rival : Type*}
    (rivals : Finset Rival) (hr : rivals.Nonempty)
    (q X t b s σ : ℝ)
    (expGain : ℝ) (expOldCost expNewCost : Rival → ℝ) (B : Rival) : ℝ :=
  let qNew := exposureUpdate q t σ
  let xNew := indepCoverageUpdate X t σ
  let a := T.evalBaseline q
  let aNew := T.evalBaseline qNew
  σ * (expGain - γ * b) +
    (b + s) * (rivals.sup' hr expOldCost - a * X) -
    s * (expNewCost B - aNew * xNew)

/-- Test value `T_B(b, s)` at `γ = 0.6` (`targetGamma`) computed from expectations
(Definition 5.4, p. 16). -/
noncomputable def testValueFromExp (T : CostTable) {Rival : Type*}
    (rivals : Finset Rival) (hr : rivals.Nonempty)
    (q X t b s σ : ℝ)
    (expGain : ℝ) (expOldCost expNewCost : Rival → ℝ) (B : Rival) : ℝ :=
  testValueFromExpWithGamma targetGamma T rivals hr q X t b s σ expGain expOldCost expNewCost B

/-- Expected gain `𝔼[Z(1 - v)]` at level `w` of a selection-layer state `st` for vertex `i` and
control family `Z` (Definition 5.4, p. 16). -/
noncomputable def stateExpectedGain {n : ℕ} (st : SelectionState n)
    (i : Option (Fin n)) (w : ℝ) (Z : PermanentOrder (Option (Fin n)) → ℝ → ℝ) : ℝ :=
  letI := st.instMeasurableSpace
  ∫ ω : st.Ω, Z (st.order ω) (1 - st.condCoverage i w ω) ∂st.μ

/-- Expected posterior cost `𝔼[P_σ G_B(v)]` at level `w` of a selection-layer state `st` for
vertex `i`, selection vector `d`, control family `Z`, exposure `q`, relevance bit `σ`, and new
rival `B` (Definition 5.4, p. 16). -/
noncomputable def statePosteriorExpectedCost {n : ℕ} (T : CostTable) (st : SelectionState n)
    (q : ℝ) (i : Option (Fin n)) (w : ℝ)
    (d : Option (Fin n) → ℝ) (Z : PermanentOrder (Option (Fin n)) → ℝ → ℝ)
    (σ : ℝ) (B : OfflineWithPhantom n) : ℝ :=
  letI := st.instMeasurableSpace
  let t := d i
  let qNew := exposureUpdate q t σ
  ∫ p : st.Ω × ℝ,
    posteriorOp (alg1PredMass d (st.order p.1) i) t (Z (st.order p.1)) σ
      (fun u => T.eval ((st.order p.1).keyClass i) (st.rivalIndicator i B p) qNew u)
      (st.condCoverage i w p.1)
    ∂st.withPhantomMeasure

/-- Expected local score `𝔼[S_σ]` at level `w` of a selection-layer state `st` for old rival `A`
and new rival `B`, with target ratio `γ` (eq. (11), Definition 5.4, p. 16). -/
noncomputable def stateExpectedLocalScoreWithGamma {n : ℕ} (γ : ℝ) (T : CostTable)
    (st : SelectionState n) (q X : ℝ) (i : Option (Fin n)) (w : ℝ)
    (d : Option (Fin n) → ℝ) (Z : PermanentOrder (Option (Fin n)) → ℝ → ℝ)
    (b s σ : ℝ) (A B : OfflineWithPhantom n) : ℝ :=
  letI := st.instMeasurableSpace
  ∫ p : st.Ω × ℝ,
    localScoreWithGamma γ T ((st.order p.1).keyClass i)
      (st.rivalIndicator i A p) (st.rivalIndicator i B p)
      (alg1PredMass d (st.order p.1) i) (d i) (Z (st.order p.1))
      q X b s σ (st.condCoverage i w p.1)
    ∂st.withPhantomMeasure

/-- Expected local score `𝔼[S_σ]` at `γ = 0.6` for a selection-layer state `st` at level `w`
(eq. (11), Definition 5.4, p. 16). -/
noncomputable def stateExpectedLocalScore {n : ℕ} (T : CostTable)
    (st : SelectionState n) (q X : ℝ) (i : Option (Fin n)) (w : ℝ)
    (d : Option (Fin n) → ℝ) (Z : PermanentOrder (Option (Fin n)) → ℝ → ℝ)
    (b s σ : ℝ) (A B : OfflineWithPhantom n) : ℝ :=
  stateExpectedLocalScoreWithGamma targetGamma T st q X i w d Z b s σ A B

/-- Test value `T_B(b, s)` with target ratio `γ` at level `w` of a selection-layer state `st`
for vertex `i`, exposure statistics `(q, X)`, selection vector `d`, control family `Z`, relevance
bit `σ`, and new rival `B` (Definition 5.4, p. 16). -/
noncomputable def stateTestValueWithGamma {n : ℕ} (γ : ℝ) (T : CostTable)
    (st : SelectionState n) (q X : ℝ) (i : Option (Fin n)) (w : ℝ)
    (d : Option (Fin n) → ℝ) (Z : PermanentOrder (Option (Fin n)) → ℝ → ℝ)
    (b s σ : ℝ) (B : OfflineWithPhantom n) : ℝ :=
  testValueFromExpWithGamma γ T (rivalsOf i)
    ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
    q X (d i) b s σ
    (stateExpectedGain st i w Z)
    (fun A => rivalExpectedCost T st q i w A)
    (fun rival => statePosteriorExpectedCost T st q i w d Z σ rival)
    B

/-- Test value `T_B(b, s)` at `γ = 0.6` for a selection-layer state `st` at level `w`
(Definition 5.4, p. 16). -/
noncomputable def stateTestValue {n : ℕ} (T : CostTable)
    (st : SelectionState n) (q X : ℝ) (i : Option (Fin n)) (w : ℝ)
    (d : Option (Fin n) → ℝ) (Z : PermanentOrder (Option (Fin n)) → ℝ → ℝ)
    (b s σ : ℝ) (B : OfflineWithPhantom n) : ℝ :=
  stateTestValueWithGamma targetGamma T st q X i w d Z b s σ B

/-- Passing predicate for test `(b, s, σ)` at level `w` of selection-layer state `st` with
target ratio `γ`: `T_B(b, s) ≥ 0` for every rival `B ∈ rivalsOf i` (Definition 5.4, p. 16). -/
def stateTestPassesWithGamma {n : ℕ} (γ : ℝ) (T : CostTable)
    (st : SelectionState n) (q X : ℝ) (i : Option (Fin n)) (w : ℝ)
    (d : Option (Fin n) → ℝ) (Z : PermanentOrder (Option (Fin n)) → ℝ → ℝ)
    (b s σ : ℝ) : Prop :=
  ∀ B ∈ rivalsOf i, 0 ≤ stateTestValueWithGamma γ T st q X i w d Z b s σ B

/-- Passing predicate for test `(b, s, σ)` at `γ = 0.6` for a selection-layer state `st` at
level `w` (Definition 5.4, p. 16). -/
def stateTestPasses {n : ℕ} (T : CostTable)
    (st : SelectionState n) (q X : ℝ) (i : Option (Fin n)) (w : ℝ)
    (d : Option (Fin n) → ℝ) (Z : PermanentOrder (Option (Fin n)) → ℝ → ℝ)
    (b s σ : ℝ) : Prop :=
  stateTestPassesWithGamma targetGamma T st q X i w d Z b s σ

/-- Expected gain `𝔼[Z(1 - v)]` under i.i.d. `Uniform([0, 1])` keys `θ ~ keyMeasure V` together
with an independent `Uniform([0, 1])` phantom key `θ_ph` (`keyMeasureWithPhantom V`), inducing
base permanent order `π = permanentOrderOfKeys θ`, extended permanent order
`π_ext = extendedPermanentOrder θ θ_ph`, and conditional coverage laws `v ~ ν π_ext`
(Section 5.2 & Definition 5.4, p. 16). -/
noncomputable def lawExpectedGain {V : Type*} [Fintype V]
    (Z : PermanentOrder V → ℝ → ℝ)
    (ν : PermanentOrder (WithPhantom V) → Measure ℝ) : ℝ :=
  ∫ p : (V → ℝ) × ℝ,
    (let π := permanentOrderOfKeys p.1
     let πExt := extendedPermanentOrder p.1 p.2
     ∫ v : ℝ, Z π (1 - v) ∂(ν πExt))
    ∂(keyMeasureWithPhantom V)

/-- Expected old cost `𝔼[F_A(v)]` for rival `A : WithPhantom V` under `keyMeasureWithPhantom V`
and conditional coverage laws `ν` indexed by the phantom-extended permanent order
`π_ext = extendedPermanentOrder p.1 p.2` (Section 5.2 & Definition 5.4, p. 16). -/
noncomputable def lawRivalExpectedCost {V : Type*} [Fintype V]
    (T : CostTable) (q : ℝ) (i : V)
    (ν : PermanentOrder (WithPhantom V) → Measure ℝ)
    (A : WithPhantom V) : ℝ :=
  ∫ p : (V → ℝ) × ℝ,
    (let π := permanentOrderOfKeys p.1
     let πExt := extendedPermanentOrder p.1 p.2
     ∫ v : ℝ,
       T.eval (π.keyClass i) (rivalIndicatorWithPhantom π p.1 p.2 A i) q v
       ∂(ν πExt))
    ∂(keyMeasureWithPhantom V)

/-- Expected posterior cost `𝔼[P_σ G_B(v)]` for new rival `B : WithPhantom V` under
`keyMeasureWithPhantom V` and conditional coverage laws `ν` indexed by the phantom-extended
permanent order `π_ext = extendedPermanentOrder p.1 p.2` (Section 5.2 & Definition 5.4, p. 16). -/
noncomputable def lawPosteriorExpectedCost {V : Type*} [Fintype V]
    (T : CostTable) (q : ℝ) (i : V) (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ)
    (ν : PermanentOrder (WithPhantom V) → Measure ℝ) (σ : ℝ) (B : WithPhantom V) : ℝ :=
  let t := d i
  let qNew := exposureUpdate q t σ
  ∫ p : (V → ℝ) × ℝ,
    (let π := permanentOrderOfKeys p.1
     let πExt := extendedPermanentOrder p.1 p.2
     ∫ v : ℝ,
       posteriorOp (alg1PredMass d π i) t (Z π) σ
         (fun u => T.eval (π.keyClass i) (rivalIndicatorWithPhantom π p.1 p.2 B i) qNew u)
         v
       ∂(ν πExt))
    ∂(keyMeasureWithPhantom V)

/-- Expected local score `𝔼[S_σ]` with target ratio `γ` for old rival `A` and new rival `B`
under `keyMeasureWithPhantom V` and conditional coverage laws `ν` indexed by the phantom-extended
permanent order `π_ext = extendedPermanentOrder p.1 p.2`
(eq. (11), Section 5.2 & Definition 5.4, p. 16). -/
noncomputable def lawExpectedLocalScoreWithGamma {V : Type*} [Fintype V]
    (γ : ℝ) (T : CostTable) (i : V) (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ)
    (q X : ℝ) (ν : PermanentOrder (WithPhantom V) → Measure ℝ) (b s σ : ℝ)
    (A B : WithPhantom V) : ℝ :=
  ∫ p : (V → ℝ) × ℝ,
    (let π := permanentOrderOfKeys p.1
     let πExt := extendedPermanentOrder p.1 p.2
     ∫ v : ℝ,
       localScoreWithGamma γ T (π.keyClass i)
         (rivalIndicatorWithPhantom π p.1 p.2 A i)
         (rivalIndicatorWithPhantom π p.1 p.2 B i)
         (alg1PredMass d π i) (d i) (Z π) q X b s σ v
       ∂(ν πExt))
    ∂(keyMeasureWithPhantom V)

/-- Expected local score `𝔼[S_σ]` at `γ = 0.6` under `keyMeasureWithPhantom V` and conditional
coverage laws `ν` indexed by the phantom-extended permanent order
(eq. (11), Section 5.2 & Definition 5.4, p. 16). -/
noncomputable def lawExpectedLocalScore {V : Type*} [Fintype V]
    (T : CostTable) (i : V) (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ)
    (q X : ℝ) (ν : PermanentOrder (WithPhantom V) → Measure ℝ) (b s σ : ℝ)
    (A B : WithPhantom V) : ℝ :=
  lawExpectedLocalScoreWithGamma targetGamma T i d Z q X ν b s σ A B

/-- Test value `T_B(b, s)` with target ratio `γ` under `keyMeasureWithPhantom V` and conditional
coverage laws `ν` indexed by the phantom-extended permanent order
(Section 5.2 & Definition 5.4, p. 16). -/
noncomputable def lawTestValueWithGamma {V : Type*} [Fintype V] [DecidableEq V]
    (γ : ℝ) (T : CostTable) (i : V) (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ)
    (q X : ℝ) (ν : PermanentOrder (WithPhantom V) → Measure ℝ) (b s σ : ℝ)
    (B : WithPhantom V) : ℝ :=
  testValueFromExpWithGamma γ T (rivalsOf i)
    ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
    q X (d i) b s σ
    (lawExpectedGain Z ν)
    (fun A => lawRivalExpectedCost T q i ν A)
    (fun rival => lawPosteriorExpectedCost T q i d Z ν σ rival)
    B

/-- Test value `T_B(b, s)` at `γ = 0.6` under `keyMeasureWithPhantom V` and conditional coverage
laws `ν` indexed by the phantom-extended permanent order
(Section 5.2 & Definition 5.4, p. 16). -/
noncomputable def lawTestValue {V : Type*} [Fintype V] [DecidableEq V]
    (T : CostTable) (i : V) (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ)
    (q X : ℝ) (ν : PermanentOrder (WithPhantom V) → Measure ℝ) (b s σ : ℝ)
    (B : WithPhantom V) : ℝ :=
  lawTestValueWithGamma targetGamma T i d Z q X ν b s σ B

/-- Passing predicate for test `(b, s, σ)` with target ratio `γ` under `keyMeasureWithPhantom V`
and conditional coverage laws `ν` indexed by the phantom-extended permanent order:
`T_B(b, s) ≥ 0` for every rival `B ∈ rivalsOf i` (Section 5.2 & Definition 5.4, p. 16). -/
def lawTestPassesWithGamma {V : Type*} [Fintype V] [DecidableEq V]
    (γ : ℝ) (T : CostTable) (i : V) (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ)
    (q X : ℝ) (ν : PermanentOrder (WithPhantom V) → Measure ℝ) (b s σ : ℝ) : Prop :=
  ∀ B ∈ rivalsOf i, 0 ≤ lawTestValueWithGamma γ T i d Z q X ν b s σ B

/-- Passing predicate for test `(b, s, σ)` at `γ = 0.6` under `keyMeasureWithPhantom V` and
conditional coverage laws `ν` indexed by the phantom-extended permanent order
(Section 5.2 & Definition 5.4, p. 16). -/
def lawTestPasses {V : Type*} [Fintype V] [DecidableEq V]
    (T : CostTable) (i : V) (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ)
    (q X : ℝ) (ν : PermanentOrder (WithPhantom V) → Measure ℝ) (b s σ : ℝ) : Prop :=
  lawTestPassesWithGamma targetGamma T i d Z q X ν b s σ

/-- Admissibility condition for benchmark probability `b` and future coefficient `s`
(Definition 5.4, p. 16): `b ∈ [0, 1]` and `s ∈ [0, 1 - b]`. -/
def ValidBenchmarkCoeffs (b s : ℝ) : Prop :=
  0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 - b

/-- Admissibility condition for relevance bit `σ ∈ {0, 1}` (Definition 5.4, p. 16). -/
def IsRelevanceBit (σ : ℝ) : Prop :=
  σ = 0 ∨ σ = 1

/-- A test `(b, s, σ)` is terminal when `s = 0` (Definition 5.4, p. 16). -/
def IsTerminalTest (s : ℝ) : Prop :=
  s = 0

/-- A test `(b, s, σ)` is a continuation test when `s = 1 - b` (Definition 5.4, p. 16). -/
def IsContinuationTest (b s : ℝ) : Prop :=
  s = 1 - b

/-- A test `(b, s, σ)` is marked when `σ = 1` (the arrival is relevant at this level)
(Definition 5.4, p. 16). -/
def IsMarkedTest (σ : ℝ) : Prop :=
  σ = 1

/-- A test `(b, s, σ)` is unmarked when `σ = 0` (the arrival is irrelevant at this level)
(Definition 5.4, p. 16). -/
def IsUnmarkedTest (σ : ℝ) : Prop :=
  σ = 0

end UL
