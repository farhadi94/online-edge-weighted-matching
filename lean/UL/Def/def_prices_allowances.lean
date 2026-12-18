import Mathlib
import UL.Def.def_rounded_thresholds
import UL.Def.def_4_1
import UL.Def.def_5_4
import UL.Def.def_5_7
import UL.Def.def_sec7_constants
import UL.Def.def_count_region
set_option autoImplicit false

/-! Prices, allowances, and pair inequalities (paper p.27). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

open MeasureTheory

/-- Admissibility of an auxiliary price `p = p_k(t) ∈ [0, t / M]` with `M = sec7M = 0.66`
(Section 8.4, p. 27). -/
noncomputable def ValidAuxPrice (t p : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ t / sec7M

/-- Nonnegativity of an auxiliary allowance `f = f_k ≥ 0` (Section 8.4, p. 27). -/
def ValidAuxAllowance (f : ℝ) : Prop :=
  0 ≤ f

/-- A real-valued function `g : ℝ → ℝ` is affine in `t` on the closed interval `[t₀, t₁]`
(Section 8.4, p. 27). -/
def IsAffineOn (t₀ t₁ : ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, ∀ t ∈ Set.Icc t₀ t₁, g t = a * t + b

/-- A `t`-parameterized rival list `r : ℝ → List ℝ` is affine in `t` on `[t₀, t₁]` if every
zero-padded entry `t ↦ (r t).getD l 0` is affine on `[t₀, t₁]` (Section 8.4, p. 27). -/
def IsAffineListOn (t₀ t₁ : ℝ) (r : ℝ → List ℝ) : Prop :=
  ∀ l : ℕ, IsAffineOn t₀ t₁ (fun t => (r t).getD l 0)

/-- Average price `p̄ = ∑ k ∈ s, λ_k * p_k` over an index set `s`
(Section 8.4, eq. (25), p. 27). -/
def avgPrice {K : Type*} (s : Finset K) (lam p : K → ℝ) : ℝ :=
  ∑ k ∈ s, lam k * p k

/-- `ℓ₁` distance `‖r₁ - r₂‖₁` between two rival lists after padding the shorter list with zeros
(Section 8.4, p. 27). -/
noncomputable def listL1Dist (r₁ r₂ : List ℝ) : ℝ :=
  ∑ l ∈ Finset.range (max r₁.length r₂.length), |r₁.getD l 0 - r₂.getD l 0|

/-- Normalized distance `d_{ik} = ‖r^i - r^k‖₁ / 12` (after padding by zeros) between two
auxiliary rival lists (Section 8.4, p. 27). -/
noncomputable def rivalListDist (r₁ r₂ : List ℝ) : ℝ :=
  listL1Dist r₁ r₂ / 12

/-- Euclidean inner product `u · v = u₁ * v₁ + u₂ * v₂` on `ℝ × ℝ`. -/
def pairDot (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2 * v.2

/-- Passing predicate for test `(b, s, σ)` with target ratio `γ` and surplus `surplus` under
`keyMeasureWithPhantom V` and conditional coverage laws `ν` indexed by the phantom-extended
permanent order: `T_B(b, s) ≥ surplus` for every new rival `B ∈ rivalsOf i`
(Definitions 5.4 and 8.4, eq. (23), pp. 16, 27). -/
def lawTestPassesWithSurplus {V : Type*} [Fintype V] [DecidableEq V]
    (γ : ℝ) (T : CostTable) (i : V) (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ)
    (q X : ℝ) (ν : PermanentOrder (WithPhantom V) → Measure ℝ) (b s σ surplus : ℝ) : Prop :=
  ∀ B ∈ rivalsOf i, surplus ≤ lawTestValueWithGamma γ T i d Z q X ν b s σ B

/-- Passing on the mesh with target ratio `γ` and `X`-dependent surplus `surplus : ℝ → ℝ`
(Definitions 5.7 and 8.4, eq. (23), pp. 18, 27). -/
def meshTestPassesWithSurplusWithGamma {V : Type*} [Fintype V] [DecidableEq V]
    (γ : ℝ) (T : CostTable) (i : V) (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ)
    (b s σ : ℝ) (surplus : ℝ → ℝ) : Prop :=
  ∀ q ∈ Set.Icc (0 : ℝ) exposureCap,
    ∀ X ∈ Set.Icc (exposureLower q) (exposureUpper q),
      ∀ ν : PermanentOrder (WithPhantom V) → Measure ℝ,
        (∀ πExt : PermanentOrder (WithPhantom V), IsMeshLawFor q X (ν πExt)) →
        lawTestPassesWithSurplus γ T i d Z q X ν b s σ (surplus X)

/-- Passing on the mesh at `γ = 0.6` (`targetGamma`) with `X`-dependent surplus
`surplus : ℝ → ℝ` (Definitions 5.7 and 8.4, eq. (23), pp. 18, 27). -/
def meshTestPassesWithSurplus {V : Type*} [Fintype V] [DecidableEq V]
    (T : CostTable) (i : V) (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ)
    (b s σ : ℝ) (surplus : ℝ → ℝ) : Prop :=
  meshTestPassesWithSurplusWithGamma targetGamma T i d Z b s σ surplus

/-- Selection profile on `Option (Fin m)` formed from tested vertex `none` (weight `t`) and
rival list `r` padded with zeros to length `m` at `some j` (Section 8.4, p. 27). -/
def rivalProfile (t : ℝ) (r : List ℝ) (m : ℕ) : Option (Fin m) → ℝ
  | none => t
  | some j => r.getD j.1 0

/-- Marked continuation test (23) on auxiliary list `r` with price `p`, allowance `f`,
tested selection probability `t`, and smoothing parameter `η`, verified in the mesh-test sense
(Definition 5.7) with control `Z_η` (`smoothedControl`) across all zero-padded rival lengths
`m ≥ r.length`: `𝔼[S_1(p)] ≥ f * t * (1 - X)` (Section 8.4, eq. (23), p. 27). -/
def AuxListTestPassesWithEta (T : CostTable) (η t p f : ℝ) (r : List ℝ) : Prop :=
  ∀ m : ℕ, r.length ≤ m →
    let d := rivalProfile t r m
    meshTestPassesWithSurplus T (none : Option (Fin m)) d
      (fun π => smoothedControl t (alg1PredMass d π none) η)
      p (1 - p) 1 (fun X => f * t * (1 - X))

/-- Marked continuation test (23) on auxiliary list `r` using the Section 7.1 tabulated smoothing
parameter `η = sec7Eta t` (Section 8.4, eq. (23), p. 27). -/
noncomputable def AuxListTestPasses (T : CostTable) (t p f : ℝ) (r : List ℝ) : Prop :=
  AuxListTestPassesWithEta T (sec7Eta t) t p f r

/-- Price inequality (24) for coefficient map `L`, selection probability `t`, parameter pairs
`zᵢ, zₖ`, demand vectors `Dᵢ, Dₖ`, and prices `pᵢ, pₖ`:
`2 * t + L(zᵢ) · Dₖ + L(zₖ) · Dᵢ ≤ pᵢ + pₖ` (Section 8.4, eq. (24), p. 27). -/
def PriceIneq (L : ℝ × ℝ → ℝ × ℝ) (t : ℝ) (zᵢ zₖ Dᵢ Dₖ : ℝ × ℝ) (pᵢ pₖ : ℝ) : Prop :=
  2 * t + pairDot (L zᵢ) Dₖ + pairDot (L zₖ) Dᵢ ≤ pᵢ + pₖ

/-- Price inequality (24) specialized to rounded pairs `i, k : ℝ × ℝ`, count region `reg`,
moving-threshold parameters `(g, ν, wbar)`, case `c`, and selection probability `t`
(Section 8.4, eq. (24), p. 27). -/
noncomputable def RoundedPriceIneq (g ν wbar : ℝ) (c : RoundedCase)
    (reg : CountRegion) (t : ℝ) (i k : ℝ × ℝ) (pᵢ pₖ : ℝ) : Prop :=
  PriceIneq reg.L t
    (roundedZ g ν wbar c i t) (roundedZ g ν wbar c k t)
    (roundedD g ν wbar c i t) (roundedD g ν wbar c k t)
    pᵢ pₖ

/-- Fee inequality (26) for selection probability `t`, auxiliary lists `rᵢ, rₖ`, prices
`pᵢ, pₖ`, and allowances `fᵢ, fₖ`:
`d_{ik} * |pᵢ / t - pₖ / t| ≤ 3 * min fᵢ fₖ * max (1 / 2) (1 - t / M)`
with `d_{ik} = ‖rᵢ - rₖ‖₁ / 12` and `M = sec7M = 0.66` (Section 8.4, eq. (26), p. 27). -/
noncomputable def FeeIneq (t : ℝ) (rᵢ rₖ : List ℝ) (pᵢ pₖ fᵢ fₖ : ℝ) : Prop :=
  rivalListDist rᵢ rₖ * |pᵢ / t - pₖ / t| ≤
    3 * min fᵢ fₖ * max (1 / 2 : ℝ) (1 - t / sec7M)

/-- Fee inequality (26) specialized to rounded pairs `i, k : ℝ × ℝ` with auxiliary lists
`roundedRList g ν wbar c i t` and `roundedRList g ν wbar c k t`
(Section 8.4, eq. (26), p. 27). -/
noncomputable def RoundedFeeIneq (g ν wbar : ℝ) (c : RoundedCase) (t : ℝ)
    (i k : ℝ × ℝ) (pᵢ pₖ fᵢ fₖ : ℝ) : Prop :=
  FeeIneq t (roundedRList g ν wbar c i t) (roundedRList g ν wbar c k t) pᵢ pₖ fᵢ fₖ

/-- A smoothing parameter `η` agrees with the Section 7.1 closed-band table on `[t₀, t₁]`:
for every `t ∈ [t₀, t₁]`, there is a band `j : Fin 8` whose closed range contains `t` and whose
smoothing parameter equals `η`. Thus `[t₀, t₁]` does not cross a smoothing breakpoint
(`0.02`, `0.05`, `0.08`), takes the constant smoothing parameter of the segment on its interior,
and permits the selected segment's value (right- or left-band) at a smoothing breakpoint endpoint
(Section 7.1, p. 20; Appendix A.1, p. 34; Appendix A.4, p. 36). -/
def IsSegmentEta (t₀ t₁ η : ℝ) : Prop :=
  ∀ t ∈ Set.Icc t₀ t₁, ∃ j : Fin 8, sec7BandClosed j t ∧ η = ((sec7Table j).eta : ℝ)

/-- Full prices-and-allowances certificate conditions on a count region `reg` for triple
`(g, ν, wbar)`, case `c`, certified interval `[t₀, t₁]`, segment smoothing parameter `η`,
set `possible` of possible rounded pairs, and co-occurrence relation `coOccur`
(Section 8.4, eqs. (23), (24), (26), p. 27; Appendix A.1, p. 34; Appendix A.4, p. 36).
The smoothing parameter `η` is constant on `[t₀, t₁]` in the sense of `IsSegmentEta` (so it does
not cross `0.02`, `0.05`, or `0.08` and uses the segment's own band value at a breakpoint
endpoint), and both the price inequality (24) and the fee inequality (26) are restricted to
co-occurring pairs (with (24) also including all diagonal pairs `i = k`). -/
def ValidRoundedPricesAndAllowances (T : CostTable) (g ν wbar : ℝ) (c : RoundedCase)
    (reg : CountRegion) (t₀ t₁ η : ℝ) (possible : Set (ℝ × ℝ))
    (coOccur : (ℝ × ℝ) → (ℝ × ℝ) → Prop)
    (p : (ℝ × ℝ) → ℝ → ℝ) (f : (ℝ × ℝ) → ℝ) : Prop :=
  reg.Valid ⟨g, ν, wbar⟩ ∧
  0 ≤ t₀ ∧ t₀ ≤ t₁ ∧ t₁ ≤ sec7M ∧
  IsSegmentEta t₀ t₁ η ∧
  (∀ k ∈ possible,
    ValidAuxAllowance (f k) ∧
    IsAffineOn t₀ t₁ (p k) ∧
    IsAffineListOn t₀ t₁ (roundedRList g ν wbar c k) ∧
    (∀ t ∈ Set.Icc t₀ t₁,
      ValidAuxPrice t (p k t) ∧
      (∀ w ∈ roundedRList g ν wbar c k t, 0 ≤ w) ∧
      (0 < t → AuxListTestPassesWithEta T η t (p k t) (f k) (roundedRList g ν wbar c k t)))) ∧
  (∀ t ∈ Set.Icc t₀ t₁, ∀ i ∈ possible, ∀ k ∈ possible,
    (i = k ∨ coOccur i k) →
    RoundedPriceIneq g ν wbar c reg t i k (p i t) (p k t)) ∧
  (∀ t ∈ Set.Icc t₀ t₁, 0 < t → ∀ i ∈ possible, ∀ k ∈ possible,
    i ≠ k → coOccur i k →
    RoundedFeeIneq g ν wbar c t i k (p i t) (p k t) (f i) (f k))

end UL
