import Mathlib
import UL.Def.def_4_1
import UL.Def.def_4_1_order
import UL.Def.def_5_2
import UL.Def.def_rival_list
set_option autoImplicit false

namespace UL

namespace ClmA4LocatingRoundedLists

/-- Upper threshold `M = 0.66` on selection probabilities. -/
noncomputable def M_const : ℝ := 66 / 100

/-- Lower benchmark ratio `δ = 0.49`. -/
noncomputable def delta_const : ℝ := 49 / 100

/-- Grid mesh size `ω = 1 / 2^m`. -/
noncomputable def omega (m : ℕ) : ℝ := 1 / (2 : ℝ) ^ m

/-- Predicate that `x` is an integer multiple of `ω`. -/
def isGridMult (ω x : ℝ) : Prop := ∃ z : ℤ, x = (z : ℝ) * ω

/-- Rounding a real number `y` to a neighboring multiple of `ω` using threshold `ϑ ∈ [0, 1)`. -/
noncomputable def roundCoord (ω y ϑ : ℝ) : ℝ :=
  if ϑ < Int.fract (y / ω) then ((Int.floor (y / ω) : ℝ) + 1) * ω
  else (Int.floor (y / ω) : ℝ) * ω

/-- Probability mass of a single rounded value `k` under uniform `ϑ ∈ [0, 1)`. -/
noncomputable def roundCoordProb (ω y k : ℝ) : ℝ :=
  (MeasureTheory.volume {ϑ : ℝ | ϑ ∈ Set.Ico (0 : ℝ) 1 ∧ roundCoord ω y ϑ = k}).toReal

/-- Probability mass `ρ_k` of a rounded pair `k = (k₀, k₁)` under common uniform `ϑ ∈ [0, 1)`. -/
noncomputable def roundPairProb (ω y₀ y₁ : ℝ) (k : ℝ × ℝ) : ℝ :=
  (MeasureTheory.volume {ϑ : ℝ | ϑ ∈ Set.Ico (0 : ℝ) 1 ∧
    roundCoord ω y₀ ϑ = k.1 ∧ roundCoord ω y₁ ϑ = k.2}).toReal

/-- Finite support of `roundPairProb ω y₀ y₁` (pairs of positive probability). -/
noncomputable def roundSupport (ω y₀ y₁ : ℝ) : Finset (ℝ × ℝ) :=
  (({ ((Int.floor (y₀ / ω) : ℝ) * ω, (Int.floor (y₁ / ω) : ℝ) * ω),
      (((Int.floor (y₀ / ω) : ℝ) + 1) * ω, (Int.floor (y₁ / ω) : ℝ) * ω),
      ((Int.floor (y₀ / ω) : ℝ) * ω, ((Int.floor (y₁ / ω) : ℝ) + 1) * ω),
      (((Int.floor (y₀ / ω) : ℝ) + 1) * ω, ((Int.floor (y₁ / ω) : ℝ) + 1) * ω) } :
      Finset (ℝ × ℝ)).filter (fun k => 0 < roundPairProb ω y₀ y₁ k))

/-- Excess `A_c(d) = ∑_j (d_j - c)_+`. -/
noncomputable def excessA {n : ℕ} (d : Fin n → ℝ) (c : ℝ) : ℝ :=
  ∑ j : Fin n, max 0 (d j - c)

/-- Threshold `H` from counts `(n₀, n₁)` by equation (20). -/
noncomputable def rectH (g ν wbar n₀ n₁ : ℝ) : ℝ :=
  (1 + ν - wbar) / ((1 + ν) * g * n₀ + (1 - g) * n₁)

/-- Lower excess `U = 1 - g n₀ H` from counts `(n₀, n₁)`. -/
noncomputable def rectU (g ν wbar n₀ n₁ : ℝ) : ℝ :=
  1 - g * n₀ * rectH g ν wbar n₀ n₁

/-- Upper excess `V = wbar - ν U` from counts `(n₀, n₁)`. -/
noncomputable def rectV (g ν wbar n₀ n₁ : ℝ) : ℝ :=
  wbar - ν * rectU g ν wbar n₀ n₁

/-- Tested vertex's contribution `Δ₀(t) = min(1, t / (gH))` to layer 0. -/
noncomputable def layerDelta0 (g H t : ℝ) : ℝ :=
  min 1 (t / (g * H))

/-- Tested vertex's contribution `Δ₁(t) = min(1, (t - gH)_+ / ((1 - g)H))` to layer 1. -/
noncomputable def layerDelta1 (g H t : ℝ) : ℝ :=
  min 1 (max 0 (t - g * H) / ((1 - g) * H))

/-- Layer-slot indicator `φ_l(y) = min(1, (y - l + 1)_+)` for `l ≥ 1`. -/
noncomputable def phiList (l : ℕ) (y : ℝ) : ℝ :=
  min 1 (max 0 (y - (l : ℝ) + 1))

/-- Worst-case rival list `r^*_l` from (22), with `r^*_0 = 0` and `l ≥ 1` entries. -/
noncomputable def rStar (g H V t y₀ y₁ : ℝ) (l : ℕ) : ℝ :=
  if l = 0 then 0
  else (if l = 1 then V - max 0 (t - H) else 0) +
    H * (g * phiList l y₀ + (1 - g) * phiList l y₁)

/-- Demand discrepancy vector `D(t, z) = ((t - gH)_+ - tU, (t - H)_+ - tV)`. -/
noncomputable def Dvec (g H U V t : ℝ) : ℝ × ℝ :=
  (max 0 (t - g * H) - t * U, max 0 (t - H) - t * V)

/-- Rounded threshold `H_k` in case `c ∈ {0, 1, 2, 3}` (Section 8.4 table). -/
noncomputable def Hk (g ν wbar t : ℝ) (c : Fin 4) (k : ℝ × ℝ) : ℝ :=
  if c = 0 then (1 + ν - wbar - (1 + ν) * t) / ((1 + ν) * g * k.1 + (1 - g) * k.2)
  else if c = 1 then (1 + ν - wbar - t) / ((1 + ν) * g * k.1 + (1 - g) * k.2 + ν * g)
  else if c = 2 then (1 + ν - wbar) / ((1 + ν) * g * k.1 + (1 - g) * k.2 + 1 + ν * g)
  else (1 - t) / (g * k.1 + (1 - g) * k.2)

/-- Hinge `J_{k0} = 1[case ≥ 1](t - g H_k)`. -/
noncomputable def Jk0 (g ν wbar t : ℝ) (c : Fin 4) (k : ℝ × ℝ) : ℝ :=
  if 1 ≤ (c : ℕ) then t - g * Hk g ν wbar t c k else 0

/-- Hinge `J_{k1} = 1[case ≥ 2](t - H_k)`. -/
noncomputable def Jk1 (g ν wbar t : ℝ) (c : Fin 4) (k : ℝ × ℝ) : ℝ :=
  if 2 ≤ (c : ℕ) then t - Hk g ν wbar t c k else 0

/-- Auxiliary lower excess `U_k = 1 - g H_k k₀ - t + J_{k0}`. -/
noncomputable def Uk (g ν wbar t : ℝ) (c : Fin 4) (k : ℝ × ℝ) : ℝ :=
  1 - g * Hk g ν wbar t c k * k.1 - t + Jk0 g ν wbar t c k

/-- Auxiliary upper excess `V_k = wbar - ν U_k`. -/
noncomputable def Vk (g ν wbar t : ℝ) (c : Fin 4) (k : ℝ × ℝ) : ℝ :=
  wbar - ν * Uk g ν wbar t c k

/-- Auxiliary parameter pair `z_k = (H_k, U_k)`. -/
noncomputable def zk (g ν wbar t : ℝ) (c : Fin 4) (k : ℝ × ℝ) : ℝ × ℝ :=
  (Hk g ν wbar t c k, Uk g ν wbar t c k)

/-- Auxiliary discrepancy vector `D_k = (J_{k0} - t U_k, J_{k1} - t V_k)`. -/
noncomputable def Dk (g ν wbar t : ℝ) (c : Fin 4) (k : ℝ × ℝ) : ℝ × ℝ :=
  (Jk0 g ν wbar t c k - t * Uk g ν wbar t c k, Jk1 g ν wbar t c k - t * Vk g ν wbar t c k)

/-- Auxiliary rival list `r^k_l` (with `r^k_0 = 0` and `l ≥ 1` entries). -/
noncomputable def rk (g ν wbar t : ℝ) (c : Fin 4) (k : ℝ × ℝ) (l : ℕ) : ℝ :=
  if l = 0 then 0
  else (if l = 1 then (if (c : ℕ) ≤ 2 then Vk g ν wbar t c k - Jk1 g ν wbar t c k else 0) else 0) +
    Hk g ν wbar t c k * (g * phiList l k.1 + (1 - g) * phiList l k.2)

/-- Distance `d_{ik} = ‖r^i - r^k‖₁ / 12`. -/
noncomputable def listDist (r₁ r₂ : ℕ → ℝ) : ℝ :=
  (∑' l : ℕ, |r₁ l - r₂ l|) / 12

/-- Affine function on `ℝ × ℝ`. -/
def isAffine2 (f : ℝ × ℝ → ℝ) : Prop :=
  ∃ c₀ c₁ c₂ : ℝ, ∀ z : ℝ × ℝ, f z = c₀ + c₁ * z.1 + c₂ * z.2

/-- Affine function on an interval `[l, r]`. -/
def isAffine1On (f : ℝ → ℝ) (l r : ℝ) : Prop :=
  ∃ a b : ℝ, ∀ t ∈ Set.Icc l r, f t = a * t + b

/-- Price curve `B(t) = max{δt, t + L(z) · D(t, z)}` from (21). -/
noncomputable def priceCurve (g : ℝ) (α β : ℝ × ℝ → ℝ) (H U V t : ℝ) : ℝ :=
  max (delta_const * t) (t + α (H, U) * (Dvec g H U V t).1 + β (H, U) * (Dvec g H U V t).2)

/-- A valid profile `(d, i)` in the rectangle with moving-threshold parameters `(g, ν, wbar, H, U, V)`. -/
def ProfileInRect {n : ℕ} (d : Fin n → ℝ) (i : Fin n) (a₀ d₀ a₁ d₁ g ν wbar H U V : ℝ) : Prop :=
  (∀ j, 0 ≤ d j) ∧ (∑ j, d j = 1) ∧ (∀ j, d j ≤ M_const) ∧
  0 < d i ∧ 0 < H ∧
  excessA d H + ν * excessA d (g * H) = wbar ∧
  U = excessA d (g * H) ∧ V = excessA d H ∧
  g * H < 1 - M_const ∧
  a₀ ≤ (1 - U) / (g * H) ∧ (1 - U) / (g * H) ≤ a₀ + d₀ ∧
  a₁ ≤ (U - V) / ((1 - g) * H) ∧ (U - V) / ((1 - g) * H) ≤ a₁ + d₁

/-- Case assignment `c ∈ {0, 1, 2, 3}` on a rectangle (with `n₁ = 2` boundary rule). -/
def CaseOfProfile {n : ℕ} (d : Fin n → ℝ) (i : Fin n) (a₁ g H : ℝ) (c : Fin 4) : Prop :=
  if c = 0 then d i ≤ g * H
  else if c = 1 then g * H < d i ∧ d i ≤ H
  else if c = 2 then H < d i ∧ 2 ≤ a₁
  else H < d i ∧ a₁ < 2 ∧ (∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → H < d j₁ → d j₂ ≤ H)

/-- Candidate pair invariants enforced by the checker. -/
def ValidCandidatePair (ω a₀ d₀ a₁ d₁ : ℝ) (c : Fin 4) (k : ℝ × ℝ) : Prop :=
  isGridMult ω k.1 ∧ isGridMult ω k.2 ∧
  (1 : ℝ) ≤ k.1 ∧ (Int.ceil k.2 : ℝ) ≤ k.1 ∧
  (if c ≠ 3 then (1 : ℝ) ≤ k.2 else (0 : ℝ) ≤ k.2) ∧
  (c = 2 → (2 : ℝ) ≤ a₁) ∧ (c = 3 → a₁ < 2) ∧
  (if c = 0 then
     (a₀ - 1 ≤ k.1 ∧ k.1 ≤ a₀ + d₀) ∧ (k.2 = a₁ ∨ k.2 = a₁ + d₁)
   else if c = 1 then
     (k.1 = a₀ - 1 ∨ k.1 = a₀ - 1 + d₀) ∧ (a₁ - 1 ≤ k.2 ∧ k.2 ≤ a₁ + d₁)
   else
     (k.1 = a₀ - 1 ∨ k.1 = a₀ - 1 + d₀) ∧ (k.2 = a₁ - 1 ∨ k.2 = a₁ - 1 + d₁))

/-- Two pairs are comparable in coordinatewise order with coordinate differences at most `ω`. -/
def ComparableClose (ω : ℝ) (k k' : ℝ × ℝ) : Prop :=
  ((k.1 ≤ k'.1 ∧ k.2 ≤ k'.2) ∨ (k'.1 ≤ k.1 ∧ k'.2 ≤ k.2)) ∧
  |k.1 - k'.1| ≤ ω ∧ |k.2 - k'.2| ≤ ω

/-- Common grid of multiples of `0.01` in `[0, 0.66]` together with `0.125`. -/
noncomputable def commonGrid : List ℝ :=
  ((List.range 13).map (fun (k : ℕ) => (k : ℝ) / 100)) ++ [1 / 8] ++
    ((List.range 54).map (fun k => ((k + 13 : ℕ) : ℝ) / 100))

/-- Consecutive segments `[l, r]` of `commonGrid`. -/
noncomputable def commonGridSegments : List (ℝ × ℝ) :=
  commonGrid.zip (commonGrid.drop 1)

/-- Enclosed range of `t` for pair `k` in case `c ∈ {0, 1, 2, 3}` before singleton extension. -/
noncomputable def pairRange (g ω H_min H_max HV_min HV_max a₀ d₀ a₁ d₁ : ℝ) (c : Fin 4) (k : ℝ × ℝ) : ℝ × ℝ :=
  if c = 0 then
    let lo := max 0 (a₀ - k.1 - ω)
    let hi := min 1 (a₀ + d₀ - k.1 + ω)
    if lo < hi then (g * lo * H_min, min M_const (g * hi * H_max)) else (1, 0)
  else if c = 1 then
    let lo := max 0 (a₁ - k.2 - ω)
    let hi := min 1 (a₁ + d₁ - k.2 + ω)
    if lo < hi then ((g + (1 - g) * lo) * H_min, min M_const ((g + (1 - g) * hi) * H_max)) else (1, 0)
  else if c = 2 then
    (H_min, min M_const HV_max)
  else
    (HV_min, min M_const HV_max)

/-- Extending a Case 3 singleton range `[s, s]` by one grid segment containing `s`. -/
noncomputable def extendIfSingleton (lo hi : ℝ) : ℝ × ℝ :=
  if lo < hi then (lo, hi)
  else
    match commonGridSegments.find?
        (fun seg => seg.1 ≤ lo ∧ (lo < seg.2 ∨ (lo = M_const ∧ seg.2 = M_const))) with
    | some seg => seg
    | none => (lo, hi)

/-- Enclosed range of `t` for pair `k` in case `c`, extended at a Case 3 singleton. -/
noncomputable def pairRangeExt (g ω H_min H_max HV_min HV_max a₀ d₀ a₁ d₁ : ℝ)
    (c : Fin 4) (k : ℝ × ℝ) : ℝ × ℝ :=
  let r := pairRange g ω H_min H_max HV_min HV_max a₀ d₀ a₁ d₁ c k
  if c = 3 then extendIfSingleton r.1 r.2 else r

/-- Positive-length intersection of `[l, r]` and `[lo, hi]`. -/
def meetsPos (l r lo hi : ℝ) : Prop :=
  max l lo < min r hi

/-- Section 7.1 table of `(a, b, κ, η)` bands on `(0, 0.66]`. -/
noncomputable def sec7Bands : List (ℝ × ℝ × ℝ × ℝ) :=
  [ (0, 2 / 100, 630 / 1000, 60 / 100)
  , (2 / 100, 5 / 100, 670 / 1000, 45 / 100)
  , (5 / 100, 8 / 100, 700 / 1000, 30 / 100)
  , (8 / 100, 11 / 100, 735 / 1000, 0)
  , (11 / 100, 15 / 100, 755 / 1000, 0)
  , (15 / 100, 20 / 100, 770 / 1000, 0)
  , (20 / 100, 245 / 1000, 790 / 1000, 0)
  , (245 / 1000, 66 / 100, 800 / 1000, 0) ]

/-- Smoothing parameter `η` on a grid segment `[l, r]`. -/
noncomputable def segSmoothing (l r : ℝ) : ℝ :=
  if r ≤ 2 / 100 then 60 / 100
  else if r ≤ 5 / 100 then 45 / 100
  else if r ≤ 8 / 100 then 30 / 100
  else 0

/-- Smoothing breakpoints where `η` changes (`0.02`, `0.05`, `0.08`). -/
def isSmoothingBreakpoint (t : ℝ) : Prop :=
  t = 2 / 100 ∨ t = 5 / 100 ∨ t = 8 / 100

/-- Competitive ratio target `γ = 0.6` (Definition 5.4, p. 16). -/
noncomputable def gamma_const : ℝ := 6 / 10

/-- Finite auxiliary rival list `r^k = [r^k_1, ..., r^k_N]` with `N = max 1 (max ⌈k₀⌉₊ ⌈k₁⌉₊)`. -/
noncomputable def rkList (g ν wbar t : ℝ) (c : Fin 4) (k : ℝ × ℝ) : List ℝ :=
  (List.range (max 1 (max (Nat.ceil k.1) (Nat.ceil k.2)))).map
    (fun idx => rk g ν wbar t c k (idx + 1))

/-- Finite worst-case rival list `r^* = [r^*_1, ..., r^*_N]` with `N = max 1 (max ⌈y₀⌉₊ ⌈y₁⌉₊)`. -/
noncomputable def rStarList (g H V t y₀ y₁ : ℝ) : List ℝ :=
  (List.range (max 1 (max (Nat.ceil y₀) (Nat.ceil y₁)))).map
    (fun idx => rStar g H V t y₀ y₁ (idx + 1))

/-- Two-rival list `r⁰(t) = [min(M, 1 - t), (1 - t - M)_+]` (Section 7.2, p. 21). -/
noncomputable def rZeroList (t : ℝ) : List ℝ :=
  [min M_const (1 - t), max (1 - t - M_const) 0]

/-- Embed a profile `d : Fin n → ℝ` into `Option (Fin n)` by assigning `0` to the phantom (`none`). -/
def profileProb {n : ℕ} (d : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => 0
  | some j => d j

/-- Embed a rival list `r : List ℝ` (of total `1 - t`), tested vertex (`none`, mass `t`), and
phantom (`some none`, mass `0`) into `Option (Option (Fin r.length))`. -/
def rivalListProb (t : ℝ) (r : List ℝ) : Option (Option (Fin r.length)) → ℝ
  | none => t
  | some none => 0
  | some (some j) => r[j]

/-- Local test value `T_B(b, s)` (Definition 5.4, p. 16) for cost table `ct`, vertex probabilities
`prob : K → ℝ`, tested vertex `self : K`, control `Z`, exposure `(q, X)`, mesh laws `ν`,
benchmark `(b, s)`, relevance `σ : Fin 2`, and new rival `B`. -/
noncomputable def testValueTB (ct : CostTable) {K : Type} [Fintype K] [DecidableEq K]
    (prob : K → ℝ) (self : K) (Z : PermanentOrder K → ℝ → ℝ)
    (q X : ℝ) (ν : PermanentOrder K → Fin (meshN + 1) → ℝ)
    (b s : ℝ) (σ : Fin 2) (B : {B : K // B ≠ self}) : ℝ :=
  let t : ℝ := prob self
  let q' : ℝ := min maxExposure (q + (σ : ℝ) * t)
  let X' : ℝ := X + (σ : ℝ) * t * (1 - X)
  let expect : (PermanentOrder K → Fin (meshN + 1) → ℝ) → ℝ := fun fn =>
    ∑ π : PermanentOrder K, (permanentOrderPMF K π).toReal *
      ∑ j : Fin (meshN + 1), ν π j * fn π j
  let oldPot : ℝ :=
    (Finset.univ : Finset {A : K // A ≠ self}).sup' ⟨B, Finset.mem_univ B⟩
      (fun A => expect (fun π j =>
        ct.eval (π.keyClass self) (if π.rank A.1 < π.rank self then 1 else 0) q (meshPoint j))) -
      ct.evalBaseline q * X
  let newPot : ℝ :=
    expect (fun π j =>
      let x : ℝ := predecessorMass prob π.precedes self
      let v : ℝ := meshPoint j
      let r : ℝ := 1 - v
      let v₁ : ℝ := if x = 0 then 1 else 1 - ((x + t) * r - Z π r) / x
      let v₀ : ℝ := if 1 - x = 0 then 1 else 1 - ((1 - x - t) * r + (1 - (σ : ℝ)) * Z π r) / (1 - x)
      let eB : Fin 2 := if π.rank B.1 < π.rank self then 1 else 0
      x * ct.eval (π.keyClass self) eB q' v₁ +
        (1 - x) * ct.eval (π.keyClass self) eB q' v₀) -
      ct.evalBaseline q' * X'
  (σ : ℝ) * (expect (fun π j => Z π (1 - meshPoint j)) - gamma_const * b) +
    (b + s) * oldPot - s * newPot

/-- Mesh test `(b, s, σ)` with allowance surplus `surplus X` (Definitions 5.4 and 5.7, eq. (24)). -/
def MeshTestWithSurplus (ct : CostTable) {K : Type} [Fintype K] [DecidableEq K]
    (prob : K → ℝ) (self : K) (Z : PermanentOrder K → ℝ → ℝ)
    (b s : ℝ) (σ : Fin 2) (surplus : ℝ → ℝ) : Prop :=
  ∀ q ∈ Set.Icc (0 : ℝ) maxExposure,
  ∀ X ∈ Set.Icc (1 - Real.exp (-q)) (min 1 q),
  ∀ ν : PermanentOrder K → Fin (meshN + 1) → ℝ,
    (∀ π j, 0 ≤ ν π j) →
    (∀ π, ∑ j : Fin (meshN + 1), ν π j = 1) →
    (∀ π, (∑ j : Fin (meshN + 1), ν π j * meshPoint j) ∈ Set.Icc X (min 1 q)) →
    ∀ B : {B : K // B ≠ self},
      surplus X ≤ testValueTB ct prob self Z q X ν b s σ B

/-- Mesh test `(b, s, σ)` passing (Definition 5.7, p. 18). -/
def MeshTestPasses (ct : CostTable) {K : Type} [Fintype K] [DecidableEq K]
    (prob : K → ℝ) (self : K) (Z : PermanentOrder K → ℝ → ℝ)
    (b s : ℝ) (σ : Fin 2) : Prop :=
  MeshTestWithSurplus ct prob self Z b s σ (fun _ => 0)

/-- Bridge checks `(E2)` on `r⁰(t)` and `(E3)` on arbitrary small profiles at `(t, κ, η)`. -/
def BridgeChecked (ct : CostTable) (t κ η : ℝ) : Prop :=
  MeshTestPasses ct (rivalListProb t (rZeroList t)) none
    (fun π => basicControl t (predecessorMass (rivalListProb t (rZeroList t)) π.precedes none))
    (delta_const * t) (1 - delta_const * t) 0 ∧
  MeshTestPasses ct (rivalListProb t (rZeroList t)) none
    (fun π => basicControl t (predecessorMass (rivalListProb t (rZeroList t)) π.precedes none))
    (κ * t) (1 - κ * t) 1 ∧
  ∀ {N : ℕ} (d' : Fin N → ℝ) (i' : Fin N),
    (∀ j, 0 ≤ d' j) → (∑ j, d' j = 1) → (∀ j, d' j ≤ M_const) → d' i' = t →
    MeshTestPasses ct (profileProb d') (some i')
      (fun π => smoothedControl t (predecessorMass (profileProb d') π.precedes (some i')) η)
      (κ * t) (1 - κ * t) 0

end ClmA4LocatingRoundedLists

open ClmA4LocatingRoundedLists

/-- Claim A.4.2 (paper p.36). Exactly the paper's statement, as a Prop. -/
def S_clm_a4_locating_rounded_lists : Prop :=
  ∀ (m : ℕ) (a₀ a₁ d₁ g ν wbar H_min H_max HV_min HV_max : ℝ) (α β : ℝ × ℝ → ℝ),
    isGridMult (omega m) a₀ →
    isGridMult (omega m) a₁ →
    0 ≤ a₀ →
    0 ≤ a₁ →
    (d₁ = 0 ∨ d₁ = omega m) →
    0 < g →
    g < 1 →
    0 ≤ ν →
    ν < wbar →
    wbar < 1 + ν →
    0 ≤ H_min →
    H_min ≤ H_max →
    0 ≤ HV_min →
    HV_min ≤ HV_max →
    isAffine2 α →
    isAffine2 β →
    (∀ n₀ n₁ : ℝ, a₀ ≤ n₀ → n₀ ≤ a₀ + omega m → a₁ ≤ n₁ → n₁ ≤ a₁ + d₁ →
      0 < (1 + ν) * g * n₀ + (1 - g) * n₁ ∧
      0 ≤ α (rectH g ν wbar n₀ n₁, rectU g ν wbar n₀ n₁) ∧
      0 ≤ β (rectH g ν wbar n₀ n₁, rectU g ν wbar n₀ n₁)) →
    -- (1) Fully used and untouched layers round to endpoints of the translated interval
    (∀ (a d n k : ℝ), isGridMult (omega m) a → (d = 0 ∨ d = omega m) →
      a ≤ n → n ≤ a + d →
      (0 < roundCoordProb (omega m) (n - 1) k → k = a - 1 ∨ k = a - 1 + d) ∧
      (0 < roundCoordProb (omega m) n k → k = a ∨ k = a + d)) ∧
    -- (2) Partially used layer: strict displacement < ω, ratio inequality, and t-enclosure
    (∀ (c₀ c₁ H t a d n k : ℝ), 0 ≤ c₀ → c₀ < c₁ → c₁ ≤ 1 →
      0 < H → H_min ≤ H → H ≤ H_max →
      c₀ * H < t → t ≤ c₁ * H → t ≤ M_const →
      a ≤ n → n ≤ a + d →
      0 < roundCoordProb (omega m) (n - (t / H - c₀) / (c₁ - c₀)) k →
      |k - (n - (t / H - c₀) / (c₁ - c₀))| < omega m ∧
      a - k - omega m < (t / H - c₀) / (c₁ - c₀) ∧
      (t / H - c₀) / (c₁ - c₀) < a + d - k + omega m ∧
      (c₀ + (c₁ - c₀) * max 0 (a - k - omega m)) * H_min < t ∧
      t ≤ min M_const ((c₀ + (c₁ - c₀) * min 1 (a + d - k + omega m)) * H_max)) ∧
    -- (3) Occurring pairs on the count rectangle: invariants, range enclosure, and overlap
    (∀ (n : ℕ) (d : Fin n → ℝ) (i : Fin n) (H U V : ℝ) (c : Fin 4),
      ProfileInRect d i a₀ (omega m) a₁ d₁ g ν wbar H U V →
      CaseOfProfile d i a₁ g H c →
      H_min ≤ H → H ≤ H_max → HV_min ≤ H + V → H + V ≤ HV_max →
      let t := d i
      let y₀ := (1 - U) / (g * H) - layerDelta0 g H t
      let y₁ := (U - V) / ((1 - g) * H) - layerDelta1 g H t
      (c = 2 → H < t ∧ t ≤ H + V ∧ H_min < t ∧ t ≤ min M_const HV_max) ∧
      (c = 3 → t = H + V ∧ HV_min ≤ t ∧ t ≤ min M_const HV_max) ∧
      (∀ k ∈ roundSupport (omega m) y₀ y₁,
        ValidCandidatePair (omega m) a₀ (omega m) a₁ d₁ c k ∧
        (let r := pairRange g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ c k
         (c ≠ 3 → r.1 < t) ∧ r.1 ≤ t ∧ t ≤ r.2)) ∧
      (∀ k ∈ roundSupport (omega m) y₀ y₁, ∀ k' ∈ roundSupport (omega m) y₀ y₁,
        ComparableClose (omega m) k k' ∧
        let r₁ := pairRange g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ c k
        let r₂ := pairRange g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ c k'
        max r₁.1 r₂.1 ≤ t ∧ t ≤ min r₁.2 r₂.2)) ∧
    -- (4) Common grid segments for cases 0-2 and case 3
    (∀ (n : ℕ) (d : Fin n → ℝ) (i : Fin n) (H U V : ℝ) (c : Fin 4),
      ProfileInRect d i a₀ (omega m) a₁ d₁ g ν wbar H U V →
      CaseOfProfile d i a₁ g H c →
      H_min ≤ H → H ≤ H_max → HV_min ≤ H + V → H + V ≤ HV_max →
      let t := d i
      let y₀ := (1 - U) / (g * H) - layerDelta0 g H t
      let y₁ := (U - V) / ((1 - g) * H) - layerDelta1 g H t
      (c ≠ 3 →
        (t ∈ commonGrid →
          ∃ seg ∈ commonGridSegments, seg.2 = t ∧ seg.1 < t ∧
            ∀ k ∈ roundSupport (omega m) y₀ y₁, ∀ k' ∈ roundSupport (omega m) y₀ y₁,
              let r₁ := pairRange g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ c k
              let r₂ := pairRange g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ c k'
              meetsPos seg.1 seg.2 (max r₁.1 r₂.1) (min r₁.2 r₂.2)) ∧
        (t ∉ commonGrid →
          ∃ seg ∈ commonGridSegments, seg.1 < t ∧ t < seg.2 ∧
            ∀ k ∈ roundSupport (omega m) y₀ y₁, ∀ k' ∈ roundSupport (omega m) y₀ y₁,
              let r₁ := pairRange g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ c k
              let r₂ := pairRange g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ c k'
              meetsPos seg.1 seg.2 (max r₁.1 r₂.1) (min r₁.2 r₂.2))) ∧
      (c = 3 →
        (∀ k k' : ℝ × ℝ,
          pairRange g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ 3 k =
          pairRange g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ 3 k') ∧
        ∃ seg ∈ commonGridSegments, seg.1 ≤ t ∧ t ≤ seg.2 ∧
          ∀ k ∈ roundSupport (omega m) y₀ y₁, ∀ k' ∈ roundSupport (omega m) y₀ y₁,
            let r₁ := pairRangeExt g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ 3 k
            let r₂ := pairRangeExt g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ 3 k'
            meetsPos seg.1 seg.2 (max r₁.1 r₂.1) (min r₁.2 r₂.2))) ∧
    -- (5) Grid segment verification and bridge choices at smoothing breakpoints certify all occurring profiles
    (∀ (ct : CostTable) (p : ℝ → ℝ → Fin 4 → ℝ × ℝ → ℝ → ℝ) (f : ℝ → ℝ → Fin 4 → ℝ × ℝ → ℝ),
      ct.Valid →
      (∀ seg ∈ commonGridSegments, ∀ c : Fin 4, ∀ k : ℝ × ℝ,
        ValidCandidatePair (omega m) a₀ (omega m) a₁ d₁ c k →
        (let r := pairRangeExt g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ c k
         meetsPos seg.1 seg.2 r.1 r.2) →
        isAffine1On (p seg.1 seg.2 c k) seg.1 seg.2 ∧
        0 ≤ f seg.1 seg.2 c k ∧
        ∀ t' ∈ Set.Icc seg.1 seg.2,
          0 ≤ p seg.1 seg.2 c k t' ∧ p seg.1 seg.2 c k t' ≤ t' / M_const ∧
          (∀ q : ℕ, 0 ≤ rk g ν wbar t' c k q) ∧
          (0 < t' →
            let rkL := rkList g ν wbar t' c k
            MeshTestWithSurplus ct (rivalListProb t' rkL) none
              (fun π => smoothedControl t'
                (predecessorMass (rivalListProb t' rkL) π.precedes none)
                (segSmoothing seg.1 seg.2))
              (p seg.1 seg.2 c k t') (1 - p seg.1 seg.2 c k t') 1
              (fun X => f seg.1 seg.2 c k * t' * (1 - X)))) →
      (∀ seg ∈ commonGridSegments, ∀ c : Fin 4, ∀ k k' : ℝ × ℝ,
        ValidCandidatePair (omega m) a₀ (omega m) a₁ d₁ c k →
        ValidCandidatePair (omega m) a₀ (omega m) a₁ d₁ c k' →
        ComparableClose (omega m) k k' →
        (let r₁ := pairRangeExt g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ c k
         let r₂ := pairRangeExt g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ c k'
         meetsPos seg.1 seg.2 (max r₁.1 r₂.1) (min r₁.2 r₂.2)) →
        ∀ t' ∈ Set.Icc seg.1 seg.2,
          2 * t' +
            (α (zk g ν wbar t' c k) * (Dk g ν wbar t' c k').1 +
              β (zk g ν wbar t' c k) * (Dk g ν wbar t' c k').2) +
            (α (zk g ν wbar t' c k') * (Dk g ν wbar t' c k).1 +
              β (zk g ν wbar t' c k') * (Dk g ν wbar t' c k).2) ≤
            p seg.1 seg.2 c k t' + p seg.1 seg.2 c k' t' ∧
          (k ≠ k' → 0 < t' →
            listDist (rk g ν wbar t' c k) (rk g ν wbar t' c k') *
              |p seg.1 seg.2 c k t' / t' - p seg.1 seg.2 c k' t' / t'| ≤
              3 * min (f seg.1 seg.2 c k) (f seg.1 seg.2 c k') * max (1 / 2) (1 - t' / M_const))) →
      (∀ band ∈ sec7Bands, ∀ t' ∈ Set.Icc band.1 band.2.1, 0 < t' →
        BridgeChecked ct t' band.2.2.1 band.2.2.2) →
      ∀ (n : ℕ) (d : Fin n → ℝ) (i : Fin n) (H U V : ℝ) (c : Fin 4),
        ProfileInRect d i a₀ (omega m) a₁ d₁ g ν wbar H U V →
        CaseOfProfile d i a₁ g H c →
        H_min ≤ H → H ≤ H_max → HV_min ≤ H + V → H + V ≤ HV_max →
        let t := d i
        let y₀ := (1 - U) / (g * H) - layerDelta0 g H t
        let y₁ := (U - V) / ((1 - g) * H) - layerDelta1 g H t
        let supp := roundSupport (omega m) y₀ y₁
        ∃ seg ∈ commonGridSegments, ∃ band ∈ sec7Bands,
          t ∈ Set.Icc seg.1 seg.2 ∧
          (t ∈ commonGrid → c ≠ 3 → seg.2 = t) ∧
          supp.card ≤ 3 ∧
          (∀ k ∈ supp,
            0 < Hk g ν wbar t c k ∧
            0 ≤ p seg.1 seg.2 c k t ∧ p seg.1 seg.2 c k t ≤ t / M_const ∧
            0 ≤ f seg.1 seg.2 c k ∧
            (∀ q : ℕ, 0 ≤ rk g ν wbar t c k q) ∧
            (let r := pairRangeExt g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ c k
             meetsPos seg.1 seg.2 r.1 r.2) ∧
            (let rkL := rkList g ν wbar t c k
             MeshTestWithSurplus ct (rivalListProb t rkL) none
               (fun π => smoothedControl t
                 (predecessorMass (rivalListProb t rkL) π.precedes none)
                 band.2.2.2)
               (p seg.1 seg.2 c k t) (1 - p seg.1 seg.2 c k t) 1
               (fun X => f seg.1 seg.2 c k * t * (1 - X)))) ∧
          (∀ k ∈ supp, ∀ k' ∈ supp,
            2 * t +
              (α (zk g ν wbar t c k) * (Dk g ν wbar t c k').1 +
                β (zk g ν wbar t c k) * (Dk g ν wbar t c k').2) +
              (α (zk g ν wbar t c k') * (Dk g ν wbar t c k).1 +
                β (zk g ν wbar t c k') * (Dk g ν wbar t c k).2) ≤
              p seg.1 seg.2 c k t + p seg.1 seg.2 c k' t ∧
            (k ≠ k' →
              listDist (rk g ν wbar t c k) (rk g ν wbar t c k') *
                |p seg.1 seg.2 c k t / t - p seg.1 seg.2 c k' t / t| ≤
                3 * min (f seg.1 seg.2 c k) (f seg.1 seg.2 c k') * max (1 / 2) (1 - t / M_const))) ∧
          (let lam := fun k => roundPairProb (omega m) y₀ y₁ k * H / Hk g ν wbar t c k
           (∀ k ∈ supp, 0 ≤ lam k) ∧
           (∑ k ∈ supp, lam k = 1) ∧
           (∑ k ∈ supp, lam k * (zk g ν wbar t c k).1 = H) ∧
           (∑ k ∈ supp, lam k * (zk g ν wbar t c k).2 = U) ∧
           (∑ k ∈ supp, lam k * (Dk g ν wbar t c k).1 = (Dvec g H U V t).1) ∧
           (∑ k ∈ supp, lam k * (Dk g ν wbar t c k).2 = (Dvec g H U V t).2) ∧
           (∀ q : ℕ, ∑ k ∈ supp, lam k * rk g ν wbar t c k q = rStar g H V t y₀ y₁ q) ∧
           (let pbar := ∑ k ∈ supp, lam k * p seg.1 seg.2 c k t
            t + α (H, U) * (Dvec g H U V t).1 + β (H, U) * (Dvec g H U V t).2 ≤ pbar ∧
            pbar ≤ t / M_const ∧
            priceCurve g α β H U V t ≤ t / M_const ∧
            (∃ pStar : ℝ,
              pbar ≤ pStar ∧ pStar ≤ t / M_const ∧
              MeshTestPasses ct (rivalListProb t (rStarList g H V t y₀ y₁)) none
                (fun π => smoothedControl t
                  (predecessorMass (rivalListProb t (rStarList g H V t y₀ y₁)) π.precedes none)
                  band.2.2.2)
                pStar (1 - pStar) 1))) ∧
          band.1 ≤ t ∧ t ≤ band.2.1 ∧
          band.2.2.2 = segSmoothing seg.1 seg.2 ∧
          ((band.1 ≤ seg.1 ∧ seg.2 ≤ band.2.1) ∨ seg = (24 / 100, 25 / 100)) ∧
          BridgeChecked ct t band.2.2.1 band.2.2.2 ∧
          (isSmoothingBreakpoint t →
            ∃ bL bR : ℝ × ℝ × ℝ × ℝ,
              bL ∈ sec7Bands ∧ bR ∈ sec7Bands ∧
              bL.2.1 = t ∧ bR.1 = t ∧ bL.2.2.2 ≠ bR.2.2.2 ∧
              BridgeChecked ct t bL.2.2.1 bL.2.2.2 ∧
              BridgeChecked ct t bR.2.2.1 bR.2.2.2 ∧
              ((band = bL ∧ bL.1 ≤ seg.1 ∧ seg.2 ≤ bL.2.1 ∧ bL.2.2.2 = segSmoothing seg.1 seg.2) ∨
               (band = bR ∧ bR.1 ≤ seg.1 ∧ seg.2 ≤ bR.2.1 ∧ bR.2.2.2 = segSmoothing seg.1 seg.2))))

end UL
