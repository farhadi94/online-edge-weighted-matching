import Mathlib
import UL.Def.def_d_frozen_price
set_option autoImplicit false

namespace UL

namespace ClmDFiniteLP

/-- Lower benchmark ratio `δ = 0.49` as a rational (Section 7.1, Appendix D). -/
def deltaQ : ℚ := frozenDelta

/-- Upper selection probability cap `M = 0.66` as a rational (Section 7.1, Appendix D). -/
def capMQ : ℚ := 66 / 100

/-- Lower benchmark ratio `δ = 0.49` in `ℝ`. -/
noncomputable def delta : ℝ := (deltaQ : ℝ)

/-- Upper selection probability cap `M = 0.66` in `ℝ`. -/
noncomputable def capM : ℝ := (capMQ : ℝ)

/-- Total excess `A_c(d) = ∑ j, (d j - c)_+` above threshold `c`. -/
noncomputable def excess {ι : Type*} [Fintype ι] (d : ι → ℝ) (c : ℝ) : ℝ :=
  ∑ j : ι, max (d j - c) 0

/-- Dominant-vertex rule upper end: `1` for any vertex `i` with `d i ≥ M`, and `δ * d i`
otherwise (Section 7.4, p. 21). -/
noncomputable def dominantUpperEnd {n : ℕ} (d : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  if capM ≤ d i then 1 else delta * d i

/-- Fixed-box region specification `(h, H_minus, H, l, m, U, V, α, β)` (Section 8.2, p. 23). -/
structure FixedBoxRegion where
  h : ℚ
  H_minus : ℚ
  H : ℚ
  l : ℚ
  m : ℚ
  U : ℚ
  V : ℚ
  α : ℚ
  β : ℚ

/-- Validity of a fixed-box region specification (Section 8.2, p. 23). -/
def FixedBoxRegion.Valid (fb : FixedBoxRegion) : Prop :=
  0 < fb.h ∧ fb.h ≤ fb.H_minus ∧ fb.H_minus ≤ fb.H ∧
  0 ≤ fb.l ∧ fb.l ≤ fb.U ∧ fb.U ≤ 1 ∧
  0 ≤ fb.m ∧ fb.m ≤ fb.V ∧ fb.V ≤ 1 ∧
  0 ≤ fb.α ∧ 0 ≤ fb.β

/-- Membership of a small-probability profile `d` (`∀ i, d i ≤ M`) in fixed-box region `fb`
(eq. (15), p. 23). -/
def FixedBoxRegion.applies {n : ℕ} (fb : FixedBoxRegion) (d : Fin (n + 1) → ℝ) : Prop :=
  (∀ i, d i ≤ capM) ∧
  (fb.l : ℝ) ≤ excess d (fb.h : ℝ) ∧
  excess d (fb.h : ℝ) ≤ (fb.U : ℝ) ∧
  excess d (fb.H : ℝ) ≤ (fb.V : ℝ) ∧
  (0 < fb.β → (fb.m : ℝ) ≤ excess d (fb.H_minus : ℝ))

/-- Fixed-box price curve `B(t)` (eq. (16), p. 23). -/
noncomputable def FixedBoxRegion.curve (fb : FixedBoxRegion) (t : ℝ) : ℝ :=
  movingPriceEval ((fb.α : ℝ), (fb.β : ℝ))
    (movingPriceD (fb.h : ℝ) (fb.H_minus : ℝ) (fb.l : ℝ) (fb.m : ℝ) t) t

/-- Moving-threshold count region paired with a frozen grid box and rational affine `L`
(Section 8.3–8.4 and Appendix D, p. 41). -/
structure MovingBoxRegion where
  fam : FrozenFamily
  a0 : ℚ
  a1 : ℚ
  b0 : ℚ
  b1 : ℚ
  box : FrozenGridBox
  L : FrozenAffineL ℚ

/-- Validity of a moving-threshold box region (nonempty rectangle with positive affine
denominator in eq. (20)). -/
def MovingBoxRegion.Valid (mb : MovingBoxRegion) : Prop :=
  let tr := mb.fam.triple
  0 ≤ mb.a0 ∧ mb.a0 ≤ mb.a1 ∧ 0 ≤ mb.b0 ∧ mb.b0 ≤ mb.b1 ∧
  0 < (1 + tr.ν) * tr.g * mb.a0 + (1 - tr.g) * mb.b0

/-- Membership of a small-probability profile `d` (`∀ i, d i ≤ M`) in moving-threshold box
region `mb` (eqs. (18)–(19), Section 8.4 second-largest constraint, and frozen box `mb.box`). -/
def MovingBoxRegion.applies {n : ℕ} (mb : MovingBoxRegion) (d : Fin (n + 1) → ℝ) : Prop :=
  let tr := mb.fam.triple
  (∀ i, d i ≤ capM) ∧
  ∃ H U V : ℝ,
    0 < H ∧
    U = excess d ((tr.g : ℝ) * H) ∧
    V = excess d H ∧
    V + (tr.ν : ℝ) * U = (tr.wbar : ℝ) ∧
    mb.box.mem H U ∧
    (mb.a0 : ℝ) * ((tr.g : ℝ) * H) ≤ 1 - U ∧
    1 - U ≤ (mb.a1 : ℝ) * ((tr.g : ℝ) * H) ∧
    (mb.b0 : ℝ) * ((1 - (tr.g : ℝ)) * H) ≤ U - V ∧
    U - V ≤ (mb.b1 : ℝ) * ((1 - (tr.g : ℝ)) * H) ∧
    (mb.b0 < 2 → ∀ j₁ j₂ : Fin (n + 1), j₁ ≠ j₂ → H < d j₁ → d j₂ ≤ H)

/-- Frozen price curve `B̃(t)` for moving-threshold box region `mb` (Definition D.1, p. 41). -/
noncomputable def MovingBoxRegion.curve (mb : MovingBoxRegion) (t : ℝ) : ℝ :=
  frozenPriceCurve mb.fam.triple mb.box mb.L.toReal.eval t

/-- A region rule for profiles with `∀ i, d i ≤ M`: either a fixed box or a frozen moving-threshold
box. -/
inductive RegionRule
  | fixed (fb : FixedBoxRegion)
  | moving (mb : MovingBoxRegion)

def RegionRule.Valid : RegionRule → Prop
  | .fixed fb => fb.Valid
  | .moving mb => mb.Valid

def RegionRule.applies {n : ℕ} : RegionRule → (Fin (n + 1) → ℝ) → Prop
  | .fixed fb, d => fb.applies d
  | .moving mb, d => mb.applies d

noncomputable def RegionRule.curve : RegionRule → ℝ → ℝ
  | .fixed fb, t => fb.curve t
  | .moving mb, t => mb.curve t

/-- A finite collection of region rules covering `{d ∈ Δ | ∀ i, d i ≤ M}` and supplying valid
upper offers on each region. -/
def ValidRegionCollection (rules : List RegionRule) : Prop :=
  (∀ r ∈ rules, r.Valid) ∧
  (∀ (n : ℕ) (d : Fin (n + 1) → ℝ), d ∈ stdSimplex ℝ (Fin (n + 1)) →
    (∀ i, d i ≤ capM) → ∃ r ∈ rules, r.applies d) ∧
  (∀ (n : ℕ) (d : Fin (n + 1) → ℝ), d ∈ stdSimplex ℝ (Fin (n + 1)) →
    ∀ r ∈ rules, r.applies d →
      (∀ i, delta * d i ≤ r.curve (d i) ∧ r.curve (d i) ≤ d i / capM) ∧
      1 ≤ ∑ i, r.curve (d i))

/-- All upper ends offered to vertex `i` at profile `d` by applicable rules (the dominant-vertex
rule if `∃ j, M ≤ d j`, and any region rule in `rules` that applies to `d`). -/
noncomputable def offeredUpperEnds {n : ℕ} (rules : List RegionRule)
    (d : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : Set ℝ :=
  { y : ℝ | ((∃ j, capM ≤ d j) ∧ y = dominantUpperEnd d i) ∨
            (∃ r ∈ rules, r.applies d ∧ y = r.curve (d i)) }

/-- The upper endpoint `u_i(d)` of the affordable interval `[δ d_i, u_i(d)]`. -/
noncomputable def upperEnd {n : ℕ} (rules : List RegionRule)
    (d : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  sSup (offeredUpperEnds rules d i)

/-- The rational affine branches `(slope, intercept)` whose pointwise maximum on `[0, ∞)` is the
price curve of a region rule. -/
def curveBranches : RegionRule → List (ℚ × ℚ)
  | .fixed fb =>
    let a0 := 1 - fb.α * fb.l - fb.β * fb.m
    [(deltaQ, 0),
     (a0, 0),
     (a0 + fb.α, -(fb.α * fb.h)),
     (a0 + fb.β, -(fb.β * fb.H_minus)),
     (a0 + fb.α + fb.β, -(fb.α * fb.h + fb.β * fb.H_minus))]
  | .moving mb =>
    let tr := mb.fam.triple
    let lv := mb.L.eval (mb.box.H0, mb.box.U0)
    let l1 := max lv.1 0
    let l2 := max lv.2 0
    let a0 := 1 - l1 * mb.box.U0 - l2 * (tr.wbar - tr.ν * mb.box.U1)
    [(deltaQ, 0),
     (a0, 0),
     (a0 + l1, -(l1 * (tr.g * mb.box.H0))),
     (a0 + l2, -(l2 * mb.box.H0)),
     (a0 + l1 + l2, -(l1 * (tr.g * mb.box.H0) + l2 * mb.box.H0))]

/-- Exact rational inverse of the common maximum `B_S(t) = max_{r ∈ S} B_r(t)` at `y ≥ 0`
(Appendix D, p. 42). -/
def invCurveMax (S : List RegionRule) (y : ℚ) : ℚ :=
  if y ≤ 0 then 0
  else
    let posVals := ((S.flatMap curveBranches).filter (fun ab => 0 < ab.1)).map
      (fun ab => (y - ab.2) / ab.1)
    posVals.foldl min (y / deltaQ)

/-- A rational linear inequality `∑ j, coeffs[j] * x_j ≤ rhs`. -/
structure RatLinIneq where
  coeffs : List ℚ
  rhs : ℚ

/-- A rational linear feasibility problem in `numVars` variables. -/
structure RatLP where
  numVars : ℕ
  constraints : List RatLinIneq

/-- Evaluate the linear combination `∑ j, f (coeffs[j]) * x j` for `x : Fin numVars → K`. -/
def RatLP.evalLHS {K : Type*} [CommRing K] (f : ℚ → K) (c : RatLinIneq)
    (numVars : ℕ) (x : Fin numVars → K) : K :=
  ∑ j : Fin numVars, f (c.coeffs.getD j.1 0) * x j

/-- Rational feasibility of `x : Fin lp.numVars → ℚ` for `lp`. -/
def RatLP.FeasibleRat (lp : RatLP) (x : Fin lp.numVars → ℚ) : Prop :=
  ∀ c ∈ lp.constraints, RatLP.evalLHS id c lp.numVars x ≤ c.rhs

/-- Real feasibility of `x : Fin lp.numVars → ℝ` for `lp`. -/
def RatLP.FeasibleReal (lp : RatLP) (x : Fin lp.numVars → ℝ) : Prop :=
  ∀ c ∈ lp.constraints, RatLP.evalLHS (fun q => (q : ℝ)) c lp.numVars x ≤ (c.rhs : ℝ)

/-- Build `∑ (idx, c) ∈ terms, c * x idx ≤ rhs` in `numVars` variables. -/
def linLe (numVars : ℕ) (terms : List (ℕ × ℚ)) (rhs : ℚ) : RatLinIneq :=
  let coeffs := (List.range numVars).map fun j =>
    (terms.filter (fun t => t.1 = j)).foldl (fun acc t => acc + t.2) 0
  ⟨coeffs, rhs⟩

/-- Build the equality `∑ (idx, c) ∈ terms, c * x idx = rhs` as two inequalities. -/
def linEq (numVars : ℕ) (terms : List (ℕ × ℚ)) (rhs : ℚ) : List RatLinIneq :=
  [linLe numVars terms rhs, linLe numVars (terms.map (fun t => (t.1, -t.2))) (-rhs)]

/-- Terms representing the prefix sum `∑_{j < k} d_j`. -/
def prefixTerms (n k : ℕ) : List (ℕ × ℚ) :=
  ((List.finRange (n + 1)).filter (fun j => j.1 < k)).map (fun j => (j.1, 1))

/-- The dominant-vertex linear feasibility problem (`d_0 ≥ M`, `δ d_0 ≤ p_0 ≤ 1`,
`p_i = δ d_i` for `i > 0`, sorted `d ∈ Δ`). -/
def dominantTrial (n : ℕ) (p : Fin (n + 1) → ℚ) : RatLP :=
  let numVars := n + 1
  let nonneg := (List.finRange (n + 1)).map fun i => linLe numVars [(i.1, -1)] 0
  let sumEq := linEq numVars ((List.finRange (n + 1)).map fun i => (i.1, 1)) 1
  let sorted := (List.finRange n).map fun k => linLe numVars [(k.1 + 1, 1), (k.1, -1)] 0
  let domMin := [linLe numVars [(0, -1)] (-capMQ)]
  let topBounds := [linLe numVars [(0, deltaQ)] (p 0), linLe numVars [] (1 - p 0)]
  let restEqs := (List.finRange n).flatMap fun i =>
    linEq numVars [(i.1 + 1, deltaQ)] (p i.succ)
  ⟨numVars, nonneg ++ sumEq ++ sorted ++ domMin ++ topBounds ++ restEqs⟩

/-- Simplex, sorting, `d_i ≤ M`, and curve-inversion / exceptional-top constraints for a nonempty
region collection `S`. -/
def simplexAndCurveConstraints (n numVars : ℕ) (S : List RegionRule)
    (exceptionalTop : Bool) (p : Fin (n + 1) → ℚ) : List RatLinIneq :=
  let nonneg := (List.finRange (n + 1)).map fun i => linLe numVars [(i.1, -1)] 0
  let sumEq := linEq numVars ((List.finRange (n + 1)).map fun i => (i.1, 1)) 1
  let sorted := (List.finRange n).map fun k => linLe numVars [(k.1 + 1, 1), (k.1, -1)] 0
  let smallCap := (List.finRange (n + 1)).map fun i => linLe numVars [(i.1, 1)] capMQ
  let curveBounds := (List.finRange (n + 1)).flatMap fun i =>
    if exceptionalTop && i.1 == 0 then
      linEq numVars [(0, 1)] capMQ ++
        [linLe numVars [(0, deltaQ)] (p 0), linLe numVars [] (1 - p 0)]
    else
      [linLe numVars [(i.1, deltaQ)] (p i),
       linLe numVars [(i.1, -1)] (-(invCurveMax S (p i)))]
  nonneg ++ sumEq ++ sorted ++ smallCap ++ curveBounds

/-- Cut-placement constraints placing constant threshold `c` at sorted cut `k ∈ {0, ..., n+1}`. -/
def constCutConstraints (n numVars : ℕ) (c : ℚ) (k : Fin (n + 2)) : List RatLinIneq :=
  (List.finRange (n + 1)).map fun j =>
    if j.1 < k.1 then linLe numVars [(j.1, -1)] (-c)
    else linLe numVars [(j.1, 1)] c

/-- Linear constraints for a fixed-box region `fb` with threshold cuts `(kh, khm, kH)`. -/
def fixedBoxConstraints (n numVars : ℕ) (fb : FixedBoxRegion)
    (kh khm kH : Fin (n + 2)) : List RatLinIneq :=
  let cuts := constCutConstraints n numVars fb.h kh ++
    constCutConstraints n numVars fb.H_minus khm ++
    constCutConstraints n numVars fb.H kH
  let ph := prefixTerms n kh.1
  let phNeg := ph.map fun t => (t.1, -t.2)
  let phmNeg := (prefixTerms n khm.1).map fun t => (t.1, -t.2)
  let pH := prefixTerms n kH.1
  let regionBounds :=
    [linLe numVars phNeg (-(fb.l + (kh.1 : ℚ) * fb.h)),
     linLe numVars ph (fb.U + (kh.1 : ℚ) * fb.h),
     linLe numVars pH (fb.V + (kH.1 : ℚ) * fb.H)] ++
    (if 0 < fb.β then [linLe numVars phmNeg (-(fb.m + (khm.1 : ℚ) * fb.H_minus))] else [])
  cuts ++ regionBounds

/-- Linear constraints for a moving-threshold box region `mb` (with auxiliary LP variables
`(H, U, V)` at moving-index `mIdx`) and threshold cuts `(kgH, kH)` for `(g * H, H)`. -/
def movingBoxConstraints (n numVars mIdx : ℕ) (mb : MovingBoxRegion)
    (kgH kH : Fin (n + 2)) : List RatLinIneq :=
  let hIdx := (n + 1) + 3 * mIdx
  let uIdx := hIdx + 1
  let vIdx := hIdx + 2
  let tr := mb.fam.triple
  let g := tr.g
  let ν := tr.ν
  let wbar := tr.wbar
  let cutGH := (List.finRange (n + 1)).map fun j =>
    if j.1 < kgH.1 then linLe numVars [(hIdx, g), (j.1, -1)] 0
    else linLe numVars [(j.1, 1), (hIdx, -g)] 0
  let cutH := (List.finRange (n + 1)).map fun j =>
    if j.1 < kH.1 then linLe numVars [(hIdx, 1), (j.1, -1)] 0
    else linLe numVars [(j.1, 1), (hIdx, -1)] 0
  let eqU := linEq numVars (prefixTerms n kgH.1 ++ [(hIdx, -((kgH.1 : ℚ) * g)), (uIdx, -1)]) 0
  let eqV := linEq numVars (prefixTerms n kH.1 ++ [(hIdx, -(kH.1 : ℚ)), (vIdx, -1)]) 0
  let eqW := linEq numVars [(vIdx, 1), (uIdx, ν)] wbar
  let boxBounds :=
    [linLe numVars [(hIdx, -1)] (-mb.box.H0),
     linLe numVars [(hIdx, 1)] mb.box.H1,
     linLe numVars [(uIdx, -1)] (-mb.box.U0),
     linLe numVars [(uIdx, 1)] mb.box.U1]
  let countBounds :=
    [linLe numVars [(hIdx, mb.a0 * g), (uIdx, 1)] 1,
     linLe numVars [(hIdx, -(mb.a1 * g)), (uIdx, -1)] (-1),
     linLe numVars [(hIdx, mb.b0 * (1 - g)), (uIdx, -1), (vIdx, 1)] 0,
     linLe numVars [(hIdx, -(mb.b1 * (1 - g))), (uIdx, 1), (vIdx, -1)] 0]
  let secondMax :=
    if mb.b0 < 2 ∧ 1 ≤ n then [linLe numVars [(1, 1), (hIdx, -1)] 0] else []
  cutGH ++ cutH ++ eqU ++ eqV ++ eqW ++ boxBounds ++ countBounds ++ secondMax

/-- Number of moving-threshold regions in `S`. -/
def movingCount : List RegionRule → ℕ
  | [] => 0
  | .fixed _ :: rest => movingCount rest
  | .moving _ :: rest => movingCount rest + 1

/-- Enumerate all threshold-count assignments for a chosen region list `S`. -/
def enumRegionConstraints (n numVars : ℕ) :
    ℕ → List RegionRule → List (List RatLinIneq)
  | _, [] => [[]]
  | mIdx, .fixed fb :: rest =>
    let cs := List.finRange (n + 2)
    let restList := enumRegionConstraints n numVars mIdx rest
    cs.flatMap fun kh =>
    cs.flatMap fun khm =>
    cs.flatMap fun kH =>
      let here := fixedBoxConstraints n numVars fb kh khm kH
      restList.map fun tail => here ++ tail
  | mIdx, .moving mb :: rest =>
    let cs := List.finRange (n + 2)
    let restList := enumRegionConstraints n numVars (mIdx + 1) rest
    cs.flatMap fun kgH =>
    cs.flatMap fun kH =>
      let here := movingBoxConstraints n numVars mIdx mb kgH kH
      restList.map fun tail => here ++ tail

/-- Enumerate the finite family of rational linear feasibility trials for sorted `p`
(Appendix D, p. 42). -/
def enumerateTrials (rules : List RegionRule) (n : ℕ) (p : Fin (n + 1) → ℚ) : List RatLP :=
  let dom := [dominantTrial n p]
  let regionSubsets := rules.sublists.filter (fun S => !S.isEmpty)
  let regTrials := regionSubsets.flatMap fun S =>
    let numVars := (n + 1) + 3 * movingCount S
    let cutLists := enumRegionConstraints n numVars 0 S
    [false, true].flatMap fun exceptionalTop =>
      let base := simplexAndCurveConstraints n numVars S exceptionalTop p
      cutLists.map fun cstrs => ⟨numVars, base ++ cstrs⟩
  dom ++ regTrials

/-- Sorted rational benchmark input `p ∈ Δ` on `n + 1` vertices (including the dummy). -/
structure SortedSimplexInput where
  n : ℕ
  p : Fin (n + 1) → ℚ
  p_nonneg : ∀ i, 0 ≤ p i
  p_sum : ∑ i, p i = 1
  p_anti : Antitone p

/-- Binary bit length of a rational number `q`. -/
def ratBitLen (q : ℚ) : ℕ :=
  q.num.natAbs.size + q.den.size

/-- Total binary bit length of a list of rationals. -/
def listRatBitLen (xs : List ℚ) : ℕ :=
  (xs.map fun q => 1 + ratBitLen q).sum

/-- Encode a natural number in binary inside `Computability.Γ'`. -/
def encodeNatΓ' (k : ℕ) : List Computability.Γ' :=
  (Computability.encodeNat k).map Computability.Γ'.bit

/-- Encode an integer in `Computability.Γ'`. -/
def encodeInt (z : ℤ) : List Computability.Γ' :=
  Computability.Γ'.bit (decide (0 ≤ z)) :: encodeNatΓ' z.natAbs

/-- Encode a rational in `Computability.Γ'`. -/
def encodeRat (q : ℚ) : List Computability.Γ' :=
  [Computability.Γ'.bra] ++ encodeInt q.num ++ [Computability.Γ'.comma] ++
    encodeNatΓ' q.den ++ [Computability.Γ'.ket]

/-- Encode a list of rationals in `Computability.Γ'`. -/
def encodeListRat (xs : List ℚ) : List Computability.Γ' :=
  xs.flatMap encodeRat

/-- Encode a sorted simplex input `(n, p)` in binary (`length = Θ(n + bitLength(p))`). -/
def encodeSortedSimplexInput (inp : SortedSimplexInput) : List Computability.Γ' :=
  encodeListRat (List.ofFn inp.p)

/-- Encode a rational linear inequality in `Computability.Γ'`. -/
def encodeRatLinIneq (c : RatLinIneq) : List Computability.Γ' :=
  [Computability.Γ'.bra] ++ encodeListRat c.coeffs ++ [Computability.Γ'.comma] ++
    encodeRat c.rhs ++ [Computability.Γ'.ket]

/-- Encode a rational linear feasibility problem in `Computability.Γ'`. -/
def encodeRatLP (lp : RatLP) : List Computability.Γ' :=
  [Computability.Γ'.bra] ++ encodeNatΓ' lp.numVars ++
    [Computability.Γ'.comma] ++ (lp.constraints.flatMap encodeRatLinIneq) ++ [Computability.Γ'.ket]

/-- Encode a list of rational LPs in `Computability.Γ'`. -/
def encodeListRatLP (lps : List RatLP) : List Computability.Γ' :=
  lps.flatMap encodeRatLP

/-- Split a leading prefix of `.bit` symbols from a `List Computability.Γ'`. -/
def takeBits : List Computability.Γ' → List Bool × List Computability.Γ'
  | .bit b :: rest => let p := takeBits rest; (b :: p.1, p.2)
  | rest => ([], rest)

/-- Prefix parser for `encodeInt`. -/
def parseInt : List Computability.Γ' → Option (ℤ × List Computability.Γ')
  | .bit pos :: rest =>
    let p := takeBits rest
    let mag : ℤ := (Computability.decodeNat p.1 : ℤ)
    some (if pos then mag else -mag, p.2)
  | _ => none

/-- Prefix parser for `encodeRat`. -/
def parseRat : List Computability.Γ' → Option (ℚ × List Computability.Γ')
  | .bra :: r1 =>
    match parseInt r1 with
    | some (num, .comma :: r2) =>
      let p := takeBits r2
      match p.2 with
      | .ket :: r3 => some ((num : ℚ) / (Computability.decodeNat p.1 : ℚ), r3)
      | _ => none
    | _ => none
  | _ => none

/-- Bounded prefix parser for concatenated bracketed encodings. -/
def parseMany {α : Type} (p : List Computability.Γ' → Option (α × List Computability.Γ')) :
    ℕ → List Computability.Γ' → Option (List α × List Computability.Γ')
  | 0, rest => some ([], rest)
  | fuel + 1, l@(.bra :: _) =>
    match p l with
    | some (a, rest) =>
      match parseMany p fuel rest with
      | some (as, tl) => some (a :: as, tl)
      | none => none
    | none => none
  | _ + 1, rest => some ([], rest)

/-- Prefix parser for `encodeRatLinIneq`. -/
def parseRatLinIneq : List Computability.Γ' → Option (RatLinIneq × List Computability.Γ')
  | .bra :: r1 =>
    match parseMany parseRat r1.length r1 with
    | some (coeffs, .comma :: r2) =>
      match parseRat r2 with
      | some (rhs, .ket :: r3) => some (⟨coeffs, rhs⟩, r3)
      | _ => none
    | _ => none
  | _ => none

/-- Prefix parser for `encodeRatLP`. -/
def parseRatLP : List Computability.Γ' → Option (RatLP × List Computability.Γ')
  | .bra :: r1 =>
    let p := takeBits r1
    match p.2 with
    | .comma :: r2 =>
      match parseMany parseRatLinIneq r2.length r2 with
      | some (cstrs, .ket :: r3) => some (⟨Computability.decodeNat p.1, cstrs⟩, r3)
      | _ => none
    | _ => none
  | _ => none

/-- Decoder for `SortedSimplexInput`. -/
def decodeSortedSimplexInput (l : List Computability.Γ') : Option SortedSimplexInput :=
  match parseMany parseRat l.length l with
  | some (xs, []) =>
    if h : 0 < xs.length then
      let n := xs.length - 1
      let p : Fin (n + 1) → ℚ := fun i => xs[i.1]'(by omega)
      if h_nn : ∀ i, 0 ≤ p i then
        if h_sum : ∑ i, p i = 1 then
          if h_anti : Antitone p then
            some ⟨n, p, h_nn, h_sum, h_anti⟩
          else none
        else none
      else none
    else none
  | _ => none

/-- Finite-alphabet binary encoding of `List ℚ`. -/
def finEncodingListRat : Computability.FinEncoding (List ℚ) where
  Γ := Computability.Γ'
  ΓFin := inferInstance
  encode := encodeListRat
  decode l :=
    match parseMany parseRat l.length l with
    | some (xs, []) => some xs
    | _ => none
  decode_encode xs := by
    have htake : ∀ (bs : List Bool) {c : Computability.Γ'}, (∀ b, c ≠ .bit b) → ∀ tl,
        takeBits (bs.map Computability.Γ'.bit ++ c :: tl) = (bs, c :: tl) := fun bs {c} hc tl => by
      induction bs with
      | nil => cases c <;> simp [takeBits] at hc ⊢
      | cons b bs ih => simpa [takeBits] using congrArg (fun p => (b :: p.1, p.2)) ih
    have hpint : ∀ (z : ℤ) {c : Computability.Γ'}, (∀ b, c ≠ .bit b) → ∀ tl,
        parseInt (encodeInt z ++ c :: tl) = some (z, c :: tl) := fun z {c} hc tl => by
      simp only [encodeInt, encodeNatΓ', parseInt, List.cons_append, htake _ hc,
        Computability.decode_encodeNat, decide_eq_true_eq]
      split_ifs with h
      · simp [Int.natAbs_of_nonneg h]
      · have hneg : z < 0 := Int.lt_of_not_ge h
        simp only [Option.some.injEq, Prod.mk.injEq, and_true]
        omega
    have hprat : ∀ (q : ℚ) tl, parseRat (encodeRat q ++ tl) = some (q, tl) := fun q tl => by
      simp only [encodeRat, List.append_assoc, List.cons_append, List.nil_append, parseRat]
      rw [hpint q.num (by intro b; simp) (encodeNatΓ' q.den ++ Computability.Γ'.ket :: tl)]
      simp only [encodeNatΓ']
      rw [htake _ (by intro b; simp) tl]
      simp only [Computability.decode_encodeNat, Rat.num_div_den]
    have hpmany : ∀ (ys : List ℚ) (tl : List Computability.Γ'),
        tl.head? ≠ some Computability.Γ'.bra →
        ∀ fuel, ys.length ≤ fuel →
        parseMany parseRat fuel (ys.flatMap encodeRat ++ tl) = some (ys, tl) := by
      intro ys tl htl fuel hf
      induction ys generalizing fuel with
      | nil =>
        cases fuel with
        | zero => rfl
        | succ f =>
          cases tl with
          | nil => rfl
          | cons b bs =>
            have hb : b ≠ Computability.Γ'.bra := by simpa using htl
            cases b <;> simp [parseMany] at hb ⊢
      | cons a as ih =>
        cases fuel with
        | zero => simp at hf
        | succ f =>
          have hcons : ∃ rest,
              encodeRat a ++ (as.flatMap encodeRat ++ tl) = Computability.Γ'.bra :: rest :=
            ⟨encodeInt a.num ++ Computability.Γ'.comma :: encodeNatΓ' a.den ++
              Computability.Γ'.ket :: (as.flatMap encodeRat ++ tl), by simp [encodeRat]⟩
          obtain ⟨rest, hrest⟩ := hcons
          simp only [List.flatMap_cons, List.append_assoc]
          rw [hrest, parseMany, ← hrest, hprat a (as.flatMap encodeRat ++ tl)]
          dsimp only
          rw [ih f (by simp only [List.length_cons] at hf; omega)]
    have hlen : ∀ ys : List ℚ, ys.length ≤ (ys.flatMap encodeRat).length := fun ys => by
      induction ys with
      | nil => simp
      | cons a as ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have : 1 ≤ (encodeRat a).length := by simp [encodeRat]
        omega
    have h1 := hpmany xs [] (by simp) (xs.flatMap encodeRat).length (hlen xs)
    rw [List.append_nil] at h1
    change (match parseMany parseRat (encodeListRat xs).length (encodeListRat xs) with
      | some (xs_1, []) => some xs_1
      | _ => none) = some xs
    rw [show encodeListRat xs = xs.flatMap encodeRat from rfl, h1]

/-- Finite-alphabet binary encoding of `SortedSimplexInput`. -/
def finEncodingSortedSimplexInput : Computability.FinEncoding SortedSimplexInput where
  Γ := Computability.Γ'
  ΓFin := inferInstance
  encode := encodeSortedSimplexInput
  decode := decodeSortedSimplexInput
  decode_encode inp := by
    have hdec := finEncodingListRat.decode_encode (List.ofFn inp.p)
    change (match parseMany parseRat (encodeListRat (List.ofFn inp.p)).length
        (encodeListRat (List.ofFn inp.p)) with
      | some (xs, []) => some xs
      | _ => none) = some (List.ofFn inp.p) at hdec
    cases hm : parseMany parseRat (encodeListRat (List.ofFn inp.p)).length
        (encodeListRat (List.ofFn inp.p)) with
    | none => rw [hm] at hdec; simp at hdec
    | some val =>
      rcases val with ⟨xs, tl⟩
      cases tl with
      | nil =>
        rw [hm] at hdec
        dsimp only at hdec
        obtain rfl : xs = List.ofFn inp.p := Option.some.inj hdec
        have hlen : 0 < (List.ofFn inp.p).length := by simp
        have hlen_eq : (List.ofFn inp.p).length - 1 = inp.n := by simp
        have hmk : ∀ {m₁ m₂ : ℕ} (hm_eq : m₁ = m₂)
            (f₁ : Fin (m₁ + 1) → ℚ) (f₂ : Fin (m₂ + 1) → ℚ)
            (hnn₁ : ∀ i, 0 ≤ f₁ i) (hnn₂ : ∀ i, 0 ≤ f₂ i)
            (hs₁ : ∑ i, f₁ i = 1) (hs₂ : ∑ i, f₂ i = 1)
            (ha₁ : Antitone f₁) (ha₂ : Antitone f₂),
            (∀ i : Fin (m₁ + 1), f₁ i = f₂ ⟨i.1, by omega⟩) →
            (⟨m₁, f₁, hnn₁, hs₁, ha₁⟩ : SortedSimplexInput) = ⟨m₂, f₂, hnn₂, hs₂, ha₂⟩ := by
          rintro m₁ _ rfl f₁ f₂ hnn₁ hnn₂ hs₁ hs₂ ha₁ ha₂ hf
          congr
          funext i
          exact hf i
        have hnn : ∀ i : Fin ((List.ofFn inp.p).length - 1 + 1),
            0 ≤ (List.ofFn inp.p)[i.1]'(by omega) := fun i => by
          rw [List.getElem_ofFn]; exact inp.p_nonneg _
        have hsum : ∑ i : Fin ((List.ofFn inp.p).length - 1 + 1),
            (List.ofFn inp.p)[i.1]'(by omega) = 1 := by
          have hfin : ∀ {m₁ m₂ : ℕ} (hm_eq : m₁ = m₂) (f : Fin m₂ → ℚ),
              ∑ i : Fin m₁, f ⟨i.1, by omega⟩ = ∑ i : Fin m₂, f i := by
            rintro m₁ _ rfl f; rfl
          simp_rw [List.getElem_ofFn]
          rw [hfin (by simp : (List.ofFn inp.p).length - 1 + 1 = inp.n + 1) inp.p]
          exact inp.p_sum
        have hanti : Antitone (fun i : Fin ((List.ofFn inp.p).length - 1 + 1) =>
            (List.ofFn inp.p)[i.1]'(by omega)) := fun i j hij => by
          simp only [List.getElem_ofFn]
          exact inp.p_anti hij
        dsimp only [decodeSortedSimplexInput, encodeSortedSimplexInput]
        rw [hm]
        dsimp only
        rw [dif_pos hlen, dif_pos hnn, dif_pos hsum, dif_pos hanti]
        exact congrArg some (hmk hlen_eq _ inp.p hnn inp.p_nonneg hsum inp.p_sum hanti inp.p_anti
          (fun i => by rw [List.getElem_ofFn]))
      | cons _ _ => rw [hm] at hdec; simp at hdec

/-- Finite-alphabet binary encoding of `List RatLP`. -/
def finEncodingListRatLP : Computability.FinEncoding (List RatLP) where
  Γ := Computability.Γ'
  ΓFin := inferInstance
  encode := encodeListRatLP
  decode l :=
    match parseMany parseRatLP l.length l with
    | some (lps, []) => some lps
    | _ => none
  decode_encode lps := by
    have htake : ∀ (bs : List Bool) {c : Computability.Γ'}, (∀ b, c ≠ .bit b) → ∀ tl,
        takeBits (bs.map Computability.Γ'.bit ++ c :: tl) = (bs, c :: tl) := fun bs {c} hc tl => by
      induction bs with
      | nil => cases c <;> simp [takeBits] at hc ⊢
      | cons b bs ih => simpa [takeBits] using congrArg (fun p => (b :: p.1, p.2)) ih
    have hpint : ∀ (z : ℤ) {c : Computability.Γ'}, (∀ b, c ≠ .bit b) → ∀ tl,
        parseInt (encodeInt z ++ c :: tl) = some (z, c :: tl) := fun z {c} hc tl => by
      simp only [encodeInt, encodeNatΓ', parseInt, List.cons_append, htake _ hc,
        Computability.decode_encodeNat, decide_eq_true_eq]
      split_ifs with h
      · simp [Int.natAbs_of_nonneg h]
      · have hneg : z < 0 := Int.lt_of_not_ge h
        simp only [Option.some.injEq, Prod.mk.injEq, and_true]
        omega
    have hprat : ∀ (q : ℚ) tl, parseRat (encodeRat q ++ tl) = some (q, tl) := fun q tl => by
      simp only [encodeRat, List.append_assoc, List.cons_append, List.nil_append, parseRat]
      rw [hpint q.num (by intro b; simp) (encodeNatΓ' q.den ++ Computability.Γ'.ket :: tl)]
      simp only [encodeNatΓ']
      rw [htake _ (by intro b; simp) tl]
      simp only [Computability.decode_encodeNat, Rat.num_div_den]
    have hpmany : ∀ {α : Type} (enc : α → List Computability.Γ')
        (p : List Computability.Γ' → Option (α × List Computability.Γ')),
        (∀ a tl, p (enc a ++ tl) = some (a, tl)) →
        (∀ a, (enc a).head? = some Computability.Γ'.bra) →
        ∀ (ys : List α) (tl : List Computability.Γ'),
          tl.head? ≠ some Computability.Γ'.bra →
        ∀ fuel, ys.length ≤ fuel →
        parseMany p fuel (ys.flatMap enc ++ tl) = some (ys, tl) := by
      intro α enc p hp hbra ys tl htl fuel hf
      induction ys generalizing fuel with
      | nil =>
        cases fuel with
        | zero => rfl
        | succ f =>
          cases tl with
          | nil => rfl
          | cons b bs =>
            have hb : b ≠ Computability.Γ'.bra := by simpa using htl
            cases b <;> simp [parseMany] at hb ⊢
      | cons a as ih =>
        cases fuel with
        | zero => simp at hf
        | succ f =>
          obtain ⟨rest, hrest⟩ : ∃ rest,
              enc a ++ (as.flatMap enc ++ tl) = Computability.Γ'.bra :: rest := by
            cases he : enc a with
            | nil => have := hbra a; rw [he] at this; simp at this
            | cons c cs =>
              have hc : c = Computability.Γ'.bra := by
                have := hbra a; rw [he] at this; simpa using this
              exact ⟨cs ++ (as.flatMap enc ++ tl), by simp [hc]⟩
          simp only [List.flatMap_cons, List.append_assoc]
          rw [hrest, parseMany, ← hrest, hp a (as.flatMap enc ++ tl)]
          dsimp only
          rw [ih f (by simp only [List.length_cons] at hf; omega)]
    have hlen : ∀ {α : Type} (enc : α → List Computability.Γ'), (∀ a, 1 ≤ (enc a).length) →
        ∀ ys : List α, ys.length ≤ (ys.flatMap enc).length := fun enc hne ys => by
      induction ys with
      | nil => simp
      | cons a as ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have := hne a
        omega
    have hpineq : ∀ (c : RatLinIneq) tl,
        parseRatLinIneq (encodeRatLinIneq c ++ tl) = some (c, tl) := fun c tl => by
      simp only [encodeRatLinIneq, List.append_assoc, List.cons_append, List.nil_append, parseRatLinIneq]
      have h1 := hpmany encodeRat parseRat hprat (fun q => by simp [encodeRat]) c.coeffs
        (Computability.Γ'.comma :: encodeRat c.rhs ++ Computability.Γ'.ket :: tl) (by simp)
        (encodeListRat c.coeffs ++
          (Computability.Γ'.comma :: (encodeRat c.rhs ++ Computability.Γ'.ket :: tl))).length
        (by
          have := hlen encodeRat (fun q => by simp [encodeRat]) c.coeffs
          simp only [encodeListRat, List.length_append, List.length_cons]
          omega)
      simp only [encodeListRat, List.append_assoc, List.cons_append] at h1
      change (match parseMany parseRat
          (c.coeffs.flatMap encodeRat ++
            Computability.Γ'.comma :: (encodeRat c.rhs ++ Computability.Γ'.ket :: tl)).length
          (c.coeffs.flatMap encodeRat ++
            Computability.Γ'.comma :: (encodeRat c.rhs ++ Computability.Γ'.ket :: tl)) with
        | some (coeffs, .comma :: r2) =>
          match parseRat r2 with
          | some (rhs, .ket :: r3) => some ({ coeffs := coeffs, rhs := rhs }, r3)
          | _ => none
        | _ => none) = some (c, tl)
      rw [h1]
      simp only [List.append_assoc, List.cons_append, hprat]
    have hplp : ∀ (lp : RatLP) tl, parseRatLP (encodeRatLP lp ++ tl) = some (lp, tl) := fun lp tl => by
      simp only [encodeRatLP, List.append_assoc, List.cons_append, List.nil_append, parseRatLP, encodeNatΓ']
      rw [htake _ (by intro b; simp)
        (lp.constraints.flatMap encodeRatLinIneq ++ Computability.Γ'.ket :: tl)]
      simp only [Computability.decode_encodeNat]
      have h1 := hpmany encodeRatLinIneq parseRatLinIneq hpineq
        (fun c => by simp [encodeRatLinIneq]) lp.constraints (Computability.Γ'.ket :: tl) (by simp)
        (lp.constraints.flatMap encodeRatLinIneq ++ Computability.Γ'.ket :: tl).length
        (by
          have := hlen encodeRatLinIneq (fun c => by simp [encodeRatLinIneq]) lp.constraints
          simp only [List.length_append, List.length_cons]
          omega)
      change (match parseMany parseRatLinIneq
          (lp.constraints.flatMap encodeRatLinIneq ++ Computability.Γ'.ket :: tl).length
          (lp.constraints.flatMap encodeRatLinIneq ++ Computability.Γ'.ket :: tl) with
        | some (cstrs, .ket :: r3) => some ({ numVars := lp.numVars, constraints := cstrs }, r3)
        | _ => none) = some (lp, tl)
      rw [h1]
    have h1 := hpmany encodeRatLP parseRatLP hplp (fun lp => by simp [encodeRatLP]) lps []
      (by simp) (lps.flatMap encodeRatLP).length
      (hlen encodeRatLP (fun lp => by simp [encodeRatLP]) lps)
    rw [List.append_nil] at h1
    change (match parseMany parseRatLP (encodeListRatLP lps).length (encodeListRatLP lps) with
      | some (lps_1, []) => some lps_1
      | _ => none) = some lps
    rw [show encodeListRatLP lps = lps.flatMap encodeRatLP from rfl, h1]

end ClmDFiniteLP

/-- Claim D.3 (paper p.42). Exactly the paper's statement, as a Prop. -/
def S_clm_d_finite_lp : Prop :=
  ∀ (rules : List ClmDFiniteLP.RegionRule),
    ClmDFiniteLP.ValidRegionCollection rules →
    -- Constant-sized template family independent of `n`, yielding polynomially many LP trials
    -- once threshold counts are enumerated:
    (∃ (numTemplates maxThresholds : ℕ),
      (∀ (inp : ClmDFiniteLP.SortedSimplexInput),
        (ClmDFiniteLP.enumerateTrials rules inp.n inp.p).length ≤
          numTemplates * (inp.n + 2) ^ maxThresholds)) ∧
    -- (1) Every sorted Lemma 7.2 witness `d*` is feasible for some trial in the family:
    (∀ (inp : ClmDFiniteLP.SortedSimplexInput) (dStar : Fin (inp.n + 1) → ℝ),
      dStar ∈ stdSimplex ℝ (Fin (inp.n + 1)) →
      Antitone dStar →
      (∀ i : Fin (inp.n + 1),
        ClmDFiniteLP.delta * dStar i ≤ (inp.p i : ℝ) ∧
        (inp.p i : ℝ) ≤ ClmDFiniteLP.upperEnd rules dStar i) →
      ∃ lp ∈ ClmDFiniteLP.enumerateTrials rules inp.n inp.p,
        ∃ x : Fin lp.numVars → ℝ,
          lp.FeasibleReal x ∧
          ∃ hlen : inp.n + 1 ≤ lp.numVars,
            ∀ i : Fin (inp.n + 1), x ⟨i.1, lt_of_lt_of_le i.2 hlen⟩ = dStar i) ∧
    -- (2) Enumeration and rational LP solving run in time polynomial in `n` and the bit length
    --     of `p`, returning a rational selection vector `d ∈ Δ` of polynomial bit length:
    (Nonempty (Turing.TM2ComputableInPolyTime
      ClmDFiniteLP.finEncodingSortedSimplexInput ClmDFiniteLP.finEncodingListRatLP
      (fun inp : ClmDFiniteLP.SortedSimplexInput =>
        ClmDFiniteLP.enumerateTrials rules inp.n inp.p)) ∧
     ∃ (solveFn : ClmDFiniteLP.SortedSimplexInput → List ℚ) (P : Polynomial ℕ),
      Nonempty (Turing.TM2ComputableInPolyTime
        ClmDFiniteLP.finEncodingSortedSimplexInput ClmDFiniteLP.finEncodingListRat solveFn) ∧
      ∀ inp : ClmDFiniteLP.SortedSimplexInput,
        let dList := solveFn inp
        let d : Fin (inp.n + 1) → ℚ := fun i => dList.getD i.1 0
        dList.length = inp.n + 1 ∧
        d ∈ stdSimplex ℚ (Fin (inp.n + 1)) ∧
        Antitone d ∧
        (∃ lp ∈ ClmDFiniteLP.enumerateTrials rules inp.n inp.p,
          ∃ x : Fin lp.numVars → ℚ,
            lp.FeasibleRat x ∧
            ∃ hlen : inp.n + 1 ≤ lp.numVars,
              ∀ i : Fin (inp.n + 1), d i = x ⟨i.1, lt_of_lt_of_le i.2 hlen⟩) ∧
        (∀ i : Fin (inp.n + 1),
          ClmDFiniteLP.delta * (d i : ℝ) ≤ (inp.p i : ℝ) ∧
          (inp.p i : ℝ) ≤ ClmDFiniteLP.upperEnd rules (fun j => (d j : ℝ)) i) ∧
        ClmDFiniteLP.listRatBitLen dList ≤
          P.eval (inp.n + 1 + ClmDFiniteLP.listRatBitLen (List.ofFn inp.p)))

end UL
