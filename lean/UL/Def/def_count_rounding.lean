import Mathlib
import UL.Def.def_worst_case_list_rstar
import UL.Def.def_count_region
set_option autoImplicit false

/-! Rounding the counts (Section 8.4) (paper p.25). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

/-- Predicate expressing that `[a, aHi] × [b, bHi]` is a count rectangle with grid step `ω`:
`1 / ω` is a power of two (`2 ^ m`), `a` and `b` are integer multiples of `ω`, the first-coordinate
side is `ω` (`aHi = a + ω`), and the second-coordinate side is `ω` or `0`
(`bHi = b + ω` or `bHi = b`) (Section 8.4, p. 25). -/
def IsCountRectangleBounds (a b aHi bHi ω : ℝ) : Prop :=
  0 < ω ∧
  (∃ m : ℕ, 1 / ω = (2 : ℝ) ^ m) ∧
  (∃ ia : ℤ, a = (ia : ℝ) * ω) ∧
  (∃ ib : ℤ, b = (ib : ℝ) * ω) ∧
  aHi = a + ω ∧
  (bHi = b + ω ∨ bHi = b)

/-- A count rectangle with lower left corner `(a, b)`, first-coordinate side `ω`, and
second-coordinate side `side1` (`ω` or `0`) (Section 8.4, p. 25). -/
structure CountRectangle where
  a : ℝ
  b : ℝ
  ω : ℝ
  side1 : ℝ

/-- The closed rectangle `[a, a + ω] × [b, b + side1]` in the `(n₀, n₁)`-plane
(Section 8.4, p. 25). -/
def CountRectangle.rect (r : CountRectangle) : Set (ℝ × ℝ) :=
  Set.Icc r.a (r.a + r.ω) ×ˢ Set.Icc r.b (r.b + r.side1)

/-- Validity condition for a count rectangle `r`: `1 / ω` is a power of two, `a` and `b` are
multiples of `ω`, and the second-coordinate side `side1` is `ω` or `0` (Section 8.4, p. 25). -/
def CountRectangle.Valid (r : CountRectangle) : Prop :=
  IsCountRectangleBounds r.a r.b (r.a + r.ω) (r.b + r.side1) r.ω

/-- Predicate expressing that a `CountRegion` from Section 8.3 has the geometry of a count
rectangle of grid step `ω` (Section 8.4, p. 25). -/
def CountRegion.IsCountRectangle (reg : CountRegion) (ω : ℝ) : Prop :=
  IsCountRectangleBounds reg.n0Lo reg.n1Lo reg.n0Hi reg.n1Hi ω

/-- Rounding a single count `y` to a neighboring multiple of `ω` using a random variable
`ϑ ∈ [0, 1)`: rounds `y / ω` up to `⌊y / ω⌋ + 1` if `ϑ < Int.fract (y / ω)`, and down to
`⌊y / ω⌋` otherwise (Section 8.4, p. 25). -/
noncomputable def roundCountCoord (ω y ϑ : ℝ) : ℝ :=
  ((⌊y / ω⌋ + if ϑ < Int.fract (y / ω) then (1 : ℤ) else 0 : ℤ) : ℝ) * ω

/-- Common-uniform rounding of a count pair `(y₀, y₁)` to neighboring multiples of `ω` using a
single shared `ϑ ∈ [0, 1)` (Section 8.4, p. 25). -/
noncomputable def roundCountPair (ω y₀ y₁ ϑ : ℝ) : ℝ × ℝ :=
  (roundCountCoord ω y₀ ϑ, roundCountCoord ω y₁ ϑ)

/-- Uniform probability measure for `ϑ ∈ [0, 1)`, obtained by restricting Lebesgue measure on `ℝ`
to `Set.Ico 0 1` (Section 8.4, p. 25). -/
noncomputable def roundUniformMeasure : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)

/-- Pushforward probability distribution on `ℝ × ℝ` of the rounded pair `k = (k₀, k₁)` under
`ϑ ~ Uniform([0, 1))` (Section 8.4, pp. 25–26). -/
noncomputable def roundCountLaw (ω y₀ y₁ : ℝ) : MeasureTheory.Measure (ℝ × ℝ) :=
  roundUniformMeasure.map (roundCountPair ω y₀ y₁)

/-- Probability `ρ_k` of a pair `k = (k₀, k₁)` under the common-uniform rounding of `(y₀, y₁)`
at grid step `ω` with `ϑ ∈ [0, 1)` (Section 8.4, pp. 25–26). -/
noncomputable def roundCountProb (ω y₀ y₁ : ℝ) (k : ℝ × ℝ) : ℝ :=
  (roundUniformMeasure {ϑ : ℝ | roundCountPair ω y₀ y₁ ϑ = k}).toReal

/-- Finite support of the common-uniform rounding of `(y₀, y₁)` at step `ω`: the set of pairs
`k = (k₀, k₁)` occurring with strictly positive probability `ρ_k > 0` (Section 8.4, pp. 25–26). -/
noncomputable def roundCountSupport (ω y₀ y₁ : ℝ) : Finset (ℝ × ℝ) :=
  open Classical in
  let q₀ : ℤ := ⌊y₀ / ω⌋
  let q₁ : ℤ := ⌊y₁ / ω⌋
  let grid₀ : Finset ℝ := {(q₀ : ℝ) * ω, ((q₀ + 1 : ℤ) : ℝ) * ω}
  let grid₁ : Finset ℝ := {(q₁ : ℝ) * ω, ((q₁ + 1 : ℤ) : ℝ) * ω}
  (grid₀ ×ˢ grid₁).filter (fun k => 0 < roundCountProb ω y₀ y₁ k)

/-- Common-uniform rounding of the rival counts `(y₀, y₁)` of a moving-threshold triple `tr`,
profile `d`, and tested selection probability `t` at grid step `ω` and sample `ϑ ∈ [0, 1)`
(Section 8.4, p. 25). -/
noncomputable def layerRoundCountPair {ι : Type*} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ)
    (t ω ϑ : ℝ) : ℝ × ℝ :=
  roundCountPair ω (layerRivalY0 tr d t) (layerRivalY1 tr d t) ϑ

/-- Probability `ρ_k` for the common-uniform rounding of the rival counts `(y₀, y₁)` of
`(tr, d, t)` at grid step `ω` (Section 8.4, pp. 25–26). -/
noncomputable def layerRoundCountProb {ι : Type*} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ)
    (t ω : ℝ) (k : ℝ × ℝ) : ℝ :=
  roundCountProb ω (layerRivalY0 tr d t) (layerRivalY1 tr d t) k

/-- Finite support of the common-uniform rounding of the rival counts `(y₀, y₁)` of `(tr, d, t)`
at grid step `ω` (Section 8.4, pp. 25–26). -/
noncomputable def layerRoundCountSupport {ι : Type*} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ)
    (t ω : ℝ) : Finset (ℝ × ℝ) :=
  roundCountSupport ω (layerRivalY0 tr d t) (layerRivalY1 tr d t)

end UL
