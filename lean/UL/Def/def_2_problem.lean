import Mathlib
set_option autoImplicit false

/-! Section 2 (The problem) (paper p.6). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

open MeasureTheory

/-- An online arrival for offline vertex set `Fin n`, revealing a nonnegative weight
`weight i ≥ 0` for each offline vertex `i : Fin n` (a missing edge has weight `0`). -/
@[ext]
structure Arrival (n : ℕ) where
  weight : Fin n → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i

/-- A randomized online algorithm for offline vertex set `L = Fin n` against an oblivious
adversary. Its internal probability space `(Ω, μ)` is fixed independently of the input.
At each arrival `w`, given `ω : Ω` and the chronological list `history` of previously seen
arrivals (without knowing the total number of arrivals or future arrivals), it immediately and
irrevocably outputs `some i` to assign `w` to offline vertex `i` or `none` to discard `w`. -/
structure RandomizedOnlineAlgorithm (n : ℕ) where
  Ω : Type
  [instMeasurableSpace : MeasurableSpace Ω]
  μ : Measure Ω
  [isProbabilityMeasure : IsProbabilityMeasure μ]
  assign : Ω → List (Arrival n) → Arrival n → Option (Fin n)
  measurable_assign : ∀ (history : List (Arrival n)) (w : Arrival n) (c : Option (Fin n)),
    MeasurableSet {ω | assign ω history w = c}

/-- Free-disposal update of the current offline vertex values `R` upon arrival `a` with
assignment decision `c`: assigning `a` to `i` sets `R_i` to `max (R i) (a.weight i)`
(implicitly disposing of any lighter previously assigned edge); discarding leaves `R`
unchanged. -/
def updateValues {n : ℕ} (R : Fin n → ℝ) (a : Arrival n) (c : Option (Fin n)) : Fin n → ℝ :=
  fun i => if c = some i then max (R i) (a.weight i) else R i

/-- The current value `R_i` of each offline vertex `i : Fin n` after processing the first `t`
arrivals of `input` under `alg` at sample `ω`. Initially every vertex has value `0`; by free
disposal, after `t` arrivals `R_i` is the largest weight among arrivals in `input.take t`
assigned to `i` (`0` if none). -/
def currentValues {n : ℕ} (alg : RandomizedOnlineAlgorithm n) (ω : alg.Ω)
    (input : List (Arrival n)) : ℕ → Fin n → ℝ
  | 0 => fun _ => 0
  | t + 1 =>
    let R := currentValues alg ω input t
    if h : t < input.length then
      updateValues R (input[t]) (alg.assign ω (input.take t) (input[t]))
    else R

/-- The final total value `ALG = ∑ i, R_i` retained by `alg` on `input` at sample `ω`. -/
def algValue {n : ℕ} (alg : RandomizedOnlineAlgorithm n) (ω : alg.Ω)
    (input : List (Arrival n)) : ℝ :=
  ∑ i : Fin n, currentValues alg ω input input.length i

/-- The expected final total value `𝔼[ALG]` of `alg` on `input`. -/
noncomputable def expectedAlgValue {n : ℕ} (alg : RandomizedOnlineAlgorithm n)
    (input : List (Arrival n)) : ℝ :=
  ∫ ω, algValue alg ω input ∂alg.μ

/-- A bipartite matching between `m` arrivals (`Fin m`) and `n` offline vertices (`Fin n`),
represented as a finite set of `(arrival, offline)` edges where each arrival and each offline
vertex is incident to at most one edge. -/
def IsMatching (m n : ℕ) (M : Finset (Fin m × Fin n)) : Prop :=
  (∀ ⦃k i₁ i₂⦄, (k, i₁) ∈ M → (k, i₂) ∈ M → i₁ = i₂) ∧
  (∀ ⦃k₁ k₂ i⦄, (k₁, i) ∈ M → (k₂, i) ∈ M → k₁ = k₂)

/-- The total weight of a matching `M` in the bipartite graph specified by `input`. -/
def matchingWeight {n : ℕ} (input : List (Arrival n))
    (M : Finset (Fin input.length × Fin n)) : ℝ :=
  ∑ e ∈ M, (input.get e.1).weight e.2

/-- `OPT` for `input`: the maximum weight of a matching in the whole graph, computed in
hindsight. -/
noncomputable def optValue {n : ℕ} (input : List (Arrival n)) : ℝ :=
  sSup { w : ℝ | ∃ M : Finset (Fin input.length × Fin n),
    IsMatching input.length n M ∧ w = matchingWeight input M }

/-- A randomized online algorithm `alg` is `γ`-competitive if `𝔼[ALG] ≥ γ · OPT` on every
finite input. -/
def IsCompetitive {n : ℕ} (alg : RandomizedOnlineAlgorithm n) (γ : ℝ) : Prop :=
  ∀ input : List (Arrival n), expectedAlgValue alg input ≥ γ * optValue input

end UL
