import Mathlib
import UL.Def.def_4_1
import UL.Def.alg_1
import UL.Def.def_5_2
import UL.Def.def_5_7
import UL.Def.def_sec7_constants
set_option autoImplicit false

namespace UL

/-- Closed graph from finitely many continuous rules (Section 7.5) (paper p.22). Exactly the paper's statement, as a Prop. -/
def S_clm_finite_rules_closed_graph : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (T : CostTable)
    {R : Type*} [Fintype R]
    (C : R → Set (ι → ℝ))
    (uRule : R → (ι → ℝ) → ι → ℝ),
    (∀ r : R, C r ⊆ stdSimplex ℝ ι) →
    (∀ r : R, IsClosed (C r)) →
    (stdSimplex ℝ ι ⊆ ⋃ r : R, C r) →
    (∀ r : R, ∀ i : ι, ContinuousOn (fun d => uRule r d i) (C r)) →
    (∀ r : R, ∀ d ∈ C r,
      (∀ i : ι, sec7Delta * d i ≤ uRule r d i ∧ uRule r d i ≤ d i / sec7M) ∧
      1 ≤ ∑ i : ι, uRule r d i) →
    (∀ r : R, ∀ d ∈ C r, ∀ i : ι, 0 < d i →
      ∀ b ∈ Set.Icc (sec7Delta * d i) (uRule r d i), b ≤ 1 →
        ∃ Z : PermanentOrder ι → ℝ → ℝ,
          (∀ π : PermanentOrder ι, IsControl (d i) (alg1PredMass d π i) (Z π)) ∧
          ∀ s ∈ ({0, 1 - b} : Set ℝ), ∀ σ ∈ ({0, 1} : Set ℝ),
            meshTestPasses T i d Z b s σ) →
    let u : (ι → ℝ) → ι → ℝ := fun d i =>
      sSup {y : ℝ | ∃ r : R, d ∈ C r ∧ y = uRule r d i}
    IsClosed {dq : stdSimplex ℝ ι × stdSimplex ℝ ι |
      ∀ i : ι, sec7Delta * (dq.1 : ι → ℝ) i ≤ (dq.2 : ι → ℝ) i ∧
        (dq.2 : ι → ℝ) i ≤ u (dq.1 : ι → ℝ) i} ∧
    ∀ p ∈ stdSimplex ℝ ι,
      ∃ d ∈ stdSimplex ℝ ι, ∃ Z : ι → PermanentOrder ι → ℝ → ℝ,
        (∀ i : ι, sec7Delta * d i ≤ p i ∧ p i ≤ u d i) ∧
        (∀ i : ι, 0 < p i → sec7M * p i ≤ d i ∧ 0 < sec7M * p i) ∧
        (∀ i : ι, 0 < d i →
          (∀ π : PermanentOrder ι, IsControl (d i) (alg1PredMass d π i) (Z i π)) ∧
          ∀ s ∈ ({0, 1 - p i} : Set ℝ), ∀ σ ∈ ({0, 1} : Set ℝ),
            meshTestPasses T i d (Z i) (p i) s σ)

end UL
