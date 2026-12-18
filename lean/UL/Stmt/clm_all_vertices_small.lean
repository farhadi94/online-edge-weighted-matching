import Mathlib
import UL.Def.def_4_1
import UL.Def.def_4_1_order
import UL.Def.def_5_2
import UL.Def.def_5_7
import UL.Def.def_rival_list
import UL.Def.def_sec7_constants
set_option autoImplicit false

namespace UL

/-- All vertices small (Section 7.4) (paper p.22). Exactly the paper's statement, as a Prop. -/
def S_clm_all_vertices_small : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ), d ∈ stdSimplex ℝ V → (∀ j : V, d j ≤ sec7M) →
    (∀ (i : V), 0 < d i →
      let t : ℝ := d i
      ∀ (B_i : ℝ),
        sec7Delta * t ≤ B_i →
        B_i ≤ t / sec7M →
        (sec7Kappa t * t < B_i →
          ∃ bUpper ∈ Set.Icc B_i 1,
            meshTestPasses paperCostTable i d
              (fun π => sec7Control t (predecessorMass d π.precedes i))
              bUpper (1 - bUpper) 1) →
        ∀ b ∈ Set.Icc (sec7Delta * t) B_i,
          ∃ Z_i : PermanentOrder V → ℝ → ℝ,
            (∀ π : PermanentOrder V,
              IsControl t (predecessorMass d π.precedes i) (Z_i π)) ∧
            (∀ s ∈ ({0, 1 - b} : Set ℝ), ∀ σ ∈ ({0, 1} : Set ℝ),
              meshTestPasses paperCostTable i d Z_i b s σ)) ∧
    (∀ (B b : V → ℝ),
      (∀ i : V, 0 < d i →
        let t : ℝ := d i
        sec7Delta * t ≤ B i ∧
        B i ≤ t / sec7M ∧
        (sec7Kappa t * t < B i →
          ∃ bUpper ∈ Set.Icc (B i) 1,
            meshTestPasses paperCostTable i d
              (fun π => sec7Control t (predecessorMass d π.precedes i))
              bUpper (1 - bUpper) 1) ∧
        b i ∈ Set.Icc (sec7Delta * t) (B i)) →
      ∃ Z : V → PermanentOrder V → ℝ → ℝ,
        ∀ i : V, 0 < d i →
          (∀ π : PermanentOrder V,
            IsControl (d i) (predecessorMass d π.precedes i) (Z i π)) ∧
          (∀ s ∈ ({0, 1 - b i} : Set ℝ), ∀ σ ∈ ({0, 1} : Set ℝ),
            meshTestPasses paperCostTable i d (Z i) (b i) s σ))

end UL
