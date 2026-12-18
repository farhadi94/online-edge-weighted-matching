import Mathlib
import UL.Def.def_4_1
import UL.Def.def_5_2
import UL.Def.def_5_4
import UL.Def.def_5_7
import UL.Def.def_rival_list
import UL.Def.def_sec7_constants
set_option autoImplicit false

namespace UL

/-- Terminal tests come for free (paper p.21). Exactly the paper's statement, as a Prop. -/
def S_clm_terminal_comparison : Prop :=
  ∀ (T : CostTable), T.Valid →
    (let dM : Option Unit → ℝ := fun
       | none => sec7M
       | some () => 1 - sec7M
     let ZM : PermanentOrder (Option Unit) → ℝ → ℝ := fun pi =>
       basicControl sec7M (predecessorMass dM pi.precedes none)
     meshTestPasses T none dM ZM 1 0 1) →
    ∀ (t b : ℝ),
      0 < t →
      t ≤ 1 →
      0 ≤ b →
      b ≤ min 1 (t / sec7M) →
      ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (d : V → ℝ) (i : V),
        d ∈ stdSimplex ℝ V →
        d i = t →
        (∀ (Z : PermanentOrder V → ℝ → ℝ),
          (∀ pi : PermanentOrder V, IsControl t (predecessorMass d pi.precedes i) (Z pi)) →
          (0 < 1 - t → ∀ pi : PermanentOrder V, ∀ r ∈ meshPoints,
            let W : ℝ := 1 - t
            let x : ℝ := predecessorMass d pi.precedes i
            (1 - x / W) * basicControl t 0 r + (x / W) * basicControl t W r ≤ Z pi r) →
          meshTestPasses T i d Z b 0 1) ∧
        (∀ (eta : ℝ), ValidSmoothingParam t eta →
          let W : ℝ := 1 - t
          let Z : PermanentOrder V → ℝ → ℝ := fun pi =>
            smoothedControl t (predecessorMass d pi.precedes i) eta
          (∀ pi : PermanentOrder V, IsControl t (predecessorMass d pi.precedes i) (Z pi)) ∧
          (0 < W → ∀ pi : PermanentOrder V, ∀ r ∈ meshPoints,
            let x : ℝ := predecessorMass d pi.precedes i
            (1 - x / W) * basicControl t 0 r + (x / W) * basicControl t W r ≤ Z pi r) ∧
          meshTestPasses T i d Z b 0 1) ∧
        (∀ {ι : Type*} (s : Finset ι)
          (w : PermanentOrder V → ι → ℝ) (xMap : PermanentOrder V → ι → ℝ),
          (∀ pi : PermanentOrder V, ∀ k ∈ s, 0 ≤ w pi k) →
          (∀ pi : PermanentOrder V, ∑ k ∈ s, w pi k = 1) →
          (∀ pi : PermanentOrder V, ∀ k ∈ s, 0 ≤ xMap pi k ∧ xMap pi k ≤ 1 - t) →
          (∀ pi : PermanentOrder V, ∑ k ∈ s, w pi k * xMap pi k = predecessorMass d pi.precedes i) →
          let W : ℝ := 1 - t
          let Z : PermanentOrder V → ℝ → ℝ := fun pi r =>
            ∑ k ∈ s, w pi k * basicControl t (xMap pi k) r
          (∀ pi : PermanentOrder V, IsControl t (predecessorMass d pi.precedes i) (Z pi)) ∧
          (0 < W → ∀ pi : PermanentOrder V, ∀ r ∈ meshPoints,
            let x : ℝ := predecessorMass d pi.precedes i
            (1 - x / W) * basicControl t 0 r + (x / W) * basicControl t W r ≤ Z pi r) ∧
          meshTestPasses T i d Z b 0 1)

end UL
