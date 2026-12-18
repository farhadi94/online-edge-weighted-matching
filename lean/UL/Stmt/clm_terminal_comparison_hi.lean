import Mathlib
import UL.Def.def_e_q_game
import UL.Def.def_4_1
import UL.Def.def_5_2
import UL.Def.def_5_4
import UL.Def.def_5_7
import UL.Def.def_rival_list
import UL.Def.def_sec7_constants
set_option autoImplicit false

namespace UL

/-- Terminal tests come for free, at `γ = appEGamma = 0.60001` (Appendix E works at `0.60001`, the value
for which the paper's verifier certifies all tests). This is `S_clm_terminal_comparison` with every mesh test taken at
`appEGamma` instead of `targetGamma = 0.6`. -/
def S_clm_terminal_comparison_hi : Prop :=
  ∀ (T : CostTable), T.Valid →
    (let dM : Option Unit → ℝ := fun
       | none => sec7M
       | some () => 1 - sec7M
     let ZM : PermanentOrder (Option Unit) → ℝ → ℝ := fun pi =>
       basicControl sec7M (predecessorMass dM pi.precedes none)
     meshTestPassesWithGamma appEGamma T none dM ZM 1 0 1) →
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
          meshTestPassesWithGamma appEGamma T i d Z b 0 1) ∧
        (∀ (eta : ℝ), ValidSmoothingParam t eta →
          let W : ℝ := 1 - t
          let Z : PermanentOrder V → ℝ → ℝ := fun pi =>
            smoothedControl t (predecessorMass d pi.precedes i) eta
          (∀ pi : PermanentOrder V, IsControl t (predecessorMass d pi.precedes i) (Z pi)) ∧
          (0 < W → ∀ pi : PermanentOrder V, ∀ r ∈ meshPoints,
            let x : ℝ := predecessorMass d pi.precedes i
            (1 - x / W) * basicControl t 0 r + (x / W) * basicControl t W r ≤ Z pi r) ∧
          meshTestPassesWithGamma appEGamma T i d Z b 0 1) ∧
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
          meshTestPassesWithGamma appEGamma T i d Z b 0 1)

end UL
