import Mathlib
import UL.Def.def_excess_ac
import UL.Def.def_fixed_box
import UL.Def.def_psi
import UL.Def.def_sec7_constants
set_option autoImplicit false

namespace UL

/-- Transition profile cover reduction (paper p.24). Exactly the paper's statement, as a Prop. -/
def S_clm_transition_cover : Prop :=
  ∀ {ι : Type*} [Fintype ι] (d : ι → ℝ),
    d ∈ stdSimplex ℝ ι →
    (∀ j : ι, d j ≤ sec7M) →
    (145 / 1000 : ℝ) ≤ totalExcess d (9 / 100) →
    psi d (9 / 100) ≤ (28 / 100 : ℝ) →
    let H : ℝ := 9 / 100
    let H_minus : ℝ := H
    let e₀ : ℝ := 207 / 10000
    ((145 / 1000 : ℝ) ≤ totalExcess d H ∧
      totalExcess d H ≤ (28 / 100 - 23 / 100 * (H - e₀)) / (123 / 100)) ∧
    (∀ m V h : ℝ,
      (145 / 1000 : ℝ) ≤ m →
      totalExcess d H ∈ Set.Icc m V →
      0 < h →
      h ≤ e₀ →
      m + H - h ≤ totalExcess d h ∧
        totalExcess d h ≤ 1 - (h / e₀) * (1 - (28 / 100 - m) / (23 / 100))) ∧
    (∀ (boxes : Set FixedBox) (bands : Set (ℝ × ℝ)),
      Set.Icc (145 / 1000 : ℝ) ((28 / 100 - 23 / 100 * (H - e₀)) / (123 / 100)) ⊆
        ⋃ p ∈ bands, Set.Icc p.1 p.2 →
      (∀ p ∈ bands, (145 / 1000 : ℝ) ≤ p.1 ∧
        ∃ h : ℝ, 0 < h ∧ h ≤ e₀ ∧
          Set.Icc (p.1 + H - h) (1 - (h / e₀) * (1 - (28 / 100 - p.1) / (23 / 100))) ⊆
            ⋃ box ∈ {box ∈ boxes |
              box.h = h ∧ box.H_minus = H_minus ∧ box.H = H ∧ box.m = p.1 ∧ box.V = p.2},
              Set.Icc box.l box.U) →
      ∃ box ∈ boxes, d ∈ box.region ι)

end UL
