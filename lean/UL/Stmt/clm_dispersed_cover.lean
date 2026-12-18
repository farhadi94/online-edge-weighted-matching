import Mathlib
import UL.Def.def_excess_ac
import UL.Def.def_fixed_box
set_option autoImplicit false

namespace UL

/-- Very dispersed profile cover reduction (paper p.24). Exactly the paper's statement, as a Prop. -/
def S_clm_dispersed_cover : Prop :=
  (∀ {ι : Type*} [Fintype ι] (d : ι → ℝ),
    d ∈ stdSimplex ℝ ι →
    totalExcess d (9 / 100) ≤ (145 / 1000 : ℝ) →
    let V : ℝ := 145 / 1000
    let m : ℝ := 145 / 1000
    (V ≤ totalExcess d (15 / 1000) →
      ∃ r ∈ Set.Icc (15 / 1000 : ℝ) (9 / 100),
        totalExcess d r = V ∧
        ∀ H_minus H : ℝ,
          (15 / 1000 : ℝ) ≤ H_minus → H_minus ≤ H → H ≤ (9 / 100 : ℝ) →
          r ∈ Set.Icc H_minus H →
          ∀ h : ℝ, 0 < h → h ≤ H_minus →
            totalExcess d H ≤ V ∧
            V ≤ totalExcess d H_minus ∧
            V + H_minus - h ≤ totalExcess d h ∧
            totalExcess d h ≤ 1 - (h / H) * (1 - V)) ∧
    (totalExcess d (15 / 1000) ≤ V →
      let H_minus : ℝ := 15 / 1000
      let H : ℝ := 15 / 1000
      let β : ℝ := 0
      totalExcess d H ≤ V ∧
      (0 < β → m ≤ totalExcess d H_minus) ∧
      ∀ h : ℝ, 0 < h → h ≤ (15 / 1000 : ℝ) →
        0 ≤ totalExcess d h ∧
        totalExcess d h ≤ 1 - (h / H) * (1 - V))) ∧
  (∀ (ranges : Finset (ℝ × ℝ)) (boxes : Set FixedBox),
    let V : ℝ := 145 / 1000
    let m : ℝ := 145 / 1000
    (∀ p ∈ ranges, (15 / 1000 : ℝ) ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ (9 / 100 : ℝ)) →
    Set.Icc (15 / 1000 : ℝ) (9 / 100) ⊆ ⋃ p ∈ ranges, Set.Icc p.1 p.2 →
    (∀ p ∈ ranges, ∃ h : ℝ, 0 ≤ h ∧ h ≤ p.1 ∧
      Set.Icc (V + p.1 - h) (1 - (h / p.2) * (1 - V)) ⊆
        ⋃ box ∈ {box ∈ boxes | box.Valid ∧ box.h = h ∧ box.H_minus = p.1 ∧ box.H = p.2 ∧
            box.V = V ∧ box.m = m},
          Set.Icc box.l box.U) →
    (∃ h : ℝ, 0 ≤ h ∧ h ≤ (15 / 1000 : ℝ) ∧
      Set.Icc (0 : ℝ) (1 - (h / (15 / 1000 : ℝ)) * (1 - V)) ⊆
        ⋃ box ∈ {box ∈ boxes | box.Valid ∧ box.h = h ∧ box.H_minus = (15 / 1000 : ℝ) ∧
            box.H = (15 / 1000 : ℝ) ∧ box.β = 0 ∧ box.V = V ∧ box.m = m},
          Set.Icc box.l box.U) →
    ∀ {ι : Type*} [Fintype ι] (d : ι → ℝ),
      d ∈ stdSimplex ℝ ι →
      totalExcess d (9 / 100) ≤ (145 / 1000 : ℝ) →
      ∃ box ∈ boxes, box.Valid ∧ d ∈ box.region ι)

end UL
