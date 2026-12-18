import Mathlib
import UL.Def.def_4_1
import UL.Def.def_rival_list
import UL.Def.def_sec7_constants
import UL.Def.def_special_lists
set_option autoImplicit false

namespace UL

/-- Z_eta coincides with Z_0 on [W] and r^0 (paper p.21). Exactly the paper's statement, as a Prop. -/
def S_clm_z_eta_coincides_z0 : Prop :=
  ∀ (t : ℝ), 0 < t → t ≤ sec7M →
    let W : ℝ := 1 - t
    let η : ℝ := sec7Eta t
    (∀ x : ℝ, 0 ≤ x → ¬ (0 < x ∧ x < η * t) →
      sec7Control t x = basicControl t x) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℝ) (i : V) (prec : V → V → Prop),
      (open Classical in (rivalList d i).filter (· ≠ 0) = (singleRivalMultiset W).filter (· ≠ 0)) →
      let x : ℝ := predecessorMass d prec i
      sec7Control t x = basicControl t x ∧
      (0 < η → 0 < x → 1 - sec7M - (8 / 100 : ℝ) ≤ x ∧ η * t < (26 / 100 : ℝ))) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℝ) (i : V) (prec : V → V → Prop),
      (open Classical in (rivalList d i).filter (· ≠ 0) = (rZeroMultiset W).filter (· ≠ 0)) →
      let x : ℝ := predecessorMass d prec i
      sec7Control t x = basicControl t x ∧
      (0 < η → 0 < x → 1 - sec7M - (8 / 100 : ℝ) ≤ x ∧ η * t < (26 / 100 : ℝ)))

end UL
