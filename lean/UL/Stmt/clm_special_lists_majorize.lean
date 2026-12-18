import Mathlib
import UL.Def.def_rival_list
import UL.Def.def_sec7_constants
import UL.Def.def_special_lists
import UL.Def.def_t2_majorization
set_option autoImplicit false

namespace UL

/-- Majorization by [W] and r^0 (paper p.21). Exactly the paper's statement, as a Prop. -/
def S_clm_special_lists_majorize : Prop :=
  ∀ (W : ℝ), 0 ≤ W →
    (∀ (r : Multiset ℝ), IsRivalList W r →
      ∀ {m : ℕ} (a : Fin m → ℝ), (List.ofFn a : Multiset ℝ) = r →
        Majorizes (fun idx : Fin (singleRivalList W).length => (singleRivalList W)[idx]) a) ∧
    (∀ (r : Multiset ℝ), IsRivalList W r → (∀ x ∈ r, x ≤ sec7M) →
      ∀ {m : ℕ} (a : Fin m → ℝ), (List.ofFn a : Multiset ℝ) = r →
        Majorizes (fun idx : Fin (rZeroList W).length => (rZeroList W)[idx]) a)

end UL
