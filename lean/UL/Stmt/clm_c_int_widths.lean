import Mathlib
import UL.Def.def_c_int_widths
import UL.Def.def_rounded_thresholds
set_option autoImplicit false

namespace UL

namespace ClmCIntWidths

/-- Parameter `g` for each count-region family (`0.23` for `bank`, `0.30` for `small`)
(Section 8.3, p. 25; Appendix C, p. 39). -/
noncomputable def familyG : WidthFamily → ℝ
  | .bank => 23 / 100
  | .small => 30 / 100

/-- Parameter `ν` for each count-region family (`0.23` for `bank`, `0` for `small`)
(Section 8.3, p. 25; Appendix C, p. 39). -/
noncomputable def familyNu : WidthFamily → ℝ
  | .bank => 23 / 100
  | .small => 0

/-- Parameter `wbar` for each count-region family (`0.28` for `bank`, `0.13` for `small`)
(Section 8.3, p. 25; Appendix C, p. 39). -/
noncomputable def familyWbar : WidthFamily → ℝ
  | .bank => 28 / 100
  | .small => 13 / 100

/-- Correspondence between case index `j ∈ {0, 1, 2, 3}` and `RoundedCase` (Section 8.4, p. 26). -/
def caseOfFin : Fin 4 → RoundedCase
  | 0 => .case0
  | 1 => .case1
  | 2 => .case2
  | 3 => .case3

end ClmCIntWidths

/-- Claim C.2 (paper p.39). Exactly the paper's statement, as a Prop. -/
def S_clm_c_int_widths : Prop :=
  ∀ (fam : WidthFamily) (j : Fin 4) (i k : ℕ) (t : ℝ),
    0 < intWidthK fam j i k →
    let g := ClmCIntWidths.familyG fam
    let ν := ClmCIntWidths.familyNu fam
    let wbar := ClmCIntWidths.familyWbar fam
    let c := ClmCIntWidths.caseOfFin j
    let kPair : ℝ × ℝ := ((i : ℝ) / 32, (k : ℝ) / 32)
    intWidthHk fam j i k ((encE : ℝ) * t) = roundedH g ν wbar c kPair t ∧
    (∀ T : ℤ, (encE : ℝ) * t = (T : ℝ) →
      (∀ l : ℕ, 1 ≤ l →
        ∃ m : ℤ,
          roundedREntry g ν wbar c kPair t l =
            (m : ℝ) / ((encE : ℝ) * (intWidthK fam j i k : ℝ))) ∧
      (∀ w ∈ roundedRList g ν wbar c kPair t,
        ∃ m : ℤ,
          w = (m : ℝ) / ((encE : ℝ) * (intWidthK fam j i k : ℝ))) ∧
      roundedREntry g ν wbar c kPair t 1 =
        (1 - t) - (roundedRList g ν wbar c kPair t).tail.sum)

end UL
