import Mathlib
import UL.Def.def_4_1
set_option autoImplicit false

namespace UL

/-- Claim A.3.1 (paper p.35). Exactly the paper's statement, as a Prop. -/
def S_clm_a3_envelope_split : Prop :=
  ∀ (Y : Fin (meshN + 1) → ℝ),
    let g : ℝ → ℝ := fun m =>
      sSup { y : ℝ | ∃ h : ℝ → ℝ,
        ConvexOn ℝ (Set.Icc (0 : ℝ) 1) h ∧
        (∀ j : Fin (meshN + 1), h (meshPoint j.val) ≤ Y j) ∧
        h m = y }
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g ∧
    IsPiecewiseLinearOnMesh g ∧
    (∀ j : Fin (meshN + 1), g (meshPoint j.val) ≤ Y j) ∧
    (∀ m ∈ Set.Icc (0 : ℝ) 1,
      IsLeast { e : ℝ | ∃ p : Fin (meshN + 1) → ℝ,
        (∀ j : Fin (meshN + 1), 0 ≤ p j) ∧
        (∑ j : Fin (meshN + 1), p j = 1) ∧
        (∑ j : Fin (meshN + 1), p j * meshPoint j.val = m) ∧
        e = ∑ j : Fin (meshN + 1), p j * Y j } (g m)) ∧
    (∃ jstar : Fin (meshN + 1), IsMinOn g (Set.Icc (0 : ℝ) 1) (meshPoint jstar.val)) ∧
    (∀ jstar : Fin (meshN + 1),
      let vstar : ℝ := meshPoint jstar.val
      IsMinOn g (Set.Icc (0 : ℝ) 1) vstar →
        let part1 : ℝ → ℝ := fun X => g (max X vstar)
        let part2 : ℝ → ℝ := fun u => g (min u vstar) - g vstar
        (∀ X u : ℝ, 0 ≤ X → X ≤ u → u ≤ 1 →
          IsLeast (g '' Set.Icc X u) (part1 X + part2 u)) ∧
        IsPiecewiseLinearOnMesh part1 ∧
        MonotoneOn part1 (Set.Icc (0 : ℝ) 1) ∧
        ConvexOn ℝ (Set.Icc (0 : ℝ) 1) part1 ∧
        IsPiecewiseLinearOnMesh part2 ∧
        AntitoneOn part2 (Set.Icc (0 : ℝ) 1) ∧
        ConvexOn ℝ (Set.Icc (0 : ℝ) 1) part2)

end UL
