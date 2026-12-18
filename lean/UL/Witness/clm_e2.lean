import Mathlib
import UL.Stmt.clm_e2
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_clm_e2`. -/
theorem W_clm_e2.{u_1} :
    ∃ (t : ℝ) (V : Type u_1) (_ : Fintype V) (_ : DecidableEq V) (d : V → ℝ) (i : V),
      0 < t ∧
      t ≤ sec7M ∧
      d ∈ stdSimplex ℝ V ∧
      d i = t ∧
      (open Classical in
        (rivalList d i).filter (· ≠ 0) = (rZeroMultiset (1 - t)).filter (· ≠ 0)) := by
  refine ⟨1 / 10, ULift.{u_1, 0} (Fin 3), inferInstance, inferInstance,
    fun k => ![1 / 10, 66 / 100, 24 / 100] k.down, ULift.up 0, ?_⟩
  refine ⟨by norm_num, ?_, ?_, rfl, ?_⟩
  · norm_num [sec7M, sec7MQ]
  · refine ⟨fun k => ?_, ?_⟩
    · rcases k with ⟨k⟩
      fin_cases k <;> norm_num
    · refine (Fintype.sum_equiv Equiv.ulift
        (fun k : ULift.{u_1, 0} (Fin 3) => (![1 / 10, 66 / 100, 24 / 100] : Fin 3 → ℝ) k.down)
        (fun k : Fin 3 => (![1 / 10, 66 / 100, 24 / 100] : Fin 3 → ℝ) k)
        (fun _ => rfl)).trans ?_
      rw [Fin.sum_univ_three]
      change (1 / 10 : ℝ) + 66 / 100 + 24 / 100 = 1
      norm_num
  · congr 1
    have huniv :
        ((Finset.univ : Finset (ULift.{u_1, 0} (Fin 3))).erase (ULift.up 0)) =
          {ULift.up 1, ULift.up 2} := by
      ext k
      rcases k with ⟨k⟩
      fin_cases k <;> simp
    have hrl : rivalList (fun k : ULift.{u_1, 0} (Fin 3) => ![1 / 10, 66 / 100, 24 / 100] k.down)
        (ULift.up 0) = ({66 / 100, 24 / 100} : Multiset ℝ) := by
      simp [rivalList, huniv]
    have hr0 : rZeroMultiset (1 - (1 / 10 : ℝ)) = ({66 / 100, 24 / 100} : Multiset ℝ) := by
      simp only [rZeroMultiset, rZeroList, sec7M, sec7MQ]
      have hmin : min ((66 / 100 : ℚ) : ℝ) (1 - 1 / 10) = 66 / 100 := by norm_num
      have hmax : max (1 - 1 / 10 - ((66 / 100 : ℚ) : ℝ)) 0 = 24 / 100 := by norm_num
      rw [hmin, hmax]
      rfl
    rw [hrl, hr0]

end UL
