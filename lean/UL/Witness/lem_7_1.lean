import Mathlib
import UL.Stmt.lem_7_1
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_lem_7_1`. -/
theorem W_lem_7_1.{u_1} :
    ∃ T : CostTable, ∃ V : Type u_1, ∃ _ : Fintype V, ∃ _ : DecidableEq V,
    ∃ d : V → ℝ, ∃ i : V, ∃ rStar : List ℝ,
      T.Valid ∧
      d ∈ stdSimplex ℝ V ∧
      0 < d i ∧
      IsRivalList (1 - d i) (rStar : Multiset ℝ) ∧
      ∀ {m : ℕ} (a : Fin m → ℝ), (List.ofFn a : Multiset ℝ) = rivalList d i →
        Majorizes (fun k : Fin rStar.length => rStar[k]) a := by
  let T : CostTable := ⟨fun _ _ _ _ => 0, fun _ => 0⟩
  let V := ULift.{u_1} (Fin 2)
  let d : V → ℝ := fun _ => 1 / 2
  let i : V := ULift.up 0
  let rStar : List ℝ := [1 / 2]
  refine ⟨T, V, inferInstance, inferInstance, d, i, rStar, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ => rfl, fun q _ => ?_, fun τ e q _ => ?_⟩
    · have hb : T.evalBaseline q = 0 := by
        simp [T, CostTable.evalBaseline, exposureInterp]
      rw [hb]
      norm_num
    · have hev : ∀ u : ℝ, T.eval τ e q u = 0 := by
        intro u
        have hk : ∀ j : Fin 12, T.evalAtKnot τ e j u = 0 := by
          intro j
          simp [T, CostTable.evalAtKnot, meshInterp]
        simp [CostTable.eval, exposureInterp, hk]
      have hb : T.evalBaseline q = 0 := by
        simp [T, CostTable.evalBaseline, exposureInterp]
      refine ⟨fun u _ => ?_, ?_, fun u u' _ _ _ => ?_⟩
      · rw [hb, hev u]
        norm_num
      · simpa [hev] using (convexOn_const (0 : ℝ) (convex_Icc (0 : ℝ) 1))
      · rw [hev u, hev u']
        exact ⟨by norm_num, by linarith⟩
  · refine ⟨fun _ => by norm_num, ?_⟩
    rw [Fintype.sum_equiv Equiv.ulift _ (fun _ => (1 / 2 : ℝ)) (fun _ => rfl)]
    norm_num
  · norm_num [d]
  · refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Multiset.mem_coe, List.mem_singleton, rStar] at hx
      linarith
    · simp [rStar, d]
      norm_num
  · intro m a ha
    have hriv : rivalList d i = ({1 / 2} : Multiset ℝ) := by
      have hne : (ULift.up (0 : Fin 2) : V) ≠ ULift.up 1 :=
        fun h => (by decide : (0 : Fin 2) ≠ 1) (congrArg ULift.down h)
      have herase : (Finset.univ : Finset V).erase i = {ULift.up 1} := by
        ext ⟨x⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton, i]
        fin_cases x
        · exact ⟨fun h => (h rfl).elim, fun h => (hne h).elim⟩
        · exact ⟨fun _ => rfl, fun _ => hne.symm⟩
      simp [rivalList, herase, d]
    rw [hriv] at ha
    have hm : m = 1 := by
      have hcard := congrArg Multiset.card ha
      simpa using hcard
    subst hm
    have ha0 : a 0 = 1 / 2 := by
      have hmem : a 0 ∈ ({1 / 2} : Multiset ℝ) := by
        rw [← ha]
        simp
      simpa using hmem
    have ha_eq : a = fun _ => 1 / 2 := by
      ext j
      fin_cases j
      exact ha0
    have hb_eq : (fun k : Fin rStar.length => rStar[k]) = fun _ => (1 / 2 : ℝ) := by
      funext ⟨j, hj⟩
      have hj0 : j = 0 := by
        change j < 1 at hj
        omega
      subst hj0
      rfl
    rw [ha_eq, hb_eq]
    exact ⟨fun _ => by norm_num, fun _ => by norm_num, rfl, fun _ _ _ => le_rfl⟩

end UL
