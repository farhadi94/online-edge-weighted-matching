import Mathlib
import UL.Stmt.clm_a3_bernstein_cell
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_clm_a3_bernstein_cell`. -/
theorem W_clm_a3_bernstein_cell.{u_1} :
    ∃ V : Type u_1,
    ∃ _ : Fintype V,
    ∃ _ : DecidableEq V,
    ∃ vtx : V,
    ∃ T : CostTable,
    ∃ γ : ℝ,
    ∃ f : ℝ,
    ∃ η : ℝ,
    ∃ d₀ : V → ℝ,
    ∃ d₁ : V → ℝ,
    ∃ b₀ : ℝ,
    ∃ b₁ : ℝ,
    ∃ qCorner : Fin 2 → Fin 2 → ℝ,
    ∃ B : WithPhantom V,
    ∃ wOld : Fin 2 → WithPhantom V → ℝ,
      T.Valid ∧
      0 ≤ η ∧
      d₀ ∈ stdSimplex ℝ V ∧
      d₁ ∈ stdSimplex ℝ V ∧
      b₀ ∈ Set.Icc (0 : ℝ) 1 ∧
      b₁ ∈ Set.Icc (0 : ℝ) 1 ∧
      (∃ m₀ : Fin 11, ∀ i r : Fin 2,
        qCorner i r ∈ Set.Icc (exposureKnot m₀.castSucc) (exposureKnot m₀.succ)) ∧
      (∃ m₁ : Fin 11, ∀ i r : Fin 2,
        ClmA3BernsteinCell.qPostCorner vtx d₀ d₁ qCorner i r ∈
          Set.Icc (exposureKnot m₁.castSucc) (exposureKnot m₁.succ)) ∧
      ((∀ i r : Fin 2,
          qCorner i r + ClmA3BernsteinCell.endpt (d₀ vtx) (d₁ vtx) i ≤ maxExposure) ∨
        (∀ i r : Fin 2,
          maxExposure ≤ qCorner i r + ClmA3BernsteinCell.endpt (d₀ vtx) (d₁ vtx) i)) ∧
      B ∈ rivalsOf vtx ∧
      (∀ i : Fin 2, (∀ A ∈ rivalsOf vtx, 0 ≤ wOld i A) ∧ ∑ A ∈ rivalsOf vtx, wOld i A = 1) := by
  let V := ULift.{u_1, 0} (Fin 2)
  let vtx : V := ULift.up 0
  let T : CostTable := ⟨fun _ _ _ _ => 0, fun _ => 0⟩
  let d₀ : V → ℝ := fun v => if v.down = 0 then 1 / 50 else 49 / 50
  let d₁ : V → ℝ := fun v => if v.down = 0 then 1 / 20 else 19 / 20
  let qCorner : Fin 2 → Fin 2 → ℝ := fun _ r => if r = 0 then 0 else 1 / 100
  let B : WithPhantom V := .phantom
  let wOld : Fin 2 → WithPhantom V → ℝ := fun _ A => if A = .phantom then 1 else 0
  have hB : B ∈ rivalsOf vtx :=
    Finset.mem_erase.mpr ⟨(by dsimp [B]; intro h; cases h), Finset.mem_univ _⟩
  refine ⟨V, inferInstance, inferInstance, vtx, T, 6 / 10, 0, 0, d₀, d₁, 1 / 100, 1 / 40,
    qCorner, B, wOld, ?_, by norm_num, ?_, ?_, by norm_num, by norm_num, ?_, ?_, ?_, hB, ?_⟩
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
      refine ⟨fun u _ => ?_, ?_, fun u₁ u₂ _ _ _ => ?_⟩
      · rw [hb, hev u]
        norm_num
      · simpa [hev] using (convexOn_const (0 : ℝ) (convex_Icc (0 : ℝ) 1))
      · rw [hev u₁, hev u₂]
        exact ⟨by norm_num, by linarith⟩
  · refine ⟨(fun v => by dsimp [d₀]; split_ifs <;> norm_num), ?_⟩
    rw [Fintype.sum_equiv Equiv.ulift d₀
      (fun x : Fin 2 => if x = 0 then (1 / 50 : ℝ) else 49 / 50) (fun _ => rfl)]
    simp [Fin.sum_univ_two]
    norm_num
  · refine ⟨(fun v => by dsimp [d₁]; split_ifs <;> norm_num), ?_⟩
    rw [Fintype.sum_equiv Equiv.ulift d₁
      (fun x : Fin 2 => if x = 0 then (1 / 20 : ℝ) else 19 / 20) (fun _ => rfl)]
    simp [Fin.sum_univ_two]
    norm_num
  · refine ⟨0, fun _ r => ?_⟩
    fin_cases r <;> simp [qCorner, exposureKnot, exposureKnotsQ] <;> norm_num
  · refine ⟨0, fun i r => ?_⟩
    fin_cases i <;> fin_cases r <;>
      simp [ClmA3BernsteinCell.qPostCorner, ClmA3BernsteinCell.endpt,
        qCorner, d₀, d₁, vtx, exposureUpdate, exposureCap, exposureKnot, exposureKnotsQ] <;>
      norm_num
  · refine Or.inl (fun i r => ?_)
    fin_cases i <;> fin_cases r <;>
      simp [ClmA3BernsteinCell.endpt, qCorner, d₀, d₁, vtx,
        maxExposure, maxExposureQ, exposureKnotsQ] <;>
      norm_num
  · intro _
    refine ⟨(fun A _ => by dsimp [wOld]; split_ifs <;> norm_num), ?_⟩
    change (∑ A ∈ rivalsOf vtx, if A = B then (1 : ℝ) else 0) = 1
    simp [hB]

end UL
