import Mathlib
import UL.Stmt.clm_b1_regrouped_poly
set_option autoImplicit false

namespace UL

theorem W_clm_b1_regrouped_poly :
    ∃ T : CostTable,
    ∃ γ : ℝ,
    ∃ mode : ClmB1RegroupedPoly.TestMode,
    ∃ m : ℕ,
    ∃ t₀ : ℝ,
    ∃ t₁ : ℝ,
    ∃ b₀ : ℝ,
    ∃ b₁ : ℝ,
    ∃ d₀ : Fin m → ℝ,
    ∃ d₁ : Fin m → ℝ,
    ∃ B : Option (Fin m),
    ∃ qCorner : Fin 2 → Fin 2 → ℝ,
    ∃ m₀ : Fin 11,
    T.Valid ∧
    0 ≤ t₀ ∧
    t₀ ≤ t₁ ∧
    t₁ ≤ 1 ∧
    b₀ ∈ Set.Icc (0 : ℝ) 1 ∧
    b₁ ∈ Set.Icc (0 : ℝ) 1 ∧
    (∀ r : Fin m, 0 ≤ d₀ r) ∧
    (∀ r : Fin m, 0 ≤ d₁ r) ∧
    (∑ r : Fin m, d₀ r = 1 - t₀) ∧
    (∑ r : Fin m, d₁ r = 1 - t₁) ∧
    (∀ i r : Fin 2, qCorner i r ∈ Set.Icc (exposureKnot m₀.castSucc) (exposureKnot m₀.succ)) ∧
    ClmB1RegroupedPoly.ModeCond mode t₀ t₁ b₀ b₁ d₀ d₁ B qCorner := by
  let T₀ : CostTable := ⟨fun _ _ _ _ => 0, fun _ => 0⟩
  have hT₀_base : ∀ q : ℝ, T₀.evalBaseline q = 0 := by
    intro q
    simp [T₀, CostTable.evalBaseline, exposureInterp]
  have hT₀_eval : ∀ τ e q v, T₀.eval τ e q v = 0 := by
    intro τ e q v
    have hknot : ∀ j, T₀.evalAtKnot τ e j v = 0 := by
      intro j
      simp [T₀, CostTable.evalAtKnot, meshInterp]
    simp [CostTable.eval, hknot, exposureInterp]
  have hT₀_valid : T₀.Valid := by
    refine ⟨fun _ _ => rfl, fun q _ => by simp [hT₀_base], fun τ e q _ => ?_⟩
    refine ⟨fun v _ => by simp [hT₀_base, hT₀_eval], ?_, fun v v' _ hvv' _ => by
      simp [hT₀_eval, sub_nonneg.mpr hvv']⟩
    simpa [hT₀_eval] using (convexOn_const (0 : ℝ) (convex_Icc (0 : ℝ) 1))
  refine ⟨T₀, 6 / 10, .markedCont, 1, 0, 1 / 20, 0, 49 / 2000,
    fun _ => 1, fun _ => 19 / 20, some 0, fun _ _ => 0, 0, ?_⟩
  refine ⟨hT₀_valid, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun _ => by norm_num, fun _ => by norm_num,
    by norm_num, by norm_num, fun _ _ => ?_, ?_⟩
  · simp [exposureKnot, exposureKnotsQ]
    norm_num
  · refine ⟨0, fun i _ => ?_, Or.inl (fun i _ => ?_)⟩
    · fin_cases i <;>
        simp [ClmB1RegroupedPoly.qPrimeCorner, ClmB1RegroupedPoly.endpt,
          exposureUpdate, exposureCap, exposureKnot, exposureKnotsQ] <;>
        norm_num
    · fin_cases i <;>
        simp [ClmB1RegroupedPoly.endpt, maxExposure, maxExposureQ, exposureKnotsQ] <;>
        norm_num

end UL
