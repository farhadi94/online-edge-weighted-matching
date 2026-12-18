import UL.Stmt.lem_8_2
set_option autoImplicit false

namespace UL

theorem W_lem_8_2.{u_1} :
    ∃ T : CostTable, ∃ t : ℝ, ∃ η : ℝ, ∃ K : Type u_1, ∃ s : Finset K,
      ∃ r : K → List ℝ, ∃ rStar : List ℝ, ∃ lam : K → ℝ, ∃ p : K → ℝ, ∃ f : K → ℝ,
        T.Valid ∧
        0 < t ∧
        t ≤ sec7M ∧
        ValidSmoothingParam t η ∧
        s.card ≤ 3 ∧
        (∀ k ∈ s, ∀ w ∈ r k, 0 ≤ w) ∧
        (∀ k ∈ s, (r k).sum = 1 - t) ∧
        (∀ k ∈ s, 0 ≤ lam k) ∧
        ∑ k ∈ s, lam k = 1 ∧
        (∀ l : ℕ, ∑ k ∈ s, lam k * (r k).getD l 0 = rStar.getD l 0) ∧
        (∀ k ∈ s, ValidAuxPrice t (p k)) ∧
        (∀ k ∈ s, ValidAuxAllowance (f k)) ∧
        (∀ k ∈ s, AuxListTestPassesWithEta T η t (p k) (f k) (r k)) ∧
        (∀ i ∈ s, ∀ k ∈ s, i ≠ k → FeeIneq t (r i) (r k) (p i) (p k) (f i) (f k)) := by
  let T : CostTable := ⟨fun _ _ _ _ => 0, fun _ => 0⟩
  have hInterp0 : ∀ q : ℝ, exposureInterp (fun _ => (0 : ℝ)) q = 0 := by
    intro q
    simp [exposureInterp]
  have hEval0 : ∀ (τ : Fin 4) (e : Fin 2) (q v : ℝ), T.eval τ e q v = 0 := by
    intro τ e q v
    simp [CostTable.eval, CostTable.evalAtKnot, meshInterp, T, exposureInterp]
  have hBase0 : ∀ q : ℝ, T.evalBaseline q = 0 := by
    intro q
    exact hInterp0 q
  refine ⟨T, 1 / 2, 0, ULift.{u_1, 0} (Fin 2), Finset.univ,
    fun _ => [1 / 2], [1 / 2], fun _ => 1 / 2, fun _ => 0, fun _ => 0, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ => rfl, fun q _ => by simp [hBase0], ?_⟩
    intro τ e q _
    refine ⟨fun v _ => by simp [hEval0, hBase0], ?_, fun v v' _ hvv' _ => by simp [hEval0]; linarith⟩
    have : (fun v => T.eval τ e q v) = fun _ => 0 := funext (hEval0 τ e q)
    rw [this]
    exact convexOn_const 0 (convex_Icc 0 1)
  · norm_num
  · norm_num [sec7M, sec7MQ]
  · exact ⟨le_rfl, fun h => (lt_irrefl _ h).elim⟩
  · simp
  · intro _ _ w hw
    simp at hw
    linarith
  · intro _ _
    norm_num
  · intro _ _
    norm_num
  · rw [Fintype.sum_equiv Equiv.ulift (fun _ => (1 / 2 : ℝ)) (fun _ => (1 / 2 : ℝ)) (fun _ => rfl),
      Fin.sum_univ_two]
    norm_num
  · intro l
    rw [Fintype.sum_equiv Equiv.ulift (fun _ => (1 / 2 : ℝ) * ([1 / 2] : List ℝ).getD l 0)
        (fun _ => (1 / 2 : ℝ) * ([1 / 2] : List ℝ).getD l 0) (fun _ => rfl),
      Fin.sum_univ_two]
    ring
  · intro _ _
    exact ⟨le_rfl, by norm_num [sec7M, sec7MQ]⟩
  · intro _ _
    exact le_rfl
  · intro _ _ m _ d q _ X _ ν _ B _
    simp only [lawTestValueWithGamma, testValueFromExpWithGamma,
      lawRivalExpectedCost, lawPosteriorExpectedCost, hEval0, hBase0, posteriorOp,
      mul_zero, add_zero, sub_zero, zero_mul, one_mul, zero_add,
      MeasureTheory.integral_zero, Finset.sup'_const]
    apply MeasureTheory.integral_nonneg
    intro p
    apply MeasureTheory.integral_nonneg
    intro v
    dsimp only [smoothedControl, meshInterp]
    apply Finset.sum_nonneg
    intro k hk
    apply mul_nonneg _ (le_max_left 0 _)
    have hk_le : k ≤ meshN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmp_nonneg : 0 ≤ meshPoint k := by
      unfold meshPoint
      positivity
    have hmp_le : meshPoint k ≤ 1 := by
      unfold meshPoint meshN
      exact div_le_one_of_le₀ (by exact_mod_cast hk_le) (by norm_num)
    have hpred_nonneg :
        0 ≤ alg1PredMass (rivalProfile (1 / 2) [1 / 2] m) (permanentOrderOfKeys p.1) none := by
      unfold alg1PredMass
      apply Finset.sum_nonneg
      intro j _
      split_ifs
      · cases j with
        | none => norm_num [rivalProfile]
        | some idx =>
          cases hidx : idx.1 with
          | zero => simp [rivalProfile, hidx]
          | succ _ => simp [rivalProfile, hidx]
      · exact le_rfl
    unfold smoothedControlBreakpoint
    simp only [↓reduceIte]
    apply add_nonneg
    · have : 0 ≤ meshPoint k := hmp_nonneg
      linarith
    · exact le_min (by linarith) (mul_nonneg hpred_nonneg (by linarith))
  · intro _ _ _ _ _
    simp [FeeIneq, rivalListDist, listL1Dist]

end UL
