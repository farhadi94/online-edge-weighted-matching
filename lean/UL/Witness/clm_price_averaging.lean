import UL.Stmt.clm_price_averaging
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_clm_price_averaging`. -/
theorem W_clm_price_averaging.{u_1} :
    ∃ K : Type u_1, ∃ s : Finset K, ∃ L : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
      ∃ lam : K → ℝ, ∃ p : K → ℝ, ∃ zVec : K → ℝ × ℝ, ∃ DVec : K → ℝ × ℝ,
      ∃ z : ℝ × ℝ, ∃ D : ℝ × ℝ, ∃ t : ℝ,
        (∀ k ∈ s, 0 ≤ lam k) ∧
        (∑ k ∈ s, lam k = 1) ∧
        (∑ k ∈ s, lam k • zVec k = z) ∧
        (∑ k ∈ s, lam k • DVec k = D) ∧
        (∀ k ∈ s, 0 < lam k → p k ≤ t / sec7M) ∧
        (∀ i ∈ s, ∀ k ∈ s, 0 < lam i → 0 < lam k →
          PriceIneq L t (zVec i) (zVec k) (DVec i) (DVec k) (p i) (p k)) := by
  let v : Bool → ℝ × ℝ := fun b => if b then (1 / 5, 0) else (0, 1 / 5)
  refine ⟨ULift.{u_1, 0} Bool, Finset.univ, AffineMap.id ℝ (ℝ × ℝ),
    fun _ => 1 / 2, fun _ => 3 / 5, fun k => v k.down, fun k => v k.down,
    (1 / 10, 1 / 10), (1 / 10, 1 / 10), 1 / 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _
    norm_num
  · dsimp only
    rw [Fintype.sum_equiv Equiv.ulift (fun _ : ULift.{u_1, 0} Bool => (1 / 2 : ℝ))
      (fun _ : Bool => (1 / 2 : ℝ)) (fun _ => rfl), Fintype.sum_bool]
    norm_num
  · dsimp only
    rw [Fintype.sum_equiv Equiv.ulift (fun k : ULift.{u_1, 0} Bool => (1 / 2 : ℝ) • v k.down)
      (fun b : Bool => (1 / 2 : ℝ) • v b) (fun _ => rfl), Fintype.sum_bool]
    ext <;> simp [v] <;> norm_num
  · dsimp only
    rw [Fintype.sum_equiv Equiv.ulift (fun k : ULift.{u_1, 0} Bool => (1 / 2 : ℝ) • v k.down)
      (fun b : Bool => (1 / 2 : ℝ) • v b) (fun _ => rfl), Fintype.sum_bool]
    ext <;> simp [v] <;> norm_num
  · intro _ _ _
    norm_num [sec7M, sec7MQ]
  · rintro ⟨i⟩ _ ⟨k⟩ _ _ _
    cases i <;> cases k <;> simp [PriceIneq, pairDot, v] <;> norm_num

end UL
