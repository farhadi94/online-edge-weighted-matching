import Mathlib
import UL.Stmt.clm_c_drop_paths
set_option autoImplicit false

namespace UL

theorem W_clm_c_drop_paths.{u_1, u_2} :
    ∃ T : UL.CostTable, ∃ t : Fin 2 → ℝ, ∃ q : Fin 2 → ℝ, ∃ q' : Fin 2 → ℝ, ∃ b : Fin 2 → ℝ,
    ∃ γ : ℝ, ∃ f : ℝ, ∃ X : ℝ,
    ∃ Z : UL.ClmCDropPaths.PathClassBit → Fin 2 → ℝ → ℝ,
    ∃ wA : UL.ClmCDropPaths.PathClassBit → Fin 2 → Fin 2 → ℝ,
    ∃ Path : Type u_1, ∃ Rival : Type u_2, ∃ _ : Fintype Path, ∃ _ : Fintype Rival,
    ∃ x : Path → Fin 2 → ℝ, ∃ τ : Path → Fin 4, ∃ bit : Path → Fin 2,
    ∃ p : Rival → Path → ℝ, ∃ wKept : UL.ClmCDropPaths.PathClassBit → Rival → ℝ,
      (T.Valid) ∧
      (∀ (i : Fin 2), 0 ≤ t i ∧ t i ≤ 1) ∧
      (∀ (j : Fin 2), q j ∈ Set.Icc 0 UL.maxExposure) ∧
      (∀ (j : Fin 2), q' j ∈ Set.Icc 0 UL.maxExposure) ∧
      (∀ (r : Fin 2), b r ∈ Set.Icc 0 1) ∧
      (∀ (c : UL.ClmCDropPaths.PathClassBit) (i : Fin 2),
        0 ≤ c.mass i → c.mass i + t i ≤ 1 → UL.IsControl (t i) (c.mass i) (Z c i)) ∧
      (∀ (c : UL.ClmCDropPaths.PathClassBit) (i : Fin 2),
        0 ≤ c.mass i → c.mass i + t i ≤ 1 → wA c i ∈ stdSimplex ℝ (Fin 2)) ∧
      (∀ (π : Path) (i : Fin 2), 0 ≤ x π i ∧ x π i + t i ≤ 1) ∧
      (∀ (ν : Rival) (π : Path), 0 ≤ p ν π) ∧
      (∀ (ν : Rival), ∑ π, p ν π = 1) ∧
      (∀ c ∈ UL.ClmCDropPaths.combinedSet x τ bit,
        ∀ (ν : Rival), 0 ≤ wKept c ν ∧ wKept c ν ≤ UL.ClmCDropPaths.combinedProb x τ bit p ν c) := by
  let T0 : UL.CostTable := ⟨fun _ _ _ _ => 0, fun _ => 0⟩
  let x0 : ULift.{u_1} (Fin 3) → Fin 2 → ℝ := fun π _ => if π.down = 2 then 1 / 2 else 0
  let τ0 : ULift.{u_1} (Fin 3) → Fin 4 := fun _ => 0
  let bit0 : ULift.{u_1} (Fin 3) → Fin 2 := fun _ => 0
  let p0 : ULift.{u_2} (Fin 2) → ULift.{u_1} (Fin 3) → ℝ := fun _ π =>
    if π.down = 0 then 1 / 2
    else if π.down = 1 then 1 / 2 - 1 / (UL.W0 : ℝ)
    else 1 / (UL.W0 : ℝ)
  refine ⟨T0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 6 / 10, 0, 0,
    fun _ _ _ => 0, fun _ _ e => if e = 0 then 1 else 0,
    ULift.{u_1} (Fin 3), ULift.{u_2} (Fin 2), inferInstance, inferInstance,
    x0, τ0, bit0, p0, fun c ν => UL.ClmCDropPaths.combinedProb x0 τ0 bit0 p0 ν c, ?_⟩
  have hT_base : ∀ r : ℝ, T0.evalBaseline r = 0 := by
    intro r
    unfold UL.CostTable.evalBaseline UL.exposureInterp
    split_ifs <;> simp [T0]
  have hT_eval : ∀ τ' e r v, T0.eval τ' e r v = 0 := by
    intro τ' e r v
    have hknot : ∀ j, T0.evalAtKnot τ' e j v = 0 := by
      intro j
      unfold UL.CostTable.evalAtKnot UL.meshInterp
      simp [T0]
    unfold UL.CostTable.eval UL.exposureInterp
    simp only [hknot]
    split_ifs <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ => rfl, ?_, ?_⟩
    · intro r _
      rw [hT_base r]
      exact ⟨le_rfl, zero_le_one⟩
    · intro τ' e r _
      refine ⟨?_, ?_, ?_⟩
      · intro v _
        rw [hT_base r, hT_eval τ' e r v]
        norm_num
      · simpa only [hT_eval] using convexOn_const (0 : ℝ) (convex_Icc (0 : ℝ) 1)
      · intro v v' _ hvv' _
        rw [hT_eval τ' e r v', hT_eval τ' e r v, sub_zero]
        exact ⟨le_rfl, sub_nonneg.mpr hvv'⟩
  · intro _; exact ⟨le_rfl, zero_le_one⟩
  · intro _; refine ⟨le_rfl, ?_⟩; norm_num [UL.maxExposure, UL.maxExposureQ, UL.exposureKnotsQ]
  · intro _; refine ⟨le_rfl, ?_⟩; norm_num [UL.maxExposure, UL.maxExposureQ, UL.exposureKnotsQ]
  · intro _; exact ⟨le_rfl, zero_le_one⟩
  · intro c i hcm _
    refine ⟨⟨continuousOn_const, fun k _ => ⟨0, 0, fun r _ => by simp⟩⟩, rfl, rfl, ?_, ?_⟩
    · intro k _ r _
      simp [hcm]
    · intro r _
      simp
  · intro _ _ _ _
    refine ⟨fun e => by fin_cases e <;> norm_num, ?_⟩
    rw [Fin.sum_univ_two]
    norm_num
  · intro π i
    dsimp [x0]
    split_ifs <;> norm_num
  · intro _ π
    dsimp [p0]
    split_ifs
    · norm_num
    · norm_num [UL.W0]
    · norm_num [UL.W0]
  · intro ν
    have hsum : (∑ π : ULift.{u_1} (Fin 3), p0 ν π) =
        ∑ k : Fin 3, p0 ν ⟨k⟩ :=
      Fintype.sum_equiv Equiv.ulift (fun π => p0 ν π) (fun k => p0 ν ⟨k⟩) (fun _ => rfl)
    rw [hsum, Fin.sum_univ_three]
    dsimp [p0]
    ring
  · intro c _ ν
    refine ⟨?_, le_rfl⟩
    unfold UL.ClmCDropPaths.combinedProb
    refine Finset.sum_nonneg fun π _ => ?_
    dsimp [p0]
    split_ifs
    · norm_num
    · norm_num [UL.W0]
    · norm_num [UL.W0]

end UL
