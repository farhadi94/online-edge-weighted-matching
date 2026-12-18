import UL.Stmt.cit_t3
set_option autoImplicit false

namespace UL

theorem W_cit_t3 :
    ∃ (k : ℕ) (K : Set (Fin k → ℝ)) (Γ : (Fin k → ℝ) → Set (Fin k → ℝ)),
      K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧
      (∀ x ∈ K, (Γ x).Nonempty ∧ Convex ℝ (Γ x) ∧ Γ x ⊆ K) ∧
      IsClosed {p : K × K | (p.2 : Fin k → ℝ) ∈ Γ (p.1 : Fin k → ℝ)} := by
  refine ⟨1, {(0 : Fin 1 → ℝ)}, fun _ => {(0 : Fin 1 → ℝ)}, ?_⟩
  refine ⟨Set.singleton_nonempty 0, isCompact_singleton, convex_singleton 0, ?_, ?_⟩
  · intro _ _
    exact ⟨Set.singleton_nonempty 0, convex_singleton 0, Set.Subset.rfl⟩
  · have h : {p : ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) × ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) |
        (p.2 : Fin 1 → ℝ) ∈ ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ))} = Set.univ := by
      ext p
      exact ⟨fun _ => trivial, fun _ => p.2.2⟩
    rw [h]
    exact isClosed_univ

end UL
