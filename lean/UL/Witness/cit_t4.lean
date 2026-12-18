import UL.Stmt.cit_t4
set_option autoImplicit false

namespace UL

/-- Non-vacuity witness for `S_cit_t4`. -/
theorem W_cit_t4 :
    ∃ m : ℕ, ∃ n : ℕ,
      ∃ X : Set (EuclideanSpace ℝ (Fin m)), ∃ Y : Set (EuclideanSpace ℝ (Fin n)),
        ∃ P : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ,
          X.Nonempty ∧ IsCompact X ∧ Convex ℝ X ∧
          Y.Nonempty ∧ IsCompact Y ∧ Convex ℝ Y ∧
          ContinuousOn (fun p => P p.1 p.2) (X ×ˢ Y) ∧
          (∀ ζ ∈ Y, ConcaveOn ℝ X (fun ξ => P ξ ζ)) ∧
          (∀ ξ ∈ X, ConvexOn ℝ Y (fun ζ => P ξ ζ)) := by
  refine ⟨1, 1, Metric.closedBall 0 1, Metric.closedBall 0 1, fun _ _ => 0, ?_⟩
  refine ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, isCompact_closedBall 0 1,
    convex_closedBall 0 1, ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
    isCompact_closedBall 0 1, convex_closedBall 0 1, continuousOn_const, ?_, ?_⟩
  · intro _ _
    exact concaveOn_const 0 (convex_closedBall 0 1)
  · intro _ _
    exact convexOn_const 0 (convex_closedBall 0 1)

end UL
