import Mathlib
import UL.Def.def_5_4
import UL.Def.def_5_7
set_option autoImplicit false

namespace UL

/-- Remark 5.5 (paper p.17). Exactly the paper's statement, as a Prop. -/
def S_rem_5_5 : Prop :=
  ∀ (γ : ℝ) (T : CostTable),
    -- Actual test at a fixed level `w` (used in Lemma 6.2)
    (∀ {n : ℕ} (st : SelectionState n) (q X : ℝ) (i : Option (Fin n)) (w : ℝ)
        (d : Option (Fin n) → ℝ) (Z : PermanentOrder (Option (Fin n)) → ℝ → ℝ) (σ : ℝ),
      (∀ B ∈ rivalsOf i,
        ∃ f : (ℝ × ℝ) →ᵃ[ℝ] ℝ,
          ∀ b s : ℝ, stateTestValueWithGamma γ T st q X i w d Z b s σ B = f (b, s)) ∧
      Convex ℝ { p : ℝ × ℝ | stateTestPassesWithGamma γ T st q X i w d Z p.1 p.2 σ } ∧
      Convex ℝ { p : ℝ × ℝ |
        ValidBenchmarkCoeffs p.1 p.2 ∧
        stateTestPassesWithGamma γ T st q X i w d Z p.1 p.2 σ } ∧
      (∀ b₀ s₀ b₁ s₁ : ℝ,
        stateTestPassesWithGamma γ T st q X i w d Z b₀ s₀ σ →
        stateTestPassesWithGamma γ T st q X i w d Z b₁ s₁ σ →
        ∀ p ∈ segment ℝ (b₀, s₀) (b₁, s₁),
          stateTestPassesWithGamma γ T st q X i w d Z p.1 p.2 σ) ∧
      (∀ b s : ℝ, ValidBenchmarkCoeffs b s →
        (∀ u ∈ ({0, 1 - b} : Set ℝ),
          stateTestPassesWithGamma γ T st q X i w d Z b u σ) →
        stateTestPassesWithGamma γ T st q X i w d Z b s σ)) ∧
    -- Fixed old laws and mesh tests allowed in Definition 5.7 (used in Sections 7 and 8)
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (i : V) (d : V → ℝ)
        (Z : PermanentOrder V → ℝ → ℝ) (σ : ℝ),
      (∀ (q X : ℝ) (ν : PermanentOrder (WithPhantom V) → MeasureTheory.Measure ℝ),
        (∀ B ∈ rivalsOf i,
          ∃ f : (ℝ × ℝ) →ᵃ[ℝ] ℝ,
            ∀ b s : ℝ, lawTestValueWithGamma γ T i d Z q X ν b s σ B = f (b, s)) ∧
        Convex ℝ { p : ℝ × ℝ | lawTestPassesWithGamma γ T i d Z q X ν p.1 p.2 σ } ∧
        Convex ℝ { p : ℝ × ℝ |
          ValidBenchmarkCoeffs p.1 p.2 ∧
          lawTestPassesWithGamma γ T i d Z q X ν p.1 p.2 σ } ∧
        (∀ b₀ s₀ b₁ s₁ : ℝ,
          lawTestPassesWithGamma γ T i d Z q X ν b₀ s₀ σ →
          lawTestPassesWithGamma γ T i d Z q X ν b₁ s₁ σ →
          ∀ p ∈ segment ℝ (b₀, s₀) (b₁, s₁),
            lawTestPassesWithGamma γ T i d Z q X ν p.1 p.2 σ) ∧
        (∀ b s : ℝ, ValidBenchmarkCoeffs b s →
          (∀ u ∈ ({0, 1 - b} : Set ℝ),
            lawTestPassesWithGamma γ T i d Z q X ν b u σ) →
          lawTestPassesWithGamma γ T i d Z q X ν b s σ)) ∧
      (Convex ℝ { p : ℝ × ℝ | meshTestPassesWithGamma γ T i d Z p.1 p.2 σ } ∧
       Convex ℝ { p : ℝ × ℝ |
         ValidBenchmarkCoeffs p.1 p.2 ∧
         meshTestPassesWithGamma γ T i d Z p.1 p.2 σ } ∧
       (∀ b₀ s₀ b₁ s₁ : ℝ,
         meshTestPassesWithGamma γ T i d Z b₀ s₀ σ →
         meshTestPassesWithGamma γ T i d Z b₁ s₁ σ →
         ∀ p ∈ segment ℝ (b₀, s₀) (b₁, s₁),
           meshTestPassesWithGamma γ T i d Z p.1 p.2 σ) ∧
       (∀ b s : ℝ, ValidBenchmarkCoeffs b s →
         (∀ u ∈ ({0, 1 - b} : Set ℝ),
           meshTestPassesWithGamma γ T i d Z b u σ) →
         meshTestPassesWithGamma γ T i d Z b s σ)))

end UL
