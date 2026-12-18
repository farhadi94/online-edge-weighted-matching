import Mathlib
import UL.Def.def_e_q_game
import UL.Def.def_5_4
import UL.Def.def_6_1
set_option autoImplicit false

namespace UL

/-- Claim E.2 (paper p.43), as a Prop: part 1 (`Q` is the level-wise minimum of (12), hence
`P ≥ Q`) and part 2 (an action passing both endpoint tests at every level, at `γ = 0.60001`, has
`Q(ξ, p) ≥ 0`). The existence of such an action for every `p ∈ Δ` ("the action of Appendix D") is
Appendix D's claim (`S_clm_d_main` / Lemma D.1), not re-stated here. -/
def S_clm_e_q_bounds : Prop :=
  -- 1. `Q(ξ, p)` is the minimum of (12) when `s_i` may vary in `[0, 1 - p_i]` independently at
  --    each level `w > 0`, and in particular `P(ξ, p, s) ≥ Q(ξ, p)` for all feasible `(p, s) ∈ 𝒟`.
  (∀ (n : ℕ) (history : List (Arrival n × SelectionAction n)) (a : Arrival n)
      (ξ : SelectionAction n) (p : Option (Fin n) → ℝ),
    p ∈ stdSimplex ℝ (Option (Fin n)) →
    IsLeast
      { val : ℝ | ∃ s : Fin n → ℝ → ℝ,
        (∀ i : Fin n,
          MeasureTheory.AEStronglyMeasurable (s i) (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))) ∧
        (∀ i : Fin n, ∀ w ∈ Set.Ioi (0 : ℝ), 0 ≤ s i w ∧ s i w ≤ 1 - p (some i)) ∧
        val =
          expectedGain history a ξ +
            ∑ i : Fin n,
              (p (some i) *
                  (qGamePotential paperCostTable history (some i) - appEGamma * a.weight i) +
                ∫ w in Set.Ioi (0 : ℝ),
                  s i w *
                    (levelPotentialIntegrand paperCostTable history (some i) w -
                      postLevelPotentialIntegrand paperCostTable history a ξ (some i) w)) }
      (appEQGamePayoff paperCostTable history a ξ p) ∧
    ∀ s : Fin n → ℝ,
      ((fun i => p (some i)), s) ∈ rowGameDomain n →
      appEQGamePayoff paperCostTable history a ξ p ≤
        rowGamePayoffWith paperCostTable appEGamma history a ξ (fun i => p (some i)) s) ∧
  -- 2a. Any action `ξ` satisfying the Appendix D / Proposition 6.1 endpoint conditions at every
  --     level (`d_i = 0 → p_i = 0`, and `d_i > 0 →` both endpoint tests `s ∈ {0, 1 - p_i}` pass
  --     with `γ = 0.60001`) satisfies `Q(ξ, p) ≥ 0`.
  (∀ (n : ℕ) (history : List (Arrival n × SelectionAction n)) (a : Arrival n)
      (p : Option (Fin n) → ℝ) (ξ : SelectionAction n),
    p ∈ stdSimplex ℝ (Option (Fin n)) →
    (∀ i : Fin n,
      (ξ.d (some i) = 0 → p (some i) = 0) ∧
      (0 < ξ.d (some i) →
        ∀ w : ℝ, 0 < w → ∀ s : ℝ, (s = 0 ∨ s = 1 - p (some i)) →
          stateTestPassesWithGamma appEGamma paperCostTable (alg1Run n history)
            (exposure history (some i) w) (indepCoverage history (some i) w)
            (some i) w ξ.d (ξ.Z (some i)) (p (some i)) s (relevanceBit a (some i) w))) →
    0 ≤ appEQGamePayoff paperCostTable history a ξ p)

end UL
