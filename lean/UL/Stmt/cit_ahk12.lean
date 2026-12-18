import Mathlib
set_option autoImplicit false

namespace UL

/-- [AHK12] (paper p.44). Exactly the paper's statement, as a Prop. -/
def S_cit_ahk12 : Prop :=
  ∀ (n T : ℕ) (eta_mw : ℝ) (g_hat : Fin T → Fin (n + 1) → ℝ)
    (a : Fin (T + 1) → Fin (n + 1) → ℝ) (ph : Fin T → Fin (n + 1) → ℝ),
    (∀ i : Fin (n + 1), a 0 i = 1) →
    (∀ (h : Fin T) (i : Fin (n + 1)),
      ph h i = a h.castSucc i / ∑ j : Fin (n + 1), a h.castSucc j) →
    (∀ (h : Fin T) (i : Fin (n + 1)),
      a h.succ i = a h.castSucc i * (1 - eta_mw * g_hat h i + eta_mw ^ 2 * g_hat h i ^ 2)) →
    0 < eta_mw →
    (∀ (h : Fin T) (i : Fin (n + 1)),
      0 < 1 - eta_mw * g_hat h i + eta_mw ^ 2 * g_hat h i ^ 2) →
    (∀ u : ℝ, Real.log (1 - u + u ^ 2) ≥ -u - u ^ 2) →
    ∀ p : Fin (n + 1) → ℝ,
      (∀ i : Fin (n + 1), 0 ≤ p i) →
      (∑ i : Fin (n + 1), p i = 1) →
      (∑ h : Fin T, ∑ i : Fin (n + 1), g_hat h i * (ph h i - p i)) ≤
        Real.log ((n : ℝ) + 1) / eta_mw +
          eta_mw * (∑ h : Fin T, ∑ i : Fin (n + 1), (ph h i + p i) * g_hat h i ^ 2)

end UL
