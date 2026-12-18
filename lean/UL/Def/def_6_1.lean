import Mathlib
import UL.Def.def_4_1
import UL.Def.alg_1
import UL.Def.def_5_3
set_option autoImplicit false

/-! Section 6.1 (paper p.18). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

/-- Competitive target `γ = 0.6` in the row game of Section 6.1 (paper p. 18). -/
noncomputable def rowGameGamma : ℝ :=
  6 / 10

/-- Fractional benchmark domain
`𝒟 = {(p, s) ∈ ℝ_{≥ 0}^{2n} : ∑_i p_i ≤ 1, p_i + s_i ≤ 1 for all i}`
over real offline vertices `L = Fin n` (Section 6.1, p. 18). -/
def rowGameDomain (n : ℕ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  { ps | (∀ i : Fin n, 0 ≤ ps.1 i) ∧ (∀ i : Fin n, 0 ≤ ps.2 i) ∧
    (∑ i : Fin n, ps.1 i ≤ 1) ∧ (∀ i : Fin n, ps.1 i + ps.2 i ≤ 1) }

/-- Expected gain `G^ξ = 𝔼[∑_{i ∈ L} R_i^{new} - ∑_{i ∈ L} R_i]` of an action `ξ` on the
current arrival `a`, computed over the selection layer for fixed past arrivals and actions
`history` followed by `(a, ξ)` (Section 6.1, p. 18). -/
noncomputable def rowGameGain {n : ℕ}
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n) : ℝ :=
  let st := alg1Run n history
  let st' := alg1Step st a ξ
  letI := st'.instMeasurableSpace
  ∫ p : st'.Ω,
    ((∑ i : Fin n, st'.value p (some i)) - (∑ i : Fin n, st.value p.1 (some i)))
    ∂st'.μ

/-- Post-arrival potential `Φ_i^ξ` of real vertex `i ∈ L` after fixed past arrivals and actions
`history` followed by `(a, ξ)`, using cost table `T` (Section 6.1, p. 18). -/
noncomputable def rowGameNewPotential {n : ℕ} (T : CostTable)
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n) (i : Fin n) : ℝ :=
  potential T (history ++ [(a, ξ)]) (some i)

/-- Row-game payoff
`P(ξ, p, s) = G^ξ + ∑_{i ∈ L} [p_i (Φ_i - γ w_i) + s_i (Φ_i - Φ_i^ξ)]`
of action `ξ` against `(p, s)` for arbitrary cost table `T` and target `γ`, fixed past
arrivals/actions `history`, and current arrival `a` (Section 6.1, eq. (12), p. 18). -/
noncomputable def rowGamePayoffWith {n : ℕ} (T : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n)
    (p s : Fin n → ℝ) : ℝ :=
  rowGameGain history a ξ +
    ∑ i : Fin n,
      (p i * (potential T history (some i) - γ * a.weight i) +
        s i * (potential T history (some i) - rowGameNewPotential T history a ξ i))

/-- Row-game payoff `P(ξ, p, s)` of Section 6.1 (eq. (12), p. 18), using `paperCostTable`
and `γ = 0.6` (`rowGameGamma`). -/
noncomputable def rowGamePayoff {n : ℕ}
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n)
    (p s : Fin n → ℝ) : ℝ :=
  rowGamePayoffWith paperCostTable rowGameGamma history a ξ p s

end UL
