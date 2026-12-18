import Mathlib
import UL.Def.def_5_3
set_option autoImplicit false

/-! Definition E.1 (paper p.43). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

/-- Rational competitive target `γ = 0.60001` used throughout Appendix E (the value certified
by the verifier, paper p. 42–43). -/
def appEGammaQ : ℚ := 60001 / 100000

/-- Competitive target `γ = 0.60001` used throughout Appendix E as a real number. -/
noncomputable def appEGamma : ℝ := (appEGammaQ : ℝ)

/-- Expected total value gain `G^ξ = 𝔼[∑_{i ∈ L} (R'_i - R_i)]` of trial action `ξ` on arrival
`a` after `history` under Algorithm 1 (Section 6.1 / Definition E.1, p. 43); the dummy `none`
has weight and value `0` and contributes `0`. -/
noncomputable def expectedGain {n : ℕ}
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n) : ℝ :=
  let st := alg1Run n history
  let st' := alg1Step st a ξ
  letI := st'.instMeasurableSpace
  ∫ p : st'.Ω,
    ((∑ i : Fin n, st'.value p (some i)) - (∑ i : Fin n, st.value p.1 (some i))) ∂st'.μ

/-- Level-`w` potential integrand `c_i(w)` of `Φ_i` in eq. (10) (`potentialLevel` in `UL.Def.def_5_3`)
for real vertices `some j`, and `0` at the dummy vertex `none` (Definition E.1, p. 43). -/
noncomputable def levelPotentialIntegrand {n : ℕ} (T : CostTable)
    (history : List (Arrival n × SelectionAction n))
    (i : Option (Fin n)) (w : ℝ) : ℝ :=
  match i with
  | none => 0
  | some _ => potentialLevel T history i w

/-- Post-arrival level-`w` potential integrand `c_i^ξ(w)` of `Φ_i^ξ` in eq. (10) after extending
`history` by `(a, ξ)`, for real vertices `some j`, and `0` at the dummy vertex `none`
(Definition E.1, p. 43). -/
noncomputable def postLevelPotentialIntegrand {n : ℕ} (T : CostTable)
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n)
    (i : Option (Fin n)) (w : ℝ) : ℝ :=
  levelPotentialIntegrand T (history ++ [(a, ξ)]) i w

/-- Pre-arrival potential `Φ_i = ∫_0^∞ c_i(w) dw` for real vertices `some j`, and `0` at the dummy
vertex `none` (Definition E.1, p. 43). -/
noncomputable def qGamePotential {n : ℕ} (T : CostTable)
    (history : List (Arrival n × SelectionAction n))
    (i : Option (Fin n)) : ℝ :=
  match i with
  | none => 0
  | some _ => potential T history i

/-- Post-arrival potential `Φ_i^ξ = ∫_0^∞ c_i^ξ(w) dw` after extending `history` by `(a, ξ)` for
real vertices `some j`, and `0` at the dummy vertex `none` (Definition E.1, p. 43). -/
noncomputable def qGamePostPotential {n : ℕ} (T : CostTable)
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n)
    (i : Option (Fin n)) : ℝ :=
  qGamePotential T (history ++ [(a, ξ)]) i

/-- Dominated potential `D_i^ξ = ∫_0^∞ max{c_i(w), c_i^ξ(w)} dw` for vertex `i ∈ L ∪ {0}`
(Definition E.1, p. 43); evaluates to `0` at the dummy vertex `none`. -/
noncomputable def dominatedPotential {n : ℕ} (T : CostTable)
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n)
    (i : Option (Fin n)) : ℝ :=
  ∫ w in Set.Ioi (0 : ℝ),
    max (levelPotentialIntegrand T history i w)
      (postLevelPotentialIntegrand T history a ξ i w)

/-- Simplex-game payoff `Q(ξ, p) = G^ξ + ∑_i (Φ_i - D_i^ξ) + ∑_i p_i (D_i^ξ - γ w_i)` for cost
table `T`, parameter `γ`, past `(arrival, action)` history `history`, current arrival `a`, trial
action `ξ`, and benchmark vector `p : Option (Fin n) → ℝ`, summing over `i ∈ L ∪ {0}` with all
dummy quantities (`i = none`) equal to `0` (Definition E.1, p. 43). -/
noncomputable def qGamePayoff {n : ℕ} (T : CostTable) (γ : ℝ)
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n)
    (p : Option (Fin n) → ℝ) : ℝ :=
  expectedGain history a ξ +
    (∑ i : Option (Fin n),
      (qGamePotential T history i - dominatedPotential T history a ξ i)) +
    (∑ i : Option (Fin n),
      p i * (dominatedPotential T history a ξ i - γ * vertexWeight a i))

/-- Appendix E simplex-game payoff `Q(ξ, p)` evaluated at the Appendix E competitive target
`γ = appEGamma = 0.60001` (Definition E.1, p. 43). -/
noncomputable def appEQGamePayoff {n : ℕ} (T : CostTable)
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n)
    (p : Option (Fin n) → ℝ) : ℝ :=
  qGamePayoff T appEGamma history a ξ p

end UL
