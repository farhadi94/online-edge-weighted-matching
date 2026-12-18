import UL.Stmt.clm_e2
import UL.Proof.clm_e2.Arcs

set_option autoImplicit false

/-! Finite-dimensional real-valued specification for `clm_e2`, decoupling the
measure-theoretic reduction (`MeasureRed`) from the analytic Bernstein/single-slope
reduction (`Analytic`) and the kernel-checked SWAR certificate (`Core`, `SwarSound`, `Cert_*`). -/

namespace UL.Proof_clm_e2

/-- Predecessor mass `x` of the tested vertex at position `pos : Fin 4` for selection
probability `t` and rival-list mode `two` (`true`: `r⁰ = (33/50, 1 - t - 33/50)`;
`false`: `[1 - t]`). Unused positions `2, 3` when `two = false` are set to `0`. -/
noncomputable def posMass (two : Bool) (t : ℝ) : Fin 4 → ℝ
  | 0 => 0
  | 1 => 1 - t
  | 2 => if two then 33 / 50 else 0
  | 3 => if two then 1 - t - 33 / 50 else 0

/-- Width of listed rival 0 (`33/50` if `two`, else `1 - t`). -/
noncomputable def rivalWidth0 (two : Bool) (t : ℝ) : ℝ :=
  if two then 33 / 50 else 1 - t

/-- Width of listed rival 1 (`1 - t - 33/50` if `two`, else `0`). -/
noncomputable def rivalWidth1 (two : Bool) (t : ℝ) : ℝ :=
  if two then 1 - t - 33 / 50 else 0

lemma posMass_eq_bits (two : Bool) (t : ℝ) (pos : Fin 4) :
    posMass two t pos =
      rivalWidth0 two t * (posBit0Nat two pos : ℝ) +
      rivalWidth1 two t * (posBit1Nat two pos : ℝ) := by
  cases two <;> fin_cases pos <;>
    simp [posMass, rivalWidth0, rivalWidth1, posBit0Nat, posBit1Nat] <;> ring

lemma rivalWidth_sum (two : Bool) (t : ℝ) :
    rivalWidth0 two t + rivalWidth1 two t = 1 - t := by
  cases two <;> simp [rivalWidth0, rivalWidth1] <;> ring

/-- Basic control value `Z₀(1 - j/20) = min t ((x + t) * (1 - j/20))` at mesh point `j`. -/
noncomputable def gainVal (t x : ℝ) (j : Fin 21) : ℝ :=
  min t ((x + t) * (1 - (j.val : ℝ) / 20))

/-- Two-branch posterior expectation `x * G(v₁) + (1 - x) * G(v₀)` parameterized by `z = Z(1 - v)`. -/
noncomputable def postVal (x t z σ v : ℝ) (G : ℝ → ℝ) : ℝ :=
  let r := 1 - v
  x * G (1 - ((x + t) * r - z) / x) +
    (1 - x) * G (1 - ((1 - x - t) * r + (1 - σ) * z) / (1 - x))

/-- Pointwise tilted score at target ratio `γ` (excluding the `X`-dependent baseline/reserve term) at arc `a`
and mesh point `v_j = j / 20`, with old-rival mixture weights `β₀, β₁` on the listed rivals
and `1 - β₀ - β₁` on the new rival `B`. -/
noncomputable def tiltedScoreG (γ : ℝ) (two mark : Bool) (ratio t q β₀ β₁ : ℝ)
    (a : Fin 32) (j : Fin 21) : ℝ :=
  let σ : ℝ := if mark then 1 else 0
  let b : ℝ := ratio * t
  let s : ℝ := 1 - b
  let q' : ℝ := min (7 / 2) (q + σ * t)
  let x : ℝ := posMass two t (arcPos a)
  let v : ℝ := (j.val : ℝ) / 20
  let z : ℝ := gainVal t x j
  let τ : Fin 4 := arcTau a
  let e : Fin 2 := arcBit a
  let F : ℝ := paperCostTable.eval τ e q v
  let Fdiff : ℝ := paperCostTable.eval τ 1 q v - paperCostTable.eval τ 0 q v
  let tilt : ℝ :=
    β₀ * ((posBit0Nat two (arcPos a) : ℝ) - (e.val : ℝ)) +
    β₁ * ((posBit1Nat two (arcPos a) : ℝ) - (e.val : ℝ))
  σ * (z - γ * b) + F + tilt * Fdiff -
    s * postVal x t z σ v (fun u => paperCostTable.eval τ e q' u)

/-- The `X`-dependent baseline/reserve contribution `-a_q * X + (1 - b) * a_{q'} * X'`. -/
noncomputable def reserveTerm (mark : Bool) (ratio t q X : ℝ) : ℝ :=
  let σ : ℝ := if mark then 1 else 0
  let b : ℝ := ratio * t
  let s : ℝ := 1 - b
  let q' : ℝ := min (7 / 2) (q + σ * t)
  s * paperCostTable.evalBaseline q' * (X + σ * t * (1 - X)) -
    paperCostTable.evalBaseline q * X

/-- Probability vector on `Fin 21` (representing `{0, 1/20, ..., 1}`) with mean in `[X, u]`. -/
def IsMeshProbVec (X u : ℝ) (p : Fin 21 → ℝ) : Prop :=
  (∀ j : Fin 21, 0 ≤ p j) ∧
  (∑ j : Fin 21, p j = 1) ∧
  X ≤ ∑ j : Fin 21, p j * ((j.val : ℝ) / 20) ∧
  ∑ j : Fin 21, p j * ((j.val : ℝ) / 20) ≤ u

/-- Discrete continuation-test inequality at a single `(t, q)` and opponent case `opp`. -/
def DiscreteOppOKG (γ : ℝ) (two mark : Bool) (opp : Fin 3) (ratio t q : ℝ) : Prop :=
  ∃ β₀ β₁ : ℝ,
    0 ≤ β₀ ∧ 0 ≤ β₁ ∧ β₀ + β₁ ≤ 1 ∧ (two = false → β₁ = 0) ∧
    ∀ X ∈ Set.Icc (1 - Real.exp (-q)) (min 1 q),
      ∀ p : Fin 32 → Fin 21 → ℝ,
        (∀ a : Fin 32, IsMeshProbVec X (min 1 q) (p a)) →
        0 ≤ (∑ a : Fin 32, ((arcWeight two opp a : ℝ) / (arcDen two opp : ℝ)) *
              ∑ j : Fin 21, p a j * tiltedScoreG γ two mark ratio t q β₀ β₁ a j) +
            reserveTerm mark ratio t q X

/-- Discrete continuation-test inequality at `(t, q)` for all relevant opponent cases. -/
def DiscretePointOKG (γ : ℝ) (two mark : Bool) (ratio t q : ℝ) : Prop :=
  ∀ opp : Fin 3, (two = true ∨ opp.val < 2) → DiscreteOppOKG γ two mark opp ratio t q

/-- Discrete continuation-test inequality across `[tLo, tHi] × [0, 7/2]`. -/
def DiscreteRangeOKG (γ : ℝ) (two mark : Bool) (ratio tLo tHi : ℝ) : Prop :=
  ∀ t ∈ Set.Icc tLo tHi, ∀ q ∈ Set.Icc (0 : ℝ) (7 / 2),
    DiscretePointOKG γ two mark ratio t q

/-- `DiscreteRangeOKG` at the paper's target `γ = 3/5`. -/
abbrev DiscreteRangeOK (two mark : Bool) (ratio tLo tHi : ℝ) : Prop :=
  DiscreteRangeOKG (3 / 5) two mark ratio tLo tHi

lemma arcDen_pos (two : Bool) (opp : Fin 3) : 0 < arcDen two opp := by
  cases two <;> fin_cases opp <;> decide

lemma arcWeight_sum (two : Bool) (opp : Fin 3) :
    ∑ a : Fin 32, arcWeight two opp a = arcDen two opp := by
  cases two <;> fin_cases opp <;> decide

end UL.Proof_clm_e2
