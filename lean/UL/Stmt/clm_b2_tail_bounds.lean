import Mathlib
set_option autoImplicit false

namespace UL

/-- Claim B.2.2 (paper p.37). Exactly the paper's statement, as a Prop. -/
def S_clm_b2_tail_bounds : Prop :=
  ∀ (M t a_hat : ℝ) (m : ℕ) (d : Fin m → ℝ) (B : Option (Fin m)) (θ : ℝ) (e : Bool)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hd_nonneg : ∀ j : Fin m, 0 ≤ d j)
    (hd_le : ∀ j : Fin m, d j ≤ M)
    (hd_sum : ∑ j : Fin m, d j = 1 - t)
    (ha0 : 0 ≤ a_hat)
    (ha_pos : 0 < a_hat → a_hat ≤ 1 - M / (1 - t) ∧ a_hat ≤ 1 / 2)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1),
    let W : ℝ := 1 - t
    let d_B : ℝ := match B with | some j => d j | none => 0
    let μ : ℝ := d_B / W
    let r : ℝ := min a_hat μ
    let eb : ℝ := if e then 1 else 0
    let P : MeasureTheory.Measure (Fin m → Bool) :=
      MeasureTheory.Measure.pi fun j =>
        if B = some j then MeasureTheory.Measure.dirac e
        else ENNReal.ofReal θ • MeasureTheory.Measure.dirac true +
             ENNReal.ofReal (1 - θ) • MeasureTheory.Measure.dirac false
    let x : (Fin m → Bool) → ℝ := fun ω => ∑ j : Fin m, if ω j then d j else 0
    let z : (Fin m → Bool) → ℝ := fun ω => x ω / W
    let L : ℝ → ℝ := fun u => max (a_hat - u) 0
    let D : ℝ → ℝ := fun u => max (u - 1 + a_hat) 0
    (∫ ω, z ω ∂P = (1 - μ) * θ + μ * eb) ∧
    (∫ ω, L (z ω) ∂P ≤ (a_hat - r) * (1 - θ) ^ 2 + r * (1 - eb) * (1 - θ)) ∧
    (∫ ω, D (z ω) ∂P ≤ (a_hat - r) * θ ^ 2 + r * eb * θ)

end UL
