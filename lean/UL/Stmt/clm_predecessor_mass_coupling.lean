import Mathlib
import UL.Def.def_4_1
set_option autoImplicit false

namespace UL

/-- Coupled predecessor mass difference bound (27) (paper p.27). Exactly the paper's statement, as a Prop. -/
def S_clm_predecessor_mass_coupling : Prop :=
  ∀ {K V : Type*} [Fintype V] [DecidableEq V]
    (v₀ : V) (m : ℕ) (assign : Fin m → V)
    (h_inj : Function.Injective assign) (h_ne : ∀ l : Fin m, assign l ≠ v₀)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (r : K → Fin m → ℝ)
    (hr_nonneg : ∀ k : K, ∀ l : Fin m, 0 ≤ r k l)
    (hr_sum : ∀ k : K, ∑ l : Fin m, r k l = 1 - t)
    (i k : K),
    let P : MeasureTheory.Measure (V → ℝ) :=
      MeasureTheory.Measure.pi (fun _ : V => MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
    let x : K → (V → ℝ) → ℝ := fun idx θ =>
      ∑ l : Fin m, if θ (assign l) < θ v₀ then r idx l else 0
    let d_ik : ℝ := (∑ l : Fin m, |r i l - r k l|) / 12
    (∫ θ, |x i θ - x k θ| ∂P ≤ 2 * d_ik) ∧
    (∫ θ, max (x i θ - x k θ) 0 ∂P ≤ d_ik)

end UL
