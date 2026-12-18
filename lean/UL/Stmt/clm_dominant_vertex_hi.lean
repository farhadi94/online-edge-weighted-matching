import Mathlib
import UL.Def.def_e_q_game
import UL.Def.def_5_7
import UL.Def.def_rival_list
import UL.Def.def_sec7_constants
set_option autoImplicit false

namespace UL

/-- One dominant vertex (Section 7.4), at `γ = appEGamma = 0.60001` (Appendix E works at `0.60001`, the value
for which the paper's verifier certifies all tests). This is `S_clm_dominant_vertex` with every mesh test taken at
`appEGamma` instead of `targetGamma = 0.6`. -/
def S_clm_dominant_vertex_hi : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℝ),
    d ∈ stdSimplex ℝ V →
    ∀ i : V, sec7M ≤ d i →
      (∀ j : V, sec7M ≤ d j → j = i) ∧
      (let t : ℝ := d i
       let Z : V → PermanentOrder V → ℝ → ℝ := fun k π =>
         let dk := d k
         let W := 1 - dk
         let x := predecessorMass d π.precedes k
         if W = 0 then basicControl dk 0
         else fun r => (1 - x / W) * basicControl dk 0 r + (x / W) * basicControl dk W r
       let u : V → ℝ := fun k => if k = i then 1 else sec7Delta * d k
       sec7Delta * t ≤ 1 ∧
       (∀ k : V, 0 < d k → ∀ π : PermanentOrder V,
         IsControl (d k) (predecessorMass d π.precedes k) (Z k π)) ∧
       (∀ b ∈ Set.Icc (sec7Delta * t) 1, ∀ s ∈ Set.Icc (0 : ℝ) (1 - b),
         ∀ σ : ℝ, IsRelevanceBit σ →
           meshTestPassesWithGamma appEGamma paperCostTable i d (Z i) b s σ) ∧
       (∀ j : V, j ≠ i → 0 < d j →
         ∀ s : ℝ, (s = 0 ∨ s = 1 - sec7Delta * d j) →
           ∀ σ : ℝ, IsRelevanceBit σ →
             meshTestPassesWithGamma appEGamma paperCostTable j d (Z j) (sec7Delta * d j) s σ) ∧
       1 ≤ ∑ k : V, u k)

end UL
