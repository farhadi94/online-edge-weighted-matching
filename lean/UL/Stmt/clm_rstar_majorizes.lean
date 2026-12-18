import Mathlib
import UL.Def.def_t2_majorization
import UL.Def.def_adaptive_layer
import UL.Def.def_worst_case_list_rstar
set_option autoImplicit false

namespace UL

/-- Worst-case list r* majorizes actual rival list (paper p.25). Exactly the paper's statement, as a Prop. -/
def S_clm_rstar_majorizes : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (tr : LayerTriple) (htr : tr.Valid)
    (d : ι → ℝ) (hd : d ∈ stdSimplex ℝ ι)
    (i : ι) (hi : 0 < d i),
    let t : ℝ := d i
    let H : ℝ := layerH tr d
    let h : ℝ := layerLowerH tr d
    let y₀ : ℝ := layerRivalY0 tr d t
    let y₁ : ℝ := layerRivalY1 tr d t
    let E_star : ℝ := layerRivalExcess tr d t
    let r : ℕ → ℝ := layerRStarEntry tr d t
    let rList : List ℝ := layerRStarList tr d t
    (∀ l : ℕ, 0 ≤ r l) ∧
    AntitoneOn r (Set.Ici 1) ∧
    (Function.support r).Finite ∧
    (∀ l : ℕ, rList.length < l → r l = 0) ∧
    rList.sum = 1 - t ∧
    (∀ {m : ℕ} (e : Fin m ≃ {j : ι // j ≠ i}),
      Majorizes (fun idx : Fin rList.length => rList[idx]) (fun j : Fin m => d (e j).1)) ∧
    (∀ (k : ℕ) (S : Finset ι), S ⊆ Finset.univ.erase i → S.card ≤ k →
      ∑ j ∈ S, layerDelta0 h (d j) ≤ min (k : ℝ) y₀ ∧
      ∑ j ∈ S, layerDelta1 h H (d j) ≤ min (k : ℝ) y₁ ∧
      ∑ j ∈ S, max (d j - H) 0 ≤ E_star ∧
      ∑ j ∈ S, d j ≤ E_star + H * (tr.g * min (k : ℝ) y₀ + (1 - tr.g) * min (k : ℝ) y₁)) ∧
    (∀ k : ℕ, 1 ≤ k →
      ∑ idx ∈ Finset.range k, rstarPhi (idx + 1) y₀ = min (k : ℝ) y₀ ∧
      ∑ idx ∈ Finset.range k, rstarPhi (idx + 1) y₁ = min (k : ℝ) y₁ ∧
      ∑ idx ∈ Finset.range k, r (idx + 1) =
        E_star + H * (tr.g * min (k : ℝ) y₀ + (1 - tr.g) * min (k : ℝ) y₁))

end UL
