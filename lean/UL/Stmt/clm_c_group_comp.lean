import Mathlib
import UL.Def.def_c_group_comp
import UL.Def.def_c_pos_mass
set_option autoImplicit false

namespace UL

/-- Claim C.4 (paper p.40). Exactly the paper's statement, as a Prop. -/
def S_clm_c_group_comp : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m k : ι → ℕ) (hk : ∀ l : ι, k l ≤ m l),
    let n' : ℕ := ∑ l : ι, m l
    let j : ℕ := ∑ l : ι, k l
    let V := Σ l : ι, Fin (m l)
    let P_list : MeasureTheory.Measure (Option V → ℝ) :=
      MeasureTheory.Measure.pi (fun _ : Option V =>
        MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
    let groupPredCount : (Option V → ℝ) → ι → ℕ := fun θ l =>
      (Finset.univ.filter (fun r : Fin (m l) => θ (some ⟨l, r⟩) < θ none)).card
    let totalPred : (Option V → ℝ) → ℕ := fun θ => ∑ l : ι, groupPredCount θ l
    let P_ext : MeasureTheory.Measure (Option (Option V) → ℝ) :=
      MeasureTheory.Measure.pi (fun _ : Option (Option V) =>
        MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
    let groupPredCountExt : (Option (Option V) → ℝ) → ι → ℕ := fun θ l =>
      (Finset.univ.filter (fun r : Fin (m l) => θ (some (some ⟨l, r⟩)) < θ none)).card
    let totalPredExt : (Option (Option V) → ℝ) → ℕ := fun θ =>
      (Finset.univ.filter (fun v : Option V => θ (some v) < θ none)).card
    (0 ≤ groupComp m k ∧
      0 ≤ groupCompRounded m k ∧
      groupCompRounded m k ≤ groupComp m k ∧
      groupComp m k = (∏ l : ι, (Nat.choose (m l) (k l) : ℚ)) / (Nat.choose n' j : ℚ)) ∧
    ((ProbabilityTheory.cond P_list {θ | totalPred θ = j}).real
        {θ | ∀ l : ι, groupPredCount θ l = k l} =
      (groupComp m k : ℝ)) ∧
    (∀ (l : ι) (hml : 0 < m l) (r₀ : Fin (m l)) (a b : ℝ)
      (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1),
      let B : Option V := some ⟨l, r₀⟩
      let E_comp : Set (Option V → ℝ) :=
        {θ | θ none ∈ Set.Icc a b ∧ ∀ l' : ι, groupPredCount θ l' = k l'}
      let p_rank_class : ℝ := P_list.real {θ | θ none ∈ Set.Icc a b ∧ totalPred θ = j}
      let P_lb : ℝ := posMass n' j a b
      P_list.real (E_comp ∩ {θ | θ B < θ none}) =
        (groupComp m k : ℝ) * p_rank_class * ((k l : ℝ) / (m l : ℝ)) ∧
      P_list.real (E_comp ∩ {θ | ¬ (θ B < θ none)}) =
        (groupComp m k : ℝ) * p_rank_class * (1 - (k l : ℝ) / (m l : ℝ)) ∧
      0 ≤ groupBit1MassRounded m k l P_lb ∧
      groupBit1MassRounded m k l P_lb ≤ P_list.real (E_comp ∩ {θ | θ B < θ none}) ∧
      0 ≤ groupBit0MassRounded m k l P_lb ∧
      groupBit0MassRounded m k l P_lb ≤ P_list.real (E_comp ∩ {θ | ¬ (θ B < θ none)})) ∧
    (∀ (a b : ℝ) (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1),
      let B_out : Option (Option V) := some none
      let E_comp_ext : Set (Option (Option V) → ℝ) :=
        {θ | θ none ∈ Set.Icc a b ∧ ∀ l' : ι, groupPredCountExt θ l' = k l'}
      let p₁ : ℝ := P_ext.real {θ | θ none ∈ Set.Icc a b ∧ totalPredExt θ = j + 1}
      let p₀ : ℝ := P_ext.real {θ | θ none ∈ Set.Icc a b ∧ totalPredExt θ = j}
      let P₁_lb : ℝ := posMass (n' + 1) (j + 1) a b
      let P₀_lb : ℝ := posMass (n' + 1) j a b
      P_ext.real (E_comp_ext ∩ {θ | θ B_out < θ none}) =
        (groupComp m k : ℝ) * p₁ * (((j : ℝ) + 1) / ((n' : ℝ) + 1)) ∧
      P_ext.real (E_comp_ext ∩ {θ | ¬ (θ B_out < θ none)}) =
        (groupComp m k : ℝ) * p₀ * (((n' : ℝ) - (j : ℝ) + 1) / ((n' : ℝ) + 1)) ∧
      0 ≤ outsideBit1MassRounded m k P₁_lb ∧
      outsideBit1MassRounded m k P₁_lb ≤ P_ext.real (E_comp_ext ∩ {θ | θ B_out < θ none}) ∧
      0 ≤ outsideBit0MassRounded m k P₀_lb ∧
      outsideBit0MassRounded m k P₀_lb ≤ P_ext.real (E_comp_ext ∩ {θ | ¬ (θ B_out < θ none)}))

end UL
