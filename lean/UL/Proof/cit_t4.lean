import UL.Stmt.cit_t4
import TraceSqrt.Trade.SionMinimax
set_option autoImplicit false

namespace UL

section Helpers

open Set

private lemma ereal_iInf_coe_eq_coe_sInf {α : Type*} [Nonempty α] {f : α → ℝ}
    (hb : BddBelow (Set.range f)) :
    (⨅ a : α, (f a : EReal)) = ((sInf (Set.range f) : ℝ) : EReal) := by
  apply le_antisymm
  · rw [← not_lt]
    intro hlt
    obtain ⟨c, hc1, hc2⟩ := EReal.exists_between_coe_real hlt
    have hc_le : ∀ a : α, c ≤ f a := fun a =>
      EReal.coe_le_coe_iff.mp (le_trans hc2.le (iInf_le (fun x => (f x : EReal)) a))
    have hle : c ≤ sInf (Set.range f) :=
      le_csInf (Set.range_nonempty f) (by rintro _ ⟨a, rfl⟩; exact hc_le a)
    exact not_lt_of_ge hle (EReal.coe_lt_coe_iff.mp hc1)
  · refine le_iInf fun a => EReal.coe_le_coe_iff.mpr (csInf_le hb (mem_range_self a))

private lemma ereal_iSup_coe_eq_coe_sSup {α : Type*} [Nonempty α] {f : α → ℝ}
    (hb : BddAbove (Set.range f)) :
    (⨆ a : α, (f a : EReal)) = ((sSup (Set.range f) : ℝ) : EReal) := by
  apply le_antisymm
  · refine iSup_le fun a => EReal.coe_le_coe_iff.mpr (le_csSup hb (mem_range_self a))
  · rw [← not_lt]
    intro hlt
    obtain ⟨c, hc1, hc2⟩ := EReal.exists_between_coe_real hlt
    have h_le_c : ∀ a : α, f a ≤ c := fun a =>
      EReal.coe_le_coe_iff.mp (le_trans (le_iSup (fun x => (f x : EReal)) a) hc1.le)
    have hle : sSup (Set.range f) ≤ c :=
      csSup_le (Set.range_nonempty f) (by rintro _ ⟨a, rfl⟩; exact h_le_c a)
    exact not_lt_of_ge hle (EReal.coe_lt_coe_iff.mp hc2)

end Helpers

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_cit_t4 : S_cit_t4 := by
  intro m n X Y P hX_ne hX_cpt hX_conv hY_ne hY_cpt hY_conv hcont hconc hconv
  haveI : Nonempty X := hX_ne.to_subtype
  haveI : Nonempty Y := hY_ne.to_subtype
  let F : X → Y → ℝ := fun ξ ζ => P ξ.1 ζ.1
  have hcont_ξ (ζ : Y) : ContinuousOn (fun ξ => P ξ ζ.1) X :=
    hcont.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
      (fun ξ hξ => ⟨hξ, ζ.2⟩)
  have hcont_ζ (ξ : X) : ContinuousOn (fun ζ => P ξ.1 ζ) Y :=
    hcont.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
      (fun ζ hζ => ⟨ξ.2, hζ⟩)
  have hF_usc : ∀ ζ : Y, UpperSemicontinuous (fun ξ : X => F ξ ζ) := fun ζ =>
    (continuousOn_iff_continuous_restrict.mp (hcont_ξ ζ)).upperSemicontinuous
  have hF_lsc : ∀ ξ : X, LowerSemicontinuous (fun ζ : Y => F ξ ζ) := fun ξ =>
    (continuousOn_iff_continuous_restrict.mp (hcont_ζ ξ)).lowerSemicontinuous
  have hF_qconc : ∀ (ζ : Y) (r : ℝ), Convex ℝ (Subtype.val '' {ξ : X | r ≤ F ξ ζ}) := by
    intro ζ r
    have h_eq : Subtype.val '' {ξ : X | r ≤ F ξ ζ} = {ξ ∈ X | r ≤ P ξ ζ.1} := by
      ext ξ
      exact ⟨fun ⟨⟨x, hx⟩, hle, heq⟩ => heq ▸ ⟨hx, hle⟩,
             fun ⟨hx, hle⟩ => ⟨⟨ξ, hx⟩, hle, rfl⟩⟩
    rw [h_eq]
    exact (hconc ζ.1 ζ.2).quasiconcaveOn r
  have hF_qconv : ∀ (ξ : X) (r : ℝ), Convex ℝ (Subtype.val '' {ζ : Y | F ξ ζ ≤ r}) := by
    intro ξ r
    have h_eq : Subtype.val '' {ζ : Y | F ξ ζ ≤ r} = {ζ ∈ Y | P ξ.1 ζ ≤ r} := by
      ext ζ
      exact ⟨fun ⟨⟨y, hy⟩, hle, heq⟩ => heq ▸ ⟨hy, hle⟩,
             fun ⟨hy, hle⟩ => ⟨⟨ζ, hy⟩, hle, rfl⟩⟩
    rw [h_eq]
    exact (hconv ξ.1 ξ.2).quasiconvexOn r
  have h_ereal := TraceSqrt.thm_sion_minimax X Y hX_ne hY_ne hX_conv hY_conv (Or.inl hX_cpt)
    F hF_usc hF_qconc hF_lsc hF_qconv
  have hXY_cpt : IsCompact (X ×ˢ Y) := hX_cpt.prod hY_cpt
  obtain ⟨m₀, hm₀⟩ := hXY_cpt.bddBelow_image hcont
  obtain ⟨M₀, hM₀⟩ := hXY_cpt.bddAbove_image hcont
  have hm₀' : ∀ ξ ∈ X, ∀ ζ ∈ Y, m₀ ≤ P ξ ζ := fun ξ hξ ζ hζ => hm₀ ⟨(ξ, ζ), ⟨hξ, hζ⟩, rfl⟩
  have hM₀' : ∀ ξ ∈ X, ∀ ζ ∈ Y, P ξ ζ ≤ M₀ := fun ξ hξ ζ hζ => hM₀ ⟨(ξ, ζ), ⟨hξ, hζ⟩, rfl⟩
  have h_inf_eq (ξ : X) :
      (⨅ ζ : Y, (F ξ ζ : EReal)) = ((sInf ((fun ζ => P ξ.1 ζ) '' Y) : ℝ) : EReal) := by
    have h_rng : Set.range (fun ζ : Y => F ξ ζ) = (fun ζ => P ξ.1 ζ) '' Y := by
      ext y; simp [F]
    rw [← h_rng]
    exact ereal_iInf_coe_eq_coe_sInf ⟨m₀, by rintro _ ⟨ζ, rfl⟩; exact hm₀' ξ.1 ξ.2 ζ.1 ζ.2⟩
  have h_sup_eq (ζ : Y) :
      (⨆ ξ : X, (F ξ ζ : EReal)) = ((sSup ((fun ξ => P ξ ζ.1) '' X) : ℝ) : EReal) := by
    have h_rng : Set.range (fun ξ : X => F ξ ζ) = (fun ξ => P ξ ζ.1) '' X := by
      ext x; simp [F]
    rw [← h_rng]
    exact ereal_iSup_coe_eq_coe_sSup ⟨M₀, by rintro _ ⟨ξ, rfl⟩; exact hM₀' ξ.1 ξ.2 ζ.1 ζ.2⟩
  simp_rw [h_inf_eq, h_sup_eq] at h_ereal
  have h_bdd_lhs : BddAbove (Set.range fun ξ : X => sInf ((fun ζ => P ξ.1 ζ) '' Y)) := by
    refine ⟨M₀, ?_⟩
    rintro _ ⟨ξ, rfl⟩
    obtain ⟨ζ₀, hζ₀⟩ := hY_ne
    exact le_trans (csInf_le ⟨m₀, by rintro _ ⟨ζ, hζ, rfl⟩; exact hm₀' ξ.1 ξ.2 ζ hζ⟩
      (Set.mem_image_of_mem _ hζ₀)) (hM₀' ξ.1 ξ.2 ζ₀ hζ₀)
  have h_bdd_rhs : BddBelow (Set.range fun ζ : Y => sSup ((fun ξ => P ξ ζ.1) '' X)) := by
    refine ⟨m₀, ?_⟩
    rintro _ ⟨ζ, rfl⟩
    obtain ⟨ξ₀, hξ₀⟩ := hX_ne
    exact le_trans (hm₀' ξ₀ hξ₀ ζ.1 ζ.2)
      (le_csSup ⟨M₀, by rintro _ ⟨ξ, hξ, rfl⟩; exact hM₀' ξ hξ ζ.1 ζ.2⟩
        (Set.mem_image_of_mem _ hξ₀))
  rw [ereal_iSup_coe_eq_coe_sSup h_bdd_lhs, ereal_iInf_coe_eq_coe_sInf h_bdd_rhs,
    EReal.coe_eq_coe_iff] at h_ereal
  have h_img_lhs : (Set.range fun ξ : X => sInf ((fun ζ => P ξ.1 ζ) '' Y)) =
      ((fun ξ => sInf ((fun ζ => P ξ ζ) '' Y)) '' X) := by
    ext x; simp
  have h_img_rhs : (Set.range fun ζ : Y => sSup ((fun ξ => P ξ ζ.1) '' X)) =
      ((fun ζ => sSup ((fun ξ => P ξ ζ) '' X)) '' Y) := by
    ext y; simp
  rwa [← h_img_lhs, ← h_img_rhs]

end UL
