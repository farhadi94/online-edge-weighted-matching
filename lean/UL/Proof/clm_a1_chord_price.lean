import UL.Stmt.clm_a1_chord_price
import UL.Stmt.rem_5_5
set_option autoImplicit false

namespace UL

namespace Proof_clm_a1_chord_price_Race1

private lemma hinge_convex_ineq (c x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    max (a * x + b * y - c) 0 ≤ a * max (x - c) 0 + b * max (y - c) 0 := by
  refine max_le ?_ ?_
  · have hx : x - c ≤ max (x - c) 0 := le_max_left _ _
    have hy : y - c ≤ max (y - c) 0 := le_max_left _ _
    have hmul : a * (x - c) + b * (y - c) ≤ a * max (x - c) 0 + b * max (y - c) 0 :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    have hlin : a * x + b * y - c = a * (x - c) + b * (y - c) := by
      calc
        a * x + b * y - c = a * x + b * y - (a + b) * c := by rw [hab, one_mul]
        _ = a * (x - c) + b * (y - c) := by ring
    linarith
  · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))

private lemma convexOn_fixedBoxPrice (h H_minus l m α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ConvexOn ℝ Set.univ (fixedBoxPrice h H_minus l m α β) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, fixedBoxPrice]
  refine max_le ?_ ?_
  · have hx : deltaConst * x ≤ max (deltaConst * x)
        (x + α * (max (x - h) 0 - l * x) + β * (max (x - H_minus) 0 - m * x)) :=
      le_max_left _ _
    have hy : deltaConst * y ≤ max (deltaConst * y)
        (y + α * (max (y - h) 0 - l * y) + β * (max (y - H_minus) 0 - m * y)) :=
      le_max_left _ _
    nlinarith
  · have hh := hinge_convex_ineq h x y a b ha hb hab
    have hH := hinge_convex_ineq H_minus x y a b ha hb hab
    have hαh : α * max (a * x + b * y - h) 0 ≤
        α * (a * max (x - h) 0 + b * max (y - h) 0) :=
      mul_le_mul_of_nonneg_left hh hα
    have hβH : β * max (a * x + b * y - H_minus) 0 ≤
        β * (a * max (x - H_minus) 0 + b * max (y - H_minus) 0) :=
      mul_le_mul_of_nonneg_left hH hβ
    have hx : x + α * (max (x - h) 0 - l * x) + β * (max (x - H_minus) 0 - m * x) ≤
        max (deltaConst * x)
          (x + α * (max (x - h) 0 - l * x) + β * (max (x - H_minus) 0 - m * x)) :=
      le_max_right _ _
    have hy : y + α * (max (y - h) 0 - l * y) + β * (max (y - H_minus) 0 - m * y) ≤
        max (deltaConst * y)
          (y + α * (max (y - h) 0 - l * y) + β * (max (y - H_minus) 0 - m * y)) :=
      le_max_right _ _
    nlinarith

private lemma le_roundUp12 (x : ℝ) : x ≤ roundUp12 x := by
  unfold roundUp12
  have hpos : (0 : ℝ) < (10 : ℝ) ^ 12 := by positivity
  rw [le_div_iff₀ hpos, mul_comm]
  exact Int.le_ceil _

private lemma breakpoint_le_iff {t₀ t₁ t e : ℝ}
    (hresp : e ≤ t₀ ∨ t₁ ≤ e) (ht₀ : t₀ < t) (ht₁ : t ≤ t₁) :
    t ≤ e ↔ t₁ ≤ e := by
  rcases hresp with hle | hge
  · constructor <;> intro h <;> linarith
  · exact ⟨fun _ => hge, fun _ => ht₁.trans hge⟩

private lemma smoothingEta_eq_of_respects {t₀ t₁ t : ℝ}
    (hresp : respectsSmoothingBreakpoints t₀ t₁) (ht : t ∈ Set.Ioc t₀ t₁) :
    smoothingEta t = smoothingEta t₁ := by
  have h1 : t ≤ 2 / 100 ↔ t₁ ≤ 2 / 100 :=
    breakpoint_le_iff (hresp (2 / 100) (by simp [smoothingBreakpoints])) ht.1 ht.2
  have h2 : t ≤ 5 / 100 ↔ t₁ ≤ 5 / 100 :=
    breakpoint_le_iff (hresp (5 / 100) (by simp [smoothingBreakpoints])) ht.1 ht.2
  have h3 : t ≤ 8 / 100 ↔ t₁ ≤ 8 / 100 :=
    breakpoint_le_iff (hresp (8 / 100) (by simp [smoothingBreakpoints])) ht.1 ht.2
  unfold smoothingEta
  simp only [h1, h2, h3]

private lemma markedTestValue_interp {gain oldPot newPot x₀ x₁ b' : ℝ}
    (hx01 : x₀ < x₁) (hb0 : x₀ ≤ b') (hb1 : b' ≤ x₁)
    (h0 : 0 ≤ markedTestValue gain oldPot newPot x₀ (1 - x₀))
    (h1 : 0 ≤ markedTestValue gain oldPot newPot x₁ (1 - x₁)) :
    0 ≤ markedTestValue gain oldPot newPot b' (1 - b') := by
  have hid : (x₁ - x₀) * markedTestValue gain oldPot newPot b' (1 - b') =
      (x₁ - b') * markedTestValue gain oldPot newPot x₀ (1 - x₀) +
      (b' - x₀) * markedTestValue gain oldPot newPot x₁ (1 - x₁) := by
    unfold markedTestValue
    ring
  have hrhs : 0 ≤ (x₁ - b') * markedTestValue gain oldPot newPot x₀ (1 - x₀) +
      (b' - x₀) * markedTestValue gain oldPot newPot x₁ (1 - x₁) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hb1) h0) (mul_nonneg (sub_nonneg.mpr hb0) h1)
  nlinarith

end Proof_clm_a1_chord_price_Race1

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_a1_chord_price (h_rem_5_5 : S_rem_5_5) : S_clm_a1_chord_price := by
  let _ := h_rem_5_5
  unfold S_clm_a1_chord_price
  intro h H_minus _ l m _ _ α β _ _ _ _ _ _ _ hα hβ B
  have hconv : ConvexOn ℝ Set.univ B :=
    Proof_clm_a1_chord_price_Race1.convexOn_fixedBoxPrice h H_minus l m α β hα hβ
  refine ⟨hconv, fun t₀ t₁ _ ht01 _ => ?_⟩
  intro p₀ p₁ b
  have hp0 : B t₀ ≤ p₀ := Proof_clm_a1_chord_price_Race1.le_roundUp12 (B t₀)
  have hp1 : B t₁ ≤ p₁ := Proof_clm_a1_chord_price_Race1.le_roundUp12 (B t₁)
  have hchord : ∀ t ∈ Set.Icc t₀ t₁, B t ≤ b t := by
    intro t ht
    have hd : 0 < t₁ - t₀ := sub_pos.mpr ht01
    have hdne : t₁ - t₀ ≠ 0 := hd.ne'
    let w₀ : ℝ := (t₁ - t) / (t₁ - t₀)
    let w₁ : ℝ := (t - t₀) / (t₁ - t₀)
    have hw₀ : 0 ≤ w₀ := div_nonneg (sub_nonneg.mpr ht.2) hd.le
    have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.mpr ht.1) hd.le
    have hsum : w₀ + w₁ = 1 := by
      dsimp only [w₀, w₁]
      field_simp [hdne]
      ring
    have hcomb : w₀ • t₀ + w₁ • t₁ = t := by
      simp only [smul_eq_mul, w₀, w₁]
      field_simp [hdne]
      ring
    have hcv := hconv.2 (Set.mem_univ t₀) (Set.mem_univ t₁) hw₀ hw₁ hsum
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hcv
    change B t ≤ w₀ * p₀ + w₁ * p₁
    exact hcv.trans (add_le_add
      (mul_le_mul_of_nonneg_left hp0 hw₀)
      (mul_le_mul_of_nonneg_left hp1 hw₁))
  refine ⟨⟨hp0, hp1⟩, hchord, fun hresp => ⟨?_, ?_⟩⟩
  · intro t ht
    exact Proof_clm_a1_chord_price_Race1.smoothingEta_eq_of_respects hresp ht
  · intro t ht _ _ _ hbr ι gain oldPot newPot hpass_br hpass_b b' hb' k
    have hle_b : B t ≤ b t := hchord t ht
    exact Proof_clm_a1_chord_price_Race1.markedTestValue_interp
      (lt_of_lt_of_le hbr hle_b) hb'.1 (hb'.2.trans hle_b) (hpass_br k) (hpass_b k)

end UL
