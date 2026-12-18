import Mathlib
import UL.Def.def_4_1
import UL.Def.def_5_4
set_option autoImplicit false

namespace UL.Proof_clm_e3

noncomputable def excessGain (t x η v : ℝ) : ℝ :=
  if η = 0 then min (t * v) (x * (1 - v))
  else min (t * v) (min (x * (1 - v)) (x * v / η))

noncomputable def persp (J : ℝ → ℝ) (s u : ℝ) : ℝ :=
  if s = 0 then 0 else s * J (u / s)

noncomputable def postGap (J : ℝ → ℝ) (x g v : ℝ) : ℝ :=
  persp J x (x * v + g) + persp J (1 - x) ((1 - x) * v - g) - J v

noncomputable def tailL (a z : ℝ) : ℝ := max (a - z) 0

noncomputable def tailD (a z : ℝ) : ℝ := max (z - 1 + a) 0

private lemma meshN_cast_ne_zero : (meshN : ℝ) ≠ 0 := by
  norm_num [meshN]

lemma meshInterp_at_meshPoint (f : ℕ → ℝ) {k : ℕ} (hk : k ≤ meshN) :
    meshInterp f (meshPoint k) = f k := by
  unfold meshInterp meshPoint
  have hmul : (meshN : ℝ) * ((k : ℝ) / (meshN : ℝ)) = (k : ℝ) :=
    mul_div_cancel₀ _ meshN_cast_ne_zero
  rw [hmul, Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    have habs : (1 : ℝ) ≤ |(k : ℝ) - (i : ℝ)| := by
      rcases lt_or_gt_of_ne hik with hlt | hgt
      · have h1 : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        exact le_trans (by linarith) (le_abs_self _)
      · have h1 : (k : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        exact le_trans (by linarith) (neg_le_abs _)
    have hmax : max (0 : ℝ) (1 - |(k : ℝ) - (i : ℝ)|) = 0 :=
      max_eq_left (by linarith)
    rw [hmax, mul_zero]
  · intro hk'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk'

lemma smoothedControl_one_sub_meshPoint (t x η : ℝ) {j : ℕ} (hj : j ≤ meshN) :
    smoothedControl t x η (1 - meshPoint j) =
      t * (1 - meshPoint j) + excessGain t x η (meshPoint j) := by
  have hsub : 1 - meshPoint j = meshPoint (meshN - j) := by
    unfold meshPoint
    rw [Nat.cast_sub hj]
    have hN : (meshN : ℝ) ≠ 0 := meshN_cast_ne_zero
    field_simp
  unfold smoothedControl
  rw [hsub, meshInterp_at_meshPoint _ (Nat.sub_le meshN j)]
  have hback : 1 - meshPoint (meshN - j) = meshPoint j := by linarith
  rw [hback, ← hsub]
  rfl

lemma excessGain_bounds {t x η v : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hη : 0 ≤ η)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ excessGain t x η v ∧ excessGain t x η v ≤ min (t * v) (x * (1 - v)) := by
  have htv : 0 ≤ t * v := mul_nonneg ht hv0
  have hxv : 0 ≤ x * (1 - v) := mul_nonneg hx (sub_nonneg.mpr hv1)
  unfold excessGain
  split_ifs with h
  · exact ⟨le_min htv hxv, le_rfl⟩
  · have hdiv : 0 ≤ x * v / η := div_nonneg (mul_nonneg hx hv0) hη
    exact ⟨le_min htv (le_min hxv hdiv), min_le_min_left _ (min_le_left _ _)⟩

lemma excessGain_zero_x {t η v : ℝ} (ht : 0 ≤ t) (hv0 : 0 ≤ v) :
    excessGain t 0 η v = 0 := by
  unfold excessGain
  split_ifs <;> simp [mul_nonneg ht hv0]

lemma excessGain_eq_basic_of_ge {t x η v : ℝ} (hη : 0 ≤ η) (hx : η * t ≤ x) (hv0 : 0 ≤ v) :
    excessGain t x η v = min (t * v) (x * (1 - v)) := by
  unfold excessGain
  split_ifs with h
  · rfl
  · have hηpos : 0 < η := lt_of_le_of_ne hη (Ne.symm h)
    have hle : t * v ≤ x * v / η := by
      rw [le_div_iff₀ hηpos]
      nlinarith
    apply le_antisymm
    · exact min_le_min_left _ (min_le_left _ _)
    · exact le_min (min_le_left _ _) (le_min (min_le_right _ _) (le_trans (min_le_left _ _) hle))

lemma posteriorOp_zero_sub_eq_postGap (J : ℝ → ℝ) {x t η : ℝ}
    (ht : 0 < t) (hx0 : 0 ≤ x) (hxt : x + t ≤ 1) {j : ℕ} (hj : j ≤ meshN) :
    posteriorOp x t (smoothedControl t x η) 0 J (meshPoint j) - J (meshPoint j) =
      postGap J x (excessGain t x η (meshPoint j)) (meshPoint j) := by
  have hZ := smoothedControl_one_sub_meshPoint t x η hj
  have h1x : 1 - x ≠ 0 := by linarith
  unfold posteriorOp postGap persp branchCoverage1 branchCoverage0
  dsimp only
  rw [hZ, if_neg h1x]
  have hb0 :
      1 - ((1 - (x + t)) * (1 - meshPoint j) +
          (1 - 0) * (t * (1 - meshPoint j) + excessGain t x η (meshPoint j))) / (1 - x) =
        ((1 - x) * meshPoint j - excessGain t x η (meshPoint j)) / (1 - x) := by
    field_simp
    ring
  rw [hb0]
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp
  · have hxne : x ≠ 0 := ne_of_gt hxpos
    rw [if_neg hxne]
    have hb1 :
        1 - ((x + t) * (1 - meshPoint j) -
            (t * (1 - meshPoint j) + excessGain t x η (meshPoint j))) / x =
          (x * meshPoint j + excessGain t x η (meshPoint j)) / x := by
      field_simp
      ring
    rw [hb1]

private lemma persp_mul_self (J : ℝ → ℝ) (s v : ℝ) : persp J s (s * v) = s * J v := by
  unfold persp
  split_ifs with hs
  · simp [hs]
  · rw [mul_div_cancel_left₀ v hs]

lemma postGap_zero_g (J : ℝ → ℝ) (x v : ℝ) : postGap J x 0 v = 0 := by
  unfold postGap
  rw [add_zero, sub_zero, persp_mul_self, persp_mul_self]
  ring

private lemma persp_linear_J (J₀ J₁ : ℝ → ℝ) (ξ s u : ℝ) :
    persp (fun w => (1 - ξ) * J₀ w + ξ * J₁ w) s u =
      (1 - ξ) * persp J₀ s u + ξ * persp J₁ s u := by
  unfold persp
  split_ifs <;> ring

lemma postGap_linear_J (J₀ J₁ : ℝ → ℝ) (ξ x g v : ℝ) :
    postGap (fun u => (1 - ξ) * J₀ u + ξ * J₁ u) x g v =
      (1 - ξ) * postGap J₀ x g v + ξ * postGap J₁ x g v := by
  unfold postGap
  rw [persp_linear_J, persp_linear_J]
  ring

lemma postGap_nonneg {J : ℝ → ℝ} (hJ : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) J)
    {x g v : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hg0 : 0 ≤ g) (hg1 : g ≤ x * (1 - v)) (hg2 : g ≤ (1 - x) * v) :
    0 ≤ postGap J x g v := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · have hg : g = 0 := by linarith
    rw [hg, postGap_zero_g]
  rcases eq_or_lt_of_le hx1 with rfl | hxlt
  · have hg : g = 0 := by linarith
    rw [hg, postGap_zero_g]
  have h1xpos : 0 < 1 - x := by linarith
  have hu1 : (x * v + g) / x ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by nlinarith) hx0, (div_le_one hxpos).mpr (by nlinarith)⟩
  have hu0 : ((1 - x) * v - g) / (1 - x) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by linarith) (le_of_lt h1xpos),
      (div_le_one h1xpos).mpr (by nlinarith)⟩
  have hconv := hJ.2 hu1 hu0 hx0 (le_of_lt h1xpos) (by ring : x + (1 - x) = 1)
  simp only [smul_eq_mul] at hconv
  have hcomb :
      x * ((x * v + g) / x) + (1 - x) * (((1 - x) * v - g) / (1 - x)) = v := by
    rw [mul_div_cancel₀ _ (ne_of_gt hxpos), mul_div_cancel₀ _ (ne_of_gt h1xpos)]
    ring
  rw [hcomb] at hconv
  unfold postGap persp
  rw [if_neg (ne_of_gt hxpos), if_neg (ne_of_gt h1xpos)]
  linarith

lemma persp_convex {J : ℝ → ℝ} (hJ : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) J)
    {s₀ s₁ u₀ u₁ l : ℝ} (hs₀ : 0 ≤ s₀) (hs₁ : 0 ≤ s₁)
    (hu₀ : 0 ≤ u₀ ∧ u₀ ≤ s₀) (hu₁ : 0 ≤ u₁ ∧ u₁ ≤ s₁)
    (hl₀ : 0 ≤ l) (hl₁ : l ≤ 1) :
    persp J ((1 - l) * s₀ + l * s₁) ((1 - l) * u₀ + l * u₁) ≤
      (1 - l) * persp J s₀ u₀ + l * persp J s₁ u₁ := by
  rcases eq_or_lt_of_le hl₀ with rfl | hlpos
  · simp
  rcases eq_or_lt_of_le hl₁ with rfl | hllt
  · simp
  have h1lpos : 0 < 1 - l := by linarith
  rcases eq_or_lt_of_le hs₀ with rfl | hs₀pos
  · have hu₀eq : u₀ = 0 := le_antisymm hu₀.2 hu₀.1
    subst hu₀eq
    rcases eq_or_lt_of_le hs₁ with rfl | hs₁pos
    · simp [persp]
    · have hls : l * s₁ ≠ 0 := mul_ne_zero (ne_of_gt hlpos) (ne_of_gt hs₁pos)
      unfold persp
      simp only [mul_zero, zero_add, ↓reduceIte, if_neg hls, if_neg (ne_of_gt hs₁pos)]
      rw [mul_div_mul_left _ _ (ne_of_gt hlpos), mul_assoc]
  rcases eq_or_lt_of_le hs₁ with rfl | hs₁pos
  · have hu₁eq : u₁ = 0 := le_antisymm hu₁.2 hu₁.1
    subst hu₁eq
    have hls : (1 - l) * s₀ ≠ 0 := mul_ne_zero (ne_of_gt h1lpos) (ne_of_gt hs₀pos)
    unfold persp
    simp only [mul_zero, add_zero, ↓reduceIte, if_neg hls, if_neg (ne_of_gt hs₀pos)]
    rw [mul_div_mul_left _ _ (ne_of_gt h1lpos), mul_assoc]
  set s := (1 - l) * s₀ + l * s₁ with hs_def
  have hspos : 0 < s := by nlinarith
  have hsne : s ≠ 0 := ne_of_gt hspos
  have hs₀ne : s₀ ≠ 0 := ne_of_gt hs₀pos
  have hs₁ne : s₁ ≠ 0 := ne_of_gt hs₁pos
  have hm₀ : u₀ / s₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hu₀.1 hs₀, (div_le_one hs₀pos).mpr hu₀.2⟩
  have hm₁ : u₁ / s₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hu₁.1 hs₁, (div_le_one hs₁pos).mpr hu₁.2⟩
  have ha : 0 ≤ (1 - l) * s₀ / s := div_nonneg (by nlinarith) (le_of_lt hspos)
  have hb : 0 ≤ l * s₁ / s := div_nonneg (by nlinarith) (le_of_lt hspos)
  have hab : (1 - l) * s₀ / s + l * s₁ / s = 1 := by
    rw [← add_div, ← hs_def, div_self hsne]
  have hconv := hJ.2 hm₀ hm₁ ha hb hab
  simp only [smul_eq_mul] at hconv
  have harg :
      (1 - l) * s₀ / s * (u₀ / s₀) + l * s₁ / s * (u₁ / s₁) =
        ((1 - l) * u₀ + l * u₁) / s := by
    field_simp
  rw [harg] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (le_of_lt hspos)
  have hrhs :
      s * ((1 - l) * s₀ / s * J (u₀ / s₀) + l * s₁ / s * J (u₁ / s₁)) =
        (1 - l) * (s₀ * J (u₀ / s₀)) + l * (s₁ * J (u₁ / s₁)) := by
    field_simp
  rw [hrhs] at hmul
  unfold persp
  rw [if_neg hsne, if_neg hs₀ne, if_neg hs₁ne]
  exact hmul

private lemma postGap_convex {J : ℝ → ℝ} (hJ : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) J)
    {x₀ x₁ g₀ g₁ v l : ℝ}
    (hx₀ : 0 ≤ x₀ ∧ x₀ ≤ 1) (hx₁ : 0 ≤ x₁ ∧ x₁ ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hg₀ : 0 ≤ g₀ ∧ g₀ ≤ x₀ * (1 - v) ∧ g₀ ≤ (1 - x₀) * v)
    (hg₁ : 0 ≤ g₁ ∧ g₁ ≤ x₁ * (1 - v) ∧ g₁ ≤ (1 - x₁) * v)
    (hl₀ : 0 ≤ l) (hl₁ : l ≤ 1) :
    postGap J ((1 - l) * x₀ + l * x₁) ((1 - l) * g₀ + l * g₁) v ≤
      (1 - l) * postGap J x₀ g₀ v + l * postGap J x₁ g₁ v := by
  have hp1 := persp_convex hJ hx₀.1 hx₁.1
    (u₀ := x₀ * v + g₀) (u₁ := x₁ * v + g₁)
    ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ hl₀ hl₁
  have hp0 := persp_convex hJ (show 0 ≤ 1 - x₀ by linarith) (show 0 ≤ 1 - x₁ by linarith)
    (u₀ := (1 - x₀) * v - g₀) (u₁ := (1 - x₁) * v - g₁)
    ⟨by linarith, by nlinarith⟩ ⟨by linarith, by nlinarith⟩ hl₀ hl₁
  have he1 : (1 - l) * (x₀ * v + g₀) + l * (x₁ * v + g₁) =
      ((1 - l) * x₀ + l * x₁) * v + ((1 - l) * g₀ + l * g₁) := by ring
  have he2 : (1 - l) * (1 - x₀) + l * (1 - x₁) = 1 - ((1 - l) * x₀ + l * x₁) := by ring
  have he3 : (1 - l) * ((1 - x₀) * v - g₀) + l * ((1 - x₁) * v - g₁) =
      (1 - ((1 - l) * x₀ + l * x₁)) * v - ((1 - l) * g₀ + l * g₁) := by ring
  rw [he1] at hp1
  rw [he2, he3] at hp0
  unfold postGap
  linarith

lemma postGap_div_t_le_of_zero {J : ℝ → ℝ} (hJ : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) J)
    {t₁ t v : ℝ} (ht0 : 0 < t) (htt₁ : t ≤ t₁) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {x g : ℝ → ℝ}
    (hx_aff : ∃ c₀ c₁ : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) t₁, x s = c₀ + c₁ * s)
    (hg_aff : ∃ c₀ c₁ : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) t₁, g s = c₀ + c₁ * s)
    (hx_bd : ∀ s ∈ Set.Icc (0 : ℝ) t₁, 0 ≤ x s ∧ x s ≤ 1)
    (hg_bd : ∀ s ∈ Set.Icc (0 : ℝ) t₁, 0 ≤ g s ∧ g s ≤ x s * (1 - v) ∧ g s ≤ (1 - x s) * v)
    (hg0 : g 0 = 0) :
    postGap J (x t) (g t) v / t ≤ postGap J (x t₁) (g t₁) v / t₁ := by
  have ht₁pos : 0 < t₁ := lt_of_lt_of_le ht0 htt₁
  have h0m : (0 : ℝ) ∈ Set.Icc (0 : ℝ) t₁ := ⟨le_rfl, le_of_lt ht₁pos⟩
  have htm : t ∈ Set.Icc (0 : ℝ) t₁ := ⟨le_of_lt ht0, htt₁⟩
  have ht₁m : t₁ ∈ Set.Icc (0 : ℝ) t₁ := ⟨le_of_lt ht₁pos, le_rfl⟩
  set l := t / t₁ with hl_def
  have hl0 : 0 ≤ l := div_nonneg (le_of_lt ht0) (le_of_lt ht₁pos)
  have hl1 : l ≤ 1 := (div_le_one ht₁pos).mpr htt₁
  have hlt : l * t₁ = t := div_mul_cancel₀ t (ne_of_gt ht₁pos)
  rcases hx_aff with ⟨ax, bx, hx_eq⟩
  rcases hg_aff with ⟨ag, bg, hg_eq⟩
  have hxt : x t = (1 - l) * x 0 + l * x t₁ := by
    rw [hx_eq t htm, hx_eq 0 h0m, hx_eq t₁ ht₁m]
    linear_combination -bx * hlt
  have hgt : g t = (1 - l) * g 0 + l * g t₁ := by
    rw [hg_eq t htm, hg_eq 0 h0m, hg_eq t₁ ht₁m]
    linear_combination -bg * hlt
  have hconv := postGap_convex hJ (hx_bd 0 h0m) (hx_bd t₁ ht₁m) hv0 hv1
    (hg_bd 0 h0m) (hg_bd t₁ ht₁m) hl0 hl1
  rw [← hxt, ← hgt, hg0, postGap_zero_g, mul_zero, zero_add] at hconv
  rw [div_le_iff₀ ht0]
  calc postGap J (x t) (g t) v
      ≤ (t / t₁) * postGap J (x t₁) (g t₁) v := hconv
    _ = postGap J (x t₁) (g t₁) v / t₁ * t := by ring

lemma postGap_div_t_le_of_pos {J : ℝ → ℝ} (hJ : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) J)
    {t₀ t₁ t v : ℝ} (ht₀ : 0 < t₀) (ht₀t : t₀ ≤ t) (htt₁ : t ≤ t₁)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {x g : ℝ → ℝ}
    (hx_aff : ∃ c₀ c₁ : ℝ, ∀ s ∈ Set.Icc t₀ t₁, x s = c₀ + c₁ * s)
    (hg_aff : ∃ c₀ c₁ : ℝ, ∀ s ∈ Set.Icc t₀ t₁, g s = c₀ + c₁ * s)
    (hx_bd : ∀ s ∈ Set.Icc t₀ t₁, 0 ≤ x s ∧ x s ≤ 1)
    (hg_bd : ∀ s ∈ Set.Icc t₀ t₁, 0 ≤ g s ∧ g s ≤ x s * (1 - v) ∧ g s ≤ (1 - x s) * v) :
    postGap J (x t) (g t) v / t ≤
      max (postGap J (x t₀) (g t₀) v / t₀) (postGap J (x t₁) (g t₁) v / t₁) := by
  have ht₀t₁ : t₀ ≤ t₁ := le_trans ht₀t htt₁
  rcases eq_or_lt_of_le ht₀t₁ with rfl | hlt
  · have hteq : t = t₀ := le_antisymm htt₁ ht₀t
    rw [hteq]
    exact le_max_left _ _
  have hdiff : 0 < t₁ - t₀ := sub_pos.mpr hlt
  have htpos : 0 < t := lt_of_lt_of_le ht₀ ht₀t
  have ht₁pos : 0 < t₁ := lt_of_lt_of_le ht₀ ht₀t₁
  have hm₀ : t₀ ∈ Set.Icc t₀ t₁ := ⟨le_rfl, ht₀t₁⟩
  have hmt : t ∈ Set.Icc t₀ t₁ := ⟨ht₀t, htt₁⟩
  have hm₁ : t₁ ∈ Set.Icc t₀ t₁ := ⟨ht₀t₁, le_rfl⟩
  set l := (t - t₀) / (t₁ - t₀) with hl_def
  have hl0 : 0 ≤ l := div_nonneg (sub_nonneg.mpr ht₀t) (le_of_lt hdiff)
  have hl1 : l ≤ 1 := (div_le_one hdiff).mpr (by linarith)
  have htcomb : (1 - l) * t₀ + l * t₁ = t := by
    rw [hl_def]
    have hne : t₁ - t₀ ≠ 0 := ne_of_gt hdiff
    field_simp
    ring
  rcases hx_aff with ⟨ax, bx, hx_eq⟩
  rcases hg_aff with ⟨ag, bg, hg_eq⟩
  have hxt : x t = (1 - l) * x t₀ + l * x t₁ := by
    rw [hx_eq t hmt, hx_eq t₀ hm₀, hx_eq t₁ hm₁]
    linear_combination -bx * htcomb
  have hgt : g t = (1 - l) * g t₀ + l * g t₁ := by
    rw [hg_eq t hmt, hg_eq t₀ hm₀, hg_eq t₁ hm₁]
    linear_combination -bg * htcomb
  have hconv := postGap_convex hJ (hx_bd t₀ hm₀) (hx_bd t₁ hm₁) hv0 hv1
    (hg_bd t₀ hm₀) (hg_bd t₁ hm₁) hl0 hl1
  rw [← hxt, ← hgt] at hconv
  set M := max (postGap J (x t₀) (g t₀) v / t₀) (postGap J (x t₁) (g t₁) v / t₁)
  have hM₀ : postGap J (x t₀) (g t₀) v ≤ M * t₀ :=
    (div_le_iff₀ ht₀).mp (le_max_left _ _)
  have hM₁ : postGap J (x t₁) (g t₁) v ≤ M * t₁ :=
    (div_le_iff₀ ht₁pos).mp (le_max_right _ _)
  rw [div_le_iff₀ htpos]
  have h0' := mul_le_mul_of_nonneg_left hM₀ (sub_nonneg.mpr hl1)
  have h1' := mul_le_mul_of_nonneg_left hM₁ hl0
  calc postGap J (x t) (g t) v
      ≤ (1 - l) * postGap J (x t₀) (g t₀) v + l * postGap J (x t₁) (g t₁) v := hconv
    _ ≤ (1 - l) * (M * t₀) + l * (M * t₁) := add_le_add h0' h1'
    _ = M * ((1 - l) * t₀ + l * t₁) := by ring
    _ = M * t := by rw [htcomb]

private lemma tailL_affine {a zL zR z l : ℝ}
    (hzL : zL ≤ z) (hzR : z ≤ zR) (hz : z = (1 - l) * zL + l * zR)
    (hside : zR ≤ a ∨ a ≤ zL) :
    tailL a z = (1 - l) * tailL a zL + l * tailL a zR := by
  unfold tailL
  rcases hside with h | h
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

private lemma tailD_affine {a zL zR z l : ℝ}
    (hzL : zL ≤ z) (hzR : z ≤ zR) (hz : z = (1 - l) * zL + l * zR)
    (hside : zR ≤ 1 - a ∨ 1 - a ≤ zL) :
    tailD a z = (1 - l) * tailD a zL + l * tailD a zR := by
  unfold tailD
  rcases hside with h | h
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith

lemma affine_le_add_tails_on_Icc {a zL zR z c₀ c₁ C α β : ℝ}
    (hzL : zL ≤ z) (hzR : z ≤ zR)
    (hside1 : zR ≤ a ∨ a ≤ zL)
    (hside2 : zR ≤ 1 - a ∨ 1 - a ≤ zL)
    (hL : c₀ + c₁ * zL ≤ C + α * tailL a zL + β * tailD a zL)
    (hR : c₀ + c₁ * zR ≤ C + α * tailL a zR + β * tailD a zR) :
    c₀ + c₁ * z ≤ C + α * tailL a z + β * tailD a z := by
  rcases eq_or_lt_of_le (le_trans hzL hzR) with heq | hlt
  · have : z = zL := by linarith
    rwa [this]
  have hdiff : 0 < zR - zL := sub_pos.mpr hlt
  set l := (z - zL) / (zR - zL) with hl_def
  have hl0 : 0 ≤ l := div_nonneg (sub_nonneg.mpr hzL) (le_of_lt hdiff)
  have hl1 : l ≤ 1 := (div_le_one hdiff).mpr (by linarith)
  have hz : z = (1 - l) * zL + l * zR := by
    rw [hl_def]
    have hne : zR - zL ≠ 0 := ne_of_gt hdiff
    field_simp
    ring
  have htL := tailL_affine hzL hzR hz hside1
  have htD := tailD_affine hzL hzR hz hside2
  rw [htL, htD]
  have hcomb : (1 - l) * (c₀ + c₁ * zL) + l * (c₀ + c₁ * zR) ≤
      (1 - l) * (C + α * tailL a zL + β * tailD a zL) +
        l * (C + α * tailL a zR + β * tailD a zR) :=
    add_le_add (mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hl1))
      (mul_le_mul_of_nonneg_left hR hl0)
  have hlhs : c₀ + c₁ * z = (1 - l) * (c₀ + c₁ * zL) + l * (c₀ + c₁ * zR) := by
    linear_combination c₁ * hz
  linarith

lemma minorant_of_candFinset
    {t η a_hat r κ c₀ c₁ α β : ℝ} {J : ℝ → ℝ} {w : Fin 21 → ℝ} {S : Finset ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hη : 0 ≤ η)
    (ha0 : 0 ≤ a_hat) (ha_half : a_hat ≤ 1 / 2) (hr : 0 ≤ r)
    (hJ : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) J)
    (hw : ∀ j : Fin 21, 0 ≤ w j)
    (hS0 : (0 : ℝ) ∈ S) (hSW : 1 - t ∈ S)
    (hSη : η = 0 ∨ η * t ∈ S)
    (hSa : a_hat = 0 ∨ (a_hat * (1 - t) ∈ S ∧ (1 - a_hat) * (1 - t) ∈ S))
    (hSm : ∀ k : ℕ, 1 ≤ k → k ≤ 19 →
      η * t < t * meshPoint k / (1 - meshPoint k) →
      t * meshPoint k / (1 - meshPoint k) < 1 - t →
      t * meshPoint k / (1 - meshPoint k) ∈ S)
    (hbound : ∀ s ∈ S, s ∈ Set.Icc (0 : ℝ) (1 - t) →
      c₀ + c₁ * (s / (1 - t)) ≤
        (∑ j : Fin 21, w j * (κ * J (meshPoint j.val) -
          r * (postGap J s (excessGain t s η (meshPoint j.val)) (meshPoint j.val) / t))) +
        α * tailL a_hat (s / (1 - t)) + β * tailD a_hat (s / (1 - t)))
    {x : ℝ} (hx0 : 0 ≤ x) (hxW : x ≤ 1 - t) :
    c₀ + c₁ * (x / (1 - t)) - α * tailL a_hat (x / (1 - t)) - β * tailD a_hat (x / (1 - t)) ≤
      ∑ j : Fin 21, w j * (κ * J (meshPoint j.val) -
        r * (postGap J x (excessGain t x η (meshPoint j.val)) (meshPoint j.val) / t)) := by
  classical
  have hW : 0 < 1 - t := sub_pos.mpr ht1
  set SL := S.filter (· ≤ x)
  set SR := S.filter (x ≤ ·)
  have h0SL : (0 : ℝ) ∈ SL := Finset.mem_filter.mpr ⟨hS0, hx0⟩
  have hWSR : 1 - t ∈ SR := Finset.mem_filter.mpr ⟨hSW, hxW⟩
  set xa := SL.max' ⟨0, h0SL⟩
  set xb := SR.min' ⟨1 - t, hWSR⟩
  have hxa_mem : xa ∈ SL := Finset.max'_mem SL ⟨0, h0SL⟩
  have hxb_mem : xb ∈ SR := Finset.min'_mem SR ⟨1 - t, hWSR⟩
  have hxaS : xa ∈ S := (Finset.mem_filter.mp hxa_mem).1
  have hxax : xa ≤ x := (Finset.mem_filter.mp hxa_mem).2
  have hxbS : xb ∈ S := (Finset.mem_filter.mp hxb_mem).1
  have hxxb : x ≤ xb := (Finset.mem_filter.mp hxb_mem).2
  have hxa0 : 0 ≤ xa := Finset.le_max' SL 0 h0SL
  have hxbW : xb ≤ 1 - t := Finset.min'_le SR (1 - t) hWSR
  have hxaI : xa ∈ Set.Icc (0 : ℝ) (1 - t) := ⟨hxa0, le_trans hxax hxW⟩
  have hxbI : xb ∈ Set.Icc (0 : ℝ) (1 - t) := ⟨le_trans hx0 hxxb, hxbW⟩
  have hsep : ∀ s ∈ S, s ≤ xa ∨ xb ≤ s := by
    intro s hs
    rcases le_total s x with hsx | hxs
    · exact Or.inl (Finset.le_max' SL s (Finset.mem_filter.mpr ⟨hs, hsx⟩))
    · exact Or.inr (Finset.min'_le SR s (Finset.mem_filter.mpr ⟨hs, hxs⟩))
  rcases eq_or_lt_of_le (le_trans hxax hxxb) with hab_eq | hab_lt
  · have hxeq : x = xa := by linarith
    have hb := hbound xa hxaS hxaI
    rw [hxeq]
    linarith
  have hdiff : 0 < xb - xa := sub_pos.mpr hab_lt
  set l := (x - xa) / (xb - xa) with hl_def
  have hl0 : 0 ≤ l := div_nonneg (sub_nonneg.mpr hxax) (le_of_lt hdiff)
  have hl1 : l ≤ 1 := (div_le_one hdiff).mpr (by linarith)
  have hxcomb : x = (1 - l) * xa + l * xb := by
    rw [hl_def]
    have hne : xb - xa ≠ 0 := ne_of_gt hdiff
    field_simp
    ring
  have hza_le : xa / (1 - t) ≤ x / (1 - t) := div_le_div_of_nonneg_right hxax (le_of_lt hW)
  have hzb_ge : x / (1 - t) ≤ xb / (1 - t) := div_le_div_of_nonneg_right hxxb (le_of_lt hW)
  have hza0 : 0 ≤ xa / (1 - t) := div_nonneg hxa0 (le_of_lt hW)
  have hzb1 : xb / (1 - t) ≤ 1 := (div_le_one hW).mpr hxbW
  have hzcomb : x / (1 - t) = (1 - l) * (xa / (1 - t)) + l * (xb / (1 - t)) := by
    rw [hxcomb]
    ring
  have hside1 : xb / (1 - t) ≤ a_hat ∨ a_hat ≤ xa / (1 - t) := by
    rcases hSa with ha | ⟨haS, _⟩
    · exact Or.inr (by linarith)
    · rcases hsep _ haS with h | h
      · exact Or.inr ((le_div_iff₀ hW).mpr h)
      · exact Or.inl ((div_le_iff₀ hW).mpr h)
  have hside2 : xb / (1 - t) ≤ 1 - a_hat ∨ 1 - a_hat ≤ xa / (1 - t) := by
    rcases hSa with ha | ⟨_, haS⟩
    · exact Or.inl (by linarith)
    · rcases hsep _ haS with h | h
      · exact Or.inr ((le_div_iff₀ hW).mpr h)
      · exact Or.inl ((div_le_iff₀ hW).mpr h)
  have htL := tailL_affine hza_le hzb_ge hzcomb hside1
  have htD := tailD_affine hza_le hzb_ge hzcomb hside2
  have hη_side : (η ≠ 0 ∧ xb ≤ η * t) ∨ η * t ≤ xa := by
    rcases hSη with h0 | hmem
    · exact Or.inr (by simp [h0, hxa0])
    · by_cases h0 : η = 0
      · exact Or.inr (by simp [h0, hxa0])
      · rcases hsep _ hmem with h | h
        · exact Or.inr h
        · exact Or.inl ⟨h0, h⟩
  have hterm : ∀ j : Fin 21,
      (1 - l) * (w j * (κ * J (meshPoint j.val) -
          r * (postGap J xa (excessGain t xa η (meshPoint j.val)) (meshPoint j.val) / t))) +
        l * (w j * (κ * J (meshPoint j.val) -
          r * (postGap J xb (excessGain t xb η (meshPoint j.val)) (meshPoint j.val) / t))) ≤
        w j * (κ * J (meshPoint j.val) -
          r * (postGap J x (excessGain t x η (meshPoint j.val)) (meshPoint j.val) / t)) := by
    intro j
    set v := meshPoint j.val with hv_def
    have hv0 : 0 ≤ v := by
      rw [hv_def, meshPoint, meshN]
      positivity
    have hv1 : v ≤ 1 := by
      rw [hv_def, meshPoint, meshN]
      have hj : (j.val : ℝ) ≤ 20 := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
      norm_num
      linarith
    have hg_aff : excessGain t x η v =
        (1 - l) * excessGain t xa η v + l * excessGain t xb η v := by
      by_cases hj0 : j.val = 0
      · have hvz : v = 0 := by simp [hv_def, meshPoint, hj0]
        have hzero : ∀ s : ℝ, 0 ≤ s → excessGain t s η 0 = 0 := by
          intro s hs
          unfold excessGain
          split_ifs <;> simp [hs]
        rw [hvz, hzero x hx0, hzero xa hxa0, hzero xb hxbI.1]
        ring
      · by_cases hj20 : j.val = 20
        · have hvo : v = 1 := by simp [hv_def, meshPoint, meshN, hj20]
          have hzero : ∀ s : ℝ, 0 ≤ s → excessGain t s η 1 = 0 := by
            intro s hs
            unfold excessGain
            split_ifs
            · simp [le_of_lt ht0]
            · simp [le_of_lt ht0, div_nonneg hs hη]
          rw [hvo, hzero x hx0, hzero xa hxa0, hzero xb hxbI.1]
          ring
        · have hjk1 : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr hj0
          have hjk19 : j.val ≤ 19 := by omega
          have h1vpos : 0 < 1 - v := by
            rw [hv_def, meshPoint, meshN]
            have hj : (j.val : ℝ) ≤ 19 := by exact_mod_cast hjk19
            norm_num
            linarith
          rcases hη_side with ⟨hηne, hxbη⟩ | hηxa
          · have hηpos : 0 < η := lt_of_le_of_ne hη (Ne.symm hηne)
            have hlin : ∀ s : ℝ, 0 ≤ s → s ≤ η * t →
                excessGain t s η v = s * min (1 - v) (v / η) := by
              intro s hs0 hsη
              unfold excessGain
              rw [if_neg hηne]
              have hle : s * v / η ≤ t * v := by
                rw [div_le_iff₀ hηpos]
                calc s * v ≤ (η * t) * v := mul_le_mul_of_nonneg_right hsη hv0
                  _ = t * v * η := by ring
              have hmin : min (s * (1 - v)) (s * v / η) ≤ t * v :=
                le_trans (min_le_right _ _) hle
              rw [min_eq_right hmin, mul_div_assoc, ← mul_min_of_nonneg _ _ hs0]
            rw [hlin x hx0 (le_trans hxxb hxbη),
                hlin xa hxa0 (le_trans (le_trans hxax hxxb) hxbη),
                hlin xb hxbI.1 hxbη, hxcomb]
            ring
          · have hbas : ∀ s : ℝ, xa ≤ s →
                excessGain t s η v = min (t * v) (s * (1 - v)) := fun s hs =>
              excessGain_eq_basic_of_ge hη (le_trans hηxa hs) hv0
            rw [hbas x hxax, hbas xa le_rfl, hbas xb (le_of_lt hab_lt)]
            set bp := t * v / (1 - v)
            have hbp_side : bp ≤ xa ∨ xb ≤ bp := by
              by_cases h1 : bp ≤ η * t
              · exact Or.inl (le_trans h1 hηxa)
              · by_cases h2 : 1 - t ≤ bp
                · exact Or.inr (le_trans hxbW h2)
                · exact hsep bp (hSm j.val hjk1 hjk19 (lt_of_not_ge h1) (lt_of_not_ge h2))
            rcases hbp_side with hbp | hbp
            · have htv : ∀ s : ℝ, xa ≤ s → min (t * v) (s * (1 - v)) = t * v := by
                intro s hs
                exact min_eq_left ((div_le_iff₀ h1vpos).mp (le_trans hbp hs))
              rw [htv x hxax, htv xa le_rfl, htv xb (le_of_lt hab_lt)]
              ring
            · have hsv : ∀ s : ℝ, s ≤ xb → min (t * v) (s * (1 - v)) = s * (1 - v) := by
                intro s hs
                exact min_eq_right ((le_div_iff₀ h1vpos).mp (le_trans hs hbp))
              rw [hsv x hxxb, hsv xa (le_of_lt hab_lt), hsv xb le_rfl, hxcomb]
              ring
    have hga_bd := excessGain_bounds (le_of_lt ht0) hxa0 hη hv0 hv1
    have hgb_bd := excessGain_bounds (le_of_lt ht0) hxbI.1 hη hv0 hv1
    have hpg := postGap_convex hJ
      (x₀ := xa) (x₁ := xb)
      (g₀ := excessGain t xa η v) (g₁ := excessGain t xb η v)
      ⟨hxa0, by linarith [hxaI.2]⟩ ⟨hxbI.1, by linarith⟩
      hv0 hv1
      ⟨hga_bd.1, le_trans hga_bd.2 (min_le_right _ _),
        le_trans (le_trans hga_bd.2 (min_le_left _ _))
          (mul_le_mul_of_nonneg_right (by linarith [hxaI.2]) hv0)⟩
      ⟨hgb_bd.1, le_trans hgb_bd.2 (min_le_right _ _),
        le_trans (le_trans hgb_bd.2 (min_le_left _ _))
          (mul_le_mul_of_nonneg_right (by linarith) hv0)⟩
      hl0 hl1
    rw [← hxcomb, ← hg_aff] at hpg
    have hpg_div :
        postGap J x (excessGain t x η v) v / t ≤
          (1 - l) * (postGap J xa (excessGain t xa η v) v / t) +
            l * (postGap J xb (excessGain t xb η v) v / t) := by
      have hd := div_le_div_of_nonneg_right hpg (le_of_lt ht0)
      linarith [show ((1 - l) * postGap J xa (excessGain t xa η v) v +
          l * postGap J xb (excessGain t xb η v) v) / t =
          (1 - l) * (postGap J xa (excessGain t xa η v) v / t) +
          l * (postGap J xb (excessGain t xb η v) v / t) by ring]
    have hinner :
        (1 - l) * (κ * J v - r * (postGap J xa (excessGain t xa η v) v / t)) +
          l * (κ * J v - r * (postGap J xb (excessGain t xb η v) v / t)) ≤
          κ * J v - r * (postGap J x (excessGain t x η v) v / t) := by
      have hrpg := mul_le_mul_of_nonneg_left hpg_div hr
      calc (1 - l) * (κ * J v - r * (postGap J xa (excessGain t xa η v) v / t)) +
            l * (κ * J v - r * (postGap J xb (excessGain t xb η v) v / t))
          = κ * J v - r * ((1 - l) * (postGap J xa (excessGain t xa η v) v / t) +
              l * (postGap J xb (excessGain t xb η v) v / t)) := by ring
        _ ≤ κ * J v - r * (postGap J x (excessGain t x η v) v / t) := sub_le_sub_left hrpg _
    have hmul := mul_le_mul_of_nonneg_left hinner (hw j)
    linarith
  have hsum :
      (1 - l) * (∑ j : Fin 21, w j * (κ * J (meshPoint j.val) -
          r * (postGap J xa (excessGain t xa η (meshPoint j.val)) (meshPoint j.val) / t))) +
        l * (∑ j : Fin 21, w j * (κ * J (meshPoint j.val) -
          r * (postGap J xb (excessGain t xb η (meshPoint j.val)) (meshPoint j.val) / t))) ≤
        ∑ j : Fin 21, w j * (κ * J (meshPoint j.val) -
          r * (postGap J x (excessGain t x η (meshPoint j.val)) (meshPoint j.val) / t)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _ => hterm j)
  have hba := hbound xa hxaS hxaI
  have hbb := hbound xb hxbS hxbI
  have hcomb_bd := add_le_add (mul_le_mul_of_nonneg_left hba (sub_nonneg.mpr hl1))
    (mul_le_mul_of_nonneg_left hbb hl0)
  have hlhs : c₀ + c₁ * (x / (1 - t)) =
      (1 - l) * (c₀ + c₁ * (xa / (1 - t))) + l * (c₀ + c₁ * (xb / (1 - t))) := by
    linear_combination c₁ * hzcomb
  have _ := ha0
  have _ := ha_half
  rw [htL, htD]
  linarith

lemma one_sub_exp_neg_concave {q₀ q₁ ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    (1 - ξ) * (1 - Real.exp (-q₀)) + ξ * (1 - Real.exp (-q₁)) ≤
      1 - Real.exp (-((1 - ξ) * q₀ + ξ * q₁)) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (-q₀)) (Set.mem_univ (-q₁))
    (sub_nonneg.mpr hξ1) hξ0 (by ring : 1 - ξ + ξ = 1)
  simp only [smul_eq_mul] at hconv
  have harg : (1 - ξ) * -q₀ + ξ * -q₁ = -((1 - ξ) * q₀ + ξ * q₁) := by ring
  rw [harg] at hconv
  linarith

lemma bernstein_line_bound {Aa Bap Bam Ab Bbp Bbm la ua lb ub ξ s : ℝ}
    (hBap : 0 ≤ Bap) (hBam : 0 ≤ Bam) (hBbp : 0 ≤ Bbp) (hBbm : 0 ≤ Bbm)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hs_lo : (1 - ξ) * la + ξ * lb ≤ s)
    (hs_hi : s ≤ (1 - ξ) * ua + ξ * ub) :
    (1 - ξ) ^ 2 * (Aa + Bap * la - Bam * ua) +
      ξ * (1 - ξ) * ((Aa + Ab) + Bap * lb - Bam * ub + Bbp * la - Bbm * ua) +
      ξ ^ 2 * (Ab + Bbp * lb - Bbm * ub) ≤
      (1 - ξ) * (Aa + (Bap - Bam) * s) + ξ * (Ab + (Bbp - Bbm) * s) := by
  have h1 := mul_le_mul_of_nonneg_left hs_lo
    (show 0 ≤ (1 - ξ) * Bap + ξ * Bbp by nlinarith)
  have h2 := mul_le_mul_of_nonneg_left hs_hi
    (show 0 ≤ (1 - ξ) * Bam + ξ * Bbm by nlinarith)
  linarith

lemma two_supports_nonneg {a b c d l : ℝ}
    (ha : a < 0) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : d < 0) (hbc : a * d ≤ b * c)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    0 ≤ (1 - l) * a + l * b ∨ 0 ≤ (1 - l) * c + l * d := by
  by_contra h
  push_neg at h
  rcases h with ⟨h1, h2⟩
  have hlt1 : l * b < (1 - l) * (-a) := by linarith
  have hlt2 : (1 - l) * c < l * (-d) := by linarith
  have hprod := mul_lt_mul'' hlt1 hlt2 (mul_nonneg hl0 hb) (mul_nonneg (sub_nonneg.mpr hl1) hc)
  have hll : 0 ≤ l * (1 - l) := mul_nonneg hl0 (sub_nonneg.mpr hl1)
  have _ := ha
  have _ := hd
  have hle : l * (1 - l) * (a * d) ≤ l * (1 - l) * (b * c) :=
    mul_le_mul_of_nonneg_left hbc hll
  have hlt' : l * (1 - l) * (b * c) < l * (1 - l) * (a * d) := by
    calc l * (1 - l) * (b * c) = l * b * ((1 - l) * c) := by ring
      _ < (1 - l) * -a * (l * -d) := hprod
      _ = l * (1 - l) * (a * d) := by ring
  exact not_lt_of_ge hle hlt'

end UL.Proof_clm_e3
