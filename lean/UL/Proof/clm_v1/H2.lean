import UL.Stmt.clm_v1

set_option autoImplicit false

namespace UL.Proof_clm_v1

noncomputable def segLine (f : ℕ → ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  f k + (UL.meshN : ℝ) * (f (k + 1) - f k) * (r - UL.meshPoint k)

lemma segLine_convexOn (f : ℕ → ℝ) (k : ℕ) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (segLine f k) := by
  refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => ?_⟩
  simp only [segLine, smul_eq_mul]
  have hdiff : a * x + b * y - UL.meshPoint k =
      a * (x - UL.meshPoint k) + b * (y - UL.meshPoint k) := by
    calc a * x + b * y - UL.meshPoint k
        = a * x + b * y - (a + b) * UL.meshPoint k := by rw [hab, one_mul]
      _ = a * (x - UL.meshPoint k) + b * (y - UL.meshPoint k) := by ring
  calc f k + (UL.meshN : ℝ) * (f (k + 1) - f k) * (a * x + b * y - UL.meshPoint k)
      = (a + b) * f k + (UL.meshN : ℝ) * (f (k + 1) - f k) *
          (a * (x - UL.meshPoint k) + b * (y - UL.meshPoint k)) := by rw [hab, one_mul, hdiff]
    _ = a * (f k + (UL.meshN : ℝ) * (f (k + 1) - f k) * (x - UL.meshPoint k)) +
          b * (f k + (UL.meshN : ℝ) * (f (k + 1) - f k) * (y - UL.meshPoint k)) := by ring
    _ ≤ _ := le_rfl

lemma convexOn_finset_sup' {ι : Type*} {t : Finset ι} (ht : t.Nonempty) {s : Set ℝ}
    (hs : Convex ℝ s) {g : ι → ℝ → ℝ} (hg : ∀ i ∈ t, ConvexOn ℝ s (g i)) :
    ConvexOn ℝ s (fun x => t.sup' ht (fun i => g i x)) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab => ?_⟩
  refine Finset.sup'_le ht _ fun i hi => ?_
  have h1 := (hg i hi).2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1 ⊢
  have hx' : g i x ≤ t.sup' ht (fun j => g j x) := Finset.le_sup' (fun j => g j x) hi
  have hy' : g i y ≤ t.sup' ht (fun j => g j y) := Finset.le_sup' (fun j => g j y) hi
  nlinarith

lemma segLine_diff (f : ℕ → ℝ) (k : ℕ) (r : ℝ) :
    segLine f (k + 1) r - segLine f k r =
      (UL.meshN : ℝ) * ((f (k + 2) - f (k + 1)) - (f (k + 1) - f k)) *
        (r - UL.meshPoint (k + 1)) := by
  simp only [segLine, UL.meshPoint, UL.meshN]
  push_cast
  ring

lemma meshInterp_eq_segLine (f : ℕ → ℝ) {m : ℕ} (hm : m < UL.meshN) {r : ℝ}
    (hr1 : UL.meshPoint m ≤ r) (hr2 : r ≤ UL.meshPoint (m + 1)) :
    UL.meshInterp f r = segLine f m r := by
  have hN : (UL.meshN : ℝ) = 20 := by norm_num [UL.meshN]
  have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (UL.meshN + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hk ⊢
    omega
  have hzero : ∀ k ∈ Finset.range (UL.meshN + 1), k ∉ ({m, m + 1} : Finset ℕ) →
      f k * max 0 (1 - |((UL.meshN : ℝ) * r - (k : ℝ))|) = 0 := by
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hle : k + 1 ≤ m ∨ m + 2 ≤ k := by omega
    have h1 : 1 ≤ |((UL.meshN : ℝ) * r - (k : ℝ))| := by
      rcases hle with hkm | hmk
      · have hkm' : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm
        have hmr : (m : ℝ) ≤ (UL.meshN : ℝ) * r := by
          have := hr1
          simp only [UL.meshPoint] at this
          rw [div_le_iff₀ (by linarith)] at this
          linarith
        have : 1 ≤ (UL.meshN : ℝ) * r - (k : ℝ) := by linarith
        exact this.trans (le_abs_self _)
      · have hmk' : (m : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hmk
        have hrm : (UL.meshN : ℝ) * r ≤ (m : ℝ) + 1 := by
          have := hr2
          simp only [UL.meshPoint] at this
          rw [le_div_iff₀ (by linarith)] at this
          push_cast at this
          linarith
        have : 1 ≤ -((UL.meshN : ℝ) * r - (k : ℝ)) := by linarith
        exact this.trans (neg_le_abs _)
    have hmax : max (0 : ℝ) (1 - |((UL.meshN : ℝ) * r - (k : ℝ))|) = 0 := max_eq_left (by linarith)
    rw [hmax, mul_zero]
  rw [UL.meshInterp, ← Finset.sum_subset hsub hzero, Finset.sum_pair (by omega)]
  have hlo : (m : ℝ) ≤ (UL.meshN : ℝ) * r := by
    have := hr1
    simp only [UL.meshPoint] at this
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  have hhi : (UL.meshN : ℝ) * r ≤ (m : ℝ) + 1 := by
    have := hr2
    simp only [UL.meshPoint] at this
    rw [le_div_iff₀ (by linarith)] at this
    push_cast at this
    linarith
  have habs1 : |((UL.meshN : ℝ) * r - (m : ℝ))| = (UL.meshN : ℝ) * r - (m : ℝ) :=
    abs_of_nonneg (by linarith)
  have habs2 : |((UL.meshN : ℝ) * r - ((m + 1 : ℕ) : ℝ))| = (m : ℝ) + 1 - (UL.meshN : ℝ) * r := by
    rw [abs_of_nonpos (by push_cast; linarith)]
    push_cast
    ring
  rw [habs1, habs2]
  have hm1 : max (0 : ℝ) (1 - ((UL.meshN : ℝ) * r - (m : ℝ))) = 1 - ((UL.meshN : ℝ) * r - (m : ℝ)) :=
    max_eq_right (by linarith)
  have hm2 : max (0 : ℝ) (1 - ((m : ℝ) + 1 - (UL.meshN : ℝ) * r)) = (UL.meshN : ℝ) * r - (m : ℝ) := by
    rw [show 1 - ((m : ℝ) + 1 - (UL.meshN : ℝ) * r) = (UL.meshN : ℝ) * r - (m : ℝ) by ring]
    exact max_eq_right (by linarith)
  rw [hm1, hm2]
  simp only [segLine, UL.meshPoint, UL.meshN]
  push_cast
  ring

lemma meshInterp_cover (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ m : ℕ, m < UL.meshN ∧ UL.meshPoint m ≤ r ∧ r ≤ UL.meshPoint (m + 1) := by
  have hN : (UL.meshN : ℝ) = 20 := by norm_num [UL.meshN]
  by_cases hr_top : r = 1
  · subst hr_top
    refine ⟨19, by norm_num [UL.meshN], ?_, ?_⟩ <;> norm_num [UL.meshPoint, UL.meshN]
  · have hrlt : r < 1 := lt_of_le_of_ne hr1 hr_top
    let m : ℕ := Nat.floor ((UL.meshN : ℝ) * r)
    have hm_lt : m < UL.meshN := by
      rw [Nat.floor_lt (by positivity), hN]
      linarith
    refine ⟨m, hm_lt, ?_, ?_⟩
    · simp only [UL.meshPoint]
      rw [div_le_iff₀ (by linarith)]
      have hfl : (m : ℝ) ≤ (UL.meshN : ℝ) * r := Nat.floor_le (by positivity)
      linarith
    · simp only [UL.meshPoint]
      rw [le_div_iff₀ (by linarith)]
      have hfl : (UL.meshN : ℝ) * r < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      push_cast
      linarith

lemma meshInterp_eq_sup'_of_convex (f : ℕ → ℝ)
    (hconv : ∀ k < UL.meshN - 1, f (k + 1) - f k ≤ f (k + 2) - f (k + 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    UL.meshInterp f r = Finset.univ.sup'
      (⟨⟨0, by decide⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin UL.meshN)).Nonempty)
      (fun k : Fin UL.meshN => segLine f k.1 r) := by
  haveI : NeZero UL.meshN := ⟨by decide⟩
  rcases meshInterp_cover r hr0 hr1 with ⟨m_nat, hm_lt, hm1, hm2⟩
  let m : Fin UL.meshN := ⟨m_nat, hm_lt⟩
  rw [meshInterp_eq_segLine f m.2 hm1 hm2]
  symm
  refine le_antisymm ?_ (Finset.le_sup' (fun k : Fin UL.meshN => segLine f k.1 r) (Finset.mem_univ m))
  refine Finset.sup'_le _ _ fun j _ => ?_
  have hstep_up : ∀ b a : ℕ, a ≤ b → b ≤ m.1 → segLine f a r ≤ segLine f b r := by
    intro b
    induction b with
    | zero =>
      intro a hab _
      have ha0 : a = 0 := by omega
      subst ha0
      exact le_rfl
    | succ b ih =>
      intro a hab hbm
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have ih' := ih a (by omega) (by omega)
        have hdiff : 0 ≤ segLine f (b + 1) r - segLine f b r := by
          rw [segLine_diff]
          have hc : 0 ≤ (f (b + 2) - f (b + 1)) - (f (b + 1) - f b) :=
            sub_nonneg.mpr (hconv b (by have := m.2; omega))
          have hpt : UL.meshPoint (b + 1) ≤ r := by
            have hle : ((b + 1 : ℕ) : ℝ) ≤ (m.1 : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ m.1)
            have : UL.meshPoint (b + 1) ≤ UL.meshPoint m.1 := by
              simp only [UL.meshPoint]
              exact div_le_div_of_nonneg_right hle (by positivity)
            exact this.trans hm1
          exact mul_nonneg (mul_nonneg (by positivity) hc) (sub_nonneg.mpr hpt)
        linarith
  have hstep_dn : ∀ b a : ℕ, m.1 ≤ a → a ≤ b → b < UL.meshN → segLine f b r ≤ segLine f a r := by
    intro b
    induction b with
    | zero =>
      intro a hma hab _
      have ha0 : a = 0 := by omega
      subst ha0
      exact le_rfl
    | succ b ih =>
      intro a hma hab hbN
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have ih' := ih a hma (by omega) (by omega)
        have hdiff : segLine f (b + 1) r - segLine f b r ≤ 0 := by
          rw [segLine_diff]
          have hc : 0 ≤ (f (b + 2) - f (b + 1)) - (f (b + 1) - f b) := sub_nonneg.mpr (hconv b (by omega))
          have hpt : r ≤ UL.meshPoint (b + 1) := by
            have hle : ((m.1 + 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : m.1 + 1 ≤ b + 1)
            have : UL.meshPoint (m.1 + 1) ≤ UL.meshPoint (b + 1) := by
              simp only [UL.meshPoint]
              exact div_le_div_of_nonneg_right hle (by positivity)
            exact hm2.trans this
          have hnonpos : r - UL.meshPoint (b + 1) ≤ 0 := sub_nonpos.mpr hpt
          exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) hc) hnonpos
        linarith
  rcases le_total j.1 m.1 with hjm | hmj
  · exact hstep_up m.1 j.1 hjm le_rfl
  · exact hstep_dn j.1 m.1 le_rfl hmj j.2

lemma meshInterp_convexOn_of_convex (f : ℕ → ℝ)
    (hconv : ∀ k < UL.meshN - 1, f (k + 1) - f k ≤ f (k + 2) - f (k + 1)) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (UL.meshInterp f) := by
  have hne : (Finset.univ : Finset (Fin UL.meshN)).Nonempty :=
    ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
  have hsup : ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun r => Finset.univ.sup' hne (fun k : Fin UL.meshN => segLine f k.1 r)) :=
    convexOn_finset_sup' hne (convex_Icc 0 1) fun k _ => segLine_convexOn f k.1
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hc : a • x + b • y ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc 0 1) hx hy ha hb hab
  rw [meshInterp_eq_sup'_of_convex f hconv hc.1 hc.2,
    meshInterp_eq_sup'_of_convex f hconv hx.1 hx.2,
    meshInterp_eq_sup'_of_convex f hconv hy.1 hy.2]
  exact hsup.2 hx hy ha hb hab

lemma meshInterp_slopes_of_convex (f : ℕ → ℝ)
    (hs0 : ∀ k < UL.meshN, 0 ≤ f (k + 1) - f k)
    (hs1 : ∀ k < UL.meshN, (UL.meshN : ℝ) * (f (k + 1) - f k) ≤ 1)
    (hconv : ∀ k < UL.meshN - 1, f (k + 1) - f k ≤ f (k + 2) - f (k + 1))
    {v v' : ℝ} (hv0 : 0 ≤ v) (hvv' : v ≤ v') (hv'1 : v' ≤ 1) :
    0 ≤ UL.meshInterp f v' - UL.meshInterp f v ∧
      UL.meshInterp f v' - UL.meshInterp f v ≤ v' - v := by
  haveI : NeZero UL.meshN := ⟨by decide⟩
  have hv1 : v ≤ 1 := hvv'.trans hv'1
  have hv'0 : 0 ≤ v' := hv0.trans hvv'
  rw [meshInterp_eq_sup'_of_convex f hconv hv0 hv1, meshInterp_eq_sup'_of_convex f hconv hv'0 hv'1]
  constructor
  · rw [sub_nonneg]
    refine Finset.sup'_le _ _ fun k _ => ?_
    have hline : segLine f k.1 v ≤ segLine f k.1 v' := by
      simp only [segLine]
      have hk : 0 ≤ (UL.meshN : ℝ) * (f (k.1 + 1) - f k.1) := mul_nonneg (by positivity) (hs0 k.1 k.2)
      nlinarith
    exact hline.trans (Finset.le_sup' (fun j : Fin UL.meshN => segLine f j.1 v') (Finset.mem_univ k))
  · rw [sub_le_iff_le_add]
    refine Finset.sup'_le _ _ fun k _ => ?_
    have hline : segLine f k.1 v' ≤ (v' - v) + segLine f k.1 v := by
      simp only [segLine]
      have hk : (UL.meshN : ℝ) * (f (k.1 + 1) - f k.1) ≤ 1 := hs1 k.1 k.2
      nlinarith
    exact hline.trans
      (add_le_add le_rfl (Finset.le_sup' (fun j : Fin UL.meshN => segLine f j.1 v) (Finset.mem_univ k)))

lemma meshInterp_bounds_of_discrete (f : ℕ → ℝ) (a : ℝ) (ha0 : 0 ≤ a)
    (hlow : ∀ k ≤ UL.meshN, a * UL.meshPoint k ≤ f k)
    (hup : ∀ k ≤ UL.meshN, f k ≤ 1)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ a * v ∧ a * v ≤ UL.meshInterp f v ∧ UL.meshInterp f v ≤ 1 := by
  refine ⟨mul_nonneg ha0 hv0, ?_⟩
  rcases meshInterp_cover v hv0 hv1 with ⟨m, hm, hm1, hm2⟩
  rw [meshInterp_eq_segLine f hm hm1 hm2]
  have hN : (UL.meshN : ℝ) = 20 := by norm_num [UL.meshN]
  let θ : ℝ := (UL.meshN : ℝ) * (v - UL.meshPoint m)
  have hθ0 : 0 ≤ θ := mul_nonneg (by positivity) (sub_nonneg.mpr hm1)
  have hθ1 : θ ≤ 1 := by
    simp only [θ, UL.meshPoint]
    have hsub : v - (m : ℝ) / (UL.meshN : ℝ) ≤
        ((m + 1 : ℕ) : ℝ) / (UL.meshN : ℝ) - (m : ℝ) / (UL.meshN : ℝ) :=
      sub_le_sub_right hm2 _
    have hdiff : ((m + 1 : ℕ) : ℝ) / (UL.meshN : ℝ) - (m : ℝ) / (UL.meshN : ℝ) = 1 / (UL.meshN : ℝ) := by
      push_cast
      ring
    rw [hdiff] at hsub
    calc (UL.meshN : ℝ) * (v - (m : ℝ) / (UL.meshN : ℝ))
        ≤ (UL.meshN : ℝ) * (1 / (UL.meshN : ℝ)) := mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = 1 := by rw [hN]; norm_num
  have hseg : segLine f m v = (1 - θ) * f m + θ * f (m + 1) := by
    simp only [segLine, θ]
    ring
  have hv_combo : v = (1 - θ) * UL.meshPoint m + θ * UL.meshPoint (m + 1) := by
    simp only [θ, UL.meshPoint]
    push_cast
    rw [hN]
    ring
  rw [hseg]
  have hm_le : m ≤ UL.meshN := hm.le
  have hm1_le : m + 1 ≤ UL.meshN := hm
  constructor
  · calc a * v = (1 - θ) * (a * UL.meshPoint m) + θ * (a * UL.meshPoint (m + 1)) := by
          rw [hv_combo]
          ring
      _ ≤ (1 - θ) * f m + θ * f (m + 1) := add_le_add
        (mul_le_mul_of_nonneg_left (hlow m hm_le) (by linarith))
        (mul_le_mul_of_nonneg_left (hlow (m + 1) hm1_le) hθ0)
  · calc (1 - θ) * f m + θ * f (m + 1)
        ≤ (1 - θ) * 1 + θ * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (hup m hm_le) (by linarith))
          (mul_le_mul_of_nonneg_left (hup (m + 1) hm1_le) hθ0)
      _ = 1 := by ring

lemma qInterp_preserves_def52
    {F₀ F₁ : ℝ → ℝ} {a₀ a₁ θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ha₀ : 0 ≤ a₀ ∧ a₀ ≤ 1) (ha₁ : 0 ≤ a₁ ∧ a₁ ≤ 1)
    (hb₀ : ∀ v ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a₀ * v ∧ a₀ * v ≤ F₀ v ∧ F₀ v ≤ 1)
    (hb₁ : ∀ v ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a₁ * v ∧ a₁ * v ≤ F₁ v ∧ F₁ v ≤ 1)
    (hc₀ : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) F₀) (hc₁ : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) F₁)
    (hs₀ : ∀ ⦃v v' : ℝ⦄, 0 ≤ v → v ≤ v' → v' ≤ 1 → 0 ≤ F₀ v' - F₀ v ∧ F₀ v' - F₀ v ≤ v' - v)
    (hs₁ : ∀ ⦃v v' : ℝ⦄, 0 ≤ v → v ≤ v' → v' ≤ 1 → 0 ≤ F₁ v' - F₁ v ∧ F₁ v' - F₁ v ≤ v' - v) :
    let a := (1 - θ) * a₀ + θ * a₁
    let F := fun v => (1 - θ) * F₀ v + θ * F₁ v
    (0 ≤ a ∧ a ≤ 1) ∧
    (∀ v ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a * v ∧ a * v ≤ F v ∧ F v ≤ 1) ∧
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) F ∧
    (∀ ⦃v v' : ℝ⦄, 0 ≤ v → v ≤ v' → v' ≤ 1 → 0 ≤ F v' - F v ∧ F v' - F v ≤ v' - v) := by
  refine ⟨⟨by nlinarith, by nlinarith⟩, fun v hv => ?_, ?_, fun v v' hv0 hvv' hv'1 => ?_⟩
  · obtain ⟨h0a, h0b, h0c⟩ := hb₀ v hv
    obtain ⟨h1a, h1b, h1c⟩ := hb₁ v hv
    refine ⟨mul_nonneg (by nlinarith) hv.1, ?_, ?_⟩ <;> nlinarith
  · exact (hc₀.smul (by linarith)).add (hc₁.smul hθ0)
  · obtain ⟨s0a, s0b⟩ := hs₀ hv0 hvv' hv'1
    obtain ⟨s1a, s1b⟩ := hs₁ hv0 hvv' hv'1
    constructor <;> nlinarith

lemma exposureInterp_cases
    (hmono : StrictMono UL.exposureKnot)
    (h0 : UL.exposureKnot 0 = 0)
    (h11 : UL.exposureKnot 11 = UL.maxExposure)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) UL.maxExposure) :
    (q = 0 ∧ ∀ g : Fin 12 → ℝ, UL.exposureInterp g q = g 0) ∨
    (q = UL.maxExposure ∧ ∀ g : Fin 12 → ℝ, UL.exposureInterp g q = g 11) ∨
    (∃ j : Fin 11, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ∀ g : Fin 12 → ℝ, UL.exposureInterp g q = (1 - t) * g j.castSucc + t * g j.succ) := by
  by_cases hq0 : q ≤ UL.exposureKnot 0
  · left
    refine ⟨le_antisymm (hq0.trans_eq h0) hq.1, fun g => ?_⟩
    simp [UL.exposureInterp, hq0]
  · right
    by_cases hq11 : UL.exposureKnot 11 ≤ q
    · left
      refine ⟨le_antisymm hq.2 (h11.symm.trans_le hq11), fun g => ?_⟩
      simp [UL.exposureInterp, hq0, hq11]
    · right
      have hq0_lt : UL.exposureKnot 0 < q := lt_of_not_ge hq0
      have hq11_lt : q < UL.exposureKnot 11 := lt_of_not_ge hq11
      let S : Finset (Fin 12) := Finset.univ.filter (fun i : Fin 12 => UL.exposureKnot i ≤ q)
      have hS0 : (0 : Fin 12) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hq0_lt.le
      have hSne : S.Nonempty := ⟨0, hS0⟩
      let m : Fin 12 := S.max' hSne
      have hm_mem : m ∈ S := Finset.max'_mem S hSne
      have hm_le : UL.exposureKnot m ≤ q := (Finset.mem_filter.mp hm_mem).2
      have hm_ne11 : m ≠ 11 := by
        intro hm11
        rw [hm11] at hm_le
        linarith
      have hm_lt11 : m.val < 11 := by
        have := m.isLt
        omega
      let j : Fin 11 := ⟨m.val, hm_lt11⟩
      have hj_cast : j.castSucc = m := Fin.ext rfl
      have hj_le : UL.exposureKnot j.castSucc ≤ q := by simpa [hj_cast] using hm_le
      have hj_succ_not_mem : j.succ ∉ S := by
        intro hmem
        have hle : j.succ ≤ m := Finset.le_max' S j.succ hmem
        have hlt : m.val < j.succ.val := by simp [j]
        exact Nat.not_le_of_lt hlt hle
      have hj_lt : q < UL.exposureKnot j.succ := by
        have hmem := hj_succ_not_mem
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hmem
        exact hmem
      have hj_uniq : ∀ i : Fin 11,
          UL.exposureKnot i.castSucc ≤ q ∧ q < UL.exposureKnot i.succ → i = j := by
        intro i ⟨hi1, hi2⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hilt | hjlt
        · have hisucc : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hilt
          have hmono_le : UL.exposureKnot i.succ ≤ UL.exposureKnot j.castSucc :=
            hmono.monotone hisucc
          linarith
        · have hjsucc : j.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hjlt
          have hmono_le : UL.exposureKnot j.succ ≤ UL.exposureKnot i.castSucc :=
            hmono.monotone hjsucc
          linarith
      let t : ℝ := (q - UL.exposureKnot j.castSucc) / (UL.exposureKnot j.succ - UL.exposureKnot j.castSucc)
      have hknot_lt : UL.exposureKnot j.castSucc < UL.exposureKnot j.succ :=
        hmono Fin.castSucc_lt_succ
      have hden_pos : 0 < UL.exposureKnot j.succ - UL.exposureKnot j.castSucc := sub_pos.mpr hknot_lt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hj_le) hden_pos.le
      have ht1 : t ≤ 1 := (div_le_one hden_pos).mpr (sub_le_sub_right hj_lt.le _)
      refine ⟨j, t, ht0, ht1, fun g => ?_⟩
      simp only [UL.exposureInterp, hq0, ↓reduceIte, hq11]
      rw [Finset.sum_eq_single j]
      · simp only [hj_le, hj_lt, and_self, ↓reduceIte, t]
      · intro i _ hi_ne
        have hcond : ¬ (UL.exposureKnot i.castSucc ≤ q ∧ q < UL.exposureKnot i.succ) :=
          fun hc => hi_ne (hj_uniq i hc)
        simp [hcond]
      · intro hj_abs
        exact absurd (Finset.mem_univ j) hj_abs

end UL.Proof_clm_v1
