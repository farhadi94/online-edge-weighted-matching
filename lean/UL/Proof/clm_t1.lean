import UL.Stmt.clm_t1
set_option autoImplicit false

namespace UL

section Helpers

open MeasureTheory Set
open scoped ProbabilityTheory

private theorem convexOn_perspective_module
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} (hf : ConvexOn ℝ s f) :
    ConvexOn ℝ {p : ℝ × E | 0 < p.1 ∧ p.1⁻¹ • p.2 ∈ s}
      (fun p => p.1 * f (p.1⁻¹ • p.2)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨z₁, q₁⟩ ⟨hz₁, hq₁⟩ ⟨z₂, q₂⟩ ⟨hz₂, hq₂⟩ a b ha hb hab
    have hz : 0 < a * z₁ + b * z₂ := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_mul, zero_add] at hab ⊢
        rw [hab, one_mul]
        exact hz₂
      · positivity
    set z := a * z₁ + b * z₂
    set α := a * z₁ / z
    set β := b * z₂ / z
    have hα : 0 ≤ α := by positivity
    have hβ : 0 ≤ β := by positivity
    have hαβ : α + β = 1 := by
      simp only [α, β, ← add_div, z]
      exact div_self hz.ne'
    have hcomb : z⁻¹ • (a • q₁ + b • q₂) = α • (z₁⁻¹ • q₁) + β • (z₂⁻¹ • q₂) := by
      simp only [α, β, smul_add, smul_smul]
      congr 1
      · congr 1; field_simp [hz.ne', hz₁.ne']
      · congr 1; field_simp [hz.ne', hz₂.ne']
    rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, smul_eq_mul]
    refine ⟨hz, ?_⟩
    change z⁻¹ • (a • q₁ + b • q₂) ∈ s
    rw [hcomb]
    exact hf.1 hq₁ hq₂ hα hβ hαβ
  · rintro ⟨z₁, q₁⟩ ⟨hz₁, hq₁⟩ ⟨z₂, q₂⟩ ⟨hz₂, hq₂⟩ a b ha hb hab
    have hz : 0 < a * z₁ + b * z₂ := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_mul, zero_add] at hab ⊢
        rw [hab, one_mul]
        exact hz₂
      · positivity
    set z := a * z₁ + b * z₂
    set α := a * z₁ / z
    set β := b * z₂ / z
    have hα : 0 ≤ α := by positivity
    have hβ : 0 ≤ β := by positivity
    have hαβ : α + β = 1 := by
      simp only [α, β, ← add_div, z]
      exact div_self hz.ne'
    have hcomb : z⁻¹ • (a • q₁ + b • q₂) = α • (z₁⁻¹ • q₁) + β • (z₂⁻¹ • q₂) := by
      simp only [α, β, smul_add, smul_smul]
      congr 1
      · congr 1; field_simp [hz.ne', hz₁.ne']
      · congr 1; field_simp [hz.ne', hz₂.ne']
    have hineq := hf.2 hq₁ hq₂ hα hβ hαβ
    have hmul := mul_le_mul_of_nonneg_left hineq hz.le
    rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, smul_eq_mul]
    change z * f (z⁻¹ • (a • q₁ + b • q₂)) ≤ a * (z₁ * f (z₁⁻¹ • q₁)) + b * (z₂ * f (z₂⁻¹ • q₂))
    rw [hcomb]
    refine hmul.trans_eq ?_
    simp only [smul_eq_mul, α, β]
    field_simp [hz.ne']

private theorem convexOn_perspective_real
    {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f) :
    ConvexOn ℝ {p : ℝ × ℝ | 0 < p.1 ∧ p.2 / p.1 ∈ s}
      (fun p => p.1 * f (p.2 / p.1)) := by
  simpa only [smul_eq_mul, inv_mul_eq_div] using convexOn_perspective_module hf

private noncomputable def rightSlope (f : ℝ → ℝ) (q : ℝ) : ℝ :=
  sInf ((fun y => (f y - f q) / (y - q)) '' Ioc q 1)

private lemma rightSlope_affine_le
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    ∀ x ∈ Icc (0 : ℝ) 1, f q + rightSlope f q * (x - q) ≤ f x := by
  let S := (fun y => (f y - f q) / (y - q)) '' Ioc q 1
  have hSne : S.Nonempty := ⟨(f 1 - f q) / (1 - q), 1, ⟨hq.2, le_rfl⟩, rfl⟩
  have hSbdd : BddBelow S := by
    refine ⟨(f q - f 0) / (q - 0), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hf.slope_mono_adjacent (left_mem_Icc.2 zero_le_one) ⟨hq.1.le.trans hy.1.le, hy.2⟩
      hq.1 hy.1
  intro x hx
  rcases lt_trichotomy x q with hxq | rfl | hqx
  · have hle : (f q - f x) / (q - x) ≤ rightSlope f q := by
      refine le_csInf hSne ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hf.slope_mono_adjacent hx ⟨hq.1.le.trans hy.1.le, hy.2⟩ hxq hy.1
    have hmul := (div_le_iff₀ (sub_pos.2 hxq)).1 hle
    linarith
  · simp
  · have hle : rightSlope f q ≤ (f x - f q) / (x - q) :=
      csInf_le hSbdd ⟨x, ⟨hqx, hx.2⟩, rfl⟩
    have hmul := (le_div_iff₀ (sub_pos.2 hqx)).1 hle
    linarith

private lemma convexOn_Icc_sup_rightSlope
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      f x - ε < f q + rightSlope f q * (x - q) := by
  let a : ℝ := x / 2
  let b : ℝ := (x + 1) / 2
  have ha0 : 0 < a := by simp only [a]; linarith [hx.1]
  have hax : a < x := by simp only [a]; linarith [hx.1]
  have hxb : x < b := by simp only [b]; linarith [hx.2]
  have hb1 : b < 1 := by simp only [b]; linarith [hx.2]
  have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨ha0.le, hax.le.trans hx.2.le⟩
  let M : ℝ := max |(f a - f 0) / (a - 0)| |(f 1 - f b) / (1 - b)| + 1
  have hM : 0 < M := by positivity
  have hcont : ContinuousAt f x := by
    have hci := hf.continuousOn_interior x (by simpa [interior_Icc] using hx)
    rw [continuousWithinAt_iff_continuousAt
      (isOpen_interior.mem_nhds (by simpa [interior_Icc] using hx))] at hci
    exact hci
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.1 hcont (ε / 2) (by positivity)
  let δ' : ℝ := min (min (x - a) (b - x)) (min δ (ε / (2 * M)))
  have hδ' : 0 < δ' :=
    lt_min (lt_min (sub_pos.2 hax) (sub_pos.2 hxb)) (lt_min hδ (by positivity))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - δ' < x by linarith)
  have hq_ab : (q : ℝ) ∈ Ioo a b := by
    constructor
    · have : δ' ≤ x - a := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    · exact hq2.trans hxb
  have hq_01 : (q : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans hq_ab.1, hq_ab.2.trans hb1⟩
  let S := (fun y => (f y - f q) / (y - q)) '' Ioc (q : ℝ) 1
  have hSne : S.Nonempty := ⟨(f 1 - f q) / (1 - q), 1, ⟨hq_01.2, le_rfl⟩, rfl⟩
  have hSbdd : BddBelow S := by
    refine ⟨(f q - f 0) / (q - 0), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hf.slope_mono_adjacent (left_mem_Icc.2 zero_le_one) ⟨hq_01.1.le.trans hy.1.le, hy.2⟩
      hq_01.1 hy.1
  have hm_ge : (f a - f 0) / (a - 0) ≤ rightSlope f q := by
    have h1 : (f a - f 0) / (a - 0) ≤ (f q - f a) / (q - a) :=
      hf.slope_mono_adjacent (left_mem_Icc.2 zero_le_one) ⟨hq_01.1.le, hq_01.2.le⟩ ha0 hq_ab.1
    refine le_csInf hSne ?_
    rintro _ ⟨y, hy, rfl⟩
    exact h1.trans (hf.slope_mono_adjacent ha_mem ⟨hq_01.1.le.trans hy.1.le, hy.2⟩ hq_ab.1 hy.1)
  have hm_le : rightSlope f q ≤ (f 1 - f b) / (1 - b) := by
    have h1 : (f b - f q) / (b - q) ≤ (f 1 - f b) / (1 - b) :=
      hf.slope_mono_adjacent ⟨hq_01.1.le, hq_01.2.le⟩ (right_mem_Icc.2 zero_le_one) hq_ab.2 hb1
    exact (csInf_le hSbdd ⟨b, ⟨hq_ab.2, hb1.le⟩, rfl⟩).trans h1
  have hm_abs : |rightSlope f q| ≤ M := by
    rw [abs_le]
    have ha_le : -M ≤ (f a - f 0) / (a - 0) := by
      have := neg_abs_le ((f a - f 0) / (a - 0))
      have := le_max_left |(f a - f 0) / (a - 0)| |(f 1 - f b) / (1 - b)|
      linarith
    have hb_le : (f 1 - f b) / (1 - b) ≤ M := by
      have := le_abs_self ((f 1 - f b) / (1 - b))
      have := le_max_right |(f a - f 0) / (a - 0)| |(f 1 - f b) / (1 - b)|
      linarith
    exact ⟨ha_le.trans hm_ge, hm_le.trans hb_le⟩
  refine ⟨q, hq_01, ?_⟩
  have hdist : dist (q : ℝ) x < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.2 hq2)]
    have : δ' ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hfdist : |f q - f x| < ε / 2 := by
    simpa [Real.dist_eq] using hδ_ball hdist
  have hxdiff : |x - q| < ε / (2 * M) := by
    rw [abs_of_pos (sub_pos.2 hq2)]
    have : δ' ≤ ε / (2 * M) := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hmul_abs : |rightSlope f q * (x - q)| < ε / 2 := by
    rw [abs_mul]
    calc |rightSlope f q| * |x - q|
        ≤ M * |x - q| := mul_le_mul_of_nonneg_right hm_abs (abs_nonneg _)
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hxdiff hM
      _ = ε / 2 := by field_simp [hM.ne']
  have h1 : f x - ε / 2 < f q := by linarith [(abs_lt.1 hfdist).1]
  have h2 : -(ε / 2) < rightSlope f q * (x - q) := (abs_lt.1 hmul_abs).1
  linarith

private lemma convexOn_Icc_bounded {f : ℝ → ℝ} (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f) :
    ∃ a b : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, a ≤ f x ∧ f x ≤ b := by
  have hm := rightSlope_affine_le hf (q := 1 / 2) (by norm_num)
  let m := rightSlope f (1 / 2)
  refine ⟨f (1 / 2) - |m| - 1, max (f 0) (f 1), fun x hx => ⟨?_, ?_⟩⟩
  · have h1 := hm x hx
    have habs : |m * (x - 1 / 2)| ≤ |m| := by
      rw [abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg m) ?_
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    have h2 : -|m| ≤ m * (x - 1 / 2) := (abs_le.1 habs).1
    linarith
  · have hx0 : 0 ≤ 1 - x := by linarith [hx.2]
    have hx1 : 0 ≤ x := hx.1
    have hcomb := hf.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) hx0 hx1 (by ring)
    have hx_eq : (1 - x) • (0 : ℝ) + x • (1 : ℝ) = x := by simp
    rw [hx_eq, smul_eq_mul, smul_eq_mul] at hcomb
    have hmax : (1 - x) * f 0 + x * f 1 ≤ max (f 0) (f 1) := by
      have : (1 - x) * f 0 + x * f 1 ≤ (1 - x) * max (f 0) (f 1) + x * max (f 0) (f 1) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hx0)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hx1)
      linarith
    exact hcomb.trans hmax

private lemma convexOn_Icc_integrable_comp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX_Icc : ∀ᵐ ω ∂μ, X ω ∈ Icc (0 : ℝ) 1) :
    Integrable (fun ω => f (X ω)) μ := by
  classical
  have hcont : ContinuousOn f (Ioo 0 1) := by
    simpa [interior_Icc] using hf.continuousOn_interior
  let g : ℝ → ℝ :=
    (Ioo (0 : ℝ) 1).piecewise f 0 + ({(0 : ℝ)} : Set ℝ).indicator (fun _ => f 0) +
      ({(1 : ℝ)} : Set ℝ).indicator (fun _ => f 1)
  have hg_meas : Measurable g := by
    refine ((hcont.measurable_piecewise continuous_zero.continuousOn measurableSet_Ioo).add
      (measurable_const.indicator (measurableSet_singleton 0))).add
      (measurable_const.indicator (measurableSet_singleton 1))
  have hg_eq : ∀ᵐ ω ∂μ, f (X ω) = g (X ω) := by
    filter_upwards [hX_Icc] with ω hω
    rcases eq_or_lt_of_le hω.1 with h0 | h0
    · simp [g, ← h0]
    · rcases eq_or_lt_of_le hω.2 with h1 | h1
      · simp [g, h1]
      · have hmem : X ω ∈ Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
        simp [g, hmem, h0.ne', h1.ne]
  obtain ⟨a, b, hab⟩ := convexOn_Icc_bounded hf
  refine Integrable.of_mem_Icc a b ((hg_meas.comp hX_meas).aemeasurable.congr (hg_eq.mono fun _ h => h.symm)) ?_
  filter_upwards [hX_Icc] with ω hω
  exact hab (X ω) hω

private theorem expect_convex_condProb_le_of_le_Icc
    {Ω : Type*} {m m' m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hm : m ≤ m') (hm' : m' ≤ m₀)
    {A : Set Ω} (hA : MeasurableSet[m₀] A)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f) :
    ∫ ω, f (μ[A.indicator (fun _ => (1 : ℝ)) | m] ω) ∂μ ≤
      ∫ ω, f (μ[A.indicator (fun _ => (1 : ℝ)) | m'] ω) ∂μ := by
  set ind : Ω → ℝ := A.indicator (fun _ => (1 : ℝ))
  set X : Ω → ℝ := μ[ind | m]
  set X' : Ω → ℝ := μ[ind | m']
  have hm0 : m ≤ m₀ := hm.trans hm'
  have hind_int : Integrable ind μ := (integrable_const (1 : ℝ)).indicator hA
  have h1 : ind ≤ᵐ[μ] fun _ => (1 : ℝ) := ae_of_all _ fun ω => by
    dsimp [ind, Set.indicator]
    split_ifs <;> norm_num
  have hX'_Icc : ∀ᵐ ω ∂μ, X' ω ∈ Icc (0 : ℝ) 1 := by
    have h0 : 0 ≤ᵐ[μ] X' := condExp_nonneg (ae_of_all _ fun ω => by
      dsimp [ind, Set.indicator]; split_ifs <;> norm_num)
    have hle := condExp_mono (m := m') hind_int (integrable_const (1 : ℝ)) h1
    filter_upwards [h0, hle] with ω ha hb
    refine ⟨ha, ?_⟩
    simpa [condExp_const hm'] using hb
  have hX_Icc : ∀ᵐ ω ∂μ, X ω ∈ Icc (0 : ℝ) 1 := by
    have h0 : 0 ≤ᵐ[μ] X := condExp_nonneg (ae_of_all _ fun ω => by
      dsimp [ind, Set.indicator]; split_ifs <;> norm_num)
    have hle := condExp_mono (m := m) hind_int (integrable_const (1 : ℝ)) h1
    filter_upwards [h0, hle] with ω ha hb
    refine ⟨ha, ?_⟩
    simpa [condExp_const hm0] using hb
  have hX'_meas : Measurable X' :=
    (stronglyMeasurable_condExp (m := m') (μ := μ) (f := ind)).measurable.mono hm' le_rfl
  have hX_meas : Measurable X :=
    (stronglyMeasurable_condExp (m := m) (μ := μ) (f := ind)).measurable.mono hm0 le_rfl
  have hX'_int : Integrable (f ∘ X') μ :=
    convexOn_Icc_integrable_comp hf hX'_meas hX'_Icc
  have hX_int : Integrable (fun ω => f (X ω)) μ :=
    convexOn_Icc_integrable_comp hf hX_meas hX_Icc
  have htower : X =ᵐ[μ] μ[X' | m] := (condExp_condExp_of_le hm hm').symm
  have hq_ae : ∀ q : ℚ, ∀ hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1,
      ∀ᵐ ω ∂μ, f q + rightSlope f q * (X ω - q) ≤ μ[f ∘ X' | m] ω := by
    intro q hq
    have hL_le : (fun ω => f q + rightSlope f q * (X' ω - q)) ≤ᵐ[μ] (f ∘ X') := by
      filter_upwards [hX'_Icc] with ω hω
      exact rightSlope_affine_le hf hq (X' ω) hω
    have hL_int : Integrable (fun ω => f q + rightSlope f q * (X' ω - q)) μ :=
      (integrable_const _).add ((integrable_condExp.sub (integrable_const _)).const_mul _)
    have hmono := condExp_mono (m := m) hL_int hX'_int hL_le
    have hce_sub : μ[fun ω => X' ω - (q : ℝ) | m] =ᵐ[μ] fun ω => μ[X' | m] ω - q := by
      have hs := condExp_sub (integrable_condExp (μ := μ) (m := m') (f := ind))
        (integrable_const (q : ℝ)) m
      filter_upwards [hs] with ω hω
      simpa [condExp_const hm0] using hω
    have hce_mul : μ[fun ω => rightSlope f q * (X' ω - (q : ℝ)) | m] =ᵐ[μ]
        fun ω => rightSlope f q * (μ[X' | m] ω - q) := by
      have hs := condExp_smul (μ := μ) (m₀ := m₀) (rightSlope f q) (fun ω => X' ω - (q : ℝ)) m
      filter_upwards [hs, hce_sub] with ω hω₁ hω₂
      simpa [smul_eq_mul, hω₂] using hω₁
    have hce_add : μ[fun ω => f q + rightSlope f q * (X' ω - (q : ℝ)) | m] =ᵐ[μ]
        fun ω => f q + rightSlope f q * (μ[X' | m] ω - q) := by
      have hs := condExp_add (μ := μ) (m₀ := m₀) (integrable_const (f (q : ℝ)))
        (((integrable_condExp (μ := μ) (m := m') (f := ind)).sub
          (integrable_const (q : ℝ))).const_mul (rightSlope f q)) m
      filter_upwards [hs, hce_mul] with ω hω₁ hω₂
      change μ[fun ω => f (q : ℝ) + rightSlope f q * (X' ω - q) | m] ω =
        μ[fun _ => f (q : ℝ) | m] ω + μ[fun ω => rightSlope f q * (X' ω - q) | m] ω at hω₁
      rw [hω₁, condExp_const hm0, hω₂]
    filter_upwards [hmono, hce_add, htower] with ω hmω haω htω
    have : f q + rightSlope f q * (μ[X' | m] ω - q) ≤ μ[f ∘ X' | m] ω := by
      simpa [haω] using hmω
    simpa [htω] using this
  have hall_q : ∀ᵐ ω ∂μ, ∀ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 →
      f q + rightSlope f q * (X ω - q) ≤ μ[f ∘ X' | m] ω := by
    rw [ae_all_iff]
    intro q
    by_cases hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1
    · filter_upwards [hq_ae q hq] with ω hω _ using hω
    · exact ae_of_all _ fun ω hq' => (hq hq').elim
  have hmid_ae : ∀ᵐ ω ∂μ, X ω ∈ Ioo (0 : ℝ) 1 → f (X ω) ≤ μ[f ∘ X' | m] ω := by
    filter_upwards [hall_q] with ω hω hx
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨q, hq, hlt⟩ := convexOn_Icc_sup_rightSlope hf hx hε
    have := hω q hq
    linarith
  let S0 : Set Ω := {ω | X ω = 0}
  let S1 : Set Ω := {ω | X ω = 1}
  let Smid : Set Ω := {ω | X ω ∈ Ioo (0 : ℝ) 1}
  have hX_meas_m : Measurable[m] X := stronglyMeasurable_condExp.measurable
  have hS0_m : MeasurableSet[m] S0 := hX_meas_m (measurableSet_singleton 0)
  have hS1_m : MeasurableSet[m] S1 := hX_meas_m (measurableSet_singleton 1)
  have hSmid_m : MeasurableSet[m] Smid := hX_meas_m measurableSet_Ioo
  have hS0_0 : MeasurableSet S0 := hm0 _ hS0_m
  have hS1_0 : MeasurableSet S1 := hm0 _ hS1_m
  have hSmid_0 : MeasurableSet Smid := hm0 _ hSmid_m
  have hI0 : ∫ ω in S0, f (X ω) ∂μ = ∫ ω in S0, f (X' ω) ∂μ := by
    have hint0 : ∫ ω in S0, X' ω ∂μ = 0 := by
      calc ∫ ω in S0, X' ω ∂μ
          = ∫ ω in S0, μ[X' | m] ω ∂μ := (setIntegral_condExp hm0 integrable_condExp hS0_m).symm
        _ = ∫ ω in S0, X ω ∂μ := setIntegral_congr_ae hS0_0 (htower.symm.mono fun _ h _ => h)
        _ = ∫ ω in S0, (0 : ℝ) ∂μ := setIntegral_congr_ae hS0_0 (ae_of_all _ fun ω hω => hω)
        _ = 0 := integral_zero _ _
    have hX'_nn0 : 0 ≤ᵐ[μ.restrict S0] X' := ae_restrict_of_ae (hX'_Icc.mono fun _ h => h.1)
    have hX'_zero : X' =ᵐ[μ.restrict S0] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hX'_nn0 integrable_condExp.integrableOn).1 hint0
    have hL : ∫ ω in S0, f (X ω) ∂μ = ∫ ω in S0, f 0 ∂μ :=
      setIntegral_congr_ae hS0_0 (ae_of_all _ fun ω (hω : X ω = 0) => by rw [hω])
    have hR : ∫ ω in S0, f (X' ω) ∂μ = ∫ ω in S0, f 0 ∂μ :=
      integral_congr_ae (hX'_zero.mono fun ω hω => by simp [hω])
    rw [hL, hR]
  have hI1 : ∫ ω in S1, f (X ω) ∂μ = ∫ ω in S1, f (X' ω) ∂μ := by
    have hint1 : ∫ ω in S1, (1 - X' ω) ∂μ = 0 := by
      have h1_int : IntegrableOn (fun _ : Ω => (1 : ℝ)) S1 μ := (integrable_const (1 : ℝ)).integrableOn
      have hX'_on : IntegrableOn X' S1 μ := integrable_condExp.integrableOn
      have hX_on : IntegrableOn X S1 μ := integrable_condExp.integrableOn
      have heq_X : ∫ ω in S1, X' ω ∂μ = ∫ ω in S1, X ω ∂μ := by
        calc ∫ ω in S1, X' ω ∂μ
            = ∫ ω in S1, μ[X' | m] ω ∂μ := (setIntegral_condExp hm0 integrable_condExp hS1_m).symm
          _ = ∫ ω in S1, X ω ∂μ := setIntegral_congr_ae hS1_0 (htower.symm.mono fun _ h _ => h)
      rw [integral_sub h1_int hX'_on, heq_X, ← integral_sub h1_int hX_on]
      calc ∫ ω in S1, (1 - X ω) ∂μ
          = ∫ ω in S1, (0 : ℝ) ∂μ := setIntegral_congr_ae hS1_0 (ae_of_all _ fun ω (hω : X ω = 1) => by simp [hω])
        _ = 0 := integral_zero _ _
    have hX'_nn1 : 0 ≤ᵐ[μ.restrict S1] (fun ω => 1 - X' ω) :=
      ae_restrict_of_ae (hX'_Icc.mono fun _ h => sub_nonneg.2 h.2)
    have hX'_one : (fun ω => 1 - X' ω) =ᵐ[μ.restrict S1] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hX'_nn1
        ((integrable_const (1 : ℝ)).sub integrable_condExp).integrableOn).1 hint1
    have hL : ∫ ω in S1, f (X ω) ∂μ = ∫ ω in S1, f 1 ∂μ :=
      setIntegral_congr_ae hS1_0 (ae_of_all _ fun ω (hω : X ω = 1) => by rw [hω])
    have hR : ∫ ω in S1, f (X' ω) ∂μ = ∫ ω in S1, f 1 ∂μ :=
      integral_congr_ae (hX'_one.mono fun ω hω => by
        dsimp only at hω ⊢
        simp only [Pi.zero_apply] at hω
        have : X' ω = 1 := by linarith
        rw [this])
    rw [hL, hR]
  have hImid : ∫ ω in Smid, f (X ω) ∂μ ≤ ∫ ω in Smid, f (X' ω) ∂μ := by
    calc ∫ ω in Smid, f (X ω) ∂μ
        ≤ ∫ ω in Smid, μ[f ∘ X' | m] ω ∂μ :=
          integral_mono_ae hX_int.integrableOn integrable_condExp.integrableOn
            ((ae_restrict_iff' hSmid_0).2 hmid_ae)
      _ = ∫ ω in Smid, f (X' ω) ∂μ := setIntegral_condExp hm0 hX'_int hSmid_m
  have hdisj01 : Disjoint S0 S1 := Set.disjoint_left.2 fun ω h0 h1 => by
    simp only [S0, S1, mem_setOf_eq] at h0 h1; linarith
  have hdisj01m : Disjoint (S0 ∪ S1) Smid := Set.disjoint_left.2 fun ω h01 hm => by
    simp only [S0, S1, Smid, mem_union, mem_setOf_eq, mem_Ioo] at h01 hm
    rcases h01 with h0 | h1 <;> linarith
  have hU_ae : (S0 ∪ S1 ∪ Smid : Set Ω) =ᵐ[μ] Set.univ := by
    rw [ae_eq_univ]
    filter_upwards [hX_Icc] with ω ⟨h0, h1⟩
    rcases eq_or_lt_of_le h0 with h0' | h0'
    · left; left; exact h0'.symm
    · rcases eq_or_lt_of_le h1 with h1' | h1'
      · left; right; exact h1'
      · right; exact ⟨h0', h1'⟩
  have hsum_L : ∫ ω, f (X ω) ∂μ =
      (∫ ω in S0, f (X ω) ∂μ + ∫ ω in S1, f (X ω) ∂μ) + ∫ ω in Smid, f (X ω) ∂μ := by
    rw [← setIntegral_union hdisj01 hS1_0 hX_int.integrableOn hX_int.integrableOn]
    rw [← setIntegral_union hdisj01m hSmid_0 hX_int.integrableOn hX_int.integrableOn]
    rw [setIntegral_congr_set hU_ae, setIntegral_univ]
  have hX'_int' : Integrable (fun ω => f (X' ω)) μ := hX'_int
  have hsum_R : ∫ ω, f (X' ω) ∂μ =
      (∫ ω in S0, f (X' ω) ∂μ + ∫ ω in S1, f (X' ω) ∂μ) + ∫ ω in Smid, f (X' ω) ∂μ := by
    rw [← setIntegral_union hdisj01 hS1_0 hX'_int'.integrableOn hX'_int'.integrableOn]
    rw [← setIntegral_union hdisj01m hSmid_0 hX'_int'.integrableOn hX'_int'.integrableOn]
    rw [setIntegral_congr_set hU_ae, setIntegral_univ]
  rw [hsum_L, hsum_R, hI0, hI1]
  linarith

end Helpers

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_t1 : S_clm_t1 := by
  intro I f hf
  refine ⟨convexOn_perspective_real hf, ?_⟩
  intro hI Ω mΩ P _ A hA G G' hGG' hG'
  exact expect_convex_condProb_le_of_le_Icc hGG' hG' hA
    (hf.subset hI (convex_Icc 0 1))

end UL
