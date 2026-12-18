import UL.Proof.clm_v5.SoundSpec
import UL.Proof.clm_e3.Convex
import UL.Stmt.clm_c_grid_compression
set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-!
# Concavity and lower bound of the score term `Y_{ijr}` in the predecessor mass

At a mesh point `v = v_m`, the score term
`Y(x) = Z_η(1 - v) + tiltedOld(x) - s · P_1 G(v)` is concave in the endpoint predecessor mass
`x ∈ [0, 1 - t]` and bounded below by `-1`.

The proof reduces `Y` to `ClmCGridCompression.termY` (the same expression, written with the
breakpoint value of `Z_η` and explicit `if x = 0` / `if x = 1` conventions) and reuses the
argument of `UL/Proof/clm_c_grid_compression.lean` (whose lemmas are private there, so they are
reproduced below): the posterior is a sum of perspectives of the convex `G`, hence jointly
convex in `(x, z)`; `z - s · posterior` is nondecreasing in `z` (slopes of `G` are `≤ 1`, `s ≤ 1`);
and `z = Z_η(1 - v)` is concave in `x`.
-/

namespace UL.Proof_clm_v5

open UL

/-- The score term `Y_{ijr}` as a function of the endpoint predecessor mass `x`
(gain + tilted old cost − s · marked posterior new cost) at coverage `v`. -/
noncomputable def yFun (T : CostTable) (η c s t q q' : ℝ) (τ : Fin 4) (e : Fin 2) (v x : ℝ) : ℝ :=
  smoothedControl t x η (1 - v) + tiltedOld T c t x τ e q v -
    s * posteriorOp x t (smoothedControl t x η) 1 (T.eval τ e q') v

namespace SoundConcave

private noncomputable def perspP (G : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 = 0 then 0 else p.1 * G (p.2 / p.1)

private lemma perspP_convexOn {G : ℝ → ℝ} (hG : ConvexOn ℝ (Set.Icc 0 1) G) :
    ConvexOn ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1} (perspP G) := by
  refine ⟨?_, ?_⟩
  · intro p hp q hq a b ha hb _
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hp hq ⊢
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · intro p hp q hq a b ha hb _
    simp only [Set.mem_setOf_eq] at hp hq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, perspP]
    by_cases ha1 : a * p.1 = 0
    · by_cases hb1 : b * q.1 = 0
      · have hzero : a * p.1 + b * q.1 = 0 := by linarith
        rw [if_pos hzero]
        have hpa : a * (if p.1 = 0 then 0 else p.1 * G (p.2 / p.1)) = 0 := by
          rcases mul_eq_zero.mp ha1 with rfl | hp1 <;> simp [*]
        have hqb : b * (if q.1 = 0 then 0 else q.1 * G (q.2 / q.1)) = 0 := by
          rcases mul_eq_zero.mp hb1 with rfl | hq1 <;> simp [*]
        linarith
      · have hq1_pos : 0 < q.1 := lt_of_le_of_ne hq.1 (fun h => hb1 (by simp [← h]))
        have hb_pos : 0 < b := lt_of_le_of_ne hb (fun h => hb1 (by simp [← h]))
        have hpa : a * (if p.1 = 0 then 0 else p.1 * G (p.2 / p.1)) = 0 := by
          rcases mul_eq_zero.mp ha1 with rfl | hp1 <;> simp [*]
        have hpa2 : a * p.2 = 0 := by
          rcases mul_eq_zero.mp ha1 with rfl | hp1
          · simp
          · have : p.2 = 0 := by linarith [hp.2.1, hp.2.2]
            simp [this]
        have hsum_ne : a * p.1 + b * q.1 ≠ 0 := by nlinarith
        rw [if_neg hsum_ne, if_neg hq1_pos.ne', hpa, zero_add]
        have hsum_eq : a * p.1 + b * q.1 = b * q.1 := by linarith
        have hnum_eq : a * p.2 + b * q.2 = b * q.2 := by linarith
        rw [hsum_eq, hnum_eq, mul_div_mul_left _ _ hb_pos.ne']
        nlinarith
    · by_cases hb1 : b * q.1 = 0
      · have hp1_pos : 0 < p.1 := lt_of_le_of_ne hp.1 (fun h => ha1 (by simp [← h]))
        have ha_pos : 0 < a := lt_of_le_of_ne ha (fun h => ha1 (by simp [← h]))
        have hqb : b * (if q.1 = 0 then 0 else q.1 * G (q.2 / q.1)) = 0 := by
          rcases mul_eq_zero.mp hb1 with rfl | hq1 <;> simp [*]
        have hqb2 : b * q.2 = 0 := by
          rcases mul_eq_zero.mp hb1 with rfl | hq1
          · simp
          · have : q.2 = 0 := by linarith [hq.2.1, hq.2.2]
            simp [this]
        have hsum_ne : a * p.1 + b * q.1 ≠ 0 := by nlinarith
        rw [if_neg hsum_ne, if_neg hp1_pos.ne', hqb, add_zero]
        have hsum_eq : a * p.1 + b * q.1 = a * p.1 := by linarith
        have hnum_eq : a * p.2 + b * q.2 = a * p.2 := by linarith
        rw [hsum_eq, hnum_eq, mul_div_mul_left _ _ ha_pos.ne']
        nlinarith
      · have hp1_pos : 0 < p.1 := lt_of_le_of_ne hp.1 (fun h => ha1 (by simp [← h]))
        have hq1_pos : 0 < q.1 := lt_of_le_of_ne hq.1 (fun h => hb1 (by simp [← h]))
        have hap_pos : 0 < a * p.1 := lt_of_le_of_ne (mul_nonneg ha hp.1) (Ne.symm ha1)
        have hbq_pos : 0 < b * q.1 := lt_of_le_of_ne (mul_nonneg hb hq.1) (Ne.symm hb1)
        have hden_pos : 0 < a * p.1 + b * q.1 := add_pos hap_pos hbq_pos
        rw [if_neg hden_pos.ne', if_neg hp1_pos.ne', if_neg hq1_pos.ne']
        set den := a * p.1 + b * q.1
        have hp_mem : p.2 / p.1 ∈ Set.Icc 0 1 :=
          ⟨div_nonneg hp.2.1 hp1_pos.le, (div_le_one hp1_pos).mpr hp.2.2⟩
        have hq_mem : q.2 / q.1 ∈ Set.Icc 0 1 :=
          ⟨div_nonneg hq.2.1 hq1_pos.le, (div_le_one hq1_pos).mpr hq.2.2⟩
        set w₁ := a * p.1 / den
        set w₂ := b * q.1 / den
        have hw₁ : 0 ≤ w₁ := div_nonneg (mul_nonneg ha hp.1) hden_pos.le
        have hw₂ : 0 ≤ w₂ := div_nonneg (mul_nonneg hb hq.1) hden_pos.le
        have hw12 : w₁ + w₂ = 1 := by
          dsimp [w₁, w₂, den]
          rw [← add_div, div_self hden_pos.ne']
        have hconv := hG.2 hp_mem hq_mem hw₁ hw₂ hw12
        have harg : (a * p.2 + b * q.2) / den = w₁ * (p.2 / p.1) + w₂ * (q.2 / q.1) := by
          dsimp [w₁, w₂]
          field_simp [hp1_pos.ne', hq1_pos.ne', hden_pos.ne']
        rw [harg]
        have hmul := mul_le_mul_of_nonneg_left hconv hden_pos.le
        have hrhs : den * (w₁ * G (p.2 / p.1) + w₂ * G (q.2 / q.1)) =
            a * (p.1 * G (p.2 / p.1)) + b * (q.1 * G (q.2 / q.1)) := by
          dsimp [w₁, w₂]
          field_simp [hden_pos.ne']
        simp only [smul_eq_mul] at hmul ⊢
        linarith [hmul, hrhs]

private lemma smoothedControlBreakpoint_concaveOn_x (t η v : ℝ) :
    ConcaveOn ℝ Set.univ (fun x : ℝ => smoothedControlBreakpoint t x η v) := by
  have h1 : ConcaveOn ℝ Set.univ (fun _ : ℝ => t * (1 - v)) := concaveOn_const _ convex_univ
  have htv : ConcaveOn ℝ Set.univ (fun _ : ℝ => t * v) := concaveOn_const _ convex_univ
  have hxv : ConcaveOn ℝ Set.univ (fun x : ℝ => x * (1 - v)) := by
    have := ((1 - v) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).concaveOn convex_univ
    refine this.congr (fun x _ => ?_)
    simp [mul_comm]
  have hxη : ConcaveOn ℝ Set.univ (fun x : ℝ => x * v / η) := by
    have := ((v / η) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).concaveOn convex_univ
    refine this.congr (fun x _ => ?_)
    simp [smul_eq_mul]; ring
  by_cases hη : η = 0
  · refine (h1.add (htv.inf hxv)).congr (fun x _ => ?_)
    simp [smoothedControlBreakpoint, hη]
  · refine (h1.add (htv.inf (hxv.inf hxη))).congr (fun x _ => ?_)
    simp [smoothedControlBreakpoint, hη]

private lemma smoothedControlBreakpoint_bounds {t x η v : ℝ}
    (hη : 0 ≤ η) (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) (ht₀ : 0 ≤ t) (hx₀ : 0 ≤ x) :
    t * (1 - v) ≤ smoothedControlBreakpoint t x η v ∧
      smoothedControlBreakpoint t x η v ≤ (x + t) * (1 - v) := by
  have htv : 0 ≤ t * v := mul_nonneg ht₀ hv₀
  have hxv : 0 ≤ x * (1 - v) := mul_nonneg hx₀ (sub_nonneg.mpr hv₁)
  by_cases hη0 : η = 0
  · simp only [smoothedControlBreakpoint, hη0, ↓reduceIte]
    constructor
    · linarith [le_min htv hxv]
    · linarith [min_le_right (t * v) (x * (1 - v))]
  · have hηpos : 0 < η := lt_of_le_of_ne hη (Ne.symm hη0)
    have hxη : 0 ≤ x * v / η := div_nonneg (mul_nonneg hx₀ hv₀) hηpos.le
    simp only [smoothedControlBreakpoint, hη0, ↓reduceIte]
    constructor
    · linarith [le_min htv (le_min hxv hxη)]
    · linarith [min_le_right (t * v) (min (x * (1 - v)) (x * v / η)),
        min_le_left (x * (1 - v)) (x * v / η)]

private lemma termY_concaveOn_x {η c sᵣ : ℝ} {F₀ F₁ G : ℝ → ℝ} {bit : Bool} {v t : ℝ}
    (hη : 0 ≤ η) (hsᵣ₀ : 0 ≤ sᵣ) (hsᵣ₁ : sᵣ ≤ 1)
    (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) (ht₀ : 0 ≤ t)
    (hG_conv : ConvexOn ℝ (Set.Icc 0 1) G)
    (hG_slope : ∀ z₁ z₂ : ℝ, 0 ≤ z₁ → z₁ ≤ z₂ → z₂ ≤ 1 →
      0 ≤ G z₂ - G z₁ ∧ G z₂ - G z₁ ≤ z₂ - z₁) :
    ConcaveOn ℝ (Set.Icc 0 (1 - t)) (ClmCGridCompression.termY η c sᵣ F₀ F₁ G bit v t) := by
  let S_v : Set (ℝ × ℝ) :=
    {p | p.1 ∈ Set.Icc 0 (1 - t) ∧ t * (1 - v) ≤ p.2 ∧ p.2 ≤ (p.1 + t) * (1 - v)}
  have hSv_conv : Convex ℝ S_v := by
    intro p hp q hq a b ha hb hab
    simp only [S_v, Set.mem_setOf_eq, Set.mem_Icc, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at hp hq ⊢
    refine ⟨⟨by nlinarith [hp.1.1, hq.1.1], by nlinarith [hp.1.2, hq.1.2, hab]⟩, ?_, ?_⟩
    · calc
        t * (1 - v) = (a + b) * (t * (1 - v)) := by rw [hab, one_mul]
        _ = a * (t * (1 - v)) + b * (t * (1 - v)) := by ring
        _ ≤ a * p.2 + b * q.2 := by nlinarith [hp.2.1, hq.2.1]
    · calc
        a * p.2 + b * q.2 ≤ a * ((p.1 + t) * (1 - v)) + b * ((q.1 + t) * (1 - v)) := by
          nlinarith [hp.2.2, hq.2.2]
        _ = (a * p.1 + b * q.1 + (a + b) * t) * (1 - v) := by ring
        _ = (a * p.1 + b * q.1 + t) * (1 - v) := by rw [hab, one_mul]
  let postPair (p : ℝ × ℝ) : ℝ :=
    perspP G (p.1, p.1 * v - t * (1 - v) + p.2) +
    perspP G (1 - p.1, (1 - p.1) * v + t * (1 - v))
  have hpersp := perspP_convexOn hG_conv
  have hpost_conv : ConvexOn ℝ S_v postPair := by
    refine ⟨hSv_conv, fun p hp q hq a b ha hb hab => ?_⟩
    simp only [S_v, Set.mem_setOf_eq, Set.mem_Icc] at hp hq
    have h1p : (p.1, p.1 * v - t * (1 - v) + p.2) ∈
        {r : ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.2 ≤ r.1} := by
      refine ⟨hp.1.1, ?_, ?_⟩
      · have : 0 ≤ p.1 * v := mul_nonneg hp.1.1 hv₀
        linarith [hp.2.1]
      · linarith [hp.2.2]
    have h1q : (q.1, q.1 * v - t * (1 - v) + q.2) ∈
        {r : ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.2 ≤ r.1} := by
      refine ⟨hq.1.1, ?_, ?_⟩
      · have : 0 ≤ q.1 * v := mul_nonneg hq.1.1 hv₀
        linarith [hq.2.1]
      · linarith [hq.2.2]
    have h0p : (1 - p.1, (1 - p.1) * v + t * (1 - v)) ∈
        {r : ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.2 ≤ r.1} := by
      refine ⟨by linarith [hp.1.2], ?_, ?_⟩
      · exact add_nonneg (mul_nonneg (by linarith [hp.1.2]) hv₀)
          (mul_nonneg ht₀ (sub_nonneg.mpr hv₁))
      · have h1mp : t ≤ 1 - p.1 := by linarith [hp.1.2]
        nlinarith [sub_nonneg.mpr hv₁]
    have h0q : (1 - q.1, (1 - q.1) * v + t * (1 - v)) ∈
        {r : ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.2 ≤ r.1} := by
      refine ⟨by linarith [hq.1.2], ?_, ?_⟩
      · exact add_nonneg (mul_nonneg (by linarith [hq.1.2]) hv₀)
          (mul_nonneg ht₀ (sub_nonneg.mpr hv₁))
      · have h1mq : t ≤ 1 - q.1 := by linarith [hq.1.2]
        nlinarith [sub_nonneg.mpr hv₁]
    have hc1 := hpersp.2 h1p h1q ha hb hab
    have hc0 := hpersp.2 h0p h0q ha hb hab
    have hl1 : a • (p.1, p.1 * v - t * (1 - v) + p.2) + b • (q.1, q.1 * v - t * (1 - v) + q.2) =
        (a * p.1 + b * q.1, (a * p.1 + b * q.1) * v - t * (1 - v) + (a * p.2 + b * q.2)) := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        calc
          a * (p.1 * v - t * (1 - v) + p.2) + b * (q.1 * v - t * (1 - v) + q.2)
            = (a * p.1 + b * q.1) * v - (a + b) * (t * (1 - v)) + (a * p.2 + b * q.2) := by ring
          _ = (a * p.1 + b * q.1) * v - t * (1 - v) + (a * p.2 + b * q.2) := by rw [hab, one_mul]
    have hl0 : a • (1 - p.1, (1 - p.1) * v + t * (1 - v)) +
        b • (1 - q.1, (1 - q.1) * v + t * (1 - v)) =
        (1 - (a * p.1 + b * q.1), (1 - (a * p.1 + b * q.1)) * v + t * (1 - v)) := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        calc
          a * (1 - p.1) + b * (1 - q.1) = (a + b) - (a * p.1 + b * q.1) := by ring
          _ = 1 - (a * p.1 + b * q.1) := by rw [hab]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        calc
          a * ((1 - p.1) * v + t * (1 - v)) + b * ((1 - q.1) * v + t * (1 - v))
            = ((a + b) - (a * p.1 + b * q.1)) * v + (a + b) * (t * (1 - v)) := by ring
          _ = (1 - (a * p.1 + b * q.1)) * v + t * (1 - v) := by rw [hab, one_mul]
    rw [hl1] at hc1
    rw [hl0] at hc0
    dsimp [postPair]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hc1 hc0 ⊢
    linarith
  let phi (p : ℝ × ℝ) : ℝ := p.2 - sᵣ * postPair p
  have hphi_conc : ConcaveOn ℝ S_v phi :=
    (((LinearMap.snd ℝ ℝ ℝ).concaveOn hSv_conv).sub (ConvexOn.smul hsᵣ₀ hpost_conv)).congr
      (fun p _ => by simp [phi, smul_eq_mul])
  have hphi_mono_z : ∀ x z₁ z₂ : ℝ, (x, z₁) ∈ S_v → (x, z₂) ∈ S_v → z₁ ≤ z₂ →
      phi (x, z₁) ≤ phi (x, z₂) := by
    intro x z₁ z₂ hz₁ hz₂ hz12
    simp only [S_v, Set.mem_setOf_eq, Set.mem_Icc] at hz₁ hz₂
    dsimp [phi, postPair, perspP]
    by_cases hx0 : x = 0
    · simp only [hx0, ↓reduceIte]
      linarith
    · have hxpos : 0 < x := lt_of_le_of_ne hz₁.1.1 (Ne.symm hx0)
      simp only [hx0, ↓reduceIte]
      set u₁ := (x * v - t * (1 - v) + z₁) / x
      set u₂ := (x * v - t * (1 - v) + z₂) / x
      have hu1_0 : 0 ≤ u₁ :=
        div_nonneg (by nlinarith [mul_nonneg hxpos.le hv₀, hz₁.2.1]) hxpos.le
      have hu2_1 : u₂ ≤ 1 := (div_le_one hxpos).mpr (by linarith [hz₂.2.2])
      have hu12 : u₁ ≤ u₂ := div_le_div_of_nonneg_right (by linarith) hxpos.le
      have hdiff := (hG_slope u₁ u₂ hu1_0 hu12 hu2_1).2
      have hxG : x * (G u₂ - G u₁) ≤ z₂ - z₁ := by
        have := mul_le_mul_of_nonneg_left hdiff hxpos.le
        have hr : x * (u₂ - u₁) = z₂ - z₁ := by
          dsimp [u₁, u₂]; field_simp [hxpos.ne']; ring
        linarith
      nlinarith [hsᵣ₀, hsᵣ₁]
  have hphi_eq : ∀ p ∈ S_v, phi p =
      p.2 - sᵣ * ((if p.1 = 0 then 0 else p.1 * G (1 - ((p.1 + t) * (1 - v) - p.2) / p.1)) +
        (if p.1 = 1 then 0 else (1 - p.1) * G (1 - (1 - p.1 - t) * (1 - v) / (1 - p.1)))) := by
    intro p _
    dsimp [phi, postPair, perspP]
    congr 2
    congr 1
    · by_cases h0 : p.1 = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        congr 2
        field_simp [h0]; ring
    · by_cases h1 : p.1 = 1
      · have hsub1 : 1 - p.1 = 0 := sub_eq_zero.mpr h1.symm
        simp [h1, hsub1]
      · have hsub1 : 1 - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
        simp only [h1, hsub1, ↓reduceIte]
        congr 2
        field_simp [hsub1]; ring
  have hz_conc := smoothedControlBreakpoint_concaveOn_x t η v
  have hmain_conc : ConcaveOn ℝ (Set.Icc 0 (1 - t)) (fun x =>
      phi (x, smoothedControlBreakpoint t x η v)) := by
    refine ⟨convex_Icc _ _, fun x₁ hx₁ x₂ hx₂ a b ha hb hab => ?_⟩
    have hxb1 := smoothedControlBreakpoint_bounds hη hv₀ hv₁ ht₀ hx₁.1
    have hxb2 := smoothedControlBreakpoint_bounds hη hv₀ hv₁ ht₀ hx₂.1
    have hp1 : (x₁, smoothedControlBreakpoint t x₁ η v) ∈ S_v := ⟨hx₁, hxb1.1, hxb1.2⟩
    have hp2 : (x₂, smoothedControlBreakpoint t x₂ η v) ∈ S_v := ⟨hx₂, hxb2.1, hxb2.2⟩
    have hpmix : a • (x₁, smoothedControlBreakpoint t x₁ η v) +
        b • (x₂, smoothedControlBreakpoint t x₂ η v) ∈ S_v := hSv_conv hp1 hp2 ha hb hab
    have hxm : a * x₁ + b * x₂ ∈ Set.Icc 0 (1 - t) :=
      (convex_Icc (0 : ℝ) (1 - t)) hx₁ hx₂ ha hb hab
    have hxbm := smoothedControlBreakpoint_bounds hη hv₀ hv₁ ht₀ hxm.1
    have hpm : (a * x₁ + b * x₂, smoothedControlBreakpoint t (a * x₁ + b * x₂) η v) ∈ S_v :=
      ⟨hxm, hxbm.1, hxbm.2⟩
    have hzc : a * smoothedControlBreakpoint t x₁ η v +
        b * smoothedControlBreakpoint t x₂ η v ≤
        smoothedControlBreakpoint t (a * x₁ + b * x₂) η v :=
      hz_conc.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
    have h1 := hphi_conc.2 hp1 hp2 ha hb hab
    have h2 := hphi_mono_z (a * x₁ + b * x₂) _ _ hpmix hpm hzc
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 ⊢
    exact h1.trans h2
  let ib : ℝ := if bit then 1 else 0
  let oldF (x : ℝ) : ℝ :=
    (if bit then F₁ v else F₀ v) + c * t * (x - (1 - t) * ib) * (F₁ v - F₀ v)
  have holdF_conc : ConcaveOn ℝ (Set.Icc 0 (1 - t)) oldF := by
    have hl : ConcaveOn ℝ (Set.Icc 0 (1 - t))
        (fun x : ℝ => (c * t * (F₁ v - F₀ v)) * x) := by
      have := ((c * t * (F₁ v - F₀ v)) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).concaveOn
        (convex_Icc (0 : ℝ) (1 - t))
      refine this.congr (fun x _ => by simp [smul_eq_mul])
    have hc : ConcaveOn ℝ (Set.Icc 0 (1 - t))
        (fun _ : ℝ => (if bit then F₁ v else F₀ v) - c * t * ((1 - t) * ib) * (F₁ v - F₀ v)) :=
      concaveOn_const _ (convex_Icc _ _)
    refine (hl.add hc).congr (fun x _ => ?_)
    dsimp [oldF]; ring
  refine (hmain_conc.add holdF_conc).congr (fun x hx => ?_)
  have hxb := smoothedControlBreakpoint_bounds hη hv₀ hv₁ ht₀ hx.1
  have hp : (x, smoothedControlBreakpoint t x η v) ∈ S_v := ⟨hx, hxb.1, hxb.2⟩
  dsimp [ClmCGridCompression.termY]
  rw [hphi_eq _ hp]
  dsimp [oldF, ib]
  ring

private lemma termY_ge_neg_one {η c sᵣ : ℝ} {F₀ F₁ G : ℝ → ℝ} {bit : Bool} {v t x : ℝ}
    (hη : 0 ≤ η) (hc₀ : 0 ≤ c) (hc₄ : c ≤ 4) (hsᵣ₀ : 0 ≤ sᵣ) (hsᵣ₁ : sᵣ ≤ 1)
    (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1 - t)
    (hF₀ : F₀ v ∈ Set.Icc (0 : ℝ) 1) (hF₁ : F₁ v ∈ Set.Icc (0 : ℝ) 1)
    (hG : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ G u ∧ G u ≤ 1) :
    -1 ≤ ClmCGridCompression.termY η c sᵣ F₀ F₁ G bit v t x := by
  dsimp [ClmCGridCompression.termY]
  have hzb := smoothedControlBreakpoint_bounds hη hv₀ hv₁ ht₀ hx₀
  have hz₀ : 0 ≤ smoothedControlBreakpoint t x η v :=
    le_trans (mul_nonneg ht₀ (sub_nonneg.mpr hv₁)) hzb.1
  have ht1t : t * (1 - t) ≤ 1 / 4 := by
    have hsq : 0 ≤ (2 * t - 1) ^ 2 := sq_nonneg _
    nlinarith
  have h4t : c * t * (1 - t) ≤ 1 := by
    have ht_nn : 0 ≤ t * (1 - t) := mul_nonneg ht₀ (sub_nonneg.mpr ht₁)
    nlinarith
  have holdF_nn : 0 ≤ (if bit then F₁ v else F₀ v) +
      c * t * (x - (1 - t) * (if bit then (1 : ℝ) else 0)) * (F₁ v - F₀ v) := by
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero]
      have h0 : 0 ≤ c * t * x := mul_nonneg (mul_nonneg hc₀ ht₀) hx₀
      have h1 : c * t * x ≤ 1 := by
        calc c * t * x ≤ c * t * (1 - t) := mul_le_mul_of_nonneg_left hx₁ (mul_nonneg hc₀ ht₀)
          _ ≤ 1 := h4t
      nlinarith [hF₀.1, hF₁.1]
    · simp only [↓reduceIte, mul_one]
      have h0 : 0 ≤ c * t * (1 - t - x) :=
        mul_nonneg (mul_nonneg hc₀ ht₀) (sub_nonneg.mpr hx₁)
      have h1 : c * t * (1 - t - x) ≤ 1 := by
        calc c * t * (1 - t - x) ≤ c * t * (1 - t) :=
              mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc₀ ht₀)
          _ ≤ 1 := h4t
      nlinarith [hF₀.1, hF₁.1]
  have hG1 : (if x = 0 then 0 else x * G (1 - ((x + t) * (1 - v) -
      smoothedControlBreakpoint t x η v) / x)) ≤ x := by
    by_cases hx : x = 0
    · simp [hx]
    · have hxpos : 0 < x := lt_of_le_of_ne hx₀ (Ne.symm hx)
      simp only [hx, ↓reduceIte]
      have hnum0 : 0 ≤ (x + t) * (1 - v) - smoothedControlBreakpoint t x η v := by linarith [hzb.2]
      have hnum1 : (x + t) * (1 - v) - smoothedControlBreakpoint t x η v ≤ x := by
        nlinarith [hzb.1, mul_nonneg hx₀ hv₀]
      have hmem : 1 - ((x + t) * (1 - v) - smoothedControlBreakpoint t x η v) / x ∈
          Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [(div_le_one hxpos).mpr hnum1],
          by linarith [div_nonneg hnum0 hxpos.le]⟩
      nlinarith [(hG _ hmem).2]
  have hG0 : (if x = 1 then 0 else (1 - x) * G (1 - (1 - x - t) * (1 - v) / (1 - x))) ≤
      1 - x := by
    by_cases hx : x = 1
    · simp [hx]
    · have h1mx : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne (by linarith) hx)
      simp only [hx, ↓reduceIte]
      have hnum0 : 0 ≤ (1 - x - t) * (1 - v) :=
        mul_nonneg (sub_nonneg.mpr (by linarith)) (sub_nonneg.mpr hv₁)
      have hnum1 : (1 - x - t) * (1 - v) ≤ 1 - x := by nlinarith [sub_nonneg.mpr hv₁]
      have hmem : 1 - (1 - x - t) * (1 - v) / (1 - x) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [(div_le_one h1mx).mpr hnum1],
          by linarith [div_nonneg hnum0 h1mx.le]⟩
      nlinarith [(hG _ hmem).2]
  have hpost_le : (if x = 0 then 0 else x * G (1 - ((x + t) * (1 - v) -
      smoothedControlBreakpoint t x η v) / x)) +
      (if x = 1 then 0 else (1 - x) * G (1 - (1 - x - t) * (1 - v) / (1 - x))) ≤ 1 := by
    linarith
  have hpost_nn : 0 ≤ (if x = 0 then 0 else x * G (1 - ((x + t) * (1 - v) -
      smoothedControlBreakpoint t x η v) / x)) +
      (if x = 1 then 0 else (1 - x) * G (1 - (1 - x - t) * (1 - v) / (1 - x))) := by
    refine add_nonneg ?_ ?_
    · by_cases hx : x = 0
      · simp [hx]
      · have hxpos : 0 < x := lt_of_le_of_ne hx₀ (Ne.symm hx)
        simp only [hx, ↓reduceIte]
        have hnum0 : 0 ≤ (x + t) * (1 - v) - smoothedControlBreakpoint t x η v := by
          linarith [hzb.2]
        have hnum1 : (x + t) * (1 - v) - smoothedControlBreakpoint t x η v ≤ x := by
          nlinarith [hzb.1, mul_nonneg hx₀ hv₀]
        have hmem : 1 - ((x + t) * (1 - v) - smoothedControlBreakpoint t x η v) / x ∈
            Set.Icc (0 : ℝ) 1 :=
          ⟨by linarith [(div_le_one hxpos).mpr hnum1],
            by linarith [div_nonneg hnum0 hxpos.le]⟩
        exact mul_nonneg hxpos.le (hG _ hmem).1
    · by_cases hx : x = 1
      · simp [hx]
      · have h1mx : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne (by linarith) hx)
        simp only [hx, ↓reduceIte]
        have hnum0 : 0 ≤ (1 - x - t) * (1 - v) :=
          mul_nonneg (sub_nonneg.mpr (by linarith)) (sub_nonneg.mpr hv₁)
        have hnum1 : (1 - x - t) * (1 - v) ≤ 1 - x := by nlinarith [sub_nonneg.mpr hv₁]
        have hmem : 1 - (1 - x - t) * (1 - v) / (1 - x) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by linarith [(div_le_one h1mx).mpr hnum1],
            by linarith [div_nonneg hnum0 h1mx.le]⟩
        exact mul_nonneg h1mx.le (hG _ hmem).1
  nlinarith

/-- At a mesh point the smoothed control at `1 - v_m` is the breakpoint value at `v_m`. -/
lemma smoothedControl_one_sub_meshPoint_eq (t x η : ℝ) {m : ℕ} (hm : m ≤ meshN) :
    smoothedControl t x η (1 - meshPoint m) = smoothedControlBreakpoint t x η (meshPoint m) := by
  rw [UL.Proof_clm_e3.smoothedControl_one_sub_meshPoint t x η hm]
  unfold smoothedControlBreakpoint UL.Proof_clm_e3.excessGain
  rfl

lemma meshPoint_mem_Icc' {m : ℕ} (hm : m ≤ meshN) : meshPoint m ∈ Set.Icc (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < (meshN : ℝ) := by norm_num [meshN]
  have hm' : (m : ℝ) ≤ (meshN : ℝ) := Nat.cast_le.mpr hm
  exact ⟨div_nonneg (Nat.cast_nonneg m) hN.le, (div_le_one hN).mpr hm'⟩

/-- `yFun` at a mesh point is `ClmCGridCompression.termY`. -/
lemma yFun_eq_termY (T : CostTable) (η c s t q q' : ℝ) (τ : Fin 4) (e : Fin 2) {m : ℕ}
    (hm : m ≤ meshN) (x : ℝ) :
    yFun T η c s t q q' τ e (meshPoint m) x =
      ClmCGridCompression.termY η c s (T.eval τ 0 q) (T.eval τ 1 q) (T.eval τ e q')
        (decide (e = 1)) (meshPoint m) t x := by
  unfold yFun ClmCGridCompression.termY
  rw [smoothedControl_one_sub_meshPoint_eq t x η hm]
  have hpost : posteriorOp x t (smoothedControl t x η) 1 (T.eval τ e q') (meshPoint m) =
      (if x = 0 then 0 else x * T.eval τ e q' (1 - ((x + t) * (1 - meshPoint m) -
          smoothedControlBreakpoint t x η (meshPoint m)) / x)) +
      (if x = 1 then 0 else (1 - x) * T.eval τ e q'
          (1 - (1 - x - t) * (1 - meshPoint m) / (1 - x))) := by
    unfold posteriorOp branchCoverage1 branchCoverage0
    simp only
    rw [smoothedControl_one_sub_meshPoint_eq t x η hm]
    congr 1
    · by_cases hx : x = 0
      · simp [hx]
      · simp [hx]
    · by_cases hx : x = 1
      · simp [hx]
      · simp only [hx, ↓reduceIte]
        congr 2
        ring
  rw [hpost]
  unfold tiltedOld
  fin_cases e <;> simp <;> ring

end SoundConcave

open SoundConcave in
theorem yFun_concave {T : CostTable} (hT : T.Valid) {η c s t q q' : ℝ}
    (hη : 0 ≤ η) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc4 : c ≤ 4)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hq : q ∈ Set.Icc (0 : ℝ) maxExposure) (hq' : q' ∈ Set.Icc (0 : ℝ) maxExposure)
    (τ : Fin 4) (e : Fin 2) {m : ℕ} (hm : m ≤ meshN) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) (1 - t)) (yFun T η c s t q q' τ e (meshPoint m)) := by
  have hv := meshPoint_mem_Icc' hm
  obtain ⟨-, hGconv, hGslope⟩ := hT.2.2 τ e q' hq'
  have h := termY_concaveOn_x (c := c) (F₀ := T.eval τ 0 q) (F₁ := T.eval τ 1 q)
    (bit := decide (e = 1)) hη hs0 hs1 hv.1 hv.2 ht0 hGconv hGslope
  exact h.congr (fun x _ => (yFun_eq_termY T η c s t q q' τ e hm x).symm)

open SoundConcave in
theorem yFun_ge_neg_one {T : CostTable} (hT : T.Valid) {η c s t q q' : ℝ}
    (hη : 0 ≤ η) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc4 : c ≤ 4)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hq : q ∈ Set.Icc (0 : ℝ) maxExposure) (hq' : q' ∈ Set.Icc (0 : ℝ) maxExposure)
    (τ : Fin 4) (e : Fin 2) {m : ℕ} (hm : m ≤ meshN) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 - t)) :
    -1 ≤ yFun T η c s t q q' τ e (meshPoint m) x := by
  have hv := meshPoint_mem_Icc' hm
  have hF : ∀ e' : Fin 2, T.eval τ e' q (meshPoint m) ∈ Set.Icc (0 : ℝ) 1 := by
    intro e'
    obtain ⟨hb, -, -⟩ := hT.2.2 τ e' q hq
    have := hb _ hv
    exact ⟨this.1.trans this.2.1, this.2.2⟩
  have hG : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ T.eval τ e q' u ∧ T.eval τ e q' u ≤ 1 := by
    intro u hu
    obtain ⟨hb, -, -⟩ := hT.2.2 τ e q' hq'
    have := hb u hu
    exact ⟨this.1.trans this.2.1, this.2.2⟩
  rw [yFun_eq_termY T η c s t q q' τ e hm x]
  exact termY_ge_neg_one hη hc0 hc4 hs0 hs1 hv.1 hv.2 ht0 ht1 hx.1 hx.2 (hF 0) (hF 1) hG

end UL.Proof_clm_v5
