import UL.Stmt.clm_a2_lower_poly
import UL.Stmt.lem_4_2
import UL.Stmt.lem_7_1
import UL.Stmt.clm_a1_tilted_old_rival
import UL.Stmt.clm_a2_exposure_strips
set_option autoImplicit false

namespace UL

namespace Proof_clm_a2_lower_poly

open MeasureTheory

/-! ### Section 1: Exposure knots, interpolation, and updates -/

private lemma exposureCap_eq_maxExposure : exposureCap = maxExposure := by
  norm_num [exposureCap, maxExposure, maxExposureQ, exposureKnotsQ]

private lemma exposureKnotsQ_strictMono : StrictMono exposureKnotsQ := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> norm_num [exposureKnotsQ]

private lemma exposureKnot_strictMono : StrictMono exposureKnot :=
  fun _ _ hij => Rat.cast_lt.mpr (exposureKnotsQ_strictMono hij)

private lemma exposureKnot_mono : Monotone exposureKnot :=
  exposureKnot_strictMono.monotone

private lemma exposureKnot_zero : exposureKnot 0 = 0 := by
  simp [exposureKnot, exposureKnotsQ]

private lemma exposureKnot_eleven : exposureKnot 11 = maxExposure := rfl

private lemma mem_Icc_zero_maxExposure_of_knot {m : Fin 11} {q : ℝ}
    (hq : q ∈ Set.Icc (exposureKnot m.castSucc) (exposureKnot m.succ)) :
    q ∈ Set.Icc (0 : ℝ) maxExposure := by
  refine ⟨?_, ?_⟩
  · have h0 : exposureKnot 0 ≤ exposureKnot m.castSucc := exposureKnot_mono (Fin.zero_le _)
    rw [exposureKnot_zero] at h0
    exact h0.trans hq.1
  · have h1 : exposureKnot m.succ ≤ exposureKnot 11 := exposureKnot_mono (Fin.le_last _)
    rw [exposureKnot_eleven] at h1
    exact hq.2.trans h1

private lemma convex_comb_mem_Icc {a b x y α : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (1 - α) * x + α * y ∈ Set.Icc a b := by
  rcases hx with ⟨hx0, hx1⟩
  rcases hy with ⟨hy0, hy1⟩
  rcases hα with ⟨hα0, hα1⟩
  exact ⟨by nlinarith, by nlinarith⟩

private lemma exposureInterp_eq_affine_on_Icc (g : Fin 12 → ℝ) (j : Fin 11) {q : ℝ}
    (hq₀ : exposureKnot j.castSucc ≤ q) (hq₁ : q ≤ exposureKnot j.succ) :
    exposureInterp g q =
      (1 - (q - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc)) *
          g j.castSucc +
        ((q - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc)) *
          g j.succ := by
  have hdiff : exposureKnot j.succ - exposureKnot j.castSucc ≠ 0 :=
    sub_ne_zero.mpr (exposureKnot_strictMono Fin.castSucc_lt_succ).ne'
  unfold exposureInterp
  split_ifs with h0 h11
  · have hj0 : exposureKnot j.castSucc = exposureKnot 0 :=
      le_antisymm (hq₀.trans h0) (exposureKnot_mono (Fin.zero_le _))
    have hqeq : q = exposureKnot 0 := le_antisymm h0 (hj0 ▸ hq₀)
    have hjcast : j.castSucc = 0 := exposureKnot_strictMono.injective hj0
    rw [hqeq, hjcast, sub_self, zero_div, sub_zero, zero_mul, one_mul, add_zero]
  · have hj11 : exposureKnot j.succ = exposureKnot 11 :=
      le_antisymm (exposureKnot_mono (Fin.le_last _)) (h11.trans hq₁)
    have hqeq : q = exposureKnot 11 :=
      le_antisymm (hq₁.trans (exposureKnot_mono (Fin.le_last _))) h11
    have hjsucc : j.succ = 11 := exposureKnot_strictMono.injective hj11
    rw [hqeq, ← hj11, div_self hdiff, sub_self, zero_mul, one_mul, zero_add, hjsucc]
  · rcases lt_or_eq_of_le hq₁ with hq_lt | hq_eq
    · rw [Finset.sum_eq_single j]
      · simp [hq₀, hq_lt]
      · intro i _ hij
        rw [if_neg]
        rintro ⟨hi₀, hi₁⟩
        rcases lt_or_gt_of_ne hij with h | h
        · have hle : i.succ ≤ j.castSucc := by rw [Fin.le_def]; exact h
          linarith [exposureKnot_mono hle]
        · have hle : j.succ ≤ i.castSucc := by rw [Fin.le_def]; exact h
          linarith [exposureKnot_mono hle]
      · intro h; exact absurd (Finset.mem_univ j) h
    · have hj_ne : j.succ ≠ 11 := by
        intro heq
        apply h11
        rw [hq_eq, heq]
      have hj_lt : (j : ℕ) + 1 < 11 := by
        have h1 : (j.succ : ℕ) ≠ 11 := fun heq => hj_ne (Fin.ext heq)
        have h2 : (j : ℕ) < 11 := j.isLt
        simp only [Fin.val_succ] at h1
        omega
      let i : Fin 11 := ⟨j.val + 1, hj_lt⟩
      have hicast : i.castSucc = j.succ := Fin.ext rfl
      rw [Finset.sum_eq_single i]
      · have hi₀ : exposureKnot i.castSucc ≤ q := by rw [hicast, hq_eq]
        have hi₁ : q < exposureKnot i.succ := by
          rw [hq_eq, ← hicast]
          exact exposureKnot_strictMono Fin.castSucc_lt_succ
        have hlhs : (if exposureKnot i.castSucc ≤ q ∧ q < exposureKnot i.succ then
            let t := (q - exposureKnot i.castSucc) / (exposureKnot i.succ - exposureKnot i.castSucc)
            (1 - t) * g i.castSucc + t * g i.succ else 0) = g j.succ := by
          rw [if_pos ⟨hi₀, hi₁⟩]
          dsimp only
          rw [hq_eq, ← hicast, sub_self, zero_div]
          ring
        rw [hlhs, hq_eq, div_self hdiff]
        ring
      · intro i' _ hi'i
        rw [if_neg]
        rintro ⟨hi'₀, hi'₁⟩
        rcases lt_or_gt_of_ne hi'i with h | h
        · have hle : i'.succ ≤ i.castSucc := by rw [Fin.le_def]; exact h
          have hle2 : exposureKnot i'.succ ≤ q := by
            rw [hq_eq, ← hicast]; exact exposureKnot_mono hle
          linarith
        · have hle : i.succ ≤ i'.castSucc := by rw [Fin.le_def]; exact h
          have hlt : q < exposureKnot i.succ := by
            rw [hq_eq, ← hicast]; exact exposureKnot_strictMono Fin.castSucc_lt_succ
          linarith [exposureKnot_mono hle]
      · intro h; exact absurd (Finset.mem_univ i) h

private lemma exposureInterp_affine (g : Fin 12 → ℝ) {m : Fin 11} {q₀ q₁ α : ℝ}
    (hq₀ : q₀ ∈ Set.Icc (exposureKnot m.castSucc) (exposureKnot m.succ))
    (hq₁ : q₁ ∈ Set.Icc (exposureKnot m.castSucc) (exposureKnot m.succ))
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    exposureInterp g ((1 - α) * q₀ + α * q₁) =
      (1 - α) * exposureInterp g q₀ + α * exposureInterp g q₁ := by
  have hqα := convex_comb_mem_Icc hq₀ hq₁ hα
  have hdiff : exposureKnot m.succ - exposureKnot m.castSucc ≠ 0 :=
    sub_ne_zero.mpr (exposureKnot_strictMono Fin.castSucc_lt_succ).ne'
  rw [exposureInterp_eq_affine_on_Icc g m hqα.1 hqα.2,
      exposureInterp_eq_affine_on_Icc g m hq₀.1 hq₀.2,
      exposureInterp_eq_affine_on_Icc g m hq₁.1 hq₁.2]
  field_simp [hdiff]
  ring

private lemma costTable_eval_affine (T : CostTable) (τ : Fin 4) (e : Fin 2)
    {m : Fin 11} {q₀ q₁ α : ℝ}
    (hq₀ : q₀ ∈ Set.Icc (exposureKnot m.castSucc) (exposureKnot m.succ))
    (hq₁ : q₁ ∈ Set.Icc (exposureKnot m.castSucc) (exposureKnot m.succ))
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (v : ℝ) :
    T.eval τ e ((1 - α) * q₀ + α * q₁) v =
      (1 - α) * T.eval τ e q₀ v + α * T.eval τ e q₁ v :=
  exposureInterp_affine (fun j => T.evalAtKnot τ e j v) hq₀ hq₁ hα

private lemma costTable_evalBaseline_affine (T : CostTable)
    {m : Fin 11} {q₀ q₁ α : ℝ}
    (hq₀ : q₀ ∈ Set.Icc (exposureKnot m.castSucc) (exposureKnot m.succ))
    (hq₁ : q₁ ∈ Set.Icc (exposureKnot m.castSucc) (exposureKnot m.succ))
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    T.evalBaseline ((1 - α) * q₀ + α * q₁) =
      (1 - α) * T.evalBaseline q₀ + α * T.evalBaseline q₁ :=
  exposureInterp_affine T.a hq₀ hq₁ hα

private lemma exposureUpdate_one_affine {q₀ q₁ t₀ t₁ α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hside : (q₀ + t₀ ≤ maxExposure ∧ q₁ + t₁ ≤ maxExposure) ∨
             (maxExposure ≤ q₀ + t₀ ∧ maxExposure ≤ q₁ + t₁)) :
    exposureUpdate ((1 - α) * q₀ + α * q₁) ((1 - α) * t₀ + α * t₁) 1 =
      (1 - α) * exposureUpdate q₀ t₀ 1 + α * exposureUpdate q₁ t₁ 1 := by
  rcases hα with ⟨hα0, hα1⟩
  simp only [exposureUpdate, exposureCap_eq_maxExposure, one_mul]
  rcases hside with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hα' : (1 - α) * q₀ + α * q₁ + ((1 - α) * t₀ + α * t₁) ≤ maxExposure := by nlinarith
    rw [min_eq_right hα', min_eq_right h0, min_eq_right h1]
    ring
  · have hα' : maxExposure ≤ (1 - α) * q₀ + α * q₁ + ((1 - α) * t₀ + α * t₁) := by nlinarith
    rw [min_eq_left hα', min_eq_left h0, min_eq_left h1]
    ring

/-! ### Section 2: Perspective convexity, `posteriorOp`, and `smoothedControl` -/

private lemma perspective_convexOn {G : ℝ → ℝ} (hG : ConvexOn ℝ (Set.Icc 0 1) G) :
    ConvexOn ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1}
      (fun p => p.1 * G (p.2 / p.1)) := by
  have hconv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1} := by
    rintro ⟨x₁, u₁⟩ hx₁_mem ⟨x₂, u₂⟩ hx₂_mem a b ha hb _
    simp only [Set.mem_setOf_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hx₁_mem hx₂_mem ⊢
    rcases hx₁_mem with ⟨hx₁, hu₁, hux₁⟩
    rcases hx₂_mem with ⟨hx₂, hu₂, hux₂⟩
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  refine ⟨hconv, ?_⟩
  rintro ⟨x₁, u₁⟩ hx₁_mem ⟨x₂, u₂⟩ hx₂_mem a b ha hb _
  simp only [Set.mem_setOf_eq] at hx₁_mem hx₂_mem
  rcases hx₁_mem with ⟨hx₁, hu₁, hux₁⟩
  rcases hx₂_mem with ⟨hx₂, hu₂, hux₂⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  rcases eq_or_lt_of_le (mul_nonneg ha hx₁) with hax₁ | hax₁
  · rcases eq_or_lt_of_le (mul_nonneg hb hx₂) with hbx₂ | hbx₂
    · have hx : a * x₁ + b * x₂ = 0 := by linarith
      have h1 : a * (x₁ * G (u₁ / x₁)) = 0 := by linear_combination -G (u₁ / x₁) * hax₁
      have h2 : b * (x₂ * G (u₂ / x₂)) = 0 := by linear_combination -G (u₂ / x₂) * hbx₂
      rw [hx, zero_mul, h1, h2, add_zero]
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (fun h => by simp [← h] at hbx₂)
      have hau₁ : a * u₁ = 0 := by nlinarith
      have hx : a * x₁ + b * x₂ = b * x₂ := by linarith
      have hu : a * u₁ + b * u₂ = b * u₂ := by linarith
      have h1 : a * (x₁ * G (u₁ / x₁)) = 0 := by linear_combination -G (u₁ / x₁) * hax₁
      rw [hx, hu, h1, zero_add, mul_div_mul_left _ _ hb_pos.ne', mul_assoc]
  · rcases eq_or_lt_of_le (mul_nonneg hb hx₂) with hbx₂ | hbx₂
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (fun h => by simp [← h] at hax₁)
      have hbu₂ : b * u₂ = 0 := by nlinarith
      have hx : a * x₁ + b * x₂ = a * x₁ := by linarith
      have hu : a * u₁ + b * u₂ = a * u₁ := by linarith
      have h2 : b * (x₂ * G (u₂ / x₂)) = 0 := by linear_combination -G (u₂ / x₂) * hbx₂
      rw [hx, hu, h2, add_zero, mul_div_mul_left _ _ ha_pos.ne', mul_assoc]
    · have hx_pos : 0 < a * x₁ + b * x₂ := add_pos hax₁ hbx₂
      have hx₁_pos : 0 < x₁ := lt_of_le_of_ne hx₁ (fun h => by simp [← h] at hax₁)
      have hx₂_pos : 0 < x₂ := lt_of_le_of_ne hx₂ (fun h => by simp [← h] at hbx₂)
      set x := a * x₁ + b * x₂
      set α := (a * x₁) / x
      set β := (b * x₂) / x
      have hα : 0 ≤ α := by positivity
      have hβ : 0 ≤ β := by positivity
      have hαβ : α + β = 1 := by dsimp [α, β, x]; field_simp
      have hmem₁ : u₁ / x₁ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hu₁ hx₁_pos.le, (div_le_one hx₁_pos).mpr hux₁⟩
      have hmem₂ : u₂ / x₂ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hu₂ hx₂_pos.le, (div_le_one hx₂_pos).mpr hux₂⟩
      have hcomb : (a * u₁ + b * u₂) / x = α * (u₁ / x₁) + β * (u₂ / x₂) := by
        dsimp [α, β]; field_simp
      rw [hcomb]
      have hineq := hG.2 hmem₁ hmem₂ hα hβ hαβ
      simp only [smul_eq_mul] at hineq
      calc
        x * G (α * (u₁ / x₁) + β * (u₂ / x₂))
            ≤ x * (α * G (u₁ / x₁) + β * G (u₂ / x₂)) :=
          mul_le_mul_of_nonneg_left hineq hx_pos.le
        _ = a * (x₁ * G (u₁ / x₁)) + b * (x₂ * G (u₂ / x₂)) := by
          dsimp [α, β]; field_simp

private noncomputable def postOp (G : ℝ → ℝ) (v : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  p.1 * G ((p.1 * v - p.2.1 * (1 - v) + p.2.2) / p.1) +
    (1 - p.1) * G (((1 - p.1) * v + p.2.1 * (1 - v)) / (1 - p.1))

private lemma posteriorOp_one_eq_postOp (x t : ℝ) (Z G : ℝ → ℝ) (v : ℝ) :
    posteriorOp x t Z 1 G v = postOp G v (x, t, Z (1 - v)) := by
  unfold posteriorOp branchCoverage1 branchCoverage0 postOp
  dsimp only
  congr 1
  · by_cases hx : x = 0
    · simp [hx]
    · congr 2; field_simp [hx]; ring
  · by_cases hx : 1 - x = 0
    · simp [hx]
    · congr 2; field_simp [hx]; ring

private lemma posteriorOp_affine_G (x t : ℝ) (Z : ℝ → ℝ) (σ : ℝ)
    (G₀ G₁ : ℝ → ℝ) (α v : ℝ) :
    posteriorOp x t Z σ (fun u => (1 - α) * G₀ u + α * G₁ u) v =
      (1 - α) * posteriorOp x t Z σ G₀ v + α * posteriorOp x t Z σ G₁ v := by
  unfold posteriorOp
  ring

private def postDomain (v : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ p.1 + p.2.1 ≤ 1 ∧
    p.2.1 * (1 - v) ≤ p.2.2 ∧ p.2.2 ≤ (p.1 + p.2.1) * (1 - v)}

private lemma convex_postDomain (v : ℝ) : Convex ℝ (postDomain v) := by
  rintro ⟨x₁, t₁, z₁⟩ h1 ⟨x₂, t₂, z₂⟩ h2 a b ha hb hab
  simp only [postDomain, Set.mem_setOf_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul] at h1 h2 ⊢
  rcases h1 with ⟨hx₁, ht₁, hxt₁, hzlo₁, hzhi₁⟩
  rcases h2 with ⟨hx₂, ht₂, hxt₂, hzlo₂, hzhi₂⟩
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma postOp_convexOn {G : ℝ → ℝ} (hG : ConvexOn ℝ (Set.Icc 0 1) G)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ConvexOn ℝ (postDomain v) (postOp G v) := by
  let L₁ : (ℝ × ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1, p.1 * v - p.2.1 * (1 - v) + p.2.2)
      linear :=
        { toFun := fun p => (p.1, p.1 * v - p.2.1 * (1 - v) + p.2.2)
          map_add' := fun p q => by ext <;> simp <;> ring
          map_smul' := fun c p => by ext <;> simp <;> ring }
      map_vadd' := fun p q => by ext <;> simp <;> ring }
  let L₂ : (ℝ × ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (1 - p.1, (1 - p.1) * v + p.2.1 * (1 - v))
      linear :=
        { toFun := fun p => (-p.1, -p.1 * v + p.2.1 * (1 - v))
          map_add' := fun p q => by ext <;> simp <;> ring
          map_smul' := fun c p => by ext <;> simp <;> ring }
      map_vadd' := fun p q => by ext <;> simp <;> ring }
  have hpersp := perspective_convexOn hG
  have h1 : ConvexOn ℝ (postDomain v)
      (fun p => (fun q : ℝ × ℝ => q.1 * G (q.2 / q.1)) (L₁ p)) := by
    refine (hpersp.comp_affineMap L₁).subset ?_ (convex_postDomain v)
    rintro ⟨x, t, z⟩ ⟨hx, ht, hxt, hzlo, hzhi⟩
    simp only [Set.mem_preimage, Set.mem_setOf_eq, L₁, AffineMap.coe_mk]
    refine ⟨hx, ?_, ?_⟩
    · have : 0 ≤ x * v := mul_nonneg hx hv0
      linarith
    · linarith
  have h2 : ConvexOn ℝ (postDomain v)
      (fun p => (fun q : ℝ × ℝ => q.1 * G (q.2 / q.1)) (L₂ p)) := by
    refine (hpersp.comp_affineMap L₂).subset ?_ (convex_postDomain v)
    rintro ⟨x, t, z⟩ ⟨hx, ht, hxt, hzlo, hzhi⟩
    simp only [Set.mem_preimage, Set.mem_setOf_eq, L₂, AffineMap.coe_mk]
    have h1x : 0 ≤ 1 - x := by linarith
    have h1v : 0 ≤ 1 - v := by linarith
    refine ⟨h1x, by positivity, ?_⟩
    have : t * (1 - v) ≤ (1 - x) * (1 - v) := by nlinarith
    linarith
  simpa [postOp, L₁, L₂] using h1.add h2

private lemma gainSubPost_concaveOn {G : ℝ → ℝ} (hG : ConvexOn ℝ (Set.Icc 0 1) G)
    {v s : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hs0 : 0 ≤ s) :
    ConcaveOn ℝ (postDomain v) (fun p => p.2.2 - s * postOp G v p) := by
  let Lz : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p => p.2.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hz_conc : ConcaveOn ℝ (postDomain v) (fun p : ℝ × ℝ × ℝ => p.2.2) :=
    Lz.concaveOn (convex_postDomain v)
  have hpost_conv : ConvexOn ℝ (postDomain v) (fun p => s * postOp G v p) :=
    (postOp_convexOn hG hv0 hv1).smul hs0
  simpa [sub_eq_add_neg] using hz_conc.sub hpost_conv

private lemma gainSubPost_mono_z {G : ℝ → ℝ}
    (hG_slope : ∀ u u' : ℝ, 0 ≤ u → u ≤ u' → u' ≤ 1 → G u' - G u ≤ u' - u)
    {v s x t z₁ z₂ : ℝ} (hv0 : 0 ≤ v) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h1 : (x, t, z₁) ∈ postDomain v) (h2 : (x, t, z₂) ∈ postDomain v) (hz : z₁ ≤ z₂) :
    z₁ - s * postOp G v (x, t, z₁) ≤ z₂ - s * postOp G v (x, t, z₂) := by
  rcases h1 with ⟨hx, _, _, hzlo₁, _⟩
  rcases h2 with ⟨_, _, _, _, hzhi₂⟩
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [postOp, zero_mul, zero_add, sub_zero, one_mul, div_one]
    linarith
  · set u₁ := x * v - t * (1 - v) + z₁
    set u₂ := x * v - t * (1 - v) + z₂
    have hu₁0 : 0 ≤ u₁ := by
      have : 0 ≤ x * v := mul_nonneg hx_pos.le hv0
      dsimp [u₁]; linarith
    have hu₂x : u₂ ≤ x := by dsimp [u₂]; linarith
    have hu₁₂ : u₁ ≤ u₂ := by dsimp [u₁, u₂]; linarith
    have hG_diff : G (u₂ / x) - G (u₁ / x) ≤ u₂ / x - u₁ / x :=
      hG_slope (u₁ / x) (u₂ / x) (div_nonneg hu₁0 hx_pos.le)
        (div_le_div_of_nonneg_right hu₁₂ hx_pos.le) ((div_le_one hx_pos).mpr hu₂x)
    have hx_diff : x * (G (u₂ / x) - G (u₁ / x)) ≤ z₂ - z₁ := by
      calc
        x * (G (u₂ / x) - G (u₁ / x)) ≤ x * (u₂ / x - u₁ / x) :=
          mul_le_mul_of_nonneg_left hG_diff hx_pos.le
        _ = u₂ - u₁ := by field_simp [hx_pos.ne']
        _ = z₂ - z₁ := by dsimp [u₁, u₂]; ring
    have hs_diff : s * (x * (G (u₂ / x) - G (u₁ / x))) ≤ z₂ - z₁ := by
      by_cases hsign : 0 ≤ x * (G (u₂ / x) - G (u₁ / x))
      · nlinarith
      · nlinarith
    have hpost_diff : postOp G v (x, t, z₂) - postOp G v (x, t, z₁) =
        x * (G (u₂ / x) - G (u₁ / x)) := by
      dsimp [postOp, u₁, u₂]; ring
    nlinarith

private lemma smoothedControlBreakpoint_concaveOn {η v : ℝ} :
    ConcaveOn ℝ Set.univ (fun p : ℝ × ℝ => smoothedControlBreakpoint p.1 p.2 η v) := by
  let Lt1v : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p => p.1 * (1 - v)
      map_add' := fun p q => by simp; ring
      map_smul' := fun c p => by simp; ring }
  let Ltv : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p => p.1 * v
      map_add' := fun p q => by simp; ring
      map_smul' := fun c p => by simp; ring }
  let Lx1v : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p => p.2 * (1 - v)
      map_add' := fun p q => by simp; ring
      map_smul' := fun c p => by simp; ring }
  let Lxveta : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p => p.2 * v / η
      map_add' := fun p q => by simp [add_div]; ring
      map_smul' := fun c p => by simp [mul_div_assoc]; ring }
  by_cases hη : η = 0
  · have hEq : (fun p : ℝ × ℝ => smoothedControlBreakpoint p.1 p.2 η v) =
        fun p => Lt1v p + (Ltv p ⊓ Lx1v p) := by
      ext p
      simp [smoothedControlBreakpoint, hη, Lt1v, Ltv, Lx1v]
    rw [hEq]
    exact (Lt1v.concaveOn convex_univ).add
      ((Ltv.concaveOn convex_univ).inf (Lx1v.concaveOn convex_univ))
  · have hEq : (fun p : ℝ × ℝ => smoothedControlBreakpoint p.1 p.2 η v) =
        fun p => Lt1v p + (Ltv p ⊓ (Lx1v p ⊓ Lxveta p)) := by
      ext p
      simp [smoothedControlBreakpoint, hη, Lt1v, Ltv, Lx1v, Lxveta]
    rw [hEq]
    exact (Lt1v.concaveOn convex_univ).add
      ((Ltv.concaveOn convex_univ).inf
        ((Lx1v.concaveOn convex_univ).inf (Lxveta.concaveOn convex_univ)))

private lemma smoothedControl_concaveOn (η r : ℝ) :
    ConcaveOn ℝ Set.univ (fun p : ℝ × ℝ => smoothedControl p.1 p.2 η r) := by
  have hsum : ∀ s : Finset ℕ,
      ConcaveOn ℝ Set.univ (fun p : ℝ × ℝ =>
        ∑ k ∈ s, smoothedControlBreakpoint p.1 p.2 η (1 - meshPoint k) *
          max 0 (1 - |((meshN : ℝ) * r - (k : ℝ))|)) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simpa using concaveOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set (ℝ × ℝ)))
    | insert a s ha ih =>
      have hterm : ConcaveOn ℝ Set.univ (fun p : ℝ × ℝ =>
          max 0 (1 - |((meshN : ℝ) * r - (a : ℝ))|) •
            smoothedControlBreakpoint p.1 p.2 η (1 - meshPoint a)) :=
        smoothedControlBreakpoint_concaveOn.smul (le_max_left 0 _)
      have hterm' : ConcaveOn ℝ Set.univ (fun p : ℝ × ℝ =>
          smoothedControlBreakpoint p.1 p.2 η (1 - meshPoint a) *
            max 0 (1 - |((meshN : ℝ) * r - (a : ℝ))|)) := by
        simpa [smul_eq_mul, mul_comm] using hterm
      simpa [Finset.sum_insert ha] using hterm'.add ih
  simpa [smoothedControl, meshInterp] using hsum (Finset.range (meshN + 1))

private lemma meshInterp_id_repro {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (∑ k ∈ Finset.range (meshN + 1),
      meshPoint k * max 0 (1 - |((meshN : ℝ) * r - (k : ℝ))|)) = r := by
  have hN : (meshN : ℝ) = 20 := by norm_num [meshN]
  rcases eq_or_lt_of_le hr1 with rfl | hr1_lt
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_self meshN))]
    have hrest : ∑ k ∈ (Finset.range (meshN + 1)).erase meshN,
        meshPoint k * max 0 (1 - |((meshN : ℝ) * 1 - (k : ℝ))|) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_erase, Finset.mem_range] at hk
      have hlt : k < meshN := by omega
      have hk_le : (k : ℝ) + 1 ≤ (meshN : ℝ) := by exact_mod_cast hlt
      have habs : 1 ≤ |((meshN : ℝ) * 1 - (k : ℝ))| := by
        rw [mul_one, abs_of_nonneg (by linarith)]; linarith
      rw [max_eq_left (by linarith), mul_zero]
    rw [hrest, add_zero]
    simp [meshPoint, hN]
  · set k₀ := Nat.floor ((meshN : ℝ) * r)
    have hNr_nonneg : 0 ≤ (meshN : ℝ) * r := mul_nonneg (by linarith) hr0
    have hNr_lt : (meshN : ℝ) * r < (meshN : ℝ) := by nlinarith
    have hk₀_lt : k₀ < meshN := (Nat.floor_lt hNr_nonneg).mpr hNr_lt
    have hk₀_mem : k₀ ∈ Finset.range (meshN + 1) := Finset.mem_range.mpr (by omega)
    have hk₁_mem : k₀ + 1 ∈ (Finset.range (meshN + 1)).erase k₀ :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have hk₀_le : (k₀ : ℝ) ≤ (meshN : ℝ) * r := Nat.floor_le hNr_nonneg
    have hlt_k₁ : (meshN : ℝ) * r < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hw0 : max 0 (1 - |((meshN : ℝ) * r - (k₀ : ℝ))|) =
        (k₀ : ℝ) + 1 - (meshN : ℝ) * r := by
      rw [abs_of_nonneg (sub_nonneg.mpr hk₀_le), max_eq_right (by linarith)]; ring
    have hw1 : max 0 (1 - |((meshN : ℝ) * r - ((k₀ + 1 : ℕ) : ℝ))|) =
        (meshN : ℝ) * r - (k₀ : ℝ) := by
      push_cast
      rw [abs_of_neg (by linarith), max_eq_right (by linarith)]; ring
    have hw_zero : ∑ k ∈ ((Finset.range (meshN + 1)).erase k₀).erase (k₀ + 1),
        meshPoint k * max 0 (1 - |((meshN : ℝ) * r - (k : ℝ))|) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at hk
      rcases lt_or_gt_of_ne hk.2.1 with hlt | hgt
      · have hk_le : (k : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hlt
        have habs : 1 ≤ |((meshN : ℝ) * r - (k : ℝ))| := by
          rw [abs_of_nonneg (by linarith)]; linarith
        rw [max_eq_left (by linarith), mul_zero]
      · have hk_ge : (k₀ : ℝ) + 2 ≤ (k : ℝ) := by
          have : k₀ + 1 < k := by omega
          exact_mod_cast this
        have habs : 1 ≤ |((meshN : ℝ) * r - (k : ℝ))| := by
          rw [abs_of_neg (by linarith)]; linarith
        rw [max_eq_left (by linarith), mul_zero]
    rw [← Finset.add_sum_erase _ _ hk₀_mem, ← Finset.add_sum_erase _ _ hk₁_mem,
        hw_zero, hw0, hw1, add_zero]
    simp only [meshPoint, Nat.cast_add, Nat.cast_one]
    field_simp [show (meshN : ℝ) ≠ 0 by linarith]
    ring

private lemma smoothedControl_bounds {t x η v : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hη : 0 ≤ η)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    t * (1 - v) ≤ smoothedControl t x η (1 - v) ∧
      smoothedControl t x η (1 - v) ≤ (x + t) * (1 - v) := by
  have hsum_id := meshInterp_id_repro (r := 1 - v) (by linarith) (by linarith)
  have hpt : ∀ k ∈ Finset.range (meshN + 1),
      t * meshPoint k ≤ smoothedControlBreakpoint t x η (1 - meshPoint k) ∧
        smoothedControlBreakpoint t x η (1 - meshPoint k) ≤ (x + t) * meshPoint k := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hm0 : 0 ≤ meshPoint k := by unfold meshPoint; positivity
    have hm1 : meshPoint k ≤ 1 := by
      unfold meshPoint
      rw [div_le_one (by norm_num [meshN])]
      exact_mod_cast Nat.le_of_lt_succ hk
    have h1m0 : 0 ≤ 1 - meshPoint k := by linarith
    unfold smoothedControlBreakpoint
    have hsub : 1 - (1 - meshPoint k) = meshPoint k := by ring
    rw [hsub]
    by_cases hη0 : η = 0
    · simp only [hη0, ↓reduceIte]
      have hmin0 : 0 ≤ min (t * (1 - meshPoint k)) (x * meshPoint k) :=
        le_min (mul_nonneg ht h1m0) (mul_nonneg hx hm0)
      have hmin_le : min (t * (1 - meshPoint k)) (x * meshPoint k) ≤ x * meshPoint k :=
        min_le_right _ _
      constructor <;> linarith
    · simp only [hη0, ↓reduceIte]
      have hdiv : 0 ≤ x * (1 - meshPoint k) / η := div_nonneg (mul_nonneg hx h1m0) hη
      have hmin0 : 0 ≤ min (t * (1 - meshPoint k))
          (min (x * meshPoint k) (x * (1 - meshPoint k) / η)) :=
        le_min (mul_nonneg ht h1m0) (le_min (mul_nonneg hx hm0) hdiv)
      have hmin_le : min (t * (1 - meshPoint k))
          (min (x * meshPoint k) (x * (1 - meshPoint k) / η)) ≤ x * meshPoint k :=
        (min_le_right _ _).trans (min_le_left _ _)
      constructor <;> linarith
  unfold smoothedControl meshInterp
  constructor
  · calc
      t * (1 - v) = ∑ k ∈ Finset.range (meshN + 1),
          (t * meshPoint k) * max 0 (1 - |((meshN : ℝ) * (1 - v) - (k : ℝ))|) := by
        conv_lhs => rw [← hsum_id, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k ∈ Finset.range (meshN + 1),
          smoothedControlBreakpoint t x η (1 - meshPoint k) *
            max 0 (1 - |((meshN : ℝ) * (1 - v) - (k : ℝ))|) :=
        Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_right (hpt k hk).1 (le_max_left 0 _)
  · calc
      ∑ k ∈ Finset.range (meshN + 1),
          smoothedControlBreakpoint t x η (1 - meshPoint k) *
            max 0 (1 - |((meshN : ℝ) * (1 - v) - (k : ℝ))|)
        ≤ ∑ k ∈ Finset.range (meshN + 1),
          ((x + t) * meshPoint k) * max 0 (1 - |((meshN : ℝ) * (1 - v) - (k : ℝ))|) :=
        Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_right (hpt k hk).2 (le_max_left 0 _)
      _ = (x + t) * (1 - v) := by
        conv_rhs => rw [← hsum_id, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring

/-! ### Section 3: Bernstein expansion and pointwise lower bound (Part 1) -/

private lemma bernstein_expansion_eq30
    (Z_val t b a ap : Fin 2 → ℝ) (EA_F P_G : Fin 2 → Fin 2 → ℝ)
    (X f γ lam : ℝ) :
    (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
      ((∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2,
          if (i : ℕ) + (j : ℕ) + (r : ℕ) = (k : ℕ) then
            Z_val i + EA_F i j - (1 - b r) * P_G i j
          else 0) +
       (∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2,
          if (i : ℕ) + (j : ℕ) + (r : ℕ) = (k : ℕ) then
            (-γ) * b r - a j * X + (1 - b r) * ap j * (t i + (1 - t i) * X) -
              f * t i * (1 - X)
          else 0))) =
    ((1 - lam) * Z_val 0 + lam * Z_val 1) -
      (1 - ((1 - lam) * b 0 + lam * b 1)) *
        ((1 - lam) * ((1 - lam) * P_G 0 0 + lam * P_G 0 1) +
          lam * ((1 - lam) * P_G 1 0 + lam * P_G 1 1)) +
      ((1 - lam) * ((1 - lam) * EA_F 0 0 + lam * EA_F 0 1) +
        lam * ((1 - lam) * EA_F 1 0 + lam * EA_F 1 1)) +
      ((-γ) * ((1 - lam) * b 0 + lam * b 1) -
        ((1 - lam) * a 0 + lam * a 1) * X +
        (1 - ((1 - lam) * b 0 + lam * b 1)) * ((1 - lam) * ap 0 + lam * ap 1) *
          (((1 - lam) * t 0 + lam * t 1) + (1 - ((1 - lam) * t 0 + lam * t 1)) * X) -
        f * ((1 - lam) * t 0 + lam * t 1) * (1 - X)) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_two, ClmA2LowerPoly.psi]
  norm_num
  ring

private lemma sum_w_localScore_eq {Rival : Type*} (rivals : Finset Rival)
    (w : Rival → ℝ) (hw : ∑ R ∈ rivals, w R = 1)
    (γ f : ℝ) (T : CostTable) (τ : Fin 4) (eA : Rival → Fin 2) (eB : Fin 2)
    (x t : ℝ) (Z : ℝ → ℝ) (q X b v : ℝ) :
    (∑ R ∈ rivals, w R * localScoreWithGamma γ T τ (eA R) eB x t Z q X b (1 - b) 1 v) -
        f * t * (1 - X) =
      Z (1 - v) + (∑ R ∈ rivals, w R * T.eval τ (eA R) q v) -
        (1 - b) * posteriorOp x t Z 1 (fun u => T.eval τ eB (exposureUpdate q t 1) u) v +
        ((-γ) * b - T.evalBaseline q * X +
          (1 - b) * T.evalBaseline (exposureUpdate q t 1) * indepCoverageUpdate X t 1 -
          f * t * (1 - X)) := by
  set C₀ : ℝ :=
    (Z (1 - v) - γ * b) - T.evalBaseline q * X -
      (1 - b) * (posteriorOp x t Z 1 (fun u => T.eval τ eB (exposureUpdate q t 1) u) v -
        T.evalBaseline (exposureUpdate q t 1) * indepCoverageUpdate X t 1)
  have hterm : ∀ R ∈ rivals,
      w R * localScoreWithGamma γ T τ (eA R) eB x t Z q X b (1 - b) 1 v =
        w R * T.eval τ (eA R) q v + w R * C₀ := by
    intro R _
    dsimp only [localScoreWithGamma, C₀]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]
  dsimp only [C₀]
  ring

private lemma part1_pointwise
    (T : CostTable) (hT : T.Valid)
    (γ f η : ℝ) (hη : 0 ≤ η)
    (t : Fin 2 → ℝ) (ht0 : ∀ i, 0 ≤ t i)
    (b : Fin 2 → ℝ) (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1)
    (X lam : ℝ) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (q : Fin 2 → ℝ) (hq : ClmA2LowerPoly.IsExposureEdge t q)
    (τ : Fin 4) (eB : Fin 2) (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i + t i ≤ 1)
    {Rival : Type*} (rivals : Finset Rival)
    (eA : Rival → Fin 2) (wA : Fin 2 → Rival → ℝ)
    (hwA : ∀ i, ClmA2LowerPoly.IsRivalDist rivals (wA i))
    (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    let t_lam : ℝ := (1 - lam) * t 0 + lam * t 1
    let b_lam : ℝ := (1 - lam) * b 0 + lam * b 1
    let s_lam : ℝ := 1 - b_lam
    let x_lam : ℝ := (1 - lam) * x 0 + lam * x 1
    let q_lam : ℝ := (1 - lam) * q 0 + lam * q 1
    let wA_lam : Rival → ℝ := fun R => (1 - lam) * wA 0 R + lam * wA 1 R
    (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
      (ClmA2LowerPoly.Y_k T η τ eB rivals eA wA t x b q k v +
       ClmA2LowerPoly.A_k γ f T t b q k X)) ≤
    (∑ R ∈ rivals, wA_lam R *
      localScoreWithGamma γ T τ (eA R) eB x_lam t_lam
        (smoothedControl t_lam x_lam η) q_lam X b_lam s_lam 1 v) -
      f * t_lam * (1 - X) := by
  intro t_lam b_lam s_lam x_lam q_lam wA_lam
  rcases hq with ⟨⟨m, hm⟩, ⟨mNew, hmNew⟩, hside⟩
  have hlam0 : 0 ≤ lam := hlam.1
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  have hside' : (q 0 + t 0 ≤ maxExposure ∧ q 1 + t 1 ≤ maxExposure) ∨
      (maxExposure ≤ q 0 + t 0 ∧ maxExposure ≤ q 1 + t 1) := by
    rcases hside with h | h
    · exact Or.inl ⟨h 0, h 1⟩
    · exact Or.inr ⟨h 0, h 1⟩
  have hqNew_eq : exposureUpdate q_lam t_lam 1 =
      (1 - lam) * exposureUpdate (q 0) (t 0) 1 + lam * exposureUpdate (q 1) (t 1) 1 :=
    exposureUpdate_one_affine hlam hside'
  have hqNew_mem : exposureUpdate q_lam t_lam 1 ∈ Set.Icc (0 : ℝ) maxExposure := by
    rw [hqNew_eq]
    exact mem_Icc_zero_maxExposure_of_knot (convex_comb_mem_Icc (hmNew 0) (hmNew 1) hlam)
  have ha_eq : T.evalBaseline q_lam =
      (1 - lam) * T.evalBaseline (q 0) + lam * T.evalBaseline (q 1) :=
    costTable_evalBaseline_affine T (hm 0) (hm 1) hlam
  have hap_eq : T.evalBaseline (exposureUpdate q_lam t_lam 1) =
      (1 - lam) * T.evalBaseline (exposureUpdate (q 0) (t 0) 1) +
        lam * T.evalBaseline (exposureUpdate (q 1) (t 1) 1) := by
    rw [hqNew_eq]
    exact costTable_evalBaseline_affine T (hmNew 0) (hmNew 1) hlam
  have hG_eq : (fun u => T.eval τ eB (exposureUpdate q_lam t_lam 1) u) =
      fun u => (1 - lam) * T.eval τ eB (exposureUpdate (q 0) (t 0) 1) u +
        lam * T.eval τ eB (exposureUpdate (q 1) (t 1) 1) u := by
    funext u
    rw [hqNew_eq]
    exact costTable_eval_affine T τ eB (hmNew 0) (hmNew 1) hlam u
  have hwA_sum : ∑ R ∈ rivals, wA_lam R = 1 := by
    dsimp only [wA_lam]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (hwA 0).2, (hwA 1).2]
    ring
  set Z_val : Fin 2 → ℝ := fun i => smoothedControl (t i) (x i) η (1 - v)
  set Z_lam : ℝ := smoothedControl t_lam x_lam η (1 - v)
  set EA_F : Fin 2 → Fin 2 → ℝ := fun i j => ∑ R ∈ rivals, wA i R * T.eval τ (eA R) (q j) v
  set P_G : Fin 2 → Fin 2 → ℝ := fun i j =>
    posteriorOp (x i) (t i) (smoothedControl (t i) (x i) η) 1
      (fun u => T.eval τ eB (exposureUpdate (q j) (t j) 1) u) v
  set G_lam : ℝ → ℝ := fun u => T.eval τ eB (exposureUpdate q_lam t_lam 1) u
  have hEA_eq : (∑ R ∈ rivals, wA_lam R * T.eval τ (eA R) q_lam v) =
      (1 - lam) * ((1 - lam) * EA_F 0 0 + lam * EA_F 0 1) +
        lam * ((1 - lam) * EA_F 1 0 + lam * EA_F 1 1) := by
    have hterm : ∀ R ∈ rivals, wA_lam R * T.eval τ (eA R) q_lam v =
        (1 - lam) * (1 - lam) * (wA 0 R * T.eval τ (eA R) (q 0) v) +
        (1 - lam) * lam * (wA 0 R * T.eval τ (eA R) (q 1) v) +
        lam * (1 - lam) * (wA 1 R * T.eval τ (eA R) (q 0) v) +
        lam * lam * (wA 1 R * T.eval τ (eA R) (q 1) v) := by
      intro R _
      rw [costTable_eval_affine T τ (eA R) (hm 0) (hm 1) hlam v]
      dsimp only [wA_lam]
      ring
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only [EA_F]
    ring
  have hPG_eq : ∀ i : Fin 2,
      (1 - lam) * P_G i 0 + lam * P_G i 1 = postOp G_lam v (x i, t i, Z_val i) := by
    intro i
    rw [← posteriorOp_one_eq_postOp (x i) (t i) (smoothedControl (t i) (x i) η) G_lam v]
    dsimp only [P_G]
    rw [hG_eq, posteriorOp_affine_G]
  have hG_valid := hT.2.2 τ eB (exposureUpdate q_lam t_lam 1) hqNew_mem
  have hG_conv : ConvexOn ℝ (Set.Icc 0 1) G_lam := hG_valid.2.1
  have hG_slope : ∀ u u' : ℝ, 0 ≤ u → u ≤ u' → u' ≤ 1 → G_lam u' - G_lam u ≤ u' - u :=
    fun u u' hu huu' hu' => (hG_valid.2.2 u u' hu huu' hu').2
  have hb_lam_mem : b_lam ∈ Set.Icc (0 : ℝ) 1 := convex_comb_mem_Icc (hb 0) (hb 1) hlam
  have hs0 : 0 ≤ s_lam := by dsimp [s_lam]; linarith [hb_lam_mem.2]
  have hs1 : s_lam ≤ 1 := by dsimp [s_lam]; linarith [hb_lam_mem.1]
  have hz_bnds : ∀ i : Fin 2, (x i, t i, Z_val i) ∈ postDomain v := by
    intro i
    have hsb := smoothedControl_bounds (ht0 i) (hx i).1 hη hv.1 hv.2
    exact ⟨(hx i).1, ht0 i, (hx i).2, hsb.1, hsb.2⟩
  set Z_lin : ℝ := (1 - lam) * Z_val 0 + lam * Z_val 1
  have hZ_conc : Z_lin ≤ Z_lam := by
    have h' := (smoothedControl_concaveOn η (1 - v)).2
      (Set.mem_univ (t 0, x 0)) (Set.mem_univ (t 1, x 1)) h1lam hlam0 (by ring)
    simpa [Z_lin, Z_val, Z_lam, t_lam, x_lam, smul_eq_mul, Prod.smul_fst, Prod.smul_snd] using h'
  have h_lin_mem : (x_lam, t_lam, Z_lin) ∈ postDomain v := by
    have h' := (convex_postDomain v) (hz_bnds 0) (hz_bnds 1) h1lam hlam0 (by ring)
    simpa [x_lam, t_lam, Z_lin, smul_eq_mul, Prod.smul_fst, Prod.smul_snd] using h'
  have h_lam_mem : (x_lam, t_lam, Z_lam) ∈ postDomain v := by
    have ht_lam : 0 ≤ t_lam := by have := ht0 0; have := ht0 1; dsimp [t_lam]; nlinarith
    have hx_lam : 0 ≤ x_lam := by have := (hx 0).1; have := (hx 1).1; dsimp [x_lam]; nlinarith
    have hxt_lam : x_lam + t_lam ≤ 1 := by
      have := (hx 0).2; have := (hx 1).2; dsimp [x_lam, t_lam]; nlinarith
    have hsb := smoothedControl_bounds ht_lam hx_lam hη hv.1 hv.2
    exact ⟨hx_lam, ht_lam, hxt_lam, hsb.1, hsb.2⟩
  have h_core :
      (1 - lam) * (Z_val 0 - s_lam * postOp G_lam v (x 0, t 0, Z_val 0)) +
        lam * (Z_val 1 - s_lam * postOp G_lam v (x 1, t 1, Z_val 1)) ≤
      Z_lam - s_lam * postOp G_lam v (x_lam, t_lam, Z_lam) := by
    have hc := (gainSubPost_concaveOn hG_conv hv.1 hv.2 hs0).2
      (hz_bnds 0) (hz_bnds 1) h1lam hlam0 (by ring)
    have hcomb : (1 - lam) • (x 0, t 0, Z_val 0) + lam • (x 1, t 1, Z_val 1) =
        (x_lam, t_lam, Z_lin) := by
      ext <;> simp [x_lam, t_lam, Z_lin, smul_eq_mul]
    rw [hcomb] at hc
    simp only [smul_eq_mul] at hc
    exact hc.trans (gainSubPost_mono_z hG_slope hv.1 hs0 hs1 h_lin_mem h_lam_mem hZ_conc)
  have hlhs :
      (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
        (ClmA2LowerPoly.Y_k T η τ eB rivals eA wA t x b q k v +
         ClmA2LowerPoly.A_k γ f T t b q k X)) =
      Z_lin - s_lam * ((1 - lam) * postOp G_lam v (x 0, t 0, Z_val 0) +
          lam * postOp G_lam v (x 1, t 1, Z_val 1)) +
        (∑ R ∈ rivals, wA_lam R * T.eval τ (eA R) q_lam v) +
        ((-γ) * b_lam - T.evalBaseline q_lam * X +
          s_lam * T.evalBaseline (exposureUpdate q_lam t_lam 1) * (t_lam + (1 - t_lam) * X) -
          f * t_lam * (1 - X)) := by
    have hexp := bernstein_expansion_eq30 Z_val t b
      (fun j => T.evalBaseline (q j))
      (fun j => T.evalBaseline (exposureUpdate (q j) (t j) 1))
      EA_F P_G X f γ lam
    rw [hPG_eq 0, hPG_eq 1, ← hEA_eq, ← ha_eq, ← hap_eq] at hexp
    simpa only [ClmA2LowerPoly.Y_k, ClmA2LowerPoly.A_k, ClmA2LowerPoly.Y_ijr,
      ClmA2LowerPoly.A_ijr, Z_val, EA_F, P_G, Z_lin, s_lam, b_lam, t_lam] using hexp
  have hrhs := sum_w_localScore_eq rivals wA_lam hwA_sum γ f T τ eA eB
    x_lam t_lam (smoothedControl t_lam x_lam η) q_lam X b_lam v
  have hxNew : indepCoverageUpdate X t_lam 1 = t_lam + (1 - t_lam) * X := by
    unfold indepCoverageUpdate; ring
  have hpost_lam :
      posteriorOp x_lam t_lam (smoothedControl t_lam x_lam η) 1 G_lam v =
        postOp G_lam v (x_lam, t_lam, Z_lam) :=
    posteriorOp_one_eq_postOp _ _ _ _ _
  dsimp only [s_lam] at hlhs h_core ⊢
  rw [hlhs, hrhs, hxNew]
  change _ ≤ Z_lam + _ - (1 - b_lam) * posteriorOp x_lam t_lam (smoothedControl t_lam x_lam η) 1 G_lam v + _
  rw [hpost_lam]
  dsimp only [Z_lin]
  linarith

/-! ### Section 4: Measurability and integrability -/

private lemma continuous_meshInterp (f : ℕ → ℝ) : Continuous (meshInterp f) := by
  unfold meshInterp
  refine continuous_finset_sum _ fun k _ => continuous_const.mul ?_
  exact continuous_const.max
    (continuous_const.sub ((continuous_const.mul continuous_id).sub continuous_const).abs)

private lemma norm_meshInterp_le (f : ℕ → ℝ) (r : ℝ) :
    ‖meshInterp f r‖ ≤ ∑ k ∈ Finset.range (meshN + 1), ‖f k‖ := by
  unfold meshInterp
  calc
    ‖∑ k ∈ Finset.range (meshN + 1), f k * max 0 (1 - |(meshN : ℝ) * r - (k : ℝ)|)‖
      ≤ ∑ k ∈ Finset.range (meshN + 1), ‖f k * max 0 (1 - |(meshN : ℝ) * r - (k : ℝ)|)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (meshN + 1), ‖f k‖ := Finset.sum_le_sum fun k _ => by
        rw [norm_mul, Real.norm_eq_abs (max _ _), abs_of_nonneg (le_max_left _ _)]
        have hle : max 0 (1 - |(meshN : ℝ) * r - (k : ℝ)|) ≤ 1 :=
          max_le zero_le_one (by linarith [abs_nonneg ((meshN : ℝ) * r - (k : ℝ))])
        exact mul_le_of_le_one_right (norm_nonneg _) hle

private lemma integrable_meshInterp_comp {μ : Measure ℝ} [IsFiniteMeasure μ]
    (f : ℕ → ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun v => meshInterp f (g v)) μ :=
  Integrable.of_bound ((continuous_meshInterp f).comp hg).aestronglyMeasurable
    (∑ k ∈ Finset.range (meshN + 1), ‖f k‖)
    (Filter.Eventually.of_forall fun v => norm_meshInterp_le f (g v))

private lemma integrable_costTable_eval_comp {μ : Measure ℝ} [IsFiniteMeasure μ]
    (T : CostTable) (τ : Fin 4) (e : Fin 2) (q : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun v => T.eval τ e q (g v)) μ := by
  have hknot : ∀ j : Fin 12, Integrable (fun v => T.evalAtKnot τ e j (g v)) μ := fun j =>
    integrable_meshInterp_comp _ hg
  unfold CostTable.eval exposureInterp
  split_ifs
  · exact hknot 0
  · exact hknot 11
  · refine integrable_finset_sum _ fun j _ => ?_
    split_ifs
    · exact ((hknot j.castSucc).const_mul _).add ((hknot j.succ).const_mul _)
    · exact integrable_zero _ _ _

private lemma continuous_smoothedControl (t x η : ℝ) : Continuous (smoothedControl t x η) :=
  continuous_meshInterp _

private lemma integrable_smoothedControl_one_sub {μ : Measure ℝ} [IsFiniteMeasure μ]
    (t x η : ℝ) :
    Integrable (fun v => smoothedControl t x η (1 - v)) μ :=
  integrable_meshInterp_comp _ (continuous_const.sub continuous_id)

private lemma integrable_posteriorOp_eval {μ : Measure ℝ} [IsFiniteMeasure μ]
    (T : CostTable) (τ : Fin 4) (e : Fin 2) (q x t σ : ℝ) {Z : ℝ → ℝ} (hZ : Continuous Z) :
    Integrable (fun v => posteriorOp x t Z σ (fun u => T.eval τ e q u) v) μ := by
  have hr : Continuous (fun v : ℝ => 1 - v) := continuous_const.sub continuous_id
  have hc1 : Continuous (fun v : ℝ => branchCoverage1 x t Z v) := by
    unfold branchCoverage1
    exact continuous_const.sub (((continuous_const.mul hr).sub (hZ.comp hr)).div_const x)
  have hc0 : Continuous (fun v : ℝ => branchCoverage0 x t Z σ v) := by
    unfold branchCoverage0
    exact continuous_const.sub
      (((continuous_const.mul hr).add (continuous_const.mul (hZ.comp hr))).div_const (1 - x))
  unfold posteriorOp
  exact ((integrable_costTable_eval_comp T τ e q hc1).const_mul x).add
    ((integrable_costTable_eval_comp T τ e q hc0).const_mul (1 - x))

private lemma integrable_Y_ijr {μ : Measure ℝ} [IsFiniteMeasure μ]
    (T : CostTable) (η : ℝ) (τ : Fin 4) (eB : Fin 2)
    {Rival : Type*} (rivals : Finset Rival) (eA : Rival → Fin 2) (wA : Fin 2 → Rival → ℝ)
    (t x b q : Fin 2 → ℝ) (i j r : Fin 2) :
    Integrable (fun v => ClmA2LowerPoly.Y_ijr T η τ eB rivals eA wA t x b q i j r v) μ := by
  unfold ClmA2LowerPoly.Y_ijr
  refine (Integrable.add ?_ ?_).sub ?_
  · exact integrable_smoothedControl_one_sub (t i) (x i) η
  · exact integrable_finset_sum _ fun R _ =>
      (integrable_costTable_eval_comp T τ (eA R) (q j) continuous_id).const_mul (wA i R)
  · exact (integrable_posteriorOp_eval T τ eB (exposureUpdate (q j) (t j) 1)
      (x i) (t i) 1 (continuous_smoothedControl (t i) (x i) η)).const_mul (1 - b r)

private lemma integrable_Y_k {μ : Measure ℝ} [IsFiniteMeasure μ]
    (T : CostTable) (η : ℝ) (τ : Fin 4) (eB : Fin 2)
    {Rival : Type*} (rivals : Finset Rival) (eA : Rival → Fin 2) (wA : Fin 2 → Rival → ℝ)
    (t x b q : Fin 2 → ℝ) (k : Fin 4) :
    Integrable (fun v => ClmA2LowerPoly.Y_k T η τ eB rivals eA wA t x b q k v) μ := by
  unfold ClmA2LowerPoly.Y_k
  refine integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    integrable_finset_sum _ fun r _ => ?_
  split_ifs
  · exact integrable_Y_ijr T η τ eB rivals eA wA t x b q i j r
  · exact integrable_zero _ _ _

private lemma isProbabilityMeasure_uniformUnitMeasure : IsProbabilityMeasure uniformUnitMeasure := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · simp [Real.volume_Icc]
  · simp [Real.volume_Icc]

private lemma isProbabilityMeasure_keyMeasureWithPhantom (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasureWithPhantom V) := by
  haveI : IsProbabilityMeasure uniformUnitMeasure := isProbabilityMeasure_uniformUnitMeasure
  haveI : IsProbabilityMeasure (keyMeasure V) := by dsimp [keyMeasure]; infer_instance
  dsimp [keyMeasureWithPhantom]
  infer_instance

private lemma equiv_fin_eq_of_lt_iff {V : Type*} [Fintype V] {m : ℕ} (e₁ e₂ : V ≃ Fin m)
    (h : ∀ j i : V, e₁ j < e₁ i ↔ e₂ j < e₂ i) : e₁ = e₂ := by
  apply Equiv.ext; intro i; apply Fin.ext
  have hcard : ∀ e : V ≃ Fin m, (Finset.univ.filter (fun j => e j < e i)).card = (e i).val := by
    intro e
    have hbij : (Finset.univ.filter (fun j => e j < e i)).card = (Finset.Iio (e i)).card := by
      refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
      · intro j hj; simpa using hj
      · intro j₁ _ j₂ _ heq; exact e.injective heq
      · intro k hk; exact ⟨e.symm k, by simpa using hk, e.apply_symm_apply k⟩
    rw [hbij, Fin.card_Iio]
  rw [← hcard e₁, ← hcard e₂]
  congr 1; ext j; simp [h j i]

private lemma measurable_keyClassOfKey : Measurable keyClassOfKey := by
  unfold keyClassOfKey
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        measurable_const))

private lemma permanentOrderOfKeys_eq_iff {V : Type*} [Fintype V]
    (θ : V → ℝ) (π : PermanentOrder V) :
    permanentOrderOfKeys θ = π ↔
      (∀ j i : V,
        (θ j < θ i ∨ (θ j = θ i ∧ Fintype.equivFin V j < Fintype.equivFin V i)) ↔
          π.rank j < π.rank i) ∧
      (∀ i : V, keyClassOfKey (θ i) = π.keyClass i) := by
  let e₀ := Fintype.equivFin V
  have hlt_iff : ∀ j i : V,
      (permanentOrderOfKeys θ).rank j < (permanentOrderOfKeys θ).rank i ↔
        (θ j < θ i ∨ (θ j = θ i ∧ e₀ j < e₀ i)) := by
    intro j i
    let f : V → Lex (ℝ × Fin (Fintype.card V)) := fun v => toLex (θ v, e₀ v)
    have h_inj : Function.Injective f := fun a b hab =>
      e₀.injective (Prod.ext_iff.mp (ofLex.injective hab)).2
    letI : LinearOrder V := LinearOrder.lift' f h_inj
    let iso : Fin (Fintype.card V) ≃o V := monoEquivOfFin V rfl
    change iso.symm j < iso.symm i ↔ _
    rw [iso.symm.lt_iff_lt]
    change f j < f i ↔ _
    exact Prod.Lex.lt_iff
  constructor
  · rintro rfl
    exact ⟨fun j i => (hlt_iff j i).symm, fun _ => rfl⟩
  · rintro ⟨hrank, hcls⟩
    have hrk : (permanentOrderOfKeys θ).rank = π.rank :=
      equiv_fin_eq_of_lt_iff _ _ fun j i => (hlt_iff j i).trans (hrank j i)
    have hkc : (permanentOrderOfKeys θ).keyClass = π.keyClass := funext hcls
    cases hπ₀ : permanentOrderOfKeys θ
    cases π
    simp_all

private lemma measurable_permanentOrderOfKeys (V : Type*) [Fintype V] :
    Measurable (permanentOrderOfKeys (V := V)) := by
  refine measurable_to_countable' fun π => ?_
  have hset :
      permanentOrderOfKeys (V := V) ⁻¹' {π} =
        (⋂ j : V, ⋂ i : V,
          if π.rank j < π.rank i then
            {θ : V → ℝ | θ j < θ i ∨ (θ j = θ i ∧ Fintype.equivFin V j < Fintype.equivFin V i)}
          else
            {θ : V → ℝ | θ j < θ i ∨ (θ j = θ i ∧ Fintype.equivFin V j < Fintype.equivFin V i)}ᶜ) ∩
        (⋂ i : V, (fun θ : V → ℝ => keyClassOfKey (θ i)) ⁻¹' {π.keyClass i}) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      permanentOrderOfKeys_eq_iff]
    refine and_congr_left' (forall₂_congr fun j i => ?_)
    split_ifs with h <;> simp [h]
  rw [hset]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun i => ?_
    have hbase : MeasurableSet
        {θ : V → ℝ | θ j < θ i ∨ (θ j = θ i ∧ Fintype.equivFin V j < Fintype.equivFin V i)} := by
      have h1 : MeasurableSet {θ : V → ℝ | θ j < θ i} :=
        measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
      have h2 : MeasurableSet
          {θ : V → ℝ | θ j = θ i ∧ Fintype.equivFin V j < Fintype.equivFin V i} := by
        by_cases he : Fintype.equivFin V j < Fintype.equivFin V i
        · simpa [he] using measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)
        · simp [he]
      exact h1.union h2
    split_ifs
    · exact hbase
    · exact hbase.compl
  · exact MeasurableSet.iInter fun i =>
      (measurable_keyClassOfKey.comp (measurable_pi_apply i)) (measurableSet_singleton _)

private lemma measurable_extendedPermanentOrder (V : Type*) [Fintype V] :
    Measurable (fun p : (V → ℝ) × ℝ => extendedPermanentOrder p.1 p.2) := by
  have hext : Measurable (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) := by
    refine measurable_pi_lambda _ fun r => ?_
    cases r with
    | base v => exact (measurable_pi_apply v).comp measurable_fst
    | phantom => exact measurable_snd
  exact (measurable_permanentOrderOfKeys (WithPhantom V)).comp hext

private lemma measurable_rivalIndicatorWithPhantom {V : Type*} [Fintype V]
    (a : WithPhantom V) (i : V) :
    Measurable (fun p : (V → ℝ) × ℝ =>
      rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 a i) := by
  cases a with
  | base j =>
    have hf : Measurable (fun π : PermanentOrder V =>
        open Classical in if π.precedes j i then (1 : Fin 2) else 0) :=
      measurable_of_countable _
    have heq : (fun p : (V → ℝ) × ℝ =>
        rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 (.base j) i) =
        (fun π : PermanentOrder V =>
          open Classical in if π.precedes j i then (1 : Fin 2) else 0) ∘
          permanentOrderOfKeys ∘ Prod.fst := by
      funext p
      simp only [Function.comp_apply, rivalIndicatorWithPhantom, rivalPrecedes]
    rw [heq]
    exact hf.comp ((measurable_permanentOrderOfKeys V).comp measurable_fst)
  | phantom =>
    have hset : MeasurableSet {p : (V → ℝ) × ℝ | p.2 < p.1 i} :=
      measurableSet_lt measurable_snd ((measurable_pi_apply i).comp measurable_fst)
    exact Measurable.ite hset measurable_const measurable_const

private lemma integrable_comp_of_finite {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Finite β] {μ : Measure α} [IsFiniteMeasure μ]
    {g : α → β} (hg : Measurable g) (f : β → ℝ) :
    Integrable (fun a => f (g a)) μ := by
  have hmeas : AEStronglyMeasurable (fun a => f (g a)) μ :=
    ((measurable_of_countable f).comp hg).aestronglyMeasurable
  cases isEmpty_or_nonempty β with
  | inl _ =>
    exact Integrable.of_bound hmeas 0 (Filter.Eventually.of_forall fun a => isEmptyElim (g a))
  | inr _ =>
    haveI := Fintype.ofFinite β
    obtain ⟨b₀, _, hb₀⟩ :=
      Finset.exists_max_image Finset.univ (fun b => ‖f b‖) Finset.univ_nonempty
    exact Integrable.of_bound hmeas ‖f b₀‖
      (Filter.Eventually.of_forall fun a => hb₀ (g a) (Finset.mem_univ _))

private lemma integrable_outer_key {V : Type*} [Fintype V] (i_self : V)
    (F : PermanentOrder V → PermanentOrder (WithPhantom V) → (WithPhantom V → Fin 2) → ℝ) :
    Integrable (fun p : (V → ℝ) × ℝ =>
      F (permanentOrderOfKeys p.1) (extendedPermanentOrder p.1 p.2)
        (fun R => rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 R i_self))
      (keyMeasureWithPhantom V) := by
  haveI := isProbabilityMeasure_keyMeasureWithPhantom V
  let g : (V → ℝ) × ℝ →
      PermanentOrder V × PermanentOrder (WithPhantom V) × (WithPhantom V → Fin 2) :=
    fun p => (permanentOrderOfKeys p.1, extendedPermanentOrder p.1 p.2,
      fun R => rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 R i_self)
  have hg : Measurable g :=
    ((measurable_permanentOrderOfKeys V).comp measurable_fst).prodMk
      ((measurable_extendedPermanentOrder V).prodMk
        (measurable_pi_lambda _ fun R => measurable_rivalIndicatorWithPhantom R i_self))
  exact integrable_comp_of_finite hg (fun s => F s.1 s.2.1 s.2.2)

/-! ### Section 5: Expected (law-level) lower bound (Part 2) -/

private lemma alg1PredMass_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) (π : PermanentOrder V) (i_self : V) :
    0 ≤ alg1PredMass d π i_self ∧ alg1PredMass d π i_self + d i_self ≤ 1 := by
  rcases hd with ⟨hd_nn, hd_sum⟩
  unfold alg1PredMass
  constructor
  · refine Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact hd_nn j
    · exact le_rfl
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i_self)]
    simp only [lt_irrefl, ↓reduceIte, zero_add]
    have hle : ∑ j ∈ Finset.univ.erase i_self, (if π.rank j < π.rank i_self then d j else 0) ≤
        ∑ j ∈ Finset.univ.erase i_self, d j := by
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · exact le_rfl
      · exact hd_nn j
    have htot : d i_self + ∑ j ∈ Finset.univ.erase i_self, d j = 1 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i_self), hd_sum]
    linarith

private lemma alg1PredMass_affine {V : Type*} [Fintype V]
    (d₀ d₁ : V → ℝ) (lam : ℝ) (π : PermanentOrder V) (i_self : V) :
    alg1PredMass (fun u => (1 - lam) * d₀ u + lam * d₁ u) π i_self =
      (1 - lam) * alg1PredMass d₀ π i_self + lam * alg1PredMass d₁ π i_self := by
  unfold alg1PredMass
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

private lemma integral_add_sub_add_const {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ]
    {f₁ f₂ f₃ : α → ℝ} (s c : ℝ)
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    (∫ a, (f₁ a + f₂ a - s * f₃ a + c) ∂μ) =
      (∫ a, f₁ a ∂μ) + (∫ a, f₂ a ∂μ) - s * (∫ a, f₃ a ∂μ) + c := by
  have h12 : Integrable (fun a => f₁ a + f₂ a) μ := h₁.add h₂
  have h3s : Integrable (fun a => s * f₃ a) μ := h₃.const_mul s
  have h123 : Integrable (fun a => f₁ a + f₂ a - s * f₃ a) μ := h12.sub h3s
  have e1 : (∫ a, (f₁ a + f₂ a - s * f₃ a + c) ∂μ) =
      (∫ a, (f₁ a + f₂ a - s * f₃ a) ∂μ) + ∫ _ : α, c ∂μ :=
    integral_add h123 (integrable_const c)
  have e2 : (∫ a, (f₁ a + f₂ a - s * f₃ a) ∂μ) =
      (∫ a, (f₁ a + f₂ a) ∂μ) - ∫ a, s * f₃ a ∂μ :=
    integral_sub h12 h3s
  have e3 : (∫ a, (f₁ a + f₂ a) ∂μ) = (∫ a, f₁ a ∂μ) + ∫ a, f₂ a ∂μ :=
    integral_add h₁ h₂
  have e4 : (∫ a, s * f₃ a ∂μ) = s * ∫ a, f₃ a ∂μ := integral_const_mul s f₃
  have e5 : (∫ _ : α, c ∂μ) = c := by rw [integral_const, probReal_univ, one_smul]
  rw [e1, e2, e3, e4, e5]

private lemma part2_expected
    (T : CostTable) (hT : T.Valid)
    (γ f η : ℝ) (hη : 0 ≤ η)
    (t : Fin 2 → ℝ) (ht0 : ∀ i, 0 ≤ t i)
    (b : Fin 2 → ℝ) (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1)
    (X lam : ℝ) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (q : Fin 2 → ℝ) (hq : ClmA2LowerPoly.IsExposureEdge t q)
    {V : Type*} [Fintype V] [DecidableEq V] (i_self : V)
    (d : Fin 2 → V → ℝ) (hd : ∀ i, d i ∈ stdSimplex ℝ V) (hdt : ∀ i, d i i_self = t i)
    (B : WithPhantom V)
    (wA : Fin 2 → WithPhantom V → ℝ)
    (hwA : ∀ i, ClmA2LowerPoly.IsRivalDist (rivalsOf i_self) (wA i))
    (ν : PermanentOrder (WithPhantom V) → Measure ℝ)
    (hν_prob : ∀ πExt, IsProbabilityMeasure (ν πExt))
    (hν_supp : ∀ πExt, ∀ᵐ v ∂(ν πExt), v ∈ Set.Icc (0 : ℝ) 1) :
    let t_lam : ℝ := (1 - lam) * t 0 + lam * t 1
    let b_lam : ℝ := (1 - lam) * b 0 + lam * b 1
    let s_lam : ℝ := 1 - b_lam
    let d_lam : V → ℝ := fun u => (1 - lam) * d 0 u + lam * d 1 u
    let q_lam : ℝ := (1 - lam) * q 0 + lam * q 1
    let Z_lam : PermanentOrder V → ℝ → ℝ :=
      fun π => smoothedControl t_lam (alg1PredMass d_lam π i_self) η
    (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
      (ClmA2LowerPoly.expY_k T η i_self d B wA t b q ν k +
       ClmA2LowerPoly.A_k γ f T t b q k X)) ≤
    lawTestValueWithGamma γ T i_self d_lam Z_lam q_lam X ν b_lam s_lam 1 B -
      f * t_lam * (1 - X) := by
  intro t_lam b_lam s_lam d_lam q_lam Z_lam
  haveI : IsProbabilityMeasure (keyMeasureWithPhantom V) :=
    isProbabilityMeasure_keyMeasureWithPhantom V
  set wA_lam : WithPhantom V → ℝ := fun R => (1 - lam) * wA 0 R + lam * wA 1 R
  have hwA_lam_nn : ∀ R ∈ rivalsOf i_self, 0 ≤ wA_lam R := fun R hR => by
    have h0 := (hwA 0).1 R hR
    have h1 := (hwA 1).1 R hR
    have hl0 := hlam.1; have hl1 := hlam.2
    dsimp [wA_lam]; nlinarith
  have hwA_lam_sum : ∑ R ∈ rivalsOf i_self, wA_lam R = 1 := by
    dsimp only [wA_lam]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (hwA 0).2, (hwA 1).2]
    ring
  have hd_lam_self : d_lam i_self = t_lam := by
    dsimp only [d_lam, t_lam]; rw [hdt 0, hdt 1]
  set qNew_lam : ℝ := exposureUpdate q_lam t_lam 1
  set C_A : ℝ := ∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam * ClmA2LowerPoly.A_k γ f T t b q k X
  set C_R : ℝ := (-γ) * b_lam - T.evalBaseline q_lam * X +
    s_lam * T.evalBaseline qNew_lam * indepCoverageUpdate X t_lam 1 - f * t_lam * (1 - X)
  let innerY : Fin 4 → (V → ℝ) × ℝ → ℝ := fun k p =>
    let π := permanentOrderOfKeys p.1
    let πExt := extendedPermanentOrder p.1 p.2
    let x : Fin 2 → ℝ := fun i => alg1PredMass (d i) π i_self
    let eB : Fin 2 := rivalIndicatorWithPhantom π p.1 p.2 B i_self
    let eA : WithPhantom V → Fin 2 := fun R => rivalIndicatorWithPhantom π p.1 p.2 R i_self
    ∫ v : ℝ, ClmA2LowerPoly.Y_k T η (π.keyClass i_self) eB (rivalsOf i_self) eA wA t x b q k v
      ∂(ν πExt)
  let innerGain : (V → ℝ) × ℝ → ℝ := fun p =>
    ∫ v : ℝ, Z_lam (permanentOrderOfKeys p.1) (1 - v) ∂(ν (extendedPermanentOrder p.1 p.2))
  let innerOld : WithPhantom V → (V → ℝ) × ℝ → ℝ := fun R p =>
    let π := permanentOrderOfKeys p.1
    ∫ v : ℝ, T.eval (π.keyClass i_self) (rivalIndicatorWithPhantom π p.1 p.2 R i_self) q_lam v
      ∂(ν (extendedPermanentOrder p.1 p.2))
  let innerPost : (V → ℝ) × ℝ → ℝ := fun p =>
    let π := permanentOrderOfKeys p.1
    ∫ v : ℝ,
      posteriorOp (alg1PredMass d_lam π i_self) t_lam (Z_lam π) 1
        (fun u => T.eval (π.keyClass i_self)
          (rivalIndicatorWithPhantom π p.1 p.2 B i_self) qNew_lam u) v
      ∂(ν (extendedPermanentOrder p.1 p.2))
  have hinner : ∀ p : (V → ℝ) × ℝ,
      (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam * innerY k p) + C_A ≤
        innerGain p + (∑ R ∈ rivalsOf i_self, wA_lam R * innerOld R p) -
          s_lam * innerPost p + C_R := by
    intro p
    set π := permanentOrderOfKeys p.1
    set πExt := extendedPermanentOrder p.1 p.2
    haveI : IsProbabilityMeasure (ν πExt) := hν_prob πExt
    set x : Fin 2 → ℝ := fun i => alg1PredMass (d i) π i_self
    set eA : WithPhantom V → Fin 2 := fun R => rivalIndicatorWithPhantom π p.1 p.2 R i_self
    have hx : ∀ i : Fin 2, 0 ≤ x i ∧ x i + t i ≤ 1 := fun i => by
      have hb' := alg1PredMass_bounds (hd i) π i_self
      rw [hdt i] at hb'
      exact hb'
    have hx_lam : alg1PredMass d_lam π i_self = (1 - lam) * x 0 + lam * x 1 :=
      alg1PredMass_affine (d 0) (d 1) lam π i_self
    have hiY : ∀ k : Fin 4, Integrable
        (fun v => ClmA2LowerPoly.Y_k T η (π.keyClass i_self) (eA B)
          (rivalsOf i_self) eA wA t x b q k v) (ν πExt) :=
      fun k => integrable_Y_k T η (π.keyClass i_self) (eA B) (rivalsOf i_self) eA wA t x b q k
    have hiGain : Integrable (fun v => Z_lam π (1 - v)) (ν πExt) :=
      integrable_smoothedControl_one_sub t_lam (alg1PredMass d_lam π i_self) η
    have hiOld : ∀ R : WithPhantom V,
        Integrable (fun v => T.eval (π.keyClass i_self) (eA R) q_lam v) (ν πExt) :=
      fun R => integrable_costTable_eval_comp T (π.keyClass i_self) (eA R) q_lam continuous_id
    have hiPost : Integrable (fun v =>
        posteriorOp (alg1PredMass d_lam π i_self) t_lam (Z_lam π) 1
          (fun u => T.eval (π.keyClass i_self) (eA B) qNew_lam u) v) (ν πExt) :=
      integrable_posteriorOp_eval T (π.keyClass i_self) (eA B) qNew_lam
        (alg1PredMass d_lam π i_self) t_lam 1
        (continuous_smoothedControl t_lam (alg1PredMass d_lam π i_self) η)
    have hiLHS : Integrable (fun v =>
        (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
          ClmA2LowerPoly.Y_k T η (π.keyClass i_self) (eA B)
            (rivalsOf i_self) eA wA t x b q k v) + C_A) (ν πExt) :=
      (integrable_finset_sum _ fun k _ => (hiY k).const_mul _).add (integrable_const C_A)
    have hiOldSum : Integrable (fun v =>
        ∑ R ∈ rivalsOf i_self, wA_lam R * T.eval (π.keyClass i_self) (eA R) q_lam v) (ν πExt) :=
      integrable_finset_sum _ fun R _ => (hiOld R).const_mul _
    have hiRHS : Integrable (fun v =>
        Z_lam π (1 - v) +
          (∑ R ∈ rivalsOf i_self, wA_lam R * T.eval (π.keyClass i_self) (eA R) q_lam v) -
          s_lam * posteriorOp (alg1PredMass d_lam π i_self) t_lam (Z_lam π) 1
            (fun u => T.eval (π.keyClass i_self) (eA B) qNew_lam u) v + C_R) (ν πExt) :=
      ((hiGain.add hiOldSum).sub (hiPost.const_mul s_lam)).add (integrable_const C_R)
    have hae : ∀ᵐ v ∂(ν πExt),
        (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
          ClmA2LowerPoly.Y_k T η (π.keyClass i_self) (eA B)
            (rivalsOf i_self) eA wA t x b q k v) + C_A ≤
        Z_lam π (1 - v) +
          (∑ R ∈ rivalsOf i_self, wA_lam R * T.eval (π.keyClass i_self) (eA R) q_lam v) -
          s_lam * posteriorOp (alg1PredMass d_lam π i_self) t_lam (Z_lam π) 1
            (fun u => T.eval (π.keyClass i_self) (eA B) qNew_lam u) v + C_R := by
      filter_upwards [hν_supp πExt] with v hv
      have h1 := part1_pointwise T hT γ f η hη t ht0 b hb X lam hlam q hq
        (π.keyClass i_self) (eA B) x hx (rivalsOf i_self) eA wA hwA v hv
      dsimp only at h1
      have hsplit :
          (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
            (ClmA2LowerPoly.Y_k T η (π.keyClass i_self) (eA B)
              (rivalsOf i_self) eA wA t x b q k v +
             ClmA2LowerPoly.A_k γ f T t b q k X)) =
          (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
            ClmA2LowerPoly.Y_k T η (π.keyClass i_self) (eA B)
              (rivalsOf i_self) eA wA t x b q k v) + C_A := by
        dsimp only [C_A]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      have hrew := sum_w_localScore_eq (rivalsOf i_self) wA_lam hwA_lam_sum γ f T
        (π.keyClass i_self) eA (eA B) (alg1PredMass d_lam π i_self) t_lam (Z_lam π)
        q_lam X b_lam v
      rw [hsplit] at h1
      change _ ≤ (∑ R ∈ rivalsOf i_self, wA_lam R *
        localScoreWithGamma γ T (π.keyClass i_self) (eA R) (eA B)
          ((1 - lam) * x 0 + lam * x 1) t_lam
          (smoothedControl t_lam ((1 - lam) * x 0 + lam * x 1) η)
          q_lam X b_lam (1 - b_lam) 1 v) - f * t_lam * (1 - X) at h1
      rw [← hx_lam] at h1
      change _ ≤ (∑ R ∈ rivalsOf i_self, wA_lam R *
        localScoreWithGamma γ T (π.keyClass i_self) (eA R) (eA B)
          (alg1PredMass d_lam π i_self) t_lam (Z_lam π)
          q_lam X b_lam (1 - b_lam) 1 v) - f * t_lam * (1 - X) at h1
      rw [hrew] at h1
      exact h1
    have hmono := integral_mono_ae hiLHS hiRHS hae
    have hLHS_eq :
        (∫ v, ((∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
          ClmA2LowerPoly.Y_k T η (π.keyClass i_self) (eA B)
            (rivalsOf i_self) eA wA t x b q k v) + C_A) ∂(ν πExt)) =
        (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam * innerY k p) + C_A := by
      rw [integral_add (integrable_finset_sum _ fun k _ => (hiY k).const_mul _)
            (integrable_const C_A),
          integral_const, probReal_univ, one_smul,
          integral_finset_sum _ (fun k _ => (hiY k).const_mul _)]
      congr 1
      exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    have hRHS_eq :
        (∫ v, (Z_lam π (1 - v) +
          (∑ R ∈ rivalsOf i_self, wA_lam R * T.eval (π.keyClass i_self) (eA R) q_lam v) -
          s_lam * posteriorOp (alg1PredMass d_lam π i_self) t_lam (Z_lam π) 1
            (fun u => T.eval (π.keyClass i_self) (eA B) qNew_lam u) v + C_R) ∂(ν πExt)) =
        innerGain p + (∑ R ∈ rivalsOf i_self, wA_lam R * innerOld R p) -
          s_lam * innerPost p + C_R := by
      have h0_raw := integral_add_sub_add_const s_lam C_R hiGain hiOldSum hiPost
      have h0 :
          (∫ v, (Z_lam π (1 - v) +
            (∑ R ∈ rivalsOf i_self, wA_lam R * T.eval (π.keyClass i_self) (eA R) q_lam v) -
            s_lam * posteriorOp (alg1PredMass d_lam π i_self) t_lam (Z_lam π) 1
              (fun u => T.eval (π.keyClass i_self) (eA B) qNew_lam u) v + C_R) ∂(ν πExt)) =
          innerGain p +
            (∫ v, (∑ R ∈ rivalsOf i_self, wA_lam R * T.eval (π.keyClass i_self) (eA R) q_lam v)
              ∂(ν πExt)) -
            s_lam * innerPost p + C_R := h0_raw
      have hsum_eq :
          (∫ v, (∑ R ∈ rivalsOf i_self, wA_lam R * T.eval (π.keyClass i_self) (eA R) q_lam v)
            ∂(ν πExt)) =
          ∑ R ∈ rivalsOf i_self, wA_lam R * innerOld R p := by
        have hs := integral_finset_sum (rivalsOf i_self)
          (fun R _ => (hiOld R).const_mul (wA_lam R))
        exact hs.trans (Finset.sum_congr rfl fun R _ =>
          integral_const_mul (wA_lam R) (fun v => T.eval (π.keyClass i_self) (eA R) q_lam v))
      rw [h0, hsum_eq]
    rwa [hLHS_eq, hRHS_eq] at hmono
  -- Outer integrability via `integrable_outer_key`
  have hoY : ∀ k : Fin 4, Integrable (innerY k) (keyMeasureWithPhantom V) := fun k =>
    integrable_outer_key i_self fun π πExt eA =>
      ∫ v : ℝ, ClmA2LowerPoly.Y_k T η (π.keyClass i_self) (eA B) (rivalsOf i_self) eA wA t
        (fun i => alg1PredMass (d i) π i_self) b q k v ∂(ν πExt)
  have hoGain : Integrable innerGain (keyMeasureWithPhantom V) :=
    integrable_outer_key i_self fun π πExt _ => ∫ v : ℝ, Z_lam π (1 - v) ∂(ν πExt)
  have hoOld : ∀ R : WithPhantom V, Integrable (innerOld R) (keyMeasureWithPhantom V) := fun R =>
    integrable_outer_key i_self fun π πExt eA =>
      ∫ v : ℝ, T.eval (π.keyClass i_self) (eA R) q_lam v ∂(ν πExt)
  have hoPost : Integrable innerPost (keyMeasureWithPhantom V) :=
    integrable_outer_key i_self fun π πExt eA =>
      ∫ v : ℝ, posteriorOp (alg1PredMass d_lam π i_self) t_lam (Z_lam π) 1
        (fun u => T.eval (π.keyClass i_self) (eA B) qNew_lam u) v ∂(ν πExt)
  have hoOldSum : Integrable
      (fun p => ∑ R ∈ rivalsOf i_self, wA_lam R * innerOld R p) (keyMeasureWithPhantom V) :=
    integrable_finset_sum _ fun R _ => (hoOld R).const_mul _
  have hoLHS : Integrable
      (fun p => (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam * innerY k p) + C_A)
      (keyMeasureWithPhantom V) :=
    (integrable_finset_sum _ fun k _ => (hoY k).const_mul _).add (integrable_const C_A)
  have hoRHS : Integrable
      (fun p => innerGain p + (∑ R ∈ rivalsOf i_self, wA_lam R * innerOld R p) -
        s_lam * innerPost p + C_R)
      (keyMeasureWithPhantom V) :=
    ((hoGain.add hoOldSum).sub (hoPost.const_mul s_lam)).add (integrable_const C_R)
  have houter := integral_mono hoLHS hoRHS hinner
  have hoLHS_eq :
      (∫ p, ((∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam * innerY k p) + C_A)
        ∂(keyMeasureWithPhantom V)) =
      ∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
        (ClmA2LowerPoly.expY_k T η i_self d B wA t b q ν k +
         ClmA2LowerPoly.A_k γ f T t b q k X) := by
    rw [integral_add (integrable_finset_sum _ fun k _ => (hoY k).const_mul _)
          (integrable_const C_A),
        integral_const, probReal_univ, one_smul,
        integral_finset_sum _ (fun k _ => (hoY k).const_mul _)]
    dsimp only [C_A]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
    change ClmA2LowerPoly.psi 3 k.1 lam * ClmA2LowerPoly.expY_k T η i_self d B wA t b q ν k +
      ClmA2LowerPoly.psi 3 k.1 lam * ClmA2LowerPoly.A_k γ f T t b q k X = _
    ring
  have hoRHS_eq :
      (∫ p, (innerGain p + (∑ R ∈ rivalsOf i_self, wA_lam R * innerOld R p) -
        s_lam * innerPost p + C_R) ∂(keyMeasureWithPhantom V)) =
      lawExpectedGain Z_lam ν +
        (∑ R ∈ rivalsOf i_self, wA_lam R * lawRivalExpectedCost T q_lam i_self ν R) -
        s_lam * lawPosteriorExpectedCost T q_lam i_self d_lam Z_lam ν 1 B + C_R := by
    have h0_raw := integral_add_sub_add_const s_lam C_R hoGain hoOldSum hoPost
    have h0 :
        (∫ p, (innerGain p + (∑ R ∈ rivalsOf i_self, wA_lam R * innerOld R p) -
          s_lam * innerPost p + C_R) ∂(keyMeasureWithPhantom V)) =
        lawExpectedGain Z_lam ν +
          (∫ p, (∑ R ∈ rivalsOf i_self, wA_lam R * innerOld R p) ∂(keyMeasureWithPhantom V)) -
          s_lam * (∫ p, innerPost p ∂(keyMeasureWithPhantom V)) + C_R := h0_raw
    have hsum_eq :
        (∫ p, (∑ R ∈ rivalsOf i_self, wA_lam R * innerOld R p) ∂(keyMeasureWithPhantom V)) =
        ∑ R ∈ rivalsOf i_self, wA_lam R * lawRivalExpectedCost T q_lam i_self ν R := by
      have hs := integral_finset_sum (rivalsOf i_self)
        (fun R _ => (hoOld R).const_mul (wA_lam R))
      exact hs.trans (Finset.sum_congr rfl fun R _ =>
        integral_const_mul (wA_lam R) (innerOld R))
    have hpost_eq : (∫ p, innerPost p ∂(keyMeasureWithPhantom V)) =
        lawPosteriorExpectedCost T q_lam i_self d_lam Z_lam ν 1 B := by
      unfold lawPosteriorExpectedCost
      dsimp only [innerPost, qNew_lam]
      simp only [hd_lam_self]
    rw [h0, hsum_eq, hpost_eq]
  rw [hoLHS_eq, hoRHS_eq] at houter
  have hr_ne : (rivalsOf i_self).Nonempty :=
    ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
  have hsup : (∑ R ∈ rivalsOf i_self, wA_lam R * lawRivalExpectedCost T q_lam i_self ν R) ≤
      (rivalsOf i_self).sup' hr_ne (fun A => lawRivalExpectedCost T q_lam i_self ν A) := by
    calc
      (∑ R ∈ rivalsOf i_self, wA_lam R * lawRivalExpectedCost T q_lam i_self ν R)
        ≤ ∑ R ∈ rivalsOf i_self, wA_lam R *
            (rivalsOf i_self).sup' hr_ne (fun A => lawRivalExpectedCost T q_lam i_self ν A) :=
          Finset.sum_le_sum fun R hR =>
            mul_le_mul_of_nonneg_left (Finset.le_sup' _ hR) (hwA_lam_nn R hR)
      _ = (rivalsOf i_self).sup' hr_ne (fun A => lawRivalExpectedCost T q_lam i_self ν A) := by
          rw [← Finset.sum_mul, hwA_lam_sum, one_mul]
  have htv : lawTestValueWithGamma γ T i_self d_lam Z_lam q_lam X ν b_lam s_lam 1 B -
      f * t_lam * (1 - X) =
      lawExpectedGain Z_lam ν +
        (rivalsOf i_self).sup' hr_ne (fun A => lawRivalExpectedCost T q_lam i_self ν A) -
        s_lam * lawPosteriorExpectedCost T q_lam i_self d_lam Z_lam ν 1 B + C_R := by
    unfold lawTestValueWithGamma testValueFromExpWithGamma
    dsimp only [C_R, qNew_lam, s_lam]
    rw [hd_lam_self]
    ring
  rw [htv]
  linarith

/-! ### Section 6: Affineness across exposure edges (Part 3) -/

private lemma strip_exposureUpdate_affine {t q₀ q₁ : Fin 2 → ℝ}
    (hstrip : ClmA2LowerPoly.IsExposureStrip t q₀ q₁)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (j : Fin 2) :
    exposureUpdate ((1 - ξ) * q₀ j + ξ * q₁ j) (t j) 1 =
      (1 - ξ) * exposureUpdate (q₀ j) (t j) 1 + ξ * exposureUpdate (q₁ j) (t j) 1 := by
  have ht_eq : (1 - ξ) * t j + ξ * t j = t j := by ring
  have hside : (q₀ j + t j ≤ maxExposure ∧ q₁ j + t j ≤ maxExposure) ∨
      (maxExposure ≤ q₀ j + t j ∧ maxExposure ≤ q₁ j + t j) := by
    rcases hstrip.2.2 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl ⟨h0 j, h1 j⟩
    · exact Or.inr ⟨h0 j, h1 j⟩
  have h := exposureUpdate_one_affine hξ hside
  rwa [ht_eq] at h

private lemma strip_isExposureEdge {t q₀ q₁ : Fin 2 → ℝ}
    (hstrip : ClmA2LowerPoly.IsExposureStrip t q₀ q₁)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    ClmA2LowerPoly.IsExposureEdge t (fun j => (1 - ξ) * q₀ j + ξ * q₁ j) := by
  have hupd := strip_exposureUpdate_affine hstrip hξ
  rcases hstrip with ⟨⟨m, hm0, hm1⟩, ⟨mNew, hmN0, hmN1⟩, hside⟩
  refine ⟨⟨m, fun j => convex_comb_mem_Icc (hm0 j) (hm1 j) hξ⟩,
    ⟨mNew, fun j => ?_⟩, ?_⟩
  · rw [hupd j]
    exact convex_comb_mem_Icc (hmN0 j) (hmN1 j) hξ
  · rcases hξ with ⟨hξ0, hξ1⟩
    rcases hside with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left; intro j; have := h0 j; have := h1 j; dsimp only; nlinarith
    · right; intro j; have := h0 j; have := h1 j; dsimp only; nlinarith

private lemma Y_k_affine (T : CostTable) (η : ℝ) (τ : Fin 4) (eB : Fin 2)
    {Rival : Type*} (rivals : Finset Rival) (eA : Rival → Fin 2) (wA : Fin 2 → Rival → ℝ)
    (t x b q₀ q₁ : Fin 2 → ℝ) (hstrip : ClmA2LowerPoly.IsExposureStrip t q₀ q₁)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (k : Fin 4) (v : ℝ) :
    ClmA2LowerPoly.Y_k T η τ eB rivals eA wA t x b (fun j => (1 - ξ) * q₀ j + ξ * q₁ j) k v =
      (1 - ξ) * ClmA2LowerPoly.Y_k T η τ eB rivals eA wA t x b q₀ k v +
        ξ * ClmA2LowerPoly.Y_k T η τ eB rivals eA wA t x b q₁ k v := by
  have hupd := strip_exposureUpdate_affine hstrip hξ
  rcases hstrip with ⟨⟨m, hm0, hm1⟩, ⟨mNew, hmN0, hmN1⟩, _⟩
  have hY : ∀ i j r : Fin 2,
      ClmA2LowerPoly.Y_ijr T η τ eB rivals eA wA t x b
          (fun j' => (1 - ξ) * q₀ j' + ξ * q₁ j') i j r v =
        (1 - ξ) * ClmA2LowerPoly.Y_ijr T η τ eB rivals eA wA t x b q₀ i j r v +
          ξ * ClmA2LowerPoly.Y_ijr T η τ eB rivals eA wA t x b q₁ i j r v := by
    intro i j r
    unfold ClmA2LowerPoly.Y_ijr
    dsimp only
    have hold : (∑ R ∈ rivals, wA i R * T.eval τ (eA R) ((1 - ξ) * q₀ j + ξ * q₁ j) v) =
        (1 - ξ) * (∑ R ∈ rivals, wA i R * T.eval τ (eA R) (q₀ j) v) +
          ξ * (∑ R ∈ rivals, wA i R * T.eval τ (eA R) (q₁ j) v) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [costTable_eval_affine T τ (eA R) (hm0 j) (hm1 j) hξ v]
      ring
    have hG : (fun u => T.eval τ eB (exposureUpdate ((1 - ξ) * q₀ j + ξ * q₁ j) (t j) 1) u) =
        fun u => (1 - ξ) * T.eval τ eB (exposureUpdate (q₀ j) (t j) 1) u +
          ξ * T.eval τ eB (exposureUpdate (q₁ j) (t j) 1) u := by
      funext u
      rw [hupd j]
      exact costTable_eval_affine T τ eB (hmN0 j) (hmN1 j) hξ u
    rw [hold, hG, posteriorOp_affine_G]
    ring
  unfold ClmA2LowerPoly.Y_k
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · exact hY i j r
  · ring

private lemma A_k_affine (γ f : ℝ) (T : CostTable) (t b q₀ q₁ : Fin 2 → ℝ)
    (hstrip : ClmA2LowerPoly.IsExposureStrip t q₀ q₁)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (k : Fin 4) (X : ℝ) :
    ClmA2LowerPoly.A_k γ f T t b (fun j => (1 - ξ) * q₀ j + ξ * q₁ j) k X =
      (1 - ξ) * ClmA2LowerPoly.A_k γ f T t b q₀ k X +
        ξ * ClmA2LowerPoly.A_k γ f T t b q₁ k X := by
  have hupd := strip_exposureUpdate_affine hstrip hξ
  rcases hstrip with ⟨⟨m, hm0, hm1⟩, ⟨mNew, hmN0, hmN1⟩, _⟩
  unfold ClmA2LowerPoly.A_k
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · unfold ClmA2LowerPoly.A_ijr
    dsimp only
    rw [costTable_evalBaseline_affine T (hm0 j) (hm1 j) hξ, hupd j,
        costTable_evalBaseline_affine T (hmN0 j) (hmN1 j) hξ]
    ring
  · ring

private lemma expY_k_affine {V : Type*} [Fintype V] [DecidableEq V]
    (T : CostTable) (η : ℝ) (i_self : V) (d : Fin 2 → V → ℝ)
    (B : WithPhantom V) (wA : Fin 2 → WithPhantom V → ℝ)
    (t b q₀ q₁ : Fin 2 → ℝ) (hstrip : ClmA2LowerPoly.IsExposureStrip t q₀ q₁)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1)
    (ν : PermanentOrder (WithPhantom V) → Measure ℝ)
    (hν_prob : ∀ πExt, IsProbabilityMeasure (ν πExt)) (k : Fin 4) :
    ClmA2LowerPoly.expY_k T η i_self d B wA t b
        (fun j => (1 - ξ) * q₀ j + ξ * q₁ j) ν k =
      (1 - ξ) * ClmA2LowerPoly.expY_k T η i_self d B wA t b q₀ ν k +
        ξ * ClmA2LowerPoly.expY_k T η i_self d B wA t b q₁ ν k := by
  let g : (Fin 2 → ℝ) → (V → ℝ) × ℝ → ℝ := fun q p =>
    let π := permanentOrderOfKeys p.1
    let πExt := extendedPermanentOrder p.1 p.2
    let x : Fin 2 → ℝ := fun i => alg1PredMass (d i) π i_self
    let eB : Fin 2 := rivalIndicatorWithPhantom π p.1 p.2 B i_self
    let eA : WithPhantom V → Fin 2 := fun R => rivalIndicatorWithPhantom π p.1 p.2 R i_self
    ∫ v : ℝ, ClmA2LowerPoly.Y_k T η (π.keyClass i_self) eB (rivalsOf i_self) eA wA t x b q k v
      ∂(ν πExt)
  have hinner : ∀ p : (V → ℝ) × ℝ,
      g (fun j => (1 - ξ) * q₀ j + ξ * q₁ j) p = (1 - ξ) * g q₀ p + ξ * g q₁ p := by
    intro p
    haveI : IsProbabilityMeasure (ν (extendedPermanentOrder p.1 p.2)) := hν_prob _
    dsimp only [g]
    have hfun : (fun v => ClmA2LowerPoly.Y_k T η ((permanentOrderOfKeys p.1).keyClass i_self)
        (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i_self)
        (rivalsOf i_self)
        (fun R => rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 R i_self)
        wA t (fun i => alg1PredMass (d i) (permanentOrderOfKeys p.1) i_self) b
        (fun j => (1 - ξ) * q₀ j + ξ * q₁ j) k v) =
      fun v =>
        (1 - ξ) * ClmA2LowerPoly.Y_k T η ((permanentOrderOfKeys p.1).keyClass i_self)
          (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i_self)
          (rivalsOf i_self)
          (fun R => rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 R i_self)
          wA t (fun i => alg1PredMass (d i) (permanentOrderOfKeys p.1) i_self) b q₀ k v +
        ξ * ClmA2LowerPoly.Y_k T η ((permanentOrderOfKeys p.1).keyClass i_self)
          (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i_self)
          (rivalsOf i_self)
          (fun R => rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 R i_self)
          wA t (fun i => alg1PredMass (d i) (permanentOrderOfKeys p.1) i_self) b q₁ k v := by
      funext v
      exact Y_k_affine T η _ _ _ _ wA t _ b q₀ q₁ hstrip hξ k v
    rw [hfun,
        integral_add ((integrable_Y_k _ _ _ _ _ _ _ _ _ _ _ _).const_mul _)
          ((integrable_Y_k _ _ _ _ _ _ _ _ _ _ _ _).const_mul _),
        integral_const_mul, integral_const_mul]
  have hg_int : ∀ q : Fin 2 → ℝ, Integrable (g q) (keyMeasureWithPhantom V) := fun q =>
    integrable_outer_key i_self fun π πExt eA =>
      ∫ v : ℝ, ClmA2LowerPoly.Y_k T η (π.keyClass i_self) (eA B) (rivalsOf i_self) eA wA t
        (fun i => alg1PredMass (d i) π i_self) b q k v ∂(ν πExt)
  change (∫ p, g (fun j => (1 - ξ) * q₀ j + ξ * q₁ j) p ∂(keyMeasureWithPhantom V)) =
    (1 - ξ) * (∫ p, g q₀ p ∂(keyMeasureWithPhantom V)) +
      ξ * (∫ p, g q₁ p ∂(keyMeasureWithPhantom V))
  simp_rw [hinner]
  rw [integral_add ((hg_int q₀).const_mul _) ((hg_int q₁).const_mul _),
      integral_const_mul, integral_const_mul]

end Proof_clm_a2_lower_poly

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_a2_lower_poly (h_lem_4_2 : S_lem_4_2) (h_lem_7_1 : S_lem_7_1) (h_clm_a1_tilted_old_rival : S_clm_a1_tilted_old_rival) (h_clm_a2_exposure_strips : S_clm_a2_exposure_strips) : S_clm_a2_lower_poly := by
  have _ := h_lem_4_2
  have _ := h_lem_7_1
  have _ := h_clm_a1_tilted_old_rival
  have _ := h_clm_a2_exposure_strips
  intro T hT γ f η _hf hη t ht0 _ht01 _ht1 b hb X lam hlam
  refine ⟨?_, ?_, ?_⟩
  · intro q hq τ eB x hx Rival rivals _hrivals eA wA hwA v hv
    exact Proof_clm_a2_lower_poly.part1_pointwise T hT γ f η hη t ht0 b hb X lam hlam
      q hq τ eB x hx rivals eA wA hwA v hv
  · intro q hq V _ _ i_self d hd hdt B _hB wA hwA ν hν_prob hν_supp
    exact Proof_clm_a2_lower_poly.part2_expected T hT γ f η hη t ht0 b hb X lam hlam
      q hq i_self d hd hdt B wA hwA ν hν_prob hν_supp
  · intro q₀ q₁ hstrip ξ hξ
    refine ⟨Proof_clm_a2_lower_poly.strip_isExposureEdge hstrip hξ, ?_, ?_⟩
    · intro τ eB x Rival rivals eA wA v
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Proof_clm_a2_lower_poly.Y_k_affine T η τ eB rivals eA wA t x b q₀ q₁ hstrip hξ k v,
          Proof_clm_a2_lower_poly.A_k_affine γ f T t b q₀ q₁ hstrip hξ k X]
      ring
    · intro V _ _ i_self d B wA ν hν_prob _hν_supp
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Proof_clm_a2_lower_poly.expY_k_affine T η i_self d B wA t b q₀ q₁ hstrip hξ ν hν_prob k,
          Proof_clm_a2_lower_poly.A_k_affine γ f T t b q₀ q₁ hstrip hξ k X]
      ring

end UL
