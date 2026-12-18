import UL.Stmt.clm_c_grid_compression
import UL.Stmt.lem_7_1
set_option autoImplicit false

namespace UL

namespace Proof_clm_c_grid_compression_Race2

/-! ### Basic scale and mesh bounds -/

private lemma encE_pos : (0 : ℝ) < (encE : ℝ) := by
  norm_num [encE]

private lemma meshPoint_mem_Icc {m : ℕ} (hm : m ≤ meshN) :
    meshPoint m ∈ Set.Icc (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < (meshN : ℝ) := by norm_num [meshN]
  have hm' : (m : ℝ) ≤ (meshN : ℝ) := Nat.cast_le.mpr hm
  exact ⟨div_nonneg (Nat.cast_nonneg m) hN.le, (div_le_one hN).mpr hm'⟩

/-! ### Divisibility and integer lattice points -/

private lemma gcd_commonDivisor_dvd {T₀ T₁ u₀ u₁ : ℕ}
    (hdvd : ((T₁ : ℤ) - (T₀ : ℤ)) ∣ ((u₀ : ℤ) - (u₁ : ℤ))) :
    let d := ClmCGridCompression.commonDivisor T₀ T₁ u₀ u₁
    d ∣ u₀ ∧ d ∣ u₁ ∧
      ((T₁ : ℤ) - (T₀ : ℤ)) * (d : ℤ) ∣ ((u₀ : ℤ) - (u₁ : ℤ)) := by
  intro d
  have hd_left : (d : ℤ) ∣ (u₀ : ℤ) := Int.gcd_dvd_left _ _
  have hd_right :
      (d : ℤ) ∣ (Int.gcd (u₁ : ℤ) (((u₀ : ℤ) - (u₁ : ℤ)) / ((T₁ : ℤ) - (T₀ : ℤ))) : ℤ) :=
    Int.gcd_dvd_right _ _
  have h1 : (d : ℤ) ∣ (u₁ : ℤ) := hd_right.trans (Int.gcd_dvd_left _ _)
  have h2 : (d : ℤ) ∣ (((u₀ : ℤ) - (u₁ : ℤ)) / ((T₁ : ℤ) - (T₀ : ℤ))) :=
    hd_right.trans (Int.gcd_dvd_right _ _)
  refine ⟨Int.natCast_dvd_natCast.mp hd_left, Int.natCast_dvd_natCast.mp h1, ?_⟩
  exact Int.mul_dvd_of_dvd_ediv hdvd h2

private lemma endpointIntPos_diff_dvd {K T₀ T₁ wFirst₀ wFirst₁ u₀ u₁ : ℕ}
    (hT₀₁ : T₀ < T₁) (hT₁ : T₁ ≤ encE)
    (htot₀ : wFirst₀ + u₀ = K * (encE - T₀))
    (htot₁ : wFirst₁ + u₁ = K * (encE - T₁))
    (hdvd : ((T₁ : ℤ) - (T₀ : ℤ)) ∣ ((u₀ : ℤ) - (u₁ : ℤ)))
    (hd : 0 < ClmCGridCompression.commonDivisor T₀ T₁ u₀ u₁)
    (firstPred : Bool) (g : ℕ) :
    ((T₁ : ℤ) - (T₀ : ℤ)) ∣
      ((ClmCGridCompression.endpointIntPos wFirst₁ u₁
          (ClmCGridCompression.commonDivisor T₀ T₁ u₀ u₁) firstPred g : ℤ) -
       (ClmCGridCompression.endpointIntPos wFirst₀ u₀
          (ClmCGridCompression.commonDivisor T₀ T₁ u₀ u₁) firstPred g : ℤ)) := by
  set d := ClmCGridCompression.commonDivisor T₀ T₁ u₀ u₁
  obtain ⟨hdu₀, hdu₁, hmul⟩ := gcd_commonDivisor_dvd hdvd
  have hmul' : (d : ℤ) * ((T₁ : ℤ) - (T₀ : ℤ)) ∣ ((u₀ : ℤ) - (u₁ : ℤ)) := by
    rwa [mul_comm]
  have hdvd_div : ((T₁ : ℤ) - (T₀ : ℤ)) ∣ (((u₀ : ℤ) - (u₁ : ℤ)) / (d : ℤ)) :=
    Int.dvd_ediv_of_mul_dvd hmul'
  have hu0_eq : (u₀ : ℤ) = (d : ℤ) * ((u₀ / d : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdu₀).symm
  have hu1_eq : (u₁ : ℤ) = (d : ℤ) * ((u₁ / d : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdu₁).symm
  have hd_ne : (d : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hd.ne'
  have hquot_eq : ((u₀ : ℤ) - (u₁ : ℤ)) / (d : ℤ) = ((u₀ / d : ℕ) : ℤ) - ((u₁ / d : ℕ) : ℤ) := by
    rw [hu0_eq, hu1_eq, ← mul_sub, Int.mul_ediv_cancel_left _ hd_ne]
  have hdvd_u_step : ((T₁ : ℤ) - (T₀ : ℤ)) ∣ (((u₁ / d : ℕ) : ℤ) - ((u₀ / d : ℕ) : ℤ)) := by
    rw [← neg_sub ((u₀ / d : ℕ) : ℤ) ((u₁ / d : ℕ) : ℤ)]
    exact dvd_neg.mpr (hquot_eq ▸ hdvd_div)
  have hdvd_wFirst : ((T₁ : ℤ) - (T₀ : ℤ)) ∣ ((wFirst₁ : ℤ) - (wFirst₀ : ℤ)) := by
    have hsub0 : ((encE - T₀ : ℕ) : ℤ) = (encE : ℤ) - (T₀ : ℤ) :=
      Int.ofNat_sub (hT₀₁.le.trans hT₁)
    have hsub1 : ((encE - T₁ : ℕ) : ℤ) = (encE : ℤ) - (T₁ : ℤ) :=
      Int.ofNat_sub hT₁
    have h0 : (wFirst₀ : ℤ) + (u₀ : ℤ) = (K : ℤ) * ((encE : ℤ) - (T₀ : ℤ)) := by
      rw [← hsub0]; exact_mod_cast htot₀
    have h1 : (wFirst₁ : ℤ) + (u₁ : ℤ) = (K : ℤ) * ((encE : ℤ) - (T₁ : ℤ)) := by
      rw [← hsub1]; exact_mod_cast htot₁
    have hdiff : (wFirst₁ : ℤ) - (wFirst₀ : ℤ) =
        -(K : ℤ) * ((T₁ : ℤ) - (T₀ : ℤ)) + ((u₀ : ℤ) - (u₁ : ℤ)) := by linarith
    rw [hdiff]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_refl _) _) hdvd
  cases firstPred
  · simp only [ClmCGridCompression.endpointIntPos, Bool.false_eq_true, ↓reduceIte, zero_add,
      Nat.cast_mul]
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left hdvd_u_step _
  · simp only [ClmCGridCompression.endpointIntPos, ↓reduceIte, Nat.cast_add, Nat.cast_mul]
    have hrew : ((wFirst₁ : ℤ) + ((u₁ / d : ℕ) : ℤ) * (g : ℤ)) -
        ((wFirst₀ : ℤ) + ((u₀ / d : ℕ) : ℤ) * (g : ℤ)) =
        ((wFirst₁ : ℤ) - (wFirst₀ : ℤ)) + (((u₁ / d : ℕ) : ℤ) - ((u₀ / d : ℕ) : ℤ)) * (g : ℤ) := by
      ring
    rw [hrew]
    exact dvd_add hdvd_wFirst (dvd_mul_of_dvd_left hdvd_u_step _)

private lemma endpointIntPos_le {wFirst u d g : ℕ} (firstPred : Bool) (hg : g ≤ d) :
    ClmCGridCompression.endpointIntPos wFirst u d firstPred g ≤ wFirst + u := by
  have hmul : (u / d) * g ≤ u :=
    (Nat.mul_le_mul_left (u / d) hg).trans (Nat.div_mul_le_self u d)
  unfold ClmCGridCompression.endpointIntPos
  cases firstPred <;> simp <;> omega

private lemma pathMass_bounds {K T₀ T₁ wFirst₀ wFirst₁ u₀ u₁ d g : ℕ}
    (hK : 0 < K) (hT₀₁ : T₀ < T₁) (hT₁ : T₁ ≤ encE)
    (htot₀ : wFirst₀ + u₀ = K * (encE - T₀))
    (htot₁ : wFirst₁ + u₁ = K * (encE - T₁))
    (firstPred : Bool) (hg : g ≤ d) {t : ℝ}
    (ht : t ∈ Set.Icc ((T₀ : ℝ) / (encE : ℝ)) ((T₁ : ℝ) / (encE : ℝ))) :
    0 ≤ ClmCGridCompression.pathMass K T₀ T₁ wFirst₀ wFirst₁ u₀ u₁ d firstPred g t ∧
      ClmCGridCompression.pathMass K T₀ T₁ wFirst₀ wFirst₁ u₀ u₁ d firstPred g t ≤ 1 - t := by
  have hE : (0 : ℝ) < (encE : ℝ) := encE_pos
  have hK' : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hS : (0 : ℝ) < ((encE * K : ℕ) : ℝ) := by
    rw [Nat.cast_mul]; exact mul_pos hE hK'
  have ht01 : (T₀ : ℝ) / (encE : ℝ) < (T₁ : ℝ) / (encE : ℝ) :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hT₀₁) hE
  have hden : 0 < (T₁ : ℝ) / (encE : ℝ) - (T₀ : ℝ) / (encE : ℝ) := sub_pos.mpr ht01
  set lam := ClmCGridCompression.segLambda T₀ T₁ t
  have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr ht.1) hden.le
  have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith [ht.2])
  have h1mlam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  have hlam_t : (1 - lam) * ((T₀ : ℝ) / (encE : ℝ)) + lam * ((T₁ : ℝ) / (encE : ℝ)) = t := by
    dsimp [lam, ClmCGridCompression.segLambda]
    rw [one_sub_div hden.ne', div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      div_eq_iff hden.ne']
    ring
  have hx0_le_nat : ClmCGridCompression.endpointIntPos wFirst₀ u₀ d firstPred g ≤
      K * (encE - T₀) := htot₀ ▸ endpointIntPos_le firstPred hg
  have hx1_le_nat : ClmCGridCompression.endpointIntPos wFirst₁ u₁ d firstPred g ≤
      K * (encE - T₁) := htot₁ ▸ endpointIntPos_le firstPred hg
  have hx0_le : (ClmCGridCompression.endpointIntPos wFirst₀ u₀ d firstPred g : ℝ) ≤
      ((encE * K : ℕ) : ℝ) * (1 - (T₀ : ℝ) / (encE : ℝ)) := by
    have h1 : (ClmCGridCompression.endpointIntPos wFirst₀ u₀ d firstPred g : ℝ) ≤
        ((K * (encE - T₀) : ℕ) : ℝ) := Nat.cast_le.mpr hx0_le_nat
    have h2 : ((K * (encE - T₀) : ℕ) : ℝ) =
        ((encE * K : ℕ) : ℝ) * (1 - (T₀ : ℝ) / (encE : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_sub (hT₀₁.le.trans hT₁), Nat.cast_mul,
        mul_sub, mul_sub, mul_one, mul_comm (encE : ℝ) (K : ℝ), mul_assoc,
        mul_div_cancel₀ _ hE.ne']
    linarith
  have hx1_le : (ClmCGridCompression.endpointIntPos wFirst₁ u₁ d firstPred g : ℝ) ≤
      ((encE * K : ℕ) : ℝ) * (1 - (T₁ : ℝ) / (encE : ℝ)) := by
    have h1 : (ClmCGridCompression.endpointIntPos wFirst₁ u₁ d firstPred g : ℝ) ≤
        ((K * (encE - T₁) : ℕ) : ℝ) := Nat.cast_le.mpr hx1_le_nat
    have h2 : ((K * (encE - T₁) : ℕ) : ℝ) =
        ((encE * K : ℕ) : ℝ) * (1 - (T₁ : ℝ) / (encE : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_sub hT₁, Nat.cast_mul,
        mul_sub, mul_sub, mul_one, mul_comm (encE : ℝ) (K : ℝ), mul_assoc,
        mul_div_cancel₀ _ hE.ne']
    linarith
  unfold ClmCGridCompression.pathMass
  dsimp only
  change 0 ≤ ((1 - lam) * _ + lam * _) / _ ∧ ((1 - lam) * _ + lam * _) / _ ≤ 1 - t
  refine ⟨div_nonneg (add_nonneg (mul_nonneg h1mlam (Nat.cast_nonneg _))
    (mul_nonneg hlam0 (Nat.cast_nonneg _))) hS.le, ?_⟩
  rw [div_le_iff₀ hS]
  have hcomb :
      (1 - lam) * (ClmCGridCompression.endpointIntPos wFirst₀ u₀ d firstPred g : ℝ) +
      lam * (ClmCGridCompression.endpointIntPos wFirst₁ u₁ d firstPred g : ℝ) ≤
      (1 - lam) * (((encE * K : ℕ) : ℝ) * (1 - (T₀ : ℝ) / (encE : ℝ))) +
      lam * (((encE * K : ℕ) : ℝ) * (1 - (T₁ : ℝ) / (encE : ℝ))) :=
    add_le_add (mul_le_mul_of_nonneg_left hx0_le h1mlam)
      (mul_le_mul_of_nonneg_left hx1_le hlam0)
  have hrhs :
      (1 - lam) * (((encE * K : ℕ) : ℝ) * (1 - (T₀ : ℝ) / (encE : ℝ))) +
      lam * (((encE * K : ℕ) : ℝ) * (1 - (T₁ : ℝ) / (encE : ℝ))) =
      (1 - t) * ((encE * K : ℕ) : ℝ) := by
    calc
      _ = (1 - ((1 - lam) * ((T₀ : ℝ) / (encE : ℝ)) + lam * ((T₁ : ℝ) / (encE : ℝ)))) *
          ((encE * K : ℕ) : ℝ) := by ring
      _ = (1 - t) * ((encE * K : ℕ) : ℝ) := by rw [hlam_t]
  exact hcomb.trans hrhs.le

private lemma pathMass_convex_comb {K T₀ T₁ wFirst₀ wFirst₁ u₀ u₁ d s s₀ s₁ : ℕ}
    (firstPred : Bool) {α₀ α₁ : ℝ}
    (hα : α₀ + α₁ = 1) (hs_eq : α₀ * (s₀ : ℝ) + α₁ * (s₁ : ℝ) = (s : ℝ)) (t : ℝ) :
    α₀ * ClmCGridCompression.pathMass K T₀ T₁ wFirst₀ wFirst₁ u₀ u₁ d firstPred s₀ t +
      α₁ * ClmCGridCompression.pathMass K T₀ T₁ wFirst₀ wFirst₁ u₀ u₁ d firstPred s₁ t =
      ClmCGridCompression.pathMass K T₀ T₁ wFirst₀ wFirst₁ u₀ u₁ d firstPred s t := by
  have hend : ∀ w u : ℕ,
      α₀ * (ClmCGridCompression.endpointIntPos w u d firstPred s₀ : ℝ) +
      α₁ * (ClmCGridCompression.endpointIntPos w u d firstPred s₁ : ℝ) =
      (ClmCGridCompression.endpointIntPos w u d firstPred s : ℝ) := by
    intro w u
    unfold ClmCGridCompression.endpointIntPos
    simp only [Nat.cast_add, Nat.cast_mul]
    set b : ℝ := ((if firstPred then w else 0 : ℕ) : ℝ)
    calc
      α₀ * (b + ((u / d : ℕ) : ℝ) * (s₀ : ℝ)) + α₁ * (b + ((u / d : ℕ) : ℝ) * (s₁ : ℝ))
        = (α₀ + α₁) * b + ((u / d : ℕ) : ℝ) * (α₀ * (s₀ : ℝ) + α₁ * (s₁ : ℝ)) := by ring
      _ = b + ((u / d : ℕ) : ℝ) * (s : ℝ) := by rw [hα, hs_eq, one_mul]
  have h0 := hend wFirst₀ u₀
  have h1 := hend wFirst₁ u₁
  unfold ClmCGridCompression.pathMass
  dsimp only
  set lam := ClmCGridCompression.segLambda T₀ T₁ t
  set S : ℝ := ((encE * K : ℕ) : ℝ)
  calc
    α₀ * (((1 - lam) * (ClmCGridCompression.endpointIntPos wFirst₀ u₀ d firstPred s₀ : ℝ) +
        lam * (ClmCGridCompression.endpointIntPos wFirst₁ u₁ d firstPred s₀ : ℝ)) / S) +
      α₁ * (((1 - lam) * (ClmCGridCompression.endpointIntPos wFirst₀ u₀ d firstPred s₁ : ℝ) +
        lam * (ClmCGridCompression.endpointIntPos wFirst₁ u₁ d firstPred s₁ : ℝ)) / S)
      = ((1 - lam) * (α₀ * (ClmCGridCompression.endpointIntPos wFirst₀ u₀ d firstPred s₀ : ℝ) +
          α₁ * (ClmCGridCompression.endpointIntPos wFirst₀ u₀ d firstPred s₁ : ℝ)) +
        lam * (α₀ * (ClmCGridCompression.endpointIntPos wFirst₁ u₁ d firstPred s₀ : ℝ) +
          α₁ * (ClmCGridCompression.endpointIntPos wFirst₁ u₁ d firstPred s₁ : ℝ))) / S := by ring
    _ = ((1 - lam) * (ClmCGridCompression.endpointIntPos wFirst₀ u₀ d firstPred s : ℝ) +
        lam * (ClmCGridCompression.endpointIntPos wFirst₁ u₁ d firstPred s : ℝ)) / S := by
      rw [h0, h1]

private lemma pathMass_int_at_T {K T₀ T₁ wFirst₀ wFirst₁ u₀ u₁ g T : ℕ}
    (hT₀₁ : T₀ < T₁) (hT₁ : T₁ ≤ encE)
    (htot₀ : wFirst₀ + u₀ = K * (encE - T₀))
    (htot₁ : wFirst₁ + u₁ = K * (encE - T₁))
    (firstPred : Bool)
    (hg : g ≤ ClmCGridCompression.commonDivisor T₀ T₁ u₀ u₁)
    (hdiv : ((T₁ : ℤ) - (T₀ : ℤ)) ∣
      ((ClmCGridCompression.endpointIntPos wFirst₁ u₁
          (ClmCGridCompression.commonDivisor T₀ T₁ u₀ u₁) firstPred g : ℤ) -
       (ClmCGridCompression.endpointIntPos wFirst₀ u₀
          (ClmCGridCompression.commonDivisor T₀ T₁ u₀ u₁) firstPred g : ℤ)))
    (hT₀ : T₀ ≤ T) (hT : T ≤ T₁) :
    ∃ p : ℕ, p ≤ K * (encE - T) ∧
      (p : ℝ) / ((encE * K : ℕ) : ℝ) =
        ClmCGridCompression.pathMass K T₀ T₁ wFirst₀ wFirst₁ u₀ u₁
          (ClmCGridCompression.commonDivisor T₀ T₁ u₀ u₁) firstPred g ((T : ℝ) / (encE : ℝ)) := by
  set d := ClmCGridCompression.commonDivisor T₀ T₁ u₀ u₁
  set e₀ := ClmCGridCompression.endpointIntPos wFirst₀ u₀ d firstPred g
  set e₁ := ClmCGridCompression.endpointIntPos wFirst₁ u₁ d firstPred g
  obtain ⟨q, hq⟩ := hdiv
  set pz : ℤ := (e₀ : ℤ) + q * ((T : ℤ) - (T₀ : ℤ))
  have hdt_pos : (0 : ℤ) < (T₁ : ℤ) - (T₀ : ℤ) := by omega
  have hlin_z : ((T₁ : ℤ) - (T₀ : ℤ)) * pz =
      ((T₁ : ℤ) - (T : ℤ)) * (e₀ : ℤ) + ((T : ℤ) - (T₀ : ℤ)) * (e₁ : ℤ) := by
    have he1 : (e₁ : ℤ) = (e₀ : ℤ) + ((T₁ : ℤ) - (T₀ : ℤ)) * q := by linarith
    dsimp [pz]
    rw [he1]
    ring
  have hpz_nn : 0 ≤ pz := by
    have h1 : (0 : ℤ) ≤ (T₁ : ℤ) - (T : ℤ) := by omega
    have h2 : (0 : ℤ) ≤ (T : ℤ) - (T₀ : ℤ) := by omega
    have hprod_nn : 0 ≤ ((T₁ : ℤ) - (T₀ : ℤ)) * pz := by
      rw [hlin_z]
      exact add_nonneg (mul_nonneg h1 (Int.natCast_nonneg e₀))
        (mul_nonneg h2 (Int.natCast_nonneg e₁))
    exact nonneg_of_mul_nonneg_right hprod_nn hdt_pos
  have he0_le : (e₀ : ℤ) ≤ (K : ℤ) * ((encE : ℤ) - (T₀ : ℤ)) := by
    have hnat : e₀ ≤ K * (encE - T₀) := htot₀ ▸ endpointIntPos_le firstPred hg
    have hcast : (e₀ : ℤ) ≤ ((K * (encE - T₀) : ℕ) : ℤ) := Int.ofNat_le.mpr hnat
    rwa [Nat.cast_mul, Int.ofNat_sub (hT₀₁.le.trans hT₁)] at hcast
  have he1_le : (e₁ : ℤ) ≤ (K : ℤ) * ((encE : ℤ) - (T₁ : ℤ)) := by
    have hnat : e₁ ≤ K * (encE - T₁) := htot₁ ▸ endpointIntPos_le firstPred hg
    have hcast : (e₁ : ℤ) ≤ ((K * (encE - T₁) : ℕ) : ℤ) := Int.ofNat_le.mpr hnat
    rwa [Nat.cast_mul, Int.ofNat_sub hT₁] at hcast
  have hpz_le : pz ≤ (K : ℤ) * ((encE : ℤ) - (T : ℤ)) := by
    have h1 : (0 : ℤ) ≤ (T₁ : ℤ) - (T : ℤ) := by omega
    have h2 : (0 : ℤ) ≤ (T : ℤ) - (T₀ : ℤ) := by omega
    have hprod_le : ((T₁ : ℤ) - (T₀ : ℤ)) * pz ≤
        ((T₁ : ℤ) - (T₀ : ℤ)) * ((K : ℤ) * ((encE : ℤ) - (T : ℤ))) := by
      rw [hlin_z]
      calc
        ((T₁ : ℤ) - (T : ℤ)) * (e₀ : ℤ) + ((T : ℤ) - (T₀ : ℤ)) * (e₁ : ℤ)
          ≤ ((T₁ : ℤ) - (T : ℤ)) * ((K : ℤ) * ((encE : ℤ) - (T₀ : ℤ))) +
            ((T : ℤ) - (T₀ : ℤ)) * ((K : ℤ) * ((encE : ℤ) - (T₁ : ℤ))) :=
            add_le_add (mul_le_mul_of_nonneg_left he0_le h1) (mul_le_mul_of_nonneg_left he1_le h2)
        _ = ((T₁ : ℤ) - (T₀ : ℤ)) * ((K : ℤ) * ((encE : ℤ) - (T : ℤ))) := by ring
    exact le_of_mul_le_mul_left hprod_le hdt_pos
  refine ⟨pz.toNat, ?_, ?_⟩
  · have hcast : (pz.toNat : ℤ) = pz := Int.toNat_of_nonneg hpz_nn
    have hbound : (pz.toNat : ℤ) ≤ ((K * (encE - T) : ℕ) : ℤ) := by
      rw [hcast, Nat.cast_mul, Int.ofNat_sub (hT.trans hT₁)]
      exact hpz_le
    exact Int.ofNat_le.mp hbound
  · have hp_real : (pz.toNat : ℝ) = (pz : ℝ) := by
      rw [← Int.cast_natCast pz.toNat, Int.toNat_of_nonneg hpz_nn]
    have hlin_r : ((T₁ : ℝ) - (T₀ : ℝ)) * (pz : ℝ) =
        ((T₁ : ℝ) - (T : ℝ)) * (e₀ : ℝ) + ((T : ℝ) - (T₀ : ℝ)) * (e₁ : ℝ) := by
      have h := congrArg (Int.cast (R := ℝ)) hlin_z
      push_cast at h
      exact h
    have hE_ne : (encE : ℝ) ≠ 0 := encE_pos.ne'
    have hdt_ne : (T₁ : ℝ) - (T₀ : ℝ) ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hT₀₁)).ne'
    have hlam : ClmCGridCompression.segLambda T₀ T₁ ((T : ℝ) / (encE : ℝ)) =
        ((T : ℝ) - (T₀ : ℝ)) / ((T₁ : ℝ) - (T₀ : ℝ)) := by
      unfold ClmCGridCompression.segLambda
      rw [← sub_div, ← sub_div, div_eq_iff (div_ne_zero hdt_ne hE_ne), div_mul_div_comm,
        mul_comm ((T : ℝ) - (T₀ : ℝ)), ← div_mul_div_comm, div_self hdt_ne, one_mul]
    change (pz.toNat : ℝ) / ((encE * K : ℕ) : ℝ) =
      ((1 - ClmCGridCompression.segLambda T₀ T₁ ((T : ℝ) / (encE : ℝ))) * (e₀ : ℝ) +
        ClmCGridCompression.segLambda T₀ T₁ ((T : ℝ) / (encE : ℝ)) * (e₁ : ℝ)) /
        ((encE * K : ℕ) : ℝ)
    rw [hlam, hp_real]
    congr 1
    rw [one_sub_div hdt_ne, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      eq_div_iff hdt_ne]
    calc
      (pz : ℝ) * ((T₁ : ℝ) - (T₀ : ℝ))
        = ((T₁ : ℝ) - (T₀ : ℝ)) * (pz : ℝ) := by ring
      _ = ((T₁ : ℝ) - (T : ℝ)) * (e₀ : ℝ) + ((T : ℝ) - (T₀ : ℝ)) * (e₁ : ℝ) := hlin_r
      _ = ((T₁ : ℝ) - (T₀ : ℝ) - ((T : ℝ) - (T₀ : ℝ))) * (e₀ : ℝ) +
          ((T : ℝ) - (T₀ : ℝ)) * (e₁ : ℝ) := by ring

/-! ### Perspective convexity and concavity of `termY` -/

private noncomputable def persp (G : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 = 0 then 0 else p.1 * G (p.2 / p.1)

private lemma perspective_convexOn {G : ℝ → ℝ} (hG : ConvexOn ℝ (Set.Icc 0 1) G) :
    ConvexOn ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1} (persp G) := by
  refine ⟨?_, ?_⟩
  · intro p hp q hq a b ha hb _
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hp hq ⊢
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · intro p hp q hq a b ha hb _
    simp only [Set.mem_setOf_eq] at hp hq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, persp]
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
    persp G (p.1, p.1 * v - t * (1 - v) + p.2) +
    persp G (1 - p.1, (1 - p.1) * v + t * (1 - v))
  have hpersp := perspective_convexOn hG_conv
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
    dsimp [phi, postPair, persp]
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
    dsimp [phi, postPair, persp]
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

private lemma termY_weighted_lower_bound {Y : ℝ → ℝ} {α₀ α₁ x₀ x₁ x w₀' w₁' : ℝ}
    (hconc : α₀ * Y x₀ + α₁ * Y x₁ ≤ Y x)
    (hw₀₁ : w₀' ≤ α₀) (hw₁₁ : w₁' ≤ α₁) (hα : α₀ + α₁ = 1)
    (hY₀ : -1 ≤ Y x₀) (hY₁ : -1 ≤ Y x₁) :
    w₀' * Y x₀ + w₁' * Y x₁ - (1 - w₀' - w₁') ≤ Y x := by
  have h1 : 0 ≤ (α₀ - w₀') * (1 + Y x₀) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (α₁ - w₁') * (1 + Y x₁) := mul_nonneg (by linarith) (by linarith)
  have hid : w₀' * Y x₀ + w₁' * Y x₁ - (1 - w₀' - w₁') =
      (α₀ * Y x₀ + α₁ * Y x₁) - (α₀ - w₀') * (1 + Y x₀) - (α₁ - w₁') * (1 + Y x₁) +
      (α₀ + α₁ - 1) := by ring
  linarith

/-! ### Main assembly lemma -/

lemma main (h_lem_7_1 : S_lem_7_1) : S_clm_c_grid_compression := by
  clear h_lem_7_1
  intro K T₀ T₁ hK hT₀₁ hT₁ wFirst₀ wFirst₁ u₀ u₁ htot₀ htot₁ hdvd hd firstPred
    s s₀ s₁ hs hs₀ hs₁ hs₁_le hs₀₁ η c hη₀ hη_adm hc₀ hc₄ sᵣ hsᵣ F G
    hF hG_conv hG_slope hG_range τ bit m hm
  clear hη_adm
  dsimp only
  set d : ℕ := ClmCGridCompression.commonDivisor T₀ T₁ u₀ u₁
  set t₀ : ℝ := (T₀ : ℝ) / (encE : ℝ)
  set t₁ : ℝ := (T₁ : ℝ) / (encE : ℝ)
  set α₀ : ℝ := ((s₁ : ℝ) - (s : ℝ)) / ((s₁ : ℝ) - (s₀ : ℝ))
  set α₁ : ℝ := ((s : ℝ) - (s₀ : ℝ)) / ((s₁ : ℝ) - (s₀ : ℝ))
  set xPath : ℕ → ℝ → ℝ :=
    ClmCGridCompression.pathMass K T₀ T₁ wFirst₀ wFirst₁ u₀ u₁ d firstPred
  set xEnd₀ : ℕ → ℕ := ClmCGridCompression.endpointIntPos wFirst₀ u₀ d firstPred
  set xEnd₁ : ℕ → ℕ := ClmCGridCompression.endpointIntPos wFirst₁ u₁ d firstPred
  set tEnd : Fin 2 → ℝ := fun i => if i = 0 then t₀ else t₁
  set termY_at : Fin 2 → Fin 2 → ℝ → ℝ → ℝ := fun j r t x =>
    ClmCGridCompression.termY η c (sᵣ r) (F j τ false) (F j τ true) (G j τ bit)
      bit (meshPoint m) t x
  -- Basic parameter inequalities
  have hs01_pos : (0 : ℝ) < (s₁ : ℝ) - (s₀ : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hs₀₁)
  have hα₀ : 0 ≤ α₀ := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hs₁)) hs01_pos.le
  have hα₁ : 0 ≤ α₁ := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hs₀)) hs01_pos.le
  have hα_sum : α₀ + α₁ = 1 := by
    dsimp [α₀, α₁]
    rw [← add_div, div_eq_iff hs01_pos.ne']
    ring
  have hs_comb : α₀ * (s₀ : ℝ) + α₁ * (s₁ : ℝ) = (s : ℝ) := by
    dsimp [α₀, α₁]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hs01_pos.ne']
    ring
  have hE : (0 : ℝ) < (encE : ℝ) := encE_pos
  have ht0_nn : 0 ≤ t₀ := div_nonneg (Nat.cast_nonneg T₀) hE.le
  have ht01_le : t₀ ≤ t₁ := div_le_div_of_nonneg_right (Nat.cast_le.mpr hT₀₁.le) hE.le
  have ht1_le : t₁ ≤ 1 := (div_le_one hE).mpr (Nat.cast_le.mpr hT₁)
  have htEnd_mem : ∀ i : Fin 2, tEnd i ∈ Set.Icc t₀ t₁ := by
    intro i
    dsimp [tEnd]
    split_ifs
    · exact ⟨le_rfl, ht01_le⟩
    · exact ⟨ht01_le, le_rfl⟩
  have hv_mem : meshPoint m ∈ Set.Icc (0 : ℝ) 1 := meshPoint_mem_Icc hm
  have hs₀_le : s₀ ≤ d := hs₀.trans hs
  -- Path bounds and convex combination
  have hpaths : ∀ t ∈ Set.Icc t₀ t₁,
      0 ≤ xPath s₀ t ∧ xPath s₀ t ≤ 1 - t ∧
      0 ≤ xPath s₁ t ∧ xPath s₁ t ≤ 1 - t ∧
      0 ≤ xPath s t ∧ xPath s t ≤ 1 - t ∧
      α₀ * xPath s₀ t + α₁ * xPath s₁ t = xPath s t := by
    intro t ht
    have hb0 := pathMass_bounds hK hT₀₁ hT₁ htot₀ htot₁ firstPred hs₀_le ht
    have hb1 := pathMass_bounds hK hT₀₁ hT₁ htot₀ htot₁ firstPred hs₁_le ht
    have hbs := pathMass_bounds hK hT₀₁ hT₁ htot₀ htot₁ firstPred hs ht
    have hcomb := pathMass_convex_comb (K := K) (T₀ := T₀) (T₁ := T₁)
      (wFirst₀ := wFirst₀) (wFirst₁ := wFirst₁) (u₀ := u₀) (u₁ := u₁) (d := d)
      firstPred hα_sum hs_comb t
    exact ⟨hb0.1, hb0.2, hb1.1, hb1.2, hbs.1, hbs.2, hcomb⟩
  -- Divisibility and integer positions
  have hdiv₀ : ((T₁ : ℤ) - (T₀ : ℤ)) ∣ ((xEnd₁ s₀ : ℤ) - (xEnd₀ s₀ : ℤ)) :=
    endpointIntPos_diff_dvd hT₀₁ hT₁ htot₀ htot₁ hdvd hd firstPred s₀
  have hdiv₁ : ((T₁ : ℤ) - (T₀ : ℤ)) ∣ ((xEnd₁ s₁ : ℤ) - (xEnd₀ s₁ : ℤ)) :=
    endpointIntPos_diff_dvd hT₀₁ hT₁ htot₀ htot₁ hdvd hd firstPred s₁
  -- Concavity of termY_at
  have hconc : ∀ j r : Fin 2, ∀ t ∈ Set.Icc t₀ t₁,
      ConcaveOn ℝ (Set.Icc (0 : ℝ) (1 - t)) (termY_at j r t) := by
    intro j r t ht
    exact termY_concaveOn_x hη₀ (hsᵣ r).1 (hsᵣ r).2 hv_mem.1 hv_mem.2
      (ht0_nn.trans ht.1) (hG_conv j τ bit) (hG_slope j τ bit)
  -- Segment lower bound
  have hseg_lb : ∀ j r : Fin 2, ∀ t ∈ Set.Icc t₀ t₁,
      α₀ * termY_at j r t (xPath s₀ t) + α₁ * termY_at j r t (xPath s₁ t) ≤
        termY_at j r t (xPath s t) := by
    intro j r t ht
    obtain ⟨hx0l, hx0u, hx1l, hx1u, _, _, hxcomb⟩ := hpaths t ht
    have h := (hconc j r t ht).2 ⟨hx0l, hx0u⟩ ⟨hx1l, hx1u⟩ hα₀ hα₁ hα_sum
    simp only [smul_eq_mul] at h
    rwa [hxcomb] at h
  refine ⟨⟨hα₀, hα₁, hα_sum⟩, hpaths, ⟨hdiv₀, hdiv₁, ?_⟩, hconc, ?_, hseg_lb, ?_⟩
  · intro T hT₀ hT
    exact ⟨pathMass_int_at_T hT₀₁ hT₁ htot₀ htot₁ firstPred hs₀_le hdiv₀ hT₀ hT,
      pathMass_int_at_T hT₀₁ hT₁ htot₀ htot₁ firstPred hs₁_le hdiv₁ hT₀ hT⟩
  · intro i j r
    exact hseg_lb j r (tEnd i) (htEnd_mem i)
  · intro i j r w₀' w₁' _hw₀' hw₀'_le _hw₁' hw₁'_le
    have hti := htEnd_mem i
    obtain ⟨hx0l, hx0u, hx1l, hx1u, _, _, _⟩ := hpaths (tEnd i) hti
    have hY0 : -1 ≤ termY_at j r (tEnd i) (xPath s₀ (tEnd i)) :=
      termY_ge_neg_one hη₀ hc₀ hc₄ (hsᵣ r).1 (hsᵣ r).2 hv_mem.1 hv_mem.2
        (ht0_nn.trans hti.1) (hti.2.trans ht1_le) hx0l hx0u
        (hF j τ false _ hv_mem) (hF j τ true _ hv_mem) (hG_range j τ bit)
    have hY1 : -1 ≤ termY_at j r (tEnd i) (xPath s₁ (tEnd i)) :=
      termY_ge_neg_one hη₀ hc₀ hc₄ (hsᵣ r).1 (hsᵣ r).2 hv_mem.1 hv_mem.2
        (ht0_nn.trans hti.1) (hti.2.trans ht1_le) hx1l hx1u
        (hF j τ false _ hv_mem) (hF j τ true _ hv_mem) (hG_range j τ bit)
    exact termY_weighted_lower_bound (hseg_lb j r (tEnd i) hti) hw₀'_le hw₁'_le hα_sum hY0 hY1

end Proof_clm_c_grid_compression_Race2

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_c_grid_compression (h_lem_7_1 : S_lem_7_1) : S_clm_c_grid_compression :=
  Proof_clm_c_grid_compression_Race2.main h_lem_7_1

end UL
