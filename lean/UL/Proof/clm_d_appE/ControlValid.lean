import UL.Proof.clm_d_main.H2_MeshBridge
set_option autoImplicit false

/-! # Rational mesh controls are controls (converse of `isRationalControl_of_isControl`) -/

namespace UL.Proof_clm_d_appE

open Set UL.Proof_clm_d_main
open scoped Topology

/-- `IsControl` only depends on the values on `[0, 1]`. -/
lemma isControl_congr {t x : ℝ} {Z Z' : ℝ → ℝ} (h : ∀ r ∈ Icc (0 : ℝ) 1, Z' r = Z r)
    (hZ : IsControl t x Z) : IsControl t x Z' := by
  obtain ⟨⟨hc, haff⟩, h0, h1, hd, hl⟩ := hZ
  have hsub : ∀ k < meshN, Icc (meshPoint k) (meshPoint (k + 1)) ⊆ Icc (0 : ℝ) 1 := by
    intro k hk r hr
    simp only [meshPoint, meshN, Nat.cast_ofNat, mem_Icc] at hr hk ⊢
    have hk' : ((k + 1 : ℕ) : ℝ) ≤ 20 := by exact_mod_cast hk
    constructor
    · exact le_trans (by positivity) hr.1
    · linarith [hr.2]
  refine ⟨⟨hc.congr h, fun k hk => ?_⟩, ?_, ?_, fun k hk r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨a, b, hab⟩ := haff k hk
    exact ⟨a, b, fun r hr => (h r (hsub k hk hr)).trans (hab r hr)⟩
  · rw [h 0 ⟨le_rfl, zero_le_one⟩, h0]
  · rw [h 1 ⟨zero_le_one, le_rfl⟩, h1]
  · have he : Z' =ᶠ[𝓝 r] Z := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      exact h s (hsub k hk (Ioo_subset_Icc_self hs))
    rw [he.deriv_eq]
    exact hd k hk r hr
  · rw [h r hr]; exact hl r hr

lemma continuous_meshInterp (f : ℕ → ℝ) : Continuous (meshInterp f) := by
  unfold meshInterp
  fun_prop

theorem isControl_of_isRationalControl {t x : ℚ} {z : Fin 21 → ℚ}
    (h : ClmDMain.IsRationalControl t x z) :
    IsControl (t : ℝ) (x : ℝ) (ClmDMain.evalRationalControl z) := by
  refine isControl_congr (Z := ClmDControls.controlOfRatBreakpoints z)
    (fun r hr => evalRationalControl_eq z hr.1 hr.2) ?_
  obtain ⟨hz0, hz1, hs, hl⟩ := h
  have hval : ∀ (k : ℕ) (hk : k < 20) (r : ℝ), (k : ℝ) / 20 ≤ r → r ≤ ((k + 1 : ℕ) : ℝ) / 20 →
      ClmDControls.controlOfRatBreakpoints z r =
        (1 - (20 * r - (k : ℝ))) * (z ⟨k, by omega⟩ : ℝ) +
          (20 * r - (k : ℝ)) * (z ⟨k + 1, by omega⟩ : ℝ) := by
    intro k hk r h1 h2
    change meshInterp (fun j => if hj : j < 21 then (z ⟨j, hj⟩ : ℝ) else 0) r = _
    rw [meshInterp_on_Icc _ hk h1 h2]
    simp only [show k < 21 by omega, show k + 1 < 21 by omega, ↓reduceDIte]
  have hmp : ∀ k : ℕ, meshPoint k = (k : ℝ) / 20 := fun k => by simp [meshPoint, meshN]
  refine ⟨⟨(continuous_meshInterp _).continuousOn, fun k hk => ?_⟩, ?_, ?_, fun k hk r hr => ?_,
    fun r hr => ?_⟩
  · refine ⟨((z ⟨k + 1, by simp only [meshN] at hk; omega⟩ : ℝ) -
        (z ⟨k, by simp only [meshN] at hk; omega⟩ : ℝ)) * 20,
      (z ⟨k, by simp only [meshN] at hk; omega⟩ : ℝ) * (1 + k) -
        (z ⟨k + 1, by simp only [meshN] at hk; omega⟩ : ℝ) * k, fun r hr => ?_⟩
    rw [hmp, hmp] at hr
    rw [hval k hk r hr.1 hr.2]
    ring
  · have h0 := controlOfRatBreakpoints_at_fin z 0
    simp only [Fin.val_zero, Nat.cast_zero, zero_div] at h0
    rw [h0, hz0, Rat.cast_zero]
  · have h1 := controlOfRatBreakpoints_at_fin z ⟨20, by omega⟩
    norm_num at h1
    rw [h1, hz1]
  · have hk' : k < 20 := hk
    rw [hmp, hmp] at hr
    have hsk := hs ⟨k, hk'⟩
    have ha : HasDerivAt (ClmDControls.controlOfRatBreakpoints z)
        (((z ⟨k + 1, by omega⟩ : ℝ) - (z ⟨k, by omega⟩ : ℝ)) * 20) r := by
      have hlin : HasDerivAt (fun s : ℝ => ((z ⟨k + 1, by omega⟩ : ℝ) - (z ⟨k, by omega⟩ : ℝ)) * 20 * s +
          ((z ⟨k, by omega⟩ : ℝ) * (1 + k) - (z ⟨k + 1, by omega⟩ : ℝ) * k))
          (((z ⟨k + 1, by omega⟩ : ℝ) - (z ⟨k, by omega⟩ : ℝ)) * 20) r := by
        simpa using ((hasDerivAt_id r).const_mul
          (((z ⟨k + 1, by omega⟩ : ℝ) - (z ⟨k, by omega⟩ : ℝ)) * 20)).add_const
          ((z ⟨k, by omega⟩ : ℝ) * (1 + k) - (z ⟨k + 1, by omega⟩ : ℝ) * k)
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs'
      rw [hval k hk' s hs'.1.le hs'.2.le]
      ring
    rw [ha.deriv]
    have h1 := (Rat.cast_le (K := ℝ)).2 hsk.1
    have h2 := (Rat.cast_le (K := ℝ)).2 hsk.2
    push_cast at h1 h2
    exact ⟨h1, h2⟩
  · obtain ⟨k, hk, hk1, hk2⟩ : ∃ k : ℕ, k < 20 ∧ (k : ℝ) / 20 ≤ r ∧ r ≤ ((k + 1 : ℕ) : ℝ) / 20 := by
      rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
      · have h20 : 0 ≤ 20 * r := by linarith [hr.1]
        refine ⟨⌊20 * r⌋₊, ?_, ?_, ?_⟩
        · rw [Nat.floor_lt h20]; push_cast; linarith
        · linarith [Nat.floor_le h20]
        · have := Nat.lt_floor_add_one (20 * r)
          push_cast; linarith
    rw [hval k hk r hk1 hk2]
    have h1 := (Rat.cast_le (K := ℝ)).2 (hl ⟨k, by omega⟩)
    have h2 := (Rat.cast_le (K := ℝ)).2 (hl ⟨k + 1, by omega⟩)
    push_cast at h1 h2 hk2
    have w1 : 0 ≤ 20 * r - (k : ℝ) := by linarith
    have w0 : 0 ≤ 1 - (20 * r - (k : ℝ)) := by linarith
    have e1 := mul_le_mul_of_nonneg_left h1 w0
    have e2 := mul_le_mul_of_nonneg_left h2 w1
    have e3 : (t : ℝ) * r = (1 - (20 * r - (k : ℝ))) * ((t : ℝ) * ((k : ℝ) / 20)) +
        (20 * r - (k : ℝ)) * ((t : ℝ) * (((k : ℝ) + 1) / 20)) := by ring
    rw [e3]
    exact add_le_add e1 e2

end UL.Proof_clm_d_appE
