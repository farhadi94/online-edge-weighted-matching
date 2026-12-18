import UL.Proof.clm_v5.SoundSpec
set_option autoImplicit false

/-!
# Transport of exact atoms to compressed arcs ("Fewer positions", Appendix C)

Path compression (Jensen, by concavity of the scores in the path) and dropping of light paths
(scores bounded below by `-3`) turn the exact atom-weighted score into a lower bound in terms of
the arcs' lower weights and missing mass, with one mesh law per arc.
-/

namespace UL.Proof_clm_v5

open UL Finset

/-- Per-atom bound: Jensen along the transport plan of one atom, plus the `-3` bound on the
untransported mass. -/
private lemma transport_atom {G C : Type*} [Fintype G]
    (Ma : ℝ) (Wa : Fin 21 → ℝ) (hW : ∀ k, 0 ≤ Wa k) (hWsum : ∑ k, Wa k = Ma)
    (Pa : ℝ × ℝ) (ca : C) (Q : G → ℝ × ℝ) (arcCls : G → C)
    (Dom : Set (ℝ × ℝ)) (F : C → ℝ × ℝ → Fin 21 → ℝ)
    (hconc : ∀ c k, ConcaveOn ℝ Dom (fun z => F c z k))
    (hlow : ∀ c z k, z ∈ Dom → -3 ≤ F c z k)
    (hP : Pa ∈ Dom) (hQ : ∀ g, Q g ∈ Dom)
    (r : G → ℝ) (hr0 : ∀ g, 0 ≤ r g) (hrcls : ∀ g, r g ≠ 0 → arcCls g = ca)
    (hrM : ∑ g, r g ≤ Ma)
    (hrbar : ∑ g, r g • Q g = (∑ g, r g) • Pa) :
    ∑ g, ∑ k, r g / Ma * Wa k * F (arcCls g) (Q g) k - 3 * (Ma - ∑ g, r g) ≤
      ∑ k, Wa k * F ca Pa k := by
  set R := ∑ g, r g with hRdef
  have hR0 : 0 ≤ R := sum_nonneg fun g _ => hr0 g
  have hlowP : ∀ k, -3 ≤ F ca Pa k := fun k => hlow ca Pa k hP
  rcases hR0.eq_or_lt with hR | hRpos
  · -- nothing transported
    have hr : ∀ g, r g = 0 := by
      intro g
      exact (sum_eq_zero_iff_of_nonneg (fun g _ => hr0 g)).1 hR.symm g (mem_univ g)
    simp only [hr, zero_div, zero_mul, sum_const_zero, zero_sub]
    rw [← hR]
    have : ∑ k, Wa k * (-3) ≤ ∑ k, Wa k * F ca Pa k :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hlowP k) (hW k)
    rw [← sum_mul, hWsum] at this
    linarith
  · have hMpos : 0 < Ma := lt_of_lt_of_le hRpos hrM
    -- Jensen
    have hbar : ∑ g, (r g / R) • Q g = Pa := by
      have : ∑ g, (r g / R) • Q g = R⁻¹ • ∑ g, r g • Q g := by
        rw [smul_sum]
        refine sum_congr rfl fun g _ => ?_
        rw [smul_smul, div_eq_inv_mul]
      rw [this, hrbar, smul_smul, inv_mul_cancel₀ hRpos.ne', one_smul]
    have hJ : ∀ k, ∑ g, (r g / R) * F (arcCls g) (Q g) k ≤ F ca Pa k := by
      intro k
      have h := (hconc ca k).le_map_sum (t := univ) (w := fun g => r g / R) (p := Q)
        (fun g _ => div_nonneg (hr0 g) hR0)
        (by rw [← sum_div, ← hRdef, div_self hRpos.ne'])
        (fun g _ => hQ g)
      simp only [smul_eq_mul] at h
      rw [hbar] at h
      refine le_trans (le_of_eq ?_) h
      refine sum_congr rfl fun g _ => ?_
      by_cases hg : r g = 0
      · simp [hg]
      · rw [hrcls g hg]
    have hθ0 : 0 ≤ R / Ma := div_nonneg hR0 hMpos.le
    have hθ1 : 0 ≤ 1 - R / Ma := by
      rw [sub_nonneg, div_le_one hMpos]; exact hrM
    have hpt : ∀ k, R / Ma * Wa k * (∑ g, (r g / R) * F (arcCls g) (Q g) k)
        + (1 - R / Ma) * Wa k * (-3) ≤ Wa k * F ca Pa k := by
      intro k
      have h1 := mul_nonneg (mul_nonneg hθ0 (hW k)) (sub_nonneg.2 (hJ k))
      have h2 := mul_nonneg (mul_nonneg hθ1 (hW k)) (by linarith [hlowP k] : 0 ≤ F ca Pa k + 3)
      nlinarith
    refine le_trans (le_of_eq ?_) (sum_le_sum fun k _ => hpt k)
    rw [sum_add_distrib, ← sum_mul, ← mul_sum, hWsum, sum_comm]
    have : ∀ k, R / Ma * Wa k * ∑ g, r g / R * F (arcCls g) (Q g) k
        = ∑ g, r g / Ma * Wa k * F (arcCls g) (Q g) k := by
      intro k
      rw [mul_sum]
      refine sum_congr rfl fun g _ => ?_
      field_simp
    simp only [this]
    field_simp
    ring

theorem transport_lower {A G C : Type*} [Fintype A] [Fintype G]
    {X u : ℝ} (hX : 0 ≤ X) (hXu : X ≤ u) (hu : u ≤ 1)
    (p₀ : Fin 21 → ℝ) (hp₀ : IsMeshVec X u p₀)
    -- exact atoms: masses, unnormalized laws, paths, classes
    (M : A → ℝ) (hM : ∀ a, 0 ≤ M a) (hMsum : ∑ a, M a = 1)
    (W : A → Fin 21 → ℝ) (hW : ∀ a k, 0 ≤ W a k) (hWsum : ∀ a, ∑ k, W a k = M a)
    (hWmean : ∀ a, X * M a ≤ ∑ k, W a k * meshPoint k.val ∧
      ∑ k, W a k * meshPoint k.val ≤ u * M a)
    (P : A → ℝ × ℝ) (cls : A → C)
    -- arcs: paths, classes, lower weights, missing mass
    (Q : G → ℝ × ℝ) (arcCls : G → C) (w : G → ℝ) (hw : ∀ g, 0 ≤ w g) (miss : ℝ)
    (hmiss : 1 - ∑ g, w g ≤ miss)
    -- scores: concave in the path on a convex domain, bounded below by -3
    (Dom : Set (ℝ × ℝ)) (hDom : Convex ℝ Dom) (F : C → ℝ × ℝ → Fin 21 → ℝ)
    (hconc : ∀ c k, ConcaveOn ℝ Dom (fun z => F c z k))
    (hlow : ∀ c z k, z ∈ Dom → -3 ≤ F c z k)
    (hP : ∀ a, P a ∈ Dom) (hQ : ∀ g, Q g ∈ Dom)
    -- transport plan
    (ρ : A → G → ℝ) (hρ0 : ∀ a g, 0 ≤ ρ a g) (hρcls : ∀ a g, ρ a g ≠ 0 → arcCls g = cls a)
    (hρM : ∀ a, ∑ g, ρ a g ≤ M a)
    (hρbar : ∀ a, ∑ g, ρ a g • Q g = (∑ g, ρ a g) • P a)
    (hρw : ∀ g, w g ≤ ∑ a, ρ a g) :
    ∃ p : G → Fin 21 → ℝ, (∀ g, IsMeshVec X u (p g)) ∧
      (∑ g, w g * ∑ k, p g k * F (arcCls g) (Q g) k) - 3 * miss ≤
        ∑ a, ∑ k, W a k * F (cls a) (P a) k := by
  -- transported unnormalized laws on the arcs
  set U : G → Fin 21 → ℝ := fun g k => ∑ a, ρ a g / M a * W a k with hUdef
  set R' : G → ℝ := fun g => ∑ a, ρ a g with hR'def
  have hdiv : ∀ a g, ρ a g / M a * M a = ρ a g := by
    intro a g
    by_cases hMa : M a = 0
    · have hle : ρ a g ≤ ∑ g, ρ a g :=
        single_le_sum (f := ρ a) (fun g _ => hρ0 a g) (mem_univ g)
      have : ρ a g = 0 := le_antisymm (by linarith [hρM a]) (hρ0 a g)
      simp [this]
    · exact div_mul_cancel₀ _ hMa
  have hc0 : ∀ a g, 0 ≤ ρ a g / M a := fun a g => div_nonneg (hρ0 a g) (hM a)
  have hU0 : ∀ g k, 0 ≤ U g k := fun g k =>
    sum_nonneg fun a _ => mul_nonneg (hc0 a g) (hW a k)
  have hUsum : ∀ g, ∑ k, U g k = R' g := by
    intro g
    simp only [hUdef, hR'def]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_sum, hWsum, hdiv]
  have hUmean : ∀ g, ∑ k, U g k * meshPoint k.val = ∑ a, ρ a g / M a *
      ∑ k, W a k * meshPoint k.val := by
    intro g
    simp only [hUdef, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    ring
  have hR'0 : ∀ g, 0 ≤ R' g := fun g => sum_nonneg fun a _ => hρ0 a g
  -- the mesh laws
  classical
  let p : G → Fin 21 → ℝ := fun g => if 0 < R' g then fun k => U g k / R' g else p₀
  have hp : ∀ g, IsMeshVec X u (p g) := by
    intro g
    by_cases hg : 0 < R' g
    · simp only [p, if_pos hg]
      refine ⟨fun k => div_nonneg (hU0 g k) hg.le, ?_, ?_, ?_⟩
      · rw [← sum_div, hUsum, div_self hg.ne']
      · have hm : ∑ k, U g k / R' g * meshPoint k.val = (∑ k, U g k * meshPoint k.val) / R' g := by
          rw [sum_div]; refine sum_congr rfl fun k _ => ?_; ring
        rw [hm, le_div_iff₀ hg, hUmean]
        have : X * R' g = ∑ a, ρ a g / M a * (X * M a) := by
          simp only [hR'def, mul_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [show ρ a g / M a * (X * M a) = X * (ρ a g / M a * M a) by ring, hdiv]
        rw [this]
        exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hWmean a).1 (hc0 a g)
      · have hm : ∑ k, U g k / R' g * meshPoint k.val = (∑ k, U g k * meshPoint k.val) / R' g := by
          rw [sum_div]; refine sum_congr rfl fun k _ => ?_; ring
        rw [hm, div_le_iff₀ hg, hUmean]
        have : u * R' g = ∑ a, ρ a g / M a * (u * M a) := by
          simp only [hR'def, mul_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [show ρ a g / M a * (u * M a) = u * (ρ a g / M a * M a) by ring, hdiv]
        rw [this]
        exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hWmean a).2 (hc0 a g)
    · simp only [p, if_neg hg]; exact hp₀
  refine ⟨p, hp, ?_⟩
  -- per-arc bound
  have harc : ∀ g, w g * ∑ k, p g k * F (arcCls g) (Q g) k - 3 * (R' g - w g) ≤
      ∑ k, U g k * F (arcCls g) (Q g) k := by
    intro g
    set E := ∑ k, p g k * F (arcCls g) (Q g) k with hE
    have hE3 : -3 ≤ E := by
      have : ∑ k, p g k * (-3) ≤ E :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hlow _ _ k (hQ g)) ((hp g).1 k)
      rw [← sum_mul, (hp g).2.1] at this
      linarith
    by_cases hg : 0 < R' g
    · have hUE : ∑ k, U g k * F (arcCls g) (Q g) k = R' g * E := by
        simp only [hE, p, if_pos hg, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        field_simp
      rw [hUE]
      have hwR : w g ≤ R' g := hρw g
      nlinarith
    · have hR : R' g = 0 := le_antisymm (not_lt.1 hg) (hR'0 g)
      have hwg : w g = 0 := le_antisymm (by have := hρw g; simp only [hR'def] at hR; linarith) (hw g)
      have hU : ∀ k, U g k = 0 := by
        intro k
        have := hUsum g
        rw [hR] at this
        exact (sum_eq_zero_iff_of_nonneg (fun k _ => hU0 g k)).1 this k (mem_univ k)
      simp [hU, hwg, hR]
  -- per-atom bound
  have hatom : ∀ a, ∑ g, ∑ k, ρ a g / M a * W a k * F (arcCls g) (Q g) k
      - 3 * (M a - ∑ g, ρ a g) ≤ ∑ k, W a k * F (cls a) (P a) k := fun a =>
    transport_atom (M a) (W a) (hW a) (hWsum a) (P a) (cls a) Q arcCls Dom F hconc hlow
      (hP a) hQ (ρ a) (hρ0 a) (hρcls a) (hρM a) (hρbar a)
  have hsumA := sum_le_sum fun a (_ : a ∈ univ) => hatom a
  have hsumG := sum_le_sum fun g (_ : g ∈ univ) => harc g
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, hMsum, sum_comm] at hsumA
  have hre : ∑ g, ∑ a, ∑ k, ρ a g / M a * W a k * F (arcCls g) (Q g) k
      = ∑ g, ∑ k, U g k * F (arcCls g) (Q g) k := by
    refine sum_congr rfl fun g _ => ?_
    simp only [hUdef, sum_mul]
    exact sum_comm
  have hRR : ∑ a, ∑ g, ρ a g = ∑ g, R' g := sum_comm
  rw [hre, hRR] at hsumA
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib] at hsumG
  linarith
