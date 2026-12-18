import UL.Stmt.lem_7_2
import UL.Stmt.cit_t3
set_option autoImplicit false

namespace UL

namespace Proof_lem_7_2

open Set

private lemma lem_7_2_from_cit_t3
    (h_cit : S_cit_t3)
    (k : ℕ) (hk : 0 < k)
    (δ M : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hM : 0 < M)
    (u : (Fin k → ℝ) → Fin k → ℝ)
    (h_le_u : ∀ d ∈ stdSimplex ℝ (Fin k), ∀ i, δ * d i ≤ u d i)
    (h_M_u : ∀ d ∈ stdSimplex ℝ (Fin k), ∀ i, M * u d i ≤ d i)
    (h_sum_u : ∀ d ∈ stdSimplex ℝ (Fin k), 1 ≤ ∑ i, u d i)
    (Q : (Fin k → ℝ) → Set (Fin k → ℝ))
    (hQ_def : ∀ d, Q d = {q ∈ stdSimplex ℝ (Fin k) | ∀ i, δ * d i ≤ q i ∧ q i ≤ u d i})
    (hQ_closed : IsClosed {r : stdSimplex ℝ (Fin k) × stdSimplex ℝ (Fin k) |
      (r.2 : Fin k → ℝ) ∈ Q (r.1 : Fin k → ℝ)})
    (p : Fin k → ℝ) (hp : p ∈ stdSimplex ℝ (Fin k)) :
    ∃ d ∈ stdSimplex ℝ (Fin k), p ∈ Q d := by
  let Δ := stdSimplex ℝ (Fin k)
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hΔ_ne : Δ.Nonempty := ⟨_, single_mem_stdSimplex ℝ (⟨0, hk⟩ : Fin k)⟩
  have hΔ_cpt : IsCompact Δ := isCompact_stdSimplex (Fin k)
  have hΔ_conv : Convex ℝ Δ := convex_stdSimplex ℝ (Fin k)
  let Γ : (Fin k → ℝ) → Set (Fin k → ℝ) :=
    fun d => {y | ∃ q ∈ Q d, y = d + M • (p - q)}
  have hQ_ne : ∀ d ∈ Δ, (Q d).Nonempty := by
    intro d hd
    rw [hQ_def d]
    let S_l : ℝ := ∑ i, δ * d i
    let S_u : ℝ := ∑ i, u d i
    have hSl : S_l = δ := by
      simp [S_l, ← Finset.mul_sum, hd.2]
    have hSl_le : S_l ≤ 1 := hSl ▸ hδ₁
    have h1_le : 1 ≤ S_u := h_sum_u d hd
    have hSl_le_Su : S_l ≤ S_u := hSl_le.trans h1_le
    by_cases h_eq : S_u = S_l
    · have hSl1 : S_l = 1 := le_antisymm hSl_le (h_eq ▸ h1_le)
      refine ⟨fun i => δ * d i, ⟨fun i => mul_nonneg hδ₀ (hd.1 i), hSl1⟩, fun i => ?_⟩
      exact ⟨le_rfl, h_le_u d hd i⟩
    · have h_diff_pos : 0 < S_u - S_l := sub_pos.mpr (lt_of_le_of_ne hSl_le_Su (Ne.symm h_eq))
      let t : ℝ := (1 - S_l) / (S_u - S_l)
      have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hSl_le) h_diff_pos.le
      have ht₁ : t ≤ 1 := (div_le_one h_diff_pos).mpr (sub_le_sub_right h1_le S_l)
      let q : Fin k → ℝ := fun i => (1 - t) * (δ * d i) + t * u d i
      refine ⟨q, ⟨fun i => ?_, ?_⟩, fun i => ?_⟩
      · have h0u : 0 ≤ u d i := (mul_nonneg hδ₀ (hd.1 i)).trans (h_le_u d hd i)
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht₁) (mul_nonneg hδ₀ (hd.1 i)))
          (mul_nonneg ht₀ h0u)
      · simp only [q, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hd.2, mul_one]
        have h_diff' : (∑ i, u d i) - δ ≠ 0 := by
          have : S_u - S_l ≠ 0 := h_diff_pos.ne'
          dsimp [S_u] at this
          rw [hSl] at this
          exact this
        dsimp [t, S_l, S_u]
        rw [← Finset.mul_sum, hd.2, mul_one]
        field_simp [h_diff']
        ring
      · have h_le : δ * d i ≤ u d i := h_le_u d hd i
        constructor
        · dsimp [q]
          nlinarith
        · dsimp [q]
          nlinarith
  have hQ_conv : ∀ d ∈ Δ, Convex ℝ (Q d) := by
    intro d _
    rw [hQ_def d]
    refine hΔ_conv.inter ?_
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab i
    have h1 := hq₁ i
    have h2 := hq₂ i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · calc
        δ * d i = a * (δ * d i) + b * (δ * d i) := by
          rw [← add_mul, hab, one_mul]
        _ ≤ a * q₁ i + b * q₂ i := add_le_add (mul_le_mul_of_nonneg_left h1.1 ha)
          (mul_le_mul_of_nonneg_left h2.1 hb)
    · calc
        a * q₁ i + b * q₂ i ≤ a * u d i + b * u d i := add_le_add
          (mul_le_mul_of_nonneg_left h1.2 ha) (mul_le_mul_of_nonneg_left h2.2 hb)
        _ = u d i := by rw [← add_mul, hab, one_mul]
  have hΓ_props : ∀ d ∈ Δ, (Γ d).Nonempty ∧ Convex ℝ (Γ d) ∧ Γ d ⊆ Δ := by
    intro d hd
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨q, hq⟩ := hQ_ne d hd
      exact ⟨d + M • (p - q), q, hq, rfl⟩
    · have h_img : Γ d = (fun q => d + M • (p - q)) '' Q d := by
        ext y; simp [Γ, eq_comm]
      rw [h_img]
      let L : (Fin k → ℝ) →ᵃ[ℝ] (Fin k → ℝ) :=
        { toFun := fun q => d + M • (p - q)
          linear := (-M) • LinearMap.id
          map_vadd' := fun q v => by
            simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply]
            ext i; simp; ring }
      exact (hQ_conv d hd).affine_image L
    · rintro y ⟨q, hq, rfl⟩
      rw [hQ_def d] at hq
      rcases hq with ⟨hqΔ, hq_bnd⟩
      refine ⟨fun i => ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        have h1 : M * q i ≤ M * u d i := mul_le_mul_of_nonneg_left (hq_bnd i).2 hM.le
        have h2 : M * u d i ≤ d i := h_M_u d hd i
        have h3 : 0 ≤ M * p i := mul_nonneg hM.le (hp.1 i)
        linarith
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hd.2, hp.2, hqΔ.2]
        ring
  have hΓ_closed : IsClosed {r : Δ × Δ | (r.2 : Fin k → ℝ) ∈ Γ (r.1 : Fin k → ℝ)} := by
    let φ : Δ × Δ → Fin k → ℝ := fun r => p - M⁻¹ • ((r.2 : Fin k → ℝ) - (r.1 : Fin k → ℝ))
    have hφ_cont : Continuous φ := by
      dsimp [φ]
      fun_prop
    let ψ : Δ × Δ → (Fin k → ℝ) × (Fin k → ℝ) := fun r => ((r.1 : Fin k → ℝ), φ r)
    have hψ_cont : Continuous ψ := (continuous_subtype_val.comp continuous_fst).prodMk hφ_cont
    let e : Δ × Δ → (Fin k → ℝ) × (Fin k → ℝ) := fun s => ((s.1 : Fin k → ℝ), (s.2 : Fin k → ℝ))
    have he_cont : Continuous e :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)
    haveI : CompactSpace Δ := isCompact_iff_compactSpace.mp hΔ_cpt
    have h_embed_closed : IsClosed (e '' {s : Δ × Δ | (s.2 : Fin k → ℝ) ∈ Q (s.1 : Fin k → ℝ)}) :=
      (hQ_closed.isCompact.image he_cont).isClosed
    have h_pre_eq : {r : Δ × Δ | (r.2 : Fin k → ℝ) ∈ Γ (r.1 : Fin k → ℝ)} =
        ψ ⁻¹' (e '' {s : Δ × Δ | (s.2 : Fin k → ℝ) ∈ Q (s.1 : Fin k → ℝ)}) := by
      ext ⟨d, y⟩
      simp only [mem_setOf_eq, mem_preimage, mem_image, Prod.exists, Subtype.exists]
      constructor
      · intro hy
        obtain ⟨q, hq, hyeq⟩ := hy
        have hq_eq : q = φ (d, y) := by
          dsimp [φ]; rw [hyeq]; ext i
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hM.ne']; ring
        have hqΔ : φ (d, y) ∈ Δ := by
          rw [← hq_eq]; rw [hQ_def] at hq; exact hq.1
        refine ⟨d.1, d.2, φ (d, y), hqΔ, ?_, rfl⟩
        simpa [← hq_eq] using hq
      · rintro ⟨d', hd', q, hqΔ, hqQ, h_eq⟩
        have hd_eq : d' = d.1 := congrArg Prod.fst h_eq
        have hq_eq : q = φ (d, y) := congrArg Prod.snd h_eq
        refine ⟨q, ?_, ?_⟩
        · simpa [hd_eq] using hqQ
        · rw [hq_eq]
          dsimp [φ]
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          field_simp [hM.ne']
          ring
    rw [h_pre_eq]
    exact h_embed_closed.preimage hψ_cont
  obtain ⟨d, hd, hdΓ⟩ := h_cit k Δ hΔ_ne hΔ_cpt hΔ_conv Γ hΓ_props hΓ_closed
  rcases hdΓ with ⟨q, hq, h_eq⟩
  have hpq : p = q := by
    ext i
    have hi := congr_fun h_eq i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi
    nlinarith
  exact ⟨d, hd, hpq ▸ hq⟩

private lemma lem_7_2_fintype_from_cit_t3
    (h_cit : S_cit_t3)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (δ M : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hM : 0 < M)
    (u : (ι → ℝ) → ι → ℝ)
    (h_le_u : ∀ d ∈ stdSimplex ℝ ι, ∀ i, δ * d i ≤ u d i)
    (h_M_u : ∀ d ∈ stdSimplex ℝ ι, ∀ i, M * u d i ≤ d i)
    (h_sum_u : ∀ d ∈ stdSimplex ℝ ι, 1 ≤ ∑ i, u d i)
    (Q : (ι → ℝ) → Set (ι → ℝ))
    (hQ_def : ∀ d, Q d = {q ∈ stdSimplex ℝ ι | ∀ i, δ * d i ≤ q i ∧ q i ≤ u d i})
    (hQ_closed : IsClosed {r : stdSimplex ℝ ι × stdSimplex ℝ ι |
      (r.2 : ι → ℝ) ∈ Q (r.1 : ι → ℝ)})
    (p : ι → ℝ) (hp : p ∈ stdSimplex ℝ ι) :
    ∃ d ∈ stdSimplex ℝ ι, p ∈ Q d := by
  classical
  let k := Fintype.card ι
  have hk : 0 < k := Fintype.card_pos
  let e : Fin k ≃ ι := (Fintype.equivFin ι).symm
  let Φ : (Fin k → ℝ) ≃ₜ (ι → ℝ) := Homeomorph.piCongrLeft (Y := fun _ => ℝ) e
  have hΦ_apply : ∀ x i, Φ x i = x (e.symm i) := fun x i => by
    simpa using Homeomorph.piCongrLeft_apply_apply (Y := fun _ => ℝ) e x (e.symm i)
  have hΦ_ej : ∀ x j, Φ x (e j) = x j := fun x j =>
    Homeomorph.piCongrLeft_apply_apply (Y := fun _ => ℝ) e x j
  have hΦ_simplex : ∀ x, x ∈ stdSimplex ℝ (Fin k) ↔ Φ x ∈ stdSimplex ℝ ι := by
    intro x
    constructor
    · rintro ⟨hx0, hx1⟩
      refine ⟨fun i => ?_, ?_⟩
      · rw [hΦ_apply]; exact hx0 _
      · simp_rw [hΦ_apply]
        exact (Equiv.sum_comp e.symm x).trans hx1
    · rintro ⟨hy0, hy1⟩
      refine ⟨fun j => ?_, ?_⟩
      · have := hy0 (e j); rwa [hΦ_apply, e.symm_apply_apply] at this
      · have hsum : ∑ j, x j = ∑ i, Φ x i := by
          simp_rw [hΦ_apply]
          exact (Equiv.sum_comp e.symm x).symm
        exact hsum.trans hy1
  let u' : (Fin k → ℝ) → Fin k → ℝ := fun x j => u (Φ x) (e j)
  let Q' : (Fin k → ℝ) → Set (Fin k → ℝ) := fun x => Φ ⁻¹' Q (Φ x)
  have hQ'_def : ∀ x, Q' x = {q ∈ stdSimplex ℝ (Fin k) | ∀ j, δ * x j ≤ q j ∧ q j ≤ u' x j} := by
    intro x
    ext q
    simp only [Q', mem_preimage, hQ_def (Φ x), mem_setOf_eq, ← hΦ_simplex]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h j
      simpa [hΦ_ej, u'] using h (e j)
    · intro h i
      have := h (e.symm i)
      simpa [hΦ_apply, u'] using this
  let eΔ : stdSimplex ℝ (Fin k) ≃ₜ stdSimplex ℝ ι :=
    { toFun := fun x => ⟨Φ x.1, (hΦ_simplex x.1).mp x.2⟩
      invFun := fun y => ⟨Φ.symm y.1, (hΦ_simplex (Φ.symm y.1)).mpr (by simp [y.2])⟩
      left_inv := fun x => Subtype.ext (Φ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (Φ.apply_symm_apply y.1)
      continuous_toFun := (Φ.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (Φ.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hQ'_closed : IsClosed {r : stdSimplex ℝ (Fin k) × stdSimplex ℝ (Fin k) |
      (r.2 : Fin k → ℝ) ∈ Q' (r.1 : Fin k → ℝ)} := by
    have heq : {r : stdSimplex ℝ (Fin k) × stdSimplex ℝ (Fin k) |
        (r.2 : Fin k → ℝ) ∈ Q' (r.1 : Fin k → ℝ)} =
        (Prod.map eΔ eΔ) ⁻¹' {s : stdSimplex ℝ ι × stdSimplex ℝ ι |
          (s.2 : ι → ℝ) ∈ Q (s.1 : ι → ℝ)} := by
      ext ⟨x, y⟩; rfl
    rw [heq]
    exact hQ_closed.preimage (eΔ.continuous.prodMap eΔ.continuous)
  obtain ⟨d₀, hd₀, hp'⟩ := lem_7_2_from_cit_t3 h_cit k hk δ M hδ₀ hδ₁ hM u'
    (fun d hd j => by simpa [hΦ_ej, u'] using h_le_u (Φ d) ((hΦ_simplex d).mp hd) (e j))
    (fun d hd j => by simpa [hΦ_ej, u'] using h_M_u (Φ d) ((hΦ_simplex d).mp hd) (e j))
    (fun d hd => by
      have h1 := h_sum_u (Φ d) ((hΦ_simplex d).mp hd)
      have h2 : ∑ j, u' d j = ∑ i, u (Φ d) i := by
        simp only [u']
        exact Equiv.sum_comp e (fun i => u (Φ d) i)
      exact h2 ▸ h1)
    Q' hQ'_def hQ'_closed (Φ.symm p) ((hΦ_simplex _).mpr (by simpa using hp))
  exact ⟨Φ d₀, (hΦ_simplex d₀).mp hd₀, by simpa [Q'] using hp'⟩

end Proof_lem_7_2

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_lem_7_2 (h_cit_t3 : S_cit_t3) : S_lem_7_2 := by
  intro ι _ _ δ M hδ₀ hδ₁ hM u h_le_u h_M_u h_sum_u h_closed p hp
  let Q : (ι → ℝ) → Set (ι → ℝ) := fun d =>
    {q ∈ stdSimplex ℝ ι | ∀ i, δ * d i ≤ q i ∧ q i ≤ u d i}
  have hQ_def : ∀ d, Q d = {q ∈ stdSimplex ℝ ι | ∀ i, δ * d i ≤ q i ∧ q i ≤ u d i} :=
    fun _ => rfl
  have hQ_closed : IsClosed {r : stdSimplex ℝ ι × stdSimplex ℝ ι |
      (r.2 : ι → ℝ) ∈ Q (r.1 : ι → ℝ)} := by
    have heq : {r : stdSimplex ℝ ι × stdSimplex ℝ ι |
        (r.2 : ι → ℝ) ∈ Q (r.1 : ι → ℝ)} =
        {r : stdSimplex ℝ ι × stdSimplex ℝ ι |
          ∀ i, δ * (r.1 : ι → ℝ) i ≤ (r.2 : ι → ℝ) i ∧
            (r.2 : ι → ℝ) i ≤ u (r.1 : ι → ℝ) i} := by
      ext r
      exact ⟨fun h => h.2, fun h => ⟨r.2.2, h⟩⟩
    rw [heq]
    exact h_closed
  obtain ⟨d, hd, hpQ⟩ := Proof_lem_7_2.lem_7_2_fintype_from_cit_t3 h_cit_t3 δ M hδ₀ hδ₁ hM u
    h_le_u h_M_u h_sum_u Q hQ_def hQ_closed p hp
  exact ⟨d, hd, hpQ.2⟩

end UL
