import Mathlib
import UL.Stmt.clm_b1_cuts
import UL.Proof.clm_b1_cuts.H1
import UL.Proof.clm_b1_cuts.H3
set_option autoImplicit false

namespace UL

namespace Proof_clm_b1_cuts

open MeasureTheory

private noncomputable def wVal (τ : Fin 4) (e : Fin 2) : ℝ :=
  ClmB1Cuts.classPolyIntegral (keyCutPoint τ.castSucc) (keyCutPoint τ.succ)
    (if e = 1 then 1 else 0) (if e = 1 then 0 else 1)

private lemma wVal_pos (τ : Fin 4) (e : Fin 2) : 0 < wVal τ e := by
  fin_cases τ <;> fin_cases e <;>
    norm_num [wVal, ClmB1Cuts.classPolyIntegral, keyCutPoint, Finset.sum_range_succ]

private lemma wVal_sum : ∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e = 1 := by
  have h : ∀ τ : Fin 4, wVal τ 0 + wVal τ 1 = keyCutPoint τ.succ - keyCutPoint τ.castSucc := by
    intro τ
    simp only [wVal, ClmB1Cuts.classPolyIntegral, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_zero,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_add, Nat.cast_zero, Nat.cast_one,
      zero_add, add_zero]
    ring
  simp only [Fin.sum_univ_two, h, Fin.sum_univ_four]
  have h0 : keyCutPoint (0 : Fin 4).castSucc = 0 := rfl
  have h1 : keyCutPoint (0 : Fin 4).succ = keyCutPoint (1 : Fin 4).castSucc := rfl
  have h2 : keyCutPoint (1 : Fin 4).succ = keyCutPoint (2 : Fin 4).castSucc := rfl
  have h3 : keyCutPoint (2 : Fin 4).succ = keyCutPoint (3 : Fin 4).castSucc := rfl
  have h4 : keyCutPoint (3 : Fin 4).succ = 1 := rfl
  linarith

private lemma meshPoint_injOn_fin :
    Function.Injective (fun k : Fin (meshN + 1) => meshPoint k.val) := by
  intro k₁ k₂ h
  ext
  unfold meshPoint at h
  have hN : (meshN : ℝ) ≠ 0 := meshN_pos.ne'
  have hcast : (k₁.val : ℝ) = (k₂.val : ℝ) := by
    field_simp [hN] at h
    exact h
  exact Nat.cast_injective hcast

private lemma isControl_le_t {t x : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : Z r ≤ t := by
  have deriv_eq : ∀ {k : ℕ} {a b : ℝ},
      (∀ s ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)), Z s = a * s + b) →
      ∀ s ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1)), deriv Z s = a := by
    intro k a b haff s hs
    have hEv : Z =ᶠ[nhds s] fun u => a * u + b :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu => haff u ⟨hu.1.le, hu.2.le⟩
    have hd : HasDerivAt (fun u => a * u + b) a s := by
      simpa using ((hasDerivAt_id s).const_mul a).add_const b
    exact (hd.congr_of_eventuallyEq hEv).deriv
  have hmono_step : ∀ k < meshN, Z (meshPoint k) ≤ Z (meshPoint (k + 1)) := by
    intro k hk
    rcases hZ.1.2 k hk with ⟨a, b, haff⟩
    have hlt : meshPoint k < meshPoint (k + 1) := meshPoint_lt (Nat.lt_succ_self k)
    let m : ℝ := (meshPoint k + meshPoint (k + 1)) / 2
    have hm : m ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1)) := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hdm : deriv Z m = a := deriv_eq haff m hm
    have ha : 0 ≤ a := hdm ▸ (hZ.2.2.2.1 k hk m hm).1
    rw [haff (meshPoint k) ⟨le_rfl, hlt.le⟩, haff (meshPoint (k + 1)) ⟨hlt.le, le_rfl⟩]
    nlinarith
  have hmono : ∀ j k : ℕ, j ≤ k → k ≤ meshN → Z (meshPoint j) ≤ Z (meshPoint k) := by
    intro j k hjk hk
    induction k with
    | zero => obtain rfl : j = 0 := Nat.le_zero.mp hjk; exact le_rfl
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hk)).trans (hmono_step k hk)
  rcases mesh_cover hr with ⟨k, hk, hmem⟩
  rcases hZ.1.2 k hk with ⟨a, b, haff⟩
  have hlt : meshPoint k < meshPoint (k + 1) := meshPoint_lt (Nat.lt_succ_self k)
  let m : ℝ := (meshPoint k + meshPoint (k + 1)) / 2
  have hm : m ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1)) := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have ha : 0 ≤ a := (deriv_eq haff m hm) ▸ (hZ.2.2.2.1 k hk m hm).1
  have hZr : Z r ≤ Z (meshPoint (k + 1)) := by
    rw [haff r hmem, haff (meshPoint (k + 1)) ⟨hlt.le, le_rfl⟩]
    nlinarith [hmem.2]
  have hZtop : Z (meshPoint (k + 1)) ≤ t := by
    simpa [meshPoint_meshN, hZ.2.2.1] using hmono (k + 1) meshN hk le_rfl
  exact hZr.trans hZtop

private lemma ae_mem_Icc_P_mid (m : ℕ) :
    let P_mid : Measure (ℝ × (Option (Fin m) → ℝ)) :=
      ClmB1Cuts.u01.prod (Measure.pi (fun _ : Option (Fin m) => ClmB1Cuts.u01))
    ∀ᵐ p ∂P_mid, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j : Option (Fin m), p.2 j ∈ Set.Icc (0 : ℝ) 1 := by
  intro P_mid
  let μφ : Measure (Option (Fin m) → ℝ) := Measure.pi (fun _ : Option (Fin m) => ClmB1Cuts.u01)
  let B₁ : Set ℝ := Set.Icc (0 : ℝ) 1
  let B₂ : Set (Option (Fin m) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
  have hB₁_meas : MeasurableSet B₁ := measurableSet_Icc
  have hB₂_meas : MeasurableSet B₂ := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hu01_Icc : ClmB1Cuts.u01 (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [ClmB1Cuts.u01, Measure.restrict_apply_self, Real.volume_Icc]
    norm_num
  have hB₂_one : μφ B₂ = 1 := by
    rw [show μφ B₂ = ∏ _ : Option (Fin m), ClmB1Cuts.u01 (Set.Icc (0 : ℝ) 1) from
      Measure.pi_pi _ _]
    simp [hu01_Icc]
  have hB₂_compl : μφ B₂ᶜ = 0 := by
    rw [measure_compl hB₂_meas (measure_ne_top μφ B₂), hB₂_one, measure_univ, tsub_self]
  have hcompl_zero : P_mid (B₁ ×ˢ B₂)ᶜ = 0 := by
    have hsub : (B₁ ×ˢ B₂)ᶜ ⊆ (B₁ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ B₂ᶜ) := by
      intro p hp
      simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or, Set.mem_union, Set.mem_univ,
        and_true, true_and] at hp ⊢
      exact hp
    have h1 : P_mid (B₁ᶜ ×ˢ (Set.univ : Set (Option (Fin m) → ℝ))) = 0 := by
      rw [Measure.prod_prod, u01_compl_Icc, zero_mul]
    have h2 : P_mid ((Set.univ : Set ℝ) ×ˢ B₂ᶜ) = 0 := by
      rw [Measure.prod_prod, hB₂_compl, mul_zero]
    exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [h1, h2, add_zero])))
      (zero_le _)
  rw [ae_iff]
  have heq : {p : ℝ × (Option (Fin m) → ℝ) |
      ¬(p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j : Option (Fin m), p.2 j ∈ Set.Icc (0 : ℝ) 1)} =
      (B₁ ×ˢ B₂)ᶜ := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_prod, Set.mem_pi, Set.mem_univ,
      forall_true_left, B₁, B₂]
  rw [heq]
  exact hcompl_zero

private lemma ae_mem_Icc_P (m : ℕ) {Ω_aux : Type*} [MeasurableSpace Ω_aux]
    (P_aux : Measure Ω_aux) [IsProbabilityMeasure P_aux] :
    let P : Measure (ℝ × (Option (Fin m) → ℝ) × Ω_aux) :=
      ClmB1Cuts.u01.prod ((Measure.pi (fun _ : Option (Fin m) => ClmB1Cuts.u01)).prod P_aux)
    ∀ᵐ ω ∂P, ω.1 ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j : Option (Fin m), ω.2.1 j ∈ Set.Icc (0 : ℝ) 1 := by
  intro P
  let μφ : Measure (Option (Fin m) → ℝ) := Measure.pi (fun _ : Option (Fin m) => ClmB1Cuts.u01)
  let B₁ : Set ℝ := Set.Icc (0 : ℝ) 1
  let B₂ : Set (Option (Fin m) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
  have hB₂_meas : MeasurableSet B₂ := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hu01_Icc : ClmB1Cuts.u01 (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [ClmB1Cuts.u01, Measure.restrict_apply_self, Real.volume_Icc]
    norm_num
  have hB₂_one : μφ B₂ = 1 := by
    rw [show μφ B₂ = ∏ _ : Option (Fin m), ClmB1Cuts.u01 (Set.Icc (0 : ℝ) 1) from
      Measure.pi_pi _ _]
    simp [hu01_Icc]
  have hB₂_compl : μφ B₂ᶜ = 0 := by
    rw [measure_compl hB₂_meas (measure_ne_top μφ B₂), hB₂_one, measure_univ, tsub_self]
  have hcompl : P (B₁ ×ˢ (B₂ ×ˢ (Set.univ : Set Ω_aux)))ᶜ = 0 := by
    have hsub : (B₁ ×ˢ (B₂ ×ˢ (Set.univ : Set Ω_aux)))ᶜ ⊆
        (B₁ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (B₂ᶜ ×ˢ Set.univ)) := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_univ, and_true, true_and,
        not_and_or, Set.mem_union] at hω ⊢
      exact hω
    have h1 : P (B₁ᶜ ×ˢ (Set.univ : Set ((Option (Fin m) → ℝ) × Ω_aux))) = 0 := by
      change (ClmB1Cuts.u01.prod (μφ.prod P_aux)) (B₁ᶜ ×ˢ Set.univ) = 0
      rw [Measure.prod_prod, u01_compl_Icc, zero_mul]
    have h2 : P ((Set.univ : Set ℝ) ×ˢ (B₂ᶜ ×ˢ (Set.univ : Set Ω_aux))) = 0 := by
      change (ClmB1Cuts.u01.prod (μφ.prod P_aux)) (Set.univ ×ˢ (B₂ᶜ ×ˢ Set.univ)) = 0
      rw [Measure.prod_prod, Measure.prod_prod, hB₂_compl, zero_mul, mul_zero]
    exact le_antisymm
      ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [h1, h2, add_zero])))
      (zero_le _)
  rw [ae_iff]
  have heq : {ω : ℝ × (Option (Fin m) → ℝ) × Ω_aux |
      ¬(ω.1 ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j : Option (Fin m), ω.2.1 j ∈ Set.Icc (0 : ℝ) 1)} =
      (B₁ ×ˢ (B₂ ×ˢ (Set.univ : Set Ω_aux)))ᶜ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_prod, Set.mem_pi, Set.mem_univ,
      forall_true_left, and_true, B₁, B₂]
  rw [heq]
  exact hcompl

private lemma integral_P_eq_mid {m : ℕ} {Ω_aux : Type*} [MeasurableSpace Ω_aux]
    (P_aux : Measure Ω_aux) [IsProbabilityMeasure P_aux]
    {f : (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) :
    let μφ := Measure.pi (fun _ : Option (Fin m) => ClmB1Cuts.u01)
    let P_mid := ClmB1Cuts.u01.prod μφ
    let P := ClmB1Cuts.u01.prod (μφ.prod P_aux)
    Integrable (fun p : ℝ × (Option (Fin m) → ℝ) => ∫ ω_aux, f (p.1, p.2, ω_aux) ∂P_aux) P_mid ∧
    (∫ ω, f ω ∂P) =
      ∫ p : ℝ × (Option (Fin m) → ℝ), (∫ ω_aux, f (p.1, p.2, ω_aux) ∂P_aux) ∂P_mid := by
  intro μφ P_mid P
  have hnorm : ∀ ω, ‖f ω‖ ≤ 1 := fun ω => by
    rw [Real.norm_of_nonneg (hf_bdd ω).1]; exact (hf_bdd ω).2
  have hf_int : Integrable f P :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all P hnorm)
  have hf_assoc_meas : Measurable (fun z : (ℝ × (Option (Fin m) → ℝ)) × Ω_aux =>
      f (z.1.1, z.1.2, z.2)) :=
    hf_meas.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hf_assoc_int : Integrable (fun z : (ℝ × (Option (Fin m) → ℝ)) × Ω_aux =>
      f (z.1.1, z.1.2, z.2)) (P_mid.prod P_aux) :=
    Integrable.of_bound hf_assoc_meas.aestronglyMeasurable 1
      (ae_of_all _ fun z => hnorm (z.1.1, z.1.2, z.2))
  have hg_int : Integrable (fun p : ℝ × (Option (Fin m) → ℝ) =>
      ∫ ω_aux, f (p.1, p.2, ω_aux) ∂P_aux) P_mid :=
    hf_assoc_int.integral_prod_left
  refine ⟨hg_int, ?_⟩
  rw [integral_prod _ hf_int, integral_prod _ hg_int]
  refine integral_congr_ae (ae_of_all ClmB1Cuts.u01 fun θ => ?_)
  dsimp only
  have hfθ_meas : Measurable (fun q : (Option (Fin m) → ℝ) × Ω_aux => f (θ, q)) :=
    hf_meas.comp (measurable_const.prodMk measurable_id)
  have hfθ_int : Integrable (fun q : (Option (Fin m) → ℝ) × Ω_aux => f (θ, q)) (μφ.prod P_aux) :=
    Integrable.of_bound hfθ_meas.aestronglyMeasurable 1 (ae_of_all _ fun q => hnorm (θ, q))
  exact integral_prod (fun q : (Option (Fin m) → ℝ) × Ω_aux => f (θ, q)) hfθ_int

private def cellMid {m : ℕ} (A : Option (Fin m)) (τ : Fin 4) (e : Fin 2) :
    Set (ℝ × (Option (Fin m) → ℝ)) :=
  {p | keyClassOfKey p.1 = τ ∧ (if p.2 A < p.1 then (1 : Fin 2) else 0) = e}

private lemma measurableSet_cellMid {m : ℕ} (A : Option (Fin m)) (τ : Fin 4) (e : Fin 2) :
    MeasurableSet (cellMid A τ e) := by
  refine ((keyClassOfKey_measurableSet τ).preimage measurable_fst).inter ?_
  fin_cases e
  · change MeasurableSet {p : ℝ × (Option (Fin m) → ℝ) | (if p.2 A < p.1 then (1 : Fin 2) else 0) = 0}
    have heq : {p : ℝ × (Option (Fin m) → ℝ) | (if p.2 A < p.1 then (1 : Fin 2) else 0) = 0} =
        {p | p.1 ≤ p.2 A} := by
      ext p; simp [not_lt]
    rw [heq]
    exact measurableSet_le measurable_fst ((measurable_pi_apply A).comp measurable_snd)
  · change MeasurableSet {p : ℝ × (Option (Fin m) → ℝ) | (if p.2 A < p.1 then (1 : Fin 2) else 0) = 1}
    have heq : {p : ℝ × (Option (Fin m) → ℝ) | (if p.2 A < p.1 then (1 : Fin 2) else 0) = 1} =
        {p | p.2 A < p.1} := by
      ext p; simp
    rw [heq]
    exact measurableSet_lt ((measurable_pi_apply A).comp measurable_snd) measurable_fst

private lemma P_mid_cellMid_eq {m : ℕ} (A : Option (Fin m)) (τ : Fin 4) (e : Fin 2) :
    let μφ := Measure.pi (fun _ : Option (Fin m) => ClmB1Cuts.u01)
    let P_mid := ClmB1Cuts.u01.prod μφ
    P_mid.real (cellMid A τ e) = wVal τ e := by
  intro μφ P_mid
  let Sb : Set (ℝ × (Option (Fin m) → ℝ)) :=
    {p | p.1 ∈ Set.Icc (keyCutPoint τ.castSucc) (keyCutPoint τ.succ) ∧
      (if p.2 A < p.1 then (1 : Fin 2) else 0) = e}
  let N : Set (ℝ × (Option (Fin m) → ℝ)) :=
    ({keyCutPoint τ.succ} ×ˢ Set.univ) ∪ ((Set.Icc (0 : ℝ) 1)ᶜ ×ˢ Set.univ)
  have hN0 : P_mid N = 0 := by
    have h1 : P_mid ({keyCutPoint τ.succ} ×ˢ (Set.univ : Set (Option (Fin m) → ℝ))) = 0 := by
      rw [Measure.prod_prod, u01_singleton, zero_mul]
    have h2 : P_mid ((Set.Icc (0 : ℝ) 1)ᶜ ×ˢ (Set.univ : Set (Option (Fin m) → ℝ))) = 0 := by
      rw [Measure.prod_prod, u01_compl_Icc, zero_mul]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [h1, h2, add_zero])) (zero_le _)
  have hSub1 : cellMid A τ e ⊆ Sb ∪ N := by
    intro p hp
    by_cases hmem : p.1 ∈ Set.Icc (0 : ℝ) 1
    · by_cases hne : p.1 = keyCutPoint τ.succ
      · right; left; exact ⟨hne, trivial⟩
      · left; exact ⟨(keyClassOfKey_eq_iff_Icc τ hmem.1 hmem.2 hne).mp hp.1, hp.2⟩
    · right; right; exact ⟨hmem, trivial⟩
  have hSub2 : Sb ⊆ cellMid A τ e ∪ N := by
    intro p hp
    by_cases hmem : p.1 ∈ Set.Icc (0 : ℝ) 1
    · by_cases hne : p.1 = keyCutPoint τ.succ
      · right; left; exact ⟨hne, trivial⟩
      · left; exact ⟨(keyClassOfKey_eq_iff_Icc τ hmem.1 hmem.2 hne).mpr hp.1, hp.2⟩
    · right; right; exact ⟨hmem, trivial⟩
  have hEqMeas : P_mid (cellMid A τ e) = P_mid Sb := by
    apply le_antisymm
    · exact (measure_mono hSub1).trans ((measure_union_le _ _).trans (by rw [hN0, add_zero]))
    · exact (measure_mono hSub2).trans ((measure_union_le _ _).trans (by rw [hN0, add_zero]))
  have hSb_meas : MeasurableSet Sb := by
    refine (measurableSet_Icc.preimage measurable_fst).inter ?_
    fin_cases e
    · change MeasurableSet {p : ℝ × (Option (Fin m) → ℝ) | (if p.2 A < p.1 then (1 : Fin 2) else 0) = 0}
      have : {p : ℝ × (Option (Fin m) → ℝ) | (if p.2 A < p.1 then (1 : Fin 2) else 0) = 0} =
          {p | p.1 ≤ p.2 A} := by ext p; simp [not_lt]
      rw [this]; exact measurableSet_le measurable_fst ((measurable_pi_apply A).comp measurable_snd)
    · change MeasurableSet {p : ℝ × (Option (Fin m) → ℝ) | (if p.2 A < p.1 then (1 : Fin 2) else 0) = 1}
      have : {p : ℝ × (Option (Fin m) → ℝ) | (if p.2 A < p.1 then (1 : Fin 2) else 0) = 1} =
          {p | p.2 A < p.1} := by ext p; simp
      rw [this]; exact measurableSet_lt ((measurable_pi_apply A).comp measurable_snd) measurable_fst
  have hreal : P_mid.real (cellMid A τ e) = ∫ p, Sb.indicator (fun _ => (1 : ℝ)) p ∂P_mid := by
    simp only [Measure.real_def, hEqMeas]
    rw [integral_indicator hSb_meas, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  rw [hreal, integral_prod]
  · have hinner_prob : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        μφ.real {φ : Option (Fin m) → ℝ | (if φ A < θ then (1 : Fin 2) else 0) = e} =
        θ ^ (if e = 1 then 1 else 0) * (1 - θ) ^ (if e = 1 then 0 else 1) := by
      intro θ hθ
      rw [Measure.real_def]
      fin_cases e
      · change (μφ {φ : Option (Fin m) → ℝ | (if φ A < θ then (1 : Fin 2) else 0) = 0}).toReal =
          θ ^ (if (0 : Fin 2) = 1 then 1 else 0) * (1 - θ) ^ (if (0 : Fin 2) = 1 then 0 else 1)
        have hset : {φ : Option (Fin m) → ℝ | (if φ A < θ then (1 : Fin 2) else 0) = 0} =
            Set.pi Set.univ (fun j => if j = A then Set.Ici θ else Set.univ) := by
          ext φ; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
          constructor
          · intro h j; split_ifs with hj
            · subst hj; simpa [not_lt] using h
            · trivial
          · intro h; have := h A; simp only [↓reduceIte, Set.mem_Ici] at this; simp [not_lt.mpr this]
        rw [hset, Measure.pi_pi, ENNReal.toReal_prod]
        have hprod : ∏ j : Option (Fin m),
            (ClmB1Cuts.u01 (if j = A then Set.Ici θ else Set.univ)).toReal =
            ∏ j : Option (Fin m), if j = A then (ClmB1Cuts.u01 (Set.Ici θ)).toReal else 1 := by
          refine Finset.prod_congr rfl fun j _ => ?_
          split_ifs
          · rfl
          · simp [measure_univ]
        rw [hprod, Finset.prod_ite_eq' Finset.univ A]
        simp [u01_Ici θ hθ.1 hθ.2]
      · change (μφ {φ : Option (Fin m) → ℝ | (if φ A < θ then (1 : Fin 2) else 0) = 1}).toReal =
          θ ^ (if (1 : Fin 2) = 1 then 1 else 0) * (1 - θ) ^ (if (1 : Fin 2) = 1 then 0 else 1)
        have hset : {φ : Option (Fin m) → ℝ | (if φ A < θ then (1 : Fin 2) else 0) = 1} =
            Set.pi Set.univ (fun j => if j = A then Set.Iio θ else Set.univ) := by
          ext φ; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
          constructor
          · intro h j; split_ifs with hj
            · subst hj; simpa using h
            · trivial
          · intro h; have := h A; simp only [↓reduceIte, Set.mem_Iio] at this; simp [this]
        rw [hset, Measure.pi_pi, ENNReal.toReal_prod]
        have hprod : ∏ j : Option (Fin m),
            (ClmB1Cuts.u01 (if j = A then Set.Iio θ else Set.univ)).toReal =
            ∏ j : Option (Fin m), if j = A then (ClmB1Cuts.u01 (Set.Iio θ)).toReal else 1 := by
          refine Finset.prod_congr rfl fun j _ => ?_
          split_ifs
          · rfl
          · simp [measure_univ]
        rw [hprod, Finset.prod_ite_eq' Finset.univ A]
        simp [u01_Iio θ hθ.1 hθ.2]
    have hinner : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (∫ φ : Option (Fin m) → ℝ, Sb.indicator (fun _ => (1 : ℝ)) (θ, φ) ∂μφ) =
        if θ ∈ Set.Icc (keyCutPoint τ.castSucc) (keyCutPoint τ.succ) then
          θ ^ (if e = 1 then 1 else 0) * (1 - θ) ^ (if e = 1 then 0 else 1) else 0 := by
      intro θ hθ
      by_cases hθab : θ ∈ Set.Icc (keyCutPoint τ.castSucc) (keyCutPoint τ.succ)
      · rw [if_pos hθab]
        have hslice : (fun φ : Option (Fin m) → ℝ => Sb.indicator (fun _ => (1 : ℝ)) (θ, φ)) =
            ({φ : Option (Fin m) → ℝ | (if φ A < θ then (1 : Fin 2) else 0) = e}).indicator
              (fun _ => (1 : ℝ)) := by
          ext φ; simp only [Set.indicator_apply, Set.mem_setOf_eq, Sb, hθab, true_and]
        have hmeas_φ : MeasurableSet
            {φ : Option (Fin m) → ℝ | (if φ A < θ then (1 : Fin 2) else 0) = e} := by
          fin_cases e
          · change MeasurableSet {φ : Option (Fin m) → ℝ | (if φ A < θ then (1 : Fin 2) else 0) = 0}
            have : {φ : Option (Fin m) → ℝ | (if φ A < θ then (1 : Fin 2) else 0) = 0} =
                {φ | θ ≤ φ A} := by ext φ; simp [not_lt]
            rw [this]; exact measurableSet_le measurable_const (measurable_pi_apply A)
          · change MeasurableSet {φ : Option (Fin m) → ℝ | (if φ A < θ then (1 : Fin 2) else 0) = 1}
            have : {φ : Option (Fin m) → ℝ | (if φ A < θ then (1 : Fin 2) else 0) = 1} =
                {φ | φ A < θ} := by ext φ; simp
            rw [this]; exact measurableSet_lt (measurable_pi_apply A) measurable_const
        rw [hslice, integral_indicator hmeas_φ, setIntegral_const, smul_eq_mul, mul_one]
        exact hinner_prob θ hθ
      · rw [if_neg hθab]
        have hzero : ∀ φ, Sb.indicator (fun _ => (1 : ℝ)) (θ, φ) = 0 := fun φ => by
          simp only [Set.indicator_apply, Set.mem_setOf_eq, Sb, hθab, false_and, ↓reduceIte]
        simp_rw [hzero]; simp
    have hae : (fun θ : ℝ => ∫ φ : Option (Fin m) → ℝ, Sb.indicator (fun _ => (1 : ℝ)) (θ, φ) ∂μφ) =ᵐ[ClmB1Cuts.u01]
        fun θ => if θ ∈ Set.Icc (keyCutPoint τ.castSucc) (keyCutPoint τ.succ) then
          θ ^ (if e = 1 then 1 else 0) * (1 - θ) ^ (if e = 1 then 0 else 1) else 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
      exact hinner θ hθ
    rw [integral_congr_ae hae]
    have hIcc : (fun θ : ℝ => if θ ∈ Set.Icc (keyCutPoint τ.castSucc) (keyCutPoint τ.succ) then
          θ ^ (if e = 1 then 1 else 0) * (1 - θ) ^ (if e = 1 then 0 else 1) else 0) =
        (Set.Icc (keyCutPoint τ.castSucc) (keyCutPoint τ.succ)).indicator
          (fun θ => θ ^ (if e = 1 then 1 else 0) * (1 - θ) ^ (if e = 1 then 0 else 1)) := by
      ext θ; simp [Set.indicator]
    rw [hIcc, integral_indicator measurableSet_Icc, ClmB1Cuts.u01,
      Measure.restrict_restrict measurableSet_Icc]
    have hbounds := keyCutPoint_bounds τ
    have hsub : Set.Icc (keyCutPoint τ.castSucc) (keyCutPoint τ.succ) ∩ Set.Icc (0 : ℝ) 1 =
        Set.Icc (keyCutPoint τ.castSucc) (keyCutPoint τ.succ) :=
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc hbounds.1 hbounds.2.2)
    rw [hsub, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hbounds.2.1.le,
      integral_pow_mul_one_sub_pow]
    rfl
  · exact Integrable.indicator (integrable_const 1) hSb_meas

private def cellFull {m : ℕ} {Ω_aux : Type*} (v : (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → ℝ)
    (A : Option (Fin m)) (τ : Fin 4) (e : Fin 2) (k : Fin (meshN + 1)) :
    Set (ℝ × (Option (Fin m) → ℝ) × Ω_aux) :=
  {ω | (ω.1, ω.2.1) ∈ cellMid A τ e ∧ v ω = meshPoint k.val}

private lemma measurableSet_cellFull {m : ℕ} {Ω_aux : Type*} [MeasurableSpace Ω_aux]
    {v : (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → ℝ} (hv_meas : Measurable v)
    (A : Option (Fin m)) (τ : Fin 4) (e : Fin 2) (k : Fin (meshN + 1)) :
    MeasurableSet (cellFull v A τ e k) := by
  refine MeasurableSet.inter ?_ (hv_meas (measurableSet_singleton _))
  exact (measurableSet_cellMid A τ e).preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

private noncomputable def condLaw {m : ℕ} {Ω_aux : Type*} [MeasurableSpace Ω_aux]
    (P : Measure (ℝ × (Option (Fin m) → ℝ) × Ω_aux))
    (v : (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → ℝ)
    (A : Option (Fin m)) (τ : Fin 4) (e : Fin 2) (k : Fin (meshN + 1)) : ℝ :=
  P.real (cellFull v A τ e k) / wVal τ e

private lemma condLaw_nonneg {m : ℕ} {Ω_aux : Type*} [MeasurableSpace Ω_aux]
    (P : Measure (ℝ × (Option (Fin m) → ℝ) × Ω_aux))
    (v : (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → ℝ)
    (A : Option (Fin m)) (τ : Fin 4) (e : Fin 2) (k : Fin (meshN + 1)) :
    0 ≤ condLaw P v A τ e k :=
  div_nonneg ENNReal.toReal_nonneg (wVal_pos τ e).le

private lemma condLaw_sum_eq_one {m : ℕ} {Ω_aux : Type*} [MeasurableSpace Ω_aux]
    (P_aux : Measure Ω_aux) [IsProbabilityMeasure P_aux]
    (v : (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → ℝ)
    (hv_meas : Measurable v)
    (hv_mesh : ∀ ω, ∃ k : Fin (meshN + 1), v ω = meshPoint k.val)
    (A : Option (Fin m)) (τ : Fin 4) (e : Fin 2) :
    let P : Measure (ℝ × (Option (Fin m) → ℝ) × Ω_aux) :=
      ClmB1Cuts.u01.prod ((Measure.pi (fun _ : Option (Fin m) => ClmB1Cuts.u01)).prod P_aux)
    ∑ k : Fin (meshN + 1), condLaw P v A τ e k = 1 := by
  intro P
  have hsum : (∑ k : Fin (meshN + 1), P.real (cellFull v A τ e k)) =
      P.real {ω | (ω.1, ω.2.1) ∈ cellMid A τ e} := by
    have hunion : (⋃ k ∈ (Finset.univ : Finset (Fin (meshN + 1))), cellFull v A τ e k) =
        {ω | (ω.1, ω.2.1) ∈ cellMid A τ e} := by
      ext ω
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, cellFull, Set.mem_setOf_eq]
      constructor
      · rintro ⟨k, hk, _⟩; exact hk
      · intro h; rcases hv_mesh ω with ⟨k, hk⟩; exact ⟨k, h, hk⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (meshN + 1)))
        (fun k => cellFull v A τ e k) := by
      intro k₁ _ k₂ _ hne
      exact Set.disjoint_left.mpr fun ω h₁ h₂ =>
        hne (meshPoint_injOn_fin (h₁.2.symm.trans h₂.2))
    have hmeas_sum := measure_biUnion_finset (μ := P) hdisj
      (fun k _ => measurableSet_cellFull hv_meas A τ e k)
    rw [hunion] at hmeas_sum
    simp only [Measure.real_def, hmeas_sum]
    rw [ENNReal.toReal_sum (fun k _ => measure_ne_top P _)]
  have hprod : P.real {ω | (ω.1, ω.2.1) ∈ cellMid A τ e} = wVal τ e := by
    let S : Set (ℝ × (Option (Fin m) → ℝ) × Ω_aux) := {ω | (ω.1, ω.2.1) ∈ cellMid A τ e}
    have hmeas_S : MeasurableSet S :=
      (measurableSet_cellMid A τ e).preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    let f : (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → ℝ :=
      fun ω => (cellMid A τ e).indicator (fun _ => (1 : ℝ)) (ω.1, ω.2.1)
    have hf_eq : S.indicator (fun _ => (1 : ℝ)) = f := by
      ext ω; simp [S, f, Set.indicator]
    have hf_meas : Measurable f := hf_eq ▸ measurable_const.indicator hmeas_S
    have hf_bdd : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1 := fun ω => by
      dsimp [f]; by_cases h : (ω.1, ω.2.1) ∈ cellMid A τ e <;> simp [h]
    have hreal : P.real S = ∫ ω, f ω ∂P := by
      rw [← hf_eq, integral_indicator hmeas_S, setIntegral_const, smul_eq_mul, mul_one]
    change P.real S = wVal τ e
    rw [hreal, (integral_P_eq_mid P_aux hf_meas hf_bdd).2]
    dsimp only [f]
    simp only [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
      one_mul, Prod.mk.eta]
    rw [integral_indicator (measurableSet_cellMid A τ e), setIntegral_const, smul_eq_mul, mul_one]
    exact P_mid_cellMid_eq A τ e
  dsimp [condLaw]
  rw [← Finset.sum_div, hsum, hprod, div_self (wVal_pos τ e).ne']

private lemma condLaw_mean_mem {m : ℕ} {Ω_aux : Type*} [MeasurableSpace Ω_aux]
    (P_aux : Measure Ω_aux) [IsProbabilityMeasure P_aux]
    (v : (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → ℝ)
    (hv_meas : Measurable v)
    (hv_mesh : ∀ ω, ∃ k : Fin (meshN + 1), v ω = meshPoint k.val)
    {X q : ℝ}
    (hv_mean : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ φ : Option (Fin m) → ℝ,
      (∀ j, φ j ∈ Set.Icc (0 : ℝ) 1) →
      ∫ ω_aux, v (θ, φ, ω_aux) ∂P_aux ∈ Set.Icc X (min 1 q))
    (A : Option (Fin m)) (τ : Fin 4) (e : Fin 2) :
    let P : Measure (ℝ × (Option (Fin m) → ℝ) × Ω_aux) :=
      ClmB1Cuts.u01.prod ((Measure.pi (fun _ : Option (Fin m) => ClmB1Cuts.u01)).prod P_aux)
    ∑ k : Fin (meshN + 1), condLaw P v A τ e k * meshPoint k.val ∈ Set.Icc X (min 1 q) := by
  intro P
  let P_mid := ClmB1Cuts.u01.prod (Measure.pi (fun _ : Option (Fin m) => ClmB1Cuts.u01))
  have hv_bounds : ∀ ω, v ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro ω
    rcases hv_mesh ω with ⟨k, hk⟩
    rw [hk]
    refine ⟨div_nonneg (Nat.cast_nonneg _) meshN_pos.le, ?_⟩
    rw [meshPoint, div_le_one meshN_pos]
    exact_mod_cast Nat.lt_succ_iff.mp k.isLt
  have hdecomp : (fun ω : ℝ × (Option (Fin m) → ℝ) × Ω_aux =>
      (cellMid A τ e).indicator (fun _ => (1 : ℝ)) (ω.1, ω.2.1) * v ω) =
      fun ω => ∑ k : Fin (meshN + 1),
        (cellFull v A τ e k).indicator (fun _ => meshPoint k.val) ω := by
    ext ω
    by_cases hmem : (ω.1, ω.2.1) ∈ cellMid A τ e
    · rcases hv_mesh ω with ⟨k₀, hk₀⟩
      rw [Set.indicator_of_mem hmem, one_mul, hk₀, Finset.sum_eq_single k₀]
      · simp [Set.indicator_of_mem, cellFull, hmem, hk₀]
      · intro k _ hkne
        have hnot : ω ∉ cellFull v A τ e k := fun h => hkne (meshPoint_injOn_fin (h.2.symm.trans hk₀))
        simp [Set.indicator_of_notMem hnot]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    · rw [Set.indicator_of_notMem hmem, zero_mul, Finset.sum_eq_zero]
      intro k _
      have hnot : ω ∉ cellFull v A τ e k := fun h => hmem h.1
      simp [Set.indicator_of_notMem hnot]
  have hsum_int :
      (∫ ω, (cellMid A τ e).indicator (fun _ => (1 : ℝ)) (ω.1, ω.2.1) * v ω ∂P) =
      ∑ k : Fin (meshN + 1), P.real (cellFull v A τ e k) * meshPoint k.val := by
    rw [hdecomp, integral_finset_sum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_indicator (measurableSet_cellFull hv_meas A τ e k), setIntegral_const, smul_eq_mul]
    · intro k _
      exact Integrable.indicator (integrable_const _) (measurableSet_cellFull hv_meas A τ e k)
  have hf_meas : Measurable (fun ω : ℝ × (Option (Fin m) → ℝ) × Ω_aux =>
      (cellMid A τ e).indicator (fun _ => (1 : ℝ)) (ω.1, ω.2.1) * v ω) :=
    ((measurable_const.indicator (measurableSet_cellMid A τ e)).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul hv_meas
  have hf_bdd : ∀ ω : ℝ × (Option (Fin m) → ℝ) × Ω_aux,
      (cellMid A τ e).indicator (fun _ => (1 : ℝ)) (ω.1, ω.2.1) * v ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro ω
    by_cases h : (ω.1, ω.2.1) ∈ cellMid A τ e
    · simpa [Set.indicator_of_mem h] using hv_bounds ω
    · simp [Set.indicator_of_notMem h]
  have hf_mid := integral_P_eq_mid P_aux hf_meas hf_bdd
  have hfubini :
      (∫ ω, (cellMid A τ e).indicator (fun _ => (1 : ℝ)) (ω.1, ω.2.1) * v ω ∂P) =
      ∫ p : ℝ × (Option (Fin m) → ℝ),
        (cellMid A τ e).indicator (fun _ => (1 : ℝ)) p * (∫ ω_aux, v (p.1, p.2, ω_aux) ∂P_aux) ∂P_mid := by
    rw [hf_mid.2]
    refine integral_congr_ae (ae_of_all P_mid fun ⟨θ, φ⟩ => ?_)
    dsimp only
    exact integral_const_mul ((cellMid A τ e).indicator (fun _ => (1 : ℝ)) (θ, φ))
      (fun ω_aux => v (θ, φ, ω_aux))
  have hae := ae_mem_Icc_P_mid m
  have h_mid_int : Integrable (fun p : ℝ × (Option (Fin m) → ℝ) =>
      (cellMid A τ e).indicator (fun _ => (1 : ℝ)) p * (∫ ω_aux, v (p.1, p.2, ω_aux) ∂P_aux)) P_mid :=
    hf_mid.1.congr (ae_of_all P_mid fun ⟨θ, φ⟩ => by
      dsimp only
      exact integral_const_mul ((cellMid A τ e).indicator (fun _ => (1 : ℝ)) (θ, φ))
        (fun ω_aux => v (θ, φ, ω_aux)))
  have hlo_ae : (fun p : ℝ × (Option (Fin m) → ℝ) => (cellMid A τ e).indicator (fun _ => X) p) ≤ᵐ[P_mid]
      (fun p => (cellMid A τ e).indicator (fun _ => (1 : ℝ)) p * (∫ ω_aux, v (p.1, p.2, ω_aux) ∂P_aux)) := by
    filter_upwards [hae] with p hp
    by_cases hmem : p ∈ cellMid A τ e
    · simp only [Set.indicator_of_mem hmem, one_mul]
      exact (hv_mean p.1 hp.1 p.2 hp.2).1
    · simp [Set.indicator_of_notMem hmem]
  have hhi_ae : (fun p : ℝ × (Option (Fin m) → ℝ) =>
      (cellMid A τ e).indicator (fun _ => (1 : ℝ)) p * (∫ ω_aux, v (p.1, p.2, ω_aux) ∂P_aux)) ≤ᵐ[P_mid]
      (fun p => (cellMid A τ e).indicator (fun _ => min 1 q) p) := by
    filter_upwards [hae] with p hp
    by_cases hmem : p ∈ cellMid A τ e
    · simp only [Set.indicator_of_mem hmem, one_mul]
      exact (hv_mean p.1 hp.1 p.2 hp.2).2
    · simp [Set.indicator_of_notMem hmem]
  have hlo_int := integral_mono_ae (Integrable.indicator (integrable_const X) (measurableSet_cellMid A τ e))
    h_mid_int hlo_ae
  have hhi_int := integral_mono_ae h_mid_int
    (Integrable.indicator (integrable_const (min 1 q)) (measurableSet_cellMid A τ e)) hhi_ae
  rw [integral_indicator (measurableSet_cellMid A τ e), setIntegral_const, smul_eq_mul,
    P_mid_cellMid_eq A τ e] at hlo_int hhi_int
  have hlo : wVal τ e * X ≤ ∑ k : Fin (meshN + 1), P.real (cellFull v A τ e k) * meshPoint k.val := by
    linarith [hsum_int, hfubini]
  have hhi : ∑ k : Fin (meshN + 1), P.real (cellFull v A τ e k) * meshPoint k.val ≤ wVal τ e * min 1 q := by
    linarith [hsum_int, hfubini]
  have hwpos := wVal_pos τ e
  have hsum_div : ∑ k : Fin (meshN + 1), condLaw P v A τ e k * meshPoint k.val =
      (∑ k : Fin (meshN + 1), P.real (cellFull v A τ e k) * meshPoint k.val) / wVal τ e := by
    simp only [condLaw, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [hsum_div]
  exact ⟨(le_div_iff₀ hwpos).mpr (by linarith), (div_le_iff₀ hwpos).mpr (by linarith)⟩

private lemma integral_condLaw_eq {m : ℕ} {Ω_aux : Type*} [MeasurableSpace Ω_aux]
    (P_aux : Measure Ω_aux) [IsProbabilityMeasure P_aux]
    (v : (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → ℝ)
    (hv_meas : Measurable v)
    (hv_mesh : ∀ ω, ∃ k : Fin (meshN + 1), v ω = meshPoint k.val)
    (A : Option (Fin m)) (f : Fin 4 → Fin 2 → Fin (meshN + 1) → ℝ) :
    let P : Measure (ℝ × (Option (Fin m) → ℝ) × Ω_aux) :=
      ClmB1Cuts.u01.prod ((Measure.pi (fun _ : Option (Fin m) => ClmB1Cuts.u01)).prod P_aux)
    (∫ ω, (∑ τ : Fin 4, ∑ e : Fin 2, ∑ k : Fin (meshN + 1),
      (cellFull v A τ e k).indicator (fun _ => f τ e k) ω) ∂P) =
      ∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e * ∑ k : Fin (meshN + 1), condLaw P v A τ e k * f τ e k := by
  intro P
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun τ _ => ?_
    rw [integral_finset_sum]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [integral_finset_sum]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_indicator (measurableSet_cellFull hv_meas A τ e k), setIntegral_const, smul_eq_mul]
        dsimp [condLaw]
        have hne : wVal τ e ≠ 0 := (wVal_pos τ e).ne'
        field_simp [hne]
      · intro k _
        exact Integrable.indicator (integrable_const _) (measurableSet_cellFull hv_meas A τ e k)
    · intro e _
      refine integrable_finset_sum _ fun k _ => ?_
      exact Integrable.indicator (integrable_const _) (measurableSet_cellFull hv_meas A τ e k)
  · intro τ _
    refine integrable_finset_sum _ fun e _ => ?_
    refine integrable_finset_sum _ fun k _ => ?_
    exact Integrable.indicator (integrable_const _) (measurableSet_cellFull hv_meas A τ e k)

private lemma integrand_eq_cellFull_sum {m : ℕ} {Ω_aux : Type*}
    (v : (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → ℝ)
    (hv_mesh : ∀ ω, ∃ k : Fin (meshN + 1), v ω = meshPoint k.val)
    (A : Option (Fin m)) (f : Fin 4 → Fin 2 → Fin (meshN + 1) → ℝ) :
    ∀ ω, (∑ τ : Fin 4, ∑ e : Fin 2, ∑ k : Fin (meshN + 1),
      (cellFull v A τ e k).indicator (fun _ => f τ e k) ω) =
      f (keyClassOfKey ω.1) (if ω.2.1 A < ω.1 then (1 : Fin 2) else 0)
        (Classical.choose (hv_mesh ω)) := by
  intro ω
  let τ₀ : Fin 4 := keyClassOfKey ω.1
  let e₀ : Fin 2 := if ω.2.1 A < ω.1 then 1 else 0
  let k₀ : Fin (meshN + 1) := Classical.choose (hv_mesh ω)
  have hk₀ : v ω = meshPoint k₀.val := Classical.choose_spec (hv_mesh ω)
  have hmem : ω ∈ cellFull v A τ₀ e₀ k₀ := ⟨⟨rfl, rfl⟩, hk₀⟩
  rw [Finset.sum_eq_single τ₀]
  · rw [Finset.sum_eq_single e₀]
    · rw [Finset.sum_eq_single k₀]
      · rw [Set.indicator_of_mem hmem]
      · intro k _ hk
        have hnot : ω ∉ cellFull v A τ₀ e₀ k := fun h => hk (meshPoint_injOn_fin (h.2.symm.trans hk₀))
        simp [Set.indicator_of_notMem hnot]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    · intro e _ he
      rw [Finset.sum_eq_zero]
      intro k _
      have hnot : ω ∉ cellFull v A τ₀ e k := fun h => he h.1.2.symm
      simp [Set.indicator_of_notMem hnot]
    · intro h; exact absurd (Finset.mem_univ e₀) h
  · intro τ _ hτ
    rw [Finset.sum_eq_zero]
    intro e _
    rw [Finset.sum_eq_zero]
    intro k _
    have hnot : ω ∉ cellFull v A τ e k := fun h => hτ h.1.1.symm
    simp [Set.indicator_of_notMem hnot]
  · intro h; exact absurd (Finset.mem_univ τ₀) h

private lemma integral_T_eval_eq_condLaw {m : ℕ} {Ω_aux : Type*} [MeasurableSpace Ω_aux]
    (P_aux : Measure Ω_aux) [IsProbabilityMeasure P_aux]
    (T : CostTable) (q : ℝ)
    (v : (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → ℝ)
    (hv_meas : Measurable v)
    (hv_mesh : ∀ ω, ∃ k : Fin (meshN + 1), v ω = meshPoint k.val)
    (A : Option (Fin m)) :
    let P : Measure (ℝ × (Option (Fin m) → ℝ) × Ω_aux) :=
      ClmB1Cuts.u01.prod ((Measure.pi (fun _ : Option (Fin m) => ClmB1Cuts.u01)).prod P_aux)
    (∫ ω, T.eval (keyClassOfKey ω.1) (if ω.2.1 A < ω.1 then 1 else 0) q (v ω) ∂P) =
      ∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e * ∑ k : Fin (meshN + 1),
        condLaw P v A τ e k * T.eval τ e q (meshPoint k.val) := by
  intro P
  have heq : (fun ω : ℝ × (Option (Fin m) → ℝ) × Ω_aux =>
      T.eval (keyClassOfKey ω.1) (if ω.2.1 A < ω.1 then 1 else 0) q (v ω)) =
      fun ω => ∑ τ : Fin 4, ∑ e : Fin 2, ∑ k : Fin (meshN + 1),
        (cellFull v A τ e k).indicator (fun _ => T.eval τ e q (meshPoint k.val)) ω := by
    ext ω
    rw [integrand_eq_cellFull_sum v hv_mesh A (fun τ e k => T.eval τ e q (meshPoint k.val)) ω]
    have hk₀ : v ω = meshPoint (Classical.choose (hv_mesh ω)).val := Classical.choose_spec (hv_mesh ω)
    rw [← hk₀]
  rw [heq]
  exact integral_condLaw_eq P_aux v hv_meas hv_mesh A (fun τ e k => T.eval τ e q (meshPoint k.val))

private lemma basicControl_M_le {M t b : ℝ} (hM : 0 < M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hbt : b * M ≤ t) {k : Fin (meshN + 1)} (e : Fin 2) :
    b * basicControl M (if e = 1 then 1 - M else 0) (1 - meshPoint k.val) ≤
      basicControl t (if e = 1 then 1 - t else 0) (1 - meshPoint k.val) := by
  have hk : k.val ≤ meshN := Nat.lt_succ_iff.mp k.isLt
  have hv0 : 0 ≤ meshPoint k.val := div_nonneg (Nat.cast_nonneg _) meshN_pos.le
  have hv1 : meshPoint k.val ≤ 1 := by
    rw [meshPoint, div_le_one meshN_pos]; exact_mod_cast hk
  have h1v : 0 ≤ 1 - meshPoint k.val := sub_nonneg.mpr hv1
  rw [basicControl_at_one_sub_meshPoint _ _ hk, basicControl_at_one_sub_meshPoint _ _ hk]
  have ht0 : 0 ≤ t := le_trans (mul_nonneg hb0 hM.le) hbt
  fin_cases e
  · change b * smoothedControlBreakpoint M (if (0 : Fin 2) = 1 then 1 - M else 0) 0 (meshPoint k.val) ≤
      smoothedControlBreakpoint t (if (0 : Fin 2) = 1 then 1 - t else 0) 0 (meshPoint k.val)
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    unfold smoothedControlBreakpoint
    rw [if_pos rfl, if_pos rfl, zero_mul,
      min_eq_right (mul_nonneg hM.le hv0), min_eq_right (mul_nonneg ht0 hv0)]
    simp only [add_zero]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbt h1v
  · change b * smoothedControlBreakpoint M (if (1 : Fin 2) = 1 then 1 - M else 0) 0 (meshPoint k.val) ≤
      smoothedControlBreakpoint t (if (1 : Fin 2) = 1 then 1 - t else 0) 0 (meshPoint k.val)
    simp only [Fin.isValue, ↓reduceIte]
    unfold smoothedControlBreakpoint
    rw [if_pos rfl, if_pos rfl]
    have hL : M * (1 - meshPoint k.val) + min (M * meshPoint k.val) ((1 - M) * (1 - meshPoint k.val)) =
        min M (1 - meshPoint k.val) := by
      rcases le_total M (1 - meshPoint k.val) with h | h
      · rw [min_eq_left h, min_eq_left (by nlinarith)]
        ring
      · rw [min_eq_right h, min_eq_right (by nlinarith)]
        ring
    have hR : t * (1 - meshPoint k.val) + min (t * meshPoint k.val) ((1 - t) * (1 - meshPoint k.val)) =
        min t (1 - meshPoint k.val) := by
      rcases le_total t (1 - meshPoint k.val) with h | h
      · rw [min_eq_left h, min_eq_left (by nlinarith)]
        ring
      · rw [min_eq_right h, min_eq_right (by nlinarith)]
        ring
    rw [hL, hR]
    apply le_min
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hb0).trans hbt
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hb0).trans (mul_le_of_le_one_left h1v hb1)

private lemma basicControl_M_le_one_sub {M b : ℝ} (hM : 0 < M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hbt : b * M ≤ 1) {k : Fin (meshN + 1)} (e : Fin 2) :
    b * basicControl M (if e = 1 then 1 - M else 0) (1 - meshPoint k.val) ≤
      1 - meshPoint k.val := by
  have h := basicControl_M_le hM hb0 hb1 hbt (k := k) e
  have hk : k.val ≤ meshN := Nat.lt_succ_iff.mp k.isLt
  have hv0 : 0 ≤ meshPoint k.val := div_nonneg (Nat.cast_nonneg _) meshN_pos.le
  have hv1 : meshPoint k.val ≤ 1 := by
    rw [meshPoint, div_le_one meshN_pos]; exact_mod_cast hk
  rw [basicControl_at_one_sub_meshPoint 1 _ hk] at h
  refine h.trans ?_
  unfold smoothedControlBreakpoint
  rw [if_pos rfl]
  simp only [sub_self, ite_self, zero_mul, one_mul, min_eq_right hv0, add_zero, le_refl]

private lemma singleTerminal_split (T : CostTable) (q X γ : ℝ)
    (p : Fin 4 → Fin 2 → Fin (meshN + 1) → ℝ)
    (hp_sum : ∀ τ e, ∑ k : Fin (meshN + 1), p τ e k = 1) :
    (∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e *
      ∑ k : Fin (meshN + 1), p τ e k *
        (basicControl sec7M (if e = 1 then 1 - sec7M else 0) (1 - meshPoint k.val) - γ +
          (T.eval τ e q (meshPoint k.val) - T.evalBaseline q * X))) =
      (∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e *
        ∑ k : Fin (meshN + 1), p τ e k *
          basicControl sec7M (if e = 1 then 1 - sec7M else 0) (1 - meshPoint k.val)) -
        γ +
      ((∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e *
        ∑ k : Fin (meshN + 1), p τ e k * T.eval τ e q (meshPoint k.val)) -
        T.evalBaseline q * X) := by
  have h1 : ∀ τ e,
      (∑ k : Fin (meshN + 1), p τ e k *
        (basicControl sec7M (if e = 1 then 1 - sec7M else 0) (1 - meshPoint k.val) - γ +
          (T.eval τ e q (meshPoint k.val) - T.evalBaseline q * X))) =
      (∑ k : Fin (meshN + 1), p τ e k *
        basicControl sec7M (if e = 1 then 1 - sec7M else 0) (1 - meshPoint k.val)) -
        γ +
      ((∑ k : Fin (meshN + 1), p τ e k * T.eval τ e q (meshPoint k.val)) -
        T.evalBaseline q * X) := by
    intro τ e
    have hconst : ∀ c : ℝ, ∑ k : Fin (meshN + 1), p τ e k * c = c := fun c => by
      rw [← Finset.sum_mul, hp_sum τ e, one_mul]
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hconst]
  have hwconst : ∀ c : ℝ, ∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e * c = c := fun c => by
    simp_rw [← Finset.sum_mul, wVal_sum, one_mul]
  simp_rw [h1, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hwconst]

lemma part3_terminal (T : CostTable) (hT : T.Valid)
    (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) maxExposure)
    (X : ℝ) (hX : X ∈ Set.Icc (1 - Real.exp (-q)) (min 1 q)) :
    (∀ (b : ℝ), 0 ≤ b →
      ∀ (m : ℕ) (d : Fin m → ℝ),
        (∀ j : Fin m, 0 ≤ d j) →
        ∀ {Ω_aux : Type*} [MeasurableSpace Ω_aux]
          (P_aux : Measure Ω_aux) [IsProbabilityMeasure P_aux]
          (v : (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → ℝ),
          Measurable v →
          (∀ ω, ∃ k : Fin (meshN + 1), v ω = meshPoint k.val) →
          (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ φ : Option (Fin m) → ℝ,
            (∀ j, φ j ∈ Set.Icc (0 : ℝ) 1) →
            ∫ ω_aux, v (θ, φ, ω_aux) ∂P_aux ∈ Set.Icc X (min 1 q)) →
          let P : Measure (ℝ × (Option (Fin m) → ℝ) × Ω_aux) :=
            ClmB1Cuts.u01.prod ((Measure.pi (fun _ : Option (Fin m) => ClmB1Cuts.u01)).prod P_aux)
          0 ≤ b * (Finset.univ.sup' Finset.univ_nonempty (fun A : Option (Fin m) =>
            ∫ ω, T.eval (keyClassOfKey ω.1)
              (if ω.2.1 A < ω.1 then 1 else 0) q (v ω) ∂P) -
            T.evalBaseline q * X)) ∧
    (∀ (γ : ℝ), ClmB1Cuts.singleTerminalM1Passes γ T q X →
      ∀ (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 →
      ∀ (b : ℝ), b ∈ Set.Icc (0 : ℝ) (min 1 (t / sec7M)) →
      ∀ (m : ℕ) (d : Fin m → ℝ),
        (∀ j : Fin m, 0 ≤ d j) →
        (∑ j : Fin m, d j = 1 - t) →
        ∀ (Z : ℝ → (Option (Fin m) → ℝ) → ℝ → ℝ),
          let x : ℝ → (Option (Fin m) → ℝ) → ℝ := fun θ φ =>
            ∑ j : Fin m, if φ (some j) < θ then d j else 0
          (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ φ : Option (Fin m) → ℝ,
            (∀ j, φ j ∈ Set.Icc (0 : ℝ) 1) → IsControl t (x θ φ) (Z θ φ)) →
          (∀ k : Fin (meshN + 1),
            Measurable (fun p : ℝ × (Option (Fin m) → ℝ) => Z p.1 p.2 (1 - meshPoint k.val))) →
          (0 < 1 - t →
            ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ φ : Option (Fin m) → ℝ,
            (∀ j, φ j ∈ Set.Icc (0 : ℝ) 1) →
            ∀ k : Fin (meshN + 1),
              (1 - x θ φ / (1 - t)) * basicControl t 0 (1 - meshPoint k.val) +
              (x θ φ / (1 - t)) * basicControl t (1 - t) (1 - meshPoint k.val) ≤
                Z θ φ (1 - meshPoint k.val)) →
          ∀ {Ω_aux : Type*} [MeasurableSpace Ω_aux]
            (P_aux : Measure Ω_aux) [IsProbabilityMeasure P_aux]
            (v : (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → ℝ),
            Measurable v →
            (∀ ω, ∃ k : Fin (meshN + 1), v ω = meshPoint k.val) →
            (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ φ : Option (Fin m) → ℝ,
              (∀ j, φ j ∈ Set.Icc (0 : ℝ) 1) →
              ∫ ω_aux, v (θ, φ, ω_aux) ∂P_aux ∈ Set.Icc X (min 1 q)) →
            let P : Measure (ℝ × (Option (Fin m) → ℝ) × Ω_aux) :=
              ClmB1Cuts.u01.prod ((Measure.pi (fun _ : Option (Fin m) => ClmB1Cuts.u01)).prod P_aux)
            0 ≤ (∫ ω, Z ω.1 ω.2.1 (1 - v ω) ∂P - γ * b) +
              b * (Finset.univ.sup' Finset.univ_nonempty (fun A : Option (Fin m) =>
                ∫ ω, T.eval (keyClassOfKey ω.1)
                  (if ω.2.1 A < ω.1 then 1 else 0) q (v ω) ∂P) -
                T.evalBaseline q * X)) := by
  have ha0 : 0 ≤ T.evalBaseline q := (hT.2.1 q hq).1
  have hF_ge : ∀ τ e (k : Fin (meshN + 1)),
      T.evalBaseline q * meshPoint k.val ≤ T.eval τ e q (meshPoint k.val) := by
    intro τ e k
    have hk : k.val ≤ meshN := Nat.lt_succ_iff.mp k.isLt
    have hv : meshPoint k.val ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) meshN_pos.le,
       by rw [meshPoint, div_le_one meshN_pos]; exact_mod_cast hk⟩
    exact ((hT.2.2 τ e q hq).1 (meshPoint k.val) hv).2.1
  refine ⟨?_, ?_⟩
  · -- Unmarked terminal test
    intro b hb m d _ Ω_aux _ P_aux _ v hv_meas hv_mesh hv_mean P
    have hge_none : T.evalBaseline q * X ≤
        ∫ ω, T.eval (keyClassOfKey ω.1) (if ω.2.1 none < ω.1 then 1 else 0) q (v ω) ∂P := by
      rw [integral_T_eval_eq_condLaw P_aux T q v hv_meas hv_mesh none]
      have hterm : ∀ τ e, T.evalBaseline q * X ≤
          ∑ k : Fin (meshN + 1), condLaw P v none τ e k * T.eval τ e q (meshPoint k.val) := by
        intro τ e
        have hmean := (condLaw_mean_mem P_aux v hv_meas hv_mesh hv_mean none τ e).1
        have h1 : T.evalBaseline q * X ≤
            T.evalBaseline q * ∑ k : Fin (meshN + 1), condLaw P v none τ e k * meshPoint k.val :=
          mul_le_mul_of_nonneg_left hmean ha0
        have h2 : T.evalBaseline q * ∑ k : Fin (meshN + 1), condLaw P v none τ e k * meshPoint k.val =
            ∑ k : Fin (meshN + 1), condLaw P v none τ e k * (T.evalBaseline q * meshPoint k.val) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        have h3 : ∑ k : Fin (meshN + 1), condLaw P v none τ e k * (T.evalBaseline q * meshPoint k.val) ≤
            ∑ k : Fin (meshN + 1), condLaw P v none τ e k * T.eval τ e q (meshPoint k.val) :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hF_ge τ e k) (condLaw_nonneg P v none τ e k)
        exact h1.trans (h2.symm ▸ h3)
      calc
        T.evalBaseline q * X = ∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e * (T.evalBaseline q * X) := by
          simp_rw [← Finset.sum_mul, wVal_sum, one_mul]
        _ ≤ ∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e *
            ∑ k : Fin (meshN + 1), condLaw P v none τ e k * T.eval τ e q (meshPoint k.val) :=
          Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun e _ =>
            mul_le_mul_of_nonneg_left (hterm τ e) (wVal_pos τ e).le
    have hsup := Finset.le_sup' (fun A : Option (Fin m) =>
      ∫ ω, T.eval (keyClassOfKey ω.1) (if ω.2.1 A < ω.1 then 1 else 0) q (v ω) ∂P)
      (Finset.mem_univ (none : Option (Fin m)))
    exact mul_nonneg hb (sub_nonneg.mpr (hge_none.trans hsup))
  · -- Marked terminal test
    intro γ hM1 t ht b hb m d hd hd_sum Z x hZ hZ_meas hZ_chord Ω_aux _ P_aux _ v hv_meas hv_mesh hv_mean P
    have hMpos : (0 : ℝ) < sec7M := by norm_num [sec7M, sec7MQ]
    have hae := ae_mem_Icc_P m P_aux
    have hv_Icc : ∀ ω, 1 - v ω ∈ Set.Icc (0 : ℝ) 1 := by
      intro ω
      rcases hv_mesh ω with ⟨k, hk⟩
      have hk_le : k.val ≤ meshN := Nat.lt_succ_iff.mp k.isLt
      rw [hk]
      refine ⟨sub_nonneg.mpr (by rw [meshPoint, div_le_one meshN_pos]; exact_mod_cast hk_le),
        sub_le_self 1 (div_nonneg (Nat.cast_nonneg _) meshN_pos.le)⟩
    have hZ_decomp : (fun ω : ℝ × (Option (Fin m) → ℝ) × Ω_aux => Z ω.1 ω.2.1 (1 - v ω)) =
        fun ω => ∑ k : Fin (meshN + 1),
          {ω' | v ω' = meshPoint k.val}.indicator (fun ω' => Z ω'.1 ω'.2.1 (1 - meshPoint k.val)) ω := by
      ext ω
      rcases hv_mesh ω with ⟨k₀, hk₀⟩
      rw [hk₀, Finset.sum_eq_single k₀]
      · have hmem₀ : ω ∈ {ω' | v ω' = meshPoint k₀.val} := hk₀
        rw [Set.indicator_of_mem hmem₀]
      · intro k _ hkne
        have hnot : ω ∉ {ω' | v ω' = meshPoint k.val} := fun h =>
          hkne (meshPoint_injOn_fin (h.symm.trans hk₀))
        simp [Set.indicator_of_notMem hnot]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    have hZ_int : Integrable (fun ω : ℝ × (Option (Fin m) → ℝ) × Ω_aux => Z ω.1 ω.2.1 (1 - v ω)) P := by
      rw [hZ_decomp]
      refine integrable_finset_sum _ fun k _ => ?_
      have hmeas_k : Measurable (fun ω : ℝ × (Option (Fin m) → ℝ) × Ω_aux =>
          {ω' | v ω' = meshPoint k.val}.indicator (fun ω' => Z ω'.1 ω'.2.1 (1 - meshPoint k.val)) ω) :=
        Measurable.indicator ((hZ_meas k).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
          (hv_meas (measurableSet_singleton _))
      refine Integrable.of_bound hmeas_k.aestronglyMeasurable t ?_
      filter_upwards [hae] with ω hω
      by_cases hmem : ω ∈ {ω' | v ω' = meshPoint k.val}
      · rw [Set.indicator_of_mem hmem]
        have hctrl := hZ ω.1 hω.1 ω.2.1 hω.2
        have hk_le : k.val ≤ meshN := Nat.lt_succ_iff.mp k.isLt
        have h1v : 1 - meshPoint k.val ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨sub_nonneg.mpr (by rw [meshPoint, div_le_one meshN_pos]; exact_mod_cast hk_le),
           sub_le_self 1 (div_nonneg (Nat.cast_nonneg _) meshN_pos.le)⟩
        have hlo : 0 ≤ Z ω.1 ω.2.1 (1 - meshPoint k.val) :=
          (mul_nonneg ht.1.le h1v.1).trans (hctrl.2.2.2.2 _ h1v)
        have hhi : Z ω.1 ω.2.1 (1 - meshPoint k.val) ≤ t := isControl_le_t hctrl h1v
        rw [Real.norm_of_nonneg hlo]
        exact hhi
      · rw [Set.indicator_of_notMem hmem, norm_zero]
        exact ht.1.le
    have ht_int : Integrable (fun ω : ℝ × (Option (Fin m) → ℝ) × Ω_aux => t * (1 - v ω)) P :=
      Integrable.of_bound
        ((measurable_const.mul (measurable_const.sub hv_meas)).aestronglyMeasurable) t
        (ae_of_all P fun ω => by
          have h1v := hv_Icc ω
          rw [Real.norm_of_nonneg (mul_nonneg ht.1.le h1v.1)]
          exact mul_le_of_le_one_right ht.1.le h1v.2)
    have hZ_ge_t : ∀ᵐ ω ∂P, t * (1 - v ω) ≤ Z ω.1 ω.2.1 (1 - v ω) := by
      filter_upwards [hae] with ω hω
      exact (hZ ω.1 hω.1 ω.2.1 hω.2).2.2.2.2 (1 - v ω) (hv_Icc ω)
    have ht_le_intZ : ∫ ω, t * (1 - v ω) ∂P ≤ ∫ ω, Z ω.1 ω.2.1 (1 - v ω) ∂P :=
      integral_mono_ae ht_int hZ_int hZ_ge_t
    rcases eq_or_lt_of_le hb.1 with rfl | hb_pos
    · have h0 : 0 ≤ ∫ ω, t * (1 - v ω) ∂P :=
        integral_nonneg fun ω => mul_nonneg ht.1.le (hv_Icc ω).1
      simp only [mul_zero, zero_mul, sub_zero, add_zero]
      linarith
    · have hb1 : b ≤ 1 := hb.2.trans (min_le_left _ _)
      have hbt : b * sec7M ≤ t := (le_div_iff₀ hMpos).mp (hb.2.trans (min_le_right _ _))
      have hsup_ge : ∀ A : Option (Fin m),
          ∫ ω, T.eval (keyClassOfKey ω.1) (if ω.2.1 A < ω.1 then 1 else 0) q (v ω) ∂P ≤
          Finset.univ.sup' Finset.univ_nonempty (fun A : Option (Fin m) =>
            ∫ ω, T.eval (keyClassOfKey ω.1) (if ω.2.1 A < ω.1 then 1 else 0) q (v ω) ∂P) :=
        fun A => Finset.le_sup' (fun A : Option (Fin m) =>
          ∫ ω, T.eval (keyClassOfKey ω.1) (if ω.2.1 A < ω.1 then 1 else 0) q (v ω) ∂P)
          (Finset.mem_univ A)
      rcases eq_or_lt_of_le (sub_nonneg.mpr ht.2) with h1t_zero | h1t_pos
      · -- Case `1 - t = 0`, i.e., `t = 1`
        have ht1 : t = 1 := by linarith
        let p := condLaw P v none
        have hp_nonneg : ∀ τ e k, 0 ≤ p τ e k := fun τ e k => condLaw_nonneg P v none τ e k
        have hp_sum : ∀ τ e, ∑ k : Fin (meshN + 1), p τ e k = 1 :=
          fun τ e => condLaw_sum_eq_one P_aux v hv_meas hv_mesh none τ e
        have hp_mean : ∀ τ e, ∑ k : Fin (meshN + 1), p τ e k * meshPoint k.val ∈ Set.Icc X (min 1 q) :=
          fun τ e => condLaw_mean_mem P_aux v hv_meas hv_mesh hv_mean none τ e
        have hpass : 0 ≤ ∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e *
            ∑ k : Fin (meshN + 1), p τ e k *
              (basicControl sec7M (if e = 1 then 1 - sec7M else 0) (1 - meshPoint k.val) - γ +
                (T.eval τ e q (meshPoint k.val) - T.evalBaseline q * X)) :=
          hM1 p hp_nonneg hp_sum hp_mean
        rw [singleTerminal_split T q X γ p hp_sum] at hpass
        have hpass_b := mul_nonneg hb_pos.le hpass
        have hgain_bound :
            b * (∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e * ∑ k : Fin (meshN + 1), p τ e k *
              basicControl sec7M (if e = 1 then 1 - sec7M else 0) (1 - meshPoint k.val)) ≤
            ∫ ω, t * (1 - v ω) ∂P := by
          have h1 : b * (∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e * ∑ k : Fin (meshN + 1), p τ e k *
              basicControl sec7M (if e = 1 then 1 - sec7M else 0) (1 - meshPoint k.val)) ≤
              ∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e * ∑ k : Fin (meshN + 1), p τ e k *
                (1 - meshPoint k.val) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun τ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun e _ => ?_
            rw [mul_left_comm]
            refine mul_le_mul_of_nonneg_left ?_ (wVal_pos τ e).le
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun k _ => ?_
            rw [mul_left_comm]
            exact mul_le_mul_of_nonneg_left
              (basicControl_M_le_one_sub hMpos hb_pos.le hb1 (by linarith [hbt, ht1]) e)
              (hp_nonneg τ e k)
          have h2 : (∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e * ∑ k : Fin (meshN + 1), p τ e k *
              (1 - meshPoint k.val)) = ∫ ω, t * (1 - v ω) ∂P := by
            dsimp only [p]
            rw [← integral_condLaw_eq P_aux v hv_meas hv_mesh none
              (fun _ _ k => 1 - meshPoint k.val)]
            refine integral_congr_ae (ae_of_all P fun ω => ?_)
            dsimp only
            rw [integrand_eq_cellFull_sum v hv_mesh none (fun _ _ k => 1 - meshPoint k.val) ω]
            have hk₀ : v ω = meshPoint (Classical.choose (hv_mesh ω)).val :=
              Classical.choose_spec (hv_mesh ω)
            rw [← hk₀, ht1, one_mul]
          exact h1.trans h2.le
        have hT_eq : (∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e * ∑ k : Fin (meshN + 1), p τ e k *
            T.eval τ e q (meshPoint k.val)) =
            ∫ ω, T.eval (keyClassOfKey ω.1) (if ω.2.1 none < ω.1 then 1 else 0) q (v ω) ∂P :=
          (integral_T_eval_eq_condLaw P_aux T q v hv_meas hv_mesh none).symm
        have hT_le := hsup_ge none
        rw [hT_eq, mul_add, mul_sub, mul_sub] at hpass_b
        have hT_le_b := mul_le_mul_of_nonneg_left hT_le hb_pos.le
        linarith [ht_le_intZ, hgain_bound, hT_le_b, hpass_b]
      · -- Case `0 < 1 - t`
        let μ : Fin m → ℝ := fun j => d j / (1 - t)
        have hμ_nonneg : ∀ j : Fin m, 0 ≤ μ j := fun j => div_nonneg (hd j) h1t_pos.le
        have hμ_sum : ∑ j : Fin m, μ j = 1 := by
          dsimp [μ]
          rw [← Finset.sum_div, hd_sum, div_self h1t_pos.ne']
        have hj_pass : ∀ j : Fin m,
            0 ≤ μ j * b *
              ((∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e * ∑ k : Fin (meshN + 1),
                condLaw P v (some j) τ e k *
                  basicControl sec7M (if e = 1 then 1 - sec7M else 0) (1 - meshPoint k.val)) -
                γ +
                (∫ ω, T.eval (keyClassOfKey ω.1)
                  (if ω.2.1 (some j) < ω.1 then 1 else 0) q (v ω) ∂P -
                  T.evalBaseline q * X)) := by
          intro j
          let pj := condLaw P v (some j)
          have hp_nonneg : ∀ τ e k, 0 ≤ pj τ e k := fun τ e k => condLaw_nonneg P v (some j) τ e k
          have hp_sum : ∀ τ e, ∑ k : Fin (meshN + 1), pj τ e k = 1 :=
            fun τ e => condLaw_sum_eq_one P_aux v hv_meas hv_mesh (some j) τ e
          have hp_mean : ∀ τ e, ∑ k : Fin (meshN + 1), pj τ e k * meshPoint k.val ∈ Set.Icc X (min 1 q) :=
            fun τ e => condLaw_mean_mem P_aux v hv_meas hv_mesh hv_mean (some j) τ e
          have hpass : 0 ≤ ∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e *
              ∑ k : Fin (meshN + 1), pj τ e k *
                (basicControl sec7M (if e = 1 then 1 - sec7M else 0) (1 - meshPoint k.val) - γ +
                  (T.eval τ e q (meshPoint k.val) - T.evalBaseline q * X)) :=
            hM1 pj hp_nonneg hp_sum hp_mean
          rw [singleTerminal_split T q X γ pj hp_sum] at hpass
          dsimp only [pj] at hpass
          rw [← integral_T_eval_eq_condLaw P_aux T q v hv_meas hv_mesh (some j)] at hpass
          exact mul_nonneg (mul_nonneg (hμ_nonneg j) hb_pos.le) hpass
        have hsum_pass : 0 ≤ ∑ j : Fin m, μ j * b *
            ((∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e * ∑ k : Fin (meshN + 1),
              condLaw P v (some j) τ e k *
                basicControl sec7M (if e = 1 then 1 - sec7M else 0) (1 - meshPoint k.val)) -
              γ +
              (∫ ω, T.eval (keyClassOfKey ω.1)
                (if ω.2.1 (some j) < ω.1 then 1 else 0) q (v ω) ∂P -
                T.evalBaseline q * X)) :=
          Finset.sum_nonneg fun j _ => hj_pass j
        let gain_j : Fin m → (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → ℝ := fun j ω =>
          basicControl t (if ω.2.1 (some j) < ω.1 then 1 - t else 0) (1 - v ω)
        have hgain_j_int : ∀ j : Fin m, Integrable (gain_j j) P := by
          intro j
          have heq : gain_j j = fun ω => ∑ τ : Fin 4, ∑ e : Fin 2, ∑ k : Fin (meshN + 1),
              (cellFull v (some j) τ e k).indicator
                (fun _ => basicControl t (if e = 1 then 1 - t else 0) (1 - meshPoint k.val)) ω := by
            ext ω
            rw [integrand_eq_cellFull_sum v hv_mesh (some j)
              (fun _ e k => basicControl t (if e = 1 then 1 - t else 0) (1 - meshPoint k.val)) ω]
            have hk₀ : v ω = meshPoint (Classical.choose (hv_mesh ω)).val :=
              Classical.choose_spec (hv_mesh ω)
            dsimp only [gain_j]
            rw [← hk₀]
            by_cases hlt : ω.2.1 (some j) < ω.1 <;> simp [hlt]
          rw [heq]
          refine integrable_finset_sum _ fun τ _ => integrable_finset_sum _ fun e _ =>
            integrable_finset_sum _ fun k _ =>
              Integrable.indicator (integrable_const _) (measurableSet_cellFull hv_meas (some j) τ e k)
        have hgain_j_bound : ∀ j : Fin m,
            b * (∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e * ∑ k : Fin (meshN + 1),
              condLaw P v (some j) τ e k *
                basicControl sec7M (if e = 1 then 1 - sec7M else 0) (1 - meshPoint k.val)) ≤
            ∫ ω, gain_j j ω ∂P := by
          intro j
          have h1 : b * (∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e * ∑ k : Fin (meshN + 1),
              condLaw P v (some j) τ e k *
                basicControl sec7M (if e = 1 then 1 - sec7M else 0) (1 - meshPoint k.val)) ≤
              ∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e * ∑ k : Fin (meshN + 1),
                condLaw P v (some j) τ e k *
                  basicControl t (if e = 1 then 1 - t else 0) (1 - meshPoint k.val) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun τ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun e _ => ?_
            rw [mul_left_comm]
            refine mul_le_mul_of_nonneg_left ?_ (wVal_pos τ e).le
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun k _ => ?_
            rw [mul_left_comm]
            exact mul_le_mul_of_nonneg_left (basicControl_M_le hMpos hb_pos.le hb1 hbt e)
              (condLaw_nonneg P v (some j) τ e k)
          have h2 : (∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e * ∑ k : Fin (meshN + 1),
              condLaw P v (some j) τ e k *
                basicControl t (if e = 1 then 1 - t else 0) (1 - meshPoint k.val)) =
              ∫ ω, gain_j j ω ∂P := by
            rw [← integral_condLaw_eq P_aux v hv_meas hv_mesh (some j)
              (fun _ e k => basicControl t (if e = 1 then 1 - t else 0) (1 - meshPoint k.val))]
            refine integral_congr_ae (ae_of_all P fun ω => ?_)
            dsimp only
            rw [integrand_eq_cellFull_sum v hv_mesh (some j)
              (fun _ e k => basicControl t (if e = 1 then 1 - t else 0) (1 - meshPoint k.val)) ω]
            have hk₀ : v ω = meshPoint (Classical.choose (hv_mesh ω)).val :=
              Classical.choose_spec (hv_mesh ω)
            dsimp only [gain_j]
            rw [← hk₀]
            by_cases hlt : ω.2.1 (some j) < ω.1 <;> simp [hlt]
          exact h1.trans h2.le
        have hgain_sum_le :
            (∑ j : Fin m, μ j * b *
              (∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e * ∑ k : Fin (meshN + 1),
                condLaw P v (some j) τ e k *
                  basicControl sec7M (if e = 1 then 1 - sec7M else 0) (1 - meshPoint k.val))) ≤
            ∫ ω, Z ω.1 ω.2.1 (1 - v ω) ∂P := by
          have h1 : (∑ j : Fin m, μ j * b *
              (∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e * ∑ k : Fin (meshN + 1),
                condLaw P v (some j) τ e k *
                  basicControl sec7M (if e = 1 then 1 - sec7M else 0) (1 - meshPoint k.val))) ≤
              ∑ j : Fin m, μ j * ∫ ω, gain_j j ω ∂P := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (hgain_j_bound j) (hμ_nonneg j)
          have h2 : (∑ j : Fin m, μ j * ∫ ω, gain_j j ω ∂P) =
              ∫ ω, (∑ j : Fin m, μ j * gain_j j ω) ∂P := by
            simp_rw [← integral_const_mul]
            rw [← integral_finset_sum Finset.univ (fun j _ => (hgain_j_int j).const_mul (μ j))]
          have h3_ae : (fun ω : ℝ × (Option (Fin m) → ℝ) × Ω_aux => ∑ j : Fin m, μ j * gain_j j ω) ≤ᵐ[P]
              fun ω => Z ω.1 ω.2.1 (1 - v ω) := by
            filter_upwards [hae] with ω hω
            rcases hv_mesh ω with ⟨k₀, hk₀⟩
            rw [hk₀]
            have hdecomp_j : (∑ j : Fin m, μ j * gain_j j ω) =
                (1 - x ω.1 ω.2.1 / (1 - t)) * basicControl t 0 (1 - meshPoint k₀.val) +
                (x ω.1 ω.2.1 / (1 - t)) * basicControl t (1 - t) (1 - meshPoint k₀.val) := by
              have hsplit_j : ∀ j : Fin m, μ j * gain_j j ω =
                  (if ω.2.1 (some j) < ω.1 then (0 : ℝ) else μ j) *
                    basicControl t 0 (1 - meshPoint k₀.val) +
                  (if ω.2.1 (some j) < ω.1 then μ j else 0) *
                    basicControl t (1 - t) (1 - meshPoint k₀.val) := by
                intro j
                dsimp [gain_j]
                rw [hk₀]
                split_ifs <;> ring
              simp_rw [hsplit_j, Finset.sum_add_distrib, ← Finset.sum_mul]
              have h_yes : (∑ j : Fin m, if ω.2.1 (some j) < ω.1 then μ j else 0) =
                  x ω.1 ω.2.1 / (1 - t) := by
                dsimp [x, μ]
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun j _ => ?_
                split_ifs <;> simp
              have h_no : (∑ j : Fin m, if ω.2.1 (some j) < ω.1 then (0 : ℝ) else μ j) =
                  1 - x ω.1 ω.2.1 / (1 - t) := by
                have hadd : (∑ j : Fin m, if ω.2.1 (some j) < ω.1 then (0 : ℝ) else μ j) +
                    (∑ j : Fin m, if ω.2.1 (some j) < ω.1 then μ j else 0) = ∑ j : Fin m, μ j := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  split_ifs <;> ring
                linarith [hμ_sum, h_yes]
              rw [h_yes, h_no]
            rw [hdecomp_j]
            exact hZ_chord h1t_pos ω.1 hω.1 ω.2.1 hω.2 k₀
          have h3 : (∫ ω, (∑ j : Fin m, μ j * gain_j j ω) ∂P) ≤
              ∫ ω, Z ω.1 ω.2.1 (1 - v ω) ∂P :=
            integral_mono_ae (integrable_finset_sum _ fun j _ => (hgain_j_int j).const_mul (μ j))
              hZ_int h3_ae
          exact h1.trans (h2.symm ▸ h3)
        have hgamma_eq : (∑ j : Fin m, μ j * b * γ) = γ * b := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, hμ_sum, one_mul, mul_comm]
        have hT_sum_le : (∑ j : Fin m, μ j * b *
            (∫ ω, T.eval (keyClassOfKey ω.1) (if ω.2.1 (some j) < ω.1 then 1 else 0) q (v ω) ∂P -
              T.evalBaseline q * X)) ≤
            b * (Finset.univ.sup' Finset.univ_nonempty (fun A : Option (Fin m) =>
              ∫ ω, T.eval (keyClassOfKey ω.1) (if ω.2.1 A < ω.1 then 1 else 0) q (v ω) ∂P) -
              T.evalBaseline q * X) := by
          calc
            ∑ j : Fin m, μ j * b *
                (∫ ω, T.eval (keyClassOfKey ω.1) (if ω.2.1 (some j) < ω.1 then 1 else 0) q (v ω) ∂P -
                  T.evalBaseline q * X)
              ≤ ∑ j : Fin m, μ j * b *
                  (Finset.univ.sup' Finset.univ_nonempty (fun A : Option (Fin m) =>
                    ∫ ω, T.eval (keyClassOfKey ω.1) (if ω.2.1 A < ω.1 then 1 else 0) q (v ω) ∂P) -
                    T.evalBaseline q * X) := by
                refine Finset.sum_le_sum fun j _ => ?_
                exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hsup_ge (some j)) _)
                  (mul_nonneg (hμ_nonneg j) hb_pos.le)
            _ = b * (Finset.univ.sup' Finset.univ_nonempty (fun A : Option (Fin m) =>
                  ∫ ω, T.eval (keyClassOfKey ω.1) (if ω.2.1 A < ω.1 then 1 else 0) q (v ω) ∂P) -
                  T.evalBaseline q * X) := by
                rw [← Finset.sum_mul, ← Finset.sum_mul, hμ_sum, one_mul]
        have hsplit_sum : (∑ j : Fin m, μ j * b *
            ((∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e * ∑ k : Fin (meshN + 1),
              condLaw P v (some j) τ e k *
                basicControl sec7M (if e = 1 then 1 - sec7M else 0) (1 - meshPoint k.val)) -
              γ +
              (∫ ω, T.eval (keyClassOfKey ω.1)
                (if ω.2.1 (some j) < ω.1 then 1 else 0) q (v ω) ∂P -
                T.evalBaseline q * X))) =
            (∑ j : Fin m, μ j * b *
              (∑ τ : Fin 4, ∑ e : Fin 2, wVal τ e * ∑ k : Fin (meshN + 1),
                condLaw P v (some j) τ e k *
                  basicControl sec7M (if e = 1 then 1 - sec7M else 0) (1 - meshPoint k.val))) -
            (∑ j : Fin m, μ j * b * γ) +
            (∑ j : Fin m, μ j * b *
              (∫ ω, T.eval (keyClassOfKey ω.1)
                (if ω.2.1 (some j) < ω.1 then 1 else 0) q (v ω) ∂P -
                T.evalBaseline q * X)) := by
          simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [hsplit_sum, hgamma_eq] at hsum_pass
        linarith [hgain_sum_le, hT_sum_le]

end Proof_clm_b1_cuts

end UL
