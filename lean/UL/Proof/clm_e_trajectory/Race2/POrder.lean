import Mathlib
import UL.Stmt.clm_e_trajectory
import UL.Proof.lem_4_2.Race2.History
import UL.Proof.lem_4_2.Race2.Measure

set_option autoImplicit false

namespace UL.Proof_clm_e_trajectory_Race2.POrder

open MeasureTheory
open scoped ENNReal
open UL.Proof_lem_4_2_Race2

/-! ### Helper lemmas for injective keys and `keyMeasure` -/

private lemma permanentOrderOfKeys_rank_lt_iff_of_inj {V : Type*} [Fintype V]
    {θ : V → ℝ} (hinj : Function.Injective θ) (j i : V) :
    (permanentOrderOfKeys θ).rank j < (permanentOrderOfKeys θ).rank i ↔ θ j < θ i := by
  rw [permanentOrderOfKeys_rank_lt_iff]
  constructor
  · rintro (hlt | ⟨heq, hrank⟩)
    · exact hlt
    · have hji : j = i := hinj heq
      subst hji
      exact absurd hrank (lt_irrefl _)
  · exact Or.inl

private lemma injective_base_of_extendKeysWithPhantom {V : Type*} {θ : V → ℝ} {θ_ph : ℝ}
    (hinj : Function.Injective (extendKeysWithPhantom θ θ_ph)) :
    Function.Injective θ := by
  intro a b hab
  have h : (WithPhantom.base a : WithPhantom V) = .base b := hinj hab
  cases h
  rfl

/-! ### 1. Almost-sure injectivity of `keyMeasure` -/

theorem keyMeasure_ae_injective (V : Type*) [Fintype V] :
    ∀ᵐ θ ∂keyMeasure V, Function.Injective θ := by
  letI : DecidableEq V := Classical.decEq V
  haveI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbability
  haveI : IsProbabilityMeasure (keyMeasure V) := keyMeasure_isProbability V
  change ∀ᵐ θ ∂keyMeasure V, ∀ u v : V, θ u = θ v → u = v
  rw [ae_all_iff]
  intro u
  rw [ae_all_iff]
  intro v
  by_cases huv : u = v
  · exact Filter.Eventually.of_forall fun _ _ => huv
  · rw [ae_iff]
    have hset : {θ : V → ℝ | ¬(θ u = θ v → u = v)} =
        (fun θ : V → ℝ => (θ u, θ v)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by
      ext θ
      simp [huv]
    have hf : Measurable (fun θ : V → ℝ => (θ u, θ v)) :=
      (measurable_pi_apply u).prodMk (measurable_pi_apply v)
    have hpair : Measure.map (fun θ : V → ℝ => (θ u, θ v)) (keyMeasure V) =
        uniformUnitMeasure.prod uniformUnitMeasure := by
      refine (Measure.prod_eq fun s t hs ht => ?_).symm
      rw [Measure.map_apply hf (hs.prod ht)]
      let g : V → Set ℝ := fun w => if w = u then s else if w = v then t else Set.univ
      have hpre : (fun θ : V → ℝ => (θ u, θ v)) ⁻¹' (s ×ˢ t) = Set.univ.pi g := by
        ext θ
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, g]
        constructor
        · rintro ⟨hu, hv⟩ w
          split_ifs with h1 h2
          · exact h1 ▸ hu
          · exact h2 ▸ hv
          · trivial
        · intro h
          exact ⟨by simpa using h u, by simpa [Ne.symm huv] using h v⟩
      rw [hpre, keyMeasure, Measure.pi_pi]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
      have hv_mem : v ∈ Finset.univ.erase u :=
        Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase u) _ hv_mem]
      have hrest : ∏ w ∈ (Finset.univ.erase u).erase v, uniformUnitMeasure (g w) = 1 := by
        refine Finset.prod_eq_one fun w hw => ?_
        have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
        have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        simp [g, hwu, hwv]
      simp [g, Ne.symm huv, hrest]
    have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [hset, ← Measure.map_apply hf hdiag, hpair, Measure.prod_apply hdiag]
    have hslice : ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
      intro x
      ext y
      simp [eq_comm]
    simp [hslice, uniformUnitMeasure_singleton]

/-! ### 2. Measure preservation of `extendKeysWithPhantom` -/

theorem measurePreserving_extendKeysWithPhantom (V : Type*) [Fintype V] :
    MeasureTheory.MeasurePreserving
      (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2)
      ((keyMeasure V).prod uniformUnitMeasure)
      (keyMeasure (WithPhantom V)) := by
  haveI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbability
  haveI : IsProbabilityMeasure (keyMeasure V) := keyMeasure_isProbability V
  have hf : Measurable (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) := by
    refine measurable_pi_lambda _ fun x => ?_
    cases x with
    | base v => exact (measurable_pi_apply v).comp measurable_fst
    | phantom => exact measurable_snd
  refine ⟨hf, ?_⟩
  change Measure.map (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2)
      ((keyMeasure V).prod uniformUnitMeasure) =
    Measure.pi (fun _ : WithPhantom V => uniformUnitMeasure)
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun v : V => s (.base v)) ×ˢ s .phantom := by
    ext ⟨θ, θ_ph⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      exact ⟨fun v => h (.base v), h .phantom⟩
    · rintro ⟨h1, h2⟩ x
      cases x with
      | base v => exact h1 v
      | phantom => exact h2
  rw [hpre, Measure.prod_prod, keyMeasure, Measure.pi_pi]
  have hprod : ∏ x : WithPhantom V, uniformUnitMeasure (s x) =
      ∏ o : Option V, uniformUnitMeasure (s ((WithPhantom.equivOption V).symm o)) :=
    Fintype.prod_equiv (WithPhantom.equivOption V) _ _ (fun x => by cases x <;> rfl)
  rw [hprod, Fintype.prod_option, mul_comm]
  rfl

/-! ### 3. Law of `permanentOrderOfKeys` -/

private lemma keyBin_measurableSet (c : KeyClass) : MeasurableSet (keyBin c) := by
  fin_cases c <;> simp [keyBin, measurableSet_Ico, measurableSet_Icc]

private lemma keyClassOfKey_eq_iff_mem_keyBin {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (c : KeyClass) : keyClassOfKey x = c ↔ x ∈ keyBin c := by
  rcases hx with ⟨hx0, hx1⟩
  fin_cases c <;>
    simp only [keyClassOfKey, keyBin, Set.mem_Ico, Set.mem_Icc, Fin.zero_eta, Fin.mk_one,
      Fin.isValue] <;>
    split_ifs <;>
    constructor <;>
    intro h <;>
    first
      | rfl
      | (constructor <;> linarith)
      | linarith
      | (exfalso; revert h; decide)

private lemma uniformUnitMeasure_keyBin (c : KeyClass) :
    uniformUnitMeasure (keyBin c) = keyClassPMF c := by
  rw [uniformUnitMeasure_eq_restrict, Measure.restrict_apply (keyBin_measurableSet c)]
  have hsub : keyBin c ⊆ Set.Icc (0 : ℝ) 1 := by
    fin_cases c <;> intro x hx <;>
      simp only [keyBin, Set.mem_Ico, Set.mem_Icc] at hx ⊢ <;>
      constructor <;> linarith
  rw [Set.inter_eq_self_of_subset_left hsub]
  fin_cases c <;>
    simp [keyBin, keyClassPMF, keyClassProb, Real.volume_Ico, Real.volume_Icc] <;>
    norm_num
  simp

private lemma keyMeasure_ae_Icc (V : Type*) [Fintype V] :
    ∀ᵐ θ ∂keyMeasure V, ∀ i : V, θ i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  have hpre : {θ : V → ℝ | ¬θ i ∈ Set.Icc (0 : ℝ) 1} =
      (fun θ : V → ℝ => θ i) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Icc.compl,
    keyMeasure_eval_map V i]
  exact ae_iff.mp uniformUnitMeasure_ae_Icc

private lemma keyMeasure_keyClassOfKeys_eq (V : Type*) [Fintype V] (τ : V → KeyClass) :
    keyMeasure V {θ : V → ℝ | keyClassOfKeys θ = τ} = classAssignmentPMF V τ := by
  haveI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbability
  have hae : {θ : V → ℝ | keyClassOfKeys θ = τ} =ᵐ[keyMeasure V]
      Set.univ.pi (fun i : V => keyBin (τ i)) := by
    filter_upwards [keyMeasure_ae_Icc V] with θ hθ
    refine propext ?_
    change keyClassOfKeys θ = τ ↔ ∀ i ∈ (Set.univ : Set V), θ i ∈ keyBin (τ i)
    exact ⟨fun h i _ => (keyClassOfKey_eq_iff_mem_keyBin (hθ i) (τ i)).mp (congrFun h i),
      fun h => funext fun i => (keyClassOfKey_eq_iff_mem_keyBin (hθ i) (τ i)).mpr (h i trivial)⟩
  rw [measure_congr hae, keyMeasure, Measure.pi_pi]
  simp only [uniformUnitMeasure_keyBin, classAssignmentPMF, PMF.ofFintype_apply]

private abbrev ClassRank {V : Type*} [Fintype V] (τ : V → KeyClass) :=
  (c : KeyClass) → {i : V // τ i = c} ≃ Fin (Fintype.card {i : V // τ i = c})

private lemma classRank_val_congr {V : Type*} [Fintype V] {τ : V → KeyClass}
    (σ : ClassRank τ) (c : KeyClass) (x : V) (hx : τ x = c) :
    (σ (τ x) ⟨x, rfl⟩).val = (σ c ⟨x, hx⟩).val := by
  subst hx
  rfl

private lemma finSigmaFinEquiv_fin4_lt_iff (n : Fin 4 → ℕ)
    (c1 c2 : Fin 4) (k1 : Fin (n c1)) (k2 : Fin (n c2)) :
    (finSigmaFinEquiv (n := n) ⟨c1, k1⟩ : ℕ) < (finSigmaFinEquiv (n := n) ⟨c2, k2⟩ : ℕ) ↔
      c1 < c2 ∨ (c1 = c2 ∧ k1.val < k2.val) := by
  have hk1 : (k1 : ℕ) < n c1 := k1.isLt
  have hk2 : (k2 : ℕ) < n c2 := k2.isLt
  fin_cases c1 <;> fin_cases c2 <;>
    simp_all [finSigmaFinEquiv_apply, Fin.sum_univ_zero, Fin.sum_univ_one,
      Fin.sum_univ_two, Fin.sum_univ_three] <;>
    omega

private lemma orderOfClassRank_rank_lt_iff {V : Type*} [Fintype V]
    (τ : V → KeyClass) (σ : ClassRank τ) (j i : V) :
    (orderOfClassRank τ σ).rank j < (orderOfClassRank τ σ).rank i ↔
      τ j < τ i ∨ (τ j = τ i ∧ (σ (τ j) ⟨j, rfl⟩).val < (σ (τ i) ⟨i, rfl⟩).val) := by
  change ((orderOfClassRank τ σ).rank j).val < ((orderOfClassRank τ σ).rank i).val ↔ _
  exact finSigmaFinEquiv_fin4_lt_iff (fun c => Fintype.card {x : V // τ x = c})
    (τ j) (τ i) (σ (τ j) ⟨j, rfl⟩) (σ (τ i) ⟨i, rfl⟩)

private lemma orderOfClassRank_injective {V : Type*} [Fintype V] (τ : V → KeyClass) :
    Function.Injective (orderOfClassRank τ) := by
  intro σ₁ σ₂ h
  funext c
  apply Equiv.ext
  rintro ⟨x, hx⟩
  subst hx
  have hx_eq : ((orderOfClassRank τ σ₁).rank x).val = ((orderOfClassRank τ σ₂).rank x).val :=
    congrArg (fun π => (π.rank x).val) h
  let n : KeyClass → ℕ := fun c => Fintype.card {i : V // τ i = c}
  have hfin : finSigmaFinEquiv (n := n) ⟨τ x, σ₁ (τ x) ⟨x, rfl⟩⟩ =
      finSigmaFinEquiv (n := n) ⟨τ x, σ₂ (τ x) ⟨x, rfl⟩⟩ :=
    Fin.ext hx_eq
  have hsig : (⟨τ x, σ₁ (τ x) ⟨x, rfl⟩⟩ : Σ c : KeyClass, Fin (n c)) =
      ⟨τ x, σ₂ (τ x) ⟨x, rfl⟩⟩ :=
    finSigmaFinEquiv.injective hfin
  exact eq_of_heq (Sigma.mk.inj hsig).2

private lemma exists_orderOfClassRank_eq {V : Type*} [Fintype V] (π : PermanentOrder V) :
    ∃ σ : ClassRank π.keyClass, orderOfClassRank π.keyClass σ = π := by
  have hex : ∀ c : KeyClass,
      ∃ e : {i : V // π.keyClass i = c} ≃ Fin (Fintype.card {i : V // π.keyClass i = c}),
        ∀ a b : {i : V // π.keyClass i = c}, e a < e b ↔ π.rank a.1 < π.rank b.1 := by
    intro c
    let f : {i : V // π.keyClass i = c} → Fin (Fintype.card V) := fun x => π.rank x.1
    have hf : Function.Injective f := fun a b hab => Subtype.ext (π.rank.injective hab)
    letI : LinearOrder {i : V // π.keyClass i = c} := LinearOrder.lift' f hf
    let iso : Fin (Fintype.card {i : V // π.keyClass i = c}) ≃o {i : V // π.keyClass i = c} :=
      monoEquivOfFin {i : V // π.keyClass i = c} rfl
    refine ⟨iso.toEquiv.symm, fun a b => ?_⟩
    have h1 : iso.toEquiv.symm a < iso.toEquiv.symm b ↔ a < b := by
      constructor
      · intro h
        simpa using iso.strictMono h
      · intro h
        have h' : iso (iso.toEquiv.symm a) < iso (iso.toEquiv.symm b) := by simpa using h
        exact iso.strictMono.lt_iff_lt.mp h'
    exact h1
  choose σ hσ using hex
  refine ⟨σ, permanentOrder_eq_of_lt_iff (fun j i => ?_) (fun _ => rfl)⟩
  rw [orderOfClassRank_rank_lt_iff]
  constructor
  · rintro (hlt | ⟨heq, hval⟩)
    · by_contra hnot
      rcases lt_or_eq_of_le (le_of_not_gt hnot) with hgt | hreq
      · exact absurd (π.mono hgt) (not_le_of_gt hlt)
      · have hji : i = j := π.rank.injective hreq
        subst hji
        exact lt_irrefl _ hlt
    · rw [classRank_val_congr σ (π.keyClass j) i heq.symm] at hval
      exact (hσ (π.keyClass j) ⟨j, rfl⟩ ⟨i, heq.symm⟩).mp hval
  · intro hji
    rcases lt_or_eq_of_le (π.mono hji) with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      rw [classRank_val_congr σ (π.keyClass j) i heq.symm]
      exact (hσ (π.keyClass j) ⟨j, rfl⟩ ⟨i, heq.symm⟩).mpr hji

private lemma exists_orderOfClassRank_eq_of_keyClass {V : Type*} [Fintype V]
    {π : PermanentOrder V} {τ : V → KeyClass} (hτ : π.keyClass = τ) :
    ∃ σ : ClassRank τ, orderOfClassRank τ σ = π := by
  subst hτ
  exact exists_orderOfClassRank_eq π

private lemma keyMeasure_map_comp_perm {V : Type*} [Fintype V] (g : Equiv.Perm V) :
    Measure.map (fun θ : V → ℝ => θ ∘ g) (keyMeasure V) = keyMeasure V := by
  haveI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbability
  have hm : Measurable (fun θ : V → ℝ => θ ∘ g) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (g i)
  change Measure.map (fun θ : V → ℝ => θ ∘ g) (keyMeasure V) =
    Measure.pi (fun _ : V => uniformUnitMeasure)
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun θ : V → ℝ => θ ∘ g) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : V => s (g.symm i)) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
    constructor
    · intro h i
      simpa using h (g.symm i)
    · intro h i
      simpa using h (g i)
  rw [hpre, keyMeasure, Measure.pi_pi]
  exact Equiv.prod_comp g.symm (fun i : V => uniformUnitMeasure (s i))

private lemma keyMeasure_orderOfClassRank_eq {V : Type*} [Fintype V]
    (τ : V → KeyClass) (σ₁ σ₂ : ClassRank τ) :
    keyMeasure V (permanentOrderOfKeys ⁻¹' {orderOfClassRank τ σ₁}) =
      keyMeasure V (permanentOrderOfKeys ⁻¹' {orderOfClassRank τ σ₂}) := by
  let g : Equiv.Perm V :=
    (Equiv.sigmaFiberEquiv τ).symm.trans
      ((Equiv.sigmaCongrRight (fun c => (σ₁ c).trans (σ₂ c).symm)).trans
        (Equiv.sigmaFiberEquiv τ))
  have hg_cls : ∀ i : V, τ (g i) = τ i := fun i =>
    ((σ₂ (τ i)).symm (σ₁ (τ i) ⟨i, rfl⟩)).2
  have hg_rank : ∀ i : V,
      (σ₂ (τ (g i)) ⟨g i, rfl⟩).val = (σ₁ (τ i) ⟨i, rfl⟩).val := by
    intro i
    rw [classRank_val_congr σ₂ (τ i) (g i) (hg_cls i)]
    have hsub : (⟨g i, hg_cls i⟩ : {x : V // τ x = τ i}) =
        (σ₂ (τ i)).symm (σ₁ (τ i) ⟨i, rfl⟩) := Subtype.ext rfl
    rw [hsub, Equiv.apply_symm_apply]
  have hg_lt : ∀ j i : V,
      (orderOfClassRank τ σ₂).rank (g j) < (orderOfClassRank τ σ₂).rank (g i) ↔
        (orderOfClassRank τ σ₁).rank j < (orderOfClassRank τ σ₁).rank i := by
    intro j i
    rw [orderOfClassRank_rank_lt_iff, orderOfClassRank_rank_lt_iff,
      hg_rank j, hg_rank i, hg_cls j, hg_cls i]
  have hm : Measurable (fun θ : V → ℝ => θ ∘ g) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (g i)
  have hS₁ : MeasurableSet (permanentOrderOfKeys ⁻¹' {orderOfClassRank τ σ₁}) :=
    measurable_permanentOrderOfKeys (measurableSet_singleton _)
  calc
    keyMeasure V (permanentOrderOfKeys ⁻¹' {orderOfClassRank τ σ₁})
        = Measure.map (fun θ : V → ℝ => θ ∘ g) (keyMeasure V)
            (permanentOrderOfKeys ⁻¹' {orderOfClassRank τ σ₁}) := by
          rw [keyMeasure_map_comp_perm g]
    _ = keyMeasure V ((fun θ : V → ℝ => θ ∘ g) ⁻¹'
          (permanentOrderOfKeys ⁻¹' {orderOfClassRank τ σ₁})) :=
          Measure.map_apply hm hS₁
    _ = keyMeasure V (permanentOrderOfKeys ⁻¹' {orderOfClassRank τ σ₂}) := by
          refine measure_congr ?_
          filter_upwards [keyMeasure_ae_injective V] with θ hinj
          have hinj_g : Function.Injective (θ ∘ g) := hinj.comp g.injective
          refine propext ?_
          change permanentOrderOfKeys (θ ∘ g) = orderOfClassRank τ σ₁ ↔
            permanentOrderOfKeys θ = orderOfClassRank τ σ₂
          constructor
          · intro h
            refine permanentOrder_eq_of_lt_iff (fun j i => ?_) (fun i => ?_)
            · rw [permanentOrderOfKeys_rank_lt_iff_of_inj hinj]
              have h1 := permanentOrderOfKeys_rank_lt_iff_of_inj hinj_g (g.symm j) (g.symm i)
              simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
              rw [← h1, h, ← hg_lt (g.symm j) (g.symm i),
                Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            · have hc := congrArg (fun π => π.keyClass (g.symm i)) h
              change keyClassOfKey (θ (g (g.symm i))) = τ (g.symm i) at hc
              have hci : τ (g (g.symm i)) = τ (g.symm i) := hg_cls (g.symm i)
              rw [Equiv.apply_symm_apply] at hc hci
              exact hc.trans hci.symm
          · intro h
            refine permanentOrder_eq_of_lt_iff (fun j i => ?_) (fun i => ?_)
            · rw [permanentOrderOfKeys_rank_lt_iff_of_inj hinj_g]
              change θ (g j) < θ (g i) ↔ _
              rw [← permanentOrderOfKeys_rank_lt_iff_of_inj hinj, h, hg_lt]
            · have hc := congrArg (fun π => π.keyClass (g i)) h
              change keyClassOfKey (θ (g i)) = τ (g i) at hc
              exact hc.trans (hg_cls i)

private lemma permanentOrderPMF_orderOfClassRank {V : Type*} [Fintype V]
    (τ : V → KeyClass) (σ : ClassRank τ) :
    letI : DecidableEq V := Classical.decEq V
    permanentOrderPMF V (orderOfClassRank τ σ) =
      classAssignmentPMF V τ * (Fintype.card (ClassRank τ) : ℝ≥0∞)⁻¹ := by
  letI : DecidableEq V := Classical.decEq V
  rw [permanentOrderPMF, PMF.bind_apply, tsum_eq_single τ]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single σ]
    · simp only [↓reduceIte, withinClassOrderPMF, PMF.uniformOfFintype_apply]
    · intro σ' hσ'
      have hne : orderOfClassRank τ σ ≠ orderOfClassRank τ σ' :=
        fun h => hσ' (orderOfClassRank_injective τ h).symm
      simp [hne]
  · intro τ' hτ'
    have hzero :
        ((withinClassOrderPMF τ').map (orderOfClassRank τ')) (orderOfClassRank τ σ) = 0 := by
      rw [PMF.map_apply]
      refine ENNReal.tsum_eq_zero.mpr fun σ' => ?_
      have hne : orderOfClassRank τ σ ≠ orderOfClassRank τ' σ' := fun h =>
        hτ' (congrArg PermanentOrder.keyClass h).symm
      simp [hne]
    simp [hzero]

theorem map_permanentOrderOfKeys_eq (V : Type*) [Fintype V] :
    MeasureTheory.Measure.map (permanentOrderOfKeys (V := V)) (keyMeasure V) =
      (permanentOrderPMF V).toMeasure := by
  letI : DecidableEq V := Classical.decEq V
  rw [Measure.ext_iff_singleton]
  intro π
  rw [Measure.map_apply measurable_permanentOrderOfKeys (measurableSet_singleton π),
    PMF.toMeasure_apply_singleton _ π (measurableSet_singleton π)]
  set τ : V → KeyClass := π.keyClass with hτ_def
  obtain ⟨σ₀, hσ₀⟩ := exists_orderOfClassRank_eq_of_keyClass hτ_def.symm
  rw [← hσ₀, permanentOrderPMF_orderOfClassRank τ σ₀]
  let A : ClassRank τ → Set (V → ℝ) := fun σ =>
    permanentOrderOfKeys ⁻¹' {orderOfClassRank τ σ}
  have hA_meas : ∀ σ, MeasurableSet (A σ) := fun σ =>
    measurable_permanentOrderOfKeys (measurableSet_singleton _)
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro σ₁ σ₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro θ h1 h2
    simp only [A, Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
    exact hne (orderOfClassRank_injective τ (h1.symm.trans h2))
  have hA_union : (⋃ σ : ClassRank τ, A σ) = {θ : V → ℝ | keyClassOfKeys θ = τ} := by
    ext θ
    simp only [A, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨σ, hσ⟩
      exact congrArg PermanentOrder.keyClass hσ
    · intro hθ
      obtain ⟨σ, hσ⟩ := exists_orderOfClassRank_eq_of_keyClass
        (π := permanentOrderOfKeys θ) hθ
      exact ⟨σ, hσ.symm⟩
  have hsum : (Fintype.card (ClassRank τ) : ℝ≥0∞) * keyMeasure V (A σ₀) =
      classAssignmentPMF V τ := by
    rw [← keyMeasure_keyClassOfKeys_eq V τ, ← hA_union, measure_iUnion hA_disj hA_meas,
      tsum_fintype]
    have hconst : ∀ σ : ClassRank τ, keyMeasure V (A σ) = keyMeasure V (A σ₀) :=
      fun σ => keyMeasure_orderOfClassRank_eq τ σ σ₀
    simp [hconst, Finset.sum_const, nsmul_eq_mul]
  have hne0 : (Fintype.card (ClassRank τ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨σ₀⟩).ne'
  have hnetop : (Fintype.card (ClassRank τ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  change keyMeasure V (A σ₀) = _
  rw [← hsum, mul_comm (Fintype.card (ClassRank τ) : ℝ≥0∞), mul_assoc,
    ENNReal.mul_inv_cancel hne0 hnetop, mul_one]

/-! ### 4. Law of `extendedPermanentOrder` -/

theorem map_extendedPermanentOrder_eq (V : Type*) [Fintype V] :
    MeasureTheory.Measure.map (fun p : (V → ℝ) × ℝ => extendedPermanentOrder p.1 p.2)
      ((keyMeasure V).prod uniformUnitMeasure) =
      (permanentOrderPMF (WithPhantom V)).toMeasure := by
  have hmp := measurePreserving_extendKeysWithPhantom V
  have hcomp : (fun p : (V → ℝ) × ℝ => extendedPermanentOrder p.1 p.2) =
      permanentOrderOfKeys ∘ (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) := rfl
  rw [hcomp, ← Measure.map_map measurable_permanentOrderOfKeys hmp.measurable, hmp.map_eq,
    map_permanentOrderOfKeys_eq]

/-! ### 5–7. Restriction and rival indicator for extended permanent orders -/

theorem restrictOrder_rank_lt_iff {V : Type*} [Fintype V] [DecidableEq V]
    (π : PermanentOrder (WithPhantom V)) (u v : V) :
    (ClmETrajectory.restrictOrder π).rank u < (ClmETrajectory.restrictOrder π).rank v ↔
      π.rank (.base u) < π.rank (.base v) := by
  have himp : ∀ {a b : V}, π.rank (.base a) < π.rank (.base b) →
      (ClmETrajectory.restrictOrder π).rank a < (ClmETrajectory.restrictOrder π).rank b := by
    intro a b hab
    change (Finset.univ.filter fun w : V => π.rank (.base w) < π.rank (.base a)).card <
      (Finset.univ.filter fun w : V => π.rank (.base w) < π.rank (.base b)).card
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩, by simp⟩
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, lt_trans hw.2 hab⟩
  constructor
  · intro h
    rcases lt_trichotomy (π.rank (.base u)) (π.rank (.base v)) with hlt | heq | hgt
    · exact hlt
    · have huv : u = v := by
        have hb := π.rank.injective heq
        cases hb
        rfl
      subst huv
      exact absurd h (lt_irrefl _)
    · exact absurd (himp hgt) (not_lt_of_gt h)
  · exact himp

theorem restrictOrder_extendedPermanentOrder_of_inj {V : Type*} [Fintype V] [DecidableEq V]
    {θ : V → ℝ} {θ_ph : ℝ} (hinj : Function.Injective (extendKeysWithPhantom θ θ_ph)) :
    ClmETrajectory.restrictOrder (extendedPermanentOrder θ θ_ph) = permanentOrderOfKeys θ := by
  have hinj_base : Function.Injective θ := injective_base_of_extendKeysWithPhantom hinj
  refine permanentOrder_eq_of_lt_iff (fun j i => ?_) (fun _ => rfl)
  rw [restrictOrder_rank_lt_iff, extendedPermanentOrder,
    permanentOrderOfKeys_rank_lt_iff_of_inj hinj,
    permanentOrderOfKeys_rank_lt_iff_of_inj hinj_base]
  rfl

theorem rivalIndicator_extendedPermanentOrder_of_inj {V : Type*} [Fintype V]
    {θ : V → ℝ} {θ_ph : ℝ} (hinj : Function.Injective (extendKeysWithPhantom θ θ_ph))
    (i : V) (B : WithPhantom V) :
    rivalIndicator (extendedPermanentOrder θ θ_ph).precedes B (.base i) =
      (open Classical in if rivalPrecedes (permanentOrderOfKeys θ) θ θ_ph B i then 1 else 0) := by
  have hinj_base : Function.Injective θ := injective_base_of_extendKeysWithPhantom hinj
  have hiff : (extendedPermanentOrder θ θ_ph).precedes B (.base i) ↔
      rivalPrecedes (permanentOrderOfKeys θ) θ θ_ph B i := by
    cases B with
    | base j =>
      simp only [PermanentOrder.precedes, extendedPermanentOrder, rivalPrecedes,
        permanentOrderOfKeys_rank_lt_iff_of_inj hinj,
        permanentOrderOfKeys_rank_lt_iff_of_inj hinj_base, extendKeysWithPhantom]
    | phantom =>
      simp only [PermanentOrder.precedes, extendedPermanentOrder, rivalPrecedes,
        permanentOrderOfKeys_rank_lt_iff_of_inj hinj, extendKeysWithPhantom]
  unfold rivalIndicator
  by_cases h : rivalPrecedes (permanentOrderOfKeys θ) θ θ_ph B i
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

end UL.Proof_clm_e_trajectory_Race2.POrder
