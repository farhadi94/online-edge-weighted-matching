import Mathlib
import UL.Stmt.clm_a4_locating_rounded_lists
import UL.Stmt.lem_8_2
set_option autoImplicit false

namespace UL.Proof_clm_a4_locating_rounded_lists.RaceT

open MeasureTheory

/-! ### Uniform unit measure and `keyMeasure` basics -/

theorem uniformUnitMeasure_eq_restrict :
    uniformUnitMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  unfold uniformUnitMeasure ProbabilityTheory.cond
  simp [Real.volume_Icc]

theorem isProbabilityMeasure_uniformUnitMeasure :
    IsProbabilityMeasure uniformUnitMeasure := by
  rw [uniformUnitMeasure_eq_restrict]
  refine ⟨?_⟩
  simp [Real.volume_Icc]

theorem noAtoms_uniformUnitMeasure : NoAtoms uniformUnitMeasure := by
  refine ⟨fun x => ?_⟩
  rw [uniformUnitMeasure_eq_restrict]
  exact le_antisymm (le_trans (Measure.restrict_apply_le _ _) (by simp)) bot_le

theorem isProbabilityMeasure_keyMeasure (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasure V) := by
  haveI := isProbabilityMeasure_uniformUnitMeasure
  unfold keyMeasure
  infer_instance

theorem measurableSet_keyClassOfKey_eq (c : KeyClass) :
    MeasurableSet {x : ℝ | keyClassOfKey x = c} := by
  fin_cases c
  · have h : {x : ℝ | keyClassOfKey x = (0 : Fin 4)} = Set.Iio (9 / 100 : ℝ) := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_Iio, keyClassOfKey]
      split_ifs <;> constructor <;> intro hx <;> simp_all <;> linarith
    change MeasurableSet {x : ℝ | keyClassOfKey x = (0 : Fin 4)}
    rw [h]; exact measurableSet_Iio
  · have h : {x : ℝ | keyClassOfKey x = (1 : Fin 4)} = Set.Ico (9 / 100 : ℝ) (24 / 100) := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_Ico, keyClassOfKey]
      split_ifs <;> constructor <;> intro hx <;> simp_all <;> linarith
    change MeasurableSet {x : ℝ | keyClassOfKey x = (1 : Fin 4)}
    rw [h]; exact measurableSet_Ico
  · have h : {x : ℝ | keyClassOfKey x = (2 : Fin 4)} = Set.Ico (24 / 100 : ℝ) (1 / 2) := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_Ico, keyClassOfKey]
      split_ifs <;> constructor <;> intro hx <;> simp_all <;> linarith
    change MeasurableSet {x : ℝ | keyClassOfKey x = (2 : Fin 4)}
    rw [h]; exact measurableSet_Ico
  · have h : {x : ℝ | keyClassOfKey x = (3 : Fin 4)} = Set.Ici (1 / 2 : ℝ) := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_Ici, keyClassOfKey]
      split_ifs <;> constructor <;> intro hx <;> simp_all <;> linarith
    change MeasurableSet {x : ℝ | keyClassOfKey x = (3 : Fin 4)}
    rw [h]; exact measurableSet_Ici

theorem uniformUnitMeasure_keyClassOfKey (c : KeyClass) :
    uniformUnitMeasure {x : ℝ | keyClassOfKey x = c} = keyClassPMF c := by
  rw [uniformUnitMeasure_eq_restrict, Measure.restrict_apply (measurableSet_keyClassOfKey_eq c)]
  have hinter : {x : ℝ | keyClassOfKey x = c} ∩ Set.Icc 0 1 = keyBin c := by
    ext x
    fin_cases c <;>
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Icc, keyBin, Set.mem_Ico,
        keyClassOfKey] <;>
      split_ifs <;> constructor <;> intro h <;> simp_all <;> (repeat' constructor) <;> linarith
  rw [hinter, keyClassPMF, PMF.ofFintype_apply]
  match c with
  | 0 => simp only [keyBin, keyClassProb, Real.volume_Ico]; exact congrArg ENNReal.ofReal (by norm_num)
  | 1 => simp only [keyBin, keyClassProb, Real.volume_Ico]; exact congrArg ENNReal.ofReal (by norm_num)
  | 2 => simp only [keyBin, keyClassProb, Real.volume_Ico]; exact congrArg ENNReal.ofReal (by norm_num)
  | 3 => simp only [keyBin, keyClassProb, Real.volume_Icc]; exact congrArg ENNReal.ofReal (by norm_num)

theorem keyMeasure_map_comp_inj {U V : Type*} [Fintype U] [Fintype V]
    (f : U → V) (hf : Function.Injective f) :
    Measure.map (fun θ : V → ℝ => θ ∘ f) (keyMeasure V) = keyMeasure U := by
  classical
  haveI := isProbabilityMeasure_uniformUnitMeasure
  have hm : Measurable (fun θ : V → ℝ => θ ∘ f) :=
    measurable_pi_lambda _ fun u => measurable_pi_apply (f u)
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let t : V → Set ℝ := fun v => if h : ∃ u, f u = v then s h.choose else Set.univ
  have hpre : (fun θ : V → ℝ => θ ∘ f) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply, t]
    constructor
    · intro hθ v
      split_ifs with hv
      · have := hθ hv.choose
        rwa [hv.choose_spec] at this
      · trivial
    · intro hθ u
      have := hθ (f u)
      have hex : ∃ u', f u' = f u := ⟨u, rfl⟩
      rw [dif_pos hex] at this
      rwa [hf hex.choose_spec] at this
  rw [hpre, keyMeasure, Measure.pi_pi]
  have hsub : Finset.univ.image f ⊆ (Finset.univ : Finset V) := Finset.subset_univ _
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_image (fun a _ b _ hab => hf hab)]
    refine Finset.prod_congr rfl fun u _ => ?_
    have hex : ∃ u', f u' = f u := ⟨u, rfl⟩
    simp only [t, dif_pos hex, hf hex.choose_spec]
  · intro v _ hv
    have hnex : ¬ ∃ u, f u = v := by
      rintro ⟨u, rfl⟩
      exact hv (Finset.mem_image_of_mem f (Finset.mem_univ u))
    simp [t, hnex]

theorem measurable_extendKeysWithPhantom (V : Type*) :
    Measurable (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) := by
  refine measurable_pi_lambda _ fun w => ?_
  cases w with
  | base v => exact (measurable_pi_apply v).comp measurable_fst
  | phantom => exact measurable_snd

theorem keyMeasureWithPhantom_map_extend (V : Type*) [Fintype V] :
    Measure.map (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2)
      (keyMeasureWithPhantom V) = keyMeasure (WithPhantom V) := by
  haveI := isProbabilityMeasure_uniformUnitMeasure
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_extendKeysWithPhantom V) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun v => s (.base v)) ×ˢ s .phantom := by
    ext ⟨θ, θp⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      exact ⟨fun v => h (.base v), h .phantom⟩
    · rintro ⟨h1, h2⟩ w
      cases w with
      | base v => exact h1 v
      | phantom => exact h2
  rw [hpre, keyMeasureWithPhantom, Measure.prod_prod, keyMeasure, Measure.pi_pi]
  rw [Fintype.prod_equiv (WithPhantom.equivOption V)
    (fun w => uniformUnitMeasure (s w))
    (fun o => uniformUnitMeasure (s ((WithPhantom.equivOption V).symm o)))
    (fun w => by simp)]
  rw [Fintype.prod_option, mul_comm]
  rfl

theorem keyMeasure_ae_injective (V : Type*) [Fintype V] :
    ∀ᵐ θ ∂(keyMeasure V), Function.Injective θ := by
  classical
  haveI := isProbabilityMeasure_uniformUnitMeasure
  haveI := noAtoms_uniformUnitMeasure
  change ∀ᵐ θ ∂(keyMeasure V), ∀ u v : V, θ u = θ v → u = v
  rw [ae_all_iff]
  intro u
  rw [ae_all_iff]
  intro v
  by_cases huv : u = v
  · exact Filter.Eventually.of_forall fun _ _ => huv
  · rw [ae_iff]
    have hset : {θ : V → ℝ | ¬ (θ u = θ v → u = v)} = {θ : V → ℝ | θ u = θ v} := by
      ext θ; simp [huv]
    rw [hset]
    have hm : Measurable (fun θ : V → ℝ => (θ u, θ v)) :=
      (measurable_pi_apply u).prodMk (measurable_pi_apply v)
    have hmap : Measure.map (fun θ : V → ℝ => (θ u, θ v)) (keyMeasure V) =
        uniformUnitMeasure.prod uniformUnitMeasure := by
      refine (Measure.prod_eq fun s t hs ht => ?_).symm
      rw [Measure.map_apply hm (hs.prod ht)]
      let g : V → Set ℝ := fun w => if w = u then s else if w = v then t else Set.univ
      have hpre : (fun θ : V → ℝ => (θ u, θ v)) ⁻¹' (s ×ˢ t) = Set.univ.pi g := by
        ext θ
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, g]
        constructor
        · rintro ⟨h1, h2⟩ w
          split_ifs with hwu hwv
          · rwa [hwu]
          · rwa [hwv]
          · trivial
        · intro h
          have hu := h u
          have hv := h v
          simp only [↓reduceIte, Ne.symm huv] at hu hv
          exact ⟨hu, hv⟩
      rw [hpre, keyMeasure, Measure.pi_pi]
      have hsub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_subset hsub]
      · rw [Finset.prod_pair huv]
        simp [g, Ne.symm huv]
      · intro w _ hw
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        simp [g, hw.1, hw.2]
    have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet
    have h1 : keyMeasure V {θ : V → ℝ | θ u = θ v} =
        Measure.map (fun θ : V → ℝ => (θ u, θ v)) (keyMeasure V) {p : ℝ × ℝ | p.1 = p.2} := by
      rw [Measure.map_apply hm hdiag]; rfl
    rw [h1, hmap, Measure.prod_apply hdiag]
    have : ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
      intro x; ext y; simp [eq_comm]
    simp [this]

/-! ### `PermanentOrder` extensionality, `permanentOrderOfKeys`, and `restrictOrder` -/

private lemma equiv_fin_eq_of_lt_iff {α : Type*} {n : ℕ}
    (e₁ e₂ : α ≃ Fin n) (h : ∀ a b : α, e₁ a < e₁ b ↔ e₂ a < e₂ b) : e₁ = e₂ := by
  have id_le : ∀ (g : Fin n → Fin n), StrictMono g → ∀ k : Fin n, k.val ≤ (g k).val := by
    intro g hg k
    rcases k with ⟨m, hm⟩
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have h1 : m ≤ (g ⟨m, Nat.lt_of_succ_lt hm⟩).val := ih (Nat.lt_of_succ_lt hm)
      have h2 : (g ⟨m, Nat.lt_of_succ_lt hm⟩).val < (g ⟨m + 1, hm⟩).val :=
        hg (by change m < m + 1; omega)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)
  have hg1 : StrictMono (fun k : Fin n => e₂ (e₁.symm k)) := by
    intro a b hab
    exact (h (e₁.symm a) (e₁.symm b)).mp (by simpa using hab)
  have hg2 : StrictMono (fun k : Fin n => e₁ (e₂.symm k)) := by
    intro a b hab
    exact (h (e₂.symm a) (e₂.symm b)).mpr (by simpa using hab)
  apply Equiv.ext
  intro a
  apply Fin.ext
  have hle1 : (e₁ a).val ≤ (e₂ a).val := by simpa using id_le _ hg1 (e₁ a)
  have hle2 : (e₂ a).val ≤ (e₁ a).val := by simpa using id_le _ hg2 (e₂ a)
  exact le_antisymm hle1 hle2

theorem permanentOrder_ext_of_lt {V : Type*} [Fintype V] {π₁ π₂ : PermanentOrder V}
    (hprec : ∀ j i : V, π₁.rank j < π₁.rank i ↔ π₂.rank j < π₂.rank i)
    (hcls : ∀ i : V, π₁.keyClass i = π₂.keyClass i) : π₁ = π₂ := by
  cases π₁ with
  | mk r₁ c₁ m₁ =>
    cases π₂ with
    | mk r₂ c₂ m₂ =>
      simp only [PermanentOrder.mk.injEq]
      exact ⟨equiv_fin_eq_of_lt_iff r₁ r₂ hprec, funext hcls⟩

theorem permanentOrderOfKeys_keyClass {V : Type*} [Fintype V] (θ : V → ℝ) (i : V) :
    (permanentOrderOfKeys θ).keyClass i = keyClassOfKey (θ i) := rfl

theorem permanentOrderOfKeys_rank_lt_iff {V : Type*} [Fintype V] (θ : V → ℝ) (j i : V) :
    (permanentOrderOfKeys θ).rank j < (permanentOrderOfKeys θ).rank i ↔
      θ j < θ i ∨ (θ j = θ i ∧ Fintype.equivFin V j < Fintype.equivFin V i) := by
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let f : V → Lex (ℝ × Fin (Fintype.card V)) := fun v => toLex (θ v, e₀ v)
  have h_inj : Function.Injective f := fun a b hab => by
    have h1 : (θ a, e₀ a) = (θ b, e₀ b) := ofLex.injective hab
    exact e₀.injective (Prod.ext_iff.mp h1).2
  letI : LinearOrder V := LinearOrder.lift' f h_inj
  let iso : Fin (Fintype.card V) ≃o V := monoEquivOfFin V rfl
  change iso.symm j < iso.symm i ↔ _
  rw [iso.symm.lt_iff_lt]
  change f j < f i ↔ _
  exact Prod.Lex.lt_iff

theorem hasPermanentOrder_of_injective {V : Type*} [Fintype V] {θ : V → ℝ}
    (hθ : Function.Injective θ) : HasPermanentOrder θ (permanentOrderOfKeys θ) := by
  refine ⟨fun j i => ?_, fun _ => rfl⟩
  change (permanentOrderOfKeys θ).rank j < (permanentOrderOfKeys θ).rank i ↔ θ j < θ i
  rw [permanentOrderOfKeys_rank_lt_iff]
  constructor
  · rintro (hlt | ⟨heq, hlt⟩)
    · exact hlt
    · exact absurd (hθ heq ▸ hlt) (lt_irrefl _)
  · exact Or.inl

theorem permanentOrderOfKeys_eq_iff_hasPermanentOrder {V : Type*} [Fintype V]
    {θ : V → ℝ} (hθ : Function.Injective θ) (π : PermanentOrder V) :
    permanentOrderOfKeys θ = π ↔ HasPermanentOrder θ π := by
  constructor
  · rintro rfl; exact hasPermanentOrder_of_injective hθ
  · rintro ⟨hp, hc⟩
    have h0 := hasPermanentOrder_of_injective hθ
    exact permanentOrder_ext_of_lt
      (fun j i => (h0.1 j i).trans (hp j i).symm)
      (fun i => (h0.2 i).trans (hc i).symm)

theorem measurableSet_hasPermanentOrder {V : Type*} [Fintype V] (π : PermanentOrder V) :
    MeasurableSet {θ : V → ℝ | HasPermanentOrder θ π} := by
  have heq : {θ : V → ℝ | HasPermanentOrder θ π} =
      (⋂ j : V, ⋂ i : V,
        if π.rank j < π.rank i then {θ : V → ℝ | θ j < θ i} else {θ : V → ℝ | ¬ θ j < θ i}) ∩
      (⋂ i : V, {θ : V → ℝ | keyClassOfKey (θ i) = π.keyClass i}) := by
    ext θ
    simp only [Set.mem_setOf_eq, HasPermanentOrder, PermanentOrder.precedes, keyPrecedes,
      keyClassOfKeys, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun j i => ?_, fun i => (h2 i).symm⟩
      split_ifs with hji
      · exact (h1 j i).mp hji
      · exact fun h => hji ((h1 j i).mpr h)
    · rintro ⟨h1, h2⟩
      refine ⟨fun j i => ?_, fun i => (h2 i).symm⟩
      have := h1 j i
      split_ifs at this with hji
      · exact iff_of_true hji this
      · exact iff_of_false hji this
  rw [heq]
  refine MeasurableSet.inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun i => ?_)
    (MeasurableSet.iInter fun i => ?_)
  · split_ifs
    · exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
    · exact (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)).compl
  · change MeasurableSet ((fun θ : V → ℝ => θ i) ⁻¹' {x : ℝ | keyClassOfKey x = π.keyClass i})
    exact (measurable_pi_apply i) (measurableSet_keyClassOfKey_eq (π.keyClass i))

theorem measurable_permanentOrderOfKeys (V : Type*) [Fintype V] :
    Measurable (permanentOrderOfKeys (V := V)) := by
  intro s _
  have hs : s = ⋃ π ∈ s, ({π} : Set (PermanentOrder V)) := by ext x; simp
  rw [hs, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun π _ => ?_
  let A : V → V → Set (V → ℝ) := fun j i =>
    {θ | θ j < θ i} ∪
      ({θ | θ j = θ i} ∩
        if Fintype.equivFin V j < Fintype.equivFin V i then Set.univ else ∅)
  have hmemA : ∀ (j i : V) (θ : V → ℝ),
      θ ∈ A j i ↔ (permanentOrderOfKeys θ).rank j < (permanentOrderOfKeys θ).rank i := by
    intro j i θ
    rw [permanentOrderOfKeys_rank_lt_iff]
    simp only [A, Set.mem_union, Set.mem_setOf_eq, Set.mem_inter_iff]
    by_cases he : Fintype.equivFin V j < Fintype.equivFin V i <;> simp [he]
  have heq : permanentOrderOfKeys ⁻¹' ({π} : Set (PermanentOrder V)) =
      (⋂ j : V, ⋂ i : V, if π.rank j < π.rank i then A j i else (A j i)ᶜ) ∩
      (⋂ i : V, {θ : V → ℝ | keyClassOfKey (θ i) = π.keyClass i}) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro rfl
      refine ⟨fun j i => ?_, fun i => rfl⟩
      by_cases hji : (permanentOrderOfKeys θ).rank j < (permanentOrderOfKeys θ).rank i
      · rw [if_pos hji]; exact (hmemA j i θ).mpr hji
      · rw [if_neg hji, Set.mem_compl_iff]; exact fun h => hji ((hmemA j i θ).mp h)
    · rintro ⟨h1, h2⟩
      refine permanentOrder_ext_of_lt (fun j i => ?_) (fun i => h2 i)
      have hij := h1 j i
      by_cases hji : π.rank j < π.rank i
      · rw [if_pos hji] at hij; exact iff_of_true ((hmemA j i θ).mp hij) hji
      · rw [if_neg hji, Set.mem_compl_iff] at hij
        exact iff_of_false (fun h => hij ((hmemA j i θ).mpr h)) hji
  rw [heq]
  refine MeasurableSet.inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun i => ?_)
    (MeasurableSet.iInter fun i => by
      change MeasurableSet ((fun θ : V → ℝ => θ i) ⁻¹' {x : ℝ | keyClassOfKey x = π.keyClass i})
      exact (measurable_pi_apply i) (measurableSet_keyClassOfKey_eq (π.keyClass i)))
  have hA : MeasurableSet (A j i) := by
    refine (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)).union
      ((measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)).inter ?_)
    by_cases he : Fintype.equivFin V j < Fintype.equivFin V i <;> simp [he]
  by_cases hji : π.rank j < π.rank i
  · rw [if_pos hji]; exact hA
  · rw [if_neg hji]; exact hA.compl

/-! ### Equivalence of `keyMeasure` pushforward and `permanentOrderPMF` -/

private lemma orderOfClassRank_rank_lt_same {V : Type*} [Fintype V] (τ : V → KeyClass)
    (σ : (c : KeyClass) → {i : V // τ i = c} ≃ Fin (Fintype.card {i : V // τ i = c}))
    {c : KeyClass} (a b : {i : V // τ i = c}) :
    (orderOfClassRank τ σ).rank a.1 < (orderOfClassRank τ σ).rank b.1 ↔ σ c a < σ c b := by
  let n : KeyClass → ℕ := fun c' => Fintype.card {i : V // τ i = c'}
  have hval : ∀ x : {i : V // τ i = c},
      ((orderOfClassRank τ σ).rank x.1).val =
        (finSigmaFinEquiv (⟨c, σ c x⟩ : Σ c' : KeyClass, Fin (n c'))).val := by
    rintro ⟨x, hx⟩
    subst hx
    rfl
  change ((orderOfClassRank τ σ).rank a.1).val < ((orderOfClassRank τ σ).rank b.1).val ↔
    (σ c a).val < (σ c b).val
  rw [hval a, hval b]
  simp only [finSigmaFinEquiv_apply]
  omega

private lemma orderOfClassRank_injective {V : Type*} [Fintype V] (τ : V → KeyClass) :
    Function.Injective (orderOfClassRank τ) := by
  intro σ₁ σ₂ h
  funext c
  refine equiv_fin_eq_of_lt_iff (σ₁ c) (σ₂ c) fun a b => ?_
  rw [← orderOfClassRank_rank_lt_same τ σ₁ a b, ← orderOfClassRank_rank_lt_same τ σ₂ a b, h]

private lemma permanentOrder_rank_lt_of_keyClass_lt {V : Type*} [Fintype V]
    (π : PermanentOrder V) {j i : V} (h : π.keyClass j < π.keyClass i) :
    π.rank j < π.rank i := by
  by_contra hnot
  rcases lt_or_eq_of_le (le_of_not_gt hnot) with hlt | heq
  · exact not_le_of_gt h (π.mono hlt)
  · have := π.rank.injective heq
    subst this
    exact lt_irrefl _ h

private lemma exists_orderOfClassRank {V : Type*} [Fintype V] (π : PermanentOrder V) :
    ∃ σ : (c : KeyClass) → {i : V // π.keyClass i = c} ≃
        Fin (Fintype.card {i : V // π.keyClass i = c}),
      orderOfClassRank π.keyClass σ = π := by
  let mkσ : (c : KeyClass) →
      {i : V // π.keyClass i = c} ≃ Fin (Fintype.card {i : V // π.keyClass i = c}) := fun c =>
    letI : LinearOrder {i : V // π.keyClass i = c} :=
      LinearOrder.lift' (fun x => π.rank x.1) (fun a b h => Subtype.ext (π.rank.injective h))
    (monoEquivOfFin {i : V // π.keyClass i = c} rfl).toEquiv.symm
  have hmk : ∀ (c : KeyClass) (a b : {i : V // π.keyClass i = c}),
      mkσ c a < mkσ c b ↔ π.rank a.1 < π.rank b.1 := by
    intro c a b
    letI : LinearOrder {i : V // π.keyClass i = c} :=
      LinearOrder.lift' (fun x => π.rank x.1) (fun x y h => Subtype.ext (π.rank.injective h))
    let iso : Fin (Fintype.card {i : V // π.keyClass i = c}) ≃o {i : V // π.keyClass i = c} :=
      monoEquivOfFin _ rfl
    change iso.symm a < iso.symm b ↔ _
    exact iso.symm.lt_iff_lt
  refine ⟨mkσ, permanentOrder_ext_of_lt (fun j i => ?_) (fun _ => rfl)⟩
  rcases lt_trichotomy (π.keyClass j) (π.keyClass i) with hlt | heq | hgt
  · exact iff_of_true
      (permanentOrder_rank_lt_of_keyClass_lt (orderOfClassRank π.keyClass mkσ) hlt)
      (permanentOrder_rank_lt_of_keyClass_lt π hlt)
  · have := orderOfClassRank_rank_lt_same π.keyClass mkσ
      (⟨j, rfl⟩ : {x // π.keyClass x = π.keyClass j}) ⟨i, heq.symm⟩
    exact this.trans (hmk (π.keyClass j) ⟨j, rfl⟩ ⟨i, heq.symm⟩)
  · exact iff_of_false
      (not_lt_of_gt (permanentOrder_rank_lt_of_keyClass_lt (orderOfClassRank π.keyClass mkσ) hgt))
      (not_lt_of_gt (permanentOrder_rank_lt_of_keyClass_lt π hgt))

private lemma uniformOfFintype_apply_natCard (α : Type*) (iF : Fintype α) (iN : Nonempty α)
    (a : α) :
    (@PMF.uniformOfFintype α iF iN) a = (Nat.card α : ENNReal)⁻¹ := by
  letI := iF
  letI := iN
  rw [PMF.uniformOfFintype_apply, Nat.card_eq_fintype_card]

private lemma classAssignmentPMF_apply {V : Type*} [Fintype V] (τ : V → KeyClass) :
    classAssignmentPMF V τ = ∏ i : V, keyClassPMF (τ i) := rfl

private lemma withinClassOrderPMF_apply {V : Type*} [Fintype V] (τ : V → KeyClass)
    (σ : (c : KeyClass) → {i : V // τ i = c} ≃ Fin (Fintype.card {i : V // τ i = c})) :
    withinClassOrderPMF τ σ =
      (Nat.card ((c : KeyClass) →
        {i : V // τ i = c} ≃ Fin (Fintype.card {i : V // τ i = c})) : ENNReal)⁻¹ := by
  dsimp only [withinClassOrderPMF]
  exact uniformOfFintype_apply_natCard _ _ _ σ

private lemma permanentOrderPMF_apply {V : Type*} [Fintype V]
    (π : PermanentOrder V) :
    permanentOrderPMF V π =
      (∏ i : V, keyClassPMF (π.keyClass i)) *
        (Nat.card ((c : KeyClass) →
          {i : V // π.keyClass i = c} ≃ Fin (Fintype.card {i : V // π.keyClass i = c})) :
          ENNReal)⁻¹ := by
  obtain ⟨σ₀, hσ₀⟩ := exists_orderOfClassRank π
  rw [permanentOrderPMF, PMF.bind_apply, tsum_eq_single π.keyClass]
  · rw [classAssignmentPMF_apply]
    congr 1
    rw [PMF.map_apply, tsum_eq_single σ₀]
    · rw [if_pos hσ₀.symm, withinClassOrderPMF_apply]
    · intro σ hσ
      rw [if_neg]
      intro heq
      exact hσ (orderOfClassRank_injective π.keyClass (heq.symm.trans hσ₀.symm))
  · intro τ hτ
    have hzero : ((withinClassOrderPMF τ).map (orderOfClassRank τ)) π = 0 := by
      rw [PMF.map_apply]
      refine ENNReal.tsum_eq_zero.mpr fun σ => if_neg fun heq => hτ ?_
      have := congrArg PermanentOrder.keyClass heq
      exact this.symm
    rw [hzero, mul_zero]

theorem keyMeasure_hasPermanentOrder_eq_pmf {V : Type*} [Fintype V] (π : PermanentOrder V) :
    keyMeasure V {θ : V → ℝ | HasPermanentOrder θ π} = permanentOrderPMF V π := by
  classical
  let τ := π.keyClass
  let W := (c : KeyClass) → {i : V // τ i = c} ≃ Fin (Fintype.card {i : V // τ i = c})
  let E : W → Set (V → ℝ) := fun σ => {θ | HasPermanentOrder θ (orderOfClassRank τ σ)}
  have hsym : ∀ σ₁ σ₂ : W, keyMeasure V (E σ₁) = keyMeasure V (E σ₂) := by
    intro σ₁ σ₂
    have hinv : ∀ (a b : W) (i : V),
        ((a (τ ((b (τ i)).symm (a (τ i) ⟨i, rfl⟩)).1)).symm
          (b (τ ((b (τ i)).symm (a (τ i) ⟨i, rfl⟩)).1)
            ⟨((b (τ i)).symm (a (τ i) ⟨i, rfl⟩)).1, rfl⟩)).1 = i := by
      intro a b i
      have hstep : ∀ (c : KeyClass) (y : V) (hy : τ y = c) (hi : τ i = c),
          y = ((b (τ i)).symm (a (τ i) ⟨i, rfl⟩)).1 →
          ((a c).symm (b c ⟨y, hy⟩)).1 = i := by
        intro c y hy hi hy_eq
        subst hi
        have hsub : (⟨y, hy⟩ : {z // τ z = τ i}) = (b (τ i)).symm (a (τ i) ⟨i, rfl⟩) :=
          Subtype.ext hy_eq
        rw [hsub, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      exact hstep _ _ rfl ((b (τ i)).symm (a (τ i) ⟨i, rfl⟩)).2.symm rfl
    let e : V ≃ V :=
      { toFun := fun i => ((σ₂ (τ i)).symm (σ₁ (τ i) ⟨i, rfl⟩)).1
        invFun := fun i => ((σ₁ (τ i)).symm (σ₂ (τ i) ⟨i, rfl⟩)).1
        left_inv := hinv σ₁ σ₂
        right_inv := hinv σ₂ σ₁ }
    have he_τ : ∀ i, τ (e i) = τ i := fun i =>
      ((σ₂ (τ i)).symm (σ₁ (τ i) ⟨i, rfl⟩)).2
    have he_σ : ∀ (c : KeyClass) (i : V) (hi : τ i = c),
        σ₂ c ⟨e i, (he_τ i).trans hi⟩ = σ₁ c ⟨i, hi⟩ := by
      intro c i hi
      subst hi
      change σ₂ (τ i) ((σ₂ (τ i)).symm (σ₁ (τ i) ⟨i, rfl⟩)) = σ₁ (τ i) ⟨i, rfl⟩
      exact Equiv.apply_symm_apply _ _
    have he_lt : ∀ j i : V,
        (orderOfClassRank τ σ₁).rank j < (orderOfClassRank τ σ₁).rank i ↔
        (orderOfClassRank τ σ₂).rank (e j) < (orderOfClassRank τ σ₂).rank (e i) := by
      intro j i
      rcases lt_trichotomy (τ j) (τ i) with hlt | heq | hgt
      · have hlt' : τ (e j) < τ (e i) := by rwa [he_τ, he_τ]
        exact iff_of_true
          (permanentOrder_rank_lt_of_keyClass_lt (orderOfClassRank τ σ₁) hlt)
          (permanentOrder_rank_lt_of_keyClass_lt (orderOfClassRank τ σ₂) hlt')
      · rw [show (orderOfClassRank τ σ₁).rank j < (orderOfClassRank τ σ₁).rank i ↔
            σ₁ (τ j) ⟨j, rfl⟩ < σ₁ (τ j) ⟨i, heq.symm⟩ from
              orderOfClassRank_rank_lt_same τ σ₁ ⟨j, rfl⟩ ⟨i, heq.symm⟩,
          show (orderOfClassRank τ σ₂).rank (e j) < (orderOfClassRank τ σ₂).rank (e i) ↔
            σ₂ (τ j) ⟨e j, he_τ j⟩ < σ₂ (τ j) ⟨e i, (he_τ i).trans heq.symm⟩ from
              orderOfClassRank_rank_lt_same τ σ₂ ⟨e j, he_τ j⟩ ⟨e i, (he_τ i).trans heq.symm⟩,
          he_σ (τ j) j rfl, he_σ (τ j) i heq.symm]
      · have hgt' : τ (e i) < τ (e j) := by rwa [he_τ, he_τ]
        exact iff_of_false
          (not_lt_of_gt (permanentOrder_rank_lt_of_keyClass_lt (orderOfClassRank τ σ₁) hgt))
          (not_lt_of_gt (permanentOrder_rank_lt_of_keyClass_lt (orderOfClassRank τ σ₂) hgt'))
    have hpre : (fun θ : V → ℝ => θ ∘ e) ⁻¹' E σ₁ = E σ₂ := by
      ext θ
      simp only [Set.mem_preimage, E, Set.mem_setOf_eq, HasPermanentOrder,
        PermanentOrder.precedes, keyPrecedes, keyClassOfKeys, Function.comp_apply]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun j i => ?_, fun i => ?_⟩
        · have := h1 (e.symm j) (e.symm i)
          rw [he_lt, e.apply_symm_apply, e.apply_symm_apply] at this
          exact this
        · have := h2 (e.symm i)
          rw [e.apply_symm_apply] at this
          change τ i = keyClassOfKey (θ i)
          have hτ' : τ (e.symm i) = τ i := by
            have h := he_τ (e.symm i)
            rw [e.apply_symm_apply] at h
            exact h.symm
          exact hτ'.symm.trans this
      · rintro ⟨h1, h2⟩
        refine ⟨fun j i => (he_lt j i).trans (h1 (e j) (e i)), fun i => ?_⟩
        change τ i = keyClassOfKey (θ (e i))
        exact (he_τ i).symm.trans (h2 (e i))
    have hm : Measurable (fun θ : V → ℝ => θ ∘ e) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply (e i)
    calc keyMeasure V (E σ₁)
        = Measure.map (fun θ : V → ℝ => θ ∘ e) (keyMeasure V) (E σ₁) := by
          rw [keyMeasure_map_comp_inj e e.injective]
      _ = keyMeasure V ((fun θ : V → ℝ => θ ∘ e) ⁻¹' E σ₁) :=
          Measure.map_apply hm (measurableSet_hasPermanentOrder _)
      _ = keyMeasure V (E σ₂) := by rw [hpre]
  have hdisj : Pairwise (fun σ₁ σ₂ => Disjoint (E σ₁) (E σ₂)) := by
    intro σ₁ σ₂ hne
    rw [Set.disjoint_left]
    intro θ h1 h2
    apply hne
    apply orderOfClassRank_injective τ
    exact permanentOrder_ext_of_lt
      (fun j i => (h1.1 j i).trans (h2.1 j i).symm)
      (fun _ => rfl)
  let C : Set (V → ℝ) := Set.univ.pi fun i => {x : ℝ | keyClassOfKey x = τ i}
  have hC_meas : keyMeasure V C = ∏ i : V, keyClassPMF (τ i) := by
    haveI := isProbabilityMeasure_uniformUnitMeasure
    rw [keyMeasure, Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ => uniformUnitMeasure_keyClassOfKey (τ i)
  have hae : (⋃ σ : W, E σ) =ᵐ[keyMeasure V] C := by
    filter_upwards [keyMeasure_ae_injective V] with θ hθ
    change (θ ∈ ⋃ σ : W, E σ) = (θ ∈ C)
    apply propext
    simp only [Set.mem_iUnion, E, C, Set.mem_setOf_eq, Set.mem_univ_pi]
    constructor
    · rintro ⟨σ, _, hc⟩ i
      exact (hc i).symm
    · intro hc
      have hpo := hasPermanentOrder_of_injective hθ
      have hkc : (permanentOrderOfKeys θ).keyClass = τ := funext hc
      obtain ⟨σ, hσ⟩ := exists_orderOfClassRank (permanentOrderOfKeys θ)
      have haux : ∀ (τ' : V → KeyClass), (permanentOrderOfKeys θ).keyClass = τ' →
          ∃ σ' : (c : KeyClass) → {i : V // τ' i = c} ≃ Fin (Fintype.card {i : V // τ' i = c}),
            orderOfClassRank τ' σ' = permanentOrderOfKeys θ := by
        rintro _ rfl
        exact ⟨σ, hσ⟩
      rcases haux τ hkc with ⟨σ', hσ'⟩
      exact ⟨σ', hσ'.symm ▸ hpo⟩
  obtain ⟨σ₀, hσ₀⟩ := exists_orderOfClassRank π
  have hsum : (Fintype.card W : ENNReal) * keyMeasure V (E σ₀) =
      ∏ i : V, keyClassPMF (τ i) := by
    calc (Fintype.card W : ENNReal) * keyMeasure V (E σ₀)
        = ∑ _σ : W, keyMeasure V (E σ₀) := by simp
      _ = ∑ σ : W, keyMeasure V (E σ) := Finset.sum_congr rfl fun σ _ => hsym σ₀ σ
      _ = ∑' σ : W, keyMeasure V (E σ) := (tsum_fintype _).symm
      _ = keyMeasure V (⋃ σ : W, E σ) :=
          (measure_iUnion hdisj (fun σ => measurableSet_hasPermanentOrder _)).symm
      _ = keyMeasure V C := measure_congr hae
      _ = ∏ i : V, keyClassPMF (τ i) := hC_meas
  haveI : Nonempty W := ⟨σ₀⟩
  have hcard_ne0 : (Fintype.card W : ENNReal) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := W)
  have hcard_netop : (Fintype.card W : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [permanentOrderPMF_apply]
  have hE0 : {θ : V → ℝ | HasPermanentOrder θ π} = E σ₀ := by
    simp [E, τ, hσ₀]
  rw [hE0]
  have hcard_eq :
      Nat.card ((c : KeyClass) →
          {i : V // π.keyClass i = c} ≃ Fin (Fintype.card {i : V // π.keyClass i = c})) =
        Fintype.card W := by
    change Nat.card W = Fintype.card W
    exact Nat.card_eq_fintype_card
  rw [hcard_eq]
  change keyMeasure V (E σ₀) = (∏ i : V, keyClassPMF (τ i)) * (Fintype.card W : ENNReal)⁻¹
  rw [← hsum, mul_comm (Fintype.card W : ENNReal), mul_assoc,
    ENNReal.mul_inv_cancel hcard_ne0 hcard_netop, mul_one]

theorem keyMeasure_permanentOrderOfKeys_eq_pmf {V : Type*} [Fintype V] (π : PermanentOrder V) :
    keyMeasure V {θ : V → ℝ | permanentOrderOfKeys θ = π} = permanentOrderPMF V π := by
  rw [← keyMeasure_hasPermanentOrder_eq_pmf π]
  refine measure_congr ?_
  filter_upwards [keyMeasure_ae_injective V] with θ hθ
  exact propext (permanentOrderOfKeys_eq_iff_hasPermanentOrder hθ π)

theorem permanentOrderPMF_toReal_pos {V : Type*} [Fintype V] (π : PermanentOrder V) :
    0 < (permanentOrderPMF V π).toReal := by
  classical
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [permanentOrderPMF_apply]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  rw [keyClassPMF, PMF.ofFintype_apply]
  have hpos : 0 < keyClassProb (π.keyClass i) := by
    generalize π.keyClass i = c
    fin_cases c <;> norm_num [keyClassProb]
  exact (ENNReal.ofReal_pos.mpr hpos).ne'

theorem integral_keyMeasure_permanentOrderOfKeys {V : Type*} [Fintype V] [DecidableEq V]
    (G : PermanentOrder V → ℝ) :
    ∫ θ : V → ℝ, G (permanentOrderOfKeys θ) ∂(keyMeasure V) =
      ∑ π : PermanentOrder V, (permanentOrderPMF V π).toReal * G π := by
  haveI := isProbabilityMeasure_keyMeasure V
  have hfun : (fun θ : V → ℝ => G (permanentOrderOfKeys θ)) =
      fun θ => ∑ π : PermanentOrder V,
        ({θ' : V → ℝ | permanentOrderOfKeys θ' = π}).indicator (fun _ => G π) θ := by
    ext θ
    rw [Finset.sum_eq_single (permanentOrderOfKeys θ)]
    · simp
    · intro π _ hne; simp [Set.indicator_of_notMem, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hfun, integral_finset_sum]
  · refine Finset.sum_congr rfl fun π _ => ?_
    have hm : MeasurableSet {θ' : V → ℝ | permanentOrderOfKeys θ' = π} :=
      measurable_permanentOrderOfKeys V (MeasurableSet.singleton π)
    rw [integral_indicator_const _ hm, smul_eq_mul, Measure.real,
      keyMeasure_permanentOrderOfKeys_eq_pmf]
  · intro π _
    have hm : MeasurableSet {θ' : V → ℝ | permanentOrderOfKeys θ' = π} :=
      measurable_permanentOrderOfKeys V (MeasurableSet.singleton π)
    exact (integrable_const (G π)).indicator hm

theorem integral_keyMeasureWithPhantom_extended {V : Type*} [Fintype V] [DecidableEq V]
    (G : PermanentOrder (WithPhantom V) → ℝ) :
    ∫ p : (V → ℝ) × ℝ, G (extendedPermanentOrder p.1 p.2) ∂(keyMeasureWithPhantom V) =
      ∑ π : PermanentOrder (WithPhantom V),
        (permanentOrderPMF (WithPhantom V) π).toReal * G π := by
  have hm := measurable_extendKeysWithPhantom V
  have hG : AEStronglyMeasurable (fun θ : WithPhantom V → ℝ => G (permanentOrderOfKeys θ))
      (Measure.map (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2)
        (keyMeasureWithPhantom V)) :=
    (Measurable.of_discrete.comp (measurable_permanentOrderOfKeys _)).aestronglyMeasurable
  change ∫ p, (fun θ => G (permanentOrderOfKeys θ)) (extendKeysWithPhantom p.1 p.2)
      ∂(keyMeasureWithPhantom V) = _
  rw [← integral_map hm.aemeasurable hG, keyMeasureWithPhantom_map_extend,
    integral_keyMeasure_permanentOrderOfKeys]

theorem keyMeasureWithPhantom_ae_injective (V : Type*) [Fintype V] :
    ∀ᵐ p ∂(keyMeasureWithPhantom V), Function.Injective (extendKeysWithPhantom p.1 p.2) := by
  have h := keyMeasure_ae_injective (WithPhantom V)
  rw [← keyMeasureWithPhantom_map_extend V] at h
  exact ae_of_ae_map (measurable_extendKeysWithPhantom V).aemeasurable h

/-! ### Restriction of `PermanentOrder` along an injection -/

noncomputable def restrictOrder {U V : Type*} [Fintype U] [Fintype V]
    (f : U → V) (hf : Function.Injective f) (π : PermanentOrder V) : PermanentOrder U :=
  letI : LinearOrder U := LinearOrder.lift' (fun u => π.rank (f u)) (π.rank.injective.comp hf)
  let iso : Fin (Fintype.card U) ≃o U := monoEquivOfFin U rfl
  { rank := iso.toEquiv.symm
    keyClass := fun u => π.keyClass (f u)
    mono := by
      intro j i hji
      have hlt : j < i := iso.symm.lt_iff_lt.mp hji
      exact π.mono hlt }

theorem restrictOrder_rank_lt_iff {U V : Type*} [Fintype U] [Fintype V]
    (f : U → V) (hf : Function.Injective f) (π : PermanentOrder V) (j i : U) :
    (restrictOrder f hf π).rank j < (restrictOrder f hf π).rank i ↔
      π.rank (f j) < π.rank (f i) := by
  letI : LinearOrder U := LinearOrder.lift' (fun u => π.rank (f u)) (π.rank.injective.comp hf)
  let iso : Fin (Fintype.card U) ≃o U := monoEquivOfFin U rfl
  exact iso.symm.lt_iff_lt

theorem restrictOrder_keyClass {U V : Type*} [Fintype U] [Fintype V]
    (f : U → V) (hf : Function.Injective f) (π : PermanentOrder V) (u : U) :
    (restrictOrder f hf π).keyClass u = π.keyClass (f u) := rfl

theorem restrictOrder_permanentOrderOfKeys {U V : Type*} [Fintype U] [Fintype V]
    (f : U → V) (hf : Function.Injective f) {θ : V → ℝ} (hθ : Function.Injective θ) :
    restrictOrder f hf (permanentOrderOfKeys θ) = permanentOrderOfKeys (θ ∘ f) := by
  have h1 := hasPermanentOrder_of_injective hθ
  have h2 := hasPermanentOrder_of_injective (hθ.comp hf)
  refine permanentOrder_ext_of_lt (fun j i => ?_) (fun _ => rfl)
  rw [restrictOrder_rank_lt_iff]
  exact (h1.1 (f j) (f i)).trans (h2.1 j i).symm

theorem sum_pmf_restrictOrder {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V]
    (f : U → V) (hf : Function.Injective f) (H : PermanentOrder U → ℝ) :
    ∑ π : PermanentOrder V, (permanentOrderPMF V π).toReal * H (restrictOrder f hf π) =
      ∑ π₀ : PermanentOrder U, (permanentOrderPMF U π₀).toReal * H π₀ := by
  rw [← integral_keyMeasure_permanentOrderOfKeys (fun π => H (restrictOrder f hf π)),
    ← integral_keyMeasure_permanentOrderOfKeys H]
  have hcongr : (fun θ : V → ℝ => H (restrictOrder f hf (permanentOrderOfKeys θ)))
      =ᵐ[keyMeasure V] fun θ => H (permanentOrderOfKeys (θ ∘ f)) := by
    filter_upwards [keyMeasure_ae_injective V] with θ hθ
    rw [restrictOrder_permanentOrderOfKeys f hf hθ]
  rw [integral_congr_ae hcongr]
  have hm : Measurable (fun θ : V → ℝ => θ ∘ f) :=
    measurable_pi_lambda _ fun u => measurable_pi_apply (f u)
  have hH : AEStronglyMeasurable (fun θ : U → ℝ => H (permanentOrderOfKeys θ))
      (Measure.map (fun θ : V → ℝ => θ ∘ f) (keyMeasure V)) :=
    (Measurable.of_discrete.comp (measurable_permanentOrderOfKeys U)).aestronglyMeasurable
  change ∫ θ : V → ℝ, (fun θ' : U → ℝ => H (permanentOrderOfKeys θ')) (θ ∘ f)
      ∂(keyMeasure V) = _
  rw [← integral_map hm.aemeasurable hH, keyMeasure_map_comp_inj f hf]

theorem sum_pmf_fiber_restrictOrder {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V]
    (f : U → V) (hf : Function.Injective f) (π₀ : PermanentOrder U) :
    ∑ π ∈ Finset.univ.filter (fun π : PermanentOrder V => restrictOrder f hf π = π₀),
      (permanentOrderPMF V π).toReal = (permanentOrderPMF U π₀).toReal := by
  have h := sum_pmf_restrictOrder f hf (fun π => if π = π₀ then (1 : ℝ) else 0)
  simpa [Finset.sum_filter, mul_ite] using h

end UL.Proof_clm_a4_locating_rounded_lists.RaceT
