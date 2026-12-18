import Mathlib
import UL.Def.alg_1
import UL.Stmt.lem_4_2
import UL.Stmt.clm_4_1

set_option autoImplicit false

namespace UL
namespace Proof_lem_4_2_Race2

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal unitInterval ProbabilityTheory

/-! ### Conditional expectation helpers -/

/-- Adjoining an independent σ-algebra `m₃` (independent of `m₁ ⊔ m₂`)
does not change the conditional expectation of an `m₁`-measurable integrable function given `m₂`. -/
theorem condExp_sup_indep_eq
    {Ω : Type*} {m₁ m₂ m₃ m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀) (hm₃ : m₃ ≤ m₀)
    (hind : Indep m₃ (m₁ ⊔ m₂) μ)
    {f : Ω → ℝ} (hf_meas : StronglyMeasurable[m₁] f) (hf_int : Integrable f μ) :
    μ[f | m₂ ⊔ m₃] =ᵐ[μ] μ[f | m₂] := by
  have hm₂₃ : m₂ ⊔ m₃ ≤ m₀ := sup_le hm₂ hm₃
  have hsm : StronglyMeasurable[m₂ ⊔ m₃] (μ[f | m₂]) :=
    (stronglyMeasurable_condExp (m := m₂) (μ := μ) (f := f)).mono le_sup_left
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm₂₃ hf_int
    (fun s _ _ => (integrable_condExp (m := m₂) (μ := μ) (f := f)).integrableOn) ?_
    hsm.aestronglyMeasurable).symm
  let P : Set (Set Ω) := {s | ∃ A B, MeasurableSet[m₂] A ∧ MeasurableSet[m₃] B ∧ s = A ∩ B}
  have hpi : IsPiSystem P := by
    rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    refine ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, ?_⟩
    ext ω; simp only [Set.mem_inter_iff]; tauto
  have hgen : m₂ ⊔ m₃ = MeasurableSpace.generateFrom P := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · refine sup_le ?_ ?_
      · intro A hA
        exact MeasurableSpace.measurableSet_generateFrom ⟨A, univ, hA, MeasurableSet.univ, by simp⟩
      · intro B hB
        exact MeasurableSpace.measurableSet_generateFrom ⟨univ, B, MeasurableSet.univ, hB, by simp⟩
    · rintro _ ⟨A, B, hA, hB, rfl⟩
      exact (le_sup_left (a := m₂) (b := m₃) _ hA).inter (le_sup_right (a := m₂) (b := m₃) _ hB)
  suffices h_all : ∀ s, MeasurableSet[m₂ ⊔ m₃] s →
      ∫ ω in s, (μ[f | m₂]) ω ∂μ = ∫ ω in s, f ω ∂μ from
    fun s hs _ => h_all s hs
  intro s hs
  induction s, hs using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp
  | basic s hsP =>
    rcases hsP with ⟨A, B, hA, hB, rfl⟩
    have hind_indep : ∀ g : Ω → ℝ, StronglyMeasurable[m₁ ⊔ m₂] g → Integrable g μ →
        ∫ ω in A ∩ B, g ω ∂μ = (∫ ω in A, g ω ∂μ) * μ.real B := by
      intro g hg hg_int
      let gA := A.indicator g
      let indB := B.indicator (fun _ => (1 : ℝ))
      have hgA_meas : StronglyMeasurable[m₁ ⊔ m₂] gA :=
        hg.indicator (le_sup_right (a := m₁) (b := m₂) _ hA)
      have hindB_meas : StronglyMeasurable[m₃] indB := stronglyMeasurable_const.indicator hB
      have hIndFun : indB ⟂ᵢ[μ] gA := by
        rw [IndepFun]
        intro s t hs ht
        exact hind s t (hindB_meas.measurable.comap_le _ hs) (hgA_meas.measurable.comap_le _ ht)
      have hmul := hIndFun.integral_fun_mul_eq_mul_integral
        (hindB_meas.mono hm₃).aestronglyMeasurable
        (hgA_meas.mono (sup_le hm₁ hm₂)).aestronglyMeasurable
      have hlhs : ∫ ω in A ∩ B, g ω ∂μ = ∫ ω, indB ω * gA ω ∂μ := by
        rw [← integral_indicator ((hm₂ A hA).inter (hm₃ B hB))]
        congr 1; ext ω
        by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B <;> simp [gA, indB, h1, h2]
      have hrhs1 : ∫ ω, indB ω ∂μ = μ.real B := by
        rw [integral_indicator (hm₃ B hB), setIntegral_const, smul_eq_mul, mul_one]
      have hrhs2 : ∫ ω, gA ω ∂μ = ∫ ω in A, g ω ∂μ :=
        integral_indicator (hm₂ A hA)
      rw [hlhs, hmul, hrhs1, hrhs2, mul_comm]
    rw [hind_indep (μ[f | m₂])
          ((stronglyMeasurable_condExp (m := m₂) (μ := μ) (f := f)).mono le_sup_right)
          (integrable_condExp (m := m₂) (μ := μ) (f := f)),
        hind_indep f (hf_meas.mono le_sup_left) hf_int,
        setIntegral_condExp hm₂ hf_int hA]
  | compl s hs ih =>
    have hs₀ : MeasurableSet[m₀] s := hm₂₃ s hs
    have h_univ := setIntegral_condExp hm₂ hf_int MeasurableSet.univ
    simp only [setIntegral_univ] at h_univ
    rw [setIntegral_compl hs₀ (integrable_condExp (m := m₂) (μ := μ) (f := f)),
        setIntegral_compl hs₀ hf_int, ih, h_univ]
  | iUnion f_seq hdisj hmeas ih =>
    rw [integral_iUnion (fun n => hm₂₃ _ (hmeas n)) hdisj
          (integrable_condExp (m := m₂) (μ := μ) (f := f)).integrableOn,
        integral_iUnion (fun n => hm₂₃ _ (hmeas n)) hdisj hf_int.integrableOn]
    exact tsum_congr ih

/-- Two-branch posterior formula on `m ⊔ generateFrom {E}` when `E`-traces
are characterized on `m`-measurable sets `B`. -/
theorem condExp_two_branch
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) {E : Set Ω} (hE : MeasurableSet[m₀] E)
    {f g₁ g₀ : Ω → ℝ} (hf : Integrable f μ)
    (hg₁_meas : StronglyMeasurable[m] g₁) (hg₀_meas : StronglyMeasurable[m] g₀)
    (hg₁_int : Integrable g₁ μ) (hg₀_int : Integrable g₀ μ)
    (h_branch₁ : ∀ B, MeasurableSet[m] B →
      ∫ ω in B ∩ E, g₁ ω ∂μ = ∫ ω in B ∩ E, f ω ∂μ)
    (h_branch₀ : ∀ B, MeasurableSet[m] B →
      ∫ ω in B ∩ Eᶜ, g₀ ω ∂μ = ∫ ω in B ∩ Eᶜ, f ω ∂μ) :
    μ[f | m ⊔ MeasurableSpace.generateFrom {E}] =ᵐ[μ]
      E.indicator g₁ + Eᶜ.indicator g₀ := by
  classical
  let m' := m ⊔ MeasurableSpace.generateFrom {E}
  have hm' : m' ≤ m₀ := sup_le hm (MeasurableSpace.generateFrom_le (by simp [hE]))
  let g : Ω → ℝ := E.indicator g₁ + Eᶜ.indicator g₀
  have hEm' : MeasurableSet[m'] E :=
    le_sup_right (a := m) (b := MeasurableSpace.generateFrom {E}) _
      (MeasurableSpace.measurableSet_generateFrom rfl)
  have hg_meas : StronglyMeasurable[m'] g :=
    ((hg₁_meas.mono (le_sup_left (a := m) (b := MeasurableSpace.generateFrom {E}))).indicator hEm').add
      ((hg₀_meas.mono (le_sup_left (a := m) (b := MeasurableSpace.generateFrom {E}))).indicator hEm'.compl)
  have hg_int : Integrable g μ :=
    (hg₁_int.indicator hE).add (hg₀_int.indicator hE.compl)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm' hf
    (fun _ _ _ => hg_int.integrableOn) ?_ hg_meas.aestronglyMeasurable).symm
  let C : Set (Set Ω) := {s | ∃ B₁ B₂, MeasurableSet[m] B₁ ∧ MeasurableSet[m] B₂ ∧
    s = (B₁ ∩ E) ∪ (B₂ ∩ Eᶜ)}
  have hm'_le_C : ∀ s, MeasurableSet[m'] s → s ∈ C := by
    let mC : MeasurableSpace Ω := {
      MeasurableSet' := fun s => s ∈ C
      measurableSet_empty :=
        ⟨∅, ∅, @MeasurableSet.empty _ m, @MeasurableSet.empty _ m, by simp⟩
      measurableSet_compl := by
        rintro s ⟨B₁, B₂, hB₁, hB₂, rfl⟩
        refine ⟨B₁ᶜ, B₂ᶜ, m.measurableSet_compl _ hB₁, m.measurableSet_compl _ hB₂, ?_⟩
        ext ω; by_cases hω : ω ∈ E <;> simp [hω]
      measurableSet_iUnion := by
        intro s hs
        have hch : ∀ n : ℕ, ∃ B₁ B₂ : Set Ω,
            MeasurableSet[m] B₁ ∧ MeasurableSet[m] B₂ ∧ s n = (B₁ ∩ E) ∪ (B₂ ∩ Eᶜ) := hs
        choose B₁ B₂ hB₁ hB₂ hseq using hch
        refine ⟨⋃ n, B₁ n, ⋃ n, B₂ n,
          @MeasurableSet.iUnion _ _ m _ B₁ hB₁,
          @MeasurableSet.iUnion _ _ m _ B₂ hB₂, ?_⟩
        ext ω; simp only [Set.mem_iUnion, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
        constructor
        · rintro ⟨n, hn⟩; rw [hseq n] at hn
          rcases hn with ⟨h1, hEω⟩ | ⟨h2, hEω⟩
          · exact Or.inl ⟨⟨n, h1⟩, hEω⟩
          · exact Or.inr ⟨⟨n, h2⟩, hEω⟩
        · rintro (⟨⟨n, h1⟩, hEω⟩ | ⟨⟨n, h2⟩, hEω⟩)
          · exact ⟨n, by rw [hseq n]; exact Or.inl ⟨h1, hEω⟩⟩
          · exact ⟨n, by rw [hseq n]; exact Or.inr ⟨h2, hEω⟩⟩
    }
    have h_sup : m' ≤ mC := by
      refine sup_le ?_ (MeasurableSpace.generateFrom_le ?_)
      · intro B hB; exact ⟨B, B, hB, hB, by ext ω; by_cases hω : ω ∈ E <;> simp⟩
      · rintro s rfl; exact ⟨univ, ∅, @MeasurableSet.univ _ m, @MeasurableSet.empty _ m, by simp⟩
    exact fun s hs => h_sup s hs
  intro s hs _
  rcases hm'_le_C s hs with ⟨B₁, B₂, hB₁, hB₂, rfl⟩
  have h1m : MeasurableSet[m₀] (B₁ ∩ E) := (hm _ hB₁).inter hE
  have h2m : MeasurableSet[m₀] (B₂ ∩ Eᶜ) := (hm _ hB₂).inter hE.compl
  have hdisj : Disjoint (B₁ ∩ E) (B₂ ∩ Eᶜ) := by
    rw [Set.disjoint_left]
    intro ω h1 h2; exact h2.2 h1.2
  rw [setIntegral_union hdisj h2m hg_int.integrableOn hg_int.integrableOn,
      setIntegral_union hdisj h2m hf.integrableOn hf.integrableOn]
  have hg1_eq : ∫ ω in B₁ ∩ E, g ω ∂μ = ∫ ω in B₁ ∩ E, g₁ ω ∂μ :=
    setIntegral_congr_fun h1m (fun ω hω => by simp [g, hω.2])
  have hg0_eq : ∫ ω in B₂ ∩ Eᶜ, g ω ∂μ = ∫ ω in B₂ ∩ Eᶜ, g₀ ω ∂μ :=
    setIntegral_congr_fun h2m (fun ω hω => by
      have hnot : ω ∉ E := hω.2
      simp [g, hnot])
  rw [hg1_eq, hg0_eq, h_branch₁ B₁ hB₁, h_branch₀ B₂ hB₂]

/-- If `m₁ ≤ m₂ ≤ m₀` and every `m₂`-measurable set has an `m₁`-measurable intersection
with a full-measure set `A`, then conditioning on `m₂` and `m₁` agree a.e. -/
theorem condExp_eq_of_ae_subalgebra
    {Ω : Type*} {m₁ m₂ m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) {A : Set Ω} (hA : μ Aᶜ = 0)
    (h_inter : ∀ B, MeasurableSet[m₂] B → MeasurableSet[m₁] (B ∩ A))
    {f : Ω → ℝ} (hf : Integrable f μ) :
    μ[f | m₂] =ᵐ[μ] μ[f | m₁] := by
  have hm₁ : m₁ ≤ m₀ := hm₁₂.trans hm₂
  have hg_meas : StronglyMeasurable[m₂] (μ[f | m₁]) :=
    (stronglyMeasurable_condExp (m := m₁) (μ := μ) (f := f)).mono hm₁₂
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm₂ hf
    (fun s _ _ => (integrable_condExp (m := m₁) (μ := μ) (f := f)).integrableOn) ?_
    hg_meas.aestronglyMeasurable).symm
  intro B hB _
  have hBA : MeasurableSet[m₁] (B ∩ A) := h_inter B hB
  have h_ae_eq : (B : Set Ω) =ᵐ[μ] (B ∩ A : Set Ω) := by
    filter_upwards [ae_iff.mpr hA] with ω hω
    exact propext ⟨fun h => ⟨h, hω⟩, fun h => h.1⟩
  have h1 : ∫ ω in B, (μ[f | m₁]) ω ∂μ = ∫ ω in B ∩ A, (μ[f | m₁]) ω ∂μ :=
    setIntegral_congr_set h_ae_eq
  have h2 : ∫ ω in B, f ω ∂μ = ∫ ω in B ∩ A, f ω ∂μ :=
    setIntegral_congr_set h_ae_eq
  rw [h1, h2, setIntegral_condExp hm₁ hf hBA]

/-! ### Discrete/countable conditioning and `condProb` -/

lemma ae_measure_fiber_pos {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {H : Ω → α} (_hH : Measurable H) :
    ∀ᵐ ω ∂μ, 0 < μ {ω' | H ω' = H ω} := by
  rw [ae_iff]
  let S : Set α := {a | μ {ω' | H ω' = a} = 0}
  have hsub : {ω | ¬ (0 < μ {ω' | H ω' = H ω})} ⊆ ⋃ a ∈ S, {ω' | H ω' = a} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, not_lt, nonpos_iff_eq_zero] at hω
    exact Set.mem_iUnion₂.mpr ⟨H ω, hω, rfl⟩
  refine measure_mono_null hsub ?_
  exact (measure_biUnion_null_iff (Set.to_countable S)).mpr (fun a ha => ha)

lemma cond_cond_of_subset {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A S : Set Ω} (hA : MeasurableSet A) (hS : MeasurableSet S) (hSA : S ⊆ A) :
    ProbabilityTheory.cond (ProbabilityTheory.cond μ A) S = ProbabilityTheory.cond μ S := by
  rw [ProbabilityTheory.cond_cond_eq_cond_inter hA hS μ, Set.inter_eq_self_of_subset_right hSA]

lemma condProb_cond_of_subset {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {H : Ω → α} (hH : ∀ a, MeasurableSet {ω | H ω = a})
    {A : Set Ω} (hA : MeasurableSet A)
    {h : α} (hsub : {ω | H ω = h} ⊆ A) (E : Set Ω) :
    condProb (ProbabilityTheory.cond μ A) H h E = condProb μ H h E := by
  unfold condProb
  rw [cond_cond_of_subset hA (hH h) hsub]

lemma condCoverage_cond_of_subset {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {H : Ω → α} (hH : ∀ a, MeasurableSet {ω | H ω = a})
    {R : Ω → ℝ} {w : ℝ} {A : Set Ω} (hA : MeasurableSet A)
    {ω : Ω} (hsub : {ω' | H ω' = H ω} ⊆ A) :
    UL.condCoverage (ProbabilityTheory.cond μ A) H R w ω = UL.condCoverage μ H R w ω := by
  unfold UL.condCoverage
  exact condProb_cond_of_subset hH hA hsub _

lemma condUncovered_cond_of_subset {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {H : Ω → α} (hH : ∀ a, MeasurableSet {ω | H ω = a})
    {R : Ω → ℝ} {w : ℝ} {A : Set Ω} (hA : MeasurableSet A)
    {ω : Ω} (hsub : {ω' | H ω' = H ω} ⊆ A) :
    UL.condUncovered (ProbabilityTheory.cond μ A) H R w ω = UL.condUncovered μ H R w ω := by
  unfold UL.condUncovered
  rw [condCoverage_cond_of_subset hH hA hsub]

lemma condExp_comap_eq_condProb {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Countable α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {H : Ω → α} (hH : Measurable H) {E : Set Ω} (hE : MeasurableSet E) :
    μ[E.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap H inferInstance] =ᵐ[μ]
      fun ω => condProb μ H (H ω) E := by
  classical
  have hle : MeasurableSpace.comap H inferInstance ≤ ‹MeasurableSpace Ω› := hH.comap_le
  have hmeas_rhs : StronglyMeasurable[MeasurableSpace.comap H inferInstance]
      (fun ω => condProb μ H (H ω) E) := by
    have hg : Measurable (fun h : α => condProb μ H h E) := measurable_of_countable _
    exact (hg.comp (comap_measurable H)).stronglyMeasurable
  have hf_int : Integrable (E.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hE
  have hrhs_bdd : ∀ ω, ‖condProb μ H (H ω) E‖ ≤ 1 := by
    intro ω
    unfold condProb
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hle1 : (ProbabilityTheory.cond μ {ω' | H ω' = H ω}) E ≤ 1 := by
      haveI : IsZeroOrProbabilityMeasure (ProbabilityTheory.cond μ {ω' | H ω' = H ω}) :=
        inferInstance
      exact (prob_le_one).trans (le_refl 1)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle1)
  have hrhs_int : Integrable (fun ω => condProb μ H (H ω) E) μ :=
    Integrable.of_bound (hmeas_rhs.mono hle).aestronglyMeasurable 1
      (Filter.Eventually.of_forall hrhs_bdd)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hf_int (fun _ _ _ => hrhs_int.integrableOn)
    ?_ hmeas_rhs.aestronglyMeasurable).symm
  rintro B ⟨t, _, rfl⟩ _
  have hdisj : Pairwise (fun a b : t => Disjoint {ω | H ω = (a : α)} {ω | H ω = (b : α)}) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro ω ha hb
    exact hab (Subtype.ext (ha.symm.trans hb))
  have h_atom : ∀ a : α,
      ∫ ω in {ω | H ω = a}, condProb μ H (H ω) E ∂μ =
        ∫ ω in {ω | H ω = a}, E.indicator (fun _ => (1 : ℝ)) ω ∂μ := by
    intro a
    have ha_m : MeasurableSet {ω | H ω = a} := hH (measurableSet_singleton a)
    have hcongr : ∫ ω in {ω | H ω = a}, condProb μ H (H ω) E ∂μ =
        ∫ _ in {ω | H ω = a}, condProb μ H a E ∂μ :=
      setIntegral_congr_fun ha_m (fun ω hω => by simp [Set.mem_setOf_eq] at hω; simp [hω])
    rw [hcongr, setIntegral_const, smul_eq_mul, ← integral_indicator ha_m,
        Set.indicator_indicator,
        integral_indicator (ha_m.inter hE), setIntegral_const, smul_eq_mul, mul_one]
    by_cases h0 : μ {ω | H ω = a} = 0
    · have h0' : μ ({ω | H ω = a} ∩ E) = 0 := measure_mono_null Set.inter_subset_left h0
      simp [measureReal_def, h0, h0']
    · unfold condProb
      rw [ProbabilityTheory.cond_apply ha_m μ E, ENNReal.toReal_mul, ENNReal.toReal_inv]
      simp only [measureReal_def]
      have hne : (μ {ω | H ω = a}).toReal ≠ 0 :=
        ENNReal.toReal_ne_zero.mpr ⟨h0, measure_ne_top μ _⟩
      field_simp [hne]
  have ht_count : Countable t := Set.countable_coe_iff.mpr (Set.to_countable t)
  have hmeas_a : ∀ a : t, MeasurableSet {ω | H ω = (a : α)} :=
    fun a => hH (measurableSet_singleton (a : α))
  have hB_iUnion : H ⁻¹' t = ⋃ a : t, {ω | H ω = (a : α)} := by
    ext ω; simp
  rw [hB_iUnion,
      integral_iUnion hmeas_a hdisj hrhs_int.integrableOn,
      integral_iUnion hmeas_a hdisj hf_int.integrableOn]
  exact tsum_congr (fun a => h_atom (a : α))

lemma condProb_eq_div_of_pos {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {H : Ω → α} (hH : ∀ a, MeasurableSet {ω | H ω = a})
    {h : α} (_hpos : μ {ω | H ω = h} ≠ 0) (E : Set Ω) :
    condProb μ H h E = μ.real ({ω | H ω = h} ∩ E) / μ.real {ω | H ω = h} := by
  unfold condProb
  rw [ProbabilityTheory.cond_apply (hH h) μ E, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp only [measureReal_def]
  ring

lemma condProb_compl_eq_one_sub {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {H : Ω → α} (_hH : ∀ a, MeasurableSet {ω | H ω = a})
    {h : α} (hpos : μ {ω | H ω = h} ≠ 0) {E : Set Ω} (hE : MeasurableSet E) :
    condProb μ H h Eᶜ = 1 - condProb μ H h E := by
  unfold condProb
  haveI : IsProbabilityMeasure (ProbabilityTheory.cond μ {ω | H ω = h}) :=
    ProbabilityTheory.cond_isProbabilityMeasure hpos
  rw [prob_compl_eq_one_sub hE, ENNReal.toReal_sub_of_le (prob_le_one) (by simp), ENNReal.toReal_one]

lemma condProb_set_congr_ae {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {H : Ω → α}
    {h : α} {E₁ E₂ : Set Ω} (h_ae : (E₁ : Set Ω) =ᵐ[ProbabilityTheory.cond μ {ω | H ω = h}] E₂) :
    condProb μ H h E₁ = condProb μ H h E₂ := by
  unfold condProb
  rw [measure_congr h_ae]

/-! ### Uniform unit measure and `keyMeasure` -/

lemma uniformUnitMeasure_isProbability : IsProbabilityMeasure uniformUnitMeasure := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · simp [Real.volume_Icc]
  · simp [Real.volume_Icc]

lemma uniformUnitMeasure_eq_restrict :
    uniformUnitMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  unfold uniformUnitMeasure ProbabilityTheory.cond
  simp [Real.volume_Icc]

lemma uniformUnitMeasure_Iic {q : ℝ} (_hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    uniformUnitMeasure (Set.Iic q) = ENNReal.ofReal q := by
  rw [uniformUnitMeasure_eq_restrict, Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic q ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) q := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨hxq, hx0, _⟩; exact ⟨hx0, hxq⟩
    · rintro ⟨hx0, hxq⟩; exact ⟨hxq, hx0, hxq.trans hq1⟩
  rw [hinter, Real.volume_Icc, sub_zero]

lemma uniformUnitMeasure_Iio {q : ℝ} (_hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    uniformUnitMeasure (Set.Iio q) = ENNReal.ofReal q := by
  rw [uniformUnitMeasure_eq_restrict, Measure.restrict_apply measurableSet_Iio]
  have hinter : Set.Iio q ∩ Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) q := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨hxq, hx0, _⟩; exact ⟨hx0, hxq⟩
    · rintro ⟨hx0, hxq⟩; exact ⟨hxq, hx0, hxq.le.trans hq1⟩
  rw [hinter, Real.volume_Ico, sub_zero]

lemma uniformUnitMeasure_real_Iic {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    uniformUnitMeasure.real (Set.Iic q) = q := by
  simp [measureReal_def, uniformUnitMeasure_Iic hq0 hq1, ENNReal.toReal_ofReal hq0]

lemma uniformUnitMeasure_real_Iio {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    uniformUnitMeasure.real (Set.Iio q) = q := by
  simp [measureReal_def, uniformUnitMeasure_Iio hq0 hq1, ENNReal.toReal_ofReal hq0]

lemma uniformUnitMeasure_singleton (c : ℝ) : uniformUnitMeasure {c} = 0 := by
  rw [uniformUnitMeasure_eq_restrict, Measure.restrict_apply (measurableSet_singleton c)]
  exact measure_mono_null Set.inter_subset_left Real.volume_singleton

lemma uniformUnitMeasure_ae_Icc : ∀ᵐ u ∂uniformUnitMeasure, u ∈ Set.Icc (0 : ℝ) 1 := by
  rw [uniformUnitMeasure_eq_restrict]
  exact ae_restrict_mem measurableSet_Icc

lemma uniformUnitMeasure_ae_Ioo : ∀ᵐ u ∂uniformUnitMeasure, u ∈ Set.Ioo (0 : ℝ) 1 := by
  have h0 : uniformUnitMeasure {0} = 0 := uniformUnitMeasure_singleton 0
  have h1 : uniformUnitMeasure {1} = 0 := uniformUnitMeasure_singleton 1
  filter_upwards [uniformUnitMeasure_ae_Icc,
    ae_iff.mpr (by simpa using h0 : uniformUnitMeasure {u | ¬ (u ≠ 0)} = 0),
    ae_iff.mpr (by simpa using h1 : uniformUnitMeasure {u | ¬ (u ≠ 1)} = 0)] with u hu hne0 hne1
  exact ⟨lt_of_le_of_ne hu.1 (Ne.symm hne0), lt_of_le_of_ne hu.2 hne1⟩

lemma keyMeasure_isProbability (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasure V) := by
  haveI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbability
  dsimp [keyMeasure]
  infer_instance

lemma keyMeasure_eval_map (V : Type*) [Fintype V] (j : V) :
    (keyMeasure V).map (fun x : V → ℝ => x j) = uniformUnitMeasure := by
  haveI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbability
  dsimp [keyMeasure]
  exact (MeasureTheory.measurePreserving_eval (fun _ : V => uniformUnitMeasure) j).map_eq

/-! ### Independence on `st'.Ω` -/

/-- Joint independence of the prior state `p.1`, the tie-breaker coordinates `(p.2.1 j)`,
and the entry-coin coordinates `(p.2.2 j)` on `Ω × ((V → ℝ) × (V → ℝ))`. -/
lemma iIndep_prod_keyMeasure {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    {ν : Measure Ω} [IsProbabilityMeasure ν] :
    let m₀ : MeasurableSpace (Ω × ((V → ℝ) × (V → ℝ))) := inferInstance
    let m_fam : Option (V ⊕ V) → MeasurableSpace (Ω × ((V → ℝ) × (V → ℝ)))
      | none => MeasurableSpace.comap Prod.fst inferInstance
      | some (Sum.inl j) => MeasurableSpace.comap (fun p => p.2.1 j) inferInstance
      | some (Sum.inr j) => MeasurableSpace.comap (fun p => p.2.2 j) inferInstance
    iIndep m_fam (ν.prod ((keyMeasure V).prod (keyMeasure V))) := by
  classical
  haveI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbability
  haveI : IsProbabilityMeasure (keyMeasure V) := keyMeasure_isProbability V
  let μ : Measure (Ω × ((V → ℝ) × (V → ℝ))) := ν.prod ((keyMeasure V).prod (keyMeasure V))
  let m_fam : Option (V ⊕ V) → MeasurableSpace (Ω × ((V → ℝ) × (V → ℝ)))
    | none => MeasurableSpace.comap Prod.fst inferInstance
    | some (Sum.inl j) => MeasurableSpace.comap (fun p => p.2.1 j) inferInstance
    | some (Sum.inr j) => MeasurableSpace.comap (fun p => p.2.2 j) inferInstance
  let m₀ : MeasurableSpace (Ω × ((V → ℝ) × (V → ℝ))) := inferInstance
  have hle : ∀ i, m_fam i ≤ m₀ := by
    rintro (_ | (j | j))
    · exact measurable_fst.comap_le
    · exact ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)).comap_le
    · exact ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)).comap_le
  rw [iIndep_iff]
  intro S s hs
  have hA_ex : ∃ A : Set Ω, MeasurableSet A ∧
      (none ∈ S → s none = A ×ˢ Set.univ) ∧ (none ∉ S → A = Set.univ) := by
    by_cases h0 : none ∈ S
    · rcases hs none h0 with ⟨A, hA, hAeq⟩
      refine ⟨A, hA, fun _ => ?_, fun hn => absurd h0 hn⟩
      rw [← hAeq]; ext p; simp
    · exact ⟨Set.univ, MeasurableSet.univ, fun h => absurd h h0, fun _ => rfl⟩
  rcases hA_ex with ⟨A, hAm, hAeq, hAn⟩
  have hB1_ex : ∀ j : V, ∃ C : Set ℝ, MeasurableSet C ∧
      (some (Sum.inl j) ∈ S → s (some (Sum.inl j)) =
        Set.univ ×ˢ (((fun x : V → ℝ => x j) ⁻¹' C) ×ˢ Set.univ)) ∧
      (some (Sum.inl j) ∉ S → C = Set.univ) := by
    intro j
    by_cases hj : some (Sum.inl j) ∈ S
    · rcases hs (some (Sum.inl j)) hj with ⟨C, hC, hCeq⟩
      refine ⟨C, hC, fun _ => ?_, fun hn => absurd hj hn⟩
      rw [← hCeq]; ext p; simp
    · exact ⟨Set.univ, MeasurableSet.univ, fun h => absurd h hj, fun _ => rfl⟩
  choose C₁ hC₁m hC₁eq hC₁n using hB1_ex
  have hB2_ex : ∀ j : V, ∃ C : Set ℝ, MeasurableSet C ∧
      (some (Sum.inr j) ∈ S → s (some (Sum.inr j)) =
        Set.univ ×ˢ (Set.univ ×ˢ ((fun y : V → ℝ => y j) ⁻¹' C))) ∧
      (some (Sum.inr j) ∉ S → C = Set.univ) := by
    intro j
    by_cases hj : some (Sum.inr j) ∈ S
    · rcases hs (some (Sum.inr j)) hj with ⟨C, hC, hCeq⟩
      refine ⟨C, hC, fun _ => ?_, fun hn => absurd hj hn⟩
      rw [← hCeq]; ext p; simp
    · exact ⟨Set.univ, MeasurableSet.univ, fun h => absurd h hj, fun _ => rfl⟩
  choose C₂ hC₂m hC₂eq hC₂n using hB2_ex
  let K₁ : Set (V → ℝ) := ⋂ j : V, (fun x : V → ℝ => x j) ⁻¹' C₁ j
  let K₂ : Set (V → ℝ) := ⋂ j : V, (fun y : V → ℝ => y j) ⁻¹' C₂ j
  have h_inter_eq : (⋂ i ∈ S, s i) = A ×ˢ (K₁ ×ˢ K₂) := by
    ext ⟨ω, ξ, ζ⟩
    simp only [Set.mem_iInter, Set.mem_prod, K₁, K₂, Set.mem_preimage]
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · by_cases h0 : none ∈ S
        · have := h none h0
          rw [hAeq h0] at this
          exact this.1
        · rw [hAn h0]; trivial
      · intro j
        by_cases hj : some (Sum.inl j) ∈ S
        · have := h (some (Sum.inl j)) hj
          rw [hC₁eq j hj] at this
          exact this.2.1
        · rw [hC₁n j hj]; trivial
      · intro j
        by_cases hj : some (Sum.inr j) ∈ S
        · have := h (some (Sum.inr j)) hj
          rw [hC₂eq j hj] at this
          exact this.2.2
        · rw [hC₂n j hj]; trivial
    · rintro ⟨hAω, hK1, hK2⟩ i hi
      rcases i with _ | (j | j)
      · rw [hAeq hi]; exact ⟨hAω, trivial⟩
      · rw [hC₁eq j hi]; exact ⟨trivial, hK1 j, trivial⟩
      · rw [hC₂eq j hi]; exact ⟨trivial, trivial, hK2 j⟩
  have hK1_meas : keyMeasure V K₁ = ∏ j : V, uniformUnitMeasure (C₁ j) := by
    dsimp [K₁, keyMeasure]
    have h_univ_pi : (⋂ j : V, (fun x : V → ℝ => x j) ⁻¹' C₁ j) =
        Set.pi Set.univ (fun j => C₁ j) := by
      ext x; simp
    rw [h_univ_pi, Measure.pi_pi]
  have hK2_meas : keyMeasure V K₂ = ∏ j : V, uniformUnitMeasure (C₂ j) := by
    dsimp [K₂, keyMeasure]
    have h_univ_pi : (⋂ j : V, (fun y : V → ℝ => y j) ⁻¹' C₂ j) =
        Set.pi Set.univ (fun j => C₂ j) := by
      ext y; simp
    rw [h_univ_pi, Measure.pi_pi]
  rw [h_inter_eq]
  change (ν.prod ((keyMeasure V).prod (keyMeasure V))) (A ×ˢ (K₁ ×ˢ K₂)) =
    ∏ i ∈ S, (ν.prod ((keyMeasure V).prod (keyMeasure V))) (s i)
  rw [Measure.prod_prod, Measure.prod_prod, hK1_meas, hK2_meas]
  have hS0 : (if none ∈ S then ν A else 1) = ν A := by
    by_cases h0 : none ∈ S
    · simp [h0]
    · simp [h0, hAn h0]
  have h_prod_univ : ∀ (f : Option (V ⊕ V) → ℝ≥0∞),
      (∀ i ∉ S, f i = 1) → (∏ i : Option (V ⊕ V), f i) = ∏ i ∈ S, f i := by
    intro f hf
    rw [← Finset.prod_subset (Finset.subset_univ S) (fun i _ hi => hf i hi)]
  have h_all : (∏ i ∈ S, (ν.prod ((keyMeasure V).prod (keyMeasure V))) (s i)) =
      (if none ∈ S then ν A else 1) *
        ((∏ j : V, if some (Sum.inl j) ∈ S then uniformUnitMeasure (C₁ j) else 1) *
         (∏ j : V, if some (Sum.inr j) ∈ S then uniformUnitMeasure (C₂ j) else 1)) := by
    let g : Option (V ⊕ V) → ℝ≥0∞
      | none => if none ∈ S then ν A else 1
      | some (Sum.inl j) => if some (Sum.inl j) ∈ S then uniformUnitMeasure (C₁ j) else 1
      | some (Sum.inr j) => if some (Sum.inr j) ∈ S then uniformUnitMeasure (C₂ j) else 1
    have hg_eq : ∀ i ∈ S, (ν.prod ((keyMeasure V).prod (keyMeasure V))) (s i) = g i := by
      rintro (_ | (j | j)) hi
      · rw [hAeq hi, Measure.prod_prod, measure_univ, mul_one]; simp [g, hi]
      · rw [hC₁eq j hi, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul,
            measure_univ, mul_one]
        have hev : (keyMeasure V) ((fun x : V → ℝ => x j) ⁻¹' C₁ j) = uniformUnitMeasure (C₁ j) := by
          rw [← Measure.map_apply (measurable_pi_apply j) (hC₁m j), keyMeasure_eval_map]
        rw [hev]; simp [g, hi]
      · rw [hC₂eq j hi, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul,
            measure_univ, one_mul]
        have hev : (keyMeasure V) ((fun y : V → ℝ => y j) ⁻¹' C₂ j) = uniformUnitMeasure (C₂ j) := by
          rw [← Measure.map_apply (measurable_pi_apply j) (hC₂m j), keyMeasure_eval_map]
        rw [hev]; simp [g, hi]
    rw [Finset.prod_congr rfl hg_eq, ← h_prod_univ g (by
      rintro (_ | (j | j)) hi <;> simp [g, hi])]
    rw [Fintype.prod_option, Fintype.prod_sum_type]
  rw [h_all, hS0]
  congr 1
  congr 1
  · refine Finset.prod_congr rfl (fun j _ => ?_)
    by_cases hj : some (Sum.inl j) ∈ S
    · simp [hj]
    · simp [hj, hC₁n j hj]
  · refine Finset.prod_congr rfl (fun j _ => ?_)
    by_cases hj : some (Sum.inr j) ∈ S
    · simp [hj]
    · simp [hj, hC₂n j hj]

/-! ### Distributional transform -/

/-- The CDF-based quantile transform maps `R` and an independent `Uniform([0,1])` tie-breaker `u`
to a `Uniform([0,1])` random variable, and equates `{R < w}` with `{U ≤ F_lt w}` a.e. -/
theorem distributional_transform_event_ae
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R ξ : Ω → ℝ} (hR : Measurable R) (_hξ : Measurable ξ)
    (hξ_unit : ∀ᵐ ω ∂μ, ξ ω ∈ Icc (0 : ℝ) 1)
    (hξ_pos : μ {ω | ξ ω = 0} = 0)
    (w : ℝ) :
    let F_lt : ℝ → ℝ := fun x => μ.real {ω | R ω < x}
    let F_le : ℝ → ℝ := fun x => μ.real {ω | R ω ≤ x}
    let U : Ω → ℝ := fun ω => F_lt (R ω) + ξ ω * (F_le (R ω) - F_lt (R ω))
    {ω | R ω < w} =ᵐ[μ] ({ω | U ω ≤ F_lt w} : Set Ω) := by
  intro F_lt F_le U
  have hF_lt_le : ∀ x, F_lt x ≤ F_le x := fun x =>
    measureReal_mono (fun ω (hω : R ω < x) => le_of_lt hω)
  have hF_le_lt_of_lt : ∀ {x y}, x < y → F_le x ≤ F_lt y := fun hxy =>
    measureReal_mono (fun ω (hω : R ω ≤ _) => lt_of_le_of_lt hω hxy)
  have hF_lt_mono : Monotone F_lt := fun x y hxy =>
    measureReal_mono (fun ω (hω : R ω < x) => lt_of_lt_of_le hω hxy)
  let S : Set ℝ := {x | w ≤ x ∧ F_le x ≤ F_lt w}
  have hS_null : μ {ω | R ω ∈ S} = 0 := by
    by_cases hSne : S.Nonempty
    · have hIcc_null : ∀ c ∈ S, μ {ω | R ω ∈ Icc w c} = 0 := by
        intro c hc
        have h_real : μ.real {ω | R ω ∈ Icc w c} = 0 := by
          have hsub : {ω | R ω ≤ c} = {ω | R ω < w} ∪ {ω | R ω ∈ Icc w c} := by
            ext ω; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Icc]
            constructor
            · intro h; rcases lt_or_ge (R ω) w with hw | hw
              · exact Or.inl hw
              · exact Or.inr ⟨hw, h⟩
            · rintro (h | ⟨_, h⟩); exact h.le.trans hc.1; exact h
          have hdisj : Disjoint {ω | R ω < w} {ω | R ω ∈ Icc w c} := by
            rw [Set.disjoint_left]; intro ω h1 h2; exact not_lt_of_ge h2.1 h1
          have hm2 : MeasurableSet {ω | R ω ∈ Icc w c} := hR measurableSet_Icc
          have hadd := measureReal_union hdisj hm2 (measure_ne_top μ _) (measure_ne_top μ _)
          rw [← hsub] at hadd
          have hle := hc.2
          have hnonneg : 0 ≤ μ.real {ω | R ω ∈ Icc w c} := measureReal_nonneg
          linarith
        exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp h_real
      by_cases hSbdd : BddAbove S
      · let c := sSup S
        by_cases hcS : c ∈ S
        · exact measure_mono_null
            (fun ω (hω : R ω ∈ S) => show R ω ∈ Icc w c from ⟨hω.1, le_csSup hSbdd hω⟩)
            (hIcc_null c hcS)
        · have h_exists : ∀ n : ℕ, ∃ u ∈ S, c - 1 / ((n : ℝ) + 1) < u :=
            fun n => exists_lt_of_lt_csSup hSne (sub_lt_self c (by positivity))
          choose u hu_mem hu_gt using h_exists
          have hsub : {ω | R ω ∈ S} ⊆ ⋃ n : ℕ, {ω | R ω ∈ Icc w (u n)} := by
            intro ω hω
            have hlt : R ω < c := lt_of_le_of_ne (le_csSup hSbdd hω) (fun heq => hcS (heq ▸ hω))
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
            have hR_le : R ω ≤ u n := by linarith [hu_gt n]
            exact Set.mem_iUnion.mpr ⟨n, hω.1, hR_le⟩
          exact measure_mono_null hsub (measure_iUnion_null fun n => hIcc_null (u n) (hu_mem n))
      · rw [not_bddAbove_iff] at hSbdd
        choose u hu_mem hu_gt using fun n : ℕ => hSbdd (n : ℝ)
        have hsub : {ω | R ω ∈ S} ⊆ ⋃ n : ℕ, {ω | R ω ∈ Icc w (u n)} := by
          intro ω hω
          obtain ⟨n, hn⟩ := exists_nat_ge (R ω)
          exact Set.mem_iUnion.mpr ⟨n, hω.1, hn.trans (hu_gt n).le⟩
        exact measure_mono_null hsub (measure_iUnion_null fun n => hIcc_null (u n) (hu_mem n))
    · rw [Set.not_nonempty_iff_eq_empty] at hSne
      simp [hSne]
  have hS_ae : ∀ᵐ ω ∂μ, ¬ (w ≤ R ω ∧ F_le (R ω) ≤ F_lt w) := by
    rw [ae_iff]; convert hS_null using 2; ext ω; simp [S]
  have hξ_pos_ae : ∀ᵐ ω ∂μ, 0 < ξ ω := by
    filter_upwards [hξ_unit, (ae_iff.mpr (by simpa using hξ_pos : μ {ω | ¬ (ξ ω ≠ 0)} = 0))]
      with ω h1 h2
    exact lt_of_le_of_ne h1.1 (Ne.symm h2)
  have h_ae : ∀ᵐ ω ∂μ, (R ω < w ↔ U ω ≤ F_lt w) := by
    filter_upwards [hξ_unit, hξ_pos_ae, hS_ae] with ω hξ1 hξp hSω
    constructor
    · intro hRw
      have h1 : F_lt (R ω) ≤ F_le (R ω) := hF_lt_le (R ω)
      have h2 : F_le (R ω) ≤ F_lt w := hF_le_lt_of_lt hRw
      dsimp [U]
      nlinarith [hξ1.1, hξ1.2]
    · intro hUw
      by_contra hnot
      rw [not_lt] at hnot
      have h1 : F_lt w ≤ F_lt (R ω) := hF_lt_mono hnot
      have h2 : F_lt (R ω) ≤ F_le (R ω) := hF_lt_le (R ω)
      dsimp [U] at hUw
      have hmul_nonneg : 0 ≤ ξ ω * (F_le (R ω) - F_lt (R ω)) :=
        mul_nonneg hξp.le (sub_nonneg.mpr h2)
      have hmul0 : ξ ω * (F_le (R ω) - F_lt (R ω)) ≤ 0 := by linarith
      have hdiff0 : F_le (R ω) - F_lt (R ω) ≤ 0 :=
        nonpos_of_mul_nonpos_right hmul0 hξp
      have hle_eq : F_le (R ω) ≤ F_lt w := by linarith
      exact hSω ⟨hnot, hle_eq⟩
  exact h_ae.mono fun ω hω => propext hω

theorem distributional_transform_map_eq_uniform
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R ξ : Ω → ℝ} (hR : Measurable R) (hξ : Measurable ξ)
    (hξ_law : μ.map ξ = uniformUnitMeasure)
    (h_indep : R ⟂ᵢ[μ] ξ) :
    let F_lt : ℝ → ℝ := fun x => μ.real {ω | R ω < x}
    let F_le : ℝ → ℝ := fun x => μ.real {ω | R ω ≤ x}
    let U : Ω → ℝ := fun ω => F_lt (R ω) + ξ ω * (F_le (R ω) - F_lt (R ω))
    Measurable U ∧ μ.map U = uniformUnitMeasure := by
  intro F_lt F_le U
  have hF_lt_mono : Monotone F_lt := fun x y hxy =>
    measureReal_mono (fun ω (hω : R ω < x) => lt_of_lt_of_le hω hxy)
  have hF_le_mono : Monotone F_le := fun x y hxy =>
    measureReal_mono (fun ω (hω : R ω ≤ x) => le_trans hω hxy)
  have hU_meas : Measurable U :=
    (hF_lt_mono.measurable.comp hR).add
      (hξ.mul ((hF_le_mono.measurable.comp hR).sub (hF_lt_mono.measurable.comp hR)))
  refine ⟨hU_meas, ?_⟩
  haveI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbability
  haveI : IsProbabilityMeasure (μ.map U) := Measure.isProbabilityMeasure_map hU_meas.aemeasurable
  refine Measure.ext_of_Iic (μ.map U) uniformUnitMeasure (fun q => ?_)
  rw [Measure.map_apply hU_meas measurableSet_Iic]
  have hξ_ae_Ioo : ∀ᵐ ω ∂μ, ξ ω ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_iff]
    change μ (ξ ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ) = 0
    rw [← Measure.map_apply hξ measurableSet_Ioo.compl, hξ_law]
    exact ae_iff.mp uniformUnitMeasure_ae_Ioo
  have hξ_ae_Icc : ∀ᵐ ω ∂μ, ξ ω ∈ Set.Icc (0 : ℝ) 1 :=
    hξ_ae_Ioo.mono fun _ h => ⟨h.1.le, h.2.le⟩
  have hF_lt_le : ∀ x, F_lt x ≤ F_le x := fun x =>
    measureReal_mono (fun ω (hω : R ω < x) => le_of_lt hω)
  have hF_nonneg : ∀ x, 0 ≤ F_lt x := fun _ => measureReal_nonneg
  have hF_le_one : ∀ x, F_le x ≤ 1 := fun x => by
    simpa [measureReal_def] using
      ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := {ω | R ω ≤ x}))
  have hU_ae_Icc : ∀ᵐ ω ∂μ, U ω ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hξ_ae_Icc] with ω hξω
    have h1 := hF_nonneg (R ω)
    have h2 := hF_lt_le (R ω)
    have h3 := hF_le_one (R ω)
    dsimp [U]
    exact ⟨by nlinarith [hξω.1, hξω.2], by nlinarith [hξω.1, hξω.2]⟩
  rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
  · -- q < 0
    have hnull : μ (U ⁻¹' Set.Iic q) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hU_ae_Icc)
      intro ω hω hIcc
      exact not_le_of_gt (lt_of_le_of_lt hω (lt_of_lt_of_le hq_neg hIcc.1)) (le_refl _)
    have hnull_u : uniformUnitMeasure (Set.Iic q) = 0 := by
      rw [uniformUnitMeasure_eq_restrict, Measure.restrict_apply measurableSet_Iic]
      have : Set.Iic q ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
          iff_false, not_and]; intro hx1 hx2; linarith
      rw [this, measure_empty]
    rw [hnull, hnull_u]
  · -- q = 0
    have h_zero : μ (U ⁻¹' Set.Iic 0) = 0 := by
      let T : Set ℝ := {x : ℝ | F_le x = 0}
      have hT_null : μ {ω | R ω ∈ T} = 0 := by
        by_cases hTne : T.Nonempty
        · by_cases hTbdd : BddAbove T
          · let c := sSup T
            by_cases hcT : c ∈ T
            · have hsub : {ω | R ω ∈ T} ⊆ {ω | R ω ≤ c} :=
                fun ω hω => le_csSup hTbdd hω
              have h0 : μ {ω | R ω ≤ c} = 0 :=
                (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hcT
              exact measure_mono_null hsub h0
            · have h_ex : ∀ n : ℕ, ∃ u ∈ T, c - 1 / ((n : ℝ) + 1) < u :=
                fun n => exists_lt_of_lt_csSup hTne (sub_lt_self c (by positivity))
              choose u huT hu_gt using h_ex
              have hsub : {ω | R ω ∈ T} ⊆ ⋃ n : ℕ, {ω | R ω ≤ u n} := by
                intro ω hω
                have hlt : R ω < c := lt_of_le_of_ne (le_csSup hTbdd hω) (fun heq => hcT (heq ▸ hω))
                obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
                exact Set.mem_iUnion.mpr ⟨n, show R ω ≤ u n by linarith [hn, hu_gt n]⟩
              exact measure_mono_null hsub (measure_iUnion_null fun n =>
                (measureReal_eq_zero_iff (measure_ne_top μ _)).mp (huT n))
          · rw [not_bddAbove_iff] at hTbdd
            choose u huT hu_gt using fun n : ℕ => hTbdd (n : ℝ)
            have huniv : (⋃ n : ℕ, {ω | R ω ≤ u n}) = Set.univ := by
              ext ω; simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_univ, iff_true]
              obtain ⟨n, hn⟩ := exists_nat_ge (R ω)
              exact ⟨n, hn.trans (hu_gt n).le⟩
            have h0 : μ Set.univ = 0 := by
              rw [← huniv]
              exact measure_iUnion_null fun n =>
                (measureReal_eq_zero_iff (measure_ne_top μ _)).mp (huT n)
            simp at h0
        · rw [Set.not_nonempty_iff_eq_empty] at hTne
          simp [hTne]
      have hsub : U ⁻¹' Set.Iic 0 ⊆ {ω | R ω ∈ T} ∪ {ω | ξ ω ∉ Set.Ioo (0 : ℝ) 1} := by
        intro ω hω
        by_cases hξm : ξ ω ∈ Set.Ioo (0 : ℝ) 1
        · left
          have h1 := hF_nonneg (R ω)
          have h2 := hF_lt_le (R ω)
          simp only [Set.mem_preimage, Set.mem_Iic] at hω
          dsimp [U] at hω
          have hmul : 0 ≤ ξ ω * (F_le (R ω) - F_lt (R ω)) :=
            mul_nonneg hξm.1.le (sub_nonneg.mpr h2)
          have hle0 : F_le (R ω) - F_lt (R ω) ≤ 0 := by
            have h' : ξ ω * (F_le (R ω) - F_lt (R ω)) ≤ 0 := by linarith
            exact nonpos_of_mul_nonpos_right h' hξm.1
          change F_le (R ω) = 0
          linarith
        · exact Or.inr hξm
      exact measure_mono_null hsub (measure_union_null hT_null (ae_iff.mp hξ_ae_Ioo))
    rw [h_zero, uniformUnitMeasure_Iic le_rfl zero_le_one, ENNReal.ofReal_zero]
  · -- q > 0
    rcases le_or_gt 1 q with hq1 | hq1
    · have h_one : μ (U ⁻¹' Set.Iic q) = 1 := by
        refine (mem_ae_iff_prob_eq_one (hU_meas measurableSet_Iic)).mp ?_
        filter_upwards [hU_ae_Icc] with ω hIcc
        exact hIcc.2.trans hq1
      have hu_one : uniformUnitMeasure (Set.Iic q) = 1 := by
        rw [uniformUnitMeasure_eq_restrict, Measure.restrict_apply measurableSet_Iic]
        have hinter : Set.Iic q ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
          exact ⟨fun h => h.2, fun h => ⟨h.2.trans hq1, h⟩⟩
        rw [hinter, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
      rw [h_one, hu_one]
    · -- 0 < q < 1
      let S : Set ℝ := {x : ℝ | q < F_le x}
      have hSne : S.Nonempty := by
        have huniv : (⋃ n : ℕ, {ω | R ω ≤ (n : ℝ)}) = Set.univ := by
          ext ω; simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_univ, iff_true]
          exact exists_nat_ge (R ω)
        have hmono : Monotone (fun n : ℕ => {ω | R ω ≤ (n : ℝ)}) := by
          intro a b hab ω hω
          simp only [Set.mem_setOf_eq] at hω ⊢
          exact le_trans hω (Nat.cast_le.mpr hab)
        have htend : Filter.Tendsto (fun n : ℕ => μ {ω | R ω ≤ (n : ℝ)}) Filter.atTop (nhds 1) := by
          have htend' := tendsto_measure_iUnion_atTop (μ := μ) hmono
          rw [huniv, measure_univ] at htend'
          exact htend'
        have htend_real : Filter.Tendsto (fun n : ℕ => F_le (n : ℝ)) Filter.atTop (nhds 1) := by
          simpa [F_le, measureReal_def] using (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp htend
        obtain ⟨n, hn⟩ := (htend_real.eventually (Ioi_mem_nhds hq1)).exists
        exact ⟨n, hn⟩
      have hSbdd : BddBelow S := by
        have hempty : (⋂ n : ℕ, {ω | R ω ≤ -(n : ℝ)}) = ∅ := by
          ext ω; simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
          obtain ⟨n, hn⟩ := exists_nat_gt (-R ω)
          exact ⟨n, by linarith⟩
        have hanti : Antitone (fun n : ℕ => {ω | R ω ≤ -(n : ℝ)}) := by
          intro a b hab ω hω
          simp only [Set.mem_setOf_eq] at hω ⊢
          have hle : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
          linarith
        have htend : Filter.Tendsto (fun n : ℕ => μ {ω | R ω ≤ -(n : ℝ)}) Filter.atTop (nhds 0) := by
          rw [← measure_empty (μ := μ), ← hempty]
          exact tendsto_measure_iInter_atTop (fun n => (hR measurableSet_Iic).nullMeasurableSet)
            hanti ⟨0, measure_ne_top μ _⟩
        have htend_real : Filter.Tendsto (fun n : ℕ => F_le (-(n : ℝ))) Filter.atTop (nhds 0) := by
          simpa [F_le, measureReal_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend
        obtain ⟨N, hN⟩ := (htend_real.eventually (Iio_mem_nhds hq_pos)).exists
        refine ⟨-(N : ℝ), fun x hx => ?_⟩
        by_contra hlt
        rw [not_le] at hlt
        have : F_le x ≤ F_le (-(N : ℝ)) := hF_le_mono hlt.le
        linarith [show q < F_le x from hx]
      let xq := sInf S
      have hF_lt_le_q : F_lt xq ≤ q := by
        have huniv : {ω | R ω < xq} = ⋃ n : ℕ, {ω | R ω ≤ xq - 1 / ((n : ℝ) + 1)} := by
          ext ω; simp only [Set.mem_setOf_eq, Set.mem_iUnion]
          constructor
          · intro hlt
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
            exact ⟨n, show R ω ≤ xq - 1 / ((n : ℝ) + 1) by linarith⟩
          · rintro ⟨n, hn⟩
            have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            linarith
        have hmono : Monotone (fun n : ℕ => {ω | R ω ≤ xq - 1 / ((n : ℝ) + 1)}) := by
          intro a b hab ω hω
          simp only [Set.mem_setOf_eq] at hω ⊢
          have hle : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := by gcongr
          linarith
        have htend : Filter.Tendsto (fun n : ℕ => μ {ω | R ω ≤ xq - 1 / ((n : ℝ) + 1)})
            Filter.atTop (nhds (μ {ω | R ω < xq})) := by
          rw [huniv]
          exact tendsto_measure_iUnion_atTop hmono
        have htend_real : Filter.Tendsto (fun n : ℕ => F_le (xq - 1 / ((n : ℝ) + 1)))
            Filter.atTop (nhds (F_lt xq)) := by
          simpa [F_lt, F_le, measureReal_def] using
            (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp htend
        refine le_of_tendsto htend_real (Filter.Eventually.of_forall fun n => ?_)
        have hlt : xq - 1 / ((n : ℝ) + 1) < xq := sub_lt_self xq (by positivity)
        have hnot : xq - 1 / ((n : ℝ) + 1) ∉ S := fun hmem =>
          absurd (csInf_le hSbdd hmem) (not_le_of_gt hlt)
        exact not_lt.mp hnot
      have hq_le_F_le : q ≤ F_le xq := by
        have hinter : {ω | R ω ≤ xq} = ⋂ n : ℕ, {ω | R ω ≤ xq + 1 / ((n : ℝ) + 1)} := by
          ext ω; simp only [Set.mem_setOf_eq, Set.mem_iInter]
          constructor
          · intro hle n
            exact le_add_of_le_of_nonneg hle (by positivity)
          · intro hall
            by_contra hlt
            rw [not_le] at hlt
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
            have hle : R ω ≤ xq + 1 / ((n : ℝ) + 1) := hall n
            linarith
        have hanti : Antitone (fun n : ℕ => {ω | R ω ≤ xq + 1 / ((n : ℝ) + 1)}) := by
          intro a b hab ω hω
          simp only [Set.mem_setOf_eq] at hω ⊢
          have hle : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := by gcongr
          linarith
        have htend : Filter.Tendsto (fun n : ℕ => μ {ω | R ω ≤ xq + 1 / ((n : ℝ) + 1)})
            Filter.atTop (nhds (μ {ω | R ω ≤ xq})) := by
          rw [hinter]
          exact tendsto_measure_iInter_atTop (fun n => (hR measurableSet_Iic).nullMeasurableSet)
            hanti ⟨0, measure_ne_top μ _⟩
        have htend_real : Filter.Tendsto (fun n : ℕ => F_le (xq + 1 / ((n : ℝ) + 1)))
            Filter.atTop (nhds (F_le xq)) := by
          simpa [F_le, measureReal_def] using
            (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp htend
        refine ge_of_tendsto htend_real (Filter.Eventually.of_forall fun n => ?_)
        obtain ⟨z, hzS, hzx⟩ := exists_lt_of_csInf_lt hSne (lt_add_of_pos_right xq (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
        exact le_trans (le_of_lt hzS) (hF_le_mono hzx.le)
      -- Now evaluate `μ.real (U ⁻¹' Set.Iic q)` via partition `{R < xq} ∪ {R = xq} ∪ {xq < R}`
      have h_real : μ.real (U ⁻¹' Set.Iic q) = q := by
        let Δ := F_le xq - F_lt xq
        have hΔ_eq : μ.real {ω | R ω = xq} = Δ := by
          have hsub : {ω | R ω ≤ xq} = {ω | R ω < xq} ∪ {ω | R ω = xq} := by
            ext ω; simp [le_iff_lt_or_eq]
          have hdisj : Disjoint {ω | R ω < xq} {ω | R ω = xq} := by
            rw [Set.disjoint_left]; intro ω h1 h2; exact ne_of_lt h1 h2
          have hadd := measureReal_union hdisj (hR (measurableSet_singleton xq))
            (measure_ne_top μ _) (measure_ne_top μ _)
          rw [← hsub] at hadd
          change F_le xq = F_lt xq + μ.real {ω | R ω = xq} at hadd
          linarith
        have hlt_ae : ({ω | R ω < xq} ∩ {ω | U ω ≤ q} : Set Ω) =ᵐ[μ] {ω | R ω < xq} := by
          filter_upwards [hξ_ae_Ioo] with ω hξω
          change (R ω < xq ∧ U ω ≤ q) = (R ω < xq)
          apply propext
          constructor
          · exact fun h => h.1
          · intro hRlt
            have hnot : R ω ∉ S := fun hmem =>
              absurd (csInf_le hSbdd hmem) (not_le_of_gt hRlt)
            have hFle_le : F_le (R ω) ≤ q := not_lt.mp hnot
            have h1 := hF_lt_le (R ω)
            refine ⟨hRlt, ?_⟩
            dsimp [U]
            nlinarith [hξω.1, hξω.2]
        have hgt_ae : ({ω | xq < R ω} ∩ {ω | U ω ≤ q} : Set Ω) =ᵐ[μ] (∅ : Set Ω) := by
          filter_upwards [hξ_ae_Ioo] with ω hξω
          change (xq < R ω ∧ U ω ≤ q) = False
          apply propext
          simp only [iff_false, not_and, not_le]
          intro hRgt
          obtain ⟨z, hzS, hzlt⟩ := exists_lt_of_csInf_lt hSne hRgt
          have hlt_F : F_le z ≤ F_lt (R ω) :=
            measureReal_mono (fun ω' (hω' : R ω' ≤ z) => lt_of_le_of_lt hω' hzlt)
          have h1 := hF_lt_le (R ω)
          have hU_ge : F_lt (R ω) ≤ U ω := by dsimp [U]; nlinarith [hξω.1, hξω.2]
          linarith [show q < F_le z from hzS]
        have heq_real : μ.real ({ω | R ω = xq} ∩ {ω | U ω ≤ q}) = q - F_lt xq := by
          by_cases hΔ0 : Δ = 0
          · have h_null_eq : μ {ω | R ω = xq} = 0 :=
              (measureReal_eq_zero_iff (measure_ne_top μ _)).mp (by rw [hΔ_eq, hΔ0])
            have h_null_inter : μ ({ω | R ω = xq} ∩ {ω | U ω ≤ q}) = 0 :=
              measure_mono_null Set.inter_subset_left h_null_eq
            have hq_eq : q = F_lt xq := by linarith
            rw [measureReal_def, h_null_inter, ENNReal.toReal_zero, hq_eq, sub_self]
          · have hΔpos : 0 < Δ := lt_of_le_of_ne (sub_nonneg.mpr (hF_lt_le xq)) (Ne.symm hΔ0)
            let c : ℝ := (q - F_lt xq) / Δ
            have hc0 : 0 ≤ c := div_nonneg (sub_nonneg.mpr hF_lt_le_q) hΔpos.le
            have hc1 : c ≤ 1 := (div_le_one hΔpos).mpr (by linarith)
            have heq_ae : ({ω | R ω = xq} ∩ {ω | U ω ≤ q} : Set Ω) =ᵐ[μ]
                ({ω | R ω = xq} ∩ {ω | ξ ω ≤ c} : Set Ω) := by
              filter_upwards [hξ_ae_Ioo] with ω _
              change (R ω = xq ∧ U ω ≤ q) = (R ω = xq ∧ ξ ω ≤ c)
              apply propext
              constructor
              · rintro ⟨hRx, hUq⟩
                refine ⟨hRx, ?_⟩
                dsimp [U] at hUq
                rw [hRx] at hUq
                exact (le_div_iff₀ hΔpos).mpr (by linarith)
              · rintro ⟨hRx, hξc⟩
                refine ⟨hRx, ?_⟩
                dsimp [U]
                rw [hRx]
                have h1 : ξ ω * Δ ≤ c * Δ := mul_le_mul_of_nonneg_right hξc hΔpos.le
                have hcΔ : c * Δ = q - F_lt xq := div_mul_cancel₀ _ hΔ0
                linarith
            rw [measureReal_congr heq_ae]
            have h_ind_sets : μ ({ω | R ω = xq} ∩ {ω | ξ ω ≤ c}) = μ {ω | R ω = xq} * μ {ω | ξ ω ≤ c} :=
              h_indep.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton xq) measurableSet_Iic
            rw [measureReal_def, h_ind_sets, ENNReal.toReal_mul]
            change μ.real {ω | R ω = xq} * μ.real {ω | ξ ω ≤ c} = q - F_lt xq
            have hξ_c' : μ.real {ω | ξ ω ≤ c} = c := by
              have : {ω | ξ ω ≤ c} = ξ ⁻¹' Set.Iic c := rfl
              rw [measureReal_def, this, ← Measure.map_apply hξ measurableSet_Iic, hξ_law,
                uniformUnitMeasure_Iic hc0 hc1, ENNReal.toReal_ofReal hc0]
            rw [hΔ_eq, hξ_c']
            exact mul_div_cancel₀ _ hΔ0
        -- Combine the 3 disjoint parts
        have hpart : U ⁻¹' Set.Iic q =
            ({ω | R ω < xq} ∩ {ω | U ω ≤ q}) ∪
            ({ω | R ω = xq} ∩ {ω | U ω ≤ q}) ∪
            ({ω | xq < R ω} ∩ {ω | U ω ≤ q}) := by
          ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
          rcases lt_trichotomy (R ω) xq with h1 | h2 | h3
          · constructor
            · intro h; exact Or.inl (Or.inl ⟨h1, h⟩)
            · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
          · constructor
            · intro h; exact Or.inl (Or.inr ⟨h2, h⟩)
            · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
          · constructor
            · intro h; exact Or.inr ⟨h3, h⟩
            · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
        have hm1 : MeasurableSet ({ω | R ω < xq} ∩ {ω | U ω ≤ q}) :=
          (hR measurableSet_Iio).inter (hU_meas measurableSet_Iic)
        have hm2 : MeasurableSet ({ω | R ω = xq} ∩ {ω | U ω ≤ q}) :=
          (hR (measurableSet_singleton xq)).inter (hU_meas measurableSet_Iic)
        have hm3 : MeasurableSet ({ω | xq < R ω} ∩ {ω | U ω ≤ q}) :=
          (hR measurableSet_Ioi).inter (hU_meas measurableSet_Iic)
        have hd12 : Disjoint ({ω | R ω < xq} ∩ {ω | U ω ≤ q}) ({ω | R ω = xq} ∩ {ω | U ω ≤ q}) := by
          rw [Set.disjoint_left]; intro ω h1 h2; exact ne_of_lt h1.1 h2.1
        have hd123 : Disjoint (({ω | R ω < xq} ∩ {ω | U ω ≤ q}) ∪ ({ω | R ω = xq} ∩ {ω | U ω ≤ q}))
            ({ω | xq < R ω} ∩ {ω | U ω ≤ q}) := by
          rw [Set.disjoint_left]; rintro ω (h1 | h2) h3
          · exact lt_asymm (show R ω < xq from h1.1) (show xq < R ω from h3.1)
          · exact ne_of_lt (show xq < R ω from h3.1) (show R ω = xq from h2.1).symm
        rw [hpart, measureReal_union hd123 hm3 (measure_ne_top μ _) (measure_ne_top μ _),
            measureReal_union hd12 hm2 (measure_ne_top μ _) (measure_ne_top μ _),
            measureReal_congr hlt_ae, measureReal_congr hgt_ae, heq_real]
        simp only [measureReal_empty, add_zero]
        change F_lt xq + (q - F_lt xq) = q
        ring
      have h_eq_enn : μ (U ⁻¹' Set.Iic q) = ENNReal.ofReal q := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def, h_real]
      rw [h_eq_enn, uniformUnitMeasure_Iic hq_pos.le hq1.le]

/-! ### Control integral formulas -/

lemma meshN_eq : meshN = 20 := rfl

lemma meshN_pos : (0 : ℝ) < (meshN : ℝ) := by norm_num [meshN_eq]

lemma meshPoint_zero : meshPoint 0 = 0 := by simp [meshPoint]

lemma meshPoint_meshN : meshPoint meshN = 1 := by
  simp [meshPoint, meshN_eq]

lemma meshPoint_mono {j k : ℕ} (h : j ≤ k) : meshPoint j ≤ meshPoint k := by
  unfold meshPoint
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) meshN_pos.le

lemma meshPoint_lt {j k : ℕ} (h : j < k) : meshPoint j < meshPoint k := by
  unfold meshPoint
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr h) meshN_pos

private lemma mesh_cover_aux :
    ∀ (n : ℕ) (r : ℝ), 0 ≤ r → r ≤ meshPoint n →
      (n = 0 ∧ r = 0) ∨ ∃ k < n, r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)) := by
  intro n
  induction n with
  | zero =>
    intro r hr0 hrn
    rw [meshPoint_zero] at hrn
    exact Or.inl ⟨rfl, le_antisymm hrn hr0⟩
  | succ n ih =>
    intro r hr0 hrn
    by_cases hle : r ≤ meshPoint n
    · rcases ih r hr0 hle with ⟨rfl, rfl⟩ | ⟨k, hk, hmem⟩
      · exact Or.inr ⟨0, Nat.succ_pos 0, by
          simpa [meshPoint_zero] using (meshPoint_lt (Nat.zero_lt_succ 0)).le⟩
      · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, hmem⟩
    · refine Or.inr ⟨n, Nat.lt_succ_self n, ⟨(lt_of_not_ge hle).le, hrn⟩⟩

lemma mesh_cover {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k < meshN, r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)) := by
  have h := mesh_cover_aux meshN r hr.1 (by simpa [meshPoint_meshN] using hr.2)
  rcases h with ⟨h0, _⟩ | h
  · simp [meshN_eq] at h0
  · exact h

lemma deriv_eq_of_eq_affine_on_Icc {Z : ℝ → ℝ} {k : ℕ} {a b : ℝ}
    (haff : ∀ r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)), Z r = a * r + b)
    {r : ℝ} (hr : r ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1))) :
    deriv Z r = a := by
  have hEv : Z =ᶠ[nhds r] fun s => a * s + b := by
    refine Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr) ?_
    intro s hs
    exact haff s ⟨hs.1.le, hs.2.le⟩
  have hd : HasDerivAt (fun s => a * s + b) a r := by
    simpa using ((hasDerivAt_id r).const_mul a).add_const b
  exact (hd.congr_of_eventuallyEq hEv).deriv

lemma affine_slope_bounds_of_isControl {t x : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z)
    {k : ℕ} (hk : k < meshN) {a b : ℝ}
    (haff : ∀ r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)), Z r = a * r + b) :
    0 ≤ a ∧ a ≤ x + t := by
  have hlt : meshPoint k < meshPoint (k + 1) := meshPoint_lt (Nat.lt_succ_self k)
  let m : ℝ := (meshPoint k + meshPoint (k + 1)) / 2
  have hm : m ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1)) := by
    dsimp [m]
    exact ⟨by linarith, by linarith⟩
  have hdm : deriv Z m = a := deriv_eq_of_eq_affine_on_Icc haff hm
  simpa [hdm] using hZ.2.2.2.1 k hk m hm

lemma control_envelope {t x : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    t * r ≤ Z r ∧ Z r ≤ min t ((x + t) * r) := by
  refine ⟨hZ.2.2.2.2 r hr, le_min ?_ ?_⟩
  · have hmono_step : ∀ k < meshN, Z (meshPoint k) ≤ Z (meshPoint (k + 1)) := by
      intro k hk
      rcases hZ.1.2 k hk with ⟨a, b, haff⟩
      have ha := (affine_slope_bounds_of_isControl hZ hk haff).1
      rw [haff (meshPoint k) ⟨le_rfl, (meshPoint_lt (Nat.lt_succ_self k)).le⟩,
        haff (meshPoint (k + 1)) ⟨(meshPoint_lt (Nat.lt_succ_self k)).le, le_rfl⟩]
      nlinarith [meshPoint_lt (Nat.lt_succ_self k)]
    have hmono : ∀ j k : ℕ, j ≤ k → k ≤ meshN → Z (meshPoint j) ≤ Z (meshPoint k) := by
      intro j k hjk hk
      induction k with
      | zero =>
        obtain rfl : j = 0 := Nat.le_zero.mp hjk
        exact le_rfl
      | succ k ih =>
        rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
        · exact le_rfl
        · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hk)).trans (hmono_step k hk)
    rcases mesh_cover hr with ⟨k, hk, hmem⟩
    rcases hZ.1.2 k hk with ⟨a, b, haff⟩
    have ha := (affine_slope_bounds_of_isControl hZ hk haff).1
    have hZr : Z r ≤ Z (meshPoint (k + 1)) := by
      rw [haff r hmem,
        haff (meshPoint (k + 1)) ⟨(meshPoint_lt (Nat.lt_succ_self k)).le, le_rfl⟩]
      nlinarith [hmem.2]
    have hZtop : Z (meshPoint (k + 1)) ≤ t := by
      simpa [meshPoint_meshN, hZ.2.2.1] using hmono (k + 1) meshN hk le_rfl
    exact hZr.trans hZtop
  · have hnode : ∀ k : ℕ, k ≤ meshN → Z (meshPoint k) ≤ (x + t) * meshPoint k := by
      intro k hk
      induction k with
      | zero => simp [meshPoint_zero, hZ.2.1]
      | succ k ih =>
        have hklt : k < meshN := hk
        rcases hZ.1.2 k hklt with ⟨a, b, haff⟩
        have ha := (affine_slope_bounds_of_isControl hZ hklt haff).2
        have h1 := haff (meshPoint k) ⟨le_rfl, (meshPoint_lt (Nat.lt_succ_self k)).le⟩
        have h2 := haff (meshPoint (k + 1)) ⟨(meshPoint_lt (Nat.lt_succ_self k)).le, le_rfl⟩
        have ihk := ih (Nat.le_of_lt hklt)
        have hstep : meshPoint k ≤ meshPoint (k + 1) := (meshPoint_lt (Nat.lt_succ_self k)).le
        nlinarith
    rcases mesh_cover hr with ⟨k, hk, hmem⟩
    rcases hZ.1.2 k hk with ⟨a, b, haff⟩
    have ha := (affine_slope_bounds_of_isControl hZ hk haff).2
    have h1 := haff (meshPoint k) ⟨le_rfl, (meshPoint_lt (Nat.lt_succ_self k)).le⟩
    have h2 := haff r hmem
    have hnk := hnode k hk.le
    nlinarith [hmem.1]

lemma control_deriv_bounds_Ioo {t x : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z)
    {k : ℕ} (hk : k < meshN) {u : ℝ} (hu : u ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1))) :
    0 ≤ deriv Z u ∧ deriv Z u ≤ x + t :=
  hZ.2.2.2.1 k hk u hu

lemma control_integral_on_mesh_subinterval {t x : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z)
    {k : ℕ} (hk : k < meshN) {a b : ℝ}
    (ha : meshPoint k ≤ a) (hab : a ≤ b) (hb : b ≤ meshPoint (k + 1)) :
    IntervalIntegrable (deriv Z) volume a b ∧ ∫ u in a..b, deriv Z u = Z b - Z a := by
  rcases hZ.1.2 k hk with ⟨c, d, haff⟩
  have hae : (fun u => deriv Z u) =ᵐ[volume.restrict (Set.uIoc a b)] fun _ => c := by
    rw [Set.uIoc_of_le hab]
    have hsub : Set.Ioc a b \ Set.Ioo a b ⊆ {b} := by
      intro u hu
      simp only [Set.mem_diff, Set.mem_Ioc, Set.mem_Ioo, not_and, not_lt, Set.mem_singleton_iff] at hu
      exact le_antisymm hu.1.2 (hu.2 hu.1.1)
    have hnull : volume (Set.Ioc a b \ Set.Ioo a b) = 0 :=
      measure_mono_null hsub Real.volume_singleton
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    have h_ae_ne : ∀ᵐ u ∂volume, u ≠ b := ae_iff.mpr (by simpa using Real.volume_singleton)
    filter_upwards [h_ae_ne] with u hub huIoc
    have huIoo : u ∈ Set.Ioo a b := ⟨huIoc.1, lt_of_le_of_ne huIoc.2 hub⟩
    have huMesh : u ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1)) :=
      ⟨lt_of_le_of_lt ha huIoo.1, lt_of_lt_of_le huIoo.2 hb⟩
    exact deriv_eq_of_eq_affine_on_Icc haff huMesh
  have hint_const : IntervalIntegrable (fun _ : ℝ => c) volume a b := intervalIntegrable_const
  have hint : IntervalIntegrable (deriv Z) volume a b :=
    hint_const.congr_ae hae.symm
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae)]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have hZa : Z a = c * a + d := haff a ⟨ha, hab.trans hb⟩
  have hZb : Z b = c * b + d := haff b ⟨ha.trans hab, hb⟩
  rw [hZa, hZb]
  ring

lemma control_integral_eq_deriv {t x : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ u in (0 : ℝ)..r, deriv Z u = Z r := by
  let u : ℕ → ℝ := fun k => min r (meshPoint k)
  have hpiece : ∀ k < meshN,
      IntervalIntegrable (deriv Z) volume (u k) (u (k + 1)) ∧
        ∫ s in (u k)..(u (k + 1)), deriv Z s = Z (u (k + 1)) - Z (u k) := by
    intro k hk
    by_cases hrk : r ≤ meshPoint k
    · have hk1 : r ≤ meshPoint (k + 1) :=
        hrk.trans (meshPoint_mono (Nat.le_succ k))
      have hu1 : u k = r := min_eq_left hrk
      have hu2 : u (k + 1) = r := min_eq_left hk1
      rw [hu1, hu2]
      exact ⟨IntervalIntegrable.refl, by simp⟩
    · rw [not_le] at hrk
      have h1 : u k = meshPoint k := min_eq_right hrk.le
      have hle : u k ≤ u (k + 1) := by
        rw [h1]
        exact le_min hrk.le (meshPoint_mono (Nat.le_succ k))
      have hle2 : u (k + 1) ≤ meshPoint (k + 1) := min_le_right _ _
      rw [h1] at hle ⊢
      exact control_integral_on_mesh_subinterval hZ hk le_rfl hle hle2
  have hint_all : ∀ k < meshN, IntervalIntegrable (deriv Z) volume (u k) (u (k + 1)) :=
    fun k hk => (hpiece k hk).1
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint_all
  have hu0 : u 0 = 0 := by simp [u, meshPoint_zero, hr0]
  have huN : u meshN = r := by simp [u, meshPoint_meshN, hr1]
  rw [hu0, huN] at hsum
  rw [← hsum]
  have hcong : ∑ k ∈ Finset.range meshN, ∫ s in (u k)..(u (k + 1)), deriv Z s =
      ∑ k ∈ Finset.range meshN, (Z (u (k + 1)) - Z (u k)) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    exact (hpiece k hk).2
  rw [hcong, Finset.sum_range_sub (fun k => Z (u k)) meshN, huN, hu0, hZ.2.1, sub_zero]

lemma control_uniform_entry_integral {t x y : ℝ} {Z : ℝ → ℝ}
    (hZ : IsControl t x Z) (hy_pos : 0 < y) (hy_eq : y = x + t)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ uz : ℝ × ℝ, (if uz.1 ≤ r ∧ uz.2 < deriv Z uz.1 / y then (1 : ℝ) else 0)
      ∂(uniformUnitMeasure.prod uniformUnitMeasure) = Z r / y := by
  haveI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbability
  let f : ℝ × ℝ → ℝ := fun uz => if uz.1 ≤ r ∧ uz.2 < deriv Z uz.1 / y then (1 : ℝ) else 0
  have hf_meas : Measurable f := by
    have hs : MeasurableSet {uz : ℝ × ℝ | uz.1 ≤ r ∧ uz.2 < deriv Z uz.1 / y} :=
      (measurable_fst measurableSet_Iic).inter
        (measurableSet_lt measurable_snd (((measurable_deriv Z).comp measurable_fst).div_const y))
    exact Measurable.ite hs measurable_const measurable_const
  have hf_int : Integrable f (uniformUnitMeasure.prod uniformUnitMeasure) := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun uz => ?_)
    dsimp [f]; split_ifs <;> norm_num
  change ∫ uz : ℝ × ℝ, f uz ∂(uniformUnitMeasure.prod uniformUnitMeasure) = Z r / y
  rw [integral_prod f hf_int]
  have hinner : ∀ᵐ u ∂uniformUnitMeasure,
      (∫ z : ℝ, f (u, z) ∂uniformUnitMeasure) =
        if u ≤ r then deriv Z u / y else 0 := by
    let pts : Finset ℝ := (Finset.range (meshN + 1)).image meshPoint
    have hpts_null : uniformUnitMeasure (pts : Set ℝ) = 0 := by
      have hsub : (pts : Set ℝ) = ⋃ p ∈ pts, ({p} : Set ℝ) := by ext x; simp
      rw [hsub]
      exact (measure_biUnion_null_iff pts.countable_toSet).mpr
        (fun p _ => uniformUnitMeasure_singleton p)
    have h_ae_not_pts : ∀ᵐ u ∂uniformUnitMeasure, u ∉ (pts : Set ℝ) :=
      ae_iff.mpr (by simpa using hpts_null)
    filter_upwards [uniformUnitMeasure_ae_Ioo, h_ae_not_pts] with u huIoo hu_not
    by_cases hur : u ≤ r
    · simp only [hur, ↓reduceIte, f, true_and]
      rcases mesh_cover ⟨huIoo.1.le, huIoo.2.le⟩ with ⟨k, hk, hmem⟩
      have hne1 : u ≠ meshPoint k := fun heq => hu_not (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), heq.symm⟩))
      have hne2 : u ≠ meshPoint (k + 1) := fun heq => hu_not (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), heq.symm⟩))
      have hu_open : u ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1)) :=
        ⟨lt_of_le_of_ne hmem.1 hne1.symm, lt_of_le_of_ne hmem.2 hne2⟩
      have hbounds := control_deriv_bounds_Ioo hZ hk hu_open
      have hp0 : 0 ≤ deriv Z u / y := div_nonneg hbounds.1 hy_pos.le
      have hp1 : deriv Z u / y ≤ 1 := (div_le_one hy_pos).mpr (hy_eq ▸ hbounds.2)
      have heq_ind : (fun z : ℝ => if z < deriv Z u / y then (1 : ℝ) else 0) =
          (Set.Iio (deriv Z u / y)).indicator (fun _ => (1 : ℝ)) := by
        ext z; simp [Set.indicator]
      rw [heq_ind, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one,
        uniformUnitMeasure_real_Iio hp0 hp1]
    · simp [f, hur]
  rw [integral_congr_ae hinner]
  rw [uniformUnitMeasure_eq_restrict]
  have heq_set : (fun u : ℝ => if u ≤ r then deriv Z u / y else 0) =
      (Set.Iic r).indicator (fun u => deriv Z u / y) := by
    ext u; simp [Set.indicator]
  rw [heq_set, integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic]
  have hinter : Set.Iic r ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) r := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hr1⟩
  have hIcc_Ioc : (Set.Icc (0 : ℝ) r) =ᵐ[volume] Set.Ioc (0 : ℝ) r := by
    have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := ae_iff.mpr (by simpa using Real.volume_singleton)
    filter_upwards [hne] with u hu
    change (0 ≤ u ∧ u ≤ r) = (0 < u ∧ u ≤ r)
    exact propext ⟨fun h => ⟨lt_of_le_of_ne h.1 hu.symm, h.2⟩, fun h => ⟨h.1.le, h.2⟩⟩
  rw [hinter, setIntegral_congr_set hIcc_Ioc, ← intervalIntegral.integral_of_le hr0,
      intervalIntegral.integral_div, control_integral_eq_deriv hZ hr0 hr1]

end Proof_lem_4_2_Race2
end UL
