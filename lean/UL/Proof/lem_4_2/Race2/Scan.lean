import Mathlib
import UL.Def.alg_1
import UL.Stmt.lem_4_2
import UL.Stmt.clm_4_1
import UL.Proof.lem_4_2.Race2.Measure
import UL.Proof.lem_4_2.Race2.History
import UL.Proof.lem_4_2.Race2.ScanSetup

set_option autoImplicit false

namespace UL
namespace Proof_lem_4_2_Race2

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal ProbabilityTheory

private lemma indicator_eq_of_iff {α M : Type*} [Zero M] {s t : Set α} {f : α → M} {x : α}
    (h : x ∈ s ↔ x ∈ t) : s.indicator f x = t.indicator f x := by
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h.mp hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun ht => hx (h.mpr ht))]

noncomputable section Scan

attribute [local instance] SelectionState.instMeasurableSpace SelectionState.isProbabilityMeasure

variable {n : ℕ} (st : SelectionState n) (hinv : StateInvariant st)
  (a : Arrival n) (act : SelectionAction n) (π : PermanentOrder (Option (Fin n)))

/-! ### Backward survival induction -/

set_option maxHeartbeats 800000 in
include hinv in
lemma survival_condExp (hπ_pos : st.μ {ω | st.order ω = π} ≠ 0) :
    let μ_π := sliceMeasure st a act π
    ∀ d ≤ scanLen n,
      let m := scanLen n - d
      μ_π[(E_on st a act π m).indicator (fun _ => (1 : ℝ)) | G'_fil st a act π m] =ᵐ[μ_π]
        (fun _ => prefixMass act π m) ∧
      (∀ hm : m < scanLen n,
        μ_π[(E_on st a act π (m + 1)).indicator (fun _ => (1 : ℝ)) | F_fil st a act π ⟨m, hm⟩] =ᵐ[μ_π]
          (fun _ => prefixMass act π (m + 1)) ∧
        μ_π[(E_on st a act π m).indicator (fun _ => (1 : ℝ)) | F_fil st a act π ⟨m, hm⟩] =ᵐ[μ_π]
          {p | χ_on st a act π (scanVert π ⟨m, hm⟩) p = false}.indicator
            (fun _ => prefixMass act π (m + 1))) := by
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  letI := (alg1Step st a act).instMeasurableSpace
  haveI : IsProbabilityMeasure (sliceMeasure st a act π) :=
    sliceMeasure_isProbability st hinv a act π hπ_pos
  letI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbability
  intro μ_π d hd
  induction d with
  | zero =>
    dsimp only
    simp only [Nat.sub_zero]
    refine ⟨?_, fun hm => absurd hm (lt_irrefl _)⟩
    have hG_eq : G'_fil st a act π (scanLen n) = (alg1Step st a act).instMeasurableSpace := by
      simp [G'_fil]
    rw [E_on_scanLen, prefixMass_scanLen, hG_eq]
    have h1 : (Set.univ : Set (alg1Step st a act).Ω).indicator (fun _ => (1 : ℝ)) = fun _ => 1 := by
      ext p; simp
    rw [h1]
    exact Filter.EventuallyEq.of_eq (condExp_const le_rfl (1 : ℝ))
  | succ d ih =>
    intro m
    have hm_lt : m < scanLen n := by
      have : 0 < scanLen n := Fintype.card_pos
      omega
    have hm1_eq : scanLen n - d = m + 1 := by omega
    rcases ih (Nat.le_of_succ_le hd) with ⟨hIH_G, _⟩
    try dsimp only at hIH_G
    rw [hm1_eq] at hIH_G
    have hF_le_G1 : F_fil st a act π ⟨m, hm_lt⟩ ≤ G'_fil st a act π (m + 1) :=
      F_fil_le_G'_fil st hinv a act π ⟨m, hm_lt⟩
    have hG1_le : G'_fil st a act π (m + 1) ≤ (alg1Step st a act).instMeasurableSpace :=
      G'_fil_le st hinv a act π (m + 1)
    have hF_le : F_fil st a act π ⟨m, hm_lt⟩ ≤ (alg1Step st a act).instMeasurableSpace :=
      F_fil_le st hinv a act π ⟨m, hm_lt⟩
    have hG_le_F : G_fil st a act π ⟨m, hm_lt⟩ ≤ F_fil st a act π ⟨m, hm_lt⟩ :=
      le_sup_left.trans le_sup_left
    have hE1_int : Integrable ((E_on st a act π (m + 1)).indicator (fun _ => (1 : ℝ))) μ_π :=
      (integrable_const (1 : ℝ)).indicator (E_on_measurable st hinv a act π (m + 1))
    have hE0_int : Integrable ((E_on st a act π m).indicator (fun _ => (1 : ℝ))) μ_π :=
      (integrable_const (1 : ℝ)).indicator (E_on_measurable st hinv a act π m)
    -- Step A: `μ_π[(E_on (m + 1)).indicator 1 | F_fil ⟨m, hm_lt⟩] =ᵐ prefixMass (m + 1)`
    have hF_next : μ_π[(E_on st a act π (m + 1)).indicator (fun _ => (1 : ℝ)) | F_fil st a act π ⟨m, hm_lt⟩] =ᵐ[μ_π]
        fun _ => prefixMass act π (m + 1) := by
      have htw := (condExp_condExp_of_le hF_le_G1 hG1_le (μ := μ_π)
        (f := (E_on st a act π (m + 1)).indicator (fun _ => (1 : ℝ)))).symm
      refine htw.trans ?_
      refine (condExp_congr_ae hIH_G).trans ?_
      exact Filter.EventuallyEq.of_eq (condExp_const hF_le _)
    -- Step B: `μ_π[(E_on m).indicator 1 | F_fil ⟨m, hm_lt⟩] =ᵐ {χ_on = false}.indicator (prefixMass (m + 1))`
    let S_false : Set (alg1Step st a act).Ω := {p | χ_on st a act π (scanVert π ⟨m, hm_lt⟩) p = false}
    have hS_false_F : MeasurableSet[F_fil st a act π ⟨m, hm_lt⟩] S_false :=
      (χ_on_measurable_F st hinv a act π ⟨m, hm_lt⟩) (measurableSet_singleton false)
    have hE_eq_ind : (E_on st a act π m).indicator (fun _ => (1 : ℝ)) =
        S_false.indicator ((E_on st a act π (m + 1)).indicator (fun _ => (1 : ℝ))) := by
      rw [E_on_step st a act π m hm_lt, ← Set.indicator_indicator]
    have hF_curr : μ_π[(E_on st a act π m).indicator (fun _ => (1 : ℝ)) | F_fil st a act π ⟨m, hm_lt⟩] =ᵐ[μ_π]
        S_false.indicator (fun _ => prefixMass act π (m + 1)) := by
      rw [hE_eq_ind]
      refine (condExp_indicator hE1_int hS_false_F).trans ?_
      filter_upwards [hF_next] with p hp
      simp only [Set.indicator_apply]
      split_ifs <;> simp [hp]
    -- Step C: `μ_π[(E_on m).indicator 1 | G'_fil m] =ᵐ prefixMass m`
    have hG_eq : G'_fil st a act π m = G_fil st a act π ⟨m, hm_lt⟩ := by
      simp [G'_fil, hm_lt]
    have hG_curr : μ_π[(E_on st a act π m).indicator (fun _ => (1 : ℝ)) | G'_fil st a act π m] =ᵐ[μ_π]
        fun _ => prefixMass act π m := by
      rw [hG_eq]
      have htw := (condExp_condExp_of_le hG_le_F hF_le (μ := μ_π)
        (f := (E_on st a act π m).indicator (fun _ => (1 : ℝ)))).symm
      refine htw.trans ?_
      refine (condExp_congr_ae hF_curr).trans ?_
      let j := scanVert π ⟨m, hm_lt⟩
      by_cases hd0 : act.d j = 0
      · have hs_eq : prefixMass act π (m + 1) = prefixMass act π m := by
          rw [prefixMass_succ act π hm_lt]
          change prefixMass act π m + act.d j = prefixMass act π m
          rw [hd0, add_zero]
        have hS_univ : S_false = Set.univ := by
          ext p; simp only [S_false, Set.mem_setOf_eq, Set.mem_univ, iff_true]
          unfold χ_on
          have hd0' : act.d (scanVert π ⟨m, hm_lt⟩) = 0 := hd0
          simp [hd0']
        rw [hS_univ, hs_eq]
        have h_c : (Set.univ : Set (alg1Step st a act).Ω).indicator (fun _ => prefixMass act π m) =
            fun _ => prefixMass act π m := by ext p; simp
        rw [h_c]
        exact Filter.EventuallyEq.of_eq (condExp_const (G_fil_le st hinv a act π ⟨m, hm_lt⟩) _)
      · have hdj_pos : 0 < act.d j := lt_of_le_of_ne (act.d_mem_simplex.1 j) (Ne.symm hd0)
        have hs1_pos : 0 < prefixMass act π (m + 1) := by
          rw [prefixMass_succ act π hm_lt]
          linarith [prefixMass_nonneg act π m]
        have hy_eq : alg1PredMass act.d π j + act.d j = prefixMass act π (m + 1) := by
          rw [prefixMass_succ act π hm_lt, prefixMass_eq_alg1PredMass act π ⟨m, hm_lt⟩]
        have h_ind_eq : S_false.indicator (fun _ => prefixMass act π (m + 1)) =
            fun p => prefixMass act π (m + 1) * (1 - S_falseᶜ.indicator (fun _ => (1 : ℝ)) p) := by
          ext p; by_cases hp : p ∈ S_false <;> simp [hp]
        rw [h_ind_eq]
        have hS_compl_int : Integrable (S_falseᶜ.indicator (fun _ => (1 : ℝ))) μ_π :=
          (integrable_const (1 : ℝ)).indicator (hF_le _ hS_false_F.compl)
        have h_const_sub : Integrable (fun _ : (alg1Step st a act).Ω => (1 : ℝ)) μ_π :=
          integrable_const 1
        have h_smul := condExp_smul (prefixMass act π (m + 1))
          (fun p => 1 - S_falseᶜ.indicator (fun _ => (1 : ℝ)) p) (G_fil st a act π ⟨m, hm_lt⟩) (μ := μ_π)
        have h_sub := condExp_sub h_const_sub hS_compl_int (G_fil st a act π ⟨m, hm_lt⟩)
        have h_c1 := condExp_const (G_fil_le st hinv a act π ⟨m, hm_lt⟩) (1 : ℝ) (μ := μ_π)
        -- Evaluate `μ_π[S_falseᶜ.indicator 1 | G_fil ⟨m, hm_lt⟩]` via `Uζ_indep_and_law`
        let Uζ : (alg1Step st a act).Ω → ℝ × ℝ := fun p => (U_on st a act π j p, p.2.2 j)
        have hUζ := Uζ_indep_and_law st hinv a act π hπ_pos ⟨m, hm_lt⟩
        try dsimp only at hUζ
        let S_entry : Set (ℝ × ℝ) := {uz : ℝ × ℝ | uz.2 < deriv (act.Z j π) uz.1 / prefixMass act π (m + 1)}
        have hS_entry_meas : MeasurableSet S_entry :=
          measurableSet_lt measurable_snd (((measurable_deriv (act.Z j π)).comp measurable_fst).div_const _)
        have hS_compl_ae : S_falseᶜ.indicator (fun _ => (1 : ℝ)) =ᵐ[μ_π]
            (Uζ ⁻¹' S_entry).indicator (fun _ => (1 : ℝ)) := by
          filter_upwards [ae_sliceSet_mem_sliceMeasure st hinv a act π] with p hp
          have hsome : (recOn st a act π j p).isSome = true := by simp [recOn, show st.order p.1 = π from hp]
          have hmem_iff : p ∈ S_falseᶜ ↔ p ∈ Uζ ⁻¹' S_entry := by
            simp only [S_false, Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_preimage, S_entry, Uζ]
            change ¬ (χ_on st a act π j p = false) ↔
              p.2.2 j < deriv (act.Z j π) (U_on st a act π j p) / prefixMass act π (m + 1)
            unfold χ_on
            simp only [hsome, hdj_pos, ↓reduceIte, hy_eq]
            split_ifs with hlt <;> simp [hlt]
          exact indicator_eq_of_iff hmem_iff
        have h_ind_sm : StronglyMeasurable[MeasurableSpace.comap Uζ inferInstance]
            ((Uζ ⁻¹' S_entry).indicator (fun _ => (1 : ℝ))) :=
          stronglyMeasurable_const.indicator ⟨S_entry, hS_entry_meas, rfl⟩
        have h_ce_entry := condExp_indep_eq hUζ.1.comap_le
          (G_fil_le st hinv a act π ⟨m, hm_lt⟩) h_ind_sm hUζ.2.2 (μ := μ_π)
        have h_int_val : μ_π[(Uζ ⁻¹' S_entry).indicator (fun _ => (1 : ℝ))] =
            act.d j / prefixMass act π (m + 1) := by
          have h_map := integral_map hUζ.1.aemeasurable (aestronglyMeasurable_const.indicator hS_entry_meas)
            (μ := μ_π) (f := S_entry.indicator (fun _ => (1 : ℝ)))
          rw [hUζ.2.1] at h_map
          have heq_comp : (fun p => S_entry.indicator (fun _ => (1 : ℝ)) (Uζ p)) =
              (Uζ ⁻¹' S_entry).indicator (fun _ => (1 : ℝ)) := by
            ext p
            by_cases hp : Uζ p ∈ S_entry
            · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ Uζ ⁻¹' S_entry from hp)]
            · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show p ∉ Uζ ⁻¹' S_entry from hp)]
          rw [heq_comp] at h_map
          rw [← h_map]
          have h_ae_le1 : S_entry.indicator (fun _ => (1 : ℝ)) =ᵐ[uniformUnitMeasure.prod uniformUnitMeasure]
              fun uz : ℝ × ℝ => if uz.1 ≤ 1 ∧ uz.2 < deriv (act.Z j π) uz.1 / prefixMass act π (m + 1) then (1 : ℝ) else 0 := by
            have h1 : ∀ᵐ uz ∂(uniformUnitMeasure.prod uniformUnitMeasure), uz.1 ∈ Set.Icc (0 : ℝ) 1 := by
              rw [ae_iff]
              change (uniformUnitMeasure.prod uniformUnitMeasure) (Prod.fst ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ) = 0
              rw [← Measure.map_apply measurable_fst measurableSet_Icc.compl,
                  Measure.map_fst_prod, measure_univ, one_smul]
              exact ae_iff.mp uniformUnitMeasure_ae_Icc
            filter_upwards [h1] with uz huz
            simp only [Set.indicator_apply, Set.mem_setOf_eq, S_entry, huz.2, true_and]
          rw [integral_congr_ae h_ae_le1]
          have hZ_ctrl := act.isControl j π hdj_pos
          have hy_eq' : prefixMass act π (m + 1) = alg1PredMass act.d π j + act.d j := hy_eq.symm
          rw [control_uniform_entry_integral hZ_ctrl hs1_pos hy_eq' zero_le_one le_rfl, hZ_ctrl.2.2.1]
        have h_ce_false_compl : μ_π[S_falseᶜ.indicator (fun _ => (1 : ℝ)) | G_fil st a act π ⟨m, hm_lt⟩] =ᵐ[μ_π]
            fun _ => act.d j / prefixMass act π (m + 1) := by
          refine (condExp_congr_ae hS_compl_ae).trans (h_ce_entry.trans ?_)
          filter_upwards with _
          exact h_int_val
        refine h_smul.trans ?_
        filter_upwards [h_sub, h_ce_false_compl] with p h1 h3
        change prefixMass act π (m + 1) * (μ_π[(fun _ : (alg1Step st a act).Ω => (1 : ℝ)) - S_falseᶜ.indicator (fun _ => (1 : ℝ)) | G_fil st a act π ⟨m, hm_lt⟩] p) =
          prefixMass act π m
        rw [h1]
        dsimp only [Pi.sub_apply]
        rw [h_c1, h3, prefixMass_succ act π hm_lt]
        have hne : prefixMass act π m + act.d j ≠ 0 := by
          change prefixMass act π m + act.d (scanVert π ⟨m, hm_lt⟩) ≠ 0
          rw [← prefixMass_succ act π hm_lt]; exact hs1_pos.ne'
        change (prefixMass act π m + act.d j) * (1 - act.d j / (prefixMass act π m + act.d j)) =
          prefixMass act π m
        field_simp [hne]
        ring
    exact ⟨hG_curr, fun _ => ⟨hF_next, hF_curr⟩⟩

/-! ### Uncovered mass and entry conditional expectations -/

noncomputable def r_on (i : Option (Fin n)) (w : ℝ) (p : (alg1Step st a act).Ω) : ℝ :=
  match recOn st a act π i p with
  | none => 0
  | some h₀ => 1 - condProb st.μ (fun ω => st.record ω i) h₀ {ω' | w ≤ st.value ω' i}

lemma r_on_eq_on_slice (i : Option (Fin n)) (w : ℝ) {p : (alg1Step st a act).Ω}
    (hp : p ∈ sliceSet st a act π) :
    r_on st a act π i w p = st.condUncovered i w p.1 := by
  simp [r_on, recOn, show st.order p.1 = π from hp, SelectionState.condUncovered,
    SelectionState.condCoverage, UL.condUncovered, UL.condCoverage]

lemma r_on_measurable_recOn (i : Option (Fin n)) (w : ℝ) :
    @Measurable (alg1Step st a act).Ω ℝ (m_recOn st a act π i) inferInstance
      (r_on st a act π i w) := by
  letI : MeasurableSpace (Option (VertexRecord n)) := ⊤
  let g : Option (VertexRecord n) → ℝ := fun o => match o with
    | none => 0
    | some h₀ => 1 - condProb st.μ (fun ω => st.record ω i) h₀ {ω' | w ≤ st.value ω' i}
  have hg : @Measurable (Option (VertexRecord n)) ℝ ⊤ inferInstance g := measurable_from_top
  exact hg.comp (comap_measurable (recOn st a act π i))

lemma r_on_bounds (i : Option (Fin n)) (w : ℝ) (p : (alg1Step st a act).Ω) :
    0 ≤ r_on st a act π i w p ∧ r_on st a act π i w p ≤ 1 := by
  letI := st.instMeasurableSpace
  unfold r_on
  cases recOn st a act π i p with
  | none => norm_num
  | some h₀ =>
    have h0 : 0 ≤ condProb st.μ (fun ω => st.record ω i) h₀ {ω' | w ≤ st.value ω' i} :=
      ENNReal.toReal_nonneg
    have h1 : condProb st.μ (fun ω => st.record ω i) h₀ {ω' | w ≤ st.value ω' i} ≤ 1 := by
      unfold condProb
      by_cases h0' : st.μ {ω' | st.record ω' i = h₀} = 0
      · simp [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr h0']
      · haveI : IsProbabilityMeasure (ProbabilityTheory.cond st.μ {ω' | st.record ω' i = h₀}) :=
          ProbabilityTheory.cond_isProbabilityMeasure h0'
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    exact ⟨by linarith, by linarith⟩

include hinv in
lemma ae_condProb_eq_r_on (hπ_pos : st.μ {ω | st.order ω = π} ≠ 0)
    (i : Option (Fin n)) (w : ℝ) :
    let μ_π := sliceMeasure st a act π
    ∀ᵐ p ∂μ_π, condProb μ_π (fun p' => st.record p'.1 i) (st.record p.1 i)
      {p' | st.value p'.1 i < w} = r_on st a act π i w p := by
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  letI := (alg1Step st a act).instMeasurableSpace
  letI := (alg1Step st a act).isProbabilityMeasure
  haveI : IsProbabilityMeasure (sliceMeasure st a act π) :=
    sliceMeasure_isProbability st hinv a act π hπ_pos
  haveI : IsProbabilityMeasure (keyMeasure (Option (Fin n))) :=
    keyMeasure_isProbability (Option (Fin n))
  let μ_π := sliceMeasure st a act π
  have h_pos_ae : ∀ᵐ p ∂μ_π, 0 < st.μ {ω' | st.record ω' i = st.record p.1 i} := by
    have h1 : ∀ᵐ ω ∂st.μ, 0 < st.μ {ω' | st.record ω' i = st.record ω i} :=
      ae_measure_fiber_pos (hinv.meas_record i)
    have h2 : ∀ᵐ ω ∂(condStateMeasure st π), 0 < st.μ {ω' | st.record ω' i = st.record ω i} :=
      ae_iff.mpr (ProbabilityTheory.cond_absolutelyContinuous (ae_iff.mp h1))
    have hmp : Measure.QuasiMeasurePreserving (Prod.fst : (alg1Step st a act).Ω → st.Ω) μ_π (condStateMeasure st π) := by
      change Measure.QuasiMeasurePreserving Prod.fst (sliceMeasure st a act π) (condStateMeasure st π)
      rw [sliceMeasure_eq_prod st hinv a act π]
      exact Measure.quasiMeasurePreserving_fst
    exact hmp.ae h2
  filter_upwards [ae_sliceSet_mem_sliceMeasure st hinv a act π, h_pos_ae] with p hp hpos
  have hord : st.order p.1 = π := hp
  have hsub_st' : {p' : (alg1Step st a act).Ω | st.record p'.1 i = st.record p.1 i} ⊆ sliceSet st a act π := by
    intro p' hp'
    change st.record p'.1 i = st.record p.1 i at hp'
    change st.order p'.1 = π
    rw [← hinv.order_eq p'.1 i, hp', hinv.order_eq p.1 i, hord]
  have h_cond_st' : condProb μ_π (fun p' => st.record p'.1 i) (st.record p.1 i)
      {p' | st.value p'.1 i < w} =
      condProb (alg1Step st a act).μ (fun p' => st.record p'.1 i) (st.record p.1 i)
        {p' | st.value p'.1 i < w} :=
    condProb_cond_of_subset (fun r => (hinv.meas_record i).comp measurable_fst <| measurableSet_singleton r)
      (sliceSet_measurable st hinv a act π) hsub_st' _
  have h_prod_cond : condProb (alg1Step st a act).μ (fun p' => st.record p'.1 i) (st.record p.1 i)
      {p' | st.value p'.1 i < w} =
      condProb st.μ (fun ω' => st.record ω' i) (st.record p.1 i) {ω' | st.value ω' i < w} := by
    let μ₂ : Measure ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) :=
      (keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n)))
    haveI : IsProbabilityMeasure μ₂ := inferInstance
    have heq1 : {p' : (alg1Step st a act).Ω | st.record p'.1 i = st.record p.1 i} =
        {ω' : st.Ω | st.record ω' i = st.record p.1 i} ×ˢ Set.univ := by
      ext ⟨ω', x⟩; change st.record ω' i = st.record p.1 i ↔ st.record ω' i = st.record p.1 i ∧ True
      simp only [and_true]
    have heq2 : {p' : (alg1Step st a act).Ω | st.value p'.1 i < w} =
        {ω' : st.Ω | st.value ω' i < w} ×ˢ Set.univ := by
      ext ⟨ω', x⟩; change st.value ω' i < w ↔ st.value ω' i < w ∧ True
      simp only [and_true]
    have h_ne0 : (alg1Step st a act).μ {p' | st.record p'.1 i = st.record p.1 i} ≠ 0 := by
      rw [heq1]
      exact fun h0 => hpos.ne' ((prod_univ_apply st.μ μ₂ _).symm.trans h0)
    rw [condProb_eq_div_of_pos (H := fun p' : (alg1Step st a act).Ω => st.record p'.1 i)
          (fun r => (hinv.meas_record i).comp measurable_fst <| measurableSet_singleton r) h_ne0,
        condProb_eq_div_of_pos (H := fun ω' : st.Ω => st.record ω' i)
          (fun r => (hinv.meas_record i) (measurableSet_singleton r)) hpos.ne']
    have heq12 : {p' : (alg1Step st a act).Ω | st.record p'.1 i = st.record p.1 i} ∩
        {p' : (alg1Step st a act).Ω | st.value p'.1 i < w} =
        ({ω' : st.Ω | st.record ω' i = st.record p.1 i} ∩ {ω' : st.Ω | st.value ω' i < w}) ×ˢ Set.univ := by
      ext ⟨ω', x⟩
      change (st.record ω' i = st.record p.1 i ∧ st.value ω' i < w) ↔
        (st.record ω' i = st.record p.1 i ∧ st.value ω' i < w) ∧ True
      simp only [and_true]
    rw [heq12, heq1, measureReal_def, measureReal_def, measureReal_def, measureReal_def]
    exact congrArg₂ (· / ·)
      (congrArg ENNReal.toReal (prod_univ_apply st.μ μ₂ _))
      (congrArg ENNReal.toReal (prod_univ_apply st.μ μ₂ _))
  rw [h_cond_st', h_prod_cond]
  have hcompl : {ω' : st.Ω | st.value ω' i < w} = {ω' : st.Ω | w ≤ st.value ω' i}ᶜ := by
    ext ω'; simp [not_le]
  rw [hcompl, condProb_compl_eq_one_sub (fun r => (hinv.meas_record i) (measurableSet_singleton r))
      hpos.ne' (show MeasurableSet {ω' : st.Ω | w ≤ st.value ω' i} from (hinv.meas_value i) measurableSet_Ici)]
  simp [r_on, recOn, hord]

include hinv in
lemma condUncovered_condExp_G (hπ_pos : st.μ {ω | st.order ω = π} ≠ 0)
    (i : Option (Fin n)) (w : ℝ) :
    let μ_π := sliceMeasure st a act π
    μ_π[{p : (alg1Step st a act).Ω | st.value p.1 i < w}.indicator (fun _ => (1 : ℝ)) |
        G_fil st a act π (π.rank i)] =ᵐ[μ_π] r_on st a act π i w := by
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  letI := (alg1Step st a act).instMeasurableSpace
  haveI : IsProbabilityMeasure (sliceMeasure st a act π) :=
    sliceMeasure_isProbability st hinv a act π hπ_pos
  let μ_π := sliceMeasure st a act π
  let k_i := π.rank i
  have hvi : scanVert π k_i = i := scanVert_rank π i
  -- Use `condExp_sup_indep_eq`: `c_sub k_i` is independent of `m_left`
  haveI : IsProbabilityMeasure (condStateMeasure st π) :=
    ProbabilityTheory.cond_isProbabilityMeasure hπ_pos
  let m_fam : Option (Option (Fin n) ⊕ Option (Fin n)) → MeasurableSpace (alg1Step st a act).Ω
    | none => MeasurableSpace.comap Prod.fst st.instMeasurableSpace
    | some (Sum.inl k) => MeasurableSpace.comap (fun p => p.2.1 k) inferInstance
    | some (Sum.inr k) => MeasurableSpace.comap (fun p => p.2.2 k) inferInstance
  have hle_fam : ∀ x, m_fam x ≤ (alg1Step st a act).instMeasurableSpace := by
    rintro (_ | (k | k))
    · exact measurable_fst.comap_le
    · exact ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)).comap_le
    · exact ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)).comap_le
  have h_iIndep : iIndep m_fam μ_π := by
    have h0 := iIndep_prod_keyMeasure (Ω := st.Ω) (V := Option (Fin n)) (ν := condStateMeasure st π)
    try dsimp only at h0
    change iIndep m_fam (sliceMeasure st a act π)
    rw [sliceMeasure_eq_prod st hinv a act π, iIndep_iff]
    intro s f hf
    refine (iIndep_iff _ _).mp h0 s (fun x hx => ?_)
    have hfx := hf x hx
    rcases x with _ | (k | k) <;> exact hfx
  let S₁ : Set (Option (Option (Fin n) ⊕ Option (Fin n))) := {none}
  let S₂ : Set (Option (Option (Fin n) ⊕ Option (Fin n))) :=
    {x | ∃ r : Fin (scanLen n), (r : ℕ) < (k_i : ℕ) ∧
      (x = some (Sum.inl (scanVert π r)) ∨ x = some (Sum.inr (scanVert π r)))}
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]; rintro x hx1 ⟨r, _, h⟩; simp [S₁] at hx1; subst hx1
    rcases h with h | h <;> cases h
  have hind_left_c : Indep (c_sub st a act π k_i) (m_left st a act ⊔ m_recOn st a act π i) μ_π := by
    have hind := (indep_iSup_of_disjoint hle_fam h_iIndep hdisj).symm
    refine indep_mono hind ?_ (sup_le ?_ ((m_recOn_le_left st hinv a act π i).trans ?_))
    · refine iSup₂_le (fun r hr => sup_le ?_ ?_)
      · exact le_iSup₂ (f := fun x (_ : x ∈ S₂) => m_fam x) (some (Sum.inl (scanVert π r))) ⟨r, hr, Or.inl rfl⟩
      · exact le_iSup₂ (f := fun x (_ : x ∈ S₂) => m_fam x) (some (Sum.inr (scanVert π r))) ⟨r, hr, Or.inr rfl⟩
    · exact le_iSup₂ (f := fun x (_ : x ∈ S₁) => m_fam x) none (by simp [S₁])
    · exact le_iSup₂ (f := fun x (_ : x ∈ S₁) => m_fam x) none (by simp [S₁])
  have hind' : Indep (c_sub st a act π k_i) (m_left st a act ⊔ m_recOn st a act π i) μ_π := hind_left_c
  have hm_lt_set : MeasurableSet[m_left st a act] {p : (alg1Step st a act).Ω | st.value p.1 i < w} :=
    ⟨{ω | st.value ω i < w}, (hinv.meas_value i) measurableSet_Iio, rfl⟩
  have hf_sm : StronglyMeasurable[m_left st a act]
      ({p : (alg1Step st a act).Ω | st.value p.1 i < w}.indicator (fun _ => (1 : ℝ))) :=
    stronglyMeasurable_const.indicator hm_lt_set
  have hf_int : Integrable ({p : (alg1Step st a act).Ω | st.value p.1 i < w}.indicator (fun _ => (1 : ℝ))) μ_π :=
    (integrable_const (1 : ℝ)).indicator (m_left_le st a act _ hm_lt_set)
  have hsup_eq : G_fil st a act π k_i = m_recOn st a act π i ⊔ c_sub st a act π k_i := by
    unfold G_fil; rw [hvi]
  change μ_π[{p : (alg1Step st a act).Ω | st.value p.1 i < w}.indicator (fun _ => (1 : ℝ)) |
      G_fil st a act π k_i] =ᵐ[μ_π] r_on st a act π i w
  rw [hsup_eq]
  refine (condExp_sup_indep_eq (m_left_le st a act)
    ((m_recOn_le_left st hinv a act π i).trans (m_left_le st a act))
    (c_sub_le st a act π k_i) hind' hf_sm hf_int).trans ?_
  -- Relate `m_recOn i` to `comap (fun p => st.record p.1 i)`
  have hm_recOn_le : m_recOn st a act π i ≤
      MeasurableSpace.comap (fun p : (alg1Step st a act).Ω => st.record p.1 i) inferInstance := by
    let g : VertexRecord n → Option (VertexRecord n) := fun r => if r.order = π then some r else none
    have hcomp : recOn st a act π i = g ∘ (fun p : (alg1Step st a act).Ω => st.record p.1 i) := by
      funext p; simp [recOn, g, hinv.order_eq p.1 i]
    rw [m_recOn, hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  have hm_Hi_le : MeasurableSpace.comap (fun p : (alg1Step st a act).Ω => st.record p.1 i) inferInstance ≤
      (alg1Step st a act).instMeasurableSpace :=
    ((hinv.meas_record i).comp measurable_fst).comap_le
  have h_inter_mem : ∀ B,
      MeasurableSet[MeasurableSpace.comap (fun p : (alg1Step st a act).Ω => st.record p.1 i) inferInstance] B →
      MeasurableSet[m_recOn st a act π i] (B ∩ sliceSet st a act π) := by
    rintro B ⟨T, _, rfl⟩
    let T' : Set (Option (VertexRecord n)) := some '' T
    have heq : ((fun p : (alg1Step st a act).Ω => st.record p.1 i) ⁻¹' T) ∩ sliceSet st a act π =
        recOn st a act π i ⁻¹' T' := by
      ext p; simp only [Set.mem_inter_iff, Set.mem_preimage, sliceSet, recOn, T', Set.mem_image]
      by_cases hord : st.order p.1 = π <;> simp [hord]
    rw [heq]
    exact ⟨T', trivial, rfl⟩
  have h_null : μ_π (sliceSet st a act π)ᶜ = 0 := ae_iff.mp (ae_sliceSet_mem_sliceMeasure st hinv a act π)
  refine (condExp_eq_of_ae_subalgebra hm_recOn_le hm_Hi_le h_null h_inter_mem hf_int).symm.trans ?_
  have h_cp := condExp_comap_eq_condProb ((hinv.meas_record i).comp measurable_fst)
    (m_left_le st a act _ hm_lt_set) (μ := μ_π)
  refine h_cp.trans (ae_condProb_eq_r_on st hinv a act π hπ_pos i w)

set_option maxHeartbeats 1000000 in
include hinv in
lemma entry_uncovered_condExp_G (hπ_pos : st.μ {ω | st.order ω = π} ≠ 0)
    (i : Option (Fin n)) (w : ℝ) (hd : 0 < act.d i) :
    let μ_π := sliceMeasure st a act π
    let k_i := π.rank i
    let y := alg1PredMass act.d π i + act.d i
    μ_π[({p : (alg1Step st a act).Ω | st.value p.1 i < w} ∩
          {p : (alg1Step st a act).Ω | χ_on st a act π i p = true}).indicator (fun _ => (1 : ℝ)) |
        G_fil st a act π k_i] =ᵐ[μ_π]
      fun p => act.Z i π (r_on st a act π i w p) / y := by
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  letI := (alg1Step st a act).instMeasurableSpace
  haveI : IsProbabilityMeasure (sliceMeasure st a act π) :=
    sliceMeasure_isProbability st hinv a act π hπ_pos
  letI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbability
  letI : IsProbabilityMeasure (keyMeasure (Option (Fin n))) :=
    keyMeasure_isProbability (Option (Fin n))
  let μ_π := sliceMeasure st a act π
  let k_i := π.rank i
  have hvi : scanVert π k_i = i := scanVert_rank π i
  let y := alg1PredMass act.d π i + act.d i
  have hy_pos : 0 < y := by
    have hx : 0 ≤ alg1PredMass act.d π i := by
      rw [← hvi, ← prefixMass_eq_alg1PredMass act π k_i]
      exact prefixMass_nonneg act π k_i
    linarith
  have hZ_ctrl := act.isControl i π hd
  let E_target : Set (alg1Step st a act).Ω :=
    {p | st.value p.1 i < w} ∩ {p | χ_on st a act π i p = true}
  have hE_meas : MeasurableSet E_target :=
    ((hinv.meas_value i).comp measurable_fst <| measurableSet_Iio).inter
      ((χ_on_measurable st hinv a act π i) (measurableSet_singleton true))
  have hf_int : Integrable (E_target.indicator (fun _ => (1 : ℝ))) μ_π :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  let g : (alg1Step st a act).Ω → ℝ := fun p => act.Z i π (r_on st a act π i w p) / y
  have hg_meas : Measurable[G_fil st a act π k_i] g := by
    have hg_rec : Measurable[m_recOn st a act π i] g := by
      letI : MeasurableSpace (Option (VertexRecord n)) := ⊤
      let g_opt : Option (VertexRecord n) → ℝ := fun o =>
        match o with
        | none => act.Z i π 0 / y
        | some h₀ => act.Z i π (1 - condProb st.μ (fun ω => st.record ω i) h₀ {ω' | w ≤ st.value ω' i}) / y
      have heq : g = g_opt ∘ recOn st a act π i := by
        funext p; unfold g r_on g_opt; dsimp only [Function.comp_apply]; cases recOn st a act π i p <;> rfl
      rw [heq]
      exact measurable_from_top.comp (comap_measurable _)
    refine hg_rec.mono ?_ le_rfl
    rw [← hvi]; exact le_sup_left
  have hg_bdd : ∀ p, ‖g p‖ ≤ 1 := by
    intro p
    have hr := r_on_bounds st a act π i w p
    have h_env := control_envelope hZ_ctrl hr
    have hg0 : 0 ≤ g p := by
      dsimp [g]
      exact div_nonneg (le_trans (mul_nonneg hd.le hr.1) h_env.1) hy_pos.le
    have hg1 : g p ≤ 1 := by
      dsimp [g]
      rw [div_le_one hy_pos]
      have h1 : act.Z i π (r_on st a act π i w p) ≤ (alg1PredMass act.d π i + act.d i) * r_on st a act π i w p :=
        h_env.2.trans (min_le_right _ _)
      have h2 : (alg1PredMass act.d π i + act.d i) * r_on st a act π i w p ≤ y := by
        nlinarith [hy_pos, hr.2]
      exact h1.trans h2
    rw [Real.norm_of_nonneg hg0]
    exact hg1
  have hg_int : Integrable g μ_π :=
    Integrable.of_bound (hg_meas.mono (G_fil_le st hinv a act π k_i) le_rfl).aestronglyMeasurable 1
      (Filter.Eventually.of_forall hg_bdd)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (G_fil_le st hinv a act π k_i) hf_int
    (fun _ _ _ => hg_int.integrableOn) ?_ hg_meas.stronglyMeasurable.aestronglyMeasurable).symm
  intro B hB _
  -- Decompose `B` into countable disjoint union over `h : VertexRecord n` of `B ∩ {recOn i = some h}`
  have hB_ae : B =ᵐ[μ_π] ⋃ h : VertexRecord n, (B ∩ {p | recOn st a act π i p = some h}) := by
    filter_upwards [ae_sliceSet_mem_sliceMeasure st hinv a act π] with p hp
    change (p ∈ B) = (p ∈ ⋃ h : VertexRecord n, (B ∩ {p | recOn st a act π i p = some h}))
    apply propext
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    have hord : st.order p.1 = π := hp
    simp only [recOn, hord, ↓reduceIte, Option.some.injEq]
    constructor
    · intro hBp; exact ⟨st.record p.1 i, hBp, rfl⟩
    · rintro ⟨_, hBp, _⟩; exact hBp
  have h_atom_int : ∀ h : VertexRecord n,
      ∫ p in B ∩ {p | recOn st a act π i p = some h}, g p ∂μ_π =
        ∫ p in B ∩ {p | recOn st a act π i p = some h},
          E_target.indicator (fun _ => (1 : ℝ)) p ∂μ_π := by
    intro h
    let S_h : Set (alg1Step st a act).Ω := {p | recOn st a act π i p = some h}
    let B_h := B ∩ S_h
    by_cases hSh0 : μ_π S_h = 0
    · have hBh0 : μ_π B_h = 0 := measure_mono_null Set.inter_subset_right hSh0
      change ∫ p in B_h, g p ∂μ_π = ∫ p in B_h, E_target.indicator (fun _ => (1 : ℝ)) p ∂μ_π
      rw [setIntegral_measure_zero _ hBh0, setIntegral_measure_zero _ hBh0]
    · have hSh_ne : S_h.Nonempty := by
        by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem; simp [hem] at hSh0
      rcases hSh_ne with ⟨p₀, hp₀⟩
      have hp₀_ord : st.order p₀.1 = π := by
        by_contra hne; simp [S_h, recOn, hne] at hp₀
      have hp₀_rec : st.record p₀.1 i = h := by
        simpa [S_h, recOn, hp₀_ord] using hp₀
      have hh_ord : h.order = π := by rw [← hp₀_rec, hinv.order_eq p₀.1 i, hp₀_ord]
      have hSh_eq : S_h = {ω : st.Ω | st.record ω i = h} ×ˢ Set.univ := by
        ext ⟨ω, x⟩
        change (if st.order ω = π then some (st.record ω i) else none) = some h ↔
          st.record ω i = h ∧ True
        simp only [and_true]
        constructor
        · intro hp; by_cases hord : st.order ω = π <;> simp [hord] at hp; exact hp
        · intro hrec; have hord : st.order ω = π := by rw [← hinv.order_eq ω i, hrec, hh_ord]
          simp [hord, hrec]
      have hrec_h_sub : {ω : st.Ω | st.record ω i = h} ⊆ {ω : st.Ω | st.order ω = π} := by
        intro ω hω
        change st.record ω i = h at hω
        change st.order ω = π
        rw [← hinv.order_eq ω i, hω, hh_ord]
      have hrec_h_meas : MeasurableSet {ω : st.Ω | st.record ω i = h} :=
        (hinv.meas_record i) (measurableSet_singleton h)
      have hSh_meas : MeasurableSet S_h := by
        rw [hSh_eq]; exact hrec_h_meas.prod MeasurableSet.univ
      have hSh_G : MeasurableSet[G_fil st a act π k_i] S_h := by
        have : S_h = recOn st a act π i ⁻¹' {some h} := rfl
        rw [this]
        refine (le_sup_left (a := m_recOn st a act π (scanVert π k_i)) (b := c_sub st a act π k_i)) _ ?_
        rw [hvi]
        exact ⟨{some h}, trivial, rfl⟩
      have hBh_G : MeasurableSet[G_fil st a act π k_i] B_h := hB.inter hSh_G
      let ν_π := condStateMeasure st π
      haveI : IsProbabilityMeasure ν_π := ProbabilityTheory.cond_isProbabilityMeasure hπ_pos
      have hν_h_pos : ν_π {ω | st.record ω i = h} ≠ 0 := by
        intro h0; apply hSh0
        rw [show μ_π = sliceMeasure st a act π from rfl, sliceMeasure_eq_prod st hinv a act π, hSh_eq]
        exact (prod_univ_apply ν_π _ _).trans h0
      let ν_h : Measure st.Ω := ProbabilityTheory.cond ν_π {ω | st.record ω i = h}
      haveI : IsProbabilityMeasure ν_h := ProbabilityTheory.cond_isProbabilityMeasure hν_h_pos
      let μ_h : Measure (alg1Step st a act).Ω := ProbabilityTheory.cond μ_π S_h
      haveI : IsProbabilityMeasure μ_h := ProbabilityTheory.cond_isProbabilityMeasure hSh0
      have hμ_h_eq : μ_h = ν_h.prod ((keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n)))) := by
        change ProbabilityTheory.cond (sliceMeasure st a act π) S_h = _
        rw [sliceMeasure_eq_prod st hinv a act π, hSh_eq]
        exact prod_cond_left ν_π _ hrec_h_meas
      let R_i : (alg1Step st a act).Ω → ℝ := fun p => st.value p.1 i
      let ξ_i : (alg1Step st a act).Ω → ℝ := fun p => p.2.1 i
      have hR_meas : Measurable R_i := (hinv.meas_value i).comp measurable_fst
      have hξ_meas : Measurable ξ_i := (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
      have hξ_law : μ_h.map ξ_i = uniformUnitMeasure := by
        rw [hμ_h_eq]; exact prod_keyMeasure_map_fst_eval ν_h i
      have hξ_unit : ∀ᵐ p ∂μ_h, ξ_i p ∈ Set.Icc (0 : ℝ) 1 := by
        rw [ae_iff]
        change μ_h (ξ_i ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ) = 0
        rw [← Measure.map_apply hξ_meas measurableSet_Icc.compl, hξ_law]
        exact ae_iff.mp uniformUnitMeasure_ae_Icc
      have hξ_pos : μ_h {p | ξ_i p = 0} = 0 := by
        have : {p | ξ_i p = 0} = ξ_i ⁻¹' {0} := rfl
        rw [this, ← Measure.map_apply hξ_meas (measurableSet_singleton 0), hξ_law,
            uniformUnitMeasure_singleton]
      -- Compute `r_h`
      let r_h : ℝ := 1 - condProb st.μ (fun ω => st.record ω i) h {ω' | w ≤ st.value ω' i}
      have hr_h_bounds : 0 ≤ r_h ∧ r_h ≤ 1 := by
        have h1 : r_on st a act π i w p₀ = r_h := by
          simp [r_on, S_h, recOn, hp₀_ord, hp₀_rec, r_h]
        rw [← h1]; exact r_on_bounds st a act π i w p₀
      have hr_h_eq_Flt : μ_h.real {p | R_i p < w} = r_h := by
        have h1 : condProb st.μ (fun ω => st.record ω i) h {ω' | w ≤ st.value ω' i} =
            condProb ν_π (fun ω => st.record ω i) h {ω' | w ≤ st.value ω' i} :=
          (condProb_cond_of_subset (fun a => (hinv.meas_record i) (measurableSet_singleton a))
            (hinv.meas_order (measurableSet_singleton π)) hrec_h_sub _).symm
        have h2 : condProb ν_π (fun ω => st.record ω i) h {ω' | w ≤ st.value ω' i} =
            ν_h.real {ω' | w ≤ st.value ω' i} := by
          unfold condProb; rfl
        let E_ge : Set (alg1Step st a act).Ω := {p | w ≤ R_i p}
        have hE_ge_meas : MeasurableSet E_ge := hR_meas measurableSet_Ici
        have hE_ge_eq : E_ge = {ω' : st.Ω | w ≤ st.value ω' i} ×ˢ Set.univ := by
          ext ⟨ω', x⟩; change w ≤ st.value ω' i ↔ w ≤ st.value ω' i ∧ True
          simp only [and_true]
        have hcompl : {p | R_i p < w} = E_geᶜ := by
          ext q; simp [E_ge, not_le]
        have hE_ge_val : μ_h E_ge = ν_h {ω' | w ≤ st.value ω' i} := by
          rw [hμ_h_eq, hE_ge_eq]
          exact prod_univ_apply ν_h _ _
        rw [hcompl, measureReal_def, prob_compl_eq_one_sub hE_ge_meas,
            ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one, hE_ge_val]
        dsimp [r_h]; rw [h1, h2, measureReal_def]
      let F_lt : ℝ → ℝ := fun x => μ_h.real {p | R_i p < x}
      let F_le : ℝ → ℝ := fun x => μ_h.real {p | R_i p ≤ x}
      let U_h : (alg1Step st a act).Ω → ℝ :=
        fun p => F_lt (R_i p) + ξ_i p * (F_le (R_i p) - F_lt (R_i p))
      have hU_ae_Uh : U_on st a act π i =ᵐ[μ_h] U_h := by
        have h_mem : ∀ᵐ p ∂μ_h, p ∈ S_h := ProbabilityTheory.ae_cond_mem hSh_meas
        filter_upwards [h_mem] with p hp
        have hp_ord : st.order p.1 = π := by
          by_contra hne; simp [S_h, recOn, hne] at hp
        have hp_rec : st.record p.1 i = h := by
          simpa [S_h, recOn, hp_ord] using hp
        have h_cond_eq : ∀ E₀ : Set st.Ω, MeasurableSet E₀ →
            condProb st.μ (fun ω => st.record ω i) h E₀ = μ_h.real (E₀ ×ˢ Set.univ) := by
          intro E₀ hE₀
          have h1 : condProb st.μ (fun ω => st.record ω i) h E₀ =
              condProb ν_π (fun ω => st.record ω i) h E₀ :=
            (condProb_cond_of_subset (fun a => (hinv.meas_record i) (measurableSet_singleton a))
              (hinv.meas_order (measurableSet_singleton π)) hrec_h_sub E₀).symm
          rw [h1]; unfold condProb
          change (ν_h E₀).toReal = μ_h.real (E₀ ×ˢ Set.univ)
          rw [measureReal_def, hμ_h_eq]
          exact (congrArg ENNReal.toReal (prod_univ_apply ν_h _ E₀)).symm
        have hlt_eq : condProb st.μ (fun ω => st.record ω i) (st.record p.1 i)
            {ω' | st.value ω' i < st.value p.1 i} = F_lt (R_i p) := by
          rw [hp_rec, h_cond_eq {ω' | st.value ω' i < st.value p.1 i} ((hinv.meas_value i) measurableSet_Iio)]
          dsimp only [F_lt]
          congr 1; ext ⟨ω', x⟩
          change (st.value ω' i < st.value p.1 i ∧ True) ↔ st.value ω' i < st.value p.1 i
          simp only [and_true]
        have heq_eq : condProb st.μ (fun ω => st.record ω i) (st.record p.1 i)
            {ω' | st.value ω' i = st.value p.1 i} = F_le (R_i p) - F_lt (R_i p) := by
          rw [hp_rec, h_cond_eq {ω' | st.value ω' i = st.value p.1 i} ((hinv.meas_value i) (measurableSet_singleton _))]
          have heq_set : {ω' : st.Ω | st.value ω' i = st.value p.1 i} ×ˢ Set.univ =
              {q : (alg1Step st a act).Ω | R_i q = R_i p} := by
            ext ⟨ω', x⟩
            change (st.value ω' i = st.value p.1 i ∧ True) ↔ st.value ω' i = st.value p.1 i
            simp only [and_true]
          rw [heq_set]
          have hsub : {q : (alg1Step st a act).Ω | R_i q ≤ R_i p} =
              {q | R_i q < R_i p} ∪ {q | R_i q = R_i p} := by ext q; simp [le_iff_lt_or_eq]
          have hdisj : Disjoint {q : (alg1Step st a act).Ω | R_i q < R_i p} {q | R_i q = R_i p} := by
            rw [Set.disjoint_left]; intro q h1 h2; exact ne_of_lt h1 h2
          have hadd := measureReal_union hdisj (hR_meas (measurableSet_singleton _))
            (measure_ne_top μ_h _) (measure_ne_top μ_h _)
          rw [← hsub] at hadd
          change F_le (R_i p) = F_lt (R_i p) + μ_h.real {q | R_i q = R_i p} at hadd
          linarith
        unfold U_on SelectionState.condQuantile UL.condQuantile
        simp only [hp_ord, ↓reduceIte]
        rw [hlt_eq, heq_eq]
      have h_ev_ae_h := distributional_transform_event_ae hR_meas hξ_meas hξ_unit hξ_pos w
      try dsimp only at h_ev_ae_h
      have h_ev_ae : ({p | R_i p < w} : Set _) =ᵐ[μ_h] ({p | U_on st a act π i p ≤ r_h} : Set _) := by
        filter_upwards [h_ev_ae_h, hU_ae_Uh] with p hp1 hp2
        change (R_i p < w) = (U_h p ≤ μ_h.real {q | R_i q < w}) at hp1
        change (R_i p < w) = (U_on st a act π i p ≤ r_h)
        rw [hp1, hp2, hr_h_eq_Flt]
      -- Transfer `=ᵐ[μ_h]` to `=ᵐ[μ_π]` inside `S_h`:
      have h_inter_ae : (B_h ∩ E_target : Set _) =ᵐ[μ_π]
          (B_h ∩ ({p | U_on st a act π i p ≤ r_h ∧ p.2.2 i < deriv (act.Z i π) (U_on st a act π i p) / y}) : Set _) := by
        have h_null_diff : μ_π (S_h ∩ {p | ¬ (R_i p < w ↔ U_on st a act π i p ≤ r_h)}) = 0 := by
          have h0 : μ_h {p | ¬ (R_i p < w ↔ U_on st a act π i p ≤ r_h)} = 0 := by
            refine ae_iff.mp ?_
            filter_upwards [h_ev_ae] with p hp
            exact eq_iff_iff.mp hp
          unfold μ_h at h0
          rw [ProbabilityTheory.cond_apply hSh_meas] at h0
          rcases mul_eq_zero.mp h0 with hinv0 | hmeas0
          · exact absurd (ENNReal.inv_eq_zero.mp hinv0) (measure_ne_top μ_π _)
          · exact hmeas0
        have h_ae_Sh : ∀ᵐ p ∂μ_π, p ∈ S_h → (R_i p < w ↔ U_on st a act π i p ≤ r_h) := by
          rw [ae_iff]
          refine measure_mono_null ?_ h_null_diff
          intro p hp
          exact ⟨by by_contra h; exact hp (fun h' => absurd h' h), fun h => hp (fun _ => h)⟩
        filter_upwards [h_ae_Sh, ae_sliceSet_mem_sliceMeasure st hinv a act π] with p hpSh hpSlice
        change (p ∈ B_h ∩ E_target) =
          (p ∈ B_h ∩ {p | U_on st a act π i p ≤ r_h ∧ p.2.2 i < deriv (act.Z i π) (U_on st a act π i p) / y})
        apply propext
        simp only [Set.mem_inter_iff, E_target, Set.mem_setOf_eq]
        by_cases hpB : p ∈ B_h
        · have hpS : p ∈ S_h := hpB.2
          have hord : st.order p.1 = π := hpSlice
          have hsome : (recOn st a act π i p).isSome = true := by simp [recOn, hord]
          have hiff := hpSh hpS
          have hχ_iff : χ_on st a act π i p = true ↔
              p.2.2 i < deriv (act.Z i π) (U_on st a act π i p) / y := by
            unfold χ_on
            simp only [hsome, hd, ↓reduceIte]
            dsimp only [y]
            split_ifs with hlt <;> simp [hlt]
          change (p ∈ B_h ∧ R_i p < w ∧ χ_on st a act π i p = true) ↔
            (p ∈ B_h ∧ U_on st a act π i p ≤ r_h ∧ p.2.2 i < deriv (act.Z i π) (U_on st a act π i p) / y)
          rw [hiff, hχ_iff]
        · simp [hpB]
      -- Now evaluate LHS and RHS on `B_h`
      have hg_on_Bh : ∫ p in B_h, g p ∂μ_π = μ_π.real B_h * (act.Z i π r_h / y) := by
        have hcongr : ∫ p in B_h, g p ∂μ_π = ∫ _ in B_h, (act.Z i π r_h / y) ∂μ_π := by
          refine setIntegral_congr_fun (G_fil_le st hinv a act π k_i _ hBh_G) (fun p hp => ?_)
          have hp_rec : recOn st a act π i p = some h := hp.2
          simp [g, r_on, hp_rec, r_h]
        rw [hcongr, setIntegral_const, smul_eq_mul]
      have hRHS_on_Bh : ∫ p in B_h, E_target.indicator (fun _ => (1 : ℝ)) p ∂μ_π =
          μ_π.real B_h * (act.Z i π r_h / y) := by
        have hBh_m : MeasurableSet B_h := G_fil_le st hinv a act π k_i _ hBh_G
        rw [setIntegral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one,
            measureReal_congr h_inter_ae]
        let Uζ : (alg1Step st a act).Ω → ℝ × ℝ := fun p => (U_on st a act π i p, p.2.2 i)
        let S_r : Set (ℝ × ℝ) := {uz : ℝ × ℝ | uz.1 ≤ r_h ∧ uz.2 < deriv (act.Z i π) uz.1 / y}
        have hSr_meas : MeasurableSet S_r :=
          (measurable_fst measurableSet_Iic).inter
            (measurableSet_lt measurable_snd (((measurable_deriv (act.Z i π)).comp measurable_fst).div_const _))
        have hUζ := Uζ_indep_and_law st hinv a act π hπ_pos k_i
        try dsimp only at hUζ
        rw [hvi] at hUζ
        have h_eq_pre : {p : (alg1Step st a act).Ω |
            U_on st a act π i p ≤ r_h ∧ p.2.2 i < deriv (act.Z i π) (U_on st a act π i p) / y} =
            Uζ ⁻¹' S_r := rfl
        rw [h_eq_pre]
        have h_ind_mul : μ_π (B_h ∩ Uζ ⁻¹' S_r) = μ_π B_h * μ_π (Uζ ⁻¹' S_r) :=
          (Indep_iff _ _ _).mp hUζ.2.2.symm _ _ hBh_G ⟨S_r, hSr_meas, rfl⟩
        rw [measureReal_def, h_ind_mul, ENNReal.toReal_mul, ← measureReal_def]
        congr 1
        rw [← Measure.map_apply hUζ.1 hSr_meas, hUζ.2.1, ← measureReal_def]
        have heq_int : (uniformUnitMeasure.prod uniformUnitMeasure).real S_r =
            ∫ uz : ℝ × ℝ, (if uz.1 ≤ r_h ∧ uz.2 < deriv (act.Z i π) uz.1 / y then (1 : ℝ) else 0)
              ∂(uniformUnitMeasure.prod uniformUnitMeasure) := by
          have heq_fn : (fun uz : ℝ × ℝ => if uz.1 ≤ r_h ∧ uz.2 < deriv (act.Z i π) uz.1 / y then (1 : ℝ) else 0) =
              S_r.indicator (fun _ => (1 : ℝ)) := by
            ext uz; simp [S_r, Set.indicator]
          rw [heq_fn, integral_indicator hSr_meas, setIntegral_const, smul_eq_mul, mul_one]
        rw [heq_int]
        exact control_uniform_entry_integral hZ_ctrl hy_pos rfl hr_h_bounds.1 hr_h_bounds.2
      rw [hg_on_Bh, hRHS_on_Bh]
  -- Sum `h_atom_int` over countable `VertexRecord n`
  have hdisj : Pairwise (fun h₁ h₂ : VertexRecord n =>
      Disjoint (B ∩ {p | recOn st a act π i p = some h₁}) (B ∩ {p | recOn st a act π i p = some h₂})) := by
    intro h₁ h₂ hab
    rw [Set.disjoint_left]
    intro p ha hb
    exact hab (Option.some.inj (ha.2.symm.trans hb.2))
  have hm_atom : ∀ h : VertexRecord n, MeasurableSet (B ∩ {p | recOn st a act π i p = some h}) :=
    fun h => (G_fil_le st hinv a act π k_i _ hB).inter
      ((recOn_measurable st hinv a act π i) (t := {some h}) trivial)
  rw [setIntegral_congr_set hB_ae (f := g),
      setIntegral_congr_set hB_ae (f := E_target.indicator (fun _ => (1 : ℝ))),
      integral_iUnion hm_atom hdisj hg_int.integrableOn,
      integral_iUnion hm_atom hdisj hf_int.integrableOn]
  exact tsum_congr h_atom_int

/-! ### Main slice lemmas for `0 < t` and `t = 0` -/

set_option maxHeartbeats 2000000 in
include hinv in
lemma slice_lem_4_2_pos (hπ_pos : st.μ {ω | st.order ω = π} ≠ 0)
    (i : Option (Fin n)) (w : ℝ) (_hw : 0 < w) (ht : 0 < act.d i) :
    let st' := alg1Step st a act
    let t : ℝ := act.d i
    let σ : ℝ := if w ≤ vertexWeight a i then 1 else 0
    let H_i : st'.Ω → VertexRecord n := fun p => st.record p.1 i
    let R_i : st'.Ω → ℝ := fun p => st.value p.1 i
    let R'_i : st'.Ω → ℝ := fun p => st'.value p i
    let x : st'.Ω → ℝ := fun p => alg1PredMass act.d (st.order p.1) i
    let y : st'.Ω → ℝ := fun p => x p + t
    let Z : st'.Ω → ℝ → ℝ := fun p => act.Z i (st.order p.1)
    let r : st'.Ω → ℝ := fun p => st.condUncovered i w p.1
    let v' : st'.Ω → ℝ := fun p => st'.condCoverage i w p
    let J : st'.Ω → Option (Option (Fin n)) := fun p => alg1Winner st act p.1 p.2.1 p.2.2
    let K_i : st'.Ω → Option (Option (Fin n)) :=
      fun p => alg1EarlierWinner (st.order p.1) (J p) i
    ∀ᵐ p ∂(sliceMeasure st a act π),
      condProb st'.μ H_i (H_i p) {p' | J p' = some i} = t ∧
      condProb st'.μ H_i (H_i p) {p' | J p' = some i ∧ R_i p' < w} = Z p (r p) ∧
      (∫ p', ((if w ≤ R'_i p' then (1 : ℝ) else 0) - (if w ≤ R_i p' then (1 : ℝ) else 0))
        ∂(ProbabilityTheory.cond st'.μ {p' | H_i p' = H_i p})) = σ * Z p (r p) ∧
      condProb st'.μ H_i (H_i p) {p' | K_i p' ≠ none} = x p ∧
      condProb st'.μ H_i (H_i p) {p' | K_i p' = none} = 1 - x p ∧
      (0 < x p → K_i p ≠ none →
        v' p = 1 - (y p * r p - Z p (r p)) / x p) ∧
      (K_i p = none →
        v' p = 1 - ((1 - y p) * r p + (1 - σ) * Z p (r p)) / (1 - x p)) := by
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  let st' := alg1Step st a act
  letI := st'.instMeasurableSpace
  letI := st'.isProbabilityMeasure
  haveI : IsProbabilityMeasure (sliceMeasure st a act π) :=
    sliceMeasure_isProbability st hinv a act π hπ_pos
  haveI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbability
  let μ_π := sliceMeasure st a act π
  let k_i := π.rank i
  have hvi : scanVert π k_i = i := scanVert_rank π i
  let x₀ := prefixMass act π k_i
  let y₀ := prefixMass act π ((k_i : ℕ) + 1)
  have hx₀_eq : x₀ = alg1PredMass act.d π i := by
    dsimp [x₀]; rw [prefixMass_eq_alg1PredMass, hvi]
  have hy₀_eq : y₀ = x₀ + act.d i := by
    dsimp [y₀, x₀]; rw [prefixMass_succ act π k_i.isLt, show scanVert π ⟨(k_i : ℕ), k_i.isLt⟩ = i from hvi]
  have hy₀_pos : 0 < y₀ := by
    rw [hy₀_eq]; linarith [prefixMass_nonneg act π k_i]
  have h1mx_pos : 0 < 1 - x₀ := by
    have hle1 : y₀ ≤ 1 := prefixMass_le_one act π ((k_i : ℕ) + 1)
    linarith
  -- Survival conditional expectations
  have hsurv := survival_condExp st hinv a act π hπ_pos
  have hsurv_0 := (hsurv (scanLen n) le_rfl).1
  try dsimp only at hsurv_0
  have hsurv_0_sub : (scanLen n - scanLen n) = 0 := Nat.sub_self _
  rw [hsurv_0_sub, prefixMass_zero] at hsurv_0
  have hE0_null : μ_π (E_on st a act π 0) = 0 := by
    have hG0 : G'_fil st a act π 0 ≤ st'.instMeasurableSpace := G'_fil_le st hinv a act π 0
    have h_int_0 := integral_condExp (μ := μ_π) hG0 (f := (E_on st a act π 0).indicator (fun _ => (1 : ℝ)))
    rw [integral_congr_ae hsurv_0, integral_zero,
        integral_indicator (E_on_measurable st hinv a act π 0), setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def] at h_int_0
    have hne_top : μ_π (E_on st a act π 0) ≠ ⊤ := measure_ne_top μ_π _
    exact (ENNReal.toReal_eq_zero_iff _).mp h_int_0.symm |>.resolve_right hne_top
  have hsurv_ki := hsurv (scanLen n - k_i) (Nat.sub_le _ _)
  try dsimp only at hsurv_ki
  have hki_sub : scanLen n - (scanLen n - k_i) = (k_i : ℕ) :=
    Nat.sub_sub_self k_i.isLt.le
  rw [hki_sub] at hsurv_ki
  have hsurv_ki_G : μ_π[(E_on st a act π k_i).indicator (fun _ => (1 : ℝ)) | G_fil st a act π k_i] =ᵐ[μ_π]
      fun _ => x₀ := by
    have hki_lt : (k_i : ℕ) < scanLen n := k_i.isLt
    simpa [G'_fil, hki_lt, x₀] using hsurv_ki.1
  have hsurv_ki1_F : μ_π[(E_on st a act π ((k_i : ℕ) + 1)).indicator (fun _ => (1 : ℝ)) | F_fil st a act π k_i] =ᵐ[μ_π]
      fun _ => y₀ := (hsurv_ki.2 k_i.isLt).1
  -- Bridge from `m_recOn i` to `m_Hi := comap (fun p => st.record p.1 i)`
  let σ : ℝ := if w ≤ vertexWeight a i then 1 else 0
  let H_i : st'.Ω → VertexRecord n := fun p => st.record p.1 i
  let R_i : st'.Ω → ℝ := fun p => st.value p.1 i
  let R'_i : st'.Ω → ℝ := fun p => st'.value p i
  let J : st'.Ω → Option (Option (Fin n)) := fun p => alg1Winner st act p.1 p.2.1 p.2.2
  let K_i : st'.Ω → Option (Option (Fin n)) := fun p => alg1EarlierWinner (st.order p.1) (J p) i
  have hHi_meas : Measurable H_i := (hinv.meas_record i).comp measurable_fst
  have hm_recOn_le_Hi : m_recOn st a act π i ≤ MeasurableSpace.comap H_i inferInstance := by
    let g : VertexRecord n → Option (VertexRecord n) := fun r => if r.order = π then some r else none
    have hcomp : recOn st a act π i = g ∘ H_i := by funext p; simp [recOn, g, H_i, hinv.order_eq p.1 i]
    rw [m_recOn, hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  have hm_Hi_le : MeasurableSpace.comap H_i inferInstance ≤ st'.instMeasurableSpace := hHi_meas.comap_le
  have h_inter_Hi : ∀ B, MeasurableSet[MeasurableSpace.comap H_i inferInstance] B →
      MeasurableSet[m_recOn st a act π i] (B ∩ sliceSet st a act π) := by
    rintro B ⟨T, _, rfl⟩
    let T' : Set (Option (VertexRecord n)) := some '' T
    have heq : (H_i ⁻¹' T) ∩ sliceSet st a act π = recOn st a act π i ⁻¹' T' := by
      ext p
      change (st.record p.1 i ∈ T ∧ st.order p.1 = π) ↔
        ∃ r ∈ T, some r = (if st.order p.1 = π then some (st.record p.1 i) else none)
      by_cases hord : st.order p.1 = π <;> simp [hord]
    rw [heq]
    exact ⟨T', trivial, rfl⟩
  have h_null_slice : μ_π (sliceSet st a act π)ᶜ = 0 :=
    ae_iff.mp (ae_sliceSet_mem_sliceMeasure st hinv a act π)
  have hm_recOn_le_G : m_recOn st a act π i ≤ G_fil st a act π k_i := by
    rw [← hvi]; exact le_sup_left
  have hm_recOn_le_F : m_recOn st a act π i ≤ F_fil st a act π k_i :=
    hm_recOn_le_G.trans (le_sup_left.trans le_sup_left)
  have hm_G_le_F : G_fil st a act π k_i ≤ F_fil st a act π k_i := le_sup_left.trans le_sup_left
  letI : MeasurableSpace (Option (Option (Fin n))) := ⊤
  haveI : MeasurableSingletonClass (Option (Option (Fin n))) := ⟨fun _ => trivial⟩
  have hJ_meas : Measurable J := measurable_alg1Winner st hinv act
  have hKi_meas : Measurable K_i := by
    exact measurable_of_countable_discrete
      (fun π' => measurable_from_discrete (fun J' => alg1EarlierWinner π' J' i) measurable_id)
      (hinv.meas_order.comp measurable_fst) (hJ_meas : Measurable J)
  have hRi_meas : Measurable R_i := (hinv.meas_value i).comp measurable_fst
  have hR'i_meas : Measurable R'_i :=
    (stateInvariant_step hinv a act).meas_value i
  -- 1. Conjunct 1: `condProb μ_π H_i (H_i p) {p' | J p' = some i} = act.d i`
  let S_J : Set st'.Ω := {p' | J p' = some i}
  let S_J_on : Set st'.Ω := {p' | χ_on st a act π i p' = true} ∩ E_on st a act π ((k_i : ℕ) + 1)
  have hSJ_meas : MeasurableSet S_J := hJ_meas (measurableSet_singleton _)
  have hSJ_ae : S_J.indicator (fun _ => (1 : ℝ)) =ᵐ[μ_π] S_J_on.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [ae_sliceSet_mem_sliceMeasure st hinv a act π] with p hp
    have hmem : p ∈ S_J ↔ p ∈ S_J_on := by
      change alg1Winner st act p.1 p.2.1 p.2.2 = some i ↔
        χ_on st a act π i p = true ∧ p ∈ E_on st a act π ((k_i : ℕ) + 1)
      rw [← W_on_scanLen_eq_on_slice st a act π hp]
      exact W_on_eq_some_iff' st a act π
    exact indicator_eq_of_iff hmem
  have hSJ_ce_F : μ_π[S_J_on.indicator (fun _ => (1 : ℝ)) | F_fil st a act π k_i] =ᵐ[μ_π]
      {p' | χ_on st a act π i p' = true}.indicator (fun _ => y₀) := by
    have h_ind_eq : S_J_on.indicator (fun _ => (1 : ℝ)) =
        {p' | χ_on st a act π i p' = true}.indicator
          ((E_on st a act π ((k_i : ℕ) + 1)).indicator (fun _ => (1 : ℝ))) := by
      dsimp only [S_J_on]; rw [← Set.indicator_indicator]
    have hχ_F : MeasurableSet[F_fil st a act π k_i] {p' | χ_on st a act π i p' = true} := by
      rw [← hvi]
      exact (χ_on_measurable_F st hinv a act π k_i) (measurableSet_singleton true)
    have hE1_int : Integrable ((E_on st a act π ((k_i : ℕ) + 1)).indicator (fun _ => (1 : ℝ))) μ_π :=
      (integrable_const (1 : ℝ)).indicator (E_on_measurable st hinv a act π ((k_i : ℕ) + 1))
    rw [h_ind_eq]
    refine (condExp_indicator hE1_int hχ_F).trans ?_
    filter_upwards [hsurv_ki1_F] with p hp
    simp only [Set.indicator_apply]
    split_ifs <;> simp [hp]
  have hSJ_ce_G : μ_π[S_J.indicator (fun _ => (1 : ℝ)) | G_fil st a act π k_i] =ᵐ[μ_π]
      fun _ => act.d i := by
    have htw := (condExp_condExp_of_le hm_G_le_F (F_fil_le st hinv a act π k_i)
      (μ := μ_π) (f := S_J_on.indicator (fun _ => (1 : ℝ)))).symm
    refine (condExp_congr_ae hSJ_ae).trans (htw.trans ?_)
    refine (condExp_congr_ae hSJ_ce_F).trans ?_
    let Uζ : st'.Ω → ℝ × ℝ := fun p => (U_on st a act π i p, p.2.2 i)
    have hUζ := Uζ_indep_and_law st hinv a act π hπ_pos k_i
    try dsimp only at hUζ
    rw [hvi] at hUζ
    let S_entry : Set (ℝ × ℝ) := {uz : ℝ × ℝ | uz.2 < deriv (act.Z i π) uz.1 / y₀}
    have hS_entry_meas : MeasurableSet S_entry :=
      measurableSet_lt measurable_snd (((measurable_deriv (act.Z i π)).comp measurable_fst).div_const _)
    have h_ae_ind : {p' | χ_on st a act π i p' = true}.indicator (fun _ => y₀) =ᵐ[μ_π]
        (Uζ ⁻¹' S_entry).indicator (fun _ => y₀) := by
      filter_upwards [ae_sliceSet_mem_sliceMeasure st hinv a act π] with p hp
      have hsome : (recOn st a act π i p).isSome = true := by simp [recOn, show st.order p.1 = π from hp]
      have hmem : χ_on st a act π i p = true ↔ p ∈ Uζ ⁻¹' S_entry := by
        simp only [Set.mem_preimage, Set.mem_setOf_eq, S_entry, Uζ]
        unfold χ_on
        simp only [hsome, ht, ↓reduceIte, ← hx₀_eq, ← hy₀_eq]
        split_ifs with hlt <;> simp [hlt]
      exact indicator_eq_of_iff hmem
    have h_sm : StronglyMeasurable[MeasurableSpace.comap Uζ inferInstance]
        ((Uζ ⁻¹' S_entry).indicator (fun _ => y₀)) :=
      stronglyMeasurable_const.indicator ⟨S_entry, hS_entry_meas, rfl⟩
    have h_ind_ce := condExp_indep_eq hUζ.1.comap_le (G_fil_le st hinv a act π k_i) h_sm hUζ.2.2 (μ := μ_π)
    refine (condExp_congr_ae h_ae_ind).trans (h_ind_ce.trans ?_)
    have h_int_eq : μ_π[(Uζ ⁻¹' S_entry).indicator (fun _ => y₀)] = act.d i := by
      have heq_smul : (Uζ ⁻¹' S_entry).indicator (fun _ => y₀) =
          fun p => y₀ * (Uζ ⁻¹' S_entry).indicator (fun _ => (1 : ℝ)) p := by
        ext p; by_cases hp : p ∈ Uζ ⁻¹' S_entry <;> simp [hp]
      rw [heq_smul, integral_const_mul]
      have h_map := integral_map hUζ.1.aemeasurable (aestronglyMeasurable_const.indicator hS_entry_meas)
        (μ := μ_π) (f := S_entry.indicator (fun _ => (1 : ℝ)))
      rw [hUζ.2.1] at h_map
      have heq_comp : (fun p => S_entry.indicator (fun _ => (1 : ℝ)) (Uζ p)) =
          (Uζ ⁻¹' S_entry).indicator (fun _ => (1 : ℝ)) := by
        ext p
        by_cases hp : Uζ p ∈ S_entry
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ Uζ ⁻¹' S_entry from hp)]
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show p ∉ Uζ ⁻¹' S_entry from hp)]
      rw [heq_comp] at h_map
      rw [← h_map]
      have h_ae_le1 : S_entry.indicator (fun _ => (1 : ℝ)) =ᵐ[uniformUnitMeasure.prod uniformUnitMeasure]
          fun uz : ℝ × ℝ => if uz.1 ≤ 1 ∧ uz.2 < deriv (act.Z i π) uz.1 / y₀ then (1 : ℝ) else 0 := by
        have h1 : ∀ᵐ uz ∂(uniformUnitMeasure.prod uniformUnitMeasure), uz.1 ∈ Set.Icc (0 : ℝ) 1 := by
          rw [ae_iff]
          change (uniformUnitMeasure.prod uniformUnitMeasure) (Prod.fst ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ) = 0
          rw [← Measure.map_apply measurable_fst measurableSet_Icc.compl,
              Measure.map_fst_prod, measure_univ, one_smul]
          exact ae_iff.mp uniformUnitMeasure_ae_Icc
        filter_upwards [h1] with uz huz
        simp only [Set.indicator_apply, Set.mem_setOf_eq, S_entry, huz.2, true_and]
      rw [integral_congr_ae h_ae_le1]
      have hZ_ctrl := act.isControl i π ht
      have hy_eq' : y₀ = alg1PredMass act.d π i + act.d i := by rw [hy₀_eq, hx₀_eq]
      rw [control_uniform_entry_integral hZ_ctrl hy₀_pos hy_eq' zero_le_one le_rfl, hZ_ctrl.2.2.1]
      field_simp [hy₀_pos.ne']
    filter_upwards with _; exact h_int_eq
  have h1_ce : ∀ᵐ p ∂μ_π, condProb μ_π H_i (H_i p) S_J = act.d i := by
    have h_cp := condExp_comap_eq_condProb hHi_meas hSJ_meas (μ := μ_π)
    have h_ae_sub := condExp_eq_of_ae_subalgebra hm_recOn_le_Hi hm_Hi_le h_null_slice h_inter_Hi
      ((integrable_const (1 : ℝ)).indicator hSJ_meas)
    have h_tw := (condExp_condExp_of_le hm_recOn_le_G (G_fil_le st hinv a act π k_i)
      (μ := μ_π) (f := S_J.indicator (fun _ => (1 : ℝ)))).symm
    have h_recOn_ce : μ_π[S_J.indicator (fun _ => (1 : ℝ)) | m_recOn st a act π i] =ᵐ[μ_π]
        fun _ => act.d i :=
      h_tw.trans ((condExp_congr_ae hSJ_ce_G).trans (Filter.EventuallyEq.of_eq (condExp_const (hm_recOn_le_Hi.trans hm_Hi_le) _)))
    exact h_cp.symm.trans (h_ae_sub.trans h_recOn_ce)
  -- 2. Conjunct 2: `condProb μ_π H_i (H_i p) S_JR = act.Z i π (r_on p)`
  let S_JR : Set st'.Ω := {p' | J p' = some i ∧ R_i p' < w}
  let S_JR_on : Set st'.Ω :=
    ({p' | valOn st a act π i p' < w} ∩ {p' | χ_on st a act π i p' = true}) ∩
      E_on st a act π ((k_i : ℕ) + 1)
  have hSJR_meas : MeasurableSet S_JR := hSJ_meas.inter (hRi_meas measurableSet_Iio)
  have hSJR_ae : S_JR.indicator (fun _ => (1 : ℝ)) =ᵐ[μ_π] S_JR_on.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [ae_sliceSet_mem_sliceMeasure st hinv a act π] with p hp
    have hmem : p ∈ S_JR ↔ p ∈ S_JR_on := by
      change (alg1Winner st act p.1 p.2.1 p.2.2 = some i ∧ st.value p.1 i < w) ↔
        (valOn st a act π i p < w ∧ χ_on st a act π i p = true) ∧ p ∈ E_on st a act π ((k_i : ℕ) + 1)
      have hW := W_on_eq_some_iff' st a act π (i := i) (p := p)
      try dsimp only at hW
      rw [← W_on_scanLen_eq_on_slice st a act π hp, hW]
      simp [valOn, show st.order p.1 = π from hp, k_i]
      tauto
    exact indicator_eq_of_iff hmem
  have hSJR_ce_F : μ_π[S_JR_on.indicator (fun _ => (1 : ℝ)) | F_fil st a act π k_i] =ᵐ[μ_π]
      ({p' | valOn st a act π i p' < w} ∩ {p' | χ_on st a act π i p' = true}).indicator (fun _ => y₀) := by
    have h_ind_eq : S_JR_on.indicator (fun _ => (1 : ℝ)) =
        ({p' | valOn st a act π i p' < w} ∩ {p' | χ_on st a act π i p' = true}).indicator
          ((E_on st a act π ((k_i : ℕ) + 1)).indicator (fun _ => (1 : ℝ))) := by
      dsimp only [S_JR_on]; rw [← Set.indicator_indicator]
    have hval_F : MeasurableSet[F_fil st a act π k_i] {p' | valOn st a act π i p' < w} := by
      have hm : Measurable[F_fil st a act π k_i] (valOn st a act π i) := by
        rw [← hvi]; exact (comap_measurable _).mono (le_sup_right.trans le_sup_left) le_rfl
      exact hm measurableSet_Iio
    have hχ_F : MeasurableSet[F_fil st a act π k_i] {p' | χ_on st a act π i p' = true} := by
      rw [← hvi]
      exact (χ_on_measurable_F st hinv a act π k_i) (measurableSet_singleton true)
    have hE1_int : Integrable ((E_on st a act π ((k_i : ℕ) + 1)).indicator (fun _ => (1 : ℝ))) μ_π :=
      (integrable_const (1 : ℝ)).indicator (E_on_measurable st hinv a act π ((k_i : ℕ) + 1))
    rw [h_ind_eq]
    refine (condExp_indicator hE1_int (hval_F.inter hχ_F)).trans ?_
    filter_upwards [hsurv_ki1_F] with p hp
    simp only [Set.indicator_apply]
    split_ifs <;> simp [hp]
  have hSJR_ce_G : μ_π[S_JR.indicator (fun _ => (1 : ℝ)) | G_fil st a act π k_i] =ᵐ[μ_π]
      fun p => act.Z i π (r_on st a act π i w p) := by
    have htw := (condExp_condExp_of_le hm_G_le_F (F_fil_le st hinv a act π k_i)
      (μ := μ_π) (f := S_JR_on.indicator (fun _ => (1 : ℝ)))).symm
    refine (condExp_congr_ae hSJR_ae).trans (htw.trans ?_)
    refine (condExp_congr_ae hSJR_ce_F).trans ?_
    have h_ae_ind : ({p' | valOn st a act π i p' < w} ∩ {p' | χ_on st a act π i p' = true}).indicator (fun _ => y₀) =ᵐ[μ_π]
        fun p => y₀ * ({p' | R_i p' < w} ∩ {p' | χ_on st a act π i p' = true}).indicator (fun _ => (1 : ℝ)) p := by
      filter_upwards [ae_sliceSet_mem_sliceMeasure st hinv a act π] with p hp
      have hval : valOn st a act π i p = R_i p := by simp [valOn, R_i, show st.order p.1 = π from hp]
      simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_setOf_eq, hval]
      split_ifs <;> ring
    have h_ent := entry_uncovered_condExp_G st hinv a act π hπ_pos i w ht
    try dsimp only at h_ent
    refine (condExp_congr_ae h_ae_ind).trans ?_
    refine (condExp_smul y₀ _ (G_fil st a act π k_i) (μ := μ_π)).trans ?_
    filter_upwards [h_ent] with p hp
    change y₀ * (μ_π[({p' : st'.Ω | st.value p'.1 i < w} ∩ {p' | χ_on st a act π i p' = true}).indicator (fun _ => (1 : ℝ)) | G_fil st a act π (π.rank i)] p) = act.Z i π (r_on st a act π i w p)
    rw [hp, ← hx₀_eq, ← hy₀_eq]
    exact mul_div_cancel₀ _ hy₀_pos.ne'
  have h2_ce : ∀ᵐ p ∂μ_π, condProb μ_π H_i (H_i p) S_JR = act.Z i π (r_on st a act π i w p) := by
    have h_cp := condExp_comap_eq_condProb hHi_meas hSJR_meas (μ := μ_π)
    have h_ae_sub := condExp_eq_of_ae_subalgebra hm_recOn_le_Hi hm_Hi_le h_null_slice h_inter_Hi
      ((integrable_const (1 : ℝ)).indicator hSJR_meas)
    have h_tw := (condExp_condExp_of_le hm_recOn_le_G (G_fil_le st hinv a act π k_i)
      (μ := μ_π) (f := S_JR.indicator (fun _ => (1 : ℝ)))).symm
    have hg_meas : StronglyMeasurable[m_recOn st a act π i] (fun p => act.Z i π (r_on st a act π i w p)) := by
      letI : MeasurableSpace (Option (VertexRecord n)) := ⊤
      let g_opt : Option (VertexRecord n) → ℝ := fun o =>
        match o with
        | none => act.Z i π 0
        | some h₀ => act.Z i π (1 - condProb st.μ (fun ω => st.record ω i) h₀ {ω' | w ≤ st.value ω' i})
      have heq : (fun p => act.Z i π (r_on st a act π i w p)) = g_opt ∘ recOn st a act π i := by
        ext p; unfold r_on g_opt; dsimp only [Function.comp_apply]; cases recOn st a act π i p <;> rfl
      rw [heq]
      exact (measurable_from_top.comp (comap_measurable _)).stronglyMeasurable
    have h_recOn_ce : μ_π[S_JR.indicator (fun _ => (1 : ℝ)) | m_recOn st a act π i] =ᵐ[μ_π]
        fun p => act.Z i π (r_on st a act π i w p) := by
      refine h_tw.trans ((condExp_congr_ae hSJR_ce_G).trans ?_)
      exact Filter.EventuallyEq.of_eq <| condExp_of_stronglyMeasurable (hm_recOn_le_Hi.trans hm_Hi_le) hg_meas
        (Integrable.of_bound ((hg_meas.mono (hm_recOn_le_Hi.trans hm_Hi_le)).aestronglyMeasurable) 1
          (Filter.Eventually.of_forall fun p => by
            have hr := r_on_bounds st a act π i w p
            have henv := control_envelope (act.isControl i π ht) hr
            have h0 : 0 ≤ act.Z i π (r_on st a act π i w p) :=
              le_trans (mul_nonneg ht.le hr.1) henv.1
            have h1 : act.Z i π (r_on st a act π i w p) ≤ 1 := by
              have := henv.2.trans (min_le_left _ _)
              exact this.trans (by
                have := act.d_mem_simplex.2
                have hle : act.d i ≤ ∑ j : Option (Fin n), act.d j :=
                  Finset.single_le_sum (fun j _ => act.d_mem_simplex.1 j) (Finset.mem_univ i)
                linarith)
            rw [Real.norm_of_nonneg h0]; exact h1))
    exact h_cp.symm.trans (h_ae_sub.trans h_recOn_ce)
  -- 3 & 4. Conjuncts 4 & 5: `condProb μ_π H_i (H_i p) {K_i ≠ none} = x₀` and `{K_i = none} = 1 - x₀`
  let S_K : Set st'.Ω := {p' | K_i p' ≠ none}
  have hSK_meas : MeasurableSet S_K := (hKi_meas (measurableSet_singleton none)).compl
  have hSK_ae : S_K.indicator (fun _ => (1 : ℝ)) =ᵐ[μ_π]
      (E_on st a act π k_i).indicator (fun _ => (1 : ℝ)) := by
    have h_not_e0 : ∀ᵐ p ∂μ_π, p ∉ E_on st a act π 0 := ae_iff.mpr (by simpa using hE0_null)
    filter_upwards [ae_sliceSet_mem_sliceMeasure st hinv a act π, h_not_e0] with p hp hp0
    have hmem : p ∈ S_K ↔ p ∈ E_on st a act π k_i := by
      change alg1EarlierWinner (st.order p.1) (alg1Winner st act p.1 p.2.1 p.2.2) i ≠ none ↔
        p ∈ E_on st a act π k_i
      have hord : st.order p.1 = π := hp
      have hew := earlierWinner_ne_none_iff st a act π (i := i) (p := p)
      try dsimp only at hew
      rw [hord, ← W_on_scanLen_eq_on_slice st a act π hp, hew]
      exact ⟨fun h => h.1, fun h => ⟨h, hp0⟩⟩
    exact indicator_eq_of_iff hmem
  have h4_ce : ∀ᵐ p ∂μ_π, condProb μ_π H_i (H_i p) S_K = x₀ := by
    have h_cp := condExp_comap_eq_condProb hHi_meas hSK_meas (μ := μ_π)
    have h_ae_sub := condExp_eq_of_ae_subalgebra hm_recOn_le_Hi hm_Hi_le h_null_slice h_inter_Hi
      ((integrable_const (1 : ℝ)).indicator hSK_meas)
    have h_tw := (condExp_condExp_of_le hm_recOn_le_G (G_fil_le st hinv a act π k_i)
      (μ := μ_π) (f := S_K.indicator (fun _ => (1 : ℝ)))).symm
    have h_recOn_ce : μ_π[S_K.indicator (fun _ => (1 : ℝ)) | m_recOn st a act π i] =ᵐ[μ_π]
        fun _ => x₀ := by
      refine h_tw.trans ((condExp_congr_ae ((condExp_congr_ae hSK_ae).trans hsurv_ki_G)).trans ?_)
      exact Filter.EventuallyEq.of_eq (condExp_const (hm_recOn_le_Hi.trans hm_Hi_le) _)
    exact h_cp.symm.trans (h_ae_sub.trans h_recOn_ce)
  -- 5. Conjuncts 6 & 7: Two-branch posterior `v' p`
  let S_K_on := E_branch st a act π i
  let g₁ : st'.Ω → ℝ := fun p =>
    if 0 < x₀ then (y₀ * r_on st a act π i w p - act.Z i π (r_on st a act π i w p)) / x₀ else 0
  let g₀ : st'.Ω → ℝ := fun p =>
    ((1 - y₀) * r_on st a act π i w p + (1 - σ) * act.Z i π (r_on st a act π i w p)) / (1 - x₀)
  have hg₁_meas : StronglyMeasurable[m_HBi st a act π i] g₁ := by
    have hm : Measurable[m_HBi st a act π i] g₁ := by
      letI : MeasurableSpace (Option (VertexRecord n)) := ⊤
      have h_le : m_recOn st a act π i ≤ m_HBi st a act π i := by
        let f : Option (VertexRecord n) × Option (Option (Fin n) → Option Bool) → Option (VertexRecord n) := Prod.fst
        have hcomp : recOn st a act π i = f ∘ (fun p => (recOn st a act π i p, B_on st a act π i p)) := rfl
        rw [m_recOn, hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono le_top
      have hr : Measurable[m_HBi st a act π i] (r_on st a act π i w) :=
        (r_on_measurable_recOn st a act π i w).mono h_le le_rfl
      by_cases hx0 : 0 < x₀
      · simp only [g₁, hx0, ↓reduceIte]
        have hZ : Measurable[m_HBi st a act π i] (fun p => act.Z i π (r_on st a act π i w p)) := by
          let g_opt : Option (VertexRecord n) → ℝ := fun o =>
            match o with
            | none => act.Z i π 0
            | some h₀ => act.Z i π (1 - condProb st.μ (fun ω => st.record ω i) h₀ {ω' | w ≤ st.value ω' i})
          have heq : (fun p => act.Z i π (r_on st a act π i w p)) = g_opt ∘ recOn st a act π i := by
            funext p; unfold r_on g_opt; dsimp only [Function.comp_apply]; cases recOn st a act π i p <;> rfl
          rw [heq]
          exact (measurable_from_top.comp (comap_measurable _)).mono h_le le_rfl
        letI := m_HBi st a act π i
        exact ((measurable_const.mul hr).sub hZ).div_const x₀
      · simp only [g₁, hx0, ↓reduceIte]
        letI := m_HBi st a act π i
        exact measurable_const
    exact hm.stronglyMeasurable
  have hg₀_meas : StronglyMeasurable[m_HBi st a act π i] g₀ := by
    have hm : Measurable[m_HBi st a act π i] g₀ := by
      letI : MeasurableSpace (Option (VertexRecord n)) := ⊤
      have h_le : m_recOn st a act π i ≤ m_HBi st a act π i := by
        let f : Option (VertexRecord n) × Option (Option (Fin n) → Option Bool) → Option (VertexRecord n) := Prod.fst
        have hcomp : recOn st a act π i = f ∘ (fun p => (recOn st a act π i p, B_on st a act π i p)) := rfl
        rw [m_recOn, hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono le_top
      have hr : Measurable[m_HBi st a act π i] (r_on st a act π i w) :=
        (r_on_measurable_recOn st a act π i w).mono h_le le_rfl
      have hZ : Measurable[m_HBi st a act π i] (fun p => act.Z i π (r_on st a act π i w p)) := by
        let g_opt : Option (VertexRecord n) → ℝ := fun o =>
          match o with
          | none => act.Z i π 0
          | some h₀ => act.Z i π (1 - condProb st.μ (fun ω => st.record ω i) h₀ {ω' | w ≤ st.value ω' i})
        have heq : (fun p => act.Z i π (r_on st a act π i w p)) = g_opt ∘ recOn st a act π i := by
          funext p; unfold r_on g_opt; dsimp only [Function.comp_apply]; cases recOn st a act π i p <;> rfl
        rw [heq]
        exact (measurable_from_top.comp (comap_measurable _)).mono h_le le_rfl
      letI := m_HBi st a act π i
      exact (((measurable_const.mul hr).add (measurable_const.mul hZ)).div_const (1 - x₀))
    exact hm.stronglyMeasurable
  have hg₁_int : Integrable g₁ μ_π := by
    by_cases hx0 : 0 < x₀
    · refine Integrable.of_bound ((hg₁_meas.mono ((m_HBi_le_G st hinv a act π i).trans
        (G_fil_le st hinv a act π k_i))).aestronglyMeasurable) (2 / x₀)
        (Filter.Eventually.of_forall fun p => ?_)
      simp only [g₁, hx0, ↓reduceIte, Real.norm_eq_abs, abs_div, abs_of_pos hx0]
      refine div_le_div_of_nonneg_right ?_ hx0.le
      have hr := r_on_bounds st a act π i w p
      have henv := control_envelope (act.isControl i π ht) hr
      have hy1 : y₀ ≤ 1 := prefixMass_le_one act π ((k_i : ℕ) + 1)
      have hZ0 : 0 ≤ act.Z i π (r_on st a act π i w p) := le_trans (mul_nonneg ht.le hr.1) henv.1
      have hZ1 : act.Z i π (r_on st a act π i w p) ≤ 1 := by
        have := henv.2.trans (min_le_left _ _)
        have hle : act.d i ≤ ∑ j : Option (Fin n), act.d j :=
          Finset.single_le_sum (fun j _ => act.d_mem_simplex.1 j) (Finset.mem_univ i)
        linarith [act.d_mem_simplex.2]
      rw [abs_le]; constructor <;> nlinarith [hy₀_pos, hr.1, hr.2]
    · simp only [g₁, hx0, ↓reduceIte]; exact integrable_zero _ _ _
  have hg₀_int : Integrable g₀ μ_π := by
    refine Integrable.of_bound ((hg₀_meas.mono ((m_HBi_le_G st hinv a act π i).trans
      (G_fil_le st hinv a act π k_i))).aestronglyMeasurable) (2 / (1 - x₀))
      (Filter.Eventually.of_forall fun p => ?_)
    simp only [g₀, Real.norm_eq_abs, abs_div, abs_of_pos h1mx_pos]
    refine div_le_div_of_nonneg_right ?_ h1mx_pos.le
    have hr := r_on_bounds st a act π i w p
    have henv := control_envelope (act.isControl i π ht) hr
    have hy1 : y₀ ≤ 1 := prefixMass_le_one act π ((k_i : ℕ) + 1)
    have hZ0 : 0 ≤ act.Z i π (r_on st a act π i w p) := le_trans (mul_nonneg ht.le hr.1) henv.1
    have hZ1 : act.Z i π (r_on st a act π i w p) ≤ 1 := by
      have := henv.2.trans (min_le_left _ _)
      have hle : act.d i ≤ ∑ j : Option (Fin n), act.d j :=
        Finset.single_le_sum (fun j _ => act.d_mem_simplex.1 j) (Finset.mem_univ i)
      linarith [act.d_mem_simplex.2]
    have hσ0 : 0 ≤ σ := by dsimp [σ]; split_ifs <;> norm_num
    have hσ1 : σ ≤ 1 := by dsimp [σ]; split_ifs <;> norm_num
    rw [abs_le]; constructor <;> nlinarith [hy₀_pos, hr.1, hr.2]
  have hR'i_lt_meas : MeasurableSet {p' : st'.Ω | R'_i p' < w} := hR'i_meas measurableSet_Iio
  have hf_int : Integrable ({p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ))) μ_π :=
    (integrable_const (1 : ℝ)).indicator hR'i_lt_meas
  have hSKon_ae_SK : S_K_on =ᵐ[μ_π] S_K := by
    filter_upwards [ae_sliceSet_mem_sliceMeasure st hinv a act π] with p hp
    change (st.order p.1 = π ∧ alg1EarlierWinner π (W_on st a act π (scanLen n) p) i ≠ none) =
      (alg1EarlierWinner (st.order p.1) (alg1Winner st act p.1 p.2.1 p.2.2) i ≠ none)
    apply propext
    have hord : st.order p.1 = π := hp
    simp only [hord, true_and, ← W_on_scanLen_eq_on_slice st a act π hp]
  have h_branch_int_eq : ∀ B, MeasurableSet[G_fil st a act π k_i] B →
      ∫ p in B ∩ S_K_on, {p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ)) p ∂μ_π =
        ∫ p in B, (y₀ * r_on st a act π i w p - act.Z i π (r_on st a act π i w p)) ∂μ_π := by
    intro B hB
    have hB_m : MeasurableSet B := G_fil_le st hinv a act π k_i _ hB
    -- On `S_K`, `K_i ≠ none` so `J ≠ some i`, hence `R'_i = R_i`; and `S_K_on =ᵐ E_on k_i`
    have h_ae1 : (B ∩ S_K_on : Set _) =ᵐ[μ_π] (B ∩ E_on st a act π k_i : Set _) := by
      have h_not_e0 : ∀ᵐ p ∂μ_π, p ∉ E_on st a act π 0 := ae_iff.mpr (by simpa using hE0_null)
      filter_upwards [ae_sliceSet_mem_sliceMeasure st hinv a act π, h_not_e0] with p hp hp0
      change (p ∈ B ∩ S_K_on) = (p ∈ B ∩ E_on st a act π k_i)
      apply propext
      simp only [Set.mem_inter_iff, S_K_on, E_branch, Set.mem_setOf_eq]
      have hord : st.order p.1 = π := hp
      have hew := earlierWinner_ne_none_iff st a act π (i := i) (p := p)
      try dsimp only at hew
      simp only [hord, true_and, hew, Set.mem_diff]
      tauto
    have h_ae_R' : ({p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ))) =ᵐ[μ_π.restrict (B ∩ S_K_on)]
        ({p' : st'.Ω | valOn st a act π i p' < w}.indicator (fun _ => (1 : ℝ))) := by
      have h_mem : ∀ᵐ p ∂(μ_π.restrict (B ∩ S_K_on)), p ∈ B ∩ S_K_on :=
        ae_restrict_mem (hB_m.inter (E_branch_measurable st hinv a act π i))
      have h_slice : ∀ᵐ p ∂(μ_π.restrict (B ∩ S_K_on)), p ∈ sliceSet st a act π :=
        ae_restrict_of_ae (ae_sliceSet_mem_sliceMeasure st hinv a act π)
      filter_upwards [h_mem, h_slice] with p hpBS hpSlice
      have hord : st.order p.1 = π := hpSlice
      have hval : valOn st a act π i p = R_i p := by simp [valOn, R_i, hord]
      have hJ_ne : J p ≠ some i := by
        intro hJ_eq
        have hne : alg1EarlierWinner π (W_on st a act π (scanLen n) p) i ≠ none := hpBS.2.2
        rw [W_on_scanLen_eq_on_slice st a act π hpSlice] at hne
        change alg1EarlierWinner π (J p) i ≠ none at hne
        rw [hJ_eq] at hne
        simp [alg1EarlierWinner] at hne
      have hR'_eq' : R'_i p = R_i p := by
        change (if J p = some i then max (R_i p) (vertexWeight a i) else R_i p) = R_i p
        simp [hJ_ne]
      simp [Set.indicator_apply, hR'_eq', hval]
    rw [integral_congr_ae h_ae_R', setIntegral_congr_set h_ae1]
    have h_Eki_step : E_on st a act π k_i =
        {p | χ_on st a act π i p = false} ∩ E_on st a act π ((k_i : ℕ) + 1) := by
      simpa only [show scanVert π ⟨(k_i : ℕ), k_i.isLt⟩ = i from hvi] using
        E_on_step st a act π k_i k_i.isLt
    have h_set_eq : ∫ p in B ∩ E_on st a act π k_i,
        ({p' : st'.Ω | valOn st a act π i p' < w}).indicator (fun _ => (1 : ℝ)) p ∂μ_π =
        ∫ p in (B ∩ {p | valOn st a act π i p < w} ∩ {p | χ_on st a act π i p = false}),
          (E_on st a act π ((k_i : ℕ) + 1)).indicator (fun _ => (1 : ℝ)) p ∂μ_π := by
      have h_B_m2 : MeasurableSet (B ∩ E_on st a act π k_i) :=
        hB_m.inter (E_on_measurable st hinv a act π k_i)
      have hval_m : MeasurableSet {p' : st'.Ω | valOn st a act π i p' < w} :=
        (valOn_measurable st hinv a act π i) measurableSet_Iio
      have hχ_m : MeasurableSet {p' : st'.Ω | χ_on st a act π i p' = false} :=
        (χ_on_measurable st hinv a act π i) (measurableSet_singleton false)
      rw [setIntegral_indicator hval_m,
          setIntegral_indicator (E_on_measurable st hinv a act π ((k_i : ℕ) + 1)),
          setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      congr 1
      rw [h_Eki_step]
      ext p; simp only [Set.mem_inter_iff]; tauto
    rw [h_set_eq]
    have hval_F : MeasurableSet[F_fil st a act π k_i] {p' : st'.Ω | valOn st a act π i p' < w} := by
      have hm : Measurable[F_fil st a act π k_i] (valOn st a act π i) := by
        rw [← hvi]; exact (comap_measurable _).mono (le_sup_right.trans le_sup_left) le_rfl
      exact hm measurableSet_Iio
    have hχ_F : MeasurableSet[F_fil st a act π k_i] {p' : st'.Ω | χ_on st a act π i p' = false} := by
      rw [← hvi]; exact (χ_on_measurable_F st hinv a act π k_i) (measurableSet_singleton false)
    have hBF : MeasurableSet[F_fil st a act π k_i]
        (B ∩ {p | valOn st a act π i p < w} ∩ {p | χ_on st a act π i p = false}) :=
      ((hm_G_le_F _ hB).inter hval_F).inter hχ_F
    have hE1_int : Integrable ((E_on st a act π ((k_i : ℕ) + 1)).indicator (fun _ => (1 : ℝ))) μ_π :=
      (integrable_const (1 : ℝ)).indicator (E_on_measurable st hinv a act π ((k_i : ℕ) + 1))
    rw [← setIntegral_condExp (F_fil_le st hinv a act π k_i) hE1_int hBF]
    rw [setIntegral_congr_ae (F_fil_le st hinv a act π k_i _ hBF)
      (hsurv_ki1_F.mono fun p hp _ => hp)]
    rw [setIntegral_const, smul_eq_mul]
    -- Split `{χ_on i = false}` as `univ \ {χ_on i = true}`
    have h_compl_split : μ_π.real (B ∩ {p | valOn st a act π i p < w} ∩ {p | χ_on st a act π i p = false}) =
        μ_π.real (B ∩ {p | valOn st a act π i p < w}) -
        μ_π.real (B ∩ ({p | valOn st a act π i p < w} ∩ {p | χ_on st a act π i p = true})) := by
      have hval_m : MeasurableSet {p' : st'.Ω | valOn st a act π i p' < w} :=
        (valOn_measurable st hinv a act π i) measurableSet_Iio
      have hχt_m : MeasurableSet {p' : st'.Ω | χ_on st a act π i p' = true} :=
        (χ_on_measurable st hinv a act π i) (measurableSet_singleton true)
      have hχf_m : MeasurableSet {p' : st'.Ω | χ_on st a act π i p' = false} :=
        (χ_on_measurable st hinv a act π i) (measurableSet_singleton false)
      have h_union : B ∩ {p | valOn st a act π i p < w} =
          (B ∩ {p | valOn st a act π i p < w} ∩ {p | χ_on st a act π i p = false}) ∪
          (B ∩ ({p | valOn st a act π i p < w} ∩ {p | χ_on st a act π i p = true})) := by
        ext p; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq]
        cases χ_on st a act π i p <;> tauto
      have hdisj : Disjoint (B ∩ {p | valOn st a act π i p < w} ∩ {p | χ_on st a act π i p = false})
          (B ∩ ({p | valOn st a act π i p < w} ∩ {p | χ_on st a act π i p = true})) := by
        rw [Set.disjoint_left]; intro p h1 h2
        exact absurd (h1.2.symm.trans h2.2.2) Bool.false_ne_true
      have hadd := measureReal_union hdisj ((hB_m).inter (hval_m.inter hχt_m))
        (measure_ne_top μ_π _) (measure_ne_top μ_π _)
      rw [← h_union] at hadd
      linarith
    rw [h_compl_split]
    have h_int_R : μ_π.real (B ∩ {p | valOn st a act π i p < w}) =
        ∫ p in B, r_on st a act π i w p ∂μ_π := by
      have h_ae_v : (B ∩ {p | valOn st a act π i p < w} : Set _) =ᵐ[μ_π]
          (B ∩ {p | R_i p < w} : Set _) := by
        filter_upwards [ae_sliceSet_mem_sliceMeasure st hinv a act π] with p hp
        change (p ∈ B ∩ {p | valOn st a act π i p < w}) = (p ∈ B ∩ {p | R_i p < w})
        apply propext
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, valOn, R_i, show st.order p.1 = π from hp, ↓reduceIte]
      have hRi_lt_m : MeasurableSet {p : st'.Ω | R_i p < w} := hRi_meas measurableSet_Iio
      rw [measureReal_congr h_ae_v, ← mul_one (μ_π.real (B ∩ {p | R_i p < w})), ← smul_eq_mul,
          ← setIntegral_const, ← setIntegral_indicator hRi_lt_m,
          ← setIntegral_condExp (G_fil_le st hinv a act π k_i)
            ((integrable_const (1 : ℝ)).indicator hRi_lt_m) hB]
      exact setIntegral_congr_ae hB_m
        ((condUncovered_condExp_G st hinv a act π hπ_pos i w).mono fun p hp _ => hp)
    have h_int_JR : μ_π.real (B ∩ ({p | valOn st a act π i p < w} ∩ {p | χ_on st a act π i p = true})) =
        ∫ p in B, act.Z i π (r_on st a act π i w p) / y₀ ∂μ_π := by
      have h_ae_v : (B ∩ ({p | valOn st a act π i p < w} ∩ {p | χ_on st a act π i p = true}) : Set _) =ᵐ[μ_π]
          (B ∩ ({p | R_i p < w} ∩ {p | χ_on st a act π i p = true}) : Set _) := by
        filter_upwards [ae_sliceSet_mem_sliceMeasure st hinv a act π] with p hp
        change (p ∈ B ∩ ({p | valOn st a act π i p < w} ∩ {p | χ_on st a act π i p = true})) =
          (p ∈ B ∩ ({p | R_i p < w} ∩ {p | χ_on st a act π i p = true}))
        apply propext
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, valOn, R_i, show st.order p.1 = π from hp, ↓reduceIte]
      have hRχ_m : MeasurableSet ({p : st'.Ω | R_i p < w} ∩ {p | χ_on st a act π i p = true}) :=
        (hRi_meas measurableSet_Iio).inter ((χ_on_measurable st hinv a act π i) (measurableSet_singleton true))
      rw [measureReal_congr h_ae_v,
          ← mul_one (μ_π.real (B ∩ ({p | R_i p < w} ∩ {p | χ_on st a act π i p = true}))),
          ← smul_eq_mul, ← setIntegral_const, ← setIntegral_indicator hRχ_m,
          ← setIntegral_condExp (G_fil_le st hinv a act π k_i)
            ((integrable_const (1 : ℝ)).indicator hRχ_m) hB]
      have h_ent := entry_uncovered_condExp_G st hinv a act π hπ_pos i w ht
      try dsimp only at h_ent
      have hy' : alg1PredMass act.d π i + act.d i = y₀ := by rw [← hx₀_eq, ← hy₀_eq]
      rw [hy'] at h_ent
      exact setIntegral_congr_ae hB_m (h_ent.mono fun p hp _ => hp)
    rw [h_int_R, h_int_JR, mul_comm, mul_sub]
    have h_r_int : Integrable (r_on st a act π i w) μ_π :=
      Integrable.of_bound
        (((r_on_measurable_recOn st a act π i w).mono (hm_recOn_le_G.trans (G_fil_le st hinv a act π k_i)) le_rfl).aestronglyMeasurable)
        1 (Filter.Eventually.of_forall fun p => by
          have hr := r_on_bounds st a act π i w p
          rw [Real.norm_of_nonneg hr.1]; exact hr.2)
    have h_Zy_meas : Measurable (fun p => act.Z i π (r_on st a act π i w p) / y₀) := by
      letI : MeasurableSpace (Option (VertexRecord n)) := ⊤
      let g_opt : Option (VertexRecord n) → ℝ := fun o =>
        match o with
        | none => act.Z i π 0 / y₀
        | some h₀ => act.Z i π (1 - condProb st.μ (fun ω => st.record ω i) h₀ {ω' | w ≤ st.value ω' i}) / y₀
      have heq : (fun p => act.Z i π (r_on st a act π i w p) / y₀) = g_opt ∘ recOn st a act π i := by
        ext p; unfold r_on g_opt; dsimp only [Function.comp_apply]; cases recOn st a act π i p <;> rfl
      rw [heq]
      exact measurable_from_top.comp ((recOn_measurable st hinv a act π i))
    have h_Zy_int : Integrable (fun p => act.Z i π (r_on st a act π i w p) / y₀) μ_π := by
      refine Integrable.of_bound h_Zy_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => ?_)
      have hr := r_on_bounds st a act π i w p
      have henv := control_envelope (act.isControl i π ht) hr
      have h0 : 0 ≤ act.Z i π (r_on st a act π i w p) / y₀ :=
        div_nonneg (le_trans (mul_nonneg ht.le hr.1) henv.1) hy₀_pos.le
      have h1 : act.Z i π (r_on st a act π i w p) / y₀ ≤ 1 := by
        rw [div_le_one hy₀_pos]
        have hle := henv.2.trans (min_le_right _ _)
        have hy' : alg1PredMass act.d π i + act.d i = y₀ := by rw [← hx₀_eq, ← hy₀_eq]
        rw [hy'] at hle
        nlinarith [hy₀_pos, hr.2]
      rw [Real.norm_of_nonneg h0]; exact h1
    rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub (h_r_int.integrableOn.const_mul y₀) (h_Zy_int.integrableOn.const_mul y₀)]
    congr 1; ext p
    field_simp [hy₀_pos.ne']
  have hSK_on_ce_G : μ_π[S_K_on.indicator (fun _ => (1 : ℝ)) | G_fil st a act π k_i] =ᵐ[μ_π]
      fun _ => x₀ := by
    have h_ae_ind : S_K_on.indicator (fun _ => (1 : ℝ)) =ᵐ[μ_π]
        (E_on st a act π k_i).indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [hSKon_ae_SK, hSK_ae] with p h1 h2
      exact (indicator_eq_of_iff (eq_iff_iff.mp h1)).trans h2
    exact (condExp_congr_ae h_ae_ind).trans hsurv_ki_G
  have h_branch1 : ∀ B, MeasurableSet[m_HBi st a act π i] B →
      ∫ p in B ∩ S_K_on, g₁ p ∂μ_π =
        ∫ p in B ∩ S_K_on, {p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ)) p ∂μ_π := by
    intro B hB
    have hB_G : MeasurableSet[G_fil st a act π k_i] B := m_HBi_le_G st hinv a act π i _ hB
    have hB_m : MeasurableSet B := G_fil_le st hinv a act π k_i _ hB_G
    by_cases hx0 : 0 < x₀
    · rw [h_branch_int_eq B hB_G]
      have hg₁_G : StronglyMeasurable[G_fil st a act π k_i] g₁ :=
        hg₁_meas.mono (m_HBi_le_G st hinv a act π i)
      have hSK_m : MeasurableSet S_K_on := E_branch_measurable st hinv a act π i
      have hSK_eq : ∫ p in B ∩ S_K_on, g₁ p ∂μ_π =
          ∫ p in B, (fun p => g₁ p * S_K_on.indicator (fun _ => (1 : ℝ)) p) p ∂μ_π := by
        rw [← setIntegral_indicator hSK_m]
        congr 1; ext p; by_cases hpS : p ∈ S_K_on <;> simp [hpS]
      have hmul_int : Integrable (fun p => g₁ p * S_K_on.indicator (fun _ => (1 : ℝ)) p) μ_π := by
        have heq : (fun p => g₁ p * S_K_on.indicator (fun _ => (1 : ℝ)) p) = S_K_on.indicator g₁ := by
          ext p; by_cases hpS : p ∈ S_K_on <;> simp [hpS]
        rw [heq]; exact hg₁_int.indicator hSK_m
      have hS_ind_int : Integrable (S_K_on.indicator (fun _ => (1 : ℝ))) μ_π :=
        (integrable_const (1 : ℝ)).indicator hSK_m
      rw [hSK_eq, ← setIntegral_condExp (G_fil_le st hinv a act π k_i) hmul_int hB_G]
      have h_pull := condExp_mul_of_stronglyMeasurable_left hg₁_G hmul_int hS_ind_int (μ := μ_π)
      refine setIntegral_congr_ae hB_m ?_
      filter_upwards [h_pull, hSK_on_ce_G] with p hp1 hp2 _
      change μ_π[g₁ * S_K_on.indicator (fun _ => (1 : ℝ)) | G_fil st a act π k_i] p = _
      rw [hp1]
      dsimp only [Pi.mul_apply]
      rw [hp2]
      simp only [g₁, hx0, ↓reduceIte]
      exact div_mul_cancel₀ _ hx0.ne'
    · have hx0_le : x₀ ≤ 0 := not_lt.mp hx0
      have hx0_eq0 : x₀ = 0 := le_antisymm hx0_le (prefixMass_nonneg act π k_i)
      have hSK_null : μ_π S_K_on = 0 := by
        have h_ce_0 : μ_π[S_K_on.indicator (fun _ => (1 : ℝ)) | G_fil st a act π k_i] =ᵐ[μ_π]
            fun _ => (0 : ℝ) :=
          hSK_on_ce_G.trans (by filter_upwards with _; exact hx0_eq0)
        have h_int := integral_condExp (μ := μ_π) (G_fil_le st hinv a act π k_i)
          (f := S_K_on.indicator (fun _ => (1 : ℝ)))
        rw [integral_congr_ae h_ce_0, integral_zero,
            integral_indicator (show MeasurableSet S_K_on from E_branch_measurable st hinv a act π i),
            setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at h_int
        exact (ENNReal.toReal_eq_zero_iff _).mp h_int.symm |>.resolve_right (measure_ne_top μ_π _)
      have hBS_null : μ_π (B ∩ S_K_on) = 0 := measure_mono_null Set.inter_subset_right hSK_null
      rw [setIntegral_measure_zero _ hBS_null, setIntegral_measure_zero _ hBS_null]
  -- Pointwise identity for `R'_i < w` vs `R_i < w`:
  have h_ptwise_R' : ∀ p : st'.Ω,
      ({p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ)) p) =
        ({p' : st'.Ω | R_i p' < w}.indicator (fun _ => (1 : ℝ)) p) -
          σ * ({p' : st'.Ω | J p' = some i ∧ R_i p' < w}.indicator (fun _ => (1 : ℝ)) p) := by
    intro p
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
    by_cases hJ : J p = some i
    · have hR' : R'_i p = max (R_i p) (vertexWeight a i) := by
        change (if J p = some i then max (R_i p) (vertexWeight a i) else R_i p) = _
        simp [hJ]
      simp only [hR']
      by_cases hw_wt : w ≤ vertexWeight a i
      · have hσ : σ = 1 := if_pos hw_wt
        have hnot : ¬ (max (R_i p) (vertexWeight a i) < w) := not_lt.mpr (le_max_of_le_right hw_wt)
        simp only [hnot, ↓reduceIte, hJ, true_and, hσ, one_mul]
        split_ifs <;> norm_num
      · have hσ : σ = 0 := if_neg hw_wt
        have hw_lt : vertexWeight a i < w := lt_of_not_ge hw_wt
        have hiff : max (R_i p) (vertexWeight a i) < w ↔ R_i p < w := by
          rw [max_lt_iff]; exact and_iff_left hw_lt
        simp only [hiff, hσ, zero_mul, sub_zero]
    · have hR' : R'_i p = R_i p := by
        change (if J p = some i then max (R_i p) (vertexWeight a i) else R_i p) = _
        simp [hJ]
      simp [hR', hJ]
  have h_branch0 : ∀ B, MeasurableSet[m_HBi st a act π i] B →
      ∫ p in B ∩ S_K_onᶜ, g₀ p ∂μ_π =
        ∫ p in B ∩ S_K_onᶜ, {p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ)) p ∂μ_π := by
    intro B hB
    have hB_G : MeasurableSet[G_fil st a act π k_i] B := m_HBi_le_G st hinv a act π i _ hB
    have hB_m : MeasurableSet B := G_fil_le st hinv a act π k_i _ hB_G
    have hSK_m : MeasurableSet S_K_on := E_branch_measurable st hinv a act π i
    -- RHS: `∫ in B ∩ S_K_onᶜ, 1_{R'_i < w} = ∫ in B, 1_{R'_i < w} - ∫ in B ∩ S_K_on, 1_{R'_i < w}`
    have h_split_RHS : ∫ p in B, {p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ)) p ∂μ_π =
        ∫ p in B ∩ S_K_on, {p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ)) p ∂μ_π +
        ∫ p in B ∩ S_K_onᶜ, {p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ)) p ∂μ_π := by
      have hdisj : Disjoint (B ∩ S_K_on) (B ∩ S_K_onᶜ) := by
        rw [Set.disjoint_left]; intro p h1 h2; exact h2.2 h1.2
      have hunion : B = (B ∩ S_K_on) ∪ (B ∩ S_K_onᶜ) := by
        ext p; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
      conv_lhs => rw [hunion]
      exact setIntegral_union hdisj (hB_m.inter hSK_m.compl) hf_int.integrableOn hf_int.integrableOn
    have h_all_B : ∫ p in B, {p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ)) p ∂μ_π =
        ∫ p in B, (r_on st a act π i w p - σ * act.Z i π (r_on st a act π i w p)) ∂μ_π := by
      have h_f_eq : (fun p => {p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ)) p) =
          fun p => {p' : st'.Ω | R_i p' < w}.indicator (fun _ => (1 : ℝ)) p -
            σ * S_JR.indicator (fun _ => (1 : ℝ)) p := by
        ext p; exact h_ptwise_R' p
      rw [h_f_eq, integral_sub
        ((integrable_const (1 : ℝ)).indicator (show MeasurableSet {p' : st'.Ω | R_i p' < w} from hRi_meas measurableSet_Iio)).integrableOn
        (((integrable_const (1 : ℝ)).indicator hSJR_meas).const_mul σ).integrableOn]
      have h1 : ∫ p in B, {p' : st'.Ω | R_i p' < w}.indicator (fun _ => (1 : ℝ)) p ∂μ_π =
          ∫ p in B, r_on st a act π i w p ∂μ_π := by
        rw [← setIntegral_condExp (G_fil_le st hinv a act π k_i)
          ((integrable_const (1 : ℝ)).indicator (show MeasurableSet {p' : st'.Ω | R_i p' < w} from hRi_meas measurableSet_Iio)) hB_G]
        exact setIntegral_congr_ae hB_m
          ((condUncovered_condExp_G st hinv a act π hπ_pos i w).mono fun p hp _ => hp)
      have h2 : ∫ p in B, σ * S_JR.indicator (fun _ => (1 : ℝ)) p ∂μ_π =
          ∫ p in B, σ * act.Z i π (r_on st a act π i w p) ∂μ_π := by
        rw [integral_const_mul]
        have h_ae_v : ∫ p in B, S_JR.indicator (fun _ => (1 : ℝ)) p ∂μ_π =
            ∫ p in B, act.Z i π (r_on st a act π i w p) ∂μ_π := by
          rw [← setIntegral_condExp (G_fil_le st hinv a act π k_i)
            ((integrable_const (1 : ℝ)).indicator hSJR_meas) hB_G]
          exact setIntegral_congr_ae hB_m
            ((hSJR_ce_G).mono fun p hp _ => hp)
        rw [h_ae_v, ← integral_const_mul]
      rw [h1, h2]
      have hr_int : Integrable (r_on st a act π i w) μ_π :=
        Integrable.of_bound
          (((r_on_measurable_recOn st a act π i w).mono (hm_recOn_le_G.trans (G_fil_le st hinv a act π k_i)) le_rfl).aestronglyMeasurable)
          1 (Filter.Eventually.of_forall fun p => by
            have hr := r_on_bounds st a act π i w p; rw [Real.norm_of_nonneg hr.1]; exact hr.2)
      have hZ_int : Integrable (fun p => act.Z i π (r_on st a act π i w p)) μ_π := by
        letI : MeasurableSpace (Option (VertexRecord n)) := ⊤
        let g_opt : Option (VertexRecord n) → ℝ := fun o =>
          match o with | none => act.Z i π 0 | some h₀ => act.Z i π (1 - condProb st.μ (fun ω => st.record ω i) h₀ {ω' | w ≤ st.value ω' i})
        have hm : Measurable (fun p => act.Z i π (r_on st a act π i w p)) := by
          have heq : (fun p => act.Z i π (r_on st a act π i w p)) = g_opt ∘ recOn st a act π i := by
            ext p; unfold r_on g_opt; dsimp only [Function.comp_apply]; cases recOn st a act π i p <;> rfl
          rw [heq]; exact measurable_from_top.comp (recOn_measurable st hinv a act π i)
        refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => ?_)
        have hr := r_on_bounds st a act π i w p
        have henv := control_envelope (act.isControl i π ht) hr
        have h0 : 0 ≤ act.Z i π (r_on st a act π i w p) := le_trans (mul_nonneg ht.le hr.1) henv.1
        have h1' : act.Z i π (r_on st a act π i w p) ≤ 1 := by
          have := henv.2.trans (min_le_left _ _)
          have hle : act.d i ≤ ∑ j : Option (Fin n), act.d j :=
            Finset.single_le_sum (fun j _ => act.d_mem_simplex.1 j) (Finset.mem_univ i)
          linarith [act.d_mem_simplex.2]
        rw [Real.norm_of_nonneg h0]; exact h1'
      rw [← integral_sub hr_int.integrableOn (hZ_int.integrableOn.const_mul σ)]
    have hRHS_val : ∫ p in B ∩ S_K_onᶜ, {p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ)) p ∂μ_π =
        ∫ p in B, ((1 - y₀) * r_on st a act π i w p + (1 - σ) * act.Z i π (r_on st a act π i w p)) ∂μ_π := by
      have hsub_eq : ∫ p in B ∩ S_K_onᶜ, {p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ)) p ∂μ_π =
          ∫ p in B, {p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ)) p ∂μ_π -
          ∫ p in B ∩ S_K_on, {p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ)) p ∂μ_π := by
        linarith [h_split_RHS]
      rw [hsub_eq, h_all_B, h_branch_int_eq B hB_G]
      have hr_int : Integrable (r_on st a act π i w) μ_π :=
        Integrable.of_bound
          (((r_on_measurable_recOn st a act π i w).mono (hm_recOn_le_G.trans (G_fil_le st hinv a act π k_i)) le_rfl).aestronglyMeasurable)
          1 (Filter.Eventually.of_forall fun p => by
            have hr := r_on_bounds st a act π i w p; rw [Real.norm_of_nonneg hr.1]; exact hr.2)
      have hZ_int : Integrable (fun p => act.Z i π (r_on st a act π i w p)) μ_π := by
        letI : MeasurableSpace (Option (VertexRecord n)) := ⊤
        let g_opt : Option (VertexRecord n) → ℝ := fun o =>
          match o with | none => act.Z i π 0 | some h₀ => act.Z i π (1 - condProb st.μ (fun ω => st.record ω i) h₀ {ω' | w ≤ st.value ω' i})
        have hm : Measurable (fun p => act.Z i π (r_on st a act π i w p)) := by
          have heq : (fun p => act.Z i π (r_on st a act π i w p)) = g_opt ∘ recOn st a act π i := by
            ext p; unfold r_on g_opt; dsimp only [Function.comp_apply]; cases recOn st a act π i p <;> rfl
          rw [heq]; exact measurable_from_top.comp (recOn_measurable st hinv a act π i)
        refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => ?_)
        have hr := r_on_bounds st a act π i w p
        have henv := control_envelope (act.isControl i π ht) hr
        have h0 : 0 ≤ act.Z i π (r_on st a act π i w p) := le_trans (mul_nonneg ht.le hr.1) henv.1
        have h1' : act.Z i π (r_on st a act π i w p) ≤ 1 := by
          have := henv.2.trans (min_le_left _ _)
          have hle : act.d i ≤ ∑ j : Option (Fin n), act.d j :=
            Finset.single_le_sum (fun j _ => act.d_mem_simplex.1 j) (Finset.mem_univ i)
          linarith [act.d_mem_simplex.2]
        rw [Real.norm_of_nonneg h0]; exact h1'
      have h_i1 : IntegrableOn (fun p => r_on st a act π i w p - σ * act.Z i π (r_on st a act π i w p)) B μ_π :=
        (hr_int.sub (hZ_int.const_mul σ)).integrableOn
      have h_i2 : IntegrableOn (fun p => y₀ * r_on st a act π i w p - act.Z i π (r_on st a act π i w p)) B μ_π :=
        ((hr_int.const_mul y₀).sub hZ_int).integrableOn
      rw [← integral_sub h_i1 h_i2]
      congr 1; ext p; ring
    rw [hRHS_val]
    -- LHS: `∫ in B ∩ S_K_onᶜ, g₀ = ∫ in B, g₀ * (1 - S_K_on.indicator 1)`
    have hg₀_G : StronglyMeasurable[G_fil st a act π k_i] g₀ :=
      hg₀_meas.mono (m_HBi_le_G st hinv a act π i)
    have hSKc_eq : ∫ p in B ∩ S_K_onᶜ, g₀ p ∂μ_π =
        ∫ p in B, (fun p => g₀ p * S_K_onᶜ.indicator (fun _ => (1 : ℝ)) p) p ∂μ_π := by
      rw [← setIntegral_indicator hSK_m.compl]
      congr 1; ext p; by_cases hpS : p ∈ S_K_on <;> simp [hpS]
    have hmul_int : Integrable (fun p => g₀ p * S_K_onᶜ.indicator (fun _ => (1 : ℝ)) p) μ_π := by
      have heq : (fun p => g₀ p * S_K_onᶜ.indicator (fun _ => (1 : ℝ)) p) = S_K_onᶜ.indicator g₀ := by
        ext p; by_cases hpS : p ∈ S_K_on <;> simp [hpS]
      rw [heq]; exact hg₀_int.indicator hSK_m.compl
    have hSc_ind_int : Integrable (S_K_onᶜ.indicator (fun _ => (1 : ℝ))) μ_π :=
      (integrable_const (1 : ℝ)).indicator hSK_m.compl
    have hSKc_ce : μ_π[S_K_onᶜ.indicator (fun _ => (1 : ℝ)) | G_fil st a act π k_i] =ᵐ[μ_π]
        fun _ => 1 - x₀ := by
      have heq : S_K_onᶜ.indicator (fun _ => (1 : ℝ)) =
          fun p => 1 - S_K_on.indicator (fun _ => (1 : ℝ)) p := by
        ext p; by_cases hp : p ∈ S_K_on <;> simp [hp]
      rw [heq]
      have hsub := condExp_sub (integrable_const (1 : ℝ)) ((integrable_const (1 : ℝ)).indicator hSK_m)
        (G_fil st a act π k_i) (μ := μ_π)
      have hc1 := condExp_const (G_fil_le st hinv a act π k_i) (1 : ℝ) (μ := μ_π)
      refine hsub.trans ?_
      filter_upwards [hSK_on_ce_G] with p hp2
      dsimp only [Pi.sub_apply]
      rw [hc1, hp2]
    rw [hSKc_eq, ← setIntegral_condExp (G_fil_le st hinv a act π k_i) hmul_int hB_G]
    have h_pull := condExp_mul_of_stronglyMeasurable_left hg₀_G hmul_int hSc_ind_int (μ := μ_π)
    refine setIntegral_congr_ae hB_m ?_
    filter_upwards [h_pull, hSKc_ce] with p hp1 hp2 _
    change μ_π[g₀ * S_K_onᶜ.indicator (fun _ => (1 : ℝ)) | G_fil st a act π k_i] p = _
    rw [hp1]
    dsimp only [Pi.mul_apply]
    rw [hp2]
    dsimp [g₀]
    exact div_mul_cancel₀ _ h1mx_pos.ne'
  -- Combine `h_branch1` and `h_branch0` via `condExp_two_branch`
  have hm_HBi_le : m_HBi st a act π i ≤ st'.instMeasurableSpace :=
    (m_HBi_le_G st hinv a act π i).trans (G_fil_le st hinv a act π k_i)
  have h_two := condExp_two_branch hm_HBi_le (E_branch_measurable st hinv a act π i)
    hf_int hg₁_meas hg₀_meas hg₁_int hg₀_int h_branch1 h_branch0
  rw [← m_rec'_on_eq st hinv a act π i] at h_two
  have h_ae_sub_rec' : μ_π[{p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ)) |
      MeasurableSpace.comap (fun p : st'.Ω => st'.record p i) inferInstance] =ᵐ[μ_π]
      μ_π[{p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ)) | m_rec'_on st a act π i] :=
    condExp_eq_of_ae_subalgebra (m_rec'_on_le_rec' st hinv a act π i)
      ((stateInvariant_step hinv a act).meas_record i).comap_le h_null_slice
      (fun B hB => inter_sliceSet_mem_m_rec'_on st hinv a act π i hB) hf_int
  have h_cp_R' := condExp_comap_eq_condProb ((stateInvariant_step hinv a act).meas_record i)
    hR'i_lt_meas (μ := μ_π)
  have h_rec'_pos_ae : ∀ᵐ p ∂μ_π, 0 < st'.μ {p' | st'.record p' i = st'.record p i} := by
    have h1 := ae_measure_fiber_pos ((stateInvariant_step hinv a act).meas_record i) (μ := st'.μ)
    exact ae_iff.mpr (ProbabilityTheory.cond_absolutelyContinuous (ae_iff.mp h1))
  have h_rec_pos_ae : ∀ᵐ p ∂μ_π, 0 < st'.μ {p' | H_i p' = H_i p} :=
    ae_iff.mpr (ProbabilityTheory.cond_absolutelyContinuous (ae_iff.mp (ae_measure_fiber_pos hHi_meas (μ := st'.μ))))
  filter_upwards [ae_sliceSet_mem_sliceMeasure st hinv a act π, h1_ce, h2_ce, h4_ce,
    h_cp_R', h_ae_sub_rec', h_two, h_rec'_pos_ae, h_rec_pos_ae] with p hp h1p h2p h4p hcpR' hae_rec' htwo hpos' hpos
  have hord : st.order p.1 = π := hp
  have hsub_Hi : {p' : st'.Ω | H_i p' = H_i p} ⊆ sliceSet st a act π := by
    intro p' hp'
    change st.record p'.1 i = st.record p.1 i at hp'
    change st.order p'.1 = π
    rw [← hinv.order_eq p'.1 i, hp', hinv.order_eq p.1 i, hord]
  have hsub_rec' : {p' : st'.Ω | st'.record p' i = st'.record p i} ⊆ sliceSet st a act π := by
    intro p' hp'
    change st'.record p' i = st'.record p i at hp'
    change st'.order p' = π
    rw [← (stateInvariant_step hinv a act).order_eq p' i, hp',
        (stateInvariant_step hinv a act).order_eq p i]
    exact hord
  have h_cp_Hi : ∀ E : Set st'.Ω, condProb st'.μ H_i (H_i p) E = condProb μ_π H_i (H_i p) E :=
    fun E => (condProb_cond_of_subset (fun r => hHi_meas (measurableSet_singleton r))
      (sliceSet_measurable st hinv a act π) hsub_Hi E).symm
  have hr_eq : r_on st a act π i w p = st.condUncovered i w p.1 :=
    r_on_eq_on_slice st a act π i w hp
  have hx_eq : x₀ = alg1PredMass act.d (st.order p.1) i := by rw [hord, hx₀_eq]
  have hy_eq : y₀ = alg1PredMass act.d (st.order p.1) i + act.d i := by rw [hord, hy₀_eq, hx₀_eq]
  have hZ_eq : act.Z i π = act.Z i (st.order p.1) := by rw [hord]
  have hc1 : condProb st'.μ H_i (H_i p) S_J = act.d i := by rw [h_cp_Hi, h1p]
  have hc2 : condProb st'.μ H_i (H_i p) S_JR = act.Z i (st.order p.1) (st.condUncovered i w p.1) := by
    rw [h_cp_Hi, h2p, hr_eq, hZ_eq]
  have hc3 : (∫ p', ((if w ≤ R'_i p' then (1 : ℝ) else 0) - (if w ≤ R_i p' then (1 : ℝ) else 0))
      ∂(ProbabilityTheory.cond st'.μ {p' | H_i p' = H_i p})) =
      σ * act.Z i (st.order p.1) (st.condUncovered i w p.1) := by
    have heq_fn : (fun p' => (if w ≤ R'_i p' then (1 : ℝ) else 0) - (if w ≤ R_i p' then (1 : ℝ) else 0)) =
        fun p' => σ * S_JR.indicator (fun _ => (1 : ℝ)) p' := by
      ext p'
      have hlt_w_iff : ∀ u : ℝ, (if w ≤ u then (1 : ℝ) else 0) = 1 - (if u < w then 1 else 0) := by
        intro u; by_cases h : w ≤ u
        · have hnot : ¬ (u < w) := not_lt.mpr h; simp [h, hnot]
        · have hlt : u < w := lt_of_not_ge h; simp [h, hlt]
      rw [hlt_w_iff (R'_i p'), hlt_w_iff (R_i p')]
      have hp_ind := h_ptwise_R' p'
      simp only [Set.indicator_apply, Set.mem_setOf_eq] at hp_ind
      dsimp [S_JR]
      simp only [Set.indicator_apply, Set.mem_setOf_eq]
      linarith
    rw [heq_fn, integral_const_mul, integral_indicator hSJR_meas, setIntegral_const,
        smul_eq_mul, mul_one, measureReal_def]
    change σ * condProb st'.μ H_i (H_i p) S_JR = _
    rw [hc2]
  have hc4 : condProb st'.μ H_i (H_i p) S_K = alg1PredMass act.d (st.order p.1) i := by
    rw [h_cp_Hi, h4p, hx_eq]
  have hc5 : condProb st'.μ H_i (H_i p) {p' | K_i p' = none} =
      1 - alg1PredMass act.d (st.order p.1) i := by
    have heq_c : {p' | K_i p' = none} = S_Kᶜ := by ext p'; simp [S_K]
    rw [heq_c, condProb_compl_eq_one_sub (fun r => hHi_meas (measurableSet_singleton r)) hpos.ne' hSK_meas, hc4]
  have hv'_eq : st'.condCoverage i w p =
      1 - (S_K_on.indicator g₁ p + S_K_onᶜ.indicator g₀ p) := by
    unfold SelectionState.condCoverage UL.condCoverage
    have hcompl : {p' : st'.Ω | w ≤ R'_i p'} = {p' : st'.Ω | R'_i p' < w}ᶜ := by
      ext p'; simp [not_le]
    change condProb st'.μ (fun p' => st'.record p' i) (st'.record p i) {p' | w ≤ R'_i p'} = _
    rw [hcompl, condProb_compl_eq_one_sub
        (fun r => ((stateInvariant_step hinv a act).meas_record i) (measurableSet_singleton r))
        hpos'.ne' hR'i_lt_meas,
        ← condProb_cond_of_subset
        (fun r => ((stateInvariant_step hinv a act).meas_record i) (measurableSet_singleton r))
        (sliceSet_measurable st hinv a act π) hsub_rec']
    change 1 - condProb μ_π (fun p' => st'.record p' i) (st'.record p i) {p' | R'_i p' < w} = _
    rw [← hcpR', hae_rec', htwo]
    rfl
  refine ⟨hc1, hc2, hc3, hc4, hc5, ?_, ?_⟩
  · intro hx_pos hKi_ne
    have hpSK : p ∈ S_K_on := by
      refine ⟨hord, ?_⟩
      rw [W_on_scanLen_eq_on_slice st a act π hp, ← hord]
      exact hKi_ne
    have hnot : p ∉ S_K_onᶜ := fun h => h hpSK
    rw [hv'_eq, Set.indicator_of_mem hpSK, Set.indicator_of_notMem hnot, add_zero]
    have hx0_pos : 0 < x₀ := by rwa [hx_eq]
    simp only [g₁, hx0_pos, ↓reduceIte]
    simp only [hy_eq, hx_eq, hr_eq, hZ_eq]
  · intro hKi_eq
    have hnot : p ∉ S_K_on := by
      intro hpSK
      apply hpSK.2
      rw [W_on_scanLen_eq_on_slice st a act π hp, ← hord]
      exact hKi_eq
    have hpSKc : p ∈ S_K_onᶜ := hnot
    rw [hv'_eq, Set.indicator_of_notMem hnot, Set.indicator_of_mem hpSKc, zero_add]
    simp only [g₀, hy_eq, hx_eq, hr_eq, hZ_eq, σ]

set_option maxHeartbeats 1000000 in
include hinv in
lemma slice_lem_4_2_zero (hπ_pos : st.μ {ω | st.order ω = π} ≠ 0)
    (i : Option (Fin n)) (w : ℝ) (ht0 : act.d i = 0) :
    let st' := alg1Step st a act
    ∀ᵐ p ∂(sliceMeasure st a act π), st'.condCoverage i w p = st.condCoverage i w p.1 := by
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  let st' := alg1Step st a act
  letI := st'.instMeasurableSpace
  letI := st'.isProbabilityMeasure
  haveI : IsProbabilityMeasure (sliceMeasure st a act π) :=
    sliceMeasure_isProbability st hinv a act π hπ_pos
  let μ_π := sliceMeasure st a act π
  let k_i := π.rank i
  have hvi : scanVert π k_i = i := scanVert_rank π i
  let x₀ := prefixMass act π k_i
  have hy₀_eq : prefixMass act π ((k_i : ℕ) + 1) = x₀ := by
    dsimp [x₀]; rw [prefixMass_succ act π k_i.isLt, show scanVert π ⟨(k_i : ℕ), k_i.isLt⟩ = i from hvi, ht0, add_zero]
  have hχ_false : ∀ p : st'.Ω, χ_on st a act π i p = false := by
    intro p; unfold χ_on; simp [ht0]
  have hE_eq : E_on st a act π k_i = E_on st a act π ((k_i : ℕ) + 1) := by
    rw [E_on_step st a act π k_i k_i.isLt, show scanVert π ⟨(k_i : ℕ), k_i.isLt⟩ = i from hvi]
    ext p; simp [hχ_false]
  have hR'_eq : ∀ p : st'.Ω, st'.value p i = st.value p.1 i := by
    intro p
    have hbit : ∀ ω ξ ζ, alg1EntryBit st act ω ξ ζ i = false := by
      intro ω ξ ζ; unfold alg1EntryBit; simp [ht0]
    have hJ_ne : alg1Winner st act p.1 p.2.1 p.2.2 ≠ some i := by
      -- Since `alg1EntryBit ... i = false`, foldl can never assign `some i`!
      intro hJ
      have h_fold : ∀ (L : List (Option (Fin n))) (init : Option (Option (Fin n))),
          init ≠ some i →
          L.foldl (fun cur j => if alg1EntryBit st act p.1 p.2.1 p.2.2 j then some j else cur) init ≠ some i := by
        intro L
        induction L with
        | nil => intro init hinit; exact hinit
        | cons b bs ih =>
          intro init hinit
          dsimp only [List.foldl_cons]
          refine ih _ ?_
          by_cases hb : alg1EntryBit st act p.1 p.2.1 p.2.2 b = true
          · simp only [hb, ↓reduceIte]
            intro heq; cases heq; rw [hbit] at hb; cases hb
          · simp [hb, hinit]
      exact h_fold _ none (by simp) hJ
    change (if alg1Winner st act p.1 p.2.1 p.2.2 = some i then max (st.value p.1 i) (vertexWeight a i)
      else st.value p.1 i) = st.value p.1 i
    simp [hJ_ne]
  have hsurv := survival_condExp st hinv a act π hπ_pos
  have hsurv_0 := (hsurv (scanLen n) le_rfl).1
  try dsimp only at hsurv_0
  rw [Nat.sub_self, prefixMass_zero] at hsurv_0
  have hE0_null : μ_π (E_on st a act π 0) = 0 := by
    have hG0 : G'_fil st a act π 0 ≤ st'.instMeasurableSpace := G'_fil_le st hinv a act π 0
    have h_int_0 := integral_condExp (μ := μ_π) hG0 (f := (E_on st a act π 0).indicator (fun _ => (1 : ℝ)))
    rw [integral_congr_ae hsurv_0, integral_zero,
        integral_indicator (E_on_measurable st hinv a act π 0), setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at h_int_0
    exact (ENNReal.toReal_eq_zero_iff _).mp h_int_0.symm |>.resolve_right (measure_ne_top μ_π _)
  have hsurv_ki := hsurv (scanLen n - k_i) (Nat.sub_le _ _)
  try dsimp only at hsurv_ki
  have hki_sub : scanLen n - (scanLen n - k_i) = (k_i : ℕ) := Nat.sub_sub_self k_i.isLt.le
  rw [hki_sub] at hsurv_ki
  have hsurv_ki_G : μ_π[(E_on st a act π k_i).indicator (fun _ => (1 : ℝ)) | G_fil st a act π k_i] =ᵐ[μ_π]
      fun _ => x₀ := by
    have hki_lt : (k_i : ℕ) < scanLen n := k_i.isLt
    simpa [G'_fil, hki_lt, x₀] using hsurv_ki.1
  have hsurv_ki1_F : μ_π[(E_on st a act π ((k_i : ℕ) + 1)).indicator (fun _ => (1 : ℝ)) | F_fil st a act π k_i] =ᵐ[μ_π]
      fun _ => x₀ := by
    rw [← hy₀_eq]; exact (hsurv_ki.2 k_i.isLt).1
  let H_i : st'.Ω → VertexRecord n := fun p => st.record p.1 i
  let R_i : st'.Ω → ℝ := fun p => st.value p.1 i
  let R'_i : st'.Ω → ℝ := fun p => st'.value p i
  let J : st'.Ω → Option (Option (Fin n)) := fun p => alg1Winner st act p.1 p.2.1 p.2.2
  let K_i : st'.Ω → Option (Option (Fin n)) := fun p => alg1EarlierWinner (st.order p.1) (J p) i
  have hHi_meas : Measurable H_i := (hinv.meas_record i).comp measurable_fst
  have hRi_meas : Measurable R_i := (hinv.meas_value i).comp measurable_fst
  have hR'i_meas : Measurable R'_i := (stateInvariant_step hinv a act).meas_value i
  letI : MeasurableSpace (Option (Option (Fin n))) := ⊤
  haveI : MeasurableSingletonClass (Option (Option (Fin n))) := ⟨fun _ => trivial⟩
  have hJ_meas : Measurable J := measurable_alg1Winner st hinv act
  have hKi_meas : Measurable K_i :=
    measurable_of_countable_discrete
      (fun π' => measurable_from_discrete (fun J' => alg1EarlierWinner π' J' i) measurable_id)
      (hinv.meas_order.comp measurable_fst) hJ_meas
  let S_K : Set st'.Ω := {p' | K_i p' ≠ none}
  let S_K_on := E_branch st a act π i
  have hSKon_ae_SK : S_K_on =ᵐ[μ_π] S_K := by
    filter_upwards [ae_sliceSet_mem_sliceMeasure st hinv a act π] with p hp
    change (st.order p.1 = π ∧ alg1EarlierWinner π (W_on st a act π (scanLen n) p) i ≠ none) =
      (alg1EarlierWinner (st.order p.1) (alg1Winner st act p.1 p.2.1 p.2.2) i ≠ none)
    apply propext
    have hord : st.order p.1 = π := hp
    simp only [hord, true_and, ← W_on_scanLen_eq_on_slice st a act π hp]
  have hSK_ae : S_K.indicator (fun _ => (1 : ℝ)) =ᵐ[μ_π]
      (E_on st a act π k_i).indicator (fun _ => (1 : ℝ)) := by
    have h_not_e0 : ∀ᵐ p ∂μ_π, p ∉ E_on st a act π 0 := ae_iff.mpr (by simpa using hE0_null)
    filter_upwards [ae_sliceSet_mem_sliceMeasure st hinv a act π, h_not_e0] with p hp hp0
    have hmem : p ∈ S_K ↔ p ∈ E_on st a act π k_i := by
      change alg1EarlierWinner (st.order p.1) (alg1Winner st act p.1 p.2.1 p.2.2) i ≠ none ↔
        p ∈ E_on st a act π k_i
      have hord : st.order p.1 = π := hp
      have hew := earlierWinner_ne_none_iff st a act π (i := i) (p := p)
      try dsimp only at hew
      rw [hord, ← W_on_scanLen_eq_on_slice st a act π hp, hew]
      exact ⟨fun h => h.1, fun h => ⟨h, hp0⟩⟩
    exact indicator_eq_of_iff hmem
  have hSK_on_ce_G : μ_π[S_K_on.indicator (fun _ => (1 : ℝ)) | G_fil st a act π k_i] =ᵐ[μ_π]
      fun _ => x₀ := by
    have h_ae_ind : S_K_on.indicator (fun _ => (1 : ℝ)) =ᵐ[μ_π]
        (E_on st a act π k_i).indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [hSKon_ae_SK, hSK_ae] with p h1 h2
      exact (indicator_eq_of_iff (eq_iff_iff.mp h1)).trans h2
    exact (condExp_congr_ae h_ae_ind).trans hsurv_ki_G
  let g : st'.Ω → ℝ := r_on st a act π i w
  have hg_meas : StronglyMeasurable[m_HBi st a act π i] g := by
    letI : MeasurableSpace (Option (VertexRecord n)) := ⊤
    let f : Option (VertexRecord n) × Option (Option (Fin n) → Option Bool) → Option (VertexRecord n) := Prod.fst
    have h_le : m_recOn st a act π i ≤ m_HBi st a act π i := by
      have hcomp : recOn st a act π i = f ∘ (fun p => (recOn st a act π i p, B_on st a act π i p)) := rfl
      rw [m_recOn, hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono le_top
    exact ((r_on_measurable_recOn st a act π i w).mono h_le le_rfl).stronglyMeasurable
  have hg_int : Integrable g μ_π :=
    Integrable.of_bound ((hg_meas.mono ((m_HBi_le_G st hinv a act π i).trans
      (G_fil_le st hinv a act π k_i))).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun p => by
        have hr := r_on_bounds st a act π i w p; rw [Real.norm_of_nonneg hr.1]; exact hr.2)
  have hR'i_lt_meas : MeasurableSet {p' : st'.Ω | R'_i p' < w} := hR'i_meas measurableSet_Iio
  have hf_int : Integrable ({p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ))) μ_π :=
    (integrable_const (1 : ℝ)).indicator hR'i_lt_meas
  have h_branch1 : ∀ B, MeasurableSet[m_HBi st a act π i] B →
      ∫ p in B ∩ S_K_on, g p ∂μ_π =
        ∫ p in B ∩ S_K_on, {p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ)) p ∂μ_π := by
    intro B hB
    have hB_G : MeasurableSet[G_fil st a act π k_i] B := m_HBi_le_G st hinv a act π i _ hB
    have hB_m : MeasurableSet B := G_fil_le st hinv a act π k_i _ hB_G
    have hSK_m : MeasurableSet S_K_on := E_branch_measurable st hinv a act π i
    have hg_G : StronglyMeasurable[G_fil st a act π k_i] g :=
      hg_meas.mono (m_HBi_le_G st hinv a act π i)
    -- LHS: `∫ in B ∩ S_K_on, g = ∫ in B, g * S_K_on.indicator 1 = x₀ * ∫ in B, g`
    have h_lhs : ∫ p in B ∩ S_K_on, g p ∂μ_π = x₀ * ∫ p in B, g p ∂μ_π := by
      have h1 : ∫ p in B ∩ S_K_on, g p ∂μ_π =
          ∫ p in B, (fun p => g p * S_K_on.indicator (fun _ => (1 : ℝ)) p) p ∂μ_π := by
        rw [← setIntegral_indicator hSK_m]
        congr 1; ext p; by_cases hpS : p ∈ S_K_on <;> simp [hpS]
      have hmul_int : Integrable (fun p => g p * S_K_on.indicator (fun _ => (1 : ℝ)) p) μ_π := by
        have heq : (fun p => g p * S_K_on.indicator (fun _ => (1 : ℝ)) p) = S_K_on.indicator g := by
          ext p; by_cases hpS : p ∈ S_K_on <;> simp [hpS]
        rw [heq]; exact hg_int.indicator hSK_m
      have hS_ind_int : Integrable (S_K_on.indicator (fun _ => (1 : ℝ))) μ_π :=
        (integrable_const (1 : ℝ)).indicator hSK_m
      rw [h1, ← setIntegral_condExp (G_fil_le st hinv a act π k_i) hmul_int hB_G]
      have h_pull := condExp_mul_of_stronglyMeasurable_left hg_G hmul_int hS_ind_int (μ := μ_π)
      have heq_int : ∫ p in B, μ_π[fun p => g p * S_K_on.indicator (fun _ => (1 : ℝ)) p | G_fil st a act π k_i] p ∂μ_π =
          ∫ p in B, x₀ * g p ∂μ_π := by
        refine setIntegral_congr_ae hB_m ?_
        filter_upwards [h_pull, hSK_on_ce_G] with p hp1 hp2 _
        change μ_π[g * S_K_on.indicator (fun _ => (1 : ℝ)) | G_fil st a act π k_i] p = _
        rw [hp1]
        dsimp only [Pi.mul_apply]
        rw [hp2]
        ring
      rw [heq_int, integral_const_mul]
    -- RHS: `∫ in B ∩ S_K_on, 1_{R'_i < w} = ∫ in B ∩ E_on (k_i + 1), 1_{valOn i < w} = x₀ * ∫ in B, g`
    have h_rhs : ∫ p in B ∩ S_K_on, {p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ)) p ∂μ_π =
        x₀ * ∫ p in B, g p ∂μ_π := by
      have h_ae1 : (B ∩ S_K_on : Set _) =ᵐ[μ_π] (B ∩ E_on st a act π k_i : Set _) := by
        have h_not_e0 : ∀ᵐ p ∂μ_π, p ∉ E_on st a act π 0 := ae_iff.mpr (by simpa using hE0_null)
        filter_upwards [ae_sliceSet_mem_sliceMeasure st hinv a act π, h_not_e0] with p hp hp0
        change (p ∈ B ∩ S_K_on) = (p ∈ B ∩ E_on st a act π k_i)
        apply propext
        simp only [Set.mem_inter_iff, S_K_on, E_branch, Set.mem_setOf_eq]
        have hord : st.order p.1 = π := hp
        have hew := earlierWinner_ne_none_iff st a act π (i := i) (p := p)
        try dsimp only at hew
        simp only [hord, true_and, hew, Set.mem_diff]
        tauto
      have h_ae_R' : ({p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ))) =ᵐ[μ_π]
          ({p' : st'.Ω | valOn st a act π i p' < w}.indicator (fun _ => (1 : ℝ))) := by
        filter_upwards [ae_sliceSet_mem_sliceMeasure st hinv a act π] with p hp
        have hval : valOn st a act π i p = R_i p := by simp [valOn, R_i, show st.order p.1 = π from hp]
        exact indicator_eq_of_iff (by
          change st'.value p i < w ↔ valOn st a act π i p < w
          rw [hR'_eq p, hval])
      rw [setIntegral_congr_ae (hB_m.inter hSK_m) (h_ae_R'.mono fun p hp _ => hp),
          setIntegral_congr_set h_ae1, hE_eq]
      have h_B_m2 : MeasurableSet (B ∩ E_on st a act π ((k_i : ℕ) + 1)) :=
        hB_m.inter (E_on_measurable st hinv a act π ((k_i : ℕ) + 1))
      have hval_m : MeasurableSet {p' : st'.Ω | valOn st a act π i p' < w} :=
        (valOn_measurable st hinv a act π i) measurableSet_Iio
      have h_swap : ∫ p in B ∩ E_on st a act π ((k_i : ℕ) + 1),
          ({p' : st'.Ω | valOn st a act π i p' < w}).indicator (fun _ => (1 : ℝ)) p ∂μ_π =
          ∫ p in B ∩ {p' : st'.Ω | valOn st a act π i p' < w},
            (E_on st a act π ((k_i : ℕ) + 1)).indicator (fun _ => (1 : ℝ)) p ∂μ_π := by
        rw [setIntegral_indicator hval_m,
            setIntegral_indicator (E_on_measurable st hinv a act π ((k_i : ℕ) + 1)),
            setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
        congr 1; ext p; simp only [Set.mem_inter_iff]; tauto
      rw [h_swap]
      have hval_F : MeasurableSet[F_fil st a act π k_i] {p' : st'.Ω | valOn st a act π i p' < w} := by
        have hm : Measurable[F_fil st a act π k_i] (valOn st a act π i) := by
          rw [← hvi]; exact (comap_measurable _).mono (le_sup_right.trans le_sup_left) le_rfl
        exact hm measurableSet_Iio
      have hm_G_le_F : G_fil st a act π k_i ≤ F_fil st a act π k_i := le_sup_left.trans le_sup_left
      have hBF : MeasurableSet[F_fil st a act π k_i] (B ∩ {p' : st'.Ω | valOn st a act π i p' < w}) :=
        (hm_G_le_F _ hB_G).inter hval_F
      have hE1_int : Integrable ((E_on st a act π ((k_i : ℕ) + 1)).indicator (fun _ => (1 : ℝ))) μ_π :=
        (integrable_const (1 : ℝ)).indicator (E_on_measurable st hinv a act π ((k_i : ℕ) + 1))
      rw [← setIntegral_condExp (F_fil_le st hinv a act π k_i) hE1_int hBF]
      rw [setIntegral_congr_ae (F_fil_le st hinv a act π k_i _ hBF)
        (hsurv_ki1_F.mono fun p hp _ => hp), setIntegral_const, smul_eq_mul]
      have h_int_R : μ_π.real (B ∩ {p' | valOn st a act π i p' < w}) = ∫ p in B, g p ∂μ_π := by
        have h_ae_v : (B ∩ {p' | valOn st a act π i p' < w} : Set _) =ᵐ[μ_π]
            (B ∩ {p' | R_i p' < w} : Set _) := by
          filter_upwards [ae_sliceSet_mem_sliceMeasure st hinv a act π] with p hp
          change (p ∈ B ∩ {p' | valOn st a act π i p' < w}) = (p ∈ B ∩ {p' | R_i p' < w})
          apply propext
          simp only [Set.mem_inter_iff, Set.mem_setOf_eq, valOn, R_i, show st.order p.1 = π from hp, ↓reduceIte]
        have hRi_lt_m : MeasurableSet {p' : st'.Ω | R_i p' < w} := hRi_meas measurableSet_Iio
        rw [measureReal_congr h_ae_v,
            ← mul_one (μ_π.real (B ∩ {p' | R_i p' < w})), ← smul_eq_mul, ← setIntegral_const,
            ← setIntegral_indicator hRi_lt_m,
            ← setIntegral_condExp (G_fil_le st hinv a act π k_i)
              ((integrable_const (1 : ℝ)).indicator hRi_lt_m) hB_G]
        exact setIntegral_congr_ae hB_m
          ((condUncovered_condExp_G st hinv a act π hπ_pos i w).mono fun p hp _ => hp)
      rw [h_int_R, mul_comm]
    rw [h_lhs, h_rhs]
  have h_branch0 : ∀ B, MeasurableSet[m_HBi st a act π i] B →
      ∫ p in B ∩ S_K_onᶜ, g p ∂μ_π =
        ∫ p in B ∩ S_K_onᶜ, {p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ)) p ∂μ_π := by
    intro B hB
    have hB_G : MeasurableSet[G_fil st a act π k_i] B := m_HBi_le_G st hinv a act π i _ hB
    have hB_m : MeasurableSet B := G_fil_le st hinv a act π k_i _ hB_G
    have hSK_m : MeasurableSet S_K_on := E_branch_measurable st hinv a act π i
    have h_split_LHS : ∫ p in B, g p ∂μ_π =
        ∫ p in B ∩ S_K_on, g p ∂μ_π + ∫ p in B ∩ S_K_onᶜ, g p ∂μ_π := by
      have hdisj : Disjoint (B ∩ S_K_on) (B ∩ S_K_onᶜ) := by
        rw [Set.disjoint_left]; intro p h1 h2; exact h2.2 h1.2
      have hunion : B = (B ∩ S_K_on) ∪ (B ∩ S_K_onᶜ) := by
        ext p; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
      conv_lhs => rw [hunion]
      exact setIntegral_union hdisj (hB_m.inter hSK_m.compl) hg_int.integrableOn hg_int.integrableOn
    have h_split_RHS : ∫ p in B, {p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ)) p ∂μ_π =
        ∫ p in B ∩ S_K_on, {p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ)) p ∂μ_π +
        ∫ p in B ∩ S_K_onᶜ, {p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ)) p ∂μ_π := by
      have hdisj : Disjoint (B ∩ S_K_on) (B ∩ S_K_onᶜ) := by
        rw [Set.disjoint_left]; intro p h1 h2; exact h2.2 h1.2
      have hunion : B = (B ∩ S_K_on) ∪ (B ∩ S_K_onᶜ) := by
        ext p; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
      conv_lhs => rw [hunion]
      exact setIntegral_union hdisj (hB_m.inter hSK_m.compl) hf_int.integrableOn hf_int.integrableOn
    have h_all : ∫ p in B, g p ∂μ_π =
        ∫ p in B, {p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ)) p ∂μ_π := by
      have hR_eq_R' : {p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ)) =
          {p' : st'.Ω | R_i p' < w}.indicator (fun _ => (1 : ℝ)) := by
        ext p'; exact indicator_eq_of_iff (by
          change st'.value p' i < w ↔ st.value p'.1 i < w
          rw [hR'_eq p'])
      rw [hR_eq_R', ← setIntegral_condExp (G_fil_le st hinv a act π k_i)
        ((integrable_const (1 : ℝ)).indicator (show MeasurableSet {p' : st'.Ω | R_i p' < w} from hRi_meas measurableSet_Iio)) hB_G]
      exact (setIntegral_congr_ae hB_m
        ((condUncovered_condExp_G st hinv a act π hπ_pos i w).mono fun p hp _ => hp)).symm
    linarith [h_branch1 B hB]
  have hm_HBi_le : m_HBi st a act π i ≤ st'.instMeasurableSpace :=
    (m_HBi_le_G st hinv a act π i).trans (G_fil_le st hinv a act π k_i)
  have h_two := condExp_two_branch hm_HBi_le (E_branch_measurable st hinv a act π i)
    hf_int hg_meas hg_meas hg_int hg_int h_branch1 h_branch0
  rw [← m_rec'_on_eq st hinv a act π i] at h_two
  have h_null_slice : μ_π (sliceSet st a act π)ᶜ = 0 :=
    ae_iff.mp (ae_sliceSet_mem_sliceMeasure st hinv a act π)
  have h_ae_sub_rec' : μ_π[{p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ)) |
      MeasurableSpace.comap (fun p : st'.Ω => st'.record p i) inferInstance] =ᵐ[μ_π]
      μ_π[{p' : st'.Ω | R'_i p' < w}.indicator (fun _ => (1 : ℝ)) | m_rec'_on st a act π i] :=
    condExp_eq_of_ae_subalgebra (m_rec'_on_le_rec' st hinv a act π i)
      ((stateInvariant_step hinv a act).meas_record i).comap_le h_null_slice
      (fun B hB => inter_sliceSet_mem_m_rec'_on st hinv a act π i hB) hf_int
  have h_cp_R' := condExp_comap_eq_condProb ((stateInvariant_step hinv a act).meas_record i)
    hR'i_lt_meas (μ := μ_π)
  have h_rec'_pos_ae : ∀ᵐ p ∂μ_π, 0 < st'.μ {p' | st'.record p' i = st'.record p i} :=
    ae_iff.mpr (ProbabilityTheory.cond_absolutelyContinuous
      (ae_iff.mp (ae_measure_fiber_pos ((stateInvariant_step hinv a act).meas_record i) (μ := st'.μ))))
  filter_upwards [ae_sliceSet_mem_sliceMeasure st hinv a act π, h_cp_R', h_ae_sub_rec',
    h_two, h_rec'_pos_ae] with p hp hcpR' hae_rec' htwo hpos'
  have hord : st.order p.1 = π := hp
  have hsub_rec' : {p' : st'.Ω | st'.record p' i = st'.record p i} ⊆ sliceSet st a act π := by
    intro p' hp'
    change st'.record p' i = st'.record p i at hp'
    change st'.order p' = π
    rw [← (stateInvariant_step hinv a act).order_eq p' i, hp',
        (stateInvariant_step hinv a act).order_eq p i]
    exact hord
  have hv'_eq : st'.condCoverage i w p = 1 - g p := by
    unfold SelectionState.condCoverage UL.condCoverage
    have hcompl : {p' : st'.Ω | w ≤ R'_i p'} = {p' : st'.Ω | R'_i p' < w}ᶜ := by
      ext p'; simp [not_le]
    change condProb st'.μ (fun p' => st'.record p' i) (st'.record p i) {p' | w ≤ R'_i p'} = _
    rw [hcompl, condProb_compl_eq_one_sub
        (fun r => ((stateInvariant_step hinv a act).meas_record i) (measurableSet_singleton r))
        hpos'.ne' hR'i_lt_meas,
        ← condProb_cond_of_subset
        (fun r => ((stateInvariant_step hinv a act).meas_record i) (measurableSet_singleton r))
        (sliceSet_measurable st hinv a act π) hsub_rec']
    change 1 - condProb μ_π (fun p' => st'.record p' i) (st'.record p i) {p' | R'_i p' < w} = _
    rw [← hcpR', hae_rec', htwo]
    change 1 - (S_K_on.indicator g p + S_K_onᶜ.indicator g p) = 1 - g p
    by_cases hpS : p ∈ S_K_on <;> simp [hpS]
  dsimp only [g] at hv'_eq
  rw [hv'_eq, r_on_eq_on_slice st a act π i w hp]
  unfold SelectionState.condUncovered
  ring

end Scan

end Proof_lem_4_2_Race2
end UL