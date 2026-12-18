import Mathlib
import UL.Stmt.lem_5_1
import UL.Stmt.clm_4_1
import UL.Stmt.lem_4_2

set_option autoImplicit false

namespace UL.Proof_lem_5_1_Race3

open MeasureTheory ProbabilityTheory Finset

lemma act_d_bounds {n : ℕ} (act : SelectionAction n) (π : PermanentOrder (Option (Fin n)))
    (i : Option (Fin n)) :
    0 ≤ act.d i ∧ act.d i ≤ 1 ∧ 0 ≤ alg1PredMass act.d π i ∧
      alg1PredMass act.d π i + act.d i ≤ 1 := by
  obtain ⟨hd0, hd1⟩ := act.d_mem_simplex
  have hdi_le : act.d i ≤ 1 := by
    calc
      act.d i ≤ ∑ j : Option (Fin n), act.d j :=
        Finset.single_le_sum (fun j _ => hd0 j) (Finset.mem_univ i)
      _ = 1 := hd1
  have hx0 : 0 ≤ alg1PredMass act.d π i := by
    unfold alg1PredMass
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact hd0 j
    · exact le_rfl
  have hxt1 : alg1PredMass act.d π i + act.d i ≤ 1 := by
    have hsplit : (∑ j : Option (Fin n), act.d j) =
        (∑ j ∈ Finset.univ.erase i, act.d j) + act.d i := by
      rw [← Finset.add_sum_erase Finset.univ act.d (Finset.mem_univ i), add_comm]
    have hx_le : alg1PredMass act.d π i ≤ ∑ j ∈ Finset.univ.erase i, act.d j := by
      unfold alg1PredMass
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hi_zero : (if π.rank i < π.rank i then act.d i else 0) = 0 := by simp
      rw [hi_zero, zero_add]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · exact le_rfl
      · exact hd0 j
    linarith
  exact ⟨hd0 i, hdi_le, hx0, hxt1⟩

lemma relevantSelectionProbs_mem_bounds {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (i : Option (Fin n)) (w : ℝ) :
    ∀ t ∈ relevantSelectionProbs history i w, 0 < t ∧ t ≤ 1 := by
  intro t ht
  unfold relevantSelectionProbs at ht
  rw [List.mem_filterMap] at ht
  rcases ht with ⟨p, _, hp⟩
  split_ifs at hp with hcond
  simp only [Option.some.injEq] at hp
  subst hp
  exact ⟨hcond.2, (act_d_bounds p.2 (Classical.arbitrary _) i).2.1⟩

lemma ell_le_X_list (ts : List ℝ) (Q : ℝ) (ht0 : ∀ t ∈ ts, 0 ≤ t) (ht1 : ∀ t ∈ ts, t ≤ 1) :
    let q := min Q ts.sum
    let X := indepCoverageOfProbs ts
    (0 ≤ X ∧ X ≤ 1) ∧ 1 - Real.exp (-q) ≤ X := by
  intro q X
  have h_ind : 0 ≤ (ts.map (fun t => 1 - t)).prod ∧
      (ts.map (fun t => 1 - t)).prod ≤ 1 ∧
      (ts.map (fun t => 1 - t)).prod ≤ Real.exp (-ts.sum) := by
    induction ts with
    | nil => simp
    | cons a l ih =>
      obtain ⟨hl0, hl1, hle⟩ := ih
        (fun t ht => ht0 t (List.mem_cons_of_mem a ht))
        (fun t ht => ht1 t (List.mem_cons_of_mem a ht))
      have ha_mem : a ∈ a :: l := List.mem_cons_self
      have ha0 : 0 ≤ 1 - a := sub_nonneg.mpr (ht1 a ha_mem)
      have ha1 : 1 - a ≤ 1 := sub_le_self 1 (ht0 a ha_mem)
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      refine ⟨mul_nonneg ha0 hl0, mul_le_one₀ ha1 hl0 hl1, ?_⟩
      calc
        (1 - a) * (l.map (fun t => 1 - t)).prod
          ≤ Real.exp (-a) * Real.exp (-l.sum) :=
            mul_le_mul (Real.one_sub_le_exp_neg a) hle hl0 (Real.exp_nonneg _)
        _ = Real.exp (-(a + l.sum)) := by rw [← Real.exp_add]; congr 1; ring
  have hq : Real.exp (-ts.sum) ≤ Real.exp (-q) :=
    Real.exp_le_exp.mpr (neg_le_neg (min_le_right Q ts.sum))
  dsimp [X, indepCoverageOfProbs]
  exact ⟨⟨by linarith [h_ind.2.1], by linarith [h_ind.1]⟩, by linarith [h_ind.2.2, hq]⟩

lemma indepCoverage_bounds {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) (i : Option (Fin n)) (w : ℝ) :
    let q := exposure history i w
    let X := indepCoverage history i w
    (0 ≤ X ∧ X ≤ 1) ∧ exposureLower q ≤ X := by
  have hmem := relevantSelectionProbs_mem_bounds history i w
  simpa [exposure, exposureOfProbs, indepCoverage, exposureLower] using
    ell_le_X_list (relevantSelectionProbs history i w) exposureCap
      (fun t ht => (hmem t ht).1.le) (fun t ht => (hmem t ht).2)

section
open Classical

lemma relevantSelectionProbs_append_single {n : ℕ}
    (es : List (Arrival n × SelectionAction n)) (a : Arrival n) (act : SelectionAction n)
    (i : Option (Fin n)) (w : ℝ) :
    relevantSelectionProbs (es ++ [(a, act)]) i w =
      relevantSelectionProbs es i w ++
        if IsRelevantArrival a i w ∧ 0 < act.d i then [act.d i] else [] := by
  unfold relevantSelectionProbs
  rw [List.filterMap_append]
  congr 1
  by_cases h : IsRelevantArrival a i w ∧ 0 < act.d i <;> simp [h]

end

lemma exposure_append_single {n : ℕ}
    (es : List (Arrival n × SelectionAction n)) (a : Arrival n) (act : SelectionAction n)
    (i : Option (Fin n)) (w : ℝ) (hd : 0 < act.d i) :
    let σ : ℝ := if w ≤ vertexWeight a i then 1 else 0
    exposure (es ++ [(a, act)]) i w =
      min exposureCap (exposure es i w + σ * act.d i) ∧
    indepCoverage (es ++ [(a, act)]) i w =
      indepCoverage es i w + σ * act.d i * (1 - indepCoverage es i w) := by
  intro σ
  have happ := relevantSelectionProbs_append_single es a act i w
  unfold exposure exposureOfProbs indepCoverage indepCoverageOfProbs
  by_cases hrel : w ≤ vertexWeight a i
  · have hrel' : IsRelevantArrival a i w := hrel
    have hσ : σ = 1 := if_pos hrel
    have happ' : relevantSelectionProbs (es ++ [(a, act)]) i w =
        relevantSelectionProbs es i w ++ [act.d i] := by
      rw [happ, if_pos ⟨hrel', hd⟩]
    rw [happ', hσ]
    simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero,
      List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, one_mul]
    set S := (relevantSelectionProbs es i w).sum
    constructor
    · rcases le_total S exposureCap with hS | hS
      · rw [min_eq_right hS]
      · rw [min_eq_left hS]
        have hd0 : 0 ≤ act.d i := hd.le
        rw [min_eq_left (by linarith), min_eq_left (by linarith)]
    · ring
  · have hrel' : ¬ IsRelevantArrival a i w := hrel
    have hσ : σ = 0 := if_neg hrel
    have happ' : relevantSelectionProbs (es ++ [(a, act)]) i w =
        relevantSelectionProbs es i w := by
      rw [happ, if_neg (fun h => hrel' h.1), List.append_nil]
    rw [happ', hσ]
    simp only [zero_mul, add_zero]
    exact ⟨(min_eq_right (min_le_left _ _)).symm, trivial⟩

lemma exposure_append_zero {n : ℕ}
    (es : List (Arrival n × SelectionAction n)) (a : Arrival n) (act : SelectionAction n)
    (i : Option (Fin n)) (w : ℝ) (hd : act.d i = 0) :
    exposure (es ++ [(a, act)]) i w = exposure es i w ∧
    indepCoverage (es ++ [(a, act)]) i w = indepCoverage es i w := by
  have happ := relevantSelectionProbs_append_single es a act i w
  have hnot : ¬ (IsRelevantArrival a i w ∧ 0 < act.d i) := fun h => by
    have := h.2
    linarith
  have happ' : relevantSelectionProbs (es ++ [(a, act)]) i w =
      relevantSelectionProbs es i w := by
    rw [happ, if_neg hnot, List.append_nil]
  simp [exposure, indepCoverage, happ']

lemma condProb_eq_integral_ite {Ω α : Type*} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} (H : Ω → α) (h : α) {E : Set Ω} [DecidablePred (· ∈ E)]
    (hE : MeasurableSet E) :
    condProb μ H h E =
      ∫ ω, (if ω ∈ E then (1 : ℝ) else 0) ∂(ProbabilityTheory.cond μ {ω | H ω = h}) := by
  dsimp [condProb]
  have hind : (fun ω => if ω ∈ E then (1 : ℝ) else 0) = E.indicator (1 : Ω → ℝ) := by
    ext ω
    simp [Set.indicator]
  rw [show (∫ ω, (if ω ∈ E then (1 : ℝ) else 0) ∂(ProbabilityTheory.cond μ {ω | H ω = h})) =
      ∫ ω, E.indicator (1 : Ω → ℝ) ω ∂(ProbabilityTheory.cond μ {ω | H ω = h}) from
        congrArg (integral _) hind,
    integral_indicator_one hE, Measure.real]

lemma condProb_mem_Icc {Ω α : Type*} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (H : Ω → α) (h : α) (E : Set Ω) :
    condProb μ H h E ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [condProb]
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  set S : Set Ω := {ω | H ω = h}
  by_cases hS : μ S = 0
  · have hcond : ProbabilityTheory.cond μ S = 0 := by
      rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr hS, smul_zero]
    simp [hcond]
  · haveI hprob : IsProbabilityMeasure (ProbabilityTheory.cond μ S) :=
      ProbabilityTheory.cond_isProbabilityMeasure_of_finite hS (measure_ne_top μ S)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by
      rw [ENNReal.ofReal_one]
      exact (measure_mono (Set.subset_univ E)).trans_eq measure_univ)

lemma condMean_ae_eq_condExp {Ω α : Type*} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable α] [mα : MeasurableSpace α] [DiscreteMeasurableSpace α]
    {H : Ω → α} (hH : Measurable H)
    {f : Ω → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ ω, |f ω| ≤ C) :
    let mH := MeasurableSpace.comap H mα
    let g : Ω → ℝ := fun ω => ∫ ω', f ω' ∂(ProbabilityTheory.cond μ {ω' | H ω' = H ω})
    (mH ≤ m0) ∧ (Integrable g μ) ∧ (g =ᵐ[μ] μ[f | mH]) := by
  intro mH g
  have hHm0 : mH ≤ m0 := hH.comap_le
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable C (ae_of_all _ fun ω => by
      simpa [Real.norm_eq_abs] using hf_bdd ω)
  let F : α → ℝ := fun a => ∫ ω', f ω' ∂(ProbabilityTheory.cond μ {ω' | H ω' = a})
  have hg_smH : StronglyMeasurable[mH] g := by
    have hF_meas : Measurable F := Measurable.of_discrete
    have hH_mH : Measurable[mH] H := measurable_iff_comap_le.mpr le_rfl
    exact (hF_meas.comp hH_mH).stronglyMeasurable
  have hg_sm0 : StronglyMeasurable[m0] g := hg_smH.mono hHm0
  have hg_bdd : ∀ ω, ‖g ω‖ ≤ C := by
    intro ω
    set S : Set Ω := {ω' | H ω' = H ω}
    by_cases hS : μ S = 0
    · have hcond : ProbabilityTheory.cond μ S = 0 := by
        rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr hS, smul_zero]
      have hg0 : g ω = 0 := by simp [g, S, hcond]
      rw [hg0, norm_zero]
      exact hC
    · haveI : IsProbabilityMeasure (ProbabilityTheory.cond μ S) :=
        ProbabilityTheory.cond_isProbabilityMeasure_of_finite hS (measure_ne_top μ S)
      calc
        ‖g ω‖ = ‖∫ ω', f ω' ∂(ProbabilityTheory.cond μ S)‖ := rfl
        _ ≤ ∫ ω', ‖f ω'‖ ∂(ProbabilityTheory.cond μ S) := norm_integral_le_integral_norm f
        _ ≤ ∫ _ω', C ∂(ProbabilityTheory.cond μ S) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (integrable_const C) (ae_of_all _ fun ω' => ?_)
          simpa [Real.norm_eq_abs] using hf_bdd ω'
        _ = C := by simp
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_sm0.aestronglyMeasurable C (ae_of_all _ hg_bdd)
  have hfiber : ∀ a : α, ∫ ω in {ω | H ω = a}, g ω ∂μ = ∫ ω in {ω | H ω = a}, f ω ∂μ := by
    intro a
    set S : Set Ω := {ω | H ω = a}
    have hS_meas : MeasurableSet[m0] S := hH (MeasurableSet.of_discrete (s := {a}))
    have h_const : Set.EqOn g (fun _ => F a) S := by
      intro ω hω
      simp only [g, F]
      congr 2
      ext ω'
      simp [S] at hω
      simp [hω]
    rw [setIntegral_congr_fun hS_meas h_const, setIntegral_const]
    by_cases hS : μ S = 0
    · have hSreal : μ.real S = 0 := by simp [Measure.real, hS]
      rw [hSreal, zero_smul, Measure.restrict_eq_zero.mpr hS, integral_zero_measure]
    · have hSt : μ S ≠ ⊤ := measure_ne_top μ S
      have hSreal_pos : 0 < μ.real S := ENNReal.toReal_pos hS hSt
      have hcond_def : ProbabilityTheory.cond μ S = (μ S)⁻¹ • μ.restrict S := rfl
      have hF : F a = (μ.real S)⁻¹ * ∫ ω' in S, f ω' ∂μ := by
        change ∫ ω', f ω' ∂(ProbabilityTheory.cond μ S) = _
        rw [hcond_def, integral_smul_measure]
        simp [Measure.real, smul_eq_mul, ENNReal.toReal_inv]
      rw [hF, smul_eq_mul]
      field_simp [hSreal_pos.ne']
  have heq_set : ∀ s : Set Ω, MeasurableSet[mH] s → μ s < ⊤ →
      ∫ ω in s, g ω ∂μ = ∫ ω in s, f ω ∂μ := by
    intro s hs _
    rcases hs with ⟨t, _, rfl⟩
    have h_eq : H ⁻¹' t = ⋃ a : {a : α // a ∈ t}, {ω | H ω = a.1} := by
      ext ω
      simp
    have h_disj : Pairwise (Function.onFun Disjoint fun a : {a : α // a ∈ t} => {ω | H ω = a.1}) := by
      intro a b hab
      refine Set.disjoint_left.mpr fun ω ha hb => ?_
      exact hab (Subtype.ext (ha.symm.trans hb))
    have h_meas : ∀ a : {a : α // a ∈ t}, MeasurableSet[m0] {ω | H ω = a.1} :=
      fun a => hH (MeasurableSet.of_discrete (s := {a.1}))
    have hg_on : IntegrableOn (fun ω => g ω) (⋃ a : {a : α // a ∈ t}, {ω | H ω = a.1}) μ :=
      hg_int.integrableOn
    have hf_on : IntegrableOn (fun ω => f ω) (⋃ a : {a : α // a ∈ t}, {ω | H ω = a.1}) μ :=
      hf_int.integrableOn
    rw [h_eq]
    rw [integral_iUnion h_meas h_disj hg_on, integral_iUnion h_meas h_disj hf_on]
    refine tsum_congr fun a => hfiber a.1
  have hcond : g =ᵐ[μ] μ[f | mH] :=
    ae_eq_condExp_of_forall_setIntegral_eq hHm0 hf_int
      (fun s _ _ => hg_int.integrableOn) heq_set hg_smH.aestronglyMeasurable
  exact ⟨hHm0, hg_int, hcond⟩

lemma base_mean_bounds
    {Ω : Type*} {mπ mH : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hπH : mπ ≤ mH) (hH : mH ≤ m0)
    {v : Ω → ℝ} (hv_ae : v =ᵐ[μ] μ[(0 : Ω → ℝ) | mH]) :
    (1 - Real.exp (-(0 : ℝ)) ≤ 0) ∧
    (∀ᵐ ω ∂μ, (0 : ℝ) ≤ (μ[v | mπ]) ω) ∧
    (∀ᵐ ω ∂μ, (μ[v | mπ]) ω ≤ min 1 (0 : ℝ)) := by
  have hm_zero : μ[v | mπ] =ᵐ[μ] 0 := by
    refine (condExp_congr_ae hv_ae).trans ?_
    refine (condExp_condExp_of_le (m₀ := m0) (μ := μ) hπH hH).trans ?_
    simp
  refine ⟨by norm_num, ?_, ?_⟩
  · filter_upwards [hm_zero] with ω hω
    simp [hω]
  · filter_upwards [hm_zero] with ω hω
    simp [hω]

lemma step_mean_bounds
    {Ω : Type*} {mπ mH mH' : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hπH : mπ ≤ mH) (hH : mH ≤ m0) (hπH' : mπ ≤ mH') (hH' : mH' ≤ m0)
    {indR indR' v v' : Ω → ℝ}
    (hv_ae : v =ᵐ[μ] μ[indR | mH])
    (hv'_ae : v' =ᵐ[μ] μ[indR' | mH'])
    (hintR : Integrable indR μ) (hintR' : Integrable indR' μ)
    (hv'_bdd : ∀ᵐ ω ∂μ, v' ω ≤ 1)
    {q X t σ Q : ℝ}
    (hQ : 1 ≤ Q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hσ : σ = 0 ∨ σ = 1)
    (h_ell : 1 - Real.exp (-q) ≤ X) (hX1 : X ≤ 1)
    (h_lower : ∀ᵐ ω ∂μ, X ≤ (μ[v | mπ]) ω)
    (h_upper : ∀ᵐ ω ∂μ, (μ[v | mπ]) ω ≤ min 1 q)
    (h_step : ∀ᵐ ω ∂μ, σ * t * (1 - v ω) ≤ (μ[indR' - indR | mH]) ω ∧
      (μ[indR' - indR | mH]) ω ≤ σ * t) :
    let q' := min Q (q + σ * t)
    let X' := X + σ * t * (1 - X)
    (1 - Real.exp (-q') ≤ X') ∧
    (∀ᵐ ω ∂μ, X' ≤ (μ[v' | mπ]) ω) ∧
    (∀ᵐ ω ∂μ, (μ[v' | mπ]) ω ≤ min 1 q') := by
  intro q' X'
  have hπ0 : mπ ≤ m0 := hπH.trans hH
  have hm_eq : μ[v | mπ] =ᵐ[μ] μ[indR | mπ] :=
    (condExp_congr_ae hv_ae).trans (condExp_condExp_of_le (m₀ := m0) (μ := μ) hπH hH)
  have hm'_eq : μ[v' | mπ] =ᵐ[μ] μ[indR' | mπ] :=
    (condExp_congr_ae hv'_ae).trans (condExp_condExp_of_le (m₀ := m0) (μ := μ) hπH' hH')
  have h_diff_eq : μ[μ[indR' - indR | mH] | mπ] =ᵐ[μ] μ[v' | mπ] - μ[v | mπ] := by
    refine (condExp_condExp_of_le (m₀ := m0) (μ := μ) hπH hH).trans ?_
    refine (condExp_sub hintR' hintR mπ).trans ?_
    exact hm'_eq.symm.sub hm_eq.symm
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 1 - X' = (1 - σ * t) * (1 - X) := by dsimp [X']; ring
    have h2 : (1 - σ * t) * (1 - X) ≤ Real.exp (-(σ * t)) * Real.exp (-q) :=
      mul_le_mul (Real.one_sub_le_exp_neg (σ * t)) (by linarith) (sub_nonneg.mpr hX1)
        (Real.exp_nonneg _)
    have h3 : Real.exp (-(σ * t)) * Real.exp (-q) = Real.exp (-(q + σ * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (-(q + σ * t)) ≤ Real.exp (-q') :=
      Real.exp_le_exp.mpr (neg_le_neg (min_le_right Q (q + σ * t)))
    linarith
  · have hv_int : Integrable v μ := integrable_condExp.congr hv_ae.symm
    have h_int_lb : Integrable (fun ω => σ * t * (1 - v ω)) μ :=
      ((integrable_const 1).sub hv_int).const_mul (σ * t)
    have h_lb_step : μ[fun ω => σ * t * (1 - v ω) | mπ] ≤ᵐ[μ] μ[μ[indR' - indR | mH] | mπ] :=
      condExp_mono (m := mπ) h_int_lb integrable_condExp (h_step.mono fun ω hω => hω.1)
    have h_lb_lhs : μ[fun ω => σ * t * (1 - v ω) | mπ] =ᵐ[μ]
        fun ω => σ * t * (1 - (μ[v | mπ]) ω) := by
      have hsmul : μ[(σ * t) • (fun ω => 1 - v ω) | mπ] =ᵐ[μ] (σ * t) • μ[fun ω => 1 - v ω | mπ] :=
        condExp_smul (σ * t) (fun ω => 1 - v ω) mπ
      have hsub : μ[(fun _ : Ω => (1 : ℝ)) - v | mπ] =ᵐ[μ] μ[(fun _ : Ω => (1 : ℝ)) | mπ] - μ[v | mπ] :=
        condExp_sub (integrable_const (1 : ℝ)) hv_int mπ
      have hc : μ[fun _ : Ω => (1 : ℝ) | mπ] = fun _ => (1 : ℝ) := condExp_const hπ0 (1 : ℝ)
      filter_upwards [hsmul, hsub] with ω h1 h2
      change (μ[(σ * t) • (fun ω => 1 - v ω) | mπ]) ω = σ * t * (1 - (μ[v | mπ]) ω)
      rw [h1, Pi.smul_apply, smul_eq_mul]
      have h2' : (μ[fun ω => 1 - v ω | mπ]) ω = 1 - (μ[v | mπ]) ω := by
        simpa [hc] using h2
      rw [h2']
    have hσt0 : 0 ≤ σ * t := by rcases hσ with rfl | rfl <;> linarith
    have hσt1 : σ * t ≤ 1 := by rcases hσ with rfl | rfl <;> linarith
    filter_upwards [h_lower, h_diff_eq, h_lb_step, h_lb_lhs] with ω hX_le hdeq hlb hlhs
    have h_mono : X + σ * t * (1 - X) ≤ (μ[v | mπ]) ω + σ * t * (1 - (μ[v | mπ]) ω) := by
      nlinarith
    have h_m_lb : (μ[v | mπ]) ω + σ * t * (1 - (μ[v | mπ]) ω) ≤ (μ[v' | mπ]) ω := by
      have : σ * t * (1 - (μ[v | mπ]) ω) ≤ (μ[v' | mπ]) ω - (μ[v | mπ]) ω := by
        simpa [hlhs, hdeq, Pi.sub_apply] using hlb
      linarith
    exact h_mono.trans h_m_lb
  · have h_ub_step : μ[μ[indR' - indR | mH] | mπ] ≤ᵐ[μ] μ[fun _ : Ω => σ * t | mπ] :=
      condExp_mono (m := mπ) integrable_condExp (integrable_const _) (h_step.mono fun ω hω => hω.2)
    have hv'_int : Integrable v' μ := integrable_condExp.congr hv'_ae.symm
    have hm'_le_1 : ∀ᵐ ω ∂μ, (μ[v' | mπ]) ω ≤ 1 := by
      have h1 : μ[v' | mπ] ≤ᵐ[μ] μ[fun _ : Ω => (1 : ℝ) | mπ] :=
        condExp_mono (m := mπ) hv'_int (integrable_const (1 : ℝ)) hv'_bdd
      filter_upwards [h1] with ω hω
      simpa [condExp_const hπ0] using hω
    filter_upwards [h_upper, h_diff_eq, h_ub_step, hm'_le_1] with ω hm_ub hdeq hub hm1
    have h_diff_ub : (μ[v' | mπ]) ω - (μ[v | mπ]) ω ≤ σ * t := by
      have : (μ[μ[indR' - indR | mH] | mπ]) ω ≤ σ * t := by
        simpa [condExp_const hπ0] using hub
      simpa [hdeq, Pi.sub_apply] using this
    have hm'_le_qt : (μ[v' | mπ]) ω ≤ q + σ * t := by
      have : (μ[v | mπ]) ω ≤ q := hm_ub.trans (min_le_right 1 q)
      linarith
    have hmin_eq : min 1 q' = min 1 (q + σ * t) := by
      dsimp [q']
      rw [← min_assoc, min_eq_left hQ]
    rw [hmin_eq]
    exact le_min hm1 hm'_le_qt

lemma cond_prod_univ {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω₁) [SFinite μ] (ν : Measure Ω₂) [IsProbabilityMeasure ν] (S : Set Ω₁) :
    ProbabilityTheory.cond (μ.prod ν) (S ×ˢ Set.univ) = (ProbabilityTheory.cond μ S).prod ν := by
  change ((μ.prod ν) (S ×ˢ Set.univ))⁻¹ • (μ.prod ν).restrict (S ×ˢ Set.univ) =
    ((μ S)⁻¹ • μ.restrict S).prod ν
  have hprod_meas : (μ.prod ν) (S ×ˢ Set.univ) = μ S := by
    rw [Measure.prod_prod, measure_univ, mul_one]
  have hrestrict : (μ.prod ν).restrict (S ×ˢ Set.univ) = (μ.restrict S).prod ν := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hprod_meas, hrestrict, ← Measure.prod_smul_left]

lemma cond_prod_apply_fst {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω₁) [SFinite μ] (ν : Measure Ω₂) [IsProbabilityMeasure ν]
    (H : Ω₁ → α) (h : α) (E : Set Ω₁) :
    condProb (μ.prod ν) (fun p : Ω₁ × Ω₂ => H p.1) h {p : Ω₁ × Ω₂ | p.1 ∈ E} =
      condProb μ H h E := by
  dsimp [condProb]
  have hset : {p : Ω₁ × Ω₂ | H p.1 = h} = {ω | H ω = h} ×ˢ Set.univ := by
    ext p
    simp
  have hEset : {p : Ω₁ × Ω₂ | p.1 ∈ E} = E ×ˢ Set.univ := by
    ext p
    simp
  rw [hset, hEset, cond_prod_univ, Measure.prod_prod, measure_univ, mul_one]

lemma integral_cond_prod_fst {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω₁) [IsProbabilityMeasure μ] (ν : Measure Ω₂) [IsProbabilityMeasure ν]
    (H : Ω₁ → α) (h : α) (f : Ω₁ → ℝ) (hf : Integrable f (ProbabilityTheory.cond μ {ω | H ω = h})) :
    (∫ p : Ω₁ × Ω₂, f p.1 ∂(ProbabilityTheory.cond (μ.prod ν) {p | H p.1 = h})) =
      ∫ ω, f ω ∂(ProbabilityTheory.cond μ {ω | H ω = h}) := by
  have hset : {p : Ω₁ × Ω₂ | H p.1 = h} = {ω | H ω = h} ×ˢ Set.univ := by
    ext p
    simp
  rw [hset, cond_prod_univ]
  haveI : IsFiniteMeasure (ProbabilityTheory.cond μ {ω | H ω = h}) := by
    by_cases hS : μ {ω | H ω = h} = 0
    · rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr hS, smul_zero]
      infer_instance
    · haveI := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hS (measure_ne_top μ _)
      infer_instance
  have hf_prod : Integrable (fun p : Ω₁ × Ω₂ => f p.1) ((ProbabilityTheory.cond μ {ω | H ω = h}).prod ν) :=
    hf.comp_fst ν
  rw [integral_prod _ hf_prod]
  simp [integral_const]



lemma keyClassOfKey_measurable : Measurable keyClassOfKey := by
  unfold keyClassOfKey
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact measurable_const

lemma orderIso_fin_unique {N : ℕ} (e : Fin N ≃o Fin N) : e = OrderIso.refl (Fin N) := by
  have hle : ∀ (f : Fin N ≃o Fin N) (k : ℕ) (hk : k < N), k ≤ (f ⟨k, hk⟩).val := by
    intro f k hk
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_contra hlt
      have hfk : (f ⟨k, hk⟩).val < k := Nat.lt_of_not_le hlt
      have h1 : (f ⟨k, hk⟩).val ≤ (f (f ⟨k, hk⟩)).val := ih _ hfk (f ⟨k, hk⟩).isLt
      have hlt_fin : f ⟨k, hk⟩ < ⟨k, hk⟩ := hfk
      have h2 : f (f ⟨k, hk⟩) < f ⟨k, hk⟩ := f.strictMono hlt_fin
      have h2' : (f (f ⟨k, hk⟩)).val < (f ⟨k, hk⟩).val := h2
      omega
  ext k
  have h1 : k.val ≤ (e k).val := hle e k.val k.isLt
  have h2 : (e k).val ≤ (e.symm (e k)).val := hle e.symm (e k).val (e k).isLt
  rw [e.symm_apply_apply] at h2
  exact le_antisymm h2 h1

lemma permanentOrderOfKeys_eq_iff {V : Type*} [Fintype V] (θ : V → ℝ) (π : PermanentOrder V) :
    permanentOrderOfKeys θ = π ↔
      (∀ i : V, keyClassOfKey (θ i) = π.keyClass i) ∧
      (∀ u v : V, π.rank u < π.rank v ↔
        (toLex (θ u, Fintype.equivFin V u) : Lex (ℝ × Fin (Fintype.card V))) <
          toLex (θ v, Fintype.equivFin V v)) := by
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let f : V → Lex (ℝ × Fin (Fintype.card V)) := fun v => toLex (θ v, e₀ v)
  have h_inj : Function.Injective f := fun a b hab => by
    have h1 : (θ a, e₀ a) = (θ b, e₀ b) := ofLex.injective hab
    exact e₀.injective (Prod.ext_iff.mp h1).2
  letI : LinearOrder V := LinearOrder.lift' f h_inj
  let iso : Fin (Fintype.card V) ≃o V := monoEquivOfFin V rfl
  constructor
  · intro h
    subst h
    refine ⟨fun i => rfl, fun u v => ?_⟩
    change iso.toEquiv.symm u < iso.toEquiv.symm v ↔ f u < f v
    have h1 : iso.toEquiv.symm u < iso.toEquiv.symm v ↔ u < v := iso.symm.lt_iff_lt
    exact h1.trans Iff.rfl
  · rintro ⟨hcls, hord⟩
    have hkey : (permanentOrderOfKeys θ).keyClass = π.keyClass := funext hcls
    let g : Fin (Fintype.card V) ≃o V :=
      { toEquiv := π.rank.symm
        map_rel_iff' := by
          intro a b
          change (f (π.rank.symm a) ≤ f (π.rank.symm b)) ↔ a ≤ b
          constructor
          · intro hfab
            by_contra hnot
            have hba : b < a := lt_of_not_ge hnot
            have hlt : π.rank (π.rank.symm b) < π.rank (π.rank.symm a) := by simpa using hba
            have hflt := (hord (π.rank.symm b) (π.rank.symm a)).mp hlt
            exact absurd hfab (not_le_of_gt hflt)
          · intro hab
            rcases eq_or_lt_of_le hab with rfl | hlt
            · exact le_rfl
            · have hlt' : π.rank (π.rank.symm a) < π.rank (π.rank.symm b) := by simpa using hlt
              exact ((hord (π.rank.symm a) (π.rank.symm b)).mp hlt').le }
    have hauto : g.trans iso.symm = OrderIso.refl (Fin (Fintype.card V)) :=
      orderIso_fin_unique (g.trans iso.symm)
    have hrank : (permanentOrderOfKeys θ).rank = π.rank := by
      apply Equiv.ext
      intro u
      have hu : iso.symm (g (π.rank u)) = π.rank u := by
        simpa [OrderIso.trans_apply] using
          congrArg (fun e : Fin (Fintype.card V) ≃o Fin (Fintype.card V) => e (π.rank u)) hauto
      have hgu : g (π.rank u) = u := π.rank.symm_apply_apply u
      rw [hgu] at hu
      exact hu
    exact (PermanentOrder.equivSubtype V).injective (Subtype.ext (Prod.ext hrank hkey))

lemma measurable_permanentOrderOfKeys (V : Type*) [Fintype V] :
    Measurable (permanentOrderOfKeys : (V → ℝ) → PermanentOrder V) := by
  classical
  suffices hsing : ∀ π : PermanentOrder V,
      MeasurableSet ((permanentOrderOfKeys : (V → ℝ) → PermanentOrder V) ⁻¹' {π}) from
    measurable_to_countable fun θ₀ => hsing (permanentOrderOfKeys θ₀)
  intro π
  have hpre : (permanentOrderOfKeys : (V → ℝ) → PermanentOrder V) ⁻¹' {π} =
      (⋂ i : V, {θ : V → ℝ | keyClassOfKey (θ i) = π.keyClass i}) ∩
      (⋂ u : V, ⋂ v : V,
        if π.rank u < π.rank v then
          {θ : V → ℝ | θ u < θ v ∨ (θ u = θ v ∧ Fintype.equivFin V u < Fintype.equivFin V v)}
        else
          {θ : V → ℝ | ¬ (θ u < θ v ∨ (θ u = θ v ∧ Fintype.equivFin V u < Fintype.equivFin V v))}) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, permanentOrderOfKeys_eq_iff,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun u v => ?_⟩
      split_ifs with hlt
      · have := (h2 u v).mp hlt
        simpa [Prod.Lex.lt_iff] using this
      · intro hlex
        apply hlt
        exact (h2 u v).mpr (by simpa [Prod.Lex.lt_iff] using hlex)
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun u v => ?_⟩
      have huv := h2 u v
      split_ifs at huv with hlt
      · exact ⟨fun _ => by simpa [Prod.Lex.lt_iff] using huv, fun _ => hlt⟩
      · constructor
        · intro h
          exact absurd h hlt
        · intro hlex
          exfalso
          apply huv
          simpa [Prod.Lex.lt_iff] using hlex
  rw [hpre]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun i => ?_
    exact (keyClassOfKey_measurable.comp (measurable_pi_apply i)) (measurableSet_singleton _)
  · refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_
    have hlt_m : MeasurableSet {θ : V → ℝ | θ u < θ v} :=
      measurableSet_lt (measurable_pi_apply u) (measurable_pi_apply v)
    have heq_m : MeasurableSet {θ : V → ℝ | θ u = θ v} :=
      measurableSet_eq_fun (measurable_pi_apply u) (measurable_pi_apply v)
    have hset : MeasurableSet {θ : V → ℝ | θ u < θ v ∨ (θ u = θ v ∧ Fintype.equivFin V u < Fintype.equivFin V v)} := by
      by_cases h : Fintype.equivFin V u < Fintype.equivFin V v
      · simp only [h, and_true]
        exact hlt_m.union heq_m
      · simp only [h, and_false, or_false]
        exact hlt_m
    split_ifs
    · exact hset
    · exact hset.compl

private noncomputable def keyBinLeft : KeyClass → ℝ
  | 0 => 0
  | 1 => 9 / 100
  | 2 => 24 / 100
  | 3 => 1 / 2

private noncomputable def keyBinRight : KeyClass → ℝ
  | 0 => 9 / 100
  | 1 => 24 / 100
  | 2 => 1 / 2
  | 3 => 1

private lemma keyBin_props (c : KeyClass) :
    0 ≤ keyBinLeft c ∧ keyBinLeft c < keyBinRight c ∧ keyBinRight c ≤ 1 ∧
      ∀ x ∈ Set.Ioo (keyBinLeft c) (keyBinRight c), keyClassOfKey x = c := by
  fin_cases c <;> simp only [keyBinLeft, keyBinRight, Set.mem_Ioo, keyClassOfKey]
  · refine ⟨le_rfl, by norm_num, by norm_num, fun x ⟨hx0, hx1⟩ => ?_⟩
    rw [if_pos hx1]; rfl
  · refine ⟨by norm_num, by norm_num, by norm_num, fun x ⟨hx0, hx1⟩ => ?_⟩
    rw [if_neg (not_lt_of_ge hx0.le), if_pos hx1]; rfl
  · refine ⟨by norm_num, by norm_num, by norm_num, fun x ⟨hx0, hx1⟩ => ?_⟩
    rw [if_neg (by linarith), if_neg (not_lt_of_ge hx0.le), if_pos hx1]; rfl
  · refine ⟨by norm_num, by norm_num, le_rfl, fun x ⟨hx0, hx1⟩ => ?_⟩
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_lt_of_ge hx0.le)]; rfl

private lemma keyBin_mono {c1 c2 : KeyClass} (h : c1 < c2) :
    keyBinRight c1 ≤ keyBinLeft c2 := by
  fin_cases c1 <;> fin_cases c2 <;>
    first | exact absurd h (by decide) | (simp only [keyBinLeft, keyBinRight]; try norm_num)

lemma keyMeasure_permanentOrderOfKeys_ne_zero (V : Type*) [Fintype V] [Nonempty V]
    (π : PermanentOrder V) :
    keyMeasure V {θ : V → ℝ | permanentOrderOfKeys θ = π} ≠ 0 := by
  have hN : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let l : V → ℝ := fun v =>
    keyBinLeft (π.keyClass v) +
      ((π.rank v).val : ℝ) / (Fintype.card V : ℝ) *
        (keyBinRight (π.keyClass v) - keyBinLeft (π.keyClass v))
  let u : V → ℝ := fun v =>
    keyBinLeft (π.keyClass v) +
      (((π.rank v).val + 1 : ℕ) : ℝ) / (Fintype.card V : ℝ) *
        (keyBinRight (π.keyClass v) - keyBinLeft (π.keyClass v))
  have hbounds : ∀ v : V, keyBinLeft (π.keyClass v) ≤ l v ∧ l v < u v ∧
      u v ≤ keyBinRight (π.keyClass v) := by
    intro v
    obtain ⟨_, hlr, _, _⟩ := keyBin_props (π.keyClass v)
    have hdiff : 0 < keyBinRight (π.keyClass v) - keyBinLeft (π.keyClass v) := sub_pos.mpr hlr
    have hr0 : (0 : ℝ) ≤ (π.rank v).val := Nat.cast_nonneg _
    have hr1 : (((π.rank v).val + 1 : ℕ) : ℝ) ≤ Fintype.card V := by
      exact_mod_cast (π.rank v).isLt
    have hlt_frac : ((π.rank v).val : ℝ) / (Fintype.card V : ℝ) <
        (((π.rank v).val + 1 : ℕ) : ℝ) / (Fintype.card V : ℝ) := by
      apply div_lt_div_of_pos_right _ hN
      exact_mod_cast Nat.lt_succ_self _
    have h0_le : 0 ≤ ((π.rank v).val : ℝ) / (Fintype.card V : ℝ) := div_nonneg hr0 hN.le
    have h_le1 : (((π.rank v).val + 1 : ℕ) : ℝ) / (Fintype.card V : ℝ) ≤ 1 :=
      (div_le_one hN).mpr hr1
    refine ⟨?_, ?_, ?_⟩
    · dsimp [l]
      nlinarith
    · dsimp [l, u]
      nlinarith
    · dsimp [u]
      nlinarith
  let I : V → Set ℝ := fun v => Set.Ioo (l v) (u v)
  have hsub : Set.univ.pi I ⊆ {θ : V → ℝ | permanentOrderOfKeys θ = π} := by
    intro θ hθ
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, I, Set.mem_Ioo] at hθ
    rw [Set.mem_setOf_eq, permanentOrderOfKeys_eq_iff]
    constructor
    · intro v
      obtain ⟨_, _, _, hcls⟩ := keyBin_props (π.keyClass v)
      obtain ⟨hl0, _, hu1⟩ := hbounds v
      exact hcls (θ v) ⟨lt_of_le_of_lt hl0 (hθ v).1, lt_of_lt_of_le (hθ v).2 hu1⟩
    · intro x y
      constructor
      · intro hxy
        have hcls : π.keyClass x ≤ π.keyClass y := π.mono hxy
        have hθxy : θ x < θ y := by
          rcases eq_or_lt_of_le hcls with heq | hlt
          · have hux_ly : u x ≤ l y := by
              have hxy_val : (π.rank x).val + 1 ≤ (π.rank y).val := hxy
              have hxy_cast : (((π.rank x).val + 1 : ℕ) : ℝ) ≤ ((π.rank y).val : ℝ) := by
                exact_mod_cast hxy_val
              dsimp [u, l]
              rw [heq]
              obtain ⟨_, hlr, _, _⟩ := keyBin_props (π.keyClass y)
              have hdiff : 0 < keyBinRight (π.keyClass y) - keyBinLeft (π.keyClass y) :=
                sub_pos.mpr hlr
              have hdiv : (((π.rank x).val + 1 : ℕ) : ℝ) / (Fintype.card V : ℝ) ≤
                  ((π.rank y).val : ℝ) / (Fintype.card V : ℝ) :=
                div_le_div_of_nonneg_right hxy_cast hN.le
              nlinarith
            exact (hθ x).2.trans_le (hux_ly.trans (hθ y).1.le)
          · have hbx_ay : keyBinRight (π.keyClass x) ≤ keyBinLeft (π.keyClass y) :=
              keyBin_mono hlt
            obtain ⟨_, _, hux⟩ := hbounds x
            obtain ⟨hly, _, _⟩ := hbounds y
            exact (hθ x).2.trans_le (hux.trans (hbx_ay.trans (hly.trans (hθ y).1.le)))
        exact Prod.Lex.lt_iff.mpr (Or.inl hθxy)
      · intro hlex
        by_contra hnot
        rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hyx
        · have hxy : x = y := π.rank.injective heq.symm
          subst hxy
          exact lt_irrefl _ hlex
        · have hyx' : π.rank y < π.rank x := hyx
          have hcls : π.keyClass y ≤ π.keyClass x := π.mono hyx'
          have hθyx : θ y < θ x := by
            rcases eq_or_lt_of_le hcls with heq | hlt
            · have huy_lx : u y ≤ l x := by
                have hyx_val : (π.rank y).val + 1 ≤ (π.rank x).val := hyx'
                have hyx_cast : (((π.rank y).val + 1 : ℕ) : ℝ) ≤ ((π.rank x).val : ℝ) := by
                  exact_mod_cast hyx_val
                dsimp [u, l]
                rw [heq]
                obtain ⟨_, hlr, _, _⟩ := keyBin_props (π.keyClass x)
                have hdiff : 0 < keyBinRight (π.keyClass x) - keyBinLeft (π.keyClass x) :=
                  sub_pos.mpr hlr
                have hdiv : (((π.rank y).val + 1 : ℕ) : ℝ) / (Fintype.card V : ℝ) ≤
                    ((π.rank x).val : ℝ) / (Fintype.card V : ℝ) :=
                  div_le_div_of_nonneg_right hyx_cast hN.le
                nlinarith
              exact (hθ y).2.trans_le (huy_lx.trans (hθ x).1.le)
            · have hby_ax : keyBinRight (π.keyClass y) ≤ keyBinLeft (π.keyClass x) :=
                keyBin_mono hlt
              obtain ⟨_, _, huy⟩ := hbounds y
              obtain ⟨hlx, _, _⟩ := hbounds x
              exact (hθ y).2.trans_le (huy.trans (hby_ax.trans (hlx.trans (hθ x).1.le)))
          simp only [Prod.Lex.lt_iff, ofLex_toLex] at hlex
          rcases hlex with hlt | ⟨heq, _⟩ <;> linarith
  haveI : IsProbabilityMeasure uniformUnitMeasure := by
    refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_ <;> simp [Real.volume_Icc]
  have hpi_pos : 0 < keyMeasure V (Set.univ.pi I) := by
    unfold keyMeasure
    rw [Measure.pi_pi]
    rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro v _
    apply ne_of_gt
    unfold uniformUnitMeasure
    rw [ProbabilityTheory.cond_apply measurableSet_Icc]
    have hvol1 : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
    obtain ⟨hl0, hlu, hu1⟩ := hbounds v
    obtain ⟨hbin0, _, hbin1, _⟩ := keyBin_props (π.keyClass v)
    have hIsub : Set.Icc (0 : ℝ) 1 ∩ I v = I v := by
      rw [Set.inter_eq_right]
      intro x hx
      exact ⟨hbin0.trans (hl0.trans hx.1.le), hx.2.le.trans (hu1.trans hbin1)⟩
    rw [hvol1, inv_one, one_mul, hIsub]
    dsimp [I]
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlu)
  exact ne_of_gt (lt_of_lt_of_le hpi_pos (measure_mono hsub))



scoped instance instFiniteStepRecord (n : ℕ) : Finite (StepRecord n) :=
  Finite.of_equiv _ (StepRecord.equivProd n).symm

scoped instance instCountableVertexRecord (n : ℕ) : Countable (VertexRecord n) :=
  Countable.of_equiv _ (VertexRecord.equivProd n).symm

lemma isProbabilityMeasure_uniformUnitMeasure : IsProbabilityMeasure uniformUnitMeasure := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_ <;>
    simp [Real.volume_Icc]

lemma isProbabilityMeasure_keyMeasure (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasure V) := by
  haveI := isProbabilityMeasure_uniformUnitMeasure
  dsimp [keyMeasure]
  infer_instance

lemma measurable_comp_countable {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Countable α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ]
    {H : Ω → α} (hH : Measurable H) {X : Ω → β} (hX : Measurable X)
    {F : α → β → γ} (hF : ∀ a, Measurable (F a)) :
    Measurable (fun ω => F (H ω) (X ω)) := by
  intro s hs
  have heq : (fun ω => F (H ω) (X ω)) ⁻¹' s =
      ⋃ a : α, (H ⁻¹' {a}) ∩ (X ⁻¹' (F a ⁻¹' s)) := by
    ext ω
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun a => (hH MeasurableSet.of_discrete).inter (hX (hF a hs))

lemma measurable_comp_finset {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {R : Ω → ℝ} (hR : Measurable R) {S : Finset ℝ} (hS : ∀ ω, R ω ∈ S)
    (g : ℝ → β) : Measurable (fun ω => g (R ω)) := by
  classical
  intro s _
  have heq : (fun ω => g (R ω)) ⁻¹' s =
      ⋃ r ∈ S, if g r ∈ s then R ⁻¹' {r} else ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro hω
      refine ⟨R ω, hS ω, ?_⟩
      rw [if_pos hω]
      rfl
    · rintro ⟨r, _, hr⟩
      by_cases hgr : g r ∈ s
      · rw [if_pos hgr] at hr
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hr
        rwa [hr]
      · rw [if_neg hgr] at hr
        exact False.elim hr
  rw [heq]
  refine S.measurableSet_biUnion fun r _ => ?_
  by_cases hgr : g r ∈ s
  · rw [if_pos hgr]
    exact hR (measurableSet_singleton r)
  · rw [if_neg hgr]
    exact MeasurableSet.empty

structure RunInv (n : ℕ) (st : SelectionState n) : Prop where
  meas_order : @Measurable _ _ st.instMeasurableSpace _ st.order
  meas_value : ∀ i : Option (Fin n),
    @Measurable _ _ st.instMeasurableSpace _ (fun ω => st.value ω i)
  meas_record : ∀ i : Option (Fin n),
    @Measurable _ _ st.instMeasurableSpace _ (fun ω => st.record ω i)
  value_fin : ∃ S : Finset ℝ, ∀ (ω : st.Ω) (i : Option (Fin n)), st.value ω i ∈ S
  order_eq : ∀ (ω : st.Ω) (i : Option (Fin n)), (st.record ω i).order = st.order ω
  order_pos : ∀ π : PermanentOrder (Option (Fin n)), st.μ {ω | st.order ω = π} ≠ 0

lemma runInv_init (n : ℕ) : RunInv n (alg1Init n) where
  meas_order := measurable_permanentOrderOfKeys (Option (Fin n))
  meas_value _ := measurable_const
  meas_record _ :=
    (Measurable.of_discrete (f := initRecord (n := n))).comp
      (measurable_permanentOrderOfKeys (Option (Fin n)))
  value_fin := ⟨{0}, fun _ _ => by simp [alg1Init]⟩
  order_eq _ _ := rfl
  order_pos π := keyMeasure_permanentOrderOfKeys_ne_zero (Option (Fin n)) π

lemma runInv_step {n : ℕ} {st : SelectionState n} (h : RunInv n st)
    (a : Arrival n) (act : SelectionAction n) :
    RunInv n (alg1Step st a act) := by
  classical
  letI : MeasurableSpace st.Ω := st.instMeasurableSpace
  letI : IsProbabilityMeasure st.μ := st.isProbabilityMeasure
  letI : IsProbabilityMeasure (keyMeasure (Option (Fin n))) :=
    isProbabilityMeasure_keyMeasure (Option (Fin n))
  let Ω' := st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ))
  obtain ⟨S, hS⟩ := h.value_fin
  have hord' : Measurable (fun p : Ω' => st.order p.1) :=
    h.meas_order.comp measurable_fst
  have hbit_true : ∀ i : Option (Fin n),
      MeasurableSet {p : Ω' | alg1EntryBit st act p.1 p.2.1 p.2.2 i = true} := by
    intro i
    by_cases hd : 0 < act.d i
    · have hf1 : Measurable (fun ω : st.Ω =>
          condProb st.μ (fun ω' => st.record ω' i) (st.record ω i)
            {ω' | st.value ω' i < st.value ω i}) :=
        measurable_comp_countable (h.meas_record i) measurable_id
          (F := fun rc ω => condProb st.μ (fun ω' => st.record ω' i) rc
            {ω' | st.value ω' i < st.value ω i})
          (fun rc => measurable_comp_finset (h.meas_value i) (fun ω => hS ω i)
            (fun r => condProb st.μ (fun ω' => st.record ω' i) rc {ω' | st.value ω' i < r}))
      have hf2 : Measurable (fun ω : st.Ω =>
          condProb st.μ (fun ω' => st.record ω' i) (st.record ω i)
            {ω' | st.value ω' i = st.value ω i}) :=
        measurable_comp_countable (h.meas_record i) measurable_id
          (F := fun rc ω => condProb st.μ (fun ω' => st.record ω' i) rc
            {ω' | st.value ω' i = st.value ω i})
          (fun rc => measurable_comp_finset (h.meas_value i) (fun ω => hS ω i)
            (fun r => condProb st.μ (fun ω' => st.record ω' i) rc {ω' | st.value ω' i = r}))
      have hξ : Measurable (fun p : Ω' => p.2.1 i) :=
        (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
      have hζ : Measurable (fun p : Ω' => p.2.2 i) :=
        (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
      have hU : Measurable (fun p : Ω' => st.condQuantile i p.1 (p.2.1 i)) :=
        (hf1.comp measurable_fst).add (hξ.mul (hf2.comp measurable_fst))
      have hderiv : Measurable (fun p : Ω' =>
          deriv (act.Z i (st.order p.1)) (st.condQuantile i p.1 (p.2.1 i))) :=
        measurable_comp_countable hord' hU (F := fun π u => deriv (act.Z i π) u)
          (fun π => measurable_deriv (act.Z i π))
      have hy : Measurable (fun p : Ω' => alg1PredMass act.d (st.order p.1) i + act.d i) :=
        (Measurable.of_discrete (f := fun π => alg1PredMass act.d π i + act.d i)).comp hord'
      have heq : {p : Ω' | alg1EntryBit st act p.1 p.2.1 p.2.2 i = true} =
          {p : Ω' | p.2.2 i <
            deriv (act.Z i (st.order p.1)) (st.condQuantile i p.1 (p.2.1 i)) /
              (alg1PredMass act.d (st.order p.1) i + act.d i)} := by
        ext p
        simp only [Set.mem_setOf_eq, alg1EntryBit, if_pos hd]
        by_cases hlt : p.2.2 i <
            deriv (act.Z i (st.order p.1)) (st.condQuantile i p.1 (p.2.1 i)) /
              (alg1PredMass act.d (st.order p.1) i + act.d i) <;> simp [hlt]
      rw [heq]
      exact measurableSet_lt hζ (hderiv.div hy)
    · have heq : {p : Ω' | alg1EntryBit st act p.1 p.2.1 p.2.2 i = true} = ∅ := by
        ext p
        simp [alg1EntryBit, hd]
      rw [heq]
      exact MeasurableSet.empty
  have hbit_eq : ∀ (i : Option (Fin n)) (b : Bool),
      MeasurableSet {p : Ω' | alg1EntryBit st act p.1 p.2.1 p.2.2 i = b} := by
    intro i b
    cases b
    · have heq : {p : Ω' | alg1EntryBit st act p.1 p.2.1 p.2.2 i = false} =
          {p : Ω' | alg1EntryBit st act p.1 p.2.1 p.2.2 i = true}ᶜ := by
        ext p; simp
      rw [heq]
      exact (hbit_true i).compl
    · exact hbit_true i
  have hχ_eq : ∀ c : Option (Fin n) → Bool,
      MeasurableSet {p : Ω' | alg1EntryBit st act p.1 p.2.1 p.2.2 = c} := by
    intro c
    have heq : {p : Ω' | alg1EntryBit st act p.1 p.2.1 p.2.2 = c} =
        ⋂ j : Option (Fin n), {p : Ω' | alg1EntryBit st act p.1 p.2.1 p.2.2 j = c j} := by
      ext p; simp [funext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun j => hbit_eq j (c j)
  let winnerOf : PermanentOrder (Option (Fin n)) → (Option (Fin n) → Bool) →
      Option (Option (Fin n)) :=
    fun π χ => π.scanOrder.foldl (fun cur j => if χ j then some j else cur) none
  have hJ_eq : ∀ i : Option (Fin n),
      MeasurableSet {p : Ω' | alg1Winner st act p.1 p.2.1 p.2.2 = some i} := by
    intro i
    have heq : {p : Ω' | alg1Winner st act p.1 p.2.1 p.2.2 = some i} =
        ⋃ π : PermanentOrder (Option (Fin n)), ⋃ c : Option (Fin n) → Bool,
          if winnerOf π c = some i then
            {p : Ω' | st.order p.1 = π} ∩
              {p : Ω' | alg1EntryBit st act p.1 p.2.1 p.2.2 = c}
          else ∅ := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · intro hp
        refine ⟨st.order p.1, alg1EntryBit st act p.1 p.2.1 p.2.2, ?_⟩
        have hw : winnerOf (st.order p.1) (alg1EntryBit st act p.1 p.2.1 p.2.2) = some i := hp
        rw [if_pos hw]
        exact ⟨rfl, rfl⟩
      · rintro ⟨π, c, hpc⟩
        by_cases hw : winnerOf π c = some i
        · rw [if_pos hw] at hpc
          rcases hpc with ⟨hπ, hc⟩
          simp only [Set.mem_setOf_eq] at hπ hc
          change winnerOf (st.order p.1) (alg1EntryBit st act p.1 p.2.1 p.2.2) = some i
          rw [hπ, hc]
          exact hw
        · rw [if_neg hw] at hpc
          exact False.elim hpc
    rw [heq]
    refine MeasurableSet.iUnion fun π => MeasurableSet.iUnion fun c => ?_
    by_cases hw : winnerOf π c = some i
    · rw [if_pos hw]
      exact (hord' (MeasurableSet.of_discrete (s := {π}))).inter (hχ_eq c)
    · rw [if_neg hw]
      exact MeasurableSet.empty
  refine
    { meas_order := hord'
      meas_value := fun i => ?_
      meas_record := fun i => ?_
      value_fin := ?_
      order_eq := fun p i => h.order_eq p.1 i
      order_pos := fun π => ?_ }
  · dsimp only [alg1Step]
    exact Measurable.ite (hJ_eq i)
      (((h.meas_value i).comp measurable_fst).max measurable_const)
      ((h.meas_value i).comp measurable_fst)
  · let recOf : VertexRecord n → PermanentOrder (Option (Fin n)) →
        (Option (Fin n) → Bool) → VertexRecord n :=
      fun r π χ =>
        ⟨r.order, r.steps ++ [⟨alg1EntryBefore π χ i, alg1EarlierWinner π (winnerOf π χ) i⟩]⟩
    have hrec_fst : Measurable (fun p : Ω' => st.record p.1 i) :=
      (h.meas_record i).comp measurable_fst
    intro s _
    have heq : (fun p : Ω' => (alg1Step st a act).record p i) ⁻¹' s =
        ⋃ r : VertexRecord n, ⋃ π : PermanentOrder (Option (Fin n)),
          ⋃ c : Option (Fin n) → Bool,
            if recOf r π c ∈ s then
              {p : Ω' | st.record p.1 i = r} ∩
                ({p : Ω' | st.order p.1 = π} ∩
                  {p : Ω' | alg1EntryBit st act p.1 p.2.1 p.2.2 = c})
            else ∅ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_iUnion]
      constructor
      · intro hp
        refine ⟨st.record p.1 i, st.order p.1, alg1EntryBit st act p.1 p.2.1 p.2.2, ?_⟩
        have hmem : recOf (st.record p.1 i) (st.order p.1)
            (alg1EntryBit st act p.1 p.2.1 p.2.2) ∈ s := hp
        rw [if_pos hmem]
        exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨r, π, c, hpc⟩
        by_cases hmem : recOf r π c ∈ s
        · rw [if_pos hmem] at hpc
          rcases hpc with ⟨hr, hπ, hc⟩
          simp only [Set.mem_setOf_eq] at hr hπ hc
          change recOf (st.record p.1 i) (st.order p.1)
            (alg1EntryBit st act p.1 p.2.1 p.2.2) ∈ s
          rw [hr, hπ, hc]
          exact hmem
        · rw [if_neg hmem] at hpc
          exact False.elim hpc
    change MeasurableSet ((fun p : Ω' => (alg1Step st a act).record p i) ⁻¹' s)
    rw [heq]
    refine MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun π =>
      MeasurableSet.iUnion fun c => ?_
    by_cases hmem : recOf r π c ∈ s
    · rw [if_pos hmem]
      exact (hrec_fst (MeasurableSet.of_discrete (s := {r}))).inter
        ((hord' (MeasurableSet.of_discrete (s := {π}))).inter (hχ_eq c))
    · rw [if_neg hmem]
      exact MeasurableSet.empty
  · refine ⟨S ∪ Finset.univ.image (vertexWeight a), fun p i => ?_⟩
    dsimp only [alg1Step]
    split_ifs
    · rcases max_choice (st.value p.1 i) (vertexWeight a i) with hm | hm
      · rw [hm]; exact Finset.mem_union_left _ (hS p.1 i)
      · rw [hm]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · exact Finset.mem_union_left _ (hS p.1 i)
  · have hset : {p : Ω' | st.order p.1 = π} = {ω : st.Ω | st.order ω = π} ×ˢ Set.univ :=
      Set.ext fun ⟨_, _⟩ => ⟨fun hp => ⟨hp, trivial⟩, fun hp => hp.1⟩
    change (st.μ.prod ((keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n)))))
        {p : Ω' | st.order p.1 = π} ≠ 0
    rw [hset, Measure.prod_prod, measure_univ, mul_one]
    exact h.order_pos π

lemma alg1Run_invariants (n : ℕ) (history : List (Arrival n × SelectionAction n)) :
    RunInv n (alg1Run n history) := by
  induction history using List.reverseRecOn with
  | nil => exact runInv_init n
  | append_singleton es e ih =>
    have hrun : alg1Run n (es ++ [e]) = alg1Step (alg1Run n es) e.1 e.2 := by
      simp [alg1Run, List.foldl_append]
    rw [hrun]
    exact runInv_step ih e.1 e.2

end UL.Proof_lem_5_1_Race3

namespace UL

open MeasureTheory ProbabilityTheory UL.Proof_lem_5_1_Race3

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_lem_5_1 (h_clm_4_1 : S_clm_4_1) (h_lem_4_2 : S_lem_4_2) : S_lem_5_1 := by
  intro n history i w hw
  refine ⟨(indepCoverage_bounds history i w).2, ?_⟩
  induction history using List.reverseRecOn with
  | nil =>
    intro π
    have hq0 : exposure ([] : List (Arrival n × SelectionAction n)) i w = 0 := by
      simp only [exposure, relevantSelectionProbs, List.filterMap_nil, exposureOfProbs,
        List.sum_nil, exposureCap]
      norm_num
    have hX0 : indepCoverage ([] : List (Arrival n × SelectionAction n)) i w = 0 := by
      simp [indepCoverage, relevantSelectionProbs, indepCoverageOfProbs]
    have hv0 : (alg1Run n []).condCoverage i w = fun _ => 0 := by
      funext ω
      unfold SelectionState.condCoverage condCoverage condProb
      have hempty : {ω' : (alg1Run n []).Ω | w ≤ (alg1Run n []).value ω' i} = ∅ := by
        ext ω'
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
        simpa [alg1Run, alg1Init] using hw
      rw [hempty, measure_empty, ENNReal.toReal_zero]
    dsimp only
    rw [hq0, hX0, hv0]
    simp [exposureUpper]
  | append_singleton es e ih =>
    rcases e with ⟨a, act⟩
    have hrun : alg1Run n (es ++ [(a, act)]) = alg1Step (alg1Run n es) a act := by
      simp [alg1Run, List.foldl_append]
    let st := alg1Run n es
    let st' := alg1Step st a act
    let mπ' : MeasurableSpace st'.Ω := MeasurableSpace.comap st'.order inferInstance
    let mH : MeasurableSpace st'.Ω :=
      MeasurableSpace.comap (fun p : st'.Ω => st.record p.1 i) inferInstance
    let mH' : MeasurableSpace st'.Ω :=
      MeasurableSpace.comap (fun p : st'.Ω => st'.record p i) inferInstance
    letI m0_st : MeasurableSpace st.Ω := st.instMeasurableSpace
    letI : IsProbabilityMeasure st.μ := st.isProbabilityMeasure
    letI m0 : MeasurableSpace st'.Ω := st'.instMeasurableSpace
    letI : IsProbabilityMeasure st'.μ := st'.isProbabilityMeasure
    haveI : IsProbabilityMeasure (keyMeasure (Option (Fin n))) :=
      isProbabilityMeasure_keyMeasure (Option (Fin n))
    let ν : Measure ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) :=
      (keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n)))
    have hinv : RunInv n st := alg1Run_invariants n es
    have hinv' : RunInv n st' := runInv_step hinv a act
    let q : ℝ := exposure es i w
    let X : ℝ := indepCoverage es i w
    let q' : ℝ := exposure (es ++ [(a, act)]) i w
    let X' : ℝ := indepCoverage (es ++ [(a, act)]) i w
    let v_st : st.Ω → ℝ := st.condCoverage i w
    let v_lift : st'.Ω → ℝ := fun p => st.condCoverage i w p.1
    let v' : st'.Ω → ℝ := st'.condCoverage i w
    let indR : st'.Ω → ℝ := fun p => if w ≤ st.value p.1 i then 1 else 0
    let indR' : st'.Ω → ℝ := fun p => if w ≤ st'.value p i then 1 else 0
    have hfst : @Measurable st'.Ω st.Ω m0 m0_st Prod.fst := measurable_fst
    have hm_order : Measurable st'.order := hinv'.meas_order
    have hm_H : Measurable (fun p : st'.Ω => st.record p.1 i) :=
      (hinv.meas_record i).comp hfst
    have hm_H' : Measurable (fun p : st'.Ω => st'.record p i) := hinv'.meas_record i
    have hπH : mπ' ≤ mH := by
      have hord_rec : st'.order = VertexRecord.order ∘ (fun p : st'.Ω => st.record p.1 i) :=
        funext fun p => (hinv.order_eq p.1 i).symm
      dsimp only [mπ', mH]
      rw [hord_rec, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
    have hπH' : mπ' ≤ mH' := by
      have hord_rec : st'.order = VertexRecord.order ∘ (fun p : st'.Ω => st'.record p i) :=
        funext fun p => (hinv'.order_eq p i).symm
      dsimp only [mπ', mH']
      rw [hord_rec, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
    have hH_le : mH ≤ m0 := hm_H.comap_le
    have hH'_le : mH' ≤ m0 := hm_H'.comap_le
    have hv_st_meas : Measurable v_st :=
      (Measurable.of_discrete (f := fun h : VertexRecord n =>
        condProb st.μ (fun ω' => st.record ω' i) h {ω' | w ≤ st.value ω' i})).comp
        (hinv.meas_record i)
    have hv_lift_meas : Measurable v_lift := hv_st_meas.comp hfst
    have hv'_meas : Measurable v' :=
      (Measurable.of_discrete (f := fun h : VertexRecord n =>
        condProb st'.μ (fun p' => st'.record p' i) h {p' | w ≤ st'.value p' i})).comp
        (hinv'.meas_record i)
    have hv_st_mem : ∀ ω : st.Ω, v_st ω ∈ Set.Icc (0 : ℝ) 1 := fun ω =>
      condProb_mem_Icc (fun ω' => st.record ω' i) (st.record ω i) {ω' | w ≤ st.value ω' i}
    have hv'_mem : ∀ p : st'.Ω, v' p ∈ Set.Icc (0 : ℝ) 1 := fun p =>
      condProb_mem_Icc (fun p' => st'.record p' i) (st'.record p i) {p' | w ≤ st'.value p' i}
    have hv_st_bdd : ∀ ω : st.Ω, |v_st ω| ≤ 1 := fun ω =>
      abs_le.mpr ⟨by linarith [(hv_st_mem ω).1], (hv_st_mem ω).2⟩
    have hv_lift_bdd : ∀ p : st'.Ω, |v_lift p| ≤ 1 := fun p => hv_st_bdd p.1
    have hv'_bdd : ∀ p : st'.Ω, |v' p| ≤ 1 := fun p =>
      abs_le.mpr ⟨by linarith [(hv'_mem p).1], (hv'_mem p).2⟩
    have h_lift_bounds : (∀ᵐ p ∂st'.μ, X ≤ (st'.μ[v_lift | mπ']) p) ∧
        (∀ᵐ p ∂st'.μ, (st'.μ[v_lift | mπ']) p ≤ min 1 q) := by
      have hmean := (condMean_ae_eq_condExp (m0 := m0) (μ := st'.μ)
        hm_order hv_lift_meas zero_le_one hv_lift_bdd).2.2
      have h_pw : ∀ p : st'.Ω,
          X ≤ (∫ p', v_lift p' ∂(ProbabilityTheory.cond st'.μ {p' | st'.order p' = st'.order p})) ∧
          (∫ p', v_lift p' ∂(ProbabilityTheory.cond st'.μ {p' | st'.order p' = st'.order p})) ≤
            min 1 q := by
        intro p
        haveI : IsProbabilityMeasure
            (ProbabilityTheory.cond st.μ {ω | st.order ω = st.order p.1}) :=
          ProbabilityTheory.cond_isProbabilityMeasure_of_finite
            (hinv.order_pos (st.order p.1)) (measure_ne_top _ _)
        have hv_cond_int : Integrable v_st
            (ProbabilityTheory.cond st.μ {ω | st.order ω = st.order p.1}) :=
          Integrable.of_bound hv_st_meas.aestronglyMeasurable 1
            (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hv_st_bdd ω)
        have heq : (∫ p', v_lift p' ∂(ProbabilityTheory.cond st'.μ
            {p' | st'.order p' = st'.order p})) =
            ∫ ω, v_st ω ∂(ProbabilityTheory.cond st.μ {ω | st.order ω = st.order p.1}) :=
          integral_cond_prod_fst st.μ ν st.order (st.order p.1) v_st hv_cond_int
        rw [heq]
        exact ih (st.order p.1)
      refine ⟨?_, ?_⟩
      · filter_upwards [hmean] with p hp
        rw [← hp]; exact (h_pw p).1
      · filter_upwards [hmean] with p hp
        rw [← hp]; exact (h_pw p).2
    have hd_bounds := act_d_bounds act (Classical.arbitrary _) i
    have h_next_ae : (∀ᵐ p ∂st'.μ, X' ≤ (st'.μ[v' | mπ']) p) ∧
        (∀ᵐ p ∂st'.μ, (st'.μ[v' | mπ']) p ≤ min 1 q') := by
      rcases lt_or_eq_of_le hd_bounds.1 with ht_pos | ht_zero
      · let t : ℝ := act.d i
        let σ : ℝ := if w ≤ vertexWeight a i then 1 else 0
        have hσ : σ = 0 ∨ σ = 1 := by dsimp only [σ]; split_ifs <;> simp
        obtain ⟨hq'_eq, hX'_eq⟩ := exposure_append_single es a act i w ht_pos
        have hE_R : MeasurableSet {p' : st'.Ω | w ≤ st.value p'.1 i} :=
          measurableSet_le measurable_const ((hinv.meas_value i).comp hfst)
        have hE_R' : MeasurableSet {p' : st'.Ω | w ≤ st'.value p' i} :=
          measurableSet_le measurable_const (hinv'.meas_value i)
        have hindR_meas : Measurable indR :=
          Measurable.ite hE_R measurable_const measurable_const
        have hindR'_meas : Measurable indR' :=
          Measurable.ite hE_R' measurable_const measurable_const
        have hindR_bdd : ∀ p : st'.Ω, |indR p| ≤ 1 := fun p => by
          dsimp only [indR]; split_ifs <;> norm_num
        have hindR'_bdd : ∀ p : st'.Ω, |indR' p| ≤ 1 := fun p => by
          dsimp only [indR']; split_ifs <;> norm_num
        have hindDiff_bdd : ∀ p : st'.Ω, |(indR' - indR) p| ≤ 1 := fun p => by
          change |indR' p - indR p| ≤ 1
          dsimp only [indR', indR]; split_ifs <;> norm_num
        have hindR_int : Integrable indR st'.μ :=
          Integrable.of_bound hindR_meas.aestronglyMeasurable 1
            (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hindR_bdd p)
        have hindR'_int : Integrable indR' st'.μ :=
          Integrable.of_bound hindR'_meas.aestronglyMeasurable 1
            (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hindR'_bdd p)
        have hv_ae : v_lift =ᵐ[st'.μ] st'.μ[indR | mH] := by
          have hcm := (condMean_ae_eq_condExp (m0 := m0) (μ := st'.μ)
            hm_H hindR_meas zero_le_one hindR_bdd).2.2
          have hv_eq : v_lift = fun p : st'.Ω =>
              ∫ p', indR p' ∂(ProbabilityTheory.cond st'.μ
                {p' | st.record p'.1 i = st.record p.1 i}) := by
            classical
            funext p
            have h1 : v_lift p = condProb st'.μ (fun p' : st'.Ω => st.record p'.1 i)
                (st.record p.1 i) {p' : st'.Ω | w ≤ st.value p'.1 i} :=
              (cond_prod_apply_fst st.μ ν (fun ω => st.record ω i) (st.record p.1 i)
                {ω | w ≤ st.value ω i}).symm
            rw [h1, condProb_eq_integral_ite _ _ hE_R]
            congr 1
          rw [hv_eq]
          exact hcm
        have hv'_ae : v' =ᵐ[st'.μ] st'.μ[indR' | mH'] := by
          have hcm := (condMean_ae_eq_condExp (m0 := m0) (μ := st'.μ)
            hm_H' hindR'_meas zero_le_one hindR'_bdd).2.2
          have hv'_eq : v' = fun p : st'.Ω =>
              ∫ p', indR' p' ∂(ProbabilityTheory.cond st'.μ
                {p' | st'.record p' i = st'.record p i}) := by
            classical
            funext p
            change condProb st'.μ (fun p' => st'.record p' i) (st'.record p i)
                {p' | w ≤ st'.value p' i} = _
            rw [condProb_eq_integral_ite _ _ hE_R']
            congr 1
          rw [hv'_eq]
          exact hcm
        have hdiff_cm := (condMean_ae_eq_condExp (m0 := m0) (μ := st'.μ) (f := indR' - indR)
          hm_H (hindR'_meas.sub hindR_meas) zero_le_one hindDiff_bdd).2.2
        have h42 := ((h_lem_4_2 n es a act).2 i w hw).1 ht_pos
        have h_step : ∀ᵐ p ∂st'.μ,
            σ * t * (1 - v_lift p) ≤ (st'.μ[indR' - indR | mH]) p ∧
            (st'.μ[indR' - indR | mH]) p ≤ σ * t := by
          filter_upwards [h42, hdiff_cm] with p hp42 hcm
          have heq : (st'.μ[indR' - indR | mH]) p =
              σ * act.Z i (st.order p.1) (st.condUncovered i w p.1) := by
            refine hcm.symm.trans ?_
            first | exact hp42.2.2.1 | convert hp42.2.2.1
          rw [heq]
          have hxb := act_d_bounds act (st.order p.1) i
          have hclm := (h_clm_4_1 t (alg1PredMass act.d (st.order p.1) i) 0
            ht_pos hd_bounds.2.1 hxb.2.2.1 hxb.2.2.2
            ⟨le_rfl, fun h => absurd h (lt_irrefl 0)⟩).1
            (act.Z i (st.order p.1)) (act.isControl i (st.order p.1) ht_pos)
          have hr_mem : st.condUncovered i w p.1 ∈ Set.Icc (0 : ℝ) 1 := by
            have hm := hv_st_mem p.1
            exact ⟨by change 0 ≤ 1 - v_st p.1; linarith [hm.2],
                   by change 1 - v_st p.1 ≤ 1; linarith [hm.1]⟩
          have hZb := hclm (st.condUncovered i w p.1) hr_mem
          have hZ_lb : t * (1 - v_lift p) ≤ act.Z i (st.order p.1) (st.condUncovered i w p.1) :=
            hZb.1
          have hZ_ub : act.Z i (st.order p.1) (st.condUncovered i w p.1) ≤ t :=
            hZb.2.trans (min_le_left _ _)
          rcases hσ with hσ0 | hσ1
          · rw [hσ0]; simp
          · rw [hσ1, one_mul, one_mul]; exact ⟨hZ_lb, hZ_ub⟩
        have hX_b := indepCoverage_bounds es i w
        have hQ : (1 : ℝ) ≤ exposureCap := by unfold exposureCap; norm_num
        have hstep := step_mean_bounds (m0 := m0) (μ := st'.μ)
          hπH hH_le hπH' hH'_le hv_ae hv'_ae hindR_int hindR'_int
          (ae_of_all _ fun p => (hv'_mem p).2) hQ hd_bounds.1 hd_bounds.2.1 hσ
          hX_b.2 hX_b.1.2 h_lift_bounds.1 h_lift_bounds.2 h_step
        dsimp only [q', X']
        rw [hq'_eq, hX'_eq]
        exact hstep.2
      · obtain ⟨hq'_eq, hX'_eq⟩ := exposure_append_zero es a act i w ht_zero.symm
        have h42 := ((h_lem_4_2 n es a act).2 i w hw).2 ht_zero.symm
        have hcongr : st'.μ[v' | mπ'] =ᵐ[st'.μ] st'.μ[v_lift | mπ'] := condExp_congr_ae h42
        dsimp only [q', X']
        rw [hq'_eq, hX'_eq]
        exact ⟨by filter_upwards [h_lift_bounds.1, hcongr] with p hp hc; rwa [hc],
               by filter_upwards [h_lift_bounds.2, hcongr] with p hp hc; rwa [hc]⟩
    have hmean' := (condMean_ae_eq_condExp (m0 := m0) (μ := st'.μ)
      hm_order hv'_meas zero_le_one hv'_bdd).2.2
    have h_ae_final : ∀ᵐ p ∂st'.μ,
        X' ≤ (∫ p', v' p' ∂(ProbabilityTheory.cond st'.μ {p' | st'.order p' = st'.order p})) ∧
        (∫ p', v' p' ∂(ProbabilityTheory.cond st'.μ {p' | st'.order p' = st'.order p})) ≤
          min 1 q' := by
      filter_upwards [h_next_ae.1, h_next_ae.2, hmean'] with p h1 h2 hm
      rw [hm]
      exact ⟨h1, h2⟩
    intro π
    have hgoal : X' ≤ (∫ p, v' p ∂(ProbabilityTheory.cond st'.μ {p | st'.order p = π})) ∧
        (∫ p, v' p ∂(ProbabilityTheory.cond st'.μ {p | st'.order p = π})) ≤ min 1 q' := by
      by_contra hnot
      exact hinv'.order_pos π (measure_mono_null (fun p hp => by
        simp only [Set.mem_setOf_eq] at hp ⊢
        rwa [hp]) (ae_iff.mp h_ae_final))
    have hwrap : ∀ (s : SelectionState n), s = st' →
        letI := s.instMeasurableSpace
        X' ≤ (∫ p, s.condCoverage i w p ∂(ProbabilityTheory.cond s.μ {p | s.order p = π})) ∧
        (∫ p, s.condCoverage i w p ∂(ProbabilityTheory.cond s.μ {p | s.order p = π})) ≤
          exposureUpper q' := by
      rintro _ rfl
      exact hgoal
    exact hwrap (alg1Run n (es ++ [(a, act)])) hrun

end UL
