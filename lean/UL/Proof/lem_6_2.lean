import UL.Stmt.clm_v1
import UL.Stmt.lem_6_2
import UL.Stmt.prop_6_1
import UL.Stmt.rem_5_5
import UL.Stmt.clm_5_4_mesh
import UL.Stmt.lem_5_6
import UL.Proof.lem_4_2.Race2.History
set_option autoImplicit false

namespace UL

open MeasureTheory

private lemma lem_6_2_alg1Run_value_nonneg {n : ℕ}
    (history : List (Arrival n × SelectionAction n)) :
    ∀ (ω : (alg1Run n history).Ω) (i : Option (Fin n)),
      0 ≤ (alg1Run n history).value ω i := by
  unfold alg1Run
  induction history using List.reverseRecOn with
  | nil =>
    intro _ _
    simp [alg1Init]
  | append_singleton hs e ih =>
    rw [List.foldl_concat]
    intro q i
    dsimp only [alg1Step]
    split_ifs
    · exact le_trans (ih q.1 i) (le_max_left _ _)
    · exact ih q.1 i

private lemma lem_6_2_vertexWeight_nonneg {n : ℕ} (a : Arrival n) (i : Option (Fin n)) :
    0 ≤ vertexWeight a i := by
  cases i with
  | none => exact le_rfl
  | some j => exact a.weight_nonneg j

private lemma lem_6_2_integrable_gain {n : ℕ}
    (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n) (i : Option (Fin n)) :
    let st := alg1Run n history
    let st' := alg1Step st a ξ
    letI := st'.instMeasurableSpace
    Integrable (fun q : st'.Ω => st'.value q i - st.value q.1 i) st'.μ := by
  intro st st'
  letI : MeasurableSpace st.Ω := st.instMeasurableSpace
  letI : MeasurableSpace st'.Ω := st'.instMeasurableSpace
  letI : IsProbabilityMeasure st'.μ := st'.isProbabilityMeasure
  have hinv := Proof_lem_4_2_Race2.stateInvariant_run n history
  have hinv' := Proof_lem_4_2_Race2.stateInvariant_step hinv a ξ
  have hmeas_new : Measurable (fun q : st'.Ω => st'.value q i) := hinv'.meas_value i
  have hmeas_old : Measurable (fun q : st'.Ω => st.value q.1 i) :=
    (hinv.meas_value i).comp measurable_fst
  have hmeas : Measurable (fun q : st'.Ω => st'.value q i - st.value q.1 i) :=
    hmeas_new.sub hmeas_old
  refine Integrable.of_bound hmeas.aestronglyMeasurable (vertexWeight a i)
    (Filter.Eventually.of_forall fun q => ?_)
  have hr : 0 ≤ st.value q.1 i := lem_6_2_alg1Run_value_nonneg history q.1 i
  have hw : 0 ≤ vertexWeight a i := lem_6_2_vertexWeight_nonneg a i
  rw [Real.norm_eq_abs, abs_le]
  change (if alg1Winner st ξ q.1 q.2.1 q.2.2 = some i then
      max (st.value q.1 i) (vertexWeight a i) else st.value q.1 i) - st.value q.1 i ≥
      -vertexWeight a i ∧
    (if alg1Winner st ξ q.1 q.2.1 q.2.2 = some i then
      max (st.value q.1 i) (vertexWeight a i) else st.value q.1 i) - st.value q.1 i ≤
      vertexWeight a i
  split_ifs
  · constructor
    · linarith [le_max_left (st.value q.1 i) (vertexWeight a i)]
    · have hmax : max (st.value q.1 i) (vertexWeight a i) ≤ st.value q.1 i + vertexWeight a i :=
        max_le (by linarith) (by linarith)
      linarith
  · constructor <;> linarith

private lemma lem_6_2_targetGamma_eq : targetGamma = rowGameGamma := by
  norm_num [targetGamma, targetGammaQ, rowGameGamma]

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_lem_6_2 (h_prop_6_1 : S_prop_6_1) (h_rem_5_5 : S_rem_5_5) (h_clm_5_4_mesh : S_clm_5_4_mesh) (h_lem_5_6 : S_lem_5_6) (h_clm_v1 : S_clm_v1) : S_lem_6_2 := by
  unfold S_lem_6_2
  unfold S_prop_6_1 at h_prop_6_1
  unfold S_rem_5_5 at h_rem_5_5
  unfold S_clm_5_4_mesh at h_clm_5_4_mesh
  unfold S_lem_5_6 at h_lem_5_6
  unfold S_clm_v1 at h_clm_v1
  intro n history a p s hps
  rcases hps with ⟨hp_nn, hs_nn, hp_sum, hps_le⟩
  let pExt : Option (Fin n) → ℝ := fun
    | none => 1 - ∑ i : Fin n, p i
    | some i => p i
  have hpExt : pExt ∈ stdSimplex ℝ (Option (Fin n)) := by
    refine ⟨?_, ?_⟩
    · intro x
      cases x with
      | none => exact sub_nonneg.mpr hp_sum
      | some i => exact hp_nn i
    · rw [Fintype.sum_option]
      dsimp only [pExt]
      ring
  obtain ⟨ξ, hξ⟩ := h_prop_6_1 n pExt hpExt
  refine ⟨ξ, ?_⟩
  let st := alg1Run n history
  let st' := alg1Step st a ξ
  letI : MeasurableSpace st'.Ω := st'.instMeasurableSpace
  have hvertex : ∀ i : Fin n,
      0 ≤ (∫ q : st'.Ω, (st'.value q (some i) - st.value q.1 (some i)) ∂st'.μ) +
        (p i * (potential paperCostTable history (some i) - rowGameGamma * a.weight i) +
          s i * (potential paperCostTable history (some i) -
            rowGameNewPotential paperCostTable history a ξ i)) := by
    intro i
    have hpi_nn : 0 ≤ p i := hp_nn i
    have hsi_nn : 0 ≤ s i := hs_nn i
    have hpsi : p i + s i ≤ 1 := hps_le i
    have hvalid : ValidBenchmarkCoeffs (p i) (s i) :=
      ⟨hpi_nn, by linarith, hsi_nn, by linarith⟩
    obtain ⟨hξ0, hξpos⟩ := hξ i
    have hcond :
        (0 < ξ.d (some i) ∧
          ∀ w : ℝ, 0 < w →
            stateTestPasses paperCostTable st (exposure history (some i) w)
              (indepCoverage history (some i) w) (some i) w ξ.d (ξ.Z (some i)) (p i) (s i)
              (relevanceBit a (some i) w)) ∨
        (ξ.d (some i) = 0 ∧ p i = 0) := by
      rcases eq_or_lt_of_le (ξ.d_mem_simplex.1 (some i)) with hd0 | hdpos
      · exact Or.inr ⟨hd0.symm, hξ0 hd0.symm⟩
      · refine Or.inl ⟨hdpos, fun w hw => ?_⟩
        set σ := relevanceBit a (some i) w
        have hσ_rel : IsRelevanceBit σ := by
          dsimp only [σ, relevanceBit, IsRelevanceBit]
          split_ifs
          · exact Or.inr rfl
          · exact Or.inl rfl
        have hσ_mem : σ ∈ ({0, 1} : Set ℝ) := by
          rcases hσ_rel with h | h <;> simp [h]
        have hrem := ((h_rem_5_5 targetGamma paperCostTable).1 st
          (exposure history (some i) w) (indepCoverage history (some i) w)
          (some i) w ξ.d (ξ.Z (some i)) σ).2.2.2.2
        refine hrem (p i) (s i) hvalid fun u hu => ?_
        have hvalid_u : ValidBenchmarkCoeffs (p i) u := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
          rcases hu with rfl | rfl
          · exact ⟨hpi_nn, by linarith, le_rfl, by linarith⟩
          · exact ⟨hpi_nn, by linarith, by linarith, le_rfl⟩
        have hmesh : meshTestPassesWithGamma targetGamma paperCostTable (some i) ξ.d
            (ξ.Z (some i)) (p i) u σ :=
          hξpos hdpos u hu σ hσ_mem
        exact (h_clm_5_4_mesh paperCostTable h_clm_v1).2.2 n history (some i) w hw
          ξ.d (ξ.Z (some i)) ξ.d_mem_simplex hdpos
          (fun π => ξ.isControl (some i) π hdpos)
          targetGamma (p i) u σ hvalid_u hσ_rel hmesh
    have h56 := h_lem_5_6.1 paperCostTable h_clm_v1 n history a ξ (some i) (p i) (s i)
      hvalid hcond
    dsimp only [vertexWeight] at h56
    rw [lem_6_2_targetGamma_eq] at h56
    dsimp only [rowGameNewPotential]
    linarith
  have hgain_eq : rowGameGain history a ξ =
      ∑ i : Fin n, ∫ q : st'.Ω, (st'.value q (some i) - st.value q.1 (some i)) ∂st'.μ := by
    unfold rowGameGain
    change (∫ q : st'.Ω,
        ((∑ i : Fin n, st'.value q (some i)) - (∑ i : Fin n, st.value q.1 (some i))) ∂st'.μ) = _
    simp_rw [← Finset.sum_sub_distrib]
    exact integral_finset_sum Finset.univ
      (fun i _ => lem_6_2_integrable_gain history a ξ (some i))
  have hsum : 0 ≤ ∑ i : Fin n,
      ((∫ q : st'.Ω, (st'.value q (some i) - st.value q.1 (some i)) ∂st'.μ) +
        (p i * (potential paperCostTable history (some i) - rowGameGamma * a.weight i) +
          s i * (potential paperCostTable history (some i) -
            rowGameNewPotential paperCostTable history a ξ i))) :=
    Finset.sum_nonneg (fun i _ => hvertex i)
  rw [Finset.sum_add_distrib, ← hgain_eq] at hsum
  exact hsum

end UL
