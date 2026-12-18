import UL.Stmt.lem_4_2
import UL.Stmt.clm_4_1
import UL.Proof.lem_4_2.Race2.Measure
import UL.Proof.lem_4_2.Race2.History
import UL.Proof.lem_4_2.Race2.ScanSetup
import UL.Proof.lem_4_2.Race2.Scan

set_option autoImplicit false

namespace UL

open MeasureTheory ProbabilityTheory Set Finset
open Proof_lem_4_2_Race2

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_lem_4_2 (h_clm_4_1 : S_clm_4_1) : S_lem_4_2 := by
  have _ := h_clm_4_1
  unfold S_lem_4_2
  intro n history a act
  let st := alg1Run n history
  let st' := alg1Step st a act
  letI := st'.instMeasurableSpace
  letI := st'.isProbabilityMeasure
  have hinv : StateInvariant st := stateInvariant_run n history
  have hinv' : StateInvariant st' := stateInvariant_step hinv a act
  refine ⟨hinv'.nested, ?_⟩
  intro i w hw
  have h_ae_partition : ∀ (P : st'.Ω → Prop),
      (∀ π : PermanentOrder (Option (Fin n)),
        st.μ {ω | st.order ω = π} ≠ 0 →
        ∀ᵐ p ∂(sliceMeasure st a act π), P p) →
      ∀ᵐ p ∂st'.μ, P p := by
    intro P hP
    rw [ae_iff]
    have hsub : {p : st'.Ω | ¬ P p} ⊆
        ⋃ π : PermanentOrder (Option (Fin n)),
          (sliceSet st a act π ∩ {p : st'.Ω | ¬ P p}) := by
      intro p hp
      exact Set.mem_iUnion.mpr ⟨st.order p.1, rfl, hp⟩
    refine measure_mono_null hsub (measure_iUnion_null fun π => ?_)
    by_cases hπ0 : st.μ {ω | st.order ω = π} = 0
    · have hA_null : st'.μ (sliceSet st a act π) = 0 := by
        letI := st.instMeasurableSpace
        letI := st.isProbabilityMeasure
        letI : IsProbabilityMeasure (keyMeasure (Option (Fin n))) :=
          keyMeasure_isProbability (Option (Fin n))
        change (st.μ.prod ((keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n)))))
          (sliceSet st a act π) = 0
        rw [sliceSet_eq_prod]
        exact (prod_univ_apply st.μ _ _).trans hπ0
      exact measure_mono_null Set.inter_subset_left hA_null
    · have hslice_null : (sliceMeasure st a act π) {p : st'.Ω | ¬ P p} = 0 :=
        ae_iff.mp (hP π hπ0)
      unfold sliceMeasure at hslice_null
      rw [ProbabilityTheory.cond_apply (sliceSet_measurable st hinv a act π)] at hslice_null
      rcases mul_eq_zero.mp hslice_null with hinv0 | hmeas0
      · exact absurd (ENNReal.inv_eq_zero.mp hinv0) (measure_ne_top st'.μ _)
      · exact hmeas0
  refine ⟨fun ht => h_ae_partition _ (fun π hπ => slice_lem_4_2_pos st hinv a act π hπ i w hw ht),
    fun ht0 => h_ae_partition _ (fun π hπ => slice_lem_4_2_zero st hinv a act π hπ i w ht0)⟩

end UL
