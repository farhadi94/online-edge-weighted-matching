import UL.Stmt.clm_finite_rules_closed_graph
import UL.Stmt.rem_4_3
import UL.Stmt.lem_7_2
set_option autoImplicit false

namespace UL

private theorem clm_finite_rules_lem_7_2_univ.{u, v} (h : S_lem_7_2.{u}) : S_lem_7_2.{v} := by
  intro ι hfin hne δ M hδ₀ hδ₁ hM u hu_lo hu_hi hu_sum hClosed p hp
  let ι' : Type u := ULift.{u} (Fin (Fintype.card ι))
  let e : ι ≃ ι' := (Fintype.equivFin ι).trans Equiv.ulift.symm
  haveI : Nonempty ι' := ⟨e hne.some⟩
  have hmem_to : ∀ (d' : ι' → ℝ), d' ∈ stdSimplex ℝ ι' →
      (fun i => d' (e i)) ∈ stdSimplex ℝ ι := by
    intro d' hd'
    refine ⟨fun i => hd'.1 (e i), ?_⟩
    rw [Equiv.sum_comp e d']
    exact hd'.2
  have hmem_of : ∀ (d : ι → ℝ), d ∈ stdSimplex ℝ ι →
      (fun i' => d (e.symm i')) ∈ stdSimplex ℝ ι' := by
    intro d hd
    refine ⟨fun i' => hd.1 (e.symm i'), ?_⟩
    rw [Equiv.sum_comp e.symm d]
    exact hd.2
  let u' : (ι' → ℝ) → ι' → ℝ := fun d' i' => u (fun i => d' (e i)) (e.symm i')
  have hu'_lo : ∀ d' ∈ stdSimplex ℝ ι', ∀ i' : ι', δ * d' i' ≤ u' d' i' := by
    intro d' hd' i'
    simpa [u'] using hu_lo (fun i => d' (e i)) (hmem_to d' hd') (e.symm i')
  have hu'_hi : ∀ d' ∈ stdSimplex ℝ ι', ∀ i' : ι', M * u' d' i' ≤ d' i' := by
    intro d' hd' i'
    simpa [u'] using hu_hi (fun i => d' (e i)) (hmem_to d' hd') (e.symm i')
  have hu'_sum : ∀ d' ∈ stdSimplex ℝ ι', 1 ≤ ∑ i' : ι', u' d' i' := by
    intro d' hd'
    dsimp only [u']
    rw [Equiv.sum_comp e.symm (u (fun j => d' (e j)))]
    exact hu_sum (fun i => d' (e i)) (hmem_to d' hd')
  let mapS : stdSimplex ℝ ι' → stdSimplex ℝ ι := fun q' =>
    ⟨fun i => (q' : ι' → ℝ) (e i), hmem_to q' q'.2⟩
  have hmap_cont : Continuous mapS := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_apply (e i)).comp continuous_subtype_val
  have hClosed' : IsClosed {r : stdSimplex ℝ ι' × stdSimplex ℝ ι' |
      ∀ i' : ι', δ * (r.1 : ι' → ℝ) i' ≤ (r.2 : ι' → ℝ) i' ∧
        (r.2 : ι' → ℝ) i' ≤ u' (r.1 : ι' → ℝ) i'} := by
    let mapP : stdSimplex ℝ ι' × stdSimplex ℝ ι' → stdSimplex ℝ ι × stdSimplex ℝ ι :=
      fun r => (mapS r.1, mapS r.2)
    have hmapP_cont : Continuous mapP :=
      (hmap_cont.comp continuous_fst).prodMk (hmap_cont.comp continuous_snd)
    have hpre := hClosed.preimage hmapP_cont
    have hSet :
        mapP ⁻¹'
          {r : stdSimplex ℝ ι × stdSimplex ℝ ι |
            ∀ i : ι, δ * (r.1 : ι → ℝ) i ≤ (r.2 : ι → ℝ) i ∧
              (r.2 : ι → ℝ) i ≤ u (r.1 : ι → ℝ) i} =
        {r : stdSimplex ℝ ι' × stdSimplex ℝ ι' |
          ∀ i' : ι', δ * (r.1 : ι' → ℝ) i' ≤ (r.2 : ι' → ℝ) i' ∧
            (r.2 : ι' → ℝ) i' ≤ u' (r.1 : ι' → ℝ) i'} := by
      ext r
      simp only [Set.mem_preimage, Set.mem_setOf_eq, mapP, mapS, u']
      constructor
      · intro hr i'
        have h1 := hr (e.symm i')
        change δ * (r.1 : ι' → ℝ) (e (e.symm i')) ≤ (r.2 : ι' → ℝ) (e (e.symm i')) ∧
          (r.2 : ι' → ℝ) (e (e.symm i')) ≤ u (fun i => (r.1 : ι' → ℝ) (e i)) (e.symm i') at h1
        simpa only [Equiv.apply_symm_apply] using h1
      · intro hr i
        change δ * (r.1 : ι' → ℝ) (e i) ≤ (r.2 : ι' → ℝ) (e i) ∧
          (r.2 : ι' → ℝ) (e i) ≤ u (fun j => (r.1 : ι' → ℝ) (e j)) i
        simpa only [Equiv.symm_apply_apply] using hr (e i)
    rwa [hSet] at hpre
  obtain ⟨d', hd', hd'p'⟩ :=
    h (ι := ι') δ M hδ₀ hδ₁ hM u' hu'_lo hu'_hi hu'_sum hClosed'
      (fun i' => p (e.symm i')) (hmem_of p hp)
  refine ⟨fun i => d' (e i), hmem_to d' hd', fun i => ?_⟩
  simpa [u'] using hd'p' (e i)

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_finite_rules_closed_graph (h_rem_4_3 : S_rem_4_3) (h_lem_7_2 : S_lem_7_2) : S_clm_finite_rules_closed_graph := by
  have _ := h_rem_4_3
  intro ι _ _ _ T R _ C uRule hC_sub hC_closed hC_cover hu_cont hu_bounds hu_afford
  have _ := hC_sub
  intro u
  have hδ₀ : (0 : ℝ) ≤ sec7Delta := by norm_num [sec7Delta, sec7DeltaQ]
  have hδ₁ : sec7Delta ≤ (1 : ℝ) := by norm_num [sec7Delta, sec7DeltaQ]
  have hM : (0 : ℝ) < sec7M := by norm_num [sec7M, sec7MQ]
  have hS_fin : ∀ (d : ι → ℝ) (i : ι),
      {y : ℝ | ∃ r : R, d ∈ C r ∧ y = uRule r d i}.Finite := by
    intro d i
    refine (Set.finite_range (fun r : R => uRule r d i)).subset ?_
    rintro y ⟨r, _, rfl⟩
    exact ⟨r, rfl⟩
  have hu_ge : ∀ (d : ι → ℝ) (i : ι) (r : R), d ∈ C r → uRule r d i ≤ u d i := by
    intro d i r hr
    exact le_csSup (hS_fin d i).bddAbove ⟨r, hr, rfl⟩
  have hu_attained : ∀ (d : ι → ℝ), d ∈ stdSimplex ℝ ι → ∀ i : ι,
      ∃ r : R, d ∈ C r ∧ u d i = uRule r d i := by
    intro d hd i
    obtain ⟨r₀, hr₀⟩ := Set.mem_iUnion.mp (hC_cover hd)
    have hne : {y : ℝ | ∃ r : R, d ∈ C r ∧ y = uRule r d i}.Nonempty :=
      ⟨uRule r₀ d i, r₀, hr₀, rfl⟩
    exact (hS_fin d i).isClosed.csSup_mem hne (hS_fin d i).bddAbove
  have hu_lo : ∀ d ∈ stdSimplex ℝ ι, ∀ i : ι, sec7Delta * d i ≤ u d i := by
    intro d hd i
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hC_cover hd)
    exact ((hu_bounds r d hr).1 i).1.trans (hu_ge d i r hr)
  have hu_hi : ∀ d ∈ stdSimplex ℝ ι, ∀ i : ι, sec7M * u d i ≤ d i := by
    intro d hd i
    obtain ⟨r, hr, hreq⟩ := hu_attained d hd i
    rw [hreq]
    exact (le_div_iff₀' hM).mp ((hu_bounds r d hr).1 i).2
  have hu_sum : ∀ d ∈ stdSimplex ℝ ι, 1 ≤ ∑ i : ι, u d i := by
    intro d hd
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hC_cover hd)
    exact (hu_bounds r d hr).2.trans (Finset.sum_le_sum fun i _ => hu_ge d i r hr)
  have hClosed : IsClosed {dq : stdSimplex ℝ ι × stdSimplex ℝ ι |
      ∀ i : ι, sec7Delta * (dq.1 : ι → ℝ) i ≤ (dq.2 : ι → ℝ) i ∧
        (dq.2 : ι → ℝ) i ≤ u (dq.1 : ι → ℝ) i} := by
    have hEq : {dq : stdSimplex ℝ ι × stdSimplex ℝ ι |
        ∀ i : ι, sec7Delta * (dq.1 : ι → ℝ) i ≤ (dq.2 : ι → ℝ) i ∧
          (dq.2 : ι → ℝ) i ≤ u (dq.1 : ι → ℝ) i} =
        ⋂ i : ι,
          ({dq : stdSimplex ℝ ι × stdSimplex ℝ ι |
              sec7Delta * (dq.1 : ι → ℝ) i ≤ (dq.2 : ι → ℝ) i} ∩
            ⋃ r : R, {dq : stdSimplex ℝ ι × stdSimplex ℝ ι |
              (dq.1 : ι → ℝ) ∈ C r ∧ (dq.2 : ι → ℝ) i ≤ uRule r (dq.1 : ι → ℝ) i}) := by
      ext dq
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_inter_iff, Set.mem_iUnion]
      constructor
      · intro h i
        refine ⟨(h i).1, ?_⟩
        obtain ⟨r, hr, hreq⟩ := hu_attained dq.1 dq.1.2 i
        exact ⟨r, hr, hreq ▸ (h i).2⟩
      · intro h i
        obtain ⟨h1, r, hr, h2⟩ := h i
        exact ⟨h1, h2.trans (hu_ge dq.1 i r hr)⟩
    rw [hEq]
    refine isClosed_iInter fun i => IsClosed.inter ?_ (isClosed_iUnion_of_finite fun r => ?_)
    · exact isClosed_le
        (continuous_const.mul ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)))
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
    · let A : Set (stdSimplex ℝ ι × stdSimplex ℝ ι) := {dq | (dq.1 : ι → ℝ) ∈ C r}
      have hA : IsClosed A :=
        (hC_closed r).preimage (continuous_subtype_val.comp continuous_fst)
      have hB : IsClosed {dq : A | (dq.1.2 : ι → ℝ) i ≤ uRule r (dq.1.1 : ι → ℝ) i} :=
        isClosed_le
          ((continuous_apply i).comp
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
          ((hu_cont r i).comp_continuous
            (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
            (fun dq => dq.2))
      have hImg : IsClosed (Subtype.val ''
          {dq : A | (dq.1.2 : ι → ℝ) i ≤ uRule r (dq.1.1 : ι → ℝ) i}) :=
        hA.isClosedEmbedding_subtypeVal.isClosedMap _ hB
      have hSet : Subtype.val ''
          {dq : A | (dq.1.2 : ι → ℝ) i ≤ uRule r (dq.1.1 : ι → ℝ) i} =
          {dq : stdSimplex ℝ ι × stdSimplex ℝ ι |
            (dq.1 : ι → ℝ) ∈ C r ∧ (dq.2 : ι → ℝ) i ≤ uRule r (dq.1 : ι → ℝ) i} := by
        ext dq
        constructor
        · rintro ⟨⟨x, hx⟩, hle, rfl⟩
          exact ⟨hx, hle⟩
        · rintro ⟨hx, hle⟩
          exact ⟨⟨dq, hx⟩, hle, rfl⟩
      rwa [hSet] at hImg
  refine ⟨hClosed, ?_⟩
  intro p hp
  obtain ⟨d, hd, hdp⟩ :=
    clm_finite_rules_lem_7_2_univ h_lem_7_2 sec7Delta sec7M hδ₀ hδ₁ hM u hu_lo hu_hi hu_sum hClosed p hp
  have hZ_each : ∀ i : ι, ∃ Zi : PermanentOrder ι → ℝ → ℝ,
      0 < d i →
        (∀ π : PermanentOrder ι, IsControl (d i) (alg1PredMass d π i) (Zi π)) ∧
        ∀ s ∈ ({0, 1 - p i} : Set ℝ), ∀ σ ∈ ({0, 1} : Set ℝ),
          meshTestPasses T i d Zi (p i) s σ := by
    intro i
    by_cases hdi : 0 < d i
    · obtain ⟨r, hr, hreq⟩ := hu_attained d hd i
      have hpi1 : p i ≤ 1 := by
        have hle := Finset.single_le_sum (f := p) (fun j _ => hp.1 j) (Finset.mem_univ i)
        linarith [hp.2]
      obtain ⟨Zi, hZi⟩ := hu_afford r d hr i hdi (p i) ⟨(hdp i).1, hreq ▸ (hdp i).2⟩ hpi1
      exact ⟨Zi, fun _ => hZi⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hdi⟩
  choose Z hZ using hZ_each
  refine ⟨d, hd, Z, hdp, ?_, hZ⟩
  intro i hpi
  exact ⟨(mul_le_mul_of_nonneg_left (hdp i).2 hM.le).trans (hu_hi d hd i), mul_pos hM hpi⟩

end UL
