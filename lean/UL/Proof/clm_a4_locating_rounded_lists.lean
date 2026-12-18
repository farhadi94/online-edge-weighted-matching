import UL.Stmt.clm_a4_locating_rounded_lists
import UL.Stmt.lem_8_1
import UL.Stmt.lem_8_2
import UL.Proof.clm_a4_locating_rounded_lists.RaceT.GridAndBands
import UL.Proof.clm_a4_locating_rounded_lists.RaceT.Rounding
import UL.Proof.clm_a4_locating_rounded_lists.RaceT.ListsAndLem81
import UL.Proof.clm_a4_locating_rounded_lists.RaceT.MeshBridge
set_option autoImplicit false

namespace UL

private lemma sec7M_eq_M_const_raceT : sec7M = ClmA4LocatingRoundedLists.M_const := by
  simp only [sec7M, sec7MQ, ClmA4LocatingRoundedLists.M_const]
  norm_num

open ClmA4LocatingRoundedLists Proof_clm_a4_locating_rounded_lists.RaceT

set_option maxHeartbeats 800000

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_a4_locating_rounded_lists (h_lem_8_1 : S_lem_8_1) (h_lem_8_2 : S_lem_8_2) : S_clm_a4_locating_rounded_lists := by
  intro m a₀ a₁ d₁ g ν wbar H_min H_max HV_min HV_max α β
    ha₀ ha₁ _ha₀_nn _ha₁_nn hd₁ hg0 hg1 hν0 hνw _hwbar hHmin _hHle _hHVmin _hHVle hα hβ _hrect
  have hpart1 := part1_endpoints m
  have hpart2 := part2_partial m H_min H_max hHmin
  have hpart3 := part3_occurring m a₀ a₁ d₁ g ν wbar H_min H_max HV_min HV_max
    ha₀ ha₁ hd₁ hg0 hg1 hν0 hνw hHmin
  have hpart4 :
      ∀ (n : ℕ) (d : Fin n → ℝ) (i : Fin n) (H U V : ℝ) (c : Fin 4),
        ProfileInRect d i a₀ (omega m) a₁ d₁ g ν wbar H U V →
        CaseOfProfile d i a₁ g H c →
        H_min ≤ H → H ≤ H_max → HV_min ≤ H + V → H + V ≤ HV_max →
        let t := d i
        let y₀ := (1 - U) / (g * H) - ClmA4LocatingRoundedLists.layerDelta0 g H t
        let y₁ := (U - V) / ((1 - g) * H) - ClmA4LocatingRoundedLists.layerDelta1 g H t
        (c ≠ 3 →
          (t ∈ commonGrid →
            ∃ seg ∈ commonGridSegments, seg.2 = t ∧ seg.1 < t ∧
              ∀ k ∈ roundSupport (omega m) y₀ y₁, ∀ k' ∈ roundSupport (omega m) y₀ y₁,
                let r₁ := pairRange g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ c k
                let r₂ := pairRange g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ c k'
                meetsPos seg.1 seg.2 (max r₁.1 r₂.1) (min r₁.2 r₂.2)) ∧
          (t ∉ commonGrid →
            ∃ seg ∈ commonGridSegments, seg.1 < t ∧ t < seg.2 ∧
              ∀ k ∈ roundSupport (omega m) y₀ y₁, ∀ k' ∈ roundSupport (omega m) y₀ y₁,
                let r₁ := pairRange g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ c k
                let r₂ := pairRange g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ c k'
                meetsPos seg.1 seg.2 (max r₁.1 r₂.1) (min r₁.2 r₂.2))) ∧
        (c = 3 →
          (∀ k k' : ℝ × ℝ,
            pairRange g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ 3 k =
            pairRange g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ 3 k') ∧
          ∃ seg ∈ commonGridSegments, seg.1 ≤ t ∧ t ≤ seg.2 ∧
            ∀ k ∈ roundSupport (omega m) y₀ y₁, ∀ k' ∈ roundSupport (omega m) y₀ y₁,
              let r₁ := pairRangeExt g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ 3 k
              let r₂ := pairRangeExt g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ 3 k'
              meetsPos seg.1 seg.2 (max r₁.1 r₂.1) (min r₁.2 r₂.2)) := by
    intro n d i H U V c hprof hcase hH1 hH2 hHV1 hHV2
    have ht0 : 0 < d i := hprof.2.2.2.1
    have htM : d i ≤ M_const := hprof.2.2.1 i
    obtain ⟨_, hc3_bounds, hsupp_valid, _⟩ := hpart3 n d i H U V c hprof hcase hH1 hH2 hHV1 hHV2
    refine ⟨fun hc3 => ⟨fun htmem => ?_, fun htnot => ?_⟩, fun hc3 => ⟨fun k k' => ?_, ?_⟩⟩
    · obtain ⟨seg, hseg, hseg2, hseg1⟩ := commonGrid_left_of_mem ht0 htmem
      refine ⟨seg, hseg, hseg2, hseg1, fun k hk k' hk' => ?_⟩
      have hr1 := (hsupp_valid k hk).2
      have hr2 := (hsupp_valid k' hk').2
      have h1lt := hr1.1 hc3
      have h2lt := hr2.1 hc3
      unfold meetsPos
      exact lt_of_lt_of_le (max_lt hseg1 (max_lt h1lt h2lt))
        (le_min hseg2.symm.le (le_min hr1.2.2 hr2.2.2))
    · obtain ⟨seg, hseg, hseg1, hseg2⟩ := commonGrid_strict_of_not_mem ht0 htM htnot
      refine ⟨seg, hseg, hseg1, hseg2, fun k hk k' hk' => ?_⟩
      have hr1 := (hsupp_valid k hk).2
      have hr2 := (hsupp_valid k' hk').2
      have h1lt := hr1.1 hc3
      have h2lt := hr2.1 hc3
      unfold meetsPos
      exact lt_of_lt_of_le (max_lt hseg1 (max_lt h1lt h2lt))
        (le_min hseg2.le (le_min hr1.2.2 hr2.2.2))
    · simp [pairRange]
    · obtain ⟨_, hlo, hhi⟩ := hc3_bounds hc3
      obtain ⟨seg, hseg, hs1, hs2, hmeet⟩ :=
        case3_exists_seg ht0 htM hlo hhi (min_le_left M_const HV_max)
      refine ⟨seg, hseg, hs1, hs2, fun k _ k' _ => ?_⟩
      simpa [pairRangeExt, pairRange] using hmeet
  refine ⟨hpart1, hpart2, hpart3, hpart4, ?_⟩
  intro ct p f hct hsingle hpair hbridge n d i H U V c hprof hcase hH1 hH2 hHV1 hHV2
  set t := d i
  set y₀ := (1 - U) / (g * H) - ClmA4LocatingRoundedLists.layerDelta0 g H t
  set y₁ := (U - V) / ((1 - g) * H) - ClmA4LocatingRoundedLists.layerDelta1 g H t
  set supp := roundSupport (omega m) y₀ y₁
  have ht0 : 0 < t := hprof.2.2.2.1
  have htM : t ≤ M_const := hprof.2.2.1 i
  obtain ⟨_, _, hsupp_valid, hsupp_pair⟩ := hpart3 n d i H U V c hprof hcase hH1 hH2 hHV1 hHV2
  have h4 := hpart4 n d i H U V c hprof hcase hH1 hH2 hHV1 hHV2
  have hseg_ex : ∃ seg ∈ commonGridSegments,
      t ∈ Set.Icc seg.1 seg.2 ∧
      (t ∈ commonGrid → c ≠ 3 → seg.2 = t) ∧
      ∀ k ∈ supp, ∀ k' ∈ supp,
        let r₁ := pairRangeExt g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ c k
        let r₂ := pairRangeExt g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ c k'
        meetsPos seg.1 seg.2 (max r₁.1 r₂.1) (min r₁.2 r₂.2) := by
    by_cases hc3 : c = 3
    · obtain ⟨seg, hseg, hs1, hs2, hm⟩ := (h4.2 hc3).2
      refine ⟨seg, hseg, ⟨hs1, hs2⟩, fun _ hne => absurd hc3 hne, ?_⟩
      subst hc3
      exact hm
    · by_cases htmem : t ∈ commonGrid
      · obtain ⟨seg, hseg, hs2, hs1, hm⟩ := (h4.1 hc3).1 htmem
        refine ⟨seg, hseg, ⟨hs1.le, hs2.symm.le⟩, fun _ _ => hs2, fun k hk k' hk' => ?_⟩
        simpa [pairRangeExt, hc3] using hm k hk k' hk'
      · obtain ⟨seg, hseg, hs1, hs2, hm⟩ := (h4.1 hc3).2 htmem
        refine ⟨seg, hseg, ⟨hs1.le, hs2.le⟩, fun h _ => absurd h htmem, fun k hk k' hk' => ?_⟩
        simpa [pairRangeExt, hc3] using hm k hk k' hk'
  obtain ⟨seg, hseg, ht_seg, hseg_left, hseg_meet⟩ := hseg_ex
  obtain ⟨band, hband_mem, hb1, hb2, hb_eta, hb_valid, hb_cov, hb_bridge, hb_bp⟩ :=
    exists_band_for_seg ct hbridge hseg ht0 ht_seg
  have hrs := roundSupport_eq_lem81 m y₀ y₁
  have hcard : supp.card ≤ 3 := hrs.2.2
  obtain ⟨hHk_pos, hlam_nn, hlam_sum, hz1, hz2, hD1, hD2, hrk_sum_eq⟩ :=
    lem81_apply h_lem_8_1 m a₀ a₁ d₁ g ν wbar hg0 hg1 hν0 hνw
      (fun hlt => gridMult_lt_two_add_le m ha₁ hd₁ hlt)
      d i H U V c hprof hcase ⟨hrs.1, hrs.2.1⟩
  have hmeet_single : ∀ k ∈ supp,
      let r := pairRangeExt g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ c k
      meetsPos seg.1 seg.2 r.1 r.2 := by
    intro k hk
    simpa [max_self, min_self] using hseg_meet k hk k hk
  have hsingle_at : ∀ k ∈ supp,
      0 < Hk g ν wbar t c k ∧
      0 ≤ p seg.1 seg.2 c k t ∧ p seg.1 seg.2 c k t ≤ t / M_const ∧
      0 ≤ f seg.1 seg.2 c k ∧
      (∀ q : ℕ, 0 ≤ rk g ν wbar t c k q) ∧
      (let r := pairRangeExt g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ c k
       meetsPos seg.1 seg.2 r.1 r.2) ∧
      (let rkL := rkList g ν wbar t c k
       MeshTestWithSurplus ct (rivalListProb t rkL) none
         (fun π => smoothedControl t
           (predecessorMass (rivalListProb t rkL) π.precedes none)
           band.2.2.2)
         (p seg.1 seg.2 c k t) (1 - p seg.1 seg.2 c k t) 1
         (fun X => f seg.1 seg.2 c k * t * (1 - X))) := by
    intro k hk
    have hv := (hsupp_valid k hk).1
    have hm := hmeet_single k hk
    obtain ⟨_, hf0, hAt⟩ := hsingle seg hseg c k hv hm
    obtain ⟨hp0, hpM, hrk0, hmt⟩ := hAt t ht_seg
    refine ⟨hHk_pos k hk, hp0, hpM, hf0, hrk0, hm, ?_⟩
    rw [hb_eta]
    exact hmt ht0
  have hpair_at : ∀ k ∈ supp, ∀ k' ∈ supp,
      2 * t +
        (α (zk g ν wbar t c k) * (Dk g ν wbar t c k').1 +
          β (zk g ν wbar t c k) * (Dk g ν wbar t c k').2) +
        (α (zk g ν wbar t c k') * (Dk g ν wbar t c k).1 +
          β (zk g ν wbar t c k') * (Dk g ν wbar t c k).2) ≤
        p seg.1 seg.2 c k t + p seg.1 seg.2 c k' t ∧
      (k ≠ k' →
        listDist (rk g ν wbar t c k) (rk g ν wbar t c k') *
          |p seg.1 seg.2 c k t / t - p seg.1 seg.2 c k' t / t| ≤
          3 * min (f seg.1 seg.2 c k) (f seg.1 seg.2 c k') * max (1 / 2) (1 - t / M_const)) := by
    intro k hk k' hk'
    have h := hpair seg hseg c k k' (hsupp_valid k hk).1 (hsupp_valid k' hk').1
      (hsupp_pair k hk k' hk').1 (hseg_meet k hk k' hk') t ht_seg
    exact ⟨h.1, fun hne => h.2 hne ht0⟩
  let lam : ℝ × ℝ → ℝ := fun k => roundPairProb (omega m) y₀ y₁ k * H / Hk g ν wbar t c k
  obtain ⟨hpbar_lo, hpbar_hi, hpc_hi⟩ :=
    pbar_bounds (supp := supp) (lam := lam) (pk := fun k => p seg.1 seg.2 c k t)
      (z := fun k => zk g ν wbar t c k) (D := fun k => Dk g ν wbar t c k)
      hα hβ ht0 hlam_nn hlam_sum hz1 hz2 hD1 hD2
      (fun k hk => (hsingle_at k hk).2.2.1)
      (fun k hk k' hk' => (hpair_at k hk k' hk').1)
  -- Apply Lemma 8.2 using `ULift` to match `S_lem_8_2`'s universe parameter.
  have hpStar_ex : ∃ pStar : ℝ,
      (∑ k ∈ supp, lam k * p seg.1 seg.2 c k t) ≤ pStar ∧
      pStar ≤ t / M_const ∧
      MeshTestPasses ct (rivalListProb t (rStarList g H V t y₀ y₁)) none
        (fun π => smoothedControl t
          (predecessorMass (rivalListProb t (rStarList g H V t y₀ y₁)) π.precedes none)
          band.2.2.2)
        pStar (1 - pStar) 1 := by
    let emb : ℝ × ℝ ↪ ULift (ℝ × ℝ) := ⟨ULift.up, ULift.up_injective⟩
    let sU := supp.map emb
    have hM_eq := sec7M_eq_M_const_raceT
    have h82 := h_lem_8_2 ct hct t ht0 (hM_eq.symm ▸ htM) band.2.2.2 hb_valid
      sU (by simpa [sU] using hcard)
      (fun u => rkList g ν wbar t c u.down)
      (rStarList g H V t y₀ y₁)
      (fun u => lam u.down)
      (fun u => p seg.1 seg.2 c u.down t)
      (fun u => f seg.1 seg.2 c u.down)
      (fun u hu => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hu
        exact rkList_nonneg (hsingle_at k hk).2.2.2.2.1)
      (fun u hu => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hu
        have hv := (hsupp_valid k hk).1
        have hk1 : (1 : ℝ) ≤ k.1 := hv.2.2.1
        have hk2 : (0 : ℝ) ≤ k.2 := by
          have := hv.2.2.2.2.1
          split_ifs at this <;> linarith
        exact rkList_sum hg0 hg1 hν0 hk1 hk2)
      (fun u hu => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hu
        exact hlam_nn k hk)
      (by simpa [sU, emb] using hlam_sum)
      (fun l => by
        simp only [sU, Finset.sum_map, emb, Function.Embedding.coeFn_mk,
          rkList_getD, rStarList_getD]
        exact hrk_sum_eq (l + 1))
      (fun u hu => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hu
        exact ⟨(hsingle_at k hk).2.1, hM_eq.symm ▸ (hsingle_at k hk).2.2.1⟩)
      (fun u hu => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hu
        exact (hsingle_at k hk).2.2.2.1)
      (fun u hu => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hu
        exact meshTest_to_auxListTest ct band.2.2.2 t
          (p seg.1 seg.2 c k t) (f seg.1 seg.2 c k) (rkList g ν wbar t c k)
          (hsingle_at k hk).2.2.2.2.2.2)
      (fun u₁ hu₁ u₂ hu₂ hne => by
        obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_map.mp hu₁
        obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_map.mp hu₂
        have hkne : k₁ ≠ k₂ := fun h => hne (by rw [h])
        simp only [emb, Function.Embedding.coeFn_mk]
        unfold FeeIneq
        rw [hM_eq, rivalListDist_rkList]
        exact (hpair_at k₁ hk₁ k₂ hk₂).2 hkne)
    obtain ⟨pStar, hp_lo, hp_valid, hp_test⟩ := h82
    have havg : avgPrice sU (fun u => lam u.down) (fun u => p seg.1 seg.2 c u.down t) =
        ∑ k ∈ supp, lam k * p seg.1 seg.2 c k t := by
      simp [avgPrice, sU, emb]
    rw [havg] at hp_lo
    have hlen : ∀ u ∈ sU, (rkList g ν wbar t c u.down).length ≤
        (rStarList g H V t y₀ y₁).length := by
      intro u hu
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨hc1, hc2⟩ := roundSupport_natCeil_le m hk
      simp only [rkList, rStarList, List.length_map, List.length_range, emb,
        Function.Embedding.coeFn_mk]
      exact max_le_max_left 1 (max_le_max hc1 hc2)
    have hmt := hp_test (rStarList g H V t y₀ y₁).length le_rfl hlen
    exact ⟨pStar, hp_lo, hM_eq ▸ hp_valid.2,
      meshTestPasses_of_def57 ct band.2.2.2 t pStar (rStarList g H V t y₀ y₁) hmt⟩
  exact ⟨seg, hseg, band, hband_mem, ht_seg, hseg_left, hcard, hsingle_at, hpair_at,
    ⟨hlam_nn, hlam_sum, hz1, hz2, hD1, hD2, hrk_sum_eq,
      hpbar_lo, hpbar_hi, hpc_hi, hpStar_ex⟩,
    hb1, hb2, hb_eta, hb_cov, hb_bridge, hb_bp⟩

end UL
