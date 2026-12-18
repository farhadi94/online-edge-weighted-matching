import UL.Proof.prop_6_1.RaceP.Basics
import UL.Def.def_fixed_box
import UL.Def.def_fixed_box_worst_rival
import UL.Stmt.clm_v1
import UL.Stmt.clm_v3
import UL.Stmt.clm_v5
import UL.Stmt.clm_fixed_box_props
import UL.Stmt.clm_all_vertices_small
set_option autoImplicit false

namespace UL.Proof_prop_6_1_RaceP

lemma clmV3_M_eq : ClmV3.M = sec7M := by
  rw [ClmV3.M, sec7M_eq]

lemma clmV3_delta_eq : ClmV3.delta = sec7Delta := by
  rw [ClmV3.delta, sec7Delta_eq]

lemma clmV3_excess_eq {ι : Type} [Fintype ι] (d : ι → ℝ) (c : ℝ) :
    ClmV3.excess d c = totalExcess d c := rfl

lemma toFixedBox_valid {b : ClmV3.FixedBox} (hb : b.Valid) :
    (ClmV5.toFixedBox b).Valid := by
  rcases hb with ⟨hh, hhHm, hHmH, _, _, _, _, _, _, hα, hβ⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [ClmV5.toFixedBox]
  · exact_mod_cast hh.le
  · exact_mod_cast hhHm
  · exact_mod_cast hHmH
  · exact_mod_cast hα
  · exact_mod_cast hβ

lemma toFixedBox_priceCurve_eq (b : ClmV3.FixedBox) (t : ℝ) :
    (ClmV5.toFixedBox b).priceCurve t = ClmV3.priceCurve b t := by
  simp only [FixedBox.priceCurve, ClmV3.priceCurve, ClmV5.toFixedBox, clmV3_delta_eq]

lemma mem_toFixedBox_region_of_inRegion {ι : Type} [Fintype ι]
    {b : ClmV3.FixedBox} {d : ι → ℝ}
    (hd : d ∈ stdSimplex ℝ ι) (hle : ∀ j, d j ≤ sec7M)
    (hin : ClmV3.inRegion b d) :
    d ∈ (ClmV5.toFixedBox b).region ι := by
  rcases hin with ⟨h1, h2, h3, h4⟩
  refine ⟨hd, hle, h1, h2, h3, ?_⟩
  intro hβ
  have hβ' : 0 < b.beta := by
    simp only [ClmV5.toFixedBox] at hβ
    exact_mod_cast hβ
  exact h4 hβ'

lemma isClosed_fixedBox_region (fb : FixedBox) (ι : Type*) [Fintype ι] :
    IsClosed (fb.region ι) := by
  have heq : fb.region ι =
      smallSet ι ∩
      {d | fb.l ≤ totalExcess d fb.h} ∩
      {d | totalExcess d fb.h ≤ fb.U} ∩
      {d | totalExcess d fb.H ≤ fb.V} ∩
      {d | 0 < fb.β → fb.m ≤ totalExcess d fb.H_minus} := by
    ext d
    simp only [FixedBox.region, smallSet, Set.mem_setOf_eq, Set.mem_inter_iff]
    tauto
  rw [heq]
  refine ((((isClosed_smallSet ι).inter ?_).inter ?_).inter ?_).inter ?_
  · exact isClosed_le continuous_const (continuous_totalExcess fb.h)
  · exact isClosed_le (continuous_totalExcess fb.h) continuous_const
  · exact isClosed_le (continuous_totalExcess fb.H) continuous_const
  · by_cases hβ : 0 < fb.β
    · have : {d : ι → ℝ | 0 < fb.β → fb.m ≤ totalExcess d fb.H_minus} =
          {d : ι → ℝ | fb.m ≤ totalExcess d fb.H_minus} := by
        ext d; simp [hβ]
      rw [this]
      exact isClosed_le continuous_const (continuous_totalExcess fb.H_minus)
    · have : {d : ι → ℝ | 0 < fb.β → fb.m ≤ totalExcess d fb.H_minus} = Set.univ := by
        ext d; simp [hβ]
      rw [this]
      exact isClosed_univ

lemma continuous_fixedBox_priceCurve (fb : FixedBox) :
    Continuous fb.priceCurve := by
  unfold FixedBox.priceCurve
  refine (continuous_const.mul continuous_id).max ?_
  refine (continuous_id.add (continuous_const.mul ?_)).add (continuous_const.mul ?_)
  · exact ((continuous_id.sub continuous_const).max continuous_const).sub
      (continuous_const.mul continuous_id)
  · exact ((continuous_id.sub continuous_const).max continuous_const).sub
      (continuous_const.mul continuous_id)

/-! ### Worst-case rival list of a fixed box -/

lemma worstRivalPrefix_mono {fb : FixedBox} {t : ℝ}
    (hh : 0 ≤ fb.h) (hH : 0 ≤ fb.H)
    (ht1 : t ≤ 1)
    (hu : max (t - fb.h) 0 ≤ fb.U)
    (hv : max (t - fb.H) 0 ≤ fb.V) :
    Monotone (fb.worstRivalPrefix t) := by
  refine monotone_nat_of_le_succ fun k => ?_
  cases k with
  | zero =>
    simp only [Nat.zero_add, FixedBox.worstRivalPrefix, ↓reduceIte, Nat.one_ne_zero,
      Nat.cast_one, one_mul]
    exact le_min (by linarith) (le_min (by linarith) (by linarith))
  | succ k =>
    simp only [FixedBox.worstRivalPrefix, Nat.succ_ne_zero, ↓reduceIte]
    refine min_le_min le_rfl (min_le_min ?_ ?_)
    · push_cast; linarith
    · push_cast; linarith

lemma worstRivalPrefix_eq_one_sub {fb : FixedBox} {t : ℝ}
    (hh : 0 < fb.h) (hH : 0 < fb.H)
    (hU : 0 ≤ fb.U) (hV : 0 ≤ fb.V)
    (ht0 : 0 ≤ t)
    (hu : max (t - fb.h) 0 ≤ fb.U)
    (hv : max (t - fb.H) 0 ≤ fb.V)
    {k : ℕ} (hk : fb.worstRivalLength ≤ k) :
    fb.worstRivalPrefix t k = 1 - t := by
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hkh_nat : Nat.ceil (1 / fb.h) ≤ k := by
    have h0 : min (0 : ℝ) (min fb.U fb.V) = 0 := min_eq_left (le_min hU hV)
    have hle : Nat.ceil ((1 - min 0 (min fb.U fb.V)) / fb.h) ≤ fb.worstRivalLength :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    rw [h0, sub_zero] at hle
    exact le_trans hle hk
  have hkH_nat : Nat.ceil (1 / fb.H) ≤ k := by
    have h0 : min (0 : ℝ) fb.V = 0 := min_eq_left hV
    have hle : Nat.ceil ((1 - min 0 fb.V) / fb.H) ≤ fb.worstRivalLength :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    rw [h0, sub_zero] at hle
    exact le_trans hle hk
  have hkh : 1 ≤ (k : ℝ) * fb.h := by
    have h1 : 1 / fb.h ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hkh_nat)
    exact (div_le_iff₀ hh).mp h1
  have hkH : 1 ≤ (k : ℝ) * fb.H := by
    have h1 : 1 / fb.H ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hkH_nat)
    exact (div_le_iff₀ hH).mp h1
  have hkne : k ≠ 0 := by omega
  simp only [FixedBox.worstRivalPrefix, hkne, ↓reduceIte]
  exact min_eq_left (le_min (by linarith) (by linarith))

lemma sum_range_worstRivalEntry (fb : FixedBox) (t : ℝ) (p : ℕ) :
    ∑ idx ∈ Finset.range p, fb.worstRivalEntry t (idx + 1) = fb.worstRivalPrefix t p := by
  induction p with
  | zero => simp [FixedBox.worstRivalPrefix]
  | succ p ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [FixedBox.worstRivalEntry, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    ring

lemma worstRivalList_isRivalList_and_majorizes {ι : Type*} [Fintype ι] [DecidableEq ι]
    {fb : FixedBox} (hh : 0 < fb.h) (hhH : fb.h ≤ fb.H)
    (hU : 0 ≤ fb.U) (hV : 0 ≤ fb.V)
    {d : ι → ℝ} (hd_reg : d ∈ fb.region ι) (i : ι) :
    let t := d i
    let rStar := fb.worstRivalList t
    IsRivalList (1 - t) (rStar : Multiset ℝ) ∧
    ∀ {m : ℕ} (a : Fin m → ℝ), (List.ofFn a : Multiset ℝ) = rivalList d i →
      Majorizes (fun k : Fin rStar.length => rStar[k]) a := by
  dsimp only
  rcases hd_reg with ⟨hd, _, _, hAh, hAH, _⟩
  have hH : 0 < fb.H := lt_of_lt_of_le hh hhH
  have ht0 : 0 ≤ d i := hd.1 i
  have ht1 : d i ≤ 1 := by
    have := Finset.single_le_sum (fun j _ => hd.1 j) (Finset.mem_univ i)
    linarith [hd.2]
  have hti_h : max (d i - fb.h) 0 ≤ totalExcess d fb.h := by
    unfold totalExcess
    exact Finset.single_le_sum (f := fun j => max (d j - fb.h) 0)
      (fun j _ => le_max_right _ _) (Finset.mem_univ i)
  have hti_H : max (d i - fb.H) 0 ≤ totalExcess d fb.H := by
    unfold totalExcess
    exact Finset.single_le_sum (f := fun j => max (d j - fb.H) 0)
      (fun j _ => le_max_right _ _) (Finset.mem_univ i)
  have hu : max (d i - fb.h) 0 ≤ fb.U := le_trans hti_h hAh
  have hv : max (d i - fb.H) 0 ≤ fb.V := le_trans hti_H hAH
  have hmono := worstRivalPrefix_mono hh.le hH.le ht1 hu hv
  have hentry_nonneg : ∀ idx : ℕ, 0 ≤ fb.worstRivalEntry (d i) (idx + 1) := by
    intro idx
    simp only [FixedBox.worstRivalEntry, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact sub_nonneg.mpr (hmono (Nat.le_succ idx))
  have hr_sum : (fb.worstRivalList (d i)).sum = 1 - d i := by
    unfold FixedBox.worstRivalList
    rw [list_range_map_sum, sum_range_worstRivalEntry]
    exact worstRivalPrefix_eq_one_sub hh hH hU hV ht0 hu hv le_rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [Multiset.mem_coe, FixedBox.worstRivalList, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨idx, _, rfl⟩
    exact hentry_nonneg idx
  · simpa using hr_sum
  · intro m a ha
    let rStar := fb.worstRivalList (d i)
    have ha_nonneg : ∀ j : Fin m, 0 ≤ a j := by
      intro j
      have hmem : a j ∈ (List.ofFn a : Multiset ℝ) := by
        simp [List.mem_ofFn]
      rw [ha, rivalList, Multiset.mem_map] at hmem
      rcases hmem with ⟨x, _, hx⟩
      rw [← hx]; exact hd.1 x
    have hb_nonneg : ∀ k : Fin rStar.length, 0 ≤ rStar[k] := by
      intro k
      have hk : rStar[k] = fb.worstRivalEntry (d i) (k.1 + 1) := by
        change ((List.range fb.worstRivalLength).map
          (fun idx => fb.worstRivalEntry (d i) (idx + 1)))[k.1]'k.2 = _
        rw [List.getElem_map, List.getElem_range]
      rw [hk]
      exact hentry_nonneg k.1
    have hmap_sum : ∀ f : ℝ → ℝ,
        ∑ j : Fin m, f (a j) = ∑ x ∈ (Finset.univ : Finset ι).erase i, f (d x) := by
      intro f
      have h1 := congrArg (fun s : Multiset ℝ => (s.map f).sum) ha
      dsimp only at h1
      rw [Multiset.map_coe, List.map_ofFn, Multiset.sum_coe, Fin.sum_ofFn,
        rivalList, Multiset.map_map] at h1
      exact h1
    have ha_sum : ∑ j : Fin m, a j = 1 - d i := by
      have h1 := hmap_sum id
      simp only [id_eq, Finset.sum_erase_eq_sub (Finset.mem_univ i), hd.2] at h1
      exact h1
    have hb_sum : ∑ k : Fin rStar.length, rStar[k] = 1 - d i := by
      rw [← Fin.sum_ofFn (fun k : Fin rStar.length => rStar[k])]
      have hof : List.ofFn (fun k : Fin rStar.length => rStar[k]) = rStar :=
        List.ext_getElem (by simp) (fun j _ _ => by simp)
      rw [hof]
      exact hr_sum
    refine majorizes_of_subset_sum_le _ _ ha_nonneg hb_nonneg (ha_sum.trans hb_sum.symm) ?_
    intro p hp1 hpk S hSc
    have hpref_eq : prefixSum (padZeros (max m rStar.length) (fun k : Fin rStar.length => rStar[k])) p =
        fb.worstRivalPrefix (d i) p := by
      let K := fb.worstRivalLength
      have hlen : rStar.length = K := by simp [rStar, FixedBox.worstRivalList, K]
      have hstep :
          prefixSum (padZeros (max m rStar.length) (fun k : Fin rStar.length => rStar[k])) p =
          ∑ idx ∈ Finset.range (min p K), fb.worstRivalEntry (d i) (idx + 1) := by
        unfold prefixSum padZeros
        calc ∑ j : Fin (max m rStar.length),
              (if (j : ℕ) < p then
                (if h : (j : ℕ) < rStar.length then rStar[(⟨j.1, h⟩ : Fin rStar.length)] else 0)
              else 0)
            = ∑ j : Fin (max m rStar.length),
                if (j : ℕ) < min p K then fb.worstRivalEntry (d i) (j.1 + 1) else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hjp : (j : ℕ) < p
              · by_cases hjK : (j : ℕ) < rStar.length
                · have hjm : (j : ℕ) < min p K := by omega
                  simp only [hjp, hjK, hjm, ↓reduceIte, ↓reduceDIte]
                  change ((List.range fb.worstRivalLength).map
                    (fun idx => fb.worstRivalEntry (d i) (idx + 1)))[j.1]'hjK = _
                  rw [List.getElem_map, List.getElem_range]
                · have hjm : ¬ (j : ℕ) < min p K := by omega
                  simp [hjp, hjK, hjm]
              · have hjm : ¬ (j : ℕ) < min p K := by omega
                simp [hjp, hjm]
          _ = ∑ idx ∈ Finset.range (max m rStar.length),
                if idx < min p K then fb.worstRivalEntry (d i) (idx + 1) else 0 :=
              Fin.sum_univ_eq_sum_range
                (fun idx => if idx < min p K then fb.worstRivalEntry (d i) (idx + 1) else 0)
                (max m rStar.length)
          _ = ∑ idx ∈ (Finset.range (max m rStar.length)).filter (fun idx => idx < min p K),
                fb.worstRivalEntry (d i) (idx + 1) := (Finset.sum_filter _ _).symm
          _ = ∑ idx ∈ Finset.range (min p K), fb.worstRivalEntry (d i) (idx + 1) := by
              congr 1
              ext idx
              simp only [Finset.mem_filter, Finset.mem_range]
              constructor
              · exact fun h => h.2
              · intro h
                exact ⟨lt_of_lt_of_le h (le_trans (min_le_left _ _) hpk), h⟩
      rw [hstep, sum_range_worstRivalEntry]
      by_cases hpK : p ≤ K
      · rw [min_eq_left hpK]
      · have hKp : K ≤ p := le_of_not_ge hpK
        rw [min_eq_right hKp,
          worstRivalPrefix_eq_one_sub hh hH hU hV ht0 hu hv le_rfl,
          worstRivalPrefix_eq_one_sub hh hH hU hV ht0 hu hv hKp]
    rw [hpref_eq]
    have hpne : p ≠ 0 := by omega
    simp only [FixedBox.worstRivalPrefix, hpne, ↓reduceIte]
    have hbound_c : ∀ c : ℝ, 0 ≤ c →
        ∑ j ∈ S, a j ≤ (p : ℝ) * c + totalExcess d c - max (d i - c) 0 := by
      intro c hc
      have h1 : ∑ j ∈ S, a j ≤ ∑ j ∈ S, (c + max (a j - c) 0) :=
        Finset.sum_le_sum fun j _ => by linarith [le_max_left (a j - c) 0]
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
      have h2 : (S.card : ℝ) * c ≤ (p : ℝ) * c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hSc) hc
      have h3 : ∑ j ∈ S, max (a j - c) 0 ≤ ∑ j : Fin m, max (a j - c) 0 :=
        Finset.sum_le_univ_sum_of_nonneg (f := fun j => max (a j - c) 0)
          fun j => le_max_right _ _
      have h4 : ∑ j : Fin m, max (a j - c) 0 = totalExcess d c - max (d i - c) 0 := by
        rw [hmap_sum (fun x => max (x - c) 0),
          Finset.sum_erase_eq_sub (Finset.mem_univ i), totalExcess]
      linarith
    refine le_min ?_ (le_min ?_ ?_)
    · calc ∑ j ∈ S, a j ≤ ∑ j : Fin m, a j := Finset.sum_le_univ_sum_of_nonneg ha_nonneg
        _ = 1 - d i := ha_sum
    · linarith [hbound_c fb.h hh.le]
    · linarith [hbound_c fb.H hH.le]

lemma fixedBox_bounds {ι : Type} [Fintype ι]
    (h_clm_v3 : S_clm_v3) (h_clm_fixed_box_props : S_clm_fixed_box_props.{0})
    {b0 : ClmV3.FixedBox} (hb0 : b0 ∈ ClmV3.tailBoxes ++ ClmV3.bridgeBoxes)
    {d : ι → ℝ} (hd : d ∈ (ClmV5.toFixedBox b0).region ι) :
    (∀ i : ι, sec7Delta * d i ≤ (ClmV5.toFixedBox b0).priceCurve (d i) ∧
      (ClmV5.toFixedBox b0).priceCurve (d i) ≤ d i / sec7M) ∧
    1 ≤ ∑ i : ι, (ClmV5.toFixedBox b0).priceCurve (d i) := by
  have hb_valid : b0.Valid := h_clm_v3.1 b0 hb0
  have hfb_valid : (ClmV5.toFixedBox b0).Valid := toFixedBox_valid hb_valid
  obtain ⟨hsum, hcap⟩ := (h_clm_fixed_box_props _ hfb_valid).1 d hd
  refine ⟨fun i => ⟨le_max_left _ _, ?_⟩, hsum⟩
  rw [toFixedBox_priceCurve_eq, ← clmV3_M_eq]
  refine h_clm_v3.2.2.2 b0 hb0 (d i) (hd.1.1 i) ?_
  have hi := hcap i
  simpa only [ClmV5.toFixedBox, clmV3_M_eq] using hi

lemma fixedBox_feasible {ι : Type} [Fintype ι] [DecidableEq ι]
    (h_clm_v1 : S_clm_v1) (h_clm_v3 : S_clm_v3) (h_clm_v5 : S_clm_v5)
    (h_clm_fixed_box_props : S_clm_fixed_box_props.{0})
    (h_lem_7_1 : S_lem_7_1.{0}) (h_clm_all_vertices_small : S_clm_all_vertices_small.{0})
    {b0 : ClmV3.FixedBox} (hb0 : b0 ∈ ClmV3.tailBoxes ++ ClmV3.bridgeBoxes)
    {d : ι → ℝ} (hd : d ∈ (ClmV5.toFixedBox b0).region ι)
    (i : ι) (hi : 0 < d i)
    (b : ℝ) (hb : b ∈ Set.Icc (sec7Delta * d i) ((ClmV5.toFixedBox b0).priceCurve (d i))) :
    ∃ Z : PermanentOrder ι → ℝ → ℝ,
      (∀ π : PermanentOrder ι, IsControl (d i) (alg1PredMass d π i) (Z π)) ∧
      ∀ s ∈ ({0, 1 - b} : Set ℝ), ∀ σ ∈ ({0, 1} : Set ℝ),
        meshTestPasses paperCostTable i d Z b s σ := by
  let fb := ClmV5.toFixedBox b0
  have hb_valid : b0.Valid := h_clm_v3.1 b0 hb0
  have hfb_valid : fb.Valid := toFixedBox_valid hb_valid
  have hbounds := (fixedBox_bounds h_clm_v3 h_clm_fixed_box_props hb0 hd).1 i
  have hcap := ((h_clm_fixed_box_props fb hfb_valid).1 d hd).2 i
  have hsmall := (h_clm_all_vertices_small d hd.1 hd.2.1).1 i hi (fb.priceCurve (d i))
    hbounds.1 hbounds.2
  have hmarked : sec7Kappa (d i) * d i < fb.priceCurve (d i) →
      ∃ bUpper ∈ Set.Icc (fb.priceCurve (d i)) 1,
        meshTestPasses paperCostTable i d
          (fun π => sec7Control (d i) (predecessorMass d π.precedes i))
          bUpper (1 - bUpper) 1 := by
    intro _
    let B := fb.priceCurve (d i)
    have hB0 : 0 ≤ B := le_trans (mul_nonneg sec7Delta_nonneg hi.le) hbounds.1
    have hB1 : B ≤ 1 := by
      have hdiM : d i ≤ sec7M := hd.2.1 i
      calc B ≤ d i / sec7M := hbounds.2
        _ ≤ sec7M / sec7M := div_le_div_of_nonneg_right hdiM sec7M_pos.le
        _ = 1 := div_self sec7M_pos.ne'
    refine ⟨B, ⟨le_rfl, hB1⟩, ?_⟩
    have hh_pos : 0 < fb.h := by
      change 0 < (b0.h : ℝ); exact_mod_cast hb_valid.1
    have hhH : fb.h ≤ fb.H := le_trans hfb_valid.2.1 hfb_valid.2.2.1
    have hU : 0 ≤ fb.U := by
      change 0 ≤ (b0.U : ℝ); exact_mod_cast le_trans hb_valid.2.2.2.1 hb_valid.2.2.2.2.1
    have hV : 0 ≤ fb.V := by
      change 0 ≤ (b0.V : ℝ)
      exact_mod_cast le_trans hb_valid.2.2.2.2.2.2.1 hb_valid.2.2.2.2.2.2.2.1
    obtain ⟨hrList, hmaj⟩ :=
      worstRivalList_isRivalList_and_majorizes hh_pos hhH hU hV hd i
    have hv5 := h_clm_v5.1 b0 hb0 (d i) hi hcap
    let rPos : List ℝ := open Classical in (fb.worstRivalList (d i)).filter (fun x => decide (0 < x))
    have hpass := hv5 rPos.length le_rfl
    have hη : ValidSmoothingParam (d i) (sec7Eta (d i)) := validSmoothingParam_sec7Eta hi.le
    have hbc : ValidBenchmarkCoeffs B (1 - B) := ⟨hB0, hB1, by linarith, le_rfl⟩
    exact lem_7_1_a_of_rivalProfile h_lem_7_1 h_clm_v1 hd.1 hi
      (fb.worstRivalList (d i)) rPos rfl hrList hmaj hη hbc hpass
  obtain ⟨Z, hZc, hZt⟩ := hsmall hmarked b hb
  refine ⟨Z, fun π => ?_, hZt⟩
  rw [← predecessorMass_eq_alg1PredMass]
  exact hZc π

end UL.Proof_prop_6_1_RaceP
