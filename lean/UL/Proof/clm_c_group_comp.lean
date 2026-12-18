import UL.Stmt.clm_c_group_comp
import UL.Stmt.clm_c_pos_mass
set_option autoImplicit false

namespace UL

section Helpers

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal ProbabilityTheory BigOperators

private lemma roundDownW0_nonneg {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [FloorRing F] (W0 : ℕ) {x : F} (hx : 0 ≤ x) :
    0 ≤ UL.roundDownW0 W0 x := by
  unfold UL.roundDownW0
  have h1 : (0 : F) ≤ x * (W0 : F) := mul_nonneg hx (Nat.cast_nonneg W0)
  have h2 : (0 : ℤ) ≤ ⌊x * (W0 : F)⌋ := Int.floor_nonneg.mpr h1
  exact div_nonneg (by exact_mod_cast h2) (Nat.cast_nonneg W0)

private lemma roundDownW0_le {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [FloorRing F] {W0 : ℕ} (hW0 : 0 < W0) (x : F) :
    UL.roundDownW0 W0 x ≤ x := by
  unfold UL.roundDownW0
  have hW : (0 : F) < (W0 : F) := Nat.cast_pos.mpr hW0
  rw [div_le_iff₀ hW]
  exact Int.floor_le (x * (W0 : F))

private lemma scaleMassRounded_bounds {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [FloorRing F] {H_r H P_lb P r : F}
    (hHr0 : 0 ≤ H_r) (hHr : H_r ≤ H) (hPlb0 : 0 ≤ P_lb) (hPlb : P_lb ≤ P) (hr0 : 0 ≤ r) :
    0 ≤ UL.scaleMassRounded H_r P_lb r ∧
      UL.scaleMassRounded H_r P_lb r ≤ H * P * r := by
  unfold UL.scaleMassRounded
  have hW0 : 0 < UL.groupCompW0 := by unfold UL.groupCompW0; positivity
  have hHP0 : 0 ≤ H_r * P_lb := mul_nonneg hHr0 hPlb0
  have hr1_nonneg : 0 ≤ UL.roundDownW0 UL.groupCompW0 (H_r * P_lb) :=
    roundDownW0_nonneg UL.groupCompW0 hHP0
  have hr1_le : UL.roundDownW0 UL.groupCompW0 (H_r * P_lb) ≤ H_r * P_lb :=
    roundDownW0_le hW0 (H_r * P_lb)
  refine ⟨roundDownW0_nonneg UL.groupCompW0 (mul_nonneg hr1_nonneg hr0), ?_⟩
  calc UL.roundDownW0 UL.groupCompW0 (UL.roundDownW0 UL.groupCompW0 (H_r * P_lb) * r)
      ≤ UL.roundDownW0 UL.groupCompW0 (H_r * P_lb) * r := roundDownW0_le hW0 _
    _ ≤ (H_r * P_lb) * r := mul_le_mul_of_nonneg_right hr1_le hr0
    _ ≤ (H * P) * r := mul_le_mul_of_nonneg_right (mul_le_mul hHr hPlb hPlb0 (le_trans hHr0 hHr)) hr0

private lemma groupComp_eq_closed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) :
    ∀ (j : ℕ) (k : ι → ℕ), (∀ l, k l ≤ m l) → (∑ l, k l = j) →
    UL.groupComp m k =
      (∏ l : ι, (Nat.choose (m l) (k l) : ℚ)) / (Nat.choose (∑ l, m l) j : ℚ) := by
  intro j
  induction j with
  | zero =>
    intro k _ hsum
    have hk0 : k = 0 := by
      ext l
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hsum.le)
    subst hk0
    unfold UL.groupComp UL.groupCompWith
    simp
  | succ j ih =>
    intro k hk hsum
    have hkne : k ≠ 0 := by
      intro h0
      simp [h0] at hsum
    conv_lhs => unfold UL.groupComp UL.groupCompWith
    rw [if_neg hkne]
    have hjn : j + 1 ≤ ∑ l, m l := by
      rw [← hsum]
      exact Finset.sum_le_sum (fun l _ => hk l)
    have hch_pos : (0 : ℚ) < (Nat.choose (∑ l, m l) (j + 1) : ℚ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hjn)
    have hnj_pos : (0 : ℚ) < ((∑ l, m l : ℕ) : ℚ) - (j + 1 : ℚ) + 1 := by
      have : (j + 1 : ℚ) ≤ ((∑ l, m l : ℕ) : ℚ) := by exact_mod_cast hjn
      linarith
    have hterm : ∀ l : ι,
        (if hkl : 0 < k l then
          id (UL.groupCompWith id m (k - Pi.single l 1) *
            (((m l : ℚ) - (k l : ℚ) + 1) / (((∑ l', (m l' : ℚ)) - (∑ l', (k l' : ℚ)) + 1))))
         else 0) =
        ((k l : ℚ) / (j + 1 : ℚ)) *
          ((∏ l' : ι, (Nat.choose (m l') (k l') : ℚ)) / (Nat.choose (∑ l', m l') (j + 1) : ℚ)) := by
      intro l
      split_ifs with hkl
      · let k' := k - Pi.single l 1
        have hk' : ∀ l', k' l' ≤ m l' := fun l' => le_trans (Nat.sub_le _ _) (hk l')
        have hsum' : ∑ l', k' l' = j := by
          have hdecomp := Finset.add_sum_erase Finset.univ k' (Finset.mem_univ l)
          have hdecomp0 := Finset.add_sum_erase Finset.univ k (Finset.mem_univ l)
          have hrest : ∑ x ∈ Finset.univ.erase l, k' x = ∑ x ∈ Finset.univ.erase l, k x := by
            refine Finset.sum_congr rfl (fun x hx => ?_)
            simp [k', Finset.ne_of_mem_erase hx]
          have hkl' : k' l + 1 = k l := by
            simp only [k', Pi.sub_apply, Pi.single_eq_same]
            exact Nat.sub_add_cancel hkl
          rw [hrest] at hdecomp
          omega
        have ih_l := ih k' hk' hsum'
        change UL.groupComp m k' * (((m l : ℚ) - (k l : ℚ) + 1) / ((∑ l', (m l' : ℚ)) - (∑ l', (k l' : ℚ)) + 1)) = _
        rw [ih_l]
        have hsum_cast : ∑ l', (k l' : ℚ) = (j + 1 : ℚ) := by exact_mod_cast hsum
        have hm_cast : ∑ l', (m l' : ℚ) = ((∑ l', m l' : ℕ) : ℚ) := by push_cast; rfl
        rw [hsum_cast, hm_cast]
        have hprod_split :
            (∏ l' : ι, (Nat.choose (m l') (k' l') : ℚ)) =
              (Nat.choose (m l) (k l - 1) : ℚ) *
                ∏ l' ∈ Finset.univ.erase l, (Nat.choose (m l') (k l') : ℚ) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun l' => (Nat.choose (m l') (k' l') : ℚ)) (Finset.mem_univ l)]
          congr 1
          · simp [k']
          · refine Finset.prod_congr rfl (fun x hx => ?_)
            simp [k', Finset.ne_of_mem_erase hx]
        have hprod_orig :
            (∏ l' : ι, (Nat.choose (m l') (k l') : ℚ)) =
              (Nat.choose (m l) (k l) : ℚ) *
                ∏ l' ∈ Finset.univ.erase l, (Nat.choose (m l') (k l') : ℚ) :=
          (Finset.mul_prod_erase Finset.univ (fun l' => (Nat.choose (m l') (k l') : ℚ)) (Finset.mem_univ l)).symm
        have hnat1 : Nat.choose (m l) (k l - 1) * (m l - k l + 1) = Nat.choose (m l) (k l) * k l := by
          have := Nat.choose_succ_right_eq (m l) (k l - 1)
          have hk_pos : k l - 1 + 1 = k l := Nat.sub_add_cancel hkl
          have hk_le := hk l
          have hsub : m l - (k l - 1) = m l - k l + 1 := by omega
          rw [hk_pos, hsub] at this
          exact this.symm
        have hnat2 : Nat.choose (∑ l', m l') j * (∑ l', m l' - j) = Nat.choose (∑ l', m l') (j + 1) * (j + 1) :=
          (Nat.choose_succ_right_eq (∑ l', m l') j).symm
        have hq1 : (Nat.choose (m l) (k l - 1) : ℚ) * ((m l : ℚ) - (k l : ℚ) + 1) =
            (Nat.choose (m l) (k l) : ℚ) * (k l : ℚ) := by
          have := congrArg (Nat.cast (R := ℚ)) hnat1
          push_cast [Nat.cast_sub (hk l)] at this
          linarith
        have hq2 : (Nat.choose (∑ l', m l') j : ℚ) * (((∑ l', m l' : ℕ) : ℚ) - (j + 1 : ℚ) + 1) =
            (Nat.choose (∑ l', m l') (j + 1) : ℚ) * (j + 1 : ℚ) := by
          have hjn' : j ≤ ∑ l', m l' := by omega
          have := congrArg (Nat.cast (R := ℚ)) hnat2
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hjn', Nat.cast_add, Nat.cast_one] at this
          linarith
        have hch_j_pos : (0 : ℚ) < (Nat.choose (∑ l', m l') j : ℚ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hfrac :
            ((Nat.choose (m l) (k l - 1) : ℚ) / (Nat.choose (∑ l', m l') j : ℚ)) *
              (((m l : ℚ) - (k l : ℚ) + 1) / (((∑ l', m l' : ℕ) : ℚ) - (j + 1 : ℚ) + 1)) =
            ((k l : ℚ) / (j + 1 : ℚ)) *
              ((Nat.choose (m l) (k l) : ℚ) / (Nat.choose (∑ l', m l') (j + 1) : ℚ)) := by
          field_simp [hch_j_pos.ne', hnj_pos.ne', hch_pos.ne']
          linear_combination (j + 1 : ℚ) * (Nat.choose (∑ l', m l') (j + 1) : ℚ) * hq1 -
            (k l : ℚ) * (Nat.choose (m l) (k l) : ℚ) * hq2
        rw [hprod_split, hprod_orig]
        calc (Nat.choose (m l) (k l - 1) : ℚ) * (∏ l' ∈ Finset.univ.erase l, (Nat.choose (m l') (k l') : ℚ)) /
              (Nat.choose (∑ l', m l') j : ℚ) *
              (((m l : ℚ) - (k l : ℚ) + 1) / (((∑ l', m l' : ℕ) : ℚ) - (j + 1 : ℚ) + 1))
            = (∏ l' ∈ Finset.univ.erase l, (Nat.choose (m l') (k l') : ℚ)) *
                (((Nat.choose (m l) (k l - 1) : ℚ) / (Nat.choose (∑ l', m l') j : ℚ)) *
                (((m l : ℚ) - (k l : ℚ) + 1) / (((∑ l', m l' : ℕ) : ℚ) - (j + 1 : ℚ) + 1))) := by ring
          _ = (∏ l' ∈ Finset.univ.erase l, (Nat.choose (m l') (k l') : ℚ)) *
                (((k l : ℚ) / (j + 1 : ℚ)) *
                ((Nat.choose (m l) (k l) : ℚ) / (Nat.choose (∑ l', m l') (j + 1) : ℚ))) := by rw [hfrac]
          _ = ((k l : ℚ) / (j + 1 : ℚ)) *
                ((Nat.choose (m l) (k l) : ℚ) * (∏ l' ∈ Finset.univ.erase l, (Nat.choose (m l') (k l') : ℚ)) /
                (Nat.choose (∑ l', m l') (j + 1) : ℚ)) := by ring
      · have hk0 : k l = 0 := Nat.eq_zero_of_not_pos hkl
        simp [hk0]
    simp_rw [hterm]
    rw [← Finset.sum_mul, ← Finset.sum_div]
    have hsum_q : ∑ l : ι, (k l : ℚ) = (j + 1 : ℚ) := by exact_mod_cast hsum
    rw [hsum_q, div_self (by positivity), one_mul]

private lemma groupCompRounded_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) :
    ∀ (j : ℕ) (k : ι → ℕ), (∀ l, k l ≤ m l) → (∑ l, k l = j) →
    0 ≤ UL.groupCompRounded m k ∧ UL.groupCompRounded m k ≤ UL.groupComp m k := by
  intro j
  induction j with
  | zero =>
    intro k _ hsum
    have hk0 : k = 0 := by
      ext l
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hsum.le)
    subst hk0
    unfold UL.groupCompRounded UL.groupComp UL.groupCompWith
    simp
  | succ j ih =>
    intro k hk hsum
    have hkne : k ≠ 0 := by intro h0; simp [h0] at hsum
    have hW0 : 0 < UL.groupCompW0 := by unfold UL.groupCompW0; positivity
    unfold UL.groupCompRounded UL.groupComp
    conv_lhs => unfold UL.groupCompWith
    conv_rhs => unfold UL.groupCompWith
    rw [if_neg hkne, if_neg hkne]
    have hjn : j + 1 ≤ ∑ l, m l := by rw [← hsum]; exact Finset.sum_le_sum (fun l _ => hk l)
    have hnj_pos : (0 : ℚ) < ((∑ l, m l : ℕ) : ℚ) - (j + 1 : ℚ) + 1 := by
      have : (j + 1 : ℚ) ≤ ((∑ l, m l : ℕ) : ℚ) := by exact_mod_cast hjn
      linarith
    have hsum_cast : ∑ l', (k l' : ℚ) = (j + 1 : ℚ) := by exact_mod_cast hsum
    have hm_cast : ∑ l', (m l' : ℚ) = ((∑ l', m l' : ℕ) : ℚ) := by push_cast; rfl
    have hterm : ∀ l : ι,
        (0 ≤ if hkl : 0 < k l then
          UL.roundDownW0 UL.groupCompW0 (UL.groupCompWith (UL.roundDownW0 UL.groupCompW0) m (k - Pi.single l 1) *
            (((m l : ℚ) - (k l : ℚ) + 1) / ((∑ l', (m l' : ℚ)) - (∑ l', (k l' : ℚ)) + 1))) else 0) ∧
        (if hkl : 0 < k l then
          UL.roundDownW0 UL.groupCompW0 (UL.groupCompWith (UL.roundDownW0 UL.groupCompW0) m (k - Pi.single l 1) *
            (((m l : ℚ) - (k l : ℚ) + 1) / ((∑ l', (m l' : ℚ)) - (∑ l', (k l' : ℚ)) + 1))) else 0) ≤
        (if hkl : 0 < k l then
          id (UL.groupCompWith id m (k - Pi.single l 1) *
            (((m l : ℚ) - (k l : ℚ) + 1) / ((∑ l', (m l' : ℚ)) - (∑ l', (k l' : ℚ)) + 1))) else 0) := by
      intro l
      split_ifs with hkl
      · let k' := k - Pi.single l 1
        have hk' : ∀ l', k' l' ≤ m l' := fun l' => le_trans (Nat.sub_le _ _) (hk l')
        have hsum' : ∑ l', k' l' = j := by
          have hdecomp := Finset.add_sum_erase Finset.univ k' (Finset.mem_univ l)
          have hdecomp0 := Finset.add_sum_erase Finset.univ k (Finset.mem_univ l)
          have hrest : ∑ x ∈ Finset.univ.erase l, k' x = ∑ x ∈ Finset.univ.erase l, k x := by
            refine Finset.sum_congr rfl (fun x hx => ?_)
            simp [k', Finset.ne_of_mem_erase hx]
          have hkl' : k' l + 1 = k l := by
            simp only [k', Pi.sub_apply, Pi.single_eq_same]
            exact Nat.sub_add_cancel hkl
          rw [hrest] at hdecomp
          omega
        obtain ⟨ih0, ih_le⟩ := ih k' hk' hsum'
        have hratio_nonneg : 0 ≤ (((m l : ℚ) - (k l : ℚ) + 1) / ((∑ l', (m l' : ℚ)) - (∑ l', (k l' : ℚ)) + 1)) := by
          have hk_le : (k l : ℚ) ≤ (m l : ℚ) := by exact_mod_cast hk l
          rw [hsum_cast, hm_cast]
          exact div_nonneg (by linarith) hnj_pos.le
        refine ⟨roundDownW0_nonneg UL.groupCompW0 (mul_nonneg ih0 hratio_nonneg), ?_⟩
        exact (roundDownW0_le hW0 _).trans (mul_le_mul_of_nonneg_right ih_le hratio_nonneg)
      · exact ⟨le_rfl, le_rfl⟩
    exact ⟨Finset.sum_nonneg (fun l _ => (hterm l).1), Finset.sum_le_sum (fun l _ => (hterm l).2)⟩

private noncomputable def predSet (W : Type*) [Fintype W] (θ : Option W → ℝ) : Finset W :=
  Finset.univ.filter (fun w : W => θ (some w) < θ none)

private lemma isProb_restrict_Icc :
    IsProbabilityMeasure (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rw [MeasureTheory.isProbabilityMeasure_iff, Measure.restrict_apply_univ, Real.volume_Icc]
  simp

private lemma measurableSet_predSet_eq {W : Type*} [Fintype W] [DecidableEq W] (S : Finset W) :
    MeasurableSet {θ : Option W → ℝ | predSet W θ = S} := by
  have hset : {θ : Option W → ℝ | predSet W θ = S} =
      (⋂ w ∈ S, {θ | θ (some w) < θ none}) ∩ (⋂ w ∉ S, {θ | ¬ (θ (some w) < θ none)}) := by
    ext θ
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, predSet, Finset.ext_iff,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨fun w hw => (h w).mpr hw, fun w hw => by simpa [hw] using h w⟩
    · rintro ⟨h1, h2⟩ w
      by_cases hw : w ∈ S
      · exact ⟨fun _ => hw, fun _ => h1 w hw⟩
      · exact ⟨fun h => (h2 w hw h).elim, fun h => (hw h).elim⟩
  rw [hset]
  refine MeasurableSet.inter ?_ ?_
  · refine Finset.measurableSet_biInter S (fun w _ => ?_)
    exact measurableSet_lt (measurable_pi_apply (some w)) (measurable_pi_apply none)
  · refine MeasurableSet.iInter (fun w => MeasurableSet.iInter (fun _ => ?_))
    exact (measurableSet_lt (measurable_pi_apply (some w)) (measurable_pi_apply none)).compl

private lemma perm_of_finset_card_eq {W : Type*} [Fintype W] [DecidableEq W]
    {S₁ S₂ : Finset W} (hcard : S₁.card = S₂.card) :
    ∃ π : Equiv.Perm W, ∀ w : W, w ∈ S₁ ↔ π w ∈ S₂ := by
  have hcard' : Fintype.card (S₁ : Set W) = Fintype.card (S₂ : Set W) := by
    simpa [Fintype.card_coe] using hcard
  have hc : Fintype.card ((S₁ : Set W)ᶜ : Set W) = Fintype.card ((S₂ : Set W)ᶜ : Set W) := by
    have h1 : Fintype.card ((S₁ : Set W)ᶜ : Set W) = Fintype.card { x : W // x ∉ S₁ } :=
      Fintype.card_congr (Equiv.subtypeEquivRight (by simp))
    have h2 : Fintype.card ((S₂ : Set W)ᶜ : Set W) = Fintype.card { x : W // x ∉ S₂ } :=
      Fintype.card_congr (Equiv.subtypeEquivRight (by simp))
    rw [h1, h2, Fintype.card_subtype_compl (· ∈ S₁), Fintype.card_subtype_compl (· ∈ S₂)]
    simpa [Fintype.card_coe] using congrArg (Fintype.card W - ·) hcard
  let e1 : (S₁ : Set W) ≃ (S₂ : Set W) := Fintype.equivOfCardEq hcard'
  let e2 : ((S₁ : Set W)ᶜ : Set W) ≃ ((S₂ : Set W)ᶜ : Set W) := Fintype.equivOfCardEq hc
  let π : Equiv.Perm W :=
    (Equiv.Set.sumCompl (S₁ : Set W)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.Set.sumCompl (S₂ : Set W)))
  refine ⟨π, fun w => ?_⟩
  by_cases hw : w ∈ S₁
  · have hv' : w ∈ (S₁ : Set W) := hw
    have hsum : (Equiv.Set.sumCompl (S₁ : Set W)).symm w = Sum.inl ⟨w, hv'⟩ := by
      rw [Equiv.symm_apply_eq]
      exact (Equiv.Set.sumCompl_apply_inl (S₁ : Set W) ⟨w, hv'⟩).symm
    have hπ : π w = (e1 ⟨w, hv'⟩ : W) := by
      change (Equiv.Set.sumCompl (S₂ : Set W)) (Sum.map e1 e2 ((Equiv.Set.sumCompl (S₁ : Set W)).symm w)) = _
      rw [hsum, Sum.map_inl, Equiv.Set.sumCompl_apply_inl]
    rw [hπ]
    exact ⟨fun _ => (e1 ⟨w, hv'⟩).2, fun _ => hv'⟩
  · have hv' : w ∉ (S₁ : Set W) := hw
    have hsum : (Equiv.Set.sumCompl (S₁ : Set W)).symm w = Sum.inr ⟨w, hv'⟩ := by
      rw [Equiv.symm_apply_eq]
      exact (Equiv.Set.sumCompl_apply_inr (S₁ : Set W) ⟨w, hv'⟩).symm
    have hπ : π w = (e2 ⟨w, hv'⟩ : W) := by
      change (Equiv.Set.sumCompl (S₂ : Set W)) (Sum.map e1 e2 ((Equiv.Set.sumCompl (S₁ : Set W)).symm w)) = _
      rw [hsum, Sum.map_inr, Equiv.Set.sumCompl_apply_inr]
    rw [hπ]
    have hnot : (e2 ⟨w, hv'⟩ : W) ∉ S₂ := (e2 ⟨w, hv'⟩).2
    exact ⟨fun h => (hv' h).elim, fun h => (hnot h).elim⟩

private lemma measureReal_predSet_eq_of_card_eq {W : Type*} [Fintype W] [DecidableEq W]
    {C : Set ℝ} (hC : MeasurableSet C) {S₁ S₂ : Finset W} (hcard : S₁.card = S₂.card) :
    let P_W : Measure (Option W → ℝ) :=
      Measure.pi (fun _ : Option W => volume.restrict (Set.Icc (0 : ℝ) 1))
    P_W.real {θ | θ none ∈ C ∧ predSet W θ = S₁} =
      P_W.real {θ | θ none ∈ C ∧ predSet W θ = S₂} := by
  intro P_W
  haveI : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := isProb_restrict_Icc
  obtain ⟨π, hπ⟩ := perm_of_finset_card_eq hcard
  let e : Equiv.Perm (Option W) := Equiv.optionCongr π
  let Φ := MeasurableEquiv.piCongrLeft (fun _ : Option W => ℝ) e
  have hmp : MeasurePreserving Φ P_W P_W :=
    measurePreserving_piCongrLeft (fun _ : Option W => volume.restrict (Set.Icc (0 : ℝ) 1)) e
  let E₁ : Set (Option W → ℝ) := {θ | θ none ∈ C ∧ predSet W θ = S₁}
  let E₂ : Set (Option W → ℝ) := {θ | θ none ∈ C ∧ predSet W θ = S₂}
  have hE₂_meas : MeasurableSet E₂ :=
    (hC.preimage (measurable_pi_apply none)).inter (measurableSet_predSet_eq S₂)
  have hpre : Φ ⁻¹' E₂ = E₁ := by
    ext θ
    have hnone : Φ θ none = θ none := by
      change Φ θ (e none) = θ none
      exact @MeasurableEquiv.piCongrLeft_apply_apply (Option W) (Option W) e (fun _ => ℝ) _ θ none
    have hpred : predSet W (Φ θ) = S₂ ↔ predSet W θ = S₁ := by
      rw [Finset.ext_iff, Finset.ext_iff]
      constructor
      · intro h w
        have h1 := h (π w)
        have hsome : Φ θ (some (π w)) = θ (some w) := by
          change Φ θ (e (some w)) = θ (some w)
          exact @MeasurableEquiv.piCongrLeft_apply_apply (Option W) (Option W) e (fun _ => ℝ) _ θ (some w)
        simp only [predSet, Finset.mem_filter, Finset.mem_univ, true_and, hnone, hsome] at h1 ⊢
        rw [h1, ← hπ w]
      · intro h w
        have h1 := h (π.symm w)
        have hsome : Φ θ (some w) = θ (some (π.symm w)) := by
          have hv : (some w : Option W) = e (some (π.symm w)) := by simp [e]
          rw [hv]
          exact @MeasurableEquiv.piCongrLeft_apply_apply (Option W) (Option W) e (fun _ => ℝ) _ θ (some (π.symm w))
        simp only [predSet, Finset.mem_filter, Finset.mem_univ, true_and, hnone, hsome] at h1 ⊢
        rw [h1, hπ (π.symm w), π.apply_symm_apply]
    simp only [Set.mem_preimage, E₁, E₂, Set.mem_setOf_eq, hnone, hpred]
  change P_W.real E₁ = P_W.real E₂
  rw [← hpre, hmp.measureReal_preimage hE₂_meas.nullMeasurableSet]

private lemma measureReal_predSet_mem_finset {W : Type*} [Fintype W] [DecidableEq W]
    {C : Set ℝ} (hC : MeasurableSet C) {d : ℕ}
    (F : Finset (Finset W)) (hF : ∀ S ∈ F, S.card = d)
    {c : ℝ} (hc : ∀ S : Finset W, S.card = d →
      (Measure.pi (fun _ : Option W => volume.restrict (Set.Icc (0 : ℝ) 1))).real
        {θ | θ none ∈ C ∧ predSet W θ = S} = c) :
    (Measure.pi (fun _ : Option W => volume.restrict (Set.Icc (0 : ℝ) 1))).real
        {θ | θ none ∈ C ∧ predSet W θ ∈ F} = (F.card : ℝ) * c := by
  let P_W : Measure (Option W → ℝ) :=
    Measure.pi (fun _ : Option W => volume.restrict (Set.Icc (0 : ℝ) 1))
  haveI : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := isProb_restrict_Icc
  haveI : IsProbabilityMeasure P_W := Measure.pi.instIsProbabilityMeasure _
  let f : Finset W → Set (Option W → ℝ) := fun S => {θ | θ none ∈ C ∧ predSet W θ = S}
  have hunion : {θ : Option W → ℝ | θ none ∈ C ∧ predSet W θ ∈ F} = ⋃ S ∈ F, f S := by
    ext θ
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop, f]
    exact ⟨fun ⟨h1, h2⟩ => ⟨predSet W θ, h2, h1, rfl⟩, fun ⟨_, hS, h1, h2⟩ => ⟨h1, h2 ▸ hS⟩⟩
  have hdisj : (F : Set (Finset W)).PairwiseDisjoint f := by
    intro S₁ _ S₂ _ hne
    change Disjoint (f S₁) (f S₂)
    rw [Set.disjoint_left]
    intro θ h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hmeas : ∀ S ∈ F, MeasurableSet (f S) := fun S _ =>
    (hC.preimage (measurable_pi_apply none)).inter (measurableSet_predSet_eq S)
  change P_W.real {θ | θ none ∈ C ∧ predSet W θ ∈ F} = (F.card : ℝ) * c
  rw [hunion, MeasureTheory.measureReal_biUnion_finset hdisj hmeas]
  have hsum : ∑ S ∈ F, P_W.real (f S) = ∑ _S ∈ F, c :=
    Finset.sum_congr rfl (fun S hS => hc S (hF S hS))
  rw [hsum, Finset.sum_const, nsmul_eq_mul]

private lemma common_predSet_measure {W : Type*} [Fintype W] [DecidableEq W]
    {C : Set ℝ} (hC : MeasurableSet C) (j : ℕ) (hj : j ≤ Fintype.card W) :
    let P_W : Measure (Option W → ℝ) :=
      Measure.pi (fun _ : Option W => volume.restrict (Set.Icc (0 : ℝ) 1))
    ∃ c : ℝ,
      (∀ S : Finset W, S.card = j → P_W.real {θ | θ none ∈ C ∧ predSet W θ = S} = c) ∧
      P_W.real {θ | θ none ∈ C ∧ (predSet W θ).card = j} =
        (Nat.choose (Fintype.card W) j : ℝ) * c := by
  intro P_W
  let Sj : Finset (Finset W) := Finset.powersetCard j Finset.univ
  have hSj_card : Sj.card = Nat.choose (Fintype.card W) j := by
    rw [Finset.card_powersetCard, Finset.card_univ]
  have hSj_nonempty : Sj.Nonempty := by
    rw [← Finset.card_pos, hSj_card]
    exact Nat.choose_pos hj
  obtain ⟨S₀, hS₀_mem⟩ := hSj_nonempty
  have hS₀_card : S₀.card = j := (Finset.mem_powersetCard.mp hS₀_mem).2
  refine ⟨P_W.real {θ | θ none ∈ C ∧ predSet W θ = S₀}, ?_, ?_⟩
  · intro S hS
    exact measureReal_predSet_eq_of_card_eq hC (hS.trans hS₀_card.symm)
  · have heq : {θ : Option W → ℝ | θ none ∈ C ∧ (predSet W θ).card = j} =
        {θ : Option W → ℝ | θ none ∈ C ∧ predSet W θ ∈ Sj} := by
      ext θ
      simp [Sj, Finset.mem_powersetCard, Finset.subset_univ]
    rw [heq, measureReal_predSet_mem_finset hC Sj (fun S hS => (Finset.mem_powersetCard.mp hS).2)
      (fun S hS => measureReal_predSet_eq_of_card_eq hC (hS.trans hS₀_card.symm)), hSj_card]

private lemma posMass_le_and_rank_prob.{u_w, u_pos} {W : Type u_w} [Fintype W] [DecidableEq W]
    (h_pos : UL.S_clm_c_pos_mass.{u_pos}) (j : ℕ) (hj : j ≤ Fintype.card W)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    let P_W : Measure (Option W → ℝ) :=
      Measure.pi (fun _ : Option W => volume.restrict (Set.Icc (0 : ℝ) 1))
    P_W.real {θ | (predSet W θ).card = j} = 1 / ((Fintype.card W : ℝ) + 1) ∧
    UL.posMass (Fintype.card W) j a b ≤
      P_W.real {θ | θ none ∈ Set.Icc a b ∧ (predSet W θ).card = j} := by
  intro P_W
  let N := Fintype.card W
  let eW : Fin N ≃ W := (Fintype.equivFin W).symm
  let e : Fin (N + 1) ≃ Option W :=
    { toFun := Fin.cases none (fun i => some (eW i))
      invFun := fun o => match o with
        | none => 0
        | some w => (eW.symm w).succ
      left_inv := by
        intro i
        induction i using Fin.cases with
        | zero => simp
        | succ i => simp
      right_inv := by
        intro o
        cases o with
        | none => simp
        | some w => simp }
  haveI : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := isProb_restrict_Icc
  let Ω₀ := Fin (N + 1) → ℝ
  let μ₀ : Measure Ω₀ := Measure.pi (fun _ : Fin (N + 1) => volume.restrict (Set.Icc (0 : ℝ) 1))
  haveI : IsProbabilityMeasure μ₀ := Measure.pi.instIsProbabilityMeasure _
  let Ω := ULift.{u_pos, 0} Ω₀
  letI mΩ : MeasurableSpace Ω := MeasurableSpace.comap ULift.down inferInstance
  have hdown : Measurable (ULift.down : Ω → Ω₀) := measurable_iff_comap_le.mpr le_rfl
  have hup : Measurable (ULift.up : Ω₀ → Ω) := fun _ ⟨t, ht, h⟩ => h ▸ ht
  let P_Ω : Measure Ω := Measure.map ULift.up μ₀
  haveI hP_Ω : IsProbabilityMeasure P_Ω := Measure.isProbabilityMeasure_map hup.aemeasurable
  let θ_Ω : Fin (N + 1) → Ω → ℝ := fun k ω => ω.down k
  have hmeas_Ω : ∀ k, Measurable (θ_Ω k) := fun k => (measurable_pi_apply k).comp hdown
  have hmap_down : P_Ω.map ULift.down = μ₀ := by
    change (μ₀.map ULift.up).map ULift.down = μ₀
    rw [Measure.map_map hdown hup]
    exact Measure.map_id
  have hmap_k : ∀ k : Fin (N + 1), P_Ω.map (θ_Ω k) = volume.restrict (Set.Icc (0 : ℝ) 1) := by
    intro k
    change Measure.map ((fun x : Ω₀ => x k) ∘ ULift.down) P_Ω = _
    rw [← Measure.map_map (measurable_pi_apply k) hdown, hmap_down]
    exact (measurePreserving_eval (fun _ : Fin (N + 1) => volume.restrict (Set.Icc (0 : ℝ) 1)) k).map_eq
  have hind_Ω : iIndepFun θ_Ω P_Ω := by
    rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (fun k => (hmeas_Ω k).aemeasurable)]
    have hfun : (fun ω : Ω => fun k : Fin (N + 1) => θ_Ω k ω) = ULift.down := rfl
    rw [hfun, hmap_down]
    have hpi : Measure.pi (fun k : Fin (N + 1) => P_Ω.map (θ_Ω k)) = μ₀ := by
      congr 1
      funext k
      exact hmap_k k
    exact hpi.symm
  have hunif_Ω : ∀ k, pdf.IsUniform (θ_Ω k) (Set.Icc (0 : ℝ) 1) P_Ω := by
    intro k
    unfold pdf.IsUniform ProbabilityTheory.cond
    have h1 : volume (Set.Icc (0 : ℝ) 1) = 1 := by rw [Real.volume_Icc]; simp
    rw [h1, inv_one, one_smul, hmap_k k]
  have hclm := h_pos N j hj a b ha hab hb P_Ω θ_Ω hmeas_Ω hind_Ω hunif_Ω
  let Φ := MeasurableEquiv.piCongrLeft (fun _ : Option W => ℝ) e
  have hmp_Φ : MeasurePreserving Φ μ₀ P_W :=
    measurePreserving_piCongrLeft (fun _ : Option W => volume.restrict (Set.Icc (0 : ℝ) 1)) e
  have hmp_down : MeasurePreserving ULift.down P_Ω μ₀ := ⟨hdown, hmap_down⟩
  let ψ : Ω → (Option W → ℝ) := fun ω => Φ ω.down
  have hmp_ψ : MeasurePreserving ψ P_Ω P_W := hmp_Φ.comp hmp_down
  have hψ_apply : ∀ (k : Fin (N + 1)) (ω : Ω), ψ ω (e k) = θ_Ω k ω := fun k ω =>
    @MeasurableEquiv.piCongrLeft_apply_apply (Fin (N + 1)) (Option W) e (fun _ => ℝ) _ ω.down k
  have hcard_eq : ∀ ω : Ω,
      (Finset.univ.filter fun i : Fin N => θ_Ω (Fin.succ i) ω < θ_Ω 0 ω).card =
        (predSet W (ψ ω)).card := by
    intro ω
    refine Finset.card_bij (fun i _ => eW i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [predSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have h0 : ψ ω none = θ_Ω 0 ω := by simpa [e] using hψ_apply 0 ω
      have hs : ψ ω (some (eW i)) = θ_Ω (Fin.succ i) ω := by simpa [e] using hψ_apply (Fin.succ i) ω
      simpa [h0, hs] using hi
    · intro i₁ _ i₂ _ h
      exact eW.injective h
    · intro w hw
      simp only [predSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨eW.symm w, ?_, eW.apply_symm_apply w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h0 : ψ ω none = θ_Ω 0 ω := by simpa [e] using hψ_apply 0 ω
      have hs : ψ ω (some w) = θ_Ω (Fin.succ (eW.symm w)) ω := by
        simpa [e] using hψ_apply (Fin.succ (eW.symm w)) ω
      simpa [h0, hs] using hw
  have hpre1 : ψ ⁻¹' {θ : Option W → ℝ | (predSet W θ).card = j} =
      {ω : Ω | (Finset.univ.filter fun i : Fin N => θ_Ω (Fin.succ i) ω < θ_Ω 0 ω).card = j} := by
    ext ω
    simp [hcard_eq ω]
  have hpre2 : ψ ⁻¹' {θ : Option W → ℝ | θ none ∈ Set.Icc a b ∧ (predSet W θ).card = j} =
      {ω : Ω | (Finset.univ.filter fun i : Fin N => θ_Ω (Fin.succ i) ω < θ_Ω 0 ω).card = j} ∩
        {ω : Ω | θ_Ω 0 ω ∈ Set.Icc a b} := by
    ext ω
    have h0 : ψ ω none = θ_Ω 0 ω := by simpa [e] using hψ_apply 0 ω
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq, hcard_eq ω, h0]
    exact and_comm
  have hmeas_card : MeasurableSet {θ : Option W → ℝ | (predSet W θ).card = j} := by
    let Sj : Finset (Finset W) := Finset.powersetCard j Finset.univ
    have heq : {θ : Option W → ℝ | (predSet W θ).card = j} = ⋃ S ∈ Sj, {θ | predSet W θ = S} := by
      ext θ
      simp [Sj, Finset.mem_powersetCard, Finset.subset_univ]
    rw [heq]
    exact Finset.measurableSet_biUnion Sj (fun S _ => measurableSet_predSet_eq S)
  have hmeas_inter : MeasurableSet {θ : Option W → ℝ | θ none ∈ Set.Icc a b ∧ (predSet W θ).card = j} :=
    (measurableSet_Icc.preimage (measurable_pi_apply none)).inter hmeas_card
  refine ⟨?_, ?_⟩
  · rw [← hmp_ψ.measureReal_preimage hmeas_card.nullMeasurableSet, hpre1]
    exact hclm.2.2.2.1
  · rw [← hmp_ψ.measureReal_preimage hmeas_inter.nullMeasurableSet, hpre2]
    exact hclm.2.2.2.2

private lemma card_groupSets {ι : Type*} [Fintype ι] [DecidableEq ι] (m k : ι → ℕ) :
    (Finset.univ.filter (fun S : Finset (Σ l : ι, Fin (m l)) =>
      ∀ l : ι, (Finset.univ.filter (fun r : Fin (m l) => (⟨l, r⟩ : Σ l : ι, Fin (m l)) ∈ S)).card = k l)).card =
      ∏ l : ι, Nat.choose (m l) (k l) := by
  let F : Finset (∀ l : ι, l ∈ (Finset.univ : Finset ι) → Finset (Fin (m l))) :=
    Finset.univ.pi (fun l => powersetCard (k l) Finset.univ)
  let g : (∀ l : ι, l ∈ (Finset.univ : Finset ι) → Finset (Fin (m l))) → Finset (Σ l : ι, Fin (m l)) :=
    fun f => Finset.univ.sigma (fun l => f l (Finset.mem_univ l))
  let target : Finset (Finset (Σ l : ι, Fin (m l))) :=
    Finset.univ.filter (fun S : Finset (Σ l : ι, Fin (m l)) =>
      ∀ l : ι, (Finset.univ.filter (fun r : Fin (m l) => (⟨l, r⟩ : Σ l : ι, Fin (m l)) ∈ S)).card = k l)
  have hg_inj : ∀ f₁ ∈ F, ∀ f₂ ∈ F, g f₁ = g f₂ → f₁ = f₂ := by
    intro f₁ _ f₂ _ h
    ext l hl r
    have hmem := Finset.ext_iff.mp h ⟨l, r⟩
    dsimp only [g] at hmem
    rw [Finset.mem_sigma, Finset.mem_sigma] at hmem
    simpa only [Finset.mem_univ, true_and] using hmem
  have himg : F.image g = target := by
    ext S
    simp only [Finset.mem_image, F, Finset.mem_pi, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, target, Finset.mem_filter]
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨Finset.mem_univ _, fun l => ?_⟩
      have hfil : Finset.univ.filter (fun r : Fin (m l) => (⟨l, r⟩ : Σ l : ι, Fin (m l)) ∈ g f) =
          f l (Finset.mem_univ l) := by
        ext r
        dsimp only [g]
        rw [Finset.mem_filter, Finset.mem_sigma]
        simp
      rw [hfil]
      exact hf l (Finset.mem_univ l)
    · rintro ⟨_, hS⟩
      refine ⟨fun l _ => Finset.univ.filter (fun r : Fin (m l) => (⟨l, r⟩ : Σ l : ι, Fin (m l)) ∈ S), ?_, ?_⟩
      · intro l _
        exact hS l
      · ext p
        rcases p with ⟨l, r⟩
        dsimp only [g]
        rw [Finset.mem_sigma]
        simp
  change target.card = _
  rw [← himg, Finset.card_image_of_injOn (fun f₁ hf₁ f₂ hf₂ => hg_inj f₁ hf₁ f₂ hf₂)]
  rw [Finset.card_pi]
  refine Finset.prod_congr rfl (fun l _ => ?_)
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_groupSets_hit_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m k : ι → ℕ) (l : ι) (r₀ : Fin (m l)) :
    let V := Σ l' : ι, Fin (m l')
    let Gk : Finset (Finset V) := Finset.univ.filter (fun S : Finset V =>
      ∀ l' : ι, (Finset.univ.filter (fun r : Fin (m l') => (⟨l', r⟩ : V) ∈ S)).card = k l')
    m l * (Gk.filter (fun S => (⟨l, r₀⟩ : V) ∈ S)).card = Gk.card * k l := by
  intro V Gk
  have hconst : ∀ r : Fin (m l),
      (Gk.filter (fun S => (⟨l, r⟩ : V) ∈ S)).card =
        (Gk.filter (fun S => (⟨l, r₀⟩ : V) ∈ S)).card := by
    intro r
    let τ : Equiv.Perm V := Equiv.swap (⟨l, r₀⟩ : V) (⟨l, r⟩ : V)
    have hτ_same : ∀ r' : Fin (m l), τ ⟨l, r'⟩ = ⟨l, Equiv.swap r₀ r r'⟩ := by
      intro r'
      by_cases h1 : r' = r₀
      · subst h1; simp [τ]
      · by_cases h2 : r' = r
        · subst h2; simp [τ]
        · have hne1 : (⟨l, r'⟩ : V) ≠ ⟨l, r₀⟩ := fun h => h1 (eq_of_heq (Sigma.ext_iff.mp h).2)
          have hne2 : (⟨l, r'⟩ : V) ≠ ⟨l, r⟩ := fun h => h2 (eq_of_heq (Sigma.ext_iff.mp h).2)
          change Equiv.swap (⟨l, r₀⟩ : V) ⟨l, r⟩ ⟨l, r'⟩ = ⟨l, Equiv.swap r₀ r r'⟩
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hτ_other : ∀ {l' : ι} (_ : l' ≠ l) (r' : Fin (m l')), τ ⟨l', r'⟩ = ⟨l', r'⟩ := by
      intro l' hle r'
      have hne1 : (⟨l', r'⟩ : V) ≠ ⟨l, r₀⟩ := fun h => hle (congrArg Sigma.fst h)
      have hne2 : (⟨l', r'⟩ : V) ≠ ⟨l, r⟩ := fun h => hle (congrArg Sigma.fst h)
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
    have hτ_symm : τ.symm = τ := Equiv.symm_swap _ _
    have hmap_Gk : ∀ (S : Finset V), S ∈ Gk → S.map τ.toEmbedding ∈ Gk := by
      intro S hS
      simp only [Gk, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      intro l'
      by_cases hl' : l' = l
      · subst hl'
        have hcard :
            (Finset.univ.filter (fun r' : Fin (m l') => (⟨l', r'⟩ : V) ∈ S.map τ.toEmbedding)).card =
              (Finset.univ.filter (fun r' : Fin (m l') => (⟨l', r'⟩ : V) ∈ S)).card := by
          refine Finset.card_bij (fun r' _ => Equiv.swap r₀ r r') ?_ ?_ ?_
          · intro r' hr'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Equiv.coe_toEmbedding] at hr' ⊢
            rcases hr' with ⟨v, hvS, hvτ⟩
            have hv : v = τ ⟨l', r'⟩ := by
              have h1 := (Equiv.eq_symm_apply τ).mpr hvτ
              rwa [hτ_symm] at h1
            rw [hv, hτ_same] at hvS
            exact hvS
          · intro r₁ _ r₂ _ h
            exact (Equiv.swap r₀ r).injective h
          · intro r' hr'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr'
            refine ⟨Equiv.swap r₀ r r', ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Equiv.coe_toEmbedding]
            refine ⟨⟨l', r'⟩, hr', ?_⟩
            change τ ⟨l', r'⟩ = ⟨l', Equiv.swap r₀ r r'⟩
            exact hτ_same r'
        rw [hcard]
        exact hS l'
      · have hfil :
            Finset.univ.filter (fun r' : Fin (m l') => (⟨l', r'⟩ : V) ∈ S.map τ.toEmbedding) =
              Finset.univ.filter (fun r' : Fin (m l') => (⟨l', r'⟩ : V) ∈ S) := by
          ext r'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨v, hvS, hvτ⟩
            have hv : v = ⟨l', r'⟩ := τ.injective (hvτ.trans (hτ_other hl' r').symm)
            exact hv ▸ hvS
          · intro hr'
            exact ⟨⟨l', r'⟩, hr', hτ_other hl' r'⟩
        rw [hfil]
        exact hS l'
    refine Finset.card_bij (fun S _ => S.map τ.toEmbedding) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter] at hS ⊢
      refine ⟨hmap_Gk S hS.1, ?_⟩
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨⟨l, r⟩, hS.2, by change τ ⟨l, r⟩ = ⟨l, r₀⟩; simp [τ]⟩
    · intro S₁ _ S₂ _ h
      exact Finset.map_injective τ.toEmbedding h
    · intro T hT
      simp only [Finset.mem_filter] at hT
      refine ⟨T.map τ.toEmbedding, ?_, ?_⟩
      · simp only [Finset.mem_filter]
        refine ⟨hmap_Gk T hT.1, ?_⟩
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨⟨l, r₀⟩, hT.2, by change τ ⟨l, r₀⟩ = ⟨l, r⟩; simp [τ]⟩
      · ext v
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨u, ⟨w, hwT, rfl⟩, rfl⟩
          simpa [τ] using hwT
        · intro hv
          exact ⟨τ v, ⟨v, hv, rfl⟩, by simp [τ]⟩
  have hsum_lhs : ∑ r : Fin (m l), (Gk.filter (fun S => (⟨l, r⟩ : V) ∈ S)).card =
      m l * (Gk.filter (fun S => (⟨l, r₀⟩ : V) ∈ S)).card := by
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum_rhs : ∑ r : Fin (m l), (Gk.filter (fun S => (⟨l, r⟩ : V) ∈ S)).card = Gk.card * k l := by
    have h1 : ∀ r : Fin (m l),
        (Gk.filter (fun S => (⟨l, r⟩ : V) ∈ S)).card =
          ∑ S ∈ Gk, if (⟨l, r⟩ : V) ∈ S then 1 else 0 := fun r => by
      rw [Finset.card_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ S ∈ Gk, (∑ r : Fin (m l), if (⟨l, r⟩ : V) ∈ S then 1 else 0) = k l := by
      intro S hS
      simp only [Gk, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rw [← Finset.card_filter]
      exact hS l
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
  omega

private lemma ratio_mul_identity {A c C₁ C₂ D N : ℝ} (hC₂ : C₂ ≠ 0) (hN : N ≠ 0)
    (hbin : C₁ * D = N * C₂) :
    A * c = (A / C₂) * (C₁ * c) * (D / N) := by
  have h1 : (A / C₂) * (C₁ * c) * (D / N) = (A * c) * ((C₁ * D) / N / C₂) := by ring
  rw [h1, hbin, mul_div_cancel_left₀ C₂ hN, div_self hC₂, mul_one]

end Helpers

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_c_group_comp (h_clm_c_pos_mass : S_clm_c_pos_mass) : S_clm_c_group_comp := by
  intro ι _ _ m k hk
  dsimp only
  let n' : ℕ := ∑ l : ι, m l
  let j : ℕ := ∑ l : ι, k l
  let V := Σ l : ι, Fin (m l)
  let P_list : MeasureTheory.Measure (Option V → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Option V =>
      MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
  let groupPredCount : (Option V → ℝ) → ι → ℕ := fun θ l =>
    (Finset.univ.filter (fun r : Fin (m l) => θ (some ⟨l, r⟩) < θ none)).card
  let totalPred : (Option V → ℝ) → ℕ := fun θ => ∑ l : ι, groupPredCount θ l
  let P_ext : MeasureTheory.Measure (Option (Option V) → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Option (Option V) =>
      MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
  let groupPredCountExt : (Option (Option V) → ℝ) → ι → ℕ := fun θ l =>
    (Finset.univ.filter (fun r : Fin (m l) => θ (some (some ⟨l, r⟩)) < θ none)).card
  let totalPredExt : (Option (Option V) → ℝ) → ℕ := fun θ =>
    (Finset.univ.filter (fun v : Option V => θ (some v) < θ none)).card
  haveI : MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProb_restrict_Icc
  haveI : MeasureTheory.IsProbabilityMeasure P_list :=
    MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  haveI : MeasureTheory.IsProbabilityMeasure P_ext :=
    MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  have hj_le_n' : j ≤ n' := Finset.sum_le_sum (fun l _ => hk l)
  have hcardV : Fintype.card V = n' := by
    simp [V, n', Fintype.card_sigma, Fintype.card_fin]
  have hcardOptV : Fintype.card (Option V) = n' + 1 := by
    simp [Fintype.card_option, hcardV]
  have hclosed : groupComp m k = (∏ l : ι, (Nat.choose (m l) (k l) : ℚ)) / (Nat.choose n' j : ℚ) :=
    groupComp_eq_closed m j k hk rfl
  obtain ⟨hr0, hrle⟩ := groupCompRounded_bounds m j k hk rfl
  have hcomp0 : 0 ≤ groupComp m k := le_trans hr0 hrle
  have hclosed_real : (groupComp m k : ℝ) =
      (∏ l : ι, (Nat.choose (m l) (k l) : ℝ)) / (Nat.choose n' j : ℝ) := by
    have := congrArg (Rat.cast (K := ℝ)) hclosed
    push_cast at this
    exact this
  have hcompr0_real : (0 : ℝ) ≤ (groupCompRounded m k : ℝ) := by exact_mod_cast hr0
  have hcompr_le_real : (groupCompRounded m k : ℝ) ≤ (groupComp m k : ℝ) := by exact_mod_cast hrle
  have hchnj_pos : (0 : ℝ) < (Nat.choose n' j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj_le_n')
  have htotalPred_eq : ∀ θ : Option V → ℝ, totalPred θ = (predSet V θ).card := by
    intro θ
    have hsigma : predSet V θ =
        Finset.univ.sigma (fun l : ι => Finset.univ.filter (fun r : Fin (m l) => θ (some ⟨l, r⟩) < θ none)) := by
      ext x
      rcases x with ⟨l, r⟩
      rw [Finset.mem_sigma]
      simp [predSet]
    rw [hsigma, Finset.card_sigma]
  let Gk : Finset (Finset V) :=
    Finset.univ.filter (fun S : Finset V =>
      ∀ l : ι, (Finset.univ.filter (fun r : Fin (m l) => (⟨l, r⟩ : V) ∈ S)).card = k l)
  have hGk_card : Gk.card = ∏ l : ι, Nat.choose (m l) (k l) := card_groupSets m k
  have hGk_mem_card : ∀ S ∈ Gk, S.card = j := by
    intro S hS
    simp only [Gk, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hsigma : S = Finset.univ.sigma (fun l : ι => Finset.univ.filter (fun r : Fin (m l) => (⟨l, r⟩ : V) ∈ S)) := by
      ext x
      rcases x with ⟨l, r⟩
      rw [Finset.mem_sigma]
      simp
    rw [hsigma, Finset.card_sigma]
    exact Finset.sum_congr rfl (fun l _ => hS l)
  have hpred_mem_Gk : ∀ θ : Option V → ℝ,
      (∀ l : ι, groupPredCount θ l = k l) ↔ predSet V θ ∈ Gk := by
    intro θ
    simp only [Gk, Finset.mem_filter, Finset.mem_univ, true_and, predSet, groupPredCount]
  refine ⟨⟨hcomp0, hr0, hrle, hclosed⟩, ?_, ?_, ?_⟩
  · -- Part 2: conditional probability on P_list
    have hrank_prob : P_list.real {θ | totalPred θ = j} = 1 / ((n' : ℝ) + 1) := by
      have hp := (posMass_le_and_rank_prob (W := V) h_clm_c_pos_mass j (hcardV ▸ hj_le_n')
        0 1 le_rfl zero_le_one le_rfl).1
      simpa [P_list, hcardV, htotalPred_eq] using hp
    obtain ⟨c, hc_const, hc_total⟩ := common_predSet_measure (W := V) MeasurableSet.univ j (hcardV ▸ hj_le_n')
    have hc_total' : P_list.real {θ | totalPred θ = j} = (Nat.choose n' j : ℝ) * c := by
      simpa [P_list, hcardV, htotalPred_eq] using hc_total
    have hcomp_event : P_list.real {θ | ∀ l : ι, groupPredCount θ l = k l} =
        (∏ l : ι, (Nat.choose (m l) (k l) : ℝ)) * c := by
      have hset : {θ : Option V → ℝ | ∀ l : ι, groupPredCount θ l = k l} =
          {θ : Option V → ℝ | θ none ∈ Set.univ ∧ predSet V θ ∈ Gk} := by
        ext θ
        simp [hpred_mem_Gk θ]
      rw [hset]
      have hm := measureReal_predSet_mem_finset (W := V) MeasurableSet.univ Gk hGk_mem_card hc_const
      simpa [P_list, hGk_card, Nat.cast_prod] using hm
    have hsub : {θ : Option V → ℝ | ∀ l : ι, groupPredCount θ l = k l} ⊆ {θ | totalPred θ = j} := by
      intro θ hθ
      simp only [Set.mem_setOf_eq, totalPred, j] at hθ ⊢
      exact Finset.sum_congr rfl (fun l _ => hθ l)
    have hmeas_s : MeasurableSet {θ : Option V → ℝ | totalPred θ = j} := by
      let Sj : Finset (Finset V) := Finset.powersetCard j Finset.univ
      have heq : {θ : Option V → ℝ | totalPred θ = j} = ⋃ S ∈ Sj, {θ | predSet V θ = S} := by
        ext θ
        simp [Sj, htotalPred_eq, Finset.mem_powersetCard, Finset.subset_univ]
      rw [heq]
      exact Finset.measurableSet_biUnion Sj (fun S _ => measurableSet_predSet_eq S)
    rw [MeasureTheory.measureReal_def, ProbabilityTheory.cond_apply hmeas_s]
    rw [Set.inter_eq_right.mpr hsub]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
    change (P_list.real {θ | totalPred θ = j})⁻¹ * P_list.real {θ | ∀ l : ι, groupPredCount θ l = k l} =
      (groupComp m k : ℝ)
    have hpos_rank : (0 : ℝ) < P_list.real {θ | totalPred θ = j} := by
      rw [hrank_prob]
      positivity
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, mul_zero] at hc_total'
      linarith
    rw [hcomp_event, hc_total', hclosed_real]
    field_simp [hchnj_pos.ne', hc_ne]
  · -- Part 3: listed rival B = some ⟨l, r₀⟩
    intro l hml r₀ a b ha0 hab hb1
    let B : Option V := some ⟨l, r₀⟩
    let E_comp : Set (Option V → ℝ) :=
      {θ | θ none ∈ Set.Icc a b ∧ ∀ l' : ι, groupPredCount θ l' = k l'}
    let p_rank_class : ℝ := P_list.real {θ | θ none ∈ Set.Icc a b ∧ totalPred θ = j}
    let P_lb : ℝ := posMass n' j a b
    obtain ⟨c_ab, hc_const, hc_total⟩ :=
      common_predSet_measure (W := V) measurableSet_Icc j (hcardV ▸ hj_le_n')
    have hp_rank : p_rank_class = (Nat.choose n' j : ℝ) * c_ab := by
      simpa [p_rank_class, P_list, hcardV, htotalPred_eq] using hc_total
    have hE_comp_eq : P_list.real E_comp = (groupComp m k : ℝ) * p_rank_class := by
      have hset : E_comp = {θ : Option V → ℝ | θ none ∈ Set.Icc a b ∧ predSet V θ ∈ Gk} := by
        ext θ
        simp [E_comp, hpred_mem_Gk θ]
      have hm := measureReal_predSet_mem_finset (W := V) measurableSet_Icc Gk hGk_mem_card hc_const
      rw [hset]
      change P_list.real {θ | θ none ∈ Set.Icc a b ∧ predSet V θ ∈ Gk} = _
      rw [hm, hGk_card, Nat.cast_prod, hp_rank, hclosed_real]
      field_simp [hchnj_pos.ne']
    let Gk_hit : Finset (Finset V) := Gk.filter (fun S => (⟨l, r₀⟩ : V) ∈ S)
    have hhit_card_eq : (Gk_hit.card : ℝ) = (Gk.card : ℝ) * ((k l : ℝ) / (m l : ℝ)) := by
      have hmul := card_groupSets_hit_mul m k l r₀
      have hmul_real : (m l : ℝ) * (Gk_hit.card : ℝ) = (Gk.card : ℝ) * (k l : ℝ) := by
        exact_mod_cast hmul
      have hml_pos : (0 : ℝ) < (m l : ℝ) := Nat.cast_pos.mpr hml
      field_simp [hml_pos.ne']
      linarith
    have hbit1_exact : P_list.real (E_comp ∩ {θ | θ B < θ none}) =
        (groupComp m k : ℝ) * p_rank_class * ((k l : ℝ) / (m l : ℝ)) := by
      have hset : E_comp ∩ {θ | θ B < θ none} =
          {θ : Option V → ℝ | θ none ∈ Set.Icc a b ∧ predSet V θ ∈ Gk_hit} := by
        ext θ
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, E_comp, B, Gk_hit, Finset.mem_filter,
          hpred_mem_Gk θ, predSet, Finset.mem_univ, true_and]
        tauto
      have hhit_sub : ∀ S ∈ Gk_hit, S.card = j := fun S hS =>
        hGk_mem_card S (Finset.mem_filter.mp hS).1
      have hm := measureReal_predSet_mem_finset (W := V) measurableSet_Icc Gk_hit hhit_sub hc_const
      rw [hset]
      change P_list.real {θ | θ none ∈ Set.Icc a b ∧ predSet V θ ∈ Gk_hit} = _
      rw [hm, hhit_card_eq, hGk_card, Nat.cast_prod, hp_rank, hclosed_real]
      field_simp [hchnj_pos.ne']
    have hbit0_exact : P_list.real (E_comp ∩ {θ | ¬ (θ B < θ none)}) =
        (groupComp m k : ℝ) * p_rank_class * (1 - (k l : ℝ) / (m l : ℝ)) := by
      have hpart : (E_comp ∩ {θ | θ B < θ none}) ∪ (E_comp ∩ {θ | ¬ (θ B < θ none)}) = E_comp := by
        ext θ
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
        tauto
      have hdisj : Disjoint (E_comp ∩ {θ | θ B < θ none}) (E_comp ∩ {θ | ¬ (θ B < θ none)}) := by
        rw [Set.disjoint_left]
        intro θ h1 h2
        exact h2.2 h1.2
      have hmeas_E : MeasurableSet E_comp := by
        have hset : E_comp = ⋃ S ∈ Gk, {θ | θ none ∈ Set.Icc a b ∧ predSet V θ = S} := by
          ext θ
          simp [E_comp, hpred_mem_Gk θ]
        rw [hset]
        exact Finset.measurableSet_biUnion Gk (fun S _ =>
          (measurableSet_Icc.preimage (measurable_pi_apply none)).inter (measurableSet_predSet_eq S))
      have hmeas_lt : MeasurableSet {θ : Option V → ℝ | θ B < θ none} :=
        measurableSet_lt (measurable_pi_apply B) (measurable_pi_apply none)
      have hunion := MeasureTheory.measureReal_union hdisj (hmeas_E.inter hmeas_lt.compl)
        (MeasureTheory.measure_ne_top P_list _) (MeasureTheory.measure_ne_top P_list _)
      rw [hpart, hE_comp_eq, hbit1_exact] at hunion
      linarith
    have hPlb_le : P_lb ≤ p_rank_class := by
      have hp := (posMass_le_and_rank_prob (W := V) h_clm_c_pos_mass j (hcardV ▸ hj_le_n')
        a b ha0 hab hb1).2
      simpa [P_lb, p_rank_class, P_list, hcardV, htotalPred_eq] using hp
    have hPlb0 : 0 ≤ P_lb := by
      unfold P_lb UL.posMass
      positivity
    have hratio1_nonneg : 0 ≤ (k l : ℝ) / (m l : ℝ) := by positivity
    have hratio0_nonneg : 0 ≤ ((m l : ℝ) - (k l : ℝ)) / (m l : ℝ) := by
      have hkl_le : (k l : ℝ) ≤ (m l : ℝ) := by exact_mod_cast hk l
      exact div_nonneg (sub_nonneg.mpr hkl_le) (Nat.cast_nonneg _)
    have hratio0_eq : ((m l : ℝ) - (k l : ℝ)) / (m l : ℝ) = 1 - (k l : ℝ) / (m l : ℝ) := by
      have hml_pos : (0 : ℝ) < (m l : ℝ) := Nat.cast_pos.mpr hml
      field_simp [hml_pos.ne']
    have hb1_bounds := scaleMassRounded_bounds hcompr0_real hcompr_le_real hPlb0 hPlb_le hratio1_nonneg
    have hb0_bounds := scaleMassRounded_bounds hcompr0_real hcompr_le_real hPlb0 hPlb_le hratio0_nonneg
    refine ⟨hbit1_exact, hbit0_exact, ?_, ?_, ?_, ?_⟩
    · simpa [groupBit1MassRounded] using hb1_bounds.1
    · rw [hbit1_exact]
      simpa [groupBit1MassRounded] using hb1_bounds.2
    · simpa [groupBit0MassRounded] using hb0_bounds.1
    · rw [hbit0_exact, ← hratio0_eq]
      simpa [groupBit0MassRounded] using hb0_bounds.2
  · -- Part 4: outside-list rival B_out = some none
    intro a b ha0 hab hb1
    let B_out : Option (Option V) := some none
    let E_comp_ext : Set (Option (Option V) → ℝ) :=
      {θ | θ none ∈ Set.Icc a b ∧ ∀ l' : ι, groupPredCountExt θ l' = k l'}
    let p₁ : ℝ := P_ext.real {θ | θ none ∈ Set.Icc a b ∧ totalPredExt θ = j + 1}
    let p₀ : ℝ := P_ext.real {θ | θ none ∈ Set.Icc a b ∧ totalPredExt θ = j}
    let P₁_lb : ℝ := posMass (n' + 1) (j + 1) a b
    let P₀_lb : ℝ := posMass (n' + 1) j a b
    have hj1_le : j + 1 ≤ n' + 1 := Nat.succ_le_succ hj_le_n'
    have hj0_le : j ≤ n' + 1 := Nat.le_succ_of_le hj_le_n'
    obtain ⟨c₁, hc₁_const, hc₁_total⟩ :=
      common_predSet_measure (W := Option V) measurableSet_Icc (j + 1) (hcardOptV ▸ hj1_le)
    obtain ⟨c₀, hc₀_const, hc₀_total⟩ :=
      common_predSet_measure (W := Option V) measurableSet_Icc j (hcardOptV ▸ hj0_le)
    have htotalExt_eq : ∀ θ : Option (Option V) → ℝ, totalPredExt θ = (predSet (Option V) θ).card :=
      fun _ => rfl
    have hp₁_eq : p₁ = (Nat.choose (n' + 1) (j + 1) : ℝ) * c₁ := by
      simpa [p₁, P_ext, hcardOptV, htotalExt_eq] using hc₁_total
    have hp₀_eq : p₀ = (Nat.choose (n' + 1) j : ℝ) * c₀ := by
      simpa [p₀, P_ext, hcardOptV, htotalExt_eq] using hc₀_total
    let Tk_in : Finset (Finset (Option V)) :=
      Finset.univ.filter (fun T : Finset (Option V) =>
        none ∈ T ∧ ∀ l' : ι, (Finset.univ.filter (fun r : Fin (m l') => (some ⟨l', r⟩ : Option V) ∈ T)).card = k l')
    let Tk_out : Finset (Finset (Option V)) :=
      Finset.univ.filter (fun T : Finset (Option V) =>
        none ∉ T ∧ ∀ l' : ι, (Finset.univ.filter (fun r : Fin (m l') => (some ⟨l', r⟩ : Option V) ∈ T)).card = k l')
    have hrestrict_Gk : ∀ T : Finset (Option V),
        (∀ l' : ι, (Finset.univ.filter (fun r : Fin (m l') => (some ⟨l', r⟩ : Option V) ∈ T)).card = k l') →
        Finset.univ.filter (fun v : V => some v ∈ T) ∈ Gk := by
      intro T hT
      simp only [Gk, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hT
    have hTk_in_card : Tk_in.card = Gk.card := by
      symm
      refine Finset.card_bij (fun S _ => insert none (S.image some)) ?_ ?_ ?_
      · intro S hS
        simp only [Gk, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        simp only [Tk_in, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Finset.mem_insert_self _ _, fun l' => ?_⟩
        have hfil : Finset.univ.filter (fun r : Fin (m l') => (some ⟨l', r⟩ : Option V) ∈ insert none (S.image some)) =
            Finset.univ.filter (fun r : Fin (m l') => (⟨l', r⟩ : V) ∈ S) := by
          ext r; simp
        rw [hfil]; exact hS l'
      · intro S₁ _ S₂ _ h
        ext v
        have hv := Finset.ext_iff.mp h (some v)
        simpa using hv
      · intro T hT
        simp only [Tk_in, Finset.mem_filter, Finset.mem_univ, true_and] at hT
        refine ⟨Finset.univ.filter (fun v : V => some v ∈ T), hrestrict_Gk T hT.2, ?_⟩
        ext o
        cases o with
        | none => simp [hT.1]
        | some v => simp
    have hTk_in_mem_card : ∀ T ∈ Tk_in, T.card = j + 1 := by
      intro T hT
      simp only [Tk_in, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      let S : Finset V := Finset.univ.filter (fun v : V => some v ∈ T)
      have hS_Gk : S ∈ Gk := hrestrict_Gk T hT.2
      have hTeq : T = insert none (S.image some) := by
        ext o
        cases o with
        | none => simp [hT.1]
        | some v => simp [S]
      have hnot : (none : Option V) ∉ S.image some := by simp
      rw [hTeq, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective S (Option.some_injective V),
        hGk_mem_card S hS_Gk]
    have hTk_out_card : Tk_out.card = Gk.card := by
      symm
      refine Finset.card_bij (fun S _ => S.image some) ?_ ?_ ?_
      · intro S hS
        simp only [Gk, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        simp only [Tk_out, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by simp, fun l' => ?_⟩
        have hfil : Finset.univ.filter (fun r : Fin (m l') => (some ⟨l', r⟩ : Option V) ∈ S.image some) =
            Finset.univ.filter (fun r : Fin (m l') => (⟨l', r⟩ : V) ∈ S) := by
          ext r; simp
        rw [hfil]; exact hS l'
      · intro S₁ _ S₂ _ h
        ext v
        have hv := Finset.ext_iff.mp h (some v)
        simpa using hv
      · intro T hT
        simp only [Tk_out, Finset.mem_filter, Finset.mem_univ, true_and] at hT
        refine ⟨Finset.univ.filter (fun v : V => some v ∈ T), hrestrict_Gk T hT.2, ?_⟩
        ext o
        cases o with
        | none => simp [hT.1]
        | some v => simp
    have hTk_out_mem_card : ∀ T ∈ Tk_out, T.card = j := by
      intro T hT
      simp only [Tk_out, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      let S : Finset V := Finset.univ.filter (fun v : V => some v ∈ T)
      have hS_Gk : S ∈ Gk := hrestrict_Gk T hT.2
      have hTeq : T = S.image some := by
        ext o
        cases o with
        | none => simp [hT.1]
        | some v => simp [S]
      rw [hTeq, Finset.card_image_of_injective S (Option.some_injective V), hGk_mem_card S hS_Gk]
    have hbit1_exact : P_ext.real (E_comp_ext ∩ {θ | θ B_out < θ none}) =
        (groupComp m k : ℝ) * p₁ * (((j : ℝ) + 1) / ((n' : ℝ) + 1)) := by
      have hset : E_comp_ext ∩ {θ | θ B_out < θ none} =
          {θ : Option (Option V) → ℝ | θ none ∈ Set.Icc a b ∧ predSet (Option V) θ ∈ Tk_in} := by
        ext θ
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, E_comp_ext, B_out, Tk_in,
          Finset.mem_filter, Finset.mem_univ, true_and, predSet, groupPredCountExt]
        tauto
      have hm := measureReal_predSet_mem_finset (W := Option V) measurableSet_Icc Tk_in
        hTk_in_mem_card hc₁_const
      have hbin1 : (Nat.choose (n' + 1) (j + 1) : ℝ) * ((j : ℝ) + 1) =
          ((n' : ℝ) + 1) * (Nat.choose n' j : ℝ) := by
        have hnat := Nat.add_one_mul_choose_eq n' j
        have := congrArg (Nat.cast (R := ℝ)) hnat
        push_cast at this
        linarith
      rw [hset]
      change P_ext.real {θ | θ none ∈ Set.Icc a b ∧ predSet (Option V) θ ∈ Tk_in} = _
      rw [hm, hTk_in_card, hGk_card, Nat.cast_prod, hp₁_eq, hclosed_real]
      have hn1_pos : (0 : ℝ) < (n' : ℝ) + 1 :=
        add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
      exact ratio_mul_identity hchnj_pos.ne' hn1_pos.ne' hbin1
    have hbit0_exact : P_ext.real (E_comp_ext ∩ {θ | ¬ (θ B_out < θ none)}) =
        (groupComp m k : ℝ) * p₀ * (((n' : ℝ) - (j : ℝ) + 1) / ((n' : ℝ) + 1)) := by
      have hset : E_comp_ext ∩ {θ | ¬ (θ B_out < θ none)} =
          {θ : Option (Option V) → ℝ | θ none ∈ Set.Icc a b ∧ predSet (Option V) θ ∈ Tk_out} := by
        ext θ
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, E_comp_ext, B_out, Tk_out,
          Finset.mem_filter, Finset.mem_univ, true_and, predSet, groupPredCountExt]
        tauto
      have hm := measureReal_predSet_mem_finset (W := Option V) measurableSet_Icc Tk_out
        hTk_out_mem_card hc₀_const
      have hbin0 : (Nat.choose (n' + 1) j : ℝ) * ((n' : ℝ) - (j : ℝ) + 1) =
          ((n' : ℝ) + 1) * (Nat.choose n' j : ℝ) := by
        have hnat := Nat.choose_mul_succ_eq n' j
        have := congrArg (Nat.cast (R := ℝ)) hnat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj0_le] at this
        push_cast at this
        linarith
      rw [hset]
      change P_ext.real {θ | θ none ∈ Set.Icc a b ∧ predSet (Option V) θ ∈ Tk_out} = _
      rw [hm, hTk_out_card, hGk_card, Nat.cast_prod, hp₀_eq, hclosed_real]
      have hn1_pos : (0 : ℝ) < (n' : ℝ) + 1 :=
        add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
      exact ratio_mul_identity hchnj_pos.ne' hn1_pos.ne' hbin0
    have hP₁_le : P₁_lb ≤ p₁ := by
      have hp := (posMass_le_and_rank_prob (W := Option V) h_clm_c_pos_mass (j + 1) (hcardOptV ▸ hj1_le)
        a b ha0 hab hb1).2
      simpa [P₁_lb, p₁, P_ext, hcardOptV, htotalExt_eq] using hp
    have hP₀_le : P₀_lb ≤ p₀ := by
      have hp := (posMass_le_and_rank_prob (W := Option V) h_clm_c_pos_mass j (hcardOptV ▸ hj0_le)
        a b ha0 hab hb1).2
      simpa [P₀_lb, p₀, P_ext, hcardOptV, htotalExt_eq] using hp
    have hP₁0 : 0 ≤ P₁_lb := by
      dsimp only [P₁_lb, UL.posMass]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hP₀0 : 0 ≤ P₀_lb := by
      dsimp only [P₀_lb, UL.posMass]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hr1_nonneg : 0 ≤ ((j : ℝ) + 1) / ((n' : ℝ) + 1) :=
      div_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one)
        (add_nonneg (Nat.cast_nonneg _) zero_le_one)
    have hr0_nonneg : 0 ≤ ((n' : ℝ) - (j : ℝ) + 1) / ((n' : ℝ) + 1) := by
      have hj_real : (j : ℝ) ≤ (n' : ℝ) := Nat.cast_le.mpr hj_le_n'
      exact div_nonneg (add_nonneg (sub_nonneg.mpr hj_real) zero_le_one)
        (add_nonneg (Nat.cast_nonneg _) zero_le_one)
    have hb1_bounds := scaleMassRounded_bounds hcompr0_real hcompr_le_real hP₁0 hP₁_le hr1_nonneg
    have hb0_bounds := scaleMassRounded_bounds hcompr0_real hcompr_le_real hP₀0 hP₀_le hr0_nonneg
    have hcast_n : (∑ l : ι, (m l : ℝ)) = (n' : ℝ) := by simp [n']
    have hcast_j : (∑ l : ι, (k l : ℝ)) = (j : ℝ) := by simp [j]
    refine ⟨hbit1_exact, hbit0_exact, ?_, ?_, ?_, ?_⟩
    · simpa [outsideBit1MassRounded, hcast_n, hcast_j] using hb1_bounds.1
    · rw [hbit1_exact]
      simpa [outsideBit1MassRounded, hcast_n, hcast_j] using hb1_bounds.2
    · simpa [outsideBit0MassRounded, hcast_n, hcast_j] using hb0_bounds.1
    · rw [hbit0_exact]
      simpa [outsideBit0MassRounded, hcast_n, hcast_j] using hb0_bounds.2

end UL
