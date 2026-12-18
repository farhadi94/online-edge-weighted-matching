import UL.Stmt.clm_rstar_majorizes
import UL.Stmt.cit_t2
import UL.Stmt.clm_adaptive_layer_props
set_option autoImplicit false

namespace UL

private lemma exists_isLayerThreshold {ι : Type*} [Fintype ι]
    (tr : LayerTriple) (htr : tr.Valid) (d : ι → ℝ) (hd : d ∈ stdSimplex ℝ ι) :
    ∃ H : ℝ, IsLayerThreshold tr d H := by
  let Ψ : ℝ → ℝ := fun H => totalExcess d H + tr.ν * totalExcess d (tr.g * H)
  have h_excess_cont : Continuous (fun c : ℝ => totalExcess d c) := by
    unfold totalExcess
    exact continuous_finset_sum _ fun j _ =>
      (continuous_const.sub continuous_id).max continuous_const
  have hΨ_cont : Continuous Ψ :=
    h_excess_cont.add
      (continuous_const.mul (h_excess_cont.comp (continuous_const.mul continuous_id)))
  have h_excess_zero : totalExcess d 0 = 1 := by
    unfold totalExcess
    have heq : ∀ j : ι, max (d j - 0) 0 = d j := fun j => by
      simp [max_eq_left (hd.1 j)]
    simp_rw [heq, hd.2]
  have hΨ_zero : Ψ 0 = 1 + tr.ν := by
    simp [Ψ, h_excess_zero]
  have hd_le_one : ∀ j : ι, d j ≤ 1 := fun j => by
    calc d j ≤ ∑ k : ι, d k := Finset.single_le_sum (fun k _ => hd.1 k) (Finset.mem_univ j)
      _ = 1 := hd.2
  have hg_pos : 0 < tr.g := htr.1
  have hg_lt_one : tr.g < 1 := htr.2.1
  have h_upper_nonneg : (0 : ℝ) ≤ 1 / tr.g := div_nonneg zero_le_one hg_pos.le
  have h_one_le_upper : (1 : ℝ) ≤ 1 / tr.g := by
    rw [le_div_iff₀ hg_pos, one_mul]
    exact hg_lt_one.le
  have hΨ_upper : Ψ (1 / tr.g) = 0 := by
    have h1 : totalExcess d (1 / tr.g) = 0 := by
      unfold totalExcess
      refine Finset.sum_eq_zero fun j _ => ?_
      exact max_eq_right (sub_nonpos.mpr ((hd_le_one j).trans h_one_le_upper))
    have h2 : totalExcess d (tr.g * (1 / tr.g)) = 0 := by
      rw [mul_one_div_cancel hg_pos.ne']
      unfold totalExcess
      refine Finset.sum_eq_zero fun j _ => ?_
      exact max_eq_right (sub_nonpos.mpr (hd_le_one j))
    dsimp only [Ψ]
    rw [h1, h2]
    ring
  have hw_mem : tr.wbar ∈ Set.Icc (Ψ (1 / tr.g)) (Ψ 0) := by
    rw [hΨ_upper, hΨ_zero]
    exact ⟨le_trans htr.2.2.1 htr.2.2.2.1.le, htr.2.2.2.2.le⟩
  obtain ⟨H, hH_mem, hH_eq⟩ :=
    intermediate_value_Icc' h_upper_nonneg hΨ_cont.continuousOn hw_mem
  have hH_ne_zero : H ≠ 0 := by
    intro h0
    rw [h0, hΨ_zero] at hH_eq
    linarith [htr.2.2.2.2]
  exact ⟨H, lt_of_le_of_ne hH_mem.1 hH_ne_zero.symm, hH_eq⟩

private lemma rstarPhi_nonneg (l : ℕ) (y : ℝ) : 0 ≤ rstarPhi l y := by
  unfold rstarPhi
  split_ifs
  · exact le_rfl
  · exact le_min zero_le_one (le_max_right _ _)

private lemma rstarPhi_succ_antitone (y : ℝ) :
    Antitone (fun idx : ℕ => rstarPhi (idx + 1) y) := by
  intro i j hij
  simp only [rstarPhi, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
    Nat.cast_one]
  refine min_le_min_left 1 (max_le_max_right 0 ?_)
  linarith [show (i : ℝ) ≤ j by exact Nat.cast_le.mpr hij]

private lemma rstarPhi_eq_zero_of_ceil_le {y : ℝ} {idx : ℕ} (h : Nat.ceil y ≤ idx) :
    rstarPhi (idx + 1) y = 0 := by
  have hy : y ≤ (idx : ℝ) := (Nat.le_ceil y).trans (Nat.cast_le.mpr h)
  simp only [rstarPhi, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
    Nat.cast_one]
  have hle : y - ((idx : ℝ) + 1) + 1 ≤ 0 := by linarith
  simp [max_eq_right hle]

private lemma rstarPhi_succ_eq_sub (y : ℝ) (idx : ℕ) :
    rstarPhi (idx + 1) y = min (((idx + 1 : ℕ) : ℝ)) y - min (idx : ℝ) y := by
  simp only [rstarPhi, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
    Nat.cast_one]
  have h1 : y - ((idx : ℝ) + 1) + 1 = y - (idx : ℝ) := by ring
  rw [h1]
  rcases le_total y (idx : ℝ) with hle | hge
  · have hle1 : y ≤ (idx : ℝ) + 1 := by linarith
    simp [max_eq_right (sub_nonpos.mpr hle), min_eq_right hle, min_eq_right hle1]
  · rcases le_total y ((idx : ℝ) + 1) with hle1 | hge1
    · have h0 : y - (idx : ℝ) ≤ 1 := by linarith
      have h1' : 0 ≤ y - (idx : ℝ) := sub_nonneg.mpr hge
      simp [max_eq_left h1', min_eq_right h0, min_eq_right hle1, min_eq_left hge]
    · have h0 : 1 ≤ y - (idx : ℝ) := by linarith
      have h1' : 0 ≤ y - (idx : ℝ) := by linarith
      simp [max_eq_left h1', min_eq_left h0, min_eq_left hge1, min_eq_left hge]

private lemma sum_rstarPhi_range {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    ∑ idx ∈ Finset.range k, rstarPhi (idx + 1) y = min (k : ℝ) y := by
  have hsub : ∀ idx : ℕ, rstarPhi (idx + 1) y = min ((idx + 1 : ℕ) : ℝ) y - min (idx : ℝ) y :=
    rstarPhi_succ_eq_sub y
  simp_rw [hsub]
  rw [Finset.sum_range_sub (fun n : ℕ => min (n : ℝ) y)]
  simp [min_eq_left hy]

private lemma rstarEntry_nonneg {E_star H g y₀ y₁ : ℝ} (hE : 0 ≤ E_star) (hH : 0 ≤ H)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (l : ℕ) : 0 ≤ rstarEntry E_star H g y₀ y₁ l := by
  unfold rstarEntry
  split_ifs
  · exact le_rfl
  · have h1g : 0 ≤ 1 - g := sub_nonneg.mpr hg1
    positivity [rstarPhi_nonneg l y₀, rstarPhi_nonneg l y₁]
  · have h1g : 0 ≤ 1 - g := sub_nonneg.mpr hg1
    positivity [rstarPhi_nonneg l y₀, rstarPhi_nonneg l y₁]

private lemma rstarEntry_succ_antitone {E_star H g y₀ y₁ : ℝ} (hE : 0 ≤ E_star) (hH : 0 ≤ H)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    Antitone (fun idx : ℕ => rstarEntry E_star H g y₀ y₁ (idx + 1)) := by
  intro i j hij
  simp only [rstarEntry, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  have h1g : 0 ≤ 1 - g := sub_nonneg.mpr hg1
  have hphi0 := rstarPhi_succ_antitone y₀ hij
  have hphi1 := rstarPhi_succ_antitone y₁ hij
  have hind : (if j + 1 = 1 then E_star else 0) ≤ (if i + 1 = 1 then E_star else 0) := by
    split_ifs with hj hi hi
    · exact le_rfl
    · omega
    · exact hE
    · exact le_rfl
  have hmul :
      H * (g * rstarPhi (j + 1) y₀ + (1 - g) * rstarPhi (j + 1) y₁) ≤
        H * (g * rstarPhi (i + 1) y₀ + (1 - g) * rstarPhi (i + 1) y₁) :=
    mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hphi0 hg0) (mul_le_mul_of_nonneg_left hphi1 h1g)) hH
  exact add_le_add hind hmul

private lemma rstarEntry_eq_zero_of_le {E_star H g y₀ y₁ : ℝ} {idx : ℕ}
    (h1 : 1 ≤ idx) (hy0 : Nat.ceil y₀ ≤ idx) (hy1 : Nat.ceil y₁ ≤ idx) :
    rstarEntry E_star H g y₀ y₁ (idx + 1) = 0 := by
  have hne0 : idx ≠ 0 := Nat.ne_of_gt h1
  simp [rstarEntry, hne0, rstarPhi_eq_zero_of_ceil_le hy0, rstarPhi_eq_zero_of_ceil_le hy1]

private lemma sum_rstarEntry_range {E_star H g y₀ y₁ : ℝ} (hy0 : 0 ≤ y₀) (hy1 : 0 ≤ y₁)
    {k : ℕ} (hk : 1 ≤ k) :
    ∑ idx ∈ Finset.range k, rstarEntry E_star H g y₀ y₁ (idx + 1) =
      E_star + H * (g * min (k : ℝ) y₀ + (1 - g) * min (k : ℝ) y₁) := by
  have hsplit : ∀ idx : ℕ, rstarEntry E_star H g y₀ y₁ (idx + 1) =
      (if idx = 0 then E_star else 0) +
        (H * g * rstarPhi (idx + 1) y₀ + H * (1 - g) * rstarPhi (idx + 1) y₁) := by
    intro idx
    have h1 : (idx + 1 = 1) ↔ (idx = 0) := by omega
    simp only [rstarEntry, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, h1]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 : ∑ idx ∈ Finset.range k, (if idx = 0 then E_star else 0) = E_star := by
    simp [show 0 < k by omega]
  rw [h0, sum_rstarPhi_range hy0 k, sum_rstarPhi_range hy1 k]
  ring

private lemma list_sum_map_range (N : ℕ) (f : ℕ → ℝ) :
    ((List.range N).map f).sum = ∑ idx ∈ Finset.range N, f idx := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Finset.sum_range_succ, ih]

private lemma layer_decomp {g H x : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (hH : 0 < H) :
    x = max (x - H) 0 + (1 - g) * H * layerDelta1 (g * H) H x + g * H * layerDelta0 (g * H) x := by
  unfold layerDelta0 layerDelta1
  have hgh : 0 < g * H := mul_pos hg0 hH
  have h1g : 0 < (1 - g) * H := mul_pos (sub_pos.mpr hg1) hH
  have hsub : H - g * H = (1 - g) * H := by ring
  rw [hsub]
  have hd0 : g * H * min 1 (x / (g * H)) = min (g * H) x := by
    rw [mul_min_of_nonneg _ _ hgh.le, mul_one, mul_div_cancel₀ _ hgh.ne']
  have hd1 : (1 - g) * H * min 1 (max (x - g * H) 0 / ((1 - g) * H)) =
      min ((1 - g) * H) (max (x - g * H) 0) := by
    rw [mul_min_of_nonneg _ _ h1g.le, mul_one, mul_div_cancel₀ _ h1g.ne']
  rw [hd0, hd1]
  rcases le_total x (g * H) with hx1 | hx1
  · have hxH : x ≤ H := hx1.trans (mul_le_of_le_one_left hH.le hg1.le)
    simp [max_eq_right (sub_nonpos.mpr hxH), max_eq_right (sub_nonpos.mpr hx1),
      min_eq_right hx1, min_eq_right h1g.le]
  · rcases le_total x H with hx2 | hx2
    · have hle : x - g * H ≤ (1 - g) * H := by linarith
      simp [max_eq_right (sub_nonpos.mpr hx2), max_eq_left (sub_nonneg.mpr hx1),
        min_eq_right hle, min_eq_left hx1]
    · have hge : (1 - g) * H ≤ x - g * H := by linarith
      have hx1' : 0 ≤ x - g * H := by linarith
      simp [max_eq_left (sub_nonneg.mpr hx2), max_eq_left hx1',
        min_eq_left hge, min_eq_left hx1]
      ring

private lemma sortDesc_antitone {k : ℕ} (v : Fin k → ℝ) : Antitone (sortDesc v) := by
  intro i j hij
  exact Tuple.monotone_sort (OrderDual.toDual ∘ v) hij

private lemma sortDesc_eq_self_of_antitone {k : ℕ} {v : Fin k → ℝ} (hv : Antitone v) :
    sortDesc v = v :=
  Tuple.unique_antitone (sortDesc_antitone v) (by simpa using hv : Antitone (v ∘ Equiv.refl _))

private lemma padZeros_antitone {n k : ℕ} {v : Fin n → ℝ} (hv : Antitone v) (hnn : ∀ i, 0 ≤ v i) :
    Antitone (padZeros k v) := by
  intro i j hij
  by_cases hi : (i : ℕ) < n <;> by_cases hj : (j : ℕ) < n <;> simp [padZeros, hi, hj]
  · exact hv (Fin.mk_le_mk.mpr (Fin.val_le_of_le hij))
  · exact hnn ⟨i, hi⟩
  · exfalso; exact hi (lt_of_le_of_lt (Fin.val_le_of_le hij) hj)

private lemma prefixSum_sortDesc_eq_subset_sum {m k : ℕ} (hm : m ≤ k) (a : Fin m → ℝ) (p : ℕ) :
    ∃ S : Finset (Fin m), S.card ≤ p ∧
      prefixSum (sortDesc (padZeros k a)) p = ∑ r ∈ S, a r := by
  let σ := Tuple.sort (OrderDual.toDual ∘ padZeros k a)
  let A : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => (j : ℕ) < p)
  let B : Finset (Fin k) := A.image σ
  have hB_card : B.card ≤ p := by
    have hmap : A.image Fin.val ⊆ Finset.range p := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    calc B.card ≤ A.card := Finset.card_image_le
      _ = (A.image Fin.val).card := (Finset.card_image_of_injective A Fin.val_injective).symm
      _ ≤ (Finset.range p).card := Finset.card_le_card hmap
      _ = p := Finset.card_range p
  let B_lt : Finset (Fin k) := B.filter (fun j : Fin k => (j : ℕ) < m)
  let S : Finset (Fin m) := Finset.univ.filter (fun r : Fin m => Fin.castLE hm r ∈ B)
  refine ⟨S, ?_, ?_⟩
  · have himg : S.image (Fin.castLE hm) ⊆ B := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      exact (Finset.mem_filter.mp hr).2
    calc S.card = (S.image (Fin.castLE hm)).card :=
          (Finset.card_image_of_injective S (Fin.castLE_injective hm)).symm
      _ ≤ B.card := Finset.card_le_card himg
      _ ≤ p := hB_card
  · unfold prefixSum sortDesc
    rw [← Finset.sum_filter]
    change ∑ j ∈ A, (padZeros k a) (σ j) = ∑ r ∈ S, a r
    rw [← Finset.sum_image (f := fun j => padZeros k a j) (fun x _ y _ h => σ.injective h)]
    change ∑ j ∈ B, padZeros k a j = ∑ r ∈ S, a r
    have hsub : ∑ j ∈ B_lt, padZeros k a j = ∑ j ∈ B, padZeros k a j := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro j hj hjn
      have hnot : ¬ (j : ℕ) < m := fun hlt => hjn (Finset.mem_filter.mpr ⟨hj, hlt⟩)
      simp [padZeros, hnot]
    rw [← hsub]
    symm
    refine Finset.sum_bij (fun r _ => Fin.castLE hm r) ?_ ?_ ?_ ?_
    · intro r hr
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).2, r.isLt⟩
    · intro r₁ _ r₂ _ h
      exact Fin.castLE_injective hm h
    · intro j hj
      have hjB : j ∈ B := (Finset.mem_filter.mp hj).1
      have hjm : (j : ℕ) < m := (Finset.mem_filter.mp hj).2
      have hcast : Fin.castLE hm ⟨j, hjm⟩ = j := Fin.ext rfl
      refine ⟨⟨j, hjm⟩, ?_, hcast⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hcast] using hjB⟩
    · intro r _
      simp [padZeros, r.isLt]

private lemma prefixSum_padZeros_range {N k : ℕ} (hN : N ≤ k) (b : Fin N → ℝ) (p : ℕ) :
    prefixSum (padZeros k b) p =
      ∑ idx ∈ Finset.range (min p N), (if h : idx < N then b ⟨idx, h⟩ else 0) := by
  unfold prefixSum
  have hsub : Finset.univ.filter (fun j : Fin k => (j : ℕ) < min p N) ⊆
      Finset.univ.filter (fun j : Fin k => (j : ℕ) < p) := by
    intro j hj
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 (min_le_left _ _)⟩
  rw [← Finset.sum_filter]
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro idx hidx
      have hidx_lt : idx < min p N := Finset.mem_range.mp hidx
      refine ⟨⟨idx, lt_of_lt_of_le hidx_lt (le_trans (min_le_right _ _) hN)⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_lt⟩
    · intro j hj
      have hjN : (j : ℕ) < N := lt_of_lt_of_le (Finset.mem_filter.mp hj).2 (min_le_right _ _)
      simp [padZeros, hjN]
  · intro j hj hjn
    have hnot : ¬ (j : ℕ) < N := by
      intro hlt
      have hjp : (j : ℕ) < p := (Finset.mem_filter.mp hj).2
      exact hjn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_min hjp hlt⟩)
    simp [padZeros, hnot]

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_rstar_majorizes (h_cit_t2 : S_cit_t2) (h_clm_adaptive_layer_props : S_clm_adaptive_layer_props) : S_clm_rstar_majorizes := by
  unfold S_clm_rstar_majorizes
  intro ι _ _ tr htr d hd i _hi
  dsimp only
  set t : ℝ := d i
  set H : ℝ := layerH tr d
  set h : ℝ := layerLowerH tr d
  set y₀ : ℝ := layerRivalY0 tr d t
  set y₁ : ℝ := layerRivalY1 tr d t
  set E_star : ℝ := layerRivalExcess tr d t
  set r : ℕ → ℝ := layerRStarEntry tr d t
  set rList : List ℝ := layerRStarList tr d t
  have hg0 : 0 < tr.g := htr.1
  have hg1 : tr.g < 1 := htr.2.1
  have hex : ∃ H' : ℝ, IsLayerThreshold tr d H' := exists_isLayerThreshold tr htr d hd
  have hH : 0 < H := by
    have hthresh : IsLayerThreshold tr d H := by
      dsimp [H, layerH]
      rw [dif_pos hex]
      exact Classical.choose_spec hex
    exact hthresh.1
  have hh_def : h = tr.g * H := rfl
  have hgh : 0 < tr.g * H := mul_pos hg0 hH
  have h1g : 0 < (1 - tr.g) * H := mul_pos (sub_pos.mpr hg1) hH
  have hn₀_eq : layerN0 tr d = ∑ j : ι, layerDelta0 h (d j) := by
    have hsum : ∑ j : ι, (tr.g * H * layerDelta0 (tr.g * H) (d j)) = 1 - layerU tr d := by
      have heq : ∀ j : ι, tr.g * H * layerDelta0 (tr.g * H) (d j) =
          d j - max (d j - tr.g * H) 0 := by
        intro j
        unfold layerDelta0
        rw [mul_min_of_nonneg _ _ hgh.le, mul_one, mul_div_cancel₀ _ hgh.ne']
        rcases le_total (d j) (tr.g * H) with hj | hj
        · simp [min_eq_right hj, max_eq_right (sub_nonpos.mpr hj)]
        · simp [min_eq_left hj, max_eq_left (sub_nonneg.mpr hj)]
      simp_rw [heq, Finset.sum_sub_distrib, hd.2]
      rfl
    rw [← Finset.mul_sum] at hsum
    change (1 - layerU tr d) / (tr.g * H) = _
    rw [div_eq_iff hgh.ne', hh_def]
    linarith [hsum]
  have hn₁_eq : layerN1 tr d = ∑ j : ι, layerDelta1 h H (d j) := by
    have hsum : ∑ j : ι, ((1 - tr.g) * H * layerDelta1 (tr.g * H) H (d j)) =
        layerU tr d - layerV tr d := by
      have heq : ∀ j : ι, (1 - tr.g) * H * layerDelta1 (tr.g * H) H (d j) =
          max (d j - tr.g * H) 0 - max (d j - H) 0 := by
        intro j
        have hld := layer_decomp (x := d j) hg0 hg1 hH
        have hd0 : tr.g * H * layerDelta0 (tr.g * H) (d j) =
            d j - max (d j - tr.g * H) 0 := by
          unfold layerDelta0
          rw [mul_min_of_nonneg _ _ hgh.le, mul_one, mul_div_cancel₀ _ hgh.ne']
          rcases le_total (d j) (tr.g * H) with hj | hj
          · simp [min_eq_right hj, max_eq_right (sub_nonpos.mpr hj)]
          · simp [min_eq_left hj, max_eq_left (sub_nonneg.mpr hj)]
        linarith
      simp_rw [heq, Finset.sum_sub_distrib]
      rfl
    rw [← Finset.mul_sum] at hsum
    change (layerU tr d - layerV tr d) / ((1 - tr.g) * H) = _
    rw [div_eq_iff h1g.ne', hh_def]
    linarith [hsum]
  have hy₀_eq : y₀ = ∑ j ∈ Finset.univ.erase i, layerDelta0 h (d j) := by
    change layerN0 tr d - layerDelta0 h t = _
    rw [hn₀_eq, ← Finset.add_sum_erase Finset.univ (fun j => layerDelta0 h (d j)) (Finset.mem_univ i)]
    ring
  have hy₁_eq : y₁ = ∑ j ∈ Finset.univ.erase i, layerDelta1 h H (d j) := by
    change layerN1 tr d - layerDelta1 h H t = _
    rw [hn₁_eq, ← Finset.add_sum_erase Finset.univ (fun j => layerDelta1 h H (d j)) (Finset.mem_univ i)]
    ring
  have hE_eq : E_star = ∑ j ∈ Finset.univ.erase i, max (d j - H) 0 := by
    change layerV tr d - max (t - H) 0 = _
    have hV : layerV tr d = ∑ j : ι, max (d j - H) 0 := rfl
    rw [hV, ← Finset.add_sum_erase Finset.univ (fun j => max (d j - H) 0) (Finset.mem_univ i)]
    ring
  have hd0_nonneg : ∀ j : ι, 0 ≤ layerDelta0 h (d j) := fun j =>
    le_min zero_le_one (div_nonneg (hd.1 j) hgh.le)
  have hd0_le_one : ∀ j : ι, layerDelta0 h (d j) ≤ 1 := fun j => min_le_left _ _
  have hd1_nonneg : ∀ j : ι, 0 ≤ layerDelta1 h H (d j) := fun j =>
    le_min zero_le_one (div_nonneg (le_max_right _ _) (by linarith [h1g] : 0 ≤ H - h))
  have hd1_le_one : ∀ j : ι, layerDelta1 h H (d j) ≤ 1 := fun j => min_le_left _ _
  have hy₀_nn : 0 ≤ y₀ := by rw [hy₀_eq]; exact Finset.sum_nonneg fun j _ => hd0_nonneg j
  have hy₁_nn : 0 ≤ y₁ := by rw [hy₁_eq]; exact Finset.sum_nonneg fun j _ => hd1_nonneg j
  have hE_nn : 0 ≤ E_star := by rw [hE_eq]; exact Finset.sum_nonneg fun j _ => le_max_right _ _
  have hrList_len : rList.length = max 1 (max (Nat.ceil y₀) (Nat.ceil y₁)) := by
    change (rstarList E_star H tr.g y₀ y₁).length = _
    simp [rstarList]
  have hN_ge_1 : 1 ≤ rList.length := by rw [hrList_len]; exact le_max_left _ _
  have hN_ge_y0 : Nat.ceil y₀ ≤ rList.length := by
    rw [hrList_len]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hN_ge_y1 : Nat.ceil y₁ ≤ rList.length := by
    rw [hrList_len]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hr_nn : ∀ l : ℕ, 0 ≤ r l :=
    rstarEntry_nonneg hE_nn hH.le hg0.le hg1.le
  have hr_anti_succ : Antitone (fun idx : ℕ => r (idx + 1)) :=
    rstarEntry_succ_antitone hE_nn hH.le hg0.le hg1.le
  have hr_anti_on : AntitoneOn r (Set.Ici 1) := by
    intro a ha b hb hab
    have ha' : a - 1 + 1 = a := Nat.sub_add_cancel ha
    have hb' : b - 1 + 1 = b := Nat.sub_add_cancel hb
    rw [← ha', ← hb']
    exact hr_anti_succ (Nat.sub_le_sub_right hab 1)
  have hr_zero_gt : ∀ l : ℕ, rList.length < l → r l = 0 := by
    intro l hl
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0) with ⟨idx, rfl⟩
    exact rstarEntry_eq_zero_of_le (le_trans hN_ge_1 (by omega))
      (le_trans hN_ge_y0 (by omega)) (le_trans hN_ge_y1 (by omega))
  have hr_fin_supp : (Function.support r).Finite := by
    refine (Set.finite_Iic rList.length).subset ?_
    intro l hl
    by_contra hnot
    exact hl (hr_zero_gt l (lt_of_not_ge hnot))
  have h_prefix_r : ∀ k : ℕ, 1 ≤ k →
      ∑ idx ∈ Finset.range k, r (idx + 1) =
        E_star + H * (tr.g * min (k : ℝ) y₀ + (1 - tr.g) * min (k : ℝ) y₁) :=
    fun k hk => sum_rstarEntry_range hy₀_nn hy₁_nn hk
  have hrList_sum_eq : rList.sum = ∑ idx ∈ Finset.range rList.length, r (idx + 1) := by
    change (rstarList E_star H tr.g y₀ y₁).sum = _
    rw [rstarList, list_sum_map_range, hrList_len]
    rfl
  have htotal_r : rList.sum = 1 - t := by
    rw [hrList_sum_eq, h_prefix_r rList.length hN_ge_1]
    have hmin0 : min (rList.length : ℝ) y₀ = y₀ :=
      min_eq_right ((Nat.le_ceil y₀).trans (Nat.cast_le.mpr hN_ge_y0))
    have hmin1 : min (rList.length : ℝ) y₁ = y₁ :=
      min_eq_right ((Nat.le_ceil y₁).trans (Nat.cast_le.mpr hN_ge_y1))
    rw [hmin0, hmin1, hE_eq, hy₀_eq, hy₁_eq]
    have hmul : H * (tr.g * ∑ j ∈ Finset.univ.erase i, layerDelta0 h (d j) +
        (1 - tr.g) * ∑ j ∈ Finset.univ.erase i, layerDelta1 h H (d j)) =
        tr.g * H * ∑ j ∈ Finset.univ.erase i, layerDelta0 h (d j) +
          (1 - tr.g) * H * ∑ j ∈ Finset.univ.erase i, layerDelta1 h H (d j) := by
      ring
    rw [hmul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hsum_j : ∑ j ∈ Finset.univ.erase i,
        (max (d j - H) 0 + (tr.g * H * layerDelta0 h (d j) + (1 - tr.g) * H * layerDelta1 h H (d j))) =
        ∑ j ∈ Finset.univ.erase i, d j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [h, layerLowerH]
      linarith [layer_decomp (x := d j) hg0 hg1 hH]
    rw [hsum_j]
    have hi_sum := Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)
    rw [hd.2] at hi_sum
    linarith
  have h_subset_bounds : ∀ (k : ℕ) (S : Finset ι), S ⊆ Finset.univ.erase i → S.card ≤ k →
      ∑ j ∈ S, layerDelta0 h (d j) ≤ min (k : ℝ) y₀ ∧
      ∑ j ∈ S, layerDelta1 h H (d j) ≤ min (k : ℝ) y₁ ∧
      ∑ j ∈ S, max (d j - H) 0 ≤ E_star ∧
      ∑ j ∈ S, d j ≤ E_star + H * (tr.g * min (k : ℝ) y₀ + (1 - tr.g) * min (k : ℝ) y₁) := by
    intro k S hS_sub hS_card
    have h0_bound : ∑ j ∈ S, layerDelta0 h (d j) ≤ min (k : ℝ) y₀ := by
      refine le_min ?_ ?_
      · calc ∑ j ∈ S, layerDelta0 h (d j) ≤ S.card • (1 : ℝ) :=
              Finset.sum_le_card_nsmul S (fun j => layerDelta0 h (d j)) 1 fun j _ => hd0_le_one j
          _ = (S.card : ℝ) := by simp
          _ ≤ (k : ℝ) := Nat.cast_le.mpr hS_card
      · rw [hy₀_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun j _ _ => hd0_nonneg j
    have h1_bound : ∑ j ∈ S, layerDelta1 h H (d j) ≤ min (k : ℝ) y₁ := by
      refine le_min ?_ ?_
      · calc ∑ j ∈ S, layerDelta1 h H (d j) ≤ S.card • (1 : ℝ) :=
              Finset.sum_le_card_nsmul S (fun j => layerDelta1 h H (d j)) 1 fun j _ => hd1_le_one j
          _ = (S.card : ℝ) := by simp
          _ ≤ (k : ℝ) := Nat.cast_le.mpr hS_card
      · rw [hy₁_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun j _ _ => hd1_nonneg j
    have hE_bound : ∑ j ∈ S, max (d j - H) 0 ≤ E_star := by
      rw [hE_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun j _ _ => le_max_right _ _
    have hdecomp_S : ∑ j ∈ S, d j =
        ∑ j ∈ S, max (d j - H) 0 + tr.g * H * (∑ j ∈ S, layerDelta0 h (d j)) +
          (1 - tr.g) * H * (∑ j ∈ S, layerDelta1 h H (d j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [h, layerLowerH]
      linarith [layer_decomp (x := d j) hg0 hg1 hH]
    have hd_bound : ∑ j ∈ S, d j ≤
        E_star + H * (tr.g * min (k : ℝ) y₀ + (1 - tr.g) * min (k : ℝ) y₁) := by
      rw [hdecomp_S]
      have hcomb := add_le_add (add_le_add hE_bound (mul_le_mul_of_nonneg_left h0_bound hgh.le))
        (mul_le_mul_of_nonneg_left h1_bound h1g.le)
      linarith
    exact ⟨h0_bound, h1_bound, hE_bound, hd_bound⟩
  have h_majorizes : ∀ {m : ℕ} (e : Fin m ≃ {j : ι // j ≠ i}),
      Majorizes (fun idx : Fin rList.length => rList[idx]) (fun j : Fin m => d (e j).1) := by
    intro m e
    let b : Fin rList.length → ℝ := fun idx => rList[idx]
    let a : Fin m → ℝ := fun j => d (e j).1
    have hb_eq : ∀ idx : Fin rList.length, b idx = r (idx.1 + 1) := by
      intro idx
      dsimp [b, rList, layerRStarList, rstarList]
      simp [r, layerRStarEntry, H, y₀, y₁, layerRivalExcess, layerRivalY0, layerRivalY1]
    have ha_nn : ∀ j, 0 ≤ a j := fun j => hd.1 (e j).1
    have hb_nn : ∀ idx, 0 ≤ b idx := fun idx => by rw [hb_eq idx]; exact hr_nn _
    have hb_anti : Antitone b := fun i₁ i₂ hij => by
      rw [hb_eq i₁, hb_eq i₂]
      exact hr_anti_succ hij
    have hsum_a : ∑ j : Fin m, a j = 1 - t := by
      have heq : ∑ j : Fin m, d (e j).1 = ∑ x : {j : ι // j ≠ i}, d x.1 :=
        Fintype.sum_equiv e (fun j => d (e j).1) (fun x => d x.1) (fun _ => rfl)
      rw [show (∑ j : Fin m, a j) = ∑ x : {j : ι // j ≠ i}, d x.1 from heq]
      have hattach : (Finset.univ : Finset {j : ι // j ≠ i}).sum (fun x => d x.1) =
          ∑ j ∈ Finset.univ.erase i, d j := by
        refine Finset.sum_bij (fun x _ => x.1)
          (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hattach]
      have hi_sum := Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)
      rw [hd.2] at hi_sum
      linarith
    have hsum_b : ∑ idx : Fin rList.length, b idx = 1 - t := by
      have heq : ∑ idx : Fin rList.length, b idx =
          ∑ idx ∈ Finset.range rList.length, r (idx + 1) := by
        calc ∑ idx : Fin rList.length, b idx
            = ∑ idx : Fin rList.length, r ((idx : ℕ) + 1) := by
              refine Finset.sum_congr rfl fun idx _ => hb_eq idx
          _ = ∑ idx ∈ Finset.range rList.length, r (idx + 1) :=
              Fin.sum_univ_eq_sum_range (fun idx => r (idx + 1)) rList.length
      rw [heq, ← hrList_sum_eq, htotal_r]
    refine ⟨ha_nn, hb_nn, hsum_a.trans hsum_b.symm, ?_⟩
    dsimp only
    intro p hp1 _hpk
    let k := max m rList.length
    obtain ⟨S, hS_card, hS_eq⟩ := prefixSum_sortDesc_eq_subset_sum (le_max_left m rList.length) a p
    rw [hS_eq]
    have hb_pad_anti : Antitone (padZeros k b) := padZeros_antitone hb_anti hb_nn
    rw [sortDesc_eq_self_of_antitone hb_pad_anti,
      prefixSum_padZeros_range (le_max_right m rList.length)]
    have hmin_sum : ∑ idx ∈ Finset.range (min p rList.length),
          (if h : idx < rList.length then b ⟨idx, h⟩ else 0) =
        E_star + H * (tr.g * min (p : ℝ) y₀ + (1 - tr.g) * min (p : ℝ) y₁) := by
      have heq : ∑ idx ∈ Finset.range (min p rList.length),
            (if h : idx < rList.length then b ⟨idx, h⟩ else 0) =
          ∑ idx ∈ Finset.range (min p rList.length), r (idx + 1) := by
        refine Finset.sum_congr rfl fun idx hidx => ?_
        have hidxN : idx < rList.length := (Finset.mem_range.mp hidx).trans_le (min_le_right _ _)
        simp [hidxN, hb_eq ⟨idx, hidxN⟩]
      rw [heq, h_prefix_r (min p rList.length) (le_min hp1 hN_ge_1)]
      rcases le_total p rList.length with hpN | hNp
      · simp [min_eq_left hpN]
      · have hy0_le_N : y₀ ≤ (rList.length : ℝ) :=
          (Nat.le_ceil y₀).trans (Nat.cast_le.mpr hN_ge_y0)
        have hy1_le_N : y₁ ≤ (rList.length : ℝ) :=
          (Nat.le_ceil y₁).trans (Nat.cast_le.mpr hN_ge_y1)
        have hy0_le_p : y₀ ≤ (p : ℝ) := hy0_le_N.trans (Nat.cast_le.mpr hNp)
        have hy1_le_p : y₁ ≤ (p : ℝ) := hy1_le_N.trans (Nat.cast_le.mpr hNp)
        simp [min_eq_right hNp, min_eq_right hy0_le_N, min_eq_right hy1_le_N,
          min_eq_right hy0_le_p, min_eq_right hy1_le_p]
    rw [hmin_sum]
    let S' : Finset ι := S.image (fun r => (e r).1)
    have hS'_sub : S' ⊆ Finset.univ.erase i := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨(e r).2, Finset.mem_univ _⟩
    have hS'_card : S'.card ≤ p := (Finset.card_image_le).trans hS_card
    have hS_sum : ∑ r ∈ S, a r = ∑ j ∈ S', d j := by
      symm
      refine Finset.sum_image (fun r₁ _ r₂ _ h => e.injective (Subtype.ext h))
    rw [hS_sum]
    exact (h_subset_bounds p S' hS'_sub hS'_card).2.2.2
  refine ⟨hr_nn, hr_anti_on, hr_fin_supp, hr_zero_gt, htotal_r, h_majorizes, h_subset_bounds, ?_⟩
  intro k hk
  exact ⟨sum_rstarPhi_range hy₀_nn k, sum_rstarPhi_range hy₁_nn k, h_prefix_r k hk⟩

end UL
