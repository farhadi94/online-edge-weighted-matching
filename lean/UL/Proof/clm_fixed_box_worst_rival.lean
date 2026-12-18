import Mathlib
import UL.Stmt.clm_fixed_box_worst_rival
import UL.Stmt.cit_t2
import UL.Stmt.rem_5_5
import UL.Stmt.lem_7_1
import UL.Stmt.clm_all_vertices_small
set_option autoImplicit false

namespace UL.Proof_clm_fixed_box_worst_rival

open UL MeasureTheory

/-! ### 1. Section 7 constants and `Z_η = Z_0` on `r⁰` -/

private lemma sec7M_eq : sec7M = 66 / 100 := by
  unfold sec7M sec7MQ; norm_num

private lemma sec7Delta_eq : sec7Delta = 49 / 100 := by
  unfold sec7Delta sec7DeltaQ; norm_num

private lemma sec7Kappa_nonneg (t : ℝ) : 0 ≤ sec7Kappa t := by
  unfold sec7Kappa sec7BandOf
  split_ifs <;> simp only [sec7Table] <;> norm_num

private lemma sec7Eta_cases (t : ℝ) :
    sec7Eta t = 0 ∨ (0 < sec7Eta t ∧ t ≤ 8 / 100 ∧ sec7Eta t * t ≤ 24 / 1000) := by
  unfold sec7Eta sec7BandOf
  split_ifs with h0 h1 h2
  · right
    simp only [sec7Table] at h0 ⊢
    push_cast at h0 ⊢
    exact ⟨by norm_num, by linarith, by linarith⟩
  · right
    simp only [sec7Table] at h1 ⊢
    push_cast at h1 ⊢
    exact ⟨by norm_num, by linarith, by linarith⟩
  · right
    simp only [sec7Table] at h2 ⊢
    push_cast at h2 ⊢
    exact ⟨by norm_num, by linarith, by linarith⟩
  · left; simp [sec7Table]
  · left; simp [sec7Table]
  · left; simp [sec7Table]
  · left; simp [sec7Table]
  · left; simp [sec7Table]

private lemma validSmoothingParam_sec7Eta (t : ℝ) : ValidSmoothingParam t (sec7Eta t) := by
  rcases sec7Eta_cases t with h0 | ⟨hpos, ht8, hprod⟩
  · exact ⟨by linarith, fun h => by linarith⟩
  · exact ⟨hpos.le, fun _ => by linarith⟩

private lemma smoothedControlBreakpoint_eq_zero_of (t x η v : ℝ)
    (hη : 0 ≤ η) (hv : 0 ≤ v) (hx0 : 0 ≤ x) (hx : ¬ (0 < x ∧ x < η * t)) :
    smoothedControlBreakpoint t x η v = smoothedControlBreakpoint t x 0 v := by
  unfold smoothedControlBreakpoint
  by_cases hη0 : η = 0
  · simp [hη0]
  · have hη_pos : 0 < η := lt_of_le_of_ne hη (Ne.symm hη0)
    rw [if_neg hη0, if_pos rfl]
    rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · simp
    · have hle : η * t ≤ x := not_lt.mp (fun hlt => hx ⟨hx_pos, hlt⟩)
      have hdiv : t * v ≤ x * v / η := by
        rw [le_div_iff₀ hη_pos]
        calc (t * v) * η = (η * t) * v := by ring
          _ ≤ x * v := mul_le_mul_of_nonneg_right hle hv
      rw [min_left_comm (t * v) (x * (1 - v)) (x * v / η), min_eq_left hdiv, min_comm]

private lemma smoothedControl_eq_basicControl_of (t x η : ℝ)
    (hη : 0 ≤ η) (hx0 : 0 ≤ x) (hx : ¬ (0 < x ∧ x < η * t)) :
    smoothedControl t x η = basicControl t x := by
  funext r
  unfold basicControl smoothedControl meshInterp
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ meshN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hmp_le : meshPoint k ≤ 1 := by
    unfold meshPoint meshN
    have hk_real : (k : ℝ) ≤ (20 : ℝ) := by exact_mod_cast hk_le
    linarith
  dsimp only
  rw [smoothedControlBreakpoint_eq_zero_of t x η (1 - meshPoint k) hη
    (sub_nonneg.mpr hmp_le) hx0 hx]

private lemma sec7Control_eq_basicControl_on_r0 {t : ℝ}
    {L : List ℝ} (hL : ∀ x ∈ L, x ∈ rZeroList (1 - t))
    {D : Option (Fin L.length) → ℝ} (hD : ∀ idx : Fin L.length, D (some idx) = L[idx])
    (prec : Option (Fin L.length) → Option (Fin L.length) → Prop) :
    sec7Control t (predecessorMass D prec none) =
      basicControl t (predecessorMass D prec none) := by
  rcases sec7Eta_cases t with hη0 | ⟨hη_pos, ht8, hprod⟩
  · simp [sec7Control, basicControl, hη0]
  · have hM := sec7M_eq
    have hge : ∀ j ∈ (Finset.univ : Finset (Option (Fin L.length))).erase none,
        (26 / 100 : ℝ) ≤ D j := by
      intro j hj
      cases j with
      | none => simp at hj
      | some idx =>
        rw [hD idx]
        have hmem := hL L[idx] (List.getElem_mem idx.isLt)
        simp only [rZeroList, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h <;> rw [h]
        · rw [min_eq_left (by linarith)]; linarith
        · rw [max_eq_left (by linarith)]; linarith
    classical
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Option (Fin L.length))).erase none,
        0 ≤ (if prec j none then D j else 0) := by
      intro j hj
      split_ifs
      · linarith [hge j hj]
      · exact le_rfl
    have hx0 : 0 ≤ predecessorMass D prec none := by
      unfold predecessorMass
      exact Finset.sum_nonneg hterm_nn
    have hx_not : ¬ (0 < predecessorMass D prec none ∧
        predecessorMass D prec none < sec7Eta t * t) := by
      by_cases hex : ∃ j ∈ (Finset.univ : Finset (Option (Fin L.length))).erase none,
          prec j none
      · rcases hex with ⟨j, hj, hjp⟩
        have hle : D j ≤ predecessorMass D prec none := by
          unfold predecessorMass
          have hs := Finset.single_le_sum hterm_nn hj
          simpa [hjp] using hs
        have hj26 := hge j hj
        rintro ⟨_, hlt⟩
        linarith
      · push_neg at hex
        have hx_eq : predecessorMass D prec none = 0 := by
          unfold predecessorMass
          refine Finset.sum_eq_zero fun j hj => ?_
          simp [hex j hj]
        rintro ⟨hpos, _⟩
        linarith
    exact smoothedControl_eq_basicControl_of t _ (sec7Eta t) hη_pos.le hx0 hx_not

/-! ### 2. Sorting, padding, and majorization helpers -/

private lemma sortDesc_antitone {k : ℕ} (v : Fin k → ℝ) : Antitone (sortDesc v) :=
  fun _ _ hij => OrderDual.toDual_le_toDual.mp (Tuple.monotone_sort (OrderDual.toDual ∘ v) hij)

private lemma sortDesc_eq_self_of_antitone {k : ℕ} {v : Fin k → ℝ} (hv : Antitone v) :
    sortDesc v = v :=
  Tuple.unique_antitone (sortDesc_antitone v) (by simpa using hv)
    (σ := Tuple.sort (OrderDual.toDual ∘ v)) (τ := Equiv.refl _)

private lemma padZeros_antitone {k m : ℕ} {v : Fin m → ℝ}
    (hnn : ∀ j, 0 ≤ v j) (hanti : Antitone v) : Antitone (padZeros k v) := by
  intro j₁ j₂ h12
  dsimp only [padZeros]
  by_cases h1 : (j₁ : ℕ) < m <;> by_cases h2 : (j₂ : ℕ) < m
  · simp only [dif_pos h1, dif_pos h2]
    exact hanti h12
  · simp only [dif_pos h1, dif_neg h2]
    exact hnn ⟨j₁.1, h1⟩
  · have h12' : (j₁ : ℕ) ≤ (j₂ : ℕ) := h12
    omega
  · simp only [dif_neg h1, dif_neg h2, le_rfl]

private lemma sum_map_padZeros {k m : ℕ} (hk : m ≤ k) (v : Fin m → ℝ)
    (g : ℝ → ℝ) (hg0 : g 0 = 0) :
    ∑ j : Fin k, g (padZeros k v j) = ∑ j : Fin m, g (v j) := by
  symm
  calc ∑ j : Fin m, g (v j)
      = ∑ j : Fin m, g (padZeros k v (Fin.castLEEmb hk j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [padZeros, j.isLt]
    _ = ∑ j ∈ Finset.univ.map (Fin.castLEEmb hk), g (padZeros k v j) := by
        rw [Finset.sum_map]
    _ = ∑ j : Fin k, g (padZeros k v j) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        have hnot : ¬ ((j : ℕ) < m) := fun hlt =>
          hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [padZeros, hnot, hg0]

private lemma sum_map_of_ofFn_eq_rivalList {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} {i : ι} {m : ℕ} {a : Fin m → ℝ}
    (ha : (List.ofFn a : Multiset ℝ) = rivalList d i) (g : ℝ → ℝ) :
    ∑ j : Fin m, g (a j) = ∑ j ∈ (Finset.univ : Finset ι).erase i, g (d j) := by
  calc ∑ j : Fin m, g (a j)
      = (List.ofFn (g ∘ a)).sum := (List.sum_ofFn).symm
    _ = ((List.ofFn a).map g).sum := by rw [List.map_ofFn]
    _ = ((List.ofFn a : Multiset ℝ).map g).sum := by rw [Multiset.map_coe, Multiset.sum_coe]
    _ = ((rivalList d i).map g).sum := by rw [ha]
    _ = (((Finset.univ : Finset ι).erase i).val.map (g ∘ d)).sum := by
        rw [rivalList, Multiset.map_map]
    _ = ∑ j ∈ (Finset.univ : Finset ι).erase i, g (d j) := rfl

private lemma ofFn_equiv_eq_rivalList {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (i : ι) {m : ℕ} (e : Fin m ≃ {j : ι // j ≠ i}) :
    (List.ofFn (fun j : Fin m => d (e j).1) : Multiset ℝ) = rivalList d i := by
  let emb : Fin m ↪ ι :=
    ⟨fun j => (e j).1, fun a b h => e.injective (Subtype.ext h)⟩
  have hmap : (Finset.univ : Finset (Fin m)).map emb = (Finset.univ : Finset ι).erase i := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true, emb,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ (e j).2,
      fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  rw [rivalList, ← hmap, Finset.map_val, Multiset.map_map]
  have huniv : (Finset.univ : Finset (Fin m)).val =
      (List.finRange m : Multiset (Fin m)) :=
    (Finset.univ.nodup.ext (Multiset.coe_nodup.mpr (List.nodup_finRange m))).mpr (by simp)
  rw [huniv, Multiset.map_coe]
  congr 1
  exact List.ext_getElem (by simp) (fun k _ _ => by simp [emb])

private lemma isRivalList_rZeroList {W : ℝ} (hW : 0 ≤ W) :
    IsRivalList W (rZeroList W : Multiset ℝ) := by
  have hM : 0 ≤ sec7M := by rw [sec7M_eq]; norm_num
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Multiset.mem_coe, rZeroList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact le_min hM hW
    · exact le_max_right _ _
  · simp only [Multiset.sum_coe, rZeroList, List.sum_cons, List.sum_nil, add_zero]
    rcases le_total sec7M W with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]; ring

private lemma rZeroList_majorizes {W : ℝ} (hW0 : 0 ≤ W) (hW1 : W ≤ 1)
    {m : ℕ} (a : Fin m → ℝ)
    (ha_nn : ∀ j, 0 ≤ a j) (ha_le : ∀ j, a j ≤ sec7M) (ha_sum : ∑ j, a j = W) :
    Majorizes (fun idx : Fin (rZeroList W).length => (rZeroList W)[idx]) a := by
  have hM_eq := sec7M_eq
  have hM0 : 0 ≤ sec7M := by linarith
  let b : Fin (rZeroList W).length → ℝ := fun idx => (rZeroList W)[idx]
  have hb_nn : ∀ idx, 0 ≤ b idx := by
    intro idx
    fin_cases idx
    · exact le_min hM0 hW0
    · exact le_max_right _ _
  have hb_sum : ∑ idx, b idx = W := by
    change ∑ idx : Fin 2, b idx = W
    rw [Fin.sum_univ_two]
    change min sec7M W + max (W - sec7M) 0 = W
    rcases le_total sec7M W with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]; ring
  have hb_anti : Antitone b := by
    intro j₁ j₂ h12
    fin_cases j₁ <;> fin_cases j₂
    · exact le_rfl
    · change max (W - sec7M) 0 ≤ min sec7M W
      rcases le_total sec7M W with h | h
      · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]; linarith
      · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]; linarith
    · exact absurd (show (1 : ℕ) ≤ 0 from h12) (by omega)
    · exact le_rfl
  refine ⟨ha_nn, hb_nn, ha_sum.trans hb_sum.symm, ?_⟩
  dsimp only
  intro p hp1 _
  set k := max m (rZeroList W).length
  have hk2 : 2 ≤ k := le_max_right m 2
  have hmk : m ≤ k := le_max_left m _
  rw [sortDesc_eq_self_of_antitone (padZeros_antitone hb_nn hb_anti)]
  let a' := sortDesc (padZeros k a)
  have ha'_nn : ∀ j : Fin k, 0 ≤ a' j := by
    intro j; dsimp only [a', sortDesc, Function.comp_apply, padZeros]
    split_ifs <;> [exact ha_nn _; exact le_rfl]
  have ha'_sum : ∑ j : Fin k, a' j = W := by
    change ∑ j : Fin k, padZeros k a (Tuple.sort (OrderDual.toDual ∘ padZeros k a) j) = W
    rw [Equiv.sum_comp]
    exact (sum_map_padZeros hmk a id rfl).trans ha_sum
  have ha'_pref_le_W : prefixSum a' p ≤ W := by
    calc prefixSum a' p
        ≤ ∑ j : Fin k, a' j := Finset.sum_le_sum fun j _ => by
          split_ifs <;> [exact le_rfl; exact ha'_nn j]
      _ = W := ha'_sum
  rcases eq_or_lt_of_le hp1 with rfl | hp2
  · have ha1 : prefixSum a' 1 = a' ⟨0, by omega⟩ := by
      unfold prefixSum
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro j _ hj
        have : ¬ ((j : ℕ) < 1) := fun h => hj (Fin.ext (Nat.lt_one_iff.mp h))
        simp [this]
      · simp
    have hb1 : prefixSum (padZeros k b) 1 = min sec7M W := by
      unfold prefixSum
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [padZeros, b, rZeroList]
      · intro j _ hj
        have : ¬ ((j : ℕ) < 1) := fun h => hj (Fin.ext (Nat.lt_one_iff.mp h))
        simp [this]
      · simp
    rw [hb1]
    refine le_min ?_ ha'_pref_le_W
    rw [ha1]
    dsimp only [a', sortDesc, Function.comp_apply, padZeros]
    split_ifs <;> [exact ha_le _; exact hM0]
  · have hW_le : W ≤ prefixSum (padZeros k b) p := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun j : Fin k => if (j : ℕ) < p then padZeros k b j else 0)
        (Finset.subset_univ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin k)))
        (fun j _ _ => by
          dsimp only [padZeros]
          split_ifs with _ hlt
          · exact hb_nn ⟨j.1, hlt⟩
          · exact le_rfl
          · exact le_rfl)
      have hne : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      rw [Finset.sum_pair hne] at hsub
      have h0p : (0 : ℕ) < p := by omega
      have h1p : (1 : ℕ) < p := by omega
      have hpair : (if (0 : ℕ) < p then padZeros k b ⟨0, by omega⟩ else 0) +
          (if (1 : ℕ) < p then padZeros k b ⟨1, by omega⟩ else 0) = W := by
        simp only [h0p, h1p, ↓reduceIte, padZeros, b, rZeroList, List.length_cons, List.length_nil]
        norm_num
        rcases le_total sec7M W with h | h
        · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
        · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]; ring
      exact hpair.symm.le.trans hsub
    exact ha'_pref_le_W.trans hW_le

/-! ### 3. Fixed-box envelope and worst-case rival list -/

private noncomputable def envFn (box : FixedBox) (t x : ℝ) : ℝ :=
  min (1 - t)
    (min (x * box.h + box.U - max (t - box.h) 0)
      (x * box.H + box.V - max (t - box.H) 0))

private lemma worstRivalPrefix_of_ne_zero (box : FixedBox) (t : ℝ) {k : ℕ} (hk : k ≠ 0) :
    box.worstRivalPrefix t k = envFn box t (k : ℝ) := by
  simp [FixedBox.worstRivalPrefix, hk, envFn]

private lemma worstRivalEntry_succ (box : FixedBox) (t : ℝ) (k : ℕ) :
    box.worstRivalEntry t (k + 1) =
      box.worstRivalPrefix t (k + 1) - box.worstRivalPrefix t k := by
  simp [FixedBox.worstRivalEntry]

private lemma envFn_monotone (box : FixedBox) (t : ℝ) (hh : 0 ≤ box.h) (hH : 0 ≤ box.H) :
    Monotone (envFn box t) := by
  intro x y hxy
  unfold envFn
  refine min_le_min le_rfl (min_le_min ?_ ?_)
  · linarith [mul_le_mul_of_nonneg_right hxy hh]
  · linarith [mul_le_mul_of_nonneg_right hxy hH]

private lemma envFn_midpoint (box : FixedBox) (t x : ℝ) :
    envFn box t x + envFn box t (x + 2) ≤ 2 * envFn box t (x + 1) := by
  have h1a : envFn box t x ≤ 1 - t := min_le_left _ _
  have h1b : envFn box t (x + 2) ≤ 1 - t := min_le_left _ _
  have h2a : envFn box t x ≤ x * box.h + box.U - max (t - box.h) 0 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h2b : envFn box t (x + 2) ≤ (x + 2) * box.h + box.U - max (t - box.h) 0 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h3a : envFn box t x ≤ x * box.H + box.V - max (t - box.H) 0 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h3b : envFn box t (x + 2) ≤ (x + 2) * box.H + box.V - max (t - box.H) 0 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h2eq : x * box.h + (x + 2) * box.h = 2 * ((x + 1) * box.h) := by ring
  have h3eq : x * box.H + (x + 2) * box.H = 2 * ((x + 1) * box.H) := by ring
  have hhalf : (envFn box t x + envFn box t (x + 2)) / 2 ≤ envFn box t (x + 1) := by
    change (envFn box t x + envFn box t (x + 2)) / 2 ≤
      min (1 - t)
        (min ((x + 1) * box.h + box.U - max (t - box.h) 0)
          ((x + 1) * box.H + box.V - max (t - box.H) 0))
    exact le_min (by linarith only [h1a, h1b])
      (le_min (by linarith only [h2a, h2b, h2eq]) (by linarith only [h3a, h3b, h3eq]))
  linarith only [hhalf]

private lemma rBox_majorizes_of_rivalList {ι : Type*} [Fintype ι] [DecidableEq ι]
    (box : FixedBox) (hh : 0 ≤ box.h) (hH : 0 ≤ box.H)
    {d : ι → ℝ} (hd_nn : ∀ j, 0 ≤ d j) (hd_sum : ∑ j, d j = 1)
    (hd_U : totalExcess d box.h ≤ box.U) (hd_V : totalExcess d box.H ≤ box.V)
    (i : ι)
    (hD0 : box.worstRivalPrefix (d i) 0 = 0)
    (hEntry_nn : ∀ k, 0 ≤ box.worstRivalEntry (d i) k)
    (hEntry_anti : Antitone (fun k => box.worstRivalEntry (d i) (k + 1)))
    (hEntry_zero : ∀ k, box.worstRivalLength < k → box.worstRivalEntry (d i) k = 0)
    (hrBox_sum : (box.worstRivalList (d i)).sum = 1 - d i)
    {m : ℕ} (a : Fin m → ℝ) (ha : (List.ofFn a : Multiset ℝ) = rivalList d i) :
    Majorizes
      (fun idx : Fin (box.worstRivalList (d i)).length => (box.worstRivalList (d i))[idx]) a := by
  set t := d i
  set D := box.worstRivalPrefix t
  set rBox := box.worstRivalList t
  set K := box.worstRivalLength
  let b : Fin rBox.length → ℝ := fun idx => rBox[idx]
  have hlen : rBox.length = K := by simp [rBox, K, FixedBox.worstRivalList]
  have hb_eq : ∀ idx : Fin rBox.length, b idx = box.worstRivalEntry t (idx.1 + 1) := by
    intro idx
    simp [b, rBox, FixedBox.worstRivalList]
  have ha_nn : ∀ j : Fin m, 0 ≤ a j := by
    intro j
    have hmem : a j ∈ rivalList d i := by
      rw [← ha, Multiset.mem_coe, List.mem_ofFn]
      exact ⟨j, rfl⟩
    rcases Multiset.mem_map.mp hmem with ⟨u, _, hu⟩
    exact hu ▸ hd_nn u
  have hb_nn : ∀ idx : Fin rBox.length, 0 ≤ b idx := fun idx => by
    rw [hb_eq]; exact hEntry_nn _
  have ha_sum : ∑ j : Fin m, a j = 1 - t := by
    have hs := sum_map_of_ofFn_eq_rivalList ha id
    simpa [Finset.sum_erase_eq_sub (Finset.mem_univ i), hd_sum, t] using hs
  have hb_sum : ∑ idx : Fin rBox.length, b idx = 1 - t := by
    rw [← hrBox_sum, ← List.sum_ofFn (f := b)]
    congr 1
    exact List.ofFn_getElem rBox
  have hb_anti : Antitone b := by
    intro j₁ j₂ h12
    rw [hb_eq, hb_eq]
    exact hEntry_anti h12
  refine ⟨ha_nn, hb_nn, ha_sum.trans hb_sum.symm, ?_⟩
  dsimp only
  intro p hp1 hpN
  set N := max m rBox.length
  have hmN : m ≤ N := le_max_left m _
  rw [sortDesc_eq_self_of_antitone (padZeros_antitone hb_nn hb_anti)]
  have hb_pad_eq : ∀ j : Fin N, padZeros N b j = D (j.1 + 1) - D j.1 := by
    intro j
    dsimp only [padZeros]
    by_cases hlt : (j : ℕ) < rBox.length
    · rw [dif_pos hlt, hb_eq ⟨j.1, hlt⟩, worstRivalEntry_succ]
    · rw [dif_neg hlt]
      have hgt : K < j.1 + 1 := by omega
      have hz := hEntry_zero (j.1 + 1) hgt
      rw [worstRivalEntry_succ] at hz
      exact hz.symm
  have hb_pref : prefixSum (padZeros N b) p = D p := by
    unfold prefixSum
    simp_rw [hb_pad_eq]
    rw [Fin.sum_univ_eq_sum_range (fun idx => if idx < p then D (idx + 1) - D idx else 0) N,
      ← Finset.sum_filter]
    have hfilt : (Finset.range N).filter (fun idx => idx < p) = Finset.range p := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt, Finset.sum_range_sub D p, hD0, sub_zero]
  rw [hb_pref]
  have hp0 : p ≠ 0 := by omega
  change prefixSum (sortDesc (padZeros N a)) p ≤ box.worstRivalPrefix t p
  rw [worstRivalPrefix_of_ne_zero box t hp0]
  set σ := Tuple.sort (OrderDual.toDual ∘ padZeros N a)
  set P : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => (j : ℕ) < p)
  have hP_card : P.card ≤ p := by
    calc P.card
        ≤ (Finset.range p).card := by
          refine Finset.card_le_card_of_injOn Fin.val
            (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
            (fun _ _ _ _ h => Fin.ext h)
      _ = p := Finset.card_range p
  have ha_pref : prefixSum (sortDesc (padZeros N a)) p = ∑ j ∈ P, padZeros N a (σ j) := by
    unfold prefixSum sortDesc
    rw [← Finset.sum_filter]
    rfl
  rw [ha_pref]
  have ha_pad_nn : ∀ j : Fin N, 0 ≤ padZeros N a j := by
    intro j; dsimp only [padZeros]; split_ifs <;> [exact ha_nn _; exact le_rfl]
  have hexcess_bound : ∀ (c C : ℝ), 0 ≤ c → totalExcess d c ≤ C →
      ∑ j ∈ P, padZeros N a (σ j) ≤ (p : ℝ) * c + C - max (t - c) 0 := by
    intro c C hc hC
    have hg0 : max ((0 : ℝ) - c) 0 = 0 := max_eq_right (by linarith)
    have hsum_exc : ∑ j : Fin N, max (padZeros N a (σ j) - c) 0 =
        totalExcess d c - max (t - c) 0 := by
      rw [Equiv.sum_comp σ (fun j => max (padZeros N a j - c) 0),
        sum_map_padZeros hmN a (fun x => max (x - c) 0) hg0,
        sum_map_of_ofFn_eq_rivalList ha (fun x => max (x - c) 0),
        Finset.sum_erase_eq_sub (Finset.mem_univ i)]
      rfl
    have hcard_r : (P.card : ℝ) ≤ (p : ℝ) := by exact_mod_cast hP_card
    calc ∑ j ∈ P, padZeros N a (σ j)
        ≤ ∑ j ∈ P, (c + max (padZeros N a (σ j) - c) 0) :=
          Finset.sum_le_sum fun j _ => by linarith [le_max_left (padZeros N a (σ j) - c) 0]
      _ = (P.card : ℝ) * c + ∑ j ∈ P, max (padZeros N a (σ j) - c) 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p : ℝ) * c + ∑ j : Fin N, max (padZeros N a (σ j) - c) 0 := by
          refine add_le_add (mul_le_mul_of_nonneg_right hcard_r hc) ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P)
            (fun j _ _ => le_max_right _ 0)
      _ = (p : ℝ) * c + (totalExcess d c - max (t - c) 0) := by rw [hsum_exc]
      _ ≤ (p : ℝ) * c + C - max (t - c) 0 := by linarith
  unfold envFn
  refine le_min ?_ (le_min (hexcess_bound box.h box.U hh hd_U)
    (hexcess_bound box.H box.V hH hd_V))
  calc ∑ j ∈ P, padZeros N a (σ j)
      ≤ ∑ j : Fin N, padZeros N a (σ j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P)
          (fun j _ _ => ha_pad_nn (σ j))
    _ = ∑ j : Fin N, padZeros N a j := Equiv.sum_comp σ (padZeros N a)
    _ = ∑ j : Fin m, a j := sum_map_padZeros hmN a id rfl
    _ = 1 - t := ha_sum

/-! ### 4. Equivalence transport for `meshTestPasses` and universe lift of Lemma 7.1(a) -/

private lemma uniformUnitMeasure_isProb : IsProbabilityMeasure uniformUnitMeasure := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_ <;> simp [Real.volume_Icc]

private lemma uniformUnitMeasure_noAtoms : NoAtoms uniformUnitMeasure := by
  refine ⟨fun x => ?_⟩
  unfold uniformUnitMeasure ProbabilityTheory.cond
  simp only [Measure.smul_apply, smul_eq_mul]
  have h0 : (volume.restrict (Set.Icc (0 : ℝ) 1)) {x} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton x)
  rw [h0, mul_zero]

private lemma keyMeasureWithPhantom_isProb (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasureWithPhantom V) := by
  haveI := uniformUnitMeasure_isProb
  haveI : IsProbabilityMeasure (keyMeasure V) := by dsimp [keyMeasure]; infer_instance
  dsimp [keyMeasureWithPhantom]
  infer_instance

private lemma permanentOrder_ext {V : Type*} [Fintype V] {π₁ π₂ : PermanentOrder V}
    (hr : π₁.rank = π₂.rank) (hk : π₁.keyClass = π₂.keyClass) : π₁ = π₂ := by
  cases π₁; cases π₂
  simp only at hr hk
  subst hr; subst hk; rfl

private lemma strictMono_fin_eq_id {n : ℕ} {f : Fin n → Fin n}
    (hf : StrictMono f) (hbij : Function.Bijective f) : ∀ k : Fin n, f k = k := by
  have hle : ∀ k : Fin n, (k : ℕ) ≤ (f k : ℕ) := fun k => hf.id_le k
  have hsum : ∑ k : Fin n, (k : ℕ) = ∑ k : Fin n, (f k : ℕ) :=
    (Equiv.sum_comp (Equiv.ofBijective f hbij) (fun k : Fin n => (k : ℕ))).symm
  have heq := (Finset.sum_eq_sum_iff_of_le (fun k _ => hle k)).mp hsum
  intro k
  exact Fin.ext (heq k (Finset.mem_univ k)).symm

private lemma permanentOrderOfKeys_precedes_iff {W : Type*} [Fintype W]
    {θ : W → ℝ} (hinj : Function.Injective θ) (a b : W) :
    (permanentOrderOfKeys θ).precedes a b ↔ θ a < θ b := by
  let e₀ := Fintype.equivFin W
  let f : W → Lex (ℝ × Fin (Fintype.card W)) := fun v => toLex (θ v, e₀ v)
  have hf : Function.Injective f := fun x y h =>
    e₀.injective (Prod.ext_iff.mp (ofLex.injective h)).2
  letI : LinearOrder W := LinearOrder.lift' f hf
  have h1 : (permanentOrderOfKeys θ).precedes a b ↔ a < b := by
    change (monoEquivOfFin W rfl).symm a < (monoEquivOfFin W rfl).symm b ↔ a < b
    exact (monoEquivOfFin W rfl).symm.lt_iff_lt
  rw [h1]
  change f a < f b ↔ θ a < θ b
  rw [Prod.Lex.lt_iff]
  constructor
  · rintro (h | ⟨heq, hlt⟩)
    · exact h
    · have hab := hinj heq
      subst hab
      exact (lt_irrefl _ hlt).elim
  · exact Or.inl

private def pullbackOrder {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (π : PermanentOrder W) : PermanentOrder V where
  rank := e.trans (π.rank.trans (finCongr (Fintype.card_congr e.symm)))
  keyClass := π.keyClass ∘ e
  mono := fun h => π.mono h

private lemma pullbackOrder_precedes {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (π : PermanentOrder W) (j i : V) :
    (pullbackOrder e π).precedes j i ↔ π.precedes (e j) (e i) :=
  Iff.rfl

private lemma predecessorMass_pullbackOrder {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (d : V → ℝ) (π : PermanentOrder W) (i : V) :
    predecessorMass d (pullbackOrder e π).precedes i =
      predecessorMass (d ∘ e.symm) π.precedes (e i) := by
  classical
  unfold predecessorMass
  refine Finset.sum_nbij e (fun j hj => ?_) (fun _ _ _ _ h => e.injective h)
    (fun w hw => ?_) (fun j _ => ?_)
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    exact fun h => hj (e.injective h)
  · simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    exact fun h => hw (by rw [← e.apply_symm_apply w, h])
  · by_cases h : π.precedes (e j) (e i) <;> simp [pullbackOrder_precedes, h]

private lemma stdSimplex_comp_equiv {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) :
    d ∘ e.symm ∈ stdSimplex ℝ W :=
  ⟨fun w => hd.1 (e.symm w),
    by simpa [Function.comp_def] using (Equiv.sum_comp e.symm d).trans hd.2⟩

private lemma rivalList_comp_equiv {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (d : V → ℝ) (i : V) :
    rivalList (d ∘ e.symm) (e i) = rivalList d i := by
  unfold rivalList
  have herase : (Finset.univ : Finset W).erase (e i) =
      ((Finset.univ : Finset V).erase i).map e.toEmbedding := by
    ext w
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
      Equiv.toEmbedding_apply]
    exact ⟨fun hw => ⟨e.symm w, fun h => hw (by rw [← e.apply_symm_apply w, h]),
      e.apply_symm_apply w⟩,
      fun ⟨v, hv, hvw⟩ h => hv (e.injective (hvw.trans h))⟩
  rw [herase, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun v _ => ?_
  simp

private lemma permanentOrderOfKeys_comp_equiv {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) {θ : W → ℝ} (hinj : Function.Injective θ) :
    permanentOrderOfKeys (θ ∘ e) = pullbackOrder e (permanentOrderOfKeys θ) := by
  refine permanentOrder_ext ?_ rfl
  let rk₁ := (permanentOrderOfKeys (θ ∘ e)).rank
  let rk₂ := (pullbackOrder e (permanentOrderOfKeys θ)).rank
  have hsm : StrictMono (rk₁ ∘ rk₂.symm) := by
    intro x y hxy
    set a := rk₂.symm x
    set b := rk₂.symm y
    have h1 : rk₂ a < rk₂ b := by simpa [a, b] using hxy
    have h2 : (permanentOrderOfKeys θ).precedes (e a) (e b) := h1
    have h3 : θ (e a) < θ (e b) := (permanentOrderOfKeys_precedes_iff hinj _ _).mp h2
    exact (permanentOrderOfKeys_precedes_iff (hinj.comp e.injective) a b).mpr h3
  refine Equiv.ext fun v => ?_
  have h := strictMono_fin_eq_id hsm (rk₁.bijective.comp rk₂.symm.bijective) (rk₂ v)
  simpa [rk₁, rk₂] using h

private def withPhantomCongr {V W : Type*} (e : V ≃ W) : WithPhantom V ≃ WithPhantom W where
  toFun
    | .base v => .base (e v)
    | .phantom => .phantom
  invFun
    | .base w => .base (e.symm w)
    | .phantom => .phantom
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

private def keyWithPhantomCongr {V W : Type*} (e : V ≃ W) :
    ((W → ℝ) × ℝ) ≃ᵐ ((V → ℝ) × ℝ) where
  toFun p := (p.1 ∘ e, p.2)
  invFun p := (p.1 ∘ e.symm, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun :=
    (measurable_pi_lambda _ fun v => (measurable_pi_apply (e v)).comp measurable_fst).prodMk
      measurable_snd
  measurable_invFun :=
    (measurable_pi_lambda _ fun w => (measurable_pi_apply (e.symm w)).comp measurable_fst).prodMk
      measurable_snd

private lemma measurePreserving_keyWithPhantomCongr {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) :
    MeasurePreserving (keyWithPhantomCongr e)
      (keyMeasureWithPhantom W) (keyMeasureWithPhantom V) := by
  haveI := uniformUnitMeasure_isProb
  haveI : IsProbabilityMeasure (keyMeasure W) := by dsimp [keyMeasure]; infer_instance
  haveI : IsProbabilityMeasure (keyMeasure V) := by dsimp [keyMeasure]; infer_instance
  have hmp : MeasurePreserving (fun θ : W → ℝ => θ ∘ e) (keyMeasure W) (keyMeasure V) := by
    have hm : Measurable (fun θ : W → ℝ => θ ∘ e) :=
      measurable_pi_lambda _ fun v => measurable_pi_apply (e v)
    refine ⟨hm, ?_⟩
    dsimp only [keyMeasure]
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have hpre : (fun θ : W → ℝ => θ ∘ e) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun w : W => s (e.symm w)) := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
      exact ⟨fun h w => by simpa using h (e.symm w), fun h v => by simpa using h (e v)⟩
    rw [hpre, Measure.pi_pi]
    exact Fintype.prod_equiv e.symm _ _ fun _ => rfl
  exact hmp.prod (MeasurePreserving.id _)

private lemma measurable_extendKeysWithPhantom {W : Type*} :
    Measurable (fun p : (W → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) := by
  refine measurable_pi_lambda _ fun w => ?_
  cases w with
  | base v => exact (measurable_pi_apply v).comp measurable_fst
  | phantom => exact measurable_snd

private lemma measurePreserving_extendKeys {W : Type*} [Fintype W] :
    MeasurePreserving (fun p : (W → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2)
      (keyMeasureWithPhantom W) (keyMeasure (WithPhantom W)) := by
  haveI := uniformUnitMeasure_isProb
  haveI : IsProbabilityMeasure (keyMeasure W) := by dsimp [keyMeasure]; infer_instance
  refine ⟨measurable_extendKeysWithPhantom, ?_⟩
  dsimp only [keyMeasure]
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_extendKeysWithPhantom (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (W → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun x : W => s (.base x)) ×ˢ s .phantom := by
    ext ⟨θ, θ_ph⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h; exact ⟨fun x => h (.base x), h .phantom⟩
    · rintro ⟨hb, hp⟩ w
      cases w with
      | base v => exact hb v
      | phantom => exact hp
  rw [hpre, keyMeasureWithPhantom, Measure.prod_prod, keyMeasure, Measure.pi_pi]
  rw [← Fintype.prod_equiv (WithPhantom.equivOption W).symm
    (fun o : Option W => uniformUnitMeasure (s ((WithPhantom.equivOption W).symm o)))
    (fun w => uniformUnitMeasure (s w)) (fun _ => rfl), Fintype.prod_option]
  exact mul_comm _ _

private lemma ae_injective_extendKeys {W : Type*} [Fintype W] [DecidableEq W] :
    ∀ᵐ p : (W → ℝ) × ℝ ∂keyMeasureWithPhantom W,
      Function.Injective (extendKeysWithPhantom p.1 p.2) := by
  haveI := uniformUnitMeasure_isProb
  haveI := uniformUnitMeasure_noAtoms
  haveI := keyMeasureWithPhantom_isProb W
  rw [ae_iff]
  have hsub : {p : (W → ℝ) × ℝ | ¬ Function.Injective (extendKeysWithPhantom p.1 p.2)} ⊆
      ⋃ a : WithPhantom W, ⋃ b : WithPhantom W, ⋃ _ : a ≠ b,
        {p | extendKeysWithPhantom p.1 p.2 a = extendKeysWithPhantom p.1 p.2 b} := by
    intro p hp
    simp only [Set.mem_setOf_eq, Function.Injective, not_forall] at hp
    rcases hp with ⟨a, b, hab, hne⟩
    exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hne, hab⟩⟩⟩
  refine measure_mono_null hsub
    (measure_iUnion_null fun a => measure_iUnion_null fun b => measure_iUnion_null fun hab => ?_)
  have hmp2 : MeasurePreserving (fun θ : WithPhantom W → ℝ => (θ a, θ b))
      (keyMeasure (WithPhantom W)) (uniformUnitMeasure.prod uniformUnitMeasure) := by
    have hm : Measurable (fun θ : WithPhantom W → ℝ => (θ a, θ b)) :=
      (measurable_pi_apply a).prodMk (measurable_pi_apply b)
    refine ⟨hm, (Measure.prod_eq fun s t hs ht => ?_).symm⟩
    rw [Measure.map_apply hm (hs.prod ht)]
    let F : WithPhantom W → Set ℝ := fun w => if w = a then s else if w = b then t else Set.univ
    have hpre : (fun θ : WithPhantom W → ℝ => (θ a, θ b)) ⁻¹' (s ×ˢ t) = Set.univ.pi F := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, F]
      constructor
      · rintro ⟨ha, hb⟩ w; split_ifs with h1 h2 <;> simp_all
      · intro h
        exact ⟨by simpa using h a, by simpa [hab.symm] using h b⟩
    rw [hpre, keyMeasure, Measure.pi_pi,
      ← Finset.prod_subset (Finset.subset_univ ({a, b} : Finset (WithPhantom W)))]
    · rw [Finset.prod_pair hab]; simp [F, hab.symm]
    · intro w _ hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [F, hw.1, hw.2]
  have hmp := hmp2.comp measurePreserving_extendKeys
  have hdiag : (uniformUnitMeasure.prod uniformUnitMeasure) {q : ℝ × ℝ | q.1 = q.2} = 0 := by
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    simp
  have hmeas : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  simpa [Function.comp_def, Set.preimage, hdiag] using hmp.measure_preimage hmeas.nullMeasurableSet

private lemma rivalIndicatorWithPhantom_congr {V W : Type*} [Fintype V] [Fintype W]
    {π : PermanentOrder V} {θ : V → ℝ} {θ_ph : ℝ} {A : WithPhantom V} {i : V}
    {π' : PermanentOrder W} {θ' : W → ℝ} {θ_ph' : ℝ} {A' : WithPhantom W} {i' : W}
    (h : rivalPrecedes π θ θ_ph A i ↔ rivalPrecedes π' θ' θ_ph' A' i') :
    rivalIndicatorWithPhantom π θ θ_ph A i = rivalIndicatorWithPhantom π' θ' θ_ph' A' i' := by
  unfold rivalIndicatorWithPhantom
  by_cases hc : rivalPrecedes π θ θ_ph A i
  · rw [if_pos hc, if_pos (h.mp hc)]
  · rw [if_neg hc, if_neg (fun h' => hc (h.mpr h'))]

private lemma meshTestPasses_of_equiv_pred {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W)
    {T : CostTable} {i : V} {d : V → ℝ} {fZ : ℝ → ℝ → ℝ} {b s σ : ℝ}
    (hW : meshTestPasses T (e i) (d ∘ e.symm)
      (fun π => fZ (predecessorMass (d ∘ e.symm) π.precedes (e i))) b s σ) :
    meshTestPasses T i d (fun π => fZ (predecessorMass d π.precedes i)) b s σ := by
  let ZV : PermanentOrder V → ℝ → ℝ := fun π => fZ (predecessorMass d π.precedes i)
  let ZW : PermanentOrder W → ℝ → ℝ :=
    fun π => fZ (predecessorMass (d ∘ e.symm) π.precedes (e i))
  have hZ : ∀ π : PermanentOrder W, ZV (pullbackOrder e π) = ZW π := fun π => by
    dsimp only [ZV, ZW]; rw [predecessorMass_pullbackOrder]
  intro q hq X hX ν hν B hB
  let ePh := withPhantomCongr e
  let ν' : PermanentOrder (WithPhantom W) → Measure ℝ :=
    fun πExt' => ν (pullbackOrder ePh πExt')
  have hν' : ∀ πExt', IsMeshLawFor q X (ν' πExt') := fun πExt' => hν _
  have hriv : rivalsOf (e i) = (rivalsOf i).map ePh.toEmbedding := by
    ext x
    simp only [rivalsOf, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · intro hx
      exact ⟨ePh.symm x, fun h => hx (by rw [← ePh.apply_symm_apply x, h]; rfl),
        ePh.apply_symm_apply x⟩
    · rintro ⟨a, ha, rfl⟩ h
      exact ha (ePh.injective (by simpa [ePh, withPhantomCongr] using h))
  have hB' : ePh B ∈ rivalsOf (e i) := by rw [hriv]; exact Finset.mem_map_of_mem _ hB
  have hmp := measurePreserving_keyWithPhantomCongr e
  have hemb := (keyWithPhantomCongr e).measurableEmbedding
  have hae := ae_injective_extendKeys (W := W)
  have hext_eq : ∀ (p : (W → ℝ) × ℝ),
      Function.Injective (extendKeysWithPhantom p.1 p.2) →
      extendedPermanentOrder (p.1 ∘ e) p.2 =
        pullbackOrder ePh (extendedPermanentOrder p.1 p.2) := by
    intro p hinj
    unfold extendedPermanentOrder
    have hcomp : extendKeysWithPhantom (p.1 ∘ e) p.2 =
        extendKeysWithPhantom p.1 p.2 ∘ ePh := by
      funext x; cases x <;> rfl
    rw [hcomp]
    exact permanentOrderOfKeys_comp_equiv ePh hinj
  have hbase_inj : ∀ (p : (W → ℝ) × ℝ),
      Function.Injective (extendKeysWithPhantom p.1 p.2) → Function.Injective p.1 := by
    intro p hinj x y hxy
    have := hinj (a₁ := .base x) (a₂ := .base y) hxy
    cases this; rfl
  have hZ_eq : ∀ (p : (W → ℝ) × ℝ),
      Function.Injective (extendKeysWithPhantom p.1 p.2) →
      ZV (permanentOrderOfKeys (p.1 ∘ e)) = ZW (permanentOrderOfKeys p.1) := by
    intro p hinj
    rw [permanentOrderOfKeys_comp_equiv e (hbase_inj p hinj), hZ]
  have hpred_eq : ∀ (p : (W → ℝ) × ℝ),
      Function.Injective (extendKeysWithPhantom p.1 p.2) →
      alg1PredMass d (permanentOrderOfKeys (p.1 ∘ e)) i =
        alg1PredMass (d ∘ e.symm) (permanentOrderOfKeys p.1) (e i) := by
    intro p hinj
    have hbi := hbase_inj p hinj
    unfold alg1PredMass
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hiff : (permanentOrderOfKeys (p.1 ∘ e)).rank v <
        (permanentOrderOfKeys (p.1 ∘ e)).rank i ↔
        (permanentOrderOfKeys p.1).rank (e v) < (permanentOrderOfKeys p.1).rank (e i) := by
      change (permanentOrderOfKeys (p.1 ∘ e)).precedes v i ↔
        (permanentOrderOfKeys p.1).precedes (e v) (e i)
      rw [permanentOrderOfKeys_precedes_iff (hbi.comp e.injective),
        permanentOrderOfKeys_precedes_iff hbi]
      rfl
    simp [hiff]
  have hri_eq : ∀ (p : (W → ℝ) × ℝ) (A : WithPhantom V),
      Function.Injective (extendKeysWithPhantom p.1 p.2) →
      rivalIndicatorWithPhantom (permanentOrderOfKeys (p.1 ∘ e)) (p.1 ∘ e) p.2 A i =
        rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 (ePh A) (e i) := by
    intro p A hinj
    have hbi := hbase_inj p hinj
    apply rivalIndicatorWithPhantom_congr
    cases A with
    | base j =>
      show (permanentOrderOfKeys (p.1 ∘ e)).precedes j i ↔
        (permanentOrderOfKeys p.1).precedes (e j) (e i)
      rw [permanentOrderOfKeys_precedes_iff (hbi.comp e.injective),
        permanentOrderOfKeys_precedes_iff hbi]
      rfl
    | phantom =>
      show p.2 < (p.1 ∘ e) i ↔ p.2 < p.1 (e i)
      rfl
  have hGain : lawExpectedGain ZV ν = lawExpectedGain ZW ν' := by
    unfold lawExpectedGain
    rw [← hmp.integral_comp hemb]
    refine integral_congr_ae (hae.mono fun p hinj => ?_)
    simp only [keyWithPhantomCongr, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      hZ_eq p hinj, hext_eq p hinj, ν']
  have hOld : ∀ A : WithPhantom V,
      lawRivalExpectedCost T q i ν A = lawRivalExpectedCost T q (e i) ν' (ePh A) := by
    intro A
    unfold lawRivalExpectedCost
    rw [← hmp.integral_comp hemb]
    refine integral_congr_ae (hae.mono fun p hinj => ?_)
    have hkc : (permanentOrderOfKeys (p.1 ∘ e)).keyClass i =
        (permanentOrderOfKeys p.1).keyClass (e i) := rfl
    simp only [keyWithPhantomCongr, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      hkc, hri_eq p A hinj, hext_eq p hinj, ν']
  have hsup : (rivalsOf i).sup'
        ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
        (lawRivalExpectedCost T q i ν) =
      (rivalsOf (e i)).sup'
        ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
        (lawRivalExpectedCost T q (e i) ν') := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun A hA => ?_
      rw [hOld A]
      exact Finset.le_sup' (lawRivalExpectedCost T q (e i) ν')
        (by rw [hriv]; exact Finset.mem_map_of_mem _ hA)
    · refine Finset.sup'_le _ _ fun A' hA' => ?_
      rw [hriv, Finset.mem_map] at hA'
      rcases hA' with ⟨A, hA, rfl⟩
      rw [Equiv.toEmbedding_apply, ← hOld A]
      exact Finset.le_sup' (lawRivalExpectedCost T q i ν) hA
  have hPost : lawPosteriorExpectedCost T q i d ZV ν σ B =
      lawPosteriorExpectedCost T q (e i) (d ∘ e.symm) ZW ν' σ (ePh B) := by
    unfold lawPosteriorExpectedCost
    dsimp only
    rw [← hmp.integral_comp hemb]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    refine integral_congr_ae (hae.mono fun p hinj => ?_)
    have hkc : (permanentOrderOfKeys (p.1 ∘ e)).keyClass i =
        (permanentOrderOfKeys p.1).keyClass (e i) := rfl
    simp only [keyWithPhantomCongr, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      hkc, hpred_eq p hinj, hZ_eq p hinj, hri_eq p B hinj, hext_eq p hinj, ν']
  have hres := hW q hq X hX ν' hν' (ePh B) hB'
  unfold lawTestValueWithGamma testValueFromExpWithGamma at hres ⊢
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at hres ⊢
  change 0 ≤ σ * (lawExpectedGain ZV ν - targetGamma * b) +
      (b + s) * ((rivalsOf i).sup' _ (lawRivalExpectedCost T q i ν) - T.evalBaseline q * X) -
      s * (lawPosteriorExpectedCost T q i d ZV ν σ B -
        T.evalBaseline (exposureUpdate q (d i) σ) * indepCoverageUpdate X (d i) σ)
  rw [hGain, hsup, hPost]
  exact hres

private def dOfList (t : ℝ) (l : List ℝ) : Option (Fin l.length) → ℝ
  | none => t
  | some idx => l[idx]

private lemma meshTestPasses_dOfList_congr {T : CostTable} {t : ℝ} {L₁ L₂ : List ℝ}
    (hL : L₁ = L₂)
    {D₁ : Option (Fin L₁.length) → ℝ} {D₂ : Option (Fin L₂.length) → ℝ}
    (hD₁ : ∀ x, D₁ x = dOfList t L₁ x) (hD₂ : ∀ x, D₂ x = dOfList t L₂ x)
    {fZ₁ fZ₂ : ℝ → ℝ → ℝ} (hfZ : fZ₁ = fZ₂) {b s σ : ℝ}
    (h : meshTestPasses T (none : Option (Fin L₁.length)) D₁
      (fun π => fZ₁ (predecessorMass D₁ π.precedes none)) b s σ) :
    meshTestPasses T (none : Option (Fin L₂.length)) D₂
      (fun π => fZ₂ (predecessorMass D₂ π.precedes none)) b s σ := by
  have h1 : D₁ = dOfList t L₁ := funext hD₁
  have h2 : D₂ = dOfList t L₂ := funext hD₂
  subst h1; subst h2; subst hL; subst hfZ
  exact h

private lemma lem71_a_lift.{u_l71, u} (h_lem_7_1 : S_lem_7_1.{u_l71})
    {T : CostTable} (hT : T.Valid)
    {V : Type u} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V)
    {i : V} (hi : 0 < d i)
    {rStar : List ℝ} (hr : IsRivalList (1 - d i) (rStar : Multiset ℝ))
    (hmaj : ∀ {m : ℕ} (a : Fin m → ℝ), (List.ofFn a : Multiset ℝ) = rivalList d i →
      Majorizes (fun k : Fin rStar.length => rStar[k]) a)
    {pf : ℝ → Bool} (hpf : ∀ x, pf x = true ↔ 0 < x)
    {D : Option (Fin (rStar.filter pf).length) → ℝ}
    (hD : ∀ x, D x = dOfList (d i) (rStar.filter pf) x)
    {η : ℝ} (hη : ValidSmoothingParam (d i) η)
    {b s : ℝ} (hbs : ValidBenchmarkCoeffs b s)
    (hpass : meshTestPasses T (none : Option (Fin (rStar.filter pf).length)) D
      (fun πStar => smoothedControl (d i) (predecessorMass D πStar.precedes none) η) b s 1) :
    meshTestPasses T i d
      (fun π => smoothedControl (d i) (predecessorMass d π.precedes i) η) b s 1 := by
  let W : Type u_l71 := ULift.{u_l71} (Fin (Fintype.card V))
  let e : V ≃ W := (Fintype.equivFin V).trans Equiv.ulift.symm
  have hdi' : (d ∘ e.symm) (e i) = d i := by simp
  have hd' : d ∘ e.symm ∈ stdSimplex ℝ W := stdSimplex_comp_equiv e hd
  have hi' : 0 < (d ∘ e.symm) (e i) := by rwa [hdi']
  have hr' : IsRivalList (1 - (d ∘ e.symm) (e i)) (rStar : Multiset ℝ) := by rwa [hdi']
  have hmaj' : ∀ {m : ℕ} (a : Fin m → ℝ),
      (List.ofFn a : Multiset ℝ) = rivalList (d ∘ e.symm) (e i) →
      Majorizes (fun k : Fin rStar.length => rStar[k]) a :=
    fun a ha => hmaj a (ha.trans (rivalList_comp_equiv e d i))
  have hA := (h_lem_7_1 T hT (d ∘ e.symm) hd' (e i) hi' rStar hr' hmaj').1
  have hη' : ValidSmoothingParam ((d ∘ e.symm) (e i)) η := by rwa [hdi']
  have hW := hA η hη' b s hbs ?_
  · rw [hdi'] at hW
    exact meshTestPasses_of_equiv_pred e (fZ := fun x => smoothedControl (d i) x η) hW
  · refine meshTestPasses_dOfList_congr
      (fZ₁ := fun x => smoothedControl (d i) x η)
      (fZ₂ := fun x => smoothedControl ((d ∘ e.symm) (e i)) x η)
      ?_ hD ?_ ?_ hpass
    · congr 1
      funext x
      exact Bool.eq_iff_iff.mpr ((hpf x).trans (by simp))
    · intro x
      cases x with
      | none => simp [dOfList]
      | some k => rfl
    · rw [hdi']

private lemma meshTestPasses_cont_interp {V : Type*} [Fintype V] [DecidableEq V]
    {T : CostTable} {i : V} {d : V → ℝ} {Z : PermanentOrder V → ℝ → ℝ}
    {b₀ b b₁ σ : ℝ} (h0b : b₀ ≤ b) (hb1 : b ≤ b₁)
    (h0 : meshTestPasses T i d Z b₀ (1 - b₀) σ)
    (h1 : meshTestPasses T i d Z b₁ (1 - b₁) σ) :
    meshTestPasses T i d Z b (1 - b) σ := by
  by_cases heq : b₀ = b₁
  · have : b = b₀ := by linarith
    rwa [this]
  · have hpos : 0 < b₁ - b₀ := by linarith [lt_of_le_of_ne (h0b.trans hb1) heq]
    intro q hq X hX ν hν B hB
    have hp0 := h0 q hq X hX ν hν B hB
    have hp1 := h1 q hq X hX ν hν B hB
    simp only [lawTestValueWithGamma, testValueFromExpWithGamma] at hp0 hp1 ⊢
    have hne : (rivalsOf i).Nonempty :=
      ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
    let G := lawExpectedGain Z ν
    let C1 := (rivalsOf i).sup' hne (fun A => lawRivalExpectedCost T q i ν A) -
      T.evalBaseline q * X
    let C2 := lawPosteriorExpectedCost T q i d Z ν σ B -
      T.evalBaseline (exposureUpdate q (d i) σ) * indepCoverageUpdate X (d i) σ
    have hcomb : (b₁ - b₀) * (σ * (G - targetGamma * b) + (b + (1 - b)) * C1 - (1 - b) * C2) =
        (b₁ - b) * (σ * (G - targetGamma * b₀) + (b₀ + (1 - b₀)) * C1 - (1 - b₀) * C2) +
        (b - b₀) * (σ * (G - targetGamma * b₁) + (b₁ + (1 - b₁)) * C1 - (1 - b₁) * C2) := by
      ring
    have hnn : 0 ≤ (b₁ - b₀) *
        (σ * (G - targetGamma * b) + (b + (1 - b)) * C1 - (1 - b) * C2) := by
      rw [hcomb]
      exact add_nonneg (mul_nonneg (by linarith) hp0) (mul_nonneg (by linarith) hp1)
    exact nonneg_of_mul_nonneg_right hnn hpos

/-! ### 5. Main proof -/

private noncomputable def posPred : ℝ → Bool :=
  open Classical in fun x => decide (0 < x)

private lemma posPred_iff (x : ℝ) : posPred x = true ↔ 0 < x := by
  simp [posPred]

private lemma meshTestPasses_congr_Z {V : Type*} [Fintype V] [DecidableEq V]
    {T : CostTable} {i : V} {d : V → ℝ}
    {Z₁ Z₂ : PermanentOrder V → ℝ → ℝ} (hZ : ∀ π, Z₁ π = Z₂ π)
    {b s σ : ℝ} (h : meshTestPasses T i d Z₁ b s σ) :
    meshTestPasses T i d Z₂ b s σ := by
  have hEq : Z₁ = Z₂ := funext hZ
  subst hEq
  exact h

private lemma lem71_a_sec7.{u_l71, u} (h_lem_7_1 : S_lem_7_1.{u_l71})
    {T : CostTable} (hT : T.Valid)
    {V : Type u} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V)
    {i : V} {t : ℝ} (ht : d i = t) (hi : 0 < t)
    {rStar : List ℝ} (hr : IsRivalList (1 - t) (rStar : Multiset ℝ))
    (hmaj : ∀ {m : ℕ} (a : Fin m → ℝ), (List.ofFn a : Multiset ℝ) = rivalList d i →
      Majorizes (fun k : Fin rStar.length => rStar[k]) a)
    {L : List ℝ} (hL : L = rStar.filter posPred)
    {D : Option (Fin L.length) → ℝ}
    (hD : ∀ x, D x = dOfList t L x)
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hpass : meshTestPasses T (none : Option (Fin L.length)) D
      (fun πStar => sec7Control t (predecessorMass D πStar.precedes none)) b (1 - b) 1) :
    meshTestPasses T i d
      (fun π => sec7Control t (predecessorMass d π.precedes i)) b (1 - b) 1 := by
  subst ht
  have hpass' : meshTestPasses T (none : Option (Fin (rStar.filter posPred).length))
      (dOfList (d i) (rStar.filter posPred))
      (fun πStar => smoothedControl (d i)
        (predecessorMass (dOfList (d i) (rStar.filter posPred)) πStar.precedes none)
        (sec7Eta (d i))) b (1 - b) 1 :=
    meshTestPasses_dOfList_congr hL hD (fun _ => rfl)
      (fZ₁ := fun x => sec7Control (d i) x)
      (fZ₂ := fun x => smoothedControl (d i) x (sec7Eta (d i)))
      rfl hpass
  have hres := lem71_a_lift h_lem_7_1 hT hd hi hr hmaj posPred_iff (fun _ => rfl)
    (validSmoothingParam_sec7Eta (d i)) ⟨hb0, hb1, sub_nonneg.mpr hb1, le_rfl⟩ hpass'
  exact meshTestPasses_congr_Z (fun _ => rfl) hres

private lemma r0_majorizes_rivalList {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd_nn : ∀ j, 0 ≤ d j) (hd_sum : ∑ j, d j = 1) (hd_M : ∀ j, d j ≤ sec7M)
    (i : ι) (hi : 0 < d i) (h1t_nn : 0 ≤ 1 - d i)
    {m : ℕ} (a : Fin m → ℝ) (ha : (List.ofFn a : Multiset ℝ) = rivalList d i) :
    Majorizes (fun idx : Fin (rZeroList (1 - d i)).length => (rZeroList (1 - d i))[idx]) a := by
  have ha_nn : ∀ j : Fin m, 0 ≤ a j := by
    intro j
    have hmem : a j ∈ rivalList d i := by
      rw [← ha, Multiset.mem_coe, List.mem_ofFn]; exact ⟨j, rfl⟩
    rcases Multiset.mem_map.mp hmem with ⟨u, _, hu⟩
    exact hu ▸ hd_nn u
  have ha_le : ∀ j : Fin m, a j ≤ sec7M := by
    intro j
    have hmem : a j ∈ rivalList d i := by
      rw [← ha, Multiset.mem_coe, List.mem_ofFn]; exact ⟨j, rfl⟩
    rcases Multiset.mem_map.mp hmem with ⟨u, _, hu⟩
    exact hu ▸ hd_M u
  have ha_sum : ∑ j : Fin m, a j = 1 - d i := by
    have hs := sum_map_of_ofFn_eq_rivalList ha id
    simpa [Finset.sum_erase_eq_sub (Finset.mem_univ i), hd_sum] using hs
  exact rZeroList_majorizes h1t_nn (by linarith only [hi]) a ha_nn ha_le ha_sum

private lemma fixedBox_envelope_props {ι : Type*} [Fintype ι] [DecidableEq ι]
    (box : FixedBox) (hbox : box.Valid) (hh : 0 < box.h)
    (d : ι → ℝ) (hd : d ∈ box.region ι)
    (i : ι) (hi : 0 < d i) :
    box.worstRivalPrefix (d i) 0 = 0 ∧
    0 ≤ min (1 - d i)
      (min (box.U - max (d i - box.h) 0) (box.V - max (d i - box.H) 0)) ∧
    Monotone (box.worstRivalPrefix (d i)) ∧
    (∀ k : ℕ, box.worstRivalPrefix (d i) (k + 2) - box.worstRivalPrefix (d i) (k + 1) ≤
      box.worstRivalPrefix (d i) (k + 1) - box.worstRivalPrefix (d i) k) ∧
    (∀ k : ℕ, 0 ≤ box.worstRivalEntry (d i) k) ∧
    Antitone (fun k : ℕ => box.worstRivalEntry (d i) (k + 1)) ∧
    (∀ k : ℕ, box.worstRivalLength ≤ k → box.worstRivalPrefix (d i) k = 1 - d i) ∧
    (∀ k : ℕ, box.worstRivalLength < k → box.worstRivalEntry (d i) k = 0) ∧
    (∀ x ∈ box.worstRivalList (d i), 0 ≤ x) ∧
    (box.worstRivalList (d i)).Pairwise (· ≥ ·) ∧
    (box.worstRivalList (d i)).sum = 1 - d i ∧
    (∀ {m : ℕ} (a : Fin m → ℝ), (List.ofFn a : Multiset ℝ) = rivalList d i →
      Majorizes
        (fun idx : Fin (box.worstRivalList (d i)).length => (box.worstRivalList (d i))[idx]) a) ∧
    0 ≤ 1 - d i := by
  rcases hbox with ⟨hh0, hhHm, hHmH, _, _⟩
  have hhH : box.h ≤ box.H := hhHm.trans hHmH
  have hH0 : 0 ≤ box.H := hh0.trans hhH
  rcases hd with ⟨hd_simp, _, _, hd_U, hd_V, _⟩
  have hd_nn : ∀ j, 0 ≤ d j := hd_simp.1
  have hd_sum : ∑ j, d j = 1 := hd_simp.2
  set t : ℝ := d i
  set D : ℕ → ℝ := box.worstRivalPrefix t
  set rBox : List ℝ := box.worstRivalList t
  have hD0 : D 0 = 0 := by simp [D, FixedBox.worstRivalPrefix]
  have h1t_nn : 0 ≤ 1 - t := by
    have hs : 1 - t = ∑ j ∈ (Finset.univ : Finset ι).erase i, d j := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hd_sum]
    rw [hs]
    exact Finset.sum_nonneg fun j _ => hd_nn j
  have hU_rem : 0 ≤ box.U - max (t - box.h) 0 := by
    have hnn : 0 ≤ ∑ j ∈ (Finset.univ : Finset ι).erase i, max (d j - box.h) 0 :=
      Finset.sum_nonneg fun j _ => le_max_right _ 0
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)] at hnn
    have hU' : ∑ j : ι, max (d j - box.h) 0 ≤ box.U := hd_U
    linarith
  have hV_rem : 0 ≤ box.V - max (t - box.H) 0 := by
    have hnn : 0 ≤ ∑ j ∈ (Finset.univ : Finset ι).erase i, max (d j - box.H) 0 :=
      Finset.sum_nonneg fun j _ => le_max_right _ 0
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)] at hnn
    have hV' : ∑ j : ι, max (d j - box.H) 0 ≤ box.V := hd_V
    linarith
  have hmin0 : 0 ≤ min (1 - t) (min (box.U - max (t - box.h) 0) (box.V - max (t - box.H) 0)) :=
    le_min h1t_nn (le_min hU_rem hV_rem)
  have henv0 : 0 ≤ envFn box t 0 := by
    simpa [envFn] using hmin0
  have hD_le_env : ∀ k : ℕ, D k ≤ envFn box t (k : ℝ) := by
    intro k
    cases k with
    | zero => simpa [hD0] using henv0
    | succ m => exact (worstRivalPrefix_of_ne_zero box t (Nat.succ_ne_zero m)).le
  have hD_mono : Monotone D := by
    refine monotone_nat_of_le_succ fun k => ?_
    calc D k ≤ envFn box t (k : ℝ) := hD_le_env k
      _ ≤ envFn box t ((k + 1 : ℕ) : ℝ) :=
          envFn_monotone box t hh0 hH0 (by exact_mod_cast Nat.le_succ k)
      _ = D (k + 1) := (worstRivalPrefix_of_ne_zero box t (Nat.succ_ne_zero k)).symm
  have hD_conc : ∀ k : ℕ, D (k + 2) - D (k + 1) ≤ D (k + 1) - D k := by
    intro k
    have hk := hD_le_env k
    have hk1 : D (k + 1) = envFn box t ((k : ℝ) + 1) := by
      rw [show D (k + 1) = envFn box t ((k + 1 : ℕ) : ℝ) from
        worstRivalPrefix_of_ne_zero box t (Nat.succ_ne_zero k)]
      push_cast; rfl
    have hk2 : D (k + 2) = envFn box t ((k : ℝ) + 2) := by
      rw [show D (k + 2) = envFn box t ((k + 2 : ℕ) : ℝ) from
        worstRivalPrefix_of_ne_zero box t (Nat.succ_ne_zero (k + 1))]
      push_cast; rfl
    have hmid := envFn_midpoint box t (k : ℝ)
    linarith
  have hEntry_nn : ∀ k : ℕ, 0 ≤ box.worstRivalEntry t k := by
    intro k
    cases k with
    | zero => simp [FixedBox.worstRivalEntry]
    | succ m =>
      rw [worstRivalEntry_succ]
      exact sub_nonneg.mpr (hD_mono (Nat.le_succ m))
  have hEntry_anti : Antitone (fun k : ℕ => box.worstRivalEntry t (k + 1)) := by
    refine antitone_nat_of_succ_le fun k => ?_
    simp only [worstRivalEntry_succ]
    exact hD_conc k
  have hD_stab : ∀ k : ℕ, box.worstRivalLength ≤ k → D k = 1 - t := by
    intro k hk
    have hk1 : 1 ≤ k := (le_max_left 1 _).trans hk
    have hk0 : k ≠ 0 := by omega
    have hceil_le : Nat.ceil ((1 - min 0 (min box.U box.V)) / box.h) ≤ k :=
      ((le_max_left _ _).trans (le_max_right 1 _)).trans hk
    have hdiv_le : (1 - min 0 (min box.U box.V)) / box.h ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
    have h1_le_num : (1 : ℝ) ≤ 1 - min 0 (min box.U box.V) := by
      linarith [min_le_left (0 : ℝ) (min box.U box.V)]
    have hkh : 1 ≤ (k : ℝ) * box.h :=
      h1_le_num.trans ((div_le_iff₀ hh).mp hdiv_le)
    have hkH : (k : ℝ) * box.h ≤ (k : ℝ) * box.H :=
      mul_le_mul_of_nonneg_left hhH (Nat.cast_nonneg k)
    change box.worstRivalPrefix t k = 1 - t
    rw [worstRivalPrefix_of_ne_zero box t hk0, envFn]
    exact min_eq_left (le_min (by linarith) (by linarith))
  have hEntry_zero : ∀ k : ℕ, box.worstRivalLength < k → box.worstRivalEntry t k = 0 := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    simp only [FixedBox.worstRivalEntry, hk0, ↓reduceIte]
    change D k - D (k - 1) = 0
    rw [hD_stab k hk.le, hD_stab (k - 1) (by omega), sub_self]
  have hrBox_nn : ∀ x ∈ rBox, 0 ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨idx, _, rfl⟩
    exact hEntry_nn (idx + 1)
  have hrBox_pw : rBox.Pairwise (· ≥ ·) := by
    dsimp only [rBox, FixedBox.worstRivalList]
    rw [List.pairwise_map]
    exact (List.pairwise_lt_range).imp fun hlt => hEntry_anti hlt.le
  have hrBox_sum : rBox.sum = 1 - t := by
    have hmap : rBox.sum =
        ∑ idx ∈ Finset.range box.worstRivalLength, (D (idx + 1) - D idx) := by
      dsimp only [rBox, FixedBox.worstRivalList]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_range]
      change ∑ idx ∈ Finset.range box.worstRivalLength, box.worstRivalEntry t (idx + 1) = _
      exact Finset.sum_congr rfl fun idx _ => worstRivalEntry_succ box t idx
    rw [hmap, Finset.sum_range_sub D box.worstRivalLength,
      hD_stab box.worstRivalLength le_rfl, hD0, sub_zero]
  have hrBox_maj_all : ∀ {m : ℕ} (a : Fin m → ℝ),
      (List.ofFn a : Multiset ℝ) = rivalList d i →
      Majorizes (fun idx : Fin rBox.length => rBox[idx]) a :=
    fun a ha => rBox_majorizes_of_rivalList box hh0 hH0 hd_nn hd_sum hd_U hd_V i
      hD0 hEntry_nn hEntry_anti hEntry_zero hrBox_sum a ha
  exact ⟨hD0, hmin0, hD_mono, hD_conc, hEntry_nn, hEntry_anti, hD_stab, hEntry_zero,
    hrBox_nn, hrBox_pw, hrBox_sum, hrBox_maj_all, h1t_nn⟩

private theorem main_proof.{u_l71, u} (h_lem_7_1 : S_lem_7_1.{u_l71}) :
    S_clm_fixed_box_worst_rival.{u} := by
  unfold S_clm_fixed_box_worst_rival
  intro ι _ _ box hbox hh d hd i hi t D rBox
  obtain ⟨hD0, hmin0, hD_mono, hD_conc, hEntry_nn, hEntry_anti, hD_stab, hEntry_zero,
    hrBox_nn, hrBox_pw, hrBox_sum, hrBox_maj_all, h1t_nn⟩ :=
    fixedBox_envelope_props box hbox hh d hd i hi
  have hrBox_maj_equiv : ∀ {m : ℕ} (e : Fin m ≃ {j : ι // j ≠ i}),
      Majorizes (fun idx : Fin rBox.length => rBox[idx]) (fun j : Fin m => d (e j).1) :=
    fun e => hrBox_maj_all _ (ofFn_equiv_eq_rivalList d i e)
  refine ⟨hD0, hmin0, hD_mono, hD_conc, hEntry_nn, hEntry_anti, hD_stab, hEntry_zero,
    hrBox_nn, hrBox_pw, hrBox_sum, hrBox_maj_equiv, ?_⟩
  intro T hT rBoxPos dBox
  have hd_simp : d ∈ stdSimplex ℝ ι := hd.1
  have hd_M : ∀ j, d j ≤ sec7M := hd.2.1
  have ht_pos : 0 < t := hi
  have hprice_nn : 0 ≤ box.priceCurve t := by
    have hδ : 0 ≤ sec7Delta := by rw [sec7Delta_eq]; norm_num
    exact (mul_nonneg hδ ht_pos.le).trans (le_max_left _ _)
  have hrBox_rival : IsRivalList (1 - t) (rBox : Multiset ℝ) :=
    ⟨fun x hx => hrBox_nn x (Multiset.mem_coe.mp hx), (Multiset.sum_coe rBox).trans hrBox_sum⟩
  have hrBoxPos_eq : rBoxPos = rBox.filter posPred := by
    dsimp only [rBoxPos]
    exact congrArg rBox.filter (funext fun x => Bool.eq_iff_iff.mpr (by simp [posPred]))
  have hdBox_eq : ∀ x, dBox x = dOfList t rBoxPos x := by
    intro x; cases x <;> rfl
  have hpart1 : ∀ b : ℝ, box.priceCurve t ≤ b → b ≤ 1 →
      meshTestPasses T (none : Option (Fin rBoxPos.length)) dBox
        (fun π => sec7Control t (predecessorMass dBox π.precedes none))
        b (1 - b) 1 →
      meshTestPasses T i d
        (fun π => sec7Control t (predecessorMass d π.precedes i))
        b (1 - b) 1 := fun b hBb hb1 hpass =>
    lem71_a_sec7 h_lem_7_1 hT hd_simp (t := t) rfl ht_pos
      (rStar := rBox) hrBox_rival hrBox_maj_all
      (L := rBoxPos) hrBoxPos_eq (D := dBox) hdBox_eq
      (hprice_nn.trans hBb) hb1 hpass
  refine ⟨hpart1, ?_⟩
  intro r0 r0Pos d0 h0_pass hκB b hBb hb1 hb_pass bMid hbMid
  have hκ_nn : 0 ≤ sec7Kappa t * t := mul_nonneg (sec7Kappa_nonneg t) ht_pos.le
  have hκ_le_1 : sec7Kappa t * t ≤ 1 := (hκB.trans hBb).trans hb1
  have hr0_rival : IsRivalList (1 - t) (r0 : Multiset ℝ) :=
    isRivalList_rZeroList h1t_nn
  have hr0_maj : ∀ {m : ℕ} (a : Fin m → ℝ),
      (List.ofFn a : Multiset ℝ) = rivalList d i →
      Majorizes (fun idx : Fin r0.length => r0[idx]) a :=
    r0_majorizes_rivalList hd_simp.1 hd_simp.2 hd_M i hi h1t_nn
  have hr0Pos_eq : r0Pos = r0.filter posPred := by
    dsimp only [r0Pos]
    exact congrArg r0.filter (funext fun x => Bool.eq_iff_iff.mpr (by simp [posPred]))
  have hd0_eq : ∀ x, d0 x = dOfList t r0Pos x := by
    intro x; cases x <;> rfl
  have h0_pass_sec7 :
      meshTestPasses T (none : Option (Fin r0Pos.length)) d0
        (fun π => sec7Control t (predecessorMass d0 π.precedes none))
        (sec7Kappa t * t) (1 - sec7Kappa t * t) 1 :=
    meshTestPasses_congr_Z
      (fun π => (sec7Control_eq_basicControl_on_r0
        (L := r0Pos) (D := d0)
        (fun x hx => (List.mem_filter.mp hx).1)
        (fun _ => rfl)
        π.precedes).symm)
      h0_pass
  have h_low : meshTestPasses T i d
      (fun π => sec7Control t (predecessorMass d π.precedes i))
      (sec7Kappa t * t) (1 - sec7Kappa t * t) 1 :=
    lem71_a_sec7 h_lem_7_1 hT hd_simp (t := t) rfl ht_pos
      (rStar := r0) hr0_rival hr0_maj
      (L := r0Pos) hr0Pos_eq (D := d0) hd0_eq
      hκ_nn hκ_le_1 h0_pass_sec7
  have h_high : meshTestPasses T i d
      (fun π => sec7Control t (predecessorMass d π.precedes i))
      b (1 - b) 1 :=
    hpart1 b hBb hb1 hb_pass
  exact meshTestPasses_cont_interp hbMid.1 hbMid.2 h_low h_high

end UL.Proof_clm_fixed_box_worst_rival

namespace UL

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_fixed_box_worst_rival (h_cit_t2 : S_cit_t2) (h_rem_5_5 : S_rem_5_5) (h_lem_7_1 : S_lem_7_1) (h_clm_all_vertices_small : S_clm_all_vertices_small) : S_clm_fixed_box_worst_rival := by
  exact Proof_clm_fixed_box_worst_rival.main_proof h_lem_7_1

end UL
