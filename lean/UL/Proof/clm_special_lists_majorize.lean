import UL.Stmt.clm_special_lists_majorize
import UL.Stmt.cit_t2
set_option autoImplicit false

namespace UL

private lemma sortDesc_antitone {k : ℕ} (v : Fin k → ℝ) : Antitone (sortDesc v) := by
  intro i j hij
  exact OrderDual.toDual_le_toDual.mp (Tuple.monotone_sort (OrderDual.toDual ∘ v) hij)

private lemma sum_padZeros {k m : ℕ} (hk : m ≤ k) (v : Fin m → ℝ) :
    ∑ j : Fin k, padZeros k v j = ∑ i : Fin m, v i := by
  symm
  calc ∑ i : Fin m, v i
      = ∑ i : Fin m, padZeros k v (Fin.castLEEmb hk i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [padZeros, dif_pos i.isLt]
    _ = ∑ j ∈ Finset.univ.map (Fin.castLEEmb hk), padZeros k v j := by
        rw [Finset.sum_map]
    _ = ∑ j : Fin k, padZeros k v j := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        have hnot : ¬ ((j : ℕ) < m) := by
          intro hlt
          exact hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [padZeros, hnot]

private lemma sum_sortDesc {k : ℕ} (v : Fin k → ℝ) :
    ∑ j : Fin k, sortDesc v j = ∑ j : Fin k, v j :=
  Equiv.sum_comp (Tuple.sort (OrderDual.toDual ∘ v)) v

private lemma prefixSum_le_sum {k : ℕ} {v : Fin k → ℝ} (hv : ∀ j, 0 ≤ v j) (p : ℕ) :
    prefixSum v p ≤ ∑ j : Fin k, v j := by
  refine Finset.sum_le_sum fun j _ => ?_
  dsimp only
  split_ifs
  · exact le_rfl
  · exact hv j

private lemma prefixSum_one {k : ℕ} (hk : 0 < k) (v : Fin k → ℝ) :
    prefixSum v 1 = v ⟨0, hk⟩ := by
  unfold prefixSum
  rw [Finset.sum_eq_single ⟨0, hk⟩]
  · simp
  · intro j _ hj
    have hj0 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    simp [Nat.not_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hj0))]
  · simp

private lemma single_le_prefixSum {k : ℕ} {v : Fin k → ℝ} (hv : ∀ j, 0 ≤ v j)
    {p : ℕ} {i : Fin k} (hi : (i : ℕ) < p) :
    v i ≤ prefixSum v p := by
  unfold prefixSum
  have h0 : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      0 ≤ (if (j : ℕ) < p then v j else 0) := by
    intro j _
    split_ifs
    · exact hv j
    · exact le_rfl
  simpa [hi] using Finset.single_le_sum h0 (Finset.mem_univ i)

private lemma two_le_prefixSum {k : ℕ} {v : Fin k → ℝ} (hv : ∀ j, 0 ≤ v j)
    {p : ℕ} {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) (hi₁ : (i₁ : ℕ) < p) (hi₂ : (i₂ : ℕ) < p) :
    v i₁ + v i₂ ≤ prefixSum v p := by
  unfold prefixSum
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun j : Fin k => if (j : ℕ) < p then v j else 0)
    (Finset.subset_univ ({i₁, i₂} : Finset (Fin k)))
    (fun j _ _ => by dsimp only; split_ifs; exact hv j; exact le_rfl)
  rw [Finset.sum_pair hne] at hsub
  simpa [hi₁, hi₂] using hsub

private lemma single_rival_majorizes_fin {m : ℕ} (W : ℝ) (a : Fin m → ℝ)
    (ha_nn : ∀ i, 0 ≤ a i) (ha_sum : ∑ i, a i = W) :
    Majorizes (fun _ : Fin 1 => W) a := by
  have hW : 0 ≤ W := ha_sum ▸ Finset.sum_nonneg fun i _ => ha_nn i
  refine ⟨ha_nn, fun _ => hW, by simpa using ha_sum, ?_⟩
  dsimp only
  intro p hp _
  set k := max m 1
  have hk1 : 1 ≤ k := le_max_right m 1
  have hk0 : 0 < k := hk1
  let a' := sortDesc (padZeros k a)
  let b' := sortDesc (padZeros k (fun _ : Fin 1 => W))
  have ha'_nn : ∀ j, 0 ≤ a' j := by
    intro j
    dsimp [a', sortDesc, padZeros]
    split_ifs <;> [exact ha_nn _; exact le_rfl]
  have hb'_nn : ∀ j, 0 ≤ b' j := by
    intro j
    dsimp [b', sortDesc, padZeros]
    split_ifs <;> [exact hW; exact le_rfl]
  have ha_le_W : prefixSum a' p ≤ W := by
    calc prefixSum a' p
        ≤ ∑ j : Fin k, a' j := prefixSum_le_sum ha'_nn p
      _ = ∑ j : Fin k, padZeros k a j := sum_sortDesc _
      _ = ∑ i : Fin m, a i := sum_padZeros (le_max_left m 1) a
      _ = W := ha_sum
  have hW_le_b : W ≤ prefixSum b' p := by
    let σ := Tuple.sort (OrderDual.toDual ∘ padZeros k (fun _ : Fin 1 => W))
    let idx : Fin k := σ.symm ⟨0, hk0⟩
    have hidx : b' idx = W := by
      simp [b', sortDesc, idx, σ, padZeros]
    have hb0 : W ≤ b' ⟨0, hk0⟩ := by
      rw [← hidx]
      exact sortDesc_antitone _ (Fin.mk_le_mk.mpr (Nat.zero_le _))
    exact hb0.trans (single_le_prefixSum hb'_nn hp)
  exact ha_le_W.trans hW_le_b

private lemma r0_majorizes_fin {m : ℕ} (M W : ℝ) (hM : 0 ≤ M) (a : Fin m → ℝ)
    (ha_nn : ∀ i, 0 ≤ a i) (ha_le : ∀ i, a i ≤ M) (ha_sum : ∑ i, a i = W) :
    Majorizes ![min M W, max (W - M) 0] a := by
  have hW : 0 ≤ W := ha_sum ▸ Finset.sum_nonneg fun i _ => ha_nn i
  have hr0_nn : ∀ j : Fin 2, 0 ≤ (![min M W, max (W - M) 0] : Fin 2 → ℝ) j := by
    intro j
    fin_cases j
    · exact le_min hM hW
    · exact le_max_right _ _
  have hr0_sum : ∑ j : Fin 2, (![min M W, max (W - M) 0] : Fin 2 → ℝ) j = W := by
    rw [Fin.sum_univ_two]
    cases le_total M W with
    | inl h => simp [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    | inr h => simp [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]
  refine ⟨ha_nn, hr0_nn, ha_sum.trans hr0_sum.symm, ?_⟩
  dsimp only
  intro p hp _
  set k := max m 2
  have hk2 : 2 ≤ k := le_max_right m 2
  let a' := sortDesc (padZeros k a)
  let b' := sortDesc (padZeros k ![min M W, max (W - M) 0])
  have ha'_nn : ∀ j, 0 ≤ a' j := by
    intro j
    dsimp [a', sortDesc, padZeros]
    split_ifs <;> [exact ha_nn _; exact le_rfl]
  have hb'_nn : ∀ j, 0 ≤ b' j := by
    intro j
    dsimp [b', sortDesc, padZeros]
    split_ifs <;> [exact hr0_nn _; exact le_rfl]
  rcases eq_or_lt_of_le hp with rfl | hp2
  · rw [prefixSum_one (by omega) a', prefixSum_one (by omega) b']
    have ha0_le_M : a' ⟨0, by omega⟩ ≤ M := by
      dsimp [a', sortDesc, padZeros]
      split_ifs <;> [exact ha_le _; exact hM]
    have ha0_le_W : a' ⟨0, by omega⟩ ≤ W := by
      calc a' ⟨0, by omega⟩
          ≤ ∑ j : Fin k, a' j := Finset.single_le_sum (fun j _ => ha'_nn j) (Finset.mem_univ _)
        _ = ∑ j : Fin k, padZeros k a j := sum_sortDesc _
        _ = ∑ i : Fin m, a i := sum_padZeros (le_max_left m 2) a
        _ = W := ha_sum
    have hmin_le_b0 : min M W ≤ b' ⟨0, by omega⟩ := by
      let σ := Tuple.sort (OrderDual.toDual ∘ padZeros k ![min M W, max (W - M) 0])
      let idx : Fin k := σ.symm ⟨0, by omega⟩
      have hidx : b' idx = min M W := by
        simp [b', sortDesc, idx, σ, padZeros]
      rw [← hidx]
      exact sortDesc_antitone _ (Fin.mk_le_mk.mpr (Nat.zero_le _))
    exact (le_min ha0_le_M ha0_le_W).trans hmin_le_b0
  · have ha_le_W : prefixSum a' p ≤ W := by
      calc prefixSum a' p
          ≤ ∑ j : Fin k, a' j := prefixSum_le_sum ha'_nn p
        _ = ∑ j : Fin k, padZeros k a j := sum_sortDesc _
        _ = ∑ i : Fin m, a i := sum_padZeros (le_max_left m 2) a
        _ = W := ha_sum
    have hW_le_b : W ≤ prefixSum b' p := by
      let σ := Tuple.sort (OrderDual.toDual ∘ padZeros k ![min M W, max (W - M) 0])
      let idx0 : Fin k := σ.symm ⟨0, by omega⟩
      let idx1 : Fin k := σ.symm ⟨1, by omega⟩
      have hne : idx0 ≠ idx1 := by
        intro h
        have h' := congrArg σ h
        simp [idx0, idx1, Fin.ext_iff] at h'
      have hidx0 : b' idx0 = min M W := by
        simp [b', sortDesc, idx0, σ, padZeros]
      have hidx1 : b' idx1 = max (W - M) 0 := by
        simp [b', sortDesc, idx1, σ, padZeros]
      have hsum_top2 : b' idx0 + b' idx1 ≤ b' ⟨0, by omega⟩ + b' ⟨1, by omega⟩ := by
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have h1 : (1 : ℕ) ≤ idx1.1 := by omega
          exact add_le_add
            (sortDesc_antitone _ (Fin.mk_le_mk.mpr (Nat.zero_le _)))
            (sortDesc_antitone _ (Fin.mk_le_mk.mpr h1))
        · have h1 : (1 : ℕ) ≤ idx0.1 := by omega
          rw [add_comm (b' idx0) (b' idx1)]
          exact add_le_add
            (sortDesc_antitone _ (Fin.mk_le_mk.mpr (Nat.zero_le _)))
            (sortDesc_antitone _ (Fin.mk_le_mk.mpr h1))
      have hW_eq : W = b' idx0 + b' idx1 := by
        rw [hidx0, hidx1]
        cases le_total M W with
        | inl h => simp [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
        | inr h => simp [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]
      rw [hW_eq]
      refine hsum_top2.trans
        (two_le_prefixSum hb'_nn (by simp [Fin.ext_iff])
          (by dsimp only; omega) (by dsimp only; omega))
    exact ha_le_W.trans hW_le_b

private lemma mem_of_ofFn_eq {m : ℕ} {a : Fin m → ℝ} {r : Multiset ℝ}
    (ha_eq : (List.ofFn a : Multiset ℝ) = r) (i : Fin m) : a i ∈ r := by
  rw [← ha_eq, Multiset.mem_coe, List.mem_ofFn]
  exact ⟨i, rfl⟩

private lemma sum_of_ofFn_eq {m : ℕ} {W : ℝ} {a : Fin m → ℝ} {r : Multiset ℝ}
    (ha_eq : (List.ofFn a : Multiset ℝ) = r) (hr_sum : r.sum = W) :
    ∑ i : Fin m, a i = W := by
  rw [← hr_sum, ← ha_eq, Multiset.sum_coe, List.sum_ofFn]

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_special_lists_majorize (h_cit_t2 : S_cit_t2) : S_clm_special_lists_majorize := by
  unfold S_clm_special_lists_majorize
  unfold S_cit_t2 at h_cit_t2
  clear h_cit_t2
  intro W _
  refine ⟨?_, ?_⟩
  · intro r hr m a ha_eq
    have ha_nn : ∀ i : Fin m, 0 ≤ a i := fun i => hr.1 (a i) (mem_of_ofFn_eq ha_eq i)
    have ha_sum : ∑ i : Fin m, a i = W := sum_of_ofFn_eq ha_eq hr.2
    have hb : (fun idx : Fin (singleRivalList W).length => (singleRivalList W)[idx]) =
        fun _ : Fin 1 => W := by
      funext idx
      fin_cases idx
      rfl
    rw [hb]
    exact single_rival_majorizes_fin W a ha_nn ha_sum
  · intro r hr hr_le m a ha_eq
    have ha_nn : ∀ i : Fin m, 0 ≤ a i := fun i => hr.1 (a i) (mem_of_ofFn_eq ha_eq i)
    have ha_le : ∀ i : Fin m, a i ≤ sec7M := fun i => hr_le (a i) (mem_of_ofFn_eq ha_eq i)
    have ha_sum : ∑ i : Fin m, a i = W := sum_of_ofFn_eq ha_eq hr.2
    have hM_nn : 0 ≤ sec7M := by norm_num [sec7M, sec7MQ]
    have hb : (fun idx : Fin (rZeroList W).length => (rZeroList W)[idx]) =
        ![min sec7M W, max (W - sec7M) 0] := by
      funext idx
      fin_cases idx <;> rfl
    rw [hb]
    exact r0_majorizes_fin sec7M W hM_nn a ha_nn ha_le ha_sum

end UL
