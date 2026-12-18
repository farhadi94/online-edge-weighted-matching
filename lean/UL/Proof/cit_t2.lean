import UL.Stmt.cit_t2
set_option autoImplicit false

namespace UL

namespace Proof_cit_t2_Race2

private lemma sum_padZeros {m k : ℕ} (hmk : m ≤ k) (v : Fin m → ℝ) :
    ∑ j : Fin k, padZeros k v j = ∑ i : Fin m, v i := by
  have h : ∀ j : Fin k,
      padZeros k v j = ∑ i : Fin m, if (i : ℕ) = (j : ℕ) then v i else 0 := by
    intro j
    unfold padZeros
    by_cases hj : (j : ℕ) < m
    · rw [dif_pos hj]
      have hite :
          (fun i : Fin m => if (i : ℕ) = (j : ℕ) then v i else 0) =
            (fun i : Fin m => if i = ⟨(j : ℕ), hj⟩ then v i else 0) := by
        ext i
        simp [Fin.ext_iff]
      rw [hite, Finset.sum_ite_eq' Finset.univ ⟨(j : ℕ), hj⟩ v]
      simp
    · rw [dif_neg hj]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]
      omega
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hite :
      (fun j : Fin k => if (i : ℕ) = (j : ℕ) then v i else 0) =
        (fun j : Fin k => if j = Fin.castLE hmk i then v i else 0) := by
    ext j
    simp [Fin.ext_iff, eq_comm]
  rw [hite, Finset.sum_ite_eq' Finset.univ (Fin.castLE hmk i) (fun _ => v i)]
  simp

private lemma sortDesc_antitone {k : ℕ} (v : Fin k → ℝ) : Antitone (sortDesc v) := by
  intro i j hij
  exact Tuple.monotone_sort (OrderDual.toDual ∘ v) hij

private lemma sum_sortDesc {k : ℕ} (v : Fin k → ℝ) :
    ∑ i : Fin k, sortDesc v i = ∑ i : Fin k, v i :=
  Equiv.sum_comp (Tuple.sort (OrderDual.toDual ∘ v)) v

private lemma abel_coeff_eq : ∀ (n : ℕ) (c : Fin (n + 1) → ℝ) (i : Fin (n + 1)),
    c i = c (Fin.last n) +
      ∑ j : Fin n, if (i : ℕ) ≤ (j : ℕ) then c j.castSucc - c j.succ else 0
  | 0, c, i => by
    have hi : i = Fin.last 0 := by ext; omega
    subst hi
    simp
  | n + 1, c, i => by
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.val_last]
      symm
      rw [add_eq_left]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]
      omega
    · intro i₀
      rw [Fin.sum_univ_castSucc]
      have ih := abel_coeff_eq n (c ∘ Fin.castSucc) i₀
      have hlast : (Fin.last n : Fin (n + 1)).val = n := Fin.val_last n
      have hi₀_le : (i₀.castSucc : ℕ) ≤ (Fin.last n : ℕ) := by
        rw [Fin.val_castSucc, hlast]
        omega
      have hterm :
          (if (i₀.castSucc : ℕ) ≤ (Fin.last n : ℕ) then
            c (Fin.last n).castSucc - c (Fin.last n).succ else 0) =
            c (Fin.last n).castSucc - c (Fin.last (n + 1)) := by
        rw [if_pos hi₀_le, Fin.succ_last]
      rw [hterm]
      have hsum :
          (∑ x : Fin n, if (i₀.castSucc : ℕ) ≤ (x.castSucc : ℕ) then
            c x.castSucc.castSucc - c x.castSucc.succ else 0) =
            ∑ x : Fin n, if (i₀ : ℕ) ≤ (x : ℕ) then
              (c ∘ Fin.castSucc) x.castSucc - (c ∘ Fin.castSucc) x.succ else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Fin.val_castSucc, Function.comp_apply, Fin.succ_castSucc]
      rw [hsum]
      simp only [Function.comp_apply] at ih ⊢
      linarith

private lemma sum_mul_eq_abel (n : ℕ) (c x : Fin (n + 1) → ℝ) :
    ∑ i : Fin (n + 1), c i * x i =
      c (Fin.last n) * (∑ i : Fin (n + 1), x i) +
        ∑ j : Fin n, (c j.castSucc - c j.succ) * prefixSum x ((j : ℕ) + 1) := by
  have h1 :
      ∑ i : Fin (n + 1), c i * x i =
        ∑ i : Fin (n + 1),
          (c (Fin.last n) * x i +
            ∑ j : Fin n, (if (i : ℕ) ≤ (j : ℕ) then (c j.castSucc - c j.succ) * x i else 0)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [abel_coeff_eq n c i]
    rw [add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold prefixSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · have hij' : (i : ℕ) < (j : ℕ) + 1 := Nat.lt_succ_of_le hij
    rw [if_pos hij, if_pos hij']
  · have hij' : ¬ ((i : ℕ) < (j : ℕ) + 1) := by omega
    rw [if_neg hij, if_neg hij', mul_zero]

private lemma strongDual_apply_fin {k : ℕ} (f : StrongDual ℝ (Fin k → ℝ)) (x : Fin k → ℝ) :
    f x = ∑ i : Fin k, f (Pi.single i (1 : ℝ)) * x i := by
  have hx : x = ∑ i : Fin k, x i • (Pi.single i (1 : ℝ) : Fin k → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  simp [map_sum, map_smul, smul_eq_mul, mul_comm]

private lemma majorizes_iff_mem_convexHull {k : ℕ} (A B : Fin k → ℝ)
    (hsum : ∑ i, A i = ∑ i, B i) :
    (∀ p : ℕ, 1 ≤ p → p ≤ k → prefixSum (sortDesc A) p ≤ prefixSum (sortDesc B) p) ↔
      A ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin k) => B ∘ σ) := by
  constructor
  · intro hp
    cases k with
    | zero =>
      have hAB : A = B := Subsingleton.elim A B
      rw [hAB]
      exact subset_convexHull ℝ _ ⟨Equiv.refl _, rfl⟩
    | succ n =>
      by_contra hnot
      let S : Set (Fin (n + 1) → ℝ) :=
        Set.range fun σ : Equiv.Perm (Fin (n + 1)) => B ∘ σ
      have hconv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
      have hclosed : IsClosed (convexHull ℝ S) := (Set.finite_range _).isClosed_convexHull
      obtain ⟨f, u, hfK, hfA⟩ := geometric_hahn_banach_closed_point hconv hclosed hnot
      let v : Fin (n + 1) → ℝ := fun i => f (Pi.single i (1 : ℝ))
      let σ_v := Tuple.sort (OrderDual.toDual ∘ v)
      let σ_A := Tuple.sort (OrderDual.toDual ∘ A)
      let σ_B := Tuple.sort (OrderDual.toDual ∘ B)
      let σ : Equiv.Perm (Fin (n + 1)) := σ_v.symm.trans σ_B
      have hBσ_mem : B ∘ σ ∈ convexHull ℝ S := subset_convexHull ℝ S ⟨σ, rfl⟩
      have hfB_lt_A : f (B ∘ σ) < f A := (hfK (B ∘ σ) hBσ_mem).trans hfA
      have hfA_le : f A ≤ ∑ i : Fin (n + 1), sortDesc v i * sortDesc A i := by
        rw [strongDual_apply_fin f A]
        have hcomp :
            ∑ i : Fin (n + 1), v i * A i =
              ∑ i : Fin (n + 1), sortDesc v i * (sortDesc A ∘ (σ_v.trans σ_A.symm)) i := by
          rw [← Equiv.sum_comp σ_v (fun i => v i * A i)]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [sortDesc, σ_v, σ_A, Equiv.trans_apply]
        rw [hcomp]
        exact ((sortDesc_antitone v).monovary (sortDesc_antitone A)).sum_mul_comp_perm_le_sum_mul
      have hsum_desc :
          ∑ i : Fin (n + 1), sortDesc A i = ∑ i : Fin (n + 1), sortDesc B i := by
        rw [sum_sortDesc, sum_sortDesc, hsum]
      have hAbel_le :
          ∑ i : Fin (n + 1), sortDesc v i * sortDesc A i ≤
            ∑ i : Fin (n + 1), sortDesc v i * sortDesc B i := by
        rw [sum_mul_eq_abel n (sortDesc v) (sortDesc A),
            sum_mul_eq_abel n (sortDesc v) (sortDesc B), hsum_desc]
        refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
        have hc_nonneg : 0 ≤ sortDesc v j.castSucc - sortDesc v j.succ := by
          have hj : j.castSucc ≤ j.succ := Fin.castSucc_le_succ j
          exact sub_nonneg.mpr (sortDesc_antitone v hj)
        have hpref :
            prefixSum (sortDesc A) ((j : ℕ) + 1) ≤ prefixSum (sortDesc B) ((j : ℕ) + 1) :=
          hp ((j : ℕ) + 1) (by omega) (by omega)
        exact mul_le_mul_of_nonneg_left hpref hc_nonneg
      have hfB_eq : f (B ∘ σ) = ∑ i : Fin (n + 1), sortDesc v i * sortDesc B i := by
        rw [strongDual_apply_fin f (B ∘ σ)]
        rw [← Equiv.sum_comp σ_v (fun i => v i * (B ∘ σ) i)]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [sortDesc, σ_v, σ_B, σ, Equiv.trans_apply]
      linarith
  · intro hA p _ _
    obtain ⟨ι, _, w, z, hw0, hw1, hz, hcomb⟩ := mem_convexHull_iff_exists_fintype.mp hA
    choose σ hσ using hz
    let c : Fin k → ℝ := fun i => if (i : ℕ) < p then (1 : ℝ) else 0
    have hc : Antitone c := by
      intro i j hij
      dsimp [c]
      by_cases hi : (i : ℕ) < p <;> by_cases hj : (j : ℕ) < p
      · simp [hi, hj]
      · simp [hi, hj]
      · exfalso
        exact hi (lt_of_le_of_lt (Fin.le_def.mp hij) hj)
      · simp [hi, hj]
    let σ_A := Tuple.sort (OrderDual.toDual ∘ A)
    let σ_B := Tuple.sort (OrderDual.toDual ∘ B)
    have hprefA :
        prefixSum (sortDesc A) p = ∑ r : ι, w r * ∑ i : Fin k, c i * B (σ r (σ_A i)) := by
      unfold prefixSum
      have h1 :
          ∑ j : Fin k, (if (j : ℕ) < p then sortDesc A j else 0) =
            ∑ j : Fin k, c j * (∑ r : ι, w r * B (σ r (σ_A j))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hAj : sortDesc A j = ∑ r : ι, w r * B (σ r (σ_A j)) := by
          have hcomp : sortDesc A j = (∑ r : ι, w r • z r) (σ_A j) := by
            rw [hcomb]
            rfl
          rw [hcomp, Finset.sum_apply]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Pi.smul_apply, smul_eq_mul, ← hσ r]
          rfl
        rw [hAj]
        dsimp [c]
        split_ifs <;> simp
      rw [h1]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    have hprefB : prefixSum (sortDesc B) p = ∑ i : Fin k, c i * sortDesc B i := by
      unfold prefixSum
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [c]
      split_ifs <;> simp
    rw [hprefA, hprefB]
    have hterm : ∀ r : ι,
        ∑ i : Fin k, c i * B (σ r (σ_A i)) ≤ ∑ i : Fin k, c i * sortDesc B i := by
      intro r
      let τ : Equiv.Perm (Fin k) := (σ_A.trans (σ r)).trans σ_B.symm
      have hcomp :
          ∑ i : Fin k, c i * B (σ r (σ_A i)) = ∑ i : Fin k, c i * (sortDesc B ∘ τ) i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [sortDesc, σ_B, τ, Equiv.trans_apply]
      rw [hcomp]
      exact (hc.monovary (sortDesc_antitone B)).sum_mul_comp_perm_le_sum_mul
    calc
      ∑ r : ι, w r * ∑ i : Fin k, c i * B (σ r (σ_A i))
          ≤ ∑ r : ι, w r * ∑ i : Fin k, c i * sortDesc B i := by
        refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hterm r) (hw0 r)
      _ = ∑ i : Fin k, c i * sortDesc B i := by
        rw [← Finset.sum_mul, hw1, one_mul]

end Proof_cit_t2_Race2

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_cit_t2 : S_cit_t2 := by
  unfold S_cit_t2
  intro m n a b ha hb hsum
  have hAB_sum :
      ∑ i : Fin (max m n), padZeros (max m n) a i =
        ∑ i : Fin (max m n), padZeros (max m n) b i := by
    rw [Proof_cit_t2_Race2.sum_padZeros (le_max_left m n) a,
        Proof_cit_t2_Race2.sum_padZeros (le_max_right m n) b, hsum]
  have hm_iff :
      Majorizes b a ↔
        ∀ p : ℕ, 1 ≤ p → p ≤ max m n →
          prefixSum (sortDesc (padZeros (max m n) a)) p ≤
            prefixSum (sortDesc (padZeros (max m n) b)) p := by
    unfold Majorizes
    exact ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨ha, hb, hsum, h⟩⟩
  rw [hm_iff]
  exact Proof_cit_t2_Race2.majorizes_iff_mem_convexHull
    (padZeros (max m n) a) (padZeros (max m n) b) hAB_sum

end UL
