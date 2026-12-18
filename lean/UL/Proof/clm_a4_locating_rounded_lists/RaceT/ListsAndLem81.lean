import Mathlib
import UL.Stmt.clm_a4_locating_rounded_lists
import UL.Stmt.lem_8_1
import UL.Stmt.lem_8_2

set_option autoImplicit false

namespace UL.Proof_clm_a4_locating_rounded_lists.RaceT

open ClmA4LocatingRoundedLists

private lemma phiList_succ_eq_zero_of_ceil_le {y : ℝ} {l : ℕ} (hl : Nat.ceil y ≤ l) :
    ClmA4LocatingRoundedLists.phiList (l + 1) y = 0 := by
  unfold ClmA4LocatingRoundedLists.phiList
  have hy : y ≤ (l : ℝ) := (Nat.le_ceil y).trans (by exact_mod_cast hl)
  push_cast
  have hle : y - ((l : ℝ) + 1) + 1 ≤ 0 := by linarith
  rw [max_eq_left hle, min_eq_right (by norm_num)]

private lemma rk_succ_eq_zero_of_ge (g ν wbar t : ℝ) (c : Fin 4) (k : ℝ × ℝ) {l : ℕ}
    (hl : max 1 (max (Nat.ceil k.1) (Nat.ceil k.2)) ≤ l) :
    ClmA4LocatingRoundedLists.rk g ν wbar t c k (l + 1) = 0 := by
  have h1 : 1 ≤ l := le_trans (le_max_left _ _) hl
  have hk1 : Nat.ceil k.1 ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hl
  have hk2 : Nat.ceil k.2 ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hl
  unfold ClmA4LocatingRoundedLists.rk
  rw [if_neg (show l + 1 ≠ 0 by omega), if_neg (show l + 1 ≠ 1 by omega),
    phiList_succ_eq_zero_of_ceil_le hk1, phiList_succ_eq_zero_of_ceil_le hk2]
  ring

private lemma rStar_succ_eq_zero_of_ge (g H V t y₀ y₁ : ℝ) {l : ℕ}
    (hl : max 1 (max (Nat.ceil y₀) (Nat.ceil y₁)) ≤ l) :
    ClmA4LocatingRoundedLists.rStar g H V t y₀ y₁ (l + 1) = 0 := by
  have h1 : 1 ≤ l := le_trans (le_max_left _ _) hl
  have hy0 : Nat.ceil y₀ ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hl
  have hy1 : Nat.ceil y₁ ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hl
  unfold ClmA4LocatingRoundedLists.rStar
  rw [if_neg (show l + 1 ≠ 0 by omega), if_neg (show l + 1 ≠ 1 by omega),
    phiList_succ_eq_zero_of_ceil_le hy0, phiList_succ_eq_zero_of_ceil_le hy1]
  ring

theorem rkList_getD (g ν wbar t : ℝ) (c : Fin 4) (k : ℝ × ℝ) (l : ℕ) :
    (ClmA4LocatingRoundedLists.rkList g ν wbar t c k).getD l 0 =
      ClmA4LocatingRoundedLists.rk g ν wbar t c k (l + 1) := by
  unfold ClmA4LocatingRoundedLists.rkList
  set N := max 1 (max (Nat.ceil k.1) (Nat.ceil k.2))
  by_cases hl : l < N
  · rw [List.getD_eq_getElem _ _ (by simp [hl]), List.getElem_map, List.getElem_range]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    exact (rk_succ_eq_zero_of_ge g ν wbar t c k (Nat.le_of_not_lt hl)).symm

theorem rStarList_getD (g H V t y₀ y₁ : ℝ) (l : ℕ) :
    (ClmA4LocatingRoundedLists.rStarList g H V t y₀ y₁).getD l 0 =
      ClmA4LocatingRoundedLists.rStar g H V t y₀ y₁ (l + 1) := by
  unfold ClmA4LocatingRoundedLists.rStarList
  set N := max 1 (max (Nat.ceil y₀) (Nat.ceil y₁))
  by_cases hl : l < N
  · rw [List.getD_eq_getElem _ _ (by simp [hl]), List.getElem_map, List.getElem_range]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    exact (rStar_succ_eq_zero_of_ge g H V t y₀ y₁ (Nat.le_of_not_lt hl)).symm

theorem rkList_nonneg {g ν wbar t : ℝ} {c : Fin 4} {k : ℝ × ℝ}
    (h : ∀ q : ℕ, 0 ≤ ClmA4LocatingRoundedLists.rk g ν wbar t c k q) :
    ∀ w ∈ ClmA4LocatingRoundedLists.rkList g ν wbar t c k, 0 ≤ w := by
  intro w hw
  unfold ClmA4LocatingRoundedLists.rkList at hw
  rcases List.mem_map.mp hw with ⟨idx, _, rfl⟩
  exact h (idx + 1)

private lemma sum_phiList_range (N : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ∑ idx ∈ Finset.range N, ClmA4LocatingRoundedLists.phiList (idx + 1) y = min (N : ℝ) y := by
  induction N with
  | zero => simp [min_eq_left hy]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold ClmA4LocatingRoundedLists.phiList
    push_cast
    have hsub : y - ((n : ℝ) + 1) + 1 = y - (n : ℝ) := by ring
    rw [hsub]
    rcases le_total y (n : ℝ) with h1 | h1
    · rw [min_eq_right h1, max_eq_left (by linarith), min_eq_right (by norm_num),
        min_eq_right (by linarith), add_zero]
    · rcases le_total y ((n : ℝ) + 1) with h2 | h2
      · rw [min_eq_left h1, max_eq_right (by linarith), min_eq_right (by linarith),
          min_eq_right h2]
        ring
      · rw [min_eq_left h1, max_eq_right (by linarith), min_eq_left (by linarith),
          min_eq_left h2]

theorem rkList_sum {g ν wbar t : ℝ} {c : Fin 4} {k : ℝ × ℝ}
    (hg0 : 0 < g) (hg1 : g < 1) (hν0 : 0 ≤ ν) (hk1 : 1 ≤ k.1) (hk2 : 0 ≤ k.2) :
    (ClmA4LocatingRoundedLists.rkList g ν wbar t c k).sum = 1 - t := by
  unfold ClmA4LocatingRoundedLists.rkList
  set N := max 1 (max (Nat.ceil k.1) (Nat.ceil k.2))
  have hlist :
      ((List.range N).map (fun idx => ClmA4LocatingRoundedLists.rk g ν wbar t c k (idx + 1))).sum =
      ∑ idx ∈ Finset.range N, ClmA4LocatingRoundedLists.rk g ν wbar t c k (idx + 1) := by
    rw [Finset.sum_eq_multiset_sum, Finset.range_val, ← Multiset.coe_range, Multiset.map_coe,
      Multiset.sum_coe]
  rw [hlist]
  set E : ℝ := if (c : ℕ) ≤ 2 then
    ClmA4LocatingRoundedLists.Vk g ν wbar t c k - ClmA4LocatingRoundedLists.Jk1 g ν wbar t c k
    else 0
  have hterm : ∀ idx : ℕ, ClmA4LocatingRoundedLists.rk g ν wbar t c k (idx + 1) =
      (if idx = 0 then E else 0) +
        ClmA4LocatingRoundedLists.Hk g ν wbar t c k *
          (g * ClmA4LocatingRoundedLists.phiList (idx + 1) k.1 +
            (1 - g) * ClmA4LocatingRoundedLists.phiList (idx + 1) k.2) := by
    intro idx
    simp [ClmA4LocatingRoundedLists.rk, E]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have h0N : 0 ∈ Finset.range N :=
    Finset.mem_range.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  rw [Finset.sum_ite_eq' (Finset.range N) 0 (fun _ => E), if_pos h0N]
  have hk1_nn : 0 ≤ k.1 := by linarith
  have hk1_le : k.1 ≤ (N : ℝ) :=
    (Nat.le_ceil k.1).trans (by exact_mod_cast le_trans (le_max_left _ _) (le_max_right 1 _))
  have hk2_le : k.2 ≤ (N : ℝ) :=
    (Nat.le_ceil k.2).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right 1 _))
  rw [sum_phiList_range N hk1_nn, sum_phiList_range N hk2, min_eq_right hk1_le, min_eq_right hk2_le]
  have h1g : 0 < 1 - g := by linarith
  have h1νg : 0 < (1 + ν) * g := mul_pos (by linarith) hg0
  have hden0 : 0 < (1 + ν) * g * k.1 + (1 - g) * k.2 :=
    add_pos_of_pos_of_nonneg (mul_pos h1νg (by linarith)) (mul_nonneg h1g.le hk2)
  have hden1 : 0 < (1 + ν) * g * k.1 + (1 - g) * k.2 + ν * g :=
    add_pos_of_pos_of_nonneg hden0 (mul_nonneg hν0 hg0.le)
  have hden2 : 0 < (1 + ν) * g * k.1 + (1 - g) * k.2 + 1 + ν * g := by
    have := mul_nonneg hν0 hg0.le; linarith
  have hden3 : 0 < g * k.1 + (1 - g) * k.2 :=
    add_pos_of_pos_of_nonneg (mul_pos hg0 (by linarith)) (mul_nonneg h1g.le hk2)
  dsimp only [E]
  fin_cases c
  · have h20 : ¬ (2 : ℕ) ≤ 0 := by omega
    simp only [Fin.zero_eta, zero_le, ↓reduceIte,
      ClmA4LocatingRoundedLists.Vk, ClmA4LocatingRoundedLists.Uk,
      ClmA4LocatingRoundedLists.Jk0, ClmA4LocatingRoundedLists.Jk1,
      ClmA4LocatingRoundedLists.Hk,
      h20, Nat.one_le_iff_ne_zero, ne_eq, not_true_eq_false]
    field_simp [hden0.ne']
    ring
  · simp only [Fin.mk_one, Nat.one_le_ofNat, ↓reduceIte,
      ClmA4LocatingRoundedLists.Vk, ClmA4LocatingRoundedLists.Uk,
      ClmA4LocatingRoundedLists.Jk0, ClmA4LocatingRoundedLists.Jk1,
      ClmA4LocatingRoundedLists.Hk,
      le_refl, Nat.not_ofNat_le_one, one_ne_zero]
    field_simp [hden1.ne']
    ring
  · simp only [Fin.reduceFinMk, le_refl, ↓reduceIte,
      ClmA4LocatingRoundedLists.Vk, ClmA4LocatingRoundedLists.Uk,
      ClmA4LocatingRoundedLists.Jk0, ClmA4LocatingRoundedLists.Jk1,
      ClmA4LocatingRoundedLists.Hk,
      Nat.one_le_ofNat, Fin.reduceEq]
    field_simp [hden2.ne']
    ring
  · simp only [Fin.reduceFinMk, Nat.reduceLeDiff, ↓reduceIte,
      ClmA4LocatingRoundedLists.Hk, Fin.reduceEq, zero_add]
    field_simp [hden3.ne']

theorem rivalListDist_rkList (g ν wbar t : ℝ) (c : Fin 4) (k k' : ℝ × ℝ) :
    rivalListDist (ClmA4LocatingRoundedLists.rkList g ν wbar t c k)
        (ClmA4LocatingRoundedLists.rkList g ν wbar t c k') =
      ClmA4LocatingRoundedLists.listDist (ClmA4LocatingRoundedLists.rk g ν wbar t c k)
        (ClmA4LocatingRoundedLists.rk g ν wbar t c k') := by
  unfold rivalListDist listL1Dist ClmA4LocatingRoundedLists.listDist
  congr 1
  set N₁ := max 1 (max (Nat.ceil k.1) (Nat.ceil k.2))
  set N₂ := max 1 (max (Nat.ceil k'.1) (Nat.ceil k'.2))
  have hlen1 : (ClmA4LocatingRoundedLists.rkList g ν wbar t c k).length = N₁ := by
    simp [ClmA4LocatingRoundedLists.rkList, N₁]
  have hlen2 : (ClmA4LocatingRoundedLists.rkList g ν wbar t c k').length = N₂ := by
    simp [ClmA4LocatingRoundedLists.rkList, N₂]
  rw [hlen1, hlen2]
  simp_rw [rkList_getD]
  symm
  rw [tsum_eq_sum (s := Finset.range (max N₁ N₂ + 1))]
  · rw [Finset.sum_range_succ']
    simp [ClmA4LocatingRoundedLists.rk]
  · intro l hl
    rw [Finset.mem_range, not_lt] at hl
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    have hm : max N₁ N₂ ≤ m := Nat.le_of_succ_le_succ hl
    have hm1 : N₁ ≤ m := le_trans (le_max_left N₁ N₂) hm
    have hm2 : N₂ ≤ m := le_trans (le_max_right N₁ N₂) hm
    rw [rk_succ_eq_zero_of_ge g ν wbar t c k hm1,
      rk_succ_eq_zero_of_ge g ν wbar t c k' hm2, sub_self, abs_zero]

theorem pbar_bounds {supp : Finset (ℝ × ℝ)} {lam pk : ℝ × ℝ → ℝ}
    {z D : ℝ × ℝ → ℝ × ℝ} {α β : ℝ × ℝ → ℝ} {g H U V t : ℝ}
    (hα : ClmA4LocatingRoundedLists.isAffine2 α) (hβ : ClmA4LocatingRoundedLists.isAffine2 β)
    (ht : 0 < t)
    (hlam_nn : ∀ k ∈ supp, 0 ≤ lam k) (hlam_sum : ∑ k ∈ supp, lam k = 1)
    (hz1 : ∑ k ∈ supp, lam k * (z k).1 = H)
    (hz2 : ∑ k ∈ supp, lam k * (z k).2 = U)
    (hD1 : ∑ k ∈ supp, lam k * (D k).1 = (ClmA4LocatingRoundedLists.Dvec g H U V t).1)
    (hD2 : ∑ k ∈ supp, lam k * (D k).2 = (ClmA4LocatingRoundedLists.Dvec g H U V t).2)
    (hpk_le : ∀ k ∈ supp, pk k ≤ t / ClmA4LocatingRoundedLists.M_const)
    (hpair : ∀ k ∈ supp, ∀ k' ∈ supp,
      2 * t + (α (z k) * (D k').1 + β (z k) * (D k').2) +
        (α (z k') * (D k).1 + β (z k') * (D k).2) ≤ pk k + pk k') :
    let pbar := ∑ k ∈ supp, lam k * pk k
    t + α (H, U) * (ClmA4LocatingRoundedLists.Dvec g H U V t).1 +
        β (H, U) * (ClmA4LocatingRoundedLists.Dvec g H U V t).2 ≤ pbar ∧
    pbar ≤ t / ClmA4LocatingRoundedLists.M_const ∧
    ClmA4LocatingRoundedLists.priceCurve g α β H U V t ≤
      t / ClmA4LocatingRoundedLists.M_const := by
  intro pbar
  have haff_sum : ∀ f : ℝ × ℝ → ℝ, ClmA4LocatingRoundedLists.isAffine2 f →
      ∑ k ∈ supp, lam k * f (z k) = f (H, U) := by
    rintro f ⟨c₀, c₁, c₂, hf⟩
    calc ∑ k ∈ supp, lam k * f (z k)
        = ∑ k ∈ supp, (c₀ * lam k + c₁ * (lam k * (z k).1) + c₂ * (lam k * (z k).2)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hf]; ring
      _ = c₀ * (∑ k ∈ supp, lam k) + c₁ * (∑ k ∈ supp, lam k * (z k).1) +
            c₂ * (∑ k ∈ supp, lam k * (z k).2) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = f (H, U) := by rw [hlam_sum, hz1, hz2, hf, mul_one]
  have hα_sum := haff_sum α hα
  have hβ_sum := haff_sum β hβ
  have hbilin : ∀ u v : ℝ × ℝ → ℝ,
      ∑ k ∈ supp, ∑ k' ∈ supp, lam k * lam k' * (u k * v k') =
        (∑ k ∈ supp, lam k * u k) * (∑ k' ∈ supp, lam k' * v k') := by
    intro u v
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring
  have hsum_le :
      ∑ k ∈ supp, ∑ k' ∈ supp,
        lam k * lam k' *
          (2 * t + (α (z k) * (D k').1 + β (z k) * (D k').2) +
            (α (z k') * (D k).1 + β (z k') * (D k).2)) ≤
      ∑ k ∈ supp, ∑ k' ∈ supp, lam k * lam k' * (pk k + pk k') := by
    refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun k' hk' => ?_
    exact mul_le_mul_of_nonneg_left (hpair k hk k' hk')
      (mul_nonneg (hlam_nn k hk) (hlam_nn k' hk'))
  have hlhs :
      ∑ k ∈ supp, ∑ k' ∈ supp,
        lam k * lam k' *
          (2 * t + (α (z k) * (D k').1 + β (z k) * (D k').2) +
            (α (z k') * (D k).1 + β (z k') * (D k).2)) =
      2 * (t + α (H, U) * (ClmA4LocatingRoundedLists.Dvec g H U V t).1 +
        β (H, U) * (ClmA4LocatingRoundedLists.Dvec g H U V t).2) := by
    have hsplit : ∀ k k' : ℝ × ℝ,
        lam k * lam k' *
          (2 * t + (α (z k) * (D k').1 + β (z k) * (D k').2) +
            (α (z k') * (D k).1 + β (z k') * (D k).2)) =
        lam k * lam k' * ((2 * t) * 1) +
          lam k * lam k' * (α (z k) * (D k').1) +
          lam k * lam k' * (β (z k) * (D k').2) +
          lam k * lam k' * ((D k).1 * α (z k')) +
          lam k * lam k' * ((D k).2 * β (z k')) := fun _ _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hbilin (fun _ => 2 * t) (fun _ => 1),
      hbilin (fun k => α (z k)) (fun k' => (D k').1),
      hbilin (fun k => β (z k)) (fun k' => (D k').2),
      hbilin (fun k => (D k).1) (fun k' => α (z k')),
      hbilin (fun k => (D k).2) (fun k' => β (z k'))]
    simp only [mul_one, ← Finset.sum_mul, hlam_sum, hα_sum, hβ_sum, hD1, hD2]
    ring
  have hrhs :
      ∑ k ∈ supp, ∑ k' ∈ supp, lam k * lam k' * (pk k + pk k') = 2 * pbar := by
    have hsplit : ∀ k k' : ℝ × ℝ,
        lam k * lam k' * (pk k + pk k') =
          lam k * lam k' * (pk k * 1) + lam k * lam k' * (1 * pk k') := fun _ _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hbilin pk (fun _ => 1), hbilin (fun _ => 1) pk]
    simp only [mul_one, hlam_sum, one_mul]
    dsimp only [pbar]
    ring
  have h1 : t + α (H, U) * (ClmA4LocatingRoundedLists.Dvec g H U V t).1 +
      β (H, U) * (ClmA4LocatingRoundedLists.Dvec g H U V t).2 ≤ pbar := by
    linarith
  have h2 : pbar ≤ t / ClmA4LocatingRoundedLists.M_const := by
    calc pbar = ∑ k ∈ supp, lam k * pk k := rfl
      _ ≤ ∑ k ∈ supp, lam k * (t / ClmA4LocatingRoundedLists.M_const) :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hpk_le k hk) (hlam_nn k hk)
      _ = (∑ k ∈ supp, lam k) * (t / ClmA4LocatingRoundedLists.M_const) :=
          (Finset.sum_mul _ _ _).symm
      _ = t / ClmA4LocatingRoundedLists.M_const := by rw [hlam_sum, one_mul]
  have h3 : ClmA4LocatingRoundedLists.priceCurve g α β H U V t ≤
      t / ClmA4LocatingRoundedLists.M_const := by
    unfold ClmA4LocatingRoundedLists.priceCurve
    refine max_le ?_ (h1.trans h2)
    unfold ClmA4LocatingRoundedLists.delta_const ClmA4LocatingRoundedLists.M_const
    linarith
  exact ⟨h1, h2, h3⟩

private def toRoundedCase (c : Fin 4) : RoundedCase :=
  if c = 0 then .case0
  else if c = 1 then .case1
  else if c = 2 then .case2
  else .case3

private lemma roundedH_eq_Hk (g ν wbar t : ℝ) (c : Fin 4) (k : ℝ × ℝ) :
    roundedH g ν wbar (toRoundedCase c) k t = ClmA4LocatingRoundedLists.Hk g ν wbar t c k := by
  fin_cases c <;> simp [toRoundedCase, roundedH, roundedDStar, roundedUk,
    ClmA4LocatingRoundedLists.Hk]

private lemma roundedJ0_eq_Jk0 (g ν wbar t : ℝ) (c : Fin 4) (k : ℝ × ℝ) :
    roundedJ0 g ν wbar (toRoundedCase c) k t = ClmA4LocatingRoundedLists.Jk0 g ν wbar t c k := by
  fin_cases c <;> simp [toRoundedCase, roundedJ0, ClmA4LocatingRoundedLists.Jk0, roundedH,
    roundedDStar, roundedUk, ClmA4LocatingRoundedLists.Hk]

private lemma roundedJ1_eq_Jk1 (g ν wbar t : ℝ) (c : Fin 4) (k : ℝ × ℝ) :
    roundedJ1 g ν wbar (toRoundedCase c) k t = ClmA4LocatingRoundedLists.Jk1 g ν wbar t c k := by
  fin_cases c <;> simp [toRoundedCase, roundedJ1, ClmA4LocatingRoundedLists.Jk1, roundedH,
    roundedDStar, roundedUk, ClmA4LocatingRoundedLists.Hk]

private lemma roundedU_eq_Uk (g ν wbar t : ℝ) (c : Fin 4) (k : ℝ × ℝ) :
    roundedU g ν wbar (toRoundedCase c) k t = ClmA4LocatingRoundedLists.Uk g ν wbar t c k := by
  simp [roundedU, ClmA4LocatingRoundedLists.Uk, roundedH_eq_Hk, roundedJ0_eq_Jk0]

private lemma roundedV_eq_Vk (g ν wbar t : ℝ) (c : Fin 4) (k : ℝ × ℝ) :
    roundedV g ν wbar (toRoundedCase c) k t = ClmA4LocatingRoundedLists.Vk g ν wbar t c k := by
  simp [roundedV, ClmA4LocatingRoundedLists.Vk, roundedU_eq_Uk]

private lemma roundedZ_eq_zk (g ν wbar t : ℝ) (c : Fin 4) (k : ℝ × ℝ) :
    roundedZ g ν wbar (toRoundedCase c) k t = ClmA4LocatingRoundedLists.zk g ν wbar t c k := by
  simp [roundedZ, ClmA4LocatingRoundedLists.zk, roundedH_eq_Hk, roundedU_eq_Uk]

private lemma roundedD_eq_Dk (g ν wbar t : ℝ) (c : Fin 4) (k : ℝ × ℝ) :
    roundedD g ν wbar (toRoundedCase c) k t = ClmA4LocatingRoundedLists.Dk g ν wbar t c k := by
  simp [roundedD, ClmA4LocatingRoundedLists.Dk, roundedJ0_eq_Jk0, roundedJ1_eq_Jk1,
    roundedU_eq_Uk, roundedV_eq_Vk]

private lemma roundedPhi_eq_phiList {l : ℕ} (hl : l ≠ 0) (y : ℝ) :
    roundedPhi l y = ClmA4LocatingRoundedLists.phiList l y := by
  simp [roundedPhi, ClmA4LocatingRoundedLists.phiList, hl, max_comm]

private lemma roundedREntry_eq_rk (g ν wbar t : ℝ) (c : Fin 4) (k : ℝ × ℝ) (l : ℕ) :
    roundedREntry g ν wbar (toRoundedCase c) k t l =
      ClmA4LocatingRoundedLists.rk g ν wbar t c k l := by
  by_cases hl : l = 0
  · simp [roundedREntry, ClmA4LocatingRoundedLists.rk, hl]
  · have hE : roundedExcess g ν wbar (toRoundedCase c) k t =
        if (c : ℕ) ≤ 2 then
          ClmA4LocatingRoundedLists.Vk g ν wbar t c k -
            ClmA4LocatingRoundedLists.Jk1 g ν wbar t c k
        else 0 := by
      have hV := roundedV_eq_Vk g ν wbar t c k
      have hJ := roundedJ1_eq_Jk1 g ν wbar t c k
      fin_cases c <;> simp [toRoundedCase, roundedExcess] at hV hJ ⊢ <;> simp [hV, hJ]
    simp [roundedREntry, ClmA4LocatingRoundedLists.rk, hl, hE, roundedH_eq_Hk,
      roundedPhi_eq_phiList hl]

private noncomputable def lem81K (m : ℕ) (y₀ y₁ : ℝ) : Finset (ℝ × ℝ) :=
  open Classical in
  let ωInv : ℝ := (2 ^ m : ℝ)
  let q₀ : ℤ := ⌊y₀ * ωInv⌋
  let q₁ : ℤ := ⌊y₁ * ωInv⌋
  let f₀ : ℝ := y₀ * ωInv - (q₀ : ℝ)
  let f₁ : ℝ := y₁ * ωInv - (q₁ : ℝ)
  let lo₀ : ℝ := (q₀ : ℝ) / ωInv
  let hi₀ : ℝ := ((q₀ + 1 : ℤ) : ℝ) / ωInv
  let lo₁ : ℝ := (q₁ : ℝ) / ωInv
  let hi₁ : ℝ := ((q₁ + 1 : ℤ) : ℝ) / ωInv
  let pDown : ℝ × ℝ := (lo₀, lo₁)
  let pMid : ℝ × ℝ := if f₀ ≤ f₁ then (lo₀, hi₁) else (hi₀, lo₁)
  let pUp : ℝ × ℝ := (hi₀, hi₁)
  {pDown} ∪ (if f₀ ≠ f₁ then {pMid} else ∅) ∪ (if 0 < min f₀ f₁ then {pUp} else ∅)

private noncomputable def lem81Rho (m : ℕ) (y₀ y₁ : ℝ) (k : ℝ × ℝ) : ℝ :=
  open Classical in
  let ωInv : ℝ := (2 ^ m : ℝ)
  let q₀ : ℤ := ⌊y₀ * ωInv⌋
  let q₁ : ℤ := ⌊y₁ * ωInv⌋
  let f₀ : ℝ := y₀ * ωInv - (q₀ : ℝ)
  let f₁ : ℝ := y₁ * ωInv - (q₁ : ℝ)
  let lo₀ : ℝ := (q₀ : ℝ) / ωInv
  let hi₀ : ℝ := ((q₀ + 1 : ℤ) : ℝ) / ωInv
  let lo₁ : ℝ := (q₁ : ℝ) / ωInv
  let hi₁ : ℝ := ((q₁ + 1 : ℤ) : ℝ) / ωInv
  let pDown : ℝ × ℝ := (lo₀, lo₁)
  let pMid : ℝ × ℝ := if f₀ ≤ f₁ then (lo₀, hi₁) else (hi₀, lo₁)
  let pUp : ℝ × ℝ := (hi₀, hi₁)
  (if k = pDown then 1 - max f₀ f₁ else 0) +
  (if f₀ ≠ f₁ ∧ k = pMid then |f₀ - f₁| else 0) +
  (if 0 < min f₀ f₁ ∧ k = pUp then min f₀ f₁ else 0)

theorem lem81_apply (h_lem_8_1 : S_lem_8_1)
    (m : ℕ) (a₀ a₁ d₁ g ν wbar : ℝ)
    (hg0 : 0 < g) (hg1 : g < 1) (hν0 : 0 ≤ ν) (hνw : ν < wbar)
    (ha1_le : a₁ < 2 → a₁ + d₁ ≤ 2)
    {n : ℕ} (d : Fin n → ℝ) (i : Fin n) (H U V : ℝ) (c : Fin 4)
    (hprof : ClmA4LocatingRoundedLists.ProfileInRect d i a₀
      (ClmA4LocatingRoundedLists.omega m) a₁ d₁ g ν wbar H U V)
    (hcase : ClmA4LocatingRoundedLists.CaseOfProfile d i a₁ g H c)
    (hsupp :
      open Classical in
      let t := d i
      let y₀ := (1 - U) / (g * H) - ClmA4LocatingRoundedLists.layerDelta0 g H t
      let y₁ := (U - V) / ((1 - g) * H) - ClmA4LocatingRoundedLists.layerDelta1 g H t
      let ωInv : ℝ := (2 ^ m : ℝ)
      let q₀ : ℤ := ⌊y₀ * ωInv⌋
      let q₁ : ℤ := ⌊y₁ * ωInv⌋
      let f₀ : ℝ := y₀ * ωInv - (q₀ : ℝ)
      let f₁ : ℝ := y₁ * ωInv - (q₁ : ℝ)
      let lo₀ : ℝ := (q₀ : ℝ) / ωInv
      let hi₀ : ℝ := ((q₀ + 1 : ℤ) : ℝ) / ωInv
      let lo₁ : ℝ := (q₁ : ℝ) / ωInv
      let hi₁ : ℝ := ((q₁ + 1 : ℤ) : ℝ) / ωInv
      let pDown : ℝ × ℝ := (lo₀, lo₁)
      let pMid : ℝ × ℝ := if f₀ ≤ f₁ then (lo₀, hi₁) else (hi₀, lo₁)
      let pUp : ℝ × ℝ := (hi₀, hi₁)
      let K : Finset (ℝ × ℝ) :=
        {pDown} ∪ (if f₀ ≠ f₁ then {pMid} else ∅) ∪ (if 0 < min f₀ f₁ then {pUp} else ∅)
      let ρ : ℝ × ℝ → ℝ := fun k =>
        (if k = pDown then 1 - max f₀ f₁ else 0) +
        (if f₀ ≠ f₁ ∧ k = pMid then |f₀ - f₁| else 0) +
        (if 0 < min f₀ f₁ ∧ k = pUp then min f₀ f₁ else 0)
      ClmA4LocatingRoundedLists.roundSupport (ClmA4LocatingRoundedLists.omega m) y₀ y₁ = K ∧
      (∀ k : ℝ × ℝ,
        ClmA4LocatingRoundedLists.roundPairProb (ClmA4LocatingRoundedLists.omega m) y₀ y₁ k = ρ k)) :
    let t := d i
    let y₀ := (1 - U) / (g * H) - ClmA4LocatingRoundedLists.layerDelta0 g H t
    let y₁ := (U - V) / ((1 - g) * H) - ClmA4LocatingRoundedLists.layerDelta1 g H t
    let supp := ClmA4LocatingRoundedLists.roundSupport (ClmA4LocatingRoundedLists.omega m) y₀ y₁
    let lam := fun k =>
      ClmA4LocatingRoundedLists.roundPairProb (ClmA4LocatingRoundedLists.omega m) y₀ y₁ k * H /
        ClmA4LocatingRoundedLists.Hk g ν wbar t c k
    (∀ k ∈ supp, 0 < ClmA4LocatingRoundedLists.Hk g ν wbar t c k) ∧
    (∀ k ∈ supp, 0 ≤ lam k) ∧
    (∑ k ∈ supp, lam k = 1) ∧
    (∑ k ∈ supp, lam k * (ClmA4LocatingRoundedLists.zk g ν wbar t c k).1 = H) ∧
    (∑ k ∈ supp, lam k * (ClmA4LocatingRoundedLists.zk g ν wbar t c k).2 = U) ∧
    (∑ k ∈ supp, lam k * (ClmA4LocatingRoundedLists.Dk g ν wbar t c k).1 =
      (ClmA4LocatingRoundedLists.Dvec g H U V t).1) ∧
    (∑ k ∈ supp, lam k * (ClmA4LocatingRoundedLists.Dk g ν wbar t c k).2 =
      (ClmA4LocatingRoundedLists.Dvec g H U V t).2) ∧
    (∀ q : ℕ, ∑ k ∈ supp, lam k * ClmA4LocatingRoundedLists.rk g ν wbar t c k q =
      ClmA4LocatingRoundedLists.rStar g H V t y₀ y₁ q) := by
  rcases hprof with ⟨hd_nn, hd_sum, hd_M, ht_pos, hH_pos, hroot, hU_eq, hV_eq, hgH_lt,
    _, _, ha1_lo, ha1_hi⟩
  intro t y₀ y₁ supp lam
  let d' : ULift (Fin n) → ℝ := fun x => d x.down
  let i' : ULift (Fin n) := ULift.up i
  have hd'_nn : ∀ j, 0 ≤ d' j := fun j => hd_nn j.down
  have hd'_sum : ∑ j, d' j = 1 := by
    rw [Fintype.sum_equiv Equiv.ulift d' d (fun _ => rfl), hd_sum]
  have hd'_M : ∀ j, d' j ≤ 66 / 100 := fun j => by
    simpa [ClmA4LocatingRoundedLists.M_const] using hd_M j.down
  have hU' : (∑ j, max (d' j - g * H) 0) = U := by
    rw [Fintype.sum_equiv Equiv.ulift (fun j => max (d' j - g * H) 0)
      (fun j => max 0 (d j - g * H)) (fun j => max_comm _ _)]
    exact hU_eq.symm
  have hV' : (∑ j, max (d' j - H) 0) = V := by
    rw [Fintype.sum_equiv Equiv.ulift (fun j => max (d' j - H) 0)
      (fun j => max 0 (d j - H)) (fun j => max_comm _ _)]
    exact hV_eq.symm
  have hH_root' : (∑ j, max (d' j - H) 0) + ν * (∑ j, max (d' j - g * H) 0) = wbar := by
    rw [hV', hU', hV_eq, hU_eq, hroot]
  have hgH_lt' : g * H < 34 / 100 := by
    unfold ClmA4LocatingRoundedLists.M_const at hgH_lt; linarith
  have hc' : roundedCaseCond g H
      (((∑ j, max (d' j - g * H) 0) - (∑ j, max (d' j - H) 0)) / ((1 - g) * H))
      (d' i') (∀ j, j ≠ i' → d' j ≤ H) (toRoundedCase c) := by
    rw [hU', hV']
    change roundedCaseCond g H ((U - V) / ((1 - g) * H)) (d i)
      (∀ j : ULift (Fin n), j ≠ ULift.up i → d j.down ≤ H) (toRoundedCase c)
    unfold ClmA4LocatingRoundedLists.CaseOfProfile at hcase
    fin_cases c
    · simp only [Fin.zero_eta, ↓reduceIte] at hcase
      exact ⟨ht_pos, hcase⟩
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte] at hcase
      exact hcase
    · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] at hcase
      exact ⟨hcase.1, hcase.2.trans ha1_lo⟩
    · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] at hcase
      refine ⟨hcase.1, ?_⟩
      have hn1_le : (U - V) / ((1 - g) * H) ≤ 2 := ha1_hi.trans (ha1_le hcase.2.1)
      rcases lt_or_eq_of_le hn1_le with hlt | heq
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, fun j hj => ?_⟩
        exact hcase.2.2 i j.down (fun h => hj (ULift.ext _ _ h.symm)) hcase.1
  have h81 := h_lem_8_1 d' hd'_nn hd'_sum hd'_M i' ht_pos g ν wbar H hg0 hg1 hν0 hνw hH_pos
    hH_root' hgH_lt' (toRoundedCase c) hc' m
  let y₀' : ℝ := (1 - ∑ j, max (d' j - g * H) 0) / (g * H) - min 1 (d' i' / (g * H))
  let y₁' : ℝ :=
    ((∑ j, max (d' j - g * H) 0) - (∑ j, max (d' j - H) 0)) / ((1 - g) * H) -
      min 1 (max (d' i' - g * H) 0 / ((1 - g) * H))
  have hy₀' : y₀' = y₀ := by
    dsimp only [y₀', y₀, ClmA4LocatingRoundedLists.layerDelta0, t]
    rw [hU']
  have hy₁' : y₁' = y₁ := by
    dsimp only [y₁', y₁, ClmA4LocatingRoundedLists.layerDelta1, t]
    rw [hU', hV']
    dsimp only [d', i']
    rw [max_comm (d i - g * H) 0]
  have h81' :
      let K' := lem81K m y₀' y₁'
      let lam' : ℝ × ℝ → ℝ := fun k => lem81Rho m y₀' y₁' k * H / roundedH g ν wbar (toRoundedCase c) k t
      (∀ k ∈ K', 0 < roundedH g ν wbar (toRoundedCase c) k t) ∧
        ∑ k ∈ K', lam' k = 1 ∧
        ∑ k ∈ K', lam' k • roundedZ g ν wbar (toRoundedCase c) k t =
          (H, ∑ j, max (d' j - g * H) 0) ∧
        ∑ k ∈ K', lam' k • roundedD g ν wbar (toRoundedCase c) k t =
          (max (t - g * H) 0 - t * ∑ j, max (d' j - g * H) 0,
           max (t - H) 0 - t * ∑ j, max (d' j - H) 0) ∧
        ∀ l : ℕ, 1 ≤ l →
          ∑ k ∈ K', lam' k * roundedREntry g ν wbar (toRoundedCase c) k t l =
            (if l = 1 then (∑ j, max (d' j - H) 0) - max (t - H) 0 else 0) +
              H * (g * roundedPhi l y₀' + (1 - g) * roundedPhi l y₁') := h81
  have hsupp' : supp = lem81K m y₀ y₁ ∧
      ∀ k : ℝ × ℝ,
        ClmA4LocatingRoundedLists.roundPairProb (ClmA4LocatingRoundedLists.omega m) y₀ y₁ k =
          lem81Rho m y₀ y₁ k :=
    hsupp
  rcases h81' with ⟨hHk_pos', hlam_sum', hz_sum', hD_sum', hr_sum'⟩
  have hK_eq : lem81K m y₀' y₁' = supp := by rw [hy₀', hy₁', hsupp'.1]
  have hlam_eq : ∀ k : ℝ × ℝ,
      lem81Rho m y₀' y₁' k * H / roundedH g ν wbar (toRoundedCase c) k t = lam k := by
    intro k
    rw [hy₀', hy₁', ← hsupp'.2 k, roundedH_eq_Hk]
  have hHk_pos : ∀ k ∈ supp, 0 < ClmA4LocatingRoundedLists.Hk g ν wbar t c k := by
    intro k hk
    rw [← roundedH_eq_Hk]
    exact hHk_pos' k (hK_eq.symm ▸ hk)
  have hlam_nn : ∀ k ∈ supp, 0 ≤ lam k := by
    intro k hk
    exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg hH_pos.le) (hHk_pos k hk).le
  have hlam_sum : ∑ k ∈ supp, lam k = 1 := by
    simpa only [hK_eq, hlam_eq] using hlam_sum'
  have hz_sum : ∑ k ∈ supp, lam k • ClmA4LocatingRoundedLists.zk g ν wbar t c k = (H, U) := by
    simpa only [hK_eq, hlam_eq, roundedZ_eq_zk, hU'] using hz_sum'
  have hz1 : ∑ k ∈ supp, lam k * (ClmA4LocatingRoundedLists.zk g ν wbar t c k).1 = H := by
    have := congrArg Prod.fst hz_sum
    simpa [Prod.fst_sum, smul_eq_mul] using this
  have hz2 : ∑ k ∈ supp, lam k * (ClmA4LocatingRoundedLists.zk g ν wbar t c k).2 = U := by
    have := congrArg Prod.snd hz_sum
    simpa [Prod.snd_sum, smul_eq_mul] using this
  have hD_sum : ∑ k ∈ supp, lam k • ClmA4LocatingRoundedLists.Dk g ν wbar t c k =
      ClmA4LocatingRoundedLists.Dvec g H U V t := by
    have := hD_sum'
    simp only [hK_eq, hlam_eq, roundedD_eq_Dk, hU', hV'] at this
    simpa [ClmA4LocatingRoundedLists.Dvec, max_comm] using this
  have hD1 : ∑ k ∈ supp, lam k * (ClmA4LocatingRoundedLists.Dk g ν wbar t c k).1 =
      (ClmA4LocatingRoundedLists.Dvec g H U V t).1 := by
    have := congrArg Prod.fst hD_sum
    simpa [Prod.fst_sum, smul_eq_mul] using this
  have hD2 : ∑ k ∈ supp, lam k * (ClmA4LocatingRoundedLists.Dk g ν wbar t c k).2 =
      (ClmA4LocatingRoundedLists.Dvec g H U V t).2 := by
    have := congrArg Prod.snd hD_sum
    simpa [Prod.snd_sum, smul_eq_mul] using this
  have hr_sum : ∀ q : ℕ, ∑ k ∈ supp, lam k * ClmA4LocatingRoundedLists.rk g ν wbar t c k q =
      ClmA4LocatingRoundedLists.rStar g H V t y₀ y₁ q := by
    intro q
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp [ClmA4LocatingRoundedLists.rk, ClmA4LocatingRoundedLists.rStar]
    · have hq_ne : q ≠ 0 := hq.ne'
      have hthis := hr_sum' q hq
      simp only [hK_eq, hlam_eq, roundedREntry_eq_rk, hV'] at hthis
      simp only [hy₀', hy₁', roundedPhi_eq_phiList hq_ne] at hthis
      rw [hthis]
      unfold ClmA4LocatingRoundedLists.rStar
      rw [if_neg hq_ne]
      by_cases hq1 : q = 1
      · simp [hq1, max_comm (t - H) 0]
      · simp [hq1]
  exact ⟨hHk_pos, hlam_nn, hlam_sum, hz1, hz2, hD1, hD2, hr_sum⟩

end UL.Proof_clm_a4_locating_rounded_lists.RaceT
