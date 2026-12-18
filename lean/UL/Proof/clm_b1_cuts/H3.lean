import Mathlib
import UL.Stmt.clm_b1_cuts
import UL.Proof.clm_b1_cuts.H2
set_option autoImplicit false

namespace UL

namespace Proof_clm_b1_cuts

lemma part2b_exposure :
    (∀ q ∈ Set.Icc (0 : ℝ) maxExposure, ∀ t : ℝ, min maxExposure (q + 0 * t) = q) ∧
    (∀ q ∈ Set.Icc (0 : ℝ) maxExposure,
      ∃ m : Fin 11, q ∈ Set.Icc (exposureKnot m.castSucc) (exposureKnot m.succ)) ∧
    (∀ (m : Fin 11) (T : CostTable) (τ : Fin 4) (e : Fin 2) (v : ℝ),
      let q : ℝ → ℝ := fun xi => (1 - xi) * exposureKnot m.castSucc + xi * exposureKnot m.succ
      (∃ aF bF : ℝ, ∀ xi ∈ Set.Icc (0 : ℝ) 1, T.eval τ e (q xi) v = aF + bF * xi) ∧
      (∃ aa ba : ℝ, ∀ xi ∈ Set.Icc (0 : ℝ) 1, T.evalBaseline (q xi) = aa + ba * xi)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq t
    rw [zero_mul, add_zero, min_eq_right hq.2]
  · intro q hq
    obtain ⟨m, hm0, hm1⟩ := partition_interval 10 exposureKnot q
      (fun k => exposureKnot_mono (Fin.castSucc_le_succ k))
      (exposureKnot_zero ▸ hq.1) (exposureKnot_eleven ▸ hq.2)
    exact ⟨m, ⟨hm0, hm1⟩⟩
  · intro m T τ e v
    dsimp only
    let q : ℝ → ℝ := fun xi => (1 - xi) * exposureKnot m.castSucc + xi * exposureKnot m.succ
    have hlt : exposureKnot m.castSucc < exposureKnot m.succ :=
      exposureKnot_strictMono Fin.castSucc_lt_succ
    have hne : exposureKnot m.succ - exposureKnot m.castSucc ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hmem : ∀ xi ∈ Set.Icc (0 : ℝ) 1,
        exposureKnot m.castSucc ≤ q xi ∧ q xi ≤ exposureKnot m.succ := by
      intro xi hxi
      constructor <;> dsimp only [q] <;> nlinarith [hxi.1, hxi.2, hlt]
    have hratio : ∀ xi : ℝ,
        (q xi - exposureKnot m.castSucc) / (exposureKnot m.succ - exposureKnot m.castSucc) = xi := by
      intro xi
      dsimp only [q]
      field_simp [hne]
      ring
    have heval : ∀ (g : Fin 12 → ℝ),
        ∃ a b : ℝ, ∀ xi ∈ Set.Icc (0 : ℝ) 1, exposureInterp g (q xi) = a + b * xi := by
      intro g
      refine ⟨g m.castSucc, g m.succ - g m.castSucc, fun xi hxi => ?_⟩
      rw [exposureInterp_eq_affine_on_Icc g m (hmem xi hxi).1 (hmem xi hxi).2, hratio xi]
      ring
    exact ⟨heval (fun j => T.evalAtKnot τ e j v), heval T.a⟩

private lemma finite_rat_partition (hiQ : ℚ) (hhi : 0 < hiQ) (cutsQ : Finset ℚ)
    (hbounds : ∀ q ∈ cutsQ, 0 < q ∧ q < hiQ) (cutsSet : Set ℝ)
    (hiff : ∀ x : ℝ, x ∈ cutsSet ↔ ∃ q ∈ cutsQ, (q : ℝ) = x) :
    ∃ (K : ℕ) (pts : Fin (K + 1) → ℝ),
      StrictMono pts ∧ pts 0 = 0 ∧ pts (Fin.last K) = (hiQ : ℝ) ∧
      (∀ c : ℝ, c ∈ cutsSet ↔
        ∃ k : Fin (K + 1), 0 < (k : ℕ) ∧ (k : ℕ) < K ∧ pts k = c) ∧
      (∀ k : Fin K, Disjoint (Set.Ioo (pts k.castSucc) (pts k.succ)) cutsSet) := by
  let allPtsQ : Finset ℚ := insert 0 (insert hiQ cutsQ)
  have h0mem : (0 : ℚ) ∈ allPtsQ := Finset.mem_insert_self _ _
  have hhimem : hiQ ∈ allPtsQ := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hcard1 : 1 < allPtsQ.card := Finset.one_lt_card.mpr ⟨0, h0mem, hiQ, hhimem, hhi.ne⟩
  let K : ℕ := allPtsQ.card - 1
  have hK : allPtsQ.card = K + 1 := by omega
  let emb := allPtsQ.orderEmbOfFin hK
  let pts : Fin (K + 1) → ℝ := fun k => (emb k : ℝ)
  have hStrict : StrictMono pts := fun _ _ hij => Rat.cast_lt.mpr (emb.strictMono hij)
  have hAllBounds : ∀ q ∈ allPtsQ, 0 ≤ q ∧ q ≤ hiQ := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact ⟨le_rfl, hhi.le⟩
    · rcases Finset.mem_insert.mp hq' with rfl | hq''
      · exact ⟨hhi.le, le_rfl⟩
      · exact ⟨(hbounds q hq'').1.le, (hbounds q hq'').2.le⟩
  have h0eq : pts 0 = 0 := by
    have hz : (0 : Fin (K + 1)) = ⟨0, Nat.succ_pos K⟩ := rfl
    have hemb0 : emb ⟨0, Nat.succ_pos K⟩ = allPtsQ.min' ⟨0, h0mem⟩ :=
      Finset.orderEmbOfFin_zero hK (Nat.succ_pos K)
    have hmin : allPtsQ.min' ⟨0, h0mem⟩ = 0 :=
      le_antisymm (Finset.min'_le _ _ h0mem)
        (Finset.le_min' _ _ _ fun q hq => (hAllBounds q hq).1)
    simp only [pts, hz, hemb0, hmin, Rat.cast_zero]
  have hKeq : pts (Fin.last K) = (hiQ : ℝ) := by
    have hl : Fin.last K = ⟨(K + 1) - 1, Nat.sub_lt (Nat.succ_pos K) (Nat.succ_pos 0)⟩ :=
      Fin.ext (by simp)
    have hembK : emb ⟨(K + 1) - 1, Nat.sub_lt (Nat.succ_pos K) (Nat.succ_pos 0)⟩ =
        allPtsQ.max' ⟨hiQ, hhimem⟩ :=
      Finset.orderEmbOfFin_last hK (Nat.succ_pos K)
    have hmax : allPtsQ.max' ⟨hiQ, hhimem⟩ = hiQ :=
      le_antisymm (Finset.max'_le _ _ _ fun q hq => (hAllBounds q hq).2)
        (Finset.le_max' _ _ hhimem)
    simp only [pts, hl, hembK, hmax]
  refine ⟨K, pts, hStrict, h0eq, hKeq, ?_, ?_⟩
  · intro x
    rw [hiff]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hqall : q ∈ allPtsQ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq)
      have hqrange : q ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hqall
      rcases hqrange with ⟨k, hk⟩
      have hqb := hbounds q hq
      have hk0 : k ≠ 0 := by
        intro heq; subst heq
        have : (0 : ℝ) < pts 0 := by simpa [pts, hk] using Rat.cast_lt (K := ℝ).mpr hqb.1
        linarith [h0eq]
      have hkK : k ≠ Fin.last K := by
        intro heq; subst heq
        have : pts (Fin.last K) < (hiQ : ℝ) := by simpa [pts, hk] using Rat.cast_lt (K := ℝ).mpr hqb.2
        linarith [hKeq]
      refine ⟨k, Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h)),
        lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (fun h => hkK (Fin.ext h)), by simp [pts, hk]⟩
    · rintro ⟨k, hk0, hkK, rfl⟩
      have hmem : emb k ∈ allPtsQ := Finset.orderEmbOfFin_mem allPtsQ hK k
      have hkpos : (0 : Fin (K + 1)) < k := hk0
      have hklt : k < Fin.last K := hkK
      have hgt0 : (0 : ℚ) < emb k := Rat.cast_lt.mp (by simpa [pts, h0eq] using hStrict hkpos)
      have hlthi : emb k < hiQ := Rat.cast_lt.mp (by simpa [pts, hKeq] using hStrict hklt)
      refine ⟨emb k, ?_, rfl⟩
      rcases Finset.mem_insert.mp hmem with h | h
      · exact absurd h hgt0.ne'
      · rcases Finset.mem_insert.mp h with h | h
        · exact absurd h hlthi.ne
        · exact h
  · intro k
    rw [Set.disjoint_left]
    intro x hxIoo hxcut
    rw [hiff] at hxcut
    rcases hxcut with ⟨q, hq, rfl⟩
    have hqall : q ∈ allPtsQ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq)
    have hqrange : q ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hqall
    rcases hqrange with ⟨m, hm⟩
    have h1 : k.castSucc < m := hStrict.lt_iff_lt.mp (by simpa [pts, hm] using hxIoo.1)
    have h2 : m < k.succ := hStrict.lt_iff_lt.mp (by simpa [pts, hm] using hxIoo.2)
    have h1' : (k : ℕ) < (m : ℕ) := h1
    have h2' : (m : ℕ) < (k : ℕ) + 1 := h2
    omega

private def meshPointQ (j : ℕ) : ℚ := (j : ℚ) / (meshN : ℚ)

private lemma meshPointQ_cast (j : ℕ) : ((meshPointQ j : ℚ) : ℝ) = meshPoint j := by
  simp [meshPointQ, meshPoint]

private def singleCutsQ : Finset ℚ :=
  ((Finset.Ioo 0 meshN).image meshPointQ).filter (fun c => 0 < c ∧ c < 1)

private def twoCutsQ : Finset ℚ :=
  (((Finset.Ioo 0 meshN).image meshPointQ) ∪
    ((Finset.Ioo 0 meshN).image (fun j => sec7MQ * (1 - meshPointQ j) / meshPointQ j)) ∪
    ((Finset.Ioo 0 meshN).image (fun j => (1 - sec7MQ) * meshPointQ j))).filter
    (fun c => 0 < c ∧ c < 1 - sec7MQ)

lemma part2b_single_partition :
    ∃ (K₁ : ℕ) (pts₁ : Fin (K₁ + 1) → ℝ),
      StrictMono pts₁ ∧ pts₁ 0 = 0 ∧ pts₁ (Fin.last K₁) = 1 ∧
      (∀ c : ℝ, c ∈ ClmB1Cuts.unmarkedSingleCuts ↔
        ∃ k : Fin (K₁ + 1), 0 < (k : ℕ) ∧ (k : ℕ) < K₁ ∧ pts₁ k = c) ∧
      (∀ k : Fin K₁, Disjoint (Set.Ioo (pts₁ k.castSucc) (pts₁ k.succ)) ClmB1Cuts.unmarkedSingleCuts) := by
  have h := finite_rat_partition 1 (by norm_num) singleCutsQ
    (fun q hq => (Finset.mem_filter.mp hq).2) ClmB1Cuts.unmarkedSingleCuts (fun x => by
      constructor
      · rintro ⟨⟨hx0, hx1⟩, j, hj0, hjN, rfl⟩
        refine ⟨meshPointQ j, ?_, meshPointQ_cast j⟩
        rw [singleCutsQ, Finset.mem_filter]
        refine ⟨Finset.mem_image.mpr ⟨j, Finset.mem_Ioo.mpr ⟨hj0, hjN⟩, rfl⟩, ?_⟩
        exact ⟨Rat.cast_lt (K := ℝ).mp (by rw [Rat.cast_zero, meshPointQ_cast]; exact hx0),
          Rat.cast_lt (K := ℝ).mp (by rw [Rat.cast_one, meshPointQ_cast]; exact hx1)⟩
      · rintro ⟨q, hq, rfl⟩
        rw [singleCutsQ, Finset.mem_filter, Finset.mem_image] at hq
        rcases hq with ⟨⟨j, hj, rfl⟩, hq0, hq1⟩
        rw [Finset.mem_Ioo] at hj
        exact ⟨⟨by simpa using Rat.cast_lt (K := ℝ).mpr hq0,
          by simpa using Rat.cast_lt (K := ℝ).mpr hq1⟩, j, hj.1, hj.2, meshPointQ_cast j⟩)
  simpa using h

lemma part2b_two_partition :
    ∃ (K₂ : ℕ) (pts₂ : Fin (K₂ + 1) → ℝ),
      StrictMono pts₂ ∧ pts₂ 0 = 0 ∧ pts₂ (Fin.last K₂) = 1 - sec7M ∧
      (∀ c : ℝ, c ∈ ClmB1Cuts.unmarkedTwoCuts ↔
        ∃ k : Fin (K₂ + 1), 0 < (k : ℕ) ∧ (k : ℕ) < K₂ ∧ pts₂ k = c) ∧
      (∀ k : Fin K₂, Disjoint (Set.Ioo (pts₂ k.castSucc) (pts₂ k.succ)) ClmB1Cuts.unmarkedTwoCuts) := by
  have hhi : (0 : ℚ) < 1 - sec7MQ := by norm_num [sec7MQ]
  have h := finite_rat_partition (1 - sec7MQ) hhi twoCutsQ
    (fun q hq => (Finset.mem_filter.mp hq).2) ClmB1Cuts.unmarkedTwoCuts (fun x => by
      constructor
      · rintro ⟨⟨hx0, hx1⟩, j, hj0, hjN, hc | hc | hc⟩
        · refine ⟨meshPointQ j, ?_, by rw [hc, meshPointQ_cast]⟩
          rw [twoCutsQ, Finset.mem_filter]
          refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨j, Finset.mem_Ioo.mpr ⟨hj0, hjN⟩, rfl⟩)), ?_⟩
          exact ⟨Rat.cast_lt (K := ℝ).mp (by rw [Rat.cast_zero, meshPointQ_cast, ← hc]; exact hx0),
            Rat.cast_lt (K := ℝ).mp (by push_cast; rw [meshPointQ_cast, ← hc]; exact hx1)⟩
        · refine ⟨sec7MQ * (1 - meshPointQ j) / meshPointQ j, ?_, ?_⟩
          · rw [twoCutsQ, Finset.mem_filter]
            refine ⟨Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨j, Finset.mem_Ioo.mpr ⟨hj0, hjN⟩, rfl⟩)), ?_⟩
            have hcast : ((sec7MQ * (1 - meshPointQ j) / meshPointQ j : ℚ) : ℝ) = x := by
              push_cast; rw [meshPointQ_cast]; exact hc.symm
            exact ⟨Rat.cast_lt (K := ℝ).mp (by rw [Rat.cast_zero, hcast]; exact hx0),
              Rat.cast_lt (K := ℝ).mp (by rw [hcast, Rat.cast_sub, Rat.cast_one]; exact hx1)⟩
          · push_cast; rw [meshPointQ_cast]; exact hc.symm
        · refine ⟨(1 - sec7MQ) * meshPointQ j, ?_, ?_⟩
          · rw [twoCutsQ, Finset.mem_filter]
            refine ⟨Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨j, Finset.mem_Ioo.mpr ⟨hj0, hjN⟩, rfl⟩), ?_⟩
            have hcast : (((1 - sec7MQ) * meshPointQ j : ℚ) : ℝ) = x := by
              push_cast; rw [meshPointQ_cast]; exact hc.symm
            exact ⟨Rat.cast_lt (K := ℝ).mp (by rw [Rat.cast_zero, hcast]; exact hx0),
              Rat.cast_lt (K := ℝ).mp (by rw [hcast, Rat.cast_sub, Rat.cast_one]; exact hx1)⟩
          · push_cast; rw [meshPointQ_cast]; exact hc.symm
      · rintro ⟨q, hq, rfl⟩
        rw [twoCutsQ, Finset.mem_filter] at hq
        rcases hq with ⟨hqmem, hq0, hq1⟩
        have hxbounds : (q : ℝ) ∈ Set.Ioo (0 : ℝ) (1 - sec7M) :=
          ⟨by simpa using Rat.cast_lt (K := ℝ).mpr hq0,
           by simpa [sec7M] using Rat.cast_lt (K := ℝ).mpr hq1⟩
        refine ⟨hxbounds, ?_⟩
        rcases Finset.mem_union.mp hqmem with hq12 | hq3
        · rcases Finset.mem_union.mp hq12 with hq1' | hq2'
          · rcases Finset.mem_image.mp hq1' with ⟨j, hj, rfl⟩
            rw [Finset.mem_Ioo] at hj
            exact ⟨j, hj.1, hj.2, Or.inl (meshPointQ_cast j)⟩
          · rcases Finset.mem_image.mp hq2' with ⟨j, hj, rfl⟩
            rw [Finset.mem_Ioo] at hj
            refine ⟨j, hj.1, hj.2, Or.inr (Or.inl ?_)⟩
            push_cast; rw [meshPointQ_cast]; rfl
        · rcases Finset.mem_image.mp hq3 with ⟨j, hj, rfl⟩
          rw [Finset.mem_Ioo] at hj
          refine ⟨j, hj.1, hj.2, Or.inr (Or.inr ?_)⟩
          push_cast; rw [meshPointQ_cast]; rfl)
  simpa [sec7M] using h

lemma meshN_pos : (0 : ℝ) < (meshN : ℝ) := by norm_num [meshN]

lemma meshPoint_zero : meshPoint 0 = 0 := by simp [meshPoint]

lemma meshPoint_meshN : meshPoint meshN = 1 := by simp [meshPoint, meshN]

lemma meshPoint_lt {j k : ℕ} (h : j < k) : meshPoint j < meshPoint k :=
  div_lt_div_of_pos_right (Nat.cast_lt.mpr h) meshN_pos

private lemma mesh_cover_aux :
    ∀ (n : ℕ) (r : ℝ), 0 ≤ r → r ≤ meshPoint n →
      (n = 0 ∧ r = 0) ∨ ∃ k < n, r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)) := by
  intro n
  induction n with
  | zero =>
    intro r hr0 hrn; rw [meshPoint_zero] at hrn; exact Or.inl ⟨rfl, le_antisymm hrn hr0⟩
  | succ n ih =>
    intro r hr0 hrn
    by_cases hle : r ≤ meshPoint n
    · rcases ih r hr0 hle with ⟨rfl, rfl⟩ | ⟨k, hk, hmem⟩
      · exact Or.inr ⟨0, Nat.succ_pos 0, by
          simpa [meshPoint_zero] using (meshPoint_lt (Nat.zero_lt_succ 0)).le⟩
      · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, hmem⟩
    · refine Or.inr ⟨n, Nat.lt_succ_self n, ⟨(lt_of_not_ge hle).le, hrn⟩⟩

lemma mesh_cover {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k < meshN, r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)) := by
  have h := mesh_cover_aux meshN r hr.1 (by simpa [meshPoint_meshN] using hr.2)
  rcases h with ⟨h0, _⟩ | h
  · simp [meshN] at h0
  · exact h

lemma meshInterp_eq_on_interval (f : ℕ → ℝ) {k : ℕ} (hk : k < meshN)
    {r : ℝ} (hr : r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1))) :
    meshInterp f r =
      f k * (1 + (k : ℝ) - (meshN : ℝ) * r) + f (k + 1) * ((meshN : ℝ) * r - (k : ℝ)) := by
  unfold meshInterp
  let g : ℕ → ℝ := fun j => f j * max 0 (1 - |((meshN : ℝ) * r - (j : ℝ))|)
  have hr_scaled : (k : ℝ) ≤ (meshN : ℝ) * r ∧ (meshN : ℝ) * r ≤ (k : ℝ) + 1 := by
    have h1 := hr.1
    have h2 := hr.2
    unfold meshPoint at h1 h2
    rw [div_le_iff₀ meshN_pos] at h1
    rw [le_div_iff₀ meshN_pos] at h2
    push_cast at h2
    exact ⟨by linarith, by linarith⟩
  have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (meshN + 1) := by
    intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_range]; rcases hj with rfl | rfl <;> omega
  have hzero : ∀ j ∈ Finset.range (meshN + 1), j ∉ ({k, k + 1} : Finset ℕ) → g j = 0 := by
    intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    dsimp [g]
    have habs : 1 ≤ |((meshN : ℝ) * r - (j : ℝ))| := by
      rcases Nat.lt_or_gt_of_ne hj.1 with hjk | hkj
      · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjk
        exact (by linarith [hr_scaled.1] : (1 : ℝ) ≤ (meshN : ℝ) * r - (j : ℝ)).trans (le_abs_self _)
      · have hkj1 : k + 1 < j := by omega
        have : (k : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hkj1
        exact (by linarith [hr_scaled.2] : (1 : ℝ) ≤ -((meshN : ℝ) * r - (j : ℝ))).trans (neg_le_abs _)
    rw [max_eq_left (sub_nonpos.mpr habs), mul_zero]
  have hsum : ∑ j ∈ Finset.range (meshN + 1), g j = ∑ j ∈ ({k, k + 1} : Finset ℕ), g j :=
    (Finset.sum_subset hsub hzero).symm
  change ∑ j ∈ Finset.range (meshN + 1), g j = _
  rw [hsum, Finset.sum_pair (by omega)]
  dsimp [g]
  have hwk : max 0 (1 - |((meshN : ℝ) * r - (k : ℝ))|) = 1 + (k : ℝ) - (meshN : ℝ) * r := by
    rw [abs_of_nonneg (sub_nonneg.mpr hr_scaled.1)]
    rw [max_eq_right (by linarith [hr_scaled.2])]
    ring
  have hwk1 : max 0 (1 - |((meshN : ℝ) * r - ((k + 1 : ℕ) : ℝ))|) =
      (meshN : ℝ) * r - (k : ℝ) := by
    push_cast
    rw [abs_of_nonpos (by linarith [hr_scaled.2])]
    rw [max_eq_right (by linarith [hr_scaled.1])]
    ring
  rw [hwk, hwk1]

lemma basicControl_at_one_sub_meshPoint (t x : ℝ) {j : ℕ} (hj : j ≤ meshN) :
    basicControl t x (1 - meshPoint j) = smoothedControlBreakpoint t x 0 (meshPoint j) := by
  unfold basicControl smoothedControl meshInterp
  have h1sub : 1 - meshPoint j = meshPoint (meshN - j) := by
    unfold meshPoint
    rw [Nat.cast_sub hj]
    have hN : (meshN : ℝ) ≠ 0 := meshN_pos.ne'
    field_simp [hN]
  rw [h1sub, Finset.sum_eq_single (meshN - j)]
  · have hzero : ((meshN : ℝ) * meshPoint (meshN - j) - ((meshN - j : ℕ) : ℝ)) = 0 := by
      unfold meshPoint
      have hN : (meshN : ℝ) ≠ 0 := meshN_pos.ne'
      field_simp [hN]
      ring
    rw [hzero, abs_zero, sub_zero, max_eq_right (by norm_num), mul_one]
    dsimp only
    rw [← h1sub, sub_sub_cancel]
  · intro k hk hkne
    have hge : (1 : ℝ) ≤ |((meshN : ℝ) * meshPoint (meshN - j) - (k : ℝ))| := by
      have hN : (meshN : ℝ) ≠ 0 := meshN_pos.ne'
      have heq : (meshN : ℝ) * meshPoint (meshN - j) = ((meshN - j : ℕ) : ℝ) := by
        unfold meshPoint; field_simp [hN]
      rw [heq]
      have hne_int : ((meshN - j : ℕ) : ℤ) - (k : ℤ) ≠ 0 := fun h => hkne (by omega)
      have h1 : (1 : ℤ) ≤ |((meshN - j : ℕ) : ℤ) - (k : ℤ)| := Int.one_le_abs hne_int
      exact_mod_cast h1
    rw [max_eq_left (sub_nonpos.mpr hge), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma z0Bp_affine_on_Icc {t₀ t₁ v : ℝ}
    (x : ℝ → ℝ) (hx_aff : ∃ a b : ℝ, ∀ t ∈ Set.Icc t₀ t₁, x t = a * t + b)
    (hno : ∀ t ∈ Set.Ioo t₀ t₁, t * v ≠ x t * (1 - v)) :
    ∃ α β : ℝ, ∀ t ∈ Set.Icc t₀ t₁,
      smoothedControlBreakpoint t (x t) 0 v = α * t + β := by
  rcases hx_aff with ⟨a, b, hx⟩
  by_cases h_le : ∀ t ∈ Set.Icc t₀ t₁, t * v ≤ x t * (1 - v)
  · refine ⟨1, 0, fun t ht' => ?_⟩
    unfold smoothedControlBreakpoint
    rw [if_pos rfl, min_eq_left (h_le t ht')]
    ring
  · by_cases h_ge : ∀ t ∈ Set.Icc t₀ t₁, x t * (1 - v) ≤ t * v
    · refine ⟨(1 - v) * (1 + a), b * (1 - v), fun t ht' => ?_⟩
      unfold smoothedControlBreakpoint
      rw [if_pos rfl, min_eq_right (h_ge t ht'), hx t ht']
      ring
    · exfalso
      push_neg at h_le h_ge
      rcases h_le with ⟨ta, hta, hta_gt⟩
      rcases h_ge with ⟨tb, htb, htb_lt⟩
      have ha_diff : a * (1 - v) ≠ v := by
        intro heq
        have h1 : ta * v - x ta * (1 - v) = -b * (1 - v) := by
          rw [hx ta hta]; linear_combination -ta * heq
        have h2 : tb * v - x tb * (1 - v) = -b * (1 - v) := by
          rw [hx tb htb]; linear_combination -tb * heq
        linarith
      let tstar := b * (1 - v) / (v - a * (1 - v))
      have hne : v - a * (1 - v) ≠ 0 := sub_ne_zero.mpr ha_diff.symm
      have hval : ∀ t ∈ Set.Icc t₀ t₁,
          t * v - x t * (1 - v) = (v - a * (1 - v)) * (t - tstar) := by
        intro t ht'
        rw [hx t ht']
        dsimp [tstar]
        field_simp [hne]
        ring
      have hta_eq := hval ta hta
      have htb_eq := hval tb htb
      have hprod : (ta - tstar) * (tb - tstar) < 0 := by
        have h1 : (v - a * (1 - v)) * (ta - tstar) > 0 := by linarith
        have h2 : (v - a * (1 - v)) * (tb - tstar) < 0 := by linarith
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have : ta - tstar < 0 := by nlinarith
          have : tb - tstar > 0 := by nlinarith
          nlinarith
        · have : ta - tstar > 0 := by nlinarith
          have : tb - tstar < 0 := by nlinarith
          nlinarith
      have htstar_mem : tstar ∈ Set.Ioo t₀ t₁ := by
        rcases hta with ⟨hta0, hta1⟩
        rcases htb with ⟨htb0, htb1⟩
        constructor <;> nlinarith
      have hzero : tstar * v = x tstar * (1 - v) := by
        have := hval tstar ⟨htstar_mem.1.le, htstar_mem.2.le⟩
        linarith
      exact hno tstar htstar_mem hzero

private lemma basicControl_affine_of_bp_affine {t₀ t₁ : ℝ} (x : ℝ → ℝ)
    (hbp : ∀ k : Fin (meshN + 1), ∃ α β : ℝ, ∀ t ∈ Set.Icc t₀ t₁,
      basicControl t (x t) (1 - meshPoint k.val) = α * t + β) :
    ∀ r ∈ Set.Icc (0 : ℝ) 1, ∃ α β : ℝ, ∀ t ∈ Set.Icc t₀ t₁,
      basicControl t (x t) r = α * t + β := by
  intro r hr
  rcases mesh_cover hr with ⟨k, hk, hmem⟩
  have h1sub : ∀ j ≤ meshN, 1 - meshPoint (meshN - j) = meshPoint j := by
    intro j hj
    unfold meshPoint
    rw [Nat.cast_sub hj]
    have hN : (meshN : ℝ) ≠ 0 := meshN_pos.ne'
    field_simp [hN]
    ring
  have hk_bp := hbp ⟨meshN - k, by omega⟩
  have hk1_bp := hbp ⟨meshN - (k + 1), by omega⟩
  rcases hk_bp with ⟨α₀, β₀, haff₀⟩
  rcases hk1_bp with ⟨α₁, β₁, haff₁⟩
  let w₀ : ℝ := 1 + (k : ℝ) - (meshN : ℝ) * r
  let w₁ : ℝ := (meshN : ℝ) * r - (k : ℝ)
  refine ⟨α₀ * w₀ + α₁ * w₁, β₀ * w₀ + β₁ * w₁, fun t ht => ?_⟩
  have hEq0 : smoothedControlBreakpoint t (x t) 0 (1 - meshPoint k) = α₀ * t + β₀ := by
    have h := haff₀ t ht
    rw [basicControl_at_one_sub_meshPoint t (x t) (Nat.sub_le _ _)] at h
    have hmk : meshPoint (meshN - k) = 1 - meshPoint k := by linarith [h1sub k hk.le]
    rwa [hmk] at h
  have hEq1 : smoothedControlBreakpoint t (x t) 0 (1 - meshPoint (k + 1)) = α₁ * t + β₁ := by
    have h := haff₁ t ht
    rw [basicControl_at_one_sub_meshPoint t (x t) (Nat.sub_le _ _)] at h
    have hmk : meshPoint (meshN - (k + 1)) = 1 - meshPoint (k + 1) := by linarith [h1sub (k + 1) hk]
    rwa [hmk] at h
  unfold basicControl smoothedControl
  rw [meshInterp_eq_on_interval _ hk hmem, hEq0, hEq1]
  dsimp only [w₀, w₁]
  ring

private lemma bp_affine_endpoint {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (x : ℝ → ℝ)
    (hx_nonneg : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ x t)
    {k : Fin (meshN + 1)} (hk : k.val = 0 ∨ k.val = meshN) :
    ∃ α β : ℝ, ∀ t ∈ Set.Icc t₀ t₁,
      basicControl t (x t) (1 - meshPoint k.val) = α * t + β := by
  rcases hk with hk0 | hkN
  · refine ⟨1, 0, fun t ht => ?_⟩
    rw [basicControl_at_one_sub_meshPoint t (x t) (Nat.lt_succ_iff.mp k.isLt), hk0, meshPoint_zero]
    unfold smoothedControlBreakpoint
    rw [if_pos rfl, mul_zero, sub_zero, mul_one, mul_one, min_eq_left (hx_nonneg t ht)]
    ring
  · refine ⟨0, 0, fun t ht => ?_⟩
    rw [basicControl_at_one_sub_meshPoint t (x t) (Nat.lt_succ_iff.mp k.isLt), hkN, meshPoint_meshN]
    unfold smoothedControlBreakpoint
    rw [if_pos rfl, sub_self, mul_zero, mul_zero, zero_add, mul_one, min_eq_right (ht₀.trans ht.1)]
    ring

lemma part2b_single_affine (t₀ t₁ : ℝ) (ht₀ : 0 ≤ t₀) (_ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ 1)
    (hdisj : Disjoint (Set.Ioo t₀ t₁) ClmB1Cuts.unmarkedSingleCuts) :
    ∀ x ∈ ({fun _ : ℝ => (0 : ℝ), fun t : ℝ => 1 - t} : Set (ℝ → ℝ)),
      (∀ k : Fin (meshN + 1), ∃ α β : ℝ, ∀ t ∈ Set.Icc t₀ t₁,
        basicControl t (x t) (1 - meshPoint k.val) = α * t + β) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1, ∃ α β : ℝ, ∀ t ∈ Set.Icc t₀ t₁,
        basicControl t (x t) r = α * t + β) := by
  intro x hx
  have hbp : ∀ k : Fin (meshN + 1), ∃ α β : ℝ, ∀ t ∈ Set.Icc t₀ t₁,
      basicControl t (x t) (1 - meshPoint k.val) = α * t + β := by
    intro k
    by_cases hk0 : k.val = 0
    · exact bp_affine_endpoint ht₀ x (fun t ht => by
        rcases hx with rfl | rfl
        · exact le_rfl
        · exact sub_nonneg.mpr (ht.2.trans ht₁)) (Or.inl hk0)
    · by_cases hkN : k.val = meshN
      · exact bp_affine_endpoint ht₀ x (fun t ht => by
          rcases hx with rfl | rfl
          · exact le_rfl
          · exact sub_nonneg.mpr (ht.2.trans ht₁)) (Or.inr hkN)
      · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
        have hklt : k.val < meshN := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hkN
        have hv0 : 0 < meshPoint k.val := by simpa [meshPoint_zero] using meshPoint_lt hkpos
        have hv1 : meshPoint k.val < 1 := by simpa [meshPoint_meshN] using meshPoint_lt hklt
        have haff : ∃ α β : ℝ, ∀ t ∈ Set.Icc t₀ t₁,
            smoothedControlBreakpoint t (x t) 0 (meshPoint k.val) = α * t + β := by
          rcases hx with rfl | rfl
          · refine z0Bp_affine_on_Icc (fun _ => 0) ⟨0, 0, fun _ _ => by ring⟩ ?_
            intro t ht heq
            have ht_pos : 0 < t := lt_of_le_of_lt ht₀ ht.1
            nlinarith
          · refine z0Bp_affine_on_Icc (fun t => 1 - t) ⟨-1, 1, fun _ _ => by ring⟩ ?_
            intro t ht heq
            have ht_eq : t = meshPoint (meshN - k.val) := by
              unfold meshPoint
              rw [Nat.cast_sub hklt.le]
              have hN : (meshN : ℝ) ≠ 0 := meshN_pos.ne'
              have hvk : (meshN : ℝ) * meshPoint k.val = (k.val : ℝ) := by
                unfold meshPoint; field_simp [hN]
              have h1 : t = 1 - meshPoint k.val := by linarith
              rw [h1]
              unfold meshPoint
              field_simp [hN]
            have hmem : meshPoint (meshN - k.val) ∈ ClmB1Cuts.unmarkedSingleCuts := by
              have h0' : 0 < meshN - k.val := by omega
              have hN' : meshN - k.val < meshN := by omega
              exact ⟨⟨by simpa [meshPoint_zero] using meshPoint_lt h0',
                by simpa [meshPoint_meshN] using meshPoint_lt hN'⟩,
                meshN - k.val, h0', hN', rfl⟩
            exact Set.disjoint_left.mp hdisj (ht_eq ▸ ht) hmem
        rcases haff with ⟨α, β, h⟩
        refine ⟨α, β, fun t ht => ?_⟩
        rw [basicControl_at_one_sub_meshPoint t (x t) hklt.le]
        exact h t ht
  exact ⟨hbp, basicControl_affine_of_bp_affine x hbp⟩

lemma part2b_two_affine (t₀ t₁ : ℝ) (ht₀ : 0 ≤ t₀) (_ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ 1 - sec7M)
    (hdisj : Disjoint (Set.Ioo t₀ t₁) ClmB1Cuts.unmarkedTwoCuts) :
    ∀ x ∈ ({fun _ : ℝ => (0 : ℝ), fun t : ℝ => 1 - t,
            fun _ : ℝ => sec7M, fun t : ℝ => 1 - t - sec7M} : Set (ℝ → ℝ)),
      (∀ k : Fin (meshN + 1), ∃ α β : ℝ, ∀ t ∈ Set.Icc t₀ t₁,
        basicControl t (x t) (1 - meshPoint k.val) = α * t + β) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1, ∃ α β : ℝ, ∀ t ∈ Set.Icc t₀ t₁,
        basicControl t (x t) r = α * t + β) := by
  intro x hx
  have hMpos : (0 : ℝ) < sec7M := by norm_num [sec7M, sec7MQ]
  have hMlt1 : sec7M < 1 := by norm_num [sec7M, sec7MQ]
  have hx_nonneg : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ x t := by
    intro t ht
    rcases hx with rfl | rfl | rfl | rfl
    · exact le_rfl
    · linarith [ht.2, ht₁, hMpos]
    · exact hMpos.le
    · linarith [ht.2, ht₁]
  have hbp : ∀ k : Fin (meshN + 1), ∃ α β : ℝ, ∀ t ∈ Set.Icc t₀ t₁,
      basicControl t (x t) (1 - meshPoint k.val) = α * t + β := by
    intro k
    by_cases hk0 : k.val = 0
    · exact bp_affine_endpoint ht₀ x hx_nonneg (Or.inl hk0)
    · by_cases hkN : k.val = meshN
      · exact bp_affine_endpoint ht₀ x hx_nonneg (Or.inr hkN)
      · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
        have hklt : k.val < meshN := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hkN
        have hv0 : 0 < meshPoint k.val := by simpa [meshPoint_zero] using meshPoint_lt hkpos
        have hv1 : meshPoint k.val < 1 := by simpa [meshPoint_meshN] using meshPoint_lt hklt
        have haff : ∃ α β : ℝ, ∀ t ∈ Set.Icc t₀ t₁,
            smoothedControlBreakpoint t (x t) 0 (meshPoint k.val) = α * t + β := by
          rcases hx with rfl | rfl | rfl | rfl
          · refine z0Bp_affine_on_Icc (fun _ => 0) ⟨0, 0, fun _ _ => by ring⟩ ?_
            intro t ht heq
            have ht_pos : 0 < t := lt_of_le_of_lt ht₀ ht.1
            nlinarith
          · refine z0Bp_affine_on_Icc (fun t => 1 - t) ⟨-1, 1, fun _ _ => by ring⟩ ?_
            intro t ht heq
            have ht_eq : t = meshPoint (meshN - k.val) := by
              unfold meshPoint
              rw [Nat.cast_sub hklt.le]
              have hN : (meshN : ℝ) ≠ 0 := meshN_pos.ne'
              have h1 : t = 1 - meshPoint k.val := by linarith
              rw [h1]; unfold meshPoint; field_simp [hN]
            have hlt_cut : meshPoint (meshN - k.val) < 1 - sec7M := by
              linarith [ht.2, ht₁, ht_eq]
            have hmem : meshPoint (meshN - k.val) ∈ ClmB1Cuts.unmarkedTwoCuts := by
              have h0' : 0 < meshN - k.val := by omega
              have hN' : meshN - k.val < meshN := by omega
              exact ⟨⟨by simpa [meshPoint_zero] using meshPoint_lt h0', hlt_cut⟩,
                meshN - k.val, h0', hN', Or.inl rfl⟩
            exact Set.disjoint_left.mp hdisj (ht_eq ▸ ht) hmem
          · refine z0Bp_affine_on_Icc (fun _ => sec7M) ⟨0, sec7M, fun _ _ => by ring⟩ ?_
            intro t ht heq
            have ht_eq : t = sec7M * (1 - meshPoint k.val) / meshPoint k.val := by
              rw [eq_div_iff hv0.ne']; exact heq
            have hpos_cut : 0 < sec7M * (1 - meshPoint k.val) / meshPoint k.val :=
              div_pos (mul_pos hMpos (sub_pos.mpr hv1)) hv0
            have hlt_cut : sec7M * (1 - meshPoint k.val) / meshPoint k.val < 1 - sec7M := by
              linarith [ht.2, ht₁, ht_eq]
            have hmem : sec7M * (1 - meshPoint k.val) / meshPoint k.val ∈ ClmB1Cuts.unmarkedTwoCuts :=
              ⟨⟨hpos_cut, hlt_cut⟩, k.val, hkpos, hklt, Or.inr (Or.inl rfl)⟩
            exact Set.disjoint_left.mp hdisj (ht_eq ▸ ht) hmem
          · refine z0Bp_affine_on_Icc (fun t => 1 - t - sec7M) ⟨-1, 1 - sec7M, fun _ _ => by ring⟩ ?_
            intro t ht heq
            have ht_eq : t = (1 - sec7M) * meshPoint (meshN - k.val) := by
              have h1sub : 1 - meshPoint k.val = meshPoint (meshN - k.val) := by
                unfold meshPoint
                rw [Nat.cast_sub hklt.le]
                have hN : (meshN : ℝ) ≠ 0 := meshN_pos.ne'
                field_simp [hN]
              have h1 : t = (1 - sec7M) * (1 - meshPoint k.val) := by linarith
              rw [h1, h1sub]
            have h0' : 0 < meshN - k.val := by omega
            have hN' : meshN - k.val < meshN := by omega
            have hv0' : 0 < meshPoint (meshN - k.val) := by
              simpa [meshPoint_zero] using meshPoint_lt h0'
            have hv1' : meshPoint (meshN - k.val) < 1 := by
              simpa [meshPoint_meshN] using meshPoint_lt hN'
            have h1M_pos : 0 < 1 - sec7M := sub_pos.mpr hMlt1
            have hmem : (1 - sec7M) * meshPoint (meshN - k.val) ∈ ClmB1Cuts.unmarkedTwoCuts :=
              ⟨⟨mul_pos h1M_pos hv0', by nlinarith⟩, meshN - k.val, h0', hN', Or.inr (Or.inr rfl)⟩
            exact Set.disjoint_left.mp hdisj (ht_eq ▸ ht) hmem
        rcases haff with ⟨α, β, h⟩
        refine ⟨α, β, fun t ht => ?_⟩
        rw [basicControl_at_one_sub_meshPoint t (x t) hklt.le]
        exact h t ht
  exact ⟨hbp, basicControl_affine_of_bp_affine x hbp⟩

end Proof_clm_b1_cuts

end UL
