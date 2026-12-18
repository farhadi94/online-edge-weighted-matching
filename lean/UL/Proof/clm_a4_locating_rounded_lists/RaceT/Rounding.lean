import Mathlib
import UL.Stmt.clm_a4_locating_rounded_lists

set_option autoImplicit false

namespace UL.Proof_clm_a4_locating_rounded_lists.RaceT

open ClmA4LocatingRoundedLists

/-! ### Basic grid and rounding helpers -/

private lemma omega_pos (m : ℕ) : 0 < omega m := by
  unfold omega
  positivity

private lemma isGridMult_int (m : ℕ) (z : ℤ) : isGridMult (omega m) (z : ℝ) := by
  refine ⟨z * (2 : ℤ) ^ m, ?_⟩
  unfold omega
  have h2 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  push_cast
  rw [mul_one_div, mul_div_cancel_right₀ _ h2]

private lemma isGridMult_nat (m : ℕ) (k : ℕ) : isGridMult (omega m) (k : ℝ) := by
  simpa using isGridMult_int m (k : ℤ)

private lemma isGridMult_add {ω x y : ℝ} (hx : isGridMult ω x) (hy : isGridMult ω y) :
    isGridMult ω (x + y) := by
  rcases hx with ⟨zx, rfl⟩
  rcases hy with ⟨zy, rfl⟩
  exact ⟨zx + zy, by push_cast; ring⟩

private lemma isGridMult_sub {ω x y : ℝ} (hx : isGridMult ω x) (hy : isGridMult ω y) :
    isGridMult ω (x - y) := by
  rcases hx with ⟨zx, rfl⟩
  rcases hy with ⟨zy, rfl⟩
  exact ⟨zx - zy, by push_cast; ring⟩

private lemma isGridMult_self (ω : ℝ) : isGridMult ω ω :=
  ⟨1, by push_cast; ring⟩

private lemma isGridMult_zero (ω : ℝ) : isGridMult ω 0 :=
  ⟨0, by push_cast; ring⟩

private lemma isGridMult_of_step {ω d : ℝ} (hd : d = 0 ∨ d = ω) : isGridMult ω d := by
  rcases hd with rfl | rfl
  · exact isGridMult_zero ω
  · exact isGridMult_self _

private lemma isGridMult_le_of_lt_add {ω L k : ℝ} (hω : 0 < ω)
    (hL : isGridMult ω L) (hk : isGridMult ω k) (h : L < k + ω) : L ≤ k := by
  rcases hL with ⟨zL, rfl⟩
  rcases hk with ⟨zk, rfl⟩
  have h1 : (zL : ℝ) * ω < ((zk + 1 : ℤ) : ℝ) * ω := by
    push_cast; linarith
  have h2 : (zL : ℝ) < ((zk + 1 : ℤ) : ℝ) := lt_of_mul_lt_mul_right h1 hω.le
  have h3 : zL < zk + 1 := by exact_mod_cast h2
  have h4 : (zL : ℝ) ≤ (zk : ℝ) := by exact_mod_cast Int.lt_add_one_iff.mp h3
  exact mul_le_mul_of_nonneg_right h4 hω.le

private lemma isGridMult_le_of_close {ω L y k : ℝ} (hω : 0 < ω)
    (hL : isGridMult ω L) (hk : isGridMult ω k) (hLy : L ≤ y) (hky : |k - y| < ω) :
    L ≤ k := by
  have := (abs_lt.mp hky).1
  exact isGridMult_le_of_lt_add hω hL hk (by linarith)

private lemma le_isGridMult_of_close {ω U y k : ℝ} (hω : 0 < ω)
    (hU : isGridMult ω U) (hk : isGridMult ω k) (hyU : y ≤ U) (hky : |k - y| < ω) :
    k ≤ U := by
  have := (abs_lt.mp hky).2
  exact isGridMult_le_of_lt_add hω hk hU (by linarith)

private lemma roundCoord_isGridMult_and_abs_lt {ω y ϑ : ℝ} (hω : 0 < ω) (hϑ0 : 0 ≤ ϑ) :
    isGridMult ω (roundCoord ω y ϑ) ∧ |roundCoord ω y ϑ - y| < ω := by
  unfold roundCoord
  set q : ℝ := (Int.floor (y / ω) : ℝ)
  set f : ℝ := Int.fract (y / ω)
  have hf0 : 0 ≤ f := Int.fract_nonneg _
  have hf1 : f < 1 := Int.fract_lt_one _
  have hy : y = (q + f) * ω := by
    dsimp only [q, f]
    rw [Int.floor_add_fract, div_mul_cancel₀ _ hω.ne']
  split_ifs with h
  · refine ⟨⟨Int.floor (y / ω) + 1, by dsimp only [q]; push_cast; ring⟩, ?_⟩
    have hf_pos : 0 < f := lt_of_le_of_lt hϑ0 h
    have hdiff : (q + 1) * ω - y = (1 - f) * ω := by rw [hy]; ring
    rw [hdiff, abs_lt]
    have h1 : 0 < (1 - f) * ω := mul_pos (sub_pos.mpr hf1) hω
    have h2 : (1 - f) * ω < 1 * ω := mul_lt_mul_of_pos_right (by linarith) hω
    exact ⟨by linarith, by linarith⟩
  · refine ⟨⟨Int.floor (y / ω), rfl⟩, ?_⟩
    have hdiff : q * ω - y = -(f * ω) := by rw [hy]; ring
    rw [hdiff, abs_lt]
    have h1 : 0 ≤ f * ω := mul_nonneg hf0 hω.le
    have h2 : f * ω < 1 * ω := mul_lt_mul_of_pos_right hf1 hω
    exact ⟨by linarith, by linarith⟩

private lemma roundCoord_antitone {ω y ϑ₁ ϑ₂ : ℝ} (hω : 0 < ω) (h : ϑ₁ ≤ ϑ₂) :
    roundCoord ω y ϑ₂ ≤ roundCoord ω y ϑ₁ := by
  unfold roundCoord
  split_ifs <;> linarith

private lemma roundCoord_bounds {ω y ϑ : ℝ} (hω : 0 < ω) :
    (Int.floor (y / ω) : ℝ) * ω ≤ roundCoord ω y ϑ ∧
      roundCoord ω y ϑ ≤ ((Int.floor (y / ω) : ℝ) + 1) * ω := by
  unfold roundCoord
  split_ifs <;> constructor <;> linarith

private lemma exists_of_roundCoordProb_pos {ω y k : ℝ} (h : 0 < roundCoordProb ω y k) :
    ∃ ϑ ∈ Set.Ico (0 : ℝ) 1, roundCoord ω y ϑ = k := by
  by_contra hemp
  push_neg at hemp
  have hset : {ϑ : ℝ | ϑ ∈ Set.Ico (0 : ℝ) 1 ∧ roundCoord ω y ϑ = k} = ∅ := by
    ext ϑ
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact hemp ϑ
  unfold roundCoordProb at h
  rw [hset, MeasureTheory.measure_empty, ENNReal.toReal_zero] at h
  exact lt_irrefl 0 h

private lemma roundCoordProb_pos_props {ω y k : ℝ} (hω : 0 < ω)
    (h : 0 < roundCoordProb ω y k) :
    isGridMult ω k ∧ |k - y| < ω := by
  rcases exists_of_roundCoordProb_pos h with ⟨ϑ, hϑ, rfl⟩
  exact roundCoord_isGridMult_and_abs_lt hω hϑ.1

private lemma exists_of_roundPairProb_pos {ω y₀ y₁ : ℝ} {k : ℝ × ℝ}
    (h : 0 < roundPairProb ω y₀ y₁ k) :
    ∃ ϑ ∈ Set.Ico (0 : ℝ) 1, roundCoord ω y₀ ϑ = k.1 ∧ roundCoord ω y₁ ϑ = k.2 := by
  by_contra hemp
  push_neg at hemp
  have hset : {ϑ : ℝ | ϑ ∈ Set.Ico (0 : ℝ) 1 ∧
      roundCoord ω y₀ ϑ = k.1 ∧ roundCoord ω y₁ ϑ = k.2} = ∅ := by
    ext ϑ
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hϑ h1 => hemp ϑ hϑ h1
  unfold roundPairProb at h
  rw [hset, MeasureTheory.measure_empty, ENNReal.toReal_zero] at h
  exact lt_irrefl 0 h

private lemma roundCoordProb_pos_of_roundPairProb_pos {ω y₀ y₁ : ℝ} {k : ℝ × ℝ}
    (h : 0 < roundPairProb ω y₀ y₁ k) :
    0 < roundCoordProb ω y₀ k.1 ∧ 0 < roundCoordProb ω y₁ k.2 := by
  have hIco : MeasureTheory.volume (Set.Ico (0 : ℝ) 1) = 1 := by
    simp [Real.volume_Ico]
  have hfin : ∀ y r : ℝ,
      MeasureTheory.volume {ϑ : ℝ | ϑ ∈ Set.Ico (0 : ℝ) 1 ∧ roundCoord ω y ϑ = r} ≠ ⊤ := by
    intro y r
    have hle : MeasureTheory.volume {ϑ : ℝ | ϑ ∈ Set.Ico (0 : ℝ) 1 ∧ roundCoord ω y ϑ = r} ≤
        MeasureTheory.volume (Set.Ico (0 : ℝ) 1) :=
      MeasureTheory.measure_mono (fun _ hx => hx.1)
    rw [hIco] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  constructor
  · refine lt_of_lt_of_le h ?_
    exact ENNReal.toReal_mono (hfin y₀ k.1)
      (MeasureTheory.measure_mono (fun _ hx => ⟨hx.1, hx.2.1⟩))
  · refine lt_of_lt_of_le h ?_
    exact ENNReal.toReal_mono (hfin y₁ k.2)
      (MeasureTheory.measure_mono (fun _ hx => ⟨hx.1, hx.2.2⟩))

private lemma roundPairProb_pos_of_mem_roundSupport {ω y₀ y₁ : ℝ} {k : ℝ × ℝ}
    (hk : k ∈ roundSupport ω y₀ y₁) : 0 < roundPairProb ω y₀ y₁ k := by
  unfold roundSupport at hk
  exact (Finset.mem_filter.mp hk).2

private lemma roundCoord_endpoints {ω b d y k : ℝ} (hω : 0 < ω)
    (hb : isGridMult ω b) (hd : d = 0 ∨ d = ω)
    (hby : b ≤ y) (hybd : y ≤ b + d) (hk : 0 < roundCoordProb ω y k) :
    k = b ∨ k = b + d := by
  obtain ⟨hkg, hkabs⟩ := roundCoordProb_pos_props hω hk
  have hbd : isGridMult ω (b + d) := isGridMult_add hb (isGridMult_of_step hd)
  have hlo : b ≤ k := isGridMult_le_of_close hω hb hkg hby hkabs
  have hhi : k ≤ b + d := le_isGridMult_of_close hω hbd hkg hybd hkabs
  rcases hd with rfl | rfl
  · left; linarith
  · rcases hb with ⟨zb, rfl⟩
    rcases hkg with ⟨zk, rfl⟩
    have hz1 : (zb : ℝ) ≤ (zk : ℝ) := le_of_mul_le_mul_right hlo hω
    have hz2 : (zk : ℝ) ≤ ((zb + 1 : ℤ) : ℝ) := by
      apply le_of_mul_le_mul_right _ hω
      push_cast; linarith
    have hz1' : zb ≤ zk := by exact_mod_cast hz1
    have hz2' : zk ≤ zb + 1 := by exact_mod_cast hz2
    rcases eq_or_lt_of_le hz1' with rfl | hlt
    · left; rfl
    · right
      have : zk = zb + 1 := by omega
      subst this
      push_cast; ring

/-! ### Layer-decomposition helpers -/

private lemma layerDelta0_mul {g H x : ℝ} (hg0 : 0 < g) (hH : 0 < H) :
    (g * H) * layerDelta0 g H x = x - max 0 (x - g * H) := by
  unfold layerDelta0
  have hgH : 0 < g * H := mul_pos hg0 hH
  rcases le_total x (g * H) with hx | hx
  · rw [min_eq_right ((div_le_one hgH).mpr hx), max_eq_left (by linarith),
      mul_div_cancel₀ _ hgH.ne', sub_zero]
  · rw [min_eq_left ((one_le_div hgH).mpr hx), max_eq_right (by linarith)]
    ring

private lemma layerDelta1_mul {g H x : ℝ} (hg1 : g < 1) (hH : 0 < H) :
    ((1 - g) * H) * layerDelta1 g H x = max 0 (x - g * H) - max 0 (x - H) := by
  unfold layerDelta1
  have h1gH : 0 < (1 - g) * H := mul_pos (sub_pos.mpr hg1) hH
  have hgH_le : g * H ≤ H := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hg1.le hH.le
  rcases le_total x (g * H) with hx | hx
  · rw [max_eq_left (by linarith : x - g * H ≤ 0), max_eq_left (by linarith : x - H ≤ 0),
      zero_div, min_eq_right zero_le_one, mul_zero, sub_zero]
  · rcases le_total x H with hxH | hxH
    · have hle : (x - g * H) / ((1 - g) * H) ≤ 1 := (div_le_one h1gH).mpr (by linarith)
      rw [max_eq_right (by linarith : 0 ≤ x - g * H), max_eq_left (by linarith : x - H ≤ 0),
        min_eq_right hle, mul_div_cancel₀ _ h1gH.ne', sub_zero]
    · have hge : 1 ≤ (x - g * H) / ((1 - g) * H) := (one_le_div h1gH).mpr (by linarith)
      rw [max_eq_right (by linarith : 0 ≤ x - g * H), max_eq_right (by linarith : 0 ≤ x - H),
        min_eq_left hge]
      ring

private lemma layerDelta0_nonneg {g H x : ℝ} (hg0 : 0 < g) (hH : 0 < H) (hx : 0 ≤ x) :
    0 ≤ layerDelta0 g H x := by
  unfold layerDelta0
  exact le_min zero_le_one (div_nonneg hx (mul_pos hg0 hH).le)

private lemma layerDelta1_nonneg {g H x : ℝ} (hg1 : g < 1) (hH : 0 < H) :
    0 ≤ layerDelta1 g H x := by
  unfold layerDelta1
  exact le_min zero_le_one (div_nonneg (le_max_left _ _) (mul_pos (sub_pos.mpr hg1) hH).le)

private lemma layerDelta1_le_one (g H x : ℝ) : layerDelta1 g H x ≤ 1 :=
  min_le_left _ _

/-! ### Main theorems -/

theorem part1_endpoints (m : ℕ) :
    ∀ (a d n k : ℝ), isGridMult (omega m) a → (d = 0 ∨ d = omega m) →
      a ≤ n → n ≤ a + d →
      (0 < roundCoordProb (omega m) (n - 1) k → k = a - 1 ∨ k = a - 1 + d) ∧
      (0 < roundCoordProb (omega m) n k → k = a ∨ k = a + d) := by
  intro a d n k ha hd han hnad
  have hω : 0 < omega m := omega_pos m
  have ha1 : isGridMult (omega m) (a - 1) :=
    isGridMult_sub ha (by simpa using isGridMult_int m 1)
  exact ⟨roundCoord_endpoints hω ha1 hd (by linarith) (by linarith),
    roundCoord_endpoints hω ha hd han hnad⟩

theorem part2_partial (m : ℕ) (H_min H_max : ℝ) (hHmin : 0 ≤ H_min) :
    ∀ (c₀ c₁ H t a d n k : ℝ), 0 ≤ c₀ → c₀ < c₁ → c₁ ≤ 1 →
      0 < H → H_min ≤ H → H ≤ H_max →
      c₀ * H < t → t ≤ c₁ * H → t ≤ M_const →
      a ≤ n → n ≤ a + d →
      0 < roundCoordProb (omega m) (n - (t / H - c₀) / (c₁ - c₀)) k →
      |k - (n - (t / H - c₀) / (c₁ - c₀))| < omega m ∧
      a - k - omega m < (t / H - c₀) / (c₁ - c₀) ∧
      (t / H - c₀) / (c₁ - c₀) < a + d - k + omega m ∧
      (c₀ + (c₁ - c₀) * max 0 (a - k - omega m)) * H_min < t ∧
      t ≤ min M_const ((c₀ + (c₁ - c₀) * min 1 (a + d - k + omega m)) * H_max) := by
  intro c₀ c₁ H t a d n k hc₀ hc₀₁ _hc₁ hH hHlo hHhi htlo hthi htM han hnad hk
  have _ : 0 ≤ H_min := hHmin
  have hω : 0 < omega m := omega_pos m
  have hdc : 0 < c₁ - c₀ := sub_pos.mpr hc₀₁
  set s : ℝ := (t / H - c₀) / (c₁ - c₀)
  have habs : |k - (n - s)| < omega m := (roundCoordProb_pos_props hω hk).2
  have habs' := abs_lt.mp habs
  have hslo : a - k - omega m < s := by linarith
  have hshi : s < a + d - k + omega m := by linarith
  have htH_lo : c₀ < t / H := (lt_div_iff₀ hH).mpr htlo
  have htH_hi : t / H ≤ c₁ := (div_le_iff₀ hH).mpr hthi
  have hs_pos : 0 < s := div_pos (sub_pos.mpr htH_lo) hdc
  have hs_le_one : s ≤ 1 := (div_le_one hdc).mpr (by linarith)
  have hcs : c₀ + (c₁ - c₀) * s = t / H := by
    dsimp only [s]
    rw [mul_div_cancel₀ _ hdc.ne']
    ring
  have hlo_lt : max 0 (a - k - omega m) < s := max_lt hs_pos hslo
  have hlo_nn : 0 ≤ max 0 (a - k - omega m) := le_max_left _ _
  have hclo_nn : 0 ≤ c₀ + (c₁ - c₀) * max 0 (a - k - omega m) :=
    add_nonneg hc₀ (mul_nonneg hdc.le hlo_nn)
  have hclo_lt : c₀ + (c₁ - c₀) * max 0 (a - k - omega m) < t / H := by
    rw [← hcs]
    linarith [mul_lt_mul_of_pos_left hlo_lt hdc]
  have ht_gt : (c₀ + (c₁ - c₀) * max 0 (a - k - omega m)) * H_min < t := by
    calc (c₀ + (c₁ - c₀) * max 0 (a - k - omega m)) * H_min
        ≤ (c₀ + (c₁ - c₀) * max 0 (a - k - omega m)) * H :=
          mul_le_mul_of_nonneg_left hHlo hclo_nn
      _ < (t / H) * H := mul_lt_mul_of_pos_right hclo_lt hH
      _ = t := div_mul_cancel₀ _ hH.ne'
  have hhi_ge : s ≤ min 1 (a + d - k + omega m) := le_min hs_le_one hshi.le
  have hchi_ge : t / H ≤ c₀ + (c₁ - c₀) * min 1 (a + d - k + omega m) := by
    rw [← hcs]
    linarith [mul_le_mul_of_nonneg_left hhi_ge hdc.le]
  have hchi_nn : 0 ≤ c₀ + (c₁ - c₀) * min 1 (a + d - k + omega m) := by linarith
  have ht_le : t ≤ (c₀ + (c₁ - c₀) * min 1 (a + d - k + omega m)) * H_max := by
    calc t = (t / H) * H := (div_mul_cancel₀ _ hH.ne').symm
      _ ≤ (c₀ + (c₁ - c₀) * min 1 (a + d - k + omega m)) * H :=
          mul_le_mul_of_nonneg_right hchi_ge hH.le
      _ ≤ (c₀ + (c₁ - c₀) * min 1 (a + d - k + omega m)) * H_max :=
          mul_le_mul_of_nonneg_left hHhi hchi_nn
  exact ⟨habs, hslo, hshi, ht_gt, le_min htM ht_le⟩

theorem part3_occurring (m : ℕ)
    (a₀ a₁ d₁ g ν wbar H_min H_max HV_min HV_max : ℝ)
    (ha₀ : isGridMult (omega m) a₀) (ha₁ : isGridMult (omega m) a₁)
    (hd₁ : d₁ = 0 ∨ d₁ = omega m)
    (hg0 : 0 < g) (hg1 : g < 1) (hν0 : 0 ≤ ν) (hνw : ν < wbar)
    (hHmin : 0 ≤ H_min) :
    ∀ (n : ℕ) (d : Fin n → ℝ) (i : Fin n) (H U V : ℝ) (c : Fin 4),
      ProfileInRect d i a₀ (omega m) a₁ d₁ g ν wbar H U V →
      CaseOfProfile d i a₁ g H c →
      H_min ≤ H → H ≤ H_max → HV_min ≤ H + V → H + V ≤ HV_max →
      let t := d i
      let y₀ := (1 - U) / (g * H) - layerDelta0 g H t
      let y₁ := (U - V) / ((1 - g) * H) - layerDelta1 g H t
      (c = 2 → H < t ∧ t ≤ H + V ∧ H_min < t ∧ t ≤ min M_const HV_max) ∧
      (c = 3 → t = H + V ∧ HV_min ≤ t ∧ t ≤ min M_const HV_max) ∧
      (∀ k ∈ roundSupport (omega m) y₀ y₁,
        ValidCandidatePair (omega m) a₀ (omega m) a₁ d₁ c k ∧
        (let r := pairRange g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ c k
         (c ≠ 3 → r.1 < t) ∧ r.1 ≤ t ∧ t ≤ r.2)) ∧
      (∀ k ∈ roundSupport (omega m) y₀ y₁, ∀ k' ∈ roundSupport (omega m) y₀ y₁,
        ComparableClose (omega m) k k' ∧
        let r₁ := pairRange g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ c k
        let r₂ := pairRange g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ c k'
        max r₁.1 r₂.1 ≤ t ∧ t ≤ min r₁.2 r₂.2) := by
  intro n d i H U V c hprof hcase hHlo hHhi hHVlo hHVhi
  rcases hprof with ⟨hd_nn, hd_sum, hd_M, hdi_pos, hH, hwbar, hU, hV, hgH_lt,
    hn₀_lo, hn₀_hi, hn₁_lo, hn₁_hi⟩
  dsimp only
  set t : ℝ := d i
  set n₀ : ℝ := (1 - U) / (g * H)
  set n₁ : ℝ := (U - V) / ((1 - g) * H)
  set y₀ : ℝ := n₀ - layerDelta0 g H t
  set y₁ : ℝ := n₁ - layerDelta1 g H t
  change 0 < t at hdi_pos
  change a₀ ≤ n₀ at hn₀_lo
  change n₀ ≤ a₀ + omega m at hn₀_hi
  change a₁ ≤ n₁ at hn₁_lo
  change n₁ ≤ a₁ + d₁ at hn₁_hi
  have hω : 0 < omega m := omega_pos m
  have hgH : 0 < g * H := mul_pos hg0 hH
  have h1g : 0 < 1 - g := sub_pos.mpr hg1
  have h1gH : 0 < (1 - g) * H := mul_pos h1g hH
  have hgH_le_H : g * H ≤ H := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hg1.le hH.le
  have htM : t ≤ M_const := hd_M i
  -- Express n₀, n₁, y₀, y₁ as sums over vertices.
  have hn₀_sum : n₀ = ∑ j : Fin n, layerDelta0 g H (d j) := by
    dsimp only [n₀]
    rw [div_eq_iff hgH.ne', Finset.sum_mul, ← hd_sum, hU, excessA, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (layerDelta0 g H (d j)) (g * H), layerDelta0_mul hg0 hH]
  have hn₁_sum : n₁ = ∑ j : Fin n, layerDelta1 g H (d j) := by
    dsimp only [n₁]
    rw [div_eq_iff h1gH.ne', Finset.sum_mul, hU, hV, excessA, excessA, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (layerDelta1 g H (d j)) ((1 - g) * H), layerDelta1_mul hg1 hH]
  have hy₀_sum : y₀ = ∑ j ∈ Finset.univ.erase i, layerDelta0 g H (d j) := by
    dsimp only [y₀, t]
    rw [hn₀_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  have hy₁_sum : y₁ = ∑ j ∈ Finset.univ.erase i, layerDelta1 g H (d j) := by
    dsimp only [y₁, t]
    rw [hn₁_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  -- Positivity of V (so at least one vertex exceeds H).
  have hU_le_one : U ≤ 1 := by
    rw [hU, excessA, ← hd_sum]
    refine Finset.sum_le_sum fun j _ => max_le (hd_nn j) (by linarith)
  have hV_pos : 0 < V := by
    rw [← hV, ← hU] at hwbar
    have hνU : ν * U ≤ ν * 1 := mul_le_mul_of_nonneg_left hU_le_one hν0
    linarith
  have hex_gt_H : ∃ j : Fin n, H < d j := by
    by_contra hall
    push_neg at hall
    have hV0 : V = 0 := by
      rw [hV, excessA]
      exact Finset.sum_eq_zero fun j _ => max_eq_left (by linarith [hall j])
    linarith
  -- 1 ≤ y₀.
  have hy₀_ge_one : 1 ≤ y₀ := by
    have hsum_rest : ∑ j ∈ Finset.univ.erase i, d j = 1 - t := by
      have := Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)
      dsimp only [t]; linarith
    by_cases hex : ∃ j ∈ Finset.univ.erase i, g * H ≤ d j
    · rcases hex with ⟨j, hj, hdj⟩
      rw [hy₀_sum]
      have hterm : layerDelta0 g H (d j) = 1 := by
        unfold layerDelta0
        exact min_eq_left ((one_le_div hgH).mpr hdj)
      calc (1 : ℝ) = layerDelta0 g H (d j) := hterm.symm
        _ ≤ ∑ r ∈ Finset.univ.erase i, layerDelta0 g H (d r) :=
            Finset.single_le_sum (fun r _ => layerDelta0_nonneg hg0 hH (hd_nn r)) hj
    · push_neg at hex
      rw [hy₀_sum]
      have heq : ∑ j ∈ Finset.univ.erase i, layerDelta0 g H (d j) =
          (∑ j ∈ Finset.univ.erase i, d j) / (g * H) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj => ?_
        unfold layerDelta0
        exact min_eq_right ((div_le_one hgH).mpr (hex j hj).le)
      rw [heq, hsum_rest, one_le_div hgH]
      linarith
  -- 0 ≤ y₁ and y₁ ≤ |S₁| ≤ y₀.
  have hy₁_nn : 0 ≤ y₁ := by
    rw [hy₁_sum]
    exact Finset.sum_nonneg fun j _ => layerDelta1_nonneg hg1 hH
  set S₁ : Finset (Fin n) := (Finset.univ.erase i).filter (fun j => g * H < d j)
  have hy₁_le_S₁ : y₁ ≤ (S₁.card : ℝ) := by
    rw [hy₁_sum]
    calc ∑ j ∈ Finset.univ.erase i, layerDelta1 g H (d j)
        ≤ ∑ j ∈ Finset.univ.erase i, (if g * H < d j then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with hj
          · exact layerDelta1_le_one g H (d j)
          · unfold layerDelta1
            rw [max_eq_left (by linarith), zero_div, min_eq_right zero_le_one]
      _ = (S₁.card : ℝ) := by
          dsimp only [S₁]
          rw [Finset.sum_boole]
  have hS₁_le_y₀ : (S₁.card : ℝ) ≤ y₀ := by
    rw [hy₀_sum]
    calc (S₁.card : ℝ)
        = ∑ j ∈ Finset.univ.erase i, (if g * H < d j then (1 : ℝ) else 0) := by
          dsimp only [S₁]
          rw [Finset.sum_boole]
      _ ≤ ∑ j ∈ Finset.univ.erase i, layerDelta0 g H (d j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with hj
          · unfold layerDelta0
            rw [min_eq_left ((one_le_div hgH).mpr hj.le)]
          · exact layerDelta0_nonneg hg0 hH (hd_nn j)
  -- Case 2 and Case 3 t-bounds.
  have hc2 : c = 2 → H < t ∧ t ≤ H + V ∧ H_min < t ∧ t ≤ min M_const HV_max := by
    intro hc
    subst hc
    unfold CaseOfProfile at hcase
    rw [if_neg (by decide : (2 : Fin 4) ≠ 0), if_neg (by decide : (2 : Fin 4) ≠ 1),
      if_pos (rfl : (2 : Fin 4) = 2)] at hcase
    have hHt : H < t := hcase.1
    have hVi : t - H ≤ V := by
      rw [hV, excessA]
      calc t - H = max 0 (d i - H) := (max_eq_right (by dsimp only [t] at hHt; linarith)).symm
        _ ≤ ∑ j : Fin n, max 0 (d j - H) :=
            Finset.single_le_sum (fun j _ => le_max_left (0 : ℝ) (d j - H)) (Finset.mem_univ i)
    exact ⟨hHt, by linarith, by linarith, le_min htM (by linarith)⟩
  have hc3 : c = 3 → t = H + V ∧ HV_min ≤ t ∧ t ≤ min M_const HV_max := by
    intro hc
    subst hc
    unfold CaseOfProfile at hcase
    rw [if_neg (by decide : (3 : Fin 4) ≠ 0), if_neg (by decide : (3 : Fin 4) ≠ 1),
      if_neg (by decide : (3 : Fin 4) ≠ 2)] at hcase
    rcases hcase with ⟨hHt, _, huniq⟩
    have hVeq : V = t - H := by
      rw [hV, excessA, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i, max 0 (d j - H) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        have hdj : d j ≤ H := huniq i j hji hHt
        exact max_eq_left (by linarith)
      rw [hrest, add_zero, max_eq_right (by linarith)]
    exact ⟨by linarith, by linarith, le_min htM (by linarith)⟩
  -- Helper for 1 ≤ y₁ when t ≤ H.
  have hy₁_ge_one_of_le_H : t ≤ H → 1 ≤ y₁ := by
    intro htH
    rcases hex_gt_H with ⟨j, hj⟩
    have hji : j ≠ i := by
      intro h; subst h; dsimp only [t] at htH; linarith
    have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
    have hterm : layerDelta1 g H (d j) = 1 := by
      unfold layerDelta1
      rw [max_eq_right (by linarith)]
      exact min_eq_left ((one_le_div h1gH).mpr (by linarith))
    rw [hy₁_sum]
    calc (1 : ℝ) = layerDelta1 g H (d j) := hterm.symm
      _ ≤ ∑ r ∈ Finset.univ.erase i, layerDelta1 g H (d r) :=
          Finset.single_le_sum (fun r _ => layerDelta1_nonneg hg1 hH) hmem
  -- Single-pair validity and range enclosure.
  have hsingle : ∀ k ∈ roundSupport (omega m) y₀ y₁,
      ValidCandidatePair (omega m) a₀ (omega m) a₁ d₁ c k ∧
      (let r := pairRange g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ c k
       (c ≠ 3 → r.1 < t) ∧ r.1 ≤ t ∧ t ≤ r.2) := by
    intro k hk
    have hkp := roundPairProb_pos_of_mem_roundSupport hk
    obtain ⟨hk0p, hk1p⟩ := roundCoordProb_pos_of_roundPairProb_pos hkp
    obtain ⟨hk0g, hk0abs⟩ := roundCoordProb_pos_props hω hk0p
    obtain ⟨hk1g, hk1abs⟩ := roundCoordProb_pos_props hω hk1p
    have h1g_mult : isGridMult (omega m) 1 := by simpa using isGridMult_int m 1
    have h0g_mult : isGridMult (omega m) 0 := isGridMult_zero _
    have hk0_ge_one : (1 : ℝ) ≤ k.1 :=
      isGridMult_le_of_close hω h1g_mult hk0g hy₀_ge_one hk0abs
    have hk1_le_S₁ : k.2 ≤ (S₁.card : ℝ) :=
      le_isGridMult_of_close hω (isGridMult_nat m S₁.card) hk1g hy₁_le_S₁ hk1abs
    have hS₁_le_k0 : (S₁.card : ℝ) ≤ k.1 :=
      isGridMult_le_of_close hω (isGridMult_nat m S₁.card) hk0g hS₁_le_y₀ hk0abs
    have hceil_le : (Int.ceil k.2 : ℝ) ≤ k.1 := by
      have hcz : Int.ceil k.2 ≤ (S₁.card : ℤ) := Int.ceil_le.mpr (by exact_mod_cast hk1_le_S₁)
      have hcr : (Int.ceil k.2 : ℝ) ≤ (S₁.card : ℝ) := by exact_mod_cast hcz
      linarith
    have ha₀_sub : isGridMult (omega m) (a₀ - 1) := isGridMult_sub ha₀ h1g_mult
    have ha₀_add : isGridMult (omega m) (a₀ + omega m) := isGridMult_add ha₀ (isGridMult_self _)
    have ha₁_sub : isGridMult (omega m) (a₁ - 1) := isGridMult_sub ha₁ h1g_mult
    have ha₁_add : isGridMult (omega m) (a₁ + d₁) := isGridMult_add ha₁ (isGridMult_of_step hd₁)
    have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases hc_cases with rfl | rfl | rfl | rfl
    · -- c = 0
      unfold CaseOfProfile at hcase
      rw [if_pos (rfl : (0 : Fin 4) = 0)] at hcase
      have htgH : t ≤ g * H := hcase
      have htH : t ≤ H := le_trans htgH hgH_le_H
      have hΔ0 : layerDelta0 g H t = t / (g * H) := by
        unfold layerDelta0; exact min_eq_right ((div_le_one hgH).mpr htgH)
      have hΔ1 : layerDelta1 g H t = 0 := by
        unfold layerDelta1
        rw [max_eq_left (by linarith), zero_div, min_eq_right zero_le_one]
      have hΔ0_nn : 0 ≤ layerDelta0 g H t := layerDelta0_nonneg hg0 hH hdi_pos.le
      have hΔ0_le : layerDelta0 g H t ≤ 1 := min_le_left _ _
      have hk0_lo : a₀ - 1 ≤ k.1 :=
        isGridMult_le_of_close hω ha₀_sub hk0g (by dsimp only [y₀]; linarith) hk0abs
      have hk0_hi : k.1 ≤ a₀ + omega m :=
        le_isGridMult_of_close hω ha₀_add hk0g (by dsimp only [y₀]; linarith) hk0abs
      have hy₁_eq : y₁ = n₁ := by dsimp only [y₁]; rw [hΔ1, sub_zero]
      have hk1_end : k.2 = a₁ ∨ k.2 = a₁ + d₁ :=
        (part1_endpoints m a₁ d₁ n₁ k.2 ha₁ hd₁ hn₁_lo hn₁_hi).2 (by rwa [← hy₁_eq])
      have hk1_ge_one : (1 : ℝ) ≤ k.2 :=
        isGridMult_le_of_close hω h1g_mult hk1g (hy₁_ge_one_of_le_H htH) hk1abs
      have hratio : (t / H - 0) / (g - 0) = t / (g * H) := by
        rw [sub_zero, sub_zero, div_div, mul_comm H g]
      have hy₀_eq : n₀ - (t / H - 0) / (g - 0) = y₀ := by
        rw [hratio]; dsimp only [y₀]; rw [hΔ0]
      obtain ⟨_, hslo, hshi, ht_gt, ht_le⟩ :=
        part2_partial m H_min H_max hHmin 0 g H t a₀ (omega m) n₀ k.1
          le_rfl hg0 hg1.le hH hHlo hHhi (by rwa [zero_mul]) htgH htM
          hn₀_lo hn₀_hi (by rwa [hy₀_eq])
      have hs_pos : 0 < (t / H - 0) / (g - 0) := by
        rw [hratio]; exact div_pos hdi_pos hgH
      have hs_le : (t / H - 0) / (g - 0) ≤ 1 := by
        rw [hratio]; exact (div_le_one hgH).mpr htgH
      have hlohi : max 0 (a₀ - k.1 - omega m) < min 1 (a₀ + omega m - k.1 + omega m) :=
        lt_of_lt_of_le (max_lt hs_pos hslo) (le_min hs_le hshi.le)
      refine ⟨?_, ?_⟩
      · unfold ValidCandidatePair
        refine ⟨hk0g, hk1g, hk0_ge_one, hceil_le, ?_, ?_, ?_, ?_⟩
        · rw [if_pos (by decide : (0 : Fin 4) ≠ 3)]; exact hk1_ge_one
        · intro h; exact absurd h (by decide)
        · intro h; exact absurd h (by decide)
        · rw [if_pos (rfl : (0 : Fin 4) = 0)]; exact ⟨⟨hk0_lo, hk0_hi⟩, hk1_end⟩
      · have hr : pairRange g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ 0 k =
            (g * max 0 (a₀ - k.1 - omega m) * H_min,
             min M_const (g * min 1 (a₀ + omega m - k.1 + omega m) * H_max)) := by
          dsimp only [pairRange]
          rw [if_pos (rfl : (0 : Fin 4) = 0), if_pos hlohi]
        dsimp only
        rw [hr]
        simp only [zero_add, sub_zero] at ht_gt ht_le
        exact ⟨fun _ => ht_gt, ht_gt.le, ht_le⟩
    · -- c = 1
      unfold CaseOfProfile at hcase
      rw [if_neg (by decide : (1 : Fin 4) ≠ 0), if_pos (rfl : (1 : Fin 4) = 1)] at hcase
      have hgHt : g * H < t := hcase.1
      have htH : t ≤ H := hcase.2
      have hΔ0 : layerDelta0 g H t = 1 := by
        unfold layerDelta0; exact min_eq_left ((one_le_div hgH).mpr hgHt.le)
      have hΔ1 : layerDelta1 g H t = (t - g * H) / ((1 - g) * H) := by
        unfold layerDelta1
        rw [max_eq_right (by linarith)]
        exact min_eq_right ((div_le_one h1gH).mpr (by linarith))
      have hΔ1_nn : 0 ≤ layerDelta1 g H t := layerDelta1_nonneg hg1 hH
      have hΔ1_le : layerDelta1 g H t ≤ 1 := layerDelta1_le_one g H t
      have hy₀_eq : y₀ = n₀ - 1 := by dsimp only [y₀]; rw [hΔ0]
      have hk0_end : k.1 = a₀ - 1 ∨ k.1 = a₀ - 1 + omega m :=
        (part1_endpoints m a₀ (omega m) n₀ k.1 ha₀ (Or.inr rfl) hn₀_lo hn₀_hi).1 (by rwa [← hy₀_eq])
      have hk1_lo : a₁ - 1 ≤ k.2 :=
        isGridMult_le_of_close hω ha₁_sub hk1g (by dsimp only [y₁]; linarith) hk1abs
      have hk1_hi : k.2 ≤ a₁ + d₁ :=
        le_isGridMult_of_close hω ha₁_add hk1g (by dsimp only [y₁]; linarith) hk1abs
      have hk1_ge_one : (1 : ℝ) ≤ k.2 :=
        isGridMult_le_of_close hω h1g_mult hk1g (hy₁_ge_one_of_le_H htH) hk1abs
      have hratio : (t / H - g) / (1 - g) = (t - g * H) / ((1 - g) * H) := by
        rw [div_eq_div_iff h1g.ne' h1gH.ne']
        have hmul : (t / H - g) * ((1 - g) * H) = (t / H * H - g * H) * (1 - g) := by ring
        rw [hmul, div_mul_cancel₀ _ hH.ne']
      have hy₁_eq : n₁ - (t / H - g) / (1 - g) = y₁ := by
        rw [hratio]; dsimp only [y₁]; rw [hΔ1]
      obtain ⟨_, hslo, hshi, ht_gt, ht_le⟩ :=
        part2_partial m H_min H_max hHmin g 1 H t a₁ d₁ n₁ k.2
          hg0.le hg1 le_rfl hH hHlo hHhi hgHt (by rwa [one_mul]) htM
          hn₁_lo hn₁_hi (by rwa [hy₁_eq])
      have hs_pos : 0 < (t / H - g) / (1 - g) := by
        rw [hratio]; exact div_pos (sub_pos.mpr hgHt) h1gH
      have hs_le : (t / H - g) / (1 - g) ≤ 1 := by
        rw [hratio]; exact (div_le_one h1gH).mpr (by linarith)
      have hlohi : max 0 (a₁ - k.2 - omega m) < min 1 (a₁ + d₁ - k.2 + omega m) :=
        lt_of_lt_of_le (max_lt hs_pos hslo) (le_min hs_le hshi.le)
      refine ⟨?_, ?_⟩
      · unfold ValidCandidatePair
        refine ⟨hk0g, hk1g, hk0_ge_one, hceil_le, ?_, ?_, ?_, ?_⟩
        · rw [if_pos (by decide : (1 : Fin 4) ≠ 3)]; exact hk1_ge_one
        · intro h; exact absurd h (by decide)
        · intro h; exact absurd h (by decide)
        · rw [if_neg (by decide : (1 : Fin 4) ≠ 0), if_pos (rfl : (1 : Fin 4) = 1)]
          exact ⟨hk0_end, ⟨hk1_lo, hk1_hi⟩⟩
      · have hr : pairRange g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ 1 k =
            ((g + (1 - g) * max 0 (a₁ - k.2 - omega m)) * H_min,
             min M_const ((g + (1 - g) * min 1 (a₁ + d₁ - k.2 + omega m)) * H_max)) := by
          dsimp only [pairRange]
          rw [if_neg (by decide : (1 : Fin 4) ≠ 0), if_pos (rfl : (1 : Fin 4) = 1), if_pos hlohi]
        dsimp only
        rw [hr]
        exact ⟨fun _ => ht_gt, ht_gt.le, ht_le⟩
    · -- c = 2
      have h2 := hc2 rfl
      unfold CaseOfProfile at hcase
      rw [if_neg (by decide : (2 : Fin 4) ≠ 0), if_neg (by decide : (2 : Fin 4) ≠ 1),
        if_pos (rfl : (2 : Fin 4) = 2)] at hcase
      have hHt : H < t := hcase.1
      have ha₁_ge : (2 : ℝ) ≤ a₁ := hcase.2
      have hΔ0 : layerDelta0 g H t = 1 := by
        unfold layerDelta0; exact min_eq_left ((one_le_div hgH).mpr (by linarith))
      have hΔ1 : layerDelta1 g H t = 1 := by
        unfold layerDelta1
        rw [max_eq_right (by linarith)]
        exact min_eq_left ((one_le_div h1gH).mpr (by linarith))
      have hy₀_eq : y₀ = n₀ - 1 := by dsimp only [y₀]; rw [hΔ0]
      have hy₁_eq : y₁ = n₁ - 1 := by dsimp only [y₁]; rw [hΔ1]
      have hk0_end : k.1 = a₀ - 1 ∨ k.1 = a₀ - 1 + omega m :=
        (part1_endpoints m a₀ (omega m) n₀ k.1 ha₀ (Or.inr rfl) hn₀_lo hn₀_hi).1 (by rwa [← hy₀_eq])
      have hk1_end : k.2 = a₁ - 1 ∨ k.2 = a₁ - 1 + d₁ :=
        (part1_endpoints m a₁ d₁ n₁ k.2 ha₁ hd₁ hn₁_lo hn₁_hi).1 (by rwa [← hy₁_eq])
      have hk1_ge_one : (1 : ℝ) ≤ k.2 :=
        isGridMult_le_of_close hω h1g_mult hk1g (by linarith) hk1abs
      refine ⟨?_, ?_⟩
      · unfold ValidCandidatePair
        refine ⟨hk0g, hk1g, hk0_ge_one, hceil_le, ?_, fun _ => ha₁_ge, ?_, ?_⟩
        · rw [if_pos (by decide : (2 : Fin 4) ≠ 3)]; exact hk1_ge_one
        · intro h; exact absurd h (by decide)
        · rw [if_neg (by decide : (2 : Fin 4) ≠ 0), if_neg (by decide : (2 : Fin 4) ≠ 1)]
          exact ⟨hk0_end, hk1_end⟩
      · have hr : pairRange g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ 2 k =
            (H_min, min M_const HV_max) := by
          dsimp only [pairRange]
          rw [if_neg (by decide : (2 : Fin 4) ≠ 0), if_neg (by decide : (2 : Fin 4) ≠ 1),
            if_pos (rfl : (2 : Fin 4) = 2)]
        dsimp only
        rw [hr]
        exact ⟨fun _ => h2.2.2.1, h2.2.2.1.le, h2.2.2.2⟩
    · -- c = 3
      have h3 := hc3 rfl
      unfold CaseOfProfile at hcase
      rw [if_neg (by decide : (3 : Fin 4) ≠ 0), if_neg (by decide : (3 : Fin 4) ≠ 1),
        if_neg (by decide : (3 : Fin 4) ≠ 2)] at hcase
      have hHt : H < t := hcase.1
      have ha₁_lt : a₁ < 2 := hcase.2.1
      have hΔ0 : layerDelta0 g H t = 1 := by
        unfold layerDelta0; exact min_eq_left ((one_le_div hgH).mpr (by linarith))
      have hΔ1 : layerDelta1 g H t = 1 := by
        unfold layerDelta1
        rw [max_eq_right (by linarith)]
        exact min_eq_left ((one_le_div h1gH).mpr (by linarith))
      have hy₀_eq : y₀ = n₀ - 1 := by dsimp only [y₀]; rw [hΔ0]
      have hy₁_eq : y₁ = n₁ - 1 := by dsimp only [y₁]; rw [hΔ1]
      have hk0_end : k.1 = a₀ - 1 ∨ k.1 = a₀ - 1 + omega m :=
        (part1_endpoints m a₀ (omega m) n₀ k.1 ha₀ (Or.inr rfl) hn₀_lo hn₀_hi).1 (by rwa [← hy₀_eq])
      have hk1_end : k.2 = a₁ - 1 ∨ k.2 = a₁ - 1 + d₁ :=
        (part1_endpoints m a₁ d₁ n₁ k.2 ha₁ hd₁ hn₁_lo hn₁_hi).1 (by rwa [← hy₁_eq])
      have hk1_nn : (0 : ℝ) ≤ k.2 :=
        isGridMult_le_of_close hω h0g_mult hk1g hy₁_nn hk1abs
      refine ⟨?_, ?_⟩
      · unfold ValidCandidatePair
        refine ⟨hk0g, hk1g, hk0_ge_one, hceil_le, ?_, ?_, fun _ => ha₁_lt, ?_⟩
        · rw [if_neg (by decide : ¬ (3 : Fin 4) ≠ 3)]; exact hk1_nn
        · intro h; exact absurd h (by decide)
        · rw [if_neg (by decide : (3 : Fin 4) ≠ 0), if_neg (by decide : (3 : Fin 4) ≠ 1)]
          exact ⟨hk0_end, hk1_end⟩
      · have hr : pairRange g (omega m) H_min H_max HV_min HV_max a₀ (omega m) a₁ d₁ 3 k =
            (HV_min, min M_const HV_max) := by
          dsimp only [pairRange]
          rw [if_neg (by decide : (3 : Fin 4) ≠ 0), if_neg (by decide : (3 : Fin 4) ≠ 1),
            if_neg (by decide : (3 : Fin 4) ≠ 2)]
        dsimp only
        rw [hr]
        exact ⟨fun hne => (hne rfl).elim, h3.2.1, h3.2.2⟩
  -- Pairwise comparability and range overlap.
  refine ⟨hc2, hc3, hsingle, ?_⟩
  intro k hk k' hk'
  have hr1 := (hsingle k hk).2
  have hr2 := (hsingle k' hk').2
  dsimp only at hr1 hr2 ⊢
  obtain ⟨ϑ, _, hϑ0, hϑ1⟩ := exists_of_roundPairProb_pos (roundPairProb_pos_of_mem_roundSupport hk)
  obtain ⟨ϑ', _, hϑ'0, hϑ'1⟩ :=
    exists_of_roundPairProb_pos (roundPairProb_pos_of_mem_roundSupport hk')
  refine ⟨⟨?_, ?_, ?_⟩, max_le hr1.2.1 hr2.2.1, le_min hr1.2.2 hr2.2.2⟩
  · rcases le_total ϑ ϑ' with h | h
    · right
      rw [← hϑ'0, ← hϑ0, ← hϑ'1, ← hϑ1]
      exact ⟨roundCoord_antitone hω h, roundCoord_antitone hω h⟩
    · left
      rw [← hϑ0, ← hϑ'0, ← hϑ1, ← hϑ'1]
      exact ⟨roundCoord_antitone hω h, roundCoord_antitone hω h⟩
  · have hb := roundCoord_bounds (y := y₀) (ϑ := ϑ) hω
    have hb' := roundCoord_bounds (y := y₀) (ϑ := ϑ') hω
    rw [← hϑ0, ← hϑ'0, abs_le]
    constructor <;> linarith
  · have hb := roundCoord_bounds (y := y₁) (ϑ := ϑ) hω
    have hb' := roundCoord_bounds (y := y₁) (ϑ := ϑ') hω
    rw [← hϑ1, ← hϑ'1, abs_le]
    constructor <;> linarith

theorem roundSupport_eq_lem81 (m : ℕ) (y₀ y₁ : ℝ) :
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
    let K : Finset (ℝ × ℝ) :=
      {pDown} ∪ (if f₀ ≠ f₁ then {pMid} else ∅) ∪ (if 0 < min f₀ f₁ then {pUp} else ∅)
    let ρ : ℝ × ℝ → ℝ := fun k =>
      (if k = pDown then 1 - max f₀ f₁ else 0) +
      (if f₀ ≠ f₁ ∧ k = pMid then |f₀ - f₁| else 0) +
      (if 0 < min f₀ f₁ ∧ k = pUp then min f₀ f₁ else 0)
    roundSupport (omega m) y₀ y₁ = K ∧
    (∀ k : ℝ × ℝ, roundPairProb (omega m) y₀ y₁ k = ρ k) ∧
    (roundSupport (omega m) y₀ y₁).card ≤ 3 := by
  intro ωInv q₀ q₁ f₀ f₁ lo₀ hi₀ lo₁ hi₁ pDown pMid pUp K ρ
  have hωInv_pos : 0 < ωInv := by dsimp only [ωInv]; positivity
  have hω_eq : omega m = 1 / ωInv := rfl
  have hdiv : ∀ y : ℝ, y / omega m = y * ωInv := by
    intro y; rw [hω_eq, one_div, div_inv_eq_mul]
  have hmul : ∀ x : ℝ, x * omega m = x / ωInv := by
    intro x; rw [hω_eq, mul_one_div]
  have hq₀ : Int.floor (y₀ / omega m) = q₀ := by rw [hdiv]
  have hq₁ : Int.floor (y₁ / omega m) = q₁ := by rw [hdiv]
  have hf₀_eq : Int.fract (y₀ / omega m) = f₀ := by rw [Int.fract, hdiv]
  have hf₁_eq : Int.fract (y₁ / omega m) = f₁ := by rw [Int.fract, hdiv]
  have hf₀_nn : 0 ≤ f₀ := by rw [← hf₀_eq]; exact Int.fract_nonneg _
  have hf₀_lt : f₀ < 1 := by rw [← hf₀_eq]; exact Int.fract_lt_one _
  have hf₁_nn : 0 ≤ f₁ := by rw [← hf₁_eq]; exact Int.fract_nonneg _
  have hf₁_lt : f₁ < 1 := by rw [← hf₁_eq]; exact Int.fract_lt_one _
  have hlo₀_eq : (Int.floor (y₀ / omega m) : ℝ) * omega m = lo₀ := by rw [hq₀, hmul]
  have hhi₀_eq : ((Int.floor (y₀ / omega m) : ℝ) + 1) * omega m = hi₀ := by
    rw [hq₀, hmul]; dsimp only [hi₀]; push_cast; rfl
  have hlo₁_eq : (Int.floor (y₁ / omega m) : ℝ) * omega m = lo₁ := by rw [hq₁, hmul]
  have hhi₁_eq : ((Int.floor (y₁ / omega m) : ℝ) + 1) * omega m = hi₁ := by
    rw [hq₁, hmul]; dsimp only [hi₁]; push_cast; rfl
  have hne₀ : lo₀ ≠ hi₀ := by
    dsimp only [lo₀, hi₀]
    intro h
    have h' := congrArg (fun x : ℝ => x * ωInv) h
    dsimp only at h'
    rw [div_mul_cancel₀ _ hωInv_pos.ne', div_mul_cancel₀ _ hωInv_pos.ne'] at h'
    push_cast at h'
    linarith
  have hne₁ : lo₁ ≠ hi₁ := by
    dsimp only [lo₁, hi₁]
    intro h
    have h' := congrArg (fun x : ℝ => x * ωInv) h
    dsimp only at h'
    rw [div_mul_cancel₀ _ hωInv_pos.ne', div_mul_cancel₀ _ hωInv_pos.ne'] at h'
    push_cast at h'
    linarith
  have hrc₀ : ∀ ϑ : ℝ, roundCoord (omega m) y₀ ϑ = if ϑ < f₀ then hi₀ else lo₀ := by
    intro ϑ
    unfold roundCoord
    by_cases h : ϑ < f₀
    · have h' : ϑ < Int.fract (y₀ / omega m) := by rwa [hf₀_eq]
      rw [if_pos h', if_pos h, hhi₀_eq]
    · have h' : ¬ ϑ < Int.fract (y₀ / omega m) := by rwa [hf₀_eq]
      rw [if_neg h', if_neg h, hlo₀_eq]
  have hrc₁ : ∀ ϑ : ℝ, roundCoord (omega m) y₁ ϑ = if ϑ < f₁ then hi₁ else lo₁ := by
    intro ϑ
    unfold roundCoord
    by_cases h : ϑ < f₁
    · have h' : ϑ < Int.fract (y₁ / omega m) := by rwa [hf₁_eq]
      rw [if_pos h', if_pos h, hhi₁_eq]
    · have h' : ¬ ϑ < Int.fract (y₁ / omega m) := by rwa [hf₁_eq]
      rw [if_neg h', if_neg h, hlo₁_eq]
  have htoReal : ∀ r : ℝ, (ENNReal.ofReal r).toReal = max r 0 := by
    intro r
    rcases le_total 0 r with hr | hr
    · rw [ENNReal.toReal_ofReal hr, max_eq_left hr]
    · rw [ENNReal.ofReal_of_nonpos hr, ENNReal.toReal_zero, max_eq_right hr]
  -- Compute the 4 fiber probabilities.
  have hprob_ll : roundPairProb (omega m) y₀ y₁ (lo₀, lo₁) = 1 - max f₀ f₁ := by
    unfold roundPairProb
    dsimp only
    have hs : {ϑ : ℝ | ϑ ∈ Set.Ico (0 : ℝ) 1 ∧
        roundCoord (omega m) y₀ ϑ = lo₀ ∧ roundCoord (omega m) y₁ ϑ = lo₁} =
        Set.Ico (max f₀ f₁) 1 := by
      ext ϑ
      simp only [Set.mem_setOf_eq, Set.mem_Ico, hrc₀, hrc₁, max_le_iff]
      constructor
      · rintro ⟨⟨_, h1⟩, h0, h2⟩
        split_ifs at h0 with hc0
        · exact (hne₀ h0.symm).elim
        split_ifs at h2 with hc1
        · exact (hne₁ h2.symm).elim
        exact ⟨⟨not_lt.mp hc0, not_lt.mp hc1⟩, h1⟩
      · rintro ⟨⟨hc0, hc1⟩, h1⟩
        exact ⟨⟨le_trans hf₀_nn hc0, h1⟩, if_neg (not_lt.mpr hc0), if_neg (not_lt.mpr hc1)⟩
    rw [hs, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith [max_lt hf₀_lt hf₁_lt])]
  have hprob_hh : roundPairProb (omega m) y₀ y₁ (hi₀, hi₁) = min f₀ f₁ := by
    unfold roundPairProb
    dsimp only
    have hs : {ϑ : ℝ | ϑ ∈ Set.Ico (0 : ℝ) 1 ∧
        roundCoord (omega m) y₀ ϑ = hi₀ ∧ roundCoord (omega m) y₁ ϑ = hi₁} =
        Set.Ico 0 (min f₀ f₁) := by
      ext ϑ
      simp only [Set.mem_setOf_eq, Set.mem_Ico, hrc₀, hrc₁, lt_min_iff]
      constructor
      · rintro ⟨⟨h0, _⟩, ha, hb⟩
        split_ifs at ha with hc0
        · split_ifs at hb with hc1
          · exact ⟨h0, hc0, hc1⟩
          · exact (hne₁ hb).elim
        · exact (hne₀ ha).elim
      · rintro ⟨h0, hc0, hc1⟩
        exact ⟨⟨h0, lt_trans hc0 hf₀_lt⟩, if_pos hc0, if_pos hc1⟩
    rw [hs, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (le_min hf₀_nn hf₁_nn)]
  have hprob_lh : roundPairProb (omega m) y₀ y₁ (lo₀, hi₁) = max (f₁ - f₀) 0 := by
    unfold roundPairProb
    dsimp only
    have hs : {ϑ : ℝ | ϑ ∈ Set.Ico (0 : ℝ) 1 ∧
        roundCoord (omega m) y₀ ϑ = lo₀ ∧ roundCoord (omega m) y₁ ϑ = hi₁} =
        Set.Ico f₀ f₁ := by
      ext ϑ
      simp only [Set.mem_setOf_eq, Set.mem_Ico, hrc₀, hrc₁]
      constructor
      · rintro ⟨_, ha, hb⟩
        split_ifs at ha with hc0
        · exact (hne₀ ha.symm).elim
        split_ifs at hb with hc1
        · exact ⟨not_lt.mp hc0, hc1⟩
        · exact (hne₁ hb).elim
      · rintro ⟨hc0, hc1⟩
        exact ⟨⟨le_trans hf₀_nn hc0, lt_trans hc1 hf₁_lt⟩, if_neg (not_lt.mpr hc0), if_pos hc1⟩
    rw [hs, Real.volume_Ico, htoReal]
  have hprob_hl : roundPairProb (omega m) y₀ y₁ (hi₀, lo₁) = max (f₀ - f₁) 0 := by
    unfold roundPairProb
    dsimp only
    have hs : {ϑ : ℝ | ϑ ∈ Set.Ico (0 : ℝ) 1 ∧
        roundCoord (omega m) y₀ ϑ = hi₀ ∧ roundCoord (omega m) y₁ ϑ = lo₁} =
        Set.Ico f₁ f₀ := by
      ext ϑ
      simp only [Set.mem_setOf_eq, Set.mem_Ico, hrc₀, hrc₁]
      constructor
      · rintro ⟨_, ha, hb⟩
        split_ifs at ha with hc0
        · split_ifs at hb with hc1
          · exact (hne₁ hb.symm).elim
          · exact ⟨not_lt.mp hc1, hc0⟩
        · exact (hne₀ ha).elim
      · rintro ⟨hc1, hc0⟩
        exact ⟨⟨le_trans hf₁_nn hc1, lt_trans hc0 hf₀_lt⟩, if_pos hc0, if_neg (not_lt.mpr hc1)⟩
    rw [hs, Real.volume_Ico, htoReal]
  have hρ_other : ∀ k0 k1 : ℝ,
      (k0 ≠ lo₀ ∧ k0 ≠ hi₀) ∨ (k1 ≠ lo₁ ∧ k1 ≠ hi₁) →
      roundPairProb (omega m) y₀ y₁ (k0, k1) = ρ (k0, k1) := by
    intro k0 k1 hbad
    have h0 : roundPairProb (omega m) y₀ y₁ (k0, k1) = 0 := by
      unfold roundPairProb
      dsimp only
      have hs : {ϑ : ℝ | ϑ ∈ Set.Ico (0 : ℝ) 1 ∧
          roundCoord (omega m) y₀ ϑ = k0 ∧ roundCoord (omega m) y₁ ϑ = k1} = ∅ := by
        ext ϑ
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, hrc₀, hrc₁]
        rintro ⟨_, ha, hb⟩
        rcases hbad with ⟨h0l, h0h⟩ | ⟨h1l, h1h⟩
        · split_ifs at ha
          · exact h0h ha.symm
          · exact h0l ha.symm
        · split_ifs at hb
          · exact h1h hb.symm
          · exact h1l hb.symm
      rw [hs, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    have hnd : (k0, k1) ≠ pDown := by
      intro h
      rcases hbad with ⟨h0l, _⟩ | ⟨h1l, _⟩
      · exact h0l (congrArg Prod.fst h)
      · exact h1l (congrArg Prod.snd h)
    have hnm : ¬ (f₀ ≠ f₁ ∧ (k0, k1) = pMid) := by
      rintro ⟨_, h⟩
      dsimp only [pMid] at h
      split_ifs at h
      · rcases hbad with ⟨h0l, _⟩ | ⟨_, h1h⟩
        · exact h0l (congrArg Prod.fst h)
        · exact h1h (congrArg Prod.snd h)
      · rcases hbad with ⟨_, h0h⟩ | ⟨h1l, _⟩
        · exact h0h (congrArg Prod.fst h)
        · exact h1l (congrArg Prod.snd h)
    have hnu : ¬ (0 < min f₀ f₁ ∧ (k0, k1) = pUp) := by
      rintro ⟨_, h⟩
      rcases hbad with ⟨_, h0h⟩ | ⟨_, h1h⟩
      · exact h0h (congrArg Prod.fst h)
      · exact h1h (congrArg Prod.snd h)
    rw [h0]
    dsimp only [ρ]
    rw [if_neg hnd, if_neg hnm, if_neg hnu]
    ring
  have hprob_eq : ∀ k : ℝ × ℝ, roundPairProb (omega m) y₀ y₁ k = ρ k := by
    rintro ⟨k0, k1⟩
    by_cases hk0l : k0 = lo₀
    · subst hk0l
      by_cases hk1l : k1 = lo₁
      · subst hk1l
        have hnd : (lo₀, lo₁) = pDown := rfl
        have hnm : ¬ (f₀ ≠ f₁ ∧ (lo₀, lo₁) = pMid) := by
          rintro ⟨_, h⟩
          dsimp only [pMid] at h
          split_ifs at h
          · exact hne₁ (congrArg Prod.snd h)
          · exact hne₀ (congrArg Prod.fst h)
        have hnu : ¬ (0 < min f₀ f₁ ∧ (lo₀, lo₁) = pUp) :=
          fun h => hne₀ (congrArg Prod.fst h.2)
        rw [hprob_ll]; dsimp only [ρ]
        rw [if_pos hnd, if_neg hnm, if_neg hnu]; ring
      · by_cases hk1h : k1 = hi₁
        · subst hk1h
          have hnd : (lo₀, hi₁) ≠ pDown := fun h => hne₁ (congrArg Prod.snd h).symm
          have hnu : ¬ (0 < min f₀ f₁ ∧ (lo₀, hi₁) = pUp) :=
            fun h => hne₀ (congrArg Prod.fst h.2)
          rw [hprob_lh]; dsimp only [ρ]
          rw [if_neg hnd, if_neg hnu]
          by_cases hle : f₀ ≤ f₁
          · rw [max_eq_left (sub_nonneg.mpr hle)]
            by_cases heq : f₀ = f₁
            · have hnm : ¬ (f₀ ≠ f₁ ∧ (lo₀, hi₁) = pMid) := fun h => h.1 heq
              rw [if_neg hnm]; linarith
            · have hpm : (lo₀, hi₁) = pMid := by dsimp only [pMid]; rw [if_pos hle]
              have hnm : f₀ ≠ f₁ ∧ (lo₀, hi₁) = pMid := ⟨heq, hpm⟩
              rw [if_pos hnm, abs_of_neg (sub_neg.mpr (lt_of_le_of_ne hle heq))]; ring
          · have hlt : f₁ < f₀ := not_le.mp hle
            have hnm : ¬ (f₀ ≠ f₁ ∧ (lo₀, hi₁) = pMid) := by
              rintro ⟨_, h⟩; dsimp only [pMid] at h; rw [if_neg hle] at h
              exact hne₀ (congrArg Prod.fst h)
            rw [max_eq_right (by linarith), if_neg hnm]; ring
        · exact hρ_other lo₀ k1 (Or.inr ⟨hk1l, hk1h⟩)
    · by_cases hk0h : k0 = hi₀
      · subst hk0h
        by_cases hk1l : k1 = lo₁
        · subst hk1l
          have hnd : (hi₀, lo₁) ≠ pDown := fun h => hne₀ (congrArg Prod.fst h).symm
          have hnu : ¬ (0 < min f₀ f₁ ∧ (hi₀, lo₁) = pUp) :=
            fun h => hne₁ (congrArg Prod.snd h.2)
          rw [hprob_hl]; dsimp only [ρ]
          rw [if_neg hnd, if_neg hnu]
          by_cases hle : f₀ ≤ f₁
          · have hnm : ¬ (f₀ ≠ f₁ ∧ (hi₀, lo₁) = pMid) := by
              rintro ⟨_, h⟩; dsimp only [pMid] at h; rw [if_pos hle] at h
              exact hne₀ (congrArg Prod.fst h).symm
            rw [max_eq_right (by linarith), if_neg hnm]; ring
          · have hlt : f₁ < f₀ := not_le.mp hle
            have hpm : (hi₀, lo₁) = pMid := by dsimp only [pMid]; rw [if_neg hle]
            have hnm : f₀ ≠ f₁ ∧ (hi₀, lo₁) = pMid := ⟨ne_of_gt hlt, hpm⟩
            rw [max_eq_left (sub_nonneg.mpr hlt.le), if_pos hnm,
              abs_of_pos (sub_pos.mpr hlt)]; ring
        · by_cases hk1h : k1 = hi₁
          · subst hk1h
            have hnd : (hi₀, hi₁) ≠ pDown := fun h => hne₀ (congrArg Prod.fst h).symm
            have hnm : ¬ (f₀ ≠ f₁ ∧ (hi₀, hi₁) = pMid) := by
              rintro ⟨_, h⟩
              dsimp only [pMid] at h
              split_ifs at h
              · exact hne₀ (congrArg Prod.fst h).symm
              · exact hne₁ (congrArg Prod.snd h).symm
            rw [hprob_hh]; dsimp only [ρ]
            rw [if_neg hnd, if_neg hnm]
            by_cases hm : 0 < min f₀ f₁
            · have hnu : 0 < min f₀ f₁ ∧ (hi₀, hi₁) = pUp := ⟨hm, rfl⟩
              rw [if_pos hnu]; ring
            · have hnu : ¬ (0 < min f₀ f₁ ∧ (hi₀, hi₁) = pUp) := fun h => hm h.1
              rw [if_neg hnu]
              have hmin_nn : 0 ≤ min f₀ f₁ := le_min hf₀_nn hf₁_nn
              linarith
          · exact hρ_other hi₀ k1 (Or.inr ⟨hk1l, hk1h⟩)
      · exact hρ_other k0 k1 (Or.inl ⟨hk0l, hk0h⟩)
  have hsupp_eq : roundSupport (omega m) y₀ y₁ = K := by
    ext k
    unfold roundSupport
    rw [Finset.mem_filter, hlo₀_eq, hhi₀_eq, hlo₁_eq, hhi₁_eq]
    dsimp only [K]
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    constructor
    · rintro ⟨hk, hpos⟩
      rcases hk with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · rw [hprob_hl, lt_max_iff] at hpos
        have hlt : f₁ < f₀ := by rcases hpos with h | h <;> linarith
        refine Or.inl (Or.inr ?_)
        rw [if_pos (ne_of_gt hlt), Finset.mem_singleton]
        dsimp only [pMid]
        rw [if_neg (not_le.mpr hlt)]
      · rw [hprob_lh, lt_max_iff] at hpos
        have hlt : f₀ < f₁ := by rcases hpos with h | h <;> linarith
        refine Or.inl (Or.inr ?_)
        rw [if_pos (ne_of_lt hlt), Finset.mem_singleton]
        dsimp only [pMid]
        rw [if_pos hlt.le]
      · refine Or.inr ?_
        rw [hprob_hh] at hpos
        rw [if_pos hpos, Finset.mem_singleton]
    · rintro ((rfl | hmid) | hup)
      · refine ⟨Or.inl rfl, ?_⟩
        dsimp only [pDown]
        rw [hprob_ll]
        linarith [max_lt hf₀_lt hf₁_lt]
      · split_ifs at hmid with hne
        · rw [Finset.mem_singleton] at hmid
          subst hmid
          dsimp only [pMid]
          split_ifs with hle
          · refine ⟨Or.inr (Or.inr (Or.inl rfl)), ?_⟩
            rw [hprob_lh, lt_max_iff]
            exact Or.inl (sub_pos.mpr (lt_of_le_of_ne hle hne))
          · refine ⟨Or.inr (Or.inl rfl), ?_⟩
            rw [hprob_hl, lt_max_iff]
            exact Or.inl (sub_pos.mpr (not_le.mp hle))
        · simp at hmid
      · split_ifs at hup with hmin
        · rw [Finset.mem_singleton] at hup
          subst hup
          exact ⟨Or.inr (Or.inr (Or.inr rfl)), by dsimp only [pUp]; rwa [hprob_hh]⟩
        · simp at hup
  have hcard : (roundSupport (omega m) y₀ y₁).card ≤ 3 := by
    rw [hsupp_eq]
    dsimp only [K]
    refine (Finset.card_union_le _ _).trans ?_
    refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
    rw [Finset.card_singleton]
    split_ifs <;> simp only [Finset.card_singleton, Finset.card_empty] <;> omega
  exact ⟨hsupp_eq, hprob_eq, hcard⟩

theorem roundSupport_natCeil_le (m : ℕ) {y₀ y₁ : ℝ} {k : ℝ × ℝ}
    (hk : k ∈ roundSupport (omega m) y₀ y₁) :
    Nat.ceil k.1 ≤ Nat.ceil y₀ ∧ Nat.ceil k.2 ≤ Nat.ceil y₁ := by
  have hω : 0 < omega m := omega_pos m
  obtain ⟨hk0p, hk1p⟩ :=
    roundCoordProb_pos_of_roundPairProb_pos (roundPairProb_pos_of_mem_roundSupport hk)
  obtain ⟨hk0g, hk0abs⟩ := roundCoordProb_pos_props hω hk0p
  obtain ⟨hk1g, hk1abs⟩ := roundCoordProb_pos_props hω hk1p
  exact ⟨Nat.ceil_le.mpr (le_isGridMult_of_close hω (isGridMult_nat m _) hk0g
      (Nat.le_ceil y₀) hk0abs),
    Nat.ceil_le.mpr (le_isGridMult_of_close hω (isGridMult_nat m _) hk1g
      (Nat.le_ceil y₁) hk1abs)⟩

theorem gridMult_lt_two_add_le (m : ℕ) {a₁ d₁ : ℝ}
    (ha₁ : isGridMult (omega m) a₁) (hd₁ : d₁ = 0 ∨ d₁ = omega m) (hlt : a₁ < 2) :
    a₁ + d₁ ≤ 2 := by
  have hω : 0 < omega m := omega_pos m
  have h2 : isGridMult (omega m) 2 := by simpa using isGridMult_int m 2
  rcases hd₁ with rfl | rfl
  · linarith
  · have ha₁' : isGridMult (omega m) (a₁ + omega m) := isGridMult_add ha₁ (isGridMult_self _)
    exact isGridMult_le_of_lt_add hω ha₁' h2 (by linarith)

end UL.Proof_clm_a4_locating_rounded_lists.RaceT
