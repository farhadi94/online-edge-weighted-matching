import UL.Stmt.clm_a4_count_plane_cover
set_option autoImplicit false

namespace UL

section Helpers

open UL.ClmA4CountPlaneCover

private lemma excess_nonneg {ι : Type} [Fintype ι] (d : ι → ℝ) (c : ℝ) :
    0 ≤ excess d c :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

private lemma excess_le_sum {ι : Type} [Fintype ι] (d : ι → ℝ) (c : ℝ)
    (hd0 : ∀ j, 0 ≤ d j) (hc : 0 ≤ c) :
    excess d c ≤ ∑ j : ι, d j := by
  refine Finset.sum_le_sum fun j _ => ?_
  exact max_le (by linarith) (hd0 j)

private lemma exists_gt_of_excess_pos {ι : Type} [Fintype ι] (d : ι → ℝ) (c : ℝ)
    (hpos : 0 < excess d c) :
    ∃ j : ι, c < d j := by
  by_contra h
  push_neg at h
  have hzero : excess d c = 0 :=
    Finset.sum_eq_zero fun j _ => max_eq_right (sub_nonpos.mpr (h j))
  linarith

private lemma n0_eq_sum_w0 {ι : Type} [Fintype ι] (d : ι → ℝ) (gH : ℝ)
    (hgH : 0 < gH) (hd1 : ∑ j : ι, d j = 1) :
    (1 - excess d gH) / gH = ∑ j : ι, min (d j / gH) 1 := by
  have hsub : 1 - excess d gH = ∑ j : ι, min (d j) gH := by
    rw [← hd1, excess, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases le_total (d j) gH with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, sub_zero]
    · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h]; ring
  rw [hsub, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases le_total (d j) gH with h | h
  · rw [min_eq_left h, min_eq_left ((div_le_one hgH).mpr h)]
  · rw [min_eq_right h, div_self hgH.ne', min_eq_right ((one_le_div hgH).mpr h)]

private lemma w1_nonneg {x g H : ℝ} (hg1 : g < 1) (hH : 0 < H) :
    0 ≤ (max (x - g * H) 0 - max (x - H) 0) / ((1 - g) * H) := by
  have hden : 0 < (1 - g) * H := mul_pos (sub_pos.mpr hg1) hH
  have hle : max (x - H) 0 ≤ max (x - g * H) 0 := by
    refine max_le (le_trans ?_ (le_max_left _ _)) (le_max_right _ _)
    nlinarith
  exact div_nonneg (sub_nonneg.mpr hle) hden.le

private lemma w1_le_one {x g H : ℝ} (hg1 : g < 1) (hH : 0 < H) :
    (max (x - g * H) 0 - max (x - H) 0) / ((1 - g) * H) ≤ 1 := by
  have hden : 0 < (1 - g) * H := mul_pos (sub_pos.mpr hg1) hH
  rw [div_le_one hden]
  have hle : max (x - g * H) 0 ≤ max (x - H) 0 + (1 - g) * H := by
    refine max_le ?_ ?_
    · have h1 : x - H ≤ max (x - H) 0 := le_max_left _ _
      linarith
    · have h2 : 0 ≤ max (x - H) 0 := le_max_right _ _
      linarith
  linarith

private lemma w1_eq_zero_of_le {x g H : ℝ} (hg1 : g < 1) (hH : 0 < H) (hx : x ≤ g * H) :
    (max (x - g * H) 0 - max (x - H) 0) / ((1 - g) * H) = 0 := by
  have hxH : x ≤ H := by nlinarith
  rw [max_eq_right (sub_nonpos.mpr hx), max_eq_right (sub_nonpos.mpr hxH), sub_self, zero_div]

private lemma w1_eq_one_of_gt {x g H : ℝ} (hg1 : g < 1) (hH : 0 < H) (hx : H < x) :
    (max (x - g * H) 0 - max (x - H) 0) / ((1 - g) * H) = 1 := by
  have hden : (1 - g) * H ≠ 0 := (mul_pos (sub_pos.mpr hg1) hH).ne'
  have hxgH : g * H ≤ x := by nlinarith
  rw [max_eq_left (sub_nonneg.mpr hxgH), max_eq_left (sub_nonneg.mpr hx.le)]
  have hnum : (x - g * H) - (x - H) = (1 - g) * H := by ring
  rw [hnum, div_self hden]

private lemma n1_eq_sum_w1 {ι : Type} [Fintype ι] (d : ι → ℝ) (g H : ℝ) :
    (excess d (g * H) - excess d H) / ((1 - g) * H) =
      ∑ j : ι, (max (d j - g * H) 0 - max (d j - H) 0) / ((1 - g) * H) := by
  rw [excess, excess, ← Finset.sum_sub_distrib, Finset.sum_div]

private lemma profile_counts_props {fam : Family}
    (hg0 : 0 < fam.g) (hg1 : fam.g < 1) (hnu0 : 0 ≤ fam.nu)
    (hnu_wbar : fam.nu < fam.wbar) (hwbar_top : fam.wbar < 1 + fam.nu)
    {ι : Type} [Fintype ι] (d : ι → ℝ) (H : ℝ)
    (hd0 : ∀ j, 0 ≤ d j) (hd1 : ∑ j, d j = 1) (hdM : ∀ j, d j ≤ M_bound)
    (hH_pos : 0 < H)
    (hwbar : excess d H + fam.nu * excess d (fam.g * H) = fam.wbar) :
    let U := excess d (fam.g * H)
    let V := excess d H
    let n0 := (1 - U) / (fam.g * H)
    let n1 := (U - V) / ((1 - fam.g) * H)
    0 < denom fam n0 n1 ∧
    H_of fam n0 n1 = H ∧
    U_of fam n0 n1 = U ∧
    V_of fam n0 n1 = V ∧
    1 ≤ n1 ∧
    (Nat.ceil n1 : ℝ) ≤ n0 ∧
    n1 ≤ n0 ∧
    (n1 < 2 → H_of fam n0 n1 + V_of fam n0 n1 ≤ M_bound ∧
      ∀ j₁ j₂ : ι, H < d j₁ → H < d j₂ → j₁ = j₂) := by
  intro U V n0 n1
  classical
  have hgH_pos : 0 < fam.g * H := mul_pos hg0 hH_pos
  have h1gH_pos : 0 < (1 - fam.g) * H := mul_pos (sub_pos.mpr hg1) hH_pos
  have hU_nonneg : 0 ≤ U := excess_nonneg d (fam.g * H)
  have hU_le1 : U ≤ 1 := by
    calc U ≤ ∑ j : ι, d j := excess_le_sum d (fam.g * H) hd0 hgH_pos.le
      _ = 1 := hd1
  have hV_pos : 0 < V := by nlinarith
  obtain ⟨j₀, hj₀⟩ := exists_gt_of_excess_pos d H hV_pos
  let w0 : ι → ℝ := fun j => min (d j / (fam.g * H)) 1
  let w1 : ι → ℝ := fun j => (max (d j - fam.g * H) 0 - max (d j - H) 0) / ((1 - fam.g) * H)
  have hn0_sum : n0 = ∑ j, w0 j := n0_eq_sum_w0 d (fam.g * H) hgH_pos hd1
  have hn1_sum : n1 = ∑ j, w1 j := n1_eq_sum_w1 d fam.g H
  have hw0_nonneg : ∀ j, 0 ≤ w0 j := fun j =>
    le_min (div_nonneg (hd0 j) hgH_pos.le) zero_le_one
  have hw1_nonneg : ∀ j, 0 ≤ w1 j := fun j => w1_nonneg hg1 hH_pos
  have hw1_le1 : ∀ j, w1 j ≤ 1 := fun j => w1_le_one hg1 hH_pos
  have hn1_ge1 : 1 ≤ n1 := by
    rw [hn1_sum, ← w1_eq_one_of_gt hg1 hH_pos hj₀]
    exact Finset.single_le_sum (fun j _ => hw1_nonneg j) (Finset.mem_univ j₀)
  let S : Finset ι := Finset.univ.filter (fun j => fam.g * H < d j)
  have hn1_le_S : n1 ≤ (S.card : ℝ) := by
    rw [hn1_sum]
    have hsum_S : ∑ j : ι, w1 j = ∑ j ∈ S, w1 j := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => fam.g * H < d j)]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j => ¬ fam.g * H < d j), w1 j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_filter, not_lt] at hj
        exact w1_eq_zero_of_le hg1 hH_pos hj.2
      rw [hzero, add_zero]
    rw [hsum_S]
    calc ∑ j ∈ S, w1 j ≤ ∑ _j ∈ S, (1 : ℝ) := Finset.sum_le_sum fun j _ => hw1_le1 j
      _ = (S.card : ℝ) := by simp
  have hceil_le_S : Nat.ceil n1 ≤ S.card := Nat.ceil_le.mpr hn1_le_S
  have hS_le_n0 : (S.card : ℝ) ≤ n0 := by
    have hS_eq : (S.card : ℝ) = ∑ j ∈ S, w0 j := by
      have : ∀ j ∈ S, w0 j = 1 := fun j hj => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact min_eq_right ((one_le_div hgH_pos).mpr hj.le)
      calc (S.card : ℝ) = ∑ _j ∈ S, (1 : ℝ) := by simp
        _ = ∑ j ∈ S, w0 j := (Finset.sum_congr rfl this).symm
    rw [hS_eq, hn0_sum]
    exact Finset.sum_le_univ_sum_of_nonneg hw0_nonneg
  have hceil_le_n0 : (Nat.ceil n1 : ℝ) ≤ n0 := by
    exact le_trans (by exact_mod_cast hceil_le_S) hS_le_n0
  have hn1_le_n0 : n1 ≤ n0 := (Nat.le_ceil n1).trans hceil_le_n0
  have hU_eq : 1 - fam.g * H * n0 = U := by
    have : fam.g * H * n0 = 1 - U := by
      dsimp only [n0]
      rw [mul_div_cancel₀ _ hgH_pos.ne']
    linarith
  have hV_eq : U - (1 - fam.g) * H * n1 = V := by
    have : (1 - fam.g) * H * n1 = U - V := by
      dsimp only [n1]
      rw [mul_div_cancel₀ _ h1gH_pos.ne']
    linarith
  have hden_mul_H : denom fam n0 n1 * H = 1 + fam.nu - fam.wbar := by
    have hd : denom fam n0 n1 * H =
        (1 + fam.nu) * (fam.g * H * n0) + (1 - fam.g) * H * n1 := by
      unfold denom; ring
    have hU' : fam.g * H * n0 = 1 - U := by linarith
    have hV' : (1 - fam.g) * H * n1 = U - V := by linarith
    have hwbar' : V + fam.nu * U = fam.wbar := hwbar
    rw [hd, hU', hV']
    linear_combination -hwbar'
  have hden_pos : 0 < denom fam n0 n1 := by
    by_contra hle
    push_neg at hle
    have : denom fam n0 n1 * H ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hH_pos.le
    linarith
  have hH_eq : H_of fam n0 n1 = H := by
    rw [H_of, div_eq_iff hden_pos.ne']
    linarith [hden_mul_H]
  have hU_of_eq : U_of fam n0 n1 = U := by
    rw [U_of, hH_eq]
    exact hU_eq
  have hV_of_eq : V_of fam n0 n1 = V := by
    rw [V_of, hU_of_eq]
    linarith
  refine ⟨hden_pos, hH_eq, hU_of_eq, hV_of_eq, hn1_ge1, hceil_le_n0, hn1_le_n0, ?_⟩
  intro hn1_lt2
  have huniq : ∀ j₁ j₂ : ι, H < d j₁ → H < d j₂ → j₁ = j₂ := by
    intro j₁ j₂ hj₁ hj₂
    by_contra hne
    have h2 : (2 : ℝ) ≤ n1 := by
      rw [hn1_sum]
      have hsub : ({j₁, j₂} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_pair : ∑ j ∈ ({j₁, j₂} : Finset ι), w1 j = 2 := by
        rw [Finset.sum_pair hne]
        dsimp only [w1]
        rw [w1_eq_one_of_gt hg1 hH_pos hj₁, w1_eq_one_of_gt hg1 hH_pos hj₂]
        norm_num
      rw [← hsum_pair]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hw1_nonneg j
    linarith
  refine ⟨?_, huniq⟩
  have hV_single : V = d j₀ - H := by
    dsimp only [V, excess]
    rw [Finset.sum_eq_single j₀]
    · exact max_eq_left (sub_nonneg.mpr hj₀.le)
    · intro j _ hne
      have hj_le : d j ≤ H := by
        by_contra hgt
        push_neg at hgt
        exact hne (huniq j j₀ hgt hj₀)
      exact max_eq_right (sub_nonpos.mpr hj_le)
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  rw [hH_eq, hV_of_eq, hV_single]
  linarith [hdM j₀]

private lemma small_n0_ge_two {ι : Type} [Fintype ι] (d : ι → ℝ) (H : ℝ)
    (hd0 : ∀ j, 0 ≤ d j) (hd1 : ∑ j, d j = 1) (hdM : ∀ j, d j ≤ M_bound)
    (hH_pos : 0 < H)
    (hwbar : excess d H + smallFamily.nu * excess d (smallFamily.g * H) = smallFamily.wbar) :
    2 ≤ (1 - excess d (smallFamily.g * H)) / (smallFamily.g * H) := by
  classical
  by_contra hn0_lt
  push_neg at hn0_lt
  have hg : smallFamily.g = 30 / 100 := rfl
  have hnu : smallFamily.nu = 0 := rfl
  have hw : smallFamily.wbar = 13 / 100 := rfl
  have hg_pos : 0 < smallFamily.g := by rw [hg]; norm_num
  have hgH_pos : 0 < smallFamily.g * H := mul_pos hg_pos hH_pos
  have hV_eq : excess d H = 13 / 100 := by rw [hnu, hw, zero_mul, add_zero] at hwbar; exact hwbar
  have hV_pos : 0 < excess d H := by linarith
  obtain ⟨j₀, hj₀⟩ := exists_gt_of_excess_pos d H hV_pos
  let U := excess d (smallFamily.g * H)
  let S : Finset ι := Finset.univ.filter (fun j => smallFamily.g * H < d j)
  let w0 : ι → ℝ := fun j => min (d j / (smallFamily.g * H)) 1
  have hn0_sum : (1 - U) / (smallFamily.g * H) = ∑ j, w0 j :=
    n0_eq_sum_w0 d (smallFamily.g * H) hgH_pos hd1
  have hw0_nonneg : ∀ j, 0 ≤ w0 j := fun j =>
    le_min (div_nonneg (hd0 j) hgH_pos.le) zero_le_one
  have hS_le_n0 : (S.card : ℝ) ≤ (1 - U) / (smallFamily.g * H) := by
    have hS_eq : (S.card : ℝ) = ∑ j ∈ S, w0 j := by
      have : ∀ j ∈ S, w0 j = 1 := fun j hj => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact min_eq_right ((one_le_div hgH_pos).mpr hj.le)
      calc (S.card : ℝ) = ∑ _j ∈ S, (1 : ℝ) := by simp
        _ = ∑ j ∈ S, w0 j := (Finset.sum_congr rfl this).symm
    rw [hS_eq, hn0_sum]
    exact Finset.sum_le_univ_sum_of_nonneg hw0_nonneg
  have hS_lt2 : S.card < 2 := by
    have : (S.card : ℝ) < 2 := lt_of_le_of_lt hS_le_n0 hn0_lt
    exact_mod_cast this
  have hj₀_mem : j₀ ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hg]
    nlinarith
  have hother_le : ∀ j : ι, j ≠ j₀ → d j ≤ smallFamily.g * H := by
    intro j hj_ne
    by_contra hgt
    push_neg at hgt
    have hj_mem : j ∈ S := by simpa [S] using hgt
    have hpair : ({j, j₀} : Finset ι) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard2 : 2 ≤ S.card := by
      have hcard_pair : ({j, j₀} : Finset ι).card = 2 := Finset.card_pair hj_ne
      linarith [Finset.card_le_card hpair]
    omega
  have hV_single : excess d H = d j₀ - H := by
    dsimp only [excess]
    rw [Finset.sum_eq_single j₀]
    · exact max_eq_left (sub_nonneg.mpr hj₀.le)
    · intro j _ hne
      have hj_le_gH := hother_le j hne
      have hj_le_H : d j ≤ H := by rw [hg] at hj_le_gH; nlinarith
      exact max_eq_right (sub_nonpos.mpr hj_le_H)
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  have hU_single : U = d j₀ - smallFamily.g * H := by
    dsimp only [U, excess]
    rw [Finset.sum_eq_single j₀]
    · have hj₀_gH : smallFamily.g * H ≤ d j₀ := by rw [hg]; nlinarith
      exact max_eq_left (sub_nonneg.mpr hj₀_gH)
    · intro j _ hne
      exact max_eq_right (sub_nonpos.mpr (hother_le j hne))
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  have hd_le : d j₀ ≤ 66 / 100 := hdM j₀
  have h1_U_lt : 1 - U < 2 * (smallFamily.g * H) := (div_lt_iff₀ hgH_pos).mp hn0_lt
  rw [hg] at h1_U_lt hU_single
  linarith

private lemma exists_mem_bisectPositive {c : Cell} {p : ℝ × ℝ} (hp : inCell c p) :
    ∃ c' ∈ bisectPositive c, inCell c' p ∧ c.b0 ≤ c'.b0 := by
  unfold bisectPositive
  dsimp only
  have ha : ∃ ap ∈ (if c.a0 < c.a1 then
      [(c.a0, (c.a0 + c.a1) / 2), ((c.a0 + c.a1) / 2, c.a1)] else [(c.a0, c.a1)]),
      ap.1 ≤ p.1 ∧ p.1 ≤ ap.2 := by
    by_cases h : c.a0 < c.a1
    · rw [if_pos h]
      rcases le_total p.1 ((c.a0 + c.a1) / 2) with hle | hle
      · exact ⟨(c.a0, (c.a0 + c.a1) / 2), by simp, hp.1, hle⟩
      · exact ⟨((c.a0 + c.a1) / 2, c.a1), by simp, hle, hp.2.1⟩
    · rw [if_neg h]
      exact ⟨(c.a0, c.a1), by simp, hp.1, hp.2.1⟩
  have hb : ∃ bp ∈ (if c.b0 < c.b1 then
      [(c.b0, (c.b0 + c.b1) / 2), ((c.b0 + c.b1) / 2, c.b1)] else [(c.b0, c.b1)]),
      bp.1 ≤ p.2 ∧ p.2 ≤ bp.2 ∧ c.b0 ≤ bp.1 := by
    by_cases h : c.b0 < c.b1
    · rw [if_pos h]
      rcases le_total p.2 ((c.b0 + c.b1) / 2) with hle | hle
      · exact ⟨(c.b0, (c.b0 + c.b1) / 2), by simp, hp.2.2.1, hle, le_rfl⟩
      · exact ⟨((c.b0 + c.b1) / 2, c.b1), by simp, hle, hp.2.2.2, by linarith⟩
    · rw [if_neg h]
      exact ⟨(c.b0, c.b1), by simp, hp.2.2.1, hp.2.2.2, le_rfl⟩
  rcases ha with ⟨ap, hap_mem, hap1, hap2⟩
  rcases hb with ⟨bp, hbp_mem, hbp1, hbp2, hbp_b0⟩
  refine ⟨⟨ap.1, ap.2, bp.1, bp.2⟩, ?_, ⟨hap1, hap2, hbp1, hbp2⟩, hbp_b0⟩
  rw [List.mem_flatMap]
  refine ⟨ap, hap_mem, ?_⟩
  rw [List.mem_map]
  exact ⟨bp, hbp_mem, rfl⟩

private lemma cellCover_extract {fam : Family} {kept omitted : Cell → Prop}
    (homit : ∀ c, omitted c → OmittedValid fam c)
    {ι : Type} (d : ι → ℝ) (H n0 n1 : ℝ)
    (hH_min : H_min ≤ H_of fam n0 n1)
    (hHV_bound : n1 < 2 → H_of fam n0 n1 + V_of fam n0 n1 ≤ M_bound)
    (huniq : n1 < 2 → ∀ j₁ j₂ : ι, H < d j₁ → H < d j₂ → j₁ = j₂)
    {c₀ : Cell} (hcov : CellCover kept omitted c₀) :
    inCell c₀ (n0, n1) → (c₀.b0 < 2 → n1 < 2) →
    ∃ c, kept c ∧ CellCoversProfile c d H n0 n1 := by
  induction hcov with
  | keep c hk =>
    intro hin hlt2
    exact ⟨c, hk, hin, fun hb0 => huniq (hlt2 hb0)⟩
  | «omit» c ho =>
    intro hin hlt2
    rcases homit c ho with hH_lt | ⟨hb0, hHV_gt⟩
    · exfalso; linarith [hH_lt (n0, n1) hin]
    · exfalso; linarith [hHV_gt (n0, n1) hin, hHV_bound (hlt2 hb0)]
  | bisect c _ hchildren ih =>
    intro hin hlt2
    obtain ⟨c', hc'_mem, hc'_in, hc'_b0⟩ := exists_mem_bisectPositive hin
    exact ih c' hc'_mem hc'_in (fun hb0' => hlt2 (lt_of_le_of_lt hc'_b0 hb0'))

private lemma bank_start_cell_covers {n0 n1 : ℝ}
    (hn0_lo : 6 ≤ n0) (hn0_hi : n0 < 40)
    (hn1_lo : 1 ≤ n1) (hn1_hi : n1 < 11)
    (hceil : (Nat.ceil n1 : ℝ) ≤ n0) :
    ∃ c₀, isBankStartCell c₀ ∧ inCell c₀ (n0, n1) ∧ (c₀.b0 < 2 → n1 < 2) := by
  set a := Nat.floor n0
  have ha_ge6 : 6 ≤ a := Nat.le_floor (by norm_num; exact hn0_lo)
  have ha_lt40 : a < 40 := (Nat.floor_lt (by linarith)).mpr (by norm_num; exact hn0_hi)
  have ha_le : (a : ℝ) ≤ n0 := Nat.floor_le (by linarith)
  have ha_gt : n0 < (a : ℝ) + 1 := Nat.lt_floor_add_one n0
  by_cases hn1_lt2 : n1 < 2
  · refine ⟨⟨(a : ℝ), (a : ℝ) + 1, 1, 2⟩, ?_, ?_, fun _ => hn1_lt2⟩
    · refine ⟨1, a, le_rfl, by norm_num, by simp; exact ha_ge6, ha_lt40, ?_⟩
      norm_num
    · exact ⟨ha_le, ha_gt.le, hn1_lo, hn1_lt2.le⟩
  · push_neg at hn1_lt2
    by_cases hn1_eq2 : n1 = 2
    · refine ⟨⟨(a : ℝ), (a : ℝ) + 1, 2, 3⟩, ?_, ?_, fun hb0 => by linarith⟩
      · refine ⟨2, a, by norm_num, by norm_num, by simp; exact ha_ge6, ha_lt40, ?_⟩
        norm_num
      · rw [hn1_eq2]
        exact ⟨ha_le, ha_gt.le, le_rfl, by norm_num⟩
    · have hn1_gt2 : 2 < n1 := lt_of_le_of_ne hn1_lt2 (Ne.symm hn1_eq2)
      have hceil_ge3 : 3 ≤ Nat.ceil n1 := Nat.lt_ceil.mpr (by norm_num; exact hn1_gt2)
      have hceil_le11 : Nat.ceil n1 ≤ 11 := Nat.ceil_le.mpr (by norm_num; exact hn1_hi.le)
      set m := Nat.ceil n1 - 1
      have hm_ge2 : 2 ≤ m := by omega
      have hm_ge1 : 1 ≤ m := by omega
      have hm_le10 : m ≤ 10 := by omega
      have hm1_eq : m + 1 = Nat.ceil n1 := by omega
      have hceil_lt : (Nat.ceil n1 : ℝ) < n1 + 1 := Nat.ceil_lt_add_one (by linarith)
      have hn1_le_ceil : n1 ≤ (Nat.ceil n1 : ℝ) := Nat.le_ceil n1
      have hm_le_n1 : (m : ℝ) ≤ n1 := by
        have : (m : ℝ) + 1 = (Nat.ceil n1 : ℝ) := by exact_mod_cast hm1_eq
        linarith
      have hn1_le_m1 : n1 ≤ (m : ℝ) + 1 := by
        have : (m : ℝ) + 1 = (Nat.ceil n1 : ℝ) := by exact_mod_cast hm1_eq
        linarith
      have hceil_le_a : Nat.ceil n1 ≤ a := Nat.le_floor hceil
      have ha_lo : max 6 (m + 1) ≤ a := by omega
      refine ⟨⟨(a : ℝ), (a : ℝ) + 1, (m : ℝ), (m : ℝ) + 1⟩, ?_, ?_, ?_⟩
      · exact ⟨m, a, hm_ge1, hm_le10, ha_lo, ha_lt40, rfl⟩
      · exact ⟨ha_le, ha_gt.le, hm_le_n1, hn1_le_m1⟩
      · intro hb0
        exfalso
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
        linarith

private lemma small_start_cell_covers {n0 n1 : ℝ}
    (hn0_lo : 2 ≤ n0) (hn0_hi : n0 ≤ 6)
    (hn1_lo : 1 ≤ n1) (hceil : (Nat.ceil n1 : ℝ) ≤ n0) :
    ∃ c₀, isSmallStartCell c₀ ∧ inCell c₀ (n0, n1) ∧ (c₀.b0 < 2 → n1 < 2) := by
  have hn1_le6 : n1 ≤ 6 := (Nat.le_ceil n1).trans (hceil.trans hn0_hi)
  by_cases hn1_lt2 : n1 < 2
  · have hn0_lt6_or : (∃ a : ℕ, 2 ≤ a ∧ a < 6 ∧ (a : ℝ) ≤ n0 ∧ n0 ≤ (a : ℝ) + 1) := by
      by_cases h6 : n0 = 6
      · exact ⟨5, by norm_num, by norm_num, by norm_num [h6], by norm_num [h6]⟩
      · have hn0_lt6 : n0 < 6 := lt_of_le_of_ne hn0_hi h6
        exact ⟨Nat.floor n0, Nat.le_floor (by norm_num; exact hn0_lo),
          (Nat.floor_lt (by linarith)).mpr (by norm_num; exact hn0_lt6),
          Nat.floor_le (by linarith), (Nat.lt_floor_add_one n0).le⟩
    rcases hn0_lt6_or with ⟨a, ha_ge2, ha_lt6, ha_le, ha_gt⟩
    refine ⟨⟨(a : ℝ), (a : ℝ) + 1, 1, 2⟩, ?_, ?_, fun _ => hn1_lt2⟩
    · refine ⟨1, a, le_rfl, by norm_num, by simp; exact ha_ge2, by simpa using ha_lt6, ?_⟩
      norm_num
    · exact ⟨ha_le, ha_gt, hn1_lo, hn1_lt2.le⟩
  · push_neg at hn1_lt2
    by_cases hn1_eq2 : n1 = 2
    · have hn0_lt6_or : (∃ a : ℕ, 2 ≤ a ∧ a < 6 ∧ (a : ℝ) ≤ n0 ∧ n0 ≤ (a : ℝ) + 1) := by
        by_cases h6 : n0 = 6
        · exact ⟨5, by norm_num, by norm_num, by norm_num [h6], by norm_num [h6]⟩
        · have hn0_lt6 : n0 < 6 := lt_of_le_of_ne hn0_hi h6
          exact ⟨Nat.floor n0, Nat.le_floor (by norm_num; exact hn0_lo),
            (Nat.floor_lt (by linarith)).mpr (by norm_num; exact hn0_lt6),
            Nat.floor_le (by linarith), (Nat.lt_floor_add_one n0).le⟩
      rcases hn0_lt6_or with ⟨a, ha_ge2, ha_lt6, ha_le, ha_gt⟩
      refine ⟨⟨(a : ℝ), (a : ℝ) + 1, 2, 2 + (if a < 3 then 0 else 1)⟩, ?_, ?_, fun hb0 => by linarith⟩
      · refine ⟨2, a, by norm_num, by norm_num, by simp; exact ha_ge2, by simpa using ha_lt6, ?_⟩
        norm_num
      · rw [hn1_eq2]
        refine ⟨ha_le, ha_gt, le_rfl, ?_⟩
        split_ifs <;> norm_num
    · have hn1_gt2 : 2 < n1 := lt_of_le_of_ne hn1_lt2 (Ne.symm hn1_eq2)
      have hceil_ge3 : 3 ≤ Nat.ceil n1 := Nat.lt_ceil.mpr (by norm_num; exact hn1_gt2)
      have hceil_le6 : Nat.ceil n1 ≤ 6 := Nat.ceil_le.mpr (by norm_num; exact hn1_le6)
      set m := Nat.ceil n1 - 1
      have hm_ge2 : 2 ≤ m := by omega
      have hm_ge1 : 1 ≤ m := by omega
      have hm_le5 : m ≤ 5 := by omega
      have hm1_eq : m + 1 = Nat.ceil n1 := by omega
      have hceil_lt : (Nat.ceil n1 : ℝ) < n1 + 1 := Nat.ceil_lt_add_one (by linarith)
      have hn1_le_ceil : n1 ≤ (Nat.ceil n1 : ℝ) := Nat.le_ceil n1
      have hm_le_n1 : (m : ℝ) ≤ n1 := by
        have : (m : ℝ) + 1 = (Nat.ceil n1 : ℝ) := by exact_mod_cast hm1_eq
        linarith
      have hn1_le_m1 : n1 ≤ (m : ℝ) + 1 := by
        have : (m : ℝ) + 1 = (Nat.ceil n1 : ℝ) := by exact_mod_cast hm1_eq
        linarith
      by_cases h65 : n0 = 6 ∧ 5 < n1
      · have hceil_eq6 : Nat.ceil n1 = 6 := by
          have hge6 : 6 ≤ Nat.ceil n1 := Nat.lt_ceil.mpr (by norm_num; exact h65.2)
          omega
        have hm_eq5 : m = 5 := by omega
        refine ⟨⟨6, 7, 5, 6⟩, ?_, ?_, fun hb0 => by linarith⟩
        · refine ⟨5, 6, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
          norm_num
        · refine ⟨by norm_num [h65.1], by norm_num [h65.1], ?_, ?_⟩
          · rw [hm_eq5] at hm_le_n1; exact_mod_cast hm_le_n1
          · rw [hm_eq5] at hn1_le_m1; norm_num at hn1_le_m1; exact hn1_le_m1
      · have hm_lt5 : m < 5 := by
          by_cases h6 : n0 = 6
          · have hn1_le5 : n1 ≤ 5 := by
              by_contra hgt
              push_neg at hgt
              exact h65 ⟨h6, hgt⟩
            have : Nat.ceil n1 ≤ 5 := Nat.ceil_le.mpr (by norm_num; exact hn1_le5)
            omega
          · have hn0_lt6 : n0 < 6 := lt_of_le_of_ne hn0_hi h6
            have : (Nat.ceil n1 : ℝ) < 6 := lt_of_le_of_lt hceil hn0_lt6
            have : Nat.ceil n1 < 6 := by exact_mod_cast this
            omega
        have ha_props : ∃ a : ℕ, Nat.ceil n1 ≤ a ∧ a < 6 ∧ (a : ℝ) ≤ n0 ∧ n0 ≤ (a : ℝ) + 1 := by
          by_cases h6 : n0 = 6
          · have hceil_le5 : Nat.ceil n1 ≤ 5 := by omega
            exact ⟨5, hceil_le5, by norm_num, by norm_num [h6], by norm_num [h6]⟩
          · have hn0_lt6 : n0 < 6 := lt_of_le_of_ne hn0_hi h6
            exact ⟨Nat.floor n0, Nat.le_floor hceil,
              (Nat.floor_lt (by linarith)).mpr (by norm_num; exact hn0_lt6),
              Nat.floor_le (by linarith), (Nat.lt_floor_add_one n0).le⟩
        rcases ha_props with ⟨a, ha_ge_ceil, ha_lt6, ha_le, ha_gt⟩
        have ha_ge3 : 3 ≤ a := le_trans hceil_ge3 ha_ge_ceil
        have ha_lo : (if m = 2 then 2 else max 2 (m + 1)) ≤ a := by
          split_ifs <;> omega
        have ha_hi : a < (if m < 5 then 6 else 7) := by
          simp [hm_lt5, ha_lt6]
        have hnot_deg : ¬ (m = 2 ∧ a < 3) := by omega
        refine ⟨⟨(a : ℝ), (a : ℝ) + 1, (m : ℝ), (m : ℝ) + 1⟩, ?_, ?_, ?_⟩
        · refine ⟨m, a, hm_ge1, hm_le5, ha_lo, ha_hi, ?_⟩
          simp [hnot_deg]
        · exact ⟨ha_le, ha_gt, hm_le_n1, hn1_le_m1⟩
        · intro hb0
          exfalso
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
          linarith

private lemma rect_eq_convexHull {a₀ a₁ b₀ b₁ : ℝ} (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁) :
    Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁ =
      convexHull ℝ ({a₀, a₁} ×ˢ {b₀, b₁} : Set (ℝ × ℝ)) := by
  rw [convexHull_prod, convexHull_pair, convexHull_pair, segment_eq_Icc ha, segment_eq_Icc hb]

private lemma affine_ratio_corner_bounds
    (c₀ c₁ c₂ d₀ d₁ d₂ : ℝ) (a₀ a₁ b₀ b₁ : ℝ) (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    (hD_pos : ∀ x ∈ Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁, 0 < d₀ * x.1 + d₁ * x.2 + d₂) :
    let N : ℝ × ℝ → ℝ := fun x => c₀ * x.1 + c₁ * x.2 + c₂
    let D : ℝ × ℝ → ℝ := fun x => d₀ * x.1 + d₁ * x.2 + d₂
    let cornersFin : Finset (ℝ × ℝ) := ({a₀, a₁} : Finset ℝ) ×ˢ ({b₀, b₁} : Finset ℝ)
    have hne : cornersFin.Nonempty := ⟨(a₀, b₀), by simp [cornersFin]⟩
    ∀ x ∈ Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁,
      cornersFin.inf' hne (fun v => N v / D v) ≤ N x / D x ∧
      N x / D x ≤ cornersFin.sup' hne (fun v => N v / D v) := by
  intro N D cornersFin hne x hx
  set m := cornersFin.inf' hne (fun v => N v / D v)
  set M := cornersFin.sup' hne (fun v => N v / D v)
  have hDx := hD_pos x hx
  have hx_hull : x ∈ convexHull ℝ (cornersFin : Set (ℝ × ℝ)) := by
    simpa [cornersFin, Finset.coe_product, Finset.coe_insert, Finset.coe_singleton,
      rect_eq_convexHull ha hb] using hx
  have hlin_m : IsLinearMap ℝ (fun y : ℝ × ℝ => (c₀ - m * d₀) * y.1 + (c₁ - m * d₁) * y.2) :=
    ⟨fun u v => by simp only [Prod.fst_add, Prod.snd_add]; ring,
     fun r u => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩
  have hlin_M : IsLinearMap ℝ (fun y : ℝ × ℝ => (c₀ - M * d₀) * y.1 + (c₁ - M * d₁) * y.2) :=
    ⟨fun u v => by simp only [Prod.fst_add, Prod.snd_add]; ring,
     fun r u => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩
  have hcorners_rect : ∀ v ∈ (cornersFin : Set (ℝ × ℝ)), v ∈ Set.Icc a₀ a₁ ×ˢ Set.Icc b₀ b₁ := by
    intro v hv
    simp only [cornersFin, Finset.mem_coe, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton] at hv
    rcases hv with ⟨hva, hvb⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rcases hva with rfl | rfl <;> linarith
    · rcases hva with rfl | rfl <;> linarith
    · rcases hvb with rfl | rfl <;> linarith
    · rcases hvb with rfl | rfl <;> linarith
  have hsub_ge : (cornersFin : Set (ℝ × ℝ)) ⊆
      {y : ℝ × ℝ | m * d₂ - c₂ ≤ (c₀ - m * d₀) * y.1 + (c₁ - m * d₁) * y.2} := by
    intro v hv
    have hDv := hD_pos v (hcorners_rect v hv)
    have hm_le : m ≤ N v / D v := Finset.inf'_le (fun w => N w / D w) (by simpa using hv)
    have hm_mul : m * D v ≤ N v := (le_div_iff₀ hDv).1 hm_le
    simp only [Set.mem_setOf_eq]
    linarith [show N v = c₀ * v.1 + c₁ * v.2 + c₂ from rfl,
              show D v = d₀ * v.1 + d₁ * v.2 + d₂ from rfl]
  have hsub_le : (cornersFin : Set (ℝ × ℝ)) ⊆
      {y : ℝ × ℝ | (c₀ - M * d₀) * y.1 + (c₁ - M * d₁) * y.2 ≤ M * d₂ - c₂} := by
    intro v hv
    have hDv := hD_pos v (hcorners_rect v hv)
    have hM_ge : N v / D v ≤ M := Finset.le_sup' (fun w => N w / D w) (by simpa using hv)
    have hM_mul : N v ≤ M * D v := (div_le_iff₀ hDv).1 hM_ge
    simp only [Set.mem_setOf_eq]
    linarith [show N v = c₀ * v.1 + c₁ * v.2 + c₂ from rfl,
              show D v = d₀ * v.1 + d₁ * v.2 + d₂ from rfl]
  have hx_ge := convexHull_min hsub_ge (convex_halfSpace_ge hlin_m (m * d₂ - c₂)) hx_hull
  have hx_le := convexHull_min hsub_le (convex_halfSpace_le hlin_M (M * d₂ - c₂)) hx_hull
  simp only [Set.mem_setOf_eq] at hx_ge hx_le
  constructor
  · rw [le_div_iff₀ hDx]
    linarith [show N x = c₀ * x.1 + c₁ * x.2 + c₂ from rfl,
              show D x = d₀ * x.1 + d₁ * x.2 + d₂ from rfl]
  · rw [div_le_iff₀ hDx]
    linarith [show N x = c₀ * x.1 + c₁ * x.2 + c₂ from rfl,
              show D x = d₀ * x.1 + d₁ * x.2 + d₂ from rfl]

private lemma mem_cornersFin_iff (c : Cell) (q : ℝ × ℝ) :
    q ∈ (({c.a0, c.a1} : Finset ℝ) ×ˢ ({c.b0, c.b1} : Finset ℝ)) ↔ q ∈ corners c := by
  simp only [corners, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
    List.mem_cons, List.not_mem_nil, or_false]
  rcases q with ⟨x, y⟩
  simp only [Prod.mk.injEq]
  tauto

end Helpers

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_a4_count_plane_cover : S_clm_a4_count_plane_cover := by
  unfold S_clm_a4_count_plane_cover
  open ClmA4CountPlaneCover in
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: bank count bounds
    intro n0 n1 hn1 hn10 hden hH
    dsimp only [denom, H_of, H_min, bankFamily] at hden hH
    have hmul : (9 / 100 : ℝ) * ((1 + 23 / 100) * (23 / 100) * n0 + (1 - 23 / 100) * n1) ≤
        1 + 23 / 100 - 28 / 100 := (le_div_iff₀ hden).mp hH
    constructor <;> linarith
  · -- Part 2: bank recursive cover
    intro kept omitted hstart homit ι _inst d H hd0 hd1 hdM hH_pos hwbar
    dsimp only
    intro hH_min hn0_lo
    have hprops := profile_counts_props
      (fam := bankFamily)
      (by dsimp only [bankFamily]; norm_num) (by dsimp only [bankFamily]; norm_num)
      (by dsimp only [bankFamily]; norm_num) (by dsimp only [bankFamily]; norm_num)
      (by dsimp only [bankFamily]; norm_num)
      d H hd0 hd1 hdM hH_pos hwbar
    rcases hprops with ⟨hden_pos, hH_eq, _hU_eq, _hV_eq, hn1_ge1, hceil_le, hn1_le_n0, hlt2_props⟩
    set n0 := (1 - excess d (bankFamily.g * H)) / (bankFamily.g * H)
    set n1 := (excess d (bankFamily.g * H) - excess d H) / ((1 - bankFamily.g) * H)
    have hbounds : n0 < 40 ∧ n1 < 11 := by
      have hden_pos' : 0 < denom bankFamily n0 n1 := hden_pos
      have hH_ge : H_min ≤ H_of bankFamily n0 n1 := by rw [hH_eq]; exact hH_min
      dsimp only [denom, H_of, H_min, bankFamily] at hden_pos' hH_ge
      have hmul : (9 / 100 : ℝ) * ((1 + 23 / 100) * (23 / 100) * n0 + (1 - 23 / 100) * n1) ≤
          1 + 23 / 100 - 28 / 100 := (le_div_iff₀ hden_pos').mp hH_ge
      constructor <;> linarith
    obtain ⟨c₀, hc₀_start, hc₀_in, hc₀_lt2⟩ :=
      bank_start_cell_covers hn0_lo hbounds.1 hn1_ge1 hbounds.2 hceil_le
    exact cellCover_extract homit d H n0 n1
      (by rw [hH_eq]; exact hH_min)
      (fun h => (hlt2_props h).1)
      (fun h => (hlt2_props h).2)
      (hstart c₀ hc₀_start) hc₀_in hc₀_lt2
  · -- Part 3: small recursive cover
    intro kept omitted hstart homit ι _inst d H hd0 hd1 hdM hH_pos hwbar
    dsimp only
    intro hH_min hn0_hi
    have hprops := profile_counts_props
      (fam := smallFamily)
      (by dsimp only [smallFamily]; norm_num) (by dsimp only [smallFamily]; norm_num)
      (by dsimp only [smallFamily]; norm_num) (by dsimp only [smallFamily]; norm_num)
      (by dsimp only [smallFamily]; norm_num)
      d H hd0 hd1 hdM hH_pos hwbar
    rcases hprops with ⟨_hden_pos, hH_eq, _hU_eq, _hV_eq, hn1_ge1, hceil_le, _hn1_le_n0, hlt2_props⟩
    set n0 := (1 - excess d (smallFamily.g * H)) / (smallFamily.g * H)
    set n1 := (excess d (smallFamily.g * H) - excess d H) / ((1 - smallFamily.g) * H)
    have hn0_lo : 2 ≤ n0 := small_n0_ge_two d H hd0 hd1 hdM hH_pos hwbar
    obtain ⟨c₀, hc₀_start, hc₀_in, hc₀_lt2⟩ :=
      small_start_cell_covers hn0_lo hn0_hi hn1_ge1 hceil_le
    exact cellCover_extract homit d H n0 n1
      (by rw [hH_eq]; exact hH_min)
      (fun h => (hlt2_props h).1)
      (fun h => (hlt2_props h).2)
      (hstart c₀ hc₀_start) hc₀_in hc₀_lt2
  · -- Part 4: outward-rounded corner bounds
    intro fam _hfam c ha hb hden_corners H_lo H_hi HV_lo HV_hi hH_corners hHV_corners
    let cornersFin : Finset (ℝ × ℝ) := ({c.a0, c.a1} : Finset ℝ) ×ˢ ({c.b0, c.b1} : Finset ℝ)
    have hne : cornersFin.Nonempty := ⟨(c.a0, c.b0), by simp [cornersFin]⟩
    have hD_pos : ∀ x ∈ Set.Icc c.a0 c.a1 ×ˢ Set.Icc c.b0 c.b1,
        0 < (1 + fam.nu) * fam.g * x.1 + (1 - fam.g) * x.2 + 0 := by
      intro x hx
      have hlin : IsLinearMap ℝ (fun y : ℝ × ℝ => (1 + fam.nu) * fam.g * y.1 + (1 - fam.g) * y.2) :=
        ⟨fun u v => by simp only [Prod.fst_add, Prod.snd_add]; ring,
         fun r u => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩
      have hsub : (cornersFin : Set (ℝ × ℝ)) ⊆
          {y : ℝ × ℝ | 0 < (1 + fam.nu) * fam.g * y.1 + (1 - fam.g) * y.2} := by
        intro q hq
        have hqc : q ∈ corners c := (mem_cornersFin_iff c q).mp (Finset.mem_coe.mp hq)
        exact hden_corners q hqc
      have hx_hull : x ∈ convexHull ℝ (cornersFin : Set (ℝ × ℝ)) := by
        simpa [cornersFin, Finset.coe_product, Finset.coe_insert, Finset.coe_singleton,
          rect_eq_convexHull ha hb] using hx
      have hx_gt := convexHull_min hsub (convex_halfSpace_gt hlin 0) hx_hull
      simpa using hx_gt
    have hin_iff : ∀ p : ℝ × ℝ, inCell c p ↔ p ∈ Set.Icc c.a0 c.a1 ×ˢ Set.Icc c.b0 c.b1 := by
      intro p
      simp only [inCell, Set.mem_prod, Set.mem_Icc]
      tauto
    have hmain : ∀ p : ℝ × ℝ, inCell c p →
        0 < denom fam p.1 p.2 ∧
        (∃ q₁ ∈ corners c, H_lo q₁ ≤ H_of fam p.1 p.2) ∧
        (∃ q₂ ∈ corners c, H_of fam p.1 p.2 ≤ H_hi q₂) ∧
        (∃ q₃ ∈ corners c, HV_lo q₃ ≤ H_of fam p.1 p.2 + V_of fam p.1 p.2) ∧
        (∃ q₄ ∈ corners c, H_of fam p.1 p.2 + V_of fam p.1 p.2 ≤ HV_hi q₄) := by
      intro p hp
      have hp_rect : p ∈ Set.Icc c.a0 c.a1 ×ˢ Set.Icc c.b0 c.b1 := (hin_iff p).mp hp
      have hp_den : 0 < denom fam p.1 p.2 := by
        simpa [denom] using hD_pos p hp_rect
      have hH_bnd := affine_ratio_corner_bounds 0 0 (1 + fam.nu - fam.wbar)
        ((1 + fam.nu) * fam.g) (1 - fam.g) 0 c.a0 c.a1 c.b0 c.b1 ha hb hD_pos p hp_rect
      have hH_eq_fn : ∀ y : ℝ × ℝ,
          (0 * y.1 + 0 * y.2 + (1 + fam.nu - fam.wbar)) /
            ((1 + fam.nu) * fam.g * y.1 + (1 - fam.g) * y.2 + 0) = H_of fam y.1 y.2 := by
        intro y; simp [H_of, denom]
      simp_rw [hH_eq_fn] at hH_bnd
      obtain ⟨q₁, hq₁_mem, hq₁_eq⟩ :=
        Finset.exists_mem_eq_inf' hne (fun v => H_of fam v.1 v.2)
      obtain ⟨q₂, hq₂_mem, hq₂_eq⟩ :=
        Finset.exists_mem_eq_sup' hne (fun v => H_of fam v.1 v.2)
      have hq₁c : q₁ ∈ corners c := (mem_cornersFin_iff c q₁).mp hq₁_mem
      have hq₂c : q₂ ∈ corners c := (mem_cornersFin_iff c q₂).mp hq₂_mem
      let c0 := (fam.wbar - fam.nu) * ((1 + fam.nu) * fam.g) + (1 + fam.nu - fam.wbar) * (fam.nu * fam.g)
      let c1 := (fam.wbar - fam.nu) * (1 - fam.g)
      let c2 := 1 + fam.nu - fam.wbar
      have hHV_bnd := affine_ratio_corner_bounds c0 c1 c2
        ((1 + fam.nu) * fam.g) (1 - fam.g) 0 c.a0 c.a1 c.b0 c.b1 ha hb hD_pos p hp_rect
      have hHV_eq_at : ∀ y : ℝ × ℝ, 0 < denom fam y.1 y.2 →
          (c0 * y.1 + c1 * y.2 + c2) / ((1 + fam.nu) * fam.g * y.1 + (1 - fam.g) * y.2 + 0) =
            H_of fam y.1 y.2 + V_of fam y.1 y.2 := by
        intro y hy
        have hy' : denom fam y.1 y.2 ≠ 0 := hy.ne'
        unfold denom at hy'
        unfold V_of U_of H_of denom
        dsimp only [c0, c1, c2]
        rw [add_zero]
        field_simp [hy']
        ring
      let F_HV : ℝ × ℝ → ℝ := fun v =>
        (c0 * v.1 + c1 * v.2 + c2) / ((1 + fam.nu) * fam.g * v.1 + (1 - fam.g) * v.2 + 0)
      obtain ⟨q₃, hq₃_mem, hq₃_eq⟩ := Finset.exists_mem_eq_inf' hne F_HV
      obtain ⟨q₄, hq₄_mem, hq₄_eq⟩ := Finset.exists_mem_eq_sup' hne F_HV
      have hq₃c : q₃ ∈ corners c := (mem_cornersFin_iff c q₃).mp hq₃_mem
      have hq₄c : q₄ ∈ corners c := (mem_cornersFin_iff c q₄).mp hq₄_mem
      have hq₃_val : F_HV q₃ = H_of fam q₃.1 q₃.2 + V_of fam q₃.1 q₃.2 :=
        hHV_eq_at q₃ (hden_corners q₃ hq₃c)
      have hq₄_val : F_HV q₄ = H_of fam q₄.1 q₄.2 + V_of fam q₄.1 q₄.2 :=
        hHV_eq_at q₄ (hden_corners q₄ hq₄c)
      have hp_val : F_HV p = H_of fam p.1 p.2 + V_of fam p.1 p.2 :=
        hHV_eq_at p hp_den
      have hHV_lo_p : HV_lo q₃ ≤ H_of fam p.1 p.2 + V_of fam p.1 p.2 := by
        have h1 : cornersFin.inf' hne F_HV ≤ F_HV p := hHV_bnd.1
        linarith [(hHV_corners q₃ hq₃c).1]
      have hHV_hi_p : H_of fam p.1 p.2 + V_of fam p.1 p.2 ≤ HV_hi q₄ := by
        have h1 : F_HV p ≤ cornersFin.sup' hne F_HV := hHV_bnd.2
        linarith [(hHV_corners q₄ hq₄c).2]
      refine ⟨hp_den,
        ⟨q₁, hq₁c, le_trans (hH_corners q₁ hq₁c).1 (by linarith)⟩,
        ⟨q₂, hq₂c, le_trans (by linarith) (hH_corners q₂ hq₂c).2⟩,
        ⟨q₃, hq₃c, hHV_lo_p⟩,
        ⟨q₄, hq₄c, hHV_hi_p⟩⟩
    refine ⟨hmain, ?_, ?_⟩
    · intro hH_lt
      have hall : ∀ p : ℝ × ℝ, inCell c p → H_of fam p.1 p.2 < H_min := by
        intro p hp
        obtain ⟨q₂, hq₂c, hq₂_le⟩ := (hmain p hp).2.2.1
        exact lt_of_le_of_lt hq₂_le (hH_lt q₂ hq₂c)
      exact ⟨hall, Or.inl hall⟩
    · intro hHV_gt
      have hall : ∀ p : ℝ × ℝ, inCell c p → M_bound < H_of fam p.1 p.2 + V_of fam p.1 p.2 := by
        intro p hp
        obtain ⟨q₃, hq₃c, hq₃_le⟩ := (hmain p hp).2.2.2.1
        exact lt_of_lt_of_le (hHV_gt q₃ hq₃c) hq₃_le
      exact ⟨hall, fun hb0 => Or.inr ⟨hb0, hall⟩⟩

end UL
