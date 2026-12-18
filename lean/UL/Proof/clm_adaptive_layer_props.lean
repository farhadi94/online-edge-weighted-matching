import UL.Stmt.clm_adaptive_layer_props
import UL.Stmt.clm_excess_ac_props
set_option autoImplicit false

namespace UL

section Helpers

open Finset

private lemma totalExcess_zero {ι : Type*} [Fintype ι] {d : ι → ℝ}
    (hd : d ∈ stdSimplex ℝ ι) : totalExcess d 0 = 1 := by
  have h1 : ∀ j : ι, max (d j - 0) 0 = d j := fun j => by
    simp [max_eq_left (hd.1 j)]
  simp only [totalExcess, h1]
  exact hd.2

private lemma totalExcess_antitone {ι : Type*} [Fintype ι] (d : ι → ℝ) :
    Antitone (totalExcess d) := by
  intro c₁ c₂ hc
  apply Finset.sum_le_sum
  intro j _
  exact max_le_max (sub_le_sub_left hc (d j)) le_rfl

private lemma totalExcess_continuous_c {ι : Type*} [Fintype ι] (d : ι → ℝ) :
    Continuous (totalExcess d) := by
  unfold totalExcess
  continuity

private lemma totalExcess_continuous_d {ι : Type*} [Fintype ι] (c : ℝ) :
    Continuous (fun d : ι → ℝ => totalExcess d c) := by
  unfold totalExcess
  continuity

private lemma totalExcess_eq_zero_of_le {ι : Type*} [Fintype ι] {d : ι → ℝ} {c : ℝ}
    (hc : ∀ j, d j ≤ c) : totalExcess d c = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  exact max_eq_right (sub_nonpos.mpr (hc j))

private lemma totalExcess_nonneg {ι : Type*} [Fintype ι] (d : ι → ℝ) (c : ℝ) :
    0 ≤ totalExcess d c :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

private lemma exists_gt_of_totalExcess_pos {ι : Type*} [Fintype ι] {d : ι → ℝ} {c : ℝ}
    (hpos : 0 < totalExcess d c) : ∃ j₀ : ι, c < d j₀ := by
  have hlt : ∑ _j : ι, (0 : ℝ) < ∑ j : ι, max (d j - c) 0 := by
    simpa [totalExcess] using hpos
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_lt_of_sum_lt hlt
  refine ⟨j₀, ?_⟩
  have : 0 < d j₀ - c := by simpa [lt_max_iff] using hj₀
  linarith

private lemma layer_f_strict_lt {ι : Type*} [Fintype ι] {d : ι → ℝ} {g ν H₁ H₂ : ℝ}
    (hg : 0 < g) (hν : 0 ≤ ν) (hH : H₁ < H₂) (hpos : 0 < totalExcess d H₁) :
    totalExcess d H₂ + ν * totalExcess d (g * H₂) <
      totalExcess d H₁ + ν * totalExcess d (g * H₁) := by
  obtain ⟨j₀, hdj₀⟩ := exists_gt_of_totalExcess_pos hpos
  have hA : totalExcess d H₂ < totalExcess d H₁ := by
    apply Finset.sum_lt_sum
    · intro j _
      exact max_le_max (sub_le_sub_left hH.le (d j)) le_rfl
    · refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
      rw [max_eq_left (sub_nonneg.mpr hdj₀.le)]
      rw [max_lt_iff]
      exact ⟨by linarith, by linarith⟩
  have hAg : totalExcess d (g * H₂) ≤ totalExcess d (g * H₁) :=
    totalExcess_antitone d (mul_le_mul_of_nonneg_left hH.le hg.le)
  nlinarith

private lemma adaptive_root_exists_unique {ι : Type*} [Fintype ι] {d : ι → ℝ}
    (hd : d ∈ stdSimplex ℝ ι) {M : ℝ} (hM_le : ∀ j, d j ≤ M) (hM_pos : 0 < M)
    {tr : LayerTriple} (htr : tr.Valid) :
    ∃! H : ℝ, IsLayerThreshold tr d H := by
  rcases htr with ⟨hg0, _, hν0, hw1, hw2⟩
  let f : ℝ → ℝ := fun H => totalExcess d H + tr.ν * totalExcess d (tr.g * H)
  have hf_cont : Continuous f :=
    (totalExcess_continuous_c d).add
      (continuous_const.mul ((totalExcess_continuous_c d).comp (continuous_const.mul continuous_id)))
  have hf0 : f 0 = 1 + tr.ν := by
    simp [f, totalExcess_zero hd]
  have hfM : f M ≤ tr.ν := by
    have hAM : totalExcess d M = 0 := totalExcess_eq_zero_of_le hM_le
    have hgM0 : 0 ≤ tr.g * M := mul_nonneg hg0.le hM_pos.le
    have hAgM : totalExcess d (tr.g * M) ≤ 1 := by
      calc totalExcess d (tr.g * M) ≤ totalExcess d 0 := totalExcess_antitone d hgM0
        _ = 1 := totalExcess_zero hd
    simp only [f, hAM, zero_add]
    nlinarith
  have h_mem : tr.wbar ∈ Set.Icc (f M) (f 0) := ⟨by linarith, by linarith⟩
  rcases intermediate_value_Icc' hM_pos.le hf_cont.continuousOn h_mem with ⟨H, hH_Icc, hH_eq⟩
  have hH_pos : 0 < H := by
    refine lt_of_le_of_ne hH_Icc.1 ?_
    intro h0
    subst h0
    linarith [hf0, hH_eq]
  have root_AH_pos : ∀ r, 0 < r → f r = tr.wbar → 0 < totalExcess d r := by
    intro r hr_pos hr_eq
    by_contra h_nonpos
    have hAr0 : totalExcess d r = 0 := le_antisymm (not_lt.mp h_nonpos) (totalExcess_nonneg d r)
    have hAgr : totalExcess d (tr.g * r) ≤ 1 := by
      calc totalExcess d (tr.g * r) ≤ totalExcess d 0 := totalExcess_antitone d (mul_nonneg hg0.le hr_pos.le)
        _ = 1 := totalExcess_zero hd
    have : f r ≤ tr.ν := by
      simp only [f, hAr0, zero_add]
      nlinarith
    linarith
  refine ⟨H, ⟨hH_pos, hH_eq⟩, ?_⟩
  intro H' ⟨hH'_pos, hH'_eq⟩
  rcases lt_trichotomy H' H with hlt | heq | hgt
  · have hA' : 0 < totalExcess d H' := root_AH_pos H' hH'_pos hH'_eq
    have := layer_f_strict_lt hg0 hν0 hlt hA'
    linarith
  · exact heq
  · have hA : 0 < totalExcess d H := root_AH_pos H hH_pos hH_eq
    have := layer_f_strict_lt hg0 hν0 hgt hA
    linarith

private lemma adaptive_root_bounds {ι : Type*} [Fintype ι] {d : ι → ℝ}
    (hd : d ∈ stdSimplex ℝ ι) {M : ℝ} (hM_le : ∀ j, d j ≤ M)
    {tr : LayerTriple} (htr : tr.Valid) {H : ℝ} (hH : IsLayerThreshold tr d H) :
    0 < totalExcess d H ∧ H < M := by
  have hg0 : 0 < tr.g := htr.1
  have hν0 : 0 ≤ tr.ν := htr.2.2.1
  have hw1 : tr.ν < tr.wbar := htr.2.2.2.1
  rcases hH with ⟨hH_pos, hH_eq⟩
  have hAH_pos : 0 < totalExcess d H := by
    by_contra h_nonpos
    have hAr0 : totalExcess d H = 0 := le_antisymm (not_lt.mp h_nonpos) (totalExcess_nonneg d H)
    have hAgr : totalExcess d (tr.g * H) ≤ 1 := by
      calc totalExcess d (tr.g * H) ≤ totalExcess d 0 := totalExcess_antitone d (mul_nonneg hg0.le hH_pos.le)
        _ = 1 := totalExcess_zero hd
    nlinarith
  obtain ⟨j₀, hdj₀⟩ := exists_gt_of_totalExcess_pos hAH_pos
  exact ⟨hAH_pos, lt_of_lt_of_le hdj₀ (hM_le j₀)⟩

private lemma adaptive_root_continuous {ι : Type*} [Fintype ι] {M : ℝ}
    {tr : LayerTriple} (htr : tr.Valid)
    (H : {d : ι → ℝ // d ∈ stdSimplex ℝ ι ∧ ∀ j, d j ≤ M} → ℝ)
    (hH_sol : ∀ x, IsLayerThreshold tr x.1 (H x)) :
    Continuous H := by
  have hg0 : 0 < tr.g := htr.1
  have hν0 : 0 ≤ tr.ν := htr.2.2.1
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hH_pos_x : 0 < H x := (hH_sol x).1
  let ε' := min ε (H x / 2)
  have hε' : 0 < ε' := lt_min hε (half_pos hH_pos_x)
  let H_minus := H x - ε'
  let H_plus := H x + ε'
  have hHm_pos : 0 < H_minus := by
    have : ε' ≤ H x / 2 := min_le_right _ _
    linarith
  have hHm_lt : H_minus < H x := by linarith
  have hHp_gt : H x < H_plus := by linarith
  have hAH_pos : 0 < totalExcess x.1 (H x) :=
    (adaptive_root_bounds x.2.1 x.2.2 htr (hH_sol x)).1
  have hAm_pos : 0 < totalExcess x.1 H_minus :=
    lt_of_lt_of_le hAH_pos (totalExcess_antitone x.1 hHm_lt.le)
  have hf_Hm : tr.wbar < totalExcess x.1 H_minus + tr.ν * totalExcess x.1 (tr.g * H_minus) := by
    have := layer_f_strict_lt hg0 hν0 hHm_lt hAm_pos
    linarith [(hH_sol x).2]
  have hf_Hp : totalExcess x.1 H_plus + tr.ν * totalExcess x.1 (tr.g * H_plus) < tr.wbar := by
    have := layer_f_strict_lt hg0 hν0 hHp_gt hAH_pos
    linarith [(hH_sol x).2]
  let evalF : ℝ → {d : ι → ℝ // d ∈ stdSimplex ℝ ι ∧ ∀ j, d j ≤ M} → ℝ :=
    fun c y => totalExcess y.1 c + tr.ν * totalExcess y.1 (tr.g * c)
  have hevalF_cont : ∀ c, Continuous (evalF c) := fun c =>
    ((totalExcess_continuous_d c).comp continuous_subtype_val).add
      (continuous_const.mul ((totalExcess_continuous_d (tr.g * c)).comp continuous_subtype_val))
  have hev_m : ∀ᶠ y in nhds x, tr.wbar < evalF H_minus y :=
    (continuousAt_const : ContinuousAt (fun _ => tr.wbar) x).eventually_lt
      (hevalF_cont H_minus).continuousAt hf_Hm
  have hev_p : ∀ᶠ y in nhds x, evalF H_plus y < tr.wbar :=
    (hevalF_cont H_plus).continuousAt.eventually_lt continuousAt_const hf_Hp
  have hev_bounds : ∀ᶠ y in nhds x, dist (H y) (H x) < ε := by
    filter_upwards [hev_m, hev_p] with y hym hyp
    have hanti_y : Antitone (fun r => totalExcess y.1 r + tr.ν * totalExcess y.1 (tr.g * r)) := by
      intro r₁ r₂ hr
      have h1 := totalExcess_antitone y.1 hr
      have h2 := totalExcess_antitone y.1 (mul_le_mul_of_nonneg_left hr hg0.le)
      nlinarith
    have hy_gt : H_minus < H y := by
      by_contra hle
      have := hanti_y (not_lt.mp hle)
      dsimp [evalF] at hym
      linarith [(hH_sol y).2]
    have hy_lt : H y < H_plus := by
      by_contra hle
      have := hanti_y (not_lt.mp hle)
      dsimp [evalF] at hyp
      linarith [(hH_sol y).2]
    rw [Real.dist_eq, abs_lt]
    have hε'_le : ε' ≤ ε := min_le_left _ _
    constructor <;> linarith
  exact Metric.eventually_nhds_iff.mp hev_bounds

private lemma adaptive_counts_and_eq20 {ι : Type*} [Fintype ι] {d : ι → ℝ}
    (hd : d ∈ stdSimplex ℝ ι) {M : ℝ} (hM_le : ∀ j, d j ≤ M)
    {tr : LayerTriple} (htr : tr.Valid) (hgM : tr.g * M < 1 - M)
    {H : ℝ} (hH : IsLayerThreshold tr d H) :
    let h := tr.g * H
    let U := totalExcess d h
    let V := totalExcess d H
    let n0 := (1 - U) / (tr.g * H)
    let n1 := (U - V) / ((1 - tr.g) * H)
    n0 = (∑ j : ι, layerDelta0 h (d j)) ∧
    n1 = (∑ j : ι, layerDelta1 h H (d j)) ∧
    ((Int.ceil n1 : ℝ) ≤ n0) ∧
    1 ≤ n1 ∧
    2 ≤ n0 ∧
    H = (1 + tr.ν - tr.wbar) / ((1 + tr.ν) * tr.g * n0 + (1 - tr.g) * n1) ∧
    U = 1 - tr.g * H * n0 := by
  intro h U V n0 n1
  have hH_pos : 0 < H := hH.1
  have hH_eq : totalExcess d H + tr.ν * totalExcess d (tr.g * H) = tr.wbar := hH.2
  have hg0 : 0 < tr.g := htr.1
  have hg1 : tr.g < 1 := htr.2.1
  have hν0 : 0 ≤ tr.ν := htr.2.2.1
  have hh_pos : 0 < h := mul_pos hg0 hH_pos
  have hHh_pos : 0 < H - h := by dsimp [h]; nlinarith
  obtain ⟨hAH_pos, hH_lt_M⟩ := adaptive_root_bounds hd hM_le htr hH
  have hV_eq : V = tr.wbar - tr.ν * U := by
    dsimp [V, U, h]
    linarith
  have hn0_sum : n0 = ∑ j : ι, layerDelta0 h (d j) := by
    have hpt : ∀ j : ι, d j - max (d j - h) 0 = h * layerDelta0 h (d j) := by
      intro j
      dsimp [layerDelta0]
      by_cases hj : d j ≤ h
      · have h1 : max (d j - h) 0 = 0 := max_eq_right (sub_nonpos.mpr hj)
        have h2 : min 1 (d j / h) = d j / h := min_eq_right ((div_le_one hh_pos).mpr hj)
        rw [h1, h2]
        field_simp [hh_pos.ne']
        ring
      · push_neg at hj
        have h1 : max (d j - h) 0 = d j - h := max_eq_left (sub_nonneg.mpr hj.le)
        have h2 : min 1 (d j / h) = 1 := min_eq_left ((one_le_div hh_pos).mpr hj.le)
        rw [h1, h2]
        ring
    have h1U : 1 - U = h * ∑ j : ι, layerDelta0 h (d j) := by
      calc 1 - U = (∑ j : ι, d j) - (∑ j : ι, max (d j - h) 0) := by rw [hd.2]; rfl
        _ = ∑ j : ι, (d j - max (d j - h) 0) := (Finset.sum_sub_distrib _ _).symm
        _ = ∑ j : ι, h * layerDelta0 h (d j) := Finset.sum_congr rfl fun j _ => hpt j
        _ = h * ∑ j : ι, layerDelta0 h (d j) := (Finset.mul_sum _ _ _).symm
    dsimp [n0]
    rw [show tr.g * H = h from rfl, h1U]
    field_simp [hh_pos.ne']
  have hn1_sum : n1 = ∑ j : ι, layerDelta1 h H (d j) := by
    have hpt : ∀ j : ι, max (d j - h) 0 - max (d j - H) 0 = (H - h) * layerDelta1 h H (d j) := by
      intro j
      dsimp [layerDelta1]
      by_cases hj1 : d j ≤ h
      · have hj2 : d j ≤ H := le_trans hj1 (by linarith)
        rw [max_eq_right (sub_nonpos.mpr hj1), max_eq_right (sub_nonpos.mpr hj2)]
        simp
      · push_neg at hj1
        rw [max_eq_left (sub_nonneg.mpr hj1.le)]
        by_cases hj2 : d j ≤ H
        · rw [max_eq_right (sub_nonpos.mpr hj2)]
          have hmin : min 1 ((d j - h) / (H - h)) = (d j - h) / (H - h) :=
            min_eq_right ((div_le_one hHh_pos).mpr (by linarith))
          rw [hmin]
          field_simp [hHh_pos.ne']
          ring
        · push_neg at hj2
          rw [max_eq_left (sub_nonneg.mpr hj2.le)]
          have hmin : min 1 ((d j - h) / (H - h)) = 1 :=
            min_eq_left ((one_le_div hHh_pos).mpr (by linarith))
          rw [hmin]
          ring
    have hUV : U - V = (H - h) * ∑ j : ι, layerDelta1 h H (d j) := by
      calc U - V = (∑ j : ι, max (d j - h) 0) - (∑ j : ι, max (d j - H) 0) := rfl
        _ = ∑ j : ι, (max (d j - h) 0 - max (d j - H) 0) := (Finset.sum_sub_distrib _ _).symm
        _ = ∑ j : ι, (H - h) * layerDelta1 h H (d j) := Finset.sum_congr rfl fun j _ => hpt j
        _ = (H - h) * ∑ j : ι, layerDelta1 h H (d j) := (Finset.mul_sum _ _ _).symm
    dsimp [n1]
    rw [show (1 - tr.g) * H = H - h by dsimp [h]; ring, hUV]
    field_simp [hHh_pos.ne']
  have hΔ0_nonneg : ∀ j, 0 ≤ layerDelta0 h (d j) := fun j =>
    le_min zero_le_one (div_nonneg (hd.1 j) hh_pos.le)
  have hΔ1_nonneg : ∀ j, 0 ≤ layerDelta1 h H (d j) := fun j =>
    le_min zero_le_one (div_nonneg (le_max_right _ _) hHh_pos.le)
  have hΔ1_le_one : ∀ j, layerDelta1 h H (d j) ≤ 1 := fun j => min_le_left _ _
  let S : Finset ι := Finset.univ.filter (fun j => h < d j)
  have h_n1_le_S : n1 ≤ (S.card : ℝ) := by
    rw [hn1_sum]
    have hsum : ∑ j : ι, layerDelta1 h H (d j) = ∑ j ∈ S, layerDelta1 h H (d j) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro j _ hjS
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjS
      simp [layerDelta1, max_eq_right (sub_nonpos.mpr hjS)]
    rw [hsum]
    calc ∑ j ∈ S, layerDelta1 h H (d j) ≤ ∑ _j ∈ S, (1 : ℝ) := Finset.sum_le_sum fun j _ => hΔ1_le_one j
      _ = (S.card : ℝ) := by simp
  have h_S_le_n0 : (S.card : ℝ) ≤ n0 := by
    rw [hn0_sum]
    have hS_eq : (S.card : ℝ) = ∑ j ∈ S, layerDelta0 h (d j) := by
      have : ∀ j ∈ S, layerDelta0 h (d j) = 1 := by
        intro j hjS
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hjS
        apply min_eq_left
        rw [one_le_div hh_pos]
        exact hjS.le
      rw [Finset.sum_congr rfl this]
      simp
    rw [hS_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ => hΔ0_nonneg j
  have h_ceil : (Int.ceil n1 : ℝ) ≤ n0 := by
    have h1 : Int.ceil n1 ≤ (S.card : ℤ) := Int.ceil_le.mpr (by simpa using h_n1_le_S)
    have h2 : ((Int.ceil n1 : ℤ) : ℝ) ≤ ((S.card : ℤ) : ℝ) := Int.cast_le.mpr h1
    simpa using le_trans h2 h_S_le_n0
  obtain ⟨j₀, hdj₀⟩ := exists_gt_of_totalExcess_pos hAH_pos
  have hj₀ : j₀ ∈ (Finset.univ : Finset ι) := Finset.mem_univ j₀
  have hΔ1_j₀ : layerDelta1 h H (d j₀) = 1 := by
    apply min_eq_left
    rw [one_le_div hHh_pos, le_max_iff]
    left
    linarith
  have h_n1_ge_1 : 1 ≤ n1 := by
    rw [hn1_sum]
    have := Finset.single_le_sum (fun j _ => hΔ1_nonneg j) hj₀
    linarith [hΔ1_j₀]
  have hΔ0_j₀ : layerDelta0 h (d j₀) = 1 := by
    apply min_eq_left
    rw [one_le_div hh_pos]
    linarith
  have h_n0_ge_2 : 2 ≤ n0 := by
    classical
    rw [hn0_sum]
    have hsplit : ∑ j : ι, layerDelta0 h (d j) =
        ∑ j ∈ Finset.univ.erase j₀, layerDelta0 h (d j) + layerDelta0 h (d j₀) :=
      (Finset.sum_erase_add _ _ hj₀).symm
    by_cases hother : ∃ j₁ ∈ Finset.univ.erase j₀, h ≤ d j₁
    · rcases hother with ⟨j₁, hj₁, hdj₁⟩
      have hΔ0_j₁ : layerDelta0 h (d j₁) = 1 := by
        apply min_eq_left
        rwa [one_le_div hh_pos]
      have := Finset.single_le_sum (fun j _ => hΔ0_nonneg j) hj₁
      linarith
    · push_neg at hother
      have hrem : ∑ j ∈ Finset.univ.erase j₀, layerDelta0 h (d j) = (1 - d j₀) / h := by
        have hcongr : ∀ j ∈ Finset.univ.erase j₀, layerDelta0 h (d j) = d j / h := by
          intro j hj
          apply min_eq_right
          rw [div_le_one hh_pos]
          exact (hother j hj).le
        rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div]
        have hsum_erase : ∑ j ∈ Finset.univ.erase j₀, d j = 1 - d j₀ := by
          have := Finset.sum_erase_add (Finset.univ : Finset ι) d hj₀
          linarith [hd.2]
        rw [hsum_erase]
      have h_gt_1 : 1 < (1 - d j₀) / h := by
        rw [one_lt_div hh_pos]
        have hh_lt : h < tr.g * M := mul_lt_mul_of_pos_left hH_lt_M hg0
        linarith [hM_le j₀]
      linarith
  have hU_eq20 : U = 1 - tr.g * H * n0 := by
    dsimp [n0]
    field_simp [hg0.ne', hH_pos.ne']
    ring
  have hdenom_pos : 0 < (1 + tr.ν) * tr.g * n0 + (1 - tr.g) * n1 := by
    have hn0_pos : 0 < n0 := by linarith [h_n0_ge_2]
    have hn1_pos : 0 < n1 := by linarith [h_n1_ge_1]
    have hg1_pos : 0 < 1 - tr.g := sub_pos.mpr hg1
    positivity
  have hUV_eq : U - V = (1 - tr.g) * H * n1 := by
    dsimp [n1]
    field_simp [(sub_pos.mpr hg1).ne', hH_pos.ne']
  have hH_eq20 : H = (1 + tr.ν - tr.wbar) / ((1 + tr.ν) * tr.g * n0 + (1 - tr.g) * n1) := by
    rw [eq_div_iff hdenom_pos.ne']
    nlinarith [hU_eq20, hV_eq, hUV_eq]
  exact ⟨hn0_sum, hn1_sum, h_ceil, h_n1_ge_1, h_n0_ge_2, hH_eq20, hU_eq20⟩

end Helpers

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_adaptive_layer_props (h_clm_excess_ac_props : S_clm_excess_ac_props) : S_clm_adaptive_layer_props := by
  intro ι _ d hd hdM tr htr hgM
  have hM_pos : (0 : ℝ) < sec7M := by norm_num [sec7M, sec7MQ]
  have h_ex_all : ∀ d' : ι → ℝ, d' ∈ stdSimplex ℝ ι → (∀ j : ι, d' j ≤ sec7M) →
      ∃! H' : ℝ, IsLayerThreshold tr d' H' :=
    fun d' hd' hd'M => adaptive_root_exists_unique hd' hd'M hM_pos htr
  have h_layerH_sol : ∀ d' : ι → ℝ, d' ∈ stdSimplex ℝ ι → (∀ j : ι, d' j ≤ sec7M) →
      IsLayerThreshold tr d' (layerH tr d') := by
    intro d' hd' hd'M
    have hex : ∃ H' : ℝ, IsLayerThreshold tr d' H' := (h_ex_all d' hd' hd'M).exists
    unfold layerH
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  have h_uniq : ∃! H' : ℝ, IsLayerThreshold tr d H' := h_ex_all d hd hdM
  have h_cont : ContinuousOn (layerH tr) {d' : ι → ℝ | d' ∈ stdSimplex ℝ ι ∧ ∀ j : ι, d' j ≤ sec7M} := by
    rw [continuousOn_iff_continuous_restrict]
    exact adaptive_root_continuous htr
      (fun x => layerH tr x.1)
      (fun x => h_layerH_sol x.1 x.2.1 x.2.2)
  have hH_sol : IsLayerThreshold tr d (layerH tr d) := h_layerH_sol d hd hdM
  obtain ⟨hAH_pos, hH_lt_M⟩ := adaptive_root_bounds hd hdM htr hH_sol
  obtain ⟨hn0_sum, hn1_sum, h_ceil, h_n1_ge_1, h_n0_ge_2, hH_eq20, hU_eq20⟩ :=
    adaptive_counts_and_eq20 hd hdM htr hgM hH_sol
  exact ⟨h_uniq, h_cont, hAH_pos, hH_lt_M, hn0_sum, hn1_sum, h_ceil, h_n1_ge_1, h_n0_ge_2, hH_eq20, hU_eq20⟩

end UL
