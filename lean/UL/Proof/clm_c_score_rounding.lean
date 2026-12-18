import UL.Stmt.clm_c_score_rounding
set_option autoImplicit false

namespace UL

namespace Proof_clm_c_score_rounding_Race2

open ClmCScoreRounding

/-! ### Directed rounding primitives at scale `D = 2 ^ 44` -/

private lemma scoreD_pos : (0 : ℝ) < (scoreD : ℝ) := by
  norm_num [scoreD]

private lemma roundDownD_le (x : ℝ) : roundDownD x ≤ x := by
  unfold roundDownD
  rw [div_le_iff₀ scoreD_pos, mul_comm]
  exact Int.floor_le _

private lemma lt_roundDownD_add_unit (x : ℝ) :
    x < roundDownD x + 1 / (scoreD : ℝ) := by
  unfold roundDownD
  rw [← add_div, lt_div_iff₀ scoreD_pos, mul_comm]
  exact Int.lt_floor_add_one _

private lemma roundDownD_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ roundDownD x := by
  unfold roundDownD
  refine div_nonneg ?_ scoreD_pos.le
  exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg scoreD_pos.le hx)

private lemma le_roundUpD (x : ℝ) : x ≤ roundUpD x := by
  unfold roundUpD
  rw [le_div_iff₀ scoreD_pos, mul_comm]
  exact Int.le_ceil _

private lemma roundUpD_le_one {x : ℝ} (hx : x ≤ 1) : roundUpD x ≤ 1 := by
  unfold roundUpD
  rw [div_le_one scoreD_pos]
  have h : ⌈(scoreD : ℝ) * x⌉ ≤ (scoreD : ℤ) := by
    rw [Int.ceil_le, Int.cast_natCast]
    nlinarith [scoreD_pos]
  exact_mod_cast h

private lemma roundUpD_one : roundUpD 1 = 1 :=
  le_antisymm (roundUpD_le_one le_rfl) (le_roundUpD 1)

private lemma outward_round_Icc {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ roundDownD b ∧ roundDownD b ≤ b ∧ b ≤ roundUpD b ∧ roundUpD b ≤ 1 ∧
    0 ≤ 1 - roundUpD b ∧ 1 - roundUpD b ≤ 1 - b ∧
    1 - b ≤ 1 - roundDownD b ∧ 1 - roundDownD b ≤ 1 := by
  have h1 := roundDownD_nonneg hb0
  have h2 := roundDownD_le b
  have h3 := le_roundUpD b
  have h4 := roundUpD_le_one hb1
  exact ⟨h1, h2, h3, h4, by linarith, by linarith, by linarith, by linarith⟩

/-! ### Part 1: Exposure coordinate denominator `1024 * E` -/

private lemma exposureKnot_eq_milli (j : Fin 12) :
    ∃ n : ℤ, exposureKnot j = (n : ℝ) / 1000 := by
  have hq : ∃ n : ℤ, exposureKnotsQ j = (n : ℚ) / 1000 := by
    fin_cases j
    · exact ⟨0, by norm_num [exposureKnotsQ]⟩
    · exact ⟨86, by norm_num [exposureKnotsQ]⟩
    · exact ⟨180, by norm_num [exposureKnotsQ]⟩
    · exact ⟨300, by norm_num [exposureKnotsQ]⟩
    · exact ⟨430, by norm_num [exposureKnotsQ]⟩
    · exact ⟨590, by norm_num [exposureKnotsQ]⟩
    · exact ⟨785, by norm_num [exposureKnotsQ]⟩
    · exact ⟨1000, by norm_num [exposureKnotsQ]⟩
    · exact ⟨1320, by norm_num [exposureKnotsQ]⟩
    · exact ⟨1800, by norm_num [exposureKnotsQ]⟩
    · exact ⟨2480, by norm_num [exposureKnotsQ]⟩
    · exact ⟨3500, by norm_num [exposureKnotsQ]⟩
  rcases hq with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  unfold exposureKnot
  rw [hn]
  push_cast
  rfl

private lemma midpoint_dyadic {d : ℕ} (hd : d < 10) {a b : ℤ}
    (ha : (2 ^ (10 - d) : ℤ) ∣ a) (hb : (2 ^ (10 - d) : ℤ) ∣ b) :
    (2 : ℤ) ∣ a + b ∧
    (2 ^ (10 - (d + 1)) : ℤ) ∣ (a + b) / 2 ∧
    (((a + b) / 2 : ℤ) : ℝ) = ((a : ℝ) + (b : ℝ)) / 2 := by
  rcases ha with ⟨u, rfl⟩
  rcases hb with ⟨v, rfl⟩
  have hpow : (2 ^ (10 - d) : ℤ) = 2 * (2 ^ (10 - (d + 1)) : ℤ) := by
    rw [← pow_succ', show 10 - (d + 1) + 1 = 10 - d by omega]
  have hsum : (2 ^ (10 - d) : ℤ) * u + (2 ^ (10 - d) : ℤ) * v =
      2 * ((2 ^ (10 - (d + 1)) : ℤ) * (u + v)) := by
    rw [hpow]; ring
  have hdiv : ((2 ^ (10 - d) : ℤ) * u + (2 ^ (10 - d) : ℤ) * v) / 2 =
      (2 ^ (10 - (d + 1)) : ℤ) * (u + v) := by
    rw [hsum, Int.mul_ediv_cancel_left _ (by norm_num)]
  refine ⟨⟨_, hsum⟩, ⟨u + v, hdiv⟩, ?_⟩
  have hmul : 2 * (((2 ^ (10 - d) : ℤ) * u + (2 ^ (10 - d) : ℤ) * v) / 2) =
      (2 ^ (10 - d) : ℤ) * u + (2 ^ (10 - d) : ℤ) * v := by
    rw [hdiv, hsum]
  have hmulR : (2 : ℝ) * ((((2 ^ (10 - d) : ℤ) * u + (2 ^ (10 - d) : ℤ) * v) / 2 : ℤ) : ℝ) =
      (((2 ^ (10 - d) : ℤ) * u : ℤ) : ℝ) + (((2 ^ (10 - d) : ℤ) * v : ℤ) : ℝ) := by
    exact_mod_cast hmul
  linarith

private lemma comb_dyadic {d m : ℕ} (hd : d ≤ 10) (hm : m ≤ 2 ^ d) {a₀ a₁ : ℤ}
    (ha₀ : (2 ^ 10 : ℤ) ∣ a₀) (ha₁ : (2 ^ 10 : ℤ) ∣ a₁) :
    (2 ^ (10 - d) : ℤ) ∣ ((((2 ^ d - m : ℕ) : ℤ) * a₀ + (m : ℤ) * a₁) / (2 ^ d : ℤ)) ∧
    (((((2 ^ d - m : ℕ) : ℤ) * a₀ + (m : ℤ) * a₁) / (2 ^ d : ℤ) : ℤ) : ℝ) =
      (1 - (m : ℝ) / (2 ^ d : ℝ)) * (a₀ : ℝ) + ((m : ℝ) / (2 ^ d : ℝ)) * (a₁ : ℝ) := by
  rcases ha₀ with ⟨u, rfl⟩
  rcases ha₁ with ⟨v, rfl⟩
  have hpow : (2 ^ 10 : ℤ) = (2 ^ d : ℤ) * (2 ^ (10 - d) : ℤ) := by
    rw [← pow_add, Nat.add_sub_of_le hd]
  have h2dZ : (2 ^ d : ℤ) ≠ 0 := by positivity
  have h2dR : (2 ^ d : ℝ) ≠ 0 := by positivity
  set w : ℤ := (2 ^ (10 - d) : ℤ) * (((2 ^ d - m : ℕ) : ℤ) * u + (m : ℤ) * v)
  have hnum : ((2 ^ d - m : ℕ) : ℤ) * ((2 ^ 10 : ℤ) * u) + (m : ℤ) * ((2 ^ 10 : ℤ) * v) =
      (2 ^ d : ℤ) * w := by
    dsimp only [w]
    rw [hpow]
    ring
  have hdiv : (((2 ^ d - m : ℕ) : ℤ) * ((2 ^ 10 : ℤ) * u) + (m : ℤ) * ((2 ^ 10 : ℤ) * v)) /
      (2 ^ d : ℤ) = w := by
    rw [hnum, Int.mul_ediv_cancel_left _ h2dZ]
  refine ⟨⟨_, hdiv⟩, ?_⟩
  rw [hdiv]
  have hnumR : (2 ^ d : ℝ) * (w : ℝ) =
      ((2 ^ d - m : ℕ) : ℝ) * (((2 ^ 10 : ℤ) * u : ℤ) : ℝ) +
        (m : ℝ) * (((2 ^ 10 : ℤ) * v : ℤ) : ℝ) := by
    have := congrArg (Int.cast (R := ℝ)) hnum.symm
    push_cast at this ⊢
    exact this
  rw [Nat.cast_sub hm, Nat.cast_pow, Nat.cast_ofNat] at hnumR
  field_simp [h2dR]
  linarith

private lemma exposure_coords_ok :
    (∀ (j : Fin 12), ∃ b₀ : ℤ, (2 ^ 10 : ℤ) ∣ b₀ ∧
      ∀ (t : ℝ),
        evalExposureCoord b₀ 0 t = exposureKnot j ∧
        evalExposureCoord b₀ (2 ^ 10 : ℤ) t = exposureKnot j - t) ∧
    (∀ (d : ℕ), d < 10 → ∀ (b₀ r₀ b₁ r₁ : ℤ),
      (2 ^ (10 - d) : ℤ) ∣ b₀ → (2 ^ (10 - d) : ℤ) ∣ r₀ →
      (2 ^ (10 - d) : ℤ) ∣ b₁ → (2 ^ (10 - d) : ℤ) ∣ r₁ →
      (2 : ℤ) ∣ b₀ + b₁ ∧ (2 : ℤ) ∣ r₀ + r₁ ∧
      (2 ^ (10 - (d + 1)) : ℤ) ∣ (b₀ + b₁) / 2 ∧
      (2 ^ (10 - (d + 1)) : ℤ) ∣ (r₀ + r₁) / 2 ∧
      (∀ t : ℝ,
        evalExposureCoord ((b₀ + b₁) / 2) ((r₀ + r₁) / 2) t =
          (evalExposureCoord b₀ r₀ t + evalExposureCoord b₁ r₁ t) / 2)) ∧
    (∀ (d : ℕ), d ≤ 10 → ∀ (m : ℕ), m ≤ 2 ^ d → ∀ (b₀ r₀ b₁ r₁ : ℤ),
      (2 ^ 10 : ℤ) ∣ b₀ → (2 ^ 10 : ℤ) ∣ r₀ →
      (2 ^ 10 : ℤ) ∣ b₁ → (2 ^ 10 : ℤ) ∣ r₁ →
      let bₘ : ℤ := (((2 ^ d - m : ℕ) : ℤ) * b₀ + (m : ℤ) * b₁) / (2 ^ d : ℤ)
      let rₘ : ℤ := (((2 ^ d - m : ℕ) : ℤ) * r₀ + (m : ℤ) * r₁) / (2 ^ d : ℤ)
      (2 ^ (10 - d) : ℤ) ∣ bₘ ∧
      (2 ^ (10 - d) : ℤ) ∣ rₘ ∧
      ∀ t : ℝ,
        evalExposureCoord bₘ rₘ t =
          (1 - (m : ℝ) / (2 ^ d : ℝ)) * evalExposureCoord b₀ r₀ t +
            ((m : ℝ) / (2 ^ d : ℝ)) * evalExposureCoord b₁ r₁ t) ∧
    (∀ (T₀ T₁ : ℤ), T₀ + 1 < T₁ →
      T₀ < (T₀ + T₁) / 2 ∧ (T₀ + T₁) / 2 < T₁) ∧
    (∀ (T : ℤ) (d : ℕ) (base rate : ℤ), d ≤ 10 →
      (2 ^ (10 - d) : ℤ) ∣ base → (2 ^ (10 - d) : ℤ) ∣ rate →
      evalExposureCoord base rate ((T : ℝ) / (encE : ℝ)) =
        ((base - rate * T : ℤ) : ℝ) / (exposureDenom : ℝ) ∧
      (2 ^ (10 - d) : ℤ) ∣ (base - rate * T)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rcases exposureKnot_eq_milli j with ⟨n, hn⟩
    refine ⟨(2 ^ 10 : ℤ) * (n * 10 ^ 5), dvd_mul_right _ _, fun t => ?_⟩
    rw [hn]
    unfold evalExposureCoord exposureDenom encE
    push_cast
    constructor <;> ring
  · intro d hd b₀ r₀ b₁ r₁ hb₀ hr₀ hb₁ hr₁
    obtain ⟨hb2, hbd, hbR⟩ := midpoint_dyadic hd hb₀ hb₁
    obtain ⟨hr2, hrd, hrR⟩ := midpoint_dyadic hd hr₀ hr₁
    refine ⟨hb2, hr2, hbd, hrd, fun t => ?_⟩
    unfold evalExposureCoord
    rw [hbR, hrR]
    ring
  · intro d hd m hm b₀ r₀ b₁ r₁ hb₀ hr₀ hb₁ hr₁
    dsimp only
    obtain ⟨hbd, hbR⟩ := comb_dyadic hd hm hb₀ hb₁
    obtain ⟨hrd, hrR⟩ := comb_dyadic hd hm hr₀ hr₁
    refine ⟨hbd, hrd, fun t => ?_⟩
    unfold evalExposureCoord
    rw [hbR, hrR]
    ring
  · intro T₀ T₁ hT
    omega
  · intro T d base rate _ hbase hrate
    refine ⟨?_, dvd_sub hbase (hrate.mul_right T)⟩
    unfold evalExposureCoord
    have hE : (encE : ℝ) ≠ 0 := by norm_num [encE]
    push_cast
    congr 1
    rw [mul_assoc (rate : ℝ), mul_div_cancel₀ _ hE]

/-! ### Part 2: Rounding `u` up and support-line / `Γ₂` bounds -/

private lemma upper_round_ok :
    (∀ (q : ℝ), 0 ≤ q →
      exposureUpper q ≤ min (1 : ℝ) (roundUpD q) ∧
      min (1 : ℝ) (roundUpD q) = roundUpD (exposureUpper q) ∧
      roundUpD (exposureUpper q) ≤ 1) ∧
    (∀ (a b c l l_lo u u_hi : ℝ),
      0 ≤ b → c ≤ 0 → l_lo ≤ l → u ≤ u_hi →
      a + b * l_lo + c * u_hi ≤ a + b * l + c * u ∧
      a + roundDownD (b * l_lo) + roundDownD (c * u_hi) ≤ a + b * l + c * u) ∧
    (∀ (Γ₂ : ℝ → ℝ), AntitoneOn Γ₂ (Set.Icc (0 : ℝ) 1) →
      ∀ (q : ℝ), 0 ≤ q →
        Γ₂ (roundUpD (exposureUpper q)) ≤ Γ₂ (exposureUpper q)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q _
    have heq : min (1 : ℝ) (roundUpD q) = roundUpD (exposureUpper q) := by
      unfold exposureUpper
      rcases le_total q 1 with hq | hq
      · rw [min_eq_right hq, min_eq_right (roundUpD_le_one hq)]
      · rw [min_eq_left hq, roundUpD_one, min_eq_left (hq.trans (le_roundUpD q))]
    refine ⟨?_, heq, ?_⟩
    · rw [heq]; exact le_roundUpD _
    · rw [← heq]; exact min_le_left _ _
  · intro a b c l l_lo u u_hi hb hc hl hu
    have hbl : b * l_lo ≤ b * l := mul_le_mul_of_nonneg_left hl hb
    have hcu : c * u_hi ≤ c * u := mul_le_mul_of_nonpos_left hu hc
    have hd1 := roundDownD_le (b * l_lo)
    have hd2 := roundDownD_le (c * u_hi)
    exact ⟨by linarith, by linarith⟩
  · intro Γ₂ hΓ q hq
    have hu0 : 0 ≤ exposureUpper q := le_min zero_le_one hq
    have hu1 : exposureUpper q ≤ 1 := min_le_left 1 q
    have hle : exposureUpper q ≤ roundUpD (exposureUpper q) := le_roundUpD _
    exact hΓ ⟨hu0, hu1⟩ ⟨hu0.trans hle, roundUpD_le_one hu1⟩ hle

/-! ### Part 3: Outward rounding of the price chord -/

private lemma price_chord_ok :
    ∀ (t₀ t₁ t p₀ p₁ : ℝ),
      t₀ < t₁ → t ∈ Set.Icc t₀ t₁ → p₀ ∈ Set.Icc (0 : ℝ) 1 → p₁ ∈ Set.Icc (0 : ℝ) 1 →
      let b := priceChord t₀ t₁ p₀ p₁ t
      let b_lo := roundDownD b
      let b_hi := roundUpD b
      0 ≤ b_lo ∧ b_lo ≤ b ∧ b ≤ b_hi ∧ b_hi ≤ 1 ∧
      0 ≤ 1 - b_hi ∧ 1 - b_hi ≤ 1 - b ∧ 1 - b ≤ 1 - b_lo ∧ 1 - b_lo ≤ 1 := by
  intro t₀ t₁ t p₀ p₁ ht ⟨ht0, ht1⟩ ⟨hp00, hp01⟩ ⟨hp10, hp11⟩
  have hden : 0 < t₁ - t₀ := sub_pos.mpr ht
  refine outward_round_Icc ?_ ?_
  · unfold priceChord
    exact div_nonneg (by nlinarith) hden.le
  · unfold priceChord
    rw [div_le_one hden]
    nlinarith

/-! ### Mesh interpolation and control bounds -/

private lemma meshN_pos : (0 : ℝ) < (meshN : ℝ) := by
  norm_num [meshN]

private lemma meshPoint_mem_Icc {m : ℕ} (hm : m ≤ meshN) :
    meshPoint m ∈ Set.Icc (0 : ℝ) 1 := by
  unfold meshPoint
  refine ⟨div_nonneg (Nat.cast_nonneg m) meshN_pos.le, ?_⟩
  rw [div_le_one meshN_pos]
  exact_mod_cast hm

private lemma meshPoint_lt_succ (k : ℕ) : meshPoint k < meshPoint (k + 1) := by
  unfold meshPoint
  refine div_lt_div_of_pos_right ?_ meshN_pos
  push_cast
  linarith

private lemma exists_mesh_cell {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k < meshN, u ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)) := by
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · refine ⟨19, by norm_num [meshN], ?_, ?_⟩ <;> norm_num [meshPoint, meshN]
  · have hNu0 : 0 ≤ (meshN : ℝ) * u := mul_nonneg meshN_pos.le hu.1
    refine ⟨⌊(meshN : ℝ) * u⌋₊, ?_, ?_, ?_⟩
    · rw [Nat.floor_lt hNu0]
      nlinarith [meshN_pos]
    · unfold meshPoint
      rw [div_le_iff₀ meshN_pos, mul_comm u (meshN : ℝ)]
      exact Nat.floor_le hNu0
    · unfold meshPoint
      rw [le_div_iff₀ meshN_pos, mul_comm]
      push_cast
      exact (Nat.lt_floor_add_one _).le

private lemma meshInterp_on_cell (f : ℕ → ℝ) {k : ℕ} (hk : k < meshN)
    {u : ℝ} (hu : u ∈ Set.Icc (meshPoint k) (meshPoint (k + 1))) :
    meshInterp f u =
      (1 - ((meshN : ℝ) * u - (k : ℝ))) * f k +
        ((meshN : ℝ) * u - (k : ℝ)) * f (k + 1) := by
  have hlo : (k : ℝ) ≤ (meshN : ℝ) * u := by
    have h := hu.1
    unfold meshPoint at h
    rwa [div_le_iff₀ meshN_pos, mul_comm] at h
  have hhi : (meshN : ℝ) * u ≤ (k : ℝ) + 1 := by
    have h := hu.2
    unfold meshPoint at h
    rw [le_div_iff₀ meshN_pos, mul_comm] at h
    push_cast at h
    exact h
  unfold meshInterp
  have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (meshN + 1) := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by omega : k ≠ k + 1)]
    have h1 : max (0 : ℝ) (1 - |(meshN : ℝ) * u - (k : ℝ)|) =
        1 - ((meshN : ℝ) * u - (k : ℝ)) := by
      rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    have h2 : max (0 : ℝ) (1 - |(meshN : ℝ) * u - ((k + 1 : ℕ) : ℝ)|) =
        (meshN : ℝ) * u - (k : ℝ) := by
      push_cast
      rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      ring
    rw [h1, h2]
    ring
  · intro m _ hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    have habs : 1 ≤ |(meshN : ℝ) * u - (m : ℝ)| := by
      rcases lt_or_gt_of_ne hm.1 with hmk | hkm
      · have hc : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hmk
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hgt : k + 2 ≤ m := by omega
        have hc : (k : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hgt
        rw [abs_of_nonpos (by linarith)]
        linarith
    rw [max_eq_left (by linarith), mul_zero]

private lemma convex_le_meshInterp {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g)
    {f : ℕ → ℝ} (hf : ∀ m ≤ meshN, g (meshPoint m) ≤ f m)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    g u ≤ meshInterp f u := by
  obtain ⟨k, hk, hcell⟩ := exists_mesh_cell hu
  have hlo : (k : ℝ) ≤ (meshN : ℝ) * u := by
    have h := hcell.1
    unfold meshPoint at h
    rwa [div_le_iff₀ meshN_pos, mul_comm] at h
  have hhi : (meshN : ℝ) * u ≤ (k : ℝ) + 1 := by
    have h := hcell.2
    unfold meshPoint at h
    rw [le_div_iff₀ meshN_pos, mul_comm] at h
    push_cast at h
    exact h
  set α : ℝ := (meshN : ℝ) * u - (k : ℝ)
  have hα0 : 0 ≤ α := by dsimp [α]; linarith
  have hα1 : 0 ≤ 1 - α := by dsimp [α]; linarith
  have hcomb : (1 - α) * meshPoint k + α * meshPoint (k + 1) = u := by
    dsimp [α, meshPoint]
    push_cast
    field_simp [meshN_pos.ne']
    ring
  have hcv := hg.2 (meshPoint_mem_Icc hk.le) (meshPoint_mem_Icc hk) hα1 hα0 (by ring)
  simp only [smul_eq_mul] at hcv
  rw [hcomb] at hcv
  rw [meshInterp_on_cell f hk hcell]
  exact hcv.trans (add_le_add
    (mul_le_mul_of_nonneg_left (hf k hk.le) hα1)
    (mul_le_mul_of_nonneg_left (hf (k + 1) hk) hα0))

private lemma isControl_le_slope {t x : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : Z r ≤ (x + t) * r := by
  have hstep : ∀ k < meshN, ∀ r₁ ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)),
      ∀ r₂ ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)),
      r₁ ≤ r₂ → Z r₂ - Z r₁ ≤ (x + t) * (r₂ - r₁) := by
    intro k hk r₁ hr₁ r₂ hr₂ hle
    obtain ⟨a, b, hab⟩ := hZ.1.2 k hk
    have hlt := meshPoint_lt_succ k
    set mid : ℝ := (meshPoint k + meshPoint (k + 1)) / 2
    have hmid : mid ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1)) :=
      ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    have hev : Z =ᶠ[nhds mid] (fun u => a * u + b) := by
      filter_upwards [isOpen_Ioo.mem_nhds hmid] with u hu
      exact hab u ⟨hu.1.le, hu.2.le⟩
    have hderiv : deriv Z mid = a := by
      rw [hev.deriv_eq]
      exact (((hasDerivAt_id mid).const_mul a).add_const b |>.congr_deriv (by ring)).deriv
    have ha : a ≤ x + t := by
      have := (hZ.2.2.2.1 k hk mid hmid).2
      rwa [hderiv] at this
    rw [hab r₁ hr₁, hab r₂ hr₂]
    nlinarith
  have hknot : ∀ k ≤ meshN, Z (meshPoint k) ≤ (x + t) * meshPoint k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [meshPoint, hZ.2.1]
    | succ k ih =>
      intro hk
      have hklt : k < meshN := hk
      have hle := (meshPoint_lt_succ k).le
      have hs := hstep k hklt (meshPoint k) ⟨le_rfl, hle⟩ (meshPoint (k + 1)) ⟨hle, le_rfl⟩ hle
      linarith [ih hklt.le]
  obtain ⟨k, hk, hcell⟩ := exists_mesh_cell hr
  have hs := hstep k hk (meshPoint k) ⟨le_rfl, (meshPoint_lt_succ k).le⟩ r hcell hcell.1
  linarith [hknot k hk.le]

private lemma branch1_mem_Icc {x t : ℝ} {Z : ℝ → ℝ}
    (hx : 0 < x) (hZ : IsControl t x Z) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    branchCoverage1 x t Z v ∈ Set.Icc (0 : ℝ) 1 := by
  have hr : 1 - v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hlo : t * (1 - v) ≤ Z (1 - v) := hZ.2.2.2.2 (1 - v) hr
  have hhi : Z (1 - v) ≤ (x + t) * (1 - v) := isControl_le_slope hZ hr
  unfold branchCoverage1
  dsimp only
  constructor
  · rw [sub_nonneg, div_le_one hx]
    nlinarith [hr.2]
  · rw [sub_le_self_iff]
    exact div_nonneg (by linarith) hx.le

private lemma branch0_marked_mem_Icc {x t : ℝ} {Z : ℝ → ℝ}
    (h1x : 0 < 1 - x) (ht : 0 ≤ t) (hxt : x + t ≤ 1) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    branchCoverage0 x t Z 1 v ∈ Set.Icc (0 : ℝ) 1 := by
  unfold branchCoverage0
  dsimp only
  rw [sub_self, zero_mul, add_zero]
  constructor
  · rw [sub_nonneg, div_le_one h1x]
    nlinarith [hv.1, hv.2]
  · rw [sub_le_self_iff]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith [hv.2])) h1x.le

private lemma posteriorOp_marked_bounds {x t : ℝ} {Z G G_hi : ℝ → ℝ}
    (hx : 0 ≤ x) (ht : 0 ≤ t) (hxt : x + t ≤ 1) (hZ : IsControl t x Z)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hG0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ G u)
    (hGle : ∀ u ∈ Set.Icc (0 : ℝ) 1, G u ≤ G_hi u) :
    0 ≤ posteriorOp x t Z 1 G v ∧
      posteriorOp x t Z 1 G v ≤ posteriorOp x t Z 1 G_hi v := by
  have h1 : 0 ≤ x * G (branchCoverage1 x t Z v) ∧
      x * G (branchCoverage1 x t Z v) ≤ x * G_hi (branchCoverage1 x t Z v) := by
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · simp
    · have hm := branch1_mem_Icc hxpos hZ hv
      exact ⟨mul_nonneg hx (hG0 _ hm), mul_le_mul_of_nonneg_left (hGle _ hm) hx⟩
  have h1x : 0 ≤ 1 - x := by linarith
  have h0 : 0 ≤ (1 - x) * G (branchCoverage0 x t Z 1 v) ∧
      (1 - x) * G (branchCoverage0 x t Z 1 v) ≤ (1 - x) * G_hi (branchCoverage0 x t Z 1 v) := by
    rcases eq_or_lt_of_le h1x with hzero | hpos
    · rw [← hzero]; simp
    · have hm := branch0_marked_mem_Icc (Z := Z) hpos ht hxt hv
      exact ⟨mul_nonneg h1x (hG0 _ hm), mul_le_mul_of_nonneg_left (hGle _ hm) h1x⟩
  unfold posteriorOp
  exact ⟨add_nonneg h1.1 h0.1, add_le_add h1.2 h0.2⟩

private lemma sumOverTriple_mono (k : Fin 4) {f g : Fin 2 → Fin 2 → Fin 2 → ℝ}
    (h : ∀ i j r, f i j r ≤ g i j r) :
    sumOverTriple k f ≤ sumOverTriple k g := by
  unfold sumOverTriple
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun r _ => ?_
  split_ifs
  · exact h i j r
  · exact le_rfl

private lemma sumOverTriple_affine (k : Fin 4) (f : Fin 2 → Fin 2 → Fin 2 → ℝ → ℝ)
    (h : ∀ i j r X, f i j r X = (1 - X) * f i j r 0 + X * f i j r 1) (X : ℝ) :
    sumOverTriple k (fun i j r => f i j r X) =
      (1 - X) * sumOverTriple k (fun i j r => f i j r 0) +
        X * sumOverTriple k (fun i j r => f i j r 1) := by
  unfold sumOverTriple
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · exact h i j r X
  · ring

/-! ### Part 4: `Y_{ijr}` and `Y_k` rounding -/

private lemma termY_round_ok :
    ∀ (T : CostTable), T.Valid →
      ∀ (τ : Fin 4) (eB : Fin 2)
        (x t : Fin 2 → ℝ) (Z : Fin 2 → ℝ → ℝ)
        (q q' : Fin 2 → ℝ) (b : Fin 2 → ℝ) (v : ℝ),
        (∀ i, 0 ≤ x i ∧ 0 ≤ t i ∧ x i + t i ≤ 1 ∧ IsControl (t i) (x i) (Z i)) →
        (∀ j, q j ∈ Set.Icc (0 : ℝ) maxExposure ∧ q' j ∈ Set.Icc (0 : ℝ) maxExposure) →
        (∀ r, b r ∈ Set.Icc (0 : ℝ) 1) →
        v ∈ Set.Icc (0 : ℝ) 1 →
        (∀ i, 0 ≤ roundDownD (Z i (1 - v)) ∧ roundDownD (Z i (1 - v)) ≤ Z i (1 - v)) ∧
        (∀ j e, 0 ≤ roundDownD (T.eval τ e (q j) v) ∧
          roundDownD (T.eval τ e (q j) v) ≤ T.eval τ e (q j) v) ∧
        (∀ j u, u ∈ Set.Icc (0 : ℝ) 1 →
          T.eval τ eB (q' j) u ≤
            meshInterp (fun m' => roundUpD (T.eval τ eB (q' j) (meshPoint m'))) u) ∧
        (∀ i j,
          posteriorOp (x i) (t i) (Z i) 1 (T.eval τ eB (q' j)) v ≤
            roundUpD
              (posteriorOp (x i) (t i) (Z i) 1
                (meshInterp (fun m' =>
                  roundUpD (T.eval τ eB (q' j) (meshPoint m')))) v)) ∧
        (∀ (oldCost old_lo : Fin 2 → Fin 2 → ℝ),
          (∀ i j, old_lo i j ≤ oldCost i j) →
          (∀ i j r,
            termYRounded (x i) (t i) (Z i) (old_lo i j)
              (T.eval τ eB (q' j)) (b r) v ≤
            termY (x i) (t i) (Z i) (oldCost i j)
              (T.eval τ eB (q' j)) (b r) v) ∧
          (∀ k : Fin 4,
            sumOverTriple k
              (fun i j r =>
                termYRounded (x i) (t i) (Z i) (old_lo i j)
                  (T.eval τ eB (q' j)) (b r) v) ≤
            sumOverTriple k
              (fun i j r =>
                termY (x i) (t i) (Z i) (oldCost i j)
                  (T.eval τ eB (q' j)) (b r) v))) ∧
        (∀ (pA : Fin 2 → Fin 2 → ℝ), (∀ i e, 0 ≤ pA i e) →
          ∀ i j,
            (∑ e : Fin 2, pA i e * roundDownD (T.eval τ e (q j) v)) ≤
              (∑ e : Fin 2, pA i e * T.eval τ e (q j) v)) := by
  intro T hT τ eB x t Z q q' b v hctrl hq hb hv
  have hG_nn : ∀ j u, u ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ T.eval τ eB (q' j) u := by
    intro j u hu
    have h := (hT.2.2 τ eB (q' j) (hq j).2).1 u hu
    exact h.1.trans h.2.1
  have hG_le : ∀ j u, u ∈ Set.Icc (0 : ℝ) 1 →
      T.eval τ eB (q' j) u ≤
        meshInterp (fun m' => roundUpD (T.eval τ eB (q' j) (meshPoint m'))) u :=
    fun j u hu =>
      convex_le_meshInterp (hT.2.2 τ eB (q' j) (hq j).2).2.1 (fun _ _ => le_roundUpD _) hu
  have hP : ∀ i j,
      0 ≤ posteriorOp (x i) (t i) (Z i) 1 (T.eval τ eB (q' j)) v ∧
      posteriorOp (x i) (t i) (Z i) 1 (T.eval τ eB (q' j)) v ≤
        roundUpD (posteriorOp (x i) (t i) (Z i) 1
          (meshInterp (fun m' => roundUpD (T.eval τ eB (q' j) (meshPoint m')))) v) := by
    intro i j
    obtain ⟨hx, ht, hxt, hZ⟩ := hctrl i
    have hp := posteriorOp_marked_bounds hx ht hxt hZ hv (hG_nn j) (hG_le j)
    exact ⟨hp.1, hp.2.trans (le_roundUpD _)⟩
  refine ⟨?_, ?_, hG_le, fun i j => (hP i j).2, ?_, ?_⟩
  · intro i
    have hr : 1 - v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hZ0 : 0 ≤ Z i (1 - v) :=
      (mul_nonneg (hctrl i).2.1 hr.1).trans ((hctrl i).2.2.2.2.2.2.2 (1 - v) hr)
    exact ⟨roundDownD_nonneg hZ0, roundDownD_le _⟩
  · intro j e
    have h := (hT.2.2 τ e (q j) (hq j).1).1 v hv
    exact ⟨roundDownD_nonneg (h.1.trans h.2.1), roundDownD_le _⟩
  · intro oldCost old_lo hold
    have hpt : ∀ i j r,
        termYRounded (x i) (t i) (Z i) (old_lo i j) (T.eval τ eB (q' j)) (b r) v ≤
        termY (x i) (t i) (Z i) (oldCost i j) (T.eval τ eB (q' j)) (b r) v := by
      intro i j r
      unfold termYRounded termY
      dsimp only
      have hZle := roundDownD_le (Z i (1 - v))
      have hble := roundDownD_le (b r)
      have hs_le : 1 - b r ≤ 1 - roundDownD (b r) := by linarith
      have hs_nn : 0 ≤ 1 - roundDownD (b r) := by linarith [(hb r).2]
      have hprod :=
        (mul_le_mul hs_le (hP i j).2 (hP i j).1 hs_nn).trans (le_roundUpD _)
      linarith [hold i j]
    exact ⟨hpt, fun k => sumOverTriple_mono k hpt⟩
  · intro pA hpA i j
    exact Finset.sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_left (roundDownD_le _) (hpA i e)

/-! ### Part 5: Affine part `A_{ijr}` and `A_k` rounding -/

private lemma termA_round_ok :
    ∀ (T : CostTable), T.Valid →
      ∀ (γ f : ℝ), 0 ≤ γ → 0 ≤ f →
        ∀ (t q q' b : Fin 2 → ℝ),
          (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
          (∀ j, q j ∈ Set.Icc (0 : ℝ) maxExposure ∧ q' j ∈ Set.Icc (0 : ℝ) maxExposure) →
          (∀ r, b r ∈ Set.Icc (0 : ℝ) 1) →
          let a : Fin 2 → ℝ := fun j => T.evalBaseline (q j)
          let a' : Fin 2 → ℝ := fun j => T.evalBaseline (q' j)
          (∀ j, a j ≤ roundUpD (a j) ∧ roundUpD (a j) ≤ 1) ∧
          (∀ j, 0 ≤ roundDownD (a' j) ∧ roundDownD (a' j) ≤ a' j) ∧
          (∀ i j r,
            termARoundedAtZero γ f (t i) (a' j) (b r) ≤
              termA γ f (t i) (a j) (a' j) (b r) 0 ∧
            termARoundedAtOne γ (t i) (a j) (a' j) (b r) ≤
              termA γ f (t i) (a j) (a' j) (b r) 1) ∧
          (∀ k : Fin 4,
            let r0 : ℝ := sumOverTriple k
              (fun i j r => termARoundedAtZero γ f (t i) (a' j) (b r))
            let r1 : ℝ := sumOverTriple k
              (fun i j r => termARoundedAtOne γ (t i) (a j) (a' j) (b r))
            let Ak : ℝ → ℝ := fun X => sumOverTriple k
              (fun i j r => termA γ f (t i) (a j) (a' j) (b r) X)
            r0 ≤ Ak 0 ∧ r1 ≤ Ak 1 ∧
            (∀ X ∈ Set.Icc (0 : ℝ) 1, (1 - X) * r0 + X * r1 ≤ Ak X) ∧
            (∀ m : ℕ, m ≤ meshN →
              roundDownD ((1 - meshPoint m) * r0 + meshPoint m * r1) ≤
                Ak (meshPoint m))) := by
  intro T hT γ f hγ _ t q q' b ht hq hb
  dsimp only
  have ha : ∀ j, T.evalBaseline (q j) ≤ roundUpD (T.evalBaseline (q j)) ∧
      roundUpD (T.evalBaseline (q j)) ≤ 1 := fun j =>
    ⟨le_roundUpD _, roundUpD_le_one (hT.2.1 (q j) (hq j).1).2⟩
  have ha' : ∀ j, 0 ≤ roundDownD (T.evalBaseline (q' j)) ∧
      roundDownD (T.evalBaseline (q' j)) ≤ T.evalBaseline (q' j) := fun j =>
    ⟨roundDownD_nonneg (hT.2.1 (q' j) (hq j).2).1, roundDownD_le _⟩
  have hpt : ∀ i j r,
      termARoundedAtZero γ f (t i) (T.evalBaseline (q' j)) (b r) ≤
        termA γ f (t i) (T.evalBaseline (q j)) (T.evalBaseline (q' j)) (b r) 0 ∧
      termARoundedAtOne γ (t i) (T.evalBaseline (q j)) (T.evalBaseline (q' j)) (b r) ≤
        termA γ f (t i) (T.evalBaseline (q j)) (T.evalBaseline (q' j)) (b r) 1 := by
    intro i j r
    have hbo := outward_round_Icc (hb r).1 (hb r).2
    have hs_lo : roundDownD ((1 - roundUpD (b r)) * roundDownD (T.evalBaseline (q' j))) ≤
        (1 - b r) * T.evalBaseline (q' j) :=
      (roundDownD_le _).trans
        (mul_le_mul hbo.2.2.2.2.2.1 (ha' j).2 (ha' j).1 (by linarith [(hb r).2]))
    have htax : γ * b r ≤ roundUpD (γ * roundUpD (b r)) :=
      (mul_le_mul_of_nonneg_left hbo.2.2.1 hγ).trans (le_roundUpD _)
    constructor
    · unfold termARoundedAtZero termA
      dsimp only
      have hpos :
          roundDownD (roundDownD ((1 - roundUpD (b r)) * roundDownD (T.evalBaseline (q' j))) * t i) ≤
            (1 - b r) * T.evalBaseline (q' j) * t i :=
        (roundDownD_le _).trans (mul_le_mul_of_nonneg_right hs_lo (ht i).1)
      have hfee : f * t i ≤ roundUpD (f * t i) := le_roundUpD _
      linarith
    · unfold termARoundedAtOne termA
      dsimp only
      linarith [(ha j).1]
  refine ⟨ha, ha', hpt, fun k => ?_⟩
  have hr0 := sumOverTriple_mono k (fun i j r => (hpt i j r).1)
  have hr1 := sumOverTriple_mono k (fun i j r => (hpt i j r).2)
  have hinterp : ∀ X ∈ Set.Icc (0 : ℝ) 1,
      (1 - X) * sumOverTriple k
          (fun i j r => termARoundedAtZero γ f (t i) (T.evalBaseline (q' j)) (b r)) +
        X * sumOverTriple k
          (fun i j r => termARoundedAtOne γ (t i) (T.evalBaseline (q j))
            (T.evalBaseline (q' j)) (b r)) ≤
      sumOverTriple k
        (fun i j r => termA γ f (t i) (T.evalBaseline (q j))
          (T.evalBaseline (q' j)) (b r) X) := by
    intro X hX
    rw [sumOverTriple_affine k
      (fun i j r Y => termA γ f (t i) (T.evalBaseline (q j)) (T.evalBaseline (q' j)) (b r) Y)
      (fun _ _ _ _ => by unfold termA; ring) X]
    exact add_le_add
      (mul_le_mul_of_nonneg_left hr0 (by linarith [hX.2]))
      (mul_le_mul_of_nonneg_left hr1 hX.1)
  exact ⟨hr0, hr1, hinterp, fun m hm =>
    (roundDownD_le _).trans (hinterp (meshPoint m) (meshPoint_mem_Icc hm))⟩

/-! ### Part 6: Tilted old-rival mixture rounding -/

private lemma tilted_round_ok :
    ∀ (c t x : ℝ), 0 ≤ c → c ≤ 4 → 0 ≤ t → t ≤ 1 → 0 ≤ x → x + t ≤ 1 →
      ∀ (bit : Fin 2) (F₀ F₁ : ℝ),
        let p := tiltedFlipProb c t x bit
        let F_unf := if bit = 0 then F₀ else F₁
        let F_flp := if bit = 0 then F₁ else F₀
        let F_unf_lo := roundDownD F_unf
        let F_flp_lo := roundDownD F_flp
        let Δ := F_flp_lo - F_unf_lo
        let p_down := roundDownD p
        let p_adj := if Δ < 0 then p_down + 1 / (scoreD : ℝ) else p_down
        0 ≤ p ∧ p ≤ 1 ∧
        tiltedOldCost c t x F₀ F₁ bit =
          F_unf + c * t * (x - (1 - t) * (if bit = 0 then (0 : ℝ) else 1)) * (F₁ - F₀) ∧
        tiltedOldCostRounded c t x F₀ F₁ bit ≤
          tiltedOldCost c t x F₀ F₁ bit ∧
        F_unf_lo + p_adj * Δ ≤ tiltedOldCost c t x F₀ F₁ bit := by
  intro c t x hc0 hc4 ht0 ht1 hx0 hxt bit F₀ F₁
  dsimp only
  have hct_quad : c * (t * (1 - t)) ≤ 1 := by
    have hq : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * t - 1)]
    have hq0 : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
    calc c * (t * (1 - t)) ≤ 4 * (1 / 4) := mul_le_mul hc4 hq hq0 (by norm_num)
      _ = 1 := by norm_num
  have hp : 0 ≤ tiltedFlipProb c t x bit ∧ tiltedFlipProb c t x bit ≤ 1 := by
    unfold tiltedFlipProb
    have hct0 : 0 ≤ c * t := mul_nonneg hc0 ht0
    split_ifs
    · refine ⟨mul_nonneg hct0 hx0, ?_⟩
      calc c * t * x ≤ c * t * (1 - t) := mul_le_mul_of_nonneg_left (by linarith) hct0
        _ = c * (t * (1 - t)) := by ring
        _ ≤ 1 := hct_quad
    · refine ⟨mul_nonneg hct0 (by linarith), ?_⟩
      calc c * t * (1 - t - x) ≤ c * t * (1 - t) :=
            mul_le_mul_of_nonneg_left (by linarith) hct0
        _ = c * (t * (1 - t)) := by ring
        _ ≤ 1 := hct_quad
  have hid : tiltedOldCost c t x F₀ F₁ bit =
      (if bit = 0 then F₀ else F₁) +
        c * t * (x - (1 - t) * (if bit = 0 then (0 : ℝ) else 1)) * (F₁ - F₀) := by
    unfold tiltedOldCost tiltedFlipProb
    dsimp only
    split_ifs <;> ring
  set p := tiltedFlipProb c t x bit
  set F_unf := if bit = 0 then F₀ else F₁
  set F_flp := if bit = 0 then F₁ else F₀
  set Δ := roundDownD F_flp - roundDownD F_unf
  set p_adj := if Δ < 0 then roundDownD p + 1 / (scoreD : ℝ) else roundDownD p
  have hmix : roundDownD F_unf + p * Δ ≤ (1 - p) * F_unf + p * F_flp := by
    have hrew : roundDownD F_unf + p * Δ =
        (1 - p) * roundDownD F_unf + p * roundDownD F_flp := by
      dsimp only [Δ]; ring
    rw [hrew]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (roundDownD_le F_unf) (by linarith [hp.2]))
      (mul_le_mul_of_nonneg_left (roundDownD_le F_flp) hp.1)
  have hadj : p_adj * Δ ≤ p * Δ := by
    dsimp only [p_adj]
    split_ifs with hΔ
    · exact mul_le_mul_of_nonpos_right (lt_roundDownD_add_unit p).le hΔ.le
    · exact mul_le_mul_of_nonneg_right (roundDownD_le p) (not_lt.mp hΔ)
  have hle_exact : roundDownD F_unf + p_adj * Δ ≤ tiltedOldCost c t x F₀ F₁ bit := by
    change roundDownD F_unf + p_adj * Δ ≤ (1 - p) * F_unf + p * F_flp
    linarith
  have hle_round : tiltedOldCostRounded c t x F₀ F₁ bit ≤ tiltedOldCost c t x F₀ F₁ bit := by
    change roundDownD F_unf + roundDownD (p_adj * Δ) ≤ tiltedOldCost c t x F₀ F₁ bit
    linarith [roundDownD_le (p_adj * Δ)]
  exact ⟨hp.1, hp.2, hid, hle_round, hle_exact⟩

end Proof_clm_c_score_rounding_Race2

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_c_score_rounding : S_clm_c_score_rounding := by
  refine ⟨Proof_clm_c_score_rounding_Race2.exposure_coords_ok,
    Proof_clm_c_score_rounding_Race2.upper_round_ok,
    Proof_clm_c_score_rounding_Race2.price_chord_ok,
    Proof_clm_c_score_rounding_Race2.termY_round_ok,
    Proof_clm_c_score_rounding_Race2.termA_round_ok,
    Proof_clm_c_score_rounding_Race2.tilted_round_ok, ?_⟩
  intro T hT τ eB γ f hγ hf x t Z q q' b v X lam hctrl hq hb hv hX hlam
  dsimp only
  have ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨(hctrl i).2.1, by linarith [(hctrl i).1, (hctrl i).2.2.1]⟩
  have hY := Proof_clm_c_score_rounding_Race2.termY_round_ok
    T hT τ eB x t Z q q' b v hctrl hq hb hv
  have hA := Proof_clm_c_score_rounding_Race2.termA_round_ok
    T hT γ f hγ hf t q q' b ht hq hb
  have hcomb : ∀ (oldCost old_lo : Fin 2 → Fin 2 → ℝ),
      (∀ i j, old_lo i j ≤ oldCost i j) →
      (∀ k : Fin 4,
        ClmCScoreRounding.sumOverTriple k
          (fun i j r => ClmCScoreRounding.termYRounded (x i) (t i) (Z i) (old_lo i j)
            (T.eval τ eB (q' j)) (b r) v) +
        ((1 - X) * ClmCScoreRounding.sumOverTriple k
            (fun i j r => ClmCScoreRounding.termARoundedAtZero γ f (t i)
              (T.evalBaseline (q' j)) (b r)) +
          X * ClmCScoreRounding.sumOverTriple k
            (fun i j r => ClmCScoreRounding.termARoundedAtOne γ (t i)
              (T.evalBaseline (q j)) (T.evalBaseline (q' j)) (b r))) ≤
        ClmCScoreRounding.sumOverTriple k
          (fun i j r => ClmCScoreRounding.termY (x i) (t i) (Z i) (oldCost i j)
            (T.eval τ eB (q' j)) (b r) v) +
        ClmCScoreRounding.sumOverTriple k
          (fun i j r => ClmCScoreRounding.termA γ f (t i)
            (T.evalBaseline (q j)) (T.evalBaseline (q' j)) (b r) X)) ∧
      (∑ k : Fin 4, lam ^ (k : ℕ) * (1 - lam) ^ (3 - (k : ℕ)) *
        (ClmCScoreRounding.sumOverTriple k
          (fun i j r => ClmCScoreRounding.termYRounded (x i) (t i) (Z i) (old_lo i j)
            (T.eval τ eB (q' j)) (b r) v) +
        ((1 - X) * ClmCScoreRounding.sumOverTriple k
            (fun i j r => ClmCScoreRounding.termARoundedAtZero γ f (t i)
              (T.evalBaseline (q' j)) (b r)) +
          X * ClmCScoreRounding.sumOverTriple k
            (fun i j r => ClmCScoreRounding.termARoundedAtOne γ (t i)
              (T.evalBaseline (q j)) (T.evalBaseline (q' j)) (b r))))) ≤
      (∑ k : Fin 4, lam ^ (k : ℕ) * (1 - lam) ^ (3 - (k : ℕ)) *
        (ClmCScoreRounding.sumOverTriple k
          (fun i j r => ClmCScoreRounding.termY (x i) (t i) (Z i) (oldCost i j)
            (T.eval τ eB (q' j)) (b r) v) +
        ClmCScoreRounding.sumOverTriple k
          (fun i j r => ClmCScoreRounding.termA γ f (t i)
            (T.evalBaseline (q j)) (T.evalBaseline (q' j)) (b r) X))) := by
    intro oldCost old_lo hold
    have hk := fun k : Fin 4 =>
      add_le_add ((hY.2.2.2.2.1 oldCost old_lo hold).2 k) ((hA.2.2.2 k).2.2.1 X hX)
    refine ⟨hk, Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hk k) ?_⟩
    exact mul_nonneg (pow_nonneg hlam.1 _) (pow_nonneg (by linarith [hlam.2]) _)
  refine ⟨hcomb, ?_, ?_⟩
  · intro c hc
    refine (hcomb _ _ fun i j => ?_).2
    exact (Proof_clm_c_score_rounding_Race2.tilted_round_ok
      (c i) (t i) (x i) (hc i).1 (hc i).2 (ht i).1 (ht i).2 (hctrl i).1 (hctrl i).2.2.1
      eB (T.eval τ 0 (q j) v) (T.eval τ 1 (q j) v)).2.2.2.1
  · intro eA i
    unfold ClmCScoreRounding.termY ClmCScoreRounding.termA localScoreWithGamma indepCoverageUpdate
    dsimp only
    ring

end UL
