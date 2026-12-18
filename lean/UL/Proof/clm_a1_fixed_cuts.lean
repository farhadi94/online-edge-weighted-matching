import UL.Stmt.clm_a1_fixed_cuts
import UL.Stmt.lem_7_1
set_option autoImplicit false

namespace UL

namespace Proof_clm_a1_fixed_cuts_Race2

private lemma tail_bound {x W t : ℝ} {k : ℕ}
    (hx : 0 ≤ x) (hW : 0 ≤ W) (hkx : 1 ≤ (k : ℝ) * x) (ht : 0 < t) :
    1 - t < (k : ℝ) * x + W - max (t - x) 0 := by
  have hx_pos : 0 < x := by
    rcases hx.eq_or_lt with rfl | hpos
    · rw [mul_zero] at hkx
      linarith
    · exact hpos
  rcases le_total t x with htx | hxt
  · rw [max_eq_right (by linarith)]
    linarith
  · rw [max_eq_left (by linarith)]
    linarith

private lemma finite_affine_pos (d c : ℝ) (hc : 0 ≤ c) :
    {y : ℝ | 0 < y ∧ ∃ k : ℕ, y = d - (k : ℝ) * c}.Finite := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · refine (Set.finite_singleton d).subset ?_
    rintro y ⟨_, k, rfl⟩
    simp
  · obtain ⟨N, hN⟩ := exists_nat_gt (d / c)
    refine ((Set.finite_lt_nat N).image (fun k : ℕ => d - (k : ℝ) * c)).subset ?_
    rintro y ⟨hy, k, rfl⟩
    refine ⟨k, ?_, rfl⟩
    have hkd : (k : ℝ) < d / c := (lt_div_iff₀ hc_pos).mpr (by linarith)
    exact Nat.cast_lt.mp (hkd.trans hN)

private lemma eq_left_min_iff {x y z : ℝ} :
    min x (min y z) = x ↔ x ≤ y ∧ x ≤ z := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · linarith [(min_le_right x (min y z)).trans (min_le_left y z)]
    · linarith [(min_le_right x (min y z)).trans (min_le_right y z)]
  · rintro ⟨hxy, hxz⟩
    exact min_eq_left (le_min hxy hxz)

private lemma eq_mid_min_iff {x y z : ℝ} :
    min x (min y z) = y ↔ y ≤ x ∧ y ≤ z := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · linarith [min_le_left x (min y z)]
    · linarith [(min_le_right x (min y z)).trans (min_le_right y z)]
  · rintro ⟨hyx, hyz⟩
    rw [min_eq_left hyz, min_eq_right hyx]

private lemma eq_right_min_iff {x y z : ℝ} :
    min x (min y z) = z ↔ z ≤ x ∧ z ≤ y := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · linarith [min_le_left x (min y z)]
    · linarith [(min_le_right x (min y z)).trans (min_le_left y z)]
  · rintro ⟨hzx, hzy⟩
    rw [min_eq_right hzy, min_eq_right hzx]

private lemma min_sub_right (x y t : ℝ) : min (x - t) (y - t) = min x y - t := by
  rcases le_total x y with h | h
  · rw [min_eq_left (by linarith), min_eq_left h]
  · rw [min_eq_right (by linarith), min_eq_right h]

private lemma affine_const_cmp_iff {a b t₁ t₂ : ℝ} (c₁ c₂ : ℝ)
    (ht₁ : t₁ ∈ Set.Ioo a b) (ht₂ : t₂ ∈ Set.Ioo a b)
    (hsep : c₁ - c₂ ≤ a ∨ b ≤ c₁ - c₂) :
    (c₁ - t₁ ≤ c₂ ↔ c₁ - t₂ ≤ c₂) ∧ (c₂ ≤ c₁ - t₁ ↔ c₂ ≤ c₁ - t₂) := by
  rcases hsep with hle | hge
  · exact ⟨⟨fun _ => by linarith [ht₂.1], fun _ => by linarith [ht₁.1]⟩,
      ⟨fun h => by linarith [ht₁.1], fun h => by linarith [ht₂.1]⟩⟩
  · exact ⟨⟨fun h => by linarith [ht₁.2], fun h => by linarith [ht₂.2]⟩,
      ⟨fun _ => by linarith [ht₂.2], fun _ => by linarith [ht₁.2]⟩⟩

private lemma active_const_of_pairwise {f₁ f₂ f₃ : ℝ → ℝ} {t₁ t₂ : ℝ}
    (h12 : f₁ t₁ ≤ f₂ t₁ ↔ f₁ t₂ ≤ f₂ t₂)
    (h21 : f₂ t₁ ≤ f₁ t₁ ↔ f₂ t₂ ≤ f₁ t₂)
    (h13 : f₁ t₁ ≤ f₃ t₁ ↔ f₁ t₂ ≤ f₃ t₂)
    (h31 : f₃ t₁ ≤ f₁ t₁ ↔ f₃ t₂ ≤ f₁ t₂)
    (h23 : f₂ t₁ ≤ f₃ t₁ ↔ f₂ t₂ ≤ f₃ t₂)
    (h32 : f₃ t₁ ≤ f₂ t₁ ↔ f₃ t₂ ≤ f₂ t₂) :
    (min (f₁ t₁) (min (f₂ t₁) (f₃ t₁)) = f₁ t₁ ↔
      min (f₁ t₂) (min (f₂ t₂) (f₃ t₂)) = f₁ t₂) ∧
    (min (f₁ t₁) (min (f₂ t₁) (f₃ t₁)) = f₂ t₁ ↔
      min (f₁ t₂) (min (f₂ t₂) (f₃ t₂)) = f₂ t₂) ∧
    (min (f₁ t₁) (min (f₂ t₁) (f₃ t₁)) = f₃ t₁ ↔
      min (f₁ t₂) (min (f₂ t₂) (f₃ t₂)) = f₃ t₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_left_min_iff, eq_left_min_iff, h12, h13]
  · rw [eq_mid_min_iff, eq_mid_min_iff, h21, h23]
  · rw [eq_right_min_iff, eq_right_min_iff, h31, h32]

private lemma exists_kstar_of_affine_const {D : ℕ → ℝ → ℝ} {A B : ℕ → ℝ} {a b : ℝ}
    (hD0 : ∀ t, D 0 t = 0)
    (hD : ∀ k : ℕ, 1 ≤ k → ∀ t ∈ Set.Icc a b, D k t = min (A k - t) (B k))
    (hsep : ∀ k : ℕ, 1 ≤ k → A k - B k ≤ a ∨ b ≤ A k - B k)
    (hanti : ∀ k m : ℕ, k ≤ m → A m - B m ≤ A k - B k)
    (hex : ∃ k : ℕ, 1 ≤ k ∧ A k - B k ≤ a) :
    ∃ kstar : ℕ, 1 ≤ kstar ∧
      (∀ k : ℕ, k < kstar → ∃ c : ℝ, ∀ t ∈ Set.Icc a b, D k t = c) ∧
      (∀ k : ℕ, kstar ≤ k → ∃ c : ℝ, ∀ t ∈ Set.Icc a b, D k t = c - t) := by
  classical
  let kstar := Nat.find hex
  have hkstar : 1 ≤ kstar ∧ A kstar - B kstar ≤ a := Nat.find_spec hex
  refine ⟨kstar, hkstar.1, ?_, ?_⟩
  · intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact ⟨0, fun t _ => hD0 t⟩
    · have hk1 : 1 ≤ k := hk_pos
      have hnot : ¬ (1 ≤ k ∧ A k - B k ≤ a) := Nat.find_min hex hk
      have hb : b ≤ A k - B k := by
        rcases hsep k hk1 with hle | hge
        · exact (hnot ⟨hk1, hle⟩).elim
        · exact hge
      refine ⟨B k, fun t ht => ?_⟩
      rw [hD k hk1 t ht, min_eq_right (by linarith [ht.2])]
  · intro k hk
    have hk1 : 1 ≤ k := hkstar.1.trans hk
    have ha : A k - B k ≤ a := (hanti kstar k hk).trans hkstar.2
    refine ⟨A k, fun t ht => ?_⟩
    rw [hD k hk1 t ht, min_eq_left (by linarith [ht.1])]

private lemma exists_nat_mul_ge_one {x : ℝ} (hx : 0 < x) :
    ∃ k : ℕ, 1 ≤ k ∧ 1 ≤ (k : ℝ) * x := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / x)
  have h1 : 1 < (k : ℝ) * x := (div_lt_iff₀ hx).mp hk
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    rw [Nat.cast_zero, zero_mul] at h1
    linarith
  exact ⟨k, hk1, h1.le⟩

theorem main : S_clm_a1_fixed_cuts := by
  intro h H_minus H l m U V α β hh hhHm hHmH _hl _hm hU hV _hα _hβ M D r cuts
  have hhH : h ≤ H := hhHm.trans hHmH
  have hH : 0 ≤ H := hh.trans hhH
  have hM : (0 : ℝ) < M := by norm_num [M]
  have htail : ∀ k : ℕ, 1 ≤ k → 1 ≤ (k : ℝ) * h → ∀ t ∈ Set.Ioc (0 : ℝ) M,
      1 - t < (k : ℝ) * h + U - max (t - h) 0 ∧
      1 - t < (k : ℝ) * H + V - max (t - H) 0 := by
    intro k _hk hkh t ht
    have hkH : 1 ≤ (k : ℝ) * H := hkh.trans (mul_le_mul_of_nonneg_left hhH (Nat.cast_nonneg k))
    exact ⟨tail_bound hh hU hkh ht.1, tail_bound hH hV hkH ht.1⟩
  refine ⟨htail, ?_, ?_⟩
  · -- Part 2: finiteness of `cuts` and strictly increasing partition `pts`.
    have hcuts_fin : cuts.Finite := by
      have h0 : ({h, H_minus, H, (2 : ℝ) / 100, 5 / 100, 8 / 100} : Set ℝ).Finite := by
        simp
      have h1 := finite_affine_pos (1 - U) h hh
      have h2 := finite_affine_pos (1 - V) H hH
      have h3 := finite_affine_pos (h + U - V) (H - h) (sub_nonneg.mpr hhH)
      refine (((h0.union h1).union h2).union h3).subset ?_
      rintro x ⟨hx_ioo, hx⟩
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | ⟨k, _hk, _hkh, hx1 | hx2 | hx3⟩
      · exact Or.inl (Or.inl (Or.inl (by simp)))
      · exact Or.inl (Or.inl (Or.inl (by simp)))
      · exact Or.inl (Or.inl (Or.inl (by simp)))
      · exact Or.inl (Or.inl (Or.inl (by simp)))
      · exact Or.inl (Or.inl (Or.inl (by simp)))
      · exact Or.inl (Or.inl (Or.inl (by simp)))
      · exact Or.inl (Or.inl (Or.inr ⟨hx_ioo.1, k, by linarith⟩))
      · exact Or.inl (Or.inr ⟨hx_ioo.1, k, by linarith⟩)
      · exact Or.inr ⟨hx_ioo.1, k, by linarith⟩
    classical
    let S : Finset ℝ := insert 0 (insert M hcuts_fin.toFinset)
    have h0S : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
    have hMS : M ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self M _)
    have hS_bounds : ∀ y ∈ S, 0 ≤ y ∧ y ≤ M := by
      intro y hy
      simp only [S, Finset.mem_insert, Set.Finite.mem_toFinset] at hy
      rcases hy with rfl | rfl | hyc
      · exact ⟨le_rfl, hM.le⟩
      · exact ⟨hM.le, le_rfl⟩
      · exact ⟨hyc.1.1.le, hyc.1.2.le⟩
    have hcard : 1 < S.card := Finset.one_lt_card.mpr ⟨0, h0S, M, hMS, hM.ne⟩
    let n : ℕ := S.card - 1
    have hn : S.card = n + 1 := by omega
    let pts : Fin (n + 1) ↪o ℝ := S.orderEmbOfFin hn
    have hpts_range : ∀ y, y ∈ S ↔ ∃ i : Fin (n + 1), pts i = y := by
      intro y
      have hr : Set.range pts = (S : Set ℝ) := Finset.range_orderEmbOfFin S hn
      constructor
      · intro hy
        exact (Set.ext_iff.mp hr y).mpr hy
      · rintro ⟨i, rfl⟩
        exact Finset.orderEmbOfFin_mem S hn i
    have hpts0 : pts 0 = 0 := by
      have hge : 0 ≤ pts 0 := (hS_bounds _ (Finset.orderEmbOfFin_mem S hn 0)).1
      obtain ⟨i, hi⟩ := (hpts_range 0).mp h0S
      have hle : pts 0 ≤ 0 := hi ▸ pts.monotone (Fin.zero_le i)
      exact le_antisymm hle hge
    have hptsn : pts (Fin.last n) = M := by
      have hle : pts (Fin.last n) ≤ M := (hS_bounds _ (Finset.orderEmbOfFin_mem S hn _)).2
      obtain ⟨i, hi⟩ := (hpts_range M).mp hMS
      have hge : M ≤ pts (Fin.last n) := hi ▸ pts.monotone (Fin.le_last i)
      exact le_antisymm hle hge
    refine ⟨n, pts, pts.strictMono, hpts0, hptsn, ?_⟩
    intro x
    constructor
    · intro hx
      have hxS : x ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (hcuts_fin.mem_toFinset.mpr hx))
      obtain ⟨i, hi⟩ := (hpts_range x).mp hxS
      refine ⟨i, ?_, ?_, hi⟩
      · by_contra h0
        have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        subst hi0
        linarith [hx.1.1]
      · by_contra hge
        have hin : i = Fin.last n := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
        subst hin
        linarith [hx.1.2]
    · rintro ⟨i, hi0, hin, rfl⟩
      have hgt0 : 0 < pts i := by
        rw [← hpts0]
        exact pts.strictMono (Fin.lt_def.mpr hi0)
      have hltM : pts i < M := by
        rw [← hptsn]
        exact pts.strictMono (Fin.lt_def.mpr (by simpa [Fin.val_last] using hin))
      have hiS : pts i ∈ S := Finset.orderEmbOfFin_mem S hn i
      simp only [S, Finset.mem_insert, Set.Finite.mem_toFinset] at hiS
      rcases hiS with h1 | h2 | h3
      · linarith
      · linarith
      · exact h3
  · -- Part 3: structure on a cut-free interval `(a, b)`.
    intro a b ha hab hb hdisj
    have not_in_Ioo : ∀ x : ℝ, (x ∈ Set.Ioo (0 : ℝ) M → x ∈ cuts) → x ≤ a ∨ b ≤ x := by
      intro x hx
      by_contra hnot
      push_neg at hnot
      exact Set.disjoint_left.mp hdisj ⟨hnot.1, hnot.2⟩ (hx ⟨by linarith, by linarith⟩)
    have sep_2 : (2 : ℝ) / 100 ≤ a ∨ b ≤ 2 / 100 :=
      not_in_Ioo _ fun h0 => ⟨h0, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    have sep_5 : (5 : ℝ) / 100 ≤ a ∨ b ≤ 5 / 100 :=
      not_in_Ioo _ fun h0 => ⟨h0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    have sep_8 : (8 : ℝ) / 100 ≤ a ∨ b ≤ 8 / 100 :=
      not_in_Ioo _ fun h0 => ⟨h0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
    have sep_h : h ≤ a ∨ b ≤ h :=
      not_in_Ioo _ fun h0 => ⟨h0, Or.inl rfl⟩
    have sep_H : H ≤ a ∨ b ≤ H :=
      not_in_Ioo _ fun h0 => ⟨h0, Or.inr (Or.inr (Or.inl rfl))⟩
    have sep_k1 : ∀ k : ℕ, 1 ≤ k → (k : ℝ) * h < 1 →
        1 - (k : ℝ) * h - U ≤ a ∨ b ≤ 1 - (k : ℝ) * h - U := fun k hk hkh =>
      not_in_Ioo _ fun h0 => ⟨h0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨k, hk, hkh, Or.inl rfl⟩)))))⟩
    have sep_k2 : ∀ k : ℕ, 1 ≤ k → (k : ℝ) * h < 1 →
        1 - (k : ℝ) * H - V ≤ a ∨ b ≤ 1 - (k : ℝ) * H - V := fun k hk hkh =>
      not_in_Ioo _ fun h0 => ⟨h0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨k, hk, hkh, Or.inr (Or.inl rfl)⟩)))))⟩
    have sep_k3 : ∀ k : ℕ, 1 ≤ k → (k : ℝ) * h < 1 →
        ((k : ℝ) + 1) * h + U - (k : ℝ) * H - V ≤ a ∨
          b ≤ ((k : ℝ) + 1) * h + U - (k : ℝ) * H - V := fun k hk hkh =>
      not_in_Ioo _ fun h0 => ⟨h0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨k, hk, hkh, Or.inr (Or.inr rfl)⟩)))))⟩
    -- 3a: smoothing-rule bands.
    have hsmooth : b ≤ 2 / 100 ∨ (2 / 100 ≤ a ∧ b ≤ 5 / 100) ∨
        (5 / 100 ≤ a ∧ b ≤ 8 / 100) ∨ 8 / 100 ≤ a := by
      rcases sep_2 with h2a | hb2
      · rcases sep_5 with h5a | hb5
        · rcases sep_8 with h8a | hb8
          · exact Or.inr (Or.inr (Or.inr h8a))
          · exact Or.inr (Or.inr (Or.inl ⟨h5a, hb8⟩))
        · exact Or.inr (Or.inl ⟨h2a, hb5⟩)
      · exact Or.inl hb2
    -- 3c: three regimes.
    have hregime : b ≤ h ∨ (h ≤ a ∧ b ≤ H) ∨ H ≤ a := by
      rcases sep_h with hha | hbh
      · rcases sep_H with hHa | hbH
        · exact Or.inr (Or.inr hHa)
        · exact Or.inr (Or.inl ⟨hha, hbH⟩)
      · exact Or.inl hbh
    -- 3b: active-term constancy on `(a, b)`.
    have hactive : ∀ k : ℕ, 1 ≤ k → ∀ t₁ ∈ Set.Ioo a b, ∀ t₂ ∈ Set.Ioo a b,
        (D k t₁ = 1 - t₁ ↔ D k t₂ = 1 - t₂) ∧
        (D k t₁ = (k : ℝ) * h + U - max (t₁ - h) 0 ↔
          D k t₂ = (k : ℝ) * h + U - max (t₂ - h) 0) ∧
        (D k t₁ = (k : ℝ) * H + V - max (t₁ - H) 0 ↔
          D k t₂ = (k : ℝ) * H + V - max (t₂ - H) 0) := by
      intro k hk t₁ ht₁ t₂ ht₂
      have hk0 : k ≠ 0 := by omega
      simp only [D, if_neg hk0]
      rcases lt_or_ge ((k : ℝ) * h) 1 with hkh | hkh
      · rcases hregime with hbh | ⟨hha, hbH⟩ | hHa
        · have m1h : max (t₁ - h) 0 = 0 := max_eq_right (by linarith [ht₁.2])
          have m2h : max (t₂ - h) 0 = 0 := max_eq_right (by linarith [ht₂.2])
          have m1H : max (t₁ - H) 0 = 0 := max_eq_right (by linarith [ht₁.2])
          have m2H : max (t₂ - H) 0 = 0 := max_eq_right (by linarith [ht₂.2])
          simp only [m1h, m2h, m1H, m2H, sub_zero]
          have c12 := affine_const_cmp_iff 1 ((k : ℝ) * h + U) ht₁ ht₂
            (by rcases sep_k1 k hk hkh with hs | hs <;> [left; right] <;> linarith)
          have c13 := affine_const_cmp_iff 1 ((k : ℝ) * H + V) ht₁ ht₂
            (by rcases sep_k2 k hk hkh with hs | hs <;> [left; right] <;> linarith)
          exact active_const_of_pairwise
            (f₁ := fun t => 1 - t)
            (f₂ := fun _ => (k : ℝ) * h + U)
            (f₃ := fun _ => (k : ℝ) * H + V)
            c12.1 c12.2 c13.1 c13.2 Iff.rfl Iff.rfl
        · have m1h : max (t₁ - h) 0 = t₁ - h := max_eq_left (by linarith [ht₁.1])
          have m2h : max (t₂ - h) 0 = t₂ - h := max_eq_left (by linarith [ht₂.1])
          have m1H : max (t₁ - H) 0 = 0 := max_eq_right (by linarith [ht₁.2])
          have m2H : max (t₂ - H) 0 = 0 := max_eq_right (by linarith [ht₂.2])
          have e1 : (k : ℝ) * h + U - (t₁ - h) = ((k : ℝ) + 1) * h + U - t₁ := by ring
          have e2 : (k : ℝ) * h + U - (t₂ - h) = ((k : ℝ) + 1) * h + U - t₂ := by ring
          simp only [m1h, m2h, m1H, m2H, sub_zero, e1, e2]
          have c13 := affine_const_cmp_iff 1 ((k : ℝ) * H + V) ht₁ ht₂
            (by rcases sep_k2 k hk hkh with hs | hs <;> [left; right] <;> linarith)
          have c23 := affine_const_cmp_iff (((k : ℝ) + 1) * h + U) ((k : ℝ) * H + V) ht₁ ht₂
            (by rcases sep_k3 k hk hkh with hs | hs <;> [left; right] <;> linarith)
          exact active_const_of_pairwise
            (f₁ := fun t => 1 - t)
            (f₂ := fun t => ((k : ℝ) + 1) * h + U - t)
            (f₃ := fun _ => (k : ℝ) * H + V)
            ⟨fun hle => by linarith, fun hle => by linarith⟩
            ⟨fun hle => by linarith, fun hle => by linarith⟩
            c13.1 c13.2 c23.1 c23.2
        · have m1h : max (t₁ - h) 0 = t₁ - h := max_eq_left (by linarith [ht₁.1])
          have m2h : max (t₂ - h) 0 = t₂ - h := max_eq_left (by linarith [ht₂.1])
          have m1H : max (t₁ - H) 0 = t₁ - H := max_eq_left (by linarith [ht₁.1])
          have m2H : max (t₂ - H) 0 = t₂ - H := max_eq_left (by linarith [ht₂.1])
          simp only [m1h, m2h, m1H, m2H]
          exact active_const_of_pairwise
            (f₁ := fun t => 1 - t)
            (f₂ := fun t => (k : ℝ) * h + U - (t - h))
            (f₃ := fun t => (k : ℝ) * H + V - (t - H))
            ⟨fun hle => by linarith, fun hle => by linarith⟩
            ⟨fun hle => by linarith, fun hle => by linarith⟩
            ⟨fun hle => by linarith, fun hle => by linarith⟩
            ⟨fun hle => by linarith, fun hle => by linarith⟩
            ⟨fun hle => by linarith, fun hle => by linarith⟩
            ⟨fun hle => by linarith, fun hle => by linarith⟩
      · have p1 := htail k hk hkh t₁ ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
        have p2 := htail k hk hkh t₂ ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
        simp only [eq_left_min_iff, eq_mid_min_iff, eq_right_min_iff]
        exact ⟨⟨fun _ => ⟨p2.1.le, p2.2.le⟩, fun _ => ⟨p1.1.le, p1.2.le⟩⟩,
          ⟨fun hle => by linarith [hle.1], fun hle => by linarith [hle.1]⟩,
          ⟨fun hle => by linarith [hle.1], fun hle => by linarith [hle.1]⟩⟩
    -- 3c (full statement).
    have hregime_full :
        (b ≤ h ∧
          (∀ k : ℕ, 1 ≤ k → ∀ t ∈ Set.Icc a b,
            (k : ℝ) * h + U - max (t - h) 0 = (k : ℝ) * h + U ∧
            (k : ℝ) * H + V - max (t - H) 0 = (k : ℝ) * H + V)) ∨
        ((h ≤ a ∧ b ≤ H) ∧
          (∀ k : ℕ, 1 ≤ k → ∀ t ∈ Set.Icc a b,
            (k : ℝ) * h + U - max (t - h) 0 = ((k : ℝ) + 1) * h + U - t ∧
            (k : ℝ) * H + V - max (t - H) 0 = (k : ℝ) * H + V)) ∨
        (H ≤ a ∧
          (∀ k : ℕ, 1 ≤ k → ∀ t ∈ Set.Icc a b,
            (k : ℝ) * h + U - max (t - h) 0 = ((k : ℝ) + 1) * h + U - t ∧
            (k : ℝ) * H + V - max (t - H) 0 = ((k : ℝ) + 1) * H + V - t)) := by
      rcases hregime with hbh | ⟨hha, hbH⟩ | hHa
      · refine Or.inl ⟨hbh, fun k _ t ht => ?_⟩
        rw [max_eq_right (by linarith [ht.2]), max_eq_right (by linarith [ht.2])]
        constructor <;> ring
      · refine Or.inr (Or.inl ⟨⟨hha, hbH⟩, fun k _ t ht => ?_⟩)
        rw [max_eq_left (by linarith [ht.1]), max_eq_right (by linarith [ht.2])]
        constructor <;> ring
      · refine Or.inr (Or.inr ⟨hHa, fun k _ t ht => ?_⟩)
        rw [max_eq_left (by linarith [ht.1]), max_eq_left (by linarith [ht.1])]
        constructor <;> ring
    -- 3d: existence of `kstar`.
    have hkstar_ex : ∃ kstar : ℕ, 1 ≤ kstar ∧
        (∀ k : ℕ, k < kstar → ∃ c : ℝ, ∀ t ∈ Set.Icc a b, D k t = c) ∧
        (∀ k : ℕ, kstar ≤ k → ∃ c : ℝ, ∀ t ∈ Set.Icc a b, D k t = c - t) := by
      rcases hregime with hbh | ⟨hha, hbH⟩ | hHa
      · have hh_pos : 0 < h := by linarith
        refine exists_kstar_of_affine_const (D := D)
          (A := fun _ => (1 : ℝ))
          (B := fun k => min ((k : ℝ) * h + U) ((k : ℝ) * H + V))
          (fun _ => rfl) ?_ ?_ ?_ ?_
        · intro k hk t ht
          simp only [D, if_neg (by omega : k ≠ 0)]
          rw [max_eq_right (by linarith [ht.2]), max_eq_right (by linarith [ht.2]),
            sub_zero, sub_zero]
        · intro k hk
          dsimp only
          rcases lt_or_ge ((k : ℝ) * h) 1 with hkh | hkh
          · rcases sep_k1 k hk hkh with s1 | s1
            · rcases sep_k2 k hk hkh with s2 | s2
              · left
                rcases le_total ((k : ℝ) * h + U) ((k : ℝ) * H + V) with hle | hle
                · rw [min_eq_left hle]; linarith
                · rw [min_eq_right hle]; linarith
              · right; linarith [min_le_right ((k : ℝ) * h + U) ((k : ℝ) * H + V)]
            · right; linarith [min_le_left ((k : ℝ) * h + U) ((k : ℝ) * H + V)]
          · left
            have hkH : 1 ≤ (k : ℝ) * H := hkh.trans (mul_le_mul_of_nonneg_left hhH (Nat.cast_nonneg k))
            rcases le_total ((k : ℝ) * h + U) ((k : ℝ) * H + V) with hle | hle
            · rw [min_eq_left hle]; linarith
            · rw [min_eq_right hle]; linarith
        · intro k k' hkk'
          dsimp only
          have hkk'_r : (k : ℝ) ≤ (k' : ℝ) := Nat.cast_le.mpr hkk'
          have h1 : (k : ℝ) * h + U ≤ (k' : ℝ) * h + U := by nlinarith
          have h2 : (k : ℝ) * H + V ≤ (k' : ℝ) * H + V := by nlinarith
          have hmin : min ((k : ℝ) * h + U) ((k : ℝ) * H + V) ≤
              min ((k' : ℝ) * h + U) ((k' : ℝ) * H + V) :=
            le_min ((min_le_left _ _).trans h1) ((min_le_right _ _).trans h2)
          linarith
        · obtain ⟨k, hk1, hkh⟩ := exists_nat_mul_ge_one hh_pos
          refine ⟨k, hk1, ?_⟩
          dsimp only
          have hkH : 1 ≤ (k : ℝ) * H := hkh.trans (mul_le_mul_of_nonneg_left hhH (Nat.cast_nonneg k))
          rcases le_total ((k : ℝ) * h + U) ((k : ℝ) * H + V) with hle | hle
          · rw [min_eq_left hle]; linarith
          · rw [min_eq_right hle]; linarith
      · have hH_pos : 0 < H := by linarith
        refine exists_kstar_of_affine_const (D := D)
          (A := fun k => min 1 (((k : ℝ) + 1) * h + U))
          (B := fun k => (k : ℝ) * H + V)
          (fun _ => rfl) ?_ ?_ ?_ ?_
        · intro k hk t ht
          simp only [D, if_neg (by omega : k ≠ 0)]
          rw [max_eq_left (by linarith [ht.1]), max_eq_right (by linarith [ht.2]), sub_zero]
          have heq : (k : ℝ) * h + U - (t - h) = ((k : ℝ) + 1) * h + U - t := by ring
          rw [heq, ← min_assoc, min_sub_right]
        · intro k hk
          dsimp only
          rcases lt_or_ge ((k : ℝ) * h) 1 with hkh | hkh
          · rcases sep_k2 k hk hkh with s2 | s2
            · left; linarith [min_le_left (1 : ℝ) (((k : ℝ) + 1) * h + U)]
            · rcases sep_k3 k hk hkh with s3 | s3
              · left; linarith [min_le_right (1 : ℝ) (((k : ℝ) + 1) * h + U)]
              · right
                rcases le_total (1 : ℝ) (((k : ℝ) + 1) * h + U) with hle | hle
                · rw [min_eq_left hle]; linarith
                · rw [min_eq_right hle]; linarith
          · left
            have hkH : 1 ≤ (k : ℝ) * H := hkh.trans (mul_le_mul_of_nonneg_left hhH (Nat.cast_nonneg k))
            linarith [min_le_left (1 : ℝ) (((k : ℝ) + 1) * h + U)]
        · intro k k' hkk'
          dsimp only
          have hkk'_r : (k : ℝ) ≤ (k' : ℝ) := Nat.cast_le.mpr hkk'
          have h1 : 1 - ((k' : ℝ) * H + V) ≤ 1 - ((k : ℝ) * H + V) := by nlinarith
          have h2 : ((k' : ℝ) + 1) * h + U - ((k' : ℝ) * H + V) ≤
              ((k : ℝ) + 1) * h + U - ((k : ℝ) * H + V) := by nlinarith
          rcases le_total (1 : ℝ) (((k : ℝ) + 1) * h + U) with hle | hle
          · rw [min_eq_left hle]
            linarith [min_le_left (1 : ℝ) (((k' : ℝ) + 1) * h + U)]
          · rw [min_eq_right hle]
            linarith [min_le_right (1 : ℝ) (((k' : ℝ) + 1) * h + U)]
        · obtain ⟨k, hk1, hkH⟩ := exists_nat_mul_ge_one hH_pos
          refine ⟨k, hk1, ?_⟩
          linarith [min_le_left (1 : ℝ) (((k : ℝ) + 1) * h + U)]
      · refine ⟨1, le_rfl, ?_, ?_⟩
        · intro k hk
          have hk0 : k = 0 := by omega
          subst hk0
          exact ⟨0, fun _ _ => rfl⟩
        · intro k hk
          refine ⟨min 1 (min (((k : ℝ) + 1) * h + U) (((k : ℝ) + 1) * H + V)), fun t ht => ?_⟩
          simp only [D, if_neg (by omega : k ≠ 0)]
          rw [max_eq_left (by linarith [ht.1]), max_eq_left (by linarith [ht.1])]
          have e1 : (k : ℝ) * h + U - (t - h) = ((k : ℝ) + 1) * h + U - t := by ring
          have e2 : (k : ℝ) * H + V - (t - H) = ((k : ℝ) + 1) * H + V - t := by ring
          rw [e1, e2, min_sub_right, min_sub_right]
    -- 3e: existence and uniqueness of `k₁`.
    have hrival : ∃ k₁ : ℕ, 1 ≤ k₁ ∧
        (∃ c₀ : ℝ, ∀ t ∈ Set.Icc a b, r k₁ t = c₀ - t) ∧
        -- Note: requires parens around `((∃ c₀ : ℝ, ...) ↔ k = k₁)` in `UL/Stmt/clm_a1_fixed_cuts.lean:57`.
        (∀ k : ℕ, 1 ≤ k → ((∃ c₀ : ℝ, ∀ t ∈ Set.Icc a b, r k t = c₀ - t) ↔ k = k₁)) ∧
        (∀ k : ℕ, 1 ≤ k → k ≠ k₁ → ∃ c : ℝ, ∀ t ∈ Set.Icc a b, r k t = c) := by
      obtain ⟨kstar, hkstar1, hlt, hge⟩ := hkstar_ex
      have hslope : ∃ c₀ : ℝ, ∀ t ∈ Set.Icc a b, r kstar t = c₀ - t := by
        obtain ⟨c1, hc1⟩ := hlt (kstar - 1) (by omega)
        obtain ⟨c2, hc2⟩ := hge kstar le_rfl
        refine ⟨c2 - c1, fun t ht => ?_⟩
        dsimp only [r]
        rw [hc1 t ht, hc2 t ht]
        ring
      have hconst : ∀ k : ℕ, 1 ≤ k → k ≠ kstar → ∃ c : ℝ, ∀ t ∈ Set.Icc a b, r k t = c := by
        intro k hk hne
        rcases lt_or_gt_of_ne hne with hlt_k | hgt_k
        · obtain ⟨c1, hc1⟩ := hlt (k - 1) (by omega)
          obtain ⟨c2, hc2⟩ := hlt k hlt_k
          refine ⟨c2 - c1, fun t ht => ?_⟩
          dsimp only [r]
          rw [hc1 t ht, hc2 t ht]
        · obtain ⟨c1, hc1⟩ := hge (k - 1) (by omega)
          obtain ⟨c2, hc2⟩ := hge k hgt_k.le
          refine ⟨c2 - c1, fun t ht => ?_⟩
          dsimp only [r]
          rw [hc1 t ht, hc2 t ht]
          ring
      refine ⟨kstar, hkstar1, hslope, ?_, hconst⟩
      intro k hk
      constructor
      · rintro ⟨c₀, hc₀⟩
        by_contra hne
        obtain ⟨c, hc⟩ := hconst k hk hne
        have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
        have hb_mem : b ∈ Set.Icc a b := ⟨hab.le, le_rfl⟩
        linarith [hc₀ a ha_mem, hc a ha_mem, hc₀ b hb_mem, hc b hb_mem]
      · rintro rfl
        exact hslope
    exact ⟨hsmooth, hactive, hregime_full, hkstar_ex, hrival⟩

end Proof_clm_a1_fixed_cuts_Race2

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_a1_fixed_cuts (h_lem_7_1 : S_lem_7_1) : S_clm_a1_fixed_cuts := by
  let _ := h_lem_7_1
  exact Proof_clm_a1_fixed_cuts_Race2.main

end UL
