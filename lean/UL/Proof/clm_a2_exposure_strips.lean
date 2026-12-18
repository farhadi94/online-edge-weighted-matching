import UL.Stmt.clm_a2_exposure_strips
set_option autoImplicit false

namespace UL

namespace ClmA2ExposureStrips

section Helpers

private lemma exposureKnotsQ_strictMono : StrictMono exposureKnotsQ := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> norm_num [exposureKnotsQ]

private lemma exposureKnot_strictMono : StrictMono exposureKnot :=
  fun _ _ hij => Rat.cast_lt.mpr (exposureKnotsQ_strictMono hij)

private lemma exposureKnot_mono : Monotone exposureKnot :=
  exposureKnot_strictMono.monotone

private lemma exposureKnot_zero : exposureKnot 0 = 0 := by
  simp [exposureKnot, exposureKnotsQ]

private lemma exposureKnot_eleven : exposureKnot 11 = maxExposure := rfl

private lemma exposureKnot_nonneg (m : Fin 12) : 0 ≤ exposureKnot m := by
  rw [← exposureKnot_zero]
  exact exposureKnot_mono (Fin.zero_le m)

private lemma exposureKnot_le_max (m : Fin 12) : exposureKnot m ≤ maxExposure := by
  rw [← exposureKnot_eleven]
  exact exposureKnot_mono (Fin.le_last m)

private lemma maxExposure_pos : (0 : ℝ) < maxExposure := by
  norm_num [maxExposure, maxExposureQ, exposureKnotsQ]

private lemma exposureInterp_eq_affine_on_Icc (g : Fin 12 → ℝ) (j : Fin 11) {q : ℝ}
    (hq₀ : exposureKnot j.castSucc ≤ q) (hq₁ : q ≤ exposureKnot j.succ) :
    exposureInterp g q =
      (1 - (q - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc)) *
          g j.castSucc +
        ((q - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc)) *
          g j.succ := by
  have hdiff : exposureKnot j.succ - exposureKnot j.castSucc ≠ 0 :=
    sub_ne_zero.mpr (exposureKnot_strictMono Fin.castSucc_lt_succ).ne'
  unfold exposureInterp
  split_ifs with h0 h11
  · have hj0 : exposureKnot j.castSucc = exposureKnot 0 :=
      le_antisymm (hq₀.trans h0) (exposureKnot_mono (Fin.zero_le _))
    have hqeq : q = exposureKnot 0 := le_antisymm h0 (hj0 ▸ hq₀)
    have hjcast : j.castSucc = 0 := exposureKnot_strictMono.injective hj0
    rw [hqeq, hjcast, sub_self, zero_div, sub_zero, zero_mul, one_mul, add_zero]
  · have hj11 : exposureKnot j.succ = exposureKnot 11 :=
      le_antisymm (exposureKnot_mono (Fin.le_last _)) (h11.trans hq₁)
    have hqeq : q = exposureKnot 11 := le_antisymm (hq₁.trans (exposureKnot_mono (Fin.le_last _))) h11
    have hjsucc : j.succ = 11 := exposureKnot_strictMono.injective hj11
    rw [hqeq, ← hj11, div_self hdiff, sub_self, zero_mul, one_mul, zero_add, hjsucc]
  · rcases lt_or_eq_of_le hq₁ with hq_lt | hq_eq
    · rw [Finset.sum_eq_single j]
      · simp [hq₀, hq_lt]
      · intro i _ hij
        rw [if_neg]
        rintro ⟨hi₀, hi₁⟩
        rcases lt_or_gt_of_ne hij with h | h
        · have hle : i.succ ≤ j.castSucc := by
            rw [Fin.le_def]; exact h
          linarith [exposureKnot_mono hle]
        · have hle : j.succ ≤ i.castSucc := by
            rw [Fin.le_def]; exact h
          linarith [exposureKnot_mono hle]
      · intro h; exact absurd (Finset.mem_univ j) h
    · have hj_ne : j.succ ≠ 11 := by
        intro heq
        apply h11
        rw [hq_eq, heq]
      have hj_lt : (j : ℕ) + 1 < 11 := by
        have h1 : (j.succ : ℕ) ≠ 11 := fun heq => hj_ne (Fin.ext heq)
        have h2 : (j : ℕ) < 11 := j.isLt
        simp only [Fin.val_succ] at h1
        omega
      let i : Fin 11 := ⟨j.val + 1, hj_lt⟩
      have hicast : i.castSucc = j.succ := Fin.ext rfl
      rw [Finset.sum_eq_single i]
      · have hi₀ : exposureKnot i.castSucc ≤ q := by rw [hicast, hq_eq]
        have hi₁ : q < exposureKnot i.succ := by
          rw [hq_eq, ← hicast]
          exact exposureKnot_strictMono Fin.castSucc_lt_succ
        have hlhs : (if exposureKnot i.castSucc ≤ q ∧ q < exposureKnot i.succ then
            let t := (q - exposureKnot i.castSucc) / (exposureKnot i.succ - exposureKnot i.castSucc)
            (1 - t) * g i.castSucc + t * g i.succ else 0) = g j.succ := by
          rw [if_pos ⟨hi₀, hi₁⟩]
          dsimp only
          rw [hq_eq, ← hicast, sub_self, zero_div]
          ring
        rw [hlhs, hq_eq, div_self hdiff]
        ring
      · intro i' _ hi'i
        rw [if_neg]
        rintro ⟨hi'₀, hi'₁⟩
        rcases lt_or_gt_of_ne hi'i with h | h
        · have hle : i'.succ ≤ i.castSucc := by
            rw [Fin.le_def]; exact h
          have hle2 : exposureKnot i'.succ ≤ q := by
            rw [hq_eq, ← hicast]; exact exposureKnot_mono hle
          linarith
        · have hle : i.succ ≤ i'.castSucc := by
            rw [Fin.le_def]; exact h
          have hlt : q < exposureKnot i.succ := by
            rw [hq_eq, ← hicast]; exact exposureKnot_strictMono Fin.castSucc_lt_succ
          linarith [exposureKnot_mono hle]
      · intro h; exact absurd (Finset.mem_univ i) h

private lemma isBilinearOnUnitSquare_const (c : ℝ) :
    IsBilinearOnUnitSquare (fun _ _ => c) :=
  ⟨c, 0, 0, 0, fun _ _ _ _ => by ring⟩

private lemma isBilinearOnUnitSquare_congr_on {f g : ℝ → ℝ → ℝ}
    (hf : IsBilinearOnUnitSquare f)
    (h : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1, g lam xi = f lam xi) :
    IsBilinearOnUnitSquare g := by
  rcases hf with ⟨c₀₀, c₁₀, c₀₁, c₁₁, hfc⟩
  exact ⟨c₀₀, c₁₀, c₀₁, c₁₁, fun lam hlam xi hxi => (h lam hlam xi hxi).trans (hfc lam hlam xi hxi)⟩

private lemma isBilinearOnUnitSquare_affine_comp {f : ℝ → ℝ → ℝ}
    (hf : IsBilinearOnUnitSquare f) (a b : ℝ) :
    IsBilinearOnUnitSquare (fun lam xi => a * f lam xi + b) := by
  rcases hf with ⟨c₀₀, c₁₀, c₀₁, c₁₁, hfc⟩
  refine ⟨a * c₀₀ + b, a * c₁₀, a * c₀₁, a * c₁₁, fun lam hlam xi hxi => ?_⟩
  dsimp only
  rw [hfc lam hlam xi hxi]
  ring

private lemma isBilinearOnUnitSquare_add {f g : ℝ → ℝ → ℝ}
    (hf : IsBilinearOnUnitSquare f) (hg : IsBilinearOnUnitSquare g) :
    IsBilinearOnUnitSquare (fun lam xi => f lam xi + g lam xi) := by
  rcases hf with ⟨a₀₀, a₁₀, a₀₁, a₁₁, hfa⟩
  rcases hg with ⟨b₀₀, b₁₀, b₀₁, b₁₁, hgb⟩
  refine ⟨a₀₀ + b₀₀, a₁₀ + b₁₀, a₀₁ + b₀₁, a₁₁ + b₁₁, fun lam hlam xi hxi => ?_⟩
  dsimp only
  rw [hfa lam hlam xi hxi, hgb lam hlam xi hxi]
  ring

private lemma discrete_ivt : ∀ (n : ℕ) (P Q : Fin (n + 2) → Prop),
    P 0 → Q (Fin.last (n + 1)) → (∀ m, P m ∨ Q m) →
    ∃ j : Fin (n + 1), P j.castSucc ∧ Q j.succ
  | 0, P, Q, hP0, hQlast, _ => ⟨0, hP0, hQlast⟩
  | n + 1, P, Q, hP0, hQlast, hPQ => by
    rcases hPQ 1 with hP1 | hQ1
    · obtain ⟨j, hjP, hjQ⟩ :=
        discrete_ivt n (fun m => P m.succ) (fun m => Q m.succ) hP1 hQlast (fun m => hPQ m.succ)
      refine ⟨j.succ, ?_, hjQ⟩
      simpa only [Fin.castSucc_succ] using hjP
    · exact ⟨0, hP0, hQ1⟩

private lemma partition_interval : ∀ (n : ℕ) (f : Fin (n + 2) → ℝ) (q : ℝ),
    (∀ k : Fin (n + 1), f k.castSucc ≤ f k.succ) →
    f 0 ≤ q → q ≤ f (Fin.last (n + 1)) →
    ∃ k : Fin (n + 1), f k.castSucc ≤ q ∧ q ≤ f k.succ
  | 0, f, q, _, h0, h1 => ⟨0, h0, h1⟩
  | n + 1, f, q, hmono, h0, h1 => by
    rcases le_or_gt q (f (Fin.last (n + 1)).castSucc) with hle | hgt
    · obtain ⟨k, hk0, hk1⟩ :=
        partition_interval n (fun i => f i.castSucc) q
          (fun i => by simpa only [Fin.castSucc_succ] using hmono i.castSucc) h0 hle
      exact ⟨k.castSucc, hk0, by simpa only [Fin.castSucc_succ] using hk1⟩
    · exact ⟨Fin.last (n + 1), hgt.le, h1⟩

private lemma exposureInterp_bilinear_of_noncrossing (f : ℝ → ℝ → ℝ)
    (hbil : IsBilinearOnUnitSquare f)
    (hrange : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1, f lam xi ∈ Set.Icc (0 : ℝ) maxExposure)
    (hnc : ∀ m : Fin 12,
      (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1, exposureKnot m ≤ f lam xi) ∨
      (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1, f lam xi ≤ exposureKnot m))
    (g : Fin 12 → ℝ) :
    IsBilinearOnUnitSquare (fun lam xi => exposureInterp g (f lam xi)) := by
  let P : Fin 12 → Prop := fun m =>
    ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1, exposureKnot m ≤ f lam xi
  let Q : Fin 12 → Prop := fun m =>
    ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1, f lam xi ≤ exposureKnot m
  have hP0 : P 0 := fun lam hlam xi hxi => by
    rw [exposureKnot_zero]; exact (hrange lam hlam xi hxi).1
  have hQ11 : Q (Fin.last 11) := fun lam hlam xi hxi => by
    exact (hrange lam hlam xi hxi).2.trans (exposureKnot_eleven ▸ le_rfl)
  obtain ⟨j, hjP, hjQ⟩ := discrete_ivt 10 P Q hP0 hQ11 hnc
  let d := exposureKnot j.succ - exposureKnot j.castSucc
  have hd : d ≠ 0 := sub_ne_zero.mpr (exposureKnot_strictMono Fin.castSucc_lt_succ).ne'
  let a := (g j.succ - g j.castSucc) / d
  let b := g j.castSucc - a * exposureKnot j.castSucc
  refine isBilinearOnUnitSquare_congr_on (isBilinearOnUnitSquare_affine_comp hbil a b) ?_
  intro lam hlam xi hxi
  rw [exposureInterp_eq_affine_on_Icc g j (hjP lam hlam xi hxi) (hjQ lam hlam xi hxi)]
  dsimp only [a, b, d]
  field_simp
  ring

private def cutsQ : Finset ℚ :=
  (((Finset.univ : Finset (Fin 12 × Fin 12)).filter (fun p => p.1 < p.2)).image
    (fun p => exposureKnotsQ p.2 - exposureKnotsQ p.1)).filter
    (fun x => 0 < x ∧ x < maxExposureQ)

private lemma mem_exposureCuts_iff_mem_cutsQ (x : ℝ) :
    x ∈ exposureCuts ↔ ∃ q ∈ cutsQ, (q : ℝ) = x := by
  constructor
  · rintro ⟨⟨hx0, hxQ⟩, i, j, hij, rfl⟩
    refine ⟨exposureKnotsQ j - exposureKnotsQ i, ?_, by push_cast; rfl⟩
    rw [cutsQ, Finset.mem_filter]
    refine ⟨Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩, ?_⟩
    constructor
    · exact Rat.cast_lt (K := ℝ).mp (by push_cast; exact hx0)
    · exact Rat.cast_lt (K := ℝ).mp (by push_cast; exact hxQ)
  · rintro ⟨q, hq, rfl⟩
    rw [cutsQ, Finset.mem_filter, Finset.mem_image] at hq
    rcases hq with ⟨⟨⟨i, j⟩, hij, rfl⟩, hq0, hqQ⟩
    rw [Finset.mem_filter] at hij
    refine ⟨⟨?_, ?_⟩, i, j, hij.2, by push_cast; rfl⟩
    · simpa using (Rat.cast_lt (K := ℝ).mpr hq0)
    · simpa [maxExposure] using (Rat.cast_lt (K := ℝ).mpr hqQ)

private lemma part0_cuts_partition :
    ∃ (M : ℕ) (tPts : Fin (M + 1) → ℝ),
      StrictMono tPts ∧
      tPts 0 = 0 ∧
      tPts (Fin.last M) = maxExposure ∧
      (∀ x : ℝ, x ∈ exposureCuts ↔
        ∃ k : Fin (M + 1), 0 < (k : ℕ) ∧ (k : ℕ) < M ∧ tPts k = x) ∧
      (∀ k : Fin M,
        Disjoint (Set.Ioo (tPts k.castSucc) (tPts k.succ)) exposureCuts) := by
  let allPtsQ : Finset ℚ := insert 0 (insert maxExposureQ cutsQ)
  have h0mem : (0 : ℚ) ∈ allPtsQ := Finset.mem_insert_self _ _
  have hQmem : maxExposureQ ∈ allPtsQ := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h0ltQ : (0 : ℚ) < maxExposureQ := by
    exact Rat.cast_lt (K := ℝ).mp (by simpa [maxExposure] using maxExposure_pos)
  have hcard1 : 1 < allPtsQ.card :=
    Finset.one_lt_card.mpr ⟨0, h0mem, maxExposureQ, hQmem, h0ltQ.ne⟩
  let M : ℕ := allPtsQ.card - 1
  have hM : allPtsQ.card = M + 1 := by omega
  have hMpos : 0 < M := by omega
  let emb := allPtsQ.orderEmbOfFin hM
  let tPts : Fin (M + 1) → ℝ := fun k => (emb k : ℝ)
  have hStrict : StrictMono tPts := fun i j hij => Rat.cast_lt.mpr (emb.strictMono hij)
  have hAllBounds : ∀ q ∈ allPtsQ, 0 ≤ q ∧ q ≤ maxExposureQ := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact ⟨le_rfl, h0ltQ.le⟩
    · rcases Finset.mem_insert.mp hq' with rfl | hq''
      · exact ⟨h0ltQ.le, le_rfl⟩
      · rw [cutsQ, Finset.mem_filter] at hq''
        exact ⟨hq''.2.1.le, hq''.2.2.le⟩
  have h0eq : tPts 0 = 0 := by
    have hz : (0 : Fin (M + 1)) = ⟨0, Nat.succ_pos M⟩ := rfl
    have hemb0 : emb ⟨0, Nat.succ_pos M⟩ = allPtsQ.min' ⟨0, h0mem⟩ :=
      Finset.orderEmbOfFin_zero hM (Nat.succ_pos M)
    have hmin : allPtsQ.min' ⟨0, h0mem⟩ = 0 :=
      le_antisymm (Finset.min'_le _ _ h0mem)
        (Finset.le_min' _ _ _ fun q hq => (hAllBounds q hq).1)
    simp only [tPts, hz, hemb0, hmin, Rat.cast_zero]
  have hMeq : tPts (Fin.last M) = maxExposure := by
    have hl : Fin.last M = ⟨(M + 1) - 1, Nat.sub_lt (Nat.succ_pos M) (Nat.succ_pos 0)⟩ :=
      Fin.ext (by simp)
    have hembM : emb ⟨(M + 1) - 1, Nat.sub_lt (Nat.succ_pos M) (Nat.succ_pos 0)⟩ =
        allPtsQ.max' ⟨maxExposureQ, hQmem⟩ :=
      Finset.orderEmbOfFin_last hM (Nat.succ_pos M)
    have hmax : allPtsQ.max' ⟨maxExposureQ, hQmem⟩ = maxExposureQ :=
      le_antisymm (Finset.max'_le _ _ _ fun q hq => (hAllBounds q hq).2)
        (Finset.le_max' _ _ hQmem)
    simp only [tPts, hl, hembM, hmax, maxExposure]
  refine ⟨M, tPts, hStrict, h0eq, hMeq, ?_, ?_⟩
  · intro x
    rw [mem_exposureCuts_iff_mem_cutsQ]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hqall : q ∈ allPtsQ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq)
      have hqrange : q ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]
        exact hqall
      rcases hqrange with ⟨k, hk⟩
      have hqbounds : 0 < q ∧ q < maxExposureQ := (Finset.mem_filter.mp hq).2
      have hk0 : k ≠ 0 := by
        intro heq; subst heq
        have : (0 : ℝ) < tPts 0 := by simpa [tPts, hk] using Rat.cast_lt (K := ℝ).mpr hqbounds.1
        linarith [h0eq]
      have hkM : k ≠ Fin.last M := by
        intro heq; subst heq
        have : tPts (Fin.last M) < maxExposure := by
          simpa [tPts, hk, maxExposure] using Rat.cast_lt (K := ℝ).mpr hqbounds.2
        linarith [hMeq]
      refine ⟨k, ?_, ?_, by simp [tPts, hk]⟩
      · exact Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h))
      · exact lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (fun h => hkM (Fin.ext h))
    · rintro ⟨k, hk0, hkM, rfl⟩
      have hmem : emb k ∈ allPtsQ := Finset.orderEmbOfFin_mem allPtsQ hM k
      have hkpos : (0 : Fin (M + 1)) < k := hk0
      have hklt : k < Fin.last M := hkM
      have hgt0 : (0 : ℚ) < emb k := by
        have hlt : ((0 : ℚ) : ℝ) < (emb k : ℝ) := by simpa [tPts, h0eq] using hStrict hkpos
        exact Rat.cast_lt.mp hlt
      have hltQ : emb k < maxExposureQ := by
        have hlt : (emb k : ℝ) < (maxExposureQ : ℝ) := by
          simpa [tPts, hMeq, maxExposure] using hStrict hklt
        exact Rat.cast_lt.mp hlt
      refine ⟨emb k, ?_, rfl⟩
      rcases Finset.mem_insert.mp hmem with h | h
      · exact absurd h hgt0.ne'
      · rcases Finset.mem_insert.mp h with h | h
        · exact absurd h hltQ.ne
        · exact h
  · intro k
    rw [Set.disjoint_left]
    intro x hxIoo hxcut
    rw [mem_exposureCuts_iff_mem_cutsQ] at hxcut
    rcases hxcut with ⟨q, hq, rfl⟩
    have hqall : q ∈ allPtsQ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq)
    have hqrange : q ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]
      exact hqall
    rcases hqrange with ⟨m, hm⟩
    have hm1 : tPts k.castSucc < tPts m := by simpa [tPts, hm] using hxIoo.1
    have hm2 : tPts m < tPts k.succ := by simpa [tPts, hm] using hxIoo.2
    have h1 : k.castSucc < m := hStrict.lt_iff_lt.mp hm1
    have h2 : m < k.succ := hStrict.lt_iff_lt.mp hm2
    have h1' : (k : ℕ) < (m : ℕ) := h1
    have h2' : (m : ℕ) < (k : ℕ) + 1 := h2
    omega

private lemma exposureKnot_dichotomy_of_disjoint {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ maxExposure)
    (hdisj : Disjoint (Set.Ioo t₀ t₁) exposureCuts) (m : Fin 12) :
    exposureKnot m ≤ t₀ ∨ t₁ ≤ exposureKnot m := by
  by_cases hm0 : m = 0
  · left; rw [hm0, exposureKnot_zero]; exact ht₀
  · by_cases hm11 : m = 11
    · right; rw [hm11, exposureKnot_eleven]; exact ht₁
    · have hm_pos : 0 < m := Fin.pos_of_ne_zero hm0
      have hm_lt : m < 11 := lt_of_le_of_ne (Fin.le_last m) hm11
      have hmem : exposureKnot m ∈ exposureCuts := by
        refine ⟨⟨?_, ?_⟩, 0, m, hm_pos, ?_⟩
        · rw [← exposureKnot_zero]; exact exposureKnot_strictMono hm_pos
        · rw [← exposureKnot_eleven]; exact exposureKnot_strictMono hm_lt
        · rw [exposureKnot_zero, sub_zero]
      have hnot : exposureKnot m ∉ Set.Ioo t₀ t₁ := Set.disjoint_right.mp hdisj hmem
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
      exact hnot

private lemma edge_inRange_bounds {t₀ t₁ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t ∈ Set.Icc t₀ t₁)
    {e : ExposureEdge} (he : e.inRange t₁) :
    0 ≤ e.eval t ∧ e.eval t ≤ maxExposure := by
  cases e with
  | knot m =>
    simp only [ExposureEdge.eval]
    exact ⟨exposureKnot_nonneg m, exposureKnot_le_max m⟩
  | shifted m =>
    simp only [ExposureEdge.inRange] at he
    simp only [ExposureEdge.eval]
    have ht_nonneg : 0 ≤ t := ht₀.trans ht.1
    exact ⟨by linarith [ht.2], by linarith [exposureKnot_le_max m]⟩

private lemma edge_affine (e : ExposureEdge) :
    ∃ a b : ℝ, ∀ t : ℝ, e.eval t = a * t + b := by
  cases e with
  | knot m => exact ⟨0, exposureKnot m, fun t => by simp [ExposureEdge.eval]⟩
  | shifted m => exact ⟨-1, exposureKnot m, fun t => by simp [ExposureEdge.eval]; ring⟩

private lemma knot_vs_shifted_order {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ maxExposure)
    (hdisj : Disjoint (Set.Ioo t₀ t₁) exposureCuts)
    (i j : Fin 12) :
    (∀ t ∈ Set.Icc t₀ t₁, exposureKnot i ≤ exposureKnot j - t) ∨
    (∀ t ∈ Set.Icc t₀ t₁, exposureKnot j - t ≤ exposureKnot i) := by
  rcases le_or_gt j i with hji | hij
  · right
    intro t ht
    have hle : exposureKnot j ≤ exposureKnot i := exposureKnot_mono hji
    linarith [ht₀.trans ht.1]
  · by_cases hij01 : i = 0 ∧ j = 11
    · left
      intro t ht
      rw [hij01.1, hij01.2, exposureKnot_zero, exposureKnot_eleven]
      linarith [ht.2.trans ht₁]
    · have hlt_max : exposureKnot j - exposureKnot i < maxExposure := by
        rw [← exposureKnot_eleven]
        by_cases hi0 : i = 0
        · have hj11 : j < 11 := lt_of_le_of_ne (Fin.le_last j) (fun h => hij01 ⟨hi0, h⟩)
          rw [hi0, exposureKnot_zero, sub_zero]
          exact exposureKnot_strictMono hj11
        · have hi_pos : 0 < exposureKnot i := by
            rw [← exposureKnot_zero]
            exact exposureKnot_strictMono (Fin.pos_of_ne_zero hi0)
          have hj_le : exposureKnot j ≤ exposureKnot 11 := exposureKnot_mono (Fin.le_last j)
          linarith
      have hpos : 0 < exposureKnot j - exposureKnot i := sub_pos.mpr (exposureKnot_strictMono hij)
      have hmem : exposureKnot j - exposureKnot i ∈ exposureCuts :=
        ⟨⟨hpos, hlt_max⟩, i, j, hij, rfl⟩
      have hnot : exposureKnot j - exposureKnot i ∉ Set.Ioo t₀ t₁ :=
        Set.disjoint_right.mp hdisj hmem
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
      rcases hnot with hle | hge
      · right; intro t ht; linarith [ht.1]
      · left; intro t ht; linarith [ht.2]

private lemma edge_total_order {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ maxExposure)
    (hdisj : Disjoint (Set.Ioo t₀ t₁) exposureCuts)
    (e₁ e₂ : ExposureEdge) :
    (∀ t ∈ Set.Icc t₀ t₁, e₁.eval t ≤ e₂.eval t) ∨
    (∀ t ∈ Set.Icc t₀ t₁, e₂.eval t ≤ e₁.eval t) := by
  cases e₁ with
  | knot i =>
    cases e₂ with
    | knot j =>
      rcases le_total (exposureKnot i) (exposureKnot j) with h | h
      · left; intro _ _; exact h
      · right; intro _ _; exact h
    | shifted j =>
      exact knot_vs_shifted_order ht₀ ht₀₁ ht₁ hdisj i j
  | shifted i =>
    cases e₂ with
    | knot j =>
      rcases knot_vs_shifted_order ht₀ ht₀₁ ht₁ hdisj j i with h | h
      · right; exact h
      · left; exact h
    | shifted j =>
      rcases le_total (exposureKnot i) (exposureKnot j) with h | h
      · left; intro t _; simp [ExposureEdge.eval]; linarith
      · right; intro t _; simp [ExposureEdge.eval]; linarith

private lemma edge_eq_on_Icc_of_eq_mid {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ maxExposure)
    (hdisj : Disjoint (Set.Ioo t₀ t₁) exposureCuts)
    (e₁ e₂ : ExposureEdge)
    (hmid : e₁.eval ((t₀ + t₁) / 2) = e₂.eval ((t₀ + t₁) / 2)) :
    ∀ t ∈ Set.Icc t₀ t₁, e₁.eval t = e₂.eval t := by
  rcases eq_or_lt_of_le ht₀₁ with rfl | hlt
  · intro t ht
    have hteq : t = t₀ := le_antisymm ht.2 ht.1
    have hmideq : (t₀ + t₀) / 2 = t₀ := by ring
    rw [hteq, ← hmideq]
    exact hmid
  · have hmid_in : (t₀ + t₁) / 2 ∈ Set.Ioo t₀ t₁ := ⟨by linarith, by linarith⟩
    cases e₁ with
    | knot i =>
      cases e₂ with
      | knot j =>
        intro t _
        simpa [ExposureEdge.eval] using hmid
      | shifted j =>
        exfalso
        simp only [ExposureEdge.eval] at hmid
        have hcut_eq : (t₀ + t₁) / 2 = exposureKnot j - exposureKnot i := by linarith
        have hcut_pos : 0 < exposureKnot j - exposureKnot i := by linarith [hmid_in.1]
        have hcut_lt : exposureKnot j - exposureKnot i < maxExposure := by linarith [hmid_in.2]
        have hij : i < j := exposureKnot_strictMono.lt_iff_lt.mp (sub_pos.mp hcut_pos)
        have hmem : exposureKnot j - exposureKnot i ∈ exposureCuts :=
          ⟨⟨hcut_pos, hcut_lt⟩, i, j, hij, rfl⟩
        exact Set.disjoint_left.mp hdisj (hcut_eq ▸ hmid_in) hmem
    | shifted i =>
      cases e₂ with
      | knot j =>
        exfalso
        simp only [ExposureEdge.eval] at hmid
        have hcut_eq : (t₀ + t₁) / 2 = exposureKnot i - exposureKnot j := by linarith
        have hcut_pos : 0 < exposureKnot i - exposureKnot j := by linarith [hmid_in.1]
        have hcut_lt : exposureKnot i - exposureKnot j < maxExposure := by linarith [hmid_in.2]
        have hji : j < i := exposureKnot_strictMono.lt_iff_lt.mp (sub_pos.mp hcut_pos)
        have hmem : exposureKnot i - exposureKnot j ∈ exposureCuts :=
          ⟨⟨hcut_pos, hcut_lt⟩, j, i, hji, rfl⟩
        exact Set.disjoint_left.mp hdisj (hcut_eq ▸ hmid_in) hmem
      | shifted j =>
        intro t _
        simp only [ExposureEdge.eval] at hmid ⊢
        linarith

private noncomputable def allExposureEdges : Finset ExposureEdge :=
  (Finset.univ.image ExposureEdge.knot) ∪ (Finset.univ.image ExposureEdge.shifted)

private lemma mem_allExposureEdges (e : ExposureEdge) : e ∈ allExposureEdges := by
  cases e with
  | knot m => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ m))
  | shifted m => exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ m))

end Helpers

end ClmA2ExposureStrips

open ClmA2ExposureStrips

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_a2_exposure_strips : S_clm_a2_exposure_strips := by
  unfold S_clm_a2_exposure_strips
  refine ⟨part0_cuts_partition, ?_⟩
  intro t₀ t₁ ht₀ ht₀₁ ht₁ hdisj
  have hmid_mem : (t₀ + t₁) / 2 ∈ Set.Icc t₀ t₁ := ⟨by linarith, by linarith⟩
  -- Part (1a) and (1b)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1a) Set equality of in-range edge values and `[0, Q]` knots/shifted knots
    intro t ht
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_Icc]
    constructor
    · rintro ⟨e, he, rfl⟩
      refine ⟨edge_inRange_bounds ht₀ ht he, ?_⟩
      cases e with
      | knot m => exact Or.inl ⟨m, rfl⟩
      | shifted m => exact Or.inr ⟨m, rfl⟩
    · rintro ⟨⟨hq0, hqQ⟩, ⟨m, rfl⟩ | ⟨m, rfl⟩⟩
      · exact ⟨.knot m, trivial, rfl⟩
      · by_cases hm : t₁ ≤ exposureKnot m
        · exact ⟨.shifted m, hm, rfl⟩
        · have hnot : exposureKnot m < t₁ := lt_of_not_ge hm
          rcases exposureKnot_dichotomy_of_disjoint ht₀ ht₁ hdisj m with hle | hge
          · have hteq : exposureKnot m = t := le_antisymm (hle.trans ht.1) (by linarith)
            refine ⟨.knot 0, trivial, ?_⟩
            simp [ExposureEdge.eval, exposureKnot_zero, hteq]
          · exact absurd hge (not_le_of_gt hnot)
  · -- (1b) Total order on `[t₀, t₁]`
    intro e₁ e₂ _ _
    exact edge_total_order ht₀ ht₀₁ ht₁ hdisj e₁ e₂
  · -- (2) Ordered exposure strips partitioning `[0, Q]`
    classical
    let validEdges : Finset ExposureEdge := allExposureEdges.filter (fun e => e.inRange t₁)
    let mid : ℝ := (t₀ + t₁) / 2
    let midVals : Finset ℝ := validEdges.image (fun e => e.eval mid)
    have h0valid : ExposureEdge.knot 0 ∈ validEdges :=
      Finset.mem_filter.mpr ⟨mem_allExposureEdges _, trivial⟩
    have h11valid : ExposureEdge.knot 11 ∈ validEdges :=
      Finset.mem_filter.mpr ⟨mem_allExposureEdges _, trivial⟩
    have h0mid : (0 : ℝ) ∈ midVals :=
      Finset.mem_image.mpr ⟨.knot 0, h0valid, by simp [ExposureEdge.eval, exposureKnot_zero]⟩
    have hQmid : maxExposure ∈ midVals :=
      Finset.mem_image.mpr ⟨.knot 11, h11valid, by simp [ExposureEdge.eval, exposureKnot_eleven]⟩
    have hcard : 1 < midVals.card :=
      Finset.one_lt_card.mpr ⟨0, h0mid, maxExposure, hQmid, maxExposure_pos.ne⟩
    let K : ℕ := midVals.card - 1
    have hK : midVals.card = K + 1 := by omega
    have hKpos : 0 < K := by omega
    let emb := midVals.orderEmbOfFin hK
    let edges : Fin (K + 1) → ExposureEdge := fun k =>
      Classical.choose (Finset.mem_image.mp (Finset.orderEmbOfFin_mem midVals hK k))
    have hedges_valid : ∀ k : Fin (K + 1), edges k ∈ validEdges := fun k =>
      (Classical.choose_spec (Finset.mem_image.mp (Finset.orderEmbOfFin_mem midVals hK k))).1
    have hedges_mid : ∀ k : Fin (K + 1), (edges k).eval mid = emb k := fun k =>
      (Classical.choose_spec (Finset.mem_image.mp (Finset.orderEmbOfFin_mem midVals hK k))).2
    have hedges_inRange : ∀ k : Fin (K + 1), (edges k).inRange t₁ := fun k =>
      (Finset.mem_filter.mp (hedges_valid k)).2
    have hmidBounds : ∀ y ∈ midVals, 0 ≤ y ∧ y ≤ maxExposure := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨e, he, rfl⟩
      exact edge_inRange_bounds ht₀ hmid_mem (Finset.mem_filter.mp he).2
    have hedges0_mid : (edges 0).eval mid = 0 := by
      have hz : (0 : Fin (K + 1)) = ⟨0, Nat.succ_pos K⟩ := rfl
      have hemb0 : emb ⟨0, Nat.succ_pos K⟩ = midVals.min' ⟨0, h0mid⟩ :=
        Finset.orderEmbOfFin_zero hK (Nat.succ_pos K)
      have hmin : midVals.min' ⟨0, h0mid⟩ = 0 :=
        le_antisymm (Finset.min'_le _ _ h0mid)
          (Finset.le_min' _ _ _ fun y hy => (hmidBounds y hy).1)
      rw [hedges_mid 0, hz, hemb0, hmin]
    have hedgesK_mid : (edges (Fin.last K)).eval mid = maxExposure := by
      have hl : Fin.last K = ⟨(K + 1) - 1, Nat.sub_lt (Nat.succ_pos K) (Nat.succ_pos 0)⟩ :=
        Fin.ext (by simp)
      have hembK : emb ⟨(K + 1) - 1, Nat.sub_lt (Nat.succ_pos K) (Nat.succ_pos 0)⟩ =
          midVals.max' ⟨maxExposure, hQmid⟩ :=
        Finset.orderEmbOfFin_last hK (Nat.succ_pos K)
      have hmax : midVals.max' ⟨maxExposure, hQmid⟩ = maxExposure :=
        le_antisymm (Finset.max'_le _ _ _ fun y hy => (hmidBounds y hy).2)
          (Finset.le_max' _ _ hQmid)
      rw [hedges_mid (Fin.last K), hl, hembK, hmax]
    have hedges0 : ∀ t ∈ Set.Icc t₀ t₁, (edges 0).eval t = 0 := by
      intro t ht
      have h := edge_eq_on_Icc_of_eq_mid ht₀ ht₀₁ ht₁ hdisj (edges 0) (.knot 0)
        (by rw [hedges0_mid]; simp [ExposureEdge.eval, exposureKnot_zero]) t ht
      simpa [ExposureEdge.eval, exposureKnot_zero] using h
    have hedgesK : ∀ t ∈ Set.Icc t₀ t₁, (edges (Fin.last K)).eval t = maxExposure := by
      intro t ht
      have h := edge_eq_on_Icc_of_eq_mid ht₀ ht₀₁ ht₁ hdisj (edges (Fin.last K)) (.knot 11)
        (by rw [hedgesK_mid]; simp [ExposureEdge.eval, exposureKnot_eleven]) t ht
      simpa [ExposureEdge.eval, exposureKnot_eleven] using h
    have hstep_mid : ∀ k : Fin K, (edges k.castSucc).eval mid < (edges k.succ).eval mid := by
      intro k
      rw [hedges_mid, hedges_mid]
      exact emb.strictMono Fin.castSucc_lt_succ
    have hstep_le : ∀ k : Fin K, ∀ t ∈ Set.Icc t₀ t₁,
        (edges k.castSucc).eval t ≤ (edges k.succ).eval t := by
      intro k
      rcases edge_total_order ht₀ ht₀₁ ht₁ hdisj (edges k.castSucc) (edges k.succ) with h | h
      · exact h
      · exfalso
        have h1 := hstep_mid k
        have h2 := h mid hmid_mem
        linarith
    refine ⟨K, edges, hKpos, hedges_inRange, hedges0, hedgesK,
      fun k => ⟨hstep_le k, hstep_mid k⟩, ?_, ?_, ?_⟩
    · -- Every in-range edge agrees with some `edges k` on `[t₀, t₁]`
      intro e he
      have he_valid : e ∈ validEdges := Finset.mem_filter.mpr ⟨mem_allExposureEdges e, he⟩
      have he_mid : e.eval mid ∈ midVals := Finset.mem_image_of_mem _ he_valid
      have he_range : e.eval mid ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]; exact he_mid
      rcases he_range with ⟨k, hk⟩
      refine ⟨k, fun t ht => ?_⟩
      exact edge_eq_on_Icc_of_eq_mid ht₀ ht₀₁ ht₁ hdisj e (edges k)
        (by rw [hedges_mid, hk]) t ht
    · -- Partitioning `[0, Q]` at any `t ∈ [t₀, t₁]`
      intro t ht q hq
      obtain ⟨k, hk0, hk1⟩ :=
        partition_interval (K - 1)
          (fun i => (edges (i.cast (by omega))).eval t) q
          (fun i => by
            have h := hstep_le (i.cast (by omega)) t ht
            simpa using h)
          (by simpa [hedges0 t ht] using hq.1)
          (by
            have hlast : (Fin.last (K - 1 + 1)).cast (by omega : K - 1 + 2 = K + 1) = Fin.last K := by
              ext; simp
            simpa [hlast, hedgesK t ht] using hq.2)
      refine ⟨k.cast (by omega), ?_⟩
      simpa [Set.mem_Icc] using ⟨hk0, hk1⟩
    · -- Strip with `q' = Q` when `0 < t₁`
      intro ht1_pos
      have h11_valid : ExposureEdge.shifted 11 ∈ validEdges :=
        Finset.mem_filter.mpr ⟨mem_allExposureEdges _, ht₁⟩
      have h11_mid : (ExposureEdge.shifted 11).eval mid ∈ midVals :=
        Finset.mem_image_of_mem _ h11_valid
      have h11_range : (ExposureEdge.shifted 11).eval mid ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]; exact h11_mid
      rcases h11_range with ⟨m, hm⟩
      have hm_lt_mid : (edges m).eval mid < maxExposure := by
        rw [hedges_mid, hm]
        simp only [ExposureEdge.eval, exposureKnot_eleven, mid]
        linarith
      have hm_ne_last : m ≠ Fin.last K := by
        intro heq; subst heq
        linarith [hedgesK_mid]
      have hm_lt : (m : ℕ) < K := lt_of_le_of_ne (Nat.lt_succ_iff.mp m.isLt)
        (fun h => hm_ne_last (Fin.ext h))
      refine ⟨⟨m.val, hm_lt⟩, fun t ht => ?_⟩
      have heq := edge_eq_on_Icc_of_eq_mid ht₀ ht₀₁ ht₁ hdisj (.shifted 11) (edges m)
        (by rw [hedges_mid, hm]) t ht
      have hcast : (⟨m.val, hm_lt⟩ : Fin K).castSucc = m := Fin.ext rfl
      rw [hcast, ← heq]
      simp [ExposureEdge.eval, exposureKnot_eleven]
  · -- (3) Bilinearity on every unsplit exposure strip `(q₀, q₁)`
    intro q₀ q₁ hq₀ hq₁ hq₀₁ hunsplit
    dsimp only
    let t : ℝ → ℝ := fun lam => (1 - lam) * t₀ + lam * t₁
    let q : ℝ → ℝ → ℝ := fun lam xi => (1 - xi) * q₀.eval (t lam) + xi * q₁.eval (t lam)
    let q' : ℝ → ℝ → ℝ := fun lam xi => min maxExposure (q lam xi + t lam)
    have ht_mem : ∀ lam ∈ Set.Icc (0 : ℝ) 1, t lam ∈ Set.Icc t₀ t₁ := by
      intro lam hlam
      constructor
      · have : t lam - t₀ = lam * (t₁ - t₀) := by dsimp [t]; ring
        nlinarith [hlam.1, ht₀₁]
      · have : t₁ - t lam = (1 - lam) * (t₁ - t₀) := by dsimp [t]; ring
        nlinarith [hlam.2, ht₀₁]
    have hq_between : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
        q₀.eval (t lam) ≤ q lam xi ∧ q lam xi ≤ q₁.eval (t lam) := by
      intro lam hlam xi hxi
      have hle := hq₀₁ (t lam) (ht_mem lam hlam)
      constructor
      · have : q lam xi - q₀.eval (t lam) = xi * (q₁.eval (t lam) - q₀.eval (t lam)) := by
          dsimp [q]; ring
        nlinarith [hxi.1]
      · have : q₁.eval (t lam) - q lam xi = (1 - xi) * (q₁.eval (t lam) - q₀.eval (t lam)) := by
          dsimp [q]; ring
        nlinarith [hxi.2]
    have hq_range : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
        q lam xi ∈ Set.Icc (0 : ℝ) maxExposure := by
      intro lam hlam xi hxi
      have hb0 := edge_inRange_bounds ht₀ (ht_mem lam hlam) hq₀
      have hb1 := edge_inRange_bounds ht₀ (ht_mem lam hlam) hq₁
      have hqb := hq_between lam hlam xi hxi
      exact ⟨hb0.1.trans hqb.1, hqb.2.trans hb1.2⟩
    have hq'_range : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
        q' lam xi ∈ Set.Icc (0 : ℝ) maxExposure := by
      intro lam hlam xi hxi
      have hqr := hq_range lam hlam xi hxi
      have ht_nonneg : 0 ≤ t lam := ht₀.trans (ht_mem lam hlam).1
      exact ⟨le_min maxExposure_pos.le (by linarith [hqr.1]), min_le_left _ _⟩
    have hq_bil : IsBilinearOnUnitSquare q := by
      obtain ⟨a₀, b₀, h0⟩ := edge_affine q₀
      obtain ⟨a₁, b₁, h1⟩ := edge_affine q₁
      refine ⟨a₀ * t₀ + b₀, a₀ * (t₁ - t₀), (a₁ - a₀) * t₀ + (b₁ - b₀), (a₁ - a₀) * (t₁ - t₀), ?_⟩
      intro lam _ xi _
      dsimp only [q, t]
      rw [h0, h1]
      ring
    have ht_bil : IsBilinearOnUnitSquare (fun lam _ => t lam) :=
      ⟨t₀, t₁ - t₀, 0, 0, fun lam _ xi _ => by dsimp only [t]; ring⟩
    have hq_noncross : ∀ m : Fin 12,
        (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1, exposureKnot m ≤ q lam xi) ∨
        (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1, q lam xi ≤ exposureKnot m) := by
      intro m
      rcases hunsplit (.knot m) trivial with hm | hm
      · left
        intro lam hlam xi hxi
        exact (hm (t lam) (ht_mem lam hlam)).trans (hq_between lam hlam xi hxi).1
      · right
        intro lam hlam xi hxi
        exact (hq_between lam hlam xi hxi).2.trans (hm (t lam) (ht_mem lam hlam))
    have hq'_cap_lemma :
        (∀ tv ∈ Set.Icc t₀ t₁, maxExposure - tv ≤ q₀.eval tv) →
        ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1, q' lam xi = maxExposure := by
      intro hcap lam hlam xi hxi
      have h1 := hcap (t lam) (ht_mem lam hlam)
      have h2 := (hq_between lam hlam xi hxi).1
      exact min_eq_left (by linarith)
    have hq'_bil : IsBilinearOnUnitSquare q' := by
      rcases hunsplit (.shifted 11) ht₁ with hcap | hnocap
      · refine isBilinearOnUnitSquare_congr_on (isBilinearOnUnitSquare_const maxExposure) ?_
        intro lam hlam xi hxi
        exact hq'_cap_lemma (fun tv htv => by simpa [ExposureEdge.eval, exposureKnot_eleven] using hcap tv htv)
          lam hlam xi hxi
      · refine isBilinearOnUnitSquare_congr_on (isBilinearOnUnitSquare_add hq_bil ht_bil) ?_
        intro lam hlam xi hxi
        have h1 : q₁.eval (t lam) ≤ maxExposure - t lam := by
          simpa [ExposureEdge.eval, exposureKnot_eleven] using hnocap (t lam) (ht_mem lam hlam)
        have h2 := (hq_between lam hlam xi hxi).2
        exact min_eq_right (by linarith)
    have hq'_noncross : ∀ m : Fin 12,
        (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1, exposureKnot m ≤ q' lam xi) ∨
        (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1, q' lam xi ≤ exposureKnot m) := by
      rcases hunsplit (.shifted 11) ht₁ with hcap | hnocap
      · intro m
        left
        intro lam hlam xi hxi
        rw [hq'_cap_lemma (fun tv htv => by simpa [ExposureEdge.eval, exposureKnot_eleven] using hcap tv htv)
          lam hlam xi hxi]
        exact exposureKnot_le_max m
      · intro m
        have hq'_eq : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
            q' lam xi = q lam xi + t lam := by
          intro lam hlam xi hxi
          have h1 : q₁.eval (t lam) ≤ maxExposure - t lam := by
            simpa [ExposureEdge.eval, exposureKnot_eleven] using hnocap (t lam) (ht_mem lam hlam)
          have h2 := (hq_between lam hlam xi hxi).2
          exact min_eq_right (by linarith)
        by_cases hm : t₁ ≤ exposureKnot m
        · rcases hunsplit (.shifted m) hm with hle | hge
          · left
            intro lam hlam xi hxi
            rw [hq'_eq lam hlam xi hxi]
            have h1 : exposureKnot m - t lam ≤ q₀.eval (t lam) := by
              simpa [ExposureEdge.eval] using hle (t lam) (ht_mem lam hlam)
            linarith [(hq_between lam hlam xi hxi).1]
          · right
            intro lam hlam xi hxi
            rw [hq'_eq lam hlam xi hxi]
            have h1 : q₁.eval (t lam) ≤ exposureKnot m - t lam := by
              simpa [ExposureEdge.eval] using hge (t lam) (ht_mem lam hlam)
            linarith [(hq_between lam hlam xi hxi).2]
        · have hnot : exposureKnot m < t₁ := lt_of_not_ge hm
          rcases exposureKnot_dichotomy_of_disjoint ht₀ ht₁ hdisj m with hle | hge
          · left
            intro lam hlam xi hxi
            rw [hq'_eq lam hlam xi hxi]
            have hqr := hq_range lam hlam xi hxi
            linarith [hqr.1, (ht_mem lam hlam).1]
          · exact absurd hge (not_le_of_gt hnot)
    refine ⟨fun lam hlam xi hxi => ⟨hq_range lam hlam xi hxi, hq'_range lam hlam xi hxi⟩,
      hq_bil, hq'_bil, hq'_cap_lemma, ?_⟩
    intro T τ e v
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact exposureInterp_bilinear_of_noncrossing q hq_bil hq_range hq_noncross _
    · exact exposureInterp_bilinear_of_noncrossing q' hq'_bil hq'_range hq'_noncross _
    · exact exposureInterp_bilinear_of_noncrossing q hq_bil hq_range hq_noncross _
    · exact exposureInterp_bilinear_of_noncrossing q' hq'_bil hq'_range hq'_noncross _

end UL
