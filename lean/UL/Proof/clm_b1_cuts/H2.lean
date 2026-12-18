import Mathlib
import UL.Stmt.clm_b1_cuts
set_option autoImplicit false

namespace UL

namespace Proof_clm_b1_cuts

lemma exposureKnotsQ_strictMono : StrictMono exposureKnotsQ := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> norm_num [exposureKnotsQ]

lemma exposureKnot_strictMono : StrictMono exposureKnot :=
  fun _ _ hij => Rat.cast_lt.mpr (exposureKnotsQ_strictMono hij)

lemma exposureKnot_mono : Monotone exposureKnot :=
  exposureKnot_strictMono.monotone

lemma exposureKnot_zero : exposureKnot 0 = 0 := by
  simp [exposureKnot, exposureKnotsQ]

lemma exposureKnot_eleven : exposureKnot 11 = maxExposure := rfl

lemma exposureKnot_nonneg (m : Fin 12) : 0 ≤ exposureKnot m := by
  rw [← exposureKnot_zero]
  exact exposureKnot_mono (Fin.zero_le m)

lemma exposureKnot_le_max (m : Fin 12) : exposureKnot m ≤ maxExposure := by
  rw [← exposureKnot_eleven]
  exact exposureKnot_mono (Fin.le_last m)

lemma maxExposure_pos : (0 : ℝ) < maxExposure := by
  norm_num [maxExposure, maxExposureQ, exposureKnotsQ]

lemma exposureInterp_eq_affine_on_Icc (g : Fin 12 → ℝ) (j : Fin 11) {q : ℝ}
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
        · have hle : i.succ ≤ j.castSucc := by rw [Fin.le_def]; exact h
          linarith [exposureKnot_mono hle]
        · have hle : j.succ ≤ i.castSucc := by rw [Fin.le_def]; exact h
          linarith [exposureKnot_mono hle]
      · intro h; exact absurd (Finset.mem_univ j) h
    · have hj_ne : j.succ ≠ 11 := by
        intro heq; apply h11; rw [hq_eq, heq]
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
        · have hle : i'.succ ≤ i.castSucc := by rw [Fin.le_def]; exact h
          have hle2 : exposureKnot i'.succ ≤ q := by rw [hq_eq, ← hicast]; exact exposureKnot_mono hle
          linarith
        · have hle : i.succ ≤ i'.castSucc := by rw [Fin.le_def]; exact h
          have hlt : q < exposureKnot i.succ := by rw [hq_eq, ← hicast]; exact exposureKnot_strictMono Fin.castSucc_lt_succ
          linarith [exposureKnot_mono hle]
      · intro h; exact absurd (Finset.mem_univ i) h

lemma isBilinearOnUnitSquare_const (c : ℝ) :
    ClmB1Cuts.IsBilinearOnUnitSquare (fun _ _ => c) :=
  ⟨c, 0, 0, 0, fun _ _ _ _ => by ring⟩

lemma isBilinearOnUnitSquare_congr_on {f g : ℝ → ℝ → ℝ}
    (hf : ClmB1Cuts.IsBilinearOnUnitSquare f)
    (h : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1, g lam xi = f lam xi) :
    ClmB1Cuts.IsBilinearOnUnitSquare g := by
  rcases hf with ⟨c₀₀, c₁₀, c₀₁, c₁₁, hfc⟩
  exact ⟨c₀₀, c₁₀, c₀₁, c₁₁, fun lam hlam xi hxi => (h lam hlam xi hxi).trans (hfc lam hlam xi hxi)⟩

lemma isBilinearOnUnitSquare_affine_comp {f : ℝ → ℝ → ℝ}
    (hf : ClmB1Cuts.IsBilinearOnUnitSquare f) (a b : ℝ) :
    ClmB1Cuts.IsBilinearOnUnitSquare (fun lam xi => a * f lam xi + b) := by
  rcases hf with ⟨c₀₀, c₁₀, c₀₁, c₁₁, hfc⟩
  refine ⟨a * c₀₀ + b, a * c₁₀, a * c₀₁, a * c₁₁, fun lam hlam xi hxi => ?_⟩
  dsimp only
  rw [hfc lam hlam xi hxi]
  ring

lemma isBilinearOnUnitSquare_add {f g : ℝ → ℝ → ℝ}
    (hf : ClmB1Cuts.IsBilinearOnUnitSquare f) (hg : ClmB1Cuts.IsBilinearOnUnitSquare g) :
    ClmB1Cuts.IsBilinearOnUnitSquare (fun lam xi => f lam xi + g lam xi) := by
  rcases hf with ⟨a₀₀, a₁₀, a₀₁, a₁₁, hfa⟩
  rcases hg with ⟨b₀₀, b₁₀, b₀₁, b₁₁, hgb⟩
  refine ⟨a₀₀ + b₀₀, a₁₀ + b₁₀, a₀₁ + b₀₁, a₁₁ + b₁₁, fun lam hlam xi hxi => ?_⟩
  dsimp only
  rw [hfa lam hlam xi hxi, hgb lam hlam xi hxi]
  ring

lemma discrete_ivt : ∀ (n : ℕ) (P Q : Fin (n + 2) → Prop),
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

lemma partition_interval : ∀ (n : ℕ) (f : Fin (n + 2) → ℝ) (q : ℝ),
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

lemma exists_knot_interval_of_noncrossing (f : ℝ → ℝ → ℝ)
    (hrange : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1, f lam xi ∈ Set.Icc (0 : ℝ) maxExposure)
    (hnc : ∀ m : Fin 12,
      (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1, exposureKnot m ≤ f lam xi) ∨
      (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1, f lam xi ≤ exposureKnot m)) :
    ∃ j : Fin 11, ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
      f lam xi ∈ Set.Icc (exposureKnot j.castSucc) (exposureKnot j.succ) := by
  let P : Fin 12 → Prop := fun m =>
    ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1, exposureKnot m ≤ f lam xi
  let Q : Fin 12 → Prop := fun m =>
    ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1, f lam xi ≤ exposureKnot m
  have hP0 : P 0 := fun lam hlam xi hxi => by
    rw [exposureKnot_zero]; exact (hrange lam hlam xi hxi).1
  have hQ11 : Q (Fin.last 11) := fun lam hlam xi hxi =>
    (hrange lam hlam xi hxi).2.trans (exposureKnot_eleven ▸ le_rfl)
  obtain ⟨j, hjP, hjQ⟩ := discrete_ivt 10 P Q hP0 hQ11 hnc
  exact ⟨j, fun lam hlam xi hxi => ⟨hjP lam hlam xi hxi, hjQ lam hlam xi hxi⟩⟩

lemma exposureInterp_bilinear_of_interval (f : ℝ → ℝ → ℝ)
    (hbil : ClmB1Cuts.IsBilinearOnUnitSquare f)
    {j : Fin 11}
    (hint : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
      f lam xi ∈ Set.Icc (exposureKnot j.castSucc) (exposureKnot j.succ))
    (g : Fin 12 → ℝ) :
    ClmB1Cuts.IsBilinearOnUnitSquare (fun lam xi => exposureInterp g (f lam xi)) := by
  let d := exposureKnot j.succ - exposureKnot j.castSucc
  have hd : d ≠ 0 := sub_ne_zero.mpr (exposureKnot_strictMono Fin.castSucc_lt_succ).ne'
  let a := (g j.succ - g j.castSucc) / d
  let b := g j.castSucc - a * exposureKnot j.castSucc
  refine isBilinearOnUnitSquare_congr_on (isBilinearOnUnitSquare_affine_comp hbil a b) ?_
  intro lam hlam xi hxi
  have hmem := hint lam hlam xi hxi
  rw [exposureInterp_eq_affine_on_Icc g j hmem.1 hmem.2]
  dsimp only [a, b, d]
  field_simp
  ring

private def markedExposureCutsQ : Finset ℚ :=
  (((Finset.univ : Finset (Fin 12 × Fin 12)).filter (fun p => p.1 < p.2)).image
    (fun p => exposureKnotsQ p.2 - exposureKnotsQ p.1)).filter
    (fun x => 0 < x ∧ x < maxExposureQ)

private lemma mem_markedExposureCuts_iff_mem_Q (x : ℝ) :
    x ∈ ClmB1Cuts.markedExposureCuts ↔ ∃ q ∈ markedExposureCutsQ, (q : ℝ) = x := by
  constructor
  · rintro ⟨⟨hx0, hxQ⟩, i, j, hij, rfl⟩
    refine ⟨exposureKnotsQ j - exposureKnotsQ i, ?_, by push_cast; rfl⟩
    rw [markedExposureCutsQ, Finset.mem_filter]
    refine ⟨Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩, ?_⟩
    constructor
    · exact Rat.cast_lt (K := ℝ).mp (by push_cast; exact hx0)
    · exact Rat.cast_lt (K := ℝ).mp (by push_cast; exact hxQ)
  · rintro ⟨q, hq, rfl⟩
    rw [markedExposureCutsQ, Finset.mem_filter, Finset.mem_image] at hq
    rcases hq with ⟨⟨⟨i, j⟩, hij, rfl⟩, hq0, hqQ⟩
    rw [Finset.mem_filter] at hij
    refine ⟨⟨?_, ?_⟩, i, j, hij.2, by push_cast; rfl⟩
    · simpa using (Rat.cast_lt (K := ℝ).mpr hq0)
    · simpa [maxExposure] using (Rat.cast_lt (K := ℝ).mpr hqQ)

lemma part2a_cuts_partition :
    ∃ (K₀ : ℕ) (tPts : Fin (K₀ + 1) → ℝ),
      StrictMono tPts ∧ tPts 0 = 0 ∧ tPts (Fin.last K₀) = maxExposure ∧
      (∀ c : ℝ, c ∈ ClmB1Cuts.markedExposureCuts ↔
        ∃ k : Fin (K₀ + 1), 0 < (k : ℕ) ∧ (k : ℕ) < K₀ ∧ tPts k = c) ∧
      (∀ k : Fin K₀,
        Disjoint (Set.Ioo (tPts k.castSucc) (tPts k.succ)) ClmB1Cuts.markedExposureCuts) := by
  let allPtsQ : Finset ℚ := insert 0 (insert maxExposureQ markedExposureCutsQ)
  have h0mem : (0 : ℚ) ∈ allPtsQ := Finset.mem_insert_self _ _
  have hQmem : maxExposureQ ∈ allPtsQ := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h0ltQ : (0 : ℚ) < maxExposureQ :=
    Rat.cast_lt (K := ℝ).mp (by simpa [maxExposure] using maxExposure_pos)
  have hcard1 : 1 < allPtsQ.card :=
    Finset.one_lt_card.mpr ⟨0, h0mem, maxExposureQ, hQmem, h0ltQ.ne⟩
  let K₀ : ℕ := allPtsQ.card - 1
  have hK₀ : allPtsQ.card = K₀ + 1 := by omega
  let emb := allPtsQ.orderEmbOfFin hK₀
  let tPts : Fin (K₀ + 1) → ℝ := fun k => (emb k : ℝ)
  have hStrict : StrictMono tPts := fun _ _ hij => Rat.cast_lt.mpr (emb.strictMono hij)
  have hAllBounds : ∀ q ∈ allPtsQ, 0 ≤ q ∧ q ≤ maxExposureQ := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact ⟨le_rfl, h0ltQ.le⟩
    · rcases Finset.mem_insert.mp hq' with rfl | hq''
      · exact ⟨h0ltQ.le, le_rfl⟩
      · rw [markedExposureCutsQ, Finset.mem_filter] at hq''
        exact ⟨hq''.2.1.le, hq''.2.2.le⟩
  have h0eq : tPts 0 = 0 := by
    have hz : (0 : Fin (K₀ + 1)) = ⟨0, Nat.succ_pos K₀⟩ := rfl
    have hemb0 : emb ⟨0, Nat.succ_pos K₀⟩ = allPtsQ.min' ⟨0, h0mem⟩ :=
      Finset.orderEmbOfFin_zero hK₀ (Nat.succ_pos K₀)
    have hmin : allPtsQ.min' ⟨0, h0mem⟩ = 0 :=
      le_antisymm (Finset.min'_le _ _ h0mem)
        (Finset.le_min' _ _ _ fun q hq => (hAllBounds q hq).1)
    simp only [tPts, hz, hemb0, hmin, Rat.cast_zero]
  have hMeq : tPts (Fin.last K₀) = maxExposure := by
    have hl : Fin.last K₀ = ⟨(K₀ + 1) - 1, Nat.sub_lt (Nat.succ_pos K₀) (Nat.succ_pos 0)⟩ :=
      Fin.ext (by simp)
    have hembK : emb ⟨(K₀ + 1) - 1, Nat.sub_lt (Nat.succ_pos K₀) (Nat.succ_pos 0)⟩ =
        allPtsQ.max' ⟨maxExposureQ, hQmem⟩ :=
      Finset.orderEmbOfFin_last hK₀ (Nat.succ_pos K₀)
    have hmax : allPtsQ.max' ⟨maxExposureQ, hQmem⟩ = maxExposureQ :=
      le_antisymm (Finset.max'_le _ _ _ fun q hq => (hAllBounds q hq).2)
        (Finset.le_max' _ _ hQmem)
    simp only [tPts, hl, hembK, hmax, maxExposure]
  refine ⟨K₀, tPts, hStrict, h0eq, hMeq, ?_, ?_⟩
  · intro x
    rw [mem_markedExposureCuts_iff_mem_Q]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hqall : q ∈ allPtsQ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq)
      have hqrange : q ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hqall
      rcases hqrange with ⟨k, hk⟩
      have hqbounds : 0 < q ∧ q < maxExposureQ := (Finset.mem_filter.mp hq).2
      have hk0 : k ≠ 0 := by
        intro heq; subst heq
        have : (0 : ℝ) < tPts 0 := by simpa [tPts, hk] using Rat.cast_lt (K := ℝ).mpr hqbounds.1
        linarith [h0eq]
      have hkM : k ≠ Fin.last K₀ := by
        intro heq; subst heq
        have : tPts (Fin.last K₀) < maxExposure := by
          simpa [tPts, hk, maxExposure] using Rat.cast_lt (K := ℝ).mpr hqbounds.2
        linarith [hMeq]
      refine ⟨k, Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h)),
        lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (fun h => hkM (Fin.ext h)), by simp [tPts, hk]⟩
    · rintro ⟨k, hk0, hkM, rfl⟩
      have hmem : emb k ∈ allPtsQ := Finset.orderEmbOfFin_mem allPtsQ hK₀ k
      have hkpos : (0 : Fin (K₀ + 1)) < k := hk0
      have hklt : k < Fin.last K₀ := hkM
      have hgt0 : (0 : ℚ) < emb k := Rat.cast_lt.mp (by simpa [tPts, h0eq] using hStrict hkpos)
      have hltQ : emb k < maxExposureQ :=
        Rat.cast_lt.mp (by simpa [tPts, hMeq, maxExposure] using hStrict hklt)
      refine ⟨emb k, ?_, rfl⟩
      rcases Finset.mem_insert.mp hmem with h | h
      · exact absurd h hgt0.ne'
      · rcases Finset.mem_insert.mp h with h | h
        · exact absurd h hltQ.ne
        · exact h
  · intro k
    rw [Set.disjoint_left]
    intro x hxIoo hxcut
    rw [mem_markedExposureCuts_iff_mem_Q] at hxcut
    rcases hxcut with ⟨q, hq, rfl⟩
    have hqall : q ∈ allPtsQ := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq)
    have hqrange : q ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hqall
    rcases hqrange with ⟨m, hm⟩
    have h1 : k.castSucc < m := hStrict.lt_iff_lt.mp (by simpa [tPts, hm] using hxIoo.1)
    have h2 : m < k.succ := hStrict.lt_iff_lt.mp (by simpa [tPts, hm] using hxIoo.2)
    have h1' : (k : ℕ) < (m : ℕ) := h1
    have h2' : (m : ℕ) < (k : ℕ) + 1 := h2
    omega

private def markedInRange (t₁ : ℝ) : ClmB1Cuts.MarkedStripEdge → Prop
  | .knot _ => True
  | .shifted m => t₁ ≤ exposureKnot m

private lemma exposureKnot_dichotomy_of_disjoint {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ maxExposure)
    (hdisj : Disjoint (Set.Ioo t₀ t₁) ClmB1Cuts.markedExposureCuts) (m : Fin 12) :
    exposureKnot m ≤ t₀ ∨ t₁ ≤ exposureKnot m := by
  by_cases hm0 : m = 0
  · left; rw [hm0, exposureKnot_zero]; exact ht₀
  · by_cases hm11 : m = 11
    · right; rw [hm11, exposureKnot_eleven]; exact ht₁
    · have hm_pos : 0 < m := Fin.pos_of_ne_zero hm0
      have hm_lt : m < 11 := lt_of_le_of_ne (Fin.le_last m) hm11
      have hmem : exposureKnot m ∈ ClmB1Cuts.markedExposureCuts := by
        refine ⟨⟨?_, ?_⟩, 0, m, hm_pos, ?_⟩
        · rw [← exposureKnot_zero]; exact exposureKnot_strictMono hm_pos
        · rw [← exposureKnot_eleven]; exact exposureKnot_strictMono hm_lt
        · rw [exposureKnot_zero, sub_zero]
      have hnot : exposureKnot m ∉ Set.Ioo t₀ t₁ := Set.disjoint_right.mp hdisj hmem
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
      exact hnot

private lemma markedEdge_eq_inRange_on_Icc {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ maxExposure)
    (hdisj : Disjoint (Set.Ioo t₀ t₁) ClmB1Cuts.markedExposureCuts)
    (e : ClmB1Cuts.MarkedStripEdge) :
    ∃ e' : ClmB1Cuts.MarkedStripEdge, markedInRange t₁ e' ∧
      ∀ t ∈ Set.Icc t₀ t₁, e.eval t = e'.eval t := by
  cases e with
  | knot m => exact ⟨.knot m, trivial, fun _ _ => rfl⟩
  | shifted m =>
    by_cases hm : t₁ ≤ exposureKnot m
    · exact ⟨.shifted m, hm, fun _ _ => rfl⟩
    · have hnot : exposureKnot m < t₁ := lt_of_not_ge hm
      rcases exposureKnot_dichotomy_of_disjoint ht₀ ht₁ hdisj m with hle | hge
      · refine ⟨.knot 0, trivial, fun t ht => ?_⟩
        simp only [ClmB1Cuts.MarkedStripEdge.eval, exposureKnot_zero]
        exact max_eq_left (by linarith [ht.1])
      · exact absurd hge (not_le_of_gt hnot)

private lemma markedEdge_knot_eval (m : Fin 12) (t : ℝ) :
    (ClmB1Cuts.MarkedStripEdge.knot m).eval t = exposureKnot m := rfl

private lemma markedEdge_shifted_eval_inRange {m : Fin 12} {t : ℝ} (h : t ≤ exposureKnot m) :
    (ClmB1Cuts.MarkedStripEdge.shifted m).eval t = exposureKnot m - t :=
  max_eq_right (sub_nonneg.mpr h)

private lemma markedEdge_inRange_bounds {t₀ t₁ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t ∈ Set.Icc t₀ t₁)
    {e : ClmB1Cuts.MarkedStripEdge} (he : markedInRange t₁ e) :
    0 ≤ e.eval t ∧ e.eval t ≤ maxExposure := by
  cases e with
  | knot m =>
    rw [markedEdge_knot_eval]
    exact ⟨exposureKnot_nonneg m, exposureKnot_le_max m⟩
  | shifted m =>
    simp only [markedInRange] at he
    have hle : t ≤ exposureKnot m := ht.2.trans he
    rw [markedEdge_shifted_eval_inRange hle]
    have ht_nonneg : 0 ≤ t := ht₀.trans ht.1
    exact ⟨sub_nonneg.mpr hle, by linarith [exposureKnot_le_max m]⟩

private lemma knot_vs_shifted_order {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ maxExposure)
    (hdisj : Disjoint (Set.Ioo t₀ t₁) ClmB1Cuts.markedExposureCuts)
    (i j : Fin 12) :
    (∀ t ∈ Set.Icc t₀ t₁, exposureKnot i ≤ exposureKnot j - t) ∨
    (∀ t ∈ Set.Icc t₀ t₁, exposureKnot j - t ≤ exposureKnot i) := by
  rcases le_or_gt j i with hji | hij
  · right; intro t ht; have hle := exposureKnot_mono hji; linarith [ht₀.trans ht.1]
  · by_cases hij01 : i = 0 ∧ j = 11
    · left; intro t ht
      rw [hij01.1, hij01.2, exposureKnot_zero, exposureKnot_eleven]
      linarith [ht.2.trans ht₁]
    · have hlt_max : exposureKnot j - exposureKnot i < maxExposure := by
        rw [← exposureKnot_eleven]
        by_cases hi0 : i = 0
        · have hj11 : j < 11 := lt_of_le_of_ne (Fin.le_last j) (fun h => hij01 ⟨hi0, h⟩)
          rw [hi0, exposureKnot_zero, sub_zero]; exact exposureKnot_strictMono hj11
        · have hi_pos : 0 < exposureKnot i := by
            rw [← exposureKnot_zero]; exact exposureKnot_strictMono (Fin.pos_of_ne_zero hi0)
          have hj_le : exposureKnot j ≤ exposureKnot 11 := exposureKnot_mono (Fin.le_last j)
          linarith
      have hpos : 0 < exposureKnot j - exposureKnot i := sub_pos.mpr (exposureKnot_strictMono hij)
      have hmem : exposureKnot j - exposureKnot i ∈ ClmB1Cuts.markedExposureCuts :=
        ⟨⟨hpos, hlt_max⟩, i, j, hij, rfl⟩
      have hnot : exposureKnot j - exposureKnot i ∉ Set.Ioo t₀ t₁ :=
        Set.disjoint_right.mp hdisj hmem
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
      rcases hnot with hle | hge
      · right; intro t ht; linarith [ht.1]
      · left; intro t ht; linarith [ht.2]

private lemma markedEdge_inRange_order {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ maxExposure)
    (hdisj : Disjoint (Set.Ioo t₀ t₁) ClmB1Cuts.markedExposureCuts)
    {e₁ e₂ : ClmB1Cuts.MarkedStripEdge}
    (he₁ : markedInRange t₁ e₁) (he₂ : markedInRange t₁ e₂) :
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
      rcases knot_vs_shifted_order ht₀ ht₁ hdisj i j with h | h
      · left; intro t ht
        rw [markedEdge_knot_eval, markedEdge_shifted_eval_inRange (ht.2.trans he₂)]
        exact h t ht
      · right; intro t ht
        rw [markedEdge_knot_eval, markedEdge_shifted_eval_inRange (ht.2.trans he₂)]
        exact h t ht
  | shifted i =>
    cases e₂ with
    | knot j =>
      rcases knot_vs_shifted_order ht₀ ht₁ hdisj j i with h | h
      · right; intro t ht
        rw [markedEdge_knot_eval, markedEdge_shifted_eval_inRange (ht.2.trans he₁)]
        exact h t ht
      · left; intro t ht
        rw [markedEdge_knot_eval, markedEdge_shifted_eval_inRange (ht.2.trans he₁)]
        exact h t ht
    | shifted j =>
      rcases le_total (exposureKnot i) (exposureKnot j) with h | h
      · left; intro t ht
        rw [markedEdge_shifted_eval_inRange (ht.2.trans he₁),
          markedEdge_shifted_eval_inRange (ht.2.trans he₂)]
        linarith
      · right; intro t ht
        rw [markedEdge_shifted_eval_inRange (ht.2.trans he₁),
          markedEdge_shifted_eval_inRange (ht.2.trans he₂)]
        linarith

private lemma markedEdge_inRange_eq_on_Icc_of_eq_mid {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ maxExposure)
    (hdisj : Disjoint (Set.Ioo t₀ t₁) ClmB1Cuts.markedExposureCuts)
    {e₁ e₂ : ClmB1Cuts.MarkedStripEdge}
    (he₁ : markedInRange t₁ e₁) (he₂ : markedInRange t₁ e₂)
    (hmid : e₁.eval ((t₀ + t₁) / 2) = e₂.eval ((t₀ + t₁) / 2)) :
    ∀ t ∈ Set.Icc t₀ t₁, e₁.eval t = e₂.eval t := by
  have hmid_mem : (t₀ + t₁) / 2 ∈ Set.Icc t₀ t₁ := ⟨by linarith, by linarith⟩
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
        simpa [ClmB1Cuts.MarkedStripEdge.eval] using hmid
      | shifted j =>
        exfalso
        rw [markedEdge_knot_eval, markedEdge_shifted_eval_inRange (hmid_mem.2.trans he₂)] at hmid
        have hcut_eq : (t₀ + t₁) / 2 = exposureKnot j - exposureKnot i := by linarith
        have hcut_pos : 0 < exposureKnot j - exposureKnot i := by linarith [hmid_in.1]
        have hcut_lt : exposureKnot j - exposureKnot i < maxExposure := by linarith [hmid_in.2]
        have hij : i < j := exposureKnot_strictMono.lt_iff_lt.mp (sub_pos.mp hcut_pos)
        have hmem : exposureKnot j - exposureKnot i ∈ ClmB1Cuts.markedExposureCuts :=
          ⟨⟨hcut_pos, hcut_lt⟩, i, j, hij, rfl⟩
        exact Set.disjoint_left.mp hdisj (hcut_eq ▸ hmid_in) hmem
    | shifted i =>
      cases e₂ with
      | knot j =>
        exfalso
        rw [markedEdge_shifted_eval_inRange (hmid_mem.2.trans he₁), markedEdge_knot_eval] at hmid
        have hcut_eq : (t₀ + t₁) / 2 = exposureKnot i - exposureKnot j := by linarith
        have hcut_pos : 0 < exposureKnot i - exposureKnot j := by linarith [hmid_in.1]
        have hcut_lt : exposureKnot i - exposureKnot j < maxExposure := by linarith [hmid_in.2]
        have hji : j < i := exposureKnot_strictMono.lt_iff_lt.mp (sub_pos.mp hcut_pos)
        have hmem : exposureKnot i - exposureKnot j ∈ ClmB1Cuts.markedExposureCuts :=
          ⟨⟨hcut_pos, hcut_lt⟩, j, i, hji, rfl⟩
        exact Set.disjoint_left.mp hdisj (hcut_eq ▸ hmid_in) hmem
      | shifted j =>
        intro t ht
        rw [markedEdge_shifted_eval_inRange (ht.2.trans he₁),
          markedEdge_shifted_eval_inRange (ht.2.trans he₂)]
        rw [markedEdge_shifted_eval_inRange (hmid_mem.2.trans he₁),
          markedEdge_shifted_eval_inRange (hmid_mem.2.trans he₂)] at hmid
        linarith

private noncomputable def allMarkedEdges : Finset ClmB1Cuts.MarkedStripEdge :=
  (Finset.univ.image ClmB1Cuts.MarkedStripEdge.knot) ∪
    (Finset.univ.image ClmB1Cuts.MarkedStripEdge.shifted)

private lemma mem_allMarkedEdges (e : ClmB1Cuts.MarkedStripEdge) : e ∈ allMarkedEdges := by
  cases e with
  | knot m => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ m))
  | shifted m => exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ m))

lemma part2a_segment (t₀ t₁ : ℝ) (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ maxExposure)
    (hdisj : Disjoint (Set.Ioo t₀ t₁) ClmB1Cuts.markedExposureCuts) :
    (∀ e : ClmB1Cuts.MarkedStripEdge,
      (∃ α β : ℝ, ∀ t ∈ Set.Icc t₀ t₁, e.eval t = α * t + β) ∧
      (∀ t ∈ Set.Icc t₀ t₁, e.eval t ∈ Set.Icc (0 : ℝ) maxExposure)) ∧
    (∀ e₁ e₂ : ClmB1Cuts.MarkedStripEdge,
      (∀ t ∈ Set.Icc t₀ t₁, e₁.eval t ≤ e₂.eval t) ∨
      (∀ t ∈ Set.Icc t₀ t₁, e₂.eval t ≤ e₁.eval t)) ∧
    (∃ (K : ℕ) (edges : Fin (K + 1) → ClmB1Cuts.MarkedStripEdge),
      0 < K ∧
      (∀ t ∈ Set.Icc t₀ t₁, (edges 0).eval t = 0) ∧
      (∀ t ∈ Set.Icc t₀ t₁, (edges (Fin.last K)).eval t = maxExposure) ∧
      (∀ k : Fin K,
        (∀ t ∈ Set.Icc t₀ t₁, (edges k.castSucc).eval t ≤ (edges k.succ).eval t) ∧
        ((edges k.castSucc).eval ((t₀ + t₁) / 2) < (edges k.succ).eval ((t₀ + t₁) / 2))) ∧
      (∀ e : ClmB1Cuts.MarkedStripEdge,
        ∃ k : Fin (K + 1), ∀ t ∈ Set.Icc t₀ t₁, e.eval t = (edges k).eval t) ∧
      (∀ t ∈ Set.Icc t₀ t₁, ∀ q ∈ Set.Icc (0 : ℝ) maxExposure,
        ∃ k : Fin K, q ∈ Set.Icc ((edges k.castSucc).eval t) ((edges k.succ).eval t)) ∧
      (0 < t₁ → ∃ k : Fin K,
        ∀ t ∈ Set.Icc t₀ t₁, maxExposure - t ≤ (edges k.castSucc).eval t)) ∧
    (∀ q₀ q₁ : ClmB1Cuts.MarkedStripEdge,
      (∀ t ∈ Set.Icc t₀ t₁, q₀.eval t ≤ q₁.eval t) →
      (∀ e : ClmB1Cuts.MarkedStripEdge,
        (∀ t ∈ Set.Icc t₀ t₁, e.eval t ≤ q₀.eval t) ∨
        (∀ t ∈ Set.Icc t₀ t₁, q₁.eval t ≤ e.eval t)) →
      let t_interp : ℝ → ℝ := fun lam => (1 - lam) * t₀ + lam * t₁
      let q_interp : ℝ → ℝ → ℝ := fun lam xi =>
        (1 - xi) * q₀.eval (t_interp lam) + xi * q₁.eval (t_interp lam)
      let q_next : ℝ → ℝ → ℝ := fun lam xi =>
        min maxExposure (q_interp lam xi + t_interp lam)
      (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
        q_interp lam xi ∈ Set.Icc (0 : ℝ) maxExposure ∧
        q_next lam xi ∈ Set.Icc (0 : ℝ) maxExposure) ∧
      (∃ m₀ : Fin 11, ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
        q_interp lam xi ∈ Set.Icc (exposureKnot m₀.castSucc) (exposureKnot m₀.succ)) ∧
      (∃ m₁ : Fin 11, ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
        q_next lam xi ∈ Set.Icc (exposureKnot m₁.castSucc) (exposureKnot m₁.succ)) ∧
      ClmB1Cuts.IsBilinearOnUnitSquare q_interp ∧
      ClmB1Cuts.IsBilinearOnUnitSquare q_next ∧
      ((∀ t_val ∈ Set.Icc t₀ t₁, maxExposure - t_val ≤ q₀.eval t_val) →
        ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1, q_next lam xi = maxExposure) ∧
      (∀ (T : CostTable) (τ : Fin 4) (e : Fin 2) (v : ℝ),
        ClmB1Cuts.IsBilinearOnUnitSquare (fun lam xi => T.eval τ e (q_interp lam xi) v) ∧
        ClmB1Cuts.IsBilinearOnUnitSquare (fun lam xi => T.eval τ e (q_next lam xi) v) ∧
        ClmB1Cuts.IsBilinearOnUnitSquare (fun lam xi => T.evalBaseline (q_interp lam xi)) ∧
        ClmB1Cuts.IsBilinearOnUnitSquare (fun lam xi => T.evalBaseline (q_next lam xi)))) := by
  have hmid_mem : (t₀ + t₁) / 2 ∈ Set.Icc t₀ t₁ := ⟨by linarith, by linarith⟩
  have h_aff_bounds : ∀ e : ClmB1Cuts.MarkedStripEdge,
      (∃ α β : ℝ, ∀ t ∈ Set.Icc t₀ t₁, e.eval t = α * t + β) ∧
      (∀ t ∈ Set.Icc t₀ t₁, e.eval t ∈ Set.Icc (0 : ℝ) maxExposure) := by
    intro e
    obtain ⟨e', he', heq⟩ := markedEdge_eq_inRange_on_Icc ht₀ ht₁ hdisj e
    refine ⟨?_, fun t ht => (heq t ht).symm ▸ markedEdge_inRange_bounds ht₀ ht he'⟩
    cases e' with
    | knot m =>
      refine ⟨0, exposureKnot m, fun t ht => ?_⟩
      rw [heq t ht, markedEdge_knot_eval]; ring
    | shifted m =>
      refine ⟨-1, exposureKnot m, fun t ht => ?_⟩
      rw [heq t ht, markedEdge_shifted_eval_inRange (ht.2.trans he')]; ring
  have h_order : ∀ e₁ e₂ : ClmB1Cuts.MarkedStripEdge,
      (∀ t ∈ Set.Icc t₀ t₁, e₁.eval t ≤ e₂.eval t) ∨
      (∀ t ∈ Set.Icc t₀ t₁, e₂.eval t ≤ e₁.eval t) := by
    intro e₁ e₂
    obtain ⟨e₁', he₁', heq₁⟩ := markedEdge_eq_inRange_on_Icc ht₀ ht₁ hdisj e₁
    obtain ⟨e₂', he₂', heq₂⟩ := markedEdge_eq_inRange_on_Icc ht₀ ht₁ hdisj e₂
    rcases markedEdge_inRange_order ht₀ ht₁ hdisj he₁' he₂' with h | h
    · left; intro t ht; rw [heq₁ t ht, heq₂ t ht]; exact h t ht
    · right; intro t ht; rw [heq₁ t ht, heq₂ t ht]; exact h t ht
  refine ⟨h_aff_bounds, h_order, ?_, ?_⟩
  · -- Ordered exposure strips partitioning `[0, Q]`
    classical
    let validEdges : Finset ClmB1Cuts.MarkedStripEdge :=
      allMarkedEdges.filter (fun e => markedInRange t₁ e)
    let mid : ℝ := (t₀ + t₁) / 2
    let midVals : Finset ℝ := validEdges.image (fun e => e.eval mid)
    have h0valid : ClmB1Cuts.MarkedStripEdge.knot 0 ∈ validEdges :=
      Finset.mem_filter.mpr ⟨mem_allMarkedEdges _, trivial⟩
    have h11valid : ClmB1Cuts.MarkedStripEdge.knot 11 ∈ validEdges :=
      Finset.mem_filter.mpr ⟨mem_allMarkedEdges _, trivial⟩
    have h0mid : (0 : ℝ) ∈ midVals :=
      Finset.mem_image.mpr ⟨.knot 0, h0valid, by simp [ClmB1Cuts.MarkedStripEdge.eval, exposureKnot_zero]⟩
    have hQmid : maxExposure ∈ midVals :=
      Finset.mem_image.mpr ⟨.knot 11, h11valid, by simp [ClmB1Cuts.MarkedStripEdge.eval, exposureKnot_eleven]⟩
    have hcard : 1 < midVals.card :=
      Finset.one_lt_card.mpr ⟨0, h0mid, maxExposure, hQmid, maxExposure_pos.ne⟩
    let K : ℕ := midVals.card - 1
    have hK : midVals.card = K + 1 := by omega
    have hKpos : 0 < K := by omega
    let emb := midVals.orderEmbOfFin hK
    let edges : Fin (K + 1) → ClmB1Cuts.MarkedStripEdge := fun k =>
      Classical.choose (Finset.mem_image.mp (Finset.orderEmbOfFin_mem midVals hK k))
    have hedges_valid : ∀ k : Fin (K + 1), edges k ∈ validEdges := fun k =>
      (Classical.choose_spec (Finset.mem_image.mp (Finset.orderEmbOfFin_mem midVals hK k))).1
    have hedges_mid : ∀ k : Fin (K + 1), (edges k).eval mid = emb k := fun k =>
      (Classical.choose_spec (Finset.mem_image.mp (Finset.orderEmbOfFin_mem midVals hK k))).2
    have hedges_inRange : ∀ k : Fin (K + 1), markedInRange t₁ (edges k) := fun k =>
      (Finset.mem_filter.mp (hedges_valid k)).2
    have hmidBounds : ∀ y ∈ midVals, 0 ≤ y ∧ y ≤ maxExposure := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨e, he, rfl⟩
      exact markedEdge_inRange_bounds ht₀ hmid_mem (Finset.mem_filter.mp he).2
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
      have h := markedEdge_inRange_eq_on_Icc_of_eq_mid ht₀ ht₀₁ ht₁ hdisj
        (hedges_inRange 0) (by trivial : markedInRange t₁ (.knot 0))
        (by rw [hedges0_mid]; simp [ClmB1Cuts.MarkedStripEdge.eval, exposureKnot_zero]) t ht
      simpa [ClmB1Cuts.MarkedStripEdge.eval, exposureKnot_zero] using h
    have hedgesK : ∀ t ∈ Set.Icc t₀ t₁, (edges (Fin.last K)).eval t = maxExposure := by
      intro t ht
      have h := markedEdge_inRange_eq_on_Icc_of_eq_mid ht₀ ht₀₁ ht₁ hdisj
        (hedges_inRange (Fin.last K)) (by trivial : markedInRange t₁ (.knot 11))
        (by rw [hedgesK_mid]; simp [ClmB1Cuts.MarkedStripEdge.eval, exposureKnot_eleven]) t ht
      simpa [ClmB1Cuts.MarkedStripEdge.eval, exposureKnot_eleven] using h
    have hstep_mid : ∀ k : Fin K, (edges k.castSucc).eval mid < (edges k.succ).eval mid := by
      intro k
      rw [hedges_mid, hedges_mid]
      exact emb.strictMono Fin.castSucc_lt_succ
    have hstep_le : ∀ k : Fin K, ∀ t ∈ Set.Icc t₀ t₁,
        (edges k.castSucc).eval t ≤ (edges k.succ).eval t := by
      intro k
      rcases h_order (edges k.castSucc) (edges k.succ) with h | h
      · exact h
      · exfalso
        have h1 := hstep_mid k
        have h2 := h mid hmid_mem
        linarith
    refine ⟨K, edges, hKpos, hedges0, hedgesK, fun k => ⟨hstep_le k, hstep_mid k⟩, ?_, ?_, ?_⟩
    · intro e
      obtain ⟨e', he', heq_e⟩ := markedEdge_eq_inRange_on_Icc ht₀ ht₁ hdisj e
      have he_valid : e' ∈ validEdges := Finset.mem_filter.mpr ⟨mem_allMarkedEdges e', he'⟩
      have he_mid : e'.eval mid ∈ midVals := Finset.mem_image_of_mem _ he_valid
      have he_range : e'.eval mid ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]; exact he_mid
      rcases he_range with ⟨k, hk⟩
      refine ⟨k, fun t ht => ?_⟩
      rw [heq_e t ht]
      exact markedEdge_inRange_eq_on_Icc_of_eq_mid ht₀ ht₀₁ ht₁ hdisj he' (hedges_inRange k)
        (by rw [hedges_mid, hk]) t ht
    · intro t ht q hq
      obtain ⟨k, hk0, hk1⟩ :=
        partition_interval (K - 1)
          (fun i => (edges (i.cast (by omega))).eval t) q
          (fun i => by simpa using hstep_le (i.cast (by omega)) t ht)
          (by simpa [hedges0 t ht] using hq.1)
          (by
            have hlast : (Fin.last (K - 1 + 1)).cast (by omega : K - 1 + 2 = K + 1) = Fin.last K := by
              ext; simp
            simpa [hlast, hedgesK t ht] using hq.2)
      exact ⟨k.cast (by omega), ⟨hk0, hk1⟩⟩
    · intro ht1_pos
      have h11_valid : ClmB1Cuts.MarkedStripEdge.shifted 11 ∈ validEdges :=
        Finset.mem_filter.mpr ⟨mem_allMarkedEdges _, ht₁⟩
      have h11_mid : (ClmB1Cuts.MarkedStripEdge.shifted 11).eval mid ∈ midVals :=
        Finset.mem_image_of_mem _ h11_valid
      have h11_range : (ClmB1Cuts.MarkedStripEdge.shifted 11).eval mid ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]; exact h11_mid
      rcases h11_range with ⟨m, hm⟩
      have hm_eval : (ClmB1Cuts.MarkedStripEdge.shifted 11).eval mid = maxExposure - mid :=
        markedEdge_shifted_eval_inRange (hmid_mem.2.trans ht₁)
      have hm_lt_mid : (edges m).eval mid < maxExposure := by
        rw [hedges_mid, hm, hm_eval]
        have hmid_pos : 0 < mid := by dsimp [mid]; linarith
        linarith
      have hm_ne_last : m ≠ Fin.last K := by
        intro heq; subst heq; linarith [hedgesK_mid]
      have hm_lt : (m : ℕ) < K := lt_of_le_of_ne (Nat.lt_succ_iff.mp m.isLt)
        (fun h => hm_ne_last (Fin.ext h))
      refine ⟨⟨m.val, hm_lt⟩, fun t ht => ?_⟩
      have h11_inRange : markedInRange t₁ (.shifted 11) := ht₁
      have heq := markedEdge_inRange_eq_on_Icc_of_eq_mid ht₀ ht₀₁ ht₁ hdisj
        h11_inRange (hedges_inRange m)
        (by rw [hedges_mid, hm]) t ht
      have hcast : (⟨m.val, hm_lt⟩ : Fin K).castSucc = m := Fin.ext rfl
      rw [hcast, ← heq, markedEdge_shifted_eval_inRange (m := 11) (ht.2.trans ht₁),
        exposureKnot_eleven]
  · -- Bilinearity and single knot intervals on every unsplit exposure strip `(q₀, q₁)`
    intro q₀ q₁ hq₀₁ hunsplit
    dsimp only
    let t_interp : ℝ → ℝ := fun lam => (1 - lam) * t₀ + lam * t₁
    let q_interp : ℝ → ℝ → ℝ := fun lam xi =>
      (1 - xi) * q₀.eval (t_interp lam) + xi * q₁.eval (t_interp lam)
    let q_next : ℝ → ℝ → ℝ := fun lam xi =>
      min maxExposure (q_interp lam xi + t_interp lam)
    have ht_mem : ∀ lam ∈ Set.Icc (0 : ℝ) 1, t_interp lam ∈ Set.Icc t₀ t₁ := by
      intro lam hlam
      constructor
      · have : t_interp lam - t₀ = lam * (t₁ - t₀) := by dsimp [t_interp]; ring
        nlinarith [hlam.1, ht₀₁]
      · have : t₁ - t_interp lam = (1 - lam) * (t₁ - t₀) := by dsimp [t_interp]; ring
        nlinarith [hlam.2, ht₀₁]
    have hq_between : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
        q₀.eval (t_interp lam) ≤ q_interp lam xi ∧ q_interp lam xi ≤ q₁.eval (t_interp lam) := by
      intro lam hlam xi hxi
      have hle := hq₀₁ (t_interp lam) (ht_mem lam hlam)
      constructor
      · have : q_interp lam xi - q₀.eval (t_interp lam) =
            xi * (q₁.eval (t_interp lam) - q₀.eval (t_interp lam)) := by dsimp [q_interp]; ring
        nlinarith [hxi.1]
      · have : q₁.eval (t_interp lam) - q_interp lam xi =
            (1 - xi) * (q₁.eval (t_interp lam) - q₀.eval (t_interp lam)) := by dsimp [q_interp]; ring
        nlinarith [hxi.2]
    have hq_range : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
        q_interp lam xi ∈ Set.Icc (0 : ℝ) maxExposure := by
      intro lam hlam xi hxi
      have hb0 := (h_aff_bounds q₀).2 (t_interp lam) (ht_mem lam hlam)
      have hb1 := (h_aff_bounds q₁).2 (t_interp lam) (ht_mem lam hlam)
      have hqb := hq_between lam hlam xi hxi
      exact ⟨hb0.1.trans hqb.1, hqb.2.trans hb1.2⟩
    have hq'_range : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
        q_next lam xi ∈ Set.Icc (0 : ℝ) maxExposure := by
      intro lam hlam xi hxi
      have hqr := hq_range lam hlam xi hxi
      have ht_nonneg : 0 ≤ t_interp lam := ht₀.trans (ht_mem lam hlam).1
      exact ⟨le_min maxExposure_pos.le (by linarith [hqr.1]), min_le_left _ _⟩
    have hq_bil : ClmB1Cuts.IsBilinearOnUnitSquare q_interp := by
      obtain ⟨a₀, b₀, h0⟩ := (h_aff_bounds q₀).1
      obtain ⟨a₁, b₁, h1⟩ := (h_aff_bounds q₁).1
      refine ⟨a₀ * t₀ + b₀, a₀ * (t₁ - t₀), (a₁ - a₀) * t₀ + (b₁ - b₀), (a₁ - a₀) * (t₁ - t₀), ?_⟩
      intro lam hlam xi _
      have htm := ht_mem lam hlam
      dsimp only [q_interp]
      rw [h0 (t_interp lam) htm, h1 (t_interp lam) htm]
      dsimp only [t_interp]
      ring
    have ht_bil : ClmB1Cuts.IsBilinearOnUnitSquare (fun lam _ => t_interp lam) :=
      ⟨t₀, t₁ - t₀, 0, 0, fun lam _ xi _ => by dsimp only [t_interp]; ring⟩
    have hq_noncross : ∀ m : Fin 12,
        (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1, exposureKnot m ≤ q_interp lam xi) ∨
        (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1, q_interp lam xi ≤ exposureKnot m) := by
      intro m
      rcases hunsplit (.knot m) with hm | hm
      · left
        intro lam hlam xi hxi
        exact (hm (t_interp lam) (ht_mem lam hlam)).trans (hq_between lam hlam xi hxi).1
      · right
        intro lam hlam xi hxi
        exact (hq_between lam hlam xi hxi).2.trans (hm (t_interp lam) (ht_mem lam hlam))
    have hq'_cap_lemma :
        (∀ t_val ∈ Set.Icc t₀ t₁, maxExposure - t_val ≤ q₀.eval t_val) →
        ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1, q_next lam xi = maxExposure := by
      intro hcap lam hlam xi hxi
      have h1 := hcap (t_interp lam) (ht_mem lam hlam)
      have h2 := (hq_between lam hlam xi hxi).1
      exact min_eq_left (by linarith)
    have hsh11_eval : ∀ tv ∈ Set.Icc t₀ t₁,
        (ClmB1Cuts.MarkedStripEdge.shifted 11).eval tv = maxExposure - tv := by
      intro tv htv
      exact markedEdge_shifted_eval_inRange (htv.2.trans ht₁)
    have hq'_bil : ClmB1Cuts.IsBilinearOnUnitSquare q_next := by
      rcases hunsplit (.shifted 11) with hcap | hnocap
      · refine isBilinearOnUnitSquare_congr_on (isBilinearOnUnitSquare_const maxExposure) ?_
        intro lam hlam xi hxi
        exact hq'_cap_lemma (fun tv htv => by rw [← hsh11_eval tv htv]; exact hcap tv htv)
          lam hlam xi hxi
      · refine isBilinearOnUnitSquare_congr_on (isBilinearOnUnitSquare_add hq_bil ht_bil) ?_
        intro lam hlam xi hxi
        have h1 : q₁.eval (t_interp lam) ≤ maxExposure - t_interp lam := by
          rw [← hsh11_eval (t_interp lam) (ht_mem lam hlam)]
          exact hnocap (t_interp lam) (ht_mem lam hlam)
        have h2 := (hq_between lam hlam xi hxi).2
        exact min_eq_right (by linarith)
    have hq'_noncross : ∀ m : Fin 12,
        (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1, exposureKnot m ≤ q_next lam xi) ∨
        (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1, q_next lam xi ≤ exposureKnot m) := by
      rcases hunsplit (.shifted 11) with hcap | hnocap
      · intro m
        left
        intro lam hlam xi hxi
        rw [hq'_cap_lemma (fun tv htv => by rw [← hsh11_eval tv htv]; exact hcap tv htv)
          lam hlam xi hxi]
        exact exposureKnot_le_max m
      · intro m
        have hq'_eq : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
            q_next lam xi = q_interp lam xi + t_interp lam := by
          intro lam hlam xi hxi
          have h1 : q₁.eval (t_interp lam) ≤ maxExposure - t_interp lam := by
            rw [← hsh11_eval (t_interp lam) (ht_mem lam hlam)]
            exact hnocap (t_interp lam) (ht_mem lam hlam)
          have h2 := (hq_between lam hlam xi hxi).2
          exact min_eq_right (by linarith)
        by_cases hm : t₁ ≤ exposureKnot m
        · rcases hunsplit (.shifted m) with hle | hge
          · left
            intro lam hlam xi hxi
            rw [hq'_eq lam hlam xi hxi]
            have h1 : exposureKnot m - t_interp lam ≤ q₀.eval (t_interp lam) := by
              rw [← markedEdge_shifted_eval_inRange ((ht_mem lam hlam).2.trans hm)]
              exact hle (t_interp lam) (ht_mem lam hlam)
            linarith [(hq_between lam hlam xi hxi).1]
          · right
            intro lam hlam xi hxi
            rw [hq'_eq lam hlam xi hxi]
            have h1 : q₁.eval (t_interp lam) ≤ exposureKnot m - t_interp lam := by
              rw [← markedEdge_shifted_eval_inRange ((ht_mem lam hlam).2.trans hm)]
              exact hge (t_interp lam) (ht_mem lam hlam)
            linarith [(hq_between lam hlam xi hxi).2]
        · have hnot : exposureKnot m < t₁ := lt_of_not_ge hm
          rcases exposureKnot_dichotomy_of_disjoint ht₀ ht₁ hdisj m with hle | hge
          · left
            intro lam hlam xi hxi
            rw [hq'_eq lam hlam xi hxi]
            have hqr := hq_range lam hlam xi hxi
            linarith [hqr.1, (ht_mem lam hlam).1]
          · exact absurd hge (not_le_of_gt hnot)
    obtain ⟨m₀, hm₀⟩ := exists_knot_interval_of_noncrossing q_interp hq_range hq_noncross
    obtain ⟨m₁, hm₁⟩ := exists_knot_interval_of_noncrossing q_next hq'_range hq'_noncross
    refine ⟨fun lam hlam xi hxi => ⟨hq_range lam hlam xi hxi, hq'_range lam hlam xi hxi⟩,
      ⟨m₀, hm₀⟩, ⟨m₁, hm₁⟩, hq_bil, hq'_bil, hq'_cap_lemma, ?_⟩
    intro T τ e v
    exact ⟨exposureInterp_bilinear_of_interval q_interp hq_bil hm₀ _,
      exposureInterp_bilinear_of_interval q_next hq'_bil hm₁ _,
      exposureInterp_bilinear_of_interval q_interp hq_bil hm₀ _,
      exposureInterp_bilinear_of_interval q_next hq'_bil hm₁ _⟩

end Proof_clm_b1_cuts

end UL
